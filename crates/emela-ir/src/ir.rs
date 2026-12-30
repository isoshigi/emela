//! The explicit control-flow SSA fragment.
//!
//! A function is a set of blocks in an arena. Each block has optional parameters, a list of
//! instructions and one terminator. Values live in their own arena and carry their facts;
//! instructions define at most one value. Control flow is explicit through branch targets,
//! guard branches, defect and fail terminators. Observation events and defects carry order
//! tokens, and representation changes are explicit conversion instructions.

use la_arena::{Arena, Idx};
use smol_str::SmolStr;

use crate::facts::{DefectKind, EffectAtom, Facts, Provenance, Repr, RewriteRecord, Type};

pub type ValueId = Idx<ValueData>;
pub type BlockId = Idx<Block>;
pub type RegionId = Idx<Region>;

/// Data attached to an SSA value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValueData {
    /// A readable hint; it need not be unique.
    pub hint: SmolStr,
    /// Everything the IR claims about the value.
    pub facts: Facts,
}

impl ValueData {
    pub fn new(hint: impl Into<SmolStr>, facts: Facts) -> Self {
        ValueData {
            hint: hint.into(),
            facts,
        }
    }
}

/// The lifetime or ownership domain a value belongs to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Region {
    pub name: SmolStr,
    pub kind: RegionKind,
}

/// What kind of storage lifetime a region denotes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RegionKind {
    /// Storage that lives for the enclosing function activation.
    Function,
    /// A region reset at the end of each iteration of a loop.
    LoopIteration,
    /// Data with static lifetime.
    Static,
    /// General heap storage.
    Heap,
    /// Storage owned by the host boundary.
    Host,
}

/// A function in the fact-preserving SSA fragment.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Function {
    pub name: SmolStr,
    pub params: Vec<ValueId>,
    pub ret_ty: Type,
    pub values: Arena<ValueData>,
    pub blocks: Arena<Block>,
    pub entry: BlockId,
    pub regions: Arena<Region>,
    /// Rewrites that replaced uses of a value, with the contract they stated.
    pub rewrites: Vec<RewriteRecord>,
    /// Whether this function uses statically planned pure-data ownership: values are never
    /// reference counted, nested container slots do not retain or release array references, and
    /// mutations are the explicit in-place or copying operations the plan placed. The default is
    /// reference-counted `false`.
    pub static_pure_data: bool,
}

impl Function {
    /// A function with one empty entry block named `entry`.
    pub fn new(name: impl Into<SmolStr>, ret_ty: Type) -> Self {
        let mut blocks = Arena::new();
        let entry = blocks.alloc(Block::new("entry"));
        Function {
            name: name.into(),
            params: Vec::new(),
            ret_ty,
            values: Arena::new(),
            blocks,
            entry,
            regions: Arena::new(),
            rewrites: Vec::new(),
            static_pure_data: false,
        }
    }

    /// Allocates a value in the arena. It still needs a definition as a function
    /// parameter, block parameter or instruction result before verification.
    pub fn alloc_value(&mut self, hint: impl Into<SmolStr>, facts: Facts) -> ValueId {
        self.values.alloc(ValueData::new(hint, facts))
    }

    /// Adds a storage region.
    pub fn add_region(&mut self, name: impl Into<SmolStr>, kind: RegionKind) -> RegionId {
        self.regions.alloc(Region {
            name: name.into(),
            kind,
        })
    }

    pub fn value_exists(&self, id: ValueId) -> bool {
        (u32::from(id.into_raw()) as usize) < self.values.len()
    }

    pub fn block_exists(&self, id: BlockId) -> bool {
        (u32::from(id.into_raw()) as usize) < self.blocks.len()
    }

    pub fn region_exists(&self, id: RegionId) -> bool {
        (u32::from(id.into_raw()) as usize) < self.regions.len()
    }
}

/// A basic block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Block {
    pub name: SmolStr,
    /// SSA values defined at block entry, one per incoming branch argument. On every incoming
    /// edge, the argument's type and representation must equal the parameter's, and the
    /// argument's remaining facts must imply the parameter's facts (weakening by dropping or
    /// widening facts is allowed; creating or strengthening facts is rejected).
    pub params: Vec<ValueId>,
    pub insts: Vec<Instruction>,
    /// `None` is malformed input; the verifier reports a missing terminator.
    pub term: Option<Terminator>,
}

impl Block {
    pub fn new(name: impl Into<SmolStr>) -> Self {
        Block {
            name: name.into(),
            params: Vec::new(),
            insts: Vec::new(),
            term: None,
        }
    }
}

/// One instruction. `result` is present exactly for instructions that define a value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Instruction {
    pub result: Option<ValueId>,
    pub op: InstOp,
}

impl Instruction {
    pub fn new(result: Option<ValueId>, op: InstOp) -> Self {
        Instruction { result, op }
    }
}

/// A total or explicitly guarded value computation, an observation event, or a conversion.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InstOp {
    Const(Const),
    /// Total Int/Bool arithmetic and comparison; integer division and remainder are not in
    /// this vocabulary because they require an explicit guard and defect path.
    Binary {
        op: BinaryOp,
        lhs: ValueId,
        rhs: ValueId,
    },
    Unary {
        op: UnaryOp,
        operand: ValueId,
    },
    /// Strict IEEE-754 binary64 arithmetic or comparison with no reassociation, contraction
    /// or reordering. Comparisons produce `Bool`; arithmetic produces `Float`.
    FloatBinary {
        op: FloatOp,
        lhs: ValueId,
        rhs: ValueId,
    },
    /// IEEE-754 sign-bit negation of a Float (preserves NaN payload bits and -0.0).
    FloatNeg {
        value: ValueId,
    },
    /// Pure external square root with the IEEE-754 square-root semantics.
    Sqrt {
        value: ValueId,
    },
    /// The length of an array or string. Always total and pure. The operand must be an array
    /// or string with representation `Ref` or `Region`.
    ArrayLen {
        array: ValueId,
    },
    /// Reads an element behind an explicit dominating guard condition. The array operand must
    /// have representation `Ref` or `Region`; the index and guard are scalar `Int` and `Bool`.
    ArrayGet {
        array: ValueId,
        index: ValueId,
        guard: ValueId,
    },
    /// Reads an element whose in-bounds condition is proved by the index range fact and the
    /// array size fact (no dominating guard terminator is required).
    ArrayGetProven {
        array: ValueId,
        index: ValueId,
    },
    /// Writes an element in place. Requires a dominating bounds guard and either a static
    /// `Unique` ownership fact or a dominating uniqueness guard. Consumes the array token.
    ArraySetUnique {
        array: ValueId,
        index: ValueId,
        value: ValueId,
        bounds_guard: ValueId,
        unique_guard: Option<ValueId>,
    },
    /// Copy-on-write fallback: copies the array, writes one element and returns the new
    /// unique array. The input array is only borrowed. Requires a dominating bounds guard.
    ArraySetCopy {
        array: ValueId,
        index: ValueId,
        value: ValueId,
        bounds_guard: ValueId,
    },
    /// Shape-specialised allocation: a fresh unique array of `len` copies of `value`. A
    /// non-positive length yields an empty array.
    ArrayRepeat {
        value: ValueId,
        len: ValueId,
    },
    /// Shape-specialised allocation: a fresh unique array with the listed element values.
    ArrayFromList {
        elems: Vec<ValueId>,
    },
    /// Constructs a record from its field values in field order.
    RecordNew {
        fields: Vec<ValueId>,
    },
    /// Reads field `index` of a record value.
    RecordGet {
        base: ValueId,
        index: usize,
    },
    /// Tests whether a value has a single owning reference at run time.
    OwnershipUnique {
        value: ValueId,
    },
    /// Concatenates two strings into a fresh unique string.
    StringAppend {
        lhs: ValueId,
        rhs: ValueId,
    },
    /// Creates a second owning reference to the same array object for value-passing semantics.
    Share {
        value: ValueId,
    },
    /// Constructs a value of a sum type at `variant` from its fields.
    EnumNew {
        variant: usize,
        fields: Vec<ValueId>,
    },
    /// Returns the variant index of a sum value as an `Int`.
    EnumTag {
        value: ValueId,
    },
    /// Extracts field `index` of variant `variant` from a sum value.
    EnumField {
        value: ValueId,
        variant: usize,
        index: usize,
    },
    /// Releases an owning reference token.
    Drop {
        value: ValueId,
    },
    /// A non-owning alias of an existing value. It creates no additional runtime owner token,
    /// keeps the value's type and representation, and is used by materialised plans where a
    /// source `Share` was elided by a proved non-reference-counting decision.
    Alias {
        value: ValueId,
    },
    /// Reclaims every live object belonging to `region`. It has no result and executes wherever
    /// the plan placed the region scope reset.
    RegionReset {
        region: RegionId,
    },
    /// A direct call to another function by name with explicit argument values. The single-function
    /// verifier checks its local shape; module verification checks the callee signature and
    /// calling conventions.
    DirectCall {
        callee: SmolStr,
        args: Vec<ValueId>,
    },
    /// An explicit representation conversion of one value.
    ReprConvert {
        value: ValueId,
        to: Repr,
        kind: ConversionKind,
    },
    /// Transfers one owning value token to a new SSA name without changing the runtime value.
    /// The operand is consumed and may not be used afterwards on the same path. This is a
    /// statically planned identity move used instead of a reference-counting `Share`.
    Move {
        value: ValueId,
    },
    /// Explicit deep copy of a statically managed pure-data value: arrays allocate fresh
    /// elements recursively, records and sums copy their fields recursively and scalars copy by
    /// value. The source is unchanged and the result is independent storage. This replaces a
    /// runtime reference-count increment or copy-on-write probe with an explicit copy.
    CopyValue {
        value: ValueId,
    },
    /// An observation event with an explicit order token. No value result.
    Observe(Event),
}

/// A constant value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Const {
    Int(i64),
    Bool(bool),
    FloatBits(u64),
    String(SmolStr),
}

impl Const {
    /// A Float constant from the exact bit pattern of `f64`.
    pub fn float(value: f64) -> Self {
        Const::FloatBits(value.to_bits())
    }

    /// The Float bits, if this is a Float constant.
    pub fn as_float_bits(&self) -> Option<u64> {
        match self {
            Const::FloatBits(bits) => Some(*bits),
            _ => None,
        }
    }
}

/// A total binary operation on `Int` or `Bool`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BinaryOp {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    /// Int remainder; the verifier accepts it only with a nonzero constant divisor in this
    /// fragment.
    Rem,
}

/// A strict IEEE-754 binary64 operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FloatOp {
    Add,
    Sub,
    Mul,
    Div,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl FloatOp {
    /// Whether the operation produces a `Bool` comparison result.
    pub fn is_comparison(self) -> bool {
        matches!(
            self,
            FloatOp::Eq | FloatOp::Ne | FloatOp::Lt | FloatOp::Le | FloatOp::Gt | FloatOp::Ge
        )
    }

    pub fn name(self) -> &'static str {
        match self {
            FloatOp::Add => "add",
            FloatOp::Sub => "sub",
            FloatOp::Mul => "mul",
            FloatOp::Div => "div",
            FloatOp::Eq => "eq",
            FloatOp::Ne => "ne",
            FloatOp::Lt => "lt",
            FloatOp::Le => "le",
            FloatOp::Gt => "gt",
            FloatOp::Ge => "ge",
        }
    }
}

/// A total unary operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum UnaryOp {
    Neg,
    Not,
}

/// What an explicit representation conversion changes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ConversionKind {
    /// Any non-box representation to a box.
    Box,
    /// A box to any non-box representation.
    Unbox,
    /// Any non-inline representation of a record to an inline aggregate.
    Inline,
    /// Any non-ref representation to a shared reference.
    ToRef,
    /// Any non-region representation to a region-backed value.
    ToRegion,
}

/// An order label attached to an observation event or defect/fail point.
///
/// Labels are unique in a function. Their relative order is checked within a block and across
/// non-back CFG paths; mutually exclusive branches have no relative order. A dominance back edge
/// starts the next loop iteration and resets the sequence.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct OrderToken(pub u32);

/// An observation whose position relative to other observations is observable.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Event {
    pub kind: EventKind,
    pub order: OrderToken,
    pub detail: Option<SmolStr>,
}

/// The category of an observation event.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum EventKind {
    /// A memory, host or output effect that an implementation must perform.
    Effect(EffectAtom),
    /// The release of a `with` binding, in source order.
    WithRelease,
    /// A suspension point.
    Suspend,
    /// A call that crosses the host boundary.
    HostCall,
}

/// The message carried by a defect terminator.
///
/// A static message is a literal known when lowering; a value message names a `String` value
/// that is evaluated on the defect path, so its text does not need to be known statically. A
/// structured message names the operands from which the evaluator formats the specified defect
/// text without baking a particular runtime index or length into the terminator.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DefectMessage {
    /// No message is attached to the defect.
    None,
    /// A fixed message literal.
    Static(SmolStr),
    /// A `String` value whose contents are the defect message.
    Value(ValueId),
    /// The `Array.set` bounds message formatted from the position and the array size.
    ArraySetOutOfRange { index: ValueId, size: ValueId },
}

/// A defect raised on a path. It carries an order token because the first defect is
/// observable.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Defect {
    pub kind: DefectKind,
    pub order: OrderToken,
    pub message: DefectMessage,
}

/// One outgoing edge and the values passed to the target block's parameters.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Branch {
    pub target: BlockId,
    pub args: Vec<ValueId>,
}

impl Branch {
    pub fn new(target: BlockId, args: Vec<ValueId>) -> Self {
        Branch { target, args }
    }
}

/// How a block ends.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Terminator {
    Br(Branch),
    CondBr {
        cond: ValueId,
        then_branch: Branch,
        else_branch: Branch,
    },
    /// An explicit guard. `pass` is taken when `cond` is true, `fail` when it is false.
    /// Both branches must be present; `None` is rejected by the verifier. A guarded read
    /// requires a dominating guard whose fail branch cannot reach the read.
    Guard {
        cond: ValueId,
        pass: Option<Branch>,
        fail: Option<Branch>,
    },
    /// Raises a defect and leaves the normal path.
    Defect(Defect),
    /// Fails the enclosing computation with an error value.
    Fail {
        error: ValueId,
        order: OrderToken,
    },
    Return {
        value: ValueId,
    },
    Unreachable,
}

impl Terminator {
    /// The branches of the terminator, when it has any.
    pub fn branches(&self) -> Vec<&Branch> {
        match self {
            Terminator::Br(branch) => vec![branch],
            Terminator::CondBr {
                then_branch,
                else_branch,
                ..
            } => vec![then_branch, else_branch],
            Terminator::Guard { pass, fail, .. } => pass.iter().chain(fail.iter()).collect(),
            Terminator::Defect(_)
            | Terminator::Fail { .. }
            | Terminator::Return { .. }
            | Terminator::Unreachable => Vec::new(),
        }
    }
}

impl ValueData {
    /// A value with parameter provenance and the same representation.
    pub fn parameter(hint: impl Into<SmolStr>, ty: Type, repr: Repr) -> Self {
        let mut facts = Facts::new(ty, repr);
        facts.provenance = Provenance::Parameter;
        ValueData::new(hint, facts)
    }
}
