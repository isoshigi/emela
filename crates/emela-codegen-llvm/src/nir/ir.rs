//! The NIR data types and a small builder.

/// A machine-level ABI type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Ty {
    /// 32-bit integer (Emela Int, Bool, enum tags, `em_word` parts).
    I32,
    /// 64-bit integer (Emela Int64, `size_t`, raw 64-bit word).
    I64,
    /// IEEE 754 double (Emela Float).
    F64,
    /// A pointer to a heap object, static data, function or C host value.
    Ptr,
    /// No value. Allowed only as a function result.
    Void,
    /// `{ uint8_t *data; size_t len; }` (`em_bytes`), returned in two integer registers on
    /// x86-64 SysV. Allowed only as a function result.
    Pair,
    /// A by-value aggregate: [`Module::aggs`] holds its scalar leaves in field order.
    /// Each leaf occupies one 8-byte slot when the value is boxed at a runtime boundary.
    Agg(AggId),
}

/// An index into [`Module::aggs`].
pub type AggId = u32;

/// The by-value layout of a record or tuple: its scalar leaves, in field order.
///
/// A nested record or tuple expands in place, so the leaves are the slots a box of the value
/// has (`I32` occupies one 8-byte slot, with the high four bytes zero). A value of this type
/// is held as one scalar SSA value per leaf in locals, parameters and results; it is boxed
/// only where the runtime ABI needs a heap reference.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Agg {
    /// The record, tuple or variant name (for box descriptors and dumps).
    pub name: String,
    /// The flattened scalar leaves.
    pub leaves: Vec<Scalar>,
    /// The leaf span `[start, start + len)` of each field in field-definition order.
    pub fields: Vec<FieldSpan>,
}

/// The leaf range of one field of an [`Agg`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FieldSpan {
    pub start: usize,
    pub len: usize,
}

impl Agg {
    pub fn slots(&self) -> usize {
        self.leaves.len()
    }

    pub fn field(&self, index: usize) -> FieldSpan {
        self.fields[index]
    }
}

impl Ty {
    pub fn is_value(self) -> bool {
        !matches!(self, Ty::Void | Ty::Pair)
    }

    pub fn name(self) -> &'static str {
        match self {
            Ty::I32 => "i32",
            Ty::I64 => "i64",
            Ty::F64 => "f64",
            Ty::Ptr => "ptr",
            Ty::Void => "void",
            Ty::Pair => "pair",
            Ty::Agg(_) => "agg",
        }
    }
}

/// The scalar types that may appear in arithmetic, comparison, load and store.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Scalar {
    I32,
    I64,
    F64,
    Ptr,
}

impl From<Scalar> for Ty {
    fn from(s: Scalar) -> Self {
        match s {
            Scalar::I32 => Ty::I32,
            Scalar::I64 => Ty::I64,
            Scalar::F64 => Ty::F64,
            Scalar::Ptr => Ty::Ptr,
        }
    }
}

impl Scalar {
    pub fn ty(self) -> Ty {
        Ty::from(self)
    }

    pub fn name(self) -> &'static str {
        self.ty().name()
    }

    pub fn is_int(self) -> bool {
        matches!(self, Scalar::I32 | Scalar::I64 | Scalar::Ptr)
    }

    pub fn is_float(self) -> bool {
        matches!(self, Scalar::F64)
    }
}

/// A function signature in the C ABI.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Sig {
    pub params: Vec<Ty>,
    pub ret: Ty,
}

impl Sig {
    pub fn new(params: impl IntoIterator<Item = Ty>, ret: Ty) -> Self {
        Sig {
            params: params.into_iter().collect(),
            ret,
        }
    }

    /// The number of values a `return` of this signature carries.
    pub fn ret_count(&self) -> usize {
        match self.ret {
            Ty::Void => 0,
            Ty::Pair => 2,
            _ => 1,
        }
    }
}

/// A constant operand.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Const {
    I32(i32),
    I64(i64),
    /// The IEEE 754 bit pattern, so `-0.0` and NaNs are preserved exactly.
    F64Bits(u64),
}

impl From<LocalId> for Value {
    fn from(l: LocalId) -> Self {
        Value::Local(l)
    }
}

impl Const {
    pub fn ty(self) -> Ty {
        match self {
            Const::I32(_) => Ty::I32,
            Const::I64(_) => Ty::I64,
            Const::F64Bits(_) => Ty::F64,
        }
    }
}

/// An operand of an instruction.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Value {
    /// An SSA value: a function parameter, or the unique result of an instruction.
    Local(LocalId),
    Const(Const),
    /// The null pointer (`NULL`).
    Null,
    /// The address of a [`DataObject`] of this module.
    Data(DataId),
    /// The address of a [`Function`] of this module.
    Func(FuncId),
    /// The address of an [`Extern`] of this module.
    Extern(ExternId),
}

/// An index into [`Function::locals`].
pub type LocalId = u32;
/// An index into [`Function::blocks`].
pub type BlockId = u32;
/// An index into [`Module::functions`].
pub type FuncId = u32;
/// An index into [`Module::data`].
pub type DataId = u32;
/// An index into [`Module::externs`].
pub type ExternId = u32;

/// Integer and pointer binary operations. Integer operations wrap; division and remainder are
/// defined by the runtime wrappers (Emela's defect on zero is checked before the operation in
/// LIR, and `INT_MIN / -1` wraps). Comparisons are separate ([`CmpOp`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum IntBinOp {
    Add,
    Sub,
    Mul,
    /// Signed division (truncating toward zero).
    SDiv,
    /// Signed remainder.
    SRem,
    /// Unsigned division (the operands' bits are interpreted as unsigned).
    UDiv,
    /// Unsigned remainder.
    URem,
    BitAnd,
    BitOr,
    BitXor,
    /// Shift left by `b` (low 6/5 bits of `b` on x86-64).
    Shl,
    /// Arithmetic (signed) shift right.
    Shr,
    /// Logical (unsigned) shift right.
    UShr,
}

/// Floating-point binary operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum F64BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}

/// Unary operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum UnOp {
    /// Two's-complement negation (integers) or sign flip (floats).
    Neg,
    /// Bitwise complement (integers).
    BitNot,
    /// Logical negation, returning 0 or 1.
    LogNot,
}

/// Comparison operations, producing an `I32` (0 or 1).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CmpOp {
    Eq,
    Ne,
    /// Signed less than.
    Lt,
    /// Signed less than or equal.
    Le,
    /// Signed greater than.
    Gt,
    /// Signed greater than or equal.
    Ge,
    /// Unsigned less than.
    Ult,
    /// Unsigned less than or equal.
    Ule,
    /// Unsigned greater than.
    Ugt,
    /// Unsigned greater than or equal.
    Uge,
    /// Ordered less than (floats).
    Flt,
    /// Ordered less than or equal (floats).
    Fle,
    /// Ordered greater than (floats).
    Fgt,
    /// Ordered greater than or equal (floats).
    Fge,
}

/// Where a [`Inst::Call`] goes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Callee {
    Direct(FuncId),
    Extern(ExternId),
    /// The value is a pointer to a C-ABI function (a closure's `em_fnptr`).
    Indirect(Value),
}

/// A non-terminating instruction. Every instruction defines zero, one or two SSA values.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Inst {
    /// Every instruction carries its own destination(s). An instruction with no result has an
    /// empty `dst`, and every destination is defined by exactly one instruction in the function.
    Assign { dst: Vec<LocalId>, op: Op },
}

/// The operation of [`Inst::Assign`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Op {
    Const(Const),
    Null,
    AddrOfData(DataId),
    AddrOfFunc(FuncId),
    AddrOfExtern(ExternId),
    /// A block-start phi: one incoming value per predecessor block. Phis precede every other
    /// instruction in their block and are the only way a value can depend on the incoming edge.
    Phi(Vec<(BlockId, Value)>),
    /// Copy (including scalar-to-pointer bit casts of the same width only where the verifier
    /// allows; use [`Op::Convert`] for explicit conversions).
    Copy(Value),
    /// Selects `then_` when `cond` (an `I32`) is nonzero, `else_` otherwise. Both arms have the
    /// same type. Does not evaluate the unselected arm's side effects (there are none: arms are
    /// SSA values).
    Select {
        cond: Value,
        then_: Value,
        else_: Value,
    },
    /// Zero-extend or truncate an integer to the destination's width.
    Convert {
        value: Value,
        to: Scalar,
    },
    /// Reinterpret a 64-bit integer as a double, or a double as a double's bits (bitcast).
    Bitcast {
        value: Value,
        to: Scalar,
    },
    /// A zero-initialised by-value aggregate: one zero scalar per leaf of `id`.
    /// SSA construction uses it for an aggregate local that can be read before its first store.
    AggZero(AggId),
    /// Builds a by-value aggregate from its scalar leaves, in field order.
    Agg(Vec<Value>),
    /// Reads one scalar leaf of a by-value aggregate.
    AggGet {
        base: Value,
        index: u32,
    },
    /// Adds a signed 64-bit byte offset to a pointer, producing a pointer.
    PtrAdd {
        base: Value,
        offset: Value,
    },
    IntBin {
        op: IntBinOp,
        ty: Scalar,
        a: Value,
        b: Value,
    },
    F64Bin {
        op: F64BinOp,
        a: Value,
        b: Value,
    },
    Un {
        op: UnOp,
        ty: Scalar,
        a: Value,
    },
    Cmp {
        op: CmpOp,
        ty: Scalar,
        a: Value,
        b: Value,
    },
    Load {
        ty: Scalar,
        base: Value,
        /// Byte offset from `base`.
        offset: i64,
    },
    Store {
        ty: Scalar,
        base: Value,
        offset: i64,
        value: Value,
    },
    Call {
        callee: Callee,
        sig: Sig,
        args: Vec<Value>,
    },
}

/// How a basic block ends.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Term {
    Br(BlockId),
    BrIf {
        cond: Value,
        then_: BlockId,
        else_: BlockId,
    },
    /// A switch over an `I32` or `I64` value. Cases must be distinct.
    Switch {
        on: Value,
        ty: Scalar,
        cases: Vec<(i64, BlockId)>,
        default: BlockId,
    },
    /// The values returned, matching the function's signature.
    Return(Vec<Value>),
    Unreachable,
}

/// A basic block: its instructions, then exactly one terminator.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Block {
    pub insts: Vec<Inst>,
    pub term: Term,
}

/// Whether a symbol has external (ELF global) linkage.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Linkage {
    Internal,
    External,
}

/// A function in the NIR module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Function {
    pub name: String,
    pub linkage: Linkage,
    pub sig: Sig,
    /// The types of the function's SSA values. Parameters are locals `0..sig.params.len()`;
    /// every other local is defined exactly once by an instruction and dominates all its uses.
    pub locals: Vec<Ty>,
    pub entry: BlockId,
    pub blocks: Vec<Block>,
}

impl Function {
    /// The type of local `l`.
    pub fn local_ty(&self, l: LocalId) -> Option<Ty> {
        self.locals.get(l as usize).copied()
    }

    /// Allocates a new local of type `ty`.
    pub fn add_local(&mut self, ty: Ty) -> LocalId {
        let l = self.locals.len() as LocalId;
        self.locals.push(ty);
        l
    }

    pub fn param(&self, i: usize) -> LocalId {
        i as LocalId
    }
}

/// A relocation in a [`DataObject`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Reloc {
    /// Byte offset within [`DataObject::bytes`] of the 8-byte pointer to write.
    pub offset: u32,
    /// The symbol whose address is written.
    pub target: Symbol,
    /// Added to the symbol's address (normally 0).
    pub addend: i64,
}

/// A symbol defined by or referenced from the module.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Symbol {
    Data(DataId),
    Func(FuncId),
    Extern(ExternId),
}

/// A statically initialised object in the ELF object file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DataObject {
    pub name: String,
    pub linkage: Linkage,
    /// The byte alignment (a power of two, at least 1).
    pub align: u32,
    /// Whether the object is immutable (`constant` in LLVM IR). Mutable globals such as
    /// `em_const` cells, export slots and `em_sched` stay non-constant.
    pub constant: bool,
    /// The initial bytes, with zeros at every relocation site.
    pub bytes: Vec<u8>,
    pub relocs: Vec<Reloc>,
}

/// An external C-ABI function declared by the module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Extern {
    pub name: String,
    pub sig: Sig,
}

/// A complete NIR module: one ELF object file.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Module {
    pub functions: Vec<Function>,
    pub data: Vec<DataObject>,
    pub externs: Vec<Extern>,
    /// The by-value aggregate layouts used by this module.
    pub aggs: Vec<Agg>,
}

impl Module {
    /// Adds a function and returns its index.
    pub fn add_function(&mut self, f: Function) -> FuncId {
        let i = self.functions.len() as FuncId;
        self.functions.push(f);
        i
    }

    /// Adds a by-value aggregate layout and returns its index.
    pub fn add_agg(&mut self, agg: Agg) -> AggId {
        let i = self.aggs.len() as AggId;
        self.aggs.push(agg);
        i
    }

    /// The leaves of `ty`, for an aggregate type.
    pub fn agg_leaves(&self, ty: Ty) -> &[Scalar] {
        match ty {
            Ty::Agg(id) => &self.aggs[id as usize].leaves,
            _ => &[],
        }
    }

    /// Adds a data object and returns its index.
    pub fn add_data(&mut self, d: DataObject) -> DataId {
        let i = self.data.len() as DataId;
        self.data.push(d);
        i
    }

    /// Declares an external function (deduplicated by name) and returns its index.
    pub fn declare_extern(&mut self, name: &str, sig: Sig) -> ExternId {
        if let Some(i) = self.externs.iter().position(|e| e.name == name) {
            assert_eq!(self.externs[i].sig, sig, "conflicting extern `{name}`");
            return i as ExternId;
        }
        let i = self.externs.len() as ExternId;
        self.externs.push(Extern {
            name: name.to_owned(),
            sig,
        });
        i
    }
}

/// A helper that builds one [`Function`] by appending instructions to blocks.
#[derive(Debug)]
pub struct FunctionBuilder {
    pub func: Function,
    current: BlockId,
    terminated: bool,
}

impl FunctionBuilder {
    pub fn new(name: impl Into<String>, linkage: Linkage, sig: Sig) -> Self {
        let mut func = Function {
            name: name.into(),
            linkage,
            sig: sig.clone(),
            locals: Vec::new(),
            entry: 0,
            blocks: Vec::new(),
        };
        for &ty in &sig.params {
            func.add_local(ty);
        }
        let current = func.blocks.len() as BlockId;
        func.blocks.push(Block {
            insts: Vec::new(),
            term: Term::Unreachable,
        });
        FunctionBuilder {
            func,
            current,
            terminated: false,
        }
    }

    pub fn local(&mut self, ty: Ty) -> LocalId {
        self.func.add_local(ty)
    }

    pub fn param(&self, i: usize) -> LocalId {
        self.func.param(i)
    }

    /// Allocates a new basic block without changing the current block. The first block of a
    /// function (created in [`FunctionBuilder::new`]) is its entry.
    pub fn block(&mut self) -> BlockId {
        let b = self.func.blocks.len() as BlockId;
        self.func.blocks.push(Block {
            insts: Vec::new(),
            term: Term::Unreachable,
        });
        b
    }

    /// Allocates a new basic block and makes it current.
    pub fn start_block(&mut self) -> BlockId {
        let b = self.block();
        self.current = b;
        b
    }

    /// Switches the current block (for emitting into a previously created block).
    pub fn at(&mut self, b: BlockId) {
        self.current = b;
        self.terminated = false;
    }

    /// Whether the current block already has a terminator.
    pub fn is_terminated(&self) -> bool {
        self.terminated
    }

    pub fn current(&self) -> BlockId {
        self.current
    }

    /// Appends an operation with zero, one or two results.
    pub fn op(&mut self, dst: Vec<LocalId>, op: Op) {
        self.func.blocks[self.current as usize]
            .insts
            .push(Inst::Assign { dst, op });
    }

    /// Appends an operation with one result and returns its local.
    pub fn ins(&mut self, ty: Ty, op: Op) -> LocalId {
        let dst = self.local(ty);
        self.op(vec![dst], op);
        dst
    }

    pub fn const_(&mut self, c: Const) -> LocalId {
        self.ins(c.ty(), Op::Const(c))
    }

    pub fn i32(&mut self, n: i32) -> LocalId {
        self.const_(Const::I32(n))
    }

    pub fn i64(&mut self, n: i64) -> LocalId {
        self.const_(Const::I64(n))
    }

    pub fn f64(&mut self, bits: u64) -> LocalId {
        self.const_(Const::F64Bits(bits))
    }

    pub fn null(&mut self) -> LocalId {
        self.ins(Ty::Ptr, Op::Null)
    }

    pub fn data(&mut self, d: DataId) -> LocalId {
        self.ins(Ty::Ptr, Op::AddrOfData(d))
    }

    pub fn func(&mut self, f: FuncId) -> LocalId {
        self.ins(Ty::Ptr, Op::AddrOfFunc(f))
    }

    /// Inserts a phi at the start of the current block, after any existing phis.
    pub fn phi(&mut self, ty: Ty, incoming: Vec<(BlockId, Value)>) -> LocalId {
        let dst = self.local(ty);
        let insts = &mut self.func.blocks[self.current as usize].insts;
        let pos = insts
            .iter()
            .take_while(|i| matches!(**i, Inst::Assign { op: Op::Phi(_), .. }))
            .count();
        insts.insert(
            pos,
            Inst::Assign {
                dst: vec![dst],
                op: Op::Phi(incoming),
            },
        );
        dst
    }

    pub fn copy(&mut self, ty: Ty, value: impl Into<Value>) -> LocalId {
        self.ins(ty, Op::Copy(value.into()))
    }

    pub fn agg(&mut self, id: AggId, leaves: Vec<Value>) -> LocalId {
        self.ins(Ty::Agg(id), Op::Agg(leaves))
    }

    pub fn agg_get(&mut self, ty: Ty, base: impl Into<Value>, index: u32) -> LocalId {
        self.ins(
            ty,
            Op::AggGet {
                base: base.into(),
                index,
            },
        )
    }

    pub fn select(
        &mut self,
        cond: impl Into<Value>,
        then_: impl Into<Value>,
        else_: impl Into<Value>,
    ) -> LocalId {
        let cond = cond.into();
        let then_ = then_.into();
        let else_ = else_.into();
        let ty = match then_ {
            Value::Local(l) => self.func.local_ty(l).expect("select arm has a type"),
            Value::Const(c) => c.ty(),
            _ => Ty::Ptr,
        };
        self.ins(ty, Op::Select { cond, then_, else_ })
    }

    pub fn convert(&mut self, to: Scalar, value: impl Into<Value>) -> LocalId {
        self.ins(
            to.ty(),
            Op::Convert {
                value: value.into(),
                to,
            },
        )
    }

    pub fn bitcast(&mut self, to: Scalar, value: impl Into<Value>) -> LocalId {
        self.ins(
            to.ty(),
            Op::Bitcast {
                value: value.into(),
                to,
            },
        )
    }

    pub fn ptr_add(&mut self, base: impl Into<Value>, offset: impl Into<Value>) -> LocalId {
        self.ins(
            Ty::Ptr,
            Op::PtrAdd {
                base: base.into(),
                offset: offset.into(),
            },
        )
    }

    pub fn int_bin(
        &mut self,
        op: IntBinOp,
        ty: Scalar,
        a: impl Into<Value>,
        b: impl Into<Value>,
    ) -> LocalId {
        // Pointer arithmetic and comparisons are widened to i64 by the caller when needed.
        self.ins(
            ty.ty(),
            Op::IntBin {
                op,
                ty,
                a: a.into(),
                b: b.into(),
            },
        )
    }

    pub fn f64_bin(&mut self, op: F64BinOp, a: impl Into<Value>, b: impl Into<Value>) -> LocalId {
        self.ins(
            Ty::F64,
            Op::F64Bin {
                op,
                a: a.into(),
                b: b.into(),
            },
        )
    }

    pub fn un(&mut self, op: UnOp, ty: Scalar, a: impl Into<Value>) -> LocalId {
        let result_ty = match op {
            UnOp::LogNot => Ty::I32,
            _ => ty.ty(),
        };
        self.ins(
            result_ty,
            Op::Un {
                op,
                ty,
                a: a.into(),
            },
        )
    }

    pub fn cmp(
        &mut self,
        op: CmpOp,
        ty: Scalar,
        a: impl Into<Value>,
        b: impl Into<Value>,
    ) -> LocalId {
        self.ins(
            Ty::I32,
            Op::Cmp {
                op,
                ty,
                a: a.into(),
                b: b.into(),
            },
        )
    }

    pub fn load(&mut self, ty: Scalar, base: impl Into<Value>, offset: i64) -> LocalId {
        self.ins(
            ty.ty(),
            Op::Load {
                ty,
                base: base.into(),
                offset,
            },
        )
    }

    pub fn store(
        &mut self,
        ty: Scalar,
        base: impl Into<Value>,
        offset: i64,
        value: impl Into<Value>,
    ) {
        self.op(
            Vec::new(),
            Op::Store {
                ty,
                base: base.into(),
                offset,
                value: value.into(),
            },
        );
    }

    /// Calls a function, extern or function pointer. `dst` length matches `sig.ret_count()`.
    pub fn call(&mut self, dst: Vec<LocalId>, callee: Callee, sig: Sig, args: Vec<Value>) {
        self.op(dst, Op::Call { callee, sig, args });
    }

    pub fn term(&mut self, term: Term) {
        self.func.blocks[self.current as usize].term = term;
        self.terminated = true;
    }

    pub fn br(&mut self, target: BlockId) {
        self.term(Term::Br(target));
    }

    pub fn br_if(&mut self, cond: Value, then_: BlockId, else_: BlockId) {
        self.term(Term::BrIf { cond, then_, else_ });
    }

    pub fn switch(&mut self, on: Value, ty: Scalar, cases: Vec<(i64, BlockId)>, default: BlockId) {
        self.term(Term::Switch {
            on,
            ty,
            cases,
            default,
        });
    }

    pub fn ret(&mut self, values: Vec<Value>) {
        self.term(Term::Return(values));
    }

    pub fn unreachable(&mut self) {
        self.term(Term::Unreachable);
    }

    pub fn finish(self) -> Function {
        self.func
    }
}

/// Builds a [`DataObject`] of 8-byte slots with relocations at some slots.
#[derive(Debug)]
pub struct DataBuilder {
    pub name: String,
    pub linkage: Linkage,
    pub align: u32,
    pub constant: bool,
    bytes: Vec<u8>,
    relocs: Vec<Reloc>,
}

impl DataBuilder {
    pub fn new(name: impl Into<String>, linkage: Linkage, align: u32) -> Self {
        assert!(align.is_power_of_two() && align >= 1);
        DataBuilder {
            name: name.into(),
            linkage,
            align,
            constant: false,
            bytes: Vec::new(),
            relocs: Vec::new(),
        }
    }

    /// Appends 8 bytes holding `n` (little-endian).
    pub fn word(&mut self, n: i64) {
        self.bytes.extend_from_slice(&n.to_le_bytes());
    }

    /// Appends 4 bytes holding `n` (little-endian).
    pub fn i32(&mut self, n: i32) {
        self.bytes.extend_from_slice(&n.to_le_bytes());
    }

    /// Appends 1 byte.
    pub fn u8(&mut self, n: u8) {
        self.bytes.push(n);
    }

    /// Appends raw bytes.
    pub fn raw(&mut self, bytes: &[u8]) {
        self.bytes.extend_from_slice(bytes);
    }

    /// Pads to `align` with zeros.
    pub fn pad_to(&mut self, align: usize) {
        while self.bytes.len() % align != 0 {
            self.bytes.push(0);
        }
    }

    /// Appends an 8-byte relocation to `target` + `addend`.
    pub fn reloc8(&mut self, target: Symbol, addend: i64) {
        self.pad_to(8);
        let offset = self.bytes.len() as u32;
        self.bytes.extend_from_slice(&[0; 8]);
        self.relocs.push(Reloc {
            offset,
            target,
            addend,
        });
    }

    /// Appends an 8-byte relocation to `target` if `Some`, or an 8-byte integer `otherwise`.
    pub fn opt_reloc8(&mut self, target: Option<Symbol>, otherwise: i64) {
        match target {
            Some(t) => self.reloc8(t, 0),
            None => self.word(otherwise),
        }
    }

    /// Marks the object immutable in the emitted ELF file.
    pub fn set_constant(&mut self) {
        self.constant = true;
    }

    /// The current byte length.
    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    pub fn finish(self) -> DataObject {
        DataObject {
            name: self.name,
            linkage: self.linkage,
            align: self.align,
            constant: self.constant,
            bytes: self.bytes,
            relocs: self.relocs,
        }
    }
}
