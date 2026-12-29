//! Facts attached to SSA values and the contract a rewrite states about them.
//!
//! A fact is a proposition about a value that other passes may use without re-deriving it.
//! `None` (or an empty size list) means that the fact is not present; it never means the
//! negation of the proposition. A row that is present but empty is a proof that nothing in
//! that category happens, and is different from an absent row.

use std::fmt;

use smol_str::SmolStr;

use crate::ir::{RegionId, ValueId};

/// A Core-level type of a value.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Type {
    Int,
    Bool,
    Float,
    String,
    Array(Box<Type>),
    Record(Vec<Type>),
    /// A tagged sum type: one field-type vector per variant, in variant order.
    Sum(Vec<Vec<Type>>),
    /// The opaque error value carried by a `fail` edge.
    Error,
}

impl Type {
    /// Whether an array length, string length or record size can describe this value.
    pub fn is_sized(&self) -> bool {
        matches!(self, Type::String | Type::Array(_) | Type::Record(_))
    }

    /// Whether an integer range fact can describe this value.
    pub fn is_integer(&self) -> bool {
        matches!(self, Type::Int)
    }

    /// Whether a value of this type can carry a nested heap or reference value (array, string,
    /// sum payload or a record containing one). Scalar and pure inline records are values and
    /// do not refer to separate storage.
    pub fn holds_heap_reference(&self) -> bool {
        match self {
            Type::String | Type::Array(_) | Type::Sum(_) | Type::Error => true,
            Type::Record(fields) => fields.iter().any(Type::holds_heap_reference),
            Type::Int | Type::Bool | Type::Float => false,
        }
    }
}

impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Type::Int => f.write_str("Int"),
            Type::Bool => f.write_str("Bool"),
            Type::Float => f.write_str("Float"),
            Type::String => f.write_str("String"),
            Type::Array(elem) => write!(f, "Array[{elem}]"),
            Type::Record(fields) => {
                f.write_str("Record[")?;
                for (i, field) in fields.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{field}")?;
                }
                f.write_str("]")
            }
            Type::Sum(variants) => {
                f.write_str("Sum[")?;
                for (i, fields) in variants.iter().enumerate() {
                    if i > 0 {
                        f.write_str(" | ")?;
                    }
                    f.write_str("(")?;
                    for (j, field) in fields.iter().enumerate() {
                        if j > 0 {
                            f.write_str(", ")?;
                        }
                        write!(f, "{field}")?;
                    }
                    f.write_str(")")?;
                }
                f.write_str("]")
            }
            Type::Error => f.write_str("Error"),
        }
    }
}

/// The scalar representation of a value.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Scalar {
    I32,
    F64,
}

impl fmt::Display for Scalar {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Scalar::I32 => f.write_str("i32"),
            Scalar::F64 => f.write_str("f64"),
        }
    }
}

/// How a value is represented in the lowered program.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Repr {
    /// One machine scalar.
    Scalar(Scalar),
    /// A fixed number of fields held without a separate allocation.
    InlineAggregate,
    /// A single-value heap box.
    Box,
    /// A reference to a shared, reference-counted or managed object.
    Ref,
    /// A value owned by an explicit storage region.
    Region,
}

impl fmt::Display for Repr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Repr::Scalar(s) => write!(f, "Scalar({s})"),
            Repr::InlineAggregate => f.write_str("InlineAggregate"),
            Repr::Box => f.write_str("Box"),
            Repr::Ref => f.write_str("Ref"),
            Repr::Region => f.write_str("Region"),
        }
    }
}

/// The ownership relation of a value to its storage or to the references that hold it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Ownership {
    /// An owning token whose uniqueness is not claimed.
    Owned,
    /// A read-only view that owns nothing.
    Borrowed,
    /// The only owning token for the object.
    Unique,
    /// One of several owning references to the object.
    Shared,
}

/// An inclusive integer interval over the values of an `Int`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct IntRange {
    pub lo: i128,
    pub hi: i128,
}

impl IntRange {
    /// The interval `[lo, hi]`, or `None` when it is empty.
    pub fn new(lo: i128, hi: i128) -> Option<Self> {
        (lo <= hi).then_some(IntRange { lo, hi })
    }
}

/// An integer value or a length term used on the right-hand side of a size fact.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum SizeTerm {
    /// A known non-negative constant length.
    Const(u64),
    /// The length of an array, string or record value.
    Length(ValueId),
    /// An integer value used as a ghost or loop bound.
    Int(ValueId),
}

/// How the size of the value carrying the fact relates to another term.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SizeRelation {
    Equal,
    AtMost,
    AtLeast,
    LessThan,
}

/// A relationship between the size of the carrying value and `other`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct SizeFact {
    pub relation: SizeRelation,
    pub other: SizeTerm,
}

/// How the elements of an array are laid out in memory.
///
/// This is a fact on an array value. `Word` is one machine word per element (a scalar value
/// or a reference). `InlineAggregate` stores each record element's fields inline with the
/// listed field representations.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum ArrayElementLayout {
    /// One machine word per element: a scalar or a reference.
    Word,
    /// Elements are records stored inline; the vector lists each field's representation in
    /// field order.
    InlineAggregate { fields: Vec<Repr> },
}

/// An externally observable or memory-visible effect atom.
///
/// Defects are deliberately absent from this enum. They live in [`DefectKind`] and in a
/// separate row of the facts.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum EffectAtom {
    ReadMemory,
    WriteMemory,
    Allocate,
    Free,
    HostCall,
    Output,
    Suspend,
}

impl fmt::Display for EffectAtom {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let name = match self {
            EffectAtom::ReadMemory => "read-memory",
            EffectAtom::WriteMemory => "write-memory",
            EffectAtom::Allocate => "allocate",
            EffectAtom::Free => "free",
            EffectAtom::HostCall => "host-call",
            EffectAtom::Output => "output",
            EffectAtom::Suspend => "suspend",
        };
        f.write_str(name)
    }
}

/// A failure that a partial operation may raise as a defect.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum DefectKind {
    DivideByZero,
    IndexOutOfBounds,
    OwnershipViolation,
    AssertFailed,
    HostException,
    Panic,
}

impl fmt::Display for DefectKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let name = match self {
            DefectKind::DivideByZero => "divide-by-zero",
            DefectKind::IndexOutOfBounds => "index-out-of-bounds",
            DefectKind::OwnershipViolation => "ownership-violation",
            DefectKind::AssertFailed => "assert-failed",
            DefectKind::HostException => "host-exception",
            DefectKind::Panic => "panic",
        };
        f.write_str(name)
    }
}

/// An atom of a fact row.
///
/// Rows are separated fields in [`Facts`]. The verifier rejects a [`RowAtom::Defect`] in an
/// effects row and a [`RowAtom::Effect`] in a defect row, so malformed input cannot silently
/// fold one category into the other.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum RowAtom {
    Effect(EffectAtom),
    Defect(DefectKind),
}

impl fmt::Display for RowAtom {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RowAtom::Effect(atom) => write!(f, "effect {atom}"),
            RowAtom::Defect(kind) => write!(f, "defect {kind}"),
        }
    }
}

/// A set of row atoms, kept sorted and deduplicated.
///
/// The empty row is a proof that no atom of its row category occurs. An absent fact is
/// `None` in [`Facts`], which means unknown and is not the same as an empty row.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default, PartialOrd, Ord)]
pub struct Row {
    atoms: Vec<RowAtom>,
}

impl Row {
    /// An empty row.
    pub fn pure() -> Self {
        Row::default()
    }

    /// Builds a row from arbitrary atoms. The verifier checks that each row contains only
    /// atoms of its category.
    pub fn from_atoms(atoms: impl IntoIterator<Item = RowAtom>) -> Self {
        let mut atoms: Vec<RowAtom> = atoms.into_iter().collect();
        atoms.sort();
        atoms.dedup();
        Row { atoms }
    }

    /// Builds an effects row.
    pub fn effects(atoms: impl IntoIterator<Item = EffectAtom>) -> Self {
        Row::from_atoms(atoms.into_iter().map(RowAtom::Effect))
    }

    /// Builds a defects row.
    pub fn defects(atoms: impl IntoIterator<Item = DefectKind>) -> Self {
        Row::from_atoms(atoms.into_iter().map(RowAtom::Defect))
    }

    pub fn atoms(&self) -> &[RowAtom] {
        &self.atoms
    }

    pub fn is_empty(&self) -> bool {
        self.atoms.is_empty()
    }

    /// The first defect atom in the row, if any.
    pub fn first_defect(&self) -> Option<DefectKind> {
        self.atoms.iter().find_map(|atom| match atom {
            RowAtom::Defect(kind) => Some(*kind),
            RowAtom::Effect(_) => None,
        })
    }

    /// The first effect atom in the row, if any.
    pub fn first_effect(&self) -> Option<EffectAtom> {
        self.atoms.iter().find_map(|atom| match atom {
            RowAtom::Effect(atom) => Some(*atom),
            RowAtom::Defect(_) => None,
        })
    }
}

/// Where a value came from and which rules transformed it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Provenance {
    /// A function parameter or a block parameter.
    Parameter,
    /// The direct result of the defining instruction.
    Instruction,
    /// A result derived from the listed values by the named rule.
    Derived {
        rule: SmolStr,
        sources: Vec<ValueId>,
    },
}

/// The ten kinds of fact attached to a value.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum FactKind {
    Type,
    Representation,
    Ownership,
    Region,
    Range,
    Size,
    ElementLayout,
    Effects,
    Defects,
    Provenance,
}

impl FactKind {
    pub const ALL: [FactKind; 10] = [
        FactKind::Type,
        FactKind::Representation,
        FactKind::Ownership,
        FactKind::Region,
        FactKind::Range,
        FactKind::Size,
        FactKind::ElementLayout,
        FactKind::Effects,
        FactKind::Defects,
        FactKind::Provenance,
    ];

    pub fn name(self) -> &'static str {
        match self {
            FactKind::Type => "type",
            FactKind::Representation => "representation",
            FactKind::Ownership => "ownership",
            FactKind::Region => "region",
            FactKind::Range => "range",
            FactKind::Size => "size",
            FactKind::ElementLayout => "element-layout",
            FactKind::Effects => "effects",
            FactKind::Defects => "defects",
            FactKind::Provenance => "provenance",
        }
    }
}

impl fmt::Display for FactKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// One fact of a value, as a value in the rewrite-contract vocabulary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Fact {
    Type(Type),
    Representation(Repr),
    Ownership(Ownership),
    Region(RegionId),
    Range(IntRange),
    Size(Vec<SizeFact>),
    ElementLayout(ArrayElementLayout),
    Effects(Row),
    Defects(Row),
    Provenance(Provenance),
}

impl Fact {
    pub fn kind(&self) -> FactKind {
        match self {
            Fact::Type(_) => FactKind::Type,
            Fact::Representation(_) => FactKind::Representation,
            Fact::Ownership(_) => FactKind::Ownership,
            Fact::Region(_) => FactKind::Region,
            Fact::Range(_) => FactKind::Range,
            Fact::Size(_) => FactKind::Size,
            Fact::ElementLayout(_) => FactKind::ElementLayout,
            Fact::Effects(_) => FactKind::Effects,
            Fact::Defects(_) => FactKind::Defects,
            Fact::Provenance(_) => FactKind::Provenance,
        }
    }
}

/// The facts attached to one SSA value.
///
/// Type, representation and provenance are always present. The optional fields and the size
/// list are present only when a fact about the value has been established; absence means
/// unknown.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Facts {
    pub ty: Type,
    pub repr: Repr,
    pub ownership: Option<Ownership>,
    pub region: Option<RegionId>,
    pub range: Option<IntRange>,
    pub sizes: Vec<SizeFact>,
    pub element_layout: Option<ArrayElementLayout>,
    pub effects: Option<Row>,
    pub defects: Option<Row>,
    pub provenance: Provenance,
}

impl Facts {
    /// Facts with only the mandatory type, representation and provenance. The provenance
    /// defaults to [`Provenance::Instruction`]; parameters set [`Provenance::Parameter`].
    pub fn new(ty: Type, repr: Repr) -> Self {
        Facts {
            ty,
            repr,
            ownership: None,
            region: None,
            range: None,
            sizes: Vec::new(),
            element_layout: None,
            effects: None,
            defects: None,
            provenance: Provenance::Instruction,
        }
    }

    /// The fact of the given kind, if it is present.
    pub fn fact(&self, kind: FactKind) -> Option<Fact> {
        match kind {
            FactKind::Type => Some(Fact::Type(self.ty.clone())),
            FactKind::Representation => Some(Fact::Representation(self.repr)),
            FactKind::Ownership => self.ownership.map(Fact::Ownership),
            FactKind::Region => self.region.map(Fact::Region),
            FactKind::Range => self.range.map(Fact::Range),
            FactKind::Size => (!self.sizes.is_empty()).then(|| Fact::Size(self.sizes.clone())),
            FactKind::ElementLayout => self.element_layout.clone().map(Fact::ElementLayout),
            FactKind::Effects => self.effects.clone().map(Fact::Effects),
            FactKind::Defects => self.defects.clone().map(Fact::Defects),
            FactKind::Provenance => Some(Fact::Provenance(self.provenance.clone())),
        }
    }

    /// Replaces the fact of the corresponding kind.
    pub fn set(&mut self, fact: Fact) {
        match fact {
            Fact::Type(ty) => self.ty = ty,
            Fact::Representation(repr) => self.repr = repr,
            Fact::Ownership(ownership) => self.ownership = Some(ownership),
            Fact::Region(region) => self.region = Some(region),
            Fact::Range(range) => self.range = Some(range),
            Fact::Size(sizes) => self.sizes = sizes,
            Fact::ElementLayout(layout) => self.element_layout = Some(layout),
            Fact::Effects(row) => self.effects = Some(row),
            Fact::Defects(row) => self.defects = Some(row),
            Fact::Provenance(provenance) => self.provenance = provenance,
        }
    }

    /// The kinds of fact that are present on this value, in [`FactKind::ALL`] order.
    pub fn present_kinds(&self) -> Vec<FactKind> {
        FactKind::ALL
            .into_iter()
            .filter(|kind| self.fact(*kind).is_some())
            .collect()
    }
}

/// What a rewrite does to one fact kind of the replaced value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FactAction {
    /// Carry the fact unchanged to the replacement.
    Keep,
    /// Drop the fact deliberately; the reason is recorded.
    Kill { reason: SmolStr },
    /// Establish the given fact on the replacement from the listed source values.
    Derive {
        fact: Fact,
        sources: Vec<ValueId>,
        rule: SmolStr,
    },
}

/// One entry of a rewrite's fact transition.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FactTransition {
    pub kind: FactKind,
    pub action: FactAction,
}

/// The observable-semantics obligations a transformation claims to preserve.
///
/// Every field must be true for a rewrite accepted in the foundation. A transformation that cannot
/// preserve one of these must not apply; its fallback is recorded separately.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PreservedSemantics {
    pub evaluation_order: bool,
    pub effect_order_and_count: bool,
    pub defect_order: bool,
    pub float_bits: bool,
    pub with_release_order: bool,
    pub failure_edges: bool,
    pub suspension_points: bool,
}

impl PreservedSemantics {
    /// The only accepted claim in the foundation: every obligation is preserved.
    pub const ALL: PreservedSemantics = PreservedSemantics {
        evaluation_order: true,
        effect_order_and_count: true,
        defect_order: true,
        float_bits: true,
        with_release_order: true,
        failure_edges: true,
        suspension_points: true,
    };

    /// Whether every obligation is true.
    pub fn all_preserved(self) -> bool {
        self.evaluation_order
            && self.effect_order_and_count
            && self.defect_order
            && self.float_bits
            && self.with_release_order
            && self.failure_edges
            && self.suspension_points
    }

    /// The names of the obligations that are false, for an actionable verifier message.
    pub fn violated(self) -> Vec<&'static str> {
        let mut names = Vec::new();
        if !self.evaluation_order {
            names.push("evaluation_order");
        }
        if !self.effect_order_and_count {
            names.push("effect_order_and_count");
        }
        if !self.defect_order {
            names.push("defect_order");
        }
        if !self.float_bits {
            names.push("float_bits");
        }
        if !self.with_release_order {
            names.push("with_release_order");
        }
        if !self.failure_edges {
            names.push("failure_edges");
        }
        if !self.suspension_points {
            names.push("suspension_points");
        }
        names
    }
}

/// What a transformation does when it cannot prove its precondition.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Fallback {
    /// Leave the original value and instruction in place.
    KeepOriginal,
    /// Emit a runtime guard whose failing side runs the original computation.
    RuntimeGuard,
}

/// The contract a rewrite states before it replaces a value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RewriteContract {
    /// The name of the rule or proof that justifies the rewrite.
    pub rule: SmolStr,
    pub preserves: PreservedSemantics,
    /// `None` is rejected by the verifier: every rewrite states its fallback.
    pub fallback: Option<Fallback>,
    /// Keep / kill / derive entries for the facts of the replaced value.
    pub facts: Vec<FactTransition>,
}

/// The audit record left in the function by a value rewrite.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RewriteRecord {
    pub from: ValueId,
    pub to: ValueId,
    /// The facts of `from` before the rewrite, kept for the verifier's snapshot check.
    pub old_facts: Facts,
    pub contract: RewriteContract,
}
