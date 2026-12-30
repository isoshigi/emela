//! The primitive contract registry.
//!
//! Every primitive operation used by the fact-preserving IR has one entry here: its semantics,
//! its may-effects row, its may-defects row, the guards or ownership facts it requires, its
//! ownership effect (consumed arguments and result ownership), and notes for target lowering.
//!
//! The structural verifier enforces the machine-readable fields: `effects` and `defects` are
//! cross-checked against a result value's fact rows, `guards` drive the guard or fact-proof
//! checks, and `ownership` drives consumed-operand and result-ownership checks. `semantics` and
//! `lowering` are normative prose for transformations, the reference evaluator and target
//! owners; the structural verifier does not prove those statements. A resultless operation such
//! as `drop` has no value fact row to carry its effect; its registry entry, consume check and
//! evaluator count are the enforcement points.
//!
//! Effects and defects are separate fields, matching the separate `effects` and `defects`
//! rows of a value's facts. A contract that lists a defect in `defects` also states the
//! explicit guard or ownership condition that excludes it on a well-formed instruction.

use crate::facts::{DefectKind, EffectAtom, Ownership};
use crate::ir::{FloatOp, InstOp};

/// A stable identifier of a primitive contract.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ContractId {
    Alloc,
    Drop,
    ArraySize,
    ArrayGet,
    ArraySetUnique,
    ArraySetCopy,
    StringAppend,
    FloatAdd,
    FloatSub,
    FloatMul,
    FloatDiv,
    FloatCompare,
    FloatSqrt,
    FloatNeg,
    Share,
    RecordNew,
    RecordField,
    EnumNew,
    EnumTag,
    EnumField,
    OwnershipUnique,
}

/// A condition that a well-formed instruction using the contract must establish, either by a
/// dominating `Guard` terminator or, where documented, by an explicit fact proof.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum GuardKind {
    /// `0 <= index < length`. Established by a dominating guard condition or by the
    /// `ArrayGetProven` range/size fact proof. The verifier checks dominance/fallback
    /// reachability and fact containment, not the Boolean formula of a guard condition.
    Bounds,
    /// The array argument is uniquely owned. Established by a static `Unique` ownership fact
    /// or by a dominating uniqueness guard whose condition is the `OwnershipUnique` result for
    /// the same array argument.
    UniqueOwnership,
}

/// The ownership effect of a contract.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OwnershipContract {
    /// Positions of consumed arguments. A consumed argument must carry an owning ownership
    /// fact and cannot be used after the operation on any path.
    pub consumes: &'static [usize],
    /// The ownership fact required on the result, when the result owns a token.
    pub result_ownership: Option<Ownership>,
}

/// One primitive contract.
#[derive(Debug, Clone, Copy)]
pub struct ContractSpec {
    pub id: ContractId,
    /// The operation name used in diagnostics and counts.
    pub name: &'static str,
    /// The observable and numerical semantics.
    pub semantics: &'static str,
    /// Effects that may occur when the primitive is used with its guards satisfied.
    pub effects: &'static [EffectAtom],
    /// Defects the raw primitive can raise when its guard conditions are not discharged. A
    /// result value's defects row, when present, may contain only these defects (an empty row
    /// records that the guards discharged them).
    pub defects: &'static [DefectKind],
    /// Explicit conditions the instruction must establish; the verifier dispatches these
    /// checks from this list.
    pub guards: &'static [GuardKind],
    /// Ownership transfer and result ownership.
    pub ownership: OwnershipContract,
    /// Contract notes for target lowering.
    pub lowering: &'static str,
}

/// All primitive contracts, in the same order as [`ContractId`].
pub const CONTRACTS: &[ContractSpec] = &[
    ContractSpec {
        id: ContractId::Alloc,
        name: "alloc",
        semantics: "Allocates a fresh array object with a shape-specialised length and element layout, then writes its initial elements.",
        effects: &[EffectAtom::Allocate, EffectAtom::WriteMemory],
        defects: &[],
        guards: &[],
        ownership: OwnershipContract {
            consumes: &[],
            result_ownership: Some(Ownership::Unique),
        },
        lowering: "C/WASM: one allocation of the inline or word element size; JS: new array with the chosen element representation. Shape and layout come from the instruction and its facts.",
    },
    ContractSpec {
        id: ContractId::Drop,
        name: "drop",
        semantics: "Releases one owning reference token; the object is freed when its last owner is released. The token may not be used afterwards.",
        effects: &[EffectAtom::Free],
        defects: &[DefectKind::OwnershipViolation],
        guards: &[],
        ownership: OwnershipContract {
            consumes: &[0],
            result_ownership: None,
        },
        lowering: "C/WASM: release the reference count or free immediately when statically last; JS: no operation for GC-owned values. Finalizer and with-release order remain explicit observation events.",
    },
    ContractSpec {
        id: ContractId::ArraySize,
        name: "array_size",
        semantics: "Returns the number of elements of an array or string without reading its elements.",
        effects: &[],
        defects: &[],
        guards: &[],
        ownership: OwnershipContract {
            consumes: &[],
            result_ownership: None,
        },
        lowering: "C/WASM: load the length field; JS: read the length property. The result is an Int and is pure and total.",
    },
    ContractSpec {
        id: ContractId::ArrayGet,
        name: "array_get",
        semantics: "Reads one element from an array. The guarded instruction needs a dominating in-bounds guard; the proven variant needs an index range fact and an array length fact proving 0 <= index < length. For a heap-bearing result the ownership fact states whether extraction creates an owning reference (Shared, Owned or Unique) or a non-owning borrowed view of the container token (Borrowed or absent). An owning result is independent of the container token and survives its consumption or scoped-region reset; the evaluator retains one reference for it. A non-owning view is valid only while the container token is live: consuming the container with Drop or ArraySetUnique invalidates uses of the view, and the evaluator does not retain a reference for it. The verifier tracks the view lifetime through Alias, ReprConvert and branch parameters. Storing a non-owning view into a record, sum or array slot retains one owning reference to the underlying array object in that slot, so the stored value stays backed after the source container token is consumed while the stored container lives. A scoped-region container requires an owning extraction result; a non-owning result from a scoped-region container is rejected by the verifier.",
        effects: &[EffectAtom::ReadMemory],
        defects: &[DefectKind::IndexOutOfBounds],
        guards: &[GuardKind::Bounds],
        ownership: OwnershipContract {
            consumes: &[],
            result_ownership: None,
        },
        lowering: "C/WASM: checked load before the guard, raw field load after guard or fact elimination; JS: checked index read. Inline aggregate elements load their field slots in layout order.",
    },
    ContractSpec {
        id: ContractId::ArraySetUnique,
        name: "array_set",
        semantics: "Replaces one element of an array in place. The array token is consumed and returned with unique ownership; the index is checked by a dominating bounds guard and uniqueness by a static Unique fact or a dominating uniqueness guard.",
        effects: &[EffectAtom::ReadMemory, EffectAtom::WriteMemory],
        defects: &[DefectKind::IndexOutOfBounds, DefectKind::OwnershipViolation],
        guards: &[GuardKind::Bounds, GuardKind::UniqueOwnership],
        ownership: OwnershipContract {
            consumes: &[0],
            result_ownership: Some(Ownership::Unique),
        },
        lowering: "C/WASM: direct element store into the uniquely owned buffer; no copy arm. JS: direct element write when the array is proven unshared.",
    },
    ContractSpec {
        id: ContractId::ArraySetCopy,
        name: "array_set_copy",
        semantics: "Copy-on-write fallback: borrows a shared array, copies it into a fresh unique array, replaces one element in the copy and returns the copy. The original array is unchanged.",
        effects: &[
            EffectAtom::ReadMemory,
            EffectAtom::WriteMemory,
            EffectAtom::Allocate,
        ],
        defects: &[DefectKind::IndexOutOfBounds],
        guards: &[GuardKind::Bounds],
        ownership: OwnershipContract {
            consumes: &[],
            result_ownership: Some(Ownership::Unique),
        },
        lowering: "C/WASM: allocate a same-shape copy, copy elements, then store; JS: copy the array then store. This is the explicit slow arm of the uniqueness branch, never an implicit runtime path inside the unique store.",
    },
    ContractSpec {
        id: ContractId::StringAppend,
        name: "string_append",
        semantics: "Concatenates two strings and returns a fresh unique string with the bytes of the left followed by the bytes of the right.",
        effects: &[
            EffectAtom::ReadMemory,
            EffectAtom::Allocate,
            EffectAtom::WriteMemory,
        ],
        defects: &[],
        guards: &[],
        ownership: OwnershipContract {
            consumes: &[],
            result_ownership: Some(Ownership::Unique),
        },
        lowering: "C: owned append in place when the left operand is uniquely held and dead, otherwise allocate and copy; WASM: concat runtime; JS: string concatenation.",
    },
    ContractSpec {
        id: ContractId::FloatAdd,
        name: "float_add",
        semantics: "IEEE-754 binary64 addition round-to-nearest-ties-to-even with the operand order fixed; no reassociation or FMA contraction.",
        effects: &[],
        defects: &[],
        guards: &[],
        ownership: OwnershipContract {
            consumes: &[],
            result_ownership: None,
        },
        lowering: "C: binary + with -ffp-contract=off; WASM: f64.add; JS: number addition. The operation must not be reassociated or fused with a neighbouring multiply.",
    },
    ContractSpec {
        id: ContractId::FloatSub,
        name: "float_sub",
        semantics: "IEEE-754 binary64 subtraction round-to-nearest-ties-to-even with the operand order fixed; no reassociation or FMA contraction.",
        effects: &[],
        defects: &[],
        guards: &[],
        ownership: OwnershipContract {
            consumes: &[],
            result_ownership: None,
        },
        lowering: "C: binary - with -ffp-contract=off; WASM: f64.sub; JS: number subtraction. Operand order is fixed.",
    },
    ContractSpec {
        id: ContractId::FloatMul,
        name: "float_mul",
        semantics: "IEEE-754 binary64 multiplication round-to-nearest-ties-to-even; no reassociation or FMA contraction.",
        effects: &[],
        defects: &[],
        guards: &[],
        ownership: OwnershipContract {
            consumes: &[],
            result_ownership: None,
        },
        lowering: "C: binary * with -ffp-contract=off; WASM: f64.mul; JS: number multiplication. A product must be rounded before a following add.",
    },
    ContractSpec {
        id: ContractId::FloatDiv,
        name: "float_div",
        semantics: "IEEE-754 binary64 division round-to-nearest-ties-to-even; division by zero follows IEEE-754 and is not a defect.",
        effects: &[],
        defects: &[],
        guards: &[],
        ownership: OwnershipContract {
            consumes: &[],
            result_ownership: None,
        },
        lowering: "C: binary / with -ffp-contract=off; WASM: f64.div; JS: number division.",
    },
    ContractSpec {
        id: ContractId::FloatCompare,
        name: "float_compare",
        semantics: "IEEE-754 comparisons producing Bool: ordered comparisons are false for NaN, Eq is false for NaN, and Ne is true for NaN.",
        effects: &[],
        defects: &[],
        guards: &[],
        ownership: OwnershipContract {
            consumes: &[],
            result_ownership: None,
        },
        lowering: "C: comparisons with NaN handled by IEEE semantics; WASM: f64 comparisons; JS: number comparisons.",
    },
    ContractSpec {
        id: ContractId::FloatSqrt,
        name: "float_sqrt",
        semantics: "Pure external square root with IEEE-754 binary64 semantics; negative inputs yield NaN and -0.0 yields -0.0.",
        effects: &[],
        defects: &[],
        guards: &[],
        ownership: OwnershipContract {
            consumes: &[],
            result_ownership: None,
        },
        lowering: "C: libm sqrt; WASM: f64.sqrt instruction; JS: Math.sqrt. The function is pure: it adds no observable effect and no defect.",
    },
    ContractSpec {
        id: ContractId::RecordNew,
        name: "record_new",
        semantics: "Constructs a record value from its fields in field order. The result representation selects inline storage or a boxed/reference aggregate.",
        effects: &[],
        defects: &[],
        guards: &[],
        ownership: OwnershipContract {
            consumes: &[],
            result_ownership: None,
        },
        lowering: "C: struct literal or boxed aggregate; WASM: flattened locals/parameters for InlineAggregate; JS: object or array fields. Inline field layout is explicit in the type and facts.",
    },
    ContractSpec {
        id: ContractId::RecordField,
        name: "record_field",
        semantics: "Reads one field of a record value in field order. For a heap-bearing result the ownership fact states whether extraction creates an owning reference (Shared, Owned or Unique) or a non-owning borrowed view of the container token (Borrowed or absent). An owning result is independent of the container token and survives its consumption or scoped-region reset; the evaluator retains one reference for it. A non-owning view is valid only while the container token is live: consuming the container with Drop or ArraySetUnique invalidates uses of the view, and the evaluator does not retain a reference for it. The verifier tracks the view lifetime through Alias, ReprConvert and branch parameters. Storing a non-owning view into a record, sum or array slot retains one owning reference to the underlying array object in that slot, so the stored value stays backed after the source container token is consumed while the stored container lives. A scoped-region container requires an owning extraction result; a non-owning result from a scoped-region container is rejected by the verifier.",
        effects: &[],
        defects: &[],
        guards: &[],
        ownership: OwnershipContract {
            consumes: &[],
            result_ownership: None,
        },
        lowering: "C: field access; WASM: local selection or box load; JS: field access at the fixed index.",
    },
    ContractSpec {
        id: ContractId::FloatNeg,
        name: "float_neg",
        semantics: "IEEE-754 binary64 sign-bit negation; preserves NaN payload bits and the sign of zero.",
        effects: &[],
        defects: &[],
        guards: &[],
        ownership: OwnershipContract {
            consumes: &[],
            result_ownership: None,
        },
        lowering: "C/WASM/JS: flip the sign bit without arithmetic reassociation.",
    },
    ContractSpec {
        id: ContractId::Share,
        name: "share",
        semantics: "Creates another owning reference token to the same array and increments its owner count. The source must carry an owning ownership fact (Owned, Unique or Shared) and keeps its token; the result owns a Shared token and preserves the source type, representation, element layout and size facts; no element is copied.",
        effects: &[],
        defects: &[],
        guards: &[],
        ownership: OwnershipContract {
            consumes: &[],
            result_ownership: Some(Ownership::Shared),
        },
        lowering: "C/WASM: increment the array reference count; JS: no operation for a GC-owned array.",
    },
    ContractSpec {
        id: ContractId::EnumNew,
        name: "enum_new",
        semantics: "Constructs a value of a sum type at the given variant from its field values in field order.",
        effects: &[],
        defects: &[],
        guards: &[],
        ownership: OwnershipContract {
            consumes: &[],
            result_ownership: None,
        },
        lowering: "C: tagged union or tag word plus payload; WASM: tag plus flattened payload; JS: tagged object or array.",
    },
    ContractSpec {
        id: ContractId::EnumTag,
        name: "enum_tag",
        semantics: "Returns the variant index of a sum value as an Int.",
        effects: &[],
        defects: &[],
        guards: &[],
        ownership: OwnershipContract {
            consumes: &[],
            result_ownership: None,
        },
        lowering: "C/WASM: load the tag word; JS: read the tag field.",
    },
    ContractSpec {
        id: ContractId::EnumField,
        name: "enum_field",
        semantics: "Extracts field index of the given variant from a sum value. The caller reaches this instruction only on paths where the variant matched. For a heap-bearing result the ownership fact states whether extraction creates an owning reference (Shared, Owned or Unique) or a non-owning borrowed view of the container token (Borrowed or absent). An owning result is independent of the container token and survives its consumption or scoped-region reset; the evaluator retains one reference for it. A non-owning view is valid only while the container token is live: consuming the container with Drop or ArraySetUnique invalidates uses of the view, and the evaluator does not retain a reference for it. The verifier tracks the view lifetime through Alias, ReprConvert and branch parameters. Storing a non-owning view into a record, sum or array slot retains one owning reference to the underlying array object in that slot, so the stored value stays backed after the source container token is consumed while the stored container lives. A scoped-region container requires an owning extraction result; a non-owning result from a scoped-region container is rejected by the verifier.",
        effects: &[],
        defects: &[],
        guards: &[],
        ownership: OwnershipContract {
            consumes: &[],
            result_ownership: None,
        },
        lowering: "C/WASM: load the payload slot for the variant field; JS: read the payload field.",
    },
    ContractSpec {
        id: ContractId::OwnershipUnique,
        name: "ownership_unique",
        semantics: "Returns whether the array has exactly one owning reference at run time. It is a pure ownership probe used to make the COW branch explicit.",
        effects: &[],
        defects: &[],
        guards: &[],
        ownership: OwnershipContract {
            consumes: &[],
            result_ownership: None,
        },
        lowering: "C/WASM: test the reference count equals one; JS: test the runtime ownership/linearity flag. The branch on the result is explicit control flow.",
    },
];

/// The contract entry for `id`.
pub fn contract(id: ContractId) -> &'static ContractSpec {
    CONTRACTS
        .iter()
        .find(|spec| spec.id == id)
        .expect("every ContractId has a registry entry")
}

/// The contract of an instruction, when its operation has one.
pub fn contract_for_op(op: &InstOp) -> Option<ContractId> {
    Some(match op {
        InstOp::FloatBinary { op, .. } => match op {
            FloatOp::Add => ContractId::FloatAdd,
            FloatOp::Sub => ContractId::FloatSub,
            FloatOp::Mul => ContractId::FloatMul,
            FloatOp::Div => ContractId::FloatDiv,
            FloatOp::Eq | FloatOp::Ne | FloatOp::Lt | FloatOp::Le | FloatOp::Gt | FloatOp::Ge => {
                ContractId::FloatCompare
            }
        },
        InstOp::Sqrt { .. } => ContractId::FloatSqrt,
        InstOp::ArrayLen { .. } => ContractId::ArraySize,
        InstOp::ArrayGet { .. } | InstOp::ArrayGetProven { .. } => ContractId::ArrayGet,
        InstOp::ArraySetUnique { .. } => ContractId::ArraySetUnique,
        InstOp::ArraySetCopy { .. } => ContractId::ArraySetCopy,
        InstOp::ArrayRepeat { .. } | InstOp::ArrayFromList { .. } => ContractId::Alloc,
        InstOp::FloatNeg { .. } => ContractId::FloatNeg,
        InstOp::Share { .. } => ContractId::Share,
        InstOp::RecordNew { .. } => ContractId::RecordNew,
        InstOp::RecordGet { .. } => ContractId::RecordField,
        InstOp::EnumNew { .. } => ContractId::EnumNew,
        InstOp::EnumTag { .. } => ContractId::EnumTag,
        InstOp::EnumField { .. } => ContractId::EnumField,
        InstOp::OwnershipUnique { .. } => ContractId::OwnershipUnique,
        InstOp::StringAppend { .. } => ContractId::StringAppend,
        InstOp::Drop { .. } => ContractId::Drop,
        InstOp::Const(_)
        | InstOp::Binary { .. }
        | InstOp::Unary { .. }
        | InstOp::Alias { .. }
        | InstOp::RegionReset { .. }
        | InstOp::DirectCall { .. }
        | InstOp::ReprConvert { .. }
        | InstOp::Move { .. }
        | InstOp::CopyValue { .. }
        | InstOp::Observe(_) => return None,
    })
}
