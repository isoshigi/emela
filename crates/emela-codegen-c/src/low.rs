//! Explicit C emission for verified materialised fact-preserving Low SSA.
//!
//! This module is a separate backend path from the default Heap IR C emitter in this crate. It
//! consumes [`MaterializedFunction`] and [`MaterializedModule`] values produced by
//! `emela_ir::plan::materialize`, checks them with the Low SSA verifiers, and emits deterministic
//! C11 source that links with the minimal Low SSA runtime shim in `emela_low_runtime.{h,c}`.
//! The existing `compile` pipeline never calls this module and its observable output is
//! unchanged; see `docs/ir-fact-preserving-low-ssa-c.md` for the contract, layout, supported
//! subset and limitations.
//!
//! The C value model is deliberately type-directed:
//!
//! - Int/Bool use `int32_t` with wrapping arithmetic; Float uses `double` with strict IEEE-754
//!   operations (the repo's `-ffp-contract=off` and no fast-math flags are required).
//! - String, Record, Sum and Error are C values (a string view or generated structs). Record and
//!   Sum values are held by value; their fields use the C value type of the field type.
//! - Array is a pointer to the runtime `em_low_array` object. Element layout is explicit: an
//!   `InlineAggregate` array stores record structs inline, while a `Word` array stores scalar
//!   values or one pointer/reference cell per element (heap-bearing record/sum/string elements
//!   are boxed in that cell). Allocation records the element size and layout mode without
//!   validating them; the runtime checks them on checked get, unique set, copy and recursive
//!   export-liveness paths and reports a defined error instead of using a layout mismatch as
//!   undefined behaviour.
//! - Representation conversion instructions (`ReprConvert`) preserve the runtime value, apply
//!   the explicit region tag when the result facts carry a region, and are validated by the Low
//!   SSA verifier. The explicit conversion keeps the representation choice visible in IR; this
//!   C backend does not reorder or elide the conversion node.
//! - `Observe` records the observation event in order and performs no host callback or finalizer
//!   code: finalizer/`with` release ordering is represented by the event and explicit `Drop`
//!   order, matching the reference evaluator rather than inventing callback semantics. Order
//!   tokens are stored and printed as full `uint32_t` values, with a separate presence flag for
//!   an absent defect order.
//! - `Return` and `DirectCall` arguments perform recursive export liveness checks through record
//!   and sum fields and array elements in both inline and boxed element layouts. `DirectCall`
//!   implements the shared-heap call contract: `Value` is heap-free by value, `Borrowed`/`Region`
//!   are read-only views, `Unique` transfers ownership, and `ReferenceCounted`/`Deopt` deep-copy
//!   heap arguments with generated copy helpers. `DirectCall` also guards the shared context call
//!   depth at `EM_LOW_MAX_CALL_DEPTH` with the reference evaluator's invalid-program outcome. See
//!   `docs/ir-fact-preserving-plan-pipeline.md`.

use std::fmt;

use emela_ir::eval::EvalValue;
use emela_ir::facts::{ArrayElementLayout, DefectKind, EffectAtom, Ownership, Repr, Scalar, Type};
use emela_ir::ir::{
    BinaryOp, BlockId, Const, DefectMessage, EventKind, FloatOp, Function, InstOp, Instruction,
    RegionId, RegionKind, Terminator, UnaryOp, ValueId,
};
use emela_ir::plan::{
    MaterializedFunction, MaterializedModule, loop_body_blocks, verify_materialized_function,
    verify_materialized_module,
};
use rustc_hash::{FxHashMap, FxHashSet};
use smol_str::SmolStr;

use crate::names;

/// The Low SSA runtime header file name.
pub const LOW_RUNTIME_H_FILE: &str = "emela_low_runtime.h";
/// The Low SSA runtime implementation file name.
pub const LOW_RUNTIME_C_FILE: &str = "emela_low_runtime.c";
/// The Low SSA runtime files, header first.
pub const LOW_RUNTIME_FILES: [(&str, &str); 2] = [
    (LOW_RUNTIME_H_FILE, include_str!("emela_low_runtime.h")),
    (LOW_RUNTIME_C_FILE, include_str!("emela_low_runtime.c")),
];

/// Category of a structured refusal from the Low SSA C emitter.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LowCErrorKind {
    /// The input function or module did not pass the Low SSA verifier. The module emission and
    /// harness APIs report missing, mismatched or duplicate direct-call records here because
    /// they run `verify_materialized_module`.
    InvalidModule,
    /// An array operation lacks a usable element layout or uses a conflicting layout.
    UnsupportedLayout,
    /// An instruction, event or terminator shape is outside the supported subset.
    UnsupportedOperation,
    /// A direct call cannot be emitted: the single-function API has no module call records, or
    /// an emitter-level call-shape check rejects the call. Module APIs report missing or
    /// mismatched call records as [`LowCErrorKind::InvalidModule`].
    UnsupportedCall,
    /// The harness entry or argument value does not match the function signature.
    HarnessMismatch,
    /// The selected entry function does not exist.
    InvalidEntry,
}

/// A structured refusal from the Low SSA C emitter.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LowCError {
    pub function: Option<SmolStr>,
    pub kind: LowCErrorKind,
    pub message: String,
}

impl LowCError {
    fn new(function: Option<&SmolStr>, kind: LowCErrorKind, message: impl Into<String>) -> Self {
        LowCError {
            function: function.cloned(),
            kind,
            message: message.into(),
        }
    }
}

impl fmt::Display for LowCError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(function) = &self.function {
            write!(f, "fn {function}: {}", self.message)
        } else {
            f.write_str(&self.message)
        }
    }
}

impl std::error::Error for LowCError {}

/// Source-level call-site counts emitted for one function.
///
/// Counts are static call sites in the generated C function body, split into all sites and sites
/// in blocks that belong to at least one natural loop. Type-level retain/release helper
/// definitions are emitted once per aggregate type and are not multiplied into every call site;
/// a call site that invokes such a helper is counted once. See the design record for the exact
/// counting method and limitations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct LowCFunctionStats {
    pub array_allocs: u32,
    pub array_copies: u32,
    pub value_copies: u32,
    pub array_shares: u32,
    pub array_drops: u32,
    pub array_retains: u32,
    pub array_releases: u32,
    pub ownership_probes: u32,
    pub region_resets: u32,
    pub direct_calls: u32,
    pub call_boundary_copies: u32,
    pub loop_array_allocs: u32,
    pub loop_array_copies: u32,
    pub loop_value_copies: u32,
    pub loop_array_shares: u32,
    pub loop_array_drops: u32,
    pub loop_array_retains: u32,
    pub loop_array_releases: u32,
    pub loop_ownership_probes: u32,
    pub loop_region_resets: u32,
    pub loop_direct_calls: u32,
    pub loop_call_boundary_copies: u32,
}

impl LowCFunctionStats {
    pub fn rc_or_drop_ops(&self) -> u32 {
        self.array_shares + self.array_drops + self.array_retains + self.array_releases
    }

    pub fn loop_rc_or_drop_ops(&self) -> u32 {
        self.loop_array_shares
            + self.loop_array_drops
            + self.loop_array_retains
            + self.loop_array_releases
    }
}

/// Statistics for a generated Low SSA module.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct LowCStats {
    pub functions: Vec<LowCFunctionStats>,
}

/// A generated Low SSA C module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LowCModule {
    /// Deterministic C source containing the type definitions, runtime helper functions and one
    /// C function per materialised function.
    pub source: String,
    /// C function symbols in materialised-module order.
    pub symbols: Vec<String>,
    /// Static emitted-operation counts in materialised-module order.
    pub stats: LowCStats,
}

/// A complete executable C program: module source plus a deterministic harness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LowCProgram {
    pub module: LowCModule,
    pub harness: String,
    /// `module.source` followed by `harness`, suitable for writing as one C file.
    pub source: String,
}

/// Emits deterministic C for a verified materialised module.
pub fn emit_low_module(module: &MaterializedModule) -> Result<LowCModule, LowCError> {
    if let Err(errors) = verify_materialized_module(module) {
        return Err(LowCError::new(
            errors.first().and_then(|e| e.function.as_ref()),
            LowCErrorKind::InvalidModule,
            errors
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("; "),
        ));
    }
    let functions: Vec<&Function> = module.functions.iter().map(|f| &f.function).collect();
    let table = TypeTable::build(&functions)?;
    emit_module_with_table(module, &table)
}

/// Emits deterministic C for one verified materialised function without direct-call records.
pub fn emit_low_function(function: &MaterializedFunction) -> Result<LowCModule, LowCError> {
    if let Err(errors) = verify_materialized_function(function) {
        return Err(LowCError::new(
            Some(&function.function.name),
            LowCErrorKind::InvalidModule,
            errors
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("; "),
        ));
    }
    let module = MaterializedModule {
        functions: vec![function.clone()],
        calls: Vec::new(),
        stats: Default::default(),
    };
    let functions = vec![&module.functions[0].function];
    let table = TypeTable::build(&functions)?;
    emit_module_with_table(&module, &table)
}

/// Emits the deterministic C harness for calling `entry` with `args` and printing the trace and
/// outcome. The harness is intended to be appended to [`emit_low_module`]'s source; use
/// [`emit_low_program`] for the complete translation unit.
pub fn emit_low_harness(
    module: &MaterializedModule,
    entry: usize,
    args: &[EvalValue],
) -> Result<String, LowCError> {
    if let Err(errors) = verify_materialized_module(module) {
        return Err(LowCError::new(
            errors.first().and_then(|e| e.function.as_ref()),
            LowCErrorKind::InvalidModule,
            errors
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("; "),
        ));
    }
    let functions: Vec<&Function> = module.functions.iter().map(|f| &f.function).collect();
    let table = TypeTable::build(&functions)?;
    emit_harness_with_table(module, &table, entry, args)
}

/// Emits a complete executable C translation unit for one module entry and concrete arguments.
pub fn emit_low_program(
    module: &MaterializedModule,
    entry: usize,
    args: &[EvalValue],
) -> Result<LowCProgram, LowCError> {
    let module_c = emit_low_module(module)?;
    let harness = emit_low_harness(module, entry, args)?;
    let source = format!("{}\n{}", module_c.source, harness);
    Ok(LowCProgram {
        module: module_c,
        harness,
        source,
    })
}

/// Convenience wrapper emitting a complete executable program for a single function.
pub fn emit_low_function_program(
    function: &MaterializedFunction,
    args: &[EvalValue],
) -> Result<LowCProgram, LowCError> {
    if let Err(errors) = verify_materialized_function(function) {
        return Err(LowCError::new(
            Some(&function.function.name),
            LowCErrorKind::InvalidModule,
            errors
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("; "),
        ));
    }
    let module = MaterializedModule {
        functions: vec![function.clone()],
        calls: Vec::new(),
        stats: Default::default(),
    };
    emit_low_program(&module, 0, args)
}

#[derive(Clone)]
struct TypeTable {
    types: Vec<Type>,
    index: FxHashMap<Type, usize>,
    layouts: FxHashMap<Type, ArrayElementLayout>,
}

impl TypeTable {
    fn build(functions: &[&Function]) -> Result<Self, LowCError> {
        let mut table = TypeTable {
            types: Vec::new(),
            index: FxHashMap::default(),
            layouts: FxHashMap::default(),
        };
        for function in functions {
            for (_, value) in function.values.iter() {
                table.register(&value.facts.ty)?;
                if let Some(layout) = &value.facts.element_layout
                    && let Type::Array(_) = value.facts.ty
                {
                    if let Some(existing) = table.layouts.get(&value.facts.ty) {
                        if existing != layout {
                            return Err(LowCError::new(
                                Some(&function.name),
                                LowCErrorKind::UnsupportedLayout,
                                format!(
                                    "array type {} has conflicting element layouts {:?} and {:?} in one module",
                                    value.facts.ty, existing, layout
                                ),
                            ));
                        }
                    } else {
                        table.layouts.insert(value.facts.ty.clone(), layout.clone());
                    }
                }
            }
            table.register(&function.ret_ty)?;
        }
        Ok(table)
    }

    fn register(&mut self, ty: &Type) -> Result<usize, LowCError> {
        if let Some(index) = self.index.get(ty) {
            return Ok(*index);
        }
        match ty {
            Type::Array(elem) => {
                self.register(elem)?;
            }
            Type::Record(fields) => {
                for field in fields {
                    self.register(field)?;
                }
            }
            Type::Sum(variants) => {
                for fields in variants {
                    for field in fields {
                        self.register(field)?;
                    }
                }
            }
            Type::Int | Type::Bool | Type::Float | Type::String | Type::Error => {}
        }
        let index = self.types.len();
        self.types.push(ty.clone());
        self.index.insert(ty.clone(), index);
        Ok(index)
    }

    fn index_of(&self, ty: &Type) -> usize {
        *self
            .index
            .get(ty)
            .expect("every used type was registered before emission")
    }

    fn c_type(&self, ty: &Type) -> String {
        match ty {
            Type::Int | Type::Bool => "int32_t".to_owned(),
            Type::Float => "double".to_owned(),
            Type::String => "em_low_str".to_owned(),
            Type::Error => "em_low_error".to_owned(),
            Type::Array(_) => "em_low_array *".to_owned(),
            Type::Record(_) => format!("emela_low_t{}", self.index_of(ty)),
            Type::Sum(_) => format!("emela_low_s{}", self.index_of(ty)),
        }
    }

    fn layout_for_type(&self, ty: &Type) -> ArrayElementLayout {
        if let Some(layout) = self.layouts.get(ty) {
            return layout.clone();
        }
        match ty {
            Type::Array(elem) => default_element_layout(elem),
            _ => ArrayElementLayout::Word,
        }
    }
}

fn default_natural_repr(ty: &Type) -> Repr {
    match ty {
        Type::Int | Type::Bool => Repr::Scalar(Scalar::I32),
        Type::Float => Repr::Scalar(Scalar::F64),
        Type::String | Type::Array(_) | Type::Sum(_) | Type::Error => Repr::Ref,
        Type::Record(_) => Repr::InlineAggregate,
    }
}

fn default_element_layout(elem: &Type) -> ArrayElementLayout {
    match elem {
        Type::Record(fields) => ArrayElementLayout::InlineAggregate {
            fields: fields.iter().map(default_natural_repr).collect(),
        },
        _ => ArrayElementLayout::Word,
    }
}

/// Whether operations on a value of this type recursively touch array objects: the evaluator's
/// retain/release/live-check walks records and sums but treats String and Error as atomic.
fn holds_array_ref(ty: &Type) -> bool {
    match ty {
        Type::Array(_) => true,
        Type::Record(fields) => fields.iter().any(holds_array_ref),
        Type::Sum(variants) => variants
            .iter()
            .any(|fields| fields.iter().any(holds_array_ref)),
        Type::Int | Type::Bool | Type::Float | Type::String | Type::Error => false,
    }
}

fn element_layout_info(
    table: &TypeTable,
    function: &SmolStr,
    elem: &Type,
    layout: &ArrayElementLayout,
) -> Result<ElementStorage, LowCError> {
    element_storage_from_layout(table, elem, layout).map_err(|message| {
        LowCError::new(Some(function), LowCErrorKind::UnsupportedLayout, message)
    })
}

fn element_storage_from_layout(
    table: &TypeTable,
    elem: &Type,
    layout: &ArrayElementLayout,
) -> Result<ElementStorage, String> {
    match layout {
        ArrayElementLayout::InlineAggregate { fields } => match elem {
            Type::Record(field_tys) => {
                if fields.len() != field_tys.len() {
                    return Err(format!(
                        "inline aggregate layout has {} fields for element type {elem} with {} fields",
                        fields.len(),
                        field_tys.len()
                    ));
                }
                let c = table.c_type(elem);
                Ok(ElementStorage::Direct {
                    c_type: c.clone(),
                    elem_size: format!("sizeof({c})"),
                    elem_mode: "EM_LOW_ELEMENT_INLINE",
                })
            }
            other => Err(format!(
                "inline aggregate element layout requires a Record element type, found {other}"
            )),
        },
        ArrayElementLayout::Word => match elem {
            Type::Int | Type::Bool | Type::Float | Type::Array(_) => {
                let c = table.c_type(elem);
                Ok(ElementStorage::Direct {
                    c_type: c.clone(),
                    elem_size: format!("sizeof({c})"),
                    elem_mode: "EM_LOW_ELEMENT_WORD",
                })
            }
            Type::String | Type::Record(_) | Type::Sum(_) | Type::Error => {
                let c = table.c_type(elem);
                Ok(ElementStorage::WordBoxed {
                    c_type: c.clone(),
                    elem_size: format!("sizeof({c} *)"),
                    elem_mode: "EM_LOW_ELEMENT_WORD",
                })
            }
        },
    }
}

enum ElementStorage {
    Direct {
        c_type: String,
        elem_size: String,
        elem_mode: &'static str,
    },
    WordBoxed {
        c_type: String,
        elem_size: String,
        elem_mode: &'static str,
    },
}

impl ElementStorage {
    fn c_type(&self) -> &str {
        match self {
            ElementStorage::Direct { c_type, .. } | ElementStorage::WordBoxed { c_type, .. } => {
                c_type
            }
        }
    }

    fn elem_size(&self) -> &str {
        match self {
            ElementStorage::Direct { elem_size, .. }
            | ElementStorage::WordBoxed { elem_size, .. } => elem_size,
        }
    }

    fn elem_mode(&self) -> &'static str {
        match self {
            ElementStorage::Direct { elem_mode, .. }
            | ElementStorage::WordBoxed { elem_mode, .. } => elem_mode,
        }
    }
}

fn c_function_symbol(index: usize, name: &str) -> String {
    let mut out = format!("emela_low_fn_{index}_");
    for byte in name.bytes() {
        if byte.is_ascii_alphanumeric() || byte == b'_' {
            out.push(byte as char);
        } else {
            out.push('_');
        }
    }
    if out.len() == format!("emela_low_fn_{index}_").len() {
        out.push_str("function");
    }
    out
}

fn value_var(value: ValueId) -> String {
    format!("v{}", u32::from(value.into_raw()))
}

fn block_label(block: BlockId) -> String {
    format!("emela_low_b{}", u32::from(block.into_raw()))
}

fn defect_code(kind: DefectKind) -> &'static str {
    match kind {
        DefectKind::DivideByZero => "EM_LOW_DEFECT_DIVIDE_BY_ZERO",
        DefectKind::IndexOutOfBounds => "EM_LOW_DEFECT_INDEX_OUT_OF_BOUNDS",
        DefectKind::OwnershipViolation => "EM_LOW_DEFECT_OWNERSHIP_VIOLATION",
        DefectKind::AssertFailed => "EM_LOW_DEFECT_ASSERT_FAILED",
        DefectKind::HostException => "EM_LOW_DEFECT_HOST_EXCEPTION",
        DefectKind::Panic => "EM_LOW_DEFECT_PANIC",
    }
}

fn observation_code(kind: &EventKind) -> &'static str {
    match kind {
        EventKind::Effect(atom) => match atom {
            EffectAtom::ReadMemory => "EM_LOW_OBS_EFFECT_READ_MEMORY",
            EffectAtom::WriteMemory => "EM_LOW_OBS_EFFECT_WRITE_MEMORY",
            EffectAtom::Allocate => "EM_LOW_OBS_EFFECT_ALLOCATE",
            EffectAtom::Free => "EM_LOW_OBS_EFFECT_FREE",
            EffectAtom::HostCall => "EM_LOW_OBS_EFFECT_HOST_CALL",
            EffectAtom::Output => "EM_LOW_OBS_EFFECT_OUTPUT",
            EffectAtom::Suspend => "EM_LOW_OBS_EFFECT_SUSPEND",
        },
        EventKind::WithRelease => "EM_LOW_OBS_WITH_RELEASE",
        EventKind::Suspend => "EM_LOW_OBS_SUSPEND",
        EventKind::HostCall => "EM_LOW_OBS_HOST_CALL",
    }
}

fn int32_literal(value: &Const) -> String {
    match value {
        Const::Int(value) => {
            let value = *value as i32;
            if value == i32::MIN {
                "(-2147483647 - 1)".to_owned()
            } else {
                format!("INT32_C({value})")
            }
        }
        Const::Bool(value) => {
            if *value {
                "INT32_C(1)".to_owned()
            } else {
                "INT32_C(0)".to_owned()
            }
        }
        _ => unreachable!("int32_literal is only called for Int and Bool constants"),
    }
}

fn float_literal(bits: u64) -> String {
    format!("emela_low_f64_from_bits(UINT64_C(0x{bits:016x}))")
}

fn emit_retain_stmt(table: &TypeTable, ty: &Type, lvalue: &str, ctx: &str) -> Option<String> {
    match ty {
        Type::Array(_) => Some(format!("emela_low_array_retain_ref({ctx}, {lvalue});")),
        Type::Record(_) | Type::Sum(_) if holds_array_ref(ty) => Some(format!(
            "emela_low_retain_t{}({ctx}, &{lvalue});",
            table.index_of(ty)
        )),
        _ => None,
    }
}

fn emit_release_stmt(table: &TypeTable, ty: &Type, lvalue: &str) -> Option<String> {
    match ty {
        Type::Array(_) => Some(format!("emela_low_array_release_ref({lvalue});")),
        Type::Record(_) | Type::Sum(_) if holds_array_ref(ty) => Some(format!(
            "emela_low_release_t{}(&{lvalue});",
            table.index_of(ty)
        )),
        _ => None,
    }
}

fn emit_check_live_stmt(table: &TypeTable, ty: &Type, lvalue: &str, ctx: &str) -> Option<String> {
    match ty {
        Type::Array(_) => Some(format!("emela_low_array_check_live({ctx}, {lvalue});")),
        Type::Record(_) | Type::Sum(_) if holds_array_ref(ty) => Some(format!(
            "emela_low_check_live_t{}({ctx}, &{lvalue});",
            table.index_of(ty)
        )),
        _ => None,
    }
}

fn type_needs_helpers(ty: &Type) -> bool {
    matches!(ty, Type::Record(_) | Type::Sum(_)) && holds_array_ref(ty)
}

/// Whether a generated recursive export-liveness helper is emitted for this type. Arrays whose
/// elements contain no array are checked directly by the runtime header check; arrays with
/// nested arrays and aggregates that contain arrays use generated helpers.
fn type_needs_export_helper(ty: &Type) -> bool {
    match ty {
        Type::Array(elem) => holds_array_ref(elem),
        Type::Record(_) | Type::Sum(_) => holds_array_ref(ty),
        _ => false,
    }
}

/// Renders a call to the recursive export-liveness check for a value of `ty`.
///
/// `value_expr` names the value. For aggregates, `already_address` selects whether it is already
/// a pointer to the generated struct or an lvalue that needs `&`.
fn export_live_call(
    table: &TypeTable,
    ty: &Type,
    value_expr: &str,
    already_address: bool,
) -> Option<String> {
    if !holds_array_ref(ty) {
        return None;
    }
    match ty {
        Type::Array(elem) => {
            if holds_array_ref(elem) {
                Some(format!(
                    "emela_low_export_live_t{}(ctx, {value_expr});",
                    table.index_of(ty)
                ))
            } else {
                Some(format!("emela_low_array_check_live(ctx, {value_expr});"))
            }
        }
        Type::Record(_) | Type::Sum(_) => {
            let argument = if already_address {
                value_expr.to_owned()
            } else {
                format!("&{value_expr}")
            };
            Some(format!(
                "emela_low_export_live_t{}(ctx, {argument});",
                table.index_of(ty)
            ))
        }
        _ => None,
    }
}

fn emit_export_live_stmt(table: &TypeTable, ty: &Type, lvalue: &str) -> Option<String> {
    export_live_call(table, ty, lvalue, false)
}

/// Whether a type needs a generated copy helper for value-copy call boundaries or for copying
/// aggregate elements. Arrays always allocate a fresh object; records and sums only need a helper
/// when they recursively hold an array (other values are copied by assignment).
fn type_needs_copy_helper(ty: &Type) -> bool {
    matches!(ty, Type::Array(_))
        || (matches!(ty, Type::Record(_) | Type::Sum(_)) && holds_array_ref(ty))
}

/// Emits `emela_low_copy_t<N>` for `ty` when [`type_needs_copy_helper`] is true, and
/// `emela_low_copy_skip_t<N>` for array types whose reachable static `ArraySetCopy` needs the
/// overwritten slot skipped.
fn emit_copy_helper_prototypes(table: &TypeTable, skip_types: &FxHashSet<Type>, out: &mut String) {
    for (index, ty) in table.types.iter().enumerate() {
        if !type_needs_copy_helper(ty) {
            continue;
        }
        let c_ty = table.c_type(ty);
        match ty {
            Type::Array(_) => {
                out.push_str(&format!(
                    "static inline em_low_array *emela_low_copy_t{index}(em_low_ctx *ctx, em_low_array *v);\n"
                ));
                if skip_types.contains(ty) {
                    out.push_str(&format!(
                        "static inline em_low_array *emela_low_copy_skip_t{index}(em_low_ctx *ctx, em_low_array *v, int32_t skip_index);\n"
                    ));
                }
            }
            Type::Record(_) | Type::Sum(_) => out.push_str(&format!(
                "static inline {c_ty} emela_low_copy_t{index}(em_low_ctx *ctx, const {c_ty} *v);\n"
            )),
            _ => {}
        }
    }
}

fn copy_value_expr(table: &TypeTable, ty: &Type, lvalue: &str) -> String {
    match ty {
        Type::Array(_) => format!("emela_low_copy_t{}(ctx, {lvalue})", table.index_of(ty)),
        Type::Record(_) | Type::Sum(_) if holds_array_ref(ty) => {
            format!("emela_low_copy_t{}(ctx, &({lvalue}))", table.index_of(ty))
        }
        _ => lvalue.to_owned(),
    }
}

fn copy_value_expr_skipping(
    table: &TypeTable,
    ty: &Type,
    lvalue: &str,
    skip_index: &str,
) -> String {
    match ty {
        Type::Array(_) => format!(
            "emela_low_copy_skip_t{}(ctx, {lvalue}, {skip_index})",
            table.index_of(ty)
        ),
        _ => copy_value_expr(table, ty, lvalue),
    }
}

fn emit_array_copy_helper(
    table: &TypeTable,
    out: &mut String,
    index: usize,
    elem: &Type,
    layout: &ArrayElementLayout,
    skip_index: bool,
) -> Result<(), LowCError> {
    let storage = element_storage_from_layout(table, elem, layout)
        .map_err(|message| LowCError::new(None, LowCErrorKind::UnsupportedLayout, message))?;
    let elem_size = storage.elem_size().to_owned();
    let elem_mode = storage.elem_mode().to_owned();
    let name = if skip_index {
        format!("emela_low_copy_skip_t{index}")
    } else {
        format!("emela_low_copy_t{index}")
    };
    if skip_index {
        out.push_str(&format!(
            "static inline em_low_array *{name}(em_low_ctx *ctx, em_low_array *v, int32_t skip_index) {{\n"
        ));
    } else {
        out.push_str(&format!(
            "static inline em_low_array *{name}(em_low_ctx *ctx, em_low_array *v) {{\n"
        ));
    }
    out.push_str("  emela_low_array_check_live(ctx, v);\n");
    out.push_str("  if (ctx->status != EM_LOW_OK) { return NULL; }\n");
    out.push_str(&format!(
        "  if (!emela_low_array_check_layout(ctx, v, {elem_size}, {elem_mode})) {{ return NULL; }}\n"
    ));
    if skip_index {
        // Match the evaluator's order: check the destination index before allocating the result
        // array or copying any surviving element, so an out-of-bounds store raises the bounds
        // defect without constructing a discarded copy.
        out.push_str(
            "  if (skip_index < 0 || (uint32_t)skip_index >= (uint32_t)v->len) {\n    emela_low_set_defect(ctx, EM_LOW_DEFECT_INDEX_OUT_OF_BOUNDS);\n    return NULL;\n  }\n",
        );
    }
    out.push_str(&format!(
        "  em_low_array *copy = emela_low_array_new(ctx, v->len, {elem_size}, {elem_mode});\n"
    ));
    out.push_str("  for (int32_t i = 0; i < v->len; i++) {\n");
    if skip_index {
        // Static ArraySetCopy immediately writes the replacement element into the skipped slot
        // through emela_low_array_set_static_slot; skipping avoids copying and discarding a deep
        // copy of the overwritten element.
        out.push_str("    if (i == skip_index) { continue; }\n");
    }
    match &storage {
        ElementStorage::Direct { c_type, .. } => {
            let elem_ty = table.c_type(elem);
            out.push_str(&format!("    {elem_ty} elem = {{0}};\n"));
            out.push_str(&format!(
                "    emela_low_array_get(ctx, v, i, {elem_size}, {elem_mode}, &elem);\n"
            ));
            out.push_str("    if (ctx->status != EM_LOW_OK) { return NULL; }\n");
            let copied = copy_value_expr(table, elem, "elem");
            out.push_str(&format!("    {elem_ty} copied = {copied};\n"));
            out.push_str("    if (ctx->status != EM_LOW_OK) { return NULL; }\n");
            out.push_str(&format!(
                "    unsigned char *slot = emela_low_array_set_static_slot(ctx, copy, i, {elem_size}, {elem_mode});\n"
            ));
            out.push_str("    if (ctx->status != EM_LOW_OK) { return NULL; }\n");
            out.push_str("    memcpy(slot, &copied, sizeof(copied));\n");
            let _ = c_type;
        }
        ElementStorage::WordBoxed { c_type, .. } => {
            out.push_str(&format!("    {c_type} *box = NULL;\n"));
            out.push_str(&format!(
                "    memcpy(&box, v->data + (size_t)i * {elem_size}, sizeof(box));\n"
            ));
            out.push_str(
                "    if (box == NULL) { emela_low_set_invalid(ctx, \"missing boxed array element\"); return NULL; }\n",
            );
            let copied = copy_value_expr(table, elem, "*box");
            out.push_str(&format!("    {c_type} copied = {copied};\n"));
            out.push_str("    if (ctx->status != EM_LOW_OK) { return NULL; }\n");
            out.push_str(&format!(
                "    {c_type} *new_box = ({c_type} *)emela_low_box_copy(ctx, &copied, sizeof(copied));\n"
            ));
            out.push_str(&format!(
                "    memcpy(copy->data + (size_t)i * {elem_size}, &new_box, sizeof(new_box));\n"
            ));
        }
    }
    out.push_str("  }\n  return copy;\n}\n\n");
    Ok(())
}

fn emit_copy_helpers(
    table: &TypeTable,
    skip_types: &FxHashSet<Type>,
    out: &mut String,
) -> Result<(), LowCError> {
    for (index, ty) in table.types.iter().enumerate() {
        if !type_needs_copy_helper(ty) {
            continue;
        }
        let c_ty = table.c_type(ty);
        match ty {
            Type::Array(elem) => {
                let layout = table.layout_for_type(ty);
                emit_array_copy_helper(table, out, index, elem, &layout, false)?;
                if skip_types.contains(ty) {
                    emit_array_copy_helper(table, out, index, elem, &layout, true)?;
                }
            }
            Type::Record(fields) => {
                out.push_str(&format!(
                    "static inline {c_ty} emela_low_copy_t{index}(em_low_ctx *ctx, const {c_ty} *v) {{\n"
                ));
                out.push_str(&format!("  {c_ty} out = {{0}};\n"));
                for (field_index, field) in fields.iter().enumerate() {
                    let expr = format!("v->f{field_index}");
                    let copied = copy_value_expr(table, field, &expr);
                    out.push_str(&format!("  out.f{field_index} = {copied};\n"));
                }
                out.push_str("  return out;\n}\n\n");
            }
            Type::Sum(variants) => {
                out.push_str(&format!(
                    "static inline {c_ty} emela_low_copy_t{index}(em_low_ctx *ctx, const {c_ty} *v) {{\n"
                ));
                out.push_str(&format!("  {c_ty} out = {{0}};\n"));
                out.push_str("  out.tag = v->tag;\n");
                out.push_str("  switch (v->tag) {\n");
                for (variant_index, fields) in variants.iter().enumerate() {
                    out.push_str(&format!("    case {variant_index}:\n"));
                    for (field_index, field) in fields.iter().enumerate() {
                        let expr = format!("v->u.v{variant_index}.f{field_index}");
                        let copied = copy_value_expr(table, field, &expr);
                        out.push_str(&format!(
                            "      out.u.v{variant_index}.f{field_index} = {copied};\n"
                        ));
                    }
                    out.push_str("      break;\n");
                }
                out.push_str("    default:\n");
                out.push_str("      emela_low_set_invalid(ctx, \"invalid sum tag\");\n");
                out.push_str("      break;\n");
                out.push_str("  }\n  return out;\n}\n\n");
            }
            _ => {}
        }
    }
    Ok(())
}

fn emit_type_definitions(table: &TypeTable, out: &mut String) {
    for (index, ty) in table.types.iter().enumerate() {
        match ty {
            Type::Record(fields) => {
                out.push_str(&format!("typedef struct emela_low_t{index} {{\n"));
                if fields.is_empty() {
                    out.push_str("  unsigned char _empty;\n");
                } else {
                    for (field_index, field) in fields.iter().enumerate() {
                        out.push_str(&format!("  {} f{};\n", table.c_type(field), field_index));
                    }
                }
                out.push_str(&format!("}} emela_low_t{index};\n\n"));
            }
            Type::Sum(variants) => {
                out.push_str(&format!("typedef struct emela_low_s{index} {{\n"));
                out.push_str("  int32_t tag;\n");
                out.push_str("  union {\n");
                if variants.is_empty() {
                    out.push_str("    unsigned char _empty;\n");
                } else {
                    for (variant_index, fields) in variants.iter().enumerate() {
                        out.push_str("    struct {\n");
                        if fields.is_empty() {
                            out.push_str("      unsigned char _empty;\n");
                        } else {
                            for (field_index, field) in fields.iter().enumerate() {
                                out.push_str(&format!(
                                    "      {} f{};\n",
                                    table.c_type(field),
                                    field_index
                                ));
                            }
                        }
                        out.push_str(&format!("    }} v{variant_index};\n"));
                    }
                }
                out.push_str("  } u;\n");
                out.push_str(&format!("}} emela_low_s{index};\n\n"));
            }
            _ => {}
        }
    }
}

fn emit_type_helper_prototypes(table: &TypeTable, out: &mut String) {
    for (index, ty) in table.types.iter().enumerate() {
        if type_needs_helpers(ty) {
            let c_ty = table.c_type(ty);
            out.push_str(&format!(
                "static inline void emela_low_retain_t{index}(em_low_ctx *ctx, const {c_ty} *v);\n"
            ));
            out.push_str(&format!(
                "static inline void emela_low_release_t{index}(const {c_ty} *v);\n"
            ));
            out.push_str(&format!(
                "static inline void emela_low_check_live_t{index}(em_low_ctx *ctx, const {c_ty} *v);\n"
            ));
        }
    }
}

fn emit_helper_call(
    out: &mut String,
    indent: &str,
    table: &TypeTable,
    ty: &Type,
    lvalue: &str,
    kind: HelperKind,
) {
    let rendered = match kind {
        HelperKind::Retain => match ty {
            Type::Array(_) => Some(format!("emela_low_array_retain_ref(ctx, {lvalue});")),
            Type::Record(_) | Type::Sum(_) if holds_array_ref(ty) => Some(format!(
                "emela_low_retain_t{}(ctx, &{lvalue});",
                table.index_of(ty)
            )),
            _ => None,
        },
        HelperKind::Release => match ty {
            Type::Array(_) => Some(format!("emela_low_array_release_ref({lvalue});")),
            Type::Record(_) | Type::Sum(_) if holds_array_ref(ty) => Some(format!(
                "emela_low_release_t{}(&{lvalue});",
                table.index_of(ty)
            )),
            _ => None,
        },
        HelperKind::CheckLive => match ty {
            Type::Array(_) => Some(format!("emela_low_array_check_live(ctx, {lvalue});")),
            Type::Record(_) | Type::Sum(_) if holds_array_ref(ty) => Some(format!(
                "emela_low_check_live_t{}(ctx, &{lvalue});",
                table.index_of(ty)
            )),
            _ => None,
        },
    };
    if let Some(line) = rendered {
        out.push_str(&format!("{indent}{line}\n"));
    }
}

#[derive(Clone, Copy)]
enum HelperKind {
    Retain,
    Release,
    CheckLive,
}

fn emit_type_helpers(table: &TypeTable, out: &mut String) {
    for (index, ty) in table.types.iter().enumerate() {
        if !type_needs_helpers(ty) {
            continue;
        }
        let c_ty = table.c_type(ty);
        match ty {
            Type::Record(fields) => {
                out.push_str(&format!(
                    "static inline void emela_low_retain_t{index}(em_low_ctx *ctx, const {c_ty} *v) {{\n"
                ));
                for (field_index, field) in fields.iter().enumerate() {
                    if holds_array_ref(field) {
                        emit_helper_call(
                            out,
                            "  ",
                            table,
                            field,
                            &format!("v->f{field_index}"),
                            HelperKind::Retain,
                        );
                    }
                }
                out.push_str("}\n");
                out.push_str(&format!(
                    "static inline void emela_low_release_t{index}(const {c_ty} *v) {{\n"
                ));
                for (field_index, field) in fields.iter().enumerate() {
                    if holds_array_ref(field) {
                        emit_helper_call(
                            out,
                            "  ",
                            table,
                            field,
                            &format!("v->f{field_index}"),
                            HelperKind::Release,
                        );
                    }
                }
                out.push_str("}\n");
                out.push_str(&format!(
                    "static inline void emela_low_check_live_t{index}(em_low_ctx *ctx, const {c_ty} *v) {{\n"
                ));
                for (field_index, field) in fields.iter().enumerate() {
                    if holds_array_ref(field) {
                        emit_helper_call(
                            out,
                            "  ",
                            table,
                            field,
                            &format!("v->f{field_index}"),
                            HelperKind::CheckLive,
                        );
                    }
                }
                out.push_str("}\n\n");
            }
            Type::Sum(variants) => {
                out.push_str(&format!(
                    "static inline void emela_low_retain_t{index}(em_low_ctx *ctx, const {c_ty} *v) {{\n"
                ));
                out.push_str("  switch (v->tag) {\n");
                for (variant_index, fields) in variants.iter().enumerate() {
                    out.push_str(&format!("    case {variant_index}:\n"));
                    for (field_index, field) in fields.iter().enumerate() {
                        if holds_array_ref(field) {
                            emit_helper_call(
                                out,
                                "      ",
                                table,
                                field,
                                &format!("v->u.v{variant_index}.f{field_index}"),
                                HelperKind::Retain,
                            );
                        }
                    }
                    out.push_str("      break;\n");
                }
                out.push_str("    default:\n");
                out.push_str("      emela_low_set_invalid(ctx, \"invalid sum tag\");\n");
                out.push_str("      break;\n");
                out.push_str("  }\n}\n");
                out.push_str(&format!(
                    "static inline void emela_low_release_t{index}(const {c_ty} *v) {{\n"
                ));
                out.push_str("  switch (v->tag) {\n");
                for (variant_index, fields) in variants.iter().enumerate() {
                    out.push_str(&format!("    case {variant_index}:\n"));
                    for (field_index, field) in fields.iter().enumerate() {
                        if holds_array_ref(field) {
                            emit_helper_call(
                                out,
                                "      ",
                                table,
                                field,
                                &format!("v->u.v{variant_index}.f{field_index}"),
                                HelperKind::Release,
                            );
                        }
                    }
                    out.push_str("      break;\n");
                }
                out.push_str("    default:\n      break;\n");
                out.push_str("  }\n}\n");
                out.push_str(&format!(
                    "static inline void emela_low_check_live_t{index}(em_low_ctx *ctx, const {c_ty} *v) {{\n"
                ));
                out.push_str("  switch (v->tag) {\n");
                for (variant_index, fields) in variants.iter().enumerate() {
                    out.push_str(&format!("    case {variant_index}:\n"));
                    for (field_index, field) in fields.iter().enumerate() {
                        if holds_array_ref(field) {
                            emit_helper_call(
                                out,
                                "      ",
                                table,
                                field,
                                &format!("v->u.v{variant_index}.f{field_index}"),
                                HelperKind::CheckLive,
                            );
                        }
                    }
                    out.push_str("      break;\n");
                }
                out.push_str("    default:\n");
                out.push_str("      emela_low_set_invalid(ctx, \"invalid sum tag\");\n");
                out.push_str("      break;\n");
                out.push_str("  }\n}\n\n");
            }
            _ => {}
        }
    }
}

fn emit_export_helper_prototypes(table: &TypeTable, out: &mut String) {
    for (index, ty) in table.types.iter().enumerate() {
        if !type_needs_export_helper(ty) {
            continue;
        }
        match ty {
            Type::Array(_) => out.push_str(&format!(
                "static inline void emela_low_export_live_t{index}(em_low_ctx *ctx, em_low_array *v);\n"
            )),
            Type::Record(_) | Type::Sum(_) => out.push_str(&format!(
                "static inline void emela_low_export_live_t{index}(em_low_ctx *ctx, const {} *v);\n",
                table.c_type(ty)
            )),
            _ => {}
        }
    }
}

fn emit_export_helpers(table: &TypeTable, out: &mut String) -> Result<(), LowCError> {
    for (index, ty) in table.types.iter().enumerate() {
        if !type_needs_export_helper(ty) {
            continue;
        }
        match ty {
            Type::Record(fields) => {
                let c_ty = table.c_type(ty);
                out.push_str(&format!(
                    "static inline void emela_low_export_live_t{index}(em_low_ctx *ctx, const {c_ty} *v) {{\n"
                ));
                out.push_str("  if (ctx->status != EM_LOW_OK) { return; }\n");
                for (field_index, field) in fields.iter().enumerate() {
                    if let Some(call) =
                        export_live_call(table, field, &format!("v->f{field_index}"), false)
                    {
                        out.push_str(&format!("  {call}\n"));
                        if holds_array_ref(field) {
                            out.push_str("  if (ctx->status != EM_LOW_OK) { return; }\n");
                        }
                    }
                }
                out.push_str("}\n");
            }
            Type::Sum(variants) => {
                let c_ty = table.c_type(ty);
                out.push_str(&format!(
                    "static inline void emela_low_export_live_t{index}(em_low_ctx *ctx, const {c_ty} *v) {{\n"
                ));
                out.push_str("  if (ctx->status != EM_LOW_OK) { return; }\n");
                out.push_str("  switch (v->tag) {\n");
                for (variant_index, fields) in variants.iter().enumerate() {
                    out.push_str(&format!("    case {variant_index}:\n"));
                    for (field_index, field) in fields.iter().enumerate() {
                        if let Some(call) = export_live_call(
                            table,
                            field,
                            &format!("v->u.v{variant_index}.f{field_index}"),
                            false,
                        ) {
                            out.push_str(&format!("      {call}\n"));
                            if holds_array_ref(field) {
                                out.push_str("      if (ctx->status != EM_LOW_OK) { return; }\n");
                            }
                        }
                    }
                    out.push_str("      break;\n");
                }
                out.push_str("    default:\n");
                out.push_str("      emela_low_set_invalid(ctx, \"invalid sum tag\");\n");
                out.push_str("      break;\n");
                out.push_str("  }\n}\n");
            }
            Type::Array(elem) => {
                let layout = table.layout_for_type(ty);
                let storage =
                    element_storage_from_layout(table, elem, &layout).map_err(|message| {
                        LowCError::new(
                            None,
                            LowCErrorKind::UnsupportedLayout,
                            format!("array type {ty}: {message}"),
                        )
                    })?;
                out.push_str(&format!(
                    "static inline void emela_low_export_live_t{index}(em_low_ctx *ctx, em_low_array *v) {{\n"
                ));
                out.push_str("  emela_low_array_check_live(ctx, v);\n");
                out.push_str("  if (ctx->status != EM_LOW_OK) { return; }\n");
                out.push_str(&format!(
                    "  if (!emela_low_array_check_layout(ctx, v, {}, {})) {{ return; }}\n",
                    storage.elem_size(),
                    storage.elem_mode()
                ));
                out.push_str("  for (int32_t i = 0; i < v->len; i++) {\n");
                match &storage {
                    ElementStorage::Direct { c_type, .. } => {
                        out.push_str(&format!("    {c_type} elem = {{0}};\n"));
                        out.push_str(
                            "    memcpy(&elem, v->data + (size_t)i * sizeof(elem), sizeof(elem));\n",
                        );
                        let call = export_live_call(table, elem, "elem", false)
                            .expect("array helper requires an element that holds an array");
                        out.push_str(&format!("    {call}\n"));
                    }
                    ElementStorage::WordBoxed { c_type, .. } => {
                        out.push_str(&format!("    {c_type} *box = NULL;\n"));
                        out.push_str(
                            "    memcpy(&box, v->data + (size_t)i * sizeof(box), sizeof(box));\n",
                        );
                        out.push_str(
                            "    if (box == NULL) { emela_low_set_invalid(ctx, \"missing boxed array element\"); return; }\n",
                        );
                        let call = export_live_call(table, elem, "box", true)
                            .expect("array helper requires an element that holds an array");
                        out.push_str(&format!("    {call}\n"));
                    }
                }
                out.push_str("    if (ctx->status != EM_LOW_OK) { return; }\n");
                out.push_str("  }\n}\n");
            }
            _ => {}
        }
        out.push('\n');
    }
    Ok(())
}

fn function_const_bools(function: &Function) -> FxHashMap<ValueId, bool> {
    function
        .blocks
        .iter()
        .flat_map(|(_, block)| &block.insts)
        .filter_map(|inst| match (&inst.op, inst.result) {
            (InstOp::Const(Const::Bool(value)), Some(result)) => Some((result, *value)),
            _ => None,
        })
        .collect()
}

fn reachable_targets(
    function: &Function,
    const_bools: &FxHashMap<ValueId, bool>,
    term: &Terminator,
) -> Vec<BlockId> {
    match term {
        Terminator::Br(branch) => vec![branch.target],
        Terminator::CondBr {
            cond,
            then_branch,
            else_branch,
        } if function.static_pure_data => match const_bools.get(cond) {
            Some(true) => vec![then_branch.target],
            Some(false) => vec![else_branch.target],
            None => vec![then_branch.target, else_branch.target],
        },
        Terminator::CondBr {
            then_branch,
            else_branch,
            ..
        } => vec![then_branch.target, else_branch.target],
        Terminator::Guard { cond, pass, fail } if function.static_pure_data => {
            match const_bools.get(cond) {
                Some(true) => pass.iter().map(|branch| branch.target).collect(),
                Some(false) => fail.iter().map(|branch| branch.target).collect(),
                None => pass
                    .iter()
                    .chain(fail.iter())
                    .map(|branch| branch.target)
                    .collect(),
            }
        }
        Terminator::Guard { pass, fail, .. } => pass
            .iter()
            .chain(fail.iter())
            .map(|branch| branch.target)
            .collect(),
        _ => Vec::new(),
    }
}

fn reachable_blocks(function: &Function, const_bools: &FxHashMap<ValueId, bool>) -> Vec<BlockId> {
    let mut reachable: FxHashSet<BlockId> = FxHashSet::default();
    let mut work = vec![function.entry];
    reachable.insert(function.entry);
    while let Some(block) = work.pop() {
        if !function.block_exists(block) {
            continue;
        }
        if let Some(term) = &function.blocks[block].term {
            for target in reachable_targets(function, const_bools, term) {
                if function.block_exists(target) && reachable.insert(target) {
                    work.push(target);
                }
            }
        }
    }
    function
        .blocks
        .iter()
        .map(|(bid, _)| bid)
        .filter(|bid| reachable.contains(bid))
        .collect()
}

/// Array types with a reachable static `ArraySetCopy`, which need the skip-copy helper that avoids
/// deep-copying the overwritten element.
fn static_array_set_copy_types(module: &MaterializedModule) -> FxHashSet<Type> {
    let mut types = FxHashSet::default();
    for function in &module.functions {
        let f = &function.function;
        if !f.static_pure_data {
            continue;
        }
        let const_bools = function_const_bools(f);
        for bid in reachable_blocks(f, &const_bools) {
            if !f.block_exists(bid) {
                continue;
            }
            for inst in &f.blocks[bid].insts {
                if let InstOp::ArraySetCopy { array, .. } = &inst.op
                    && f.value_exists(*array)
                {
                    types.insert(f.values[*array].facts.ty.clone());
                }
            }
        }
    }
    types
}

fn emit_module_with_table(
    module: &MaterializedModule,
    table: &TypeTable,
) -> Result<LowCModule, LowCError> {
    let region_ids = build_region_ids(module);
    let skip_copy_types = static_array_set_copy_types(module);
    let mut out = String::new();
    out.push_str("/* Generated by emela-codegen-c from verified fact-preserving Low SSA. */\n");
    out.push_str("#include \"");
    out.push_str(LOW_RUNTIME_H_FILE);
    out.push_str("\"\n\n");
    emit_type_definitions(table, &mut out);
    emit_type_helper_prototypes(table, &mut out);
    emit_export_helper_prototypes(table, &mut out);
    emit_copy_helper_prototypes(table, &skip_copy_types, &mut out);
    if table.types.iter().any(type_needs_helpers)
        || table.types.iter().any(type_needs_export_helper)
        || table.types.iter().any(type_needs_copy_helper)
    {
        out.push('\n');
    }
    emit_type_helpers(table, &mut out);
    emit_export_helpers(table, &mut out)?;
    emit_copy_helpers(table, &skip_copy_types, &mut out)?;
    let mut symbols = Vec::with_capacity(module.functions.len());
    for (index, function) in module.functions.iter().enumerate() {
        symbols.push(c_function_symbol(index, &function.function.name));
    }
    for (index, symbol) in symbols.iter().enumerate() {
        let function = &module.functions[index].function;
        out.push_str(&format!(
            "void {symbol}({});\n",
            function_signature(table, function)
        ));
    }
    out.push('\n');
    let mut stats = Vec::with_capacity(module.functions.len());
    for (index, function) in module.functions.iter().enumerate() {
        let symbol = &symbols[index];
        let emitter = FunctionEmitter {
            module: Some(module),
            function_index: index,
            function: &function.function,
            table,
            region_ids: &region_ids[index],
            symbol: symbol.clone(),
            out: String::new(),
            stats: LowCFunctionStats::default(),
            loop_blocks: collect_loop_blocks(&function.function),
            current_block: function.function.entry,
            temp_counter: 0,
            const_bools: function
                .function
                .blocks
                .iter()
                .flat_map(|(_, block)| &block.insts)
                .filter_map(|inst| match (&inst.op, inst.result) {
                    (InstOp::Const(Const::Bool(value)), Some(result)) => Some((result, *value)),
                    _ => None,
                })
                .collect(),
        };
        let (body, fstats) = emitter.emit()?;
        out.push_str(&body);
        out.push('\n');
        stats.push(fstats);
    }
    Ok(LowCModule {
        source: out,
        symbols,
        stats: LowCStats { functions: stats },
    })
}

fn collect_loop_blocks(function: &Function) -> FxHashSet<BlockId> {
    let mut blocks = FxHashSet::default();
    for (bid, _) in function.blocks.iter() {
        if let Some(body) = loop_body_blocks(function, bid) {
            blocks.extend(body);
        }
    }
    blocks
}

fn build_region_ids(module: &MaterializedModule) -> Vec<Vec<i32>> {
    let mut next = 0i32;
    let mut result = Vec::with_capacity(module.functions.len());
    for function in &module.functions {
        let mut ids = Vec::new();
        for _ in function.function.regions.iter() {
            ids.push(next);
            next += 1;
        }
        result.push(ids);
    }
    result
}

struct FunctionEmitter<'a> {
    module: Option<&'a MaterializedModule>,
    function_index: usize,
    function: &'a Function,
    table: &'a TypeTable,
    region_ids: &'a [i32],
    symbol: String,
    out: String,
    stats: LowCFunctionStats,
    loop_blocks: FxHashSet<BlockId>,
    current_block: BlockId,
    temp_counter: usize,
    const_bools: FxHashMap<ValueId, bool>,
}

fn function_signature(table: &TypeTable, function: &Function) -> String {
    let mut parts = vec!["em_low_ctx *ctx".to_owned()];
    for param in &function.params {
        parts.push(format!(
            "{} {}",
            table.c_type(&function.values[*param].facts.ty),
            value_var(*param)
        ));
    }
    parts.push(format!("{} *out", table.c_type(&function.ret_ty)));
    parts.join(", ")
}

impl<'a> FunctionEmitter<'a> {
    fn error(&self, kind: LowCErrorKind, message: impl Into<String>) -> LowCError {
        LowCError::new(Some(&self.function.name), kind, message)
    }

    fn in_loop(&self) -> bool {
        self.loop_blocks.contains(&self.current_block)
    }

    fn bump_alloc(&mut self) {
        self.stats.array_allocs += 1;
        if self.in_loop() {
            self.stats.loop_array_allocs += 1;
        }
    }

    fn bump_copy(&mut self) {
        self.stats.array_copies += 1;
        if self.in_loop() {
            self.stats.loop_array_copies += 1;
        }
    }

    fn bump_value_copy(&mut self) {
        self.stats.value_copies += 1;
        if self.in_loop() {
            self.stats.loop_value_copies += 1;
        }
    }

    fn bump_share(&mut self) {
        self.stats.array_shares += 1;
        if self.in_loop() {
            self.stats.loop_array_shares += 1;
        }
    }

    fn bump_drop(&mut self) {
        self.stats.array_drops += 1;
        if self.in_loop() {
            self.stats.loop_array_drops += 1;
        }
    }

    fn bump_ownership_probe(&mut self) {
        self.stats.ownership_probes += 1;
        if self.in_loop() {
            self.stats.loop_ownership_probes += 1;
        }
    }

    fn bump_retain(&mut self) {
        self.stats.array_retains += 1;
        if self.in_loop() {
            self.stats.loop_array_retains += 1;
        }
    }

    fn bump_release(&mut self) {
        self.stats.array_releases += 1;
        if self.in_loop() {
            self.stats.loop_array_releases += 1;
        }
    }

    fn bump_reset(&mut self) {
        self.stats.region_resets += 1;
        if self.in_loop() {
            self.stats.loop_region_resets += 1;
        }
    }

    fn bump_call(&mut self) {
        self.stats.direct_calls += 1;
        if self.in_loop() {
            self.stats.loop_direct_calls += 1;
        }
    }

    fn bump_boundary_copy(&mut self) {
        self.stats.call_boundary_copies += 1;
        if self.in_loop() {
            self.stats.loop_call_boundary_copies += 1;
        }
    }

    fn next_temp(&mut self) -> String {
        let name = format!("low_tmp{}", self.temp_counter);
        self.temp_counter += 1;
        name
    }

    fn line(&mut self, text: impl AsRef<str>) {
        self.out.push_str("  ");
        self.out.push_str(text.as_ref());
        self.out.push('\n');
    }

    fn emit(mut self) -> Result<(String, LowCFunctionStats), LowCError> {
        let function = self.function;
        let symbol = self.symbol.clone();
        self.out.push_str(&format!(
            "void {symbol}({}) {{\n",
            function_signature(self.table, function)
        ));
        self.out.push_str("  (void)ctx;\n");
        for param in &function.params {
            self.out
                .push_str(&format!("  (void){};\n", value_var(*param)));
        }
        self.out.push_str("  (void)out;\n");
        // Each invocation tags and resets only its own frame identity, so recursive or mutually
        // recursive calls of the same function do not reclaim another frame's region arrays.
        self.out
            .push_str("  uint64_t region_frame = emela_low_region_frame_new(ctx);\n");
        self.out.push_str("  (void)region_frame;\n");
        let param_set: FxHashSet<ValueId> = function.params.iter().copied().collect();
        for (vid, value) in function.values.iter() {
            if param_set.contains(&vid) {
                continue;
            }
            let var = value_var(vid);
            self.out.push_str(&format!(
                "  {} {var} = {{0}};\n",
                self.table.c_type(&value.facts.ty)
            ));
            self.out.push_str(&format!("  (void){var};\n"));
        }
        self.out
            .push_str(&format!("  goto {};\n", block_label(function.entry)));
        let block_ids = reachable_blocks(function, &self.const_bools);
        for bid in block_ids {
            self.current_block = bid;
            self.out.push_str(&format!("{}: {{\n", block_label(bid)));
            let block = &function.blocks[bid];
            for (inst_index, inst) in block.insts.iter().enumerate() {
                self.emit_instruction(bid, inst_index, inst)?;
            }
            if let Some(term) = &block.term {
                self.emit_terminator(bid, term)?;
            } else {
                return Err(self.error(LowCErrorKind::InvalidModule, "block has no terminator"));
            }
            self.out.push_str("  }\n");
        }
        // Defensive fallback if a malformed CFG had no outgoing terminator path; verified inputs
        // always reach one of the returns above.
        self.out
            .push_str("  emela_low_set_invalid(ctx, \"control reached end of function\");\n");
        self.out.push_str("}\n");
        Ok((self.out, self.stats))
    }

    fn value_type(&self, value: ValueId) -> Result<&Type, LowCError> {
        if value_exists(self.function, value) {
            Ok(&self.function.values[value].facts.ty)
        } else {
            Err(self.error(
                LowCErrorKind::InvalidModule,
                format!("value {value:?} does not exist"),
            ))
        }
    }

    fn value_region(&self, value: ValueId) -> Option<RegionId> {
        if self.function.value_exists(value) {
            self.function.values[value].facts.region
        } else {
            None
        }
    }

    fn array_layout_for_value(
        &self,
        value: ValueId,
        what: &str,
    ) -> Result<(Type, ArrayElementLayout), LowCError> {
        if !self.function.value_exists(value) {
            return Err(self.error(
                LowCErrorKind::InvalidModule,
                format!("{what}: missing value {value:?}"),
            ));
        }
        let facts = &self.function.values[value].facts;
        match &facts.ty {
            Type::Array(elem) => {
                let layout = facts.element_layout.clone().ok_or_else(|| {
                    self.error(
                        LowCErrorKind::UnsupportedLayout,
                        format!("{what}: array value {value:?} has no element layout fact"),
                    )
                })?;
                Ok((elem.as_ref().clone(), layout))
            }
            other => Err(self.error(
                LowCErrorKind::UnsupportedOperation,
                format!("{what}: expected array value, found {other}"),
            )),
        }
    }

    fn emit_status_check(&mut self) {
        self.line("if (ctx->status != EM_LOW_OK) { return; }");
    }

    fn emit_retain(&mut self, ty: &Type, lvalue: &str) {
        if self.function.static_pure_data {
            return;
        }
        if let Some(stmt) = emit_retain_stmt(self.table, ty, lvalue, "ctx") {
            self.line(stmt);
            self.bump_retain();
            self.emit_status_check();
        }
    }

    fn emit_release(&mut self, ty: &Type, lvalue: &str) {
        if self.function.static_pure_data {
            return;
        }
        if let Some(stmt) = emit_release_stmt(self.table, ty, lvalue) {
            self.line(stmt);
            self.bump_release();
        }
    }

    fn emit_check_live(&mut self, ty: &Type, lvalue: &str) {
        if let Some(stmt) = emit_check_live_stmt(self.table, ty, lvalue, "ctx") {
            self.line(stmt);
            self.emit_status_check();
        }
    }

    fn emit_export_check_live(&mut self, ty: &Type, lvalue: &str) {
        if let Some(stmt) = emit_export_live_stmt(self.table, ty, lvalue) {
            self.line(stmt);
            self.emit_status_check();
        }
    }

    fn emit_region_tag(&mut self, result: ValueId) -> Result<(), LowCError> {
        let result_ty = self.function.values[result].facts.ty.clone();
        if !matches!(result_ty, Type::Array(_)) {
            return Ok(());
        }
        let Some(region) = self.value_region(result) else {
            return Ok(());
        };
        if !self.function.region_exists(region) {
            return Err(self.error(
                LowCErrorKind::InvalidModule,
                format!("value {result:?} names missing region {region:?}"),
            ));
        }
        let region_entry = &self.function.regions[region];
        let raw = u32::from(region.into_raw()) as usize;
        let Some(global) = self.region_ids.get(raw).copied() else {
            return Err(self.error(
                LowCErrorKind::InvalidModule,
                format!("region index {raw} has no module id"),
            ));
        };
        let scoped = matches!(
            region_entry.kind,
            RegionKind::Function | RegionKind::LoopIteration
        );
        self.line(format!(
            "emela_low_tag_region(ctx, {}, region_frame, {global}, {});",
            value_var(result),
            if scoped { "true" } else { "false" }
        ));
        self.emit_status_check();
        Ok(())
    }

    fn emit_load_slot(
        &mut self,
        storage: &ElementStorage,
        slot_expr: &str,
        dest: &str,
    ) -> Result<(), LowCError> {
        match storage {
            ElementStorage::Direct { c_type, .. } => {
                self.line(format!("memcpy(&{dest}, {slot_expr}, sizeof({c_type}));"));
            }
            ElementStorage::WordBoxed { c_type, .. } => {
                let box_var = self.next_temp();
                self.line(format!("{c_type} *{box_var} = NULL;"));
                self.line(format!(
                    "memcpy(&{box_var}, {slot_expr}, sizeof({box_var}));"
                ));
                self.line(format!(
                    "if ({box_var} == NULL) {{ emela_low_set_invalid(ctx, \"missing boxed array element\"); return; }}"
                ));
                self.line(format!("{dest} = *{box_var};"));
            }
        }
        Ok(())
    }

    fn emit_store_slot(
        &mut self,
        storage: &ElementStorage,
        slot_expr: &str,
        value_lvalue: &str,
    ) -> Result<(), LowCError> {
        match storage {
            ElementStorage::Direct { c_type, .. } => {
                self.line(format!(
                    "memcpy({slot_expr}, &{value_lvalue}, sizeof({c_type}));"
                ));
            }
            ElementStorage::WordBoxed { c_type, .. } => {
                let box_var = self.next_temp();
                self.line(format!(
                    "{c_type} *{box_var} = ({c_type} *)emela_low_box_copy(ctx, &{value_lvalue}, sizeof({c_type}));"
                ));
                self.line(format!(
                    "memcpy({slot_expr}, &{box_var}, sizeof({box_var}));"
                ));
            }
        }
        Ok(())
    }

    fn emit_instruction(
        &mut self,
        block: BlockId,
        inst_index: usize,
        inst: &Instruction,
    ) -> Result<(), LowCError> {
        self.current_block = block;
        let result = inst.result;
        match &inst.op {
            InstOp::Const(value) => {
                let Some(result) = result else {
                    return Err(
                        self.error(LowCErrorKind::UnsupportedOperation, "Const without result")
                    );
                };
                let var = value_var(result);
                match value {
                    Const::Int(_) | Const::Bool(_) => {
                        let literal = int32_literal(value);
                        self.line(format!("{var} = {literal};"));
                    }
                    Const::FloatBits(bits) => {
                        self.line(format!("{var} = {};", float_literal(*bits)));
                    }
                    Const::String(text) => {
                        let literal = names::string_literal(text.as_bytes());
                        self.line(format!(
                            "{var} = (em_low_str){{ {literal}, INT32_C({}) }};",
                            text.len()
                        ));
                    }
                }
                self.emit_region_tag(result)?;
            }
            InstOp::Binary { op, lhs, rhs } => {
                let result = result.ok_or_else(|| {
                    self.error(LowCErrorKind::UnsupportedOperation, "Binary without result")
                })?;
                let lhs_is_bool = matches!(self.value_type(*lhs)?, Type::Bool);
                let rhs_is_bool = matches!(self.value_type(*rhs)?, Type::Bool);
                match op {
                    BinaryOp::Add => {
                        let line = format!(
                            "{} = emela_low_i32_add({}, {});",
                            value_var(result),
                            value_var(*lhs),
                            value_var(*rhs)
                        );
                        self.line(line);
                    }
                    BinaryOp::Sub => {
                        let line = format!(
                            "{} = emela_low_i32_sub({}, {});",
                            value_var(result),
                            value_var(*lhs),
                            value_var(*rhs)
                        );
                        self.line(line);
                    }
                    BinaryOp::Mul => {
                        let line = format!(
                            "{} = emela_low_i32_mul({}, {});",
                            value_var(result),
                            value_var(*lhs),
                            value_var(*rhs)
                        );
                        self.line(line);
                    }
                    BinaryOp::Rem => {
                        let line = format!(
                            "{} = emela_low_i32_rem(ctx, {}, {});",
                            value_var(result),
                            value_var(*lhs),
                            value_var(*rhs)
                        );
                        self.line(line);
                        self.emit_status_check();
                    }
                    BinaryOp::And => {
                        if !lhs_is_bool || !rhs_is_bool {
                            return Err(self.error(
                                LowCErrorKind::UnsupportedOperation,
                                "Binary And operands must be Bool",
                            ));
                        }
                        let line = format!(
                            "{} = (({} != 0) && ({} != 0)) ? INT32_C(1) : INT32_C(0);",
                            value_var(result),
                            value_var(*lhs),
                            value_var(*rhs)
                        );
                        self.line(line);
                    }
                    BinaryOp::Or => {
                        if !lhs_is_bool || !rhs_is_bool {
                            return Err(self.error(
                                LowCErrorKind::UnsupportedOperation,
                                "Binary Or operands must be Bool",
                            ));
                        }
                        let line = format!(
                            "{} = (({} != 0) || ({} != 0)) ? INT32_C(1) : INT32_C(0);",
                            value_var(result),
                            value_var(*lhs),
                            value_var(*rhs)
                        );
                        self.line(line);
                    }
                    BinaryOp::Eq => {
                        let line = format!(
                            "{} = ({} == {}) ? INT32_C(1) : INT32_C(0);",
                            value_var(result),
                            value_var(*lhs),
                            value_var(*rhs)
                        );
                        self.line(line);
                    }
                    BinaryOp::Ne => {
                        let line = format!(
                            "{} = ({} != {}) ? INT32_C(1) : INT32_C(0);",
                            value_var(result),
                            value_var(*lhs),
                            value_var(*rhs)
                        );
                        self.line(line);
                    }
                    BinaryOp::Lt => {
                        let line = format!(
                            "{} = ({} < {}) ? INT32_C(1) : INT32_C(0);",
                            value_var(result),
                            value_var(*lhs),
                            value_var(*rhs)
                        );
                        self.line(line);
                    }
                    BinaryOp::Le => {
                        let line = format!(
                            "{} = ({} <= {}) ? INT32_C(1) : INT32_C(0);",
                            value_var(result),
                            value_var(*lhs),
                            value_var(*rhs)
                        );
                        self.line(line);
                    }
                    BinaryOp::Gt => {
                        let line = format!(
                            "{} = ({} > {}) ? INT32_C(1) : INT32_C(0);",
                            value_var(result),
                            value_var(*lhs),
                            value_var(*rhs)
                        );
                        self.line(line);
                    }
                    BinaryOp::Ge => {
                        let line = format!(
                            "{} = ({} >= {}) ? INT32_C(1) : INT32_C(0);",
                            value_var(result),
                            value_var(*lhs),
                            value_var(*rhs)
                        );
                        self.line(line);
                    }
                }
                self.emit_region_tag(result)?;
            }
            InstOp::Unary { op, operand } => {
                let result = result.ok_or_else(|| {
                    self.error(LowCErrorKind::UnsupportedOperation, "Unary without result")
                })?;
                match op {
                    UnaryOp::Neg => {
                        self.line(format!(
                            "{} = emela_low_i32_neg({});",
                            value_var(result),
                            value_var(*operand)
                        ));
                    }
                    UnaryOp::Not => {
                        self.line(format!(
                            "{} = ({} == 0) ? INT32_C(1) : INT32_C(0);",
                            value_var(result),
                            value_var(*operand)
                        ));
                    }
                }
                self.emit_region_tag(result)?;
            }
            InstOp::FloatBinary { op, lhs, rhs } => {
                let result = result.ok_or_else(|| {
                    self.error(
                        LowCErrorKind::UnsupportedOperation,
                        "FloatBinary without result",
                    )
                })?;
                let l = value_var(*lhs);
                let r = value_var(*rhs);
                let out_var = value_var(result);
                let line = match op {
                    FloatOp::Add => format!("{out_var} = {l} + {r};"),
                    FloatOp::Sub => format!("{out_var} = {l} - {r};"),
                    FloatOp::Mul => format!("{out_var} = {l} * {r};"),
                    FloatOp::Div => format!("{out_var} = {l} / {r};"),
                    FloatOp::Eq => format!("{out_var} = ({l} == {r}) ? INT32_C(1) : INT32_C(0);"),
                    FloatOp::Ne => format!("{out_var} = ({l} != {r}) ? INT32_C(1) : INT32_C(0);"),
                    FloatOp::Lt => format!("{out_var} = ({l} < {r}) ? INT32_C(1) : INT32_C(0);"),
                    FloatOp::Le => format!("{out_var} = ({l} <= {r}) ? INT32_C(1) : INT32_C(0);"),
                    FloatOp::Gt => format!("{out_var} = ({l} > {r}) ? INT32_C(1) : INT32_C(0);"),
                    FloatOp::Ge => format!("{out_var} = ({l} >= {r}) ? INT32_C(1) : INT32_C(0);"),
                };
                self.line(line);
                self.emit_region_tag(result)?;
            }
            InstOp::FloatNeg { value } => {
                let result = result.ok_or_else(|| {
                    self.error(
                        LowCErrorKind::UnsupportedOperation,
                        "FloatNeg without result",
                    )
                })?;
                self.line(format!(
                    "{} = emela_low_fneg({});",
                    value_var(result),
                    value_var(*value)
                ));
                self.emit_region_tag(result)?;
            }
            InstOp::Sqrt { value } => {
                let result = result.ok_or_else(|| {
                    self.error(LowCErrorKind::UnsupportedOperation, "Sqrt without result")
                })?;
                self.line(format!(
                    "{} = sqrt({});",
                    value_var(result),
                    value_var(*value)
                ));
                self.emit_region_tag(result)?;
            }
            InstOp::ArrayLen { array } => {
                let result = result.ok_or_else(|| {
                    self.error(
                        LowCErrorKind::UnsupportedOperation,
                        "ArrayLen without result",
                    )
                })?;
                match self.value_type(*array)? {
                    Type::Array(_) => {
                        self.line(format!(
                            "{} = emela_low_array_len(ctx, {});",
                            value_var(result),
                            value_var(*array)
                        ));
                        self.emit_status_check();
                    }
                    Type::String => {
                        self.line(format!(
                            "{} = {}.len;",
                            value_var(result),
                            value_var(*array)
                        ));
                    }
                    other => {
                        return Err(self.error(
                            LowCErrorKind::UnsupportedOperation,
                            format!("ArrayLen operand has type {other}"),
                        ));
                    }
                }
                self.emit_region_tag(result)?;
            }
            InstOp::ArrayGet { array, index, .. } | InstOp::ArrayGetProven { array, index } => {
                let result = result.ok_or_else(|| {
                    self.error(
                        LowCErrorKind::UnsupportedOperation,
                        "ArrayGet without result",
                    )
                })?;
                let (elem, layout) = self.array_layout_for_value(*array, "ArrayGet array")?;
                let storage = element_layout_info(self.table, &self.function.name, &elem, &layout)?;
                self.emit_array_get(*array, *index, result, &storage, &elem)?;
            }
            InstOp::ArraySetUnique {
                array,
                index,
                value,
                ..
            } => {
                let result = result.ok_or_else(|| {
                    self.error(
                        LowCErrorKind::UnsupportedOperation,
                        "ArraySetUnique without result",
                    )
                })?;
                let (elem, layout) = self.array_layout_for_value(*array, "ArraySetUnique array")?;
                let storage = element_layout_info(self.table, &self.function.name, &elem, &layout)?;
                let slot = self.next_temp();
                let slot_helper = if self.function.static_pure_data {
                    "emela_low_array_set_static_slot"
                } else {
                    "emela_low_array_set_unique_slot"
                };
                self.line(format!(
                    "unsigned char *{slot} = {slot_helper}(ctx, {}, {}, {}, {});",
                    value_var(*array),
                    value_var(*index),
                    storage.elem_size(),
                    storage.elem_mode()
                ));
                self.emit_status_check();
                let old_name = self.next_temp();
                let elem_ty = self.value_type(*value)?.clone();
                let c_ty = storage.c_type().to_owned();
                self.line(format!("{c_ty} {old_name} = {{0}};"));
                self.emit_load_slot(&storage, &slot.clone(), &old_name)?;
                self.emit_retain(&elem_ty, &value_var(*value));
                self.emit_release(&elem_ty, &old_name);
                self.emit_store_slot(&storage, &slot, &value_var(*value))?;
                self.line(format!("{} = {};", value_var(result), value_var(*array)));
                self.emit_region_tag(result)?;
            }
            InstOp::ArraySetCopy {
                array,
                index,
                value,
                ..
            } => {
                let result = result.ok_or_else(|| {
                    self.error(
                        LowCErrorKind::UnsupportedOperation,
                        "ArraySetCopy without result",
                    )
                })?;
                let (elem, layout) = self.array_layout_for_value(*array, "ArraySetCopy array")?;
                let storage = element_layout_info(self.table, &self.function.name, &elem, &layout)?;
                self.bump_copy();
                let copy = self.next_temp();
                if self.function.static_pure_data {
                    let array_ty = self.value_type(*array)?.clone();
                    let copied = copy_value_expr_skipping(
                        self.table,
                        &array_ty,
                        &value_var(*array),
                        &value_var(*index),
                    );
                    self.line(format!("em_low_array *{copy} = {copied};"));
                    self.emit_status_check();
                    let slot_at = self.next_temp();
                    self.line(format!(
                        "unsigned char *{slot_at} = emela_low_array_set_static_slot(ctx, {copy}, {}, {}, {});",
                        value_var(*index),
                        storage.elem_size(),
                        storage.elem_mode()
                    ));
                    self.emit_status_check();
                    self.emit_store_slot(&storage, &slot_at, &value_var(*value))?;
                    self.line(format!("{} = {copy};", value_var(result)));
                    self.emit_region_tag(result)?;
                } else {
                    self.line(format!(
                        "em_low_array *{copy} = emela_low_array_copy_checked(ctx, {}, {}, {}, {});",
                        value_var(*array),
                        value_var(*index),
                        storage.elem_size(),
                        storage.elem_mode()
                    ));
                    self.emit_status_check();
                    let elem_ty = self.value_type(*value)?.clone();
                    let c_ty = storage.c_type().to_owned();
                    let loop_index = self.next_temp();
                    self.line(format!(
                    "for (int32_t {loop_index} = 0; {loop_index} < {copy}->len; {loop_index}++) {{"
                ));
                    let slot = self.next_temp();
                    self.line(format!(
                        "  unsigned char *{slot} = {copy}->data + (size_t){loop_index} * {};",
                        storage.elem_size()
                    ));
                    let element = self.next_temp();
                    self.line(format!("  {c_ty} {element} = {{0}};"));
                    let old_out = self.out.len();
                    self.emit_load_slot(&storage, &slot, &element)?;
                    // Indent the load statements inside the loop body.
                    let added = self.out.split_off(old_out);
                    for line in added.lines() {
                        self.out.push_str("  ");
                        self.out.push_str(line.trim_start());
                        self.out.push('\n');
                    }
                    let retain_index = self.out.len();
                    self.emit_retain(&elem_ty, &element);
                    let added = self.out.split_off(retain_index);
                    for line in added.lines() {
                        self.out.push_str("  ");
                        self.out.push_str(line.trim_start());
                        self.out.push('\n');
                    }
                    self.line("}");
                    self.emit_retain(&elem_ty, &value_var(*value));
                    let old_name = self.next_temp();
                    self.line(format!("{c_ty} {old_name} = {{0}};"));
                    let slot_at = self.next_temp();
                    self.line(format!(
                        "unsigned char *{slot_at} = {copy}->data + (size_t){} * {};",
                        value_var(*index),
                        storage.elem_size()
                    ));
                    self.emit_load_slot(&storage, &slot_at, &old_name)?;
                    self.emit_store_slot(&storage, &slot_at, &value_var(*value))?;
                    self.emit_release(&elem_ty, &old_name);
                    self.line(format!("{} = {copy};", value_var(result)));
                    self.emit_region_tag(result)?;
                }
            }
            InstOp::ArrayRepeat { value, len } => {
                let result = result.ok_or_else(|| {
                    self.error(
                        LowCErrorKind::UnsupportedOperation,
                        "ArrayRepeat without result",
                    )
                })?;
                let result_ty = self.value_type(result)?.clone();
                let Type::Array(elem) = &result_ty else {
                    return Err(self.error(
                        LowCErrorKind::UnsupportedOperation,
                        "ArrayRepeat result is not an Array",
                    ));
                };
                let layout = self.function.values[result]
                    .facts
                    .element_layout
                    .clone()
                    .ok_or_else(|| {
                        self.error(
                            LowCErrorKind::UnsupportedLayout,
                            "ArrayRepeat result has no element layout",
                        )
                    })?;
                let storage = element_layout_info(self.table, &self.function.name, elem, &layout)?;
                self.bump_alloc();
                let result_var = value_var(result);
                let count = self.next_temp();
                self.line(format!(
                    "int32_t {count} = ({}) > 0 ? ({}) : INT32_C(0);",
                    value_var(*len),
                    value_var(*len)
                ));
                self.line(format!(
                    "{result_var} = emela_low_array_new(ctx, {count}, {}, {});",
                    storage.elem_size(),
                    storage.elem_mode()
                ));
                self.line(format!("if ({count} > 0) {{"));
                self.line(format!(
                    "  for (int32_t {count}_i = 0; {count}_i < {count}; {count}_i++) {{"
                ));
                let elem_ty = self.value_type(*value)?.clone();
                let slot_value =
                    if self.function.static_pure_data && type_needs_copy_helper(&elem_ty) {
                        let elem_var = self.next_temp();
                        let c_ty = self.table.c_type(&elem_ty);
                        let copied = copy_value_expr(self.table, &elem_ty, &value_var(*value));
                        self.out
                            .push_str(&format!("    {c_ty} {elem_var} = {copied};\n"));
                        self.out
                            .push_str("    if (ctx->status != EM_LOW_OK) { return; }\n");
                        elem_var
                    } else {
                        let retain_start = self.out.len();
                        self.emit_retain(&elem_ty, &value_var(*value));
                        let added = self.out.split_off(retain_start);
                        for line in added.lines() {
                            self.out.push_str("    ");
                            self.out.push_str(line.trim_start());
                            self.out.push('\n');
                        }
                        value_var(*value)
                    };
                let slot = self.next_temp();
                self.line(format!(
                    "    unsigned char *{slot} = {result_var}->data + (size_t){count}_i * {};",
                    storage.elem_size()
                ));
                let store_start = self.out.len();
                self.emit_store_slot(&storage, &slot, &slot_value)?;
                let added = self.out.split_off(store_start);
                for line in added.lines() {
                    self.out.push_str("    ");
                    self.out.push_str(line.trim_start());
                    self.out.push('\n');
                }
                self.line("  }");
                self.line("}");
                self.emit_region_tag(result)?;
            }
            InstOp::ArrayFromList { elems } => {
                let result = result.ok_or_else(|| {
                    self.error(
                        LowCErrorKind::UnsupportedOperation,
                        "ArrayFromList without result",
                    )
                })?;
                let result_ty = self.value_type(result)?.clone();
                let Type::Array(elem) = &result_ty else {
                    return Err(self.error(
                        LowCErrorKind::UnsupportedOperation,
                        "ArrayFromList result is not an Array",
                    ));
                };
                let layout = self.function.values[result]
                    .facts
                    .element_layout
                    .clone()
                    .ok_or_else(|| {
                        self.error(
                            LowCErrorKind::UnsupportedLayout,
                            "ArrayFromList result has no element layout",
                        )
                    })?;
                let storage = element_layout_info(self.table, &self.function.name, elem, &layout)?;
                self.bump_alloc();
                let result_var = value_var(result);
                self.line(format!(
                    "{result_var} = emela_low_array_new(ctx, INT32_C({}), {}, {});",
                    elems.len(),
                    storage.elem_size(),
                    storage.elem_mode()
                ));
                for (index, elem_value) in elems.iter().enumerate() {
                    let elem_ty = self.value_type(*elem_value)?.clone();
                    let slot_value = if self.function.static_pure_data
                        && type_needs_copy_helper(&elem_ty)
                    {
                        let elem_var = self.next_temp();
                        let c_ty = self.table.c_type(&elem_ty);
                        let copied = copy_value_expr(self.table, &elem_ty, &value_var(*elem_value));
                        self.line(format!("{c_ty} {elem_var} = {copied};"));
                        self.emit_status_check();
                        elem_var
                    } else {
                        self.emit_retain(&elem_ty, &value_var(*elem_value));
                        value_var(*elem_value)
                    };
                    let slot = self.next_temp();
                    self.line(format!(
                        "unsigned char *{slot} = {result_var}->data + (size_t){index} * {};",
                        storage.elem_size()
                    ));
                    self.emit_store_slot(&storage, &slot, &slot_value)?;
                }
                self.emit_region_tag(result)?;
            }
            InstOp::RecordNew { fields } => {
                let result = result.ok_or_else(|| {
                    self.error(
                        LowCErrorKind::UnsupportedOperation,
                        "RecordNew without result",
                    )
                })?;
                let result_ty = self.value_type(result)?.clone();
                let Type::Record(field_tys) = &result_ty else {
                    return Err(self.error(
                        LowCErrorKind::UnsupportedOperation,
                        "RecordNew result is not a Record",
                    ));
                };
                if fields.len() != field_tys.len() {
                    return Err(self.error(
                        LowCErrorKind::UnsupportedOperation,
                        "RecordNew field count mismatch",
                    ));
                }
                for field in fields {
                    let field_ty = self.value_type(*field)?.clone();
                    self.emit_retain(&field_ty, &value_var(*field));
                }
                self.line(format!(
                    "{} = ({}){{0}};",
                    value_var(result),
                    self.table.c_type(&result_ty)
                ));
                for (field_index, field) in fields.iter().enumerate() {
                    self.line(format!(
                        "{}.f{} = {};",
                        value_var(result),
                        field_index,
                        value_var(*field)
                    ));
                }
                self.emit_region_tag(result)?;
            }
            InstOp::RecordGet { base, index } => {
                let result = result.ok_or_else(|| {
                    self.error(
                        LowCErrorKind::UnsupportedOperation,
                        "RecordGet without result",
                    )
                })?;
                let base_ty = self.value_type(*base)?.clone();
                let Type::Record(field_tys) = &base_ty else {
                    return Err(self.error(
                        LowCErrorKind::UnsupportedOperation,
                        "RecordGet base is not a Record",
                    ));
                };
                let field_ty = field_tys.get(*index).cloned().ok_or_else(|| {
                    self.error(
                        LowCErrorKind::UnsupportedOperation,
                        format!("RecordGet index {index} out of range"),
                    )
                })?;
                self.line(format!(
                    "{} = {}.f{};",
                    value_var(result),
                    value_var(*base),
                    index
                ));
                if self.extraction_owns_reference(result) {
                    self.emit_retain(&field_ty, &value_var(result));
                }
                self.emit_region_tag(result)?;
            }
            InstOp::OwnershipUnique { value } => {
                let result = result.ok_or_else(|| {
                    self.error(
                        LowCErrorKind::UnsupportedOperation,
                        "OwnershipUnique without result",
                    )
                })?;
                self.bump_ownership_probe();
                self.line(format!(
                    "{} = emela_low_array_ownership_unique(ctx, {}) ? INT32_C(1) : INT32_C(0);",
                    value_var(result),
                    value_var(*value)
                ));
                self.emit_status_check();
                self.emit_region_tag(result)?;
            }
            InstOp::StringAppend { lhs, rhs } => {
                let result = result.ok_or_else(|| {
                    self.error(
                        LowCErrorKind::UnsupportedOperation,
                        "StringAppend without result",
                    )
                })?;
                self.line(format!(
                    "{} = emela_low_string_append(ctx, {}, {});",
                    value_var(result),
                    value_var(*lhs),
                    value_var(*rhs)
                ));
                self.emit_region_tag(result)?;
            }
            InstOp::Share { value } => {
                let result = result.ok_or_else(|| {
                    self.error(LowCErrorKind::UnsupportedOperation, "Share without result")
                })?;
                self.bump_share();
                self.line(format!(
                    "{} = emela_low_array_share(ctx, {});",
                    value_var(result),
                    value_var(*value)
                ));
                self.emit_status_check();
                self.emit_region_tag(result)?;
            }
            InstOp::EnumNew { variant, fields } => {
                let result = result.ok_or_else(|| {
                    self.error(
                        LowCErrorKind::UnsupportedOperation,
                        "EnumNew without result",
                    )
                })?;
                let result_ty = self.value_type(result)?.clone();
                let Type::Sum(variants) = &result_ty else {
                    return Err(self.error(
                        LowCErrorKind::UnsupportedOperation,
                        "EnumNew result is not a Sum",
                    ));
                };
                let variant_tys = variants.get(*variant).ok_or_else(|| {
                    self.error(
                        LowCErrorKind::UnsupportedOperation,
                        format!("EnumNew variant {variant} out of range"),
                    )
                })?;
                if fields.len() != variant_tys.len() {
                    return Err(self.error(
                        LowCErrorKind::UnsupportedOperation,
                        "EnumNew field count mismatch",
                    ));
                }
                for field in fields {
                    let field_ty = self.value_type(*field)?.clone();
                    self.emit_retain(&field_ty, &value_var(*field));
                }
                let c_ty = self.table.c_type(&result_ty);
                self.line(format!("{} = ({}){{0}};", value_var(result), c_ty));
                self.line(format!("{}.tag = INT32_C({variant});", value_var(result)));
                for (field_index, field) in fields.iter().enumerate() {
                    self.line(format!(
                        "{}.u.v{variant}.f{} = {};",
                        value_var(result),
                        field_index,
                        value_var(*field)
                    ));
                }
                self.emit_region_tag(result)?;
            }
            InstOp::EnumTag { value } => {
                let result = result.ok_or_else(|| {
                    self.error(
                        LowCErrorKind::UnsupportedOperation,
                        "EnumTag without result",
                    )
                })?;
                self.line(format!(
                    "{} = {}.tag;",
                    value_var(result),
                    value_var(*value)
                ));
                self.emit_region_tag(result)?;
            }
            InstOp::EnumField {
                value,
                variant,
                index,
            } => {
                let result = result.ok_or_else(|| {
                    self.error(
                        LowCErrorKind::UnsupportedOperation,
                        "EnumField without result",
                    )
                })?;
                let value_ty = self.value_type(*value)?.clone();
                let Type::Sum(variants) = &value_ty else {
                    return Err(self.error(
                        LowCErrorKind::UnsupportedOperation,
                        "EnumField value is not a Sum",
                    ));
                };
                let field_ty = variants
                    .get(*variant)
                    .and_then(|fields| fields.get(*index))
                    .cloned()
                    .ok_or_else(|| {
                        self.error(
                            LowCErrorKind::UnsupportedOperation,
                            format!("EnumField variant {variant} field {index} out of range"),
                        )
                    })?;
                self.line(format!(
                    "if ({}.tag != INT32_C({variant})) {{ emela_low_set_invalid(ctx, \"EnumField variant does not match value\"); return; }}",
                    value_var(*value)
                ));
                self.line(format!(
                    "{} = {}.u.v{variant}.f{};",
                    value_var(result),
                    value_var(*value),
                    index
                ));
                if self.extraction_owns_reference(result) {
                    self.emit_retain(&field_ty, &value_var(result));
                }
                self.emit_region_tag(result)?;
            }
            InstOp::Drop { value } => {
                self.line(format!(
                    "emela_low_trace_drop(ctx, UINT32_C({}));",
                    u32::from(value.into_raw())
                ));
                let value_ty = self.value_type(*value)?.clone();
                if matches!(value_ty, Type::Array(_)) {
                    self.bump_drop();
                    self.line(format!("emela_low_array_drop(ctx, {});", value_var(*value)));
                    self.emit_status_check();
                } else if !matches!(
                    value_ty,
                    Type::String | Type::Record(_) | Type::Sum(_) | Type::Error
                ) {
                    return Err(self.error(
                        LowCErrorKind::UnsupportedOperation,
                        format!("Drop operand has unsupported type {value_ty}"),
                    ));
                }
            }
            InstOp::Move { value } => {
                let result = result.ok_or_else(|| {
                    self.error(LowCErrorKind::UnsupportedOperation, "Move without result")
                })?;
                let value_ty = self.value_type(*value)?.clone();
                self.emit_check_live(&value_ty, &value_var(*value));
                self.line(format!("{} = {};", value_var(result), value_var(*value)));
                self.emit_region_tag(result)?;
            }
            InstOp::CopyValue { value } => {
                let result = result.ok_or_else(|| {
                    self.error(
                        LowCErrorKind::UnsupportedOperation,
                        "CopyValue without result",
                    )
                })?;
                let value_ty = self.value_type(*value)?.clone();
                self.bump_value_copy();
                let expr = if matches!(value_ty, Type::Array(_) | Type::Record(_) | Type::Sum(_))
                    && type_needs_copy_helper(&value_ty)
                {
                    match &value_ty {
                        Type::Array(_) => {
                            copy_value_expr(self.table, &value_ty, &value_var(*value))
                        }
                        Type::Record(_) | Type::Sum(_) => format!(
                            "emela_low_copy_t{}(ctx, &{})",
                            self.table.index_of(&value_ty),
                            value_var(*value)
                        ),
                        _ => value_var(*value),
                    }
                } else {
                    value_var(*value)
                };
                self.line(format!("{} = {expr};", value_var(result)));
                if type_needs_copy_helper(&value_ty) {
                    self.emit_status_check();
                }
                self.emit_region_tag(result)?;
            }
            InstOp::Alias { value } => {
                let result = result.ok_or_else(|| {
                    self.error(LowCErrorKind::UnsupportedOperation, "Alias without result")
                })?;
                let value_ty = self.value_type(*value)?.clone();
                self.emit_check_live(&value_ty, &value_var(*value));
                self.line(format!("{} = {};", value_var(result), value_var(*value)));
                self.emit_region_tag(result)?;
            }
            InstOp::RegionReset { region } => {
                let raw = u32::from(region.into_raw()) as usize;
                let global = self.region_ids.get(raw).copied().ok_or_else(|| {
                    self.error(
                        LowCErrorKind::InvalidModule,
                        format!("RegionReset names missing region {region:?}"),
                    )
                })?;
                self.bump_reset();
                self.line(format!(
                    "emela_low_region_reset(ctx, region_frame, {global});"
                ));
            }
            InstOp::DirectCall { callee, args } => {
                self.emit_direct_call(block, inst_index, result, callee, args)?;
            }
            InstOp::ReprConvert { value, .. } => {
                let result = result.ok_or_else(|| {
                    self.error(
                        LowCErrorKind::UnsupportedOperation,
                        "ReprConvert without result",
                    )
                })?;
                self.line(format!("{} = {};", value_var(result), value_var(*value)));
                self.emit_region_tag(result)?;
            }
            InstOp::Observe(event) => {
                let has_detail = event.detail.is_some();
                let (detail, detail_len) = match &event.detail {
                    Some(detail) => (names::string_literal(detail.as_bytes()), detail.len()),
                    None => ("NULL".to_owned(), 0),
                };
                self.line(format!(
                    "emela_low_observe(ctx, {}, UINT32_C({}), {}, {detail}, (size_t){detail_len});",
                    observation_code(&event.kind),
                    event.order.0,
                    if has_detail { "true" } else { "false" }
                ));
            }
        }
        Ok(())
    }

    fn emit_array_get(
        &mut self,
        array: ValueId,
        index: ValueId,
        result: ValueId,
        storage: &ElementStorage,
        elem_ty: &Type,
    ) -> Result<(), LowCError> {
        let result_var = value_var(result);
        let raw_size_ty = storage.c_type().to_owned();
        let raw = self.next_temp();
        let elem_size = storage.elem_size().to_owned();
        match storage {
            ElementStorage::Direct { .. } => {
                self.line(format!("{raw_size_ty} {raw} = {{0}};"));
                self.line(format!(
                    "emela_low_array_get(ctx, {}, {}, {elem_size}, {}, &{raw});",
                    value_var(array),
                    value_var(index),
                    storage.elem_mode()
                ));
                self.emit_status_check();
                self.line(format!("{result_var} = {raw};"));
            }
            ElementStorage::WordBoxed { .. } => {
                let boxed = self.next_temp();
                self.line(format!("{raw_size_ty} *{boxed} = NULL;"));
                self.line(format!(
                    "emela_low_array_get(ctx, {}, {}, {elem_size}, {}, &{boxed});",
                    value_var(array),
                    value_var(index),
                    storage.elem_mode()
                ));
                self.emit_status_check();
                self.line(format!(
                    "if ({boxed} == NULL) {{ emela_low_set_invalid(ctx, \"missing boxed array element\"); return; }}"
                ));
                self.line(format!("{result_var} = *{boxed};"));
            }
        }
        if self.extraction_owns_reference(result) {
            self.emit_retain(elem_ty, &result_var);
        }
        self.emit_region_tag(result)?;
        Ok(())
    }

    fn extraction_owns_reference(&self, result: ValueId) -> bool {
        self.function.value_exists(result)
            && self.function.values[result].facts.ty.holds_heap_reference()
            && matches!(
                self.function.values[result].facts.ownership,
                Some(Ownership::Owned | Ownership::Unique | Ownership::Shared)
            )
    }

    fn emit_direct_call(
        &mut self,
        block: BlockId,
        inst_index: usize,
        result: Option<ValueId>,
        callee: &SmolStr,
        args: &[ValueId],
    ) -> Result<(), LowCError> {
        let module = self.module.ok_or_else(|| {
            self.error(
                LowCErrorKind::UnsupportedCall,
                format!("DirectCall to {callee} requires a materialised module"),
            )
        })?;
        let records: Vec<usize> = module
            .calls
            .iter()
            .enumerate()
            .filter(|(_, call)| {
                call.caller == self.function_index
                    && call.block == block
                    && call.instruction == inst_index
                    && call.args == args
                    && call.result == result
            })
            .map(|(idx, _)| idx)
            .collect();
        if records.len() != 1 {
            return Err(self.error(
                LowCErrorKind::UnsupportedCall,
                format!(
                    "DirectCall to {callee} has {} matching MaterializedCall records, expected one",
                    records.len()
                ),
            ));
        }
        let record = &module.calls[records[0]];
        let callee_function = module.functions.get(record.callee).ok_or_else(|| {
            self.error(
                LowCErrorKind::UnsupportedCall,
                format!("DirectCall callee index {} is out of range", record.callee),
            )
        })?;
        if callee_function.function.name != *callee {
            return Err(self.error(
                LowCErrorKind::UnsupportedCall,
                format!(
                    "DirectCall target {callee} does not match callee {}",
                    callee_function.function.name
                ),
            ));
        }
        if record.arg_conventions.len() != args.len() {
            return Err(self.error(
                LowCErrorKind::UnsupportedCall,
                format!(
                    "call record has {} argument conventions for {} arguments",
                    record.arg_conventions.len(),
                    args.len()
                ),
            ));
        }
        if record.result.is_none() && result.is_none() {
            match record.result_convention {
                Some(emela_ir::plan::Convention::Value | emela_ir::plan::Convention::Unique) => {
                    let ret_ty = &callee_function.function.ret_ty;
                    if ret_ty.holds_heap_reference() {
                        return Err(self.error(
                            LowCErrorKind::UnsupportedCall,
                            format!(
                                "resultless direct call with a Value/Unique result convention cannot discard heap-bearing callee result type {ret_ty}; require a result slot"
                            ),
                        ));
                    }
                }
                _ => {
                    // The module verifier already rejects this; keep the emitter's own structured
                    // check so a direct caller of the emitter gets a clear refusal.
                    return Err(self.error(
                        LowCErrorKind::UnsupportedCall,
                        "resultless direct call uses a non-Value/Unique result convention",
                    ));
                }
            }
        }
        // Match the reference evaluator's direct-call nesting limit before argument export. The
        // counter is decremented after the callee returns so sibling calls reuse the same depth.
        self.line(
            "if (ctx->call_depth >= EM_LOW_MAX_CALL_DEPTH) { emela_low_set_invalid(ctx, \"direct call nesting exceeds 64\"); return; }",
        );
        for arg in args {
            let arg_ty = self.value_type(*arg)?.clone();
            self.emit_export_check_live(&arg_ty, &value_var(*arg));
        }
        let mut arg_exprs: Vec<String> = Vec::with_capacity(args.len());
        for (index, arg) in args.iter().enumerate() {
            let arg_ty = self.value_type(*arg)?.clone();
            let convention = record.arg_conventions[index];
            match convention {
                emela_ir::plan::Convention::Value => {
                    if arg_ty.holds_heap_reference() {
                        return Err(self.error(
                            LowCErrorKind::UnsupportedCall,
                            format!(
                                "value convention cannot pass heap-bearing argument type {arg_ty}"
                            ),
                        ));
                    }
                    arg_exprs.push(value_var(*arg));
                }
                emela_ir::plan::Convention::ReferenceCounted
                | emela_ir::plan::Convention::Deopt => {
                    if holds_array_ref(&arg_ty) {
                        if !type_needs_copy_helper(&arg_ty) {
                            return Err(self.error(
                                LowCErrorKind::UnsupportedOperation,
                                format!("no copy helper for call argument type {arg_ty}"),
                            ));
                        }
                        let temp = self.next_temp();
                        let source = value_var(*arg);
                        let copy_call = match &arg_ty {
                            Type::Array(_) => format!(
                                "emela_low_copy_t{}(ctx, {source})",
                                self.table.index_of(&arg_ty)
                            ),
                            _ => format!(
                                "emela_low_copy_t{}(ctx, &{source})",
                                self.table.index_of(&arg_ty)
                            ),
                        };
                        self.line(format!(
                            "{} {temp} = {copy_call};",
                            self.table.c_type(&arg_ty)
                        ));
                        self.emit_status_check();
                        arg_exprs.push(temp);
                    } else {
                        arg_exprs.push(value_var(*arg));
                    }
                    if arg_ty.holds_heap_reference() {
                        self.bump_boundary_copy();
                    }
                }
                _ => arg_exprs.push(value_var(*arg)),
            }
        }
        self.bump_call();
        let callee_symbol = c_function_symbol(record.callee, &callee_function.function.name);
        let ret_ty = callee_function.function.ret_ty.clone();
        let out_var = self.next_temp();
        self.line(format!("{} {out_var} = {{0}};", self.table.c_type(&ret_ty)));
        let args_text = arg_exprs.join(", ");
        self.line("ctx->call_depth++;");
        if args_text.is_empty() {
            self.line(format!("{callee_symbol}(ctx, &{out_var});"));
        } else {
            self.line(format!("{callee_symbol}(ctx, {args_text}, &{out_var});"));
        }
        self.line("ctx->call_depth--;");
        self.emit_status_check();
        if let Some(result) = result {
            let result_ty = self.value_type(result)?.clone();
            if result_ty != ret_ty {
                return Err(self.error(
                    LowCErrorKind::UnsupportedCall,
                    "direct call result type disagrees with callee return type",
                ));
            }
            self.line(format!("{} = {out_var};", value_var(result)));
            self.emit_region_tag(result)?;
        }
        Ok(())
    }

    fn emit_branch(&mut self, branch: &emela_ir::ir::Branch) -> Result<(), LowCError> {
        if !self.function.block_exists(branch.target) {
            return Err(self.error(
                LowCErrorKind::InvalidModule,
                format!("branch target {:?} does not exist", branch.target),
            ));
        }
        let target = &self.function.blocks[branch.target];
        if target.params.len() != branch.args.len() {
            return Err(self.error(
                LowCErrorKind::InvalidModule,
                format!(
                    "branch to {:?} passes {} arguments for {} parameters",
                    branch.target,
                    branch.args.len(),
                    target.params.len()
                ),
            ));
        }
        if branch.args.is_empty() {
            self.line(format!("goto {};", block_label(branch.target)));
            return Ok(());
        }
        for (i, arg) in branch.args.iter().enumerate() {
            let param = target.params[i];
            let arg_ty = self.value_type(*arg)?;
            let param_ty = self.value_type(param)?;
            if arg_ty != param_ty {
                return Err(self.error(
                    LowCErrorKind::InvalidModule,
                    format!("branch argument {i} type {arg_ty} differs from parameter {param_ty}"),
                ));
            }
        }
        // Simultaneous assignment through block-scoped temporaries prevents a clobber when a
        // branch permutes parameters. C11 allows these declarations among statements.
        let temps: Vec<String> = (0..branch.args.len()).map(|_| self.next_temp()).collect();
        for (i, temp) in temps.iter().enumerate() {
            let arg = branch.args[i];
            let ty = self.value_type(arg)?.clone();
            self.line(format!(
                "{} {temp} = {};",
                self.table.c_type(&ty),
                value_var(arg)
            ));
        }
        for (i, temp) in temps.iter().enumerate() {
            let target_param = target.params[i];
            self.line(format!("{} = {temp};", value_var(target_param)));
        }
        self.line(format!("goto {};", block_label(branch.target)));
        Ok(())
    }

    fn emit_terminator(&mut self, block: BlockId, term: &Terminator) -> Result<(), LowCError> {
        self.current_block = block;
        match term {
            Terminator::Br(branch) => self.emit_branch(branch)?,
            Terminator::CondBr {
                cond,
                then_branch,
                else_branch,
            } if self.function.static_pure_data && self.const_bools.contains_key(cond) => {
                if self.const_bools.get(cond) == Some(&true) {
                    self.emit_branch(then_branch)?;
                } else {
                    self.emit_branch(else_branch)?;
                }
            }
            Terminator::CondBr {
                cond,
                then_branch,
                else_branch,
            } => {
                self.line(format!("if ({} != 0) {{", value_var(*cond)));
                let saved = self.out.clone();
                self.out.clear();
                self.emit_branch(then_branch)?;
                let then_code = std::mem::replace(&mut self.out, saved);
                for line in then_code.lines() {
                    self.out.push_str("  ");
                    self.out.push_str(line);
                    self.out.push('\n');
                }
                self.line("} else {");
                let saved = self.out.clone();
                self.out.clear();
                self.emit_branch(else_branch)?;
                let else_code = std::mem::replace(&mut self.out, saved);
                for line in else_code.lines() {
                    self.out.push_str("  ");
                    self.out.push_str(line);
                    self.out.push('\n');
                }
                self.line("}");
            }
            Terminator::Guard { cond, pass, fail }
                if self.function.static_pure_data && self.const_bools.contains_key(cond) =>
            {
                if self.const_bools.get(cond) == Some(&true) {
                    let branch = pass.as_ref().ok_or_else(|| {
                        self.error(
                            LowCErrorKind::UnsupportedOperation,
                            "Guard without pass branch",
                        )
                    })?;
                    self.emit_branch(branch)?;
                } else {
                    let branch = fail.as_ref().ok_or_else(|| {
                        self.error(
                            LowCErrorKind::UnsupportedOperation,
                            "Guard without fail branch",
                        )
                    })?;
                    self.emit_branch(branch)?;
                }
            }
            Terminator::Guard { cond, pass, fail } => {
                let pass = pass.as_ref().ok_or_else(|| {
                    self.error(
                        LowCErrorKind::UnsupportedOperation,
                        "Guard without pass branch",
                    )
                })?;
                let fail = fail.as_ref().ok_or_else(|| {
                    self.error(
                        LowCErrorKind::UnsupportedOperation,
                        "Guard without fail branch",
                    )
                })?;
                self.line(format!("if ({} != 0) {{", value_var(*cond)));
                let saved = self.out.clone();
                self.out.clear();
                self.emit_branch(pass)?;
                let then_code = std::mem::replace(&mut self.out, saved);
                for line in then_code.lines() {
                    self.out.push_str("  ");
                    self.out.push_str(line);
                    self.out.push('\n');
                }
                self.line("} else {");
                let saved = self.out.clone();
                self.out.clear();
                self.emit_branch(fail)?;
                let else_code = std::mem::replace(&mut self.out, saved);
                for line in else_code.lines() {
                    self.out.push_str("  ");
                    self.out.push_str(line);
                    self.out.push('\n');
                }
                self.line("}");
            }
            Terminator::Defect(defect) => {
                let order = defect.order.0;
                match &defect.message {
                    DefectMessage::None => {
                        self.line(format!(
                            "emela_low_raise_defect(ctx, {}, UINT32_C({order}), false, NULL, (size_t)0);",
                            defect_code(defect.kind)
                        ));
                    }
                    DefectMessage::Static(text) => {
                        let literal = names::string_literal(text.as_bytes());
                        self.line(format!(
                            "emela_low_raise_defect(ctx, {}, UINT32_C({order}), true, {literal}, (size_t){});",
                            defect_code(defect.kind),
                            text.len()
                        ));
                    }
                    DefectMessage::Value(value) => {
                        let value_ty = self.value_type(*value)?.clone();
                        if !matches!(value_ty, Type::String) {
                            return Err(self.error(
                                LowCErrorKind::UnsupportedOperation,
                                "defect message value is not a String",
                            ));
                        }
                        self.line(format!(
                            "emela_low_raise_defect(ctx, {}, UINT32_C({order}), true, {}.data, (size_t){}.len);",
                            defect_code(defect.kind),
                            value_var(*value),
                            value_var(*value)
                        ));
                    }
                    DefectMessage::ArraySetOutOfRange { index, size } => {
                        self.line(format!(
                            "emela_low_raise_defect_array_set(ctx, {}, UINT32_C({order}), {}, {});",
                            defect_code(defect.kind),
                            value_var(*index),
                            value_var(*size)
                        ));
                    }
                }
                self.line("return;");
            }
            Terminator::Fail { error, order } => {
                let order = order.0;
                self.line(format!(
                    "emela_low_raise_fail(ctx, UINT32_C({order}), {});",
                    value_var(*error)
                ));
                self.line("return;");
            }
            Terminator::Return { value } => {
                let value_ty = self.value_type(*value)?.clone();
                self.emit_export_check_live(&value_ty, &value_var(*value));
                self.line(format!("*out = {};", value_var(*value)));
                self.line("return;");
            }
            Terminator::Unreachable => {
                self.line("emela_low_raise_unreachable(ctx);");
                self.line("return;");
            }
        }
        Ok(())
    }
}

fn value_exists(function: &Function, value: ValueId) -> bool {
    function.value_exists(value)
}

// ---- Harness generation ----

fn emit_harness_with_table(
    module: &MaterializedModule,
    table: &TypeTable,
    entry: usize,
    args: &[EvalValue],
) -> Result<String, LowCError> {
    let Some(function) = module.functions.get(entry) else {
        return Err(LowCError::new(
            None,
            LowCErrorKind::InvalidEntry,
            format!("entry function index {entry} is out of range"),
        ));
    };
    let function = &function.function;
    if args.len() != function.params.len() {
        return Err(LowCError::new(
            Some(&function.name),
            LowCErrorKind::HarnessMismatch,
            format!(
                "function expects {} arguments, got {}",
                function.params.len(),
                args.len()
            ),
        ));
    }
    for (index, (arg, param)) in args.iter().zip(function.params.iter()).enumerate() {
        let param_ty = &function.values[*param].facts.ty;
        if !eval_value_matches(arg, param_ty) {
            return Err(LowCError::new(
                Some(&function.name),
                LowCErrorKind::HarnessMismatch,
                format!("argument {index} value {arg:?} does not match parameter type {param_ty}"),
            ));
        }
    }
    let symbol = c_function_symbol(entry, &function.name);
    let mut out = String::new();
    out.push_str("#include <stdio.h>\n#include <inttypes.h>\n\n");
    emit_harness_print_helpers(table, &mut out)?;
    out.push_str("int main(void) {\n");
    out.push_str("  em_low_ctx ctx;\n  emela_low_ctx_init(&ctx);\n");
    let mut counter = 0usize;
    let mut arg_vars = Vec::new();
    for (index, (arg, param)) in args.iter().zip(function.params.iter()).enumerate() {
        let param_facts = &function.values[*param].facts;
        let shared = matches!(
            param_facts.ownership,
            Some(Ownership::Shared | Ownership::Borrowed)
        ) && matches!(param_facts.ty, Type::Array(_));
        let var = emit_init_value(
            &mut out,
            table,
            arg,
            &param_facts.ty,
            param_facts.element_layout.as_ref(),
            shared,
            &mut counter,
            "  ",
        )
        .map_err(|message| {
            LowCError::new(
                Some(&function.name),
                LowCErrorKind::HarnessMismatch,
                format!("argument {index}: {message}"),
            )
        })?;
        arg_vars.push(var);
    }
    let ret_ty = function.ret_ty.clone();
    out.push_str(&format!("  {} out = {{0}};\n", table.c_type(&ret_ty)));
    let args_text = arg_vars.join(", ");
    if args_text.is_empty() {
        out.push_str(&format!("  {symbol}(&ctx, &out);\n"));
    } else {
        out.push_str(&format!("  {symbol}(&ctx, {args_text}, &out);\n"));
    }
    out.push_str("  emela_low_print_trace(&ctx);\n");
    out.push_str("  if (ctx.status == EM_LOW_OK) {\n");
    out.push_str("    printf(\"outcome returned \");\n");
    let ret_index = table.index_of(&ret_ty);
    out.push_str(&format!("    emela_low_print_v{ret_index}(out);\n"));
    out.push_str("    printf(\"\\n\");\n");
    out.push_str("  } else if (ctx.status == EM_LOW_DEFECT) {\n");
    out.push_str("    printf(\"outcome defect %s \", emela_low_defect_name(ctx.defect_kind));\n");
    out.push_str(
        "    if (ctx.has_defect_order) { printf(\"%\" PRIu32 \" \", ctx.defect_order); } else { printf(\"- \"); }\n",
    );
    out.push_str(
        "    emela_low_print_opt_hex(ctx.has_defect_message, ctx.defect_message, ctx.defect_message_len);\n",
    );
    out.push_str("    printf(\"\\n\");\n");
    out.push_str("  } else if (ctx.status == EM_LOW_FAILED) {\n");
    out.push_str("    printf(\"outcome failed %\" PRIu32 \" \", ctx.fail_order);\n");
    out.push_str("    emela_low_print_error_value(ctx.failure);\n");
    out.push_str("    printf(\"\\n\");\n");
    out.push_str("  } else if (ctx.status == EM_LOW_UNREACHABLE) {\n");
    out.push_str("    printf(\"outcome unreachable\\n\");\n");
    out.push_str("  } else {\n");
    out.push_str("    printf(\"outcome invalid \");\n");
    out.push_str("    emela_low_print_opt_hex(ctx.error_message != NULL, ctx.error_message, ctx.error_message != NULL ? strlen(ctx.error_message) : 0);\n");
    out.push_str("    printf(\"\\n\");\n");
    out.push_str("  }\n");
    out.push_str("  emela_low_ctx_destroy(&ctx);\n");
    out.push_str("  return 0;\n}\n");
    Ok(out)
}

fn eval_value_matches(value: &EvalValue, ty: &Type) -> bool {
    match (value, ty) {
        (EvalValue::Int(_), Type::Int)
        | (EvalValue::Bool(_), Type::Bool)
        | (EvalValue::Float(_), Type::Float)
        | (EvalValue::String(_), Type::String)
        | (EvalValue::Error(_), Type::Error) => true,
        (EvalValue::Array(values), Type::Array(elem)) => {
            values.iter().all(|value| eval_value_matches(value, elem))
        }
        (EvalValue::Record(fields), Type::Record(field_tys)) => {
            fields.len() == field_tys.len()
                && fields
                    .iter()
                    .zip(field_tys)
                    .all(|(value, ty)| eval_value_matches(value, ty))
        }
        (EvalValue::Sum { variant, fields }, Type::Sum(variants)) => {
            variants.get(*variant).is_some_and(|variant_tys| {
                fields.len() == variant_tys.len()
                    && fields
                        .iter()
                        .zip(variant_tys)
                        .all(|(value, ty)| eval_value_matches(value, ty))
            })
        }
        _ => false,
    }
}

fn emit_hex_helper(out: &mut String) {
    out.push_str(
        "static void emela_low_print_hex(const char *data, size_t len) {\n  for (size_t i = 0; i < len; i++) {\n    printf(\"%02x\", (unsigned)(unsigned char)data[i]);\n  }\n}\n",
    );
    out.push_str(
        "static void emela_low_print_opt_hex(bool has, const char *data, size_t len) {\n  if (!has) { printf(\"-\"); return; }\n  printf(\"hex:\");\n  emela_low_print_hex(data, len);\n}\n",
    );
    out.push_str(
        "static void emela_low_print_error_value(em_low_error value) {\n  printf(\"e:\");\n  emela_low_print_hex(value.message.data, (size_t)value.message.len);\n}\n",
    );
}

fn emit_harness_print_helpers(table: &TypeTable, out: &mut String) -> Result<(), LowCError> {
    emit_hex_helper(out);
    out.push_str(
        "static const char *emela_low_defect_name(int32_t kind) {\n  switch (kind) {\n    case EM_LOW_DEFECT_DIVIDE_BY_ZERO: return \"divide_by_zero\";\n    case EM_LOW_DEFECT_INDEX_OUT_OF_BOUNDS: return \"index_out_of_bounds\";\n    case EM_LOW_DEFECT_OWNERSHIP_VIOLATION: return \"ownership_violation\";\n    case EM_LOW_DEFECT_ASSERT_FAILED: return \"assert_failed\";\n    case EM_LOW_DEFECT_HOST_EXCEPTION: return \"host_exception\";\n    case EM_LOW_DEFECT_PANIC: return \"panic\";\n    default: return \"unknown\";\n  }\n}\n",
    );
    out.push_str(
        "static const char *emela_low_obs_token_name(int32_t token) {\n  switch (token) {\n    case EM_LOW_OBS_EFFECT_READ_MEMORY: return \"effect_read_memory\";\n    case EM_LOW_OBS_EFFECT_WRITE_MEMORY: return \"effect_write_memory\";\n    case EM_LOW_OBS_EFFECT_ALLOCATE: return \"effect_allocate\";\n    case EM_LOW_OBS_EFFECT_FREE: return \"effect_free\";\n    case EM_LOW_OBS_EFFECT_HOST_CALL: return \"effect_host_call\";\n    case EM_LOW_OBS_EFFECT_OUTPUT: return \"effect_output\";\n    case EM_LOW_OBS_EFFECT_SUSPEND: return \"effect_suspend\";\n    case EM_LOW_OBS_WITH_RELEASE: return \"with_release\";\n    case EM_LOW_OBS_SUSPEND: return \"suspend\";\n    case EM_LOW_OBS_HOST_CALL: return \"host_call\";\n    default: return \"unknown\";\n  }\n}\n\n",
    );
    out.push_str(
        "static void emela_low_print_trace(const em_low_ctx *ctx) {\n  for (size_t i = 0; i < ctx->trace_len; i++) {\n    const em_low_trace_event *event = &ctx->trace[i];\n    if (event->kind == EM_LOW_TRACE_OBSERVATION) {\n      printf(\"trace obs %s %\" PRIu32 \" \", emela_low_obs_token_name(event->token), event->order);\n      emela_low_print_opt_hex(event->has_detail, event->detail, event->detail_len);\n      printf(\"\\n\");\n    } else if (event->kind == EM_LOW_TRACE_DROP) {\n      printf(\"trace drop %\" PRIu32 \"\\n\", event->value_index);\n    } else if (event->kind == EM_LOW_TRACE_DEFECT) {\n      printf(\"trace defect %s %\" PRIu32 \"\\n\", emela_low_defect_name(event->token), event->order);\n    } else if (event->kind == EM_LOW_TRACE_FAIL) {\n      printf(\"trace fail %\" PRIu32 \"\\n\", event->order);\n    }\n  }\n}\n\n",
    );
    // Forward declarations, then definitions in type-index order (children first).
    for (index, ty) in table.types.iter().enumerate() {
        out.push_str(&format!(
            "static inline void emela_low_print_v{index}({} v);\n",
            table.c_type(ty)
        ));
    }
    out.push('\n');
    for (index, ty) in table.types.iter().enumerate() {
        let c_ty = table.c_type(ty);
        out.push_str(&format!(
            "static inline void emela_low_print_v{index}({c_ty} v) {{\n  (void)v;\n"
        ));
        match ty {
            Type::Int => {
                out.push_str("  printf(\"i:%ld\", (long)v);\n");
            }
            Type::Bool => {
                out.push_str("  printf(\"b:%d\", v != 0 ? 1 : 0);\n");
            }
            Type::Float => {
                out.push_str("  printf(\"f:0x%016\" PRIx64, emela_low_f64_bits(v));\n");
            }
            Type::String => {
                out.push_str("  printf(\"s:\");\n  emela_low_print_hex(v.data, (size_t)v.len);\n");
            }
            Type::Error => {
                out.push_str("  emela_low_print_error_value(v);\n");
            }
            Type::Array(elem) => {
                let layout = table.layout_for_type(ty);
                let storage =
                    element_storage_from_layout(table, elem, &layout).map_err(|message| {
                        LowCError::new(
                            None,
                            LowCErrorKind::UnsupportedLayout,
                            format!("cannot print array result {ty}: {message}"),
                        )
                    })?;
                let elem_index = table.index_of(elem);
                out.push_str("  if (v == NULL) { printf(\"a<null>\"); return; }\n");
                out.push_str(
                    "  if (v->freed || v->owners == 0) { printf(\"a<freed>\"); return; }\n",
                );
                out.push_str("  printf(\"a[\");\n");
                out.push_str("  for (int32_t i = 0; i < v->len; i++) {\n");
                out.push_str("    if (i) { printf(\",\"); }\n");
                out.push_str("    if (v->data == NULL) { printf(\"<null>\"); continue; }\n");
                match &storage {
                    ElementStorage::Direct { c_type, .. } => {
                        out.push_str(&format!(
                            "    {c_type} elem = {{0}};\n    memcpy(&elem, v->data + (size_t)i * sizeof(elem), sizeof(elem));\n    emela_low_print_v{elem_index}(elem);\n"
                        ));
                    }
                    ElementStorage::WordBoxed { c_type, .. } => {
                        out.push_str(&format!(
                            "    {c_type} *box = NULL;\n    memcpy(&box, v->data + (size_t)i * sizeof(box), sizeof(box));\n    if (box == NULL) {{ printf(\"<null>\"); }} else {{ emela_low_print_v{elem_index}(*box); }}\n"
                        ));
                    }
                }
                out.push_str("  }\n  printf(\"]\");\n");
            }
            Type::Record(fields) => {
                out.push_str("  printf(\"r(\");\n");
                for (field_index, field) in fields.iter().enumerate() {
                    if field_index > 0 {
                        out.push_str("  printf(\",\");\n");
                    }
                    let field_print = table.index_of(field);
                    out.push_str(&format!(
                        "  emela_low_print_v{field_print}(v.f{field_index});\n"
                    ));
                }
                out.push_str("  printf(\")\");\n");
            }
            Type::Sum(variants) => {
                out.push_str("  printf(\"v%d(\", (int)v.tag);\n  switch (v.tag) {\n");
                for (variant_index, fields) in variants.iter().enumerate() {
                    out.push_str(&format!("    case {variant_index}:\n"));
                    for (field_index, field) in fields.iter().enumerate() {
                        if field_index > 0 {
                            out.push_str("      printf(\",\");\n");
                        }
                        let field_print = table.index_of(field);
                        out.push_str(&format!(
                            "      emela_low_print_v{field_print}(v.u.v{variant_index}.f{field_index});\n"
                        ));
                    }
                    out.push_str("      break;\n");
                }
                out.push_str("    default:\n      printf(\"invalid\");\n      break;\n  }\n  printf(\")\");\n");
            }
        }
        out.push_str("}\n\n");
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn emit_init_value(
    out: &mut String,
    table: &TypeTable,
    value: &EvalValue,
    ty: &Type,
    top_layout: Option<&ArrayElementLayout>,
    shared_top_array: bool,
    counter: &mut usize,
    indent: &str,
) -> Result<String, String> {
    let name = format!("low_init_{}", *counter);
    *counter += 1;
    let c_ty = table.c_type(ty);
    match (value, ty) {
        (EvalValue::Int(value), Type::Int) => {
            out.push_str(&format!(
                "{indent}int32_t {name} = {};\n",
                if *value == i32::MIN {
                    "(-2147483647 - 1)".to_owned()
                } else {
                    format!("INT32_C({value})")
                }
            ));
        }
        (EvalValue::Bool(value), Type::Bool) => {
            out.push_str(&format!(
                "{indent}int32_t {name} = INT32_C({});\n",
                if *value { 1 } else { 0 }
            ));
        }
        (EvalValue::Float(value), Type::Float) => {
            out.push_str(&format!(
                "{indent}double {name} = emela_low_f64_from_bits(UINT64_C(0x{:016x}));\n",
                value.to_bits()
            ));
        }
        (EvalValue::String(text), Type::String) => {
            let literal = names::string_literal(text.as_bytes());
            out.push_str(&format!(
                "{indent}em_low_str {name} = (em_low_str){{ {literal}, INT32_C({}) }};\n",
                text.len()
            ));
        }
        (EvalValue::Error(text), Type::Error) => {
            let literal = names::string_literal(text.as_bytes());
            out.push_str(&format!(
                "{indent}em_low_error {name} = (em_low_error){{ (em_low_str){{ {literal}, INT32_C({}) }} }};\n",
                text.len()
            ));
        }
        (EvalValue::Record(fields), Type::Record(field_tys)) => {
            if fields.len() != field_tys.len() {
                return Err("record field count mismatch".to_owned());
            }
            out.push_str(&format!("{indent}{c_ty} {name} = {{0}};\n"));
            for (field_index, (field, field_ty)) in fields.iter().zip(field_tys.iter()).enumerate()
            {
                let field_name =
                    emit_init_value(out, table, field, field_ty, None, false, counter, indent)?;
                out.push_str(&format!("{indent}{name}.f{field_index} = {field_name};\n"));
            }
        }
        (EvalValue::Sum { variant, fields }, Type::Sum(variants)) => {
            let variant_tys = variants
                .get(*variant)
                .ok_or_else(|| "sum variant out of range".to_owned())?;
            if fields.len() != variant_tys.len() {
                return Err("sum field count mismatch".to_owned());
            }
            out.push_str(&format!("{indent}{c_ty} {name} = {{0}};\n"));
            out.push_str(&format!("{indent}{name}.tag = INT32_C({variant});\n"));
            for (field_index, (field, field_ty)) in
                fields.iter().zip(variant_tys.iter()).enumerate()
            {
                let field_name =
                    emit_init_value(out, table, field, field_ty, None, false, counter, indent)?;
                out.push_str(&format!(
                    "{indent}{name}.u.v{variant}.f{field_index} = {field_name};\n"
                ));
            }
        }
        (EvalValue::Array(elements), Type::Array(elem)) => {
            let layout = top_layout
                .cloned()
                .unwrap_or_else(|| table.layout_for_type(ty));
            let storage = element_storage_from_layout(table, elem, &layout)?;
            out.push_str(&format!(
                "{indent}em_low_array *{name} = emela_low_array_new(&ctx, INT32_C({}), {}, {});\n",
                elements.len(),
                storage.elem_size(),
                storage.elem_mode()
            ));
            for (element_index, element) in elements.iter().enumerate() {
                let element_name =
                    emit_init_value(out, table, element, elem, None, false, counter, indent)?;
                let slot = element_slot_expr(&name, element_index, &storage);
                match &storage {
                    ElementStorage::Direct { c_type, .. } => {
                        out.push_str(&format!(
                            "{indent}memcpy({slot}, &{element_name}, sizeof({c_type}));\n"
                        ));
                    }
                    ElementStorage::WordBoxed { c_type, .. } => {
                        out.push_str(&format!(
                            "{indent}{c_type} *{name}_box_{element_index} = ({c_type} *)emela_low_box_copy(&ctx, &{element_name}, sizeof({c_type}));\n"
                        ));
                        out.push_str(&format!(
                            "{indent}memcpy({slot}, &{name}_box_{element_index}, sizeof({name}_box_{element_index}));\n"
                        ));
                    }
                }
            }
            if shared_top_array {
                out.push_str(&format!("{indent}{name}->owners = 2;\n"));
            }
        }
        _ => return Err("value does not match type".to_owned()),
    }
    Ok(name)
}

fn element_slot_expr(array_name: &str, index: usize, storage: &ElementStorage) -> String {
    format!(
        "{array_name}->data + (size_t){index} * {}",
        storage.elem_size()
    )
}
