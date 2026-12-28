//! Layer 6 by-value representation analysis, shared by the C, WASM and LLVM backends.
//!
//! A record (a single-variant, non-error, non-external enum) or a tuple whose fields are all scalar
//! leaves can be held **by value** instead of as a heap reference. Nested records and tuples expand
//! in place. The Heap IR keeps `Repr::Ref` for these types; only the backend's value representation
//! changes, which is implementation-defined (`[target.unspecified]`) and affects allocation counts
//! but nothing observable.
//!
//! # Layout
//!
//! A [`Layout`] is a span of 8-byte **leaves**: one per scalar field, plus the leaves of any nested
//! aggregate. `size = 8 * leaves.len()` is the size of a box of the value (and of one inline array
//! element). [`FieldSpan`] gives the start and length of each field in leaf units.
//!
//! # Backend parameters
//!
//! Eligibility is a whole-module property: a type is held by value only if every use in the module
//! is one the backend can convert. The differences between backends are captured by [`Options`]:
//!
//! - **C** ([`Options::c`]) holds eligible values in C structs with `pad32`: an `I32` leaf is a
//!   4-byte `int32_t` member followed by a 4-byte padding member so every field is 8-byte aligned
//!   and a struct has the same bytes as its box. C converts `@external(c, ...)` boundaries with
//!   scalars, so it does not flatten function signatures; its exclusions are word results
//!   (`Fiber`, `Runtime`, suspending calls) and arguments of `CellNew`/`CellSet`, fiber/runtime
//!   operations and effect operations with type parameters of their own.
//! - **WASM** ([`Options::wasm`]) holds eligible values as spans of typed WASM locals (no `pad32`),
//!   and flattens the signature of every function whose ABI no other calling convention can see
//!   (not exported, external, a const, a root called by the entry thunk or an error `show`). It
//!   excludes multi-leaf results crossing the one-word resume channel, cell contents and their
//!   subtree, and every operand or result that crosses a reference-shaped position of that
//!   flattened ABI, iterating to a fixed point over flattened calls.
//! - **LLVM** ([`Options::llvm`]) holds eligible values as spans of typed scalar SSA leaves (no
//!   `pad32`), excludes cell subtrees, word results, fixed C-ABI signatures (scheduler, roots,
//!   externals, constants and error shows), suspending results and destinations that cannot
//!   produce a value, and propagates exclusions through calls. See
//!   [`emela_lir::analysis::values`] for the whole-module rules.
//!
//! [`all_scalar`] is the pure predicate for E2 inline array elements: a non-empty tuple or
//! single-variant record whose fields are scalar leaves or nested aggregates of scalar leaves,
//! ignoring module-wide exclusions. The shared [`crate::ArrayElementForm`] wraps it for the
//! backends and the runtime contract.

use crate::{Callee, Const, FnId, Function, Module, Operand, Repr, Stmt, Value, repr_of};
use emela_core::{Builtin, Type, TypeId};
use rustc_hash::{FxHashMap, FxHashSet};

/// The scalar leaves of a value, in field order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Layout {
    /// The record, tuple or variant name (for descriptors and diagnostics).
    pub name: String,
    /// The flattened leaves. A nested record or tuple expands in place.
    pub leaves: Vec<Repr>,
    /// The leaf range of each field, in field-definition order.
    pub fields: Vec<FieldSpan>,
    /// The size in bytes of the value and of its box: `8 * leaves.len()`.
    pub size: usize,
    /// The constructor tag of a box of this type (0: it has one variant).
    pub tag: u32,
    /// Whether any field is a nested record or tuple expanded in place.
    pub nested: bool,
}

impl Layout {
    /// The number of 8-byte slots the value occupies in a box: one per leaf.
    pub fn slots(&self) -> usize {
        self.leaves.len()
    }

    /// The first leaf and the number of leaves of field `index`.
    pub fn field(&self, index: usize) -> FieldSpan {
        self.fields[index]
    }
}

/// The leaf range `[start, start + len)` of one field.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FieldSpan {
    pub start: usize,
    pub len: usize,
}

/// The backend parameters of the eligibility analysis and layout building.
#[derive(Debug, Clone)]
pub struct Options {
    /// C: an `I32` leaf is a 4-byte member plus 4 bytes of padding, so every field is 8-byte
    /// aligned. WASM and LLVM give an `I32` local its own typed leaf without padding.
    pub pad32: bool,
    /// The functions the entry calls directly before any IR body; their signatures are not
    /// flattened by a local-only ABI.
    pub roots: Vec<FnId>,
    /// The scheduler callback functions, whose C ABI is fixed by the runtime.
    pub scheduler: Vec<FnId>,
    /// Exclude arguments of builtins, fiber and runtime operations whose values cross as words or
    /// references (`CellNew`/`CellSet` in C, primitive/builtin arguments in WASM).
    pub exclude_builtin_args: bool,
    /// Exclude results of suspending functions, operations and calls with more than one leaf: the
    /// runtime's resume channel carries one word (WASM E1).
    pub exclude_suspending_multi_leaf: bool,
    /// Exclude parameters and results of functions whose calling convention stays boxed (roots,
    /// exports, externals, constants, error `show`s; WASM E1).
    pub exclude_root_signatures: bool,
    /// C: exclude the destination of a `Fiber`, `Runtime` or suspending `Call` (one word).
    pub exclude_word_results: bool,
    /// WASM: exclude the whole type subtree reachable from a `Cell` element.
    pub exclude_cell_subtree: bool,
    /// WASM: exclude every operand and result crossing a reference-shaped position of the
    /// flattened local-only ABI, and iterate to a fixed point over flattened calls.
    pub exclude_reference_positions: bool,
    /// LLVM: exclude the signature types of scheduler callbacks, roots, externals, constants and
    /// error `show` functions, whose calling convention is fixed by the C ABI.
    pub exclude_boxed_signatures: bool,
    /// LLVM: exclude the result type of every suspending function (resumed through a frame).
    pub exclude_suspends_result: bool,
    /// LLVM: exclude the destination type of a statement that cannot produce a by-value aggregate
    /// (`on_suspend` or a value other than a constructor, read, call or `Any` conversion).
    pub exclude_non_agg_results: bool,
    /// LLVM: exclude operands as the direct LLVM lowering shifts them to `em_word` or reference
    /// arguments, and iterate exclusions through call parameter types.
    pub exclude_llvm_operands: bool,
    /// LLVM: propagate excluded or unlayoutable call parameter types to the argument's own type.
    pub propagate_call_param_exclusions: bool,
}

impl Options {
    /// The C backend: `pad32` structs, whole-module word/builtin exclusions.
    pub fn c() -> Self {
        Options {
            pad32: true,
            roots: Vec::new(),
            scheduler: Vec::new(),
            exclude_builtin_args: true,
            exclude_suspending_multi_leaf: false,
            exclude_root_signatures: false,
            exclude_word_results: true,
            exclude_cell_subtree: false,
            exclude_reference_positions: false,
            exclude_boxed_signatures: false,
            exclude_suspends_result: false,
            exclude_non_agg_results: false,
            exclude_llvm_operands: false,
            propagate_call_param_exclusions: false,
        }
    }

    /// The WASM backend: flat locals, flattened internal signatures, one-word resume channel.
    pub fn wasm(roots: &[FnId]) -> Self {
        Options {
            pad32: false,
            roots: roots.to_vec(),
            scheduler: Vec::new(),
            exclude_builtin_args: true,
            exclude_suspending_multi_leaf: true,
            exclude_root_signatures: true,
            exclude_word_results: false,
            exclude_cell_subtree: true,
            exclude_reference_positions: true,
            exclude_boxed_signatures: false,
            exclude_suspends_result: false,
            exclude_non_agg_results: false,
            exclude_llvm_operands: false,
            propagate_call_param_exclusions: false,
        }
    }

    /// The LLVM backend: flat scalar SSA leaves, fixed C-ABI boundaries kept boxed.
    pub fn llvm(roots: &[FnId], scheduler: &[FnId]) -> Self {
        Options {
            pad32: false,
            roots: roots.to_vec(),
            scheduler: scheduler.to_vec(),
            exclude_builtin_args: false,
            exclude_suspending_multi_leaf: false,
            exclude_root_signatures: false,
            exclude_word_results: true,
            exclude_cell_subtree: true,
            exclude_reference_positions: false,
            exclude_boxed_signatures: true,
            exclude_suspends_result: true,
            exclude_non_agg_results: true,
            exclude_llvm_operands: true,
            propagate_call_param_exclusions: true,
        }
    }
}

impl Default for Options {
    fn default() -> Self {
        Options::c()
    }
}

/// The types of a module that hold by-value layouts.
#[derive(Debug)]
pub struct Values<'m> {
    core: &'m emela_core::Module,
    layouts: Vec<Layout>,
    /// The nested layout of each field of each layout (`None`: scalar leaf).
    nested: Vec<Vec<Option<usize>>>,
    /// The layout of each type that was asked for (`None`: held as it was).
    of: FxHashMap<TypeId, Option<usize>>,
    /// The types the module uses in a way that cannot be converted.
    excluded: FxHashSet<TypeId>,
    /// The types whose layout is being built, to stop at a type that would contain itself.
    building: FxHashSet<TypeId>,
    options: Options,
}

impl<'m> Values<'m> {
    /// The layouts of `m`, for the types that the whole module uses in a way the backend converts.
    pub fn new(m: &'m Module, options: Options) -> Values<'m> {
        let excluded = excluded(m, &options);
        let mut values = Values {
            core: &m.core,
            layouts: Vec::new(),
            nested: Vec::new(),
            of: FxHashMap::default(),
            excluded,
            building: FxHashSet::default(),
            options,
        };
        // The variables and the results are every type the emitter has to name.
        for (_, f) in m.functions.iter() {
            for (_, var) in f.vars.iter() {
                values.layout(var.ty);
            }
            values.layout(f.ret);
        }
        values
    }

    /// No layouts: every value keeps its boxed representation (a test compiles a program this way
    /// to compare the two).
    pub fn none(m: &'m Module) -> Values<'m> {
        Values {
            core: &m.core,
            layouts: Vec::new(),
            nested: Vec::new(),
            of: FxHashMap::default(),
            excluded: FxHashSet::default(),
            building: FxHashSet::default(),
            options: Options::default(),
        }
    }

    /// The index of the layout of `ty`, if it is held by value.
    pub fn index(&self, ty: TypeId) -> Option<usize> {
        self.of.get(&ty).copied().flatten()
    }

    pub fn get(&self, index: usize) -> &Layout {
        &self.layouts[index]
    }

    pub fn layouts(&self) -> &[Layout] {
        &self.layouts
    }

    /// The backend parameters used to build these layouts.
    pub fn options(&self) -> &Options {
        &self.options
    }

    /// The nested layout of field `field` of `layout`, if the field is an aggregate held inline.
    pub fn field_layout(&self, layout: usize, field: usize) -> Option<usize> {
        self.nested[layout][field]
    }

    /// Whether any type of the module is held by value.
    pub fn any(&self) -> bool {
        !self.layouts.is_empty()
    }

    /// The layout of `ty`, built on first use. It has none if the module uses it in an
    /// unconvertible way, or if a field has no scalar form.
    fn layout(&mut self, ty: TypeId) -> Option<usize> {
        if let Some(&known) = self.of.get(&ty) {
            return known;
        }
        if self.excluded.contains(&ty) || self.building.contains(&ty) {
            self.of.insert(ty, None);
            return None;
        }
        self.building.insert(ty);
        let built = self.build(ty);
        self.building.remove(&ty);
        let index = built.map(|(layout, nested)| {
            self.layouts.push(layout);
            self.nested.push(nested);
            self.layouts.len() - 1
        });
        self.of.insert(ty, index);
        index
    }

    fn build(&mut self, ty: TypeId) -> Option<(Layout, Vec<Option<usize>>)> {
        build_layout(self.core, ty, true, |field| {
            let index = self.layout(field)?;
            Some((index, self.layouts[index].leaves.clone()))
        })
    }
}

/// The all-scalar layout of `ty` as an array element that can be stored inline (E2), ignoring how
/// the module uses it.
///
/// This is the pure part of [`Values`]'s predicate: a non-empty tuple or a single-variant,
/// non-error, non-external enum whose fields are scalars or nested aggregates of scalars. It does
/// not apply the local-only exclusions (a function parameter, an array element and so on), so an
/// array of the type can store it inline even though the local-only slice would keep it boxed.
///
/// A field of reference representation is rejected, directly or through a nested record.
pub fn all_scalar(core: &emela_core::Module, ty: TypeId) -> Option<Layout> {
    fn build(
        core: &emela_core::Module,
        ty: TypeId,
        building: &mut FxHashSet<TypeId>,
    ) -> Option<Layout> {
        if !building.insert(ty) {
            return None;
        }
        let built = build_layout(core, ty, true, |field| {
            let child = build(core, field, building)?;
            Some((0, child.leaves))
        })
        .map(|(layout, _)| layout);
        building.remove(&ty);
        built
    }
    build(core, ty, &mut FxHashSet::default())
}

/// The name and field types of a candidate aggregate, resolving a field's type parameter.
fn fields_of(core: &emela_core::Module, ty: TypeId) -> Option<(String, Vec<TypeId>)> {
    match core.ty(ty) {
        Type::Tuple(elems) => Some(("tuple".to_owned(), elems.clone())),
        Type::Enum(id, args) => {
            let def = &core.enums[*id];
            // A record: one variant with fields. A multi-variant enum needs a tag, which this
            // layout does not give a value form; an error must be distinguishable by pointer, and
            // an external type is a host handle.
            if def.error || def.external || def.variants.len() != 1 {
                return None;
            }
            let variant = &def.variants[0];
            if variant.tys.is_empty() {
                return None;
            }
            let resolved: Vec<TypeId> = variant
                .tys
                .iter()
                .map(|&t| match core.ty(t) {
                    Type::Param(i) if *i < args.len() => args[*i],
                    _ => t,
                })
                .collect();
            Some((variant.name.clone(), resolved))
        }
        _ => None,
    }
}

/// Builds the layout of a candidate aggregate, flattening a nested record or tuple with `nested`.
fn build_layout(
    core: &emela_core::Module,
    ty: TypeId,
    allow_nested: bool,
    mut nested: impl FnMut(TypeId) -> Option<(usize, Vec<Repr>)>,
) -> Option<(Layout, Vec<Option<usize>>)> {
    let (name, fields) = fields_of(core, ty)?;
    let mut leaves = Vec::new();
    let mut spans = Vec::new();
    let mut nested_of = Vec::new();
    let mut has_nested = false;
    for field in fields {
        let start = leaves.len();
        match repr_of(core, field) {
            Repr::I32 => leaves.push(Repr::I32),
            Repr::I64 => leaves.push(Repr::I64),
            Repr::F64 => leaves.push(Repr::F64),
            // A nested record or tuple, held inline. Anything else is a reference, which has no
            // place in a value. An array element rejects every reference field (see
            // [`all_scalar`]).
            Repr::Ref => {
                if !allow_nested {
                    return None;
                }
                let (index, child) = nested(field)?;
                leaves.extend_from_slice(&child);
                nested_of.push(Some(index));
                has_nested = true;
            }
            Repr::Void => return None,
        }
        spans.push(FieldSpan {
            start,
            len: leaves.len() - start,
        });
        if nested_of.len() < spans.len() {
            nested_of.push(None);
        }
    }
    if leaves.is_empty() {
        return None;
    }
    let size = 8 * leaves.len();
    Some((
        Layout {
            name,
            leaves,
            fields: spans,
            size,
            tag: 0,
            nested: has_nested,
        },
        nested_of,
    ))
}

/// Adds `ty` and every type argument reachable from it to `out`. Used where a value is stored in a
/// position that cannot box it (a cell's content, a boxed function signature, a call by the runtime,
/// a one-word resume channel), so that nothing nested inside it can be held by value either.
fn mark_subtree(core: &emela_core::Module, ty: TypeId, out: &mut FxHashSet<TypeId>) {
    let mut seen = FxHashSet::default();
    mark_subtree_in(core, ty, out, &mut seen);
}

/// [`mark_subtree`] with the types already visited. A type may already be excluded (a function
/// type whose value is taken, for example) while one of its parts is not: the walk must still reach
/// the parts, so it tracks its own visits rather than stopping at the exclusion set.
fn mark_subtree_in(
    core: &emela_core::Module,
    ty: TypeId,
    out: &mut FxHashSet<TypeId>,
    seen: &mut FxHashSet<TypeId>,
) {
    if !seen.insert(ty) {
        return;
    }
    out.insert(ty);
    match core.ty(ty) {
        Type::Tuple(ts) => {
            for &t in ts {
                mark_subtree_in(core, t, out, seen);
            }
        }
        Type::Enum(_, args) => {
            for &t in args {
                mark_subtree_in(core, t, out, seen);
            }
        }
        Type::Array(t) | Type::List(t) | Type::Cell(t) => mark_subtree_in(core, *t, out, seen),
        Type::Fn(f) => {
            for &t in &f.params {
                mark_subtree_in(core, t, out, seen);
            }
            mark_subtree_in(core, f.ret, out, seen);
        }
        Type::Set(s) => {
            for &t in &s.params {
                mark_subtree_in(core, t, out, seen);
            }
        }
        _ => {}
    }
}

/// Whether the signature of `f` follows the layouts of its parameters and result (WASM E1).
///
/// The signature is flattened only when no other calling convention can see it. A suspension edge
/// in a function that is not marked suspending is a bug the ordinary emitter reports; it is kept
/// boxed defensively. A function used as a value is not excluded: an indirect call uses the same
/// layouts as a direct call.
fn flat_function(m: &Module, id: FnId, f: &Function, roots: &FxHashSet<FnId>) -> bool {
    let edge = f.stmts.iter().any(|(_, s)| {
        matches!(
            s,
            Stmt::Let {
                on_suspend: Some(_),
                ..
            }
        )
    });
    !f.exported
        && f.external.is_none()
        && !f.constant
        && !roots.contains(&id)
        && !m.error_shows.iter().any(|&(_, show)| show == id)
        && (f.suspends || !edge)
}

/// The number of scalar leaves of `ty`'s layout, ignoring how the module uses it.
fn candidate_leaves(core: &emela_core::Module, ty: TypeId) -> Option<usize> {
    let mut probe = Values {
        core,
        layouts: Vec::new(),
        nested: Vec::new(),
        of: FxHashMap::default(),
        excluded: FxHashSet::default(),
        building: FxHashSet::default(),
        options: Options::default(),
    };
    let index = probe.layout(ty)?;
    Some(probe.layouts[index].leaves.len())
}

/// An operation with type parameters of its own (`start[A]` of Tasks) has one implementation that
/// calls the function it is given as one returning `Any`: the boxed result, whatever `A` is. What
/// the result contains may stay by value.
fn exclude_op_type_params(m: &Module, f: &Function, args: &[Operand], out: &mut FxHashSet<TypeId>) {
    for a in args {
        if let Operand::Var(v) = a {
            let ty = f.vars[*v].ty;
            out.insert(ty);
            if let Type::Fn(ft) = m.core.ty(ty) {
                out.insert(ft.ret);
            }
        }
    }
}

/// The types of `m` that the backend cannot hold by value.
fn excluded(m: &Module, options: &Options) -> FxHashSet<TypeId> {
    let core = &m.core;
    let mut out = FxHashSet::default();
    let roots: FxHashSet<FnId> = options.roots.iter().copied().collect();
    let flat = |id: FnId| flat_function(m, id, &m.functions[id], &roots);

    // A cell stores its content as one word; WASM excludes its whole subtree.
    if options.exclude_cell_subtree {
        for ty in core.types.iter() {
            if let Type::Cell(elem) = ty {
                mark_subtree(core, *elem, &mut out);
            }
        }
    }

    // The fixed C-ABI signatures (scheduler callbacks, entry roots, externals, constants and
    // error shows) cannot flatten a by-value aggregate across the boundary.
    if options.exclude_boxed_signatures {
        let error_shows: FxHashSet<FnId> = m.error_shows.iter().map(|&(_, show)| show).collect();
        for (id, f) in m.functions.iter() {
            if options.roots.contains(&id)
                || options.scheduler.contains(&id)
                || f.external.is_some()
                || f.constant
                || error_shows.contains(&id)
            {
                for &p in &f.params {
                    out.insert(f.vars[p].ty);
                }
                out.insert(f.ret);
            }
        }
    }

    // A suspending function is resumed through a frame, so its result type cannot flatten.
    if options.exclude_suspends_result {
        for (_, f) in m.functions.iter() {
            if f.suspends {
                out.insert(f.ret);
            }
        }
    }

    // A suspending operation may come back to its caller through the one-word resume channel.
    if options.exclude_suspending_multi_leaf {
        for (_, effect) in core.effects.iter() {
            for op in effect.ops.iter().filter(|op| op.suspend) {
                if candidate_leaves(core, op.ret).is_some_and(|n| n > 1) {
                    out.insert(op.ret);
                }
            }
        }
    }

    for (id, f) in m.functions.iter() {
        if options.exclude_root_signatures {
            // A parameter or result of a function whose signature is not flattened is part of a
            // boxed ABI, and its call sites pass a reference.
            if !flat(id) {
                for &p in &f.params {
                    out.insert(f.vars[p].ty);
                }
                out.insert(f.ret);
            }
            // The result of a suspending function is reported by its trampoline through the
            // one-word resume channel. A result of more than one leaf cannot cross it.
            if flat(id) && f.suspends && candidate_leaves(core, f.ret).is_some_and(|n| n > 1) {
                out.insert(f.ret);
            }
        }
        for (_, stmt) in f.stmts.iter() {
            let Stmt::Let {
                dst,
                value,
                on_suspend,
                ..
            } = stmt
            else {
                continue;
            };
            // The result of a call that may suspend comes back through the same one-word channel.
            if options.exclude_suspending_multi_leaf
                && let (Some(d), Some(_)) = (dst, on_suspend)
                && candidate_leaves(core, f.vars[*d].ty).is_some_and(|n| n > 1)
            {
                out.insert(f.vars[*d].ty);
            }
            // The direct LLVM lowering keeps a value by value only when its producer can build
            // it into SSA leaves: a constructor, a field/element read, a call or an `Any`
            // conversion. A suspension landing or any other producer needs a reference.
            if options.exclude_non_agg_results
                && let Some(d) = dst
                && (on_suspend.is_some() || !can_produce_agg(value))
            {
                out.insert(f.vars[*d].ty);
            }
            // A word comes back from a fiber operation, a runtime operation and a suspension; none
            // of them can hold a value.
            if options.exclude_word_results {
                let word_result = matches!(
                    value,
                    Value::Fiber { .. }
                        | Value::Runtime { .. }
                        | Value::Call { suspends: true, .. }
                );
                if word_result && let Some(d) = dst {
                    out.insert(f.vars[*d].ty);
                }
            }
            // A value read out of a box, returned by a call, or bound to a unit constant is
            // unboxed into locals; every other destination needs one reference.
            if options.exclude_reference_positions {
                let direct = matches!(
                    value,
                    Value::Call { .. }
                        | Value::Make { .. }
                        | Value::Tuple(_)
                        | Value::Field { .. }
                        | Value::TupleGet { .. }
                        | Value::ListHead(_)
                        | Value::EnvGet { .. }
                        | Value::Coerce(_)
                        | Value::Builtin {
                            op: Builtin::ArrayGetOr | Builtin::ArrayLoadUnchecked,
                            ..
                        }
                        | Value::Const(Const::Unit)
                );
                if let (Some(d), false) = (dst, direct) {
                    out.insert(f.vars[*d].ty);
                }
            }
            if options.exclude_reference_positions {
                excluded_wasm_operands(m, f, value, &flat, &mut out);
            } else if options.exclude_llvm_operands {
                excluded_llvm_operands(m, f, value, &mut out);
            } else if options.exclude_builtin_args {
                excluded_c_operands(m, f, value, &mut out);
            }
        }
    }

    // LLVM: a call passes a parameter as a boxed reference when the parameter type has no
    // layout, so the argument's own type must be boxed too. Repeat to a fixed point.
    if options.propagate_call_param_exclusions {
        loop {
            let mut extra = FxHashSet::default();
            let mut probe = Values {
                core,
                layouts: Vec::new(),
                nested: Vec::new(),
                of: FxHashMap::default(),
                excluded: out.clone(),
                building: FxHashSet::default(),
                options: options.clone(),
            };
            for (_, f) in m.functions.iter() {
                for (_, stmt) in f.stmts.iter() {
                    let Stmt::Let {
                        value: Value::Call { callee, args, .. },
                        ..
                    } = stmt
                    else {
                        continue;
                    };
                    let params: Vec<TypeId> = match callee {
                        Callee::Direct(g) => m.functions[*g]
                            .params
                            .iter()
                            .map(|&p| m.functions[*g].vars[p].ty)
                            .collect(),
                        Callee::Indirect(c) => match core.ty(f.vars[*c].ty) {
                            Type::Fn(ft) => ft.params.clone(),
                            _ => Vec::new(),
                        },
                        Callee::Op { effect, op, .. } => {
                            core.effects[*effect].ops[*op].params.clone()
                        }
                    };
                    for (a, &p) in args.iter().zip(&params) {
                        if (out.contains(&p) || probe.layout(p).is_none())
                            && let Operand::Var(v) = a
                        {
                            extra.insert(f.vars[*v].ty);
                        }
                    }
                }
            }
            let before = out.len();
            out.extend(extra);
            if out.len() == before {
                break;
            }
        }
    }

    // A flattened call passes a parameter in the boxed form when that parameter type has no
    // layout; the call's argument has the parameter's type, so exclude it too. Repeat, because
    // excluding it can make another parameter unbuildable.
    if options.exclude_reference_positions {
        loop {
            let mut extra = FxHashSet::default();
            let mut probe = Values {
                core,
                layouts: Vec::new(),
                nested: Vec::new(),
                of: FxHashMap::default(),
                excluded: out.clone(),
                building: FxHashSet::default(),
                options: options.clone(),
            };
            for (_, f) in m.functions.iter() {
                for (_, stmt) in f.stmts.iter() {
                    let Stmt::Let { value, .. } = stmt else {
                        continue;
                    };
                    if let Value::Call {
                        callee: Callee::Direct(g),
                        args,
                        ..
                    } = value
                        && flat(*g)
                    {
                        let callee = &m.functions[*g];
                        for (a, &p) in args.iter().zip(&callee.params) {
                            if probe.layout(callee.vars[p].ty).is_none()
                                && let Operand::Var(v) = a
                            {
                                extra.insert(f.vars[*v].ty);
                            }
                        }
                    }
                }
            }
            let before = out.len();
            out.extend(extra);
            if out.len() == before {
                break;
            }
        }
    }
    out
}

/// A value the direct LLVM lowering can produce as a by-value aggregate in SSA leaves.
fn can_produce_agg(value: &Value) -> bool {
    matches!(
        value,
        Value::Make { .. }
            | Value::Tuple(_)
            | Value::Field { .. }
            | Value::TupleGet { .. }
            | Value::ListHead(_)
            | Value::EnvGet { .. }
            | Value::Coerce(_)
            | Value::Call { .. }
            | Value::Builtin {
                op: Builtin::ArrayGetOr | Builtin::ArrayLoadUnchecked,
                ..
            }
            | Value::Const(Const::Unit)
    )
}

/// The direct LLVM lowering's operand exclusions: values that cross as `em_word` or references
/// in runtime operations, cells, polymorphic operations and primitive/builtin arguments.
fn excluded_llvm_operands(m: &Module, f: &Function, value: &Value, out: &mut FxHashSet<TypeId>) {
    let core = &m.core;
    let mark_subtree_var = |o: &Operand, out: &mut FxHashSet<TypeId>| {
        if let Operand::Var(v) = o {
            mark_subtree(core, f.vars[*v].ty, out);
        }
    };
    match value {
        Value::Fiber { args, .. } | Value::Runtime { args, .. } => {
            for a in args {
                mark_subtree_var(a, out);
            }
        }
        Value::Builtin {
            op: Builtin::CellNew | Builtin::CellSet,
            args,
        } => {
            for a in args {
                mark_subtree_var(a, out);
            }
        }
        Value::Call {
            callee: Callee::Op { effect, op, .. },
            args,
            ..
        } if core.effects[*effect].ops[*op].type_params > 0 => {
            for a in args {
                mark_subtree_var(a, out);
                if let Operand::Var(v) = a
                    && let Type::Fn(ft) = core.ty(f.vars[*v].ty)
                {
                    out.insert(ft.ret);
                }
            }
        }
        // The array element value and default are consumed or copied by the array lowering,
        // which accepts an aggregate directly (an element box is made only where a reference is
        // required). The array and index are not aggregate types anyway.
        Value::Builtin {
            op:
                Builtin::ArrayFill
                | Builtin::ArraySet
                | Builtin::ArrayStoreUnchecked
                | Builtin::ArrayGetOr
                | Builtin::ArrayLoadUnchecked
                | Builtin::ArrayMapRange,
            ..
        } => {}
        Value::Prim { args, .. } | Value::Builtin { args, .. } => {
            for a in args {
                if let Operand::Var(v) = a {
                    out.insert(f.vars[*v].ty);
                }
            }
        }
        _ => {}
    }
}

/// The C backend's argument exclusions (word-shaped operations, cells and polymorphic ops).
fn excluded_c_operands(m: &Module, f: &Function, value: &Value, out: &mut FxHashSet<TypeId>) {
    let args: &[Operand] = match value {
        Value::Fiber { args, .. } | Value::Runtime { args, .. } => args,
        Value::Builtin {
            op: Builtin::CellNew | Builtin::CellSet,
            args,
        } => args,
        Value::Call {
            callee: Callee::Op { effect, op, .. },
            args,
            ..
        } if m.core.effects[*effect].ops[*op].type_params > 0 => {
            exclude_op_type_params(m, f, args, out);
            return;
        }
        _ => return,
    };
    for o in args {
        if let Operand::Var(v) = o {
            let ty = f.vars[*v].ty;
            out.insert(ty);
            if let Type::Fn(ft) = m.core.ty(ty) {
                out.insert(ft.ret);
            }
        }
    }
}

/// The WASM backend's reference-shaped operand exclusions (E1).
fn excluded_wasm_operands(
    m: &Module,
    f: &Function,
    value: &Value,
    flat: &impl Fn(FnId) -> bool,
    out: &mut FxHashSet<TypeId>,
) {
    let core = &m.core;
    let mut mark = |o: &Operand| {
        if let Operand::Var(v) = o {
            out.insert(f.vars[*v].ty);
        }
    };
    match value {
        // A primitive takes words and cannot read a value held in locals. A builtin takes
        // references or words and the runtime duplicates what it keeps.
        Value::Prim { args, .. } => {
            for a in args {
                mark(a);
            }
        }
        // `Array.set` consumes the array and borrows the index and value; `Array.GetOr` takes the
        // array, the index and a default value of the element type. The emitter boxes a value held
        // in locals or copies its leaves, so the element type may stay by value.
        Value::Builtin {
            op: Builtin::ArraySet | Builtin::ArrayGetOr,
            args,
        } => {
            for a in &args[..2.min(args.len())] {
                mark(a);
            }
        }
        // The emitter boxes the value of `Array.fill`, and the `map_range` loop boxes the leaves
        // the closure returns.
        Value::Builtin {
            op: Builtin::ArrayFill | Builtin::ArrayMapRange,
            ..
        } => {}
        Value::Builtin { args, .. } => {
            for a in args {
                mark(a);
            }
        }
        // The runtime calls the function value with one word as its result. Exclude the whole
        // function value, including its parameters and result.
        Value::Fiber { args, .. } | Value::Runtime { args, .. } => {
            for a in args {
                if let Operand::Var(v) = a {
                    mark_subtree(core, f.vars[*v].ty, out);
                }
            }
        }
        Value::Call {
            callee: Callee::Op { effect, op, .. },
            args,
            ..
        } if core.effects[*effect].ops[*op].type_params > 0 => {
            exclude_op_type_params(m, f, args, out);
        }
        // A direct call uses the callee's layout-derived signature. An indirect or operation call
        // uses the layout of each parameter, exactly as the closure it enters does.
        Value::Call { callee, args, .. } => {
            let flattened = matches!(callee, Callee::Direct(g) if flat(*g))
                || matches!(callee, Callee::Indirect(_) | Callee::Op { .. });
            if !flattened {
                for a in args {
                    mark(a);
                }
            }
        }
        // A list head, a capture, a field of a boxed construction and `Any` are boxed at the
        // boundary, so their element types may stay by value.
        Value::List { .. }
        | Value::MakeClosure { .. }
        | Value::Coerce(_)
        | Value::Make { .. }
        | Value::Tuple(_) => {}
        Value::Handler { ops, .. } => {
            for &v in ops {
                out.insert(f.vars[v].ty);
            }
        }
        Value::IsError { error, .. } | Value::AsError { error, .. } => {
            out.insert(f.vars[*error].ty);
        }
        Value::ListIsEmpty(v) | Value::ListHead(v) | Value::ListTail(v) => {
            out.insert(f.vars[*v].ty);
        }
        Value::EvLookup { ev, .. } => {
            out.insert(f.vars[*ev].ty);
        }
        Value::EvExtend { base, bindings } => {
            if let Some(b) = base {
                out.insert(f.vars[*b].ty);
            }
            for &(_, v) in bindings {
                out.insert(f.vars[v].ty);
            }
        }
        Value::EnvGet { env, .. } => {
            out.insert(f.vars[*env].ty);
        }
        // A `Field`/`TupleGet` reads a base; a tag and a constant have no operands.
        Value::Field { .. } | Value::Tag(_) | Value::TupleGet { .. } => {}
        Value::Const(_) | Value::FnRef(_) | Value::Closure(_) => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Const, FnBuilder, Term};
    use emela_core::{EnumDef, VariantDef};

    fn record(core: &mut emela_core::Module, name: &str, fields: Vec<(&str, TypeId)>) -> TypeId {
        let def = EnumDef {
            name: name.to_owned(),
            params: 0,
            variants: vec![VariantDef::named(name, fields)],
            error: false,
            external: false,
        };
        let id = core.add_enum(def);
        core.types.enum_type(id, vec![])
    }

    fn values_of(mut core: emela_core::Module, options: Options) -> (Values<'static>, TypeId) {
        let ty = core.types.tuple(vec![TypeId::INT, TypeId::FLOAT]);
        let mut m = Module::new(core);
        let mut b = FnBuilder::new(&m.core, "f");
        b.assign("v", ty, Value::Const(Const::Unit));
        b.term(Term::Return(None));
        m.add(b.finish());
        let m: &'static Module = Box::leak(Box::new(m));
        (Values::new(m, options), ty)
    }

    #[test]
    fn c_wasm_and_llvm_share_the_leaf_layout() {
        for options in [Options::c(), Options::wasm(&[]), Options::llvm(&[], &[])] {
            let (values, ty) = values_of(emela_core::Module::new(), options.clone());
            let i = values.index(ty).expect("a by-value tuple");
            let l = values.get(i);
            assert_eq!(l.name, "tuple");
            assert_eq!(l.leaves, [Repr::I32, Repr::F64]);
            assert_eq!(
                l.fields,
                [
                    FieldSpan { start: 0, len: 1 },
                    FieldSpan { start: 1, len: 1 }
                ]
            );
            assert_eq!(l.size, 16);
            assert_eq!(l.tag, 0);
            assert_eq!(values.layouts().len(), 1);
            assert!(values.any());
        }
    }

    #[test]
    fn c_pads_and_wasm_does_not() {
        assert!(Options::c().pad32);
        assert!(!Options::wasm(&[]).pad32);
        assert!(!Options::llvm(&[], &[]).pad32);
    }

    #[test]
    fn all_scalar_expands_nested_aggregates_and_rejects_references() {
        let mut core = emela_core::Module::new();
        let point = record(
            &mut core,
            "Point",
            vec![("x", TypeId::INT), ("y", TypeId::INT)],
        );
        let line = record(&mut core, "Line", vec![("a", point), ("b", point)]);
        let named = record(&mut core, "Named", vec![("s", TypeId::STRING)]);
        let point_layout = all_scalar(&core, point).unwrap();
        assert_eq!(point_layout.leaves, [Repr::I32, Repr::I32]);
        assert_eq!(point_layout.size, 16);
        assert!(!point_layout.nested);
        let line_layout = all_scalar(&core, line).unwrap();
        assert_eq!(
            line_layout.leaves,
            [Repr::I32, Repr::I32, Repr::I32, Repr::I32]
        );
        assert_eq!(line_layout.size, 32);
        assert!(line_layout.nested);
        assert!(all_scalar(&core, named).is_none());
        assert!(all_scalar(&core, TypeId::INT).is_none());
    }

    #[test]
    fn none_has_no_layouts() {
        let mut core = emela_core::Module::new();
        let ty = core.types.tuple(vec![TypeId::INT, TypeId::FLOAT]);
        let mut m = Module::new(core);
        let mut b = FnBuilder::new(&m.core, "f");
        b.assign("v", ty, Value::Const(Const::Unit));
        b.term(Term::Return(None));
        m.add(b.finish());
        let values = Values::none(&m);
        assert_eq!(values.index(ty), None);
        assert!(values.layouts().is_empty());
        assert!(!values.any());
    }
}
