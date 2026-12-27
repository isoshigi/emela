//! Layer 6 representation shared by the native backends: records and tuples held by value.
//!
//! This is the NIR counterpart of the C backend's `layout::Values` and the WASM backend's
//! `emit::values::Values`, expressed as NIR [`Agg`] layouts. A record (a single-variant,
//! non-error, non-external enum) or a tuple whose fields are all scalars or such aggregates is
//! represented as a flattened span of scalar leaves: one NIR SSA value per leaf in locals,
//! parameters and results, and one 8-byte slot per leaf in a box where a heap reference is
//! needed. Both LLVM and Cranelift lower the same NIR layouts, so the choice is made once here.
//!
//! # Why a whole-module exclusion set
//!
//! A type is held by value only if every use of it in the module crosses a boundary the NIR
//! lowerer converts. The runtime ABI takes one word at a number of boundaries (list head, enum
//! payload, closure capture or environment, `Any`, array element, `Cell`, fiber and runtime
//! operations, the suspension frame and the one-word resume channel, entry thunk, exports,
//! externals, constants, error shows, scheduler callbacks and type-polymorphic effect
//! operations). There the lowerer boxes the value into a heap object whose descriptor has
//! `value_size = 8 * leaves.len()` and `refs` all false, matching the C backend's
//! `em_box_value`; reading a box back unboxes it. A type used where the lowerer cannot convert
//! it is excluded module-wide, so every variable, parameter and result of that type keeps the
//! boxed `Ptr` representation. Aggregates of more than two leaves also stay boxed because
//! Cranelift's x86-64 ABI cannot return more than two scalar values in registers. No proposal is
//! needed: `[target.unspecified]` leaves the memory representation of values to the
//! implementation, and only allocation counts and timing change.

use emela_core::{Builtin, Type, TypeId};
use emela_lir::{
    Callee, Const, FnId as LirFnId, Function as LirFunction, Module as LirModule, Operand, Repr,
    Stmt, Value, repr_of,
};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::{Agg, AggId, FieldSpan, Scalar, Ty};

/// Cranelift's x86-64 ABI returns at most two scalar values in registers, so aggregates with more
/// leaves stay boxed and both native backends lower the same layouts.
const MAX_AGG_LEAVES: usize = 2;

/// The by-value layouts of a module, keyed by Core type.
#[derive(Debug)]
pub(crate) struct Values<'m> {
    core: &'m emela_core::Module,
    layouts: Vec<Agg>,
    /// The layout of each type that was asked for (`None`: held as a heap reference).
    of: FxHashMap<TypeId, Option<AggId>>,
    /// Types the module uses in a way the lowerer cannot convert.
    excluded: FxHashSet<TypeId>,
    /// Types whose layout is being built, to stop at a recursive aggregate.
    building: FxHashSet<TypeId>,
}

impl<'m> Values<'m> {
    pub(crate) fn new(lir: &'m LirModule, scheduler: &[LirFnId], roots: &[LirFnId]) -> Self {
        let mut values = Values {
            core: &lir.core,
            layouts: Vec::new(),
            of: FxHashMap::default(),
            excluded: excluded(lir, scheduler, roots),
            building: FxHashSet::default(),
        };
        for (_, f) in lir.functions.iter() {
            for (_, var) in f.vars.iter() {
                values.layout(var.ty);
            }
            values.layout(f.ret);
        }
        values
    }

    pub(crate) fn agg(&self, ty: TypeId) -> Option<AggId> {
        self.of.get(&ty).copied().flatten()
    }

    pub(crate) fn get(&self, id: AggId) -> &Agg {
        &self.layouts[id as usize]
    }

    pub(crate) fn all_aggs(&self) -> &[Agg] {
        &self.layouts
    }

    /// The NIR ABI type of a Core type under this representation.
    pub(crate) fn nir_ty(&self, ty: TypeId) -> Ty {
        match self.agg(ty) {
            Some(id) => Ty::Agg(id),
            None => crate::abi::nir_ty(self.core, ty),
        }
    }

    fn layout(&mut self, ty: TypeId) -> Option<AggId> {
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
        let id = built.map(|agg| {
            self.layouts.push(agg);
            (self.layouts.len() - 1) as AggId
        });
        self.of.insert(ty, id);
        id
    }

    fn build(&mut self, ty: TypeId) -> Option<Agg> {
        let core = self.core;
        let (name, fields) = fields_of(core, ty)?;
        let mut leaves = Vec::new();
        let mut spans = Vec::new();
        for field in fields {
            let start = leaves.len();
            match repr_of(core, field) {
                Repr::I32 => leaves.push(Scalar::I32),
                Repr::I64 => leaves.push(Scalar::I64),
                Repr::F64 => leaves.push(Scalar::F64),
                // A nested record or tuple expands in place; anything else is a reference.
                Repr::Ref => {
                    let id = self.layout(field)?;
                    leaves.extend_from_slice(&self.layouts[id as usize].leaves);
                }
                Repr::Void => return None,
            }
            spans.push(FieldSpan {
                start,
                len: leaves.len() - start,
            });
        }
        if leaves.is_empty() || leaves.len() > MAX_AGG_LEAVES {
            return None;
        }
        Some(Agg {
            name,
            leaves,
            fields: spans,
        })
    }
}

/// The name and field types of a candidate aggregate, resolving a field's type parameter.
fn fields_of(core: &emela_core::Module, ty: TypeId) -> Option<(String, Vec<TypeId>)> {
    match core.ty(ty) {
        Type::Tuple(elems) => Some(("tuple".to_owned(), elems.clone())),
        Type::Enum(id, args) => {
            let def = &core.enums[*id];
            // A record has one variant with fields. An error must be distinguishable by pointer,
            // an external type is a host handle, and a multi-variant enum needs a tag.
            if def.error || def.external || def.variants.len() != 1 {
                return None;
            }
            let variant = &def.variants[0];
            if variant.tys.is_empty() {
                return None;
            }
            let resolved = variant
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

/// Adds `ty` and every type reachable from it to `out`. Used where a value is stored in a
/// position that needs a heap reference (a cell, a fiber operation, a type-polymorphic operation).
fn mark_subtree(core: &emela_core::Module, ty: TypeId, out: &mut FxHashSet<TypeId>) {
    let mut seen = FxHashSet::default();
    mark_subtree_in(core, ty, out, &mut seen);
}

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

/// Whether a value of `ty` can be produced as an aggregate by this lowerer.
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
            // A unit constant bound to a record-typed variable is test scaffolding.
            | Value::Const(emela_lir::Const::Unit)
    )
}

/// The types the NIR lowerer keeps boxed in `m` (see the module documentation).
fn excluded(m: &LirModule, scheduler: &[LirFnId], roots: &[LirFnId]) -> FxHashSet<TypeId> {
    let core = &m.core;
    let mut out = FxHashSet::default();

    // A cell holds its content as one word and cannot hold a by-value aggregate.
    for ty in core.types.iter() {
        if let Type::Cell(elem) = ty {
            mark_subtree(core, *elem, &mut out);
        }
    }

    // Scheduler adapters are called through a C function table by the runtime; their signatures
    // are fixed C ABI, so no parameter or result may flatten. Root functions are called by the
    // entry thunk, which reports one word.
    let exclude_sig = |f: &LirFunction, out: &mut FxHashSet<TypeId>| {
        for &p in &f.params {
            out.insert(f.vars[p].ty);
        }
        out.insert(f.ret);
    };
    for &lid in scheduler {
        exclude_sig(&m.functions[lid], &mut out);
    }
    for &lid in roots {
        exclude_sig(&m.functions[lid], &mut out);
    }

    for (id, f) in m.functions.iter() {
        // Externals, constants and error shows are called through the fixed runtime ABI.
        if f.external.is_some() || f.constant || m.error_shows.iter().any(|&(_, show)| show == id) {
            exclude_sig(f, &mut out);
        }
        // The resume wrapper reports a suspending function's result through one word. A value of
        // a call that may suspend comes back through the same channel.
        if f.suspends {
            out.insert(f.ret);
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
            if on_suspend.is_some()
                && let Some(d) = dst
            {
                out.insert(f.vars[*d].ty);
            }
            if let Some(d) = dst
                && !can_produce_agg(value)
            {
                out.insert(f.vars[*d].ty);
            }
            let mark_var = |o: &emela_lir::Operand, out: &mut FxHashSet<TypeId>| {
                if let emela_lir::Operand::Var(v) = o {
                    out.insert(f.vars[*v].ty);
                }
            };
            match value {
                // A word comes back from a fiber operation, a runtime operation, or a builtin;
                // fiber and runtime operations also carry their arguments as words.
                Value::Fiber { args, .. } | Value::Runtime { args, .. } => {
                    for a in args {
                        mark_subtree(core, operand_ty(f, a), &mut out);
                    }
                    if let Some(d) = dst {
                        out.insert(f.vars[*d].ty);
                    }
                }
                Value::Builtin {
                    op: Builtin::CellNew | Builtin::CellSet,
                    args,
                } => {
                    for a in args {
                        mark_subtree(core, operand_ty(f, a), &mut out);
                    }
                }
                // An operation with type parameters of its own has one implementation that takes
                // every instantiation's `A` as a reference.
                Value::Call {
                    callee: Callee::Op { effect, op, .. },
                    args,
                    ..
                } if core.effects[*effect].ops[*op].type_params > 0 => {
                    for a in args {
                        mark_subtree(core, operand_ty(f, a), &mut out);
                        if let emela_lir::Operand::Var(v) = a
                            && let Type::Fn(ft) = core.ty(f.vars[*v].ty)
                        {
                            out.insert(ft.ret);
                        }
                    }
                }
                Value::Prim { args, .. } => {
                    for a in args {
                        mark_var(a, &mut out);
                    }
                }
                Value::Builtin { args, .. } => {
                    for a in args {
                        mark_var(a, &mut out);
                    }
                }
                // The fixpoint below propagates callee exclusions to arguments.
                Value::Call { .. } => {}
                _ => {}
            }
        }
    }

    // Propagate exclusions through call signatures: a flattened call passes each argument in the
    // leaf layout of the parameter's Core type; if that layout is unavailable, the argument is
    // boxed, so the argument's own type must be excluded too.
    loop {
        let mut extra = FxHashSet::default();
        let mut probe = Values {
            core,
            layouts: Vec::new(),
            of: FxHashMap::default(),
            excluded: out.clone(),
            building: FxHashSet::default(),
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
                    Callee::Direct(g) => {
                        let callee = &m.functions[*g];
                        callee.params.iter().map(|&p| callee.vars[p].ty).collect()
                    }
                    Callee::Indirect(c) => match core.ty(f.vars[*c].ty) {
                        Type::Fn(ft) => ft.params.clone(),
                        _ => Vec::new(),
                    },
                    Callee::Op { effect, op, .. } => core.effects[*effect].ops[*op].params.clone(),
                };
                for (a, &p) in args.iter().zip(&params) {
                    if probe.layout(p).is_none()
                        && let emela_lir::Operand::Var(v) = a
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
    out
}

fn operand_ty(f: &LirFunction, o: &Operand) -> TypeId {
    match o {
        Operand::Var(v) => f.vars[*v].ty,
        Operand::Const(c) => match c {
            Const::Int(_) | Const::Bool(_) => TypeId::INT,
            Const::Int64(_) => TypeId::INT64,
            Const::Float(_) => TypeId::FLOAT,
            Const::String(_) => TypeId::STRING,
            Const::Unit => TypeId::UNIT,
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use emela_core::{EnumDef, VariantDef};
    use emela_lir::{FnBuilder, Term, Value as LirValue};

    fn values_of(
        core: emela_core::Module,
        build: impl FnOnce(&mut FnBuilder<'_>),
    ) -> Values<'static> {
        let mut m = LirModule::new(core);
        let mut b = FnBuilder::new(&m.core, "f");
        build(&mut b);
        b.term(Term::Return(None));
        m.add(b.finish());
        let m: &'static LirModule = Box::leak(Box::new(m));
        Values::new(m, &[], &[])
    }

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

    #[test]
    fn a_record_of_floats_is_held_by_value() {
        let mut core = emela_core::Module::new();
        let rec = record(
            &mut core,
            "Body",
            vec![("x", TypeId::FLOAT), ("y", TypeId::FLOAT)],
        );
        let values = values_of(core, |b| {
            b.assign("v", rec, LirValue::Const(Const::Unit));
        });
        let id = values.agg(rec).expect("a value");
        assert_eq!(values.get(id).name, "Body");
        assert_eq!(values.get(id).leaves, [Scalar::F64, Scalar::F64]);
        assert_eq!(values.nir_ty(rec), Ty::Agg(id));
    }

    #[test]
    fn a_nested_record_flattens_in_place() {
        let mut core = emela_core::Module::new();
        let inner = record(
            &mut core,
            "Point",
            vec![("x", TypeId::INT), ("y", TypeId::INT)],
        );
        let outer = record(&mut core, "Wrapper", vec![("a", inner)]);
        let values = values_of(core, |b| {
            b.assign("v", outer, LirValue::Const(Const::Unit));
        });
        let id = values.agg(outer).expect("a value");
        assert_eq!(values.get(id).leaves, [Scalar::I32, Scalar::I32]);
        assert_eq!(values.get(id).field(0), FieldSpan { start: 0, len: 2 });
    }

    #[test]
    fn an_aggregate_beyond_the_return_register_limit_keeps_the_box() {
        let mut core = emela_core::Module::new();
        let wide = record(
            &mut core,
            "Vec3",
            vec![
                ("x", TypeId::FLOAT),
                ("y", TypeId::FLOAT),
                ("z", TypeId::FLOAT),
            ],
        );
        let values = values_of(core, |b| {
            b.assign("v", wide, LirValue::Const(Const::Unit));
        });
        assert_eq!(values.agg(wide), None);
    }

    #[test]
    fn a_field_that_is_a_reference_keeps_the_box() {
        let mut core = emela_core::Module::new();
        let rec = record(&mut core, "Named", vec![("name", TypeId::STRING)]);
        let values = values_of(core, |b| {
            b.assign("v", rec, LirValue::Const(Const::Unit));
        });
        assert_eq!(values.agg(rec), None);
        assert_eq!(values.nir_ty(rec), Ty::Ptr);
    }

    #[test]
    fn a_value_in_a_cell_keeps_the_box() {
        let mut core = emela_core::Module::new();
        let rec = record(&mut core, "Point", vec![("x", TypeId::INT)]);
        let cell = core.types.cell(rec);
        let values = values_of(core, |b| {
            let p = b.assign("p", rec, LirValue::Const(Const::Unit));
            b.assign(
                "c",
                cell,
                LirValue::Builtin {
                    op: Builtin::CellNew,
                    args: vec![Operand::Var(p)],
                },
            );
        });
        assert_eq!(values.agg(rec), None);
    }
}
