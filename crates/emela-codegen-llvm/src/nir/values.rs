//! Layer 6 by-value representation for the direct LLVM lowering.
//!
//! Layouts come from the shared [`emela_lir::analysis::values::Values`] with
//! [`emela_lir::analysis::values::Options::llvm()`] (no leaf cap), intersected with the boundaries
//! that the low-level lowering converts to one C-ABI word: scheduler callbacks, roots, external
//! functions, constants, error shows, suspending results, and destinations that cannot produce a
//! by-value aggregate. A type used in a non-convertible position is excluded module-wide.

use emela_core::{Builtin, Type, TypeId};
use emela_lir::{
    Callee, Const, FnId as LirFnId, Function as LirFunction, Module as LirModule, Operand, Repr,
    Stmt, Value,
};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::nir::{Agg, AggId, FieldSpan, Scalar, Ty, abi};

/// The by-value layouts of a module, keyed by Core type.
#[derive(Debug)]
pub(crate) struct Values<'m> {
    core: &'m emela_core::Module,
    inner: emela_lir::analysis::values::Values<'m>,
    layouts: Vec<Agg>,
    of: FxHashMap<TypeId, Option<AggId>>,
}

impl<'m> Values<'m> {
    pub(crate) fn new(lir: &'m LirModule, scheduler: &[LirFnId], roots: &[LirFnId]) -> Self {
        let inner = emela_lir::analysis::values::Values::new(
            lir,
            emela_lir::analysis::values::Options::llvm(),
        );
        let excluded = excluded(lir, scheduler, roots, &inner);
        let core = &lir.core;
        let mut layouts = Vec::new();
        let mut of = FxHashMap::default();
        // Collect every type the module can name (variables and results, plus their component
        // types), in type-table order for deterministic aggregate ids.
        let mut types = FxHashSet::default();
        for (_, f) in lir.functions.iter() {
            for (_, v) in f.vars.iter() {
                collect_ty(core, v.ty, &mut types);
            }
            collect_ty(core, f.ret, &mut types);
        }
        let mut types: Vec<TypeId> = types.into_iter().collect();
        types.sort_by_key(|t| t.index());
        for ty in types {
            let id = inner
                .index(ty)
                .filter(|_| !excluded.contains(&ty))
                .and_then(|i| {
                    let l = inner.get(i);
                    let leaves: Vec<Scalar> = l
                        .leaves
                        .iter()
                        .map(|&r| match r {
                            Repr::I32 => Scalar::I32,
                            Repr::I64 => Scalar::I64,
                            Repr::F64 => Scalar::F64,
                            Repr::Ref | Repr::Void => Scalar::Ptr,
                        })
                        .collect();
                    if leaves.is_empty() || leaves.iter().any(|&s| s == Scalar::Ptr) {
                        return None;
                    }
                    let agg = Agg {
                        name: l.name.clone(),
                        leaves,
                        fields: l
                            .fields
                            .iter()
                            .map(|f| FieldSpan {
                                start: f.start,
                                len: f.len,
                            })
                            .collect(),
                    };
                    let id = layouts.len() as AggId;
                    layouts.push(agg);
                    Some(id)
                });
            of.insert(ty, id);
        }
        Values {
            core,
            inner,
            layouts,
            of,
        }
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

    /// The low-level ABI type of a Core type under this representation.
    pub(crate) fn nir_ty(&self, ty: TypeId) -> Ty {
        match self.agg(ty) {
            Some(id) => Ty::Agg(id),
            None => abi::nir_ty(self.core, ty),
        }
    }

    #[allow(dead_code)]
    pub(crate) fn shared(&self) -> &emela_lir::analysis::values::Values<'m> {
        &self.inner
    }
}

/// Collects `ty` and every type it is made of, for building the aggregate table.
fn collect_ty(core: &emela_core::Module, ty: TypeId, out: &mut FxHashSet<TypeId>) {
    if !out.insert(ty) {
        return;
    }
    match core.ty(ty) {
        Type::Tuple(ts) => {
            for &t in ts {
                collect_ty(core, t, out);
            }
        }
        Type::Enum(id, args) => {
            for &t in args {
                collect_ty(core, t, out);
            }
            for v in &core.enums[*id].variants {
                for &t in &v.tys {
                    let resolved = match core.ty(t) {
                        Type::Param(i) if *i < args.len() => args[*i],
                        _ => t,
                    };
                    collect_ty(core, resolved, out);
                }
            }
        }
        Type::Array(t) | Type::List(t) | Type::Cell(t) => collect_ty(core, *t, out),
        Type::Set(s) => {
            for &t in &s.params {
                collect_ty(core, t, out);
            }
        }
        _ => {}
    }
}

/// A value of `ty` that can be produced as a by-value aggregate by this lowering.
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
            | Value::Const(emela_lir::Const::Unit)
    )
}

/// Adds `ty` and every type reachable from it to `out`.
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

/// The Core types the low-level lowering keeps boxed (see the module documentation).
fn excluded(
    m: &LirModule,
    scheduler: &[LirFnId],
    roots: &[LirFnId],
    inner: &emela_lir::analysis::values::Values<'_>,
) -> FxHashSet<TypeId> {
    let core = &m.core;
    let mut out = FxHashSet::default();

    // A cell holds its content as one word and cannot hold a by-value aggregate.
    for ty in core.types.iter() {
        if let Type::Cell(elem) = ty {
            mark_subtree(core, *elem, &mut out);
        }
    }

    // Scheduler adapters, roots, externals, constants and error shows are called through fixed C
    // ABI signatures, so no parameter or result may flatten.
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
        if f.external.is_some() || f.constant || m.error_shows.iter().any(|&(_, show)| show == id) {
            exclude_sig(f, &mut out);
        }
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
            if let Some(d) = dst {
                if on_suspend.is_some() || !can_produce_agg(value) {
                    out.insert(f.vars[*d].ty);
                }
            }
            let mark_var = |o: &Operand, out: &mut FxHashSet<TypeId>| {
                if let Operand::Var(v) = o {
                    out.insert(f.vars[*v].ty);
                }
            };
            match value {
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
                Value::Call {
                    callee: Callee::Op { effect, op, .. },
                    args,
                    ..
                } if core.effects[*effect].ops[*op].type_params > 0 => {
                    for a in args {
                        mark_subtree(core, operand_ty(f, a), &mut out);
                        if let Operand::Var(v) = a
                            && let Type::Fn(ft) = core.ty(f.vars[*v].ty)
                        {
                            out.insert(ft.ret);
                        }
                    }
                }
                Value::Prim { args, .. } | Value::Builtin { args, .. } => {
                    for a in args {
                        mark_var(a, &mut out);
                    }
                }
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
                    Callee::Op { effect, op, .. } => core.effects[*effect].ops[*op].params.clone(),
                };
                for (a, &p) in args.iter().zip(&params) {
                    if (out.contains(&p) || inner.index(p).is_none())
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
    out
}
