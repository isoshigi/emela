//! Layer 6 by-value representation for the direct LLVM lowering.
//!
//! Layouts come from the shared [`emela_lir::analysis::values::Values`] with
//! [`emela_lir::analysis::values::Options::llvm`] (no padding, fixed C-ABI boundaries and
//! lowering-specific operand exclusions). This module only adapts the shared [`Layout`] to the
//! LLVM lowering's [`Agg`] table.

use emela_core::{Type, TypeId};
use emela_lir::{FnId as LirFnId, Module as LirModule, Repr};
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
            emela_lir::analysis::values::Options::llvm(roots, scheduler),
        );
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
            let id = inner.index(ty).and_then(|i| {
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
