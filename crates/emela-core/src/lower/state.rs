//! The built-in handler `State` (`[effect.state]`).
//!
//! An item of a with that names it makes a cell with the initial value, and binds a handler value
//! whose operations read and write the cell:
//!
//! ```text
//! with st = State(0) { … }
//! ⇒ let cell = $cellNew(0)
//!   let st = State {
//!     get: fn() { $cellGet(cell) },
//!     set: fn(value) { $cellSet(cell, value) },
//!     update: fn(f) { $cellSet(cell, f($cellGet(cell))) },
//!   }
//! ```
//!
//! Unlike those in `lower/builtin_handler.rs`, it implements an ordinary effect, which handlers
//! written in Emela may implement too. Its effect therefore gets no operation that returns the
//! cell, and every operation is called through the handler value. No task waits for a state, so
//! the scheduler does not know it: the with of a State needs no `Scheduler.with_begin`.
//!
//! The state stays in the cell while the body is suspended, so it carries over when the body
//! resumes. The release does nothing.

use emela_resolve::hir::{DefId, DefModule};

use super::Lowerer;
use crate::intrinsics::Builtin;
use crate::ir::{Callee, EffectId, Expr, Lit, Local, TypeId};

impl Lowerer<'_> {
    /// Whether `def` is the effect or the built-in handler `State` of the bundled std: the two
    /// have the same name (`[module.resolution]`).
    pub(super) fn is_state(&self, def: DefId) -> bool {
        let data = &self.hir.defs[def];
        data.name == "State"
            && matches!(data.module, DefModule::Source(m)
                if self.module_names[m] == "Std.State")
    }

    /// Whether `def` is the effect or built-in handler `States` of the bundled std (POC).
    pub(super) fn is_states(&self, def: DefId) -> bool {
        let data = &self.hir.defs[def];
        data.name == "States"
            && matches!(data.module, DefModule::Source(m)
                if self.module_names[m] == "Std.State")
    }

    /// Whether `op` is `make` of the effect `effect` (`Std.State.States.make`, POC).
    pub(super) fn is_states_make(&self, effect: DefId, op: DefId) -> bool {
        self.hir.defs[op].name == "make"
            && self.hir.defs[op].parent == Some(effect)
            && self.is_states(effect)
    }

    /// POC: the parts of a `States` handler value: the region local it is bound from, the
    /// handler value expression (`States { _region: fn() -> Region { reg } }`), and the
    /// release expression (`$regionEnd(reg)`).
    pub(super) fn states_parts(&mut self, effect: EffectId) -> Option<(Local, Expr, Expr)> {
        let effect = self.module.handler_effect(effect);
        let reg_ty = self.module.region();
        let reg = self.module.local("region", reg_ty);
        let lambda = self.op_lambda(false, Vec::new(), reg_ty, Expr::Var(reg));
        let handler = Expr::Handler {
            name: "States".to_owned(),
            effect,
            ops: vec![lambda],
        };
        let release = Expr::Builtin {
            op: Builtin::RegionEnd,
            ty_args: Vec::new(),
            args: vec![Expr::Var(reg)],
        };
        Some((reg, handler, release))
    }

    /// POC: `handler.make(initial)` lowered directly: fetch the region through the
    /// handler's `_region` operation, make a tracked cell in it, and wrap it as a `State`
    /// handler value (`state_effect` is the `State[S]` effect).
    pub(super) fn states_make_expr(
        &mut self,
        handler: Expr,
        states_effect: EffectId,
        state_effect: EffectId,
        initial: Expr,
    ) -> Option<Expr> {
        let states_effect = self.module.handler_effect(states_effect);
        let state_effect = self.module.handler_effect(state_effect);
        let index = self.module.effects[states_effect]
            .ops
            .iter()
            .position(|o| o.name == "_region")?;
        let content = self.module.effects[state_effect].args.first().copied()?;
        let reg_ty = self.module.region();
        let reg = self.module.local("region", reg_ty);
        let region = Expr::Call {
            callee: Callee::Op {
                handler: Box::new(handler),
                effect: states_effect,
                op: index,
                ty_args: Vec::new(),
            },
            args: Vec::new(),
            fails: false,
            suspends: false,
        };
        let cell = Expr::Builtin {
            op: Builtin::RegionCellNew,
            ty_args: vec![content],
            args: vec![Expr::Var(reg), initial],
        };
        let handler = self.state_handler_from_cell(state_effect, cell)?;
        Some(Expr::Let {
            var: reg,
            value: Box::new(region),
            body: Box::new(handler),
        })
    }

    /// POC: a `State` item in a with begins its own region and allocates the cell in it, so that
    /// cyclic state values are tracked like `States` cells and severed at the end of the with.
    /// Returns the region local, the handler value and the region-end release.
    pub(super) fn state_parts(
        &mut self,
        effect: EffectId,
        initial: Expr,
    ) -> Option<(Local, Expr, Expr)> {
        let resolved = self.module.handler_effect(effect);
        let state = self.module.effects[resolved]
            .ops
            .iter()
            .find(|o| o.name == "get")?
            .ret;
        let reg_ty = self.module.region();
        let reg = self.module.local("region", reg_ty);
        let cell = Expr::Builtin {
            op: Builtin::RegionCellNew,
            ty_args: vec![state],
            args: vec![Expr::Var(reg), initial],
        };
        let value = self.state_handler_from_cell(effect, cell)?;
        let release = Expr::Builtin {
            op: Builtin::RegionEnd,
            ty_args: Vec::new(),
            args: vec![Expr::Var(reg)],
        };
        Some((reg, value, release))
    }

    /// The handler value of a new state for an item that provides `effect` (`State[S]` or a label
    /// of it), whose initial value is the argument in `args`.
    pub(super) fn state_handler(&mut self, effect: EffectId, args: Vec<Expr>) -> Option<Expr> {
        let [initial]: [Expr; 1] = args.try_into().ok()?;
        // The content type is the `get` result of the resolved effect (`state_handler_from_cell`
        // resolves a label itself); read it here for the plain cell.
        let resolved = self.module.handler_effect(effect);
        let ops = self.module.effects[resolved].ops.clone();
        let state = ops.iter().find(|o| o.name == "get")?.ret;
        let cell = Expr::Builtin {
            op: Builtin::CellNew,
            ty_args: vec![state],
            args: vec![initial],
        };
        self.state_handler_from_cell(effect, cell)
    }

    /// The handler value of a state whose cell is the already-made expression `cell_expr`.
    pub(super) fn state_handler_from_cell(
        &mut self,
        effect: EffectId,
        cell_expr: Expr,
    ) -> Option<Expr> {
        // On the right of `by`, `effect` is the label (`Hits by State(0)`, `[effect.label]`).
        let effect = self.module.handler_effect(effect);
        let ops = self.module.effects[effect].ops.clone();
        let state = ops.iter().find(|o| o.name == "get")?.ret;
        let cell_ty = self.module.cell(state);
        let cell = self.module.local("cell", cell_ty);
        let mut lambdas = Vec::with_capacity(ops.len());
        for op in &ops {
            let params: Vec<Local> = op
                .params
                .iter()
                .map(|&t| self.module.local("x", t))
                .collect();
            let value = match (op.name.as_str(), params.as_slice()) {
                ("get", []) => cell_get(state, cell),
                ("set", &[value]) => cell_set(state, cell, Expr::Var(value)),
                // The function is pure (`[effect.state]`), so read, call and write happen in one
                // step. Being a function value it takes the evidence table, which is empty for it.
                ("update", &[f]) => {
                    let updated = Expr::Call {
                        callee: Callee::Indirect(Box::new(Expr::Var(f))),
                        args: vec![cell_get(state, cell), Expr::Lit(Lit::Unit)],
                        fails: false,
                        suspends: false,
                    };
                    cell_set(state, cell, updated)
                }
                _ => return None,
            };
            lambdas.push(self.op_lambda(op.fails, params, op.ret, value));
        }
        Some(Expr::Let {
            var: cell,
            value: Box::new(cell_expr),
            body: Box::new(Expr::Handler {
                name: "State".to_owned(),
                effect,
                ops: lambdas,
            }),
        })
    }
}

fn cell_get(state: TypeId, cell: Local) -> Expr {
    Expr::Builtin {
        op: Builtin::CellGet,
        ty_args: vec![state],
        args: vec![Expr::Var(cell)],
    }
}

fn cell_set(state: TypeId, cell: Local, value: Expr) -> Expr {
    Expr::Builtin {
        op: Builtin::CellSet,
        ty_args: vec![state],
        args: vec![Expr::Var(cell), value],
    }
}
