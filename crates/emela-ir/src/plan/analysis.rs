//! Public analyses that derive planner inputs and proof facts from a lowered
//! [`crate::ir::Function`] and from monomorphic Core types.
//!
//! The planner already computes structural use, escape, purity and constraint facts while
//! planning. This module exposes those facts as a stable proof record and adds the analyses that
//! turn a lowered function or a monomorphic Core shape into planner metadata without hand-written
//! annotations:
//!
//! - escape through extraction, containers, aliases, branch parameters and direct calls;
//! - read-only and fresh-allocation classification;
//! - shared-free uniqueness over ownership tokens, `Share`, aliases and branch/loop parameters;
//! - fail, suspend, host and `with`-release interaction from actual terminators, instructions,
//!   events and call-graph summaries;
//! - type obligations (including finalizer and release obligations) propagated recursively
//!   through arrays, records/tuples and sum/enum variants;
//! - sound integer ranges and size facts, leaving unknown values as `None` or empty.
//!
//! Nothing here invents a fact: a missing proof remains unknown and the planner keeps its
//! reference-counted or deopt fallback.

use emela_core::{Callee as CoreCallee, Expr as CoreExpr, FnId as CoreFnId, Module as CoreModule};
use emela_core::{Type as CoreType, TypeId as CoreTypeId};
use rustc_hash::{FxHashMap, FxHashSet};
use smol_str::SmolStr;

use crate::facts::{DefectKind, EffectAtom, Row, RowAtom, Type};
use crate::ir::ValueId;

use super::ir::*;
use super::planner::{analyze_input, type_obligations, value_constraints_for};

/// Proof record for one lowered function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionProofs {
    pub name: SmolStr,
    pub constraints: FunctionConstraints,
    pub values: FxHashMap<ValueId, ValueConstraints>,
    /// Union of known effect atoms, or `None` when an instruction has unknown effects.
    pub effects: Option<Row>,
    /// Union of known defect atoms, or `None` when an instruction has unknown defects.
    pub defects: Option<Row>,
    /// True when effects and defects are proved empty and the function has no fail, suspend or
    /// host interaction and no `with` release.
    pub pure: bool,
}

/// Propagates type obligation rules through nested records, sums and arrays.
pub fn derive_type_obligations(ty: &Type, rules: &[(Type, Obligations)]) -> Obligations {
    type_obligations(ty, rules)
}

fn proofs_from_analysis(
    input: &FunctionInput,
    analysis: &super::planner::FunctionAnalysis,
    effects: Option<Row>,
    defects: Option<Row>,
) -> FunctionProofs {
    let mut values = FxHashMap::default();
    for (value, _) in input.function.values.iter() {
        values.insert(value, value_constraints_for(input, analysis, value));
    }
    let pure = analysis.constraints.may_fail.is_false()
        && analysis.constraints.may_suspend.is_false()
        && !analysis.constraints.host_interaction
        && !analysis.constraints.has_with_release
        && effects.as_ref().is_some_and(Row::is_empty)
        && defects.as_ref().is_some_and(Row::is_empty);
    FunctionProofs {
        name: input.function.name.clone(),
        constraints: analysis.constraints,
        values,
        effects,
        defects,
        pure,
    }
}

/// Derives local effect/defect rows and direct-call dependencies from a function's actual
/// instructions and terminators.
fn derive_local_effect_rows(f: &crate::ir::Function) -> (Option<Row>, Option<Row>, Vec<SmolStr>) {
    let mut effects: Vec<RowAtom> = Vec::new();
    let mut defects: Vec<RowAtom> = Vec::new();
    let mut effects_known = true;
    let defects_known = true;
    let mut direct_calls: Vec<SmolStr> = Vec::new();
    let add_effect = |atom: EffectAtom, effects: &mut Vec<RowAtom>| {
        let row_atom = RowAtom::Effect(atom);
        if !effects.contains(&row_atom) {
            effects.push(row_atom);
        }
    };
    let add_defect = |kind: DefectKind, defects: &mut Vec<RowAtom>| {
        let row_atom = RowAtom::Defect(kind);
        if !defects.contains(&row_atom) {
            defects.push(row_atom);
        }
    };
    for (_, block) in f.blocks.iter() {
        for inst in &block.insts {
            match &inst.op {
                crate::ir::InstOp::Observe(event) => match event.kind {
                    crate::ir::EventKind::Effect(atom) => add_effect(atom, &mut effects),
                    crate::ir::EventKind::HostCall => {
                        add_effect(EffectAtom::HostCall, &mut effects);
                    }
                    crate::ir::EventKind::Suspend => add_effect(EffectAtom::Suspend, &mut effects),
                    crate::ir::EventKind::WithRelease => {}
                },
                crate::ir::InstOp::DirectCall { callee, .. } => {
                    direct_calls.push(callee.clone());
                }
                crate::ir::InstOp::Alias { .. }
                | crate::ir::InstOp::RegionReset { .. }
                | crate::ir::InstOp::Const(_)
                | crate::ir::InstOp::Binary { .. }
                | crate::ir::InstOp::Unary { .. }
                | crate::ir::InstOp::FloatBinary { .. }
                | crate::ir::InstOp::FloatNeg { .. }
                | crate::ir::InstOp::Sqrt { .. }
                | crate::ir::InstOp::ArrayLen { .. }
                | crate::ir::InstOp::RecordGet { .. }
                | crate::ir::InstOp::EnumTag { .. }
                | crate::ir::InstOp::EnumField { .. }
                | crate::ir::InstOp::OwnershipUnique { .. }
                | crate::ir::InstOp::ReprConvert { .. } => {
                    if let Some(result) = inst.result {
                        if let Some(row) = &f.values[result].facts.effects {
                            for atom in row.atoms() {
                                if let RowAtom::Effect(effect) = atom {
                                    add_effect(*effect, &mut effects);
                                }
                            }
                        } else if crate::contracts::contract_for_op(&inst.op).is_some() {
                            effects_known = false;
                        }
                        if let Some(row) = &f.values[result].facts.defects {
                            for atom in row.atoms() {
                                if let RowAtom::Defect(kind) = atom {
                                    add_defect(*kind, &mut defects);
                                }
                            }
                        }
                    }
                }
                _ => {
                    if let Some(cid) = crate::contracts::contract_for_op(&inst.op) {
                        let spec = crate::contracts::contract(cid);
                        for &atom in spec.effects {
                            add_effect(atom, &mut effects);
                        }
                        if let Some(result) = inst.result {
                            if let Some(row) = &f.values[result].facts.effects {
                                for atom in row.atoms() {
                                    if let RowAtom::Effect(effect) = atom {
                                        add_effect(*effect, &mut effects);
                                    }
                                }
                            }
                            if let Some(row) = &f.values[result].facts.defects {
                                for atom in row.atoms() {
                                    if let RowAtom::Defect(kind) = atom {
                                        add_defect(*kind, &mut defects);
                                    }
                                }
                            } else {
                                for &kind in spec.defects {
                                    add_defect(kind, &mut defects);
                                }
                            }
                        } else {
                            for &kind in spec.defects {
                                add_defect(kind, &mut defects);
                            }
                        }
                    } else if let Some(result) = inst.result {
                        if let Some(row) = &f.values[result].facts.effects {
                            for atom in row.atoms() {
                                if let RowAtom::Effect(effect) = atom {
                                    add_effect(*effect, &mut effects);
                                }
                            }
                        }
                        if let Some(row) = &f.values[result].facts.defects {
                            for atom in row.atoms() {
                                if let RowAtom::Defect(kind) = atom {
                                    add_defect(*kind, &mut defects);
                                }
                            }
                        }
                    }
                }
            }
        }
        match &block.term {
            Some(crate::ir::Terminator::Defect(defect)) => {
                add_defect(defect.kind, &mut defects);
            }
            Some(crate::ir::Terminator::Fail { .. }) => {}
            _ => {}
        }
    }
    direct_calls.sort();
    direct_calls.dedup();
    let effects_row = effects_known.then(|| Row::from_atoms(effects));
    let defects_row = defects_known.then(|| Row::from_atoms(defects));
    (effects_row, defects_row, direct_calls)
}

fn merge_rows(left: &Row, right: &Row) -> Row {
    Row::from_atoms(left.atoms().iter().chain(right.atoms().iter()).copied())
}

fn derive_effect_rows(f: &crate::ir::Function) -> (Option<Row>, Option<Row>) {
    let (effects, defects, calls) = derive_local_effect_rows(f);
    if calls.is_empty() {
        (effects, defects)
    } else {
        (None, None)
    }
}

/// Joins local effect/defect rows across direct calls (source `DirectCall` instructions and
/// explicit `PlanInput.calls`) in a module. Unresolved, duplicate or cyclic-only dependencies keep
/// the caller's rows unknown (`None`).
fn derive_module_effect_rows(
    functions: &[crate::ir::Function],
    calls: &[CallSiteInput],
) -> Vec<(Option<Row>, Option<Row>)> {
    let mut name_to_index: FxHashMap<&str, Option<usize>> = FxHashMap::default();
    for (index, function) in functions.iter().enumerate() {
        if let Some(existing) = name_to_index.get_mut(function.name.as_str()) {
            *existing = None;
        } else {
            name_to_index.insert(function.name.as_str(), Some(index));
        }
    }
    let locals: Vec<(Option<Row>, Option<Row>, Vec<SmolStr>)> =
        functions.iter().map(derive_local_effect_rows).collect();
    let mut deps: Vec<Vec<usize>> = vec![Vec::new(); functions.len()];
    let mut blocked: Vec<bool> = vec![false; functions.len()];
    for (index, (_, _, direct_calls)) in locals.iter().enumerate() {
        for callee in direct_calls {
            match name_to_index.get(callee.as_str()) {
                Some(Some(callee_index)) => deps[index].push(*callee_index),
                _ => blocked[index] = true,
            }
        }
    }
    for call in calls {
        if let Some(caller_deps) = deps.get_mut(call.caller) {
            if call.callee < functions.len() {
                caller_deps.push(call.callee);
            } else {
                blocked[call.caller] = true;
            }
        }
    }
    for caller_deps in &mut deps {
        caller_deps.sort_unstable();
        caller_deps.dedup();
    }
    let mut resolved: Vec<Option<(Option<Row>, Option<Row>)>> = vec![None; functions.len()];
    for (index, (effects, defects, _)) in locals.iter().enumerate() {
        if deps[index].is_empty() && !blocked[index] {
            resolved[index] = Some((effects.clone(), defects.clone()));
        }
    }
    loop {
        let mut changed = false;
        for (index, (effects, defects, _)) in locals.iter().enumerate() {
            if resolved[index].is_some() || blocked[index] {
                continue;
            }
            if deps[index].is_empty() {
                continue;
            }
            let mut call_effects = Row::pure();
            let mut call_defects = Row::pure();
            let mut waiting = false;
            let mut unresolved = false;
            for callee_index in &deps[index] {
                match &resolved[*callee_index] {
                    Some((Some(ce), Some(cd))) => {
                        call_effects = merge_rows(&call_effects, ce);
                        call_defects = merge_rows(&call_defects, cd);
                    }
                    Some(_) => {
                        unresolved = true;
                        break;
                    }
                    None => {
                        waiting = true;
                    }
                }
            }
            if unresolved {
                blocked[index] = true;
                continue;
            }
            if waiting {
                continue;
            }
            match (effects, defects) {
                (Some(le), Some(ld)) => {
                    resolved[index] = Some((
                        Some(merge_rows(le, &call_effects)),
                        Some(merge_rows(ld, &call_defects)),
                    ));
                    changed = true;
                }
                _ => blocked[index] = true,
            }
        }
        if !changed {
            break;
        }
    }
    resolved
        .into_iter()
        .map(|entry| entry.unwrap_or((None, None)))
        .collect()
}

fn analyze_single(input: &FunctionInput) -> Result<FunctionProofs, PlanError> {
    let plan_input = PlanInput {
        functions: vec![input.clone()],
        calls: Vec::new(),
    };
    let result = analyze_input(&plan_input)?;
    let analysis = &result.analyses[0];
    let (effects, defects) = derive_effect_rows(&input.function);
    Ok(proofs_from_analysis(input, analysis, effects, defects))
}

/// Analyzes one lowered function with empty metadata.
pub fn analyze_function(function: &crate::ir::Function) -> Result<FunctionProofs, PlanError> {
    analyze_function_with_metadata(function, &FunctionMetadata::new())
}

/// Analyzes one lowered function with explicit planning metadata.
pub fn analyze_function_with_metadata(
    function: &crate::ir::Function,
    metadata: &FunctionMetadata,
) -> Result<FunctionProofs, PlanError> {
    analyze_single(&FunctionInput::with_metadata(
        function.clone(),
        metadata.clone(),
    ))
}

/// Analyzes a module input (functions, metadata and direct calls) and returns the proof record
/// of every function, including call-graph escape, read-only and purity contributions.
pub fn analyze_plan_input(input: &PlanInput) -> Result<Vec<FunctionProofs>, PlanError> {
    let result = analyze_input(input)?;
    let functions: Vec<crate::ir::Function> = input
        .functions
        .iter()
        .map(|function_input| function_input.function.clone())
        .collect();
    let rows = derive_module_effect_rows(&functions, &input.calls);
    let mut out = Vec::with_capacity(input.functions.len());
    for (index, function_input) in input.functions.iter().enumerate() {
        let (effects, defects) = rows[index].clone();
        out.push(proofs_from_analysis(
            function_input,
            &result.analyses[index],
            effects,
            defects,
        ));
    }
    Ok(out)
}

/// Derives metadata fields that the lowered function itself establishes: value escape states and
/// function fail/suspend states. Existing obligations, type rules and explicit annotations are
/// preserved, and unknown source cases are recorded as `Unknown`.
pub fn derive_function_metadata(function: &crate::ir::Function) -> FunctionMetadata {
    let empty = FunctionMetadata::new();
    let proof = analyze_single(&FunctionInput::with_metadata(
        function.clone(),
        empty.clone(),
    ))
    .expect("a single function input is always well-formed");
    let mut metadata = FunctionMetadata::new();
    for (value, constraints) in &proof.values {
        metadata.mark_escape(*value, constraints.escape);
    }
    metadata.may_fail = Some(proof.constraints.may_fail);
    metadata.may_suspend = Some(proof.constraints.may_suspend);
    metadata
}

fn enrich_metadata(
    function: &crate::ir::Function,
    existing: &FunctionMetadata,
) -> FunctionMetadata {
    let proof = analyze_single(&FunctionInput::with_metadata(
        function.clone(),
        existing.clone(),
    ))
    .expect("a single function input is always well-formed");
    let mut metadata = existing.clone();
    for (value, constraints) in &proof.values {
        metadata
            .value_escape
            .entry(*value)
            .or_insert(constraints.escape);
    }
    if metadata.may_fail.is_none() {
        metadata.may_fail = Some(proof.constraints.may_fail);
    }
    if metadata.may_suspend.is_none() {
        metadata.may_suspend = Some(proof.constraints.may_suspend);
    }
    metadata
}

/// Enriches an existing planning input with derived metadata without overriding explicit
/// obligations or annotations already present.
pub fn derive_plan_input(mut input: PlanInput) -> Result<PlanInput, PlanError> {
    for function_input in &mut input.functions {
        function_input.metadata =
            enrich_metadata(&function_input.function, &function_input.metadata);
    }
    Ok(input)
}

/// Builds a planning input from lowered functions and direct-call records, deriving metadata for
/// every function from its source body.
pub fn derive_plan_input_from_functions(
    functions: Vec<crate::ir::Function>,
    calls: Vec<CallSiteInput>,
) -> Result<PlanInput, PlanError> {
    let mut input = PlanInput::new();
    for function in functions {
        let metadata = derive_function_metadata(&function);
        input.add_function_with_metadata(function, metadata);
    }
    input.calls = calls;
    Ok(input)
}

/// Report of obligations derived from one monomorphic Core function and its reachable Core types.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CoreObligationReport {
    pub function_name: String,
    /// Obligations for every reachable Core type, in type-id order.
    pub type_obligations: Vec<(CoreTypeId, Obligations)>,
    /// Obligation rules for the lowerable `emela_ir` forms of the reachable Core types.
    pub lowerable_type_obligations: Vec<(Type, Obligations)>,
    /// Types of `with` bindings that have a release expression.
    pub with_release_types: Vec<CoreTypeId>,
    pub may_fail: bool,
    pub may_suspend: bool,
    pub host_call: bool,
}

fn core_obligations_inner(
    core: &CoreModule,
    ty: CoreTypeId,
    released: &FxHashSet<CoreTypeId>,
    args: &[CoreTypeId],
    in_def: bool,
    visiting: &mut FxHashSet<CoreTypeId>,
) -> Obligations {
    if visiting.contains(&ty) {
        return Obligations::pure_data();
    }
    visiting.insert(ty);
    let mut result = if released.contains(&ty) {
        Obligations::pure_data().with_with_release()
    } else {
        Obligations::pure_data()
    };
    let core_ty = core.ty(ty);
    match core_ty {
        CoreType::Handler(_, _) | CoreType::Evidence | CoreType::Cell(_) => {
            result = result.with_finalizer();
        }
        CoreType::Any | CoreType::Fn(_) => {
            result = result.with_untracked();
        }
        CoreType::Param(i) => {
            if in_def {
                if let Some(arg) = args.get(*i) {
                    result = result.merge(core_obligations_inner(
                        core,
                        *arg,
                        released,
                        &[],
                        false,
                        visiting,
                    ));
                } else {
                    result = result.with_untracked();
                }
            } else {
                result = result.with_unknown();
            }
        }
        CoreType::Array(elem) | CoreType::List(elem) => {
            result = result.merge(core_obligations_inner(
                core, *elem, released, args, in_def, visiting,
            ));
        }
        CoreType::Tuple(elems) => {
            for elem in elems {
                result = result.merge(core_obligations_inner(
                    core, *elem, released, args, in_def, visiting,
                ));
            }
        }
        CoreType::Enum(id, enum_args) => {
            let def = &core.enums[*id];
            if def.external {
                result = result.with_untracked();
            } else {
                for variant in &def.variants {
                    for field in &variant.tys {
                        result = result.merge(core_obligations_inner(
                            core, *field, released, enum_args, true, visiting,
                        ));
                    }
                }
            }
        }
        CoreType::Int
        | CoreType::Int64
        | CoreType::UInt8
        | CoreType::UInt
        | CoreType::UInt64
        | CoreType::Float
        | CoreType::Bool
        | CoreType::String
        | CoreType::Bytes
        | CoreType::Unit
        | CoreType::Never
        | CoreType::Set(_) => {}
    }
    visiting.remove(&ty);
    result
}

/// Derives obligations for one monomorphic Core type, recursively through arrays, tuples,
/// enums, records and sum variants. Finalizer-bearing Core types (`Handler`, `Evidence`, `Cell`)
/// propagate as `finalizer`; untracked types (`Any`, function values, external enums and
/// uninstantiated parameters) propagate as `untracked`. Unknown generic parameters propagate as
/// `unknown`.
pub fn core_type_obligations(core: &CoreModule, ty: CoreTypeId) -> Obligations {
    core_type_obligations_with_release(core, ty, &FxHashSet::default())
}

fn core_type_obligations_with_release(
    core: &CoreModule,
    ty: CoreTypeId,
    released: &FxHashSet<CoreTypeId>,
) -> Obligations {
    core_obligations_inner(core, ty, released, &[], false, &mut FxHashSet::default())
}

fn collect_core_expr_info(
    core: &CoreModule,
    expr: &CoreExpr,
    released: &mut FxHashSet<CoreTypeId>,
    types: &mut FxHashSet<CoreTypeId>,
) {
    match expr {
        CoreExpr::Var(local) => {
            types.insert(core.locals[*local].ty);
        }
        CoreExpr::Let { var, .. } => {
            types.insert(core.locals[*var].ty);
        }
        CoreExpr::Lambda { params, ty, .. } => {
            types.insert(*ty);
            for param in params {
                types.insert(core.locals[*param].ty);
            }
        }
        CoreExpr::With { binds, .. } => {
            for bind in binds {
                types.insert(core.locals[bind.var].ty);
                if bind.release.is_some() {
                    released.insert(core.locals[bind.var].ty);
                }
            }
        }
        CoreExpr::Call { callee, .. } => match callee {
            CoreCallee::Direct { f, .. } => {
                if core.functions[*f].external.is_some() {
                    types.insert(CoreTypeId::STRING);
                }
            }
            CoreCallee::Indirect(_) | CoreCallee::Op { .. } => {
                types.insert(CoreTypeId::ANY);
            }
        },
        CoreExpr::Ctor { ty_args, .. } | CoreExpr::Builtin { ty_args, .. } => {
            for ty in ty_args {
                types.insert(*ty);
            }
        }
        CoreExpr::Fn { ty_args, .. } => {
            for ty in ty_args {
                types.insert(*ty);
            }
        }
        CoreExpr::List { elem, .. } => {
            types.insert(*elem);
        }
        _ => {}
    }
    expr.for_each_child(&mut |child| {
        collect_core_expr_info(core, child, released, types);
    });
}

/// Analyzes one monomorphic Core function and the Core types its signature and body mention.
///
/// The body is scanned for `with` bindings with releases and direct/indirect/external calls.
/// Type obligations are propagated recursively through records/tuples, sums/enums and arrays.
pub fn analyze_core_function_obligations(
    core: &CoreModule,
    root: CoreFnId,
) -> CoreObligationReport {
    let function = &core.functions[root];
    let mut released: FxHashSet<CoreTypeId> = FxHashSet::default();
    let mut mentioned: FxHashSet<CoreTypeId> = FxHashSet::default();
    for param in &function.params {
        mentioned.insert(core.locals[*param].ty);
    }
    mentioned.insert(function.ret);
    let mut host_call = false;
    let mut stack: Vec<&CoreExpr> = vec![&function.body];
    while let Some(expr) = stack.pop() {
        collect_core_expr_info(core, expr, &mut released, &mut mentioned);
        if let CoreExpr::Call { callee, .. } = expr {
            match callee {
                CoreCallee::Direct { f, .. } => {
                    if core.functions[*f].external.is_some() {
                        host_call = true;
                    }
                }
                CoreCallee::Indirect(_) | CoreCallee::Op { .. } => host_call = true,
            }
        }
        expr.for_each_child(&mut |child| stack.push(child));
    }
    // Collect nested type components of every mentioned type.
    let mut expanded: Vec<CoreTypeId> = mentioned.iter().copied().collect();
    while let Some(ty) = expanded.pop() {
        let mut push = |child: CoreTypeId, expanded: &mut Vec<CoreTypeId>| {
            if mentioned.insert(child) {
                expanded.push(child);
            }
        };
        match core.ty(ty) {
            CoreType::Array(elem) | CoreType::List(elem) | CoreType::Cell(elem) => {
                push(*elem, &mut expanded);
            }
            CoreType::Tuple(elems) => {
                for elem in elems {
                    push(*elem, &mut expanded);
                }
            }
            CoreType::Enum(id, args) => {
                for &arg in args {
                    push(arg, &mut expanded);
                }
                let def = &core.enums[*id];
                for variant in &def.variants {
                    for &field in &variant.tys {
                        push(field, &mut expanded);
                    }
                }
            }
            CoreType::Handler(_, args) => {
                for &arg in args {
                    push(arg, &mut expanded);
                }
            }
            CoreType::Fn(f) => {
                for &param in &f.params {
                    push(param, &mut expanded);
                }
                push(f.ret, &mut expanded);
            }
            _ => {}
        }
    }
    let mut type_ids: Vec<CoreTypeId> = mentioned.into_iter().collect();
    type_ids.sort_by_key(|ty| ty.index());
    let mut type_obligations = Vec::new();
    let mut lowerable_type_obligations = Vec::new();
    let mut seen_lowerable: FxHashSet<Type> = FxHashSet::default();
    for ty in &type_ids {
        let obligations = core_type_obligations_with_release(core, *ty, &released);
        if !obligations.is_pure_data() {
            type_obligations.push((*ty, obligations));
            if let Some(lowered) = lowerable_core_type(core, *ty, &[])
                && seen_lowerable.insert(lowered.clone())
            {
                lowerable_type_obligations.push((lowered, obligations));
            }
        }
    }
    let mut with_release_types: Vec<CoreTypeId> = released.into_iter().collect();
    with_release_types.sort_by_key(|ty| ty.index());
    CoreObligationReport {
        function_name: function.name.clone(),
        type_obligations,
        lowerable_type_obligations,
        with_release_types,
        may_fail: function.fails,
        may_suspend: function.suspends,
        host_call,
    }
}

fn lowerable_core_type(core: &CoreModule, ty: CoreTypeId, args: &[CoreTypeId]) -> Option<Type> {
    let core_ty = emela_core::Typer::new(core).ty(ty).clone();
    match core_ty {
        CoreType::Int => Some(Type::Int),
        CoreType::Bool => Some(Type::Bool),
        CoreType::Float => Some(Type::Float),
        CoreType::String => Some(Type::String),
        CoreType::Unit => Some(Type::Record(Vec::new())),
        CoreType::Array(elem) => Some(Type::Array(Box::new(lowerable_core_type(
            core, elem, args,
        )?))),
        CoreType::Tuple(elems) => {
            let mut fields = Vec::with_capacity(elems.len());
            for elem in elems {
                fields.push(lowerable_core_type(core, elem, args)?);
            }
            Some(Type::Record(fields))
        }
        CoreType::Enum(id, enum_args) => {
            let def = &core.enums[id];
            if def.external || def.variants.is_empty() || def.error {
                return None;
            }
            let mut variants = Vec::with_capacity(def.variants.len());
            for variant in &def.variants {
                let mut fields = Vec::with_capacity(variant.tys.len());
                for &field in &variant.tys {
                    fields.push(lowerable_core_type(core, field, &enum_args)?);
                }
                variants.push(fields);
            }
            if variants.len() == 1 {
                Some(Type::Record(variants.remove(0)))
            } else {
                Some(Type::Sum(variants))
            }
        }
        CoreType::Param(i) => match args.get(i) {
            Some(&arg) => lowerable_core_type(core, arg, &[]),
            None => None,
        },
        _ => None,
    }
}

/// Derives planning metadata for a lowered function using both the lowered proof analysis and
/// the monomorphic Core shape of the source function. Lowerable type obligations are attached as
/// metadata rules, and Core failure/suspension flags are joined into the metadata constraints.
pub fn derive_core_function_metadata(
    core: &CoreModule,
    root: CoreFnId,
    lowered: &crate::ir::Function,
) -> Result<FunctionMetadata, PlanError> {
    let mut metadata = derive_function_metadata(lowered);
    let report = analyze_core_function_obligations(core, root);
    metadata.type_obligations = report.lowerable_type_obligations;
    if report.may_fail {
        metadata.may_fail = Some(ConstraintState::Known(true));
    }
    if report.may_suspend {
        metadata.may_suspend = Some(ConstraintState::Known(true));
    }
    Ok(metadata)
}
