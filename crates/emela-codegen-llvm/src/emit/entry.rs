//! Entry points, exports, external functions, scheduler adapters and state-machine wrappers.

use emela_core::{HostModule, Scheduler, Type, TypeId};
use emela_lir::{Function as LirFunction, Repr};
use emela_runtime_c::abi::EM_HOST_UNIT;
use inkwell::module::Linkage as LlvmLinkage;
use inkwell::values::{FunctionValue, GlobalValue};

use crate::abi::{self, Bits, CHostTy, RuntimeFn as Rt, RuntimeGlobal as Rg};
use crate::types::{Const, Linkage, Scalar, Sig, Ty};

use super::*;

impl<'ctx, 'm, 'v> Lowerer<'ctx, 'm, 'v> {
    /// The `_sm` entry: when `em_fr != NULL`, restore the saved variables of the frame's state
    /// and jump to that state's resume block; otherwise fall through to the body entry.
    pub(super) fn resume_dispatch(
        &mut self,
        cx: &mut Cx<'_, 'ctx, 'v, 'm>,
        resumes: &[ResumePoint],
        blocks: &[BlockId],
        body_entry: BlockId,
    ) {
        let fb = &mut cx.fb;
        let fr = Value::Local(fb.param(0));
        let null = fb.null();
        let has_fr = fb.cmp(crate::types::CmpOp::Ne, Scalar::Ptr, fr, Value::Local(null));
        let dispatch_b = fb.block();
        fb.br_if(Value::Local(has_fr), dispatch_b, body_entry);
        fb.at(dispatch_b);
        let state = fb.load_with(
            Scalar::I32,
            fr,
            crate::layout::slot_offset(1),
            LoadMeta::tagged(TbaaTag::HeapSlot),
        );
        let mut cases = Vec::new();
        let mut restore_blocks = Vec::new();
        for (r, &target) in resumes.iter().zip(blocks) {
            let b = fb.block();
            restore_blocks.push(b);
            cases.push((r.state as i64, b));
            let _ = target;
        }
        let default_b = fb.block();
        fb.switch(Value::Local(state), Scalar::I32, cases, default_b);
        fb.at(default_b);
        let e = self.runtime_fn(Rt::Unreachable);
        fb.call(
            Vec::new(),
            Callee::Direct(e),
            Sig::new([], Ty::Void),
            Vec::new(),
        );
        fb.unreachable();
        for ((r, &b), &target) in resumes.iter().zip(&restore_blocks).zip(blocks) {
            fb.at(b);
            for (i, &(v, repr, agg)) in r.saved.iter().enumerate() {
                let loaded = self.load_fb(fb, repr, fr, crate::layout::slot_offset(3 + i as i64));
                let restored = if let Some(id) = agg {
                    self.unbox_agg_fb(fb, id, Value::Local(loaded))
                } else {
                    loaded
                };
                fb.assign(v, Value::Local(restored));
            }
            let e = self.runtime_fn(Rt::FrameFree);
            fb.call(
                Vec::new(),
                Callee::Direct(e),
                Sig::new([Ty::Ptr], Ty::Void),
                vec![fr],
            );
            if let Some((dst, repr, agg)) = r.dst {
                let val = word_to_repr(fb, repr, Value::Local(fb.param(1)));
                let val = if let Some(id) = agg {
                    self.unbox_agg_fb(fb, id, Value::Local(val))
                } else {
                    val
                };
                fb.assign(dst, Value::Local(val));
            }
            fb.br(target);
        }
    }

    /// The function itself (entering `_sm` without a frame) and its resume wrapper for the driver.
    pub(super) fn machine_wrappers(&mut self, lid: LirFnId) {
        let fid = self.funcs[ix(lid)];
        let f = &self.lir().functions[lid];
        let sig = self.lir_sig(f);
        let sm = self.machines[&lid];
        let sm_sig = {
            let mut params = vec![Ty::Ptr, Ty::I64];
            params.extend(sig.params.iter().copied());
            Sig::new(params, sig.ret)
        };
        let mut fb = FnBuilder::new(self.context, self.values, fid, sig.clone(), self.metadata);
        let mut args = vec![Value::Null, Value::Const(Const::I64(0))];
        for i in 0..sig.params.len() {
            args.push(Value::Local(fb.param(i)));
        }
        let rets = sm_sig.ret_count();
        let d: Vec<_> = (0..rets).map(|_| fb.local(sm_sig.ret)).collect();
        fb.call(d.clone(), Callee::Direct(sm), sm_sig, args);
        fb.ret(d.into_iter().map(Value::Local).collect());
        fb.finish();
    }

    pub(super) fn resume_wrapper(&mut self, lid: LirFnId) {
        let resume_id = self.resumes[&lid];
        let sm = self.machines[&lid];
        let f = &self.lir().functions[lid];
        let base_sig = self.lir_sig(f);
        let sm_sig = {
            let mut params = vec![Ty::Ptr, Ty::I64];
            params.extend(base_sig.params.iter().copied());
            Sig::new(params, base_sig.ret)
        };
        let mut fb = FnBuilder::new(
            self.context,
            self.values,
            resume_id,
            Sig::new([Ty::Ptr, Ty::I64], Ty::I64),
            self.metadata,
        );
        let mut args = vec![Value::Local(fb.param(0)), Value::Local(fb.param(1))];
        for p in sm_sig.params.iter().skip(2) {
            let z = match p {
                Ty::I32 => fb.i32(0),
                Ty::I64 => fb.i64(0),
                Ty::F64 => fb.f64(0),
                Ty::Agg(id) => fb.agg_zero(*id),
                _ => fb.null(),
            };
            args.push(Value::Local(z));
        }
        let rets = sm_sig.ret_count();
        let d: Vec<_> = (0..rets).map(|_| fb.local(sm_sig.ret)).collect();
        fb.call(d.clone(), Callee::Direct(sm), sm_sig.clone(), args);
        let result = match sm_sig.ret {
            Ty::Void => fb.i64(0),
            Ty::F64 => fb.bitcast(Scalar::I64, d[0]),
            Ty::I32 => fb.convert(Scalar::I64, Value::Local(d[0])),
            Ty::Ptr => fb.bitcast(Scalar::I64, Value::Local(d[0])),
            Ty::I64 => d[0],
            // The result of a suspending function is excluded from by-value flattening and the
            // resume channel carries one word; these cases cannot occur.
            Ty::Agg(_) | Ty::Pair => fb.i64(0),
        };
        fb.ret(vec![Value::Local(result)]);
        fb.finish();
    }

    /// The function a `const`'s callers call: evaluates the body once and remembers its word value
    /// or defect in the `em_const` cell (spec 5.6).
    pub(super) fn const_wrapper(&mut self, id: FunctionValue<'ctx>, f: &LirFunction, lid: LirFnId) {
        let ret = emela_lir::repr_of(self.core(), f.ret);
        let cell = self.const_cell(id, &f.name, lid);
        let init = self.inits[&lid];
        let sig = self.lir_sig(f);
        let mut fb = FnBuilder::new(self.context, self.values, id, sig.clone(), self.metadata);
        let cell_p = fb.data(cell);
        let enter = self.runtime_fn(Rt::ConstEnterPair);
        let enter_sig = Rt::ConstEnterPair.sig();
        let entered = [fb.local(Ty::I64), fb.local(Ty::I64)];
        fb.call(
            entered.to_vec(),
            Callee::Direct(enter),
            enter_sig,
            vec![Value::Local(cell_p)],
        );
        let end_b = fb.block();
        let eval_b = fb.block();
        let out_word = fb.local(Ty::I64);
        fb.assign(out_word, Value::Local(entered[0]));
        let zero = fb.i64(0);
        let must_eval = fb.cmp(
            crate::types::CmpOp::Ne,
            Scalar::I64,
            Value::Local(entered[1]),
            Value::Local(zero),
        );
        fb.br_if(Value::Local(must_eval), eval_b, end_b);
        fb.at(eval_b);
        let init_sig = sig.clone();
        let rets = init_sig.ret_count();
        let d: Vec<_> = (0..rets).map(|_| fb.local(init_sig.ret)).collect();
        fb.call(d.clone(), Callee::Direct(init), init_sig, Vec::new());
        let w = word_from_ret(&mut fb, ret, &d);
        let leave = self.runtime_fn(Rt::ConstLeave);
        let leave_sig = Rt::ConstLeave.sig();
        fb.call(
            Vec::new(),
            Callee::Direct(leave),
            leave_sig,
            vec![Value::Local(cell_p), Value::Local(w)],
        );
        fb.assign(out_word, Value::Local(w));
        fb.br(end_b);
        fb.at(end_b);
        let out_val = out_word;
        match ret {
            Repr::Void => fb.ret(Vec::new()),
            Repr::F64 => {
                let v = fb.bitcast(Scalar::F64, Value::Local(out_val));
                fb.ret(vec![Value::Local(v)]);
            }
            Repr::I32 | Repr::I64 => {
                let v = fb.convert(
                    if ret == Repr::I32 {
                        Scalar::I32
                    } else {
                        Scalar::I64
                    },
                    Value::Local(out_val),
                );
                fb.ret(vec![Value::Local(v)]);
            }
            Repr::Ref => {
                let v = fb.bitcast(Scalar::Ptr, Value::Local(out_val));
                fb.ret(vec![Value::Local(v)]);
            }
        }
        fb.finish();
    }

    fn const_cell(
        &mut self,
        id: FunctionValue<'ctx>,
        name: &str,
        lid: LirFnId,
    ) -> GlobalValue<'ctx> {
        if let Some(&d) = self.const_cells.get(&id) {
            return d;
        }
        let index = ix(lid);
        let is_ref = emela_lir::repr_of(self.core(), self.lir().functions[lid].ret) == Repr::Ref;
        let d = self.statics.const_cell(index, name, is_ref);
        self.const_cells.insert(id, d);
        d
    }

    /// An external function: converts arguments to the host C ABI, calls the host function and
    /// converts the result back (spec 12.4, 12.6).
    pub(super) fn external(
        &mut self,
        id: FunctionValue<'ctx>,
        f: &LirFunction,
        ext: &emela_core::External,
    ) {
        let sig = self.lir_sig(f);
        let mut fb = FnBuilder::new(self.context, self.values, id, sig.clone(), self.metadata);
        let Some(binding) = ext.binding("c") else {
            let msg = format!(
                "external function `{}` is not available on this target",
                crate::names::display_name(&f.name)
            );
            let s = self.statics.cstr(msg.as_bytes());
            let p = fb.data(s);
            let e = self.runtime_fn(Rt::RaiseCstr);
            fb.call(
                Vec::new(),
                Callee::Direct(e),
                Sig::new([Ty::Ptr], Ty::Void),
                vec![Value::Local(p)],
            );
            self.ret_dummy(&mut fb, emela_lir::repr_of(self.core(), f.ret));
            fb.finish();
            return;
        };
        let host = match &binding.host {
            emela_core::HostRef::Global(name) => name.clone(),
            emela_core::HostRef::Import { module, name } => {
                match module {
                    HostModule::Bundled(p) => {
                        if !self.bundled.contains(p) {
                            self.bundled.push(p.clone());
                        }
                    }
                    HostModule::File(p) => {
                        if !self.host_files.contains(p) {
                            self.host_files.push(p.clone());
                        }
                    }
                    HostModule::Named(_) => {}
                }
                name.clone()
            }
        };
        if !crate::names::is_c_identifier(&host) {
            self.errors.push(LowerError::new(
                LowerErrorKind::Unsupported,
                format!(
                    "`{host}` in `@external(c, ...)` of `{}` is not a C function name",
                    f.name
                ),
            ));
        }
        let core = self.core();
        let ret = emela_lir::repr_of(core, f.ret);
        let mut host_params = Vec::new();
        let mut ok = true;
        for &p in &f.params {
            match abi::c_ty(core, f.vars[p].ty) {
                Some(t) => host_params.push((p, t)),
                None => {
                    self.host_type_error(f, f.vars[p].ty, "takes");
                    ok = false;
                    break;
                }
            }
        }
        let ret_ty = if f.ret == TypeId::UNIT || f.ret == TypeId::NEVER {
            Some(CHostTy {
                params: &[],
                ret: Ty::Void,
                bits: Bits::Direct,
                task_kind: EM_HOST_UNIT,
            })
        } else {
            match abi::c_ty(core, f.ret) {
                Some(t) => Some(t),
                None => {
                    self.host_type_error(f, f.ret, "returns");
                    ok = false;
                    None
                }
            }
        };
        let Some(ret_ty) = ret_ty.filter(|_| ok) else {
            self.ret_dummy(&mut fb, emela_lir::repr_of(self.core(), f.ret));
            fb.finish();
            return;
        };
        let mut hs = Vec::new();
        for (_, t) in &host_params {
            hs.extend_from_slice(t.params);
        }
        if f.suspends {
            hs.push(Ty::Ptr);
        }
        let host_sig = Sig::new(hs, if f.suspends { Ty::Void } else { ret_ty.ret });
        let he = self.declare_host_fn(&host, &host_sig);
        // A String argument containing U+0000 sets a pending defect and `em_cstr` returns
        // NULL. That abnormal path returns a dummy value directly without calling the host or
        // converting an uninitialised result; only the normal path continues to the call.
        let has_string = host_params.iter().any(|(_, t)| t.bits == Bits::String);
        let err_b = has_string.then(|| fb.block());
        let mut args = Vec::new();
        for (i, (p, t)) in host_params.iter().enumerate() {
            let v = Value::Local(fb.param(i));
            match t.bits {
                Bits::String => {
                    let c = self.ext_word_fb(&mut fb, Rt::Cstr, vec![v]);
                    let null = fb.null();
                    let is_null = fb.cmp(
                        crate::types::CmpOp::Eq,
                        Scalar::Ptr,
                        Value::Local(c),
                        Value::Local(null),
                    );
                    let cont = fb.block();
                    fb.br_if_weighted(Value::Local(is_null), err_b.unwrap(), cont, COLD_THEN);
                    fb.at(cont);
                    args.push(Value::Local(c));
                }
                Bits::Bytes => {
                    let data = self.ext_word_fb(&mut fb, Rt::BytesData, vec![v]);
                    let len = self.ext_word_fb(&mut fb, Rt::BytesLen, vec![v]);
                    args.push(Value::Local(data));
                    args.push(Value::Local(len));
                }
                Bits::Bool => {
                    let zero = fb.i32(0);
                    let b = fb.cmp(crate::types::CmpOp::Ne, Scalar::I32, v, Value::Local(zero));
                    args.push(Value::Local(b));
                }
                Bits::Handle => {
                    let h = self.ext_word_fb(&mut fb, Rt::HostGet, vec![v]);
                    args.push(Value::Local(h));
                }
                Bits::Direct => {
                    if let Some(&ty) = t.params.first()
                        && ty == Ty::I32
                        && f.vars[*p].repr == Repr::Ref
                    {
                        let b = fb.bitcast(Scalar::I32, v);
                        args.push(Value::Local(b));
                    } else if !t.params.is_empty() {
                        args.push(v);
                    }
                }
            }
        }
        let name_lit = self
            .statics
            .cstr(crate::names::display_name(&f.name).as_bytes());
        let name_p = Value::Local(fb.data(name_lit));
        if f.suspends {
            let kind = fb.i32(ret_ty.task_kind);
            let task = self.ext_word_fb(&mut fb, Rt::TaskNew, vec![Value::Local(kind), name_p]);
            let keep: Vec<_> = host_params
                .iter()
                .enumerate()
                .filter(|(_, (_, t))| matches!(t.bits, Bits::String | Bits::Bytes))
                .map(|(i, _)| fb.param(i))
                .collect();
            for p in keep {
                self.ext_void_fb(
                    &mut fb,
                    Rt::TaskKeep,
                    vec![Value::Local(task), Value::Local(p)],
                );
            }
            args.push(Value::Local(task));
            fb.call(Vec::new(), Callee::Direct(he), host_sig, args);
            let w = self.ext_word_fb(&mut fb, Rt::TaskEnd, vec![Value::Local(task)]);
            self.ret_word(&mut fb, ret, Value::Local(w));
            if let Some(eb) = err_b {
                fb.at(eb);
                self.ret_dummy(&mut fb, ret);
            }
            fb.finish();
            return;
        }
        let d = super::ret_locals(&mut fb, host_sig.ret);
        fb.call(d.clone(), Callee::Direct(he), host_sig, args);
        match ret_ty.bits {
            Bits::String => {
                let r = self.ext_word_fb(
                    &mut fb,
                    Rt::FromHostString,
                    vec![Value::Local(d[0]), name_p],
                );
                self.ret_word(&mut fb, ret, Value::Local(r));
            }
            Bits::Bytes => {
                let r = self.ext_word_fb(
                    &mut fb,
                    Rt::FromHostBytes,
                    vec![Value::Local(d[0]), Value::Local(d[1]), name_p],
                );
                self.ret_word(&mut fb, ret, Value::Local(r));
            }
            Bits::Bool => {
                let zero = fb.i32(0);
                let b = fb.cmp(
                    crate::types::CmpOp::Ne,
                    Scalar::I32,
                    Value::Local(d[0]),
                    Value::Local(zero),
                );
                fb.ret(vec![Value::Local(b)]);
            }
            Bits::Handle => {
                let r = self.ext_word_fb(&mut fb, Rt::HostBox, vec![Value::Local(d[0])]);
                self.ret_word(&mut fb, ret, Value::Local(r));
            }
            _ => match ret {
                Repr::Void => fb.ret(Vec::new()),
                _ => fb.ret(d.into_iter().map(Value::Local).collect()),
            },
        }
        if let Some(eb) = err_b {
            fb.at(eb);
            self.ret_dummy(&mut fb, ret);
        }
        fb.finish();
    }

    fn ret_dummy(&mut self, fb: &mut FnBuilder<'ctx, 'v, 'm>, repr: Repr) {
        match repr {
            Repr::Void => fb.ret(Vec::new()),
            Repr::I32 => {
                let z = fb.i32(0);
                fb.ret(vec![Value::Local(z)]);
            }
            Repr::I64 => {
                let z = fb.i64(0);
                fb.ret(vec![Value::Local(z)]);
            }
            Repr::F64 => {
                let z = fb.f64(0);
                fb.ret(vec![Value::Local(z)]);
            }
            Repr::Ref => {
                let z = fb.null();
                fb.ret(vec![Value::Local(z)]);
            }
        }
    }

    fn ret_word(&mut self, fb: &mut FnBuilder<'ctx, 'v, 'm>, repr: Repr, w: Value<'ctx>) {
        if repr == Repr::Void {
            fb.ret(Vec::new());
            return;
        }
        let v = word_to_repr(fb, repr, w);
        fb.ret(vec![Value::Local(v)]);
    }

    fn host_type_error(&mut self, f: &LirFunction, ty: TypeId, verb: &str) {
        let name = emela_lir::core_ty(self.core(), ty);
        let (kind, what) = if matches!(self.core().ty(ty), Type::Fn(_)) {
            (
                LowerErrorKind::Callback,
                format!(
                    "external function `{}` {verb} a callback, which target `native` does not support yet",
                    f.name
                ),
            )
        } else {
            (
                LowerErrorKind::Unsupported,
                format!(
                    "external function `{}` {verb} the type {name}, which cannot cross to C",
                    f.name
                ),
            )
        };
        self.errors.push(LowerError::new(kind, what));
    }

    /// The `em_sched` pointer and its 10 adapter functions.
    pub(super) fn scheduler(&mut self) {
        let functions = self.scheduler;
        if functions.is_empty() {
            let d = self.statics.global_word("em_sched", None);
            d.set_linkage(LlvmLinkage::External);
            return;
        }
        let mut adapters = Vec::new();
        for (name, &lid) in Scheduler::NAMES.iter().zip(functions) {
            let f = &self.lir().functions[lid];
            let fid = self.funcs[ix(lid)];
            let core = self.core();
            let mut params = Vec::new();
            let mut kinds = Vec::new();
            for &p in &f.params {
                if matches!(core.ty(f.vars[p].ty), Type::Evidence) {
                    kinds.push(None);
                } else {
                    params.push(self.nir_ty(f.vars[p].ty));
                    kinds.push(Some(self.nir_ty(f.vars[p].ty)));
                }
            }
            let ret = self.nir_ty(f.ret);
            let ad_sig = Sig::new(params, ret);
            let adapter = self.declare(&format!("em_sched_{name}"), Linkage::Internal, &ad_sig);
            let mut fb = FnBuilder::new(self.context, self.values, adapter, ad_sig, self.metadata);
            let mut call_args = Vec::new();
            let mut pi = 0;
            for k in kinds {
                match k {
                    None => {
                        let n = fb.i64(0);
                        let ev = self.ext_word_fb(
                            &mut fb,
                            Rt::EvNew,
                            vec![Value::Null, Value::Local(n)],
                        );
                        call_args.push(Value::Local(ev));
                    }
                    Some(_) => {
                        call_args.push(Value::Local(fb.param(pi)));
                        pi += 1;
                    }
                }
            }
            let sig = self.lir_sig(f);
            let rets = sig.ret_count();
            let d: Vec<_> = (0..rets).map(|_| fb.local(sig.ret)).collect();
            fb.call(d.clone(), Callee::Direct(fid), sig, call_args);
            fb.ret(d.into_iter().map(Value::Local).collect());
            fb.finish();
            adapters.push(adapter);
        }
        let table_d = self.statics.function_table("em_sched_functions", &adapters);
        let d = self.statics.global_word("em_sched", Some(table_d));
        d.set_linkage(LlvmLinkage::External);
    }

    /// `em_cleanup`: releases every constant cell.
    pub(super) fn cleanup(&mut self) {
        let cells: Vec<GlobalValue<'ctx>> = self.const_cells.values().copied().collect();
        let func = self.declare("em_cleanup", Linkage::Internal, &Sig::new([], Ty::Void));
        let mut fb = FnBuilder::new(
            self.context,
            self.values,
            func,
            Sig::new([], Ty::Void),
            self.metadata,
        );
        let e = self.runtime_fn(Rt::ConstRelease);
        let sig = Rt::ConstRelease.sig();
        for cell in cells {
            let p = fb.data(cell);
            fb.call(
                Vec::new(),
                Callee::Direct(e),
                sig.clone(),
                vec![Value::Local(p)],
            );
        }
        fb.ret(Vec::new());
        fb.finish();
        self.cleanup = Some(func);
    }

    /// The function that returns an entry's result as an `em_word` (`i64` bits).
    pub(super) fn entry_thunk(&mut self, lid: LirFnId) -> FunctionValue<'ctx> {
        if let Some(&id) = self.thunks.get(&lid) {
            return id;
        }
        let f = &self.lir().functions[lid];
        if !f.params.is_empty() {
            self.internal(format!("the entry `{}` takes parameters", f.name));
        }
        let fid = self.funcs[ix(lid)];
        let sig = self.lir_sig(f);
        let ret = emela_lir::repr_of(self.core(), f.ret);
        let fname = self.fn_names[ix(lid)].clone();
        let c_name = format!("{fname}_entry");
        let name = self.label(lid, &c_name, "entry", true);
        let thunk_sig = Sig::new([], Ty::I64);
        let thunk = self.declare(&name, Linkage::Internal, &thunk_sig);
        self.keep_symbol(f, thunk);
        let mut fb = FnBuilder::new(self.context, self.values, thunk, thunk_sig, self.metadata);
        let rets = sig.ret_count();
        let d: Vec<_> = (0..rets).map(|_| fb.local(sig.ret)).collect();
        fb.call(d.clone(), Callee::Direct(fid), sig, Vec::new());
        let w = word_from_ret(&mut fb, ret, &d);
        fb.ret(vec![Value::Local(w)]);
        fb.finish();
        self.thunks.insert(lid, thunk);
        thunk
    }

    /// `[target.native.export]` functions with external linkage.
    pub(super) fn exports(&mut self, exports: &[(LirFnId, Vec<String>)]) {
        let core = self.core();
        for &(lid, ref names) in exports {
            let f = &self.lir().functions[lid];
            let fid = self.funcs[ix(lid)];
            let fname = self.fn_names[ix(lid)].clone();
            let shown = crate::names::display_name(&f.name).to_owned();
            let mut params = Vec::new();
            let mut ok = true;
            for &p in &f.params {
                match abi::c_ty(core, f.vars[p].ty) {
                    Some(t) => params.push((p, t)),
                    None => {
                        self.export_type_error(&shown, f.vars[p].ty, "takes");
                        ok = false;
                        break;
                    }
                }
            }
            let ret_ty = if f.ret == TypeId::UNIT || f.ret == TypeId::NEVER {
                Some(CHostTy {
                    params: &[],
                    ret: Ty::Void,
                    bits: Bits::Direct,
                    task_kind: EM_HOST_UNIT,
                })
            } else {
                match abi::c_ty(core, f.ret) {
                    Some(t) => Some(t),
                    None => {
                        self.export_type_error(&shown, f.ret, "returns");
                        ok = false;
                        None
                    }
                }
            };
            let Some(ret_ty) = ret_ty.filter(|_| ok) else {
                continue;
            };
            let mut arg_slots: Vec<Vec<GlobalValue<'ctx>>> = Vec::new();
            for (i, &(_, t)) in params.iter().enumerate() {
                let suffixes: &[&str] = if t.bits == Bits::Bytes {
                    &["_data", "_len"]
                } else {
                    &[""]
                };
                let slots: Vec<_> = t
                    .params
                    .iter()
                    .zip(suffixes)
                    .map(|(_, suf)| {
                        self.statics
                            .global_word(format!("{fname}_xa{i}{suf}"), None)
                    })
                    .collect();
                arg_slots.push(slots);
            }
            let result_slots: Vec<GlobalValue<'ctx>> = if ret_ty.ret == Ty::Pair {
                vec![
                    self.statics.global_word(format!("{fname}_xr0"), None),
                    self.statics.global_word(format!("{fname}_xr1"), None),
                ]
            } else if ret_ty.ret != Ty::Void {
                vec![self.statics.global_word(format!("{fname}_xr"), None)]
            } else {
                Vec::new()
            };
            let name_lit = self.statics.cstr(shown.as_bytes());
            let thunk_c_name = format!("{fname}_xthunk");
            let thunk_name = self.label(lid, &thunk_c_name, "xthunk", true);
            let thunk_sig = Sig::new([], Ty::I64);
            let thunk = self.declare(&thunk_name, Linkage::Internal, &thunk_sig);
            self.keep_symbol(f, thunk);
            let mut tb = FnBuilder::new(self.context, self.values, thunk, thunk_sig, self.metadata);
            let mut call_args = Vec::new();
            let mut owned_args: Vec<LocalId> = Vec::new();
            let done_b = tb.block();
            for (i, (_, t)) in params.iter().enumerate() {
                let name_val = Value::Local(tb.data(name_lit));
                match t.bits {
                    Bits::String | Bits::Bytes => {
                        let is_string = t.bits == Bits::String;
                        let mut a = Vec::new();
                        let data_slot = Value::Local(tb.data(arg_slots[i][0]));
                        let data = tb.load_with(
                            Scalar::Ptr,
                            data_slot,
                            0,
                            LoadMeta::tagged(TbaaTag::MutableGlobal),
                        );
                        a.push(Value::Local(data));
                        if !is_string {
                            let len_slot = Value::Local(tb.data(arg_slots[i][1]));
                            let len = tb.load_with(
                                Scalar::I64,
                                len_slot,
                                0,
                                LoadMeta::tagged(TbaaTag::MutableGlobal),
                            );
                            a.push(Value::Local(len));
                        }
                        a.push(name_val);
                        let f = if is_string {
                            Rt::FromExportString
                        } else {
                            Rt::FromExportBytes
                        };
                        let s = self.ext_word_fb(&mut tb, f, a);
                        let null = tb.null();
                        let is_null = tb.cmp(
                            crate::types::CmpOp::Eq,
                            Scalar::Ptr,
                            Value::Local(s),
                            Value::Local(null),
                        );
                        let fail_b = tb.block();
                        let cont = tb.block();
                        tb.br_if_weighted(Value::Local(is_null), fail_b, cont, COLD_THEN);
                        // On failure, release the arguments converted so far (Strings, Bytes
                        // and Handle host boxes) and leave the thunk without calling the Emela
                        // function.
                        tb.at(fail_b);
                        for &earlier in &owned_args {
                            self.ext_void_fb(&mut tb, Rt::Drop, vec![Value::Local(earlier)]);
                        }
                        tb.br(done_b);
                        tb.at(cont);
                        owned_args.push(s);
                        call_args.push(Value::Local(s));
                    }
                    Bits::Bool => {
                        let zero = tb.i32(0);
                        let slot = Value::Local(tb.data(arg_slots[i][0]));
                        let raw = tb.load_with(
                            Scalar::I32,
                            slot,
                            0,
                            LoadMeta::tagged(TbaaTag::MutableGlobal),
                        );
                        let b = tb.cmp(
                            crate::types::CmpOp::Ne,
                            Scalar::I32,
                            Value::Local(raw),
                            Value::Local(zero),
                        );
                        call_args.push(Value::Local(b));
                    }
                    Bits::Handle => {
                        let slot = Value::Local(tb.data(arg_slots[i][0]));
                        let raw = tb.load_with(
                            Scalar::Ptr,
                            slot,
                            0,
                            LoadMeta::tagged(TbaaTag::MutableGlobal),
                        );
                        let h = self.ext_word_fb(&mut tb, Rt::HostBox, vec![Value::Local(raw)]);
                        owned_args.push(h);
                        call_args.push(Value::Local(h));
                    }
                    Bits::Direct => {
                        let Some(&pty) = t.params.first() else {
                            continue;
                        };
                        let Some(&slot) = arg_slots[i].first() else {
                            continue;
                        };
                        let slot_p = Value::Local(tb.data(slot));
                        let v = tb.load_with(
                            ty_scalar(pty),
                            slot_p,
                            0,
                            LoadMeta::tagged(TbaaTag::MutableGlobal),
                        );
                        call_args.push(Value::Local(v));
                    }
                }
            }
            let sig = self.lir_sig(f);
            let rets = sig.ret_count();
            let r: Vec<_> = (0..rets).map(|_| tb.local(sig.ret)).collect();
            tb.call(r.clone(), Callee::Direct(fid), sig, call_args);
            let after_b = tb.block();
            let g = self.global_fb(&mut tb, Rg::Defect);
            let d = tb.load_with(
                Scalar::Ptr,
                Value::Local(g),
                0,
                LoadMeta::tagged(TbaaTag::MutableGlobal),
            );
            let null = tb.null();
            let has_defect = tb.cmp(
                crate::types::CmpOp::Ne,
                Scalar::Ptr,
                Value::Local(d),
                Value::Local(null),
            );
            tb.br_if_weighted(Value::Local(has_defect), done_b, after_b, COLD_THEN);
            tb.at(after_b);
            if !result_slots.is_empty() {
                let result = Value::Local(r[0]);
                let rs0 = Value::Local(tb.data(result_slots[0]));
                let rs1 = result_slots.get(1).map(|&d| Value::Local(tb.data(d)));
                match ret_ty.bits {
                    Bits::String => {
                        let s = self.ext_word_fb(&mut tb, Rt::ToExportString, vec![result]);
                        tb.store_with(
                            Scalar::Ptr,
                            rs0,
                            0,
                            Value::Local(s),
                            StoreMeta::tagged(TbaaTag::MutableGlobal),
                        );
                    }
                    Bits::Bytes => {
                        let pair = self.ext_call_fb(&mut tb, Rt::ToExportBytes, vec![result]);
                        tb.store_with(
                            Scalar::I64,
                            rs0,
                            0,
                            Value::Local(pair[0]),
                            StoreMeta::tagged(TbaaTag::MutableGlobal),
                        );
                        tb.store_with(
                            Scalar::I64,
                            rs1.unwrap(),
                            0,
                            Value::Local(pair[1]),
                            StoreMeta::tagged(TbaaTag::MutableGlobal),
                        );
                    }
                    Bits::Bool => {
                        let zero = tb.i32(0);
                        let b = tb.cmp(
                            crate::types::CmpOp::Ne,
                            Scalar::I32,
                            result,
                            Value::Local(zero),
                        );
                        tb.store_with(
                            Scalar::I32,
                            rs0,
                            0,
                            Value::Local(b),
                            StoreMeta::tagged(TbaaTag::MutableGlobal),
                        );
                    }
                    Bits::Handle => {
                        let h = self.ext_word_fb(&mut tb, Rt::HostGet, vec![result]);
                        tb.store_with(
                            Scalar::Ptr,
                            rs0,
                            0,
                            Value::Local(h),
                            StoreMeta::tagged(TbaaTag::MutableGlobal),
                        );
                        self.ext_void_fb(&mut tb, Rt::Drop, vec![result]);
                    }
                    _ => {
                        let scalar = match self.nir_ty(f.ret) {
                            Ty::I32 => Scalar::I32,
                            Ty::I64 => Scalar::I64,
                            Ty::F64 => Scalar::F64,
                            Ty::Ptr => Scalar::Ptr,
                            _ => Scalar::I64,
                        };
                        tb.store_with(
                            scalar,
                            rs0,
                            0,
                            result,
                            StoreMeta::tagged(TbaaTag::MutableGlobal),
                        );
                    }
                }
            }
            tb.br(done_b);
            tb.at(done_b);
            let z = tb.i64(0);
            tb.ret(vec![Value::Local(z)]);
            tb.finish();

            for host_name in names {
                if !crate::names::is_c_identifier(host_name) {
                    self.errors.push(LowerError::new(
                        LowerErrorKind::Unsupported,
                        format!("`{host_name}` in `@export(c, ...)` of `{shown}` is not a C function name"),
                    ));
                    continue;
                }
                let mut c_params = Vec::new();
                for (i, (_, t)) in params.iter().enumerate() {
                    for (j, &ty) in t.params.iter().enumerate() {
                        c_params.push((ty, format!("a{i}_{j}")));
                    }
                }
                let eb_sig = Sig::new(
                    c_params.iter().map(|(t, _)| *t).collect::<Vec<_>>(),
                    ret_ty.ret,
                );
                let export_func = self.declare(host_name, Linkage::External, &eb_sig);
                let mut eb = FnBuilder::new(
                    self.context,
                    self.values,
                    export_func,
                    eb_sig,
                    self.metadata,
                );
                let name_p = Value::Local(eb.data(name_lit));
                self.ext_void_fb(&mut eb, Rt::ExportEnter, vec![name_p]);
                for (i, slot_group) in arg_slots.iter().enumerate() {
                    for (j, &slot) in slot_group.iter().enumerate() {
                        let idx: usize = params
                            .iter()
                            .take(i)
                            .map(|(_, tt)| tt.params.len())
                            .sum::<usize>()
                            + j;
                        let val = Value::Local(eb.param(idx));
                        let dst = Value::Local(eb.data(slot));
                        eb.store_with(
                            ty_scalar(c_params[idx].0),
                            dst,
                            0,
                            val,
                            StoreMeta::tagged(TbaaTag::MutableGlobal),
                        );
                    }
                }
                let e = self.runtime_fn(Rt::Run);
                // The thunk converts and stores the real result and always returns 0, so it has
                // no representation (`EM_REPR_VOID`) and never suspends.
                let repr = eb.i32(repr_code(Repr::Void));
                let suspends = eb.i32(0);
                let thunk_p = eb.func(thunk);
                eb.call(
                    Vec::new(),
                    Callee::Direct(e),
                    Sig::new([Ty::Ptr, Ty::I32, Ty::I32], Ty::Void),
                    vec![
                        Value::Local(thunk_p),
                        Value::Local(repr),
                        Value::Local(suspends),
                    ],
                );
                self.ext_void_fb(&mut eb, Rt::ExportLeave, vec![]);
                if ret_ty.ret == Ty::Pair {
                    let p0 = Value::Local(eb.data(result_slots[0]));
                    let p1 = Value::Local(eb.data(result_slots[1]));
                    let a =
                        eb.load_with(Scalar::I64, p0, 0, LoadMeta::tagged(TbaaTag::MutableGlobal));
                    let b =
                        eb.load_with(Scalar::I64, p1, 0, LoadMeta::tagged(TbaaTag::MutableGlobal));
                    eb.ret(vec![Value::Local(a), Value::Local(b)]);
                } else if !result_slots.is_empty() {
                    let p0 = Value::Local(eb.data(result_slots[0]));
                    let v = eb.load_with(
                        ty_scalar(ret_ty.ret),
                        p0,
                        0,
                        LoadMeta::tagged(TbaaTag::MutableGlobal),
                    );
                    eb.ret(vec![Value::Local(v)]);
                } else {
                    eb.ret(Vec::new());
                }
                eb.finish();
            }
        }
    }

    fn export_type_error(&mut self, function: &str, ty: TypeId, verb: &str) {
        if matches!(self.core().ty(ty), Type::Array(_)) {
            self.errors.push(LowerError::new(
                LowerErrorKind::BoundaryType,
                format!("exported function `{function}` {verb} `{}`, which target `native` does not support yet", emela_lir::core_ty(self.core(), ty)),
            ));
        } else {
            self.errors.push(LowerError::new(
                LowerErrorKind::Unsupported,
                format!(
                    "exported function `{function}` uses `{}`, which cannot cross to C",
                    emela_lir::core_ty(self.core(), ty)
                ),
            ));
        }
    }

    /// The generated `main` function.
    pub(super) fn main_func(&mut self, main: Option<LirFnId>) {
        let main_sig = Sig::new([Ty::I32, Ty::Ptr], Ty::I32);
        let func = self.declare("main", Linkage::External, &main_sig);
        let mut fb = FnBuilder::new(self.context, self.values, func, main_sig, self.metadata);
        let start = self.runtime_fn(Rt::Start);
        if main.is_some() {
            fb.call(
                Vec::new(),
                Callee::Direct(start),
                Sig::new([Ty::I32, Ty::Ptr], Ty::Void),
                vec![Value::Local(fb.param(0)), Value::Local(fb.param(1))],
            );
        } else {
            let z = fb.i32(0);
            let null = fb.null();
            fb.call(
                Vec::new(),
                Callee::Direct(start),
                Sig::new([Ty::I32, Ty::Ptr], Ty::Void),
                vec![Value::Local(z), Value::Local(null)],
            );
        }
        if let Some(lid) = main {
            self.run_call(&mut fb, lid);
        }
        let cleanup = self.cleanup.unwrap();
        let cp = fb.func(cleanup);
        let r = self.ext_word_fb(&mut fb, Rt::Exit, vec![Value::Local(cp)]);
        fb.ret(vec![Value::Local(r)]);
        fb.finish();
    }

    /// Test functions, run one by one with the JS test runner's protocol.
    pub(super) fn test_main(&mut self, tests: &[(String, LirFnId)]) {
        let main_sig = Sig::new([Ty::I32, Ty::Ptr], Ty::I32);
        let func = self.declare("main", Linkage::External, &main_sig);
        let mut fb = FnBuilder::new(self.context, self.values, func, main_sig, self.metadata);
        let start = self.runtime_fn(Rt::Start);
        let z = fb.i32(0);
        let null = fb.null();
        fb.call(
            Vec::new(),
            Callee::Direct(start),
            Sig::new([Ty::I32, Ty::Ptr], Ty::Void),
            vec![Value::Local(z), Value::Local(null)],
        );
        if self.symbols.is_some() {
            self.ext_void_fb(&mut fb, Rt::TestStart, vec![]);
        }
        for (name, lid) in tests {
            self.run_call(&mut fb, *lid);
            let s = self.statics.cstr(name.as_bytes());
            let p = fb.data(s);
            self.ext_void_fb(&mut fb, Rt::TestResult, vec![Value::Local(p)]);
        }
        self.ext_void_fb(&mut fb, Rt::TestDone, vec![]);
        let cleanup = self.cleanup.unwrap();
        let cp = fb.func(cleanup);
        let r = self.ext_word_fb(&mut fb, Rt::Exit, vec![Value::Local(cp)]);
        fb.ret(vec![Value::Local(r)]);
        fb.finish();
    }

    fn run_call(&mut self, fb: &mut FnBuilder<'ctx, 'v, 'm>, lid: LirFnId) {
        let thunk = self.entry_thunk(lid);
        let e = self.runtime_fn(Rt::Run);
        let repr = fb.i32(repr_code(emela_lir::repr_of(
            self.core(),
            self.lir().functions[lid].ret,
        )));
        let suspends = fb.i32(i32::from(self.lir().functions[lid].suspends));
        let p = fb.func(thunk);
        fb.call(
            Vec::new(),
            Callee::Direct(e),
            Sig::new([Ty::Ptr, Ty::I32, Ty::I32], Ty::Void),
            vec![Value::Local(p), Value::Local(repr), Value::Local(suspends)],
        );
    }
}

/// Converts an `em_word` bit pattern into the representation of a LIR value.
/// If `w` is already a local of the target representation, it is used as is.
pub(super) fn word_to_repr<'ctx, 'v, 'm>(
    fb: &mut FnBuilder<'ctx, 'v, 'm>,
    repr: Repr,
    w: Value<'ctx>,
) -> LocalId {
    let current = match w {
        Value::Local(l) => fb.local_ty(l),
        _ => None,
    };
    let want = match repr {
        Repr::I32 => Ty::I32,
        Repr::I64 => Ty::I64,
        Repr::F64 => Ty::F64,
        Repr::Ref => Ty::Ptr,
        Repr::Void => Ty::Void,
    };
    if current == Some(want) {
        return match w {
            Value::Local(l) => l,
            _ => fb.copy(want, w),
        };
    }
    match repr {
        Repr::Void => fb.i64(0),
        Repr::I64 => fb.bitcast(Scalar::I64, w),
        Repr::Ref => fb.bitcast(Scalar::Ptr, w),
        Repr::F64 => fb.bitcast(Scalar::F64, w),
        Repr::I32 => fb.convert(Scalar::I32, w),
    }
}

fn ty_scalar(t: Ty) -> Scalar {
    match t {
        Ty::I32 => Scalar::I32,
        Ty::I64 => Scalar::I64,
        Ty::F64 => Scalar::F64,
        _ => Scalar::Ptr,
    }
}

fn word_from_ret<'ctx, 'v, 'm>(
    fb: &mut FnBuilder<'ctx, 'v, 'm>,
    repr: Repr,
    d: &[LocalId],
) -> LocalId {
    match repr {
        Repr::Void => fb.i64(0),
        Repr::F64 => fb.bitcast(Scalar::I64, Value::Local(d[0])),
        Repr::I32 => fb.convert(Scalar::I64, Value::Local(d[0])),
        Repr::I64 => fb.copy(Ty::I64, Value::Local(d[0])),
        Repr::Ref => fb.bitcast(Scalar::I64, Value::Local(d[0])),
    }
}
