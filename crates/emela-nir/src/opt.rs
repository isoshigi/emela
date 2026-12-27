//! Shared NIR optimisations applied after SSA construction and before either backend emits code.
//!
//! Both native backends consume this module, so the fast paths of the fixed runtime (the `static
//! inline` `em_dup`, `em_drop`, `em_alloc`, `em_cell_free` and signed division helpers of
//! `emela_runtime.h`) are expanded once here into ordinary NIR instructions, branches and
//! slow-path calls. The C backend's gcc applies those inline definitions directly; NIR's backends
//! see the same fast paths without duplicating layout knowledge.
//!
//! Decisions made here (all observable behavior belongs in `spec/`):
//!
//! - Header layout follows `emela_runtime.h`: `em_hdr.u.h.rc` (i32 at +0), `aux` (i32 at +4),
//!   `u.next` (ptr at +0), `desc` (ptr at +8), slots from +16; `em_desc.kind` (i32 at +0) and
//!   `nfields` (u32 at +4); `EM_KIND_FIELDS = 0`, `EM_BIN_MAX = 30`; `em_bins[31]` and `em_live`
//!   are C globals. Taking a block from a bin increments `em_live`; returning it decrements it.
//! - `Op::Select` guards reads and writes of the header through a private 16-byte dummy object,
//!   so `em_dup`, `em_drop_shared` and signed division need no extra basic blocks: on a NULL or
//!   static operand the helper reads and writes (zero) harmlessly in the dummy instead.
//! - `em_alloc_slow`, `em_free`, `em_free_block` and `em_cell_free`'s non-binned path are kept as
//!   out-of-line calls, matching the runtime header's slow paths.
//! - Balanced `dup`/`drop` pairs on the same SSA value are cancelled only when no store or call
//!   can observe or change that object's reference count between them.

use crate::{abi, *};

/// The largest slot count with a bin in `em_bins` (`EM_BIN_MAX` in `emela_runtime.h`).
const BIN_MAX: i64 = 30;

pub fn optimize(m: &mut Module) {
    eliminate_balanced_rc(m);
    inline_fast_paths(m);
}

/// Cancels `em_nrt_dup(v)` followed by `em_nrt_drop(v)` (or `em_nrt_drop_block(v)`) when nothing
/// between them can store to memory or call a function. With `rc0` the count at the `dup`, the
/// pair takes `rc0 -> rc0 + 1 -> rc0`; removing it leaves `rc0` throughout, so no release that
/// could reach zero is moved and the count at the end of the region is unchanged. Loads and pure
/// arithmetic in between cannot observe the reference count (NIR's `em_nrt_unique` is a call).
fn eliminate_balanced_rc(m: &mut Module) {
    for f in &mut m.functions {
        loop {
            let mut changed = false;
            for b in &mut f.blocks {
                let mut kept: Vec<Inst> = Vec::with_capacity(b.insts.len());
                // Position in `kept` and operand of the most recent `dup` not yet matched.
                let mut pending: Option<(usize, Value)> = None;
                for inst in std::mem::take(&mut b.insts) {
                    enum Action {
                        Keep,
                        Dup,
                        Cancel,
                        Barrier,
                    }
                    let action = match &inst {
                        Inst::Assign {
                            dst,
                            op:
                                Op::Call {
                                    callee: Callee::Extern(e),
                                    args,
                                    ..
                                },
                        } if dst.is_empty() && args.len() == 1 => {
                            let name = m.externs[*e as usize].name.as_str();
                            if name == "em_nrt_dup" {
                                pending = Some((kept.len(), args[0]));
                                Action::Dup
                            } else if (name == "em_nrt_drop" || name == "em_nrt_drop_block")
                                && pending.is_some_and(|(_, v)| v == args[0])
                            {
                                Action::Cancel
                            } else {
                                Action::Barrier
                            }
                        }
                        Inst::Assign {
                            op: Op::Call { .. } | Op::Store { .. },
                            ..
                        } => Action::Barrier,
                        _ => Action::Keep,
                    };
                    match action {
                        Action::Dup => {}
                        Action::Cancel => {
                            let (pos, _) = pending.take().unwrap();
                            kept.remove(pos);
                            changed = true;
                            continue;
                        }
                        Action::Barrier => pending = None,
                        Action::Keep => {}
                    }
                    kept.push(inst);
                }
                b.insts = kept;
            }
            if !changed {
                break;
            }
        }
    }
}

struct Rt {
    bins: ExternId,
    live: ExternId,
    alloc_slow: ExternId,
    free: ExternId,
    free_block: ExternId,
}

impl Rt {
    fn declare(m: &mut Module) -> Self {
        Rt {
            bins: abi::ext(m, "em_bins"),
            live: abi::ext(m, "em_live"),
            alloc_slow: abi::ext(m, "em_alloc_slow"),
            free: abi::ext(m, "em_free"),
            free_block: abi::ext(m, "em_free_block"),
        }
    }
}

fn term_succs(term: &Term) -> Vec<BlockId> {
    match term {
        Term::Br(t) => vec![*t],
        Term::BrIf { then_, else_, .. } => vec![*then_, *else_],
        Term::Switch { cases, default, .. } => {
            cases.iter().map(|&(_, b)| b).chain([*default]).collect()
        }
        Term::Return(_) | Term::Unreachable => Vec::new(),
    }
}

/// Moves `f.blocks[b].insts[idx..]` and its terminator into a new tail block, leaving `b` with
/// `term = Br(tail)`. Phi incoming values in the old terminator's successors that came from `b`
/// now come from `tail`, which dominates them in the same way `b` did.
fn split_block(f: &mut Function, b: BlockId, idx: usize, succs: &[BlockId]) -> BlockId {
    let tail = f.blocks.len() as BlockId;
    let suffix = f.blocks[b as usize].insts.split_off(idx);
    let term = std::mem::replace(&mut f.blocks[b as usize].term, Term::Br(tail));
    f.blocks.push(Block {
        insts: suffix,
        term,
    });
    for &s in succs {
        for inst in &mut f.blocks[s as usize].insts {
            let Inst::Assign {
                op: Op::Phi(incoming),
                ..
            } = inst
            else {
                break;
            };
            for (pred, _) in incoming {
                if *pred == b {
                    *pred = tail;
                }
            }
        }
    }
    tail
}

/// Builds instructions for a CFG fragment or an in-place replacement, buffering them until a
/// block boundary (or `finish`) so the whole fragment is emitted in order.
struct Region<'a> {
    f: &'a mut Function,
    cur: BlockId,
    insert_at: Option<usize>,
    insts: Vec<Inst>,
}

impl<'a> Region<'a> {
    fn new(f: &'a mut Function, cur: BlockId, insert_at: Option<usize>) -> Self {
        Region {
            f,
            cur,
            insert_at,
            insts: Vec::new(),
        }
    }

    fn flush(&mut self) {
        let insts = std::mem::take(&mut self.insts);
        if insts.is_empty() {
            return;
        }
        let block = &mut self.f.blocks[self.cur as usize];
        match self.insert_at.take() {
            Some(at) => {
                block.insts.splice(at..at, insts);
            }
            None => block.insts.extend(insts),
        }
    }

    fn finish(mut self) {
        self.flush();
    }

    fn block(&mut self) -> BlockId {
        let b = self.f.blocks.len() as BlockId;
        self.f.blocks.push(Block {
            insts: Vec::new(),
            term: Term::Unreachable,
        });
        b
    }

    fn at(&mut self, b: BlockId) {
        self.flush();
        self.cur = b;
    }

    fn op(&mut self, dst: Vec<LocalId>, op: Op) {
        self.insts.push(Inst::Assign { dst, op });
    }

    fn ins(&mut self, ty: Ty, op: Op) -> Value {
        let l = self.f.add_local(ty);
        self.op(vec![l], op);
        Value::Local(l)
    }

    fn local(&mut self, ty: Ty) -> LocalId {
        self.f.add_local(ty)
    }

    fn i32(&mut self, n: i32) -> Value {
        self.ins(Ty::I32, Op::Const(Const::I32(n)))
    }

    fn i64(&mut self, n: i64) -> Value {
        self.ins(Ty::I64, Op::Const(Const::I64(n)))
    }

    fn null(&mut self) -> Value {
        self.ins(Ty::Ptr, Op::Null)
    }

    fn extern_addr(&mut self, e: ExternId) -> Value {
        self.ins(Ty::Ptr, Op::AddrOfExtern(e))
    }

    fn cmp(&mut self, op: CmpOp, ty: Scalar, a: Value, b: Value) -> Value {
        self.ins(Ty::I32, Op::Cmp { op, ty, a, b })
    }

    fn select(&mut self, cond: Value, then_: Value, else_: Value) -> Value {
        let ty = match then_ {
            Value::Local(l) => self.f.local_ty(l).expect("select arm has a type"),
            Value::Const(c) => c.ty(),
            _ => Ty::Ptr,
        };
        self.ins(ty, Op::Select { cond, then_, else_ })
    }

    fn int_bin(&mut self, op: IntBinOp, ty: Scalar, a: Value, b: Value) -> Value {
        self.ins(ty.ty(), Op::IntBin { op, ty, a, b })
    }

    fn un(&mut self, op: UnOp, ty: Scalar, a: Value) -> Value {
        self.ins(ty.ty(), Op::Un { op, ty, a })
    }

    fn convert(&mut self, to: Scalar, v: Value) -> Value {
        self.ins(to.ty(), Op::Convert { value: v, to })
    }

    fn ptr_add(&mut self, base: Value, offset: Value) -> Value {
        self.ins(Ty::Ptr, Op::PtrAdd { base, offset })
    }

    fn load(&mut self, ty: Scalar, base: Value, offset: i64) -> Value {
        self.ins(ty.ty(), Op::Load { ty, base, offset })
    }

    fn store(&mut self, ty: Scalar, base: Value, offset: i64, value: Value) {
        self.op(
            Vec::new(),
            Op::Store {
                ty,
                base,
                offset,
                value,
            },
        );
    }

    fn call(
        &mut self,
        dst: Vec<LocalId>,
        callee: Callee,
        sig: Sig,
        args: Vec<Value>,
    ) -> Vec<Value> {
        self.op(dst.clone(), Op::Call { callee, sig, args });
        dst.into_iter().map(Value::Local).collect()
    }

    fn br(&mut self, b: BlockId) {
        self.flush();
        self.f.blocks[self.cur as usize].term = Term::Br(b);
    }

    fn br_if(&mut self, cond: Value, then_: BlockId, else_: BlockId) {
        self.flush();
        self.f.blocks[self.cur as usize].term = Term::BrIf { cond, then_, else_ };
    }

    fn phi_into(&mut self, dst: LocalId, incoming: Vec<(BlockId, Value)>) {
        assert!(self.f.blocks[self.cur as usize].insts.is_empty());
        self.f.blocks[self.cur as usize].insts.push(Inst::Assign {
            dst: vec![dst],
            op: Op::Phi(incoming),
        });
    }

    fn call_extern(&mut self, e: ExternId, sig: &Sig, args: Vec<Value>) -> Vec<Value> {
        let dst: Vec<LocalId> = (0..sig.ret_count())
            .map(|_| {
                self.local(match sig.ret {
                    Ty::Pair => Ty::I64,
                    t => t,
                })
            })
            .collect();
        self.call(dst, Callee::Extern(e), sig.clone(), args)
    }
}

/// Constants and addresses shared by every helper in a function, emitted once in its entry block.
struct Consts {
    z32: Value,
    one32: Value,
    m1_32: Value,
    z64: Value,
    one64: Value,
    m1_64: Value,
    eight64: Value,
    bin_max: Value,
    null: Value,
    dummy: Value,
    bins: Value,
    live: Value,
}

impl Consts {
    fn new(f: &mut Function, rt: &Rt, dummy_data: DataId) -> Self {
        let pos = f.blocks[f.entry as usize]
            .insts
            .iter()
            .take_while(|i| matches!(i, Inst::Assign { op: Op::Phi(_), .. }))
            .count();
        let mut r = Region::new(f, f.entry, Some(pos));
        let z32 = r.i32(0);
        let one32 = r.i32(1);
        let m1_32 = r.i32(-1);
        let z64 = r.i64(0);
        let one64 = r.i64(1);
        let m1_64 = r.i64(-1);
        let eight64 = r.i64(8);
        let bin_max = r.i64(BIN_MAX);
        let null = r.null();
        let dummy = r.ins(Ty::Ptr, Op::AddrOfData(dummy_data));
        let bins = r.extern_addr(rt.bins);
        let live = r.extern_addr(rt.live);
        r.finish();
        Consts {
            z32,
            one32,
            m1_32,
            z64,
            one64,
            m1_64,
            eight64,
            bin_max,
            null,
            dummy,
            bins,
            live,
        }
    }
}

/// `em_bins[slots]` address; callers clamp `slots` into `0..=30` before calling this.
fn bin_addr(r: &mut Region<'_>, c: &Consts, slots: Value) -> Value {
    let off = r.int_bin(IntBinOp::Mul, Scalar::I64, slots, c.eight64);
    r.ptr_add(c.bins, off)
}

/// `em_alloc`'s `fast` condition and the clamped bin index to probe (`0..=30`).
fn alloc_condition(r: &mut Region<'_>, c: &Consts, desc: Value, nslots: Value) -> (Value, Value) {
    let le = r.cmp(CmpOp::Ule, Scalar::I64, nslots, c.bin_max);
    let kind = r.load(Scalar::I32, desc, 0);
    let is_fields = r.cmp(CmpOp::Eq, Scalar::I32, kind, c.z32);
    let nfields = r.load(Scalar::I32, desc, 4);
    let nslots32 = r.convert(Scalar::I32, nslots);
    let fits = r.cmp(CmpOp::Eq, Scalar::I32, nfields, nslots32);
    let fields_fit = r.int_bin(IntBinOp::BitAnd, Scalar::I32, is_fields, fits);
    let fast = r.int_bin(IntBinOp::BitAnd, Scalar::I32, le, fields_fit);
    let safe_slots = r.select(fast, nslots, c.z64);
    (fast, safe_slots)
}

/// Emits the bin pop or `em_alloc_slow` call and branches to `done`, recording the incoming
/// `(predecessor, result)` pairs in `incoming`.
fn emit_alloc_body(
    r: &mut Region<'_>,
    c: &Consts,
    rt: &Rt,
    desc: Value,
    nslots: Value,
    fast: Value,
    safe_slots: Value,
    incoming: &mut Vec<(BlockId, Value)>,
    done: BlockId,
) {
    let pop = r.block();
    let slow = r.block();
    let addr = bin_addr(r, c, safe_slots);
    let o = r.load(Scalar::Ptr, addr, 0);
    let o_fast = r.select(fast, o, c.null);
    let empty = r.cmp(CmpOp::Eq, Scalar::Ptr, o_fast, c.null);
    r.br_if(empty, slow, pop);

    r.at(pop);
    let next = r.load(Scalar::Ptr, o_fast, 0);
    r.store(Scalar::Ptr, addr, 0, next);
    r.store(Scalar::I32, o_fast, 0, c.one32);
    r.store(Scalar::I32, o_fast, 4, c.z32);
    r.store(Scalar::Ptr, o_fast, 8, desc);
    let live = r.load(Scalar::I64, c.live, 0);
    let live1 = r.int_bin(IntBinOp::Add, Scalar::I64, live, c.one64);
    r.store(Scalar::I64, c.live, 0, live1);
    incoming.push((r.cur, o_fast));
    r.br(done);

    r.at(slow);
    let slow_ret = r.call_extern(
        rt.alloc_slow,
        &Sig::new([Ty::Ptr, Ty::I64], Ty::Ptr),
        vec![desc, nslots],
    );
    incoming.push((r.cur, slow_ret[0]));
    r.br(done);
}

/// Emits the inline body of `em_cell_free` (including the `em_live` decrement) and branches to
/// `done` from `r.cur`.
fn emit_cell_free_body(
    r: &mut Region<'_>,
    c: &Consts,
    rt: &Rt,
    o: Value,
    nslots: Value,
    done: BlockId,
) {
    let push = r.block();
    let slow = r.block();
    let le = r.cmp(CmpOp::Ule, Scalar::I64, nslots, c.bin_max);
    r.br_if(le, push, slow);

    r.at(push);
    let addr = bin_addr(r, c, nslots);
    let next = r.load(Scalar::Ptr, addr, 0);
    r.store(Scalar::Ptr, o, 0, next);
    r.store(Scalar::Ptr, addr, 0, o);
    let live = r.load(Scalar::I64, c.live, 0);
    let live1 = r.int_bin(IntBinOp::Sub, Scalar::I64, live, c.one64);
    r.store(Scalar::I64, c.live, 0, live1);
    r.br(done);

    r.at(slow);
    r.call_extern(rt.free_block, &Sig::new([Ty::Ptr], Ty::Void), vec![o]);
    r.br(done);
}

/// The inline body of `em_drop` / `em_drop_block`; branches to `done` from `r.cur`.
fn emit_drop_body(
    r: &mut Region<'_>,
    c: &Consts,
    free: ExternId,
    sig: &Sig,
    o: Value,
    done: BlockId,
    check_null: bool,
) {
    let (safe, nn) = if check_null {
        let nn = r.cmp(CmpOp::Ne, Scalar::Ptr, o, c.null);
        (r.select(nn, o, c.dummy), nn)
    } else {
        (o, c.one32)
    };
    let call_free = r.block();
    let rc = r.load(Scalar::I32, safe, 0);
    let is_live = r.cmp(CmpOp::Ne, Scalar::I32, rc, c.z32);
    let active = if check_null {
        r.int_bin(IntBinOp::BitAnd, Scalar::I32, nn, is_live)
    } else {
        is_live
    };
    let delta = r.select(active, c.one32, c.z32);
    let rc1 = r.int_bin(IntBinOp::Sub, Scalar::I32, rc, delta);
    r.store(Scalar::I32, safe, 0, rc1);
    let is_zero = r.cmp(CmpOp::Eq, Scalar::I32, rc1, c.z32);
    let need_free = r.int_bin(IntBinOp::BitAnd, Scalar::I32, active, is_zero);
    r.br_if(need_free, call_free, done);

    r.at(call_free);
    r.call_extern(free, sig, vec![o]);
    r.br(done);
}

fn inlineable_name(ext: &[Extern], e: ExternId) -> Option<&str> {
    let name = ext[e as usize].name.as_str();
    matches!(
        name,
        "em_nrt_dup"
            | "em_nrt_drop"
            | "em_nrt_drop_block"
            | "em_nrt_drop_shared"
            | "em_nrt_alloc"
            | "em_nrt_alloc_in"
            | "em_nrt_cell_free"
            | "em_nrt_cell_drop"
            | "em_nrt_idiv"
            | "em_nrt_irem"
            | "em_nrt_ldiv"
            | "em_nrt_lrem"
    )
    .then_some(name)
}

fn inline_fast_paths(m: &mut Module) {
    let rt = Rt::declare(m);
    let dummy = m.add_data({
        let mut d = DataBuilder::new("em_nrt_sel_dummy", Linkage::Internal, 16);
        d.raw(&[0; 16]);
        d.finish()
    });
    for fi in 0..m.functions.len() {
        let Module {
            externs, functions, ..
        } = m;
        let f = &mut functions[fi];
        let consts = Consts::new(f, &rt, dummy);
        let mut work: std::collections::VecDeque<BlockId> =
            (0..f.blocks.len() as BlockId).collect();
        while let Some(cur) = work.pop_front() {
            loop {
                let idx = f.blocks[cur as usize].insts.iter().position(|inst| {
                    matches!(
                        inst,
                        Inst::Assign {
                            op: Op::Call {
                                callee: Callee::Extern(e),
                                ..
                            },
                            ..
                        } if inlineable_name(externs, *e).is_some()
                    )
                });
                let Some(idx) = idx else { break };
                let Inst::Assign { dst, op } = f.blocks[cur as usize].insts[idx].clone();
                let Op::Call {
                    callee: Callee::Extern(e),
                    sig,
                    args,
                } = op
                else {
                    unreachable!()
                };
                let name = inlineable_name(externs, e).unwrap().to_owned();
                // Remove the call before splitting or re-emitting so `dst` stays single-definition.
                f.blocks[cur as usize].insts.remove(idx);
                let is_in_place = matches!(
                    name.as_str(),
                    "em_nrt_dup"
                        | "em_nrt_drop_shared"
                        | "em_nrt_idiv"
                        | "em_nrt_irem"
                        | "em_nrt_ldiv"
                        | "em_nrt_lrem"
                );
                let tail = if is_in_place {
                    None
                } else {
                    let succs = term_succs(&f.blocks[cur as usize].term);
                    let t = split_block(f, cur, idx, &succs);
                    work.push_back(t);
                    Some(t)
                };
                let mut r = Region::new(f, cur, Some(idx));
                let mut incoming: Vec<(BlockId, Value)> = Vec::new();
                match name.as_str() {
                    "em_nrt_dup" => {
                        let o = args[0];
                        let nn = r.cmp(CmpOp::Ne, Scalar::Ptr, o, consts.null);
                        let safe = r.select(nn, o, consts.dummy);
                        let rc = r.load(Scalar::I32, safe, 0);
                        let is_live = r.cmp(CmpOp::Ne, Scalar::I32, rc, consts.z32);
                        let active = r.int_bin(IntBinOp::BitAnd, Scalar::I32, nn, is_live);
                        let delta = r.select(active, consts.one32, consts.z32);
                        let rc1 = r.int_bin(IntBinOp::Add, Scalar::I32, rc, delta);
                        r.store(Scalar::I32, safe, 0, rc1);
                    }
                    "em_nrt_drop" => {
                        emit_drop_body(&mut r, &consts, rt.free, &sig, args[0], tail.unwrap(), true)
                    }
                    "em_nrt_drop_block" => emit_drop_body(
                        &mut r,
                        &consts,
                        rt.free_block,
                        &sig,
                        args[0],
                        tail.unwrap(),
                        true,
                    ),
                    "em_nrt_drop_shared" => {
                        let o = args[0];
                        let rc = r.load(Scalar::I32, o, 0);
                        let is_live = r.cmp(CmpOp::Ne, Scalar::I32, rc, consts.z32);
                        let delta = r.select(is_live, consts.one32, consts.z32);
                        let rc1 = r.int_bin(IntBinOp::Sub, Scalar::I32, rc, delta);
                        r.store(Scalar::I32, o, 0, rc1);
                    }
                    "em_nrt_alloc" => {
                        let desc = args[0];
                        let nslots = args[1];
                        let (fast, safe_slots) = alloc_condition(&mut r, &consts, desc, nslots);
                        let done = r.block();
                        emit_alloc_body(
                            &mut r,
                            &consts,
                            &rt,
                            desc,
                            nslots,
                            fast,
                            safe_slots,
                            &mut incoming,
                            done,
                        );
                        r.at(done);
                        assert_eq!(dst.len(), 1);
                        r.phi_into(dst[0], incoming);
                        r.br(tail.unwrap());
                    }
                    "em_nrt_alloc_in" => {
                        let cell = args[0];
                        let desc = args[1];
                        let nslots = args[2];
                        let done = r.block();
                        let reuse = r.block();
                        let fresh = r.block();
                        let is_null = r.cmp(CmpOp::Eq, Scalar::Ptr, cell, consts.null);
                        r.br_if(is_null, fresh, reuse);
                        r.at(reuse);
                        r.store(Scalar::I32, cell, 4, consts.z32);
                        r.store(Scalar::Ptr, cell, 8, desc);
                        incoming.push((r.cur, cell));
                        r.br(done);
                        r.at(fresh);
                        let (fast, safe_slots) = alloc_condition(&mut r, &consts, desc, nslots);
                        emit_alloc_body(
                            &mut r,
                            &consts,
                            &rt,
                            desc,
                            nslots,
                            fast,
                            safe_slots,
                            &mut incoming,
                            done,
                        );
                        r.at(done);
                        assert_eq!(dst.len(), 1);
                        r.phi_into(dst[0], incoming);
                        r.br(tail.unwrap());
                    }
                    "em_nrt_cell_free" => {
                        let done = r.block();
                        emit_cell_free_body(&mut r, &consts, &rt, args[0], args[1], done);
                        r.at(done);
                        r.br(tail.unwrap());
                    }
                    "em_nrt_cell_drop" => {
                        let cell = args[0];
                        let done = r.block();
                        let nn = r.cmp(CmpOp::Ne, Scalar::Ptr, cell, consts.null);
                        let free = r.block();
                        r.br_if(nn, free, done);
                        r.at(free);
                        emit_cell_free_body(&mut r, &consts, &rt, cell, args[1], done);
                        r.at(done);
                        r.br(tail.unwrap());
                    }
                    "em_nrt_idiv" | "em_nrt_irem" | "em_nrt_ldiv" | "em_nrt_lrem" => {
                        let (scalar, one, m1, zero) = if name.starts_with("em_nrt_l") {
                            (Scalar::I64, consts.one64, consts.m1_64, consts.z64)
                        } else {
                            (Scalar::I32, consts.one32, consts.m1_32, consts.z32)
                        };
                        let rem = name.ends_with("rem");
                        let (a, b) = (args[0], args[1]);
                        // `b == -1` is special-cased (just as in em_idiv/em_irem), so replacing
                        // the divisor by 1 on that path avoids INT_MIN / -1 overflow. The zero
                        // divisor is tested by the Heap IR before the operation.
                        let is_m1 = r.cmp(CmpOp::Eq, scalar, b, m1);
                        let safe_b = r.select(is_m1, one, b);
                        let normal = r.int_bin(
                            if rem { IntBinOp::SRem } else { IntBinOp::SDiv },
                            scalar,
                            a,
                            safe_b,
                        );
                        let special = if rem {
                            zero
                        } else {
                            r.un(UnOp::Neg, scalar, a)
                        };
                        let result = r.select(is_m1, special, normal);
                        assert_eq!(dst.len(), 1);
                        r.op(vec![dst[0]], Op::Copy(result));
                    }
                    _ => unreachable!(),
                }
                r.finish();
                // In-place expansions replaced the call and left the block terminator alone;
                // CFG expansions already branched to `tail`.
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cancels_balanced_dup_drop_pairs() {
        let mut m = Module::default();
        let dup = m.declare_extern("em_nrt_dup", Sig::new([Ty::Ptr], Ty::Void));
        let drop = m.declare_extern("em_nrt_drop", Sig::new([Ty::Ptr], Ty::Void));
        let mut fb = FunctionBuilder::new("f", Linkage::Internal, Sig::new([Ty::Ptr], Ty::Void));
        let o = Value::Local(fb.param(0));
        fb.call(
            Vec::new(),
            Callee::Extern(dup),
            Sig::new([Ty::Ptr], Ty::Void),
            vec![o],
        );
        let a = fb.i32(1);
        let b = fb.int_bin(IntBinOp::Add, Scalar::I32, Value::Local(a), Value::Local(a));
        let _ = b;
        fb.call(
            Vec::new(),
            Callee::Extern(drop),
            Sig::new([Ty::Ptr], Ty::Void),
            vec![o],
        );
        // A second dup must survive: it has no matching drop.
        fb.call(
            Vec::new(),
            Callee::Extern(dup),
            Sig::new([Ty::Ptr], Ty::Void),
            vec![o],
        );
        fb.ret(Vec::new());
        m.add_function(fb.finish());
        eliminate_balanced_rc(&mut m);
        verify(&m).unwrap();
        let calls: Vec<&str> = m.functions[0]
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .filter_map(|i| match i {
                Inst::Assign {
                    op:
                        Op::Call {
                            callee: Callee::Extern(e),
                            ..
                        },
                    ..
                } => Some(m.externs[*e as usize].name.as_str()),
                _ => None,
            })
            .collect();
        assert_eq!(calls, vec!["em_nrt_dup"]);
    }

    #[test]
    fn inlines_rc_and_alloc_fast_paths() {
        let mut m = Module::default();
        let mut fb = FunctionBuilder::new(
            "f",
            Linkage::Internal,
            Sig::new([Ty::Ptr, Ty::I64], Ty::Ptr),
        );
        let o = Value::Local(fb.param(0));
        let n = Value::Local(fb.param(1));
        let dup = m.declare_extern("em_nrt_dup", Sig::new([Ty::Ptr], Ty::Void));
        let drop = m.declare_extern("em_nrt_drop", Sig::new([Ty::Ptr], Ty::Void));
        let alloc = m.declare_extern("em_nrt_alloc", Sig::new([Ty::Ptr, Ty::I64], Ty::Ptr));
        fb.call(
            Vec::new(),
            Callee::Extern(dup),
            Sig::new([Ty::Ptr], Ty::Void),
            vec![o],
        );
        let p = fb.local(Ty::Ptr);
        fb.call(
            vec![p],
            Callee::Extern(alloc),
            Sig::new([Ty::Ptr, Ty::I64], Ty::Ptr),
            vec![o, n],
        );
        fb.call(
            Vec::new(),
            Callee::Extern(drop),
            Sig::new([Ty::Ptr], Ty::Void),
            vec![Value::Local(p)],
        );
        fb.ret(vec![Value::Local(p)]);
        m.add_function(fb.finish());
        inline_fast_paths(&mut m);
        verify(&m).unwrap();
        for f in &m.functions {
            for b in &f.blocks {
                for inst in &b.insts {
                    if let Inst::Assign {
                        op:
                            Op::Call {
                                callee: Callee::Extern(e),
                                ..
                            },
                        ..
                    } = inst
                    {
                        let name = m.externs[*e as usize].name.as_str();
                        assert!(
                            !name.starts_with("em_nrt_"),
                            "out-of-line shim call remains: {name}"
                        );
                    }
                }
            }
        }
    }
}
