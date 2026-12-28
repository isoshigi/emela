; The hot paths of the fixed Emela C runtime (emela_runtime.h static inline bodies and
; emela_native_rt.c), expressed directly as LLVM IR functions private to the emitted module.
; The slow paths stay in emela_runtime.c as external calls. All layout constants match
; emela-runtime-c::abi and emela_runtime.h (em_hdr: rc +0, aux +4, desc +8, slots +16;
; em_desc: kind +0, nfields +4, tag +8, enum_id +12; em_const: state +0, value +8, ref +16).

@em_bins = external global [31 x ptr], align 8
@em_live = external global i64, align 8
@em_suspending = external global i8
@em_desc_array_val = external global i8
@em_desc_array_ref = external global i8
@em_desc_cons_val = external global i8
@em_desc_cons_ref = external global i8

declare ptr @em_alloc_slow(ptr, i64) nounwind
declare void @em_free(ptr) nounwind cold
declare void @em_free_block(ptr) nounwind cold
declare zeroext i1 @em_const_enter_slow(ptr, ptr) nounwind
declare ptr @em_array_own_copy(ptr) nounwind
declare i32 @em_float_to_int_defect(double) nounwind cold
declare i32 @em_float_ceil(double) nounwind
declare i32 @em_float_round(double) nounwind
declare i32 @em_float_truncate(double) nounwind

define i32 @emela_rt_suspending() willreturn alwaysinline nounwind readonly {
entry:
  %v = load i8, ptr @em_suspending, align 1
  %z = icmp ne i8 %v, 0
  %r = zext i1 %z to i32
  ret i32 %r
}

define i64 @emela_rt_i32_to_i64(i32 %x) willreturn alwaysinline nounwind readonly {
  %r = sext i32 %x to i64
  ret i64 %r
}

define void @emela_rt_dup(ptr %o) nounwind alwaysinline {
entry:
  %nn = icmp ne ptr %o, null
  br i1 %nn, label %live_check, label %done, !prof !{!"branch_weights", i32 3, i32 1}
live_check:
  %rc = load i32, ptr %o, align 8
  %live = icmp ne i32 %rc, 0
  br i1 %live, label %inc, label %done, !prof !{!"branch_weights", i32 16, i32 1}
inc:
  %rc1 = add i32 %rc, 1
  store i32 %rc1, ptr %o, align 8
  br label %done
done:
  ret void
}

define void @emela_rt_drop(ptr %o) nounwind alwaysinline {
entry:
  %nn = icmp ne ptr %o, null
  br i1 %nn, label %live_check, label %done, !prof !{!"branch_weights", i32 16, i32 1}
live_check:
  %rc = load i32, ptr %o, align 8
  %live = icmp ne i32 %rc, 0
  br i1 %live, label %dec, label %done, !prof !{!"branch_weights", i32 16, i32 1}
dec:
  %rc1 = sub i32 %rc, 1
  store i32 %rc1, ptr %o, align 8
  %zero = icmp eq i32 %rc1, 0
  br i1 %zero, label %free, label %done, !prof !{!"branch_weights", i32 1, i32 16}
free:
  call void @em_free(ptr %o) nounwind
  br label %done
done:
  ret void
}

define void @emela_rt_drop_block(ptr %o) nounwind alwaysinline {
entry:
  %nn = icmp ne ptr %o, null
  br i1 %nn, label %live_check, label %done, !prof !{!"branch_weights", i32 16, i32 1}
live_check:
  %rc = load i32, ptr %o, align 8
  %live = icmp ne i32 %rc, 0
  br i1 %live, label %dec, label %done, !prof !{!"branch_weights", i32 16, i32 1}
dec:
  %rc1 = sub i32 %rc, 1
  store i32 %rc1, ptr %o, align 8
  %zero = icmp eq i32 %rc1, 0
  br i1 %zero, label %free, label %done, !prof !{!"branch_weights", i32 1, i32 16}
free:
  call void @em_free_block(ptr %o) nounwind
  br label %done
done:
  ret void
}

define void @emela_rt_drop_shared(ptr %o) nounwind alwaysinline {
entry:
  %rc = load i32, ptr %o, align 8
  %live = icmp ne i32 %rc, 0
  br i1 %live, label %dec, label %done, !prof !{!"branch_weights", i32 16, i32 1}
dec:
  %rc1 = sub i32 %rc, 1
  store i32 %rc1, ptr %o, align 8
  br label %done
done:
  ret void
}

define noalias ptr @emela_rt_alloc(ptr %desc, i64 %nslots) alwaysinline nounwind {
entry:
  %le = icmp ule i64 %nslots, 30
  br i1 %le, label %kind_check, label %slow, !prof !{!"branch_weights", i32 16, i32 1}
kind_check:
  %kind = load i32, ptr %desc, align 8
  %is_fields = icmp eq i32 %kind, 0
  br i1 %is_fields, label %nfields_check, label %slow, !prof !{!"branch_weights", i32 16, i32 1}
nfields_check:
%p1 = getelementptr inbounds i8, ptr %desc, i64 4
%nfields = load i32, ptr %p1, align 4
  %nslots32 = trunc i64 %nslots to i32
  %fits = icmp eq i32 %nfields, %nslots32
  br i1 %fits, label %bin_addr, label %slow, !prof !{!"branch_weights", i32 16, i32 1}
bin_addr:
  %bin = getelementptr inbounds [31 x ptr], ptr @em_bins, i64 0, i64 %nslots
  %o = load ptr, ptr %bin, align 8
  %empty = icmp eq ptr %o, null
  br i1 %empty, label %slow, label %pop, !prof !{!"branch_weights", i32 1, i32 8}
pop:
  %next = load ptr, ptr %o, align 8
  store ptr %next, ptr %bin, align 8
  store i32 1, ptr %o, align 8
%s1 = getelementptr inbounds i8, ptr %o, i64 4
store i32 0, ptr %s1, align 4
%p2 = getelementptr inbounds i8, ptr %o, i64 8
store ptr %desc, ptr %p2, align 8
  %live0 = load i64, ptr @em_live, align 8
  %live1 = add i64 %live0, 1
  store i64 %live1, ptr @em_live, align 8
  ret ptr %o
slow:
  %r = call ptr @em_alloc_slow(ptr %desc, i64 %nslots) nounwind
  ret ptr %r
}

define ptr @emela_rt_alloc_in(ptr %cell, ptr %desc, i64 %nslots) alwaysinline nounwind {
entry:
  %is_null = icmp eq ptr %cell, null
  br i1 %is_null, label %fresh, label %reuse, !prof !{!"branch_weights", i32 4, i32 1}
reuse:
%s2 = getelementptr inbounds i8, ptr %cell, i64 4
store i32 0, ptr %s2, align 4
%p3 = getelementptr inbounds i8, ptr %cell, i64 8
store ptr %desc, ptr %p3, align 8
  ret ptr %cell
fresh:
  %le = icmp ule i64 %nslots, 30
  br i1 %le, label %kind_check, label %slow, !prof !{!"branch_weights", i32 16, i32 1}
kind_check:
  %kind = load i32, ptr %desc, align 8
  %is_fields = icmp eq i32 %kind, 0
  br i1 %is_fields, label %nfields_check, label %slow, !prof !{!"branch_weights", i32 16, i32 1}
nfields_check:
%p4 = getelementptr inbounds i8, ptr %desc, i64 4
%nfields = load i32, ptr %p4, align 4
  %nslots32 = trunc i64 %nslots to i32
  %fits = icmp eq i32 %nfields, %nslots32
  br i1 %fits, label %bin_addr, label %slow, !prof !{!"branch_weights", i32 16, i32 1}
bin_addr:
  %bin = getelementptr inbounds [31 x ptr], ptr @em_bins, i64 0, i64 %nslots
  %o = load ptr, ptr %bin, align 8
  %empty = icmp eq ptr %o, null
  br i1 %empty, label %slow, label %pop, !prof !{!"branch_weights", i32 1, i32 8}
pop:
  %next = load ptr, ptr %o, align 8
  store ptr %next, ptr %bin, align 8
  store i32 1, ptr %o, align 8
%s3 = getelementptr inbounds i8, ptr %o, i64 4
store i32 0, ptr %s3, align 4
%p5 = getelementptr inbounds i8, ptr %o, i64 8
store ptr %desc, ptr %p5, align 8
  %live0 = load i64, ptr @em_live, align 8
  %live1 = add i64 %live0, 1
  store i64 %live1, ptr @em_live, align 8
  ret ptr %o
slow:
  %r = call ptr @em_alloc_slow(ptr %desc, i64 %nslots) nounwind
  ret ptr %r
}

define i32 @emela_rt_unique(ptr %o) willreturn alwaysinline nounwind readonly {
  %rc = load i32, ptr %o, align 8
  %u = icmp eq i32 %rc, 1
  %r = zext i1 %u to i32
  ret i32 %r
}

define void @emela_rt_cell_free(ptr %o, i64 %nslots) nounwind alwaysinline {
entry:
  %le = icmp ule i64 %nslots, 30
  br i1 %le, label %push, label %slow, !prof !{!"branch_weights", i32 16, i32 1}
push:
  %bin = getelementptr inbounds [31 x ptr], ptr @em_bins, i64 0, i64 %nslots
  %next = load ptr, ptr %bin, align 8
  store ptr %next, ptr %o, align 8
  store ptr %o, ptr %bin, align 8
  %live0 = load i64, ptr @em_live, align 8
  %live1 = sub i64 %live0, 1
  store i64 %live1, ptr @em_live, align 8
  ret void
slow:
  call void @em_free_block(ptr %o) nounwind
  ret void
}

define void @emela_rt_cell_drop(ptr %cell, i64 %nslots) nounwind alwaysinline {
entry:
  %nn = icmp ne ptr %cell, null
  br i1 %nn, label %free, label %done, !prof !{!"branch_weights", i32 4, i32 1}
free:
  call void @emela_rt_cell_free(ptr %cell, i64 %nslots)
  br label %done
done:
  ret void
}

define i32 @emela_rt_const_enter(ptr %c, ptr %out) nounwind alwaysinline {
entry:
  %state = load i32, ptr %c, align 8
  %ready = icmp eq i32 %state, 2
  br i1 %ready, label %fast, label %slow, !prof !{!"branch_weights", i32 16, i32 1}
fast:
%p6 = getelementptr inbounds i8, ptr %c, i64 8
%w = load i64, ptr %p6, align 8
  store i64 %w, ptr %out, align 8
%p7 = getelementptr inbounds i8, ptr %c, i64 16
%isref = load i8, ptr %p7, align 1
  %doref = icmp ne i8 %isref, 0
  br i1 %doref, label %dup, label %done, !prof !{!"branch_weights", i32 16, i32 1}
dup:
  %p = inttoptr i64 %w to ptr
  call void @emela_rt_dup(ptr %p)
  br label %done
slow:
  %s = call zeroext i1 @em_const_enter_slow(ptr %c, ptr %out) nounwind
  %s32 = zext i1 %s to i32
  br label %done
done:
  %res = phi i32 [ 0, %fast ], [ 0, %dup ], [ %s32, %slow ]
  ret i32 %res
}

define { i64, i64 } @emela_rt_const_enter_pair(ptr %c) alwaysinline nounwind {
entry:
  %state = load i32, ptr %c, align 8
  %ready = icmp eq i32 %state, 2
  br i1 %ready, label %fast, label %slow, !prof !{!"branch_weights", i32 16, i32 1}
fast:
%p8 = getelementptr inbounds i8, ptr %c, i64 8
%w = load i64, ptr %p8, align 8
%p9 = getelementptr inbounds i8, ptr %c, i64 16
%isref = load i8, ptr %p9, align 1
  %doref = icmp ne i8 %isref, 0
  br i1 %doref, label %dup, label %ret_fast, !prof !{!"branch_weights", i32 16, i32 1}
dup:
  %p = inttoptr i64 %w to ptr
  call void @emela_rt_dup(ptr %p)
  br label %ret_fast
ret_fast:
  %r0 = insertvalue { i64, i64 } undef, i64 %w, 0
  %r1 = insertvalue { i64, i64 } %r0, i64 0, 1
  ret { i64, i64 } %r1
slow:
  %tmp = alloca i64, align 8
  %s = call zeroext i1 @em_const_enter_slow(ptr %c, ptr %tmp) nounwind
  %w2 = load i64, ptr %tmp, align 8
  %s64 = zext i1 %s to i64
  %p0 = insertvalue { i64, i64 } undef, i64 %w2, 0
  %p1 = insertvalue { i64, i64 } %p0, i64 %s64, 1
  ret { i64, i64 } %p1
}

define i32 @emela_rt_tag(ptr %o) willreturn alwaysinline nounwind readonly {
%p10 = getelementptr inbounds i8, ptr %o, i64 8
%desc = load ptr, ptr %p10, align 8
%p11 = getelementptr inbounds i8, ptr %desc, i64 8
%tag = load i32, ptr %p11, align 4
  ret i32 %tag
}

define i32 @emela_rt_is_error(ptr %o, i32 %enum_id) willreturn alwaysinline nounwind readonly {
%p12 = getelementptr inbounds i8, ptr %o, i64 8
%desc = load ptr, ptr %p12, align 8
%p13 = getelementptr inbounds i8, ptr %desc, i64 12
%eid = load i32, ptr %p13, align 4
  %eq = icmp eq i32 %eid, %enum_id
  %r = zext i1 %eq to i32
  ret i32 %r
}

define ptr @emela_rt_closure_fn(ptr %c) willreturn alwaysinline nounwind readonly {
%p14 = getelementptr inbounds i8, ptr %c, i64 16
%fn = load ptr, ptr %p14, align 8
  ret ptr %fn
}

define ptr @emela_rt_cons_in(ptr %cell, i64 %head, i32 %ref_flag, ptr %tail) alwaysinline nounwind {
entry:
  %rf = icmp ne i32 %ref_flag, 0
  %desc = select i1 %rf, ptr @em_desc_cons_ref, ptr @em_desc_cons_val
  %c = call ptr @emela_rt_alloc_in(ptr %cell, ptr %desc, i64 2) nounwind
%p15 = getelementptr inbounds i8, ptr %c, i64 16
store i64 %head, ptr %p15, align 8
%p16 = getelementptr inbounds i8, ptr %c, i64 24
store ptr %tail, ptr %p16, align 8
  ret ptr %c
}

define noalias ptr @emela_rt_cons(i64 %head, i32 %ref_flag, ptr %tail) alwaysinline nounwind {
  %c = call ptr @emela_rt_cons_in(ptr null, i64 %head, i32 %ref_flag, ptr %tail) nounwind
  ret ptr %c
}

define void @emela_rt_ev_set(ptr %ev, i64 %n, i64 %i, i32 %effect, ptr %h) nounwind alwaysinline {
%p17 = getelementptr inbounds i8, ptr %ev, i64 16
%len = load i64, ptr %p17, align 8
  %k0 = sub i64 %len, %n
  %k = add i64 %k0, %i
  %off = shl i64 %k, 4
  %base = getelementptr inbounds i8, ptr %ev, i64 24
  %p = getelementptr inbounds i8, ptr %base, i64 %off
  %hp = getelementptr inbounds i8, ptr %p, i64 8
  store i32 %effect, ptr %p, align 8
  store ptr %h, ptr %hp, align 8
  ret void
}

define ptr @emela_rt_host_get(ptr %o) willreturn alwaysinline nounwind readonly {
%p18 = getelementptr inbounds i8, ptr %o, i64 16
%h = load ptr, ptr %p18, align 8
  ret ptr %h
}

define i32 @emela_rt_iadd(i32 %a, i32 %b) nounwind alwaysinline {
  %r = add i32 %a, %b
  ret i32 %r
}

define i32 @emela_rt_isub(i32 %a, i32 %b) nounwind alwaysinline {
  %r = sub i32 %a, %b
  ret i32 %r
}

define i32 @emela_rt_imul(i32 %a, i32 %b) nounwind alwaysinline {
  %r = mul i32 %a, %b
  ret i32 %r
}

define i32 @emela_rt_ineg(i32 %a) nounwind alwaysinline {
  %r = sub i32 0, %a
  ret i32 %r
}

define i32 @emela_rt_idiv(i32 %a, i32 %b) nounwind alwaysinline {
  %m1 = icmp eq i32 %b, -1
  %safe = select i1 %m1, i32 1, i32 %b
  %q = sdiv i32 %a, %safe
  %neg = sub i32 0, %a
  %r = select i1 %m1, i32 %neg, i32 %q
  ret i32 %r
}

define i32 @emela_rt_irem(i32 %a, i32 %b) nounwind alwaysinline {
  %m1 = icmp eq i32 %b, -1
  %safe = select i1 %m1, i32 1, i32 %b
  %q = srem i32 %a, %safe
  %r = select i1 %m1, i32 0, i32 %q
  ret i32 %r
}

define i64 @emela_rt_ladd(i64 %a, i64 %b) nounwind alwaysinline {
  %r = add i64 %a, %b
  ret i64 %r
}

define i64 @emela_rt_lsub(i64 %a, i64 %b) nounwind alwaysinline {
  %r = sub i64 %a, %b
  ret i64 %r
}

define i64 @emela_rt_lmul(i64 %a, i64 %b) nounwind alwaysinline {
  %r = mul i64 %a, %b
  ret i64 %r
}

define i64 @emela_rt_lneg(i64 %a) nounwind alwaysinline {
  %r = sub i64 0, %a
  ret i64 %r
}

define i64 @emela_rt_ldiv(i64 %a, i64 %b) nounwind alwaysinline {
  %m1 = icmp eq i64 %b, -1
  %safe = select i1 %m1, i64 1, i64 %b
  %q = sdiv i64 %a, %safe
  %neg = sub i64 0, %a
  %r = select i1 %m1, i64 %neg, i64 %q
  ret i64 %r
}

define i64 @emela_rt_lrem(i64 %a, i64 %b) nounwind alwaysinline {
  %m1 = icmp eq i64 %b, -1
  %safe = select i1 %m1, i64 1, i64 %b
  %q = srem i64 %a, %safe
  %r = select i1 %m1, i64 0, i64 %q
  ret i64 %r
}

define i32 @emela_rt_bytes_get_or(ptr %b, i32 %index, i32 %d) nounwind alwaysinline {
entry:
  %neg = icmp slt i32 %index, 0
  br i1 %neg, label %def, label %len, !prof !{!"branch_weights", i32 1, i32 8}
len:
%p19 = getelementptr inbounds i8, ptr %b, i64 16
%len64 = load i64, ptr %p19, align 8
  %idx64 = sext i32 %index to i64
  %oob = icmp uge i64 %idx64, %len64
  br i1 %oob, label %def, label %ok, !prof !{!"branch_weights", i32 1, i32 8}
ok:
  %bytes = getelementptr inbounds i8, ptr %b, i64 24
  %p = getelementptr inbounds i8, ptr %bytes, i64 %idx64
  %v = load i8, ptr %p, align 1
  %z = zext i8 %v to i32
  ret i32 %z
def:
  ret i32 %d
}

define ptr @emela_rt_array_own(ptr %a) alwaysinline nounwind {
entry:
  %rc = load i32, ptr %a, align 8
  %one = icmp eq i32 %rc, 1
  br i1 %one, label %done, label %copy, !prof !{!"branch_weights", i32 4, i32 1}
copy:
  %r = call ptr @em_array_own_copy(ptr %a) nounwind
  ret ptr %r
done:
  ret ptr %a
}

define i32 @emela_rt_array_size(ptr %a) willreturn alwaysinline nounwind readonly {
%p20 = getelementptr inbounds i8, ptr %a, i64 16
%n = load i64, ptr %p20, align 8
  %r = trunc i64 %n to i32
  ret i32 %r
}

define i64 @emela_rt_array_get_or(ptr %a, i32 %index, i32 %ref_flag, i64 %d) nounwind alwaysinline {
entry:
  %neg = icmp slt i32 %index, 0
  br i1 %neg, label %def, label %len, !prof !{!"branch_weights", i32 1, i32 16}
len:
%p21 = getelementptr inbounds i8, ptr %a, i64 16
%arrlen = load i64, ptr %p21, align 8
  %idx = sext i32 %index to i64
  %hi = icmp uge i64 %idx, %arrlen
  br i1 %hi, label %def, label %ok, !prof !{!"branch_weights", i32 1, i32 16}
ok:
  %off = shl i64 %idx, 3
  %base = getelementptr inbounds i8, ptr %a, i64 24
  %slot = getelementptr inbounds i8, ptr %base, i64 %off
  %v = load i64, ptr %slot, align 8
  %rf = icmp ne i32 %ref_flag, 0
  br i1 %rf, label %dup_v, label %done, !prof !{!"branch_weights", i32 4, i32 1}
dup_v:
  %pv = inttoptr i64 %v to ptr
  call void @emela_rt_dup(ptr %pv)
  br label %done
def:
  %rf2 = icmp ne i32 %ref_flag, 0
  br i1 %rf2, label %dup_d, label %done_d, !prof !{!"branch_weights", i32 4, i32 1}
dup_d:
  %pd = inttoptr i64 %d to ptr
  call void @emela_rt_dup(ptr %pd)
  br label %done_d
done_d:
  ret i64 %d
done:
  %r = phi i64 [ %v, %ok ], [ %v, %dup_v ]
  ret i64 %r
}

define i64 @emela_rt_array_load_unchecked(ptr %a, i32 %index, i32 %ref_flag) nounwind alwaysinline {
entry:
  %idx = sext i32 %index to i64
  %off = shl i64 %idx, 3
  %base = getelementptr inbounds i8, ptr %a, i64 24
  %slot = getelementptr inbounds i8, ptr %base, i64 %off
  %v = load i64, ptr %slot, align 8
  %rf = icmp ne i32 %ref_flag, 0
  br i1 %rf, label %dup_v, label %done, !prof !{!"branch_weights", i32 4, i32 1}
dup_v:
  %pv = inttoptr i64 %v to ptr
  call void @emela_rt_dup(ptr %pv)
  br label %done
done:
  %r = phi i64 [ %v, %entry ], [ %v, %dup_v ]
  ret i64 %r
}

define i32 @emela_rt_array_owned_at(ptr %a, i32 %index) willreturn alwaysinline nounwind readonly {
entry:
  %neg = icmp slt i32 %index, 0
  br i1 %neg, label %no, label %len, !prof !{!"branch_weights", i32 1, i32 16}
len:
%p22 = getelementptr inbounds i8, ptr %a, i64 16
%arrlen = load i64, ptr %p22, align 8
  %idx = sext i32 %index to i64
  %hi = icmp uge i64 %idx, %arrlen
  br i1 %hi, label %no, label %rc, !prof !{!"branch_weights", i32 1, i32 16}
rc:
  %r = load i32, ptr %a, align 8
  %one = icmp eq i32 %r, 1
  %res = zext i1 %one to i32
  ret i32 %res
no:
  ret i32 0
}

define i64 @emela_rt_range_size(i32 %lo, i32 %hi) willreturn alwaysinline nounwind readonly {
entry:
  %gt = icmp sgt i32 %hi, %lo
  br i1 %gt, label %pos, label %zero, !prof !{!"branch_weights", i32 8, i32 1}
pos:
  %a = sext i32 %hi to i64
  %b = sext i32 %lo to i64
  %d = sub i64 %a, %b
  ret i64 %d
zero:
  ret i64 0
}

define i32 @emela_rt_float_floor(double %x) nounwind alwaysinline {
entry:
  %ge = fcmp oge double %x, -2147483648.0
  %lt = fcmp olt double %x, 2147483648.0
  %ok = and i1 %ge, %lt
  br i1 %ok, label %in_range, label %defect, !prof !{!"branch_weights", i32 64, i32 1}
in_range:
  %r = fptosi double %x to i32
  %rf = sitofp i32 %r to double
  %lt2 = fcmp olt double %x, %rf
  %adj = select i1 %lt2, i32 1, i32 0
  %res = sub i32 %r, %adj
  ret i32 %res
defect:
  %d = call i32 @em_float_to_int_defect(double %x) nounwind
  ret i32 %d
}

define i32 @emela_rt_float_ceil(double %x) nounwind inlinehint {
  %r = call i32 @em_float_ceil(double %x) nounwind
  ret i32 %r
}

define i32 @emela_rt_float_round(double %x) nounwind inlinehint {
  %r = call i32 @em_float_round(double %x) nounwind
  ret i32 %r
}

define i32 @emela_rt_float_truncate(double %x) nounwind inlinehint {
  %r = call i32 @em_float_truncate(double %x) nounwind
  ret i32 %r
}
