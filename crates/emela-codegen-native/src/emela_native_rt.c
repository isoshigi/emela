/* The fixed native shim: non-inline entry points for the helpers of emela_runtime.h.
 *
 * This file is part of the fixed runtime library, not program-specific glue: it contains no
 * descriptors, static objects, wrappers or entry points of any Emela program. The NIR emitted
 * from LIR calls these functions (and the non-inline functions of emela_runtime.c) directly;
 * descriptors, data objects and wrappers are emitted into the program's ELF object by the
 * LLVM or Cranelift backend.
 *
 * `em_word` is passed as a 64-bit integer (`int64_t` here): on the supported C ABIs an 8-byte
 * union of scalar fields is passed in one integer register, so the bit patterns agree.
 */

#include "emela_runtime.h"
#include <math.h>

int32_t em_nrt_suspending(void) { return em_suspending ? 1 : 0; }
int64_t em_nrt_i32_to_i64(int32_t x) { return (int64_t)x; }
em_ref em_nrt_array_own(em_ref a) { return em_array_own(a); }

void em_nrt_dup(em_ref o) { em_dup(o); }
void em_nrt_drop(em_ref o) { em_drop(o); }
void em_nrt_drop_block(em_ref o) { em_drop_block(o); }
em_ref em_nrt_alloc(const em_desc *desc, int64_t nslots) {
  return em_alloc(desc, (size_t)nslots);
}
em_ref em_nrt_alloc_in(em_ref cell, const em_desc *desc, int64_t nslots) {
  return em_alloc_in(cell, desc, (size_t)nslots);
}
int32_t em_nrt_unique(em_ref o) { return em_unique(o) ? 1 : 0; }
void em_nrt_drop_shared(em_ref o) { em_drop_shared(o); }
void em_nrt_cell_free(em_ref o, int64_t nslots) { em_cell_free(o, (size_t)nslots); }
void em_nrt_cell_drop(em_ref cell, int64_t nslots) { em_cell_drop(cell, (size_t)nslots); }
int32_t em_nrt_const_enter(em_const *c, int64_t *out) {
  em_word w;
  int32_t r = em_const_enter(c, &w) ? 1 : 0;
  *out = w.l;
  return r;
}
/* An SSA-friendly entry point: the cell's current word and the evaluation flag are returned in
 * two integer registers (rax:rdx on x86-64 SysV), so NIR needs no address of a local. */
typedef struct { int64_t word; int64_t eval; } em_nrt_const_enter_result;
em_nrt_const_enter_result em_nrt_const_enter_pair(em_const *c) {
  em_word w;
  int32_t r = em_const_enter(c, &w) ? 1 : 0;
  em_nrt_const_enter_result out = { w.l, (int64_t)r };
  return out;
}
uint32_t em_nrt_tag(em_ref o) { return em_tag(o); }
int32_t em_nrt_is_error(em_ref o, int32_t enum_id) { return em_is_error(o, enum_id); }
em_fnptr em_nrt_closure_fn(em_ref c) { return em_closure_fn(c); }
em_ref em_nrt_cons_in(em_ref cell, int64_t head, int32_t ref_flag, em_ref tail) {
  em_word w;
  w.l = head;
  return em_cons_in(cell, w, ref_flag != 0, tail);
}
em_ref em_nrt_cons(int64_t head, int32_t ref_flag, em_ref tail) {
  em_word w;
  w.l = head;
  return em_cons(w, ref_flag != 0, tail);
}
void em_nrt_ev_set(em_ref ev, int64_t n, int64_t i, int32_t effect, em_ref h) {
  em_ev_set(ev, n, i, effect, h);
}
void *em_nrt_host_get(em_ref o) { return em_host_get(o); }

/* Wrapping integer arithmetic with the runtime's division rules. */
int32_t em_nrt_iadd(int32_t a, int32_t b) { return em_iadd(a, b); }
int32_t em_nrt_isub(int32_t a, int32_t b) { return em_isub(a, b); }
int32_t em_nrt_imul(int32_t a, int32_t b) { return em_imul(a, b); }
int32_t em_nrt_ineg(int32_t a) { return em_ineg(a); }
int32_t em_nrt_idiv(int32_t a, int32_t b) { return em_idiv(a, b); }
int32_t em_nrt_irem(int32_t a, int32_t b) { return em_irem(a, b); }
int64_t em_nrt_ladd(int64_t a, int64_t b) { return em_ladd(a, b); }
int64_t em_nrt_lsub(int64_t a, int64_t b) { return em_lsub(a, b); }
int64_t em_nrt_lmul(int64_t a, int64_t b) { return em_lmul(a, b); }
int64_t em_nrt_lneg(int64_t a) { return em_lneg(a); }
int64_t em_nrt_ldiv(int64_t a, int64_t b) { return em_ldiv(a, b); }
int64_t em_nrt_lrem(int64_t a, int64_t b) { return em_lrem(a, b); }

int32_t em_nrt_bytes_get_or(em_ref b, int32_t index, int32_t d) {
  return em_bytes_get_or(b, index, d);
}
int32_t em_nrt_array_size(em_ref a) { return em_array_size(a); }
int64_t em_nrt_array_get_or(em_ref a, int32_t index, int32_t ref_flag, int64_t d) {
  em_word dw, r;
  dw.l = d;
  r = em_array_get_or(a, index, ref_flag != 0, dw);
  return r.l;
}
int64_t em_nrt_array_load_unchecked(em_ref a, int32_t index, int32_t ref_flag) {
  return em_array_load_unchecked(a, index, ref_flag != 0).l;
}
int32_t em_nrt_array_owned_at(em_ref a, int32_t index) {
  return em_array_owned_at(a, index) ? 1 : 0;
}
int64_t em_nrt_range_size(int32_t lo, int32_t hi) { return em_range_size(lo, hi); }

int32_t em_nrt_float_floor(double x) { return em_float_floor(x); }
int32_t em_nrt_float_ceil(double x) { return em_float_ceil(x); }
int32_t em_nrt_float_round(double x) { return em_float_round(x); }
int32_t em_nrt_float_truncate(double x) { return em_float_truncate(x); }
