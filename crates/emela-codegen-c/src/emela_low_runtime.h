/* Minimal runtime shim for the explicit fact-preserving Low SSA C path.
 *
 * This file is independent of the existing Heap IR runtime (`emela_runtime.h`): the default
 * native backend does not include it and its behaviour is unchanged. The Low SSA path emits C
 * that includes this header and links `emela_low_runtime.c`.
 *
 * Value ABI:
 *
 * - Int and Bool are `int32_t` (Int arithmetic wraps modulo 2^32; Bool is 0 or 1).
 * - Float is `double`; operators are emitted directly and the compiler is invoked with
 *   `-ffp-contract=off` (and without fast-math), so arithmetic is strict binary64 with the
 *   operand order written in the IR. FloatNeg flips the sign bit through the bit helpers below.
 * - String is an immutable view `{ data, len }` of UTF-8 bytes. Strings are not reference
 *   counted: Drop on a String is a no-op, matching the reference evaluator.
 * - Record and Sum values are C structs held by value. Their fields are C values of the field
 *   type; the C type of a record or sum is a struct generated for its structural type.
 * - Array is a pointer to an `em_low_array` heap object. All array types share this object
 *   header; the generated code passes the element byte size and layout mode at allocation and
 *   access sites. Arrays carry an owning-reference count, a `freed` tombstone and an optional
 *   region tag. Elements are stored in `data` as inline aggregate structs or scalar values for
 *   `inline_aggregate` layout, or as one scalar/pointer slot for `word` layout.
 * - Error is `{ message }` with the same string view.
 *
 * Ownership and memory:
 *
 * - `owners` counts owning array tokens. `freed` is a tombstone: after the count reaches zero
 *   or a region reset frees the object, stale pointers observe a defined OwnershipViolation
 *   defect rather than a use-after-free. The element buffer is released when the object becomes
 *   freed; the header stays registered in the context until context destruction so stale
 *   pointers are still diagnosed.
 * - Region tags combine the active invocation's frame identity with the module-global region
 *   id. `RegionReset` frees the element buffers of every live array tagged with the current
 *   invocation's frame and region and marks them freed; it does not touch independently owned,
 *   untagged, or other-invocation objects and does not release nested arrays held in element
 *   slots (matching the reference evaluator's non-cascading reset).
 * - Context destruction releases every remaining array header/data and every box/string buffer
 *   allocated through the context.
 * - `call_depth` counts active direct calls. The generated code checks it against
 *   `EM_LOW_MAX_CALL_DEPTH` before a call and reports the reference evaluator's invalid-program
 *   status and message instead of overflowing the C stack.
 */
#ifndef EMELA_LOW_RUNTIME_H
#define EMELA_LOW_RUNTIME_H

#include <math.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* Value status of an emitted Low SSA function. */
enum em_low_status {
  EM_LOW_OK = 0,
  EM_LOW_DEFECT = 1,
  EM_LOW_FAILED = 2,
  EM_LOW_UNREACHABLE = 3,
  EM_LOW_ERROR = 4
};

/* Defect kinds in the order of `emela_ir::facts::DefectKind`. */
enum em_low_defect_kind {
  EM_LOW_DEFECT_DIVIDE_BY_ZERO = 0,
  EM_LOW_DEFECT_INDEX_OUT_OF_BOUNDS = 1,
  EM_LOW_DEFECT_OWNERSHIP_VIOLATION = 2,
  EM_LOW_DEFECT_ASSERT_FAILED = 3,
  EM_LOW_DEFECT_HOST_EXCEPTION = 4,
  EM_LOW_DEFECT_PANIC = 5
};

/* Observation event kinds: the seven EffectAtom variants followed by the three EventKind-only
 * variants. The generated harness maps these stable numbers to names. */
enum em_low_observation_token {
  EM_LOW_OBS_EFFECT_READ_MEMORY = 0,
  EM_LOW_OBS_EFFECT_WRITE_MEMORY = 1,
  EM_LOW_OBS_EFFECT_ALLOCATE = 2,
  EM_LOW_OBS_EFFECT_FREE = 3,
  EM_LOW_OBS_EFFECT_HOST_CALL = 4,
  EM_LOW_OBS_EFFECT_OUTPUT = 5,
  EM_LOW_OBS_EFFECT_SUSPEND = 6,
  EM_LOW_OBS_WITH_RELEASE = 7,
  EM_LOW_OBS_SUSPEND = 8,
  EM_LOW_OBS_HOST_CALL = 9
};

/* Trace event kinds. */
enum em_low_trace_kind {
  EM_LOW_TRACE_OBSERVATION = 0,
  EM_LOW_TRACE_DROP = 1,
  EM_LOW_TRACE_DEFECT = 2,
  EM_LOW_TRACE_FAIL = 3
};

/* Array element storage modes. `word` stores one scalar or one pointer per element; `inline`
 * stores each record element's C struct inline. */
enum em_low_element_mode {
  EM_LOW_ELEMENT_WORD = 0,
  EM_LOW_ELEMENT_INLINE = 1
};

#define EM_LOW_REGION_NONE (-1)

/* Maximum active direct-call nesting before an emitted call reports an invalid program. */
#define EM_LOW_MAX_CALL_DEPTH 64u

typedef struct em_low_str {
  const char *data;
  int32_t len;
} em_low_str;

typedef struct em_low_error {
  em_low_str message;
} em_low_error;

typedef struct em_low_array {
  uint32_t owners;
  int32_t len;
  int32_t region; /* EM_LOW_REGION_NONE, or a module-unique region id */
  uint64_t region_frame; /* invocation frame identity paired with `region` */
  int32_t elem_mode;
  bool freed;
  size_t elem_size;
  unsigned char *data;
  struct em_low_array *next;
} em_low_array;

typedef struct em_low_trace_event {
  int32_t kind;
  int32_t token; /* observation token or defect kind, depending on kind */
  uint32_t order; /* uint32 order token; absent optional orders use the context flag */
  uint32_t value_index; /* Drop: raw ValueId index in the instrumented function */
  bool has_detail;
  const char *detail;
  size_t detail_len;
} em_low_trace_event;

typedef struct em_low_ctx {
  int32_t status;
  int32_t defect_kind;
  uint32_t defect_order;
  bool has_defect_order;
  bool has_defect_message;
  const char *defect_message;
  size_t defect_message_len;
  char *owned_message;
  bool has_failure;
  em_low_error failure;
  uint32_t fail_order;
  bool has_fail_order;
  const char *error_message;
  em_low_trace_event *trace;
  size_t trace_len;
  size_t trace_cap;
  em_low_array *arrays;
  void **owned_allocs;
  size_t owned_len;
  size_t owned_cap;
  uint32_t call_depth;
  uint64_t next_region_frame;
} em_low_ctx;

static inline double emela_low_f64_from_bits(uint64_t bits) {
  double value;
  memcpy(&value, &bits, sizeof value);
  return value;
}

static inline uint64_t emela_low_f64_bits(double value) {
  uint64_t bits;
  memcpy(&bits, &value, sizeof bits);
  return bits;
}

static inline double emela_low_fneg(double value) {
  uint64_t bits = emela_low_f64_bits(value) ^ UINT64_C(0x8000000000000000);
  return emela_low_f64_from_bits(bits);
}

static inline int32_t emela_low_i32_add(int32_t a, int32_t b) {
  return (int32_t)((uint32_t)a + (uint32_t)b);
}

static inline int32_t emela_low_i32_sub(int32_t a, int32_t b) {
  return (int32_t)((uint32_t)a - (uint32_t)b);
}

static inline int32_t emela_low_i32_mul(int32_t a, int32_t b) {
  return (int32_t)((uint32_t)a * (uint32_t)b);
}

static inline int32_t emela_low_i32_neg(int32_t a) {
  return (int32_t)(0u - (uint32_t)a);
}

void emela_low_ctx_init(em_low_ctx *ctx);
void emela_low_ctx_destroy(em_low_ctx *ctx);

void *emela_low_owned_alloc(em_low_ctx *ctx, size_t size);
void *emela_low_box_copy(em_low_ctx *ctx, const void *value, size_t size);
em_low_str emela_low_string_append(em_low_ctx *ctx, em_low_str lhs, em_low_str rhs);

int32_t emela_low_i32_rem(em_low_ctx *ctx, int32_t a, int32_t b);

em_low_array *emela_low_array_new(em_low_ctx *ctx, int32_t len, size_t elem_size,
                                  int32_t elem_mode);
void emela_low_array_check_live(em_low_ctx *ctx, const em_low_array *array);
bool emela_low_array_check_layout(em_low_ctx *ctx, const em_low_array *array, size_t elem_size,
                                  int32_t elem_mode);
void emela_low_array_retain_ref(em_low_ctx *ctx, em_low_array *array);
void emela_low_array_release_ref(em_low_array *array);
em_low_array *emela_low_array_share(em_low_ctx *ctx, em_low_array *array);
void emela_low_array_drop(em_low_ctx *ctx, em_low_array *array);
int32_t emela_low_array_len(em_low_ctx *ctx, em_low_array *array);
bool emela_low_array_ownership_unique(em_low_ctx *ctx, em_low_array *array);
bool emela_low_array_get(em_low_ctx *ctx, em_low_array *array, int32_t index, size_t elem_size,
                         int32_t elem_mode, void *out);
unsigned char *emela_low_array_set_unique_slot(em_low_ctx *ctx, em_low_array *array,
                                               int32_t index, size_t elem_size,
                                               int32_t elem_mode);
unsigned char *emela_low_array_set_static_slot(em_low_ctx *ctx, em_low_array *array,
                                               int32_t index, size_t elem_size,
                                               int32_t elem_mode);
em_low_array *emela_low_array_copy_checked(em_low_ctx *ctx, em_low_array *array, int32_t index,
                                           size_t elem_size, int32_t elem_mode);
uint64_t emela_low_region_frame_new(em_low_ctx *ctx);
void emela_low_tag_region(em_low_ctx *ctx, em_low_array *array, uint64_t frame, int32_t region,
                          bool scoped);
void emela_low_region_reset(em_low_ctx *ctx, uint64_t frame, int32_t region);

void emela_low_set_defect(em_low_ctx *ctx, int32_t kind);
void emela_low_set_invalid(em_low_ctx *ctx, const char *message);
void emela_low_observe(em_low_ctx *ctx, int32_t token, uint32_t order, bool has_detail,
                       const char *detail, size_t detail_len);
void emela_low_trace_drop(em_low_ctx *ctx, uint32_t value_index);
void emela_low_raise_defect(em_low_ctx *ctx, int32_t kind, uint32_t order, bool has_message,
                            const char *message, size_t message_len);
void emela_low_raise_defect_array_set(em_low_ctx *ctx, int32_t kind, uint32_t order,
                                      int32_t index, int32_t size);
void emela_low_raise_fail(em_low_ctx *ctx, uint32_t order, em_low_error error);
void emela_low_raise_unreachable(em_low_ctx *ctx);

#endif
