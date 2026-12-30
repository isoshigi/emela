/* Runtime implementation for the explicit Low SSA C path. See emela_low_runtime.h. */

#include "emela_low_runtime.h"

#include <stdio.h>

static void *emela_low_xmalloc(size_t size) {
  void *p = malloc(size == 0 ? 1 : size);
  if (p == NULL) {
    abort();
  }
  return p;
}

static void emela_low_record_owned(em_low_ctx *ctx, void *p) {
  if (ctx->owned_len == ctx->owned_cap) {
    size_t cap = ctx->owned_cap == 0 ? 16 : ctx->owned_cap * 2;
    void **next = (void **)realloc(ctx->owned_allocs, cap * sizeof(void *));
    if (next == NULL) {
      abort();
    }
    ctx->owned_allocs = next;
    ctx->owned_cap = cap;
  }
  ctx->owned_allocs[ctx->owned_len++] = p;
}

void *emela_low_owned_alloc(em_low_ctx *ctx, size_t size) {
  void *p = emela_low_xmalloc(size);
  emela_low_record_owned(ctx, p);
  return p;
}

void *emela_low_box_copy(em_low_ctx *ctx, const void *value, size_t size) {
  void *box = emela_low_owned_alloc(ctx, size);
  memcpy(box, value, size);
  return box;
}

static void emela_low_push_trace(em_low_ctx *ctx, em_low_trace_event event) {
  if (ctx->trace_len == ctx->trace_cap) {
    size_t cap = ctx->trace_cap == 0 ? 16 : ctx->trace_cap * 2;
    em_low_trace_event *next =
        (em_low_trace_event *)realloc(ctx->trace, cap * sizeof(em_low_trace_event));
    if (next == NULL) {
      abort();
    }
    ctx->trace = next;
    ctx->trace_cap = cap;
  }
  ctx->trace[ctx->trace_len++] = event;
}

void emela_low_ctx_init(em_low_ctx *ctx) {
  memset(ctx, 0, sizeof *ctx);
  ctx->status = EM_LOW_OK;
}

void emela_low_ctx_destroy(em_low_ctx *ctx) {
  em_low_array *array = ctx->arrays;
  while (array != NULL) {
    em_low_array *next = array->next;
    free(array->data);
    array->data = NULL;
    free(array);
    array = next;
  }
  ctx->arrays = NULL;
  for (size_t i = 0; i < ctx->owned_len; i++) {
    free(ctx->owned_allocs[i]);
  }
  free(ctx->owned_allocs);
  free(ctx->owned_message);
  free(ctx->trace);
  memset(ctx, 0, sizeof *ctx);
}

em_low_str emela_low_string_append(em_low_ctx *ctx, em_low_str lhs, em_low_str rhs) {
  size_t len = (size_t)lhs.len + (size_t)rhs.len;
  char *data = (char *)emela_low_owned_alloc(ctx, len + 1);
  if (lhs.len > 0) {
    memcpy(data, lhs.data, (size_t)lhs.len);
  }
  if (rhs.len > 0) {
    memcpy(data + lhs.len, rhs.data, (size_t)rhs.len);
  }
  data[len] = '\0';
  em_low_str out;
  out.data = data;
  out.len = (int32_t)len;
  return out;
}

int32_t emela_low_i32_rem(em_low_ctx *ctx, int32_t a, int32_t b) {
  if (b == 0 || (a == INT32_MIN && b == -1)) {
    emela_low_set_invalid(ctx, "Int Rem by zero or overflow");
    return 0;
  }
  return a % b;
}

static void emela_low_release_data(em_low_array *array) {
  free(array->data);
  array->data = NULL;
}

em_low_array *emela_low_array_new(em_low_ctx *ctx, int32_t len, size_t elem_size,
                                  int32_t elem_mode) {
  em_low_array *array = (em_low_array *)emela_low_xmalloc(sizeof *array);
  array->owners = 1;
  array->len = len;
  array->region = EM_LOW_REGION_NONE;
  array->region_frame = 0;
  array->elem_mode = elem_mode;
  array->freed = false;
  array->elem_size = elem_size;
  array->data = NULL;
  if (len > 0) {
    array->data = (unsigned char *)emela_low_xmalloc((size_t)len * elem_size);
  }
  array->next = ctx->arrays;
  ctx->arrays = array;
  return array;
}

void emela_low_array_check_live(em_low_ctx *ctx, const em_low_array *array) {
  if (ctx->status != EM_LOW_OK) {
    return;
  }
  if (array == NULL || array->freed || array->owners == 0) {
    emela_low_set_defect(ctx, EM_LOW_DEFECT_OWNERSHIP_VIOLATION);
  }
}

void emela_low_array_retain_ref(em_low_ctx *ctx, em_low_array *array) {
  emela_low_array_check_live(ctx, array);
  if (ctx->status == EM_LOW_OK) {
    array->owners++;
  }
}

void emela_low_array_release_ref(em_low_array *array) {
  if (array != NULL && !array->freed && array->owners > 0) {
    array->owners--;
    if (array->owners == 0) {
      array->freed = true;
      emela_low_release_data(array);
    }
  }
}

em_low_array *emela_low_array_share(em_low_ctx *ctx, em_low_array *array) {
  emela_low_array_retain_ref(ctx, array);
  return array;
}

void emela_low_array_drop(em_low_ctx *ctx, em_low_array *array) {
  emela_low_array_check_live(ctx, array);
  if (ctx->status != EM_LOW_OK) {
    return;
  }
  array->owners--;
  if (array->owners == 0) {
    array->freed = true;
    emela_low_release_data(array);
  }
}

int32_t emela_low_array_len(em_low_ctx *ctx, em_low_array *array) {
  emela_low_array_check_live(ctx, array);
  if (ctx->status != EM_LOW_OK) {
    return 0;
  }
  return array->len;
}

bool emela_low_array_ownership_unique(em_low_ctx *ctx, em_low_array *array) {
  emela_low_array_check_live(ctx, array);
  if (ctx->status != EM_LOW_OK) {
    return false;
  }
  return array->owners == 1;
}

bool emela_low_array_check_layout(em_low_ctx *ctx, const em_low_array *array, size_t elem_size,
                                  int32_t elem_mode) {
  if (ctx->status != EM_LOW_OK) {
    return false;
  }
  if (array == NULL) {
    emela_low_set_defect(ctx, EM_LOW_DEFECT_OWNERSHIP_VIOLATION);
    return false;
  }
  if (array->elem_size != elem_size || array->elem_mode != elem_mode) {
    emela_low_set_invalid(ctx, "array element layout mismatch");
    return false;
  }
  return true;
}

bool emela_low_array_get(em_low_ctx *ctx, em_low_array *array, int32_t index, size_t elem_size,
                         int32_t elem_mode, void *out) {
  emela_low_array_check_live(ctx, array);
  if (ctx->status != EM_LOW_OK) {
    return false;
  }
  if (!emela_low_array_check_layout(ctx, array, elem_size, elem_mode)) {
    return false;
  }
  if (index < 0 || (uint32_t)index >= (uint32_t)array->len) {
    emela_low_set_defect(ctx, EM_LOW_DEFECT_INDEX_OUT_OF_BOUNDS);
    return false;
  }
  memcpy(out, array->data + (size_t)index * elem_size, elem_size);
  return true;
}

unsigned char *emela_low_array_set_unique_slot(em_low_ctx *ctx, em_low_array *array,
                                               int32_t index, size_t elem_size,
                                               int32_t elem_mode) {
  emela_low_array_check_live(ctx, array);
  if (ctx->status != EM_LOW_OK) {
    return NULL;
  }
  if (!emela_low_array_check_layout(ctx, array, elem_size, elem_mode)) {
    return NULL;
  }
  if (array->owners != 1) {
    emela_low_set_defect(ctx, EM_LOW_DEFECT_OWNERSHIP_VIOLATION);
    return NULL;
  }
  if (index < 0 || (uint32_t)index >= (uint32_t)array->len) {
    emela_low_set_defect(ctx, EM_LOW_DEFECT_INDEX_OUT_OF_BOUNDS);
    return NULL;
  }
  return array->data + (size_t)index * elem_size;
}

unsigned char *emela_low_array_set_static_slot(em_low_ctx *ctx, em_low_array *array,
                                               int32_t index, size_t elem_size,
                                               int32_t elem_mode) {
  emela_low_array_check_live(ctx, array);
  if (ctx->status != EM_LOW_OK) {
    return NULL;
  }
  if (!emela_low_array_check_layout(ctx, array, elem_size, elem_mode)) {
    return NULL;
  }
  if (index < 0 || (uint32_t)index >= (uint32_t)array->len) {
    emela_low_set_defect(ctx, EM_LOW_DEFECT_INDEX_OUT_OF_BOUNDS);
    return NULL;
  }
  return array->data + (size_t)index * elem_size;
}

em_low_array *emela_low_array_copy_checked(em_low_ctx *ctx, em_low_array *array, int32_t index,
                                           size_t elem_size, int32_t elem_mode) {
  emela_low_array_check_live(ctx, array);
  if (ctx->status != EM_LOW_OK) {
    return NULL;
  }
  if (!emela_low_array_check_layout(ctx, array, elem_size, elem_mode)) {
    return NULL;
  }
  if (index < 0 || (uint32_t)index >= (uint32_t)array->len) {
    emela_low_set_defect(ctx, EM_LOW_DEFECT_INDEX_OUT_OF_BOUNDS);
    return NULL;
  }
  em_low_array *copy = emela_low_array_new(ctx, array->len, elem_size, elem_mode);
  if (array->len > 0) {
    memcpy(copy->data, array->data, (size_t)array->len * elem_size);
  }
  return copy;
}

uint64_t emela_low_region_frame_new(em_low_ctx *ctx) {
  ctx->next_region_frame++;
  return ctx->next_region_frame;
}

void emela_low_tag_region(em_low_ctx *ctx, em_low_array *array, uint64_t frame, int32_t region,
                          bool scoped) {
  if (ctx->status != EM_LOW_OK) {
    return;
  }
  if (array == NULL || array->freed || array->owners == 0) {
    emela_low_set_defect(ctx, EM_LOW_DEFECT_OWNERSHIP_VIOLATION);
    return;
  }
  if (scoped && array->owners != 1) {
    emela_low_set_defect(ctx, EM_LOW_DEFECT_OWNERSHIP_VIOLATION);
    return;
  }
  if (array->region != EM_LOW_REGION_NONE &&
      (array->region != region || array->region_frame != frame)) {
    emela_low_set_defect(ctx, EM_LOW_DEFECT_OWNERSHIP_VIOLATION);
    return;
  }
  array->region_frame = frame;
  array->region = region;
}

void emela_low_region_reset(em_low_ctx *ctx, uint64_t frame, int32_t region) {
  for (em_low_array *array = ctx->arrays; array != NULL; array = array->next) {
    if (array->region_frame == frame && array->region == region && !array->freed) {
      array->owners = 0;
      array->freed = true;
      emela_low_release_data(array);
    }
  }
}

void emela_low_set_defect(em_low_ctx *ctx, int32_t kind) {
  if (ctx->status != EM_LOW_OK) {
    return;
  }
  ctx->status = EM_LOW_DEFECT;
  ctx->defect_kind = kind;
  ctx->defect_order = 0;
  ctx->has_defect_order = false;
  ctx->has_defect_message = false;
  ctx->defect_message = NULL;
  ctx->defect_message_len = 0;
}

void emela_low_set_invalid(em_low_ctx *ctx, const char *message) {
  if (ctx->status != EM_LOW_OK) {
    return;
  }
  ctx->status = EM_LOW_ERROR;
  ctx->error_message = message;
}

void emela_low_observe(em_low_ctx *ctx, int32_t token, uint32_t order, bool has_detail,
                       const char *detail, size_t detail_len) {
  em_low_trace_event event;
  memset(&event, 0, sizeof event);
  event.kind = EM_LOW_TRACE_OBSERVATION;
  event.token = token;
  event.order = order;
  event.value_index = 0;
  event.has_detail = has_detail;
  event.detail = detail;
  event.detail_len = detail_len;
  emela_low_push_trace(ctx, event);
}

void emela_low_trace_drop(em_low_ctx *ctx, uint32_t value_index) {
  em_low_trace_event event;
  memset(&event, 0, sizeof event);
  event.kind = EM_LOW_TRACE_DROP;
  event.order = -1;
  event.value_index = value_index;
  emela_low_push_trace(ctx, event);
}

static char *emela_low_copy_message(em_low_ctx *ctx, const char *message, size_t len) {
  char *copy = (char *)emela_low_xmalloc(len + 1);
  if (len > 0) {
    memcpy(copy, message, len);
  }
  copy[len] = '\0';
  free(ctx->owned_message);
  ctx->owned_message = copy;
  return copy;
}

void emela_low_raise_defect(em_low_ctx *ctx, int32_t kind, uint32_t order, bool has_message,
                            const char *message, size_t message_len) {
  em_low_trace_event event;
  memset(&event, 0, sizeof event);
  event.kind = EM_LOW_TRACE_DEFECT;
  event.token = kind;
  event.order = order;
  event.value_index = 0;
  emela_low_push_trace(ctx, event);
  ctx->status = EM_LOW_DEFECT;
  ctx->defect_kind = kind;
  ctx->defect_order = order;
  ctx->has_defect_order = true;
  ctx->has_defect_message = has_message;
  if (has_message) {
    ctx->defect_message = emela_low_copy_message(ctx, message, message_len);
    ctx->defect_message_len = message_len;
  } else {
    ctx->defect_message = NULL;
    ctx->defect_message_len = 0;
  }
}

void emela_low_raise_defect_array_set(em_low_ctx *ctx, int32_t kind, uint32_t order,
                                      int32_t index, int32_t size) {
  char buffer[96];
  int written =
      snprintf(buffer, sizeof buffer, "Array.set was given position %d in an array of size %d",
               (int)index, (int)size);
  if (written < 0) {
    written = 0;
  }
  if ((size_t)written >= sizeof buffer) {
    written = (int)(sizeof buffer - 1);
  }
  emela_low_raise_defect(ctx, kind, order, true, buffer, (size_t)written);
}

void emela_low_raise_fail(em_low_ctx *ctx, uint32_t order, em_low_error error) {
  em_low_trace_event event;
  memset(&event, 0, sizeof event);
  event.kind = EM_LOW_TRACE_FAIL;
  event.token = 0;
  event.order = order;
  event.value_index = 0;
  emela_low_push_trace(ctx, event);
  ctx->status = EM_LOW_FAILED;
  ctx->has_failure = true;
  ctx->failure = error;
  ctx->fail_order = order;
  ctx->has_fail_order = true;
}

void emela_low_raise_unreachable(em_low_ctx *ctx) {
  if (ctx->status == EM_LOW_OK) {
    ctx->status = EM_LOW_UNREACHABLE;
  }
}
