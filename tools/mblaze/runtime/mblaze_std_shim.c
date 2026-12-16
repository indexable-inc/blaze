/*
 * mblaze_std_shim.c — Link-time ISO C99 standard runtime implementation.
 *
 * Strictly ISO C99 clean under:
 *   -std=c99 -D_POSIX_C_SOURCE=200809L -Wall -Wextra -Werror -Wpedantic
 *   -Wconversion -Wsign-conversion -Wshadow -Wstrict-prototypes
 *   -fsanitize=address,undefined
 *
 * Zero ULL literals (uses UINT64_C / INT64_C throughout for Linux LP64 GCC 12).
 * Supports POSIX (macOS/Linux) and Windows (#if MBLAZE_OS_WINDOWS).
 */

#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE 1 /* RTLD_DEFAULT and MAP_ANONYMOUS */
#endif
#include "mblaze_std_shim.h"

#include <limits.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if MBLAZE_OS_POSIX
#include <dirent.h>
#endif

#if defined(__APPLE__) || defined(__linux__)
#include <dlfcn.h>
#include <errno.h>
#include <sys/mman.h>
#endif
#if defined(__APPLE__) && defined(__aarch64__)
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#endif

/* Even independent arenas share the global allocation counters, so both
 * Windows workers and opt-in pthread workers require hardware atomics. */
#if defined(MBLAZE_PTHREADS) && MBLAZE_OS_POSIX && MBLAZE_ATOMICS_HW
#include <pthread.h>
#define MB_STD_PARALLEL 1
#elif MBLAZE_OS_WINDOWS && MBLAZE_ATOMICS_HW
#include <process.h>
#define MB_STD_PARALLEL 1
#else
#define MB_STD_PARALLEL 0
#endif

/* -------------------------------------------------------------------------
 * Internal helpers & global runtime state
 * ------------------------------------------------------------------------- */

#ifndef MBLAZE_SHARDED
static MbStdRuntimeState mb_std_state;
#endif

/* The host reads this after an OS call returns. Concurrent cache I/O must
 * preserve each caller's error even across intervening calls on other threads. */
#if defined(_MSC_VER)
static __declspec(thread) MbOsErr mb_std_os_err;
#elif defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L
static _Thread_local MbOsErr mb_std_os_err;
#elif defined(__GNUC__) || defined(__clang__)
static __thread MbOsErr mb_std_os_err;
#else
#define mb_std_os_err mb_std_state.last_os_err
#endif

static bool mb_is_pow2(size_t n) {
    return mb_is_pow2_usize(n);
}

static size_t mb_std_align_up(size_t n, size_t align, bool *ok_out) {
    size_t result = 0u;
    *ok_out = mb_align_up_checked(n, align, &result);
    return result;
}

static void mb_copy_bytes(void *dst, const void *src, size_t n) {
    if (n > 0u) {
        memcpy(dst, src, n);
    }
}

static void mb_move_bytes(void *dst, const void *src, size_t n) {
    if (n > 0u) {
        memmove(dst, src, n);
    }
}

static void mb_zero_bytes(void *dst, size_t n) {
    if (n > 0u) {
        memset(dst, 0, n);
    }
}

static void mb_swap_bytes(uint8_t *a, uint8_t *b, uint8_t *tmp, size_t n) {
    if (n > 0u) {
        memcpy(tmp, a, n);
        memcpy(a, b, n);
        memcpy(b, tmp, n);
    }
}

void mb_std_set_panic_hook(MbStdPanicHook hook, void *ctx) {
    mb_std_state.panic_hook = hook;
    mb_std_state.panic_hook_ctx = ctx;
}

void mb_std_panic(const char *msg, const char *file, uint32_t line) {
    const char *safe_msg = (msg != NULL) ? msg : "explicit panic";
    const char *safe_file = (file != NULL) ? file : "<unknown>";
    if (mb_std_state.panic_hook != NULL) {
        mb_std_state.panic_hook(safe_msg, safe_file, line, mb_std_state.panic_hook_ctx);
    }
    (void)fprintf(stderr, "%s:%lu: mblaze std panic: %s\n",
                  safe_file,
                  (unsigned long)line,
                  safe_msg);
    abort();
}

MbOsErr mb_std_last_os_err(void) {
    return mb_std_os_err;
}

/* -------------------------------------------------------------------------
 * 1. Alignment-respecting Heap Allocator & MbGlobalAlloc
 * ------------------------------------------------------------------------- */

void *mb_alloc_aligned(size_t size, size_t align) {
    size_t eff_align;
    size_t extra;
    size_t total;
    void *raw;
    uint8_t *aligned_ptr;

    if (!mb_is_pow2(align) || align > (SIZE_MAX >> 1u)) {
        return NULL;
    }
    if (size == 0u) {
        /* Well-aligned non-NULL dangling sentinel (never dereferenced or freed). */
        return (void *)(uintptr_t)align;
    }

    eff_align = (align < sizeof(void *)) ? sizeof(void *) : align;
    extra = sizeof(void *) + (eff_align - 1u);
    if (extra > (size_t)PTRDIFF_MAX || size > (size_t)PTRDIFF_MAX - extra) {
        return NULL;
    }
    total = size + extra;

    raw = malloc(total);
    if (raw == NULL) {
        return NULL;
    }

    aligned_ptr = (uint8_t *)raw + sizeof(void *);
    aligned_ptr += mb_align_offset(aligned_ptr, eff_align);

    memcpy(aligned_ptr - sizeof(void *), &raw, sizeof(void *));

    (void)mb_atomic_usize_fetch_add(&mb_std_state.live_alloc_count, 1u, MB_ORD_RELAXED);
    (void)mb_atomic_usize_fetch_add(&mb_std_state.live_alloc_bytes, size, MB_ORD_RELAXED);

    return (void *)aligned_ptr;
}

void *mb_alloc_zeroed(size_t size, size_t align) {
    void *ptr = mb_alloc_aligned(size, align);
    if (ptr != NULL && size > 0u) {
        memset(ptr, 0, size);
    }
    return ptr;
}

void mb_dealloc_aligned(void *ptr, size_t size, size_t align) {
    void *raw = NULL;
    const uint8_t *aligned_ptr;
    (void)align;

    if (ptr == NULL || size == 0u) {
        return;
    }

    aligned_ptr = (const uint8_t *)ptr;
    memcpy(&raw, aligned_ptr - sizeof(void *), sizeof(void *));

    (void)mb_atomic_usize_fetch_sub(&mb_std_state.live_alloc_count, 1u, MB_ORD_RELAXED);
    (void)mb_atomic_usize_fetch_sub(&mb_std_state.live_alloc_bytes, size, MB_ORD_RELAXED);

    free(raw);
}

void *mb_realloc_aligned(void *ptr, size_t old_size, size_t align, size_t new_size) {
    void *new_ptr;
    size_t copy_len;

    if (!mb_is_pow2(align) || align > (SIZE_MAX >> 1u)) {
        return NULL;
    }
    if (new_size == 0u) {
        mb_dealloc_aligned(ptr, old_size, align);
        return (void *)(uintptr_t)align;
    }
    if (ptr == NULL || old_size == 0u) {
        return mb_alloc_aligned(new_size, align);
    }

    new_ptr = mb_alloc_aligned(new_size, align);
    if (new_ptr == NULL) {
        return NULL;
    }
    copy_len = (old_size < new_size) ? old_size : new_size;
    mb_copy_bytes(new_ptr, ptr, copy_len);
    mb_dealloc_aligned(ptr, old_size, align);
    return new_ptr;
}

size_t mb_global_alloc_live_count(void) {
    return mb_atomic_usize_load(&mb_std_state.live_alloc_count, MB_ORD_RELAXED);
}

size_t mb_global_alloc_live_bytes(void) {
    return mb_atomic_usize_load(&mb_std_state.live_alloc_bytes, MB_ORD_RELAXED);
}

MbGlobalAlloc mb_global_alloc_new(void) {
    MbGlobalAlloc g;
    g._unused = 0u;
    return g;
}

void *mb_global_alloc(MbGlobalAlloc *self, MbLayout layout) {
    (void)self;
    return mb_alloc_aligned(layout.size, layout.align);
}

void *mb_global_alloc_zeroed(MbGlobalAlloc *self, MbLayout layout) {
    (void)self;
    return mb_alloc_zeroed(layout.size, layout.align);
}

void *mb_global_realloc(MbGlobalAlloc *self, void *ptr, MbLayout old_layout, size_t new_size) {
    (void)self;
    return mb_realloc_aligned(ptr, old_layout.size, old_layout.align, new_size);
}

void mb_global_dealloc(MbGlobalAlloc *self, void *ptr, MbLayout layout) {
    (void)self;
    mb_dealloc_aligned(ptr, layout.size, layout.align);
}

uint8_t *mb_global_allocate(MbLayout layout, bool zero) {
    return zero ? mb_alloc_zeroed(layout.size, layout.align) : mb_alloc_aligned(layout.size, layout.align);
}

void mb_global_deallocate(uint8_t *ptr, MbLayout layout) {
    mb_dealloc_aligned(ptr, layout.size, layout.align);
}

uint8_t *mb_global_resize(uint8_t *ptr, MbLayout old_layout, MbLayout new_layout, bool zero_tail) {
    uint8_t *next = mb_global_allocate(new_layout, false);
    size_t copy_len;
    if (next == NULL) {
        return NULL;
    }
    copy_len = (ptr == NULL) ? 0u :
        (old_layout.size < new_layout.size ? old_layout.size : new_layout.size);
    if (copy_len != 0u) {
        memcpy(next, ptr, copy_len);
    }
    if (zero_tail && copy_len < new_layout.size) {
        memset(next + copy_len, 0, new_layout.size - copy_len);
    }
    mb_global_deallocate(ptr, old_layout);
    return next;
}

/* -------------------------------------------------------------------------
 * MbBumpAlloc arena runtime extensions
 * ------------------------------------------------------------------------- */

MbBumpAlloc mb_bump_with_capacity(size_t cap) {
    MbBumpAlloc a;
    a.base = NULL;
    a.cap = 0u;
    a.used = 0u;
    if (cap == 0u || cap > (size_t)PTRDIFF_MAX) {
        return a;
    }
    /* Allocate via malloc so mblaze_rt.h MbBumpAlloc__free remains compatible. */
    a.base = (uint8_t *)malloc(cap);
    if (a.base != NULL) {
        a.cap = cap;
    }
    return a;
}

void *mb_bump_alloc_aligned(MbBumpAlloc *self, size_t size, size_t align) {
    size_t padding;
    size_t aligned_off;

    if (self == NULL || !mb_is_pow2(align) || align > (SIZE_MAX >> 1u)) {
        return NULL;
    }
    if (size == 0u) {
        return (void *)(uintptr_t)align;
    }
    if (self->base == NULL || self->used > self->cap) {
        return NULL;
    }

    padding = mb_align_offset(self->base + self->used, align);
    if (padding > self->cap - self->used) {
        return NULL;
    }
    aligned_off = self->used + padding;
    if (size > self->cap - aligned_off) {
        return NULL;
    }

    self->used = aligned_off + size;
    return (void *)(self->base + aligned_off);
}

void *mb_bump_alloc_zeroed(MbBumpAlloc *self, size_t size, size_t align) {
    void *ptr = mb_bump_alloc_aligned(self, size, align);
    if (ptr != NULL && size > 0u) {
        memset(ptr, 0, size);
    }
    return ptr;
}

void mb_bump_reset(MbBumpAlloc *self) {
    if (self != NULL) {
        self->used = 0u;
    }
}

size_t mb_bump_remaining(const MbBumpAlloc *self) {
    if (self == NULL || self->used > self->cap) {
        return 0u;
    }
    return self->cap - self->used;
}

void mb_bump_free(MbBumpAlloc *self) {
    if (self != NULL) {
        if (self->base != NULL) {
            free(self->base);
        }
        self->base = NULL;
        self->cap = 0u;
        self->used = 0u;
    }
}

/* -------------------------------------------------------------------------
 * MbBox: owned heap allocation
 * ------------------------------------------------------------------------- */

MbBox mb_box_new(const void *init_val, size_t size, size_t align) {
    MbBox b;
    size_t eff_align = (align == 0u) ? 1u : align;
    b.ptr = NULL;
    b.size = 0u;
    b.align = eff_align;
    if (!mb_is_pow2(eff_align)) {
        return b;
    }
    b.ptr = mb_alloc_aligned(size, eff_align);
    if (b.ptr == NULL) {
        return b;
    }
    b.size = size;
    if (size > 0u) {
        if (init_val != NULL) {
            memcpy(b.ptr, init_val, size);
        } else {
            memset(b.ptr, 0, size);
        }
    }
    return b;
}

void *mb_box_as_ptr(const MbBox *box) {
    return (box != NULL) ? box->ptr : NULL;
}

void *mb_box_into_raw(MbBox *box) {
    void *ptr;
    if (box == NULL) {
        return NULL;
    }
    ptr = box->ptr;
    box->ptr = NULL;
    box->size = 0u;
    return ptr;
}

void mb_box_free(MbBox *box, MbDropFn drop_fn) {
    if (box == NULL) {
        return;
    }
    if (box->ptr != NULL) {
        if (drop_fn != NULL) {
            drop_fn(box->ptr);
        }
        mb_dealloc_aligned(box->ptr, box->size, box->align);
    }
    box->ptr = NULL;
    box->size = 0u;
}

/* -------------------------------------------------------------------------
 * MbVec: generic growable vector
 * ------------------------------------------------------------------------- */

MbVec mb_vec_new(size_t elem_size, size_t elem_align) {
    MbVec v;
    size_t eff_align = (elem_align == 0u) ? 1u : elem_align;
    v.ptr = NULL;
    v.len = 0u;
    v.cap = 0u;
    v.elem_size = elem_size;
    v.elem_align = eff_align;
    if (elem_size == 0u && mb_is_pow2(eff_align)) {
        v.ptr = (uint8_t *)(uintptr_t)eff_align;
        v.cap = SIZE_MAX;
    }
    return v;
}

static bool mb_vec_grow_to(MbVec *vec, size_t target_cap) {
    size_t old_bytes;
    size_t new_bytes;
    uint8_t *new_ptr;

    if (vec == NULL || !mb_is_pow2(vec->elem_align) ||
        vec->elem_size % vec->elem_align != 0u) {
        return false;
    }
    if (vec->elem_size == 0u) {
        vec->ptr = (uint8_t *)(uintptr_t)vec->elem_align;
        vec->cap = SIZE_MAX;
        return true;
    }
    if (target_cap <= vec->cap) {
        return true;
    }
    if (target_cap > (size_t)PTRDIFF_MAX / vec->elem_size) {
        return false;
    }
    old_bytes = vec->cap * vec->elem_size;
    new_bytes = target_cap * vec->elem_size;
    new_ptr = (uint8_t *)mb_realloc_aligned(vec->ptr, old_bytes, vec->elem_align, new_bytes);
    if (new_ptr == NULL) {
        return false;
    }
    vec->ptr = new_ptr;
    vec->cap = target_cap;
    return true;
}

MbVec mb_vec_with_capacity(size_t elem_size, size_t elem_align, size_t cap) {
    MbVec v = mb_vec_new(elem_size, elem_align);
    if (elem_size > 0u && cap > 0u) {
        (void)mb_vec_grow_to(&v, cap);
    }
    return v;
}

bool mb_vec_reserve(MbVec *vec, size_t additional) {
    size_t required;
    size_t new_cap;

    if (vec == NULL || !mb_is_pow2(vec->elem_align)) {
        return false;
    }
    if (additional == 0u) {
        return true;
    }
    if (vec->len > SIZE_MAX - additional) {
        return false;
    }
    required = vec->len + additional;
    if (vec->elem_size == 0u) {
        vec->ptr = (uint8_t *)(uintptr_t)vec->elem_align;
        vec->cap = SIZE_MAX;
        return true;
    }
    if (required <= vec->cap) {
        return true;
    }

    /* Deterministic geometric growth: min 4, doubling with overflow guard. */
    new_cap = (vec->cap == 0u) ? 4u : vec->cap;
    while (new_cap < required) {
        if (new_cap > (size_t)PTRDIFF_MAX / vec->elem_size / 2u) {
            new_cap = required;
            break;
        }
        new_cap *= 2u;
    }
    return mb_vec_grow_to(vec, new_cap);
}

bool mb_vec_reserve_exact(MbVec *vec, size_t additional) {
    size_t required;
    if (vec == NULL || !mb_is_pow2(vec->elem_align)) {
        return false;
    }
    if (additional == 0u) {
        return true;
    }
    if (vec->len > SIZE_MAX - additional) {
        return false;
    }
    required = vec->len + additional;
    if (vec->elem_size == 0u || required <= vec->cap) {
        return true;
    }
    return mb_vec_grow_to(vec, required);
}

bool mb_vec_push(MbVec *vec, const void *elem) {
    return mb_vec_extend_from_slice(vec, elem, 1u);
}

bool mb_vec_pop(MbVec *vec, void *out_elem) {
    if (vec == NULL || vec->len == 0u) {
        return false;
    }
    vec->len -= 1u;
    if (out_elem != NULL && vec->elem_size > 0u) {
        memmove(out_elem, vec->ptr + vec->len * vec->elem_size, vec->elem_size);
    }
    return true;
}

/* Save a byte offset before reserve invalidates an input borrowed from
 * the same allocation. Never compare unrelated pointers relationally. */
static size_t mb_std_input_offset(const void *base, size_t bytes, const void *src) {
    if (base != NULL && src != NULL && (uintptr_t)src >= (uintptr_t)base) {
        uintptr_t delta = (uintptr_t)src - (uintptr_t)base;
        if (delta < bytes) {
            return (size_t)delta;
        }
    }
    return SIZE_MAX;
}

static bool mb_vec_reserve_input(MbVec *vec, size_t additional, const void **src, size_t count) {
    size_t bytes;
    size_t offset;
    if (vec->elem_size == 0u) {
        return mb_vec_reserve(vec, additional);
    }
    if (vec->cap > SIZE_MAX / vec->elem_size || vec->len > vec->cap) {
        return false;
    }
    bytes = vec->cap * vec->elem_size;
    offset = mb_std_input_offset(vec->ptr, bytes, *src);
    if (offset != SIZE_MAX && count > (bytes - offset) / vec->elem_size) {
        return false;
    }
    if (!mb_vec_reserve(vec, additional)) {
        return false;
    }
    if (offset != SIZE_MAX) {
        *src = vec->ptr + offset;
    }
    return true;
}

bool mb_vec_resize(MbVec *vec, size_t new_len, const void *fill_elem) {
    size_t i;
    if (vec == NULL) {
        return false;
    }
    if (new_len <= vec->len) {
        vec->len = new_len;
        return true;
    }
    if (!mb_vec_reserve_input(vec, new_len - vec->len, &fill_elem, 1u)) {
        return false;
    }
    if (vec->elem_size > 0u) {
        if (fill_elem == NULL) {
            mb_zero_bytes(vec->ptr + vec->len * vec->elem_size,
                          (new_len - vec->len) * vec->elem_size);
        } else {
            uint8_t *first = vec->ptr + vec->len * vec->elem_size;
            memmove(first, fill_elem, vec->elem_size);
            for (i = vec->len + 1u; i < new_len; ++i) {
                memcpy(vec->ptr + i * vec->elem_size, first, vec->elem_size);
            }
        }
    }
    vec->len = new_len;
    return true;
}

bool mb_vec_extend_from_slice(MbVec *vec, const void *src, size_t count) {
    if (vec == NULL) {
        return false;
    }
    if (count == 0u) {
        return true;
    }
    if (vec->elem_size > 0u && src == NULL) {
        return false;
    }
    if (!mb_vec_reserve_input(vec, count, &src, count)) {
        return false;
    }
    if (vec->elem_size > 0u) {
        memmove(vec->ptr + vec->len * vec->elem_size, src, count * vec->elem_size);
    }
    vec->len += count;
    return true;
}

void mb_vec_clear(MbVec *vec) {
    if (vec != NULL) {
        vec->len = 0u;
    }
}

void mb_vec_truncate(MbVec *vec, size_t new_len) {
    if (vec != NULL && new_len < vec->len) {
        vec->len = new_len;
    }
}

bool mb_vec_swap_remove(MbVec *vec, size_t idx, void *out_elem) {
    size_t last;
    if (vec == NULL || idx >= vec->len) {
        return false;
    }
    last = vec->len - 1u;
    if (out_elem != NULL && vec->elem_size > 0u) {
        memmove(out_elem, vec->ptr + idx * vec->elem_size, vec->elem_size);
    }
    if (idx != last && vec->elem_size > 0u) {
        memcpy(vec->ptr + idx * vec->elem_size,
               vec->ptr + last * vec->elem_size,
               vec->elem_size);
    }
    vec->len = last;
    return true;
}

bool mb_vec_remove(MbVec *vec, size_t idx, void *out_elem) {
    size_t tail_count;
    if (vec == NULL || idx >= vec->len) {
        return false;
    }
    if (out_elem != NULL && vec->elem_size > 0u) {
        memmove(out_elem, vec->ptr + idx * vec->elem_size, vec->elem_size);
    }
    tail_count = vec->len - idx - 1u;
    if (tail_count > 0u && vec->elem_size > 0u) {
        mb_move_bytes(vec->ptr + idx * vec->elem_size,
                      vec->ptr + (idx + 1u) * vec->elem_size,
                      tail_count * vec->elem_size);
    }
    vec->len -= 1u;
    return true;
}

bool mb_vec_insert(MbVec *vec, size_t idx, const void *elem) {
    size_t tail_count;
    void *saved = NULL;
    if (vec == NULL || idx > vec->len) {
        return false;
    }
    if (idx == vec->len || vec->elem_size == 0u) {
        return mb_vec_push(vec, elem);
    }
    if (elem == NULL || vec->cap > SIZE_MAX / vec->elem_size || vec->len > vec->cap) {
        return false;
    }
    /* Shifting the tail may overwrite an aliased source even without growth. */
    {
        size_t bytes = vec->cap * vec->elem_size;
        size_t offset = mb_std_input_offset(vec->ptr, bytes, elem);
        if (offset != SIZE_MAX) {
            if (vec->elem_size > bytes - offset) {
                return false;
            }
            saved = malloc(vec->elem_size);
            if (saved == NULL) {
                return false;
            }
            memcpy(saved, elem, vec->elem_size);
            elem = saved;
        }
    }
    if (!mb_vec_reserve(vec, 1u)) {
        free(saved);
        return false;
    }
    tail_count = vec->len - idx;
    mb_move_bytes(vec->ptr + (idx + 1u) * vec->elem_size,
                  vec->ptr + idx * vec->elem_size,
                  tail_count * vec->elem_size);
    memcpy(vec->ptr + idx * vec->elem_size, elem, vec->elem_size);
    free(saved);
    vec->len += 1u;
    return true;
}

const void *mb_vec_get(const MbVec *vec, size_t idx) {
    if (vec == NULL || idx >= vec->len) {
        return NULL;
    }
    if (vec->elem_size == 0u) {
        return (const void *)vec->ptr;
    }
    return (const void *)(vec->ptr + idx * vec->elem_size);
}

void *mb_vec_get_mut(MbVec *vec, size_t idx) {
    if (vec == NULL || idx >= vec->len) {
        return NULL;
    }
    if (vec->elem_size == 0u) {
        return (void *)vec->ptr;
    }
    return (void *)(vec->ptr + idx * vec->elem_size);
}

size_t mb_vec_len(const MbVec *vec) {
    return (vec != NULL) ? vec->len : 0u;
}

size_t mb_vec_cap(const MbVec *vec) {
    return (vec != NULL) ? vec->cap : 0u;
}

bool mb_vec_is_empty(const MbVec *vec) {
    return vec == NULL || vec->len == 0u;
}

bool mb_vec_shrink_to_fit(MbVec *vec) {
    size_t old_bytes;
    size_t new_bytes;
    uint8_t *new_ptr;

    if (vec == NULL) {
        return false;
    }
    if (vec->elem_size == 0u || vec->len == vec->cap) {
        return true;
    }
    old_bytes = vec->cap * vec->elem_size;
    if (vec->len == 0u) {
        mb_dealloc_aligned(vec->ptr, old_bytes, vec->elem_align);
        vec->ptr = NULL;
        vec->cap = 0u;
        return true;
    }
    new_bytes = vec->len * vec->elem_size;
    new_ptr = (uint8_t *)mb_realloc_aligned(vec->ptr, old_bytes, vec->elem_align, new_bytes);
    if (new_ptr == NULL) {
        return false;
    }
    vec->ptr = new_ptr;
    vec->cap = vec->len;
    return true;
}

void mb_vec_free_with_drop(MbVec *vec, MbDropFn drop_fn) {
    size_t i;
    if (vec == NULL) {
        return;
    }
    if (drop_fn != NULL && vec->len > 0u) {
        for (i = 0u; i < vec->len; ++i) {
            void *slot = (vec->elem_size == 0u)
                ? (void *)vec->ptr
                : (void *)(vec->ptr + i * vec->elem_size);
            drop_fn(slot);
        }
    }
    if (vec->elem_size > 0u && vec->ptr != NULL && vec->cap > 0u) {
        mb_dealloc_aligned(vec->ptr, vec->cap * vec->elem_size, vec->elem_align);
    }
    vec->ptr = NULL;
    vec->len = 0u;
    vec->cap = 0u;
}

void mb_vec_free(MbVec *vec) {
    mb_vec_free_with_drop(vec, NULL);
}

/* -------------------------------------------------------------------------
 * MbString: UTF-8 string
 * ------------------------------------------------------------------------- */

bool mb_utf8_is_valid(const uint8_t *bytes, size_t len) {
    return mb_utf8_validate(bytes, len);
}

size_t mb_utf8_encode_char(uint32_t codepoint, uint8_t out_buf[4]) {
    return mb_char_encode_utf8(codepoint, out_buf);
}

MbString mb_string_new(void) {
    MbString s;
    s.ptr = NULL;
    s.len = 0u;
    s.cap = 0u;
    return s;
}

static bool mb_string_grow_to(MbString *str, size_t new_cap) {
    char *new_ptr;

    if (str == NULL) {
        return false;
    }
    if (new_cap <= str->cap) {
        return true;
    }
    if (new_cap >= (size_t)PTRDIFF_MAX) {
        return false;
    }
    /* Match the malloc/free ownership used by generated code and MbString__append. */
    new_ptr = (char *)realloc(str->ptr, new_cap + 1u);
    if (new_ptr == NULL) {
        return false;
    }
    str->ptr = new_ptr;
    str->cap = new_cap;
    str->ptr[str->len] = '\0';
    return true;
}

MbString mb_string_with_capacity(size_t cap) {
    MbString s = mb_string_new();
    if (cap > 0u) {
        (void)mb_string_grow_to(&s, cap);
    }
    return s;
}

bool mb_string_reserve(MbString *str, size_t additional) {
    size_t required;
    size_t new_cap;

    if (str == NULL) {
        return false;
    }
    if (additional == 0u) {
        return true;
    }
    if (str->len > SIZE_MAX - additional) {
        return false;
    }
    required = str->len + additional;
    if (required <= str->cap) {
        return true;
    }
    new_cap = (str->cap == 0u) ? 16u : str->cap;
    while (new_cap < required) {
        if (new_cap > (size_t)PTRDIFF_MAX / 2u) {
            new_cap = required;
            break;
        }
        new_cap *= 2u;
    }
    return mb_string_grow_to(str, new_cap);
}

bool mb_string_from_utf8(const uint8_t *bytes, size_t len, MbString *out) {
    MbString s;
    if (out == NULL) {
        return false;
    }
    *out = mb_string_new();
    if (len >= (size_t)PTRDIFF_MAX || !mb_utf8_is_valid(bytes, len)) {
        return false;
    }
    s = mb_string_with_capacity(len);
    if (len > 0u) {
        if (s.ptr == NULL) {
            return false;
        }
        memcpy(s.ptr, bytes, len);
        s.len = len;
        s.ptr[s.len] = '\0';
    }
    *out = s;
    return true;
}

MbString mb_string_from_cstr(const char *cstr) {
    MbString s = mb_string_new();
    if (cstr != NULL) {
        size_t len = strlen(cstr);
        if (len > 0u && mb_string_reserve(&s, len)) {
            memcpy(s.ptr, cstr, len);
            s.len = len;
            s.ptr[s.len] = '\0';
        }
    }
    return s;
}

MbString mb_string_clone(const MbString *str) {
    MbString out = mb_string_new();
    if (str != NULL && str->len > 0u && str->ptr != NULL) {
        if (mb_string_reserve(&out, str->len)) {
            memcpy(out.ptr, str->ptr, str->len);
            out.len = str->len;
            out.ptr[out.len] = '\0';
        }
    }
    return out;
}

bool mb_string_push_str(MbString *str, const char *slice, size_t len) {
    size_t offset;
    if (str == NULL) {
        return false;
    }
    if (len == 0u) {
        return true;
    }
    if (slice == NULL || str->cap >= (size_t)PTRDIFF_MAX) {
        return false;
    }
    offset = mb_std_input_offset(str->ptr, str->cap + 1u, slice);
    if (offset != SIZE_MAX && len > str->cap + 1u - offset) {
        return false;
    }
    if (!mb_string_reserve(str, len)) {
        return false;
    }
    if (offset != SIZE_MAX) {
        slice = str->ptr + offset;
    }
    memmove(str->ptr + str->len, slice, len);
    str->len += len;
    str->ptr[str->len] = '\0';
    return true;
}

bool mb_string_push_cstr(MbString *str, const char *cstr) {
    if (cstr == NULL) {
        return true;
    }
    return mb_string_push_str(str, cstr, strlen(cstr));
}

bool mb_string_push_char(MbString *str, uint32_t codepoint) {
    uint8_t buf[4];
    size_t n = mb_utf8_encode_char(codepoint, buf);
    if (n == 0u) {
        return false;
    }
    return mb_string_push_str(str, (const char *)buf, n);
}

bool mb_string_push_fmt(MbString *str, const char *fmt, ...) {
    va_list ap;
    char local[256];
    char *buf;
    int needed;
    int written;
    bool ok;

    if (str == NULL || fmt == NULL) {
        return false;
    }

    /* Both fmt and its arguments may point into str. Finish formatting
     * before reserving or modifying any of the destination bytes. */
    va_start(ap, fmt);
    needed = vsnprintf(local, sizeof(local), fmt, ap);
    va_end(ap);
    if (needed < 0 || str->len >= (size_t)PTRDIFF_MAX ||
        (size_t)needed >= (size_t)PTRDIFF_MAX - str->len) {
        return false;
    }
    if ((size_t)needed < sizeof(local)) {
        return mb_string_push_str(str, local, (size_t)needed);
    }
    buf = (char *)malloc((size_t)needed + 1u);
    if (buf == NULL) {
        return false;
    }
    va_start(ap, fmt);
    written = vsnprintf(buf, (size_t)needed + 1u, fmt, ap);
    va_end(ap);
    ok = written == needed && mb_string_push_str(str, buf, (size_t)needed);
    free(buf);
    return ok;
}

void mb_string_clear(MbString *str) {
    if (str != NULL) {
        str->len = 0u;
        if (str->ptr != NULL) {
            str->ptr[0] = '\0';
        }
    }
}

void mb_string_truncate(MbString *str, size_t new_len) {
    if (str != NULL && new_len < str->len) {
        str->len = new_len;
        if (str->ptr != NULL) {
            str->ptr[str->len] = '\0';
        }
    }
}

const char *mb_string_as_cstr(const MbString *str) {
    if (str == NULL || str->ptr == NULL) {
        return "";
    }
    return str->ptr;
}

MbStr mb_string_as_str(const MbString *str) {
    MbStr s;
    if (str == NULL || str->ptr == NULL) {
        s.ptr = (const uint8_t *)"";
        s.len = 0u;
        return s;
    }
    s.ptr = (const uint8_t *)str->ptr;
    s.len = str->len;
    return s;
}

MbStrSlice mb_string_as_str_slice(const MbString *str) {
    MbStrSlice s;
    if (str == NULL || str->ptr == NULL) {
        s.ptr = "";
        s.len = 0u;
        return s;
    }
    s.ptr = str->ptr;
    s.len = str->len;
    return s;
}

MbSliceConst_u8 mb_string_as_bytes(const MbString *str) {
    MbSliceConst_u8 s;
    if (str == NULL || str->ptr == NULL) {
        s.ptr = (const uint8_t *)"";
        s.len = 0u;
        return s;
    }
    s.ptr = (const uint8_t *)str->ptr;
    s.len = str->len;
    return s;
}

void mb_string_free(MbString *str) {
    if (str == NULL) {
        return;
    }
    free(str->ptr);
    str->ptr = NULL;
    str->len = 0u;
    str->cap = 0u;
}

/* -------------------------------------------------------------------------
 * MbArc: atomic reference-counted smart pointer
 * ------------------------------------------------------------------------- */

MbArc mb_arc_new(const void *init_val, size_t size, size_t align, MbDropFn drop_fn) {
    MbArc arc;
    size_t eff_align = (align == 0u) ? 1u : align;
    size_t header_align = sizeof(void *) * 2u;
    size_t total_align;
    size_t payload_offset;
    size_t total_size;
    bool ok = false;
    MbArcInner *inner;
    uint8_t *payload;

    arc.inner = NULL;
    if (!mb_is_pow2(eff_align)) {
        return arc;
    }
    total_align = (eff_align > header_align) ? eff_align : header_align;
    payload_offset = mb_std_align_up(sizeof(MbArcInner), eff_align, &ok);
    if (!ok || size > SIZE_MAX - payload_offset) {
        return arc;
    }
    total_size = payload_offset + size;
    inner = (MbArcInner *)mb_alloc_aligned(total_size, total_align);
    if (inner == NULL) {
        return arc;
    }

    inner->strong = mb_atomic_usize_new(1u);
    inner->payload_offset = payload_offset;
    inner->payload_size = size;
    inner->total_size = total_size;
    inner->total_align = total_align;
    inner->drop_fn = drop_fn;

    payload = (uint8_t *)inner + payload_offset;
    if (size > 0u) {
        if (init_val != NULL) {
            memcpy(payload, init_val, size);
        } else {
            memset(payload, 0, size);
        }
    }

    arc.inner = inner;
    return arc;
}

MbArc mb_arc_clone(const MbArc *arc) {
    MbArc out;
    size_t prev;
    out.inner = NULL;
    if (arc == NULL || arc->inner == NULL) {
        return out;
    }
    prev = mb_atomic_usize_fetch_add(&arc->inner->strong, 1u, MB_ORD_RELAXED);
    if (prev >= (SIZE_MAX >> 1u)) {
        /* A panic hook may exit via longjmp without ever returning a clone. */
        (void)mb_atomic_usize_fetch_sub(&arc->inner->strong, 1u, MB_ORD_RELAXED);
        mb_std_panic("MbArc reference count overflow", __FILE__, (uint32_t)__LINE__);
    }
    out.inner = arc->inner;
    return out;
}

void mb_arc_drop(MbArc *arc) {
    MbArcInner *inner;
    size_t prev;
    if (arc == NULL || arc->inner == NULL) {
        return;
    }
    inner = arc->inner;
    arc->inner = NULL;
    prev = mb_atomic_usize_fetch_sub(&inner->strong, 1u, MB_ORD_RELEASE);
    if (prev == 1u) {
        mb_atomic_fence(MB_ORD_ACQUIRE);
        if (inner->drop_fn != NULL) {
            inner->drop_fn((uint8_t *)inner + inner->payload_offset);
        }
        mb_dealloc_aligned(inner, inner->total_size, inner->total_align);
    }
}

const void *mb_arc_deref(const MbArc *arc) {
    if (arc == NULL || arc->inner == NULL) {
        return NULL;
    }
    return (const void *)((const uint8_t *)arc->inner + arc->inner->payload_offset);
}

void *mb_arc_get_mut(MbArc *arc) {
    if (arc == NULL || arc->inner == NULL) {
        return NULL;
    }
    if (mb_atomic_usize_load(&arc->inner->strong, MB_ORD_ACQUIRE) != 1u) {
        return NULL;
    }
    return (void *)((uint8_t *)arc->inner + arc->inner->payload_offset);
}

size_t mb_arc_strong_count(const MbArc *arc) {
    if (arc == NULL || arc->inner == NULL) {
        return 0u;
    }
    return mb_atomic_usize_load(&arc->inner->strong, MB_ORD_ACQUIRE);
}

bool mb_arc_ptr_eq(const MbArc *a, const MbArc *b) {
    if (a == NULL || b == NULL) {
        return false;
    }
    return a->inner == b->inner;
}

/* -------------------------------------------------------------------------
 * MbRefCell: runtime borrow-checked interior mutability
 * ------------------------------------------------------------------------- */

MbRefCell mb_refcell_new(const void *init_val, size_t size, size_t align, MbDropFn drop_fn) {
    MbRefCell c;
    size_t eff_align = (align == 0u) ? 1u : align;
    c.borrow_state = 0;
    c.value_ptr = NULL;
    c.value_size = 0u;
    c.value_align = eff_align;
    c.owns_value = false;
    c.drop_fn = drop_fn;

    if (!mb_is_pow2(eff_align)) {
        return c;
    }
    c.value_ptr = mb_alloc_aligned(size, eff_align);
    if (c.value_ptr == NULL) {
        return c;
    }
    c.value_size = size;
    c.owns_value = true;
    if (size > 0u) {
        if (init_val != NULL) {
            memcpy(c.value_ptr, init_val, size);
        } else {
            memset(c.value_ptr, 0, size);
        }
    }
    return c;
}

MbRefCell mb_refcell_from_storage(void *storage_ptr, size_t size, size_t align) {
    MbRefCell c;
    c.borrow_state = 0;
    c.value_align = (align == 0u) ? 1u : align;
    if (!mb_is_pow2(c.value_align) ||
        ((uintptr_t)storage_ptr & (uintptr_t)(c.value_align - 1u)) != 0u) {
        storage_ptr = NULL;
    }
    c.value_ptr = storage_ptr;
    c.value_size = (storage_ptr == NULL) ? 0u : size;
    c.owns_value = false;
    c.drop_fn = NULL;
    return c;
}

bool mb_refcell_try_borrow(MbRefCell *cell, MbRef *out_ref) {
    if (out_ref == NULL) {
        return false;
    }
    out_ref->cell = NULL;
    out_ref->ptr = NULL;
    if (cell == NULL || cell->value_ptr == NULL ||
        cell->borrow_state < 0 || cell->borrow_state == PTRDIFF_MAX) {
        return false;
    }
    cell->borrow_state += 1;
    out_ref->cell = cell;
    out_ref->ptr = cell->value_ptr;
    return true;
}

MbRef mb_refcell_borrow(MbRefCell *cell) {
    MbRef r;
    r.cell = NULL;
    r.ptr = NULL;
    if (!mb_refcell_try_borrow(cell, &r)) {
        mb_std_panic("RefCell already mutably borrowed", __FILE__, (uint32_t)__LINE__);
    }
    return r;
}

void mb_ref_drop(MbRef *ref_guard) {
    if (ref_guard == NULL || ref_guard->cell == NULL) {
        return;
    }
    if (ref_guard->cell->borrow_state <= 0) {
        mb_std_panic("RefCell borrow count underflow", __FILE__, (uint32_t)__LINE__);
    }
    ref_guard->cell->borrow_state -= 1;
    ref_guard->cell = NULL;
    ref_guard->ptr = NULL;
}

bool mb_refcell_try_borrow_mut(MbRefCell *cell, MbRefMut *out_ref_mut) {
    if (out_ref_mut == NULL) {
        return false;
    }
    out_ref_mut->cell = NULL;
    out_ref_mut->ptr = NULL;
    if (cell == NULL || cell->value_ptr == NULL || cell->borrow_state != 0) {
        return false;
    }
    cell->borrow_state = -1;
    out_ref_mut->cell = cell;
    out_ref_mut->ptr = cell->value_ptr;
    return true;
}

MbRefMut mb_refcell_borrow_mut(MbRefCell *cell) {
    MbRefMut r;
    r.cell = NULL;
    r.ptr = NULL;
    if (!mb_refcell_try_borrow_mut(cell, &r)) {
        mb_std_panic("RefCell already borrowed", __FILE__, (uint32_t)__LINE__);
    }
    return r;
}

void mb_ref_mut_drop(MbRefMut *ref_mut_guard) {
    if (ref_mut_guard == NULL || ref_mut_guard->cell == NULL) {
        return;
    }
    if (ref_mut_guard->cell->borrow_state != -1) {
        mb_std_panic("RefCell mutable borrow state corrupted", __FILE__, (uint32_t)__LINE__);
    }
    ref_mut_guard->cell->borrow_state = 0;
    ref_mut_guard->cell = NULL;
    ref_mut_guard->ptr = NULL;
}

ptrdiff_t mb_refcell_borrow_state(const MbRefCell *cell) {
    return (cell != NULL) ? cell->borrow_state : 0;
}

void *mb_refcell_get_mut(MbRefCell *cell) {
    if (cell == NULL) {
        return NULL;
    }
    if (cell->borrow_state != 0) {
        mb_std_panic("RefCell::get_mut called while borrowed", __FILE__, (uint32_t)__LINE__);
    }
    return cell->value_ptr;
}

void mb_refcell_free(MbRefCell *cell) {
    if (cell == NULL) {
        return;
    }
    if (cell->borrow_state != 0) {
        mb_std_panic("RefCell freed while still borrowed", __FILE__, (uint32_t)__LINE__);
    }
    if (cell->owns_value && cell->value_ptr != NULL) {
        if (cell->drop_fn != NULL) {
            cell->drop_fn(cell->value_ptr);
        }
        mb_dealloc_aligned(cell->value_ptr, cell->value_size, cell->value_align);
    }
    cell->value_ptr = NULL;
    cell->value_size = 0u;
    cell->owns_value = false;
    cell->drop_fn = NULL;
}

/* -------------------------------------------------------------------------
 * 2. Deterministic Hashing (FNV-1a 64-bit + SipHash-2-4)
 * ------------------------------------------------------------------------- */

uint64_t mb_hash_fnv1a_64(const void *data, size_t len, uint64_t seed) {
    const uint8_t *p = (const uint8_t *)data;
    uint64_t h = UINT64_C(0xcbf29ce484222325) ^ seed;
    size_t i;
    if (p == NULL || len == 0u) {
        return h;
    }
    for (i = 0u; i < len; ++i) {
        h ^= (uint64_t)p[i];
        h *= UINT64_C(0x100000001b3);
    }
    return h;
}

static uint64_t mb_rotl64(uint64_t x, unsigned int b) {
    return (x << b) | (x >> (64u - b));
}

static uint64_t mb_load_le64(const uint8_t *p) {
    return ((uint64_t)p[0]) |
           ((uint64_t)p[1] << 8u) |
           ((uint64_t)p[2] << 16u) |
           ((uint64_t)p[3] << 24u) |
           ((uint64_t)p[4] << 32u) |
           ((uint64_t)p[5] << 40u) |
           ((uint64_t)p[6] << 48u) |
           ((uint64_t)p[7] << 56u);
}

static void mb_sipround(uint64_t *v0, uint64_t *v1, uint64_t *v2, uint64_t *v3) {
    *v0 += *v1;
    *v1 = mb_rotl64(*v1, 13u);
    *v1 ^= *v0;
    *v0 = mb_rotl64(*v0, 32u);
    *v2 += *v3;
    *v3 = mb_rotl64(*v3, 16u);
    *v3 ^= *v2;
    *v0 += *v3;
    *v3 = mb_rotl64(*v3, 21u);
    *v3 ^= *v0;
    *v2 += *v1;
    *v1 = mb_rotl64(*v1, 17u);
    *v1 ^= *v2;
    *v2 = mb_rotl64(*v2, 32u);
}

uint64_t mb_hash_siphash24(const void *data, size_t len, uint64_t k0, uint64_t k1) {
    const uint8_t *in = (const uint8_t *)data;
    uint64_t v0 = k0 ^ UINT64_C(0x736f6d6570736575);
    uint64_t v1 = k1 ^ UINT64_C(0x646f72616e646f6d);
    uint64_t v2 = k0 ^ UINT64_C(0x6c7967656e657261);
    uint64_t v3 = k1 ^ UINT64_C(0x7465646279746573);
    uint64_t b = ((uint64_t)len & UINT64_C(0xff)) << 56u;
    size_t full_blocks = (in != NULL) ? (len / 8u) : 0u;
    size_t rem = (in != NULL) ? (len & 7u) : 0u;
    size_t i;

    for (i = 0u; i < full_blocks; ++i) {
        uint64_t m = mb_load_le64(in + i * 8u);
        v3 ^= m;
        mb_sipround(&v0, &v1, &v2, &v3);
        mb_sipround(&v0, &v1, &v2, &v3);
        v0 ^= m;
    }

    if (in != NULL && rem > 0u) {
        const uint8_t *tail = in + full_blocks * 8u;
        if (rem >= 7u) { b |= ((uint64_t)tail[6]) << 48u; }
        if (rem >= 6u) { b |= ((uint64_t)tail[5]) << 40u; }
        if (rem >= 5u) { b |= ((uint64_t)tail[4]) << 32u; }
        if (rem >= 4u) { b |= ((uint64_t)tail[3]) << 24u; }
        if (rem >= 3u) { b |= ((uint64_t)tail[2]) << 16u; }
        if (rem >= 2u) { b |= ((uint64_t)tail[1]) << 8u;  }
        if (rem >= 1u) { b |= ((uint64_t)tail[0]); }
    }

    v3 ^= b;
    mb_sipround(&v0, &v1, &v2, &v3);
    mb_sipround(&v0, &v1, &v2, &v3);
    v0 ^= b;

    v2 ^= UINT64_C(0xff);
    mb_sipround(&v0, &v1, &v2, &v3);
    mb_sipround(&v0, &v1, &v2, &v3);
    mb_sipround(&v0, &v1, &v2, &v3);
    mb_sipround(&v0, &v1, &v2, &v3);

    return v0 ^ v1 ^ v2 ^ v3;
}

uint64_t mb_hash_cstr(const void *key_ptr, uint64_t seed0, uint64_t seed1, void *ctx) {
    const char *s = NULL;
    (void)ctx;
    memcpy(&s, key_ptr, sizeof(s));
    if (s == NULL) {
        return mb_hash_siphash24("", 0u, seed0, seed1);
    }
    return mb_hash_siphash24(s, strlen(s), seed0, seed1);
}

bool mb_eq_cstr(const void *a_ptr, const void *b_ptr, void *ctx) {
    const char *a = NULL;
    const char *b = NULL;
    (void)ctx;
    memcpy(&a, a_ptr, sizeof(a));
    memcpy(&b, b_ptr, sizeof(b));
    if (a == b) {
        return true;
    }
    if (a == NULL || b == NULL) {
        return false;
    }
    return strcmp(a, b) == 0;
}

int mb_cmp_u64(const void *a_ptr, const void *b_ptr, void *ctx) {
    uint64_t a = 0u;
    uint64_t b = 0u;
    (void)ctx;
    memcpy(&a, a_ptr, sizeof(a));
    memcpy(&b, b_ptr, sizeof(b));
    if (a < b) { return -1; }
    if (a > b) { return 1; }
    return 0;
}

int mb_cmp_i64(const void *a_ptr, const void *b_ptr, void *ctx) {
    int64_t a = 0;
    int64_t b = 0;
    (void)ctx;
    memcpy(&a, a_ptr, sizeof(a));
    memcpy(&b, b_ptr, sizeof(b));
    if (a < b) { return -1; }
    if (a > b) { return 1; }
    return 0;
}

int mb_cmp_cstr(const void *a_ptr, const void *b_ptr, void *ctx) {
    const char *a = NULL;
    const char *b = NULL;
    (void)ctx;
    memcpy(&a, a_ptr, sizeof(a));
    memcpy(&b, b_ptr, sizeof(b));
    if (a == b) { return 0; }
    if (a == NULL) { return -1; }
    if (b == NULL) { return 1; }
    return strcmp(a, b);
}

/* -------------------------------------------------------------------------
 * MbHashMap: Open-addressed deterministic Robin-Hood hash map
 * ------------------------------------------------------------------------- */

static uint64_t mb_hashmap_hash_key(const MbHashMap *map, const void *key) {
    if (map->hash_fn != NULL) {
        return map->hash_fn(key, map->seed0, map->seed1, map->ctx);
    }
    return mb_hash_siphash24(key, map->key_size, map->seed0, map->seed1);
}

static bool mb_hashmap_eq_key(const MbHashMap *map, const void *a, const void *b) {
    if (map->eq_fn != NULL) {
        return map->eq_fn(a, b, map->ctx);
    }
    if (map->key_size == 0u) {
        return true;
    }
    return memcmp(a, b, map->key_size) == 0;
}

static size_t mb_hashmap_key_stride(const MbHashMap *map) {
    bool ok = false;
    size_t s = mb_std_align_up(map->key_size, map->key_align, &ok);
    return ok ? s : SIZE_MAX;
}

static size_t mb_hashmap_val_stride(const MbHashMap *map) {
    bool ok = false;
    size_t s = mb_std_align_up(map->val_size, map->val_align, &ok);
    return ok ? s : SIZE_MAX;
}

MbHashMap mb_hashmap_with_seed(size_t key_size,
                               size_t key_align,
                               size_t val_size,
                               size_t val_align,
                               uint64_t seed0,
                               uint64_t seed1,
                               MbHashFn hash_fn,
                               MbEqFn eq_fn,
                               void *ctx) {
    MbHashMap m;
    m.states = NULL;
    m.hashes = NULL;
    m.keys = NULL;
    m.vals = NULL;
    m.len = 0u;
    m.cap = 0u;
    m.key_size = key_size;
    m.key_align = (key_align == 0u) ? 1u : key_align;
    m.val_size = val_size;
    m.val_align = (val_align == 0u) ? 1u : val_align;
    m.seed0 = seed0;
    m.seed1 = seed1;
    m.hash_fn = hash_fn;
    m.eq_fn = eq_fn;
    m.ctx = ctx;
    return m;
}

MbHashMap mb_hashmap_new(size_t key_size,
                         size_t key_align,
                         size_t val_size,
                         size_t val_align,
                         MbHashFn hash_fn,
                         MbEqFn eq_fn,
                         void *ctx) {
    return mb_hashmap_with_seed(key_size,
                                key_align,
                                val_size,
                                val_align,
                                MB_HASH_DEFAULT_SEED0,
                                MB_HASH_DEFAULT_SEED1,
                                hash_fn,
                                eq_fn,
                                ctx);
}

static void mb_hashmap_insert_fresh(MbHashMap *map,
                                    uint64_t hash,
                                    const void *key,
                                    const void *val) {
    size_t mask = map->cap - 1u;
    size_t kstride = mb_hashmap_key_stride(map);
    size_t vstride = mb_hashmap_val_stride(map);
    size_t idx = (size_t)hash & mask;
    size_t hole = idx;
    size_t scratch;
    size_t psl = 0u;

    /* Stage the input in its cluster's first free slot before moving any
     * borrowed key or value. At <= 75% load a second slot is always available
     * for swaps. Both slots have the requested alignment and no declared type. */
    while (map->states[hole] != 0u) {
        hole = (hole + 1u) & mask;
    }
    if (kstride > 0u) {
        memcpy(map->keys + hole * kstride, key, map->key_size);
    }
    if (vstride > 0u) {
        if (val != NULL) {
            memcpy(map->vals + hole * vstride, val, map->val_size);
        } else {
            memset(map->vals + hole * vstride, 0, map->val_size);
        }
    }

    scratch = (hole + 1u) & mask;
    while (idx != hole) {
        size_t existing_psl = (idx - (size_t)map->hashes[idx]) & mask;
        if (existing_psl < psl) {
            uint64_t displaced = map->hashes[idx];
            while (map->states[scratch] != 0u) {
                scratch = (scratch + 1u) & mask;
            }
            map->hashes[idx] = hash;
            hash = displaced;
            if (kstride > 0u) {
                mb_swap_bytes(map->keys + idx * kstride, map->keys + hole * kstride,
                              map->keys + scratch * kstride, map->key_size);
            }
            if (vstride > 0u) {
                mb_swap_bytes(map->vals + idx * vstride, map->vals + hole * vstride,
                              map->vals + scratch * vstride, map->val_size);
            }
            psl = existing_psl;
        }
        idx = (idx + 1u) & mask;
        psl += 1u;
    }
    map->hashes[hole] = hash;
    map->states[hole] = 1u;
    map->len += 1u;
}

static bool mb_hashmap_rehash(MbHashMap *map, size_t new_cap,
                              const uint64_t *pending_hash, const void *key, const void *val) {
    MbHashMap next;
    size_t kstride;
    size_t vstride;
    size_t i;

    if (map == NULL || !mb_is_pow2(new_cap)) {
        return false;
    }
    if (!mb_is_pow2(map->key_align) || !mb_is_pow2(map->val_align)) {
        return false;
    }
    kstride = mb_hashmap_key_stride(map);
    vstride = mb_hashmap_val_stride(map);
    if (new_cap > SIZE_MAX / sizeof(uint64_t)) {
        return false;
    }
    if (kstride > 0u && new_cap > SIZE_MAX / kstride) {
        return false;
    }
    if (vstride > 0u && new_cap > SIZE_MAX / vstride) {
        return false;
    }

    next = *map;
    next.len = 0u;
    next.cap = new_cap;
    next.states = (uint8_t *)mb_alloc_zeroed(new_cap, 1u);
    next.hashes = (uint64_t *)mb_alloc_aligned(new_cap * sizeof(uint64_t), sizeof(uint64_t));
    next.keys = (kstride > 0u)
        ? (uint8_t *)mb_alloc_aligned(new_cap * kstride, map->key_align)
        : NULL;
    next.vals = (vstride > 0u)
        ? (uint8_t *)mb_alloc_aligned(new_cap * vstride, map->val_align)
        : NULL;

    if (next.states == NULL || next.hashes == NULL ||
        (kstride > 0u && next.keys == NULL) ||
        (vstride > 0u && next.vals == NULL)) {
        if (next.states != NULL) { mb_dealloc_aligned(next.states, new_cap, 1u); }
        if (next.hashes != NULL) { mb_dealloc_aligned(next.hashes, new_cap * sizeof(uint64_t), sizeof(uint64_t)); }
        if (next.keys != NULL) { mb_dealloc_aligned(next.keys, new_cap * kstride, map->key_align); }
        if (next.vals != NULL) { mb_dealloc_aligned(next.vals, new_cap * vstride, map->val_align); }
        return false;
    }

    for (i = 0u; i < map->cap; ++i) {
        if (map->states[i] != 0u) {
            const void *kptr = (kstride > 0u) ? (const void *)(map->keys + i * kstride) : NULL;
            const void *vptr = (vstride > 0u) ? (const void *)(map->vals + i * vstride) : NULL;
            mb_hashmap_insert_fresh(&next, map->hashes[i], kptr, vptr);
        }
    }
    /* key or val may point into the old table. */
    if (pending_hash != NULL) {
        mb_hashmap_insert_fresh(&next, *pending_hash, key, val);
    }

    if (map->cap > 0u) {
        mb_dealloc_aligned(map->states, map->cap, 1u);
        mb_dealloc_aligned(map->hashes, map->cap * sizeof(uint64_t), sizeof(uint64_t));
        if (map->keys != NULL) { mb_dealloc_aligned(map->keys, map->cap * kstride, map->key_align); }
        if (map->vals != NULL) { mb_dealloc_aligned(map->vals, map->cap * vstride, map->val_align); }
    }

    *map = next;
    return true;
}

static bool mb_hashmap_find_slot(const MbHashMap *map,
                                 const void *key,
                                 uint64_t hash,
                                 size_t *out_idx) {
    size_t mask;
    size_t kstride;
    size_t idx;
    size_t psl;

    if (map == NULL || map->cap == 0u || map->len == 0u) {
        return false;
    }
    mask = map->cap - 1u;
    kstride = mb_hashmap_key_stride(map);
    idx = (size_t)(hash & (uint64_t)mask);
    psl = 0u;

    for (;;) {
        size_t slot_home;
        size_t slot_psl;
        if (map->states[idx] == 0u) {
            return false;
        }
        slot_home = (size_t)(map->hashes[idx] & (uint64_t)mask);
        slot_psl = (idx - slot_home) & mask;
        if (slot_psl < psl) {
            return false;
        }
        if (map->hashes[idx] == hash) {
            const void *slot_key = (kstride > 0u) ? (const void *)(map->keys + idx * kstride) : NULL;
            if (mb_hashmap_eq_key(map, slot_key, key)) {
                *out_idx = idx;
                return true;
            }
        }
        idx = (idx + 1u) & mask;
        psl += 1u;
        if (psl >= map->cap) {
            return false;
        }
    }
}

bool mb_hashmap_reserve(MbHashMap *map, size_t additional) {
    size_t needed_len;
    size_t min_cap;
    size_t new_cap;

    if (map == NULL) {
        return false;
    }
    if (additional == 0u) {
        return true;
    }
    if (map->len > SIZE_MAX - additional) {
        return false;
    }
    needed_len = map->len + additional;
    /* Keep load factor <= 75%: cap * 3 / 4 >= needed_len => cap >= (needed_len * 4 + 2) / 3 */
    if (needed_len > (SIZE_MAX - 2u) / 4u) {
        return false;
    }
    min_cap = (needed_len * 4u + 2u) / 3u;
    if (min_cap <= map->cap) {
        return true;
    }
    new_cap = (map->cap == 0u) ? 16u : map->cap;
    while (new_cap < min_cap) {
        if (new_cap > SIZE_MAX / 2u) {
            return false;
        }
        new_cap *= 2u;
    }
    return mb_hashmap_rehash(map, new_cap, NULL, NULL, NULL);
}

static bool mb_map_replace_value(void *slot, const void *val, void *old, size_t size) {
    uint8_t local[256];
    void *heap = NULL;
    if (old != NULL) {
        uintptr_t a = (uintptr_t)val;
        uintptr_t b = (uintptr_t)old;
        if (val != NULL && (a < b ? b - a : a - b) < size) {
            if (size > sizeof(local)) {
                heap = malloc(size);
                if (heap == NULL) return false;
            }
            val = memcpy(heap != NULL ? heap : local, val, size);
        }
        memmove(old, slot, size);
    }
    if (val != NULL) memmove(slot, val, size);
    else memset(slot, 0, size);
    free(heap);
    return true;
}

bool mb_hashmap_insert(MbHashMap *map,
                       const void *key,
                       const void *val,
                       void *out_old_val,
                       bool *out_replaced) {
    uint64_t hash;
    size_t slot = 0u;
    size_t vstride;

    if (out_replaced != NULL) {
        *out_replaced = false;
    }
    if (map == NULL || (map->key_size > 0u && key == NULL)) {
        return false;
    }

    if (map->cap == 0u && !mb_hashmap_reserve(map, 1u)) {
        return false;
    }
    hash = mb_hashmap_hash_key(map, key);
    if (mb_hashmap_find_slot(map, key, hash, &slot)) {
        vstride = mb_hashmap_val_stride(map);
        if (map->val_size > 0u &&
            !mb_map_replace_value(map->vals + slot * vstride, val, out_old_val, map->val_size)) {
            return false;
        }
        if (out_replaced != NULL) {
            *out_replaced = true;
        }
        return true;
    }

    if (map->len >= (map->cap / 4u) * 3u) {
        if (map->cap > SIZE_MAX / 2u) {
            return false;
        }
        return mb_hashmap_rehash(map, map->cap * 2u, &hash, key, val);
    }
    mb_hashmap_insert_fresh(map, hash, key, val);
    return true;
}

void *mb_hashmap_get(const MbHashMap *map, const void *key) {
    uint64_t hash;
    size_t slot = 0u;
    if (map == NULL || map->len == 0u || (map->key_size > 0u && key == NULL)) {
        return NULL;
    }
    hash = mb_hashmap_hash_key(map, key);
    if (!mb_hashmap_find_slot(map, key, hash, &slot)) {
        return NULL;
    }
    if (map->val_size == 0u) {
        /* Non-NULL sentinel for zero-sized value maps (HashSet). */
        return (void *)(map->states + slot);
    }
    return (void *)(map->vals + slot * mb_hashmap_val_stride(map));
}

bool mb_hashmap_contains_key(const MbHashMap *map, const void *key) {
    return mb_hashmap_get(map, key) != NULL;
}

bool mb_hashmap_remove(MbHashMap *map, const void *key, void *out_val) {
    uint64_t hash;
    size_t idx = 0u;
    size_t mask;
    size_t kstride;
    size_t vstride;
    size_t next;

    if (map == NULL || map->len == 0u || (map->key_size > 0u && key == NULL)) {
        return false;
    }
    hash = mb_hashmap_hash_key(map, key);
    if (!mb_hashmap_find_slot(map, key, hash, &idx)) {
        return false;
    }

    mask = map->cap - 1u;
    kstride = mb_hashmap_key_stride(map);
    vstride = mb_hashmap_val_stride(map);

    if (out_val != NULL && map->val_size > 0u) {
        memmove(out_val, map->vals + idx * vstride, map->val_size);
    }

    /* Backward-shift deletion preserves Robin-Hood invariant with zero tombstones. */
    next = (idx + 1u) & mask;
    while (map->states[next] != 0u) {
        size_t next_home = (size_t)(map->hashes[next] & (uint64_t)mask);
        size_t next_psl = (next - next_home) & mask;
        if (next_psl == 0u) {
            break;
        }
        map->hashes[idx] = map->hashes[next];
        if (map->key_size > 0u) {
            memcpy(map->keys + idx * kstride, map->keys + next * kstride, map->key_size);
        }
        if (map->val_size > 0u) {
            memcpy(map->vals + idx * vstride, map->vals + next * vstride, map->val_size);
        }
        idx = next;
        next = (next + 1u) & mask;
    }

    map->states[idx] = 0u;
    map->len -= 1u;
    return true;
}

void mb_hashmap_clear(MbHashMap *map) {
    if (map == NULL) {
        return;
    }
    if (map->states != NULL && map->cap > 0u) {
        memset(map->states, 0, map->cap);
    }
    map->len = 0u;
}

size_t mb_hashmap_len(const MbHashMap *map) {
    return (map != NULL) ? map->len : 0u;
}

void mb_hashmap_free(MbHashMap *map, MbDropFn key_drop, MbDropFn val_drop) {
    size_t i;
    size_t kstride;
    size_t vstride;

    if (map == NULL) {
        return;
    }
    kstride = mb_hashmap_key_stride(map);
    vstride = mb_hashmap_val_stride(map);

    if (map->states != NULL && (key_drop != NULL || val_drop != NULL)) {
        for (i = 0u; i < map->cap; ++i) {
            if (map->states[i] != 0u) {
                if (key_drop != NULL && map->keys != NULL) {
                    key_drop(map->keys + i * kstride);
                }
                if (val_drop != NULL && map->vals != NULL) {
                    val_drop(map->vals + i * vstride);
                }
            }
        }
    }

    if (map->cap > 0u) {
        if (map->states != NULL) { mb_dealloc_aligned(map->states, map->cap, 1u); }
        if (map->hashes != NULL) { mb_dealloc_aligned(map->hashes, map->cap * sizeof(uint64_t), sizeof(uint64_t)); }
        if (map->keys != NULL) { mb_dealloc_aligned(map->keys, map->cap * kstride, map->key_align); }
        if (map->vals != NULL) { mb_dealloc_aligned(map->vals, map->cap * vstride, map->val_align); }
    }
    map->states = NULL;
    map->hashes = NULL;
    map->keys = NULL;
    map->vals = NULL;
    map->len = 0u;
    map->cap = 0u;
}

MbHashMapIter mb_hashmap_iter(const MbHashMap *map) {
    MbHashMapIter it;
    it.map = map;
    it.next_slot = 0u;
    return it;
}

bool mb_hashmap_iter_next(MbHashMapIter *it, const void **out_key, void **out_val) {
    size_t kstride;
    size_t vstride;
    if (it == NULL || it->map == NULL) {
        return false;
    }
    kstride = mb_hashmap_key_stride(it->map);
    vstride = mb_hashmap_val_stride(it->map);
    while (it->next_slot < it->map->cap) {
        size_t slot = it->next_slot;
        it->next_slot += 1u;
        if (it->map->states[slot] != 0u) {
            if (out_key != NULL) {
                *out_key = (kstride > 0u) ? (const void *)(it->map->keys + slot * kstride) : NULL;
            }
            if (out_val != NULL) {
                *out_val = (vstride > 0u) ? (void *)(it->map->vals + slot * vstride) : NULL;
            }
            return true;
        }
    }
    return false;
}

/* -------------------------------------------------------------------------
 * MbBTreeMap: Sorted deterministic B-Tree (minimum degree B = 8)
 * ------------------------------------------------------------------------- */

static size_t mb_btree_key_stride(const MbBTreeMap *map) {
    bool ok = false;
    size_t s = mb_std_align_up(map->key_size, map->key_align, &ok);
    return ok ? s : SIZE_MAX;
}

static size_t mb_btree_val_stride(const MbBTreeMap *map) {
    bool ok = false;
    size_t s = mb_std_align_up(map->val_size, map->val_align, &ok);
    return ok ? s : SIZE_MAX;
}

static int mb_btree_cmp(const MbBTreeMap *map, const void *a, const void *b) {
    if (map->cmp_fn != NULL) {
        return map->cmp_fn(a, b, map->ctx);
    }
    if (map->key_size == 0u) {
        return 0;
    }
    return memcmp(a, b, map->key_size);
}

static uint8_t *mb_btree_key_at(const MbBTreeMap *map, const MbBTreeNode *node, size_t idx) {
    return node->keys != NULL ? node->keys + idx * mb_btree_key_stride(map) : NULL;
}

static uint8_t *mb_btree_val_at(const MbBTreeMap *map, const MbBTreeNode *node, size_t idx) {
    return node->vals != NULL ? node->vals + idx * mb_btree_val_stride(map) : NULL;
}

static MbBTreeNode *mb_btree_node_new(const MbBTreeMap *map, bool is_leaf) {
    MbBTreeNode *node;
    size_t kstride = mb_btree_key_stride(map);
    size_t vstride = mb_btree_val_stride(map);

    if (kstride > SIZE_MAX / MB_BTREE_MAX_KEYS || vstride > SIZE_MAX / MB_BTREE_MAX_KEYS) {
        return NULL;
    }
    node = (MbBTreeNode *)mb_alloc_zeroed(sizeof(MbBTreeNode), sizeof(void *));
    if (node == NULL) {
        return NULL;
    }
    node->num_keys = 0u;
    node->is_leaf = is_leaf;

    if (kstride > 0u) {
        node->keys = (uint8_t *)mb_alloc_aligned(MB_BTREE_MAX_KEYS * kstride, map->key_align);
        if (node->keys == NULL) {
            mb_dealloc_aligned(node, sizeof(MbBTreeNode), sizeof(void *));
            return NULL;
        }
    }
    if (vstride > 0u) {
        node->vals = (uint8_t *)mb_alloc_aligned(MB_BTREE_MAX_KEYS * vstride, map->val_align);
        if (node->vals == NULL) {
            if (node->keys != NULL) {
                mb_dealloc_aligned(node->keys, MB_BTREE_MAX_KEYS * kstride, map->key_align);
            }
            mb_dealloc_aligned(node, sizeof(MbBTreeNode), sizeof(void *));
            return NULL;
        }
    }
    return node;
}

static void mb_btree_node_free_shallow(const MbBTreeMap *map, MbBTreeNode *node) {
    size_t kstride;
    size_t vstride;
    if (node == NULL) {
        return;
    }
    kstride = mb_btree_key_stride(map);
    vstride = mb_btree_val_stride(map);
    if (node->keys != NULL) {
        mb_dealloc_aligned(node->keys, MB_BTREE_MAX_KEYS * kstride, map->key_align);
    }
    if (node->vals != NULL) {
        mb_dealloc_aligned(node->vals, MB_BTREE_MAX_KEYS * vstride, map->val_align);
    }
    mb_dealloc_aligned(node, sizeof(MbBTreeNode), sizeof(void *));
}

static void mb_btree_node_free_rec(const MbBTreeMap *map,
                                   MbBTreeNode *node,
                                   MbDropFn key_drop,
                                   MbDropFn val_drop) {
    size_t i;
    if (node == NULL) {
        return;
    }
    if (!node->is_leaf) {
        for (i = 0u; i <= node->num_keys; ++i) {
            mb_btree_node_free_rec(map, node->children[i], key_drop, val_drop);
        }
    }
    if (key_drop != NULL || val_drop != NULL) {
        for (i = 0u; i < node->num_keys; ++i) {
            if (key_drop != NULL && node->keys != NULL) {
                key_drop(mb_btree_key_at(map, node, i));
            }
            if (val_drop != NULL && node->vals != NULL) {
                val_drop(mb_btree_val_at(map, node, i));
            }
        }
    }
    mb_btree_node_free_shallow(map, node);
}

static size_t mb_btree_search_node(const MbBTreeMap *map,
                                   const MbBTreeNode *node,
                                   const void *key,
                                   bool *found_out) {
    size_t lo = 0u;
    size_t hi = node->num_keys;
    *found_out = false;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2u;
        int c = mb_btree_cmp(map, key, mb_btree_key_at(map, node, mid));
        if (c == 0) {
            *found_out = true;
            return mid;
        }
        if (c < 0) {
            hi = mid;
        } else {
            lo = mid + 1u;
        }
    }
    return lo;
}

/* Keep borrowed iterator inputs pointing at their original bytes across
 * a slot move. Compare integer addresses because the input can be external. */
static const void *mb_btree_relocate(const MbBTreeMap *map, const void *input,
                                     const MbBTreeNode *from, size_t start,
                                     const MbBTreeNode *to, size_t dest) {
    size_t ks = mb_btree_key_stride(map);
    size_t vs = mb_btree_val_stride(map);
    uintptr_t k = (uintptr_t)input - (uintptr_t)from->keys;
    uintptr_t v = (uintptr_t)input - (uintptr_t)from->vals;
    if (k >= start * ks && k < from->num_keys * ks) {
        return to->keys + dest * ks + (k - start * ks);
    }
    if (v >= start * vs && v < from->num_keys * vs) {
        return to->vals + dest * vs + (v - start * vs);
    }
    return input;
}

static bool mb_btree_split_child(const MbBTreeMap *map, MbBTreeNode *parent, size_t child_idx,
                                 const void **key, const void **val) {
    MbBTreeNode *full = parent->children[child_idx];
    MbBTreeNode *right = mb_btree_node_new(map, full->is_leaf);
    size_t kstride = mb_btree_key_stride(map);
    size_t vstride = mb_btree_val_stride(map);
    size_t j;

    if (right == NULL) {
        return false;
    }

    /* Move references to the upper half first, leaving just the median
     * to follow into the parent. */
    *key = mb_btree_relocate(map, *key, full, MB_BTREE_B, right, 0u);
    *val = mb_btree_relocate(map, *val, full, MB_BTREE_B, right, 0u);
    *key = mb_btree_relocate(map, *key, full, MB_BTREE_MIN_KEYS, parent, child_idx);
    *val = mb_btree_relocate(map, *val, full, MB_BTREE_MIN_KEYS, parent, child_idx);
    right->num_keys = MB_BTREE_MIN_KEYS;
    for (j = 0u; j < MB_BTREE_MIN_KEYS; ++j) {
        if (map->key_size > 0u) {
            memcpy(right->keys + j * kstride,
                   full->keys + (j + MB_BTREE_B) * kstride,
                   map->key_size);
        }
        if (map->val_size > 0u) {
            memcpy(right->vals + j * vstride,
                   full->vals + (j + MB_BTREE_B) * vstride,
                   map->val_size);
        }
    }
    if (!full->is_leaf) {
        for (j = 0u; j < MB_BTREE_B; ++j) {
            right->children[j] = full->children[j + MB_BTREE_B];
            full->children[j + MB_BTREE_B] = NULL;
        }
    }
    full->num_keys = MB_BTREE_MIN_KEYS;

    for (j = parent->num_keys; j > child_idx; --j) {
        parent->children[j + 1u] = parent->children[j];
    }
    parent->children[child_idx + 1u] = right;

    if (parent->num_keys > child_idx) {
        size_t move_count = parent->num_keys - child_idx;
        if (kstride > 0u) {
            mb_move_bytes(parent->keys + (child_idx + 1u) * kstride,
                          parent->keys + child_idx * kstride,
                          move_count * kstride);
        }
        if (vstride > 0u) {
            mb_move_bytes(parent->vals + (child_idx + 1u) * vstride,
                          parent->vals + child_idx * vstride,
                          move_count * vstride);
        }
    }

    if (map->key_size > 0u) {
        memcpy(parent->keys + child_idx * kstride,
               full->keys + MB_BTREE_MIN_KEYS * kstride,
               map->key_size);
    }
    if (map->val_size > 0u) {
        memcpy(parent->vals + child_idx * vstride,
               full->vals + MB_BTREE_MIN_KEYS * vstride,
               map->val_size);
    }
    parent->num_keys += 1u;
    return true;
}

static bool mb_btree_insert_nonfull(const MbBTreeMap *map,
                                    MbBTreeNode *node,
                                    const void *key,
                                    const void *val) {
    size_t kstride = mb_btree_key_stride(map);
    size_t vstride = mb_btree_val_stride(map);
    bool found = false;
    size_t idx = mb_btree_search_node(map, node, key, &found);

    if (node->is_leaf || node->children[idx]->num_keys == MB_BTREE_MAX_KEYS) {
        key = mb_btree_relocate(map, key, node, idx, node, idx + 1u);
        val = mb_btree_relocate(map, val, node, idx, node, idx + 1u);
    }
    if (node->is_leaf) {
        size_t move_count = node->num_keys - idx;
        if (move_count > 0u) {
            if (kstride > 0u) {
                mb_move_bytes(node->keys + (idx + 1u) * kstride,
                              node->keys + idx * kstride,
                              move_count * kstride);
            }
            if (vstride > 0u) {
                mb_move_bytes(node->vals + (idx + 1u) * vstride,
                              node->vals + idx * vstride,
                              move_count * vstride);
            }
        }
        if (map->key_size > 0u) {
            memmove(node->keys + idx * kstride, key, map->key_size);
        }
        if (map->val_size > 0u) {
            if (val != NULL) {
                memmove(node->vals + idx * vstride, val, map->val_size);
            } else {
                memset(node->vals + idx * vstride, 0, map->val_size);
            }
        }
        node->num_keys += 1u;
        return true;
    }

    if (node->children[idx]->num_keys == MB_BTREE_MAX_KEYS) {
        if (!mb_btree_split_child(map, node, idx, &key, &val)) {
            return false;
        }
        if (mb_btree_cmp(map, key, mb_btree_key_at(map, node, idx)) > 0) {
            idx += 1u;
        }
    }
    return mb_btree_insert_nonfull(map, node->children[idx], key, val);
}

static void mb_btree_merge_children(const MbBTreeMap *map, MbBTreeNode *parent, size_t idx) {
    MbBTreeNode *left = parent->children[idx];
    MbBTreeNode *right = parent->children[idx + 1u];
    size_t kstride = mb_btree_key_stride(map);
    size_t vstride = mb_btree_val_stride(map);
    size_t i;
    size_t tail;

    /* Pull separator key/val from parent[idx] down to left[MB_BTREE_MIN_KEYS]. */
    if (map->key_size > 0u) {
        memcpy(left->keys + MB_BTREE_MIN_KEYS * kstride,
               parent->keys + idx * kstride,
               map->key_size);
    }
    if (map->val_size > 0u) {
        memcpy(left->vals + MB_BTREE_MIN_KEYS * vstride,
               parent->vals + idx * vstride,
               map->val_size);
    }

    /* Append all keys/vals from right to left. */
    for (i = 0u; i < right->num_keys; ++i) {
        if (map->key_size > 0u) {
            memcpy(left->keys + (MB_BTREE_B + i) * kstride,
                   right->keys + i * kstride,
                   map->key_size);
        }
        if (map->val_size > 0u) {
            memcpy(left->vals + (MB_BTREE_B + i) * vstride,
                   right->vals + i * vstride,
                   map->val_size);
        }
    }
    if (!left->is_leaf) {
        for (i = 0u; i <= right->num_keys; ++i) {
            left->children[MB_BTREE_B + i] = right->children[i];
        }
    }
    left->num_keys += right->num_keys + 1u;

    /* Remove separator and right child pointer from parent. */
    tail = parent->num_keys - idx - 1u;
    if (tail > 0u) {
        if (kstride > 0u) {
            mb_move_bytes(parent->keys + idx * kstride,
                          parent->keys + (idx + 1u) * kstride,
                          tail * kstride);
        }
        if (vstride > 0u) {
            mb_move_bytes(parent->vals + idx * vstride,
                          parent->vals + (idx + 1u) * vstride,
                          tail * vstride);
        }
    }
    for (i = idx + 1u; i < parent->num_keys; ++i) {
        parent->children[i] = parent->children[i + 1u];
    }
    parent->children[parent->num_keys] = NULL;
    parent->num_keys -= 1u;

    mb_btree_node_free_shallow(map, right);
}

static void mb_btree_borrow_from_prev(const MbBTreeMap *map, MbBTreeNode *parent, size_t idx) {
    MbBTreeNode *child = parent->children[idx];
    MbBTreeNode *sib = parent->children[idx - 1u];
    size_t kstride = mb_btree_key_stride(map);
    size_t vstride = mb_btree_val_stride(map);
    size_t i;

    /* Shift child's keys/vals right by 1. */
    if (child->num_keys > 0u) {
        if (kstride > 0u) {
            mb_move_bytes(child->keys + kstride, child->keys, child->num_keys * kstride);
        }
        if (vstride > 0u) {
            mb_move_bytes(child->vals + vstride, child->vals, child->num_keys * vstride);
        }
    }
    if (!child->is_leaf) {
        for (i = child->num_keys + 1u; i > 0u; --i) {
            child->children[i] = child->children[i - 1u];
        }
        child->children[0] = sib->children[sib->num_keys];
        sib->children[sib->num_keys] = NULL;
    }

    /* Move parent[idx - 1] down to child[0]. */
    if (map->key_size > 0u) {
        memcpy(child->keys, parent->keys + (idx - 1u) * kstride, map->key_size);
    }
    if (map->val_size > 0u) {
        memcpy(child->vals, parent->vals + (idx - 1u) * vstride, map->val_size);
    }

    /* Move sib[last] up to parent[idx - 1]. */
    if (map->key_size > 0u) {
        memcpy(parent->keys + (idx - 1u) * kstride,
               sib->keys + (sib->num_keys - 1u) * kstride,
               map->key_size);
    }
    if (map->val_size > 0u) {
        memcpy(parent->vals + (idx - 1u) * vstride,
               sib->vals + (sib->num_keys - 1u) * vstride,
               map->val_size);
    }

    child->num_keys += 1u;
    sib->num_keys -= 1u;
}

static void mb_btree_borrow_from_next(const MbBTreeMap *map, MbBTreeNode *parent, size_t idx) {
    MbBTreeNode *child = parent->children[idx];
    MbBTreeNode *sib = parent->children[idx + 1u];
    size_t kstride = mb_btree_key_stride(map);
    size_t vstride = mb_btree_val_stride(map);
    size_t i;

    /* Move parent[idx] down to child[child->num_keys]. */
    if (map->key_size > 0u) {
        memcpy(child->keys + child->num_keys * kstride,
               parent->keys + idx * kstride,
               map->key_size);
    }
    if (map->val_size > 0u) {
        memcpy(child->vals + child->num_keys * vstride,
               parent->vals + idx * vstride,
               map->val_size);
    }
    if (!child->is_leaf) {
        child->children[child->num_keys + 1u] = sib->children[0];
    }

    /* Move sib[0] up to parent[idx]. */
    if (map->key_size > 0u) {
        memcpy(parent->keys + idx * kstride, sib->keys, map->key_size);
    }
    if (map->val_size > 0u) {
        memcpy(parent->vals + idx * vstride, sib->vals, map->val_size);
    }

    /* Shift sib left by 1. */
    if (sib->num_keys > 1u) {
        if (kstride > 0u) {
            mb_move_bytes(sib->keys, sib->keys + kstride, (sib->num_keys - 1u) * kstride);
        }
        if (vstride > 0u) {
            mb_move_bytes(sib->vals, sib->vals + vstride, (sib->num_keys - 1u) * vstride);
        }
    }
    if (!sib->is_leaf) {
        for (i = 0u; i < sib->num_keys; ++i) {
            sib->children[i] = sib->children[i + 1u];
        }
        sib->children[sib->num_keys] = NULL;
    }

    child->num_keys += 1u;
    sib->num_keys -= 1u;
}

static bool mb_btree_delete_node(const MbBTreeMap *map,
                                 MbBTreeNode *node,
                                 const void *key,
                                 void *out_val) {
    bool found = false;
    size_t idx = mb_btree_search_node(map, node, key, &found);
    size_t kstride = mb_btree_key_stride(map);
    size_t vstride = mb_btree_val_stride(map);

    if (found) {
        if (node->is_leaf) {
            size_t tail = node->num_keys - idx - 1u;
            if (out_val != NULL && map->val_size > 0u) {
                memmove(out_val, node->vals + idx * vstride, map->val_size);
            }
            if (tail > 0u) {
                if (kstride > 0u) {
                    mb_move_bytes(node->keys + idx * kstride,
                                  node->keys + (idx + 1u) * kstride,
                                  tail * kstride);
                }
                if (vstride > 0u) {
                    mb_move_bytes(node->vals + idx * vstride,
                                  node->vals + (idx + 1u) * vstride,
                                  tail * vstride);
                }
            }
            node->num_keys -= 1u;
            return true;
        }

        /* Internal node hit: save removed value once before replacing with pred/succ. */
        if (out_val != NULL && map->val_size > 0u) {
            memmove(out_val, node->vals + idx * vstride, map->val_size);
        }

        if (node->children[idx]->num_keys >= MB_BTREE_B ||
            node->children[idx + 1u]->num_keys >= MB_BTREE_B) {
            bool pred = node->children[idx]->num_keys >= MB_BTREE_B;
            MbBTreeNode *child = node->children[pred ? idx : idx + 1u];
            MbBTreeNode *cur = child;
            uint8_t *replacement = mb_btree_key_at(map, node, idx);
            size_t src;
            while (!cur->is_leaf) {
                cur = cur->children[pred ? cur->num_keys : 0u];
            }
            src = pred ? cur->num_keys - 1u : 0u;
            mb_copy_bytes(replacement, mb_btree_key_at(map, cur, src), map->key_size);
            mb_copy_bytes(mb_btree_val_at(map, node, idx), mb_btree_val_at(map, cur, src), map->val_size);
            /* Descendant rotations cannot move this aligned parent slot. */
            return mb_btree_delete_node(map, child, replacement, NULL);
        }

        /* Both children have MB_BTREE_MIN_KEYS: merge and delete recursively. */
        mb_btree_merge_children(map, node, idx);
        return mb_btree_delete_node(map, node->children[idx], key, NULL);
    }

    if (node->is_leaf) {
        return false;
    }

    /* Ensure target child has >= MB_BTREE_B keys before descending. */
    if (node->children[idx]->num_keys == MB_BTREE_MIN_KEYS) {
        if (idx > 0u && node->children[idx - 1u]->num_keys >= MB_BTREE_B) {
            mb_btree_borrow_from_prev(map, node, idx);
        } else if (idx < node->num_keys && node->children[idx + 1u]->num_keys >= MB_BTREE_B) {
            mb_btree_borrow_from_next(map, node, idx);
        } else {
            if (idx == node->num_keys) {
                idx -= 1u;
            }
            mb_btree_merge_children(map, node, idx);
        }
    }
    return mb_btree_delete_node(map, node->children[idx], key, out_val);
}

MbBTreeMap mb_btreemap_new(size_t key_size,
                           size_t key_align,
                           size_t val_size,
                           size_t val_align,
                           MbCmpFn cmp_fn,
                           void *ctx) {
    MbBTreeMap m;
    m.root = NULL;
    m.len = 0u;
    m.key_size = key_size;
    m.key_align = (key_align == 0u) ? 1u : key_align;
    m.val_size = val_size;
    m.val_align = (val_align == 0u) ? 1u : val_align;
    m.cmp_fn = cmp_fn;
    m.ctx = ctx;
    return m;
}

void *mb_btreemap_get(const MbBTreeMap *map, const void *key) {
    const MbBTreeNode *cur;
    if (map == NULL || map->root == NULL || (map->key_size > 0u && key == NULL)) {
        return NULL;
    }
    cur = map->root;
    while (cur != NULL) {
        bool found = false;
        size_t idx = mb_btree_search_node(map, cur, key, &found);
        if (found) {
            if (map->val_size == 0u) {
                return (void *)cur;
            }
            return (void *)mb_btree_val_at(map, cur, idx);
        }
        if (cur->is_leaf) {
            return NULL;
        }
        cur = cur->children[idx];
    }
    return NULL;
}

bool mb_btreemap_contains_key(const MbBTreeMap *map, const void *key) {
    return mb_btreemap_get(map, key) != NULL;
}

bool mb_btreemap_insert(MbBTreeMap *map,
                        const void *key,
                        const void *val,
                        void *out_old_val,
                        bool *out_replaced) {
    void *existing;
    if (out_replaced != NULL) {
        *out_replaced = false;
    }
    if (map == NULL || (map->key_size > 0u && key == NULL)) {
        return false;
    }
    if (!mb_is_pow2(map->key_align) || !mb_is_pow2(map->val_align)) {
        return false;
    }

    existing = mb_btreemap_get(map, key);
    if (existing != NULL) {
        if (map->val_size > 0u &&
            !mb_map_replace_value(existing, val, out_old_val, map->val_size)) {
            return false;
        }
        if (out_replaced != NULL) {
            *out_replaced = true;
        }
        return true;
    }

    if (map->root == NULL) {
        MbBTreeNode *root = mb_btree_node_new(map, true);
        if (root == NULL) {
            return false;
        }
        if (map->key_size > 0u) {
            memcpy(root->keys, key, map->key_size);
        }
        if (map->val_size > 0u) {
            if (val != NULL) {
                memcpy(root->vals, val, map->val_size);
            } else {
                memset(root->vals, 0, map->val_size);
            }
        }
        root->num_keys = 1u;
        map->root = root;
        map->len = 1u;
        return true;
    }

    if (map->root->num_keys == MB_BTREE_MAX_KEYS) {
        MbBTreeNode *new_root = mb_btree_node_new(map, false);
        if (new_root == NULL) {
            return false;
        }
        new_root->children[0] = map->root;
        if (!mb_btree_split_child(map, new_root, 0u, &key, &val)) {
            mb_btree_node_free_shallow(map, new_root);
            return false;
        }
        map->root = new_root;
    }

    if (!mb_btree_insert_nonfull(map, map->root, key, val)) {
        return false;
    }
    map->len += 1u;
    return true;
}

bool mb_btreemap_remove(MbBTreeMap *map, const void *key, void *out_val) {
    uint8_t local[256u + 255u];
    void *heap = NULL;
    bool removed;
    if (map == NULL || map->root == NULL || (map->key_size > 0u && key == NULL)) {
        return false;
    }
    /* Borrowed keys and values can move during descent. Preserve comparator alignment. */
    if (map->key_size > 0u) {
        if (map->key_size <= 256u && map->key_align <= 256u) {
            key = memcpy(local + mb_align_offset(local, map->key_align), key, map->key_size);
        } else {
            heap = mb_alloc_aligned(map->key_size, map->key_align);
            if (heap == NULL) return false;
            key = memcpy(heap, key, map->key_size);
        }
    }
    removed = mb_btree_delete_node(map, map->root, key, out_val);
    if (heap != NULL) mb_dealloc_aligned(heap, map->key_size, map->key_align);
    /* Always shrink an emptied root (even if a top-down merge happened on a miss). */
    if (map->root->num_keys == 0u) {
        MbBTreeNode *old_root = map->root;
        if (old_root->is_leaf) {
            map->root = NULL;
        } else {
            map->root = old_root->children[0];
        }
        mb_btree_node_free_shallow(map, old_root);
    }
    if (removed) {
        map->len -= 1u;
    }
    return removed;
}

void mb_btreemap_clear(MbBTreeMap *map, MbDropFn key_drop, MbDropFn val_drop) {
    if (map == NULL) {
        return;
    }
    mb_btree_node_free_rec(map, map->root, key_drop, val_drop);
    map->root = NULL;
    map->len = 0u;
}

size_t mb_btreemap_len(const MbBTreeMap *map) {
    return (map != NULL) ? map->len : 0u;
}

void mb_btreemap_free(MbBTreeMap *map, MbDropFn key_drop, MbDropFn val_drop) {
    mb_btreemap_clear(map, key_drop, val_drop);
}

static void mb_btree_iter_push_left(MbBTreeIter *it, const MbBTreeNode *node) {
    while (node != NULL && it->depth < MB_BTREE_MAX_DEPTH) {
        it->frames[it->depth].node = node;
        it->frames[it->depth].idx = 0u;
        it->depth += 1u;
        if (node->is_leaf) {
            break;
        }
        node = node->children[0];
    }
}

MbBTreeIter mb_btreemap_iter(const MbBTreeMap *map) {
    MbBTreeIter it;
    it.map = map;
    it.depth = 0u;
    if (map != NULL && map->root != NULL) {
        mb_btree_iter_push_left(&it, map->root);
    }
    return it;
}

bool mb_btreemap_iter_next(MbBTreeIter *it, const void **out_key, void **out_val) {
    MbBTreeIterFrame *top;
    const MbBTreeNode *node;
    size_t idx;

    if (it == NULL || it->map == NULL) {
        return false;
    }
    while (it->depth > 0u) {
        top = &it->frames[it->depth - 1u];
        node = top->node;
        idx = top->idx;
        if (idx < node->num_keys) {
            if (out_key != NULL) {
                *out_key = (it->map->key_size > 0u)
                    ? (const void *)mb_btree_key_at(it->map, node, idx)
                    : NULL;
            }
            if (out_val != NULL) {
                *out_val = (it->map->val_size > 0u)
                    ? (void *)mb_btree_val_at(it->map, node, idx)
                    : NULL;
            }
            top->idx = idx + 1u;
            if (!node->is_leaf) {
                mb_btree_iter_push_left(it, node->children[top->idx]);
            }
            return true;
        }
        it->depth -= 1u;
    }
    return false;
}

/* -------------------------------------------------------------------------
 * 3. Host CLI / Filesystem / Path / IO / Env / Process Runtime
 * ------------------------------------------------------------------------- */

size_t mb_std_cpu_count(void) {
#if !MB_STD_PARALLEL
    return 1u;
#elif MBLAZE_OS_WINDOWS
    SYSTEM_INFO info;
    GetSystemInfo(&info);
    return (size_t)info.dwNumberOfProcessors;
#elif defined(_SC_NPROCESSORS_ONLN)
    long online = sysconf(_SC_NPROCESSORS_ONLN);
    return online > 0 ? (size_t)online : 0u;
#else
    return 0u;
#endif
}

#if MB_STD_PARALLEL
typedef struct MbStdWorker {
#if MBLAZE_OS_WINDOWS
    HANDLE thread;
#else
    pthread_t thread;
#endif
    void (*run)(uint8_t *);
    uint8_t *slot;
} MbStdWorker;

#if MBLAZE_OS_WINDOWS
static unsigned __stdcall mb_std_worker_start(void *ctx) {
    MbStdWorker *worker = (MbStdWorker *)ctx;
    worker->run(worker->slot);
    return 0u;
}
#else
static void *mb_std_worker_start(void *ctx) {
    MbStdWorker *worker = (MbStdWorker *)ctx;
    worker->run(worker->slot);
    return NULL;
}

static void mb_std_check_thread(int rc, const char *operation) {
    if (rc != 0) {
        (void)fprintf(stderr, "mblaze: %s failed: %s\n", operation, strerror(rc));
        /* Returning before a successful join would invalidate borrowed slots. */
        abort();
    }
}
#endif
#endif

void mb_std_run_workers(uint8_t *base, size_t count, size_t stride, void (*run)(uint8_t *)) {
    if (count == 0u) return;
    if (base == NULL || run == NULL || stride == 0u || count > SIZE_MAX / stride) {
        mb_std_panic("invalid worker slots", __FILE__, __LINE__);
    }
    if (count == 1u) {
        run(base);
        return;
    }
#if MB_STD_PARALLEL
    pthread_attr_t attr;
    if (count - 1u > SIZE_MAX / sizeof(MbStdWorker)) {
        mb_std_panic("worker allocation overflow", __FILE__, __LINE__);
    }
    MbStdWorker *workers = calloc(count - 1u, sizeof(*workers));
    if (workers == NULL) mb_std_panic("worker allocation failed", __FILE__, __LINE__);
#if MBLAZE_OS_POSIX
    pthread_attr_t attr;
    mb_std_check_thread(pthread_attr_init(&attr), "pthread_attr_init");
    /* Generated C uses large stack frames, especially with optimization off. */
    mb_std_check_thread(pthread_attr_setstacksize(&attr, 16u << 20), "pthread_attr_setstacksize");
#endif
    for (size_t i = 1u; i < count; ++i) {
        MbStdWorker *worker = &workers[i - 1u];
        worker->run = run;
        worker->slot = base + i * stride;
#if MBLAZE_OS_WINDOWS
        /* Reserve the same stack as POSIX without committing 16 MiB per worker.
         * _beginthreadex initializes the CRT for generated code. */
        worker->thread = (HANDLE)_beginthreadex(NULL, 16u << 20, mb_std_worker_start,
                                               worker, STACK_SIZE_PARAM_IS_A_RESERVATION, NULL);
        if (worker->thread == NULL) mb_std_panic("_beginthreadex failed", __FILE__, __LINE__);
#else
        mb_std_check_thread(pthread_create(&worker->thread, &attr, mb_std_worker_start, worker),
                            "pthread_create");
#endif
    }
#if MBLAZE_OS_POSIX
    mb_std_check_thread(pthread_attr_destroy(&attr), "pthread_attr_destroy");
#endif
    run(base);
    for (size_t i = 1u; i < count; ++i) {
#if MBLAZE_OS_WINDOWS
        HANDLE thread = workers[i - 1u].thread;
        if (WaitForSingleObject(thread, INFINITE) != WAIT_OBJECT_0 || !CloseHandle(thread)) {
            mb_std_panic("Windows worker join failed", __FILE__, __LINE__);
        }
#else
        mb_std_check_thread(pthread_join(workers[i - 1u].thread, NULL), "pthread_join");
#endif
    }
    free(workers);
#else
    mb_std_panic("parallel workers require Windows or pthreads and hardware atomics", __FILE__, __LINE__);
#endif
}

#if defined(__APPLE__) || defined(__linux__)
uint8_t *mb_std_jit_map(size_t len, bool code) {
    int flags = MAP_PRIVATE | MAP_ANONYMOUS;
    int prot = PROT_READ | PROT_WRITE;
    void *p;
    if (len == 0u || len > (size_t)PTRDIFF_MAX) {
        errno = EINVAL;
        return NULL;
    }
#if defined(__APPLE__)
    if (code) {
        flags |= MAP_JIT;
        prot |= PROT_EXEC;
    }
#else
    (void)code;
#endif
    do {
        p = mmap(NULL, len, prot, flags, -1, (off_t)0);
    } while (p == MAP_FAILED && errno == EINTR);
    if (p == MAP_FAILED) return NULL;
    /* The guest reserves zero for failure and stores base + len. */
    if (p == NULL || len > UINTPTR_MAX - (uintptr_t)p) {
        if (mb_std_jit_unmap((uint8_t *)p, len) == 0) errno = ENOMEM;
        return NULL;
    }
    return (uint8_t *)p;
}

int32_t mb_std_jit_unmap(uint8_t *p, size_t len) {
    int rc;
    do {
        rc = munmap(p, len);
    } while (rc != 0 && errno == EINTR);
    return rc;
}

void mb_std_jit_begin(void) {
#if defined(__APPLE__) && defined(__aarch64__)
    pthread_jit_write_protect_np(0);
#endif
}

int32_t mb_std_jit_publish(uint8_t *p, size_t len) {
#if defined(__APPLE__) && defined(__aarch64__)
    pthread_jit_write_protect_np(1);
#endif
    if (len == 0u) return 0;
    if (p == NULL || len > (size_t)PTRDIFF_MAX || len > UINTPTR_MAX - (uintptr_t)p) {
        errno = EINVAL;
        return -1;
    }
#if defined(__APPLE__) && defined(__aarch64__)
    sys_icache_invalidate(p, len);
    return 0;
#elif defined(__APPLE__)
    return 0;
#else
    int rc;
#if defined(__aarch64__)
    __builtin___clear_cache((char *)p, (char *)p + len);
#endif
    do {
        rc = mprotect(p, len, PROT_READ | PROT_EXEC);
    } while (rc != 0 && errno == EINTR);
    return rc;
#endif
}

uint8_t *mb_std_dlsym(const uint8_t *name) {
    if (name == NULL) {
        errno = EINVAL;
        return NULL;
    }
    return (uint8_t *)dlsym(RTLD_DEFAULT, (const char *)name);
}

/* The generated C prelude's Mutex stores only its payload. Serialize the
 * single host resolver even when invoked from guest-created threads. */
#if MB_STD_PARALLEL
static pthread_mutex_t mb_std_jit_mutex = PTHREAD_MUTEX_INITIALIZER;
#endif

void mb_std_jit_lock(void) {
#if MB_STD_PARALLEL
    mb_std_check_thread(pthread_mutex_lock(&mb_std_jit_mutex), "pthread_mutex_lock");
#else
    mb_std_panic("JIT requires -DMBLAZE_PTHREADS -pthread and hardware atomics", __FILE__, __LINE__);
#endif
}

void mb_std_jit_unlock(void) {
#if MB_STD_PARALLEL
    mb_std_check_thread(pthread_mutex_unlock(&mb_std_jit_mutex), "pthread_mutex_unlock");
#else
    mb_std_panic("JIT requires -DMBLAZE_PTHREADS -pthread and hardware atomics", __FILE__, __LINE__);
#endif
}

int32_t mb_std_jit_key(size_t *key, size_t ender) {
#if MB_STD_PARALLEL
    pthread_key_t native;
    void (*destructor)(void *) = NULL;
    int rc;
    if (key == NULL) return EINVAL;
    if (sizeof(native) > sizeof(*key)) return ENOTSUP;
    if (ender != 0u) {
        /* The host JIT passes the native callback representation in a usize. */
        if (sizeof(destructor) != sizeof(ender)) return ENOTSUP;
        memcpy(&destructor, &ender, sizeof(destructor));
    }
    rc = pthread_key_create(&native, destructor);
    if (rc == 0) *key = (size_t)native;
    return rc;
#else
    (void)key;
    (void)ender;
    return ENOTSUP;
#endif
}

int32_t mb_std_jit_delete(size_t key) {
#if MB_STD_PARALLEL
    if ((size_t)(pthread_key_t)key != key) return EINVAL;
    return pthread_key_delete((pthread_key_t)key);
#else
    (void)key;
    return ENOTSUP;
#endif
}

#if defined(__linux__)
size_t mb_std_jit_page_size(void) {
    long n = sysconf(_SC_PAGESIZE);
    return n > 0 ? (size_t)n : 0;
}

/* A single executable TLS slot for the thread's guest storage pointer.
 * Its signed offset is represented modulo the native address width. */
size_t mb_std_jit_root(void) {
    static __thread void *root;
    return (uintptr_t)&root - (uintptr_t)__builtin_thread_pointer();
}
#endif
#endif

void mb_std_init_args(int argc, const char *const *argv) {
    mb_os_args_init(argc, argv);
}

size_t mb_std_arg_count(void) {
    return mb_os_process_argc();
}

const char *mb_std_arg_get(size_t idx) {
    return mb_os_process_argv(idx);
}

bool mb_std_fs_read_to_vec(const char *path, uint8_t **out_buf, size_t *out_len) {
    MbOsBuf buf;
    MbOsErr err = MB_OS_OK;

    if (out_buf != NULL) { *out_buf = NULL; }
    if (out_len != NULL) { *out_len = 0u; }
    if (path == NULL || out_buf == NULL || out_len == NULL) {
        mb_std_os_err = MB_OS_ERR_INVALID;
        return false;
    }

    buf = mb_os_buf_empty();
    if (!mb_os_read_file(path, &buf, &err)) {
        mb_std_os_err = err;
        return false;
    }
    mb_std_os_err = MB_OS_OK;
    *out_buf = buf.data;
    *out_len = buf.len;
    return true;
}

void mb_std_fs_free_buf(uint8_t *buf) {
    if (buf != NULL) {
        free(buf);
    }
}

bool mb_std_fs_write_all(const char *path, const void *data, size_t len) {
    MbOsErr err = MB_OS_OK;
    bool ok = mb_os_write_file(path, data, len, &err);
    mb_std_os_err = err;
    return ok;
}

bool mb_std_fs_create_dir_all(const char *path) {
    MbOsErr err = MB_OS_OK;
    bool ok = mb_os_mkdir_all(path, 0755u, &err);
    mb_std_os_err = err;
    return ok;
}

bool mb_std_fs_exists(const char *path) {
    MbOsStat st;
    return mb_os_stat(path, &st, &mb_std_os_err) && st.exists;
}

bool mb_std_fs_is_dir(const char *path) {
    MbOsStat st;
    return mb_os_stat(path, &st, &mb_std_os_err) && st.kind == MB_OS_FILE_DIR;
}

bool mb_std_fs_is_file(const char *path) {
    MbOsStat st;
    return mb_os_stat(path, &st, &mb_std_os_err) && st.kind == MB_OS_FILE_REGULAR;
}

bool mb_std_fs_remove_file(const char *path) {
    MbOsErr err = MB_OS_OK;
    bool ok = mb_os_remove_file(path, &err);
    mb_std_os_err = err;
    return ok;
}

bool mb_std_fs_remove_dir(const char *path) {
    MbOsErr err = MB_OS_OK;
    bool ok = mb_os_rmdir(path, &err);
    mb_std_os_err = err;
    return ok;
}

static bool mb_dir_entries_push(MbDirEntries *list, const char *name, bool is_dir) {
    size_t name_len;
    char *copy;

    if (list->len == list->cap) {
        size_t new_cap;
        MbDirEntry *grown;
        if (list->cap > SIZE_MAX / sizeof(MbDirEntry) / 2u) {
            mb_std_os_err = MB_OS_ERR_NO_MEM;
            return false;
        }
        new_cap = (list->cap == 0u) ? 16u : (list->cap * 2u);
        grown = (MbDirEntry *)realloc(list->entries, new_cap * sizeof(MbDirEntry));
        if (grown == NULL) {
            mb_std_os_err = MB_OS_ERR_NO_MEM;
            return false;
        }
        list->entries = grown;
        list->cap = new_cap;
    }

    name_len = strlen(name);
    copy = (char *)malloc(name_len + 1u);
    if (copy == NULL) {
        mb_std_os_err = MB_OS_ERR_NO_MEM;
        return false;
    }
    memcpy(copy, name, name_len + 1u);
    list->entries[list->len].name = copy;
    list->entries[list->len].is_dir = is_dir;
    list->len += 1u;
    return true;
}

static int mb_dir_entry_cmp(const void *a_ptr, const void *b_ptr) {
    const MbDirEntry *a = (const MbDirEntry *)a_ptr;
    const MbDirEntry *b = (const MbDirEntry *)b_ptr;
    return strcmp(a->name, b->name);
}

void mb_std_dir_entries_free(MbDirEntries *entries) {
    size_t i;
    if (entries == NULL) {
        return;
    }
    if (entries->entries != NULL) {
        for (i = 0u; i < entries->len; ++i) {
            free(entries->entries[i].name);
        }
        free(entries->entries);
    }
    entries->entries = NULL;
    entries->len = 0u;
    entries->cap = 0u;
}

#if MBLAZE_OS_POSIX
/* Listing needs only names. Deletion requires a proven kind for every
 * entry. The caller owns the stream and even a partially filled list. */
static bool mb_std_collect_entries(DIR *dir, MbDirEntries *list, bool strict) {
    for (;;) {
        struct dirent *de;
        struct stat st;
        int rc;
        do {
            errno = 0;
            de = readdir(dir);
        } while (de == NULL && errno == EINTR);
        if (de == NULL) {
            mb_std_os_err = mb_os_errno_to_err(errno);
            return mb_std_os_err == MB_OS_OK;
        }
        if (strcmp(de->d_name, ".") == 0 || strcmp(de->d_name, "..") == 0) continue;
        do {
            rc = fstatat(dirfd(dir), de->d_name, &st, AT_SYMLINK_NOFOLLOW);
        } while (rc != 0 && errno == EINTR);
        if (rc != 0) {
            if (strict) {
                mb_std_os_err = mb_os_errno_to_err(errno);
                return false;
            }
            if (errno == ENOENT) continue;
        }
        /* is_dir is true only for a confirmed directory. */
        if (!mb_dir_entries_push(list, de->d_name, rc == 0 && S_ISDIR(st.st_mode))) {
            return false;
        }
    }
}
#endif

bool mb_std_fs_read_dir(const char *path, MbDirEntries *out_entries) {
    MbDirEntries list;
    list.entries = NULL;
    list.len = 0u;
    list.cap = 0u;

    if (out_entries != NULL) {
        *out_entries = list;
    }
    if (path == NULL || path[0] == '\0' || out_entries == NULL) {
        mb_std_os_err = MB_OS_ERR_INVALID;
        return false;
    }

#if MBLAZE_OS_POSIX
    {
        DIR *dir;
        do {
            dir = opendir(path);
        } while (dir == NULL && errno == EINTR);
        if (dir == NULL) {
            mb_std_os_err = mb_os_errno_to_err(errno);
            return false;
        }

        if (!mb_std_collect_entries(dir, &list, false)) {
            (void)closedir(dir);
            mb_std_dir_entries_free(&list);
            return false;
        }
        if (closedir(dir) != 0) {
            mb_std_os_err = mb_os_errno_to_err(errno);
            mb_std_dir_entries_free(&list);
            return false;
        }
    }
#elif MBLAZE_OS_WINDOWS
    {
        MbString pattern = mb_std_path_join(path, "*");
        WIN32_FIND_DATAA fd;
        if (pattern.ptr == NULL) return false;
        HANDLE h = FindFirstFileA(mb_string_as_cstr(&pattern), &fd);
        DWORD err = h == INVALID_HANDLE_VALUE ? GetLastError() : ERROR_SUCCESS;
        mb_string_free(&pattern);
        if (h == INVALID_HANDLE_VALUE) {
            if (err == ERROR_FILE_NOT_FOUND) {
                DWORD attrs = GetFileAttributesA(path);
                if (attrs == INVALID_FILE_ATTRIBUTES) {
                    mb_std_os_err = mb_os_winerr_to_err(GetLastError());
                    return false;
                }
                if ((attrs & FILE_ATTRIBUTE_DIRECTORY) == 0u) {
                    mb_std_os_err = MB_OS_ERR_NOT_DIR;
                    return false;
                }
                mb_std_os_err = MB_OS_OK;
                *out_entries = list;
                return true;
            }
            mb_std_os_err = mb_os_winerr_to_err(err);
            return false;
        }
        do {
            if (strcmp(fd.cFileName, ".") != 0 && strcmp(fd.cFileName, "..") != 0) {
                bool is_d = (fd.dwFileAttributes & (FILE_ATTRIBUTE_DIRECTORY |
                             FILE_ATTRIBUTE_REPARSE_POINT)) == FILE_ATTRIBUTE_DIRECTORY;
                if (!mb_dir_entries_push(&list, fd.cFileName, is_d)) {
                    (void)FindClose(h);
                    mb_std_dir_entries_free(&list);
                    return false;
                }
            }
        } while (FindNextFileA(h, &fd) != 0);
        err = GetLastError();
        if (!FindClose(h) && err == ERROR_NO_MORE_FILES) {
            mb_std_os_err = mb_os_winerr_to_err(GetLastError());
            mb_std_dir_entries_free(&list);
            return false;
        }
        if (err != ERROR_NO_MORE_FILES) {
            mb_std_dir_entries_free(&list);
            mb_std_os_err = mb_os_winerr_to_err(err);
            return false;
        }
    }
#else
    mb_std_os_err = MB_OS_ERR_UNSUPPORTED;
    return false;
#endif

    /* Sort entries lexicographically for 100% deterministic builds across machines. */
    if (list.len > 1u) {
        qsort(list.entries, list.len, sizeof(MbDirEntry), mb_dir_entry_cmp);
    }
    mb_std_os_err = MB_OS_OK;
    *out_entries = list;
    return true;
}

#if MBLAZE_OS_POSIX
/* Only the current directory and its immediate neighbour are open during
 * each step. Keep names and identities on the heap, not the C stack. */
typedef struct MbRemoveFrame {
    struct MbRemoveFrame *parent;
    const char *name; /* Owned by the parent's entries, or by the caller. */
    struct stat identity;
    MbDirEntries entries;
    size_t next;
} MbRemoveFrame;

static bool mb_std_remove_step(DIR **current, const char *name, struct stat *identity) {
    int base = *current == NULL ? AT_FDCWD : dirfd(*current);
    int fd;
    DIR *next;
    do {
        fd = openat(base, name, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC);
    } while (fd < 0 && errno == EINTR);
    if (fd < 0) {
        mb_std_os_err = mb_os_errno_to_err(errno);
        return false;
    }
    if (fstat(fd, identity) != 0 || (next = fdopendir(fd)) == NULL) {
        mb_std_os_err = mb_os_errno_to_err(errno);
        (void)close(fd);
        return false;
    }
    if (*current != NULL && closedir(*current) != 0) {
        mb_std_os_err = mb_os_errno_to_err(errno);
        *current = NULL;
        (void)closedir(next);
        return false;
    }
    *current = next;
    return true;
}

static bool mb_std_remove_tree(const char *name) {
    MbRemoveFrame *frame = NULL;
    DIR *dir = NULL;
    for (;;) {
        if (name != NULL) {
            MbRemoveFrame *child = (MbRemoveFrame *)malloc(sizeof(*child));
            if (child == NULL) {
                mb_std_os_err = MB_OS_ERR_NO_MEM;
                break;
            }
            child->parent = frame;
            child->name = name;
            child->entries = (MbDirEntries){NULL, 0u, 0u};
            child->next = 0u;
            frame = child;
            if (!mb_std_remove_step(&dir, name, &frame->identity) ||
                !mb_std_collect_entries(dir, &frame->entries, true)) break;
            name = NULL;
        }
        if (frame->next < frame->entries.len) {
            const MbDirEntry *entry = &frame->entries.entries[frame->next++];
            if (entry->is_dir) {
                name = entry->name;
            } else if (unlinkat(dirfd(dir), entry->name, 0) != 0) {
                mb_std_os_err = mb_os_errno_to_err(errno);
                break;
            }
        } else {
            MbRemoveFrame *parent = frame->parent;
            struct stat st;
            int base = AT_FDCWD;
            /* Never resume in a different parent after a concurrent move. */
            if (parent != NULL) {
                if (!mb_std_remove_step(&dir, "..", &st)) break;
                if (st.st_dev != parent->identity.st_dev || st.st_ino != parent->identity.st_ino) {
                    mb_std_os_err = MB_OS_ERR_IO;
                    break;
                }
                base = dirfd(dir);
            } else {
                int rc = closedir(dir);
                dir = NULL;
                if (rc != 0) {
                    mb_std_os_err = mb_os_errno_to_err(errno);
                    break;
                }
            }
            if (fstatat(base, frame->name, &st, AT_SYMLINK_NOFOLLOW) != 0) {
                mb_std_os_err = mb_os_errno_to_err(errno);
                break;
            }
            if (st.st_dev != frame->identity.st_dev || st.st_ino != frame->identity.st_ino) {
                mb_std_os_err = MB_OS_ERR_IO;
                break;
            }
            if (unlinkat(base, frame->name, AT_REMOVEDIR) != 0) {
                mb_std_os_err = mb_os_errno_to_err(errno);
                break;
            }
            mb_std_dir_entries_free(&frame->entries);
            free(frame);
            frame = parent;
            if (frame == NULL) {
                mb_std_os_err = MB_OS_OK;
                return true;
            }
        }
    }
    if (dir != NULL) (void)closedir(dir);
    while (frame != NULL) {
        MbRemoveFrame *parent = frame->parent;
        mb_std_dir_entries_free(&frame->entries);
        free(frame);
        frame = parent;
    }
    return false;
}
#elif MBLAZE_OS_WINDOWS
static bool mb_std_remove_windows(const char *path, bool require_directory) {
    MbDirEntries entries;
    size_t i;
    BY_HANDLE_FILE_INFORMATION info;
    /* Deny rename while walking the directory and inspect the entry itself. */
    HANDLE h = CreateFileA(path, FILE_READ_ATTRIBUTES, FILE_SHARE_READ | FILE_SHARE_WRITE,
                           NULL, OPEN_EXISTING,
                           FILE_FLAG_OPEN_REPARSE_POINT | FILE_FLAG_BACKUP_SEMANTICS, NULL);
    if (h == INVALID_HANDLE_VALUE) {
        mb_std_os_err = mb_os_winerr_to_err(GetLastError());
        return false;
    }
    if (!GetFileInformationByHandle(h, &info)) {
        mb_std_os_err = mb_os_winerr_to_err(GetLastError());
        (void)CloseHandle(h);
        return false;
    }
    if (require_directory && (info.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) == 0u) {
        mb_std_os_err = MB_OS_ERR_NOT_DIR;
        (void)CloseHandle(h);
        return false;
    }
    if ((info.dwFileAttributes & (FILE_ATTRIBUTE_DIRECTORY | FILE_ATTRIBUTE_REPARSE_POINT))
        == FILE_ATTRIBUTE_DIRECTORY) {
        if (!mb_std_fs_read_dir(path, &entries)) {
            (void)CloseHandle(h);
            return false;
        }
        for (i = 0u; i < entries.len; ++i) {
            MbString child = mb_std_path_join(path, entries.entries[i].name);
            bool ok = child.ptr != NULL && mb_std_remove_windows(child.ptr, false);
            mb_string_free(&child);
            if (!ok) {
                mb_std_dir_entries_free(&entries);
                (void)CloseHandle(h);
                return false;
            }
        }
        mb_std_dir_entries_free(&entries);
    }
    if (!CloseHandle(h)) {
        mb_std_os_err = mb_os_winerr_to_err(GetLastError());
        return false;
    }
    return (info.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) != 0u
        ? mb_std_fs_remove_dir(path) : mb_std_fs_remove_file(path);
}
#endif

bool mb_std_fs_remove_dir_all(const char *path) {
    if (path == NULL || path[0] == '\0') {
        mb_std_os_err = MB_OS_ERR_INVALID;
        return false;
    }
#if MBLAZE_OS_POSIX || MBLAZE_OS_WINDOWS
    size_t len = strlen(path);
    size_t end = len;
    size_t start;
    MbString trimmed = mb_string_new();
    bool ok;
    /* A trailing slash forces POSIX lstat to follow a final symlink. */
    while (end != 0u && (path[end - 1u] == '/' ||
           (MBLAZE_OS_WINDOWS && path[end - 1u] == '\\'))) --end;
    start = end;
    while (start != 0u && path[start - 1u] != '/' &&
           !(MBLAZE_OS_WINDOWS && path[start - 1u] == '\\')) --start;
#if MBLAZE_OS_WINDOWS
    if (start == 0u && end >= 2u && path[1] == ':') start = 2u;
    /* Reject drive roots, UNC shares and device roots before enumeration. */
    if (end >= 2u && mb_std_path_is_sep(path[0]) && mb_std_path_is_sep(path[1])) {
        size_t server = 2u;
        if (end >= 8u && strncmp(path, "\\\\?\\UNC\\", 8u) == 0) server = 8u;
        while (server < end && !mb_std_path_is_sep(path[server])) ++server;
        if (server == end || start <= server + 1u) {
            mb_std_os_err = MB_OS_ERR_INVALID;
            return false;
        }
    }
#endif
    if (end == start || (MBLAZE_OS_WINDOWS && path[end - 1u] == ':') ||
        (end - start == 1u && path[start] == '.') ||
        (end - start == 2u && path[start] == '.' && path[start + 1u] == '.')) {
        mb_std_os_err = MB_OS_ERR_INVALID;
        return false;
    }
    if (end != len) {
        if (!mb_string_push_str(&trimmed, path, end)) {
            mb_std_os_err = MB_OS_ERR_NO_MEM;
            return false;
        }
        path = trimmed.ptr;
    }
#if MBLAZE_OS_POSIX
    MbOsStat st;
    ok = mb_os_lstat(path, &st, &mb_std_os_err);
    if (ok && end != len && st.kind != MB_OS_FILE_DIR && st.kind != MB_OS_FILE_SYMLINK) {
        mb_std_os_err = MB_OS_ERR_NOT_DIR;
        ok = false;
    }
    if (ok) ok = st.kind == MB_OS_FILE_DIR ? mb_std_remove_tree(path) : mb_std_fs_remove_file(path);
#else
    ok = mb_std_remove_windows(path, end != len);
#endif
    mb_string_free(&trimmed);
    return ok;
#else
    mb_std_os_err = MB_OS_ERR_UNSUPPORTED;
    return false;
#endif
}

/* -------------------------------------------------------------------------
 * Path helpers (POSIX '/' and Windows '\\')
 * ------------------------------------------------------------------------- */

bool mb_std_path_is_sep(char ch) {
    return ch == '/' || ch == '\\';
}

static bool mb_is_ascii_alpha(char ch) {
    return (ch >= 'A' && ch <= 'Z') || (ch >= 'a' && ch <= 'z');
}

static bool mb_path_has_drive_prefix(const char *p, size_t len) {
    return len >= 2u && mb_is_ascii_alpha(p[0]) && p[1] == ':';
}

static bool mb_path_is_absolute(const char *p, size_t len) {
    if (len == 0u) {
        return false;
    }
    if (mb_std_path_is_sep(p[0])) {
        return true;
    }
    if (mb_path_has_drive_prefix(p, len) && len >= 3u && mb_std_path_is_sep(p[2])) {
        return true;
    }
    return false;
}

MbString mb_std_path_join(const char *base, const char *child) {
    size_t base_len = (base != NULL) ? strlen(base) : 0u;
    size_t child_len = (child != NULL) ? strlen(child) : 0u;
    MbString out;
    char sep = '/';
    bool has_fwd = false;
    bool has_back = false;
    bool add_sep;
    size_t i;

    if (child_len == 0u || base_len == 0u || mb_path_is_absolute(child, child_len)) {
        out = mb_string_from_cstr(child_len == 0u ? base : child);
        if ((base_len != 0u || child_len != 0u) && out.ptr == NULL) {
            mb_std_os_err = MB_OS_ERR_NO_MEM;
        }
        return out;
    }

    for (i = 0u; i < base_len; ++i) {
        if (base[i] == '/') { has_fwd = true; }
        else if (base[i] == '\\') { has_back = true; }
    }
    if (has_back && !has_fwd) {
        sep = '\\';
    }

    add_sep = !mb_std_path_is_sep(base[base_len - 1u]) &&
              !(MBLAZE_OS_WINDOWS && base_len == 2u && mb_path_has_drive_prefix(base, base_len));
    if (child_len >= SIZE_MAX - base_len ||
        (add_sep && child_len == SIZE_MAX - base_len - 1u)) {
        mb_std_os_err = MB_OS_ERR_RANGE;
        return mb_string_new();
    }
    out = mb_string_with_capacity(base_len + child_len + (add_sep ? 1u : 0u));
    if (out.ptr == NULL) {
        mb_std_os_err = MB_OS_ERR_NO_MEM;
        return out;
    }
    memcpy(out.ptr, base, base_len);
    if (add_sep) out.ptr[base_len++] = sep;
    memcpy(out.ptr + base_len, child, child_len + 1u);
    out.len = base_len + child_len;
    return out;
}

bool mb_std_path_parent(const char *path, MbString *out_parent) {
    size_t len;
    size_t end;
    size_t root_len = 0u;
    size_t sep_pos;
    bool found_sep = false;

    if (out_parent != NULL) {
        *out_parent = mb_string_new();
    }
    if (path == NULL || out_parent == NULL) {
        return false;
    }
    len = strlen(path);
    if (len == 0u) {
        return false;
    }

    if (mb_path_has_drive_prefix(path, len)) {
        /* Recognize absolute Windows paths on all hosts, but C:foo is
         * a single ordinary component on POSIX. */
        if (len >= 3u && mb_std_path_is_sep(path[2])) root_len = 3u;
#if MBLAZE_OS_WINDOWS
        else root_len = 2u;
#endif
    } else if (mb_std_path_is_sep(path[0])) {
        root_len = 1u;
#if MBLAZE_OS_WINDOWS
        if (len >= 3u && mb_std_path_is_sep(path[1])) {
            size_t server = 2u;
            if ((path[2] == '?' || path[2] == '.') && len >= 4u && mb_std_path_is_sep(path[3])) {
                server = len >= 8u && (path[4] == 'U' || path[4] == 'u') &&
                         (path[5] == 'N' || path[5] == 'n') &&
                         (path[6] == 'C' || path[6] == 'c') && mb_std_path_is_sep(path[7])
                         ? 8u : len;
            }
            if (server < len && !mb_std_path_is_sep(path[server])) {
                size_t pos = server;
                while (pos < len && !mb_std_path_is_sep(path[pos])) ++pos;
                while (pos < len && mb_std_path_is_sep(path[pos])) ++pos;
                if (pos < len) {
                    while (pos < len && !mb_std_path_is_sep(path[pos])) ++pos;
                    root_len = pos;
                }
            }
        }
#endif
    }

    /* Strip trailing separators without eating past root_len. */
    end = len;
    while (end > root_len && mb_std_path_is_sep(path[end - 1u])) {
        end -= 1u;
    }
    if (end == root_len) {
        return false;
    }

    /* Find last separator before the final component. */
    sep_pos = end;
    while (sep_pos > root_len) {
        sep_pos -= 1u;
        if (mb_std_path_is_sep(path[sep_pos])) {
            found_sep = true;
            break;
        }
    }

    if (!found_sep) {
        if (root_len > 0u) {
            return mb_string_push_str(out_parent, path, root_len);
        }
        /* Relative single-component path: parent is "" (Some("") in Rust std::path). */
        return true;
    }

    /* Collapse duplicate separators before the last component, preserving root. */
    while (sep_pos > root_len && mb_std_path_is_sep(path[sep_pos - 1u])) {
        sep_pos -= 1u;
    }
    if (sep_pos <= root_len && root_len > 0u) {
        return mb_string_push_str(out_parent, path, root_len);
    }
    return mb_string_push_str(out_parent, path, sep_pos);
}

bool mb_std_path_file_name(const char *path, MbString *out_name) {
    size_t len;
    size_t end;
    size_t start;
    size_t name_len;
    const char *name;

    if (out_name != NULL) {
        *out_name = mb_string_new();
    }
    if (path == NULL || out_name == NULL) {
        return false;
    }
    len = strlen(path);
    if (len == 0u) {
        return false;
    }

    end = len;
    while (end > 0u && mb_std_path_is_sep(path[end - 1u])) {
        end -= 1u;
    }
    if (end == 0u) {
        return false;
    }

    start = end;
    while (start > 0u && !mb_std_path_is_sep(path[start - 1u])) {
        start -= 1u;
    }
    if (start == 0u && (MBLAZE_OS_WINDOWS || end == 2u) &&
        mb_path_has_drive_prefix(path, end)) start = 2u;
    name = path + start;
    name_len = end - start;

    if (name_len == 0u) {
        return false;
    }
    if ((name_len == 1u && name[0] == '.') ||
        (name_len == 2u && name[0] == '.' && name[1] == '.')) {
        return false;
    }
    return mb_string_push_str(out_name, name, name_len);
}

bool mb_std_path_extension(const char *path, MbString *out_ext) {
    MbString fname = mb_string_new();
    size_t i;
    size_t dot_pos = 0u;
    bool found_dot = false;

    if (out_ext != NULL) {
        *out_ext = mb_string_new();
    }
    if (path == NULL || out_ext == NULL) {
        return false;
    }
    if (!mb_std_path_file_name(path, &fname)) {
        mb_string_free(&fname);
        return false;
    }

    for (i = fname.len; i > 0u; --i) {
        if (fname.ptr[i - 1u] == '.') {
            dot_pos = i - 1u;
            found_dot = true;
            break;
        }
    }
    /* Dotfiles like ".gitignore" have no extension in Rust std::path::Path. */
    if (!found_dot || dot_pos == 0u) {
        mb_string_free(&fname);
        return false;
    }

    {
        size_t ext_len = fname.len - (dot_pos + 1u);
        bool ok = mb_string_push_str(out_ext, fname.ptr + dot_pos + 1u, ext_len);
        mb_string_free(&fname);
        return ok;
    }
}

/* -------------------------------------------------------------------------
 * Standard I/O, environment, process exit
 * ------------------------------------------------------------------------- */

bool mb_std_stdout_write(const void *data, size_t len) {
    MbOsErr err = MB_OS_OK;
    bool ok = mb_os_write_stdout(data, len, &err);
    mb_std_os_err = err;
    return ok;
}

bool mb_std_stderr_write(const void *data, size_t len) {
    MbOsErr err = MB_OS_OK;
    bool ok = mb_os_write_stderr(data, len, &err);
    mb_std_os_err = err;
    return ok;
}

static bool mb_std_flush(FILE *stream) {
    errno = 0;
    if (fflush(stream) != 0) {
        mb_std_os_err = errno != 0 ? mb_os_errno_to_err(errno) : MB_OS_ERR_IO;
        return false;
    }
    mb_std_os_err = MB_OS_OK;
    return true;
}

bool mb_std_stdout_flush(void) {
    return mb_std_flush(stdout);
}

bool mb_std_stderr_flush(void) {
    return mb_std_flush(stderr);
}

bool mb_std_env_var(const char *name, MbString *out_val) {
    const char *v;
    if (out_val != NULL) {
        *out_val = mb_string_new();
    }
    if (name == NULL || name[0] == '\0' || out_val == NULL) {
        mb_std_os_err = MB_OS_ERR_INVALID;
        return false;
    }
    v = mb_os_getenv(name);
    if (v == NULL) {
        mb_std_os_err = MB_OS_ERR_NOT_FOUND;
        return false;
    }
    if (!mb_string_push_cstr(out_val, v)) {
        mb_std_os_err = MB_OS_ERR_NO_MEM;
        return false;
    }
    mb_std_os_err = MB_OS_OK;
    return true;
}

bool mb_std_env_set_var(const char *name, const char *value) {
    MbOsErr err = MB_OS_OK;
    bool ok = mb_os_setenv(name, value, true, &err);
    mb_std_os_err = err;
    return ok;
}

bool mb_std_env_remove_var(const char *name) {
    MbOsErr err = MB_OS_OK;
    bool ok = mb_os_unsetenv(name, &err);
    mb_std_os_err = err;
    return ok;
}

void mb_std_exit(int code) {
    exit(code);
}
