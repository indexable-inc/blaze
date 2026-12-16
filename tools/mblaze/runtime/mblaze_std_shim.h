#ifndef MBLAZE_STD_SHIM_H
#define MBLAZE_STD_SHIM_H

/*
 * mblaze_std_shim.h — Link-time ISO C99 standard runtime for mblaze.
 *
 * Provides the alloc:: / std:: / core::cell / blaze-sys runtime primitives
 * required to link and execute `crates/blaze-bootstrap` and its workspace:
 *   1. Heap & Arena Allocator Runtime:
 *      - Alignment-respecting allocator (up to 4096B+ in pure ISO C99)
 *      - MbGlobalAlloc, MbBumpAlloc arena extensions, MbBox
 *      - Generic growable MbVec (ZST & over-aligned safe, overflow-guarded)
 *      - UTF-8 validated MbString (NUL-terminated for C interop, fmt append)
 *      - Atomic reference-counted MbArc with destructor callback
 *      - Runtime borrow-checked MbRefCell (panic on aliasing violation)
 *   2. Deterministic Generic Containers:
 *      - Open-addressed Robin-Hood MbHashMap (explicit SipHash-2-4 / FNV-1a
 *        seed — zero randomized hashing for bit-for-bit deterministic builds)
 *      - Sorted deterministic MbBTreeMap (B = 8, O(log N) lookup/insert/delete,
 *        zero-alloc in-order iterator)
 *   3. Host CLI / Filesystem / Path / Env / IO / Process Runtime:
 *      - Process-wide CLI args (mb_std_init_args / count / get)
 *      - Filesystem helpers including lexicographically sorted read_dir
 *      - Cross-platform POSIX ('/') and Windows ('\\') path manipulation
 *      - stdout/stderr write, env vars, process exit, panic hook
 *
 * Co-includable with mblaze_os_shim.h, mblaze_rt.h, mblaze_core.h,
 * mblaze_intrinsics.h, and mblaze_atomics.h with zero duplicate symbols.
 */

#if !defined(_WIN32)
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#if defined(__APPLE__) && !defined(_DARWIN_C_SOURCE)
#define _DARWIN_C_SOURCE 1
#endif
#endif

#include <stdarg.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "mblaze_os_shim.h"
#include "mblaze_rt.h"
#include "mblaze_atomics.h"

#ifdef __cplusplus
extern "C" {
#endif

/* -------------------------------------------------------------------------
 * Common callbacks & panic hook
 * ------------------------------------------------------------------------- */

typedef void (*MbDropFn)(void *ptr);
typedef uint64_t (*MbHashFn)(const void *key, uint64_t seed0, uint64_t seed1, void *ctx);
typedef bool (*MbEqFn)(const void *a, const void *b, void *ctx);
typedef void (*MbStdPanicHook)(const char *msg, const char *file, uint32_t line, void *ctx);

typedef struct MbStdRuntimeState {
    MbStdPanicHook panic_hook;
    void *panic_hook_ctx;
    MbOsErr last_os_err;
    MbAtomicUsize live_alloc_count;
    MbAtomicUsize live_alloc_bytes;
} MbStdRuntimeState;

#ifdef MBLAZE_SHARDED
extern MbStdRuntimeState mb_std_state;
#define MBLAZE_DEFINE_STD_STATE MbStdRuntimeState mb_std_state;
#endif

void mb_std_set_panic_hook(MbStdPanicHook hook, void *ctx);
void mb_std_panic(const char *msg, const char *file, uint32_t line);
MbOsErr mb_std_last_os_err(void);

/* -------------------------------------------------------------------------
 * 1. Alignment-respecting Heap Allocator & MbGlobalAlloc
 * ------------------------------------------------------------------------- */

void *mb_alloc_aligned(size_t size, size_t align);
void *mb_alloc_zeroed(size_t size, size_t align);
void *mb_realloc_aligned(void *ptr, size_t old_size, size_t align, size_t new_size);
void mb_dealloc_aligned(void *ptr, size_t size, size_t align);

size_t mb_global_alloc_live_count(void);
size_t mb_global_alloc_live_bytes(void);

typedef struct MbGlobalAlloc {
    uint8_t _unused;
} MbGlobalAlloc;

MbGlobalAlloc mb_global_alloc_new(void);
void *mb_global_alloc(MbGlobalAlloc *self, MbLayout layout);
void *mb_global_alloc_zeroed(MbGlobalAlloc *self, MbLayout layout);
void *mb_global_realloc(MbGlobalAlloc *self, void *ptr, MbLayout old_layout, size_t new_size);
void mb_global_dealloc(MbGlobalAlloc *self, void *ptr, MbLayout layout);

/* -------------------------------------------------------------------------
 * MbBumpAlloc arena runtime extensions (struct defined in mblaze_rt.h)
 * ------------------------------------------------------------------------- */

MbBumpAlloc mb_bump_with_capacity(size_t cap);
void *mb_bump_alloc_aligned(MbBumpAlloc *self, size_t size, size_t align);
void *mb_bump_alloc_zeroed(MbBumpAlloc *self, size_t size, size_t align);
void mb_bump_reset(MbBumpAlloc *self);
size_t mb_bump_remaining(const MbBumpAlloc *self);
void mb_bump_free(MbBumpAlloc *self);

/* -------------------------------------------------------------------------
 * MbBox: owned heap allocation
 * ------------------------------------------------------------------------- */

typedef struct MbBox {
    void *ptr;
    size_t size;
    size_t align;
} MbBox;

MbBox mb_box_new(const void *init_val, size_t size, size_t align);
void *mb_box_as_ptr(const MbBox *box);
void *mb_box_into_raw(MbBox *box);
void mb_box_free(MbBox *box, MbDropFn drop_fn);

/* -------------------------------------------------------------------------
 * MbVec: generic growable vector (deterministic geometric growth)
 * ------------------------------------------------------------------------- */

typedef struct MbVec {
    uint8_t *ptr;
    size_t len;
    size_t cap;
    size_t elem_size;
    size_t elem_align;
} MbVec;

MbVec mb_vec_new(size_t elem_size, size_t elem_align);
MbVec mb_vec_with_capacity(size_t elem_size, size_t elem_align, size_t cap);
bool mb_vec_reserve(MbVec *vec, size_t additional);
bool mb_vec_reserve_exact(MbVec *vec, size_t additional);
bool mb_vec_push(MbVec *vec, const void *elem);
bool mb_vec_pop(MbVec *vec, void *out_elem);
bool mb_vec_resize(MbVec *vec, size_t new_len, const void *fill_elem);
bool mb_vec_extend_from_slice(MbVec *vec, const void *src, size_t count);
void mb_vec_clear(MbVec *vec);
void mb_vec_truncate(MbVec *vec, size_t new_len);
bool mb_vec_swap_remove(MbVec *vec, size_t idx, void *out_elem);
bool mb_vec_remove(MbVec *vec, size_t idx, void *out_elem);
bool mb_vec_insert(MbVec *vec, size_t idx, const void *elem);
const void *mb_vec_get(const MbVec *vec, size_t idx);
void *mb_vec_get_mut(MbVec *vec, size_t idx);
size_t mb_vec_len(const MbVec *vec);
size_t mb_vec_cap(const MbVec *vec);
bool mb_vec_is_empty(const MbVec *vec);
bool mb_vec_shrink_to_fit(MbVec *vec);
void mb_vec_free(MbVec *vec);
void mb_vec_free_with_drop(MbVec *vec, MbDropFn drop_fn);

/* -------------------------------------------------------------------------
 * MbString: owned UTF-8 string (always NUL-terminated when allocated)
 * ------------------------------------------------------------------------- */

#if !defined(MBLAZE_CORE_H) && !defined(MBLAZE_MBSTRING_DEFINED)
#define MBLAZE_MBSTRING_DEFINED 1
typedef struct MbString {
    char *ptr;
    size_t len;
    size_t cap;
} MbString;
#elif !defined(MBLAZE_MBSTRING_DEFINED)
#define MBLAZE_MBSTRING_DEFINED 1
#endif

bool mb_utf8_is_valid(const uint8_t *bytes, size_t len);
size_t mb_utf8_encode_char(uint32_t codepoint, uint8_t out_buf[4]);

MbString mb_string_new(void);
MbString mb_string_with_capacity(size_t cap);
bool mb_string_from_utf8(const uint8_t *bytes, size_t len, MbString *out);
MbString mb_string_from_cstr(const char *cstr);
MbString mb_string_clone(const MbString *str);
bool mb_string_reserve(MbString *str, size_t additional);
bool mb_string_push_str(MbString *str, const char *slice, size_t len);
bool mb_string_push_cstr(MbString *str, const char *cstr);
bool mb_string_push_char(MbString *str, uint32_t codepoint);
bool mb_string_push_fmt(MbString *str, const char *fmt, ...);
void mb_string_clear(MbString *str);
void mb_string_truncate(MbString *str, size_t new_len);
const char *mb_string_as_cstr(const MbString *str);
MbStr mb_string_as_str(const MbString *str);
MbStrSlice mb_string_as_str_slice(const MbString *str);
MbSliceConst_u8 mb_string_as_bytes(const MbString *str);
void mb_string_free(MbString *str);

/* -------------------------------------------------------------------------
 * MbArc: atomic reference-counted smart pointer with destructor callback
 * ------------------------------------------------------------------------- */

typedef struct MbArcInner {
    MbAtomicUsize strong;
    size_t payload_offset;
    size_t payload_size;
    size_t total_size;
    size_t total_align;
    MbDropFn drop_fn;
} MbArcInner;

typedef struct MbArc {
    MbArcInner *inner;
} MbArc;

MbArc mb_arc_new(const void *init_val, size_t size, size_t align, MbDropFn drop_fn);
MbArc mb_arc_clone(const MbArc *arc);
void mb_arc_drop(MbArc *arc);
const void *mb_arc_deref(const MbArc *arc);
void *mb_arc_get_mut(MbArc *arc);
size_t mb_arc_strong_count(const MbArc *arc);
bool mb_arc_ptr_eq(const MbArc *a, const MbArc *b);

/* -------------------------------------------------------------------------
 * MbRefCell: runtime borrow-checked interior mutability (core::cell::RefCell)
 * ------------------------------------------------------------------------- */

typedef struct MbRefCell {
    ptrdiff_t borrow_state; /* 0 = unused, >0 = shared refs, -1 = mut ref */
    void *value_ptr;
    size_t value_size;
    size_t value_align;
    bool owns_value;
    MbDropFn drop_fn;
} MbRefCell;

typedef struct MbRef {
    MbRefCell *cell;
    const void *ptr;
} MbRef;

typedef struct MbRefMut {
    MbRefCell *cell;
    void *ptr;
} MbRefMut;

MbRefCell mb_refcell_new(const void *init_val, size_t size, size_t align, MbDropFn drop_fn);
MbRefCell mb_refcell_from_storage(void *storage_ptr, size_t size, size_t align);
bool mb_refcell_try_borrow(MbRefCell *cell, MbRef *out_ref);
MbRef mb_refcell_borrow(MbRefCell *cell);
void mb_ref_drop(MbRef *ref_guard);
bool mb_refcell_try_borrow_mut(MbRefCell *cell, MbRefMut *out_ref_mut);
MbRefMut mb_refcell_borrow_mut(MbRefCell *cell);
void mb_ref_mut_drop(MbRefMut *ref_mut_guard);
ptrdiff_t mb_refcell_borrow_state(const MbRefCell *cell);
void *mb_refcell_get_mut(MbRefCell *cell);
void mb_refcell_free(MbRefCell *cell);

/* -------------------------------------------------------------------------
 * 2. Deterministic Hashing & Generic Containers (MbHashMap, MbBTreeMap)
 * ------------------------------------------------------------------------- */

#define MB_HASH_DEFAULT_SEED0 UINT64_C(0x736f6d6570736575)
#define MB_HASH_DEFAULT_SEED1 UINT64_C(0x646f72616e646f6d)

uint64_t mb_hash_fnv1a_64(const void *data, size_t len, uint64_t seed);
uint64_t mb_hash_siphash24(const void *data, size_t len, uint64_t k0, uint64_t k1);

/* Convenience hash / eq / cmp helpers for common key types */
uint64_t mb_hash_cstr(const void *key_ptr, uint64_t seed0, uint64_t seed1, void *ctx);
bool mb_eq_cstr(const void *a_ptr, const void *b_ptr, void *ctx);
int mb_cmp_u64(const void *a_ptr, const void *b_ptr, void *ctx);
int mb_cmp_i64(const void *a_ptr, const void *b_ptr, void *ctx);
int mb_cmp_cstr(const void *a_ptr, const void *b_ptr, void *ctx);

/* Open-addressed Robin-Hood MbHashMap (backward-shift deletion, zero tombstones) */
typedef struct MbHashMap {
    uint8_t *states; /* 0 = empty, 1 = occupied */
    uint64_t *hashes;
    uint8_t *keys;
    uint8_t *vals;
    size_t len;
    size_t cap;
    size_t key_size;
    size_t key_align;
    size_t val_size;
    size_t val_align;
    uint64_t seed0;
    uint64_t seed1;
    MbHashFn hash_fn;
    MbEqFn eq_fn;
    void *ctx;
} MbHashMap;

typedef struct MbHashMapIter {
    const MbHashMap *map;
    size_t next_slot;
} MbHashMapIter;

MbHashMap mb_hashmap_new(size_t key_size,
                         size_t key_align,
                         size_t val_size,
                         size_t val_align,
                         MbHashFn hash_fn,
                         MbEqFn eq_fn,
                         void *ctx);
MbHashMap mb_hashmap_with_seed(size_t key_size,
                               size_t key_align,
                               size_t val_size,
                               size_t val_align,
                               uint64_t seed0,
                               uint64_t seed1,
                               MbHashFn hash_fn,
                               MbEqFn eq_fn,
                               void *ctx);
bool mb_hashmap_reserve(MbHashMap *map, size_t additional);
bool mb_hashmap_insert(MbHashMap *map,
                       const void *key,
                       const void *val,
                       void *out_old_val,
                       bool *out_replaced);
void *mb_hashmap_get(const MbHashMap *map, const void *key);
bool mb_hashmap_contains_key(const MbHashMap *map, const void *key);
bool mb_hashmap_remove(MbHashMap *map, const void *key, void *out_val);
void mb_hashmap_clear(MbHashMap *map);
size_t mb_hashmap_len(const MbHashMap *map);
void mb_hashmap_free(MbHashMap *map, MbDropFn key_drop, MbDropFn val_drop);

MbHashMapIter mb_hashmap_iter(const MbHashMap *map);
bool mb_hashmap_iter_next(MbHashMapIter *it, const void **out_key, void **out_val);

/* Sorted deterministic MbBTreeMap (minimum degree B = 8, O(log N) ops) */
#define MB_BTREE_B 8u
#define MB_BTREE_MIN_KEYS (MB_BTREE_B - 1u)
#define MB_BTREE_MAX_KEYS (2u * MB_BTREE_B - 1u)
#define MB_BTREE_MAX_CHILDREN (2u * MB_BTREE_B)
#define MB_BTREE_MAX_DEPTH 48u

typedef struct MbBTreeNode {
    size_t num_keys;
    bool is_leaf;
    struct MbBTreeNode *children[MB_BTREE_MAX_CHILDREN];
    uint8_t *keys;
    uint8_t *vals;
} MbBTreeNode;

typedef struct MbBTreeMap {
    MbBTreeNode *root;
    size_t len;
    size_t key_size;
    size_t key_align;
    size_t val_size;
    size_t val_align;
    MbCmpFn cmp_fn;
    void *ctx;
} MbBTreeMap;

typedef struct MbBTreeIterFrame {
    const MbBTreeNode *node;
    size_t idx;
} MbBTreeIterFrame;

typedef struct MbBTreeIter {
    const MbBTreeMap *map;
    MbBTreeIterFrame frames[MB_BTREE_MAX_DEPTH];
    size_t depth;
} MbBTreeIter;

MbBTreeMap mb_btreemap_new(size_t key_size,
                           size_t key_align,
                           size_t val_size,
                           size_t val_align,
                           MbCmpFn cmp_fn,
                           void *ctx);
bool mb_btreemap_insert(MbBTreeMap *map,
                        const void *key,
                        const void *val,
                        void *out_old_val,
                        bool *out_replaced);
void *mb_btreemap_get(const MbBTreeMap *map, const void *key);
bool mb_btreemap_contains_key(const MbBTreeMap *map, const void *key);
bool mb_btreemap_remove(MbBTreeMap *map, const void *key, void *out_val);
void mb_btreemap_clear(MbBTreeMap *map, MbDropFn key_drop, MbDropFn val_drop);
size_t mb_btreemap_len(const MbBTreeMap *map);
void mb_btreemap_free(MbBTreeMap *map, MbDropFn key_drop, MbDropFn val_drop);

MbBTreeIter mb_btreemap_iter(const MbBTreeMap *map);
bool mb_btreemap_iter_next(MbBTreeIter *it, const void **out_key, void **out_val);

/* -------------------------------------------------------------------------
 * 3. Host CLI / Filesystem / Path / IO / Env / Process Runtime
 * ------------------------------------------------------------------------- */

/* CLI arguments (shared process-wide across linked translation units) */
void mb_std_init_args(int argc, const char *const *argv);
size_t mb_std_arg_count(void);
const char *mb_std_arg_get(size_t idx);

/* One for serial builds. Parallel builds report online processors or zero if unknown. */
size_t mb_std_cpu_count(void);

/* Borrow count disjoint stride-byte slots through the last join. Each callback
 * owns its slot. Keep process-wide host state (args, filesystem, panic hook)
 * on the caller outside this scope. */
void mb_std_run_workers(uint8_t *base, size_t count, size_t stride, void (*run)(uint8_t *));

#if defined(__APPLE__) || defined(__linux__)
/* Stage-0 host JIT. Use begin/publish around each code write. Except on
 * Apple Silicon, publish consumes whole, previously unpublished pages. */
uint8_t *mb_std_jit_map(size_t len, bool code);
int32_t mb_std_jit_unmap(uint8_t *p, size_t len);
void mb_std_jit_begin(void);
int32_t mb_std_jit_publish(uint8_t *p, size_t len);
uint8_t *mb_std_dlsym(const uint8_t *name);
void mb_std_jit_lock(void);
void mb_std_jit_unlock(void);
int32_t mb_std_jit_key(size_t *key, size_t ender);
int32_t mb_std_jit_delete(size_t key);
#if defined(__linux__)
size_t mb_std_jit_page_size(void);
size_t mb_std_jit_root(void);
#endif
#endif

/* Filesystem */
typedef struct MbDirEntry {
    char *name;
    bool is_dir;
} MbDirEntry;

typedef struct MbDirEntries {
    MbDirEntry *entries;
    size_t len;
    size_t cap;
} MbDirEntries;

bool mb_std_fs_read_to_vec(const char *path, uint8_t **out_buf, size_t *out_len);
void mb_std_fs_free_buf(uint8_t *buf);
bool mb_std_fs_write_all(const char *path, const void *data, size_t len);
bool mb_std_fs_create_dir_all(const char *path);
bool mb_std_fs_exists(const char *path);
bool mb_std_fs_is_dir(const char *path);
bool mb_std_fs_is_file(const char *path);
bool mb_std_fs_remove_file(const char *path);
bool mb_std_fs_remove_dir(const char *path);
bool mb_std_fs_remove_dir_all(const char *path);
bool mb_std_fs_read_dir(const char *path, MbDirEntries *out_entries);
void mb_std_dir_entries_free(MbDirEntries *entries);

/* Path manipulation (supports both POSIX '/' and Windows '\\') */
bool mb_std_path_is_sep(char ch);
MbString mb_std_path_join(const char *base, const char *child);
bool mb_std_path_parent(const char *path, MbString *out_parent);
bool mb_std_path_file_name(const char *path, MbString *out_name);
bool mb_std_path_extension(const char *path, MbString *out_ext);

/* Standard I/O, environment, process exit */
bool mb_std_stdout_write(const void *data, size_t len);
bool mb_std_stderr_write(const void *data, size_t len);
bool mb_std_stdout_flush(void);
bool mb_std_stderr_flush(void);
bool mb_std_env_var(const char *name, MbString *out_val);
bool mb_std_env_set_var(const char *name, const char *value);
bool mb_std_env_remove_var(const char *name);
void mb_std_exit(int code);

#ifdef __cplusplus
}
#endif

#endif /* MBLAZE_STD_SHIM_H */
