#ifndef MBLAZE_CORE_PRELUDE_H
#define MBLAZE_CORE_PRELUDE_H

/*
 * mblaze ISO C99 core:: / alloc:: Prelude & Built-in Method Registry
 *
 * Standalone, zero-allocation, read-only lookup tables covering the canonical
 * Rust core:: and alloc:: types (Rank #6), traits + associated types (Rank #7),
 * and inherent/trait built-in methods + C99 lowering specs (Rank #5) needed
 * across the blaze-bootstrap dependency graph.
 *
 * Design guarantees:
 *   - Strict ISO C99 (-std=c99 -Wall -Wextra -Werror -Wpedantic -Wconversion
 *     -Wsign-conversion -Wshadow -Wstrict-prototypes), zero ULL literals.
 *   - Zero dynamic allocation, zero mutable global state, zero external link
 *     dependencies beyond the C99 standard library.
 *   - C99 ABI types and emitted helper expressions align directly with
 *     tools/mblaze/runtime/mblaze_core.h, mblaze_intrinsics.h, and
 *     mblaze_atomics.h.
 */

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* -------------------------------------------------------------------------
 * Shared constants & crate visibility masks
 * ------------------------------------------------------------------------- */

#define MB_CORE_MAX_SUPERTRAITS   4u
#define MB_CORE_MAX_ASSOC_TYPES   4u
#define MB_CORE_MAX_TRAIT_METHODS 8u

#define MB_CRATE_MASK_CORE        0x01u
#define MB_CRATE_MASK_ALLOC       0x02u
#define MB_CRATE_MASK_STD         0x04u

/* -------------------------------------------------------------------------
 * Path normalization
 * ------------------------------------------------------------------------- */

typedef enum MbCoreCrateKind {
    MB_CORE_CRATE_NONE = 0,
    MB_CRATE_CORE,
    MB_CRATE_ALLOC,
    MB_CRATE_STD
} MbCoreCrateKind;

/* Standalone spelling. export_graph.h reserves it for an invalid crate ID. */
#ifndef MB_CRATE_NONE
#define MB_CRATE_NONE MB_CORE_CRATE_NONE
#endif

typedef struct MbCorePathParts {
    MbCoreCrateKind crate_kind;
    const char *module_ptr;
    size_t module_len;
    const char *item_ptr;
    size_t item_len;
    bool has_generics;
    bool is_prelude_path;
} MbCorePathParts;

/*
 * Parse and normalize a Rust item path such as:
 *   "Option", "Ordering", "core::cmp::Ordering", "::core::num::NonZeroU32",
 *   "core::ptr::NonNull<u8>", "alloc::borrow::Cow<'_, str>",
 *   "std::sync::atomic::AtomicUsize", "fmt::Error", "std::prelude::v1::Vec".
 *
 * Returns true on valid syntax (filling `out` with non-owning slices into
 * `path`), or false on NULL, empty, or malformed paths (e.g. empty segments,
 * unbalanced generics).
 */
bool mb_core_parse_path(const char *path, MbCorePathParts *out);

/* Decimal digits of a core::f32::consts or core::f64::consts value. */
const char *mb_core_float_const_literal(const char *name, size_t len);

/* -------------------------------------------------------------------------
 * Receiver families (Rank #5)
 * ------------------------------------------------------------------------- */

typedef enum MbCoreRecvKind {
    MB_RECV_NONE = 0,
    MB_RECV_SLICE,
    MB_RECV_MUT_SLICE,
    MB_RECV_STR,
    MB_RECV_ITER,
    MB_RECV_OPTION,
    MB_RECV_RESULT,
    MB_RECV_INT,
    MB_RECV_FLOAT,
    MB_RECV_CHAR,
    MB_RECV_PTR,
    MB_RECV_NON_NULL,
    MB_RECV_NON_ZERO,
    MB_RECV_ATOMIC,
    MB_RECV_CELL,
    MB_RECV_MANUALLY_DROP,
    MB_RECV_MAYBE_UNINIT,
    MB_RECV_LAYOUT,
    MB_RECV_STRING,
    MB_RECV_ONCE_CELL,
    MB_RECV_LOCAL_KEY,
    MB_RECV_LOCATION,
    MB_RECV_IPV4_ADDR,
    MB_RECV_COUNT
} MbCoreRecvKind;

const char *mb_core_recv_kind_name(MbCoreRecvKind recv);

/* -------------------------------------------------------------------------
 * Rank #6: Canonical core::* / alloc::* Built-in Type Registry
 * ------------------------------------------------------------------------- */

typedef enum MbCoreAbiKind {
    MB_ABI_TAGGED_UNION = 0,
    MB_ABI_TRANSPARENT_WRAPPER,
    MB_ABI_ZST,
    MB_ABI_ENUM_I32,
    MB_ABI_STRUCT,
    MB_ABI_PTR,
    MB_ABI_FAT_PTR,
    MB_ABI_ATOMIC,
    MB_ABI_SIMD,
    MB_ABI_NEVER,
    MB_ABI_TRAIT_OBJ
} MbCoreAbiKind;

const char *mb_core_abi_kind_name(MbCoreAbiKind abi);

typedef enum MbCoreTypeId {
    MB_CORE_TY_OPTION = 0,
    MB_CORE_TY_RESULT,
    MB_CORE_TY_NON_NULL,
    MB_CORE_TY_PHANTOM_DATA,
    MB_CORE_TY_MANUALLY_DROP,
    MB_CORE_TY_MAYBE_UNINIT,
    MB_CORE_TY_UNSAFE_CELL,
    MB_CORE_TY_CELL,
    MB_CORE_TY_REF_CELL,
    MB_CORE_TY_PIN,
    MB_CORE_TY_ORDERING,
    MB_CORE_TY_LAYOUT,
    MB_CORE_TY_ALLOC_ERROR,
    MB_CORE_TY_ALLOCATOR,
    MB_CORE_TY_GLOBAL,
    MB_CORE_TY_FORMATTER,
    MB_CORE_TY_ARGUMENTS,
    MB_CORE_TY_FMT_ERROR,
    MB_CORE_TY_COW,
    MB_CORE_TY_ARC,
    MB_CORE_TY_BOX,
    MB_CORE_TY_VEC,
    MB_CORE_TY_STRING,
    MB_CORE_TY_RANGE,
    MB_CORE_TY_RANGE_INCLUSIVE,
    MB_CORE_TY_RANGE_FROM,
    MB_CORE_TY_RANGE_TO,
    MB_CORE_TY_RANGE_TO_INCLUSIVE,
    MB_CORE_TY_RANGE_FULL,
    MB_CORE_TY_SIMD,
    MB_CORE_TY_SIMD_MASK,
    MB_CORE_TY_CONTROL_FLOW,
    MB_CORE_TY_DURATION,
    MB_CORE_TY_INFALLIBLE,
    MB_CORE_TY_NON_ZERO_U8,
    MB_CORE_TY_NON_ZERO_U16,
    MB_CORE_TY_NON_ZERO_U32,
    MB_CORE_TY_NON_ZERO_U64,
    MB_CORE_TY_NON_ZERO_U128,
    MB_CORE_TY_NON_ZERO_USIZE,
    MB_CORE_TY_NON_ZERO_I8,
    MB_CORE_TY_NON_ZERO_I16,
    MB_CORE_TY_NON_ZERO_I32,
    MB_CORE_TY_NON_ZERO_I64,
    MB_CORE_TY_NON_ZERO_I128,
    MB_CORE_TY_NON_ZERO_ISIZE,
    MB_CORE_TY_NON_ZERO,
    MB_CORE_TY_ATOMIC_BOOL,
    MB_CORE_TY_ATOMIC_U8,
    MB_CORE_TY_ATOMIC_U16,
    MB_CORE_TY_ATOMIC_U32,
    MB_CORE_TY_ATOMIC_U64,
    MB_CORE_TY_ATOMIC_USIZE,
    MB_CORE_TY_ATOMIC_I8,
    MB_CORE_TY_ATOMIC_I16,
    MB_CORE_TY_ATOMIC_I32,
    MB_CORE_TY_ATOMIC_I64,
    MB_CORE_TY_ATOMIC_ISIZE,
    MB_CORE_TY_ATOMIC_PTR,
    MB_CORE_TY_SPLIT_ASCII_WHITESPACE,
    MB_CORE_TY_SPLIT,
    MB_CORE_TY_ONCE_CELL,
    MB_CORE_TY_IPV4_ADDR,
    MB_CORE_TY_LOCAL_KEY,
    MB_CORE_TY_ACCESS_ERROR,
    MB_CORE_TY_LOCATION,
    MB_CORE_TY_IPV6_ADDR,
    MB_CORE_TY_ADDR_PARSE_ERROR,
    MB_CORE_TY_TRY_RESERVE_ERROR,
    MB_CORE_TY_COUNT
} MbCoreTypeId;

typedef struct MbCoreTypeInfo {
    MbCoreTypeId id;
    const char *name;
    const char *canonical_path;
    const char *module_path;
    const char *alt_module_path;
    uint32_t crate_mask;
    bool in_prelude;
    uint8_t type_param_count;
    uint8_t const_param_count;
    uint8_t lifetime_param_count;
    MbCoreAbiKind abi_kind;
    const char *c99_type;
    uint32_t known_size;
    uint32_t known_align;
    bool is_zst;
    bool is_repr_transparent;
    bool has_nonzero_niche;
    bool is_copy_default;
    MbCoreRecvKind default_recv;
} MbCoreTypeInfo;

const MbCoreTypeInfo *mb_core_lookup_type(const char *path);
const MbCoreTypeInfo *mb_core_type_by_id(MbCoreTypeId id);
size_t mb_core_type_count(void);
const MbCoreTypeInfo *mb_core_type_at(size_t index);

/* -------------------------------------------------------------------------
 * Rank #7: Canonical core::* Built-in Trait Registry
 * ------------------------------------------------------------------------- */

typedef enum MbCoreTraitId {
    MB_CORE_TR_COPY = 0,
    MB_CORE_TR_CLONE,
    MB_CORE_TR_DEBUG,
    MB_CORE_TR_DISPLAY,
    MB_CORE_TR_LOWER_HEX,
    MB_CORE_TR_UPPER_HEX,
    MB_CORE_TR_BINARY,
    MB_CORE_TR_OCTAL,
    MB_CORE_TR_POINTER,
    MB_CORE_TR_DEFAULT,
    MB_CORE_TR_DROP,
    MB_CORE_TR_SIZED,
    MB_CORE_TR_SEND,
    MB_CORE_TR_SYNC,
    MB_CORE_TR_UNPIN,
    MB_CORE_TR_PARTIAL_EQ,
    MB_CORE_TR_EQ,
    MB_CORE_TR_PARTIAL_ORD,
    MB_CORE_TR_ORD,
    MB_CORE_TR_HASH,
    MB_CORE_TR_HASHER,
    MB_CORE_TR_BUILD_HASHER,
    MB_CORE_TR_FROM,
    MB_CORE_TR_INTO,
    MB_CORE_TR_TRY_FROM,
    MB_CORE_TR_TRY_INTO,
    MB_CORE_TR_AS_REF,
    MB_CORE_TR_AS_MUT,
    MB_CORE_TR_BORROW,
    MB_CORE_TR_BORROW_MUT,
    MB_CORE_TR_DEREF,
    MB_CORE_TR_DEREF_MUT,
    MB_CORE_TR_INDEX,
    MB_CORE_TR_INDEX_MUT,
    MB_CORE_TR_ITERATOR,
    MB_CORE_TR_INTO_ITERATOR,
    MB_CORE_TR_DOUBLE_ENDED_ITERATOR,
    MB_CORE_TR_EXACT_SIZE_ITERATOR,
    MB_CORE_TR_FROM_ITERATOR,
    MB_CORE_TR_FROM_STR,
    MB_CORE_TR_EXTEND,
    MB_CORE_TR_TRY,
    MB_CORE_TR_FROM_RESIDUAL,
    MB_CORE_TR_ERROR,
    MB_CORE_TR_FN,
    MB_CORE_TR_FN_MUT,
    MB_CORE_TR_FN_ONCE,
    MB_CORE_TR_ADD,
    MB_CORE_TR_SUB,
    MB_CORE_TR_MUL,
    MB_CORE_TR_DIV,
    MB_CORE_TR_REM,
    MB_CORE_TR_NEG,
    MB_CORE_TR_NOT,
    MB_CORE_TR_BIT_AND,
    MB_CORE_TR_BIT_OR,
    MB_CORE_TR_BIT_XOR,
    MB_CORE_TR_SHL,
    MB_CORE_TR_SHR,
    MB_CORE_TR_ADD_ASSIGN,
    MB_CORE_TR_SUB_ASSIGN,
    MB_CORE_TR_MUL_ASSIGN,
    MB_CORE_TR_DIV_ASSIGN,
    MB_CORE_TR_REM_ASSIGN,
    MB_CORE_TR_BIT_AND_ASSIGN,
    MB_CORE_TR_BIT_OR_ASSIGN,
    MB_CORE_TR_BIT_XOR_ASSIGN,
    MB_CORE_TR_SHL_ASSIGN,
    MB_CORE_TR_SHR_ASSIGN,
    MB_CORE_TR_WRITE,
    MB_CORE_TR_ALLOCATOR,
    MB_CORE_TR_SLICE_INDEX,
    MB_CORE_TR_FUSED_ITERATOR,
    MB_CORE_TR_COUNT
} MbCoreTraitId;

typedef struct MbCoreTraitInfo {
    MbCoreTraitId id;
    const char *name;
    const char *canonical_path;
    const char *module_path;
    const char *alt_module_path;
    uint32_t crate_mask;
    bool in_prelude;
    bool is_marker;
    bool is_auto;
    bool is_unsafe;
    uint8_t type_param_count;
    uint8_t supertrait_count;
    const char *supertraits[MB_CORE_MAX_SUPERTRAITS];
    uint8_t assoc_type_count;
    const char *assoc_types[MB_CORE_MAX_ASSOC_TYPES];
    uint8_t primary_method_count;
    const char *primary_methods[MB_CORE_MAX_TRAIT_METHODS];
} MbCoreTraitInfo;

extern const char *const mb_std_host_source[];
const char *mb_core_error_source(void);
const char *mb_core_hash_source(void);
const char *mb_core_allocator_source(void);
const char *mb_core_ops_source(void);
const char *mb_core_cell_source(void);
const char *mb_core_vec_source(void);
const MbCoreTraitInfo *mb_core_lookup_trait(const char *path);
const MbCoreTraitInfo *mb_core_trait_by_id(MbCoreTraitId id);
size_t mb_core_trait_count(void);
const MbCoreTraitInfo *mb_core_trait_at(size_t index);

bool mb_core_trait_has_assoc_type(const MbCoreTraitInfo *trait_info,
                                  const char *assoc_name);
bool mb_core_trait_has_primary_method(const MbCoreTraitInfo *trait_info,
                                      const char *method_name);
bool mb_core_lookup_trait_assoc(const char *trait_path,
                                const char *assoc_name,
                                const MbCoreTraitInfo **out_trait);

/* -------------------------------------------------------------------------
 * Rank #5: Canonical core::* Built-in Method Registry & C99 Lowering Spec
 * ------------------------------------------------------------------------- */

typedef enum MbCoreSelfMode {
    MB_CORE_SELF_ASSOC = 0, /* Associated function (no self receiver) */
    MB_CORE_SELF_VALUE,     /* self */
    MB_CORE_SELF_REF,       /* &self */
    MB_CORE_SELF_MUT_REF    /* &mut self */
} MbCoreSelfMode;

typedef enum MbCoreLowerKind {
    MB_LOWER_FIELD = 0,       /* Direct struct field access */
    MB_LOWER_UNARY_EXPR,      /* Inline C99 unary/test expression */
    MB_LOWER_BINARY_EXPR,     /* Inline C99 binary/ternary expression */
    MB_LOWER_CALL_DIRECT,     /* Direct call to mblaze_core.h / <math.h> helper */
    MB_LOWER_CALL_TYPED_PFX,  /* Type-suffixed helper (mblaze_intrinsics.h / mblaze_atomics.h) */
    MB_LOWER_CALL_SLICE_SIZE, /* Slice helper taking (ptr, len, sizeof(*ptr), ...) */
    MB_LOWER_CAST,            /* C99 pointer/value cast */
    MB_LOWER_COMPILER_BUILTIN /* Higher-order/generic adapter lowered by compiler */
} MbCoreLowerKind;

typedef enum MbCoreRuntimeHeader {
    MB_HDR_NONE = 0,
    MB_HDR_CORE,       /* mblaze_core.h */
    MB_HDR_INTRINSICS, /* mblaze_intrinsics.h */
    MB_HDR_ATOMICS,    /* mblaze_atomics.h */
    MB_HDR_MATH        /* <math.h> */
} MbCoreRuntimeHeader;

const char *mb_core_lower_kind_name(MbCoreLowerKind kind);
const char *mb_core_header_name(MbCoreRuntimeHeader hdr);

typedef struct MbCoreMethodInfo {
    MbCoreRecvKind recv;
    const char *name;
    MbCoreSelfMode self_mode;
    uint8_t min_args;
    uint8_t max_args;
    bool is_unsafe;
    bool is_const;
    const char *ret_hint;
    MbCoreLowerKind lower_kind;
    MbCoreRuntimeHeader header;
    const char *c99_symbol;
    const char *c99_template;
    const char *default_type_suffix;
} MbCoreMethodInfo;

/*
 * Look up a built-in method on `recv`. For `MB_RECV_MUT_SLICE`, immutable
 * `MB_RECV_SLICE` methods are matched as a fallback (matching Rust `&mut [T]`
 * deref/coercion to `&[T]`). Likewise, `MB_RECV_STRING` falls back to
 * `MB_RECV_STR` (matching `String: Deref<Target = str>`). Use
 * `mb_core_lookup_method_exact` to query a single receiver table without
 * fallback.
 */
const MbCoreMethodInfo *mb_core_lookup_method(MbCoreRecvKind recv,
                                              const char *method_name);
const MbCoreMethodInfo *mb_core_lookup_method_exact(MbCoreRecvKind recv,
                                                    const char *method_name);
size_t mb_core_method_count(void);
const MbCoreMethodInfo *mb_core_method_at(size_t index);
size_t mb_core_method_count_for_recv(MbCoreRecvKind recv);

/* -------------------------------------------------------------------------
 * C99 Method Call Emitter
 * ------------------------------------------------------------------------- */

typedef struct MbCoreEmitCtx {
    const char *recv_expr;     /* Receiver expression (NULL for MB_CORE_SELF_ASSOC) */
    const char *type_suffix;   /* e.g. "u32", "i64", "usize", "f64", "Option_u32" */
    const char *elem_c_type;   /* Target/element C99 type for casts/sizeof */
    const char *const *args;   /* Argument expressions */
    size_t arg_count;          /* Number of arguments */
} MbCoreEmitCtx;

/*
 * Format a C99 expression for `method` using `ctx` into `out_buf` (`out_cap`
 * bytes including trailing NUL).
 *
 * Returns the number of characters written (excluding NUL), or 0 on error:
 *   - NULL arguments or out_cap == 0
 *   - method has no direct C99 template (MB_LOWER_COMPILER_BUILTIN)
 *   - missing receiver for non-assoc method or arg_count out of [min_args, max_args]
 *   - output would overflow out_cap (out_buf[0] is cleared to '\0')
 */
size_t mb_core_emit_method_call(const MbCoreMethodInfo *method,
                                const MbCoreEmitCtx *ctx,
                                char *out_buf,
                                size_t out_cap);

#endif /* MBLAZE_CORE_PRELUDE_H */
