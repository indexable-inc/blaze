#ifndef MBLAZE_ABI_LAYOUT_H
#define MBLAZE_ABI_LAYOUT_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/*
 * mblaze Standalone ISO C99 Exact Rust/Blaze ABI & Type-Layout Calculator
 *
 * Computes exact Rust/Blaze size_of, align_of, field offsets, niche
 * representations, nested offset_of!, transmute<A, B> size checks, and
 * portable ISO C99 compile-time layout assertions for:
 *   - Primitives (bool, char, i8..i128, u8..u128, isize, usize, f32, f64,
 *     (), !, NonZero*)
 *   - Thin & fat pointers (*const T, *mut T, &T, &mut T, &[T], &str, &dyn Trait,
 *     NonNull<T>, fn pointers)
 *   - Arrays [T; N] (including ZST [T; 0]), tuples, MaybeUninit<T>, PhantomData
 *   - Structs: #[repr(C)], #[repr(Rust)], #[repr(transparent)],
 *     #[repr(align(N))], #[repr(packed)] / #[repr(packed(N))]
 *   - Unions: #[repr(C)], #[repr(Rust)], #[repr(transparent)], align/packed
 *   - Enums: unit-only, #[repr(C)], #[repr(int)], #[repr(C, int)],
 *     #[repr(Rust)] tagged & niche-optimized (Option<&T>, Option<NonNull<T>>,
 *     Option<NonZeroU32>, Option<bool>, Option<char>, Result<T, !>, nested
 *     Option<Option<bool>>, etc.)
 *   - Checked overflow and value-cycle detection
 */

typedef uint32_t MbAbiTypeId;

#define MB_ABI_TYPE_NONE  ((MbAbiTypeId)0xFFFFFFFFu)
#define MB_ABI_MAX_ALIGN  (UINT64_C(1) << 29)
#define MB_ABI_MAX_DEPTH  256u

/* =========================================================================
 * Target ABI Configuration
 * ========================================================================= */

typedef struct MbAbiTarget {
    uint64_t ptr_size;        /* 8 on 64-bit, 4 on 32-bit/wasm32 */
    uint64_t ptr_align;       /* pointer alignment in bytes */
    uint64_t max_align;       /* target maximum natural primitive alignment */
    uint64_t i128_align;      /* alignment of i128/u128 (16 on modern Rust targets) */
    uint64_t i64_align;       /* alignment of i64/u64 (8 on 64-bit/wasm32) */
    uint64_t f64_align;       /* alignment of f64 (8 on 64-bit/wasm32) */
    uint64_t c_enum_min_size; /* minimum size of #[repr(C)] enum (4 on SysV/Darwin/Win/wasm32) */
    bool     is_little_endian;
} MbAbiTarget;

MbAbiTarget mb_abi_target_aarch64_darwin(void);
MbAbiTarget mb_abi_target_x86_64_linux(void);
MbAbiTarget mb_abi_target_x86_64_windows(void);
MbAbiTarget mb_abi_target_wasm32(void);
MbAbiTarget mb_abi_target_host(void);

/* =========================================================================
 * Primitives & Representations
 * ========================================================================= */

typedef enum MbAbiPrim {
    MB_ABI_PRIM_UNIT = 0,
    MB_ABI_PRIM_NEVER,
    MB_ABI_PRIM_BOOL,
    MB_ABI_PRIM_CHAR,
    MB_ABI_PRIM_I8,
    MB_ABI_PRIM_U8,
    MB_ABI_PRIM_I16,
    MB_ABI_PRIM_U16,
    MB_ABI_PRIM_I32,
    MB_ABI_PRIM_U32,
    MB_ABI_PRIM_I64,
    MB_ABI_PRIM_U64,
    MB_ABI_PRIM_I128,
    MB_ABI_PRIM_U128,
    MB_ABI_PRIM_ISIZE,
    MB_ABI_PRIM_USIZE,
    MB_ABI_PRIM_F32,
    MB_ABI_PRIM_F64,
    MB_ABI_PRIM_NONZERO_I8,
    MB_ABI_PRIM_NONZERO_U8,
    MB_ABI_PRIM_NONZERO_I16,
    MB_ABI_PRIM_NONZERO_U16,
    MB_ABI_PRIM_NONZERO_I32,
    MB_ABI_PRIM_NONZERO_U32,
    MB_ABI_PRIM_NONZERO_I64,
    MB_ABI_PRIM_NONZERO_U64,
    MB_ABI_PRIM_NONZERO_I128,
    MB_ABI_PRIM_NONZERO_U128,
    MB_ABI_PRIM_NONZERO_ISIZE,
    MB_ABI_PRIM_NONZERO_USIZE
} MbAbiPrim;

typedef enum MbReprBase {
    MB_REPR_RUST = 0,
    MB_REPR_C,
    MB_REPR_TRANSPARENT,
    MB_REPR_INT
} MbReprBase;

typedef struct MbRepr {
    MbReprBase base;
    bool       has_c;
    bool       has_int;
    MbAbiPrim  int_repr; /* valid when has_int is true */
    uint64_t   align;    /* 0 = unspecified; otherwise power-of-two N */
    uint64_t   packed;   /* 0 = unspecified; otherwise power-of-two N (1 for packed) */
} MbRepr;

MbRepr mb_repr_rust(void);
MbRepr mb_repr_c(void);
MbRepr mb_repr_transparent(void);
MbRepr mb_repr_int(MbAbiPrim int_prim);
MbRepr mb_repr_c_int(MbAbiPrim int_prim);
MbRepr mb_repr_with_align(MbRepr repr, uint64_t align);
MbRepr mb_repr_with_packed(MbRepr repr, uint64_t packed);

/* =========================================================================
 * Niche Metadata
 * ========================================================================= */

typedef struct MbNiche {
    bool     present;         /* true iff at least one invalid bit-pattern niche exists */
    uint64_t offset;          /* byte offset of the niche scalar from start of type */
    uint64_t scalar_size;     /* size in bytes of the niche scalar (1, 2, 4, 8, or 16) */
    uint64_t valid_start;     /* inclusive lower bound of valid unsigned scalar values */
    uint64_t valid_end;       /* inclusive upper bound of valid unsigned scalar values */
    uint64_t niche_count;     /* number of invalid values available for niche encoding */
    bool     is_u128_nonzero; /* true for 16-byte NonZero{I,U}128 (all-zero is invalid) */
} MbNiche;

/* =========================================================================
 * Diagnostics & Errors
 * ========================================================================= */

typedef enum MbLayErr {
    MB_LAY_OK = 0,
    MB_LAY_ERR_INVALID_ID,
    MB_LAY_ERR_INCOMPLETE_TYPE,
    MB_LAY_ERR_CYCLE,
    MB_LAY_ERR_OVERFLOW,
    MB_LAY_ERR_INVALID_REPR,
    MB_LAY_ERR_TRANSPARENT_MULTI_FIELD,
    MB_LAY_ERR_UNKNOWN_FIELD,
    MB_LAY_ERR_EMPTY_PATH,
    MB_LAY_ERR_NOT_AGGREGATE,
    MB_LAY_ERR_TRANSMUTE_SIZE_MISMATCH,
    MB_LAY_ERR_DEPTH_LIMIT,
    MB_LAY_ERR_OOM,
    MB_LAY_ERR_BUF_TOO_SMALL
} MbLayErr;

const char *mb_lay_err_str(MbLayErr err);

/* =========================================================================
 * Type Definitions
 * ========================================================================= */

typedef enum MbAbiTypeKind {
    MB_ABI_TY_INCOMPLETE = 0,
    MB_ABI_TY_PRIM,
    MB_ABI_TY_RAW_PTR,
    MB_ABI_TY_REF,
    MB_ABI_TY_NONNULL,
    MB_ABI_TY_FN_PTR,
    MB_ABI_TY_ARRAY,
    MB_ABI_TY_TUPLE,
    MB_ABI_TY_MAYBE_UNINIT,
    MB_ABI_TY_PHANTOM,
    MB_ABI_TY_STRUCT,
    MB_ABI_TY_UNION,
    MB_ABI_TY_ENUM
} MbAbiTypeKind;

typedef struct MbAbiFieldDef {
    const char *name;
    MbAbiTypeId type_id;
} MbAbiFieldDef;

typedef struct MbAbiVariantDef {
    const char          *name;
    const MbAbiFieldDef *fields;
    size_t               field_count;
    bool                 has_discriminant;
    int64_t              discriminant;
} MbAbiVariantDef;

/* =========================================================================
 * Computed Layout Structures
 * ========================================================================= */

typedef enum MbEnumTagKind {
    MB_ENUM_TAG_NONE = 0,
    MB_ENUM_TAG_DIRECT,
    MB_ENUM_TAG_NICHE
} MbEnumTagKind;

typedef struct MbAbiCtx MbAbiCtx;

typedef struct MbVariantLayout {
    uint64_t  size;           /* variant size (payload or full struct) */
    uint64_t  align;          /* variant alignment */
    uint64_t  payload_offset; /* base payload offset within enum */
    int64_t   discriminant;   /* logical discriminant value */
    uint64_t  tag_encoding;   /* bit-pattern written to tag/niche slot */
    uint64_t *field_offsets;  /* byte offset of each field relative to enum start */
    size_t   *field_order;    /* physical order of declaration indices */
    size_t    field_count;
    bool      is_uninhabited;
} MbVariantLayout;

typedef struct MbAbiLayout {
    const MbAbiCtx  *owner;
    MbAbiTypeId      type_id;
    uint64_t         size;
    uint64_t         align;
    bool             is_zst;
    bool             is_uninhabited;
    MbNiche          niche;

    /* Structs, tuples, unions: */
    uint64_t        *field_offsets; /* indexed by declaration order */
    size_t          *field_order;   /* physical layout order of field indices */
    size_t           field_count;

    /* Enums: */
    MbEnumTagKind    tag_kind;
    uint64_t         tag_offset;
    uint64_t         tag_size;
    bool             tag_signed;
    size_t           niche_data_variant;
    MbVariantLayout *variants;
    size_t           variant_count;
} MbAbiLayout;

typedef struct MbTransmuteReport {
    uint64_t src_size;
    uint64_t src_align;
    uint64_t dst_size;
    uint64_t dst_align;
    bool     size_matches;
    bool     align_compatible; /* true iff src_align >= dst_align */
} MbTransmuteReport;

/* =========================================================================
 * Context & Type Registry
 * ========================================================================= */

typedef struct MbAbiTypeEntry MbAbiTypeEntry;

struct MbAbiCtx {
    MbAbiTarget     target;
    MbAbiTypeEntry *types;
    size_t          type_count;
    size_t          type_cap;
};

bool mb_abi_ctx_init(MbAbiCtx *ctx, MbAbiTarget target);
void mb_abi_ctx_destroy(MbAbiCtx *ctx);

/* Forward-declare a named aggregate type (fill with mb_abi_define_*). */
MbAbiTypeId mb_abi_declare_type(MbAbiCtx *ctx, const char *name);

/* Primitive, pointer, compound, and wrapper builders: */
MbAbiTypeId mb_abi_add_prim(MbAbiCtx *ctx, MbAbiPrim prim);
MbAbiTypeId mb_abi_add_raw_ptr(MbAbiCtx *ctx, bool is_fat);
MbAbiTypeId mb_abi_add_ref(MbAbiCtx *ctx, bool is_fat);
MbAbiTypeId mb_abi_add_nonnull(MbAbiCtx *ctx, bool is_fat);
MbAbiTypeId mb_abi_add_fn_ptr(MbAbiCtx *ctx);
MbAbiTypeId mb_abi_add_array(MbAbiCtx *ctx, MbAbiTypeId elem_ty, uint64_t len);
MbAbiTypeId mb_abi_add_tuple(MbAbiCtx *ctx, const MbAbiTypeId *elem_tys, size_t elem_count);
MbAbiTypeId mb_abi_add_maybe_uninit(MbAbiCtx *ctx, MbAbiTypeId inner_ty);
MbAbiTypeId mb_abi_add_phantom(MbAbiCtx *ctx);

/* Struct / union / enum definitions: */
MbAbiTypeId mb_abi_add_struct(MbAbiCtx *ctx, const char *name, MbRepr repr,
                              const MbAbiFieldDef *fields, size_t field_count);
MbLayErr    mb_abi_define_struct(MbAbiCtx *ctx, MbAbiTypeId id, MbRepr repr,
                                 const MbAbiFieldDef *fields, size_t field_count);

MbAbiTypeId mb_abi_add_union(MbAbiCtx *ctx, const char *name, MbRepr repr,
                             const MbAbiFieldDef *fields, size_t field_count);
MbLayErr    mb_abi_define_union(MbAbiCtx *ctx, MbAbiTypeId id, MbRepr repr,
                                const MbAbiFieldDef *fields, size_t field_count);

MbAbiTypeId mb_abi_add_enum(MbAbiCtx *ctx, const char *name, MbRepr repr,
                            const MbAbiVariantDef *variants, size_t variant_count);
MbLayErr    mb_abi_define_enum(MbAbiCtx *ctx, MbAbiTypeId id, MbRepr repr,
                               const MbAbiVariantDef *variants, size_t variant_count);

/* Convenience standard enums built atop standard #[repr(Rust)] enums: */
MbAbiTypeId mb_abi_add_option(MbAbiCtx *ctx, MbAbiTypeId inner_ty);
MbAbiTypeId mb_abi_add_result(MbAbiCtx *ctx, MbAbiTypeId ok_ty, MbAbiTypeId err_ty);

/* =========================================================================
 * Layout Computation, offset_of!, transmute, and C99 Static Assert Emitter
 * ========================================================================= */

MbLayErr mb_layout_prim(const MbAbiTarget *target, MbAbiPrim prim,
                        uint64_t *out_size, uint64_t *out_align, MbNiche *out_niche);

MbLayErr mb_layout_compute(MbAbiCtx *ctx, MbAbiTypeId ty,
                           const MbAbiLayout **out_layout);

/* Resolves field paths including nested `a.b.c`, tuple indices `a.0`,
 * array indices `arr.2`, and enum variant fields `Variant.field`. */
MbLayErr mb_layout_offset_of(const MbAbiLayout *layout, const char *field_path,
                             uint64_t *out_offset);

MbLayErr mb_layout_offset_of_by_id(MbAbiCtx *ctx, MbAbiTypeId ty,
                                   const char *field_path, uint64_t *out_offset);

/* Verifies Rust core::mem::transmute<Src, Dst> size equality. */
MbLayErr mb_layout_check_transmute(MbAbiCtx *ctx, MbAbiTypeId src_ty,
                                   MbAbiTypeId dst_ty,
                                   MbTransmuteReport *out_report);

/* Emits portable ISO C99 compile-time size/offset verification typedefs:
 *   typedef char mb_assert_size_Foo[(sizeof(Foo) == 24) ? 1 : -1];
 *   typedef char mb_assert_offset_Foo_x[(offsetof(Foo, x) == 0) ? 1 : -1];
 * If buf is NULL or buf_cap == 0, sets *out_len to required length (excluding NUL)
 * and returns MB_LAY_OK. */
MbLayErr mb_layout_emit_c99_asserts(MbAbiCtx *ctx, MbAbiTypeId ty,
                                    const char *c_type_name,
                                    char *buf, size_t buf_cap,
                                    size_t *out_len);

#endif /* MBLAZE_ABI_LAYOUT_H */
