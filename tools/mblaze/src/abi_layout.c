#include "abi_layout.h"

#include <limits.h>
#include <stdlib.h>
#include <string.h>

/* =========================================================================
 * Internal Data Structures
 * ========================================================================= */

typedef enum MbLayState {
    MB_LAY_STATE_UNVISITED = 0,
    MB_LAY_STATE_COMPUTING,
    MB_LAY_STATE_DONE
} MbLayState;

typedef struct MbOwnedField {
    char       *name;
    MbAbiTypeId type_id;
} MbOwnedField;

typedef struct MbOwnedVariant {
    char         *name;
    MbOwnedField *fields;
    size_t        field_count;
    bool          has_discriminant;
    int64_t       discriminant;
} MbOwnedVariant;

struct MbAbiTypeEntry {
    MbAbiTypeKind   kind;
    char           *name;
    MbRepr          repr;
    MbAbiPrim       prim;
    bool            is_fat;
    MbAbiTypeId     inner_ty;
    uint64_t        array_len;
    MbOwnedField   *fields;
    size_t          field_count;
    MbOwnedVariant *variants;
    size_t          variant_count;

    MbLayState      state;
    MbAbiLayout    *layout;
};

/* =========================================================================
 * Small Utility Helpers (strict ISO C99, zero POSIX deps)
 * ========================================================================= */

static bool mb_is_pow2(uint64_t v) {
    return v != UINT64_C(0) && (v & (v - UINT64_C(1))) == UINT64_C(0);
}

static uint64_t mb_max_u64(uint64_t a, uint64_t b) {
    return (a > b) ? a : b;
}

static uint64_t mb_min_u64(uint64_t a, uint64_t b) {
    return (a < b) ? a : b;
}

static uint64_t mb_target_max_object_size(const MbAbiTarget *target) {
    if (target->ptr_size >= UINT64_C(8)) {
        return (UINT64_C(1) << 63) - UINT64_C(1);
    }
    if (target->ptr_size == UINT64_C(4)) {
        return (UINT64_C(1) << 31) - UINT64_C(1);
    }
    if (target->ptr_size == UINT64_C(2)) {
        return (UINT64_C(1) << 15) - UINT64_C(1);
    }
    return UINT64_C(127);
}

static bool mb_checked_add(uint64_t a, uint64_t b, uint64_t limit, uint64_t *out) {
    if (a > limit || b > limit - a) {
        return false;
    }
    *out = a + b;
    return true;
}

static bool mb_checked_mul(uint64_t a, uint64_t b, uint64_t limit, uint64_t *out) {
    if (a == UINT64_C(0) || b == UINT64_C(0)) {
        *out = UINT64_C(0);
        return true;
    }
    if (a > limit / b) {
        return false;
    }
    *out = a * b;
    return true;
}

static bool mb_checked_align_up(uint64_t val, uint64_t align, uint64_t limit, uint64_t *out) {
    uint64_t mask;
    uint64_t rem;
    uint64_t pad;
    if (!mb_is_pow2(align)) {
        return false;
    }
    mask = align - UINT64_C(1);
    rem = val & mask;
    if (rem == UINT64_C(0)) {
        if (val > limit) {
            return false;
        }
        *out = val;
        return true;
    }
    pad = align - rem;
    return mb_checked_add(val, pad, limit, out);
}

static char *mb_strdup_c99(const char *s) {
    size_t len;
    char *copy;
    if (s == NULL) {
        return NULL;
    }
    len = strlen(s);
    copy = (char *)malloc(len + 1u);
    if (copy == NULL) {
        return NULL;
    }
    memcpy(copy, s, len + 1u);
    return copy;
}

static char *mb_format_tuple_index(size_t idx) {
    char tmp[32];
    size_t pos = 0u;
    size_t v = idx;
    char *out;
    size_t i;

    if (v == 0u) {
        tmp[pos++] = '0';
    } else {
        while (v > 0u && pos < sizeof(tmp)) {
            tmp[pos++] = (char)('0' + (int)(v % 10u));
            v /= 10u;
        }
    }
    out = (char *)malloc(pos + 1u);
    if (out == NULL) {
        return NULL;
    }
    for (i = 0u; i < pos; ++i) {
        out[i] = tmp[pos - 1u - i];
    }
    out[pos] = '\0';
    return out;
}

static bool mb_parse_index_segment(const char *seg, size_t len, uint64_t *out_idx) {
    uint64_t val = UINT64_C(0);
    size_t i;
    if (len == 0u) {
        return false;
    }
    for (i = 0u; i < len; ++i) {
        char c = seg[i];
        uint64_t digit;
        if (c < '0' || c > '9') {
            return false;
        }
        digit = (uint64_t)(unsigned char)(c - '0');
        if (val > (UINT64_MAX - digit) / UINT64_C(10)) {
            return false;
        }
        val = val * UINT64_C(10) + digit;
    }
    *out_idx = val;
    return true;
}

/* =========================================================================
 * Niche Helpers
 * ========================================================================= */

static MbNiche mb_niche_none(void) {
    MbNiche n;
    n.present = false;
    n.offset = UINT64_C(0);
    n.scalar_size = UINT64_C(0);
    n.valid_start = UINT64_C(0);
    n.valid_end = UINT64_C(0);
    n.niche_count = UINT64_C(0);
    n.is_u128_nonzero = false;
    return n;
}

static uint64_t mb_scalar_max(uint64_t scalar_size) {
    if (scalar_size == UINT64_C(1)) {
        return UINT64_C(0xFF);
    }
    if (scalar_size == UINT64_C(2)) {
        return UINT64_C(0xFFFF);
    }
    if (scalar_size == UINT64_C(4)) {
        return UINT64_C(0xFFFFFFFF);
    }
    return UINT64_MAX;
}

static MbNiche mb_niche_from_range(uint64_t offset, uint64_t scalar_size,
                                   uint64_t valid_start, uint64_t valid_end) {
    MbNiche n;
    uint64_t max_val;
    uint64_t span;
    uint64_t count;

    if (scalar_size != UINT64_C(1) && scalar_size != UINT64_C(2) &&
        scalar_size != UINT64_C(4) && scalar_size != UINT64_C(8)) {
        return mb_niche_none();
    }
    max_val = mb_scalar_max(scalar_size);
    if (valid_start > valid_end || valid_end > max_val) {
        return mb_niche_none();
    }
    span = valid_end - valid_start;
    count = max_val - span;
    if (count == UINT64_C(0)) {
        return mb_niche_none();
    }
    n.present = true;
    n.offset = offset;
    n.scalar_size = scalar_size;
    n.valid_start = valid_start;
    n.valid_end = valid_end;
    n.niche_count = count;
    n.is_u128_nonzero = false;
    return n;
}

static MbNiche mb_niche_u128_nonzero(uint64_t offset) {
    MbNiche n;
    n.present = true;
    n.offset = offset;
    n.scalar_size = UINT64_C(16);
    n.valid_start = UINT64_C(1);
    n.valid_end = UINT64_MAX;
    n.niche_count = UINT64_C(1);
    n.is_u128_nonzero = true;
    return n;
}

static bool mb_niche_is_better(const MbNiche *cand, const MbNiche *cur) {
    if (!cand->present) {
        return false;
    }
    if (!cur->present) {
        return true;
    }
    if (cand->niche_count != cur->niche_count) {
        return cand->niche_count > cur->niche_count;
    }
    return cand->offset < cur->offset;
}

/* =========================================================================
 * Target Presets & Repr Constructors
 * ========================================================================= */

MbAbiTarget mb_abi_target_aarch64_darwin(void) {
    MbAbiTarget t;
    t.ptr_size = UINT64_C(8);
    t.ptr_align = UINT64_C(8);
    t.max_align = UINT64_C(16);
    t.i64_align = UINT64_C(8);
    t.f64_align = UINT64_C(8);
    t.c_enum_min_size = UINT64_C(4);
    t.is_little_endian = true;
    return t;
}

MbAbiTarget mb_abi_target_x86_64_linux(void) {
    MbAbiTarget t;
    t.ptr_size = UINT64_C(8);
    t.ptr_align = UINT64_C(8);
    t.max_align = UINT64_C(16);
    t.i64_align = UINT64_C(8);
    t.f64_align = UINT64_C(8);
    t.c_enum_min_size = UINT64_C(4);
    t.is_little_endian = true;
    return t;
}

MbAbiTarget mb_abi_target_x86_64_windows(void) {
    MbAbiTarget t;
    t.ptr_size = UINT64_C(8);
    t.ptr_align = UINT64_C(8);
    t.max_align = UINT64_C(16);
    t.i64_align = UINT64_C(8);
    t.f64_align = UINT64_C(8);
    t.c_enum_min_size = UINT64_C(4);
    t.is_little_endian = true;
    return t;
}

MbAbiTarget mb_abi_target_wasm32(void) {
    MbAbiTarget t;
    t.ptr_size = UINT64_C(4);
    t.ptr_align = UINT64_C(4);
    t.max_align = UINT64_C(16);
    t.i64_align = UINT64_C(8);
    t.f64_align = UINT64_C(8);
    t.c_enum_min_size = UINT64_C(4);
    t.is_little_endian = true;
    return t;
}

MbAbiTarget mb_abi_target_host(void) {
    struct PtrAlign { char pad; void *value; };
    struct U64Align { char pad; uint64_t value; };
    struct F64Align { char pad; double value; };
    MbAbiTarget t;
    uint16_t probe = 1u;
    const unsigned char *bytes = (const unsigned char *)&probe;
    t.ptr_size = (uint64_t)sizeof(void *);
    t.ptr_align = offsetof(struct PtrAlign, value);
    t.max_align = UINT64_C(16);
    t.i64_align = offsetof(struct U64Align, value);
    t.f64_align = offsetof(struct F64Align, value);
    t.c_enum_min_size = (uint64_t)sizeof(int);
    t.is_little_endian = (bytes[0] == 1u);
    return t;
}

MbRepr mb_repr_rust(void) {
    MbRepr r;
    r.base = MB_REPR_RUST;
    r.has_c = false;
    r.has_int = false;
    r.int_repr = MB_ABI_PRIM_UNIT;
    r.align = UINT64_C(0);
    r.packed = UINT64_C(0);
    return r;
}

MbRepr mb_repr_c(void) {
    MbRepr r = mb_repr_rust();
    r.base = MB_REPR_C;
    r.has_c = true;
    return r;
}

MbRepr mb_repr_transparent(void) {
    MbRepr r = mb_repr_rust();
    r.base = MB_REPR_TRANSPARENT;
    return r;
}

MbRepr mb_repr_int(MbAbiPrim int_prim) {
    MbRepr r = mb_repr_rust();
    r.base = MB_REPR_INT;
    r.has_int = true;
    r.int_repr = int_prim;
    return r;
}

MbRepr mb_repr_c_int(MbAbiPrim int_prim) {
    MbRepr r = mb_repr_rust();
    r.base = MB_REPR_C;
    r.has_c = true;
    r.has_int = true;
    r.int_repr = int_prim;
    return r;
}

MbRepr mb_repr_with_align(MbRepr repr, uint64_t align) {
    repr.align = align;
    return repr;
}

MbRepr mb_repr_with_packed(MbRepr repr, uint64_t packed) {
    repr.packed = packed;
    return repr;
}

const char *mb_lay_err_str(MbLayErr err) {
    switch (err) {
    case MB_LAY_OK:
        return "ok";
    case MB_LAY_ERR_INVALID_ID:
        return "invalid type id";
    case MB_LAY_ERR_INCOMPLETE_TYPE:
        return "incomplete forward-declared type";
    case MB_LAY_ERR_CYCLE:
        return "recursive value type cycle";
    case MB_LAY_ERR_OVERFLOW:
        return "layout size or discriminant overflow";
    case MB_LAY_ERR_INVALID_REPR:
        return "invalid #[repr(...)] combination";
    case MB_LAY_ERR_TRANSPARENT_MULTI_FIELD:
        return "#[repr(transparent)] type has more than one non-1-ZST field";
    case MB_LAY_ERR_UNKNOWN_FIELD:
        return "unknown field or variant in offset_of path";
    case MB_LAY_ERR_EMPTY_PATH:
        return "empty or malformed offset_of field path";
    case MB_LAY_ERR_NOT_AGGREGATE:
        return "offset_of traversed through a non-aggregate type";
    case MB_LAY_ERR_TRANSMUTE_SIZE_MISMATCH:
        return "transmute source and destination sizes differ";
    case MB_LAY_ERR_DEPTH_LIMIT:
        return "layout recursion depth limit exceeded";
    case MB_LAY_ERR_OOM:
        return "out of memory";
    case MB_LAY_ERR_BUF_TOO_SMALL:
        return "output buffer too small";
    }
    return "unknown layout error";
}

/* =========================================================================
 * Context & Ownership Management
 * ========================================================================= */

static void mb_free_layout(MbAbiLayout *lay) {
    size_t i;
    if (lay == NULL) {
        return;
    }
    free(lay->field_offsets);
    free(lay->field_order);
    if (lay->variants != NULL) {
        for (i = 0u; i < lay->variant_count; ++i) {
            free(lay->variants[i].field_offsets);
            free(lay->variants[i].field_order);
        }
        free(lay->variants);
    }
    free(lay);
}

static void mb_free_owned_fields(MbOwnedField *fields, size_t count) {
    size_t i;
    if (fields == NULL) {
        return;
    }
    for (i = 0u; i < count; ++i) {
        free(fields[i].name);
    }
    free(fields);
}

static void mb_free_owned_variants(MbOwnedVariant *variants, size_t count) {
    size_t i;
    if (variants == NULL) {
        return;
    }
    for (i = 0u; i < count; ++i) {
        free(variants[i].name);
        mb_free_owned_fields(variants[i].fields, variants[i].field_count);
    }
    free(variants);
}

static void mb_free_entry(MbAbiTypeEntry *e) {
    free(e->name);
    mb_free_owned_fields(e->fields, e->field_count);
    mb_free_owned_variants(e->variants, e->variant_count);
    mb_free_layout(e->layout);
}

bool mb_abi_ctx_init(MbAbiCtx *ctx, MbAbiTarget target) {
    if (ctx == NULL) {
        return false;
    }
    if (!mb_is_pow2(target.ptr_size) || target.ptr_size < UINT64_C(2) ||
        target.ptr_size > UINT64_C(8)) {
        return false;
    }
    if (!mb_is_pow2(target.ptr_align) || !mb_is_pow2(target.max_align) ||
        !mb_is_pow2(target.i64_align) ||
        !mb_is_pow2(target.f64_align) || !mb_is_pow2(target.c_enum_min_size)) {
        return false;
    }
    ctx->target = target;
    ctx->types = NULL;
    ctx->type_count = 0u;
    ctx->type_cap = 0u;
    return true;
}

void mb_abi_ctx_destroy(MbAbiCtx *ctx) {
    size_t i;
    if (ctx == NULL) {
        return;
    }
    for (i = 0u; i < ctx->type_count; ++i) {
        mb_free_entry(&ctx->types[i]);
    }
    free(ctx->types);
    ctx->types = NULL;
    ctx->type_count = 0u;
    ctx->type_cap = 0u;
}

static MbAbiTypeId mb_alloc_entry(MbAbiCtx *ctx, MbAbiTypeKind kind, const char *name) {
    MbAbiTypeEntry *entry;
    char *name_copy = NULL;

    if (ctx == NULL) {
        return MB_ABI_TYPE_NONE;
    }
    if (ctx->type_count >= (size_t)0xFFFFFFFEu) {
        return MB_ABI_TYPE_NONE;
    }
    if (name != NULL) {
        name_copy = mb_strdup_c99(name);
        if (name_copy == NULL) {
            return MB_ABI_TYPE_NONE;
        }
    }
    if (ctx->type_count == ctx->type_cap) {
        size_t new_cap = (ctx->type_cap == 0u) ? 32u : ctx->type_cap * 2u;
        MbAbiTypeEntry *grown;
        if (new_cap < ctx->type_cap || new_cap > SIZE_MAX / sizeof(MbAbiTypeEntry)) {
            free(name_copy);
            return MB_ABI_TYPE_NONE;
        }
        grown = (MbAbiTypeEntry *)realloc(ctx->types, new_cap * sizeof(MbAbiTypeEntry));
        if (grown == NULL) {
            free(name_copy);
            return MB_ABI_TYPE_NONE;
        }
        ctx->types = grown;
        ctx->type_cap = new_cap;
    }

    entry = &ctx->types[ctx->type_count];
    memset(entry, 0, sizeof(*entry));
    entry->kind = kind;
    entry->name = name_copy;
    entry->repr = mb_repr_rust();
    entry->inner_ty = MB_ABI_TYPE_NONE;
    entry->state = MB_LAY_STATE_UNVISITED;
    entry->layout = NULL;
    return (MbAbiTypeId)(ctx->type_count++);
}

static bool mb_clone_fields(const MbAbiFieldDef *src, size_t count,
                            MbOwnedField **out_fields) {
    MbOwnedField *dst;
    size_t i;

    *out_fields = NULL;
    if (count == 0u) {
        return true;
    }
    if (src == NULL || count > SIZE_MAX / sizeof(MbOwnedField)) {
        return false;
    }
    dst = (MbOwnedField *)calloc(count, sizeof(MbOwnedField));
    if (dst == NULL) {
        return false;
    }
    for (i = 0u; i < count; ++i) {
        if (src[i].name != NULL) {
            dst[i].name = mb_strdup_c99(src[i].name);
            if (dst[i].name == NULL) {
                mb_free_owned_fields(dst, count);
                return false;
            }
        }
        dst[i].type_id = src[i].type_id;
    }
    *out_fields = dst;
    return true;
}

static bool mb_clone_variants(const MbAbiVariantDef *src, size_t count,
                              MbOwnedVariant **out_variants) {
    MbOwnedVariant *dst;
    size_t i;

    *out_variants = NULL;
    if (count == 0u) {
        return true;
    }
    if (src == NULL || count > SIZE_MAX / sizeof(MbOwnedVariant)) {
        return false;
    }
    dst = (MbOwnedVariant *)calloc(count, sizeof(MbOwnedVariant));
    if (dst == NULL) {
        return false;
    }
    for (i = 0u; i < count; ++i) {
        if (src[i].name != NULL) {
            dst[i].name = mb_strdup_c99(src[i].name);
            if (dst[i].name == NULL) {
                mb_free_owned_variants(dst, count);
                return false;
            }
        }
        if (!mb_clone_fields(src[i].fields, src[i].field_count, &dst[i].fields)) {
            mb_free_owned_variants(dst, count);
            return false;
        }
        dst[i].field_count = src[i].field_count;
        dst[i].has_discriminant = src[i].has_discriminant;
        dst[i].discriminant = src[i].has_discriminant ? src[i].discriminant : 0;
    }
    *out_variants = dst;
    return true;
}

/* =========================================================================
 * Type Registration API
 * ========================================================================= */

MbAbiTypeId mb_abi_declare_type(MbAbiCtx *ctx, const char *name) {
    return mb_alloc_entry(ctx, MB_ABI_TY_INCOMPLETE, name);
}

MbAbiTypeId mb_abi_add_prim(MbAbiCtx *ctx, MbAbiPrim prim) {
    MbAbiTypeId id = mb_alloc_entry(ctx, MB_ABI_TY_PRIM, NULL);
    if (id != MB_ABI_TYPE_NONE) {
        ctx->types[id].prim = prim;
    }
    return id;
}

MbAbiTypeId mb_abi_add_raw_ptr(MbAbiCtx *ctx, bool is_fat) {
    MbAbiTypeId id = mb_alloc_entry(ctx, MB_ABI_TY_RAW_PTR, NULL);
    if (id != MB_ABI_TYPE_NONE) {
        ctx->types[id].is_fat = is_fat;
    }
    return id;
}

MbAbiTypeId mb_abi_add_ref(MbAbiCtx *ctx, bool is_fat) {
    MbAbiTypeId id = mb_alloc_entry(ctx, MB_ABI_TY_REF, NULL);
    if (id != MB_ABI_TYPE_NONE) {
        ctx->types[id].is_fat = is_fat;
    }
    return id;
}

MbAbiTypeId mb_abi_add_nonnull(MbAbiCtx *ctx, bool is_fat) {
    MbAbiTypeId id = mb_alloc_entry(ctx, MB_ABI_TY_NONNULL, NULL);
    if (id != MB_ABI_TYPE_NONE) {
        ctx->types[id].is_fat = is_fat;
    }
    return id;
}

MbAbiTypeId mb_abi_add_fn_ptr(MbAbiCtx *ctx) {
    return mb_alloc_entry(ctx, MB_ABI_TY_FN_PTR, NULL);
}

MbAbiTypeId mb_abi_add_array(MbAbiCtx *ctx, MbAbiTypeId elem_ty, uint64_t len) {
    MbAbiTypeId id = mb_alloc_entry(ctx, MB_ABI_TY_ARRAY, NULL);
    if (id != MB_ABI_TYPE_NONE) {
        ctx->types[id].inner_ty = elem_ty;
        ctx->types[id].array_len = len;
    }
    return id;
}

MbAbiTypeId mb_abi_add_tuple(MbAbiCtx *ctx, const MbAbiTypeId *elem_tys, size_t elem_count) {
    MbOwnedField *fields = NULL;
    MbAbiTypeId id;
    size_t i;

    if (elem_count > 0u) {
        if (elem_tys == NULL || elem_count > SIZE_MAX / sizeof(MbOwnedField)) {
            return MB_ABI_TYPE_NONE;
        }
        fields = (MbOwnedField *)calloc(elem_count, sizeof(MbOwnedField));
        if (fields == NULL) {
            return MB_ABI_TYPE_NONE;
        }
        for (i = 0u; i < elem_count; ++i) {
            fields[i].name = mb_format_tuple_index(i);
            if (fields[i].name == NULL) {
                mb_free_owned_fields(fields, elem_count);
                return MB_ABI_TYPE_NONE;
            }
            fields[i].type_id = elem_tys[i];
        }
    }

    id = mb_alloc_entry(ctx, MB_ABI_TY_TUPLE, NULL);
    if (id == MB_ABI_TYPE_NONE) {
        mb_free_owned_fields(fields, elem_count);
        return MB_ABI_TYPE_NONE;
    }
    ctx->types[id].fields = fields;
    ctx->types[id].field_count = elem_count;
    return id;
}

MbAbiTypeId mb_abi_add_maybe_uninit(MbAbiCtx *ctx, MbAbiTypeId inner_ty) {
    MbAbiTypeId id = mb_alloc_entry(ctx, MB_ABI_TY_MAYBE_UNINIT, NULL);
    if (id != MB_ABI_TYPE_NONE) {
        ctx->types[id].inner_ty = inner_ty;
    }
    return id;
}

MbAbiTypeId mb_abi_add_phantom(MbAbiCtx *ctx) {
    return mb_alloc_entry(ctx, MB_ABI_TY_PHANTOM, NULL);
}

MbLayErr mb_abi_define_struct(MbAbiCtx *ctx, MbAbiTypeId id, MbRepr repr,
                              const MbAbiFieldDef *fields, size_t field_count) {
    MbOwnedField *cloned = NULL;
    MbAbiTypeEntry *entry;

    if (ctx == NULL || id >= ctx->type_count) {
        return MB_LAY_ERR_INVALID_ID;
    }
    entry = &ctx->types[id];
    if (entry->kind != MB_ABI_TY_INCOMPLETE) {
        return MB_LAY_ERR_INVALID_ID;
    }
    if (!mb_clone_fields(fields, field_count, &cloned)) {
        return MB_LAY_ERR_OOM;
    }
    entry->kind = MB_ABI_TY_STRUCT;
    entry->repr = repr;
    entry->fields = cloned;
    entry->field_count = field_count;
    return MB_LAY_OK;
}

MbAbiTypeId mb_abi_add_struct(MbAbiCtx *ctx, const char *name, MbRepr repr,
                              const MbAbiFieldDef *fields, size_t field_count) {
    MbAbiTypeId id = mb_abi_declare_type(ctx, name);
    if (id == MB_ABI_TYPE_NONE) {
        return MB_ABI_TYPE_NONE;
    }
    if (mb_abi_define_struct(ctx, id, repr, fields, field_count) != MB_LAY_OK) {
        return MB_ABI_TYPE_NONE;
    }
    return id;
}

MbLayErr mb_abi_define_union(MbAbiCtx *ctx, MbAbiTypeId id, MbRepr repr,
                             const MbAbiFieldDef *fields, size_t field_count) {
    MbOwnedField *cloned = NULL;
    MbAbiTypeEntry *entry;

    if (ctx == NULL || id >= ctx->type_count) {
        return MB_LAY_ERR_INVALID_ID;
    }
    entry = &ctx->types[id];
    if (entry->kind != MB_ABI_TY_INCOMPLETE) {
        return MB_LAY_ERR_INVALID_ID;
    }
    if (!mb_clone_fields(fields, field_count, &cloned)) {
        return MB_LAY_ERR_OOM;
    }
    entry->kind = MB_ABI_TY_UNION;
    entry->repr = repr;
    entry->fields = cloned;
    entry->field_count = field_count;
    return MB_LAY_OK;
}

MbAbiTypeId mb_abi_add_union(MbAbiCtx *ctx, const char *name, MbRepr repr,
                             const MbAbiFieldDef *fields, size_t field_count) {
    MbAbiTypeId id = mb_abi_declare_type(ctx, name);
    if (id == MB_ABI_TYPE_NONE) {
        return MB_ABI_TYPE_NONE;
    }
    if (mb_abi_define_union(ctx, id, repr, fields, field_count) != MB_LAY_OK) {
        return MB_ABI_TYPE_NONE;
    }
    return id;
}

MbLayErr mb_abi_define_enum(MbAbiCtx *ctx, MbAbiTypeId id, MbRepr repr,
                            const MbAbiVariantDef *variants, size_t variant_count) {
    MbOwnedVariant *cloned = NULL;
    MbAbiTypeEntry *entry;

    if (ctx == NULL || id >= ctx->type_count) {
        return MB_LAY_ERR_INVALID_ID;
    }
    entry = &ctx->types[id];
    if (entry->kind != MB_ABI_TY_INCOMPLETE) {
        return MB_LAY_ERR_INVALID_ID;
    }
    if (!mb_clone_variants(variants, variant_count, &cloned)) {
        return MB_LAY_ERR_OOM;
    }
    entry->kind = MB_ABI_TY_ENUM;
    entry->repr = repr;
    entry->variants = cloned;
    entry->variant_count = variant_count;
    return MB_LAY_OK;
}

MbAbiTypeId mb_abi_add_enum(MbAbiCtx *ctx, const char *name, MbRepr repr,
                            const MbAbiVariantDef *variants, size_t variant_count) {
    MbAbiTypeId id = mb_abi_declare_type(ctx, name);
    if (id == MB_ABI_TYPE_NONE) {
        return MB_ABI_TYPE_NONE;
    }
    if (mb_abi_define_enum(ctx, id, repr, variants, variant_count) != MB_LAY_OK) {
        return MB_ABI_TYPE_NONE;
    }
    return id;
}

MbAbiTypeId mb_abi_add_option(MbAbiCtx *ctx, MbAbiTypeId inner_ty) {
    MbAbiFieldDef some_fields[1];
    MbAbiVariantDef variants[2];

    some_fields[0].name = "0";
    some_fields[0].type_id = inner_ty;

    variants[0].name = "None";
    variants[0].fields = NULL;
    variants[0].field_count = 0u;
    variants[0].has_discriminant = false;
    variants[0].discriminant = INT64_C(0);

    variants[1].name = "Some";
    variants[1].fields = some_fields;
    variants[1].field_count = 1u;
    variants[1].has_discriminant = false;
    variants[1].discriminant = INT64_C(1);

    return mb_abi_add_enum(ctx, "Option", mb_repr_rust(), variants, 2u);
}

MbAbiTypeId mb_abi_add_result(MbAbiCtx *ctx, MbAbiTypeId ok_ty, MbAbiTypeId err_ty) {
    MbAbiFieldDef ok_fields[1];
    MbAbiFieldDef err_fields[1];
    MbAbiVariantDef variants[2];

    ok_fields[0].name = "0";
    ok_fields[0].type_id = ok_ty;

    err_fields[0].name = "0";
    err_fields[0].type_id = err_ty;

    variants[0].name = "Ok";
    variants[0].fields = ok_fields;
    variants[0].field_count = 1u;
    variants[0].has_discriminant = false;
    variants[0].discriminant = INT64_C(0);

    variants[1].name = "Err";
    variants[1].fields = err_fields;
    variants[1].field_count = 1u;
    variants[1].has_discriminant = false;
    variants[1].discriminant = INT64_C(1);

    return mb_abi_add_enum(ctx, "Result", mb_repr_rust(), variants, 2u);
}

/* =========================================================================
 * Primitive Layouts & Integer Repr Helpers
 * ========================================================================= */

static bool mb_is_valid_int_repr(MbAbiPrim p, bool *out_signed) {
    switch (p) {
    case MB_ABI_PRIM_I8:
    case MB_ABI_PRIM_I16:
    case MB_ABI_PRIM_I32:
    case MB_ABI_PRIM_I64:
    case MB_ABI_PRIM_I128:
    case MB_ABI_PRIM_ISIZE:
        if (out_signed != NULL) {
            *out_signed = true;
        }
        return true;
    case MB_ABI_PRIM_U8:
    case MB_ABI_PRIM_U16:
    case MB_ABI_PRIM_U32:
    case MB_ABI_PRIM_U64:
    case MB_ABI_PRIM_U128:
    case MB_ABI_PRIM_USIZE:
        if (out_signed != NULL) {
            *out_signed = false;
        }
        return true;
    default:
        return false;
    }
}

static bool mb_disc_fits_int_repr(int64_t disc, MbAbiPrim p, const MbAbiTarget *target) {
    switch (p) {
    case MB_ABI_PRIM_I8:
        return disc >= INT8_MIN && disc <= INT64_C(127);
    case MB_ABI_PRIM_U8:
        return disc >= INT64_C(0) && disc <= INT64_C(255);
    case MB_ABI_PRIM_I16:
        return disc >= INT16_MIN && disc <= INT64_C(32767);
    case MB_ABI_PRIM_U16:
        return disc >= INT64_C(0) && disc <= INT64_C(65535);
    case MB_ABI_PRIM_I32:
        return disc >= INT32_MIN &&
               disc <= INT64_C(2147483647);
    case MB_ABI_PRIM_U32:
        return disc >= INT64_C(0) && disc <= INT64_C(4294967295);
    case MB_ABI_PRIM_I64:
    case MB_ABI_PRIM_I128:
        return true;
    case MB_ABI_PRIM_U64:
    case MB_ABI_PRIM_U128:
        return disc >= INT64_C(0);
    case MB_ABI_PRIM_ISIZE:
        if (target->ptr_size == UINT64_C(2)) {
            return disc >= INT16_MIN && disc <= INT16_MAX;
        }
        if (target->ptr_size <= UINT64_C(4)) {
            return disc >= INT32_MIN &&
                   disc <= INT64_C(2147483647);
        }
        return true;
    case MB_ABI_PRIM_USIZE:
        if (target->ptr_size == UINT64_C(2)) {
            return disc >= 0 && disc <= UINT16_MAX;
        }
        if (target->ptr_size <= UINT64_C(4)) {
            return disc >= INT64_C(0) && disc <= INT64_C(4294967295);
        }
        return disc >= INT64_C(0);
    default:
        return false;
    }
}

MbLayErr mb_layout_prim(const MbAbiTarget *target, MbAbiPrim prim,
                        uint64_t *out_size, uint64_t *out_align, MbNiche *out_niche) {
    uint64_t sz = UINT64_C(0);
    uint64_t al = UINT64_C(1);
    MbNiche niche = mb_niche_none();

    if (target == NULL) {
        return MB_LAY_ERR_INVALID_ID;
    }

    switch (prim) {
    case MB_ABI_PRIM_UNIT:
    case MB_ABI_PRIM_NEVER:
        sz = UINT64_C(0);
        al = UINT64_C(1);
        break;
    case MB_ABI_PRIM_BOOL:
        sz = UINT64_C(1);
        al = UINT64_C(1);
        niche = mb_niche_from_range(UINT64_C(0), UINT64_C(1),
                                    UINT64_C(0), UINT64_C(1));
        break;
    case MB_ABI_PRIM_CHAR:
        sz = UINT64_C(4);
        al = mb_min_u64(UINT64_C(4), target->max_align);
        niche = mb_niche_from_range(UINT64_C(0), UINT64_C(4),
                                    UINT64_C(0), UINT64_C(0x10FFFF));
        break;
    case MB_ABI_PRIM_I8:
    case MB_ABI_PRIM_U8:
        sz = UINT64_C(1);
        al = UINT64_C(1);
        break;
    case MB_ABI_PRIM_I16:
    case MB_ABI_PRIM_U16:
        sz = UINT64_C(2);
        al = mb_min_u64(UINT64_C(2), target->max_align);
        break;
    case MB_ABI_PRIM_I32:
    case MB_ABI_PRIM_U32:
    case MB_ABI_PRIM_F32:
        sz = UINT64_C(4);
        al = mb_min_u64(UINT64_C(4), target->max_align);
        break;
    case MB_ABI_PRIM_I64:
    case MB_ABI_PRIM_U64:
        sz = UINT64_C(8);
        al = mb_min_u64(target->i64_align, target->max_align);
        break;
    case MB_ABI_PRIM_F64:
        sz = UINT64_C(8);
        al = mb_min_u64(target->f64_align, target->max_align);
        break;
    case MB_ABI_PRIM_I128:
    case MB_ABI_PRIM_U128:
        sz = UINT64_C(16);
        al = mb_min_u64(target->i64_align, target->max_align);
        break;
    case MB_ABI_PRIM_ISIZE:
    case MB_ABI_PRIM_USIZE:
        sz = target->ptr_size;
        al = mb_min_u64(target->ptr_align, target->max_align);
        break;
    case MB_ABI_PRIM_NONZERO_I8:
    case MB_ABI_PRIM_NONZERO_U8:
        sz = UINT64_C(1);
        al = UINT64_C(1);
        niche = mb_niche_from_range(UINT64_C(0), UINT64_C(1),
                                    UINT64_C(1), UINT64_C(0xFF));
        break;
    case MB_ABI_PRIM_NONZERO_I16:
    case MB_ABI_PRIM_NONZERO_U16:
        sz = UINT64_C(2);
        al = mb_min_u64(UINT64_C(2), target->max_align);
        niche = mb_niche_from_range(UINT64_C(0), UINT64_C(2),
                                    UINT64_C(1), UINT64_C(0xFFFF));
        break;
    case MB_ABI_PRIM_NONZERO_I32:
    case MB_ABI_PRIM_NONZERO_U32:
        sz = UINT64_C(4);
        al = mb_min_u64(UINT64_C(4), target->max_align);
        niche = mb_niche_from_range(UINT64_C(0), UINT64_C(4),
                                    UINT64_C(1), UINT64_C(0xFFFFFFFF));
        break;
    case MB_ABI_PRIM_NONZERO_I64:
    case MB_ABI_PRIM_NONZERO_U64:
        sz = UINT64_C(8);
        al = mb_min_u64(target->i64_align, target->max_align);
        niche = mb_niche_from_range(UINT64_C(0), UINT64_C(8),
                                    UINT64_C(1), UINT64_MAX);
        break;
    case MB_ABI_PRIM_NONZERO_I128:
    case MB_ABI_PRIM_NONZERO_U128:
        sz = UINT64_C(16);
        al = mb_min_u64(target->i64_align, target->max_align);
        niche = mb_niche_u128_nonzero(UINT64_C(0));
        break;
    case MB_ABI_PRIM_NONZERO_ISIZE:
    case MB_ABI_PRIM_NONZERO_USIZE:
        sz = target->ptr_size;
        al = mb_min_u64(target->ptr_align, target->max_align);
        niche = mb_niche_from_range(UINT64_C(0), target->ptr_size,
                                    UINT64_C(1), mb_scalar_max(target->ptr_size));
        break;
    default:
        return MB_LAY_ERR_INVALID_ID;
    }

    if (out_size != NULL) {
        *out_size = sz;
    }
    if (out_align != NULL) {
        *out_align = al;
    }
    if (out_niche != NULL) {
        *out_niche = niche;
    }
    return MB_LAY_OK;
}

/* =========================================================================
 * Core Layout Computation Helpers
 * ========================================================================= */

static MbLayErr mb_compute_impl(MbAbiCtx *ctx, MbAbiTypeId ty, uint32_t depth,
                                const MbAbiLayout **out_layout);

static MbLayErr mb_validate_struct_or_union_repr(MbRepr repr) {
    if (repr.has_int || repr.base == MB_REPR_INT) {
        return MB_LAY_ERR_INVALID_REPR;
    }
    if (repr.align != UINT64_C(0)) {
        if (!mb_is_pow2(repr.align) || repr.align > MB_ABI_MAX_ALIGN) {
            return MB_LAY_ERR_INVALID_REPR;
        }
    }
    if (repr.packed != UINT64_C(0)) {
        if (!mb_is_pow2(repr.packed) || repr.packed > MB_ABI_MAX_ALIGN) {
            return MB_LAY_ERR_INVALID_REPR;
        }
    }
    if (repr.align != UINT64_C(0) && repr.packed != UINT64_C(0)) {
        return MB_LAY_ERR_INVALID_REPR;
    }
    if (repr.base == MB_REPR_TRANSPARENT) {
        if (repr.has_c || repr.align != UINT64_C(0) || repr.packed != UINT64_C(0)) {
            return MB_LAY_ERR_INVALID_REPR;
        }
    }
    return MB_LAY_OK;
}

typedef struct MbFieldCalc {
    uint64_t size;
    uint64_t align;
    uint64_t eff_align;
    bool     is_uninhabited;
    MbNiche  niche;
} MbFieldCalc;

typedef struct MbStructPlan {
    uint64_t  size;
    uint64_t  align;
    bool      is_uninhabited;
    MbNiche   niche;
    uint64_t *field_offsets;
    size_t   *field_order;
    size_t    field_count;
} MbStructPlan;

static void mb_struct_plan_free(MbStructPlan *p) {
    free(p->field_offsets);
    free(p->field_order);
    p->field_offsets = NULL;
    p->field_order = NULL;
    p->field_count = 0u;
}

/* Lays out a sequence of fields starting at `start_cursor` (0 for structs,
 * `tag_size` for Rust/int tagged enums).
 * - If `repr_c` is true: strict declaration order.
 * - If `repr_c` is false: deterministic alignment-descending order with
 *   prefix-gap filling when `start_cursor > 0`. */
static MbLayErr mb_plan_fields(MbAbiCtx *ctx, const MbOwnedField *fields, size_t count,
                               bool repr_c, uint64_t packed, uint64_t start_cursor,
                               uint64_t base_align, uint64_t min_align,
                               uint32_t depth, MbStructPlan *out) {
    MbFieldCalc *calcs = NULL;
    uint64_t *offsets = NULL;
    size_t *order = NULL;
    size_t *sorted = NULL;
    bool *placed = NULL;
    uint64_t limit = mb_target_max_object_size(&ctx->target);
    uint64_t cursor = start_cursor;
    uint64_t max_al = mb_max_u64(UINT64_C(1), base_align);
    bool any_uninhabited = false;
    MbNiche best_niche = mb_niche_none();
    MbLayErr err = MB_LAY_OK;
    size_t i;

    memset(out, 0, sizeof(*out));
    out->field_count = count;

    if (count > SIZE_MAX / sizeof(*calcs)) {
        return MB_LAY_ERR_OVERFLOW;
    }
    if (count > 0u) {
        calcs = (MbFieldCalc *)calloc(count, sizeof(MbFieldCalc));
        offsets = (uint64_t *)calloc(count, sizeof(uint64_t));
        order = (size_t *)calloc(count, sizeof(size_t));
        if (calcs == NULL || offsets == NULL || order == NULL) {
            err = MB_LAY_ERR_OOM;
            goto cleanup;
        }
        for (i = 0u; i < count; ++i) {
            const MbAbiLayout *fl = NULL;
            err = mb_compute_impl(ctx, fields[i].type_id, depth + 1u, &fl);
            if (err != MB_LAY_OK) {
                goto cleanup;
            }
            calcs[i].size = fl->size;
            calcs[i].align = fl->align;
            calcs[i].eff_align = (packed > UINT64_C(0)) ? mb_min_u64(fl->align, packed) : fl->align;
            calcs[i].is_uninhabited = fl->is_uninhabited;
            calcs[i].niche = fl->niche;
            if (fl->is_uninhabited) {
                any_uninhabited = true;
            }
        }
    }

    if (repr_c || count <= 1u) {
        for (i = 0u; i < count; ++i) {
            uint64_t off;
            uint64_t next;
            if (!mb_checked_align_up(cursor, calcs[i].eff_align, limit, &off)) {
                err = MB_LAY_ERR_OVERFLOW;
                goto cleanup;
            }
            if (!mb_checked_add(off, calcs[i].size, limit, &next)) {
                err = MB_LAY_ERR_OVERFLOW;
                goto cleanup;
            }
            offsets[i] = off;
            order[i] = i;
            cursor = next;
            max_al = mb_max_u64(max_al, calcs[i].eff_align);
        }
    } else {
        size_t out_pos = 0u;
        sorted = (size_t *)calloc(count, sizeof(size_t));
        placed = (bool *)calloc(count, sizeof(bool));
        if (sorted == NULL || placed == NULL) {
            err = MB_LAY_ERR_OOM;
            goto cleanup;
        }
        for (i = 0u; i < count; ++i) {
            sorted[i] = i;
        }
        /* Deterministic stable insertion sort:
         * 1. effective alignment descending
         * 2. non-ZST before ZST
         * 3. original declaration index ascending */
        for (i = 1u; i < count; ++i) {
            size_t key = sorted[i];
            size_t j = i;
            while (j > 0u) {
                size_t prev = sorted[j - 1u];
                bool swap = false;
                if (calcs[key].eff_align > calcs[prev].eff_align) {
                    swap = true;
                } else if (calcs[key].eff_align == calcs[prev].eff_align) {
                    bool key_nz = calcs[key].size > UINT64_C(0);
                    bool prev_nz = calcs[prev].size > UINT64_C(0);
                    if (key_nz && !prev_nz) {
                        swap = true;
                    } else if (key_nz == prev_nz && key < prev) {
                        swap = true;
                    }
                }
                if (!swap) {
                    break;
                }
                sorted[j] = prev;
                --j;
            }
            sorted[j] = key;
        }

        while (out_pos < count) {
            size_t best_pos = 0u;
            size_t best_idx;
            uint64_t target_off;
            uint64_t next;

            while (best_pos < count && placed[sorted[best_pos]]) {
                ++best_pos;
            }
            if (best_pos >= count) {
                break;
            }
            best_idx = sorted[best_pos];
            if (!mb_checked_align_up(cursor, calcs[best_idx].eff_align, limit, &target_off)) {
                err = MB_LAY_ERR_OVERFLOW;
                goto cleanup;
            }

            /* Fill any alignment gap before target_off with smaller unplaced fields. */
            while (cursor < target_off) {
                size_t chosen = count;
                uint64_t chosen_off = UINT64_C(0);
                uint64_t chosen_end = UINT64_C(0);
                size_t s;
                for (s = best_pos + 1u; s < count; ++s) {
                    size_t cand = sorted[s];
                    uint64_t coff;
                    uint64_t cend;
                    if (placed[cand] || calcs[cand].size == UINT64_C(0)) {
                        continue;
                    }
                    if (!mb_checked_align_up(cursor, calcs[cand].eff_align, limit, &coff)) {
                        continue;
                    }
                    if (!mb_checked_add(coff, calcs[cand].size, limit, &cend)) {
                        continue;
                    }
                    if (cend <= target_off) {
                        chosen = cand;
                        chosen_off = coff;
                        chosen_end = cend;
                        break;
                    }
                }
                if (chosen == count) {
                    break;
                }
                offsets[chosen] = chosen_off;
                order[out_pos++] = chosen;
                placed[chosen] = true;
                cursor = chosen_end;
                max_al = mb_max_u64(max_al, calcs[chosen].eff_align);
            }

            if (!mb_checked_align_up(cursor, calcs[best_idx].eff_align, limit, &target_off)) {
                err = MB_LAY_ERR_OVERFLOW;
                goto cleanup;
            }
            if (!mb_checked_add(target_off, calcs[best_idx].size, limit, &next)) {
                err = MB_LAY_ERR_OVERFLOW;
                goto cleanup;
            }
            offsets[best_idx] = target_off;
            order[out_pos++] = best_idx;
            placed[best_idx] = true;
            cursor = next;
            max_al = mb_max_u64(max_al, calcs[best_idx].eff_align);
        }
    }

    if (min_align > UINT64_C(0)) {
        max_al = mb_max_u64(max_al, min_align);
    }
    if (!mb_checked_align_up(cursor, max_al, limit, &out->size)) {
        err = MB_LAY_ERR_OVERFLOW;
        goto cleanup;
    }
    out->align = max_al;
    out->is_uninhabited = any_uninhabited;

    for (i = 0u; i < count; ++i) {
        if (calcs[i].niche.present) {
            MbNiche shifted = calcs[i].niche;
            uint64_t noff;
            if (mb_checked_add(offsets[i], shifted.offset, limit, &noff)) {
                shifted.offset = noff;
                if (mb_niche_is_better(&shifted, &best_niche)) {
                    best_niche = shifted;
                }
            }
        }
    }
    out->niche = best_niche;
    out->field_offsets = offsets;
    out->field_order = order;
    offsets = NULL;
    order = NULL;

cleanup:
    free(calcs);
    free(offsets);
    free(order);
    free(sorted);
    free(placed);
    return err;
}

static MbLayErr mb_compute_transparent_fields(MbAbiCtx *ctx, const MbOwnedField *fields,
                                              size_t count, bool preserve_niche,
                                              uint32_t depth, MbStructPlan *out) {
    uint64_t *offsets = NULL;
    size_t *order = NULL;
    size_t non_1zst_count = 0u;
    size_t primary_idx = 0u;
    uint64_t primary_size = UINT64_C(0);
    uint64_t primary_align = UINT64_C(1);
    MbNiche primary_niche = mb_niche_none();
    bool any_uninhabited = false;
    MbLayErr err = MB_LAY_OK;
    size_t i;

    memset(out, 0, sizeof(*out));
    out->field_count = count;

    if (count > 0u) {
        offsets = (uint64_t *)calloc(count, sizeof(uint64_t));
        order = (size_t *)calloc(count, sizeof(size_t));
        if (offsets == NULL || order == NULL) {
            err = MB_LAY_ERR_OOM;
            goto cleanup;
        }
    }

    for (i = 0u; i < count; ++i) {
        const MbAbiLayout *fl = NULL;
        bool is_1zst;
        err = mb_compute_impl(ctx, fields[i].type_id, depth + 1u, &fl);
        if (err != MB_LAY_OK) {
            goto cleanup;
        }
        offsets[i] = UINT64_C(0);
        order[i] = i;
        if (fl->is_uninhabited) {
            any_uninhabited = true;
        }
        is_1zst = (fl->size == UINT64_C(0) && fl->align == UINT64_C(1));
        if (!is_1zst) {
            ++non_1zst_count;
            if (non_1zst_count > 1u) {
                err = MB_LAY_ERR_TRANSPARENT_MULTI_FIELD;
                goto cleanup;
            }
            primary_idx = i;
            primary_size = fl->size;
            primary_align = fl->align;
            primary_niche = fl->niche;
        }
    }

    (void)primary_idx;
    out->size = primary_size;
    out->align = primary_align;
    out->is_uninhabited = any_uninhabited;
    out->niche = preserve_niche ? primary_niche : mb_niche_none();
    out->field_offsets = offsets;
    out->field_order = order;
    offsets = NULL;
    order = NULL;

cleanup:
    free(offsets);
    free(order);
    return err;
}

static MbLayErr mb_compute_struct(MbAbiCtx *ctx, const MbAbiTypeEntry *entry,
                                  uint32_t depth, MbAbiLayout *lay) {
    MbStructPlan plan;
    MbLayErr err = mb_validate_struct_or_union_repr(entry->repr);
    if (err != MB_LAY_OK) {
        return err;
    }

    if (entry->repr.base == MB_REPR_TRANSPARENT) {
        err = mb_compute_transparent_fields(ctx, entry->fields, entry->field_count,
                                            true, depth, &plan);
    } else {
        bool is_c = (entry->repr.base == MB_REPR_C || entry->repr.has_c);
        err = mb_plan_fields(ctx, entry->fields, entry->field_count,
                             is_c, entry->repr.packed, UINT64_C(0),
                             UINT64_C(1), entry->repr.align, depth, &plan);
    }
    if (err != MB_LAY_OK) {
        return err;
    }

    lay->size = plan.size;
    lay->align = plan.align;
    lay->is_zst = (plan.size == UINT64_C(0));
    lay->is_uninhabited = plan.is_uninhabited;
    lay->niche = plan.niche;
    lay->field_offsets = plan.field_offsets;
    lay->field_order = plan.field_order;
    lay->field_count = plan.field_count;
    return MB_LAY_OK;
}

static MbLayErr mb_compute_union(MbAbiCtx *ctx, const MbAbiTypeEntry *entry,
                                 uint32_t depth, MbAbiLayout *lay) {
    MbLayErr err = mb_validate_struct_or_union_repr(entry->repr);
    uint64_t limit = mb_target_max_object_size(&ctx->target);
    uint64_t max_sz = UINT64_C(0);
    uint64_t max_al = UINT64_C(1);
    uint64_t *offsets = NULL;
    size_t *order = NULL;
    size_t i;

    if (err != MB_LAY_OK) {
        return err;
    }

    if (entry->repr.base == MB_REPR_TRANSPARENT) {
        MbStructPlan plan;
        err = mb_compute_transparent_fields(ctx, entry->fields, entry->field_count,
                                            false, depth, &plan);
        if (err != MB_LAY_OK) {
            return err;
        }
        lay->size = plan.size;
        lay->align = plan.align;
        lay->is_zst = (plan.size == UINT64_C(0));
        lay->is_uninhabited = false;
        lay->niche = mb_niche_none();
        lay->field_offsets = plan.field_offsets;
        lay->field_order = plan.field_order;
        lay->field_count = plan.field_count;
        return MB_LAY_OK;
    }

    if (entry->field_count > 0u) {
        offsets = (uint64_t *)calloc(entry->field_count, sizeof(uint64_t));
        order = (size_t *)calloc(entry->field_count, sizeof(size_t));
        if (offsets == NULL || order == NULL) {
            free(offsets);
            free(order);
            return MB_LAY_ERR_OOM;
        }
    }

    for (i = 0u; i < entry->field_count; ++i) {
        const MbAbiLayout *fl = NULL;
        uint64_t eff_al;
        err = mb_compute_impl(ctx, entry->fields[i].type_id, depth + 1u, &fl);
        if (err != MB_LAY_OK) {
            free(offsets);
            free(order);
            return err;
        }
        offsets[i] = UINT64_C(0);
        order[i] = i;
        eff_al = (entry->repr.packed > UINT64_C(0))
                     ? mb_min_u64(fl->align, entry->repr.packed)
                     : fl->align;
        max_al = mb_max_u64(max_al, eff_al);
        max_sz = mb_max_u64(max_sz, fl->size);
    }

    if (entry->repr.align > UINT64_C(0)) {
        max_al = mb_max_u64(max_al, entry->repr.align);
    }
    if (!mb_checked_align_up(max_sz, max_al, limit, &lay->size)) {
        free(offsets);
        free(order);
        return MB_LAY_ERR_OVERFLOW;
    }
    lay->align = max_al;
    lay->is_zst = (lay->size == UINT64_C(0));
    lay->is_uninhabited = false;
    lay->niche = mb_niche_none();
    lay->field_offsets = offsets;
    lay->field_order = order;
    lay->field_count = entry->field_count;
    return MB_LAY_OK;
}

static void mb_choose_min_disc_tag(const MbAbiTarget *target,
                                   int64_t min_d, int64_t max_d,
                                   uint64_t *out_size, uint64_t *out_align,
                                   bool *out_signed) {
    if (min_d >= INT64_C(0)) {
        *out_signed = false;
        if (max_d <= INT64_C(255)) {
            *out_size = UINT64_C(1);
            *out_align = UINT64_C(1);
        } else if (max_d <= INT64_C(65535)) {
            *out_size = UINT64_C(2);
            *out_align = mb_min_u64(UINT64_C(2), target->max_align);
        } else if (max_d <= INT64_C(4294967295)) {
            *out_size = UINT64_C(4);
            *out_align = mb_min_u64(UINT64_C(4), target->max_align);
        } else {
            *out_size = UINT64_C(8);
            *out_align = mb_min_u64(target->i64_align, target->max_align);
        }
    } else {
        *out_signed = true;
        if (min_d >= INT8_MIN && max_d <= INT64_C(127)) {
            *out_size = UINT64_C(1);
            *out_align = UINT64_C(1);
        } else if (min_d >= INT16_MIN && max_d <= INT64_C(32767)) {
            *out_size = UINT64_C(2);
            *out_align = mb_min_u64(UINT64_C(2), target->max_align);
        } else if (min_d >= INT32_MIN &&
                   max_d <= INT64_C(2147483647)) {
            *out_size = UINT64_C(4);
            *out_align = mb_min_u64(UINT64_C(4), target->max_align);
        } else {
            *out_size = UINT64_C(8);
            *out_align = mb_min_u64(target->i64_align, target->max_align);
        }
    }
}

static void mb_choose_c_enum_tag(const MbAbiTarget *target,
                                 int64_t min_d, int64_t max_d,
                                 uint64_t *out_size, uint64_t *out_align,
                                 bool *out_signed) {
    bool fits_i32 = (min_d >= INT32_MIN &&
                     max_d <= INT64_C(2147483647));
    bool fits_u32 = (min_d >= INT64_C(0) && max_d <= INT64_C(4294967295));
    if (fits_i32) {
        *out_size = target->c_enum_min_size;
        *out_align = mb_min_u64(target->c_enum_min_size, target->max_align);
        *out_signed = true;
    } else if (fits_u32) {
        *out_size = target->c_enum_min_size;
        *out_align = mb_min_u64(target->c_enum_min_size, target->max_align);
        *out_signed = false;
    } else {
        *out_size = UINT64_C(8);
        *out_align = mb_min_u64(target->i64_align, target->max_align);
        *out_signed = (min_d < INT64_C(0));
    }
}

static MbLayErr mb_compute_enum(MbAbiCtx *ctx, const MbAbiTypeEntry *entry,
                                uint32_t depth, MbAbiLayout *lay) {
    const MbRepr repr = entry->repr;
    const size_t vcount = entry->variant_count;
    uint64_t limit = mb_target_max_object_size(&ctx->target);
    MbVariantLayout *vlayouts = NULL;
    int64_t *discs = NULL;
    int64_t min_d = INT64_C(0);
    int64_t max_d = INT64_C(0);
    bool any_fields = false;
    bool int_signed = false;
    MbLayErr err = MB_LAY_OK;
    size_t i;

    /* 1. Validate repr for enum. */
    if (repr.packed != UINT64_C(0)) {
        return MB_LAY_ERR_INVALID_REPR;
    }
    if (repr.align != UINT64_C(0)) {
        if (!mb_is_pow2(repr.align) || repr.align > MB_ABI_MAX_ALIGN) {
            return MB_LAY_ERR_INVALID_REPR;
        }
    }
    if (repr.base == MB_REPR_TRANSPARENT) {
        if (repr.has_c || repr.has_int || repr.align != UINT64_C(0) || vcount != 1u) {
            return MB_LAY_ERR_INVALID_REPR;
        }
    }
    if (repr.has_int) {
        if (!mb_is_valid_int_repr(repr.int_repr, &int_signed)) {
            return MB_LAY_ERR_INVALID_REPR;
        }
        if (vcount == 0u) {
            return MB_LAY_ERR_INVALID_REPR;
        }
    }
    if (repr.has_c && vcount == 0u) {
        return MB_LAY_ERR_INVALID_REPR;
    }

    /* 2. Zero-variant #[repr(Rust)] enum (uninhabited ZST). */
    if (vcount == 0u) {
        lay->size = UINT64_C(0);
        lay->align = mb_max_u64(UINT64_C(1), repr.align);
        lay->is_zst = true;
        lay->is_uninhabited = true;
        lay->niche = mb_niche_none();
        lay->tag_kind = MB_ENUM_TAG_NONE;
        return MB_LAY_OK;
    }

    if (vcount > SIZE_MAX / sizeof(*vlayouts)) {
        return MB_LAY_ERR_OVERFLOW;
    }
    vlayouts = (MbVariantLayout *)calloc(vcount, sizeof(MbVariantLayout));
    discs = (int64_t *)calloc(vcount, sizeof(int64_t));
    if (vlayouts == NULL || discs == NULL) {
        err = MB_LAY_ERR_OOM;
        goto cleanup;
    }

    /* 3. Resolve & validate discriminants. */
    for (i = 0u; i < vcount; ++i) {
        size_t j;
        if (entry->variants[i].has_discriminant) {
            discs[i] = entry->variants[i].discriminant;
        } else if (i == 0u) {
            discs[i] = INT64_C(0);
        } else {
            if (discs[i - 1u] == INT64_MAX) {
                err = MB_LAY_ERR_OVERFLOW;
                goto cleanup;
            }
            discs[i] = discs[i - 1u] + INT64_C(1);
        }
        if (repr.has_int && !mb_disc_fits_int_repr(discs[i], repr.int_repr, &ctx->target)) {
            err = MB_LAY_ERR_OVERFLOW;
            goto cleanup;
        }
        for (j = 0u; j < i; ++j) {
            if (discs[j] == discs[i]) {
                err = MB_LAY_ERR_INVALID_REPR;
                goto cleanup;
            }
        }
        if (i == 0u || discs[i] < min_d) {
            min_d = discs[i];
        }
        if (i == 0u || discs[i] > max_d) {
            max_d = discs[i];
        }
        if (entry->variants[i].field_count > 0u) {
            any_fields = true;
        }
        vlayouts[i].discriminant = discs[i];
        vlayouts[i].tag_encoding = (uint64_t)discs[i];
        vlayouts[i].align = UINT64_C(1);
    }

    /* 4. Single-variant #[repr(transparent)] enum. */
    if (repr.base == MB_REPR_TRANSPARENT) {
        MbStructPlan plan;
        err = mb_compute_transparent_fields(ctx, entry->variants[0].fields,
                                            entry->variants[0].field_count,
                                            true, depth, &plan);
        if (err != MB_LAY_OK) {
            goto cleanup;
        }
        vlayouts[0].size = plan.size;
        vlayouts[0].align = plan.align;
        vlayouts[0].payload_offset = UINT64_C(0);
        vlayouts[0].field_offsets = plan.field_offsets;
        vlayouts[0].field_order = plan.field_order;
        vlayouts[0].field_count = plan.field_count;
        vlayouts[0].is_uninhabited = plan.is_uninhabited;

        lay->size = plan.size;
        lay->align = plan.align;
        lay->is_zst = (plan.size == UINT64_C(0));
        lay->is_uninhabited = plan.is_uninhabited;
        lay->niche = plan.niche;
        lay->tag_kind = MB_ENUM_TAG_NONE;
        lay->variants = vlayouts;
        lay->variant_count = vcount;
        vlayouts = NULL;
        goto cleanup;
    }

    /* 5. Fieldless (unit-only) enums. */
    if (!any_fields) {
        uint64_t tag_sz = UINT64_C(0);
        uint64_t tag_al = UINT64_C(1);
        bool tag_signed = false;
        uint64_t enum_al;

        if (repr.has_int) {
            err = mb_layout_prim(&ctx->target, repr.int_repr, &tag_sz, &tag_al, NULL);
            if (err != MB_LAY_OK) {
                goto cleanup;
            }
            tag_signed = int_signed;
            lay->tag_kind = MB_ENUM_TAG_DIRECT;
        } else if (repr.has_c) {
            mb_choose_c_enum_tag(&ctx->target, min_d, max_d, &tag_sz, &tag_al, &tag_signed);
            lay->tag_kind = MB_ENUM_TAG_DIRECT;
        } else if (vcount == 1u) {
            lay->size = UINT64_C(0);
            lay->align = mb_max_u64(UINT64_C(1), repr.align);
            lay->is_zst = true;
            lay->is_uninhabited = false;
            lay->niche = mb_niche_none();
            lay->tag_kind = MB_ENUM_TAG_NONE;
            lay->variants = vlayouts;
            lay->variant_count = vcount;
            vlayouts = NULL;
            goto cleanup;
        } else {
            mb_choose_min_disc_tag(&ctx->target, min_d, max_d, &tag_sz, &tag_al, &tag_signed);
            lay->tag_kind = MB_ENUM_TAG_DIRECT;
        }

        enum_al = mb_max_u64(tag_al, repr.align);
        if (!mb_checked_align_up(tag_sz, enum_al, limit, &lay->size)) {
            err = MB_LAY_ERR_OVERFLOW;
            goto cleanup;
        }
        lay->align = enum_al;
        lay->is_zst = (lay->size == UINT64_C(0));
        lay->is_uninhabited = false;
        lay->tag_offset = UINT64_C(0);
        lay->tag_size = tag_sz;
        lay->tag_signed = tag_signed;
        if (min_d >= INT64_C(0) && tag_sz <= UINT64_C(8)) {
            lay->niche = mb_niche_from_range(UINT64_C(0), tag_sz,
                                             (uint64_t)min_d, (uint64_t)max_d);
        } else {
            lay->niche = mb_niche_none();
        }
        lay->variants = vlayouts;
        lay->variant_count = vcount;
        vlayouts = NULL;
        goto cleanup;
    }

    /* 6. Data-carrying #[repr(C)] or #[repr(C, int)] enum:
     *    repr(C) struct { tag, union { repr(C) variant_i } }. */
    if (repr.has_c) {
        uint64_t tag_sz = UINT64_C(0);
        uint64_t tag_al = UINT64_C(1);
        bool tag_signed = false;
        uint64_t union_sz = UINT64_C(0);
        uint64_t union_al = UINT64_C(1);
        uint64_t payload_off;
        uint64_t raw_end;
        uint64_t enum_al;

        if (repr.has_int) {
            err = mb_layout_prim(&ctx->target, repr.int_repr, &tag_sz, &tag_al, NULL);
            if (err != MB_LAY_OK) {
                goto cleanup;
            }
            tag_signed = int_signed;
        } else {
            mb_choose_c_enum_tag(&ctx->target, min_d, max_d, &tag_sz, &tag_al, &tag_signed);
        }

        for (i = 0u; i < vcount; ++i) {
            MbStructPlan plan;
            err = mb_plan_fields(ctx, entry->variants[i].fields,
                                 entry->variants[i].field_count,
                                 true, UINT64_C(0), UINT64_C(0),
                                 UINT64_C(1), UINT64_C(0), depth, &plan);
            if (err != MB_LAY_OK) {
                goto cleanup;
            }
            vlayouts[i].size = plan.size;
            vlayouts[i].align = plan.align;
            vlayouts[i].field_offsets = plan.field_offsets;
            vlayouts[i].field_order = plan.field_order;
            vlayouts[i].field_count = plan.field_count;
            vlayouts[i].is_uninhabited = plan.is_uninhabited;
            union_al = mb_max_u64(union_al, plan.align);
            union_sz = mb_max_u64(union_sz, plan.size);
        }

        if (!mb_checked_align_up(union_sz, union_al, limit, &union_sz)) {
            err = MB_LAY_ERR_OVERFLOW;
            goto cleanup;
        }
        if (!mb_checked_align_up(tag_sz, union_al, limit, &payload_off)) {
            err = MB_LAY_ERR_OVERFLOW;
            goto cleanup;
        }
        if (!mb_checked_add(payload_off, union_sz, limit, &raw_end)) {
            err = MB_LAY_ERR_OVERFLOW;
            goto cleanup;
        }
        enum_al = mb_max_u64(mb_max_u64(tag_al, union_al), repr.align);
        if (!mb_checked_align_up(raw_end, enum_al, limit, &lay->size)) {
            err = MB_LAY_ERR_OVERFLOW;
            goto cleanup;
        }

        for (i = 0u; i < vcount; ++i) {
            size_t f;
            vlayouts[i].payload_offset = payload_off;
            for (f = 0u; f < vlayouts[i].field_count; ++f) {
                uint64_t shifted;
                if (!mb_checked_add(vlayouts[i].field_offsets[f], payload_off, limit, &shifted)) {
                    err = MB_LAY_ERR_OVERFLOW;
                    goto cleanup;
                }
                vlayouts[i].field_offsets[f] = shifted;
            }
        }

        lay->align = enum_al;
        lay->is_zst = (lay->size == UINT64_C(0));
        lay->is_uninhabited = false;
        lay->tag_kind = MB_ENUM_TAG_DIRECT;
        lay->tag_offset = UINT64_C(0);
        lay->tag_size = tag_sz;
        lay->tag_signed = tag_signed;
        if (min_d >= INT64_C(0) && tag_sz <= UINT64_C(8)) {
            lay->niche = mb_niche_from_range(UINT64_C(0), tag_sz,
                                             (uint64_t)min_d, (uint64_t)max_d);
        } else {
            lay->niche = mb_niche_none();
        }
        lay->variants = vlayouts;
        lay->variant_count = vcount;
        vlayouts = NULL;
        goto cleanup;
    }

    /* 7. Data-carrying #[repr(int)] (without C):
     *    repr(C) union of repr(C) structs { tag, fields... } per variant. */
    if (repr.has_int) {
        uint64_t tag_sz = UINT64_C(0);
        uint64_t tag_al = UINT64_C(1);
        uint64_t max_vsz = UINT64_C(0);
        uint64_t max_val = UINT64_C(1);
        uint64_t enum_al;

        err = mb_layout_prim(&ctx->target, repr.int_repr, &tag_sz, &tag_al, NULL);
        if (err != MB_LAY_OK) {
            goto cleanup;
        }
        max_vsz = tag_sz;
        max_val = tag_al;

        for (i = 0u; i < vcount; ++i) {
            MbStructPlan plan;
            err = mb_plan_fields(ctx, entry->variants[i].fields,
                                 entry->variants[i].field_count,
                                 true, UINT64_C(0), tag_sz,
                                 tag_al, UINT64_C(0), depth, &plan);
            if (err != MB_LAY_OK) {
                goto cleanup;
            }
            vlayouts[i].size = plan.size;
            vlayouts[i].align = plan.align;
            vlayouts[i].payload_offset = (plan.field_count > 0u) ? plan.field_offsets[0] : tag_sz;
            vlayouts[i].field_offsets = plan.field_offsets;
            vlayouts[i].field_order = plan.field_order;
            vlayouts[i].field_count = plan.field_count;
            vlayouts[i].is_uninhabited = plan.is_uninhabited;
            max_vsz = mb_max_u64(max_vsz, plan.size);
            max_val = mb_max_u64(max_val, plan.align);
        }

        enum_al = mb_max_u64(max_val, repr.align);
        if (!mb_checked_align_up(max_vsz, enum_al, limit, &lay->size)) {
            err = MB_LAY_ERR_OVERFLOW;
            goto cleanup;
        }
        lay->align = enum_al;
        lay->is_zst = (lay->size == UINT64_C(0));
        lay->is_uninhabited = false;
        lay->tag_kind = MB_ENUM_TAG_DIRECT;
        lay->tag_offset = UINT64_C(0);
        lay->tag_size = tag_sz;
        lay->tag_signed = int_signed;
        if (min_d >= INT64_C(0) && tag_sz <= UINT64_C(8)) {
            lay->niche = mb_niche_from_range(UINT64_C(0), tag_sz,
                                             (uint64_t)min_d, (uint64_t)max_d);
        } else {
            lay->niche = mb_niche_none();
        }
        lay->variants = vlayouts;
        lay->variant_count = vcount;
        vlayouts = NULL;
        goto cleanup;
    }

    /* 8. Data-carrying #[repr(Rust)] enum:
     *    - Eliminates uninhabited variants (e.g. Result<T, !> == T)
     *    - Applies single-data-variant niche optimization (Option<NonNull>,
     *      Option<NonZeroU32>, Option<bool>, Option<char>, Option<Option<bool>>)
     *    - Otherwise lays out compact tagged union with tag at offset 0. */
    {
        if (vcount > SIZE_MAX / sizeof(MbStructPlan)) {
            err = MB_LAY_ERR_OVERFLOW;
            goto cleanup;
        }
        MbStructPlan *plans = (MbStructPlan *)calloc(vcount, sizeof(MbStructPlan));
        size_t inhabited_count = 0u;
        size_t only_inhabited = 0u;
        size_t non_zst_count = 0u;
        size_t data_variant = 0u;
        uint64_t max_inhabited_align = UINT64_C(1);

        if (plans == NULL) {
            err = MB_LAY_ERR_OOM;
            goto cleanup;
        }

        for (i = 0u; i < vcount; ++i) {
            err = mb_plan_fields(ctx, entry->variants[i].fields,
                                 entry->variants[i].field_count,
                                 false, UINT64_C(0), UINT64_C(0),
                                 UINT64_C(1), UINT64_C(0), depth, &plans[i]);
            if (err != MB_LAY_OK) {
                size_t k;
                for (k = 0u; k < i; ++k) {
                    mb_struct_plan_free(&plans[k]);
                }
                free(plans);
                goto cleanup;
            }
            if (!plans[i].is_uninhabited) {
                ++inhabited_count;
                only_inhabited = i;
                max_inhabited_align = mb_max_u64(max_inhabited_align, plans[i].align);
                if (plans[i].size > UINT64_C(0)) {
                    ++non_zst_count;
                    data_variant = i;
                }
            }
        }

        if (inhabited_count == 0u) {
            for (i = 0u; i < vcount; ++i) {
                vlayouts[i].is_uninhabited = true;
                vlayouts[i].field_offsets = plans[i].field_offsets;
                vlayouts[i].field_order = plans[i].field_order;
                vlayouts[i].field_count = plans[i].field_count;
                plans[i].field_offsets = NULL;
                plans[i].field_order = NULL;
            }
            free(plans);
            lay->size = UINT64_C(0);
            lay->align = mb_max_u64(UINT64_C(1), repr.align);
            lay->is_zst = true;
            lay->is_uninhabited = true;
            lay->niche = mb_niche_none();
            lay->tag_kind = MB_ENUM_TAG_NONE;
            lay->variants = vlayouts;
            lay->variant_count = vcount;
            vlayouts = NULL;
            goto cleanup;
        }

        if (inhabited_count == 1u) {
            uint64_t enum_al = mb_max_u64(plans[only_inhabited].align, repr.align);
            if (!mb_checked_align_up(plans[only_inhabited].size, enum_al, limit, &lay->size)) {
                for (i = 0u; i < vcount; ++i) {
                    mb_struct_plan_free(&plans[i]);
                }
                free(plans);
                err = MB_LAY_ERR_OVERFLOW;
                goto cleanup;
            }
            for (i = 0u; i < vcount; ++i) {
                vlayouts[i].size = plans[i].size;
                vlayouts[i].align = plans[i].align;
                vlayouts[i].payload_offset = UINT64_C(0);
                vlayouts[i].field_offsets = plans[i].field_offsets;
                vlayouts[i].field_order = plans[i].field_order;
                vlayouts[i].field_count = plans[i].field_count;
                vlayouts[i].is_uninhabited = plans[i].is_uninhabited;
                plans[i].field_offsets = NULL;
                plans[i].field_order = NULL;
            }
            lay->align = enum_al;
            lay->is_zst = (lay->size == UINT64_C(0));
            lay->is_uninhabited = false;
            lay->niche = plans[only_inhabited].niche;
            lay->tag_kind = MB_ENUM_TAG_NONE;
            lay->variants = vlayouts;
            lay->variant_count = vcount;
            free(plans);
            vlayouts = NULL;
            goto cleanup;
        }

        /* Try niche optimization when exactly 1 inhabited variant has size > 0. */
        if (non_zst_count == 1u) {
            const MbNiche *dn = &plans[data_variant].niche;
            uint64_t other_count = (uint64_t)(inhabited_count - 1u);
            if (dn->present && dn->niche_count >= other_count) {
                uint64_t enum_al = mb_max_u64(max_inhabited_align, repr.align);
                uint64_t new_start = dn->valid_start;
                uint64_t new_end = dn->valid_end;

                if (!mb_checked_align_up(plans[data_variant].size, enum_al, limit, &lay->size)) {
                    for (i = 0u; i < vcount; ++i) {
                        mb_struct_plan_free(&plans[i]);
                    }
                    free(plans);
                    err = MB_LAY_ERR_OVERFLOW;
                    goto cleanup;
                }

                for (i = 0u; i < vcount; ++i) {
                    vlayouts[i].size = plans[i].size;
                    vlayouts[i].align = plans[i].align;
                    vlayouts[i].payload_offset = UINT64_C(0);
                    vlayouts[i].field_offsets = plans[i].field_offsets;
                    vlayouts[i].field_order = plans[i].field_order;
                    vlayouts[i].field_count = plans[i].field_count;
                    vlayouts[i].is_uninhabited = plans[i].is_uninhabited;
                    plans[i].field_offsets = NULL;
                    plans[i].field_order = NULL;

                    if (i == data_variant || vlayouts[i].is_uninhabited) {
                        continue;
                    }
                    if (dn->is_u128_nonzero) {
                        vlayouts[i].tag_encoding = UINT64_C(0);
                    } else if (new_start > UINT64_C(0)) {
                        --new_start;
                        vlayouts[i].tag_encoding = new_start;
                    } else {
                        ++new_end;
                        vlayouts[i].tag_encoding = new_end;
                    }
                }

                lay->align = enum_al;
                lay->is_zst = (lay->size == UINT64_C(0));
                lay->is_uninhabited = false;
                lay->tag_kind = MB_ENUM_TAG_NICHE;
                lay->tag_offset = dn->offset;
                lay->tag_size = dn->scalar_size;
                lay->tag_signed = false;
                lay->niche_data_variant = data_variant;
                if (dn->is_u128_nonzero) {
                    lay->niche = mb_niche_none();
                } else {
                    lay->niche = mb_niche_from_range(dn->offset, dn->scalar_size,
                                                     new_start, new_end);
                }
                lay->variants = vlayouts;
                lay->variant_count = vcount;
                free(plans);
                vlayouts = NULL;
                goto cleanup;
            }
        }

        /* No niche folding possible: free payload plans and re-plan with prefix tag. */
        for (i = 0u; i < vcount; ++i) {
            mb_struct_plan_free(&plans[i]);
        }
        free(plans);

        {
            uint64_t tag_sz;
            uint64_t tag_al;
            bool tag_signed = false;
            uint64_t max_vsz;
            uint64_t max_val;
            uint64_t enum_al;
            uint64_t next_tag = UINT64_C(0);

            mb_choose_min_disc_tag(&ctx->target, INT64_C(0),
                                   (int64_t)(inhabited_count - 1u),
                                   &tag_sz, &tag_al, &tag_signed);
            max_vsz = tag_sz;
            max_val = tag_al;

            for (i = 0u; i < vcount; ++i) {
                MbStructPlan plan;
                err = mb_plan_fields(ctx, entry->variants[i].fields,
                                     entry->variants[i].field_count,
                                     false, UINT64_C(0), tag_sz,
                                     tag_al, UINT64_C(0), depth, &plan);
                if (err != MB_LAY_OK) {
                    goto cleanup;
                }
                vlayouts[i].size = plan.size;
                vlayouts[i].align = plan.align;
                vlayouts[i].field_offsets = plan.field_offsets;
                vlayouts[i].field_order = plan.field_order;
                vlayouts[i].field_count = plan.field_count;
                vlayouts[i].is_uninhabited = plan.is_uninhabited;
                if (!plan.is_uninhabited) {
                    vlayouts[i].tag_encoding = next_tag++;
                    vlayouts[i].payload_offset = (plan.field_count > 0u)
                                                     ? plan.field_offsets[plan.field_order[0]]
                                                     : tag_sz;
                    max_vsz = mb_max_u64(max_vsz, plan.size);
                    max_val = mb_max_u64(max_val, plan.align);
                }
            }

            enum_al = mb_max_u64(max_val, repr.align);
            if (!mb_checked_align_up(max_vsz, enum_al, limit, &lay->size)) {
                err = MB_LAY_ERR_OVERFLOW;
                goto cleanup;
            }
            lay->align = enum_al;
            lay->is_zst = (lay->size == UINT64_C(0));
            lay->is_uninhabited = false;
            lay->tag_kind = MB_ENUM_TAG_DIRECT;
            lay->tag_offset = UINT64_C(0);
            lay->tag_size = tag_sz;
            lay->tag_signed = false;
            lay->niche = mb_niche_from_range(UINT64_C(0), tag_sz,
                                             UINT64_C(0), (uint64_t)(inhabited_count - 1u));
            lay->variants = vlayouts;
            lay->variant_count = vcount;
            vlayouts = NULL;
        }
    }

cleanup:
    free(discs);
    if (vlayouts != NULL) {
        for (i = 0u; i < vcount; ++i) {
            free(vlayouts[i].field_offsets);
            free(vlayouts[i].field_order);
        }
        free(vlayouts);
    }
    return err;
}

static MbLayErr mb_compute_impl(MbAbiCtx *ctx, MbAbiTypeId ty, uint32_t depth,
                                const MbAbiLayout **out_layout) {
    MbAbiTypeEntry *entry;
    MbAbiLayout *lay;
    MbLayErr err = MB_LAY_OK;
    uint64_t limit;

    if (ctx == NULL || ty >= ctx->type_count) {
        return MB_LAY_ERR_INVALID_ID;
    }
    if (depth > MB_ABI_MAX_DEPTH) {
        return MB_LAY_ERR_DEPTH_LIMIT;
    }

    entry = &ctx->types[ty];
    if (entry->state == MB_LAY_STATE_DONE) {
        if (out_layout != NULL) {
            *out_layout = entry->layout;
        }
        return MB_LAY_OK;
    }
    if (entry->state == MB_LAY_STATE_COMPUTING) {
        return MB_LAY_ERR_CYCLE;
    }
    if (entry->kind == MB_ABI_TY_INCOMPLETE) {
        return MB_LAY_ERR_INCOMPLETE_TYPE;
    }

    entry->state = MB_LAY_STATE_COMPUTING;
    lay = (MbAbiLayout *)calloc(1u, sizeof(MbAbiLayout));
    if (lay == NULL) {
        entry->state = MB_LAY_STATE_UNVISITED;
        return MB_LAY_ERR_OOM;
    }
    lay->owner = ctx;
    lay->type_id = ty;
    lay->align = UINT64_C(1);
    lay->niche = mb_niche_none();
    limit = mb_target_max_object_size(&ctx->target);

    switch (entry->kind) {
    case MB_ABI_TY_PRIM:
        err = mb_layout_prim(&ctx->target, entry->prim, &lay->size, &lay->align, &lay->niche);
        if (err == MB_LAY_OK) {
            lay->is_zst = (lay->size == UINT64_C(0));
            lay->is_uninhabited = (entry->prim == MB_ABI_PRIM_NEVER);
        }
        break;

    case MB_ABI_TY_RAW_PTR:
        lay->size = entry->is_fat ? (ctx->target.ptr_size * UINT64_C(2)) : ctx->target.ptr_size;
        lay->align = mb_min_u64(ctx->target.ptr_align, ctx->target.max_align);
        lay->is_zst = false;
        lay->niche = mb_niche_none();
        break;

    case MB_ABI_TY_REF:
    case MB_ABI_TY_NONNULL:
        lay->size = entry->is_fat ? (ctx->target.ptr_size * UINT64_C(2)) : ctx->target.ptr_size;
        lay->align = mb_min_u64(ctx->target.ptr_align, ctx->target.max_align);
        lay->is_zst = false;
        lay->niche = mb_niche_from_range(UINT64_C(0), ctx->target.ptr_size,
                                         UINT64_C(1), mb_scalar_max(ctx->target.ptr_size));
        break;

    case MB_ABI_TY_FN_PTR:
        lay->size = ctx->target.ptr_size;
        lay->align = mb_min_u64(ctx->target.ptr_align, ctx->target.max_align);
        lay->is_zst = false;
        lay->niche = mb_niche_from_range(UINT64_C(0), ctx->target.ptr_size,
                                         UINT64_C(1), mb_scalar_max(ctx->target.ptr_size));
        break;

    case MB_ABI_TY_PHANTOM:
        lay->size = UINT64_C(0);
        lay->align = UINT64_C(1);
        lay->is_zst = true;
        lay->niche = mb_niche_none();
        break;

    case MB_ABI_TY_MAYBE_UNINIT: {
        const MbAbiLayout *inner = NULL;
        err = mb_compute_impl(ctx, entry->inner_ty, depth + 1u, &inner);
        if (err == MB_LAY_OK) {
            lay->size = inner->size;
            lay->align = inner->align;
            lay->is_zst = inner->is_zst;
            lay->is_uninhabited = false;
            lay->niche = mb_niche_none();
        }
        break;
    }

    case MB_ABI_TY_ARRAY: {
        const MbAbiLayout *elem = NULL;
        err = mb_compute_impl(ctx, entry->inner_ty, depth + 1u, &elem);
        if (err == MB_LAY_OK) {
            uint64_t total_sz;
            if (!mb_checked_mul(elem->size, entry->array_len, limit, &total_sz)) {
                err = MB_LAY_ERR_OVERFLOW;
            } else {
                lay->size = total_sz;
                lay->align = elem->align;
                lay->is_zst = (total_sz == UINT64_C(0));
                lay->is_uninhabited = (entry->array_len > UINT64_C(0) && elem->is_uninhabited);
                lay->niche = (entry->array_len > UINT64_C(0)) ? elem->niche : mb_niche_none();
            }
        }
        break;
    }

    case MB_ABI_TY_TUPLE: {
        MbStructPlan plan;
        err = mb_plan_fields(ctx, entry->fields, entry->field_count,
                             false, UINT64_C(0), UINT64_C(0),
                             UINT64_C(1), UINT64_C(0), depth, &plan);
        if (err == MB_LAY_OK) {
            lay->size = plan.size;
            lay->align = plan.align;
            lay->is_zst = (plan.size == UINT64_C(0));
            lay->is_uninhabited = plan.is_uninhabited;
            lay->niche = plan.niche;
            lay->field_offsets = plan.field_offsets;
            lay->field_order = plan.field_order;
            lay->field_count = plan.field_count;
        }
        break;
    }

    case MB_ABI_TY_STRUCT:
        err = mb_compute_struct(ctx, entry, depth, lay);
        break;

    case MB_ABI_TY_UNION:
        err = mb_compute_union(ctx, entry, depth, lay);
        break;

    case MB_ABI_TY_ENUM:
        err = mb_compute_enum(ctx, entry, depth, lay);
        break;

    case MB_ABI_TY_INCOMPLETE:
        err = MB_LAY_ERR_INCOMPLETE_TYPE;
        break;
    }

    if (err != MB_LAY_OK) {
        mb_free_layout(lay);
        entry->state = MB_LAY_STATE_UNVISITED;
        return err;
    }

    entry->layout = lay;
    entry->state = MB_LAY_STATE_DONE;
    if (out_layout != NULL) {
        *out_layout = lay;
    }
    return MB_LAY_OK;
}

MbLayErr mb_layout_compute(MbAbiCtx *ctx, MbAbiTypeId ty,
                           const MbAbiLayout **out_layout) {
    return mb_compute_impl(ctx, ty, 0u, out_layout);
}

/* =========================================================================
 * Nested offset_of!(T, a.b.c)
 * ========================================================================= */

static bool mb_seg_equals(const char *name, const char *seg, size_t seg_len) {
    if (name == NULL) {
        return false;
    }
    return strlen(name) == seg_len && memcmp(name, seg, seg_len) == 0;
}

MbLayErr mb_layout_offset_of(const MbAbiLayout *layout, const char *field_path,
                             uint64_t *out_offset) {
    const MbAbiCtx *ctx;
    const MbAbiLayout *cur_lay;
    uint64_t total_off = UINT64_C(0);
    uint64_t limit;
    const char *p;

    if (layout == NULL || layout->owner == NULL || out_offset == NULL) {
        return MB_LAY_ERR_INVALID_ID;
    }
    if (field_path == NULL || field_path[0] == '\0') {
        return MB_LAY_ERR_EMPTY_PATH;
    }

    ctx = layout->owner;
    cur_lay = layout;
    limit = mb_target_max_object_size(&ctx->target);
    p = field_path;

    while (*p != '\0') {
        const char *dot = strchr(p, '.');
        size_t seg_len = (dot != NULL) ? (size_t)(dot - p) : strlen(p);
        const MbAbiTypeEntry *entry;

        if (seg_len == 0u) {
            return MB_LAY_ERR_EMPTY_PATH;
        }
        if (cur_lay->type_id >= ctx->type_count) {
            return MB_LAY_ERR_INVALID_ID;
        }
        entry = &ctx->types[cur_lay->type_id];

        if (entry->kind == MB_ABI_TY_STRUCT || entry->kind == MB_ABI_TY_UNION ||
            entry->kind == MB_ABI_TY_TUPLE) {
            size_t found = entry->field_count;
            size_t i;
            MbAbiTypeId next_ty;
            uint64_t next_off;

            for (i = 0u; i < entry->field_count; ++i) {
                if (mb_seg_equals(entry->fields[i].name, p, seg_len)) {
                    found = i;
                    break;
                }
            }
            if (found == entry->field_count) {
                return MB_LAY_ERR_UNKNOWN_FIELD;
            }
            if (!mb_checked_add(total_off, cur_lay->field_offsets[found], limit, &next_off)) {
                return MB_LAY_ERR_OVERFLOW;
            }
            total_off = next_off;
            next_ty = entry->fields[found].type_id;
            if (next_ty >= ctx->type_count || ctx->types[next_ty].state != MB_LAY_STATE_DONE) {
                return MB_LAY_ERR_INVALID_ID;
            }
            cur_lay = ctx->types[next_ty].layout;
        } else if (entry->kind == MB_ABI_TY_ARRAY) {
            uint64_t idx = UINT64_C(0);
            uint64_t elem_off;
            uint64_t next_off;
            const MbAbiLayout *elem_lay;

            if (!mb_parse_index_segment(p, seg_len, &idx) || idx >= entry->array_len) {
                return MB_LAY_ERR_UNKNOWN_FIELD;
            }
            if (entry->inner_ty >= ctx->type_count ||
                ctx->types[entry->inner_ty].state != MB_LAY_STATE_DONE) {
                return MB_LAY_ERR_INVALID_ID;
            }
            elem_lay = ctx->types[entry->inner_ty].layout;
            if (!mb_checked_mul(idx, elem_lay->size, limit, &elem_off)) {
                return MB_LAY_ERR_OVERFLOW;
            }
            if (!mb_checked_add(total_off, elem_off, limit, &next_off)) {
                return MB_LAY_ERR_OVERFLOW;
            }
            total_off = next_off;
            cur_lay = elem_lay;
        } else if (entry->kind == MB_ABI_TY_ENUM) {
            size_t v_idx = entry->variant_count;
            size_t i;
            const char *f_seg;
            const char *f_dot;
            size_t f_len;
            size_t f_idx;
            MbAbiTypeId next_ty;
            uint64_t next_off;

            for (i = 0u; i < entry->variant_count; ++i) {
                if (mb_seg_equals(entry->variants[i].name, p, seg_len)) {
                    v_idx = i;
                    break;
                }
            }
            if (v_idx == entry->variant_count) {
                return MB_LAY_ERR_UNKNOWN_FIELD;
            }
            if (dot == NULL || dot[1] == '\0') {
                return MB_LAY_ERR_EMPTY_PATH;
            }
            f_seg = dot + 1;
            f_dot = strchr(f_seg, '.');
            f_len = (f_dot != NULL) ? (size_t)(f_dot - f_seg) : strlen(f_seg);
            if (f_len == 0u) {
                return MB_LAY_ERR_EMPTY_PATH;
            }

            f_idx = entry->variants[v_idx].field_count;
            for (i = 0u; i < entry->variants[v_idx].field_count; ++i) {
                if (mb_seg_equals(entry->variants[v_idx].fields[i].name, f_seg, f_len)) {
                    f_idx = i;
                    break;
                }
            }
            if (f_idx == entry->variants[v_idx].field_count) {
                return MB_LAY_ERR_UNKNOWN_FIELD;
            }
            if (!mb_checked_add(total_off, cur_lay->variants[v_idx].field_offsets[f_idx],
                                limit, &next_off)) {
                return MB_LAY_ERR_OVERFLOW;
            }
            total_off = next_off;
            next_ty = entry->variants[v_idx].fields[f_idx].type_id;
            if (next_ty >= ctx->type_count || ctx->types[next_ty].state != MB_LAY_STATE_DONE) {
                return MB_LAY_ERR_INVALID_ID;
            }
            cur_lay = ctx->types[next_ty].layout;
            dot = f_dot;
        } else {
            return MB_LAY_ERR_NOT_AGGREGATE;
        }

        if (dot == NULL) {
            break;
        }
        p = dot + 1;
        if (*p == '\0') {
            return MB_LAY_ERR_EMPTY_PATH;
        }
    }

    *out_offset = total_off;
    return MB_LAY_OK;
}

MbLayErr mb_layout_offset_of_by_id(MbAbiCtx *ctx, MbAbiTypeId ty,
                                   const char *field_path, uint64_t *out_offset) {
    const MbAbiLayout *lay = NULL;
    MbLayErr err = mb_layout_compute(ctx, ty, &lay);
    if (err != MB_LAY_OK) {
        return err;
    }
    return mb_layout_offset_of(lay, field_path, out_offset);
}

/* =========================================================================
 * transmute<Src, Dst> Validator
 * ========================================================================= */

MbLayErr mb_layout_check_transmute(MbAbiCtx *ctx, MbAbiTypeId src_ty,
                                   MbAbiTypeId dst_ty,
                                   MbTransmuteReport *out_report) {
    const MbAbiLayout *src = NULL;
    const MbAbiLayout *dst = NULL;
    MbLayErr err;

    err = mb_layout_compute(ctx, src_ty, &src);
    if (err != MB_LAY_OK) {
        return err;
    }
    err = mb_layout_compute(ctx, dst_ty, &dst);
    if (err != MB_LAY_OK) {
        return err;
    }

    if (out_report != NULL) {
        out_report->src_size = src->size;
        out_report->src_align = src->align;
        out_report->dst_size = dst->size;
        out_report->dst_align = dst->align;
        out_report->size_matches = (src->size == dst->size);
        out_report->align_compatible = (src->align >= dst->align);
    }

    return (src->size == dst->size) ? MB_LAY_OK : MB_LAY_ERR_TRANSMUTE_SIZE_MISMATCH;
}

/* =========================================================================
 * Portable ISO C99 Static Assert Emitter
 * ========================================================================= */

typedef struct MbStrBuf {
    char  *buf;
    size_t cap;
    size_t len;
} MbStrBuf;

static void mb_sb_putc(MbStrBuf *sb, char c) {
    if (sb->len == SIZE_MAX) {
        return;
    }
    if (sb->buf != NULL && sb->cap > 0u && sb->len + 1u < sb->cap) {
        sb->buf[sb->len] = c;
    }
    sb->len += 1u;
}

static void mb_sb_puts(MbStrBuf *sb, const char *s) {
    size_t i;
    for (i = 0u; s[i] != '\0'; ++i) {
        mb_sb_putc(sb, s[i]);
    }
}

static void mb_sb_puts_ident(MbStrBuf *sb, const char *s) {
    size_t i;
    for (i = 0u; s[i] != '\0'; ++i) {
        char c = s[i];
        bool ok = ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
                   (c >= '0' && c <= '9') || c == '_');
        mb_sb_putc(sb, ok ? c : '_');
    }
}

static void mb_sb_put_u64(MbStrBuf *sb, uint64_t val) {
    char tmp[32];
    size_t pos = 0u;
    size_t i;

    if (val == UINT64_C(0)) {
        mb_sb_putc(sb, '0');
        return;
    }
    while (val > UINT64_C(0) && pos < sizeof(tmp)) {
        tmp[pos++] = (char)('0' + (int)(val % UINT64_C(10)));
        val /= UINT64_C(10);
    }
    for (i = 0u; i < pos; ++i) {
        mb_sb_putc(sb, tmp[pos - 1u - i]);
    }
}

static bool mb_is_c_ident(const char *s) {
    size_t i;
    if (s == NULL || s[0] == '\0') {
        return false;
    }
    if (!((s[0] >= 'a' && s[0] <= 'z') || (s[0] >= 'A' && s[0] <= 'Z') || s[0] == '_')) {
        return false;
    }
    for (i = 1u; s[i] != '\0'; ++i) {
        char c = s[i];
        if (!((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
              (c >= '0' && c <= '9') || c == '_')) {
            return false;
        }
    }
    return true;
}

MbLayErr mb_layout_emit_c99_asserts(MbAbiCtx *ctx, MbAbiTypeId ty,
                                    const char *c_type_name,
                                    char *buf, size_t buf_cap,
                                    size_t *out_len) {
    const MbAbiLayout *lay = NULL;
    const MbAbiTypeEntry *entry;
    const char *type_name;
    MbStrBuf sb;
    MbLayErr err;

    err = mb_layout_compute(ctx, ty, &lay);
    if (err != MB_LAY_OK) {
        return err;
    }
    entry = &ctx->types[ty];
    type_name = (c_type_name != NULL && c_type_name[0] != '\0')
                    ? c_type_name
                    : entry->name;
    if (type_name == NULL || type_name[0] == '\0') {
        return MB_LAY_ERR_EMPTY_PATH;
    }

    sb.buf = buf;
    sb.cap = buf_cap;
    sb.len = 0u;

    /* typedef char mb_assert_size_Foo[(sizeof(Foo) == 24) ? 1 : -1]; */
    mb_sb_puts(&sb, "typedef char mb_assert_size_");
    mb_sb_puts_ident(&sb, type_name);
    mb_sb_puts(&sb, "[(sizeof(");
    mb_sb_puts(&sb, type_name);
    mb_sb_puts(&sb, ") == ");
    mb_sb_put_u64(&sb, lay->size);
    mb_sb_puts(&sb, ") ? 1 : -1];\n");

    if (entry->kind == MB_ABI_TY_STRUCT || entry->kind == MB_ABI_TY_UNION) {
        size_t i;
        for (i = 0u; i < entry->field_count; ++i) {
            const char *fname = entry->fields[i].name;
            if (!mb_is_c_ident(fname)) {
                continue;
            }
            mb_sb_puts(&sb, "typedef char mb_assert_offset_");
            mb_sb_puts_ident(&sb, type_name);
            mb_sb_putc(&sb, '_');
            mb_sb_puts_ident(&sb, fname);
            mb_sb_puts(&sb, "[(offsetof(");
            mb_sb_puts(&sb, type_name);
            mb_sb_puts(&sb, ", ");
            mb_sb_puts(&sb, fname);
            mb_sb_puts(&sb, ") == ");
            mb_sb_put_u64(&sb, lay->field_offsets[i]);
            mb_sb_puts(&sb, ") ? 1 : -1];\n");
        }
    }

    if (buf != NULL && buf_cap > 0u) {
        size_t nul_pos = (sb.len < buf_cap) ? sb.len : (buf_cap - 1u);
        buf[nul_pos] = '\0';
    }
    if (out_len != NULL) {
        *out_len = sb.len;
    }
    if (sb.len == SIZE_MAX) {
        return MB_LAY_ERR_OVERFLOW;
    }
    if (buf == NULL || buf_cap == 0u) {
        return MB_LAY_OK;
    }
    return (sb.len < buf_cap) ? MB_LAY_OK : MB_LAY_ERR_BUF_TOO_SMALL;
}
