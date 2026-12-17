#include "core_prelude.h"

#include <string.h>

/* -------------------------------------------------------------------------
 * Internal ASCII & slice comparison helpers (strict ISO C99, zero UB)
 * ------------------------------------------------------------------------- */

static bool mb_is_space(char c) {
    return c == ' ' || c == '\t' || c == '\n' || c == '\r';
}

static bool mb_is_ident_start(char c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_';
}

static bool mb_is_ident_cont(char c) {
    return mb_is_ident_start(c) || (c >= '0' && c <= '9');
}

static bool mb_slice_eq_cstr(const char *ptr, size_t len, const char *cstr) {
    size_t clen;
    if (cstr == NULL) {
        return false;
    }
    clen = strlen(cstr);
    if (len != clen) {
        return false;
    }
    if (len == 0u) {
        return true;
    }
    return memcmp(ptr, cstr, len) == 0;
}

static bool mb_slice_starts_with(const char *ptr, size_t len, const char *prefix) {
    size_t plen = strlen(prefix);
    if (len < plen) {
        return false;
    }
    if (plen == 0u) {
        return true;
    }
    return memcmp(ptr, prefix, plen) == 0;
}

static bool mb_validate_ident_segment(const char *ptr, size_t len) {
    size_t i;
    if (ptr == NULL || len == 0u) {
        return false;
    }
    if (!mb_is_ident_start(ptr[0])) {
        return false;
    }
    for (i = 1u; i < len; ++i) {
        if (!mb_is_ident_cont(ptr[i])) {
            return false;
        }
    }
    return true;
}

/* -------------------------------------------------------------------------
 * Path normalization
 * ------------------------------------------------------------------------- */

bool mb_core_parse_path(const char *path, MbCorePathParts *out) {
    const char *start;
    const char *end;
    const char *gen_open = NULL;
    const char *p;
    size_t len;
    const char *last_sep = NULL;
    const char *seg_start;

    if (out == NULL) {
        return false;
    }
    *out = (MbCorePathParts){0};
    if (path == NULL) {
        return false;
    }

    start = path;
    while (*start != '\0' && mb_is_space(*start)) {
        ++start;
    }
    end = start + strlen(start);
    while (end > start && mb_is_space(*(end - 1))) {
        --end;
    }
    if (start == end) {
        return false;
    }

    /* Strip optional leading "::" */
    if ((size_t)(end - start) >= 2u && start[0] == ':' && start[1] == ':') {
        start += 2;
        if (start == end) {
            return false;
        }
    }

    /* Strip optional trailing generic arguments "<...>" or turbofish "::<...>" */
    for (p = start; p < end; ++p) {
        if (*p == '<') {
            gen_open = p;
            break;
        }
    }
    if (gen_open != NULL) {
        size_t depth = 0u;
        const char *q;
        bool closed = false;
        for (q = gen_open; q < end; ++q) {
            if (*q == '<') {
                ++depth;
            } else if (*q == '>') {
                if (depth == 0u) {
                    return false;
                }
                --depth;
                if (depth == 0u) {
                    const char *after = q + 1;
                    while (after < end && mb_is_space(*after)) {
                        ++after;
                    }
                    if (after != end) {
                        return false;
                    }
                    closed = true;
                    break;
                }
            }
        }
        if (!closed || depth != 0u) {
            return false;
        }
        end = gen_open;
        while (end > start && mb_is_space(*(end - 1))) {
            --end;
        }
        /* Strip optional turbofish "::" before "<...>" */
        if ((size_t)(end - start) >= 2u && *(end - 2) == ':' && *(end - 1) == ':') {
            end -= 2;
        }
        if (start == end) {
            return false;
        }
    }

    len = (size_t)(end - start);

    /* Validate all "::"-separated path segments and find the last separator */
    seg_start = start;
    for (p = start; p < end; ++p) {
        if (*p == ':') {
            if ((size_t)(end - p) < 2u || p[1] != ':') {
                return false;
            }
            if (!mb_validate_ident_segment(seg_start, (size_t)(p - seg_start))) {
                return false;
            }
            last_sep = p;
            p += 1; /* loop ++p advances past second ':' */
            seg_start = p + 1;
        }
    }
    if (!mb_validate_ident_segment(seg_start, (size_t)(end - seg_start))) {
        return false;
    }

    out->has_generics = gen_open != NULL;
    /* Identify optional leading crate prefix: core::, alloc::, std:: */
    if (mb_slice_starts_with(start, len, "core::")) {
        out->crate_kind = MB_CRATE_CORE;
        start += 6;
    } else if (mb_slice_starts_with(start, len, "alloc::")) {
        out->crate_kind = MB_CRATE_ALLOC;
        start += 7;
    } else if (mb_slice_starts_with(start, len, "std::")) {
        out->crate_kind = MB_CRATE_STD;
        start += 5;
    } else {
        out->crate_kind = MB_CORE_CRATE_NONE;
    }

    /* Recompute last separator inside remaining slice after crate prefix */
    last_sep = NULL;
    for (p = start; p + 1 < end; ++p) {
        if (p[0] == ':' && p[1] == ':') {
            last_sep = p;
            ++p;
        }
    }

    if (last_sep != NULL) {
        out->module_ptr = start;
        out->module_len = (size_t)(last_sep - start);
        out->item_ptr = last_sep + 2;
        out->item_len = (size_t)(end - out->item_ptr);
    } else {
        out->module_ptr = NULL;
        out->module_len = 0u;
        out->item_ptr = start;
        out->item_len = (size_t)(end - start);
    }

    if (out->module_len > 0u &&
        (mb_slice_eq_cstr(out->module_ptr, out->module_len, "prelude") ||
         mb_slice_starts_with(out->module_ptr, out->module_len, "prelude::"))) {
        out->is_prelude_path = true;
    }

    return true;
}

static bool mb_crate_mask_allows(uint32_t crate_mask, MbCoreCrateKind crate_kind) {
    switch (crate_kind) {
        case MB_CORE_CRATE_NONE: return true;
        case MB_CRATE_CORE:  return (crate_mask & MB_CRATE_MASK_CORE) != 0u;
        case MB_CRATE_ALLOC: return (crate_mask & MB_CRATE_MASK_ALLOC) != 0u;
        case MB_CRATE_STD:   return (crate_mask & MB_CRATE_MASK_STD) != 0u;
    }
    return false;
}

static bool mb_path_matches_entry(const MbCorePathParts *parts,
                                  const char *name,
                                  const char *module_path,
                                  const char *alt_module_path,
                                  uint32_t crate_mask,
                                  bool in_prelude) {
    if (!mb_slice_eq_cstr(parts->item_ptr, parts->item_len, name)) {
        return false;
    }

    /* Bare item name (e.g. "Option", "Ordering", "Copy", "Iterator") */
    if (parts->crate_kind == MB_CORE_CRATE_NONE && parts->module_len == 0u) {
        return true;
    }

    /* Prelude path (e.g. "core::prelude::v1::Option", "std::prelude::rust_2021::Vec") */
    if (parts->is_prelude_path) {
        return in_prelude && mb_crate_mask_allows(crate_mask, parts->crate_kind);
    }

    /* Relative module path without crate prefix (e.g. "fmt::Error", "cmp::Ordering") */
    if (parts->crate_kind == MB_CORE_CRATE_NONE) {
        return mb_slice_eq_cstr(parts->module_ptr, parts->module_len, module_path) ||
               (alt_module_path != NULL &&
                mb_slice_eq_cstr(parts->module_ptr, parts->module_len, alt_module_path));
    }

    /*
     * Special case: "alloc::<Item>" can refer to relative module `alloc::*`
     * (e.g. `use core::alloc; alloc::Layout`) even though `alloc` is also a
     * crate name. Accept it only when the item's module_path is literally
     * "alloc"; reject items from other modules like "alloc::Option".
     */
    if (parts->crate_kind == MB_CRATE_ALLOC && parts->module_len == 0u) {
        return strcmp(module_path, "alloc") == 0;
    }

    /* Crate-qualified path requires a non-empty matching module */
    if (parts->module_len == 0u) {
        return false;
    }
    if (!mb_crate_mask_allows(crate_mask, parts->crate_kind)) {
        return false;
    }
    return mb_slice_eq_cstr(parts->module_ptr, parts->module_len, module_path) ||
           (alt_module_path != NULL &&
            mb_slice_eq_cstr(parts->module_ptr, parts->module_len, alt_module_path));
}

/* -------------------------------------------------------------------------
 * Enum string helpers
 * ------------------------------------------------------------------------- */

const char *mb_core_recv_kind_name(MbCoreRecvKind recv) {
    switch (recv) {
        case MB_RECV_NONE:          return "None";
        case MB_RECV_SLICE:         return "Slice";
        case MB_RECV_MUT_SLICE:     return "MutSlice";
        case MB_RECV_STR:           return "Str";
        case MB_RECV_ITER:          return "Iter";
        case MB_RECV_OPTION:        return "Option";
        case MB_RECV_RESULT:        return "Result";
        case MB_RECV_INT:           return "Int";
        case MB_RECV_FLOAT:         return "Float";
        case MB_RECV_CHAR:          return "Char";
        case MB_RECV_PTR:           return "Ptr";
        case MB_RECV_NON_NULL:      return "NonNull";
        case MB_RECV_NON_ZERO:      return "NonZero";
        case MB_RECV_ATOMIC:        return "Atomic";
        case MB_RECV_CELL:          return "Cell";
        case MB_RECV_MANUALLY_DROP: return "ManuallyDrop";
        case MB_RECV_MAYBE_UNINIT:  return "MaybeUninit";
        case MB_RECV_LAYOUT:        return "Layout";
        case MB_RECV_STRING:        return "String";
        case MB_RECV_ONCE_CELL:     return "OnceCell";
        case MB_RECV_LOCAL_KEY:     return "LocalKey";
        case MB_RECV_LOCATION:      return "Location";
        case MB_RECV_IPV4_ADDR:     return "Ipv4Addr";
        case MB_RECV_COUNT:         break;
    }
    return "Unknown";
}

const char *mb_core_abi_kind_name(MbCoreAbiKind abi) {
    switch (abi) {
        case MB_ABI_TAGGED_UNION:        return "TaggedUnion";
        case MB_ABI_TRANSPARENT_WRAPPER: return "TransparentWrapper";
        case MB_ABI_ZST:                 return "Zst";
        case MB_ABI_ENUM_I32:            return "EnumI32";
        case MB_ABI_STRUCT:              return "Struct";
        case MB_ABI_PTR:                 return "Ptr";
        case MB_ABI_FAT_PTR:             return "FatPtr";
        case MB_ABI_ATOMIC:              return "Atomic";
        case MB_ABI_SIMD:                return "Simd";
        case MB_ABI_NEVER:               return "Never";
        case MB_ABI_TRAIT_OBJ:           return "TraitObj";
    }
    return "Unknown";
}

const char *mb_core_lower_kind_name(MbCoreLowerKind kind) {
    switch (kind) {
        case MB_LOWER_FIELD:            return "Field";
        case MB_LOWER_UNARY_EXPR:       return "UnaryExpr";
        case MB_LOWER_BINARY_EXPR:      return "BinaryExpr";
        case MB_LOWER_CALL_DIRECT:      return "CallDirect";
        case MB_LOWER_CALL_TYPED_PFX:   return "CallTypedPfx";
        case MB_LOWER_CALL_SLICE_SIZE:  return "CallSliceSize";
        case MB_LOWER_CAST:             return "Cast";
        case MB_LOWER_COMPILER_BUILTIN: return "CompilerBuiltin";
    }
    return "Unknown";
}

const char *mb_core_header_name(MbCoreRuntimeHeader hdr) {
    switch (hdr) {
        case MB_HDR_NONE:       return "none";
        case MB_HDR_CORE:       return "mblaze_core.h";
        case MB_HDR_INTRINSICS: return "mblaze_intrinsics.h";
        case MB_HDR_ATOMICS:    return "mblaze_atomics.h";
        case MB_HDR_MATH:       return "<math.h>";
    }
    return "unknown";
}

/* -------------------------------------------------------------------------
 * Rank #6: Canonical core::* / alloc::* Built-in Type Table
 * ------------------------------------------------------------------------- */

#define CORE_STD   (MB_CRATE_MASK_CORE | MB_CRATE_MASK_STD)
#define ALLOC_STD  (MB_CRATE_MASK_ALLOC | MB_CRATE_MASK_STD)
#define ALL_CRATES (MB_CRATE_MASK_CORE | MB_CRATE_MASK_ALLOC | MB_CRATE_MASK_STD)

static const MbCoreTypeInfo k_core_types[MB_CORE_TY_COUNT] = {
    /* Core & alloc fundamental types */
    {
        MB_CORE_TY_OPTION, "Option", "core::option::Option", "option", NULL,
        CORE_STD, true, 1u, 0u, 0u, MB_ABI_TAGGED_UNION, "Option",
        0u, 0u, false, false, false, false, MB_RECV_OPTION
    },
    {
        MB_CORE_TY_RESULT, "Result", "core::result::Result", "result", NULL,
        CORE_STD, true, 2u, 0u, 0u, MB_ABI_TAGGED_UNION, "Result",
        0u, 0u, false, false, false, false, MB_RECV_RESULT
    },
    {
        MB_CORE_TY_NON_NULL, "NonNull", "core::ptr::NonNull", "ptr", NULL,
        CORE_STD, false, 1u, 0u, 0u, MB_ABI_PTR, "void *",
        8u, 8u, false, true, true, true, MB_RECV_NON_NULL
    },
    {
        MB_CORE_TY_PHANTOM_DATA, "PhantomData", "core::marker::PhantomData", "marker", NULL,
        CORE_STD, false, 1u, 0u, 0u, MB_ABI_ZST, "MbPhantomData",
        0u, 1u, true, false, false, true, MB_RECV_NONE
    },
    {
        MB_CORE_TY_MANUALLY_DROP, "ManuallyDrop", "core::mem::ManuallyDrop", "mem", NULL,
        CORE_STD, false, 1u, 0u, 0u, MB_ABI_TRANSPARENT_WRAPPER, "T",
        0u, 0u, false, true, false, false, MB_RECV_MANUALLY_DROP
    },
    {
        MB_CORE_TY_MAYBE_UNINIT, "MaybeUninit", "core::mem::MaybeUninit", "mem", NULL,
        CORE_STD, false, 1u, 0u, 0u, MB_ABI_TRANSPARENT_WRAPPER, "T",
        0u, 0u, false, true, false, false, MB_RECV_MAYBE_UNINIT
    },
    {
        MB_CORE_TY_UNSAFE_CELL, "UnsafeCell", "core::cell::UnsafeCell", "cell", NULL,
        CORE_STD, false, 1u, 0u, 0u, MB_ABI_TRANSPARENT_WRAPPER, "T",
        0u, 0u, false, true, false, false, MB_RECV_CELL
    },
    {
        MB_CORE_TY_CELL, "Cell", "core::cell::Cell", "cell", NULL,
        CORE_STD, false, 1u, 0u, 0u, MB_ABI_TRANSPARENT_WRAPPER, "T",
        0u, 0u, false, true, false, false, MB_RECV_CELL
    },
    {
        MB_CORE_TY_REF_CELL, "RefCell", "core::cell::RefCell", "cell", NULL,
        CORE_STD, false, 1u, 0u, 0u, MB_ABI_STRUCT, "MbRefCell",
        0u, 0u, false, false, false, false, MB_RECV_CELL
    },
    {
        MB_CORE_TY_PIN, "Pin", "core::pin::Pin", "pin", NULL,
        CORE_STD, false, 1u, 0u, 0u, MB_ABI_TRANSPARENT_WRAPPER, "P",
        0u, 0u, false, true, false, false, MB_RECV_NONE
    },
    {
        MB_CORE_TY_ORDERING, "Ordering", "core::cmp::Ordering", "cmp", "sync::atomic",
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_ENUM_I32, "MbOrdering",
        4u, 4u, false, false, false, true, MB_RECV_NONE
    },
    {
        MB_CORE_TY_LAYOUT, "Layout", "core::alloc::Layout", "alloc", NULL,
        ALL_CRATES, false, 0u, 0u, 0u, MB_ABI_STRUCT, "MbLayout",
        16u, 8u, false, false, false, true, MB_RECV_LAYOUT
    },
    {
        MB_CORE_TY_ALLOC_ERROR, "AllocError", "core::alloc::AllocError", "alloc", NULL,
        ALL_CRATES, false, 0u, 0u, 0u, MB_ABI_ZST, "MbPhantomData",
        0u, 1u, true, false, false, true, MB_RECV_NONE
    },
    {
        MB_CORE_TY_ALLOCATOR, "Allocator", "core::alloc::Allocator", "alloc", NULL,
        ALL_CRATES, false, 0u, 0u, 0u, MB_ABI_TRAIT_OBJ, "MbAllocator",
        16u, 8u, false, false, false, false, MB_RECV_NONE
    },
    {
        MB_CORE_TY_GLOBAL, "Global", "alloc::alloc::Global", "alloc", NULL,
        ALLOC_STD, false, 0u, 0u, 0u, MB_ABI_ZST, "MbPhantomData",
        0u, 1u, true, false, false, true, MB_RECV_NONE
    },
    {
        MB_CORE_TY_FORMATTER, "Formatter", "core::fmt::Formatter", "fmt", NULL,
        CORE_STD, false, 0u, 0u, 1u, MB_ABI_STRUCT, "MbFmtFormatter",
        32u, 8u, false, false, false, false, MB_RECV_NONE
    },
    {
        MB_CORE_TY_ARGUMENTS, "Arguments", "core::fmt::Arguments", "fmt", NULL,
        CORE_STD, false, 0u, 0u, 1u, MB_ABI_STRUCT, "MbFmtArguments",
        40u, 8u, false, false, false, true, MB_RECV_NONE
    },
    {
        MB_CORE_TY_FMT_ERROR, "Error", "core::fmt::Error", "fmt", NULL,
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_ZST, "MbPhantomData",
        0u, 1u, true, false, false, true, MB_RECV_NONE
    },
    {
        MB_CORE_TY_COW, "Cow", "alloc::borrow::Cow", "borrow", NULL,
        ALLOC_STD, false, 1u, 0u, 1u, MB_ABI_TAGGED_UNION, "Cow",
        0u, 0u, false, false, false, false, MB_RECV_NONE
    },
    {
        MB_CORE_TY_ARC, "Arc", "alloc::sync::Arc", "sync", NULL,
        ALLOC_STD, false, 1u, 0u, 0u, MB_ABI_PTR, "void *",
        8u, 8u, false, false, true, false, MB_RECV_NONE
    },
    {
        MB_CORE_TY_BOX, "Box", "alloc::boxed::Box", "boxed", NULL,
        ALLOC_STD, true, 1u, 0u, 0u, MB_ABI_PTR, "void *",
        8u, 8u, false, false, true, false, MB_RECV_NONE
    },
    {
        MB_CORE_TY_VEC, "Vec", "alloc::vec::Vec", "vec", NULL,
        ALLOC_STD, true, 1u, 0u, 0u, MB_ABI_STRUCT, "MbVec",
        40u, 8u, false, false, false, false, MB_RECV_MUT_SLICE
    },
    {
        MB_CORE_TY_STRING, "String", "alloc::string::String", "string", NULL,
        ALLOC_STD, true, 0u, 0u, 0u, MB_ABI_STRUCT, "MbString",
        24u, 8u, false, false, false, false, MB_RECV_STRING
    },
    {
        MB_CORE_TY_RANGE, "Range", "core::ops::Range", "ops", NULL,
        CORE_STD, false, 1u, 0u, 0u, MB_ABI_STRUCT, "MbRange",
        0u, 0u, false, false, false, false, MB_RECV_ITER
    },
    {
        MB_CORE_TY_RANGE_INCLUSIVE, "RangeInclusive", "core::ops::RangeInclusive", "ops", NULL,
        CORE_STD, false, 1u, 0u, 0u, MB_ABI_STRUCT, "MbRangeInclusive",
        0u, 0u, false, false, false, false, MB_RECV_ITER
    },
    {
        MB_CORE_TY_RANGE_FROM, "RangeFrom", "core::ops::RangeFrom", "ops", NULL,
        CORE_STD, false, 1u, 0u, 0u, MB_ABI_STRUCT, "MbRangeFrom",
        0u, 0u, false, false, false, false, MB_RECV_ITER
    },
    {
        MB_CORE_TY_RANGE_TO, "RangeTo", "core::ops::RangeTo", "ops", NULL,
        CORE_STD, false, 1u, 0u, 0u, MB_ABI_STRUCT, "MbRangeTo",
        0u, 0u, false, false, false, true, MB_RECV_NONE
    },
    {
        MB_CORE_TY_RANGE_TO_INCLUSIVE, "RangeToInclusive", "core::ops::RangeToInclusive", "ops", NULL,
        CORE_STD, false, 1u, 0u, 0u, MB_ABI_STRUCT, "MbRangeToInclusive",
        0u, 0u, false, false, false, true, MB_RECV_NONE
    },
    {
        MB_CORE_TY_RANGE_FULL, "RangeFull", "core::ops::RangeFull", "ops", NULL,
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_ZST, "MbPhantomData",
        0u, 1u, true, false, false, true, MB_RECV_NONE
    },
    {
        MB_CORE_TY_SIMD, "Simd", "core::simd::Simd", "simd", NULL,
        CORE_STD, false, 1u, 1u, 0u, MB_ABI_SIMD, "MbSimd",
        0u, 0u, false, false, false, true, MB_RECV_NONE
    },
    {
        MB_CORE_TY_SIMD_MASK, "Mask", "core::simd::Mask", "simd", NULL,
        CORE_STD, false, 1u, 1u, 0u, MB_ABI_STRUCT, "MbSimdMask",
        16u, 8u, false, false, false, true, MB_RECV_NONE
    },
    {
        MB_CORE_TY_CONTROL_FLOW, "ControlFlow", "core::ops::ControlFlow", "ops", NULL,
        CORE_STD, false, 2u, 0u, 0u, MB_ABI_TAGGED_UNION, "ControlFlow",
        0u, 0u, false, false, false, false, MB_RECV_NONE
    },
    {
        MB_CORE_TY_DURATION, "Duration", "core::time::Duration", "time", NULL,
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_STRUCT, "MbDuration",
        16u, 8u, false, false, false, true, MB_RECV_NONE
    },
    {
        MB_CORE_TY_INFALLIBLE, "Infallible", "core::convert::Infallible", "convert", NULL,
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_NEVER, "MbPhantomData",
        0u, 1u, true, false, false, true, MB_RECV_NONE
    },

    /* NonZero* types (core::num::*) */
    {
        MB_CORE_TY_NON_ZERO_U8, "NonZeroU8", "core::num::NonZeroU8", "num", NULL,
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_TRANSPARENT_WRAPPER, "uint8_t",
        1u, 1u, false, true, true, true, MB_RECV_NON_ZERO
    },
    {
        MB_CORE_TY_NON_ZERO_U16, "NonZeroU16", "core::num::NonZeroU16", "num", NULL,
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_TRANSPARENT_WRAPPER, "uint16_t",
        2u, 2u, false, true, true, true, MB_RECV_NON_ZERO
    },
    {
        MB_CORE_TY_NON_ZERO_U32, "NonZeroU32", "core::num::NonZeroU32", "num", NULL,
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_TRANSPARENT_WRAPPER, "uint32_t",
        4u, 4u, false, true, true, true, MB_RECV_NON_ZERO
    },
    {
        MB_CORE_TY_NON_ZERO_U64, "NonZeroU64", "core::num::NonZeroU64", "num", NULL,
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_TRANSPARENT_WRAPPER, "uint64_t",
        8u, 8u, false, true, true, true, MB_RECV_NON_ZERO
    },
    {
        MB_CORE_TY_NON_ZERO_U128, "NonZeroU128", "core::num::NonZeroU128", "num", NULL,
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_TRANSPARENT_WRAPPER, "MbU128",
        16u, 8u, false, true, true, true, MB_RECV_NON_ZERO
    },
    {
        MB_CORE_TY_NON_ZERO_USIZE, "NonZeroUsize", "core::num::NonZeroUsize", "num", NULL,
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_TRANSPARENT_WRAPPER, "size_t",
        8u, 8u, false, true, true, true, MB_RECV_NON_ZERO
    },
    {
        MB_CORE_TY_NON_ZERO_I8, "NonZeroI8", "core::num::NonZeroI8", "num", NULL,
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_TRANSPARENT_WRAPPER, "int8_t",
        1u, 1u, false, true, true, true, MB_RECV_NON_ZERO
    },
    {
        MB_CORE_TY_NON_ZERO_I16, "NonZeroI16", "core::num::NonZeroI16", "num", NULL,
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_TRANSPARENT_WRAPPER, "int16_t",
        2u, 2u, false, true, true, true, MB_RECV_NON_ZERO
    },
    {
        MB_CORE_TY_NON_ZERO_I32, "NonZeroI32", "core::num::NonZeroI32", "num", NULL,
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_TRANSPARENT_WRAPPER, "int32_t",
        4u, 4u, false, true, true, true, MB_RECV_NON_ZERO
    },
    {
        MB_CORE_TY_NON_ZERO_I64, "NonZeroI64", "core::num::NonZeroI64", "num", NULL,
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_TRANSPARENT_WRAPPER, "int64_t",
        8u, 8u, false, true, true, true, MB_RECV_NON_ZERO
    },
    {
        MB_CORE_TY_NON_ZERO_I128, "NonZeroI128", "core::num::NonZeroI128", "num", NULL,
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_TRANSPARENT_WRAPPER, "MbI128",
        16u, 8u, false, true, true, true, MB_RECV_NON_ZERO
    },
    {
        MB_CORE_TY_NON_ZERO_ISIZE, "NonZeroIsize", "core::num::NonZeroIsize", "num", NULL,
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_TRANSPARENT_WRAPPER, "ptrdiff_t",
        8u, 8u, false, true, true, true, MB_RECV_NON_ZERO
    },
    {
        MB_CORE_TY_NON_ZERO, "NonZero", "core::num::NonZero", "num", NULL,
        CORE_STD, false, 1u, 0u, 0u, MB_ABI_TRANSPARENT_WRAPPER, "T",
        0u, 0u, false, true, true, true, MB_RECV_NON_ZERO
    },

    /* Atomic* types (core::sync::atomic::*) */
    {
        MB_CORE_TY_ATOMIC_BOOL, "AtomicBool", "core::sync::atomic::AtomicBool", "sync::atomic", NULL,
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_ATOMIC, "MbAtomicBool",
        1u, 1u, false, false, false, false, MB_RECV_ATOMIC
    },
    {
        MB_CORE_TY_ATOMIC_U8, "AtomicU8", "core::sync::atomic::AtomicU8", "sync::atomic", NULL,
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_ATOMIC, "MbAtomicU8",
        1u, 1u, false, false, false, false, MB_RECV_ATOMIC
    },
    {
        MB_CORE_TY_ATOMIC_U16, "AtomicU16", "core::sync::atomic::AtomicU16", "sync::atomic", NULL,
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_ATOMIC, "MbAtomicU16",
        2u, 2u, false, false, false, false, MB_RECV_ATOMIC
    },
    {
        MB_CORE_TY_ATOMIC_U32, "AtomicU32", "core::sync::atomic::AtomicU32", "sync::atomic", NULL,
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_ATOMIC, "MbAtomicU32",
        4u, 4u, false, false, false, false, MB_RECV_ATOMIC
    },
    {
        MB_CORE_TY_ATOMIC_U64, "AtomicU64", "core::sync::atomic::AtomicU64", "sync::atomic", NULL,
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_ATOMIC, "MbAtomicU64",
        8u, 8u, false, false, false, false, MB_RECV_ATOMIC
    },
    {
        MB_CORE_TY_ATOMIC_USIZE, "AtomicUsize", "core::sync::atomic::AtomicUsize", "sync::atomic", NULL,
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_ATOMIC, "MbAtomicUsize",
        8u, 8u, false, false, false, false, MB_RECV_ATOMIC
    },
    {
        MB_CORE_TY_ATOMIC_I8, "AtomicI8", "core::sync::atomic::AtomicI8", "sync::atomic", NULL,
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_ATOMIC, "MbAtomicI8",
        1u, 1u, false, false, false, false, MB_RECV_ATOMIC
    },
    {
        MB_CORE_TY_ATOMIC_I16, "AtomicI16", "core::sync::atomic::AtomicI16", "sync::atomic", NULL,
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_ATOMIC, "MbAtomicI16",
        2u, 2u, false, false, false, false, MB_RECV_ATOMIC
    },
    {
        MB_CORE_TY_ATOMIC_I32, "AtomicI32", "core::sync::atomic::AtomicI32", "sync::atomic", NULL,
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_ATOMIC, "MbAtomicI32",
        4u, 4u, false, false, false, false, MB_RECV_ATOMIC
    },
    {
        MB_CORE_TY_ATOMIC_I64, "AtomicI64", "core::sync::atomic::AtomicI64", "sync::atomic", NULL,
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_ATOMIC, "MbAtomicI64",
        8u, 8u, false, false, false, false, MB_RECV_ATOMIC
    },
    {
        MB_CORE_TY_ATOMIC_ISIZE, "AtomicIsize", "core::sync::atomic::AtomicIsize", "sync::atomic", NULL,
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_ATOMIC, "MbAtomicIsize",
        8u, 8u, false, false, false, false, MB_RECV_ATOMIC
    },
    {
        MB_CORE_TY_ATOMIC_PTR, "AtomicPtr", "core::sync::atomic::AtomicPtr", "sync::atomic", NULL,
        CORE_STD, false, 1u, 0u, 0u, MB_ABI_ATOMIC, "MbAtomicPtr",
        8u, 8u, false, false, false, false, MB_RECV_ATOMIC
    },

    /* Additional core/std types (Cluster 9) */
    {
        MB_CORE_TY_SPLIT_ASCII_WHITESPACE, "SplitAsciiWhitespace",
        "core::str::SplitAsciiWhitespace", "str", NULL,
        CORE_STD, false, 0u, 0u, 1u, MB_ABI_STRUCT, "MbStrSplitIter",
        24u, 8u, false, false, false, false, MB_RECV_ITER
    },
    {
        MB_CORE_TY_SPLIT, "Split", "core::str::Split", "str", "slice",
        CORE_STD, false, 1u, 0u, 1u, MB_ABI_STRUCT, "MbStrSplitIter",
        0u, 0u, false, false, false, false, MB_RECV_ITER
    },
    {
        MB_CORE_TY_ONCE_CELL, "OnceCell", "core::cell::OnceCell", "cell", NULL,
        CORE_STD, false, 1u, 0u, 0u, MB_ABI_STRUCT, "MbOnceCell",
        0u, 0u, false, false, false, false, MB_RECV_ONCE_CELL
    },
    {
        MB_CORE_TY_IPV4_ADDR, "Ipv4Addr", "core::net::Ipv4Addr", "net", NULL,
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_STRUCT, "MbIpv4Addr",
        4u, 1u, false, false, false, true, MB_RECV_IPV4_ADDR
    },
    {
        MB_CORE_TY_LOCAL_KEY, "LocalKey", "std::thread::LocalKey", "thread", "thread::local",
        MB_CRATE_MASK_STD, false, 1u, 0u, 0u, MB_ABI_STRUCT, "MbLocalKey",
        0u, 0u, false, false, false, false, MB_RECV_LOCAL_KEY
    },
    {
        MB_CORE_TY_ACCESS_ERROR, "AccessError", "std::thread::AccessError", "thread", "thread::local",
        MB_CRATE_MASK_STD, false, 0u, 0u, 0u, MB_ABI_ZST, "MbAccessError",
        0u, 1u, true, false, false, true, MB_RECV_NONE
    },
    {
        MB_CORE_TY_LOCATION, "Location", "core::panic::Location", "panic", NULL,
        CORE_STD, false, 0u, 0u, 1u, MB_ABI_STRUCT, "MbLocation",
        24u, 8u, false, false, false, true, MB_RECV_LOCATION
    },
    {
        MB_CORE_TY_IPV6_ADDR, "Ipv6Addr", "core::net::Ipv6Addr", "net", NULL,
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_STRUCT, "MbIpv6Addr",
        16u, 1u, false, false, false, true, MB_RECV_NONE
    },
    {
        MB_CORE_TY_ADDR_PARSE_ERROR, "AddrParseError", "core::net::AddrParseError", "net", NULL,
        CORE_STD, false, 0u, 0u, 0u, MB_ABI_STRUCT, "MbAddrParseError",
        1u, 1u, false, false, false, false, MB_RECV_NONE
    },
    {
        MB_CORE_TY_TRY_RESERVE_ERROR, "TryReserveError", "alloc::collections::TryReserveError", "collections", NULL,
        ALLOC_STD, false, 0u, 0u, 0u, MB_ABI_STRUCT, "MbTryReserveError",
        1u, 1u, false, false, false, false, MB_RECV_NONE
    }
};

const MbCoreTypeInfo *mb_core_lookup_type(const char *path) {
    MbCorePathParts parts;
    size_t i;

    if (!mb_core_parse_path(path, &parts)) {
        return NULL;
    }

    for (i = 0u; i < (size_t)MB_CORE_TY_COUNT; ++i) {
        const MbCoreTypeInfo *info = &k_core_types[i];
        if (mb_path_matches_entry(&parts,
                                  info->name,
                                  info->module_path,
                                  info->alt_module_path,
                                  info->crate_mask,
                                  info->in_prelude)) {
            return info;
        }
    }
    return NULL;
}

const MbCoreTypeInfo *mb_core_type_by_id(MbCoreTypeId id) {
    if ((unsigned int)id >= (unsigned int)MB_CORE_TY_COUNT) {
        return NULL;
    }
    return &k_core_types[id];
}

size_t mb_core_type_count(void) {
    return (size_t)MB_CORE_TY_COUNT;
}

const MbCoreTypeInfo *mb_core_type_at(size_t index) {
    if (index >= (size_t)MB_CORE_TY_COUNT) {
        return NULL;
    }
    return &k_core_types[index];
}

/* -------------------------------------------------------------------------
 * Rank #7: Canonical core::* Built-in Trait Table
 * ------------------------------------------------------------------------- */

static const MbCoreTraitInfo k_core_traits[MB_CORE_TR_COUNT] = {
    {
        MB_CORE_TR_COPY, "Copy", "core::marker::Copy", "marker", NULL,
        CORE_STD, true, true, false, false, 0u,
        1u, { "Clone", NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_CLONE, "Clone", "core::clone::Clone", "clone", NULL,
        CORE_STD, true, false, false, false, 0u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        2u, { "clone", "clone_from", NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_DEBUG, "Debug", "core::fmt::Debug", "fmt", NULL,
        CORE_STD, false, false, false, false, 0u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "fmt", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_DISPLAY, "Display", "core::fmt::Display", "fmt", NULL,
        CORE_STD, false, false, false, false, 0u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "fmt", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_LOWER_HEX, "LowerHex", "core::fmt::LowerHex", "fmt", NULL,
        CORE_STD, false, false, false, false, 0u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "fmt", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_UPPER_HEX, "UpperHex", "core::fmt::UpperHex", "fmt", NULL,
        CORE_STD, false, false, false, false, 0u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "fmt", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_BINARY, "Binary", "core::fmt::Binary", "fmt", NULL,
        CORE_STD, false, false, false, false, 0u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "fmt", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_OCTAL, "Octal", "core::fmt::Octal", "fmt", NULL,
        CORE_STD, false, false, false, false, 0u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "fmt", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_POINTER, "Pointer", "core::fmt::Pointer", "fmt", NULL,
        CORE_STD, false, false, false, false, 0u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "fmt", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_DEFAULT, "Default", "core::default::Default", "default", NULL,
        CORE_STD, true, false, false, false, 0u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "default", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_DROP, "Drop", "core::ops::Drop", "ops", NULL,
        CORE_STD, true, false, false, false, 0u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "drop", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_SIZED, "Sized", "core::marker::Sized", "marker", NULL,
        CORE_STD, true, true, false, false, 0u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_SEND, "Send", "core::marker::Send", "marker", NULL,
        CORE_STD, true, true, true, true, 0u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_SYNC, "Sync", "core::marker::Sync", "marker", NULL,
        CORE_STD, true, true, true, true, 0u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_UNPIN, "Unpin", "core::marker::Unpin", "marker", NULL,
        CORE_STD, true, true, true, false, 0u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_PARTIAL_EQ, "PartialEq", "core::cmp::PartialEq", "cmp", NULL,
        CORE_STD, true, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        2u, { "eq", "ne", NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_EQ, "Eq", "core::cmp::Eq", "cmp", NULL,
        CORE_STD, true, true, false, false, 0u,
        1u, { "PartialEq", NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_PARTIAL_ORD, "PartialOrd", "core::cmp::PartialOrd", "cmp", NULL,
        CORE_STD, true, false, false, false, 1u,
        1u, { "PartialEq", NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        5u, { "partial_cmp", "lt", "le", "gt", "ge", NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_ORD, "Ord", "core::cmp::Ord", "cmp", NULL,
        CORE_STD, true, false, false, false, 0u,
        2u, { "Eq", "PartialOrd", NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        4u, { "cmp", "max", "min", "clamp", NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_HASH, "Hash", "core::hash::Hash", "hash", NULL,
        CORE_STD, false, false, false, false, 0u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        2u, { "hash", "hash_slice", NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_HASHER, "Hasher", "core::hash::Hasher", "hash", NULL,
        CORE_STD, false, false, false, false, 0u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        4u, { "finish", "write", "write_u64", "write_usize", NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_BUILD_HASHER, "BuildHasher", "core::hash::BuildHasher", "hash", NULL,
        CORE_STD, false, false, false, false, 0u,
        0u, { NULL, NULL, NULL, NULL },
        1u, { "Hasher", NULL, NULL, NULL },
        2u, { "build_hasher", "hash_one", NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_FROM, "From", "core::convert::From", "convert", NULL,
        CORE_STD, true, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "from", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_INTO, "Into", "core::convert::Into", "convert", NULL,
        CORE_STD, true, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "into", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_TRY_FROM, "TryFrom", "core::convert::TryFrom", "convert", NULL,
        CORE_STD, true, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        1u, { "Error", NULL, NULL, NULL },
        1u, { "try_from", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_TRY_INTO, "TryInto", "core::convert::TryInto", "convert", NULL,
        CORE_STD, true, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        1u, { "Error", NULL, NULL, NULL },
        1u, { "try_into", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_AS_REF, "AsRef", "core::convert::AsRef", "convert", NULL,
        CORE_STD, true, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "as_ref", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_AS_MUT, "AsMut", "core::convert::AsMut", "convert", NULL,
        CORE_STD, true, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "as_mut", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_BORROW, "Borrow", "core::borrow::Borrow", "borrow", NULL,
        CORE_STD, false, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "borrow", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_BORROW_MUT, "BorrowMut", "core::borrow::BorrowMut", "borrow", NULL,
        CORE_STD, false, false, false, false, 1u,
        1u, { "Borrow", NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "borrow_mut", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_DEREF, "Deref", "core::ops::Deref", "ops", NULL,
        CORE_STD, false, false, false, false, 0u,
        0u, { NULL, NULL, NULL, NULL },
        1u, { "Target", NULL, NULL, NULL },
        1u, { "deref", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_DEREF_MUT, "DerefMut", "core::ops::DerefMut", "ops", NULL,
        CORE_STD, false, false, false, false, 0u,
        1u, { "Deref", NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "deref_mut", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_INDEX, "Index", "core::ops::Index", "ops", NULL,
        CORE_STD, false, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        1u, { "Output", NULL, NULL, NULL },
        1u, { "index", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_INDEX_MUT, "IndexMut", "core::ops::IndexMut", "ops", NULL,
        CORE_STD, false, false, false, false, 1u,
        1u, { "Index", NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "index_mut", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_ITERATOR, "Iterator", "core::iter::Iterator", "iter", NULL,
        CORE_STD, true, false, false, false, 0u,
        0u, { NULL, NULL, NULL, NULL },
        1u, { "Item", NULL, NULL, NULL },
        5u, { "next", "size_hint", "fold", "count", "nth", NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_INTO_ITERATOR, "IntoIterator", "core::iter::IntoIterator", "iter", NULL,
        CORE_STD, true, false, false, false, 0u,
        0u, { NULL, NULL, NULL, NULL },
        2u, { "Item", "IntoIter", NULL, NULL },
        1u, { "into_iter", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_DOUBLE_ENDED_ITERATOR, "DoubleEndedIterator", "core::iter::DoubleEndedIterator", "iter", NULL,
        CORE_STD, true, false, false, false, 0u,
        1u, { "Iterator", NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        2u, { "next_back", "nth_back", NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_EXACT_SIZE_ITERATOR, "ExactSizeIterator", "core::iter::ExactSizeIterator", "iter", NULL,
        CORE_STD, true, false, false, false, 0u,
        1u, { "Iterator", NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "len", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_FROM_ITERATOR, "FromIterator", "core::iter::FromIterator", "iter", NULL,
        CORE_STD, true, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "from_iter", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_FROM_STR, "FromStr", "core::str::FromStr", "str", NULL,
        CORE_STD, false, false, false, false, 0u,
        0u, { NULL, NULL, NULL, NULL },
        1u, { "Err", NULL, NULL, NULL },
        1u, { "from_str", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_EXTEND, "Extend", "core::iter::Extend", "iter", NULL,
        CORE_STD, true, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "extend", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_TRY, "Try", "core::ops::Try", "ops", NULL,
        CORE_STD, false, false, false, false, 0u,
        1u, { "FromResidual", NULL, NULL, NULL },
        2u, { "Output", "Residual", NULL, NULL },
        2u, { "from_output", "branch", NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_FROM_RESIDUAL, "FromResidual", "core::ops::FromResidual", "ops", NULL,
        CORE_STD, false, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "from_residual", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_ERROR, "Error", "core::error::Error", "error", NULL,
        CORE_STD, false, false, false, false, 0u,
        2u, { "Debug", "Display", NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "source", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_FN, "Fn", "core::ops::Fn", "ops", NULL,
        CORE_STD, true, false, false, false, 1u,
        1u, { "FnMut", NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "call", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_FN_MUT, "FnMut", "core::ops::FnMut", "ops", NULL,
        CORE_STD, true, false, false, false, 1u,
        1u, { "FnOnce", NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "call_mut", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_FN_ONCE, "FnOnce", "core::ops::FnOnce", "ops", NULL,
        CORE_STD, true, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        1u, { "Output", NULL, NULL, NULL },
        1u, { "call_once", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_ADD, "Add", "core::ops::Add", "ops", NULL,
        CORE_STD, false, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        1u, { "Output", NULL, NULL, NULL },
        1u, { "add", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_SUB, "Sub", "core::ops::Sub", "ops", NULL,
        CORE_STD, false, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        1u, { "Output", NULL, NULL, NULL },
        1u, { "sub", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_MUL, "Mul", "core::ops::Mul", "ops", NULL,
        CORE_STD, false, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        1u, { "Output", NULL, NULL, NULL },
        1u, { "mul", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_DIV, "Div", "core::ops::Div", "ops", NULL,
        CORE_STD, false, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        1u, { "Output", NULL, NULL, NULL },
        1u, { "div", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_REM, "Rem", "core::ops::Rem", "ops", NULL,
        CORE_STD, false, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        1u, { "Output", NULL, NULL, NULL },
        1u, { "rem", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_NEG, "Neg", "core::ops::Neg", "ops", NULL,
        CORE_STD, false, false, false, false, 0u,
        0u, { NULL, NULL, NULL, NULL },
        1u, { "Output", NULL, NULL, NULL },
        1u, { "neg", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_NOT, "Not", "core::ops::Not", "ops", NULL,
        CORE_STD, false, false, false, false, 0u,
        0u, { NULL, NULL, NULL, NULL },
        1u, { "Output", NULL, NULL, NULL },
        1u, { "not", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_BIT_AND, "BitAnd", "core::ops::BitAnd", "ops", NULL,
        CORE_STD, false, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        1u, { "Output", NULL, NULL, NULL },
        1u, { "bitand", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_BIT_OR, "BitOr", "core::ops::BitOr", "ops", NULL,
        CORE_STD, false, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        1u, { "Output", NULL, NULL, NULL },
        1u, { "bitor", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_BIT_XOR, "BitXor", "core::ops::BitXor", "ops", NULL,
        CORE_STD, false, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        1u, { "Output", NULL, NULL, NULL },
        1u, { "bitxor", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_SHL, "Shl", "core::ops::Shl", "ops", NULL,
        CORE_STD, false, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        1u, { "Output", NULL, NULL, NULL },
        1u, { "shl", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_SHR, "Shr", "core::ops::Shr", "ops", NULL,
        CORE_STD, false, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        1u, { "Output", NULL, NULL, NULL },
        1u, { "shr", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_ADD_ASSIGN, "AddAssign", "core::ops::AddAssign", "ops", NULL,
        CORE_STD, false, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "add_assign", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_SUB_ASSIGN, "SubAssign", "core::ops::SubAssign", "ops", NULL,
        CORE_STD, false, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "sub_assign", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_MUL_ASSIGN, "MulAssign", "core::ops::MulAssign", "ops", NULL,
        CORE_STD, false, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "mul_assign", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_DIV_ASSIGN, "DivAssign", "core::ops::DivAssign", "ops", NULL,
        CORE_STD, false, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "div_assign", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_REM_ASSIGN, "RemAssign", "core::ops::RemAssign", "ops", NULL,
        CORE_STD, false, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "rem_assign", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_BIT_AND_ASSIGN, "BitAndAssign", "core::ops::BitAndAssign", "ops", NULL,
        CORE_STD, false, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "bitand_assign", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_BIT_OR_ASSIGN, "BitOrAssign", "core::ops::BitOrAssign", "ops", NULL,
        CORE_STD, false, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "bitor_assign", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_BIT_XOR_ASSIGN, "BitXorAssign", "core::ops::BitXorAssign", "ops", NULL,
        CORE_STD, false, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "bitxor_assign", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_SHL_ASSIGN, "ShlAssign", "core::ops::ShlAssign", "ops", NULL,
        CORE_STD, false, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "shl_assign", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_SHR_ASSIGN, "ShrAssign", "core::ops::ShrAssign", "ops", NULL,
        CORE_STD, false, false, false, false, 1u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        1u, { "shr_assign", NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_WRITE, "Write", "core::fmt::Write", "fmt", NULL,
        CORE_STD, false, false, false, false, 0u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        3u, { "write_str", "write_char", "write_fmt", NULL, NULL, NULL, NULL, NULL }
    },
    {
        MB_CORE_TR_ALLOCATOR, "Allocator", "core::alloc::Allocator", "alloc", NULL,
        ALL_CRATES, false, false, false, true, 0u,
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        6u, { "allocate", "allocate_zeroed", "deallocate", "grow", "grow_zeroed", "shrink", NULL, NULL }
    },
    {
        MB_CORE_TR_SLICE_INDEX, "SliceIndex", "core::slice::SliceIndex", "slice", NULL,
        CORE_STD, false, false, false, true, 1u,
        0u, { NULL, NULL, NULL, NULL },
        1u, { "Output", NULL, NULL, NULL },
        6u, { "get", "get_mut", "get_unchecked", "get_unchecked_mut", "index", "index_mut", NULL, NULL }
    },
    {
        MB_CORE_TR_FUSED_ITERATOR, "FusedIterator", "core::iter::FusedIterator", "iter", NULL,
        CORE_STD, false, false, false, false, 0u,
        1u, { "Iterator", NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL },
        0u, { NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL }
    }
};

const char *mb_core_float_const_literal(const char *name, size_t len) {
    /* Preserve enough digits for either C99 literal suffix to round independently. */
    static const struct {
        const char *name;
        const char *literal;
    } constants[] = {
        { "E", "2.71828182845904523536028747135266250" },
        { "FRAC_1_PI", "0.318309886183790671537767526745028724" },
        { "FRAC_1_SQRT_2", "0.707106781186547524400844362104849039" },
        { "FRAC_1_SQRT_3", "0.577350269189625764509148780501957456" },
        { "FRAC_2_PI", "0.636619772367581343075535053490057448" },
        { "FRAC_2_SQRT_PI", "1.12837916709551257389615890312154517" },
        { "FRAC_PI_2", "1.57079632679489661923132169163975144" },
        { "FRAC_PI_3", "1.04719755119659774615421446109316763" },
        { "FRAC_PI_4", "0.785398163397448309615660845819875721" },
        { "FRAC_PI_6", "0.523598775598298873077107230546583814" },
        { "FRAC_PI_8", "0.392699081698724154807830422909937860" },
        { "LN_10", "2.30258509299404568401799145468436421" },
        { "LN_2", "0.693147180559945309417232121458176568" },
        { "LOG10_2", "0.301029995663981195213738894724493027" },
        { "LOG10_E", "0.434294481903251827651128918916605082" },
        { "LOG2_10", "3.32192809488736234787031942948939018" },
        { "LOG2_E", "1.44269504088896340735992468100189214" },
        { "PI", "3.14159265358979323846264338327950288" },
        { "SQRT_2", "1.41421356237309504880168872420969808" },
        { "SQRT_3", "1.73205080756887729352744634150587237" },
        { "TAU", "6.28318530717958647692528676655900577" },
    };
    size_t i;
    if (name == NULL || len == 0u) {
        return NULL;
    }
    for (i = 0u; i < sizeof(constants) / sizeof(constants[0]); i += 1u) {
        if (strlen(constants[i].name) == len && memcmp(constants[i].name, name, len) == 0) {
            return constants[i].literal;
        }
    }
    return NULL;
}

/* Parse ordinary trait bodies so dispatch and overrides share the normal resolver. */
const char *mb_core_error_source(void) {
    /* TryFromIntError has one value. Its runtime padding is not part of equality. */
    return "impl Copy for core::num::TryFromIntError {}\n"
           "impl Clone for core::num::TryFromIntError { fn clone(&self) -> Self { *self } }\n"
           "impl PartialEq for core::num::TryFromIntError { fn eq(&self, other: &Self) -> bool { true } }\n"
           "impl Eq for core::num::TryFromIntError {}\n"
           "impl Debug for core::num::TryFromIntError {\n"
           " fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {\n"
           "  f.write_str(\"TryFromIntError(())\") } }\n"
           "impl Display for core::num::TryFromIntError {\n"
           " fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {\n"
           "  f.write_str(\"out of range integral type conversion attempted\") } }\n"
           "impl Display for core::num::ParseIntError {\n"
           " fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {\n"
           "  match self.kind() {\n"
           "   core::num::IntErrorKind::Empty => f.write_str(\"cannot parse integer from empty string\"),\n"
           "   core::num::IntErrorKind::InvalidDigit => f.write_str(\"invalid digit found in string\"),\n"
           "   core::num::IntErrorKind::PosOverflow => f.write_str(\"number too large to fit in target type\"),\n"
           "   core::num::IntErrorKind::NegOverflow => f.write_str(\"number too small to fit in target type\"),\n"
           "   core::num::IntErrorKind::Zero => f.write_str(\"number would be zero for non-zero type\"),\n"
           "  } } }\n"
           "impl Display for core::str::ParseBoolError {\n"
           " fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {\n"
           "  f.write_str(\"provided string was not `true` or `false`\") } }\n"
           "impl Display for core::num::ParseFloatError {\n"
           " fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {\n"
           "  if self._empty { f.write_str(\"cannot parse float from empty string\") }\n"
           "  else { f.write_str(\"invalid float literal\") } } }\n"
           "impl Display for core::str::Utf8Error {\n"
           " fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {\n"
           "  let index = self.valid_up_to();\n"
           "  match self.error_len() {\n"
           "   Some(len) => write!(f, \"invalid utf-8 sequence of {} bytes from index {}\", len, index),\n"
           "   None => write!(f, \"incomplete utf-8 byte sequence from index {}\", index),\n"
           "  } } }\n";
}

const char *mb_core_hash_source(void) {
#define HASH_INT(T) \
    "impl Hash for " #T " { fn hash<H: Hasher>(&self, state: &mut H) {" \
    " state.write_" #T "(*self); } }\n"
#define WRITE_INT(T) \
    "fn write_" #T "(&mut self, value: " #T ") {" \
    " self.write(&value.to_ne_bytes()[..]); }\n"
    return "trait Hash { fn hash<H: Hasher>(&self, state: &mut H); }\n"
           "trait Hasher {\n"
           " fn finish(&self) -> u64;\n"
           " fn write(&mut self, bytes: &[u8]);\n"
           WRITE_INT(u8) WRITE_INT(u16) WRITE_INT(u32) WRITE_INT(u64) WRITE_INT(u128) WRITE_INT(usize)
           WRITE_INT(i8) WRITE_INT(i16) WRITE_INT(i32) WRITE_INT(i64) WRITE_INT(i128) WRITE_INT(isize)
           "}\n"
           "trait BuildHasher {\n"
           " type Hasher: Hasher;\n"
           " fn build_hasher(&self) -> Self::Hasher;\n"
           " fn hash_one<T: Hash>(&self, value: T) -> u64 {\n"
           "   let mut state = self.build_hasher();\n"
           "   value.hash(&mut state);\n"
           "   state.finish()\n"
           " }\n"
           "}\n"
           "struct BuildHasherDefault<H>;\n"
           "impl<H> Default for BuildHasherDefault<H> {\n"
           " fn default() -> Self { BuildHasherDefault::<H> }\n"
           "}\n"
           "impl<H: Hasher + Default> BuildHasher for BuildHasherDefault<H> {\n"
           " type Hasher = H;\n"
           " fn build_hasher(&self) -> H { H::default() }\n"
           "}\n"
           HASH_INT(u8) HASH_INT(u16) HASH_INT(u32) HASH_INT(u64) HASH_INT(u128) HASH_INT(usize)
           HASH_INT(i8) HASH_INT(i16) HASH_INT(i32) HASH_INT(i64) HASH_INT(i128) HASH_INT(isize)
           "impl Hash for bool { fn hash<H: Hasher>(&self, state: &mut H) { state.write_u8(*self as u8); } }\n"
           "impl Hash for char { fn hash<H: Hasher>(&self, state: &mut H) { state.write_u32(*self as u32); } }\n"
           "impl<T: Hash + ?Sized> Hash for &T {\n"
           " fn hash<H: Hasher>(&self, state: &mut H) { T::hash(*self, state); }\n"
           "}\n"
           "impl<T: Hash> Hash for [T] {\n"
           " fn hash<H: Hasher>(&self, state: &mut H) {\n"
           "   state.write_usize(self.len());\n"
           "   for value in self { value.hash(state); }\n"
           " }\n"
           "}\n"
           "impl Hash for str { fn hash<H: Hasher>(&self, state: &mut H) {\n"
           " state.write(self.as_bytes()); state.write_u8(255u8); } }\n";
#undef WRITE_INT
#undef HASH_INT
}

const char *mb_core_ops_source(void) {
    return
        "impl<T: ?Sized> Deref for &T {\n"
        "    type Target = T;\n"
        "    fn deref(&self) -> &T { *self }\n"
        "}\n"
        "impl<T: ?Sized> Deref for &mut T {\n"
        "    type Target = T;\n"
        "    fn deref(&self) -> &T { &**self }\n"
        "}\n"
        "impl<T: ?Sized> DerefMut for &mut T {\n"
        "    fn deref_mut(&mut self) -> &mut T { &mut **self }\n"
        "}\n";
}

const char *mb_core_cell_source(void) {
    /* OnceCell never overwrites an occupied slot, so references returned by
     * get stay valid. Check occupancy after init in case it reenters set. */
    return
        "impl<T: Copy> Clone for core::cell::Cell<T> {\n"
        "    fn clone(&self) -> Self { core::cell::Cell::new(self.get()) }\n"
        "}\n"
        "pub struct OnceCell<T> { value: UnsafeCell<Option<T>> }\n"
        "impl<T> OnceCell<T> {\n"
        "    pub const fn new() -> Self { Self { value: UnsafeCell::new(None) } }\n"
        "    pub fn get(&self) -> Option<&T> {\n"
        "        unsafe { (&*self.value.get()).as_ref() }\n"
        "    }\n"
        "    pub fn set(&self, value: T) -> Result<(), T> {\n"
        "        if self.get().is_some() { return Err(value); }\n"
        "        unsafe { *self.value.get() = Some(value); }\n"
        "        Ok(())\n"
        "    }\n"
        "    pub fn get_or_init(&self, init: impl FnOnce() -> T) -> &T {\n"
        "        if let Some(value) = self.get() { return value; }\n"
        "        if self.set(init()).is_err() { __mb_panic(\"reentrant OnceCell initialization\"); }\n"
        "        self.get().unwrap()\n"
        "    }\n"
        "}\n"
        "pub struct RefCell<T> { value: UnsafeCell<T>, borrow_flag: Cell<isize> }\n"
        "#[derive(Debug)] pub struct BorrowError;\n"
        "#[derive(Debug)] pub struct BorrowMutError;\n"
        "pub struct Ref<T> { value: &T, borrow_flag: &Cell<isize> }\n"
        "pub struct RefMut<T> { value: &mut T, borrow_flag: &Cell<isize> }\n"
        "impl<T> RefCell<T> {\n"
        "    pub const fn new(value: T) -> Self {\n"
        "        Self { value: UnsafeCell::new(value), borrow_flag: Cell::new(0isize) }\n"
        "    }\n"
        "    pub fn try_borrow(&self) -> Result<Ref<T>, core::cell::BorrowError> {\n"
        "        let count = self.borrow_flag.get();\n"
        "        if count < 0 || count == isize::MAX { return Err(core::cell::BorrowError); }\n"
        "        self.borrow_flag.set(count + 1);\n"
        "        Ok(Ref { value: unsafe { &*self.value.get() }, borrow_flag: &self.borrow_flag })\n"
        "    }\n"
        "    pub fn try_borrow_mut(&self) -> Result<RefMut<T>, core::cell::BorrowMutError> {\n"
        "        if self.borrow_flag.get() != 0 { return Err(core::cell::BorrowMutError); }\n"
        "        self.borrow_flag.set(-1);\n"
        "        Ok(RefMut { value: unsafe { &mut *self.value.get() }, borrow_flag: &self.borrow_flag })\n"
        "    }\n"
        "    pub fn borrow(&self) -> Ref<T> {\n"
        "        self.try_borrow().expect(\"RefCell is already borrowed\")\n"
        "    }\n"
        "    pub fn borrow_mut(&self) -> RefMut<T> {\n"
        "        self.try_borrow_mut().expect(\"RefCell is already borrowed\")\n"
        "    }\n"
        "    pub fn get_mut(&mut self) -> &mut T { self.value.get_mut() }\n"
        "    pub fn into_inner(self) -> T { self.value.into_inner() }\n"
        "}\n"
        "impl<T: Default> RefCell<T> {\n"
        "    pub fn take(&self) -> T {\n"
        "        let replacement: T = Default::default();\n"
        "        let mut guard = self.borrow_mut();\n"
        "        core::mem::replace(&mut *guard, replacement)\n"
        "    }\n"
        "}\n"
        "impl<T> Deref for Ref<T> {\n"
        "    type Target = T;\n"
        "    fn deref(&self) -> &T { self.value }\n"
        "}\n"
        "impl<T> Deref for RefMut<T> {\n"
        "    type Target = T;\n"
        "    fn deref(&self) -> &T { &*self.value }\n"
        "}\n"
        "impl<T> DerefMut for RefMut<T> {\n"
        "    fn deref_mut(&mut self) -> &mut T { &mut *self.value }\n"
        "}\n"
        "impl<T> Drop for Ref<T> {\n"
        "    fn drop(&mut self) { self.borrow_flag.set(self.borrow_flag.get() - 1); }\n"
        "}\n"
        "impl<T> Drop for RefMut<T> {\n"
        "    fn drop(&mut self) { self.borrow_flag.set(0); }\n"
        "}\n";
}

const char *mb_core_vec_source(void) {
    return
        "impl<T, A: Allocator> std::vec::Vec<T, A> {\n"
        "    pub const fn new_in(alloc: A) -> Self {\n"
        "        Self { ptr: core::ptr::null_mut::<T>(), len: 0, cap: 0, alloc }\n"
        "    }\n"
        "    pub fn with_capacity_in(capacity: usize, alloc: A) -> Self {\n"
        "        let mut out = Self::new_in(alloc);\n"
        "        out.reserve_exact(capacity);\n"
        "        out\n"
        "    }\n"
        "    pub const fn allocator(&self) -> &A { &self.alloc }\n"
        "    pub const fn capacity(&self) -> usize { self.cap }\n"
        "    pub fn try_reserve_exact(&mut self, additional: usize) -> Result<(), core::alloc::AllocError> {\n"
        "        if additional <= self.cap - self.len { return Ok(()); }\n"
        "        let cap = match self.len.checked_add(additional) {\n"
        "            Some(n) => n, None => return Err(core::alloc::AllocError),\n"
        "        };\n"
        "        let layout = match core::alloc::Layout::array::<T>(cap) {\n"
        "            Ok(v) => v, Err(_) => return Err(core::alloc::AllocError),\n"
        "        };\n"
        "        let block = if self.cap == 0 { self.alloc.allocate(layout) } else {\n"
        "            let old = match core::alloc::Layout::array::<T>(self.cap) {\n"
        "                Ok(v) => v, Err(_) => return Err(core::alloc::AllocError),\n"
        "            };\n"
        "            let ptr = unsafe { NonNull::new_unchecked(self.ptr.cast::<u8>()) };\n"
        "            unsafe { self.alloc.grow(ptr, old, layout) }\n"
        "        };\n"
        "        self.ptr = match block {\n"
        "            Ok(ptr) => ptr.cast::<T>().as_ptr(),\n"
        "            Err(err) => return Err(err),\n"
        "        };\n"
        "        self.cap = cap;\n"
        "        Ok(())\n"
        "    }\n"
        "    pub fn try_reserve(&mut self, additional: usize) -> Result<(), core::alloc::AllocError> {\n"
        "        if additional <= self.cap - self.len { return Ok(()); }\n"
        "        let doubled = self.cap.checked_mul(2).unwrap_or(usize::MAX);\n"
        "        let additional = if doubled - self.len > additional { doubled - self.len } else { additional };\n"
        "        self.try_reserve_exact(additional)\n"
        "    }\n"
        "    pub fn reserve_exact(&mut self, n: usize) {\n"
        "        if self.try_reserve_exact(n).is_err() { __mb_panic(\"Vec allocation failed\"); }\n"
        "    }\n"
        "    pub fn reserve(&mut self, n: usize) {\n"
        "        if self.try_reserve(n).is_err() { __mb_panic(\"Vec allocation failed\"); }\n"
        "    }\n"
        "    fn push(&mut self, value: T) {\n"
        "        self.reserve(1);\n"
        "        unsafe { self.ptr.add(self.len).write(value); }\n"
        "        self.len += 1;\n"
        "    }\n"
        /* Both slots are initialized and distinct during the swap. Exclude
         * the last slot from the live prefix before moving its value out. */
        "    pub fn swap_remove(&mut self, index: usize) -> T {\n"
        "        if index >= self.len { __mb_panic(\"swap_remove index out of bounds\"); }\n"
        "        let last = self.len - 1usize;\n"
        "        if index != last {\n"
        "            unsafe { core::mem::swap(&mut *self.ptr.add(index), &mut *self.ptr.add(last)); }\n"
        "        }\n"
        "        self.len = last;\n"
        "        unsafe { self.ptr.add(last).read() }\n"
        "    }\n"
        "    fn clear(&mut self) {\n"
        "        while self.len != 0 {\n"
        "            self.len -= 1;\n"
        "            unsafe { core::ptr::drop_in_place(self.ptr.add(self.len)); }\n"
        "        }\n"
        "    }\n"
        /* Swap retained elements into the prefix so every slot stays initialized
         * until the tail is shortened and dropped. */
        "    pub fn dedup(&mut self) where T: PartialEq {\n"
        "        if self.len <= 1 { return; }\n"
        "        let mut write = 1usize;\n"
        "        let mut read = 1usize;\n"
        "        while read < self.len {\n"
        "            if unsafe { *self.ptr.add(read) != *self.ptr.add(write - 1) } {\n"
        "                if write != read {\n"
        "                    unsafe { core::mem::swap(&mut *self.ptr.add(write), &mut *self.ptr.add(read)); }\n"
        "                }\n"
        "                write += 1;\n"
        "            }\n"
        "            read += 1;\n"
        "        }\n"
        "        while self.len > write {\n"
        "            self.len -= 1;\n"
        "            unsafe { core::ptr::drop_in_place(self.ptr.add(self.len)); }\n"
        "        }\n"
        "    }\n"
        "    fn extend_from_slice(&mut self, values: &[T]) where T: Clone {\n"
        "        self.reserve(values.len());\n"
        "        for value in values { self.push(value.clone()); }\n"
        "    }\n"
        "    fn extend<I: IntoIterator<Item = T>>(&mut self, values: I) {\n"
        "        for value in values { self.push(value); }\n"
        "    }\n"
        "    fn resize(&mut self, len: usize, value: T) where T: Clone {\n"
        "        while self.len > len {\n"
        "            self.len -= 1;\n"
        "            unsafe { core::ptr::drop_in_place(self.ptr.add(self.len)); }\n"
        "        }\n"
        "        self.reserve(len - self.len);\n"
        "        while self.len < len { self.push(value.clone()); }\n"
        "    }\n"
        "}\n";
}

const char *mb_core_allocator_source(void) {
    /* The synthetic trait shares the crate root; qualify types to avoid import collisions. */
    return "unsafe trait Allocator {\n"
           " fn allocate(&self, layout: core::alloc::Layout) -> Result<core::ptr::NonNull<[u8]>, core::alloc::AllocError>;\n"
           " unsafe fn deallocate(&self, ptr: core::ptr::NonNull<u8>, layout: core::alloc::Layout);\n"
           " fn allocate_zeroed(&self, layout: core::alloc::Layout) -> Result<core::ptr::NonNull<[u8]>, core::alloc::AllocError> {\n"
           "   let block = self.allocate(layout)?;\n"
           "   unsafe { block.cast::<u8>().as_ptr().write_bytes(0u8, block.len()); }\n"
           "   Ok(block)\n"
           " }\n"
           " unsafe fn grow(&self, ptr: core::ptr::NonNull<u8>, old: core::alloc::Layout, new: core::alloc::Layout) -> Result<core::ptr::NonNull<[u8]>, core::alloc::AllocError> {\n"
           "   let block = self.allocate(new)?;\n"
           "   unsafe {\n"
           "     core::ptr::copy_nonoverlapping(ptr.as_ptr(), block.cast::<u8>().as_ptr(), old.size());\n"
           "     self.deallocate(ptr, old);\n"
           "   }\n"
           "   Ok(block)\n"
           " }\n"
           " unsafe fn grow_zeroed(&self, ptr: core::ptr::NonNull<u8>, old: core::alloc::Layout, new: core::alloc::Layout) -> Result<core::ptr::NonNull<[u8]>, core::alloc::AllocError> {\n"
           "   let block = self.allocate_zeroed(new)?;\n"
           "   unsafe {\n"
           "     core::ptr::copy_nonoverlapping(ptr.as_ptr(), block.cast::<u8>().as_ptr(), old.size());\n"
           "     self.deallocate(ptr, old);\n"
           "   }\n"
           "   Ok(block)\n"
           " }\n"
           " unsafe fn shrink(&self, ptr: core::ptr::NonNull<u8>, old: core::alloc::Layout, new: core::alloc::Layout) -> Result<core::ptr::NonNull<[u8]>, core::alloc::AllocError> {\n"
           "   let block = self.allocate(new)?;\n"
           "   unsafe {\n"
           "     core::ptr::copy_nonoverlapping(ptr.as_ptr(), block.cast::<u8>().as_ptr(), new.size());\n"
           "     self.deallocate(ptr, old);\n"
           "   }\n"
           "   Ok(block)\n"
           " }\n"
           "}\n"
           /* Keep allocator-backed cloning on the same to_vec_in path as slices. */
           "impl<T: Clone, A: Allocator + Clone> Clone for std::vec::Vec<T, A> {\n"
           " fn clone(&self) -> Self { self.as_slice().to_vec_in(self.alloc.clone()) }\n"
           "}\n";
}
const MbCoreTraitInfo *mb_core_lookup_trait(const char *path) {
    MbCorePathParts parts;
    size_t i;

    if (!mb_core_parse_path(path, &parts)) {
        return NULL;
    }

    for (i = 0u; i < (size_t)MB_CORE_TR_COUNT; ++i) {
        const MbCoreTraitInfo *info = &k_core_traits[i];
        if (mb_path_matches_entry(&parts,
                                  info->name,
                                  info->module_path,
                                  info->alt_module_path,
                                  info->crate_mask,
                                  info->in_prelude)) {
            return info;
        }
    }
    return NULL;
}

const MbCoreTraitInfo *mb_core_trait_by_id(MbCoreTraitId id) {
    if ((unsigned int)id >= (unsigned int)MB_CORE_TR_COUNT) {
        return NULL;
    }
    return &k_core_traits[id];
}

size_t mb_core_trait_count(void) {
    return (size_t)MB_CORE_TR_COUNT;
}

const MbCoreTraitInfo *mb_core_trait_at(size_t index) {
    if (index >= (size_t)MB_CORE_TR_COUNT) {
        return NULL;
    }
    return &k_core_traits[index];
}

bool mb_core_trait_has_assoc_type(const MbCoreTraitInfo *trait_info,
                                  const char *assoc_name) {
    size_t i;
    if (trait_info == NULL || trait_info->assoc_type_count > MB_CORE_MAX_ASSOC_TYPES ||
        assoc_name == NULL || assoc_name[0] == '\0') {
        return false;
    }
    for (i = 0u; i < (size_t)trait_info->assoc_type_count; ++i) {
        if (trait_info->assoc_types[i] != NULL &&
            strcmp(trait_info->assoc_types[i], assoc_name) == 0) {
            return true;
        }
    }
    return false;
}

bool mb_core_trait_has_primary_method(const MbCoreTraitInfo *trait_info,
                                      const char *method_name) {
    size_t i;
    if (trait_info == NULL || trait_info->primary_method_count > MB_CORE_MAX_TRAIT_METHODS ||
        method_name == NULL || method_name[0] == '\0') {
        return false;
    }
    for (i = 0u; i < (size_t)trait_info->primary_method_count; ++i) {
        if (trait_info->primary_methods[i] != NULL &&
            strcmp(trait_info->primary_methods[i], method_name) == 0) {
            return true;
        }
    }
    return false;
}

bool mb_core_lookup_trait_assoc(const char *trait_path,
                                const char *assoc_name,
                                const MbCoreTraitInfo **out_trait) {
    const MbCoreTraitInfo *tr = mb_core_lookup_trait(trait_path);
    if (tr == NULL || !mb_core_trait_has_assoc_type(tr, assoc_name)) {
        if (out_trait != NULL) {
            *out_trait = NULL;
        }
        return false;
    }
    if (out_trait != NULL) {
        *out_trait = tr;
    }
    return true;
}

/* -------------------------------------------------------------------------
 * Rank #5: Canonical core::* Built-in Method Registry & C99 Lowering Table
 * ------------------------------------------------------------------------- */

static const MbCoreMethodInfo k_core_methods[] = {
    /* ======================== Slice (&[T]) ======================== */
    { MB_RECV_SLICE, "len", MB_CORE_SELF_REF, 0u, 0u, false, true, "usize",
      MB_LOWER_FIELD, MB_HDR_NONE, NULL, "({r}).len", NULL },
    { MB_RECV_SLICE, "is_empty", MB_CORE_SELF_REF, 0u, 0u, false, true, "bool",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "(({r}).len == 0u)", NULL },
    { MB_RECV_SLICE, "as_ptr", MB_CORE_SELF_REF, 0u, 0u, false, true, "*const T",
      MB_LOWER_FIELD, MB_HDR_NONE, NULL, "({r}).ptr", NULL },
    { MB_RECV_SLICE, "get", MB_CORE_SELF_REF, 1u, 1u, false, true, "Option<&T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_SLICE, "get_unchecked", MB_CORE_SELF_REF, 1u, 1u, true, true, "&T",
      MB_LOWER_BINARY_EXPR, MB_HDR_NONE, NULL, "(&({r}).ptr[({0})])", NULL },
    { MB_RECV_SLICE, "first", MB_CORE_SELF_REF, 0u, 0u, false, true, "Option<&T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_SLICE, "last", MB_CORE_SELF_REF, 0u, 0u, false, true, "Option<&T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_SLICE, "split_first", MB_CORE_SELF_REF, 0u, 0u, false, true, "Option<(&T, &[T])>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_SLICE, "split_last", MB_CORE_SELF_REF, 0u, 0u, false, true, "Option<(&T, &[T])>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_SLICE, "split_at", MB_CORE_SELF_REF, 1u, 1u, false, true, "(&[T], &[T])",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_SLICE, "split_at_checked", MB_CORE_SELF_REF, 1u, 1u, false, true, "Option<(&[T], &[T])>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_SLICE, "first_chunk", MB_CORE_SELF_REF, 0u, 0u, false, true, "Option<&[T; N]>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_SLICE, "last_chunk", MB_CORE_SELF_REF, 0u, 0u, false, true, "Option<&[T; N]>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_SLICE, "split_first_chunk", MB_CORE_SELF_REF, 0u, 0u, false, true, "Option<(&[T; N], &[T])>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_SLICE, "split_last_chunk", MB_CORE_SELF_REF, 0u, 0u, false, true, "Option<(&[T], &[T; N])>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_SLICE, "chunks", MB_CORE_SELF_REF, 1u, 1u, false, false, "Chunks<T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_SLICE, "chunk_by", MB_CORE_SELF_REF, 1u, 1u, false, false, "ChunkBy<T, P>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_SLICE, "chunks_exact", MB_CORE_SELF_REF, 1u, 1u, false, false, "ChunksExact<T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_SLICE, "rchunks", MB_CORE_SELF_REF, 1u, 1u, false, false, "RChunks<T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_SLICE, "rchunks_exact", MB_CORE_SELF_REF, 1u, 1u, false, false, "RChunksExact<T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_SLICE, "windows", MB_CORE_SELF_REF, 1u, 1u, false, false, "Windows<T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_SLICE, "iter", MB_CORE_SELF_REF, 0u, 0u, false, false, "Iter<T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_SLICE, "starts_with", MB_CORE_SELF_REF, 1u, 1u, false, false, "bool",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, NULL, NULL, NULL },
    { MB_RECV_SLICE, "ends_with", MB_CORE_SELF_REF, 1u, 1u, false, false, "bool",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, NULL, NULL, NULL },
    { MB_RECV_SLICE, "contains", MB_CORE_SELF_REF, 1u, 1u, false, false, "bool",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_SLICE, "binary_search", MB_CORE_SELF_REF, 1u, 1u, false, false, "Result<usize, usize>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, "mb_slice_binary_search", NULL, NULL },
    { MB_RECV_SLICE, "binary_search_by", MB_CORE_SELF_REF, 2u, 2u, false, false, "Result<usize, usize>",
      MB_LOWER_CALL_SLICE_SIZE, MB_HDR_CORE, "mb_slice_binary_search",
      "mb_slice_binary_search(({r}).ptr, ({r}).len, sizeof(*({r}).ptr), ({0}), ({1}), NULL)", NULL },
    { MB_RECV_SLICE, "binary_search_by_key", MB_CORE_SELF_REF, 2u, 2u, false, false, "Result<usize, usize>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, "mb_slice_binary_search", NULL, NULL },
    { MB_RECV_SLICE, "partition_point", MB_CORE_SELF_REF, 1u, 1u, false, false, "usize",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_SLICE, "trim_ascii", MB_CORE_SELF_REF, 0u, 0u, false, true, "&[u8]",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, NULL, NULL, NULL },
    { MB_RECV_SLICE, "trim_ascii_start", MB_CORE_SELF_REF, 0u, 0u, false, true, "&[u8]",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, NULL, NULL, NULL },
    { MB_RECV_SLICE, "trim_ascii_end", MB_CORE_SELF_REF, 0u, 0u, false, true, "&[u8]",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, NULL, NULL, NULL },
    { MB_RECV_SLICE, "as_chunks", MB_CORE_SELF_REF, 0u, 0u, false, true, "(&[[T; N]], &[T])",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_SLICE, "as_rchunks", MB_CORE_SELF_REF, 0u, 0u, false, true, "(&[T], &[[T; N]])",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_SLICE, "try_into", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "Result<T, Self::Error>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_SLICE, "cmp", MB_CORE_SELF_REF, 1u, 1u, false, false, "Ordering",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },

    /* ====================== MutSlice (&mut [T]) ====================== */
    { MB_RECV_MUT_SLICE, "as_mut_ptr", MB_CORE_SELF_MUT_REF, 0u, 0u, false, true, "*mut T",
      MB_LOWER_FIELD, MB_HDR_NONE, NULL, "({r}).ptr", NULL },
    { MB_RECV_MUT_SLICE, "get_mut", MB_CORE_SELF_MUT_REF, 1u, 1u, false, true, "Option<&mut T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_MUT_SLICE, "get_unchecked_mut", MB_CORE_SELF_MUT_REF, 1u, 1u, true, true, "&mut T",
      MB_LOWER_BINARY_EXPR, MB_HDR_NONE, NULL, "(&({r}).ptr[({0})])", NULL },
    { MB_RECV_MUT_SLICE, "first_mut", MB_CORE_SELF_MUT_REF, 0u, 0u, false, true, "Option<&mut T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_MUT_SLICE, "last_mut", MB_CORE_SELF_MUT_REF, 0u, 0u, false, true, "Option<&mut T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_MUT_SLICE, "split_first_mut", MB_CORE_SELF_MUT_REF, 0u, 0u, false, true, "Option<(&mut T, &mut [T])>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_MUT_SLICE, "split_last_mut", MB_CORE_SELF_MUT_REF, 0u, 0u, false, true, "Option<(&mut T, &mut [T])>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_MUT_SLICE, "first_chunk_mut", MB_CORE_SELF_MUT_REF, 0u, 0u, false, true, "Option<&mut [T; N]>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_MUT_SLICE, "last_chunk_mut", MB_CORE_SELF_MUT_REF, 0u, 0u, false, true, "Option<&mut [T; N]>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_MUT_SLICE, "split_first_chunk_mut", MB_CORE_SELF_MUT_REF, 0u, 0u, false, true, "Option<(&mut [T; N], &mut [T])>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_MUT_SLICE, "split_last_chunk_mut", MB_CORE_SELF_MUT_REF, 0u, 0u, false, true, "Option<(&mut [T], &mut [T; N])>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_MUT_SLICE, "split_at_mut", MB_CORE_SELF_MUT_REF, 1u, 1u, false, true, "(&mut [T], &mut [T])",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_MUT_SLICE, "split_at_mut_checked", MB_CORE_SELF_MUT_REF, 1u, 1u, false, true, "Option<(&mut [T], &mut [T])>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_MUT_SLICE, "as_chunks_mut", MB_CORE_SELF_MUT_REF, 0u, 0u, false, true, "(&mut [[T; N]], &mut [T])",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_MUT_SLICE, "as_rchunks_mut", MB_CORE_SELF_MUT_REF, 0u, 0u, false, true, "(&mut [T], &mut [[T; N]])",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_MUT_SLICE, "chunks_mut", MB_CORE_SELF_MUT_REF, 1u, 1u, false, false, "ChunksMut<T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_MUT_SLICE, "chunk_by_mut", MB_CORE_SELF_MUT_REF, 1u, 1u, false, false, "ChunkByMut<T, P>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_MUT_SLICE, "chunks_exact_mut", MB_CORE_SELF_MUT_REF, 1u, 1u, false, false, "ChunksExactMut<T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_MUT_SLICE, "rchunks_exact_mut", MB_CORE_SELF_MUT_REF, 1u, 1u, false, false, "RChunksExactMut<T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_MUT_SLICE, "iter_mut", MB_CORE_SELF_MUT_REF, 0u, 0u, false, false, "IterMut<T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_MUT_SLICE, "copy_from_slice", MB_CORE_SELF_MUT_REF, 1u, 1u, false, false, "()",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_slice_copy", "mb_slice_copy(({r}), ({0}))", NULL },
    { MB_RECV_MUT_SLICE, "copy_within", MB_CORE_SELF_MUT_REF, 3u, 3u, false, false, "()",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_slice_copy_within",
      "mb_slice_copy_within(({r}), ({0}), ({1}), ({2}))", NULL },
    { MB_RECV_MUT_SLICE, "fill", MB_CORE_SELF_MUT_REF, 1u, 1u, false, false, "()",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_MUT_SLICE, "fill_with", MB_CORE_SELF_MUT_REF, 1u, 1u, false, false, "()",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_MUT_SLICE, "sort_unstable", MB_CORE_SELF_MUT_REF, 0u, 0u, false, false, "()",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, "mb_slice_sort_unstable", NULL, NULL },
    { MB_RECV_MUT_SLICE, "sort_unstable_by", MB_CORE_SELF_MUT_REF, 1u, 1u, false, false, "()",
      MB_LOWER_CALL_SLICE_SIZE, MB_HDR_CORE, "mb_slice_sort_unstable",
      "mb_slice_sort_unstable(({r}).ptr, ({r}).len, sizeof(*({r}).ptr), ({0}), NULL)", NULL },
    { MB_RECV_MUT_SLICE, "sort_unstable_by_key", MB_CORE_SELF_MUT_REF, 1u, 1u, false, false, "()",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, "mb_slice_sort_unstable", NULL, NULL },
    { MB_RECV_SLICE, "is_sorted", MB_CORE_SELF_REF, 0u, 0u, false, false, "bool",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, NULL, NULL, NULL },
    { MB_RECV_SLICE, "is_sorted_by", MB_CORE_SELF_REF, 1u, 1u, false, false, "bool",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, NULL, NULL, NULL },
    { MB_RECV_SLICE, "is_sorted_by_key", MB_CORE_SELF_REF, 1u, 1u, false, false, "bool",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, NULL, NULL, NULL },
    { MB_RECV_MUT_SLICE, "reverse", MB_CORE_SELF_MUT_REF, 0u, 0u, false, true, "()",
      MB_LOWER_CALL_SLICE_SIZE, MB_HDR_CORE, "mb_slice_reverse",
      "mb_slice_reverse(({r}).ptr, ({r}).len, sizeof(*({r}).ptr))", NULL },
    { MB_RECV_MUT_SLICE, "swap", MB_CORE_SELF_MUT_REF, 2u, 2u, false, true, "()",
      MB_LOWER_CALL_SLICE_SIZE, MB_HDR_CORE, "mb_mem_swap",
      "mb_mem_swap(&({r}).ptr[({0})], &({r}).ptr[({1})], sizeof(*({r}).ptr))", NULL },

    /* =========================== Str (&str) =========================== */
    { MB_RECV_STR, "len", MB_CORE_SELF_REF, 0u, 0u, false, true, "usize",
      MB_LOWER_FIELD, MB_HDR_NONE, NULL, "({r}).len", NULL },
    { MB_RECV_STR, "is_empty", MB_CORE_SELF_REF, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_str_is_empty", "mb_str_is_empty({r})", NULL },
    { MB_RECV_STR, "as_bytes", MB_CORE_SELF_REF, 0u, 0u, false, true, "&[u8]",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_str_as_bytes", "mb_str_as_bytes({r})", NULL },
    { MB_RECV_STR, "as_ptr", MB_CORE_SELF_REF, 0u, 0u, false, true, "*const u8",
      MB_LOWER_FIELD, MB_HDR_NONE, NULL, "({r}).ptr", NULL },
    { MB_RECV_STR, "chars", MB_CORE_SELF_REF, 0u, 0u, false, false, "Chars",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, "mb_chars_next", NULL, NULL },
    { MB_RECV_STR, "bytes", MB_CORE_SELF_REF, 0u, 0u, false, false, "Bytes",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_STR, "char_indices", MB_CORE_SELF_REF, 0u, 0u, false, false, "CharIndices",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, "mb_char_indices_next", NULL, NULL },
    { MB_RECV_STR, "lines", MB_CORE_SELF_REF, 0u, 0u, false, false, "Lines",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_str_lines",
      "mb_str_lines((const char *)({r}).ptr, ({r}).len)", NULL },
    { MB_RECV_STR, "split", MB_CORE_SELF_REF, 1u, 1u, false, false, "Split",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, NULL, NULL, NULL },
    { MB_RECV_STR, "split_once", MB_CORE_SELF_REF, 1u, 1u, false, false, "Option<(&str, &str)>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, NULL, NULL, NULL },
    { MB_RECV_STR, "rsplit_once", MB_CORE_SELF_REF, 1u, 1u, false, false, "Option<(&str, &str)>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, NULL, NULL, NULL },
    { MB_RECV_STR, "trim", MB_CORE_SELF_REF, 0u, 0u, false, false, "&str",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, "mb_chars_trim_matches", NULL, NULL },
    { MB_RECV_STR, "trim_ascii_start", MB_CORE_SELF_REF, 0u, 0u, false, true, "&str",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, NULL, NULL, NULL },
    { MB_RECV_STR, "trim_ascii_end", MB_CORE_SELF_REF, 0u, 0u, false, true, "&str",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, NULL, NULL, NULL },
    { MB_RECV_STR, "trim_ascii", MB_CORE_SELF_REF, 0u, 0u, false, true, "&str",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_str_trim_ascii", "mb_str_trim_ascii({r})", NULL },
    { MB_RECV_STR, "trim_start", MB_CORE_SELF_REF, 0u, 0u, false, false, "&str",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, NULL, NULL, NULL },
    { MB_RECV_STR, "trim_end", MB_CORE_SELF_REF, 0u, 0u, false, false, "&str",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, NULL, NULL, NULL },
    { MB_RECV_STR, "trim_matches", MB_CORE_SELF_REF, 1u, 1u, false, false, "&str",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, "mb_chars_trim_matches", NULL, NULL },
    { MB_RECV_STR, "trim_start_matches", MB_CORE_SELF_REF, 1u, 1u, false, false, "&str",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, "mb_chars_trim_matches", NULL, NULL },
    { MB_RECV_STR, "trim_end_matches", MB_CORE_SELF_REF, 1u, 1u, false, false, "&str",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, "mb_chars_trim_matches", NULL, NULL },
    { MB_RECV_STR, "starts_with", MB_CORE_SELF_REF, 1u, 1u, false, false, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_str_starts_with",
      "mb_str_starts_with(({r}), ({0}))", NULL },
    { MB_RECV_STR, "ends_with", MB_CORE_SELF_REF, 1u, 1u, false, false, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_str_ends_with",
      "mb_str_ends_with(({r}), ({0}))", NULL },
    { MB_RECV_STR, "strip_prefix", MB_CORE_SELF_REF, 1u, 1u, false, false, "Option<&str>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, "mb_str_starts_with", NULL, NULL },
    { MB_RECV_STR, "strip_suffix", MB_CORE_SELF_REF, 1u, 1u, false, false, "Option<&str>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, "mb_str_ends_with", NULL, NULL },
    { MB_RECV_STR, "find", MB_CORE_SELF_REF, 1u, 1u, false, false, "Option<usize>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, "mb_str_find_substr", NULL, NULL },
    { MB_RECV_STR, "rfind", MB_CORE_SELF_REF, 1u, 1u, false, false, "Option<usize>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, NULL, NULL, NULL },
    { MB_RECV_STR, "contains", MB_CORE_SELF_REF, 1u, 1u, false, false, "bool",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, "mb_str_find_substr", NULL, NULL },
    { MB_RECV_STR, "split_at", MB_CORE_SELF_REF, 1u, 1u, false, true, "(&str, &str)",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_str_split_at",
      "mb_str_split_at(({r}), ({0}))", NULL },
    { MB_RECV_STR, "split_at_checked", MB_CORE_SELF_REF, 1u, 1u, false, true, "Option<(&str, &str)>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, NULL, NULL, NULL },
    { MB_RECV_STR, "is_char_boundary", MB_CORE_SELF_REF, 1u, 1u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_str_is_char_boundary",
      "mb_str_is_char_boundary(({r}), ({0}))", NULL },
    { MB_RECV_STR, "floor_char_boundary", MB_CORE_SELF_REF, 1u, 1u, false, true, "usize",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, NULL, NULL, NULL },
    { MB_RECV_STR, "ceil_char_boundary", MB_CORE_SELF_REF, 1u, 1u, false, true, "usize",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, NULL, NULL, NULL },
    { MB_RECV_STR, "get", MB_CORE_SELF_REF, 1u, 1u, false, false, "Option<&str>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, NULL, NULL, NULL },
    { MB_RECV_STR, "parse", MB_CORE_SELF_REF, 0u, 0u, false, false, "Result<F, F::Err>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, "mb_parse_u64_radix", NULL, NULL },
    { MB_RECV_STR, "eq_ignore_ascii_case", MB_CORE_SELF_REF, 1u, 1u, false, true, "bool",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, NULL, NULL, NULL },
    { MB_RECV_STR, "is_ascii", MB_CORE_SELF_REF, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_str_is_ascii",
      "mb_str_is_ascii((const char *)({r}).ptr, ({r}).len)", NULL },
    { MB_RECV_STR, "split_ascii_whitespace", MB_CORE_SELF_REF, 0u, 0u, false, false, "SplitAsciiWhitespace",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, NULL, NULL, NULL },
    { MB_RECV_STR, "cmp", MB_CORE_SELF_REF, 1u, 1u, false, false, "Ordering",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, NULL, NULL, NULL },

    /* =========================== Iter =========================== */
    { MB_RECV_ITER, "next", MB_CORE_SELF_MUT_REF, 0u, 0u, false, false, "Option<Self::Item>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "next_back", MB_CORE_SELF_MUT_REF, 0u, 0u, false, false, "Option<Self::Item>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "map", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "Map<Self, F>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "filter", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "Filter<Self, P>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "filter_map", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "FilterMap<Self, F>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "flat_map", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "FlatMap<Self, U, F>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "take", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "Take<Self>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "take_while", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "TakeWhile<Self, P>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "skip", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "Skip<Self>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "skip_while", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "SkipWhile<Self, P>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "enumerate", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "Enumerate<Self>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "zip", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "Zip<Self, U::IntoIter>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "rev", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "Rev<Self>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "chain", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "Chain<Self, U::IntoIter>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "copied", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "Copied<Self>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "cloned", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "Cloned<Self>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "fold", MB_CORE_SELF_VALUE, 2u, 2u, false, false, "B",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "try_fold", MB_CORE_SELF_MUT_REF, 2u, 2u, false, false, "R",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "for_each", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "()",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "find", MB_CORE_SELF_MUT_REF, 1u, 1u, false, false, "Option<Self::Item>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "position", MB_CORE_SELF_MUT_REF, 1u, 1u, false, false, "Option<usize>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "rposition", MB_CORE_SELF_MUT_REF, 1u, 1u, false, false, "Option<usize>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "any", MB_CORE_SELF_MUT_REF, 1u, 1u, false, false, "bool",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "all", MB_CORE_SELF_MUT_REF, 1u, 1u, false, false, "bool",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "count", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "usize",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "sum", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "S",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "min", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "Option<Self::Item>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "max", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "Option<Self::Item>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "max_by_key", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "Option<Self::Item>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "collect", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "B",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "nth", MB_CORE_SELF_MUT_REF, 1u, 1u, false, false, "Option<Self::Item>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "peekable", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "Peekable<Self>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ITER, "fuse", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "Fuse<Self>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },

    /* =========================== Option =========================== */
    { MB_RECV_OPTION, "is_some", MB_CORE_SELF_REF, 0u, 0u, false, true, "bool",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "(({r}).tag == (uint32_t){ty}__TAG_Some)", "Option" },
    { MB_RECV_OPTION, "is_none", MB_CORE_SELF_REF, 0u, 0u, false, true, "bool",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "(({r}).tag == (uint32_t){ty}__TAG_None)", "Option" },
    { MB_RECV_OPTION, "is_some_and", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "bool",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_OPTION, "is_none_or", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "bool",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_OPTION, "unwrap", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "T",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, "mb_panic_cstr", NULL, NULL },
    { MB_RECV_OPTION, "expect", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "T",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, "mb_panic_cstr", NULL, NULL },
    { MB_RECV_OPTION, "unwrap_or", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "T",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_OPTION, "unwrap_or_else", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "T",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_OPTION, "unwrap_or_default", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "T",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_OPTION, "unwrap_unchecked", MB_CORE_SELF_VALUE, 0u, 0u, true, true, "T",
      MB_LOWER_FIELD, MB_HDR_NONE, NULL, "({r}).data.Some._0", NULL },
    { MB_RECV_OPTION, "map", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "Option<U>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_OPTION, "map_or", MB_CORE_SELF_VALUE, 2u, 2u, false, false, "U",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_OPTION, "map_or_else", MB_CORE_SELF_VALUE, 2u, 2u, false, false, "U",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_OPTION, "and_then", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "Option<U>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_OPTION, "or_else", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "Option<T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_OPTION, "ok_or", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "Result<T, E>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_OPTION, "ok_or_else", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "Result<T, E>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_OPTION, "as_ref", MB_CORE_SELF_REF, 0u, 0u, false, true, "Option<&T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_OPTION, "as_mut", MB_CORE_SELF_MUT_REF, 0u, 0u, false, true, "Option<&mut T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_OPTION, "as_deref", MB_CORE_SELF_REF, 0u, 0u, false, false, "Option<&T::Target>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_OPTION, "as_deref_mut", MB_CORE_SELF_MUT_REF, 0u, 0u, false, false, "Option<&mut T::Target>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_OPTION, "take", MB_CORE_SELF_MUT_REF, 0u, 0u, false, true, "Option<T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_OPTION, "replace", MB_CORE_SELF_MUT_REF, 1u, 1u, false, true, "Option<T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_OPTION, "copied", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "Option<T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_OPTION, "cloned", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "Option<T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_OPTION, "transpose", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "Result<Option<T>, E>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_OPTION, "flatten", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "Option<T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_OPTION, "filter", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "Option<T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },

    /* =========================== Result =========================== */
    { MB_RECV_RESULT, "is_ok", MB_CORE_SELF_REF, 0u, 0u, false, true, "bool",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "(({r}).tag == (uint32_t){ty}__TAG_Ok)", "Result" },
    { MB_RECV_RESULT, "is_err", MB_CORE_SELF_REF, 0u, 0u, false, true, "bool",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "(({r}).tag == (uint32_t){ty}__TAG_Err)", "Result" },
    { MB_RECV_RESULT, "is_ok_and", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "bool",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_RESULT, "is_err_and", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "bool",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_RESULT, "unwrap", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "T",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, "mb_panic_cstr", NULL, NULL },
    { MB_RECV_RESULT, "expect", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "T",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, "mb_panic_cstr", NULL, NULL },
    { MB_RECV_RESULT, "unwrap_err", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "E",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, "mb_panic_cstr", NULL, NULL },
    { MB_RECV_RESULT, "expect_err", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "E",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, "mb_panic_cstr", NULL, NULL },
    { MB_RECV_RESULT, "unwrap_or", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "T",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_RESULT, "unwrap_or_else", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "T",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_RESULT, "unwrap_or_default", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "T",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_RESULT, "unwrap_unchecked", MB_CORE_SELF_VALUE, 0u, 0u, true, true, "T",
      MB_LOWER_FIELD, MB_HDR_NONE, NULL, "({r}).data.Ok._0", NULL },
    { MB_RECV_RESULT, "map", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "Result<U, E>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_RESULT, "map_or", MB_CORE_SELF_VALUE, 2u, 2u, false, false, "U",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_RESULT, "map_or_else", MB_CORE_SELF_VALUE, 2u, 2u, false, false, "U",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_RESULT, "map_err", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "Result<T, F>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_RESULT, "and_then", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "Result<U, E>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_RESULT, "or_else", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "Result<T, F>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_RESULT, "ok", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "Option<T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_RESULT, "err", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "Option<E>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_RESULT, "as_ref", MB_CORE_SELF_REF, 0u, 0u, false, true, "Result<&T, &E>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_RESULT, "as_mut", MB_CORE_SELF_MUT_REF, 0u, 0u, false, true, "Result<&mut T, &mut E>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_RESULT, "copied", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "Result<T, E>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_RESULT, "cloned", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "Result<T, E>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_RESULT, "transpose", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "Option<Result<T, E>>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_RESULT, "flatten", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "Result<T, E>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },

    /* =========================== Int =========================== */
    /* wrapping_* */
    { MB_RECV_INT, "wrapping_add", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_wrapping_add_{ty}",
      "mb_wrapping_add_{ty}(({r}), ({0}))", "u64" },
    { MB_RECV_INT, "wrapping_sub", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_wrapping_sub_{ty}",
      "mb_wrapping_sub_{ty}(({r}), ({0}))", "u64" },
    { MB_RECV_INT, "wrapping_mul", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_wrapping_mul_{ty}",
      "mb_wrapping_mul_{ty}(({r}), ({0}))", "u64" },
    { MB_RECV_INT, "wrapping_div", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "u64" },
    { MB_RECV_INT, "wrapping_rem", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "u64" },
    { MB_RECV_INT, "wrapping_neg", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "Self",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_wrapping_neg_{ty}",
      "mb_wrapping_neg_{ty}({r})", "u64" },
    { MB_RECV_INT, "wrapping_shl", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "u64" },
    { MB_RECV_INT, "wrapping_shr", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "u64" },
    { MB_RECV_INT, "wrapping_abs", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "Self",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "i64" },
    { MB_RECV_INT, "wrapping_pow", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "u64" },
    { MB_RECV_INT, "wrapping_add_signed", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "u64" },
    { MB_RECV_INT, "wrapping_add_unsigned", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "i64" },
    { MB_RECV_INT, "wrapping_sub_unsigned", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "i64" },

    /* saturating_* */
    { MB_RECV_INT, "saturating_add", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_saturating_add_{ty}",
      "mb_saturating_add_{ty}(({r}), ({0}))", "u64" },
    { MB_RECV_INT, "saturating_sub", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_saturating_sub_{ty}",
      "mb_saturating_sub_{ty}(({r}), ({0}))", "u64" },
    { MB_RECV_INT, "saturating_mul", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_saturating_mul_{ty}",
      "mb_saturating_mul_{ty}(({r}), ({0}))", "u64" },
    { MB_RECV_INT, "saturating_div", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "u64" },
    { MB_RECV_INT, "saturating_neg", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "Self",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "i64" },
    { MB_RECV_INT, "saturating_abs", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "Self",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "i64" },
    { MB_RECV_INT, "saturating_pow", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "u64" },
    { MB_RECV_INT, "saturating_add_signed", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "u64" },
    { MB_RECV_INT, "saturating_add_unsigned", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "i64" },
    { MB_RECV_INT, "saturating_sub_unsigned", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "i64" },

    /* checked_* */
    { MB_RECV_INT, "checked_add", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Option<Self>",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_checked_add_{ty}",
      "mb_checked_add_{ty}(({r}), ({0}))", "u64" },
    { MB_RECV_INT, "checked_sub", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Option<Self>",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_checked_sub_{ty}",
      "mb_checked_sub_{ty}(({r}), ({0}))", "u64" },
    { MB_RECV_INT, "checked_mul", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Option<Self>",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_checked_mul_{ty}",
      "mb_checked_mul_{ty}(({r}), ({0}))", "u64" },
    { MB_RECV_INT, "checked_div", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Option<Self>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "u64" },
    { MB_RECV_INT, "checked_div_euclid", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Option<Self>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "u64" },
    { MB_RECV_INT, "checked_rem", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Option<Self>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "u64" },
    { MB_RECV_INT, "checked_neg", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "Option<Self>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "i64" },
    { MB_RECV_INT, "checked_shl", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Option<Self>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "u64" },
    { MB_RECV_INT, "checked_shr", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Option<Self>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "u64" },
    { MB_RECV_INT, "checked_abs", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "Option<Self>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "i64" },
    { MB_RECV_INT, "checked_pow", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Option<Self>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "u64" },
    { MB_RECV_INT, "checked_next_power_of_two", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "Option<Self>",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_checked_next_power_of_two_{ty}",
      "mb_checked_next_power_of_two_{ty}({r})", "u64" },
    { MB_RECV_INT, "checked_next_multiple_of", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Option<Self>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "u64" },
    { MB_RECV_INT, "next_multiple_of", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_next_multiple_of_{ty}",
      "mb_next_multiple_of_{ty}(({r}), ({0}))", "u64" },
    { MB_RECV_INT, "is_multiple_of", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "bool",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_is_multiple_of_{ty}",
      "mb_is_multiple_of_{ty}(({r}), ({0}))", "u64" },
    { MB_RECV_INT, "checked_div_ceil", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Option<Self>",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_checked_div_ceil_{ty}",
      "mb_checked_div_ceil_{ty}(({r}), ({0}))", "u64" },
    { MB_RECV_INT, "checked_ilog2", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "Option<u32>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "u64" },
    { MB_RECV_INT, "checked_add_signed", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Option<Self>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "u64" },
    { MB_RECV_INT, "checked_add_unsigned", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Option<Self>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "i64" },
    { MB_RECV_INT, "checked_sub_unsigned", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Option<Self>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "i64" },

    /* overflowing_* */
    { MB_RECV_INT, "overflowing_add", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "(Self, bool)",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_overflowing_add_{ty}",
      "mb_overflowing_add_{ty}(({r}), ({0}))", "u64" },
    { MB_RECV_INT, "overflowing_sub", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "(Self, bool)",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_overflowing_sub_{ty}",
      "mb_overflowing_sub_{ty}(({r}), ({0}))", "u64" },
    { MB_RECV_INT, "overflowing_mul", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "(Self, bool)",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_overflowing_mul_{ty}",
      "mb_overflowing_mul_{ty}(({r}), ({0}))", "u64" },
    { MB_RECV_INT, "overflowing_div", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "(Self, bool)",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "u64" },
    { MB_RECV_INT, "overflowing_rem", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "(Self, bool)",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "u64" },
    { MB_RECV_INT, "overflowing_neg", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "(Self, bool)",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "i64" },
    { MB_RECV_INT, "overflowing_shl", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "(Self, bool)",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "u64" },
    { MB_RECV_INT, "overflowing_shr", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "(Self, bool)",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "u64" },
    { MB_RECV_INT, "overflowing_abs", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "(Self, bool)",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "i64" },
    { MB_RECV_INT, "overflowing_pow", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "(Self, bool)",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "u64" },

    /* Multi-precision, bit-ops, endianness, math, parsing */
    { MB_RECV_INT, "pow", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, NULL },
    { MB_RECV_INT, "carrying_add", MB_CORE_SELF_VALUE, 2u, 2u, false, true, "(Self, bool)",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "u64" },
    { MB_RECV_INT, "borrowing_sub", MB_CORE_SELF_VALUE, 2u, 2u, false, true, "(Self, bool)",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "u64" },
    { MB_RECV_INT, "widening_mul", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "(Self, Self)",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, "mb_u128_mul_u64", NULL, "u64" },
    { MB_RECV_INT, "leading_zeros", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "u32",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_leading_zeros_{ty}",
      "mb_leading_zeros_{ty}({r})", "u64" },
    { MB_RECV_INT, "trailing_zeros", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "u32",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_trailing_zeros_{ty}",
      "mb_trailing_zeros_{ty}({r})", "u64" },
    { MB_RECV_INT, "leading_ones", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "u32",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_leading_zeros_{ty}",
      "mb_leading_zeros_{ty}(~({r}))", "u64" },
    { MB_RECV_INT, "trailing_ones", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "u32",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_trailing_zeros_{ty}",
      "mb_trailing_zeros_{ty}(~({r}))", "u64" },
    { MB_RECV_INT, "count_ones", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "u32",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_count_ones_{ty}",
      "mb_count_ones_{ty}({r})", "u64" },
    { MB_RECV_INT, "count_zeros", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "u32",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_count_ones_{ty}",
      "mb_count_ones_{ty}(~({r}))", "u64" },
    { MB_RECV_INT, "swap_bytes", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "Self",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_swap_bytes_{ty}",
      "mb_swap_bytes_{ty}({r})", "u64" },
    { MB_RECV_INT, "reverse_bits", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "Self",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, NULL, NULL, "u64" },
    { MB_RECV_INT, "rotate_left", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_rotate_left_{ty}",
      "mb_rotate_left_{ty}(({r}), ({0}))", "u64" },
    { MB_RECV_INT, "rotate_right", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_rotate_right_{ty}",
      "mb_rotate_right_{ty}(({r}), ({0}))", "u64" },
    { MB_RECV_INT, "to_le_bytes", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "[u8; N]",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, "u64" },
    { MB_RECV_INT, "from_le_bytes", MB_CORE_SELF_ASSOC, 1u, 1u, false, true, "Self",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, "u64" },
    { MB_RECV_INT, "to_be_bytes", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "[u8; N]",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, "u64" },
    { MB_RECV_INT, "from_be_bytes", MB_CORE_SELF_ASSOC, 1u, 1u, false, true, "Self",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, "u64" },
    { MB_RECV_INT, "to_ne_bytes", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "[u8; N]",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, "u64" },
    { MB_RECV_INT, "from_ne_bytes", MB_CORE_SELF_ASSOC, 1u, 1u, false, true, "Self",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, "u64" },
    { MB_RECV_INT, "to_le", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "Self",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "({r})", "u64" },
    { MB_RECV_INT, "from_le", MB_CORE_SELF_ASSOC, 1u, 1u, false, true, "Self",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "({0})", "u64" },
    { MB_RECV_INT, "to_be", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "Self",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_swap_bytes_{ty}",
      "mb_swap_bytes_{ty}({r})", "u64" },
    { MB_RECV_INT, "from_be", MB_CORE_SELF_ASSOC, 1u, 1u, false, true, "Self",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_swap_bytes_{ty}",
      "mb_swap_bytes_{ty}({0})", "u64" },
    { MB_RECV_INT, "next_power_of_two", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "Self",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_next_power_of_two_{ty}",
      "mb_next_power_of_two_{ty}({r})", "u64" },
    { MB_RECV_INT, "is_power_of_two", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_is_power_of_two_{ty}",
      "mb_is_power_of_two_{ty}({r})", "u64" },
    { MB_RECV_INT, "div_ceil", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_div_ceil_{ty}",
      "mb_div_ceil_{ty}(({r}), ({0}))", "u64" },
    { MB_RECV_INT, "cast_signed", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "SignedSelf",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, "u64" },
    { MB_RECV_INT, "cast_unsigned", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "UnsignedSelf",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, "i64" },
    { MB_RECV_INT, "ilog2", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "u32",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_INTRINSICS, "mb_leading_zeros_{ty}", NULL, "u64" },
    { MB_RECV_INT, "min", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "Self",
      MB_LOWER_BINARY_EXPR, MB_HDR_NONE, NULL, "(({r}) < ({0}) ? ({r}) : ({0}))", "u64" },
    { MB_RECV_INT, "max", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "Self",
      MB_LOWER_BINARY_EXPR, MB_HDR_NONE, NULL, "(({r}) > ({0}) ? ({r}) : ({0}))", "u64" },
    { MB_RECV_INT, "clamp", MB_CORE_SELF_VALUE, 2u, 2u, false, false, "Self",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_clamp_{ty}",
      "mb_clamp_{ty}(({r}), ({0}), ({1}))", "u64" },
    { MB_RECV_INT, "cmp", MB_CORE_SELF_REF, 1u, 1u, false, false, "Ordering",
      MB_LOWER_BINARY_EXPR, MB_HDR_NONE, NULL,
      "(({r}) < ({0}) ? MB_ORD_LESS : (({r}) > ({0}) ? MB_ORD_GREATER : MB_ORD_EQUAL))", "u64" },
    { MB_RECV_INT, "abs", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "Self",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_abs_diff_{ty}",
      "mb_bits_u{width}_to_{ty}(mb_abs_diff_{ty}(({r}), 0))", "i64" },
    { MB_RECV_INT, "abs_diff", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "UnsignedSelf",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_abs_diff_{ty}",
      "mb_abs_diff_{ty}(({r}), ({0}))", "u64" },
    { MB_RECV_INT, "signum", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "Self",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL,
      "(({r}) > 0 ? 1 : (({r}) < 0 ? -1 : 0))", "i64" },
    { MB_RECV_INT, "from_str_radix", MB_CORE_SELF_ASSOC, 2u, 2u, false, true, "Result<Self, ParseIntError>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, NULL, NULL, "u64" },
    { MB_RECV_INT, "rem_euclid", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, NULL, NULL, "i64" },
    { MB_RECV_INT, "div_euclid", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, NULL, NULL, "i64" },

    /* u8 ASCII helpers on Int receiver */
    { MB_RECV_INT, "is_ascii", MB_CORE_SELF_REF, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_is_ascii",
      "mb_char_is_ascii((uint32_t)({r}))", "u8" },
    { MB_RECV_INT, "is_ascii_digit", MB_CORE_SELF_REF, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_is_ascii_digit",
      "mb_char_is_ascii_digit((uint32_t)({r}))", "u8" },
    { MB_RECV_INT, "is_ascii_hexdigit", MB_CORE_SELF_REF, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_is_ascii_hexdigit",
      "mb_char_is_ascii_hexdigit((uint32_t)({r}))", "u8" },
    { MB_RECV_INT, "is_ascii_alphabetic", MB_CORE_SELF_REF, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_is_ascii_alphabetic",
      "mb_char_is_ascii_alphabetic((uint32_t)({r}))", "u8" },
    { MB_RECV_INT, "is_ascii_alphanumeric", MB_CORE_SELF_REF, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_is_ascii_alphanumeric",
      "mb_char_is_ascii_alphanumeric((uint32_t)({r}))", "u8" },
    { MB_RECV_INT, "is_ascii_whitespace", MB_CORE_SELF_REF, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_is_ascii_whitespace",
      "mb_char_is_ascii_whitespace((uint32_t)({r}))", "u8" },
    { MB_RECV_INT, "is_ascii_graphic", MB_CORE_SELF_REF, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_is_ascii_graphic",
      "mb_char_is_ascii_graphic((uint32_t)({r}))", "u8" },
    { MB_RECV_INT, "is_ascii_control", MB_CORE_SELF_REF, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_is_ascii_control",
      "mb_char_is_ascii_control((uint32_t)({r}))", "u8" },
    { MB_RECV_INT, "is_ascii_punctuation", MB_CORE_SELF_REF, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_is_ascii_punctuation",
      "mb_char_is_ascii_punctuation((uint32_t)({r}))", "u8" },
    { MB_RECV_INT, "is_ascii_lowercase", MB_CORE_SELF_REF, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_is_ascii_lowercase",
      "mb_char_is_ascii_lowercase((uint32_t)({r}))", "u8" },
    { MB_RECV_INT, "is_ascii_uppercase", MB_CORE_SELF_REF, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_is_ascii_uppercase",
      "mb_char_is_ascii_uppercase((uint32_t)({r}))", "u8" },
    { MB_RECV_INT, "to_ascii_lowercase", MB_CORE_SELF_REF, 0u, 0u, false, true, "u8",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_to_ascii_lowercase",
      "((uint8_t)mb_char_to_ascii_lowercase((uint32_t)({r})))", "u8" },
    { MB_RECV_INT, "to_ascii_uppercase", MB_CORE_SELF_REF, 0u, 0u, false, true, "u8",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_to_ascii_uppercase",
      "((uint8_t)mb_char_to_ascii_uppercase((uint32_t)({r})))", "u8" },

    /* =========================== Float =========================== */
    { MB_RECV_FLOAT, "rem_euclid", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "Self",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_MATH, NULL, NULL, "f64" },
    { MB_RECV_FLOAT, "div_euclid", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "Self",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_MATH, NULL, NULL, "f64" },
    { MB_RECV_FLOAT, "copysign", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_MATH, NULL, NULL, "f64" },
    { MB_RECV_FLOAT, "signum", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "Self",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_MATH, NULL, NULL, "f64" },
    { MB_RECV_FLOAT, "partial_cmp", MB_CORE_SELF_REF, 1u, 1u, false, false, "Option<Ordering>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_MATH, NULL, NULL, "f64" },
    { MB_RECV_FLOAT, "to_bits", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "u64",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_CORE, "mb_{ty}_to_bits",
      "mb_{ty}_to_bits({r})", "f64" },
    { MB_RECV_FLOAT, "from_bits", MB_CORE_SELF_ASSOC, 1u, 1u, false, true, "Self",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_CORE, "mb_{ty}_from_bits",
      "mb_{ty}_from_bits({0})", "f64" },
    { MB_RECV_FLOAT, "is_nan", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_MATH, "isnan", "(isnan({r}) != 0)", "f64" },
    { MB_RECV_FLOAT, "is_infinite", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_MATH, "isinf", "(isinf({r}) != 0)", "f64" },
    { MB_RECV_FLOAT, "is_finite", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_MATH, "isfinite", "(isfinite({r}) != 0)", "f64" },
    { MB_RECV_FLOAT, "abs", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "Self",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_CORE, "mb_{ty}_abs",
      "mb_{ty}_abs({r})", "f64" },
    { MB_RECV_FLOAT, "floor", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "Self",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_f64_floor", "mb_f64_floor({r})", "f64" },
    { MB_RECV_FLOAT, "ceil", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "Self",
      MB_LOWER_CALL_DIRECT, MB_HDR_MATH, "ceil", "ceil({r})", "f64" },
    { MB_RECV_FLOAT, "round", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "Self",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_f64_round", "mb_f64_round({r})", "f64" },
    { MB_RECV_FLOAT, "sqrt", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "Self",
      MB_LOWER_CALL_DIRECT, MB_HDR_MATH, "sqrt", "sqrt({r})", "f64" },
    { MB_RECV_FLOAT, "ln", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "Self",
      MB_LOWER_CALL_DIRECT, MB_HDR_MATH, "log", "log({r})", "f64" },
    { MB_RECV_FLOAT, "exp", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "Self",
      MB_LOWER_CALL_DIRECT, MB_HDR_MATH, "exp", "exp({r})", "f64" },
    { MB_RECV_FLOAT, "min", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_CORE, "mb_{ty}_min",
      "mb_{ty}_min(({r}), ({0}))", "f64" },
    { MB_RECV_FLOAT, "max", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_CORE, "mb_{ty}_max",
      "mb_{ty}_max(({r}), ({0}))", "f64" },
    { MB_RECV_FLOAT, "clamp", MB_CORE_SELF_VALUE, 2u, 2u, false, true, "Self",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_clamp_{ty}",
      "mb_clamp_{ty}(({r}), ({0}), ({1}))", "f64" },
    { MB_RECV_FLOAT, "to_le_bytes", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "[u8; N]",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, "mb_{ty}_to_bits", NULL, "f64" },
    { MB_RECV_FLOAT, "from_le_bytes", MB_CORE_SELF_ASSOC, 1u, 1u, false, true, "Self",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, "mb_{ty}_from_bits", NULL, "f64" },
    { MB_RECV_FLOAT, "to_be_bytes", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "[u8; N]",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, "mb_{ty}_to_bits", NULL, "f64" },
    { MB_RECV_FLOAT, "from_be_bytes", MB_CORE_SELF_ASSOC, 1u, 1u, false, true, "Self",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, "mb_{ty}_from_bits", NULL, "f64" },

    /* =========================== Char =========================== */
    { MB_RECV_CHAR, "escape_debug", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "EscapeDebug",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_escape_debug", "mb_char_escape_debug({r})", NULL },
    { MB_RECV_CHAR, "escape_default", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "EscapeDefault",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_escape_default", "mb_char_escape_default({r})", NULL },
    { MB_RECV_CHAR, "escape_unicode", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "EscapeUnicode",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_escape_unicode", "mb_char_escape_unicode({r})", NULL },
    { MB_RECV_CHAR, "is_control", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_is_control", "mb_char_is_control({r})", NULL },
    { MB_RECV_CHAR, "is_whitespace", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_is_whitespace", "mb_char_is_whitespace({r})", NULL },
    { MB_RECV_CHAR, "is_ascii", MB_CORE_SELF_REF, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_is_ascii",
      "mb_char_is_ascii({r})", NULL },
    { MB_RECV_CHAR, "is_ascii_digit", MB_CORE_SELF_REF, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_is_ascii_digit",
      "mb_char_is_ascii_digit({r})", NULL },
    { MB_RECV_CHAR, "is_ascii_hexdigit", MB_CORE_SELF_REF, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_is_ascii_hexdigit",
      "mb_char_is_ascii_hexdigit({r})", NULL },
    { MB_RECV_CHAR, "is_ascii_alphabetic", MB_CORE_SELF_REF, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_is_ascii_alphabetic",
      "mb_char_is_ascii_alphabetic({r})", NULL },
    { MB_RECV_CHAR, "is_ascii_alphanumeric", MB_CORE_SELF_REF, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_is_ascii_alphanumeric",
      "mb_char_is_ascii_alphanumeric({r})", NULL },
    { MB_RECV_CHAR, "is_alphabetic", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_is_alphabetic",
      "mb_char_is_alphabetic({r})", NULL },
    { MB_RECV_CHAR, "is_cased", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_is_cased",
      "mb_char_is_cased({r})", NULL },
    { MB_RECV_CHAR, "is_case_ignorable", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_is_case_ignorable",
      "mb_char_is_case_ignorable({r})", NULL },
    { MB_RECV_CHAR, "is_alphanumeric", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_is_alphanumeric",
      "mb_char_is_alphanumeric({r})", NULL },
    { MB_RECV_CHAR, "is_ascii_whitespace", MB_CORE_SELF_REF, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_is_ascii_whitespace",
      "mb_char_is_ascii_whitespace({r})", NULL },
    { MB_RECV_CHAR, "is_ascii_graphic", MB_CORE_SELF_REF, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_is_ascii_graphic",
      "mb_char_is_ascii_graphic({r})", NULL },
    { MB_RECV_CHAR, "is_ascii_control", MB_CORE_SELF_REF, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_is_ascii_control",
      "mb_char_is_ascii_control({r})", NULL },
    { MB_RECV_CHAR, "is_ascii_punctuation", MB_CORE_SELF_REF, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_is_ascii_punctuation",
      "mb_char_is_ascii_punctuation({r})", NULL },
    { MB_RECV_CHAR, "is_ascii_lowercase", MB_CORE_SELF_REF, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_is_ascii_lowercase",
      "mb_char_is_ascii_lowercase({r})", NULL },
    { MB_RECV_CHAR, "is_ascii_uppercase", MB_CORE_SELF_REF, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_is_ascii_uppercase",
      "mb_char_is_ascii_uppercase({r})", NULL },
    { MB_RECV_CHAR, "to_ascii_lowercase", MB_CORE_SELF_REF, 0u, 0u, false, true, "char",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_to_ascii_lowercase",
      "mb_char_to_ascii_lowercase({r})", NULL },
    { MB_RECV_CHAR, "to_ascii_uppercase", MB_CORE_SELF_REF, 0u, 0u, false, true, "char",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_to_ascii_uppercase",
      "mb_char_to_ascii_uppercase({r})", NULL },
    { MB_RECV_CHAR, "len_utf8", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "usize",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_len_utf8",
      "mb_char_len_utf8({r})", NULL },
    { MB_RECV_CHAR, "encode_utf8", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "&mut str",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_encode_utf8",
      "mb_char_encode_utf8(({r}), ({0}))", NULL },
    { MB_RECV_CHAR, "from_u32", MB_CORE_SELF_ASSOC, 1u, 1u, false, true, "Option<char>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, "mb_char_is_valid", NULL, NULL },
    { MB_RECV_CHAR, "from_u32_unchecked", MB_CORE_SELF_ASSOC, 1u, 1u, true, true, "char",
      MB_LOWER_CAST, MB_HDR_NONE, NULL, "((uint32_t)({0}))", NULL },
    { MB_RECV_CHAR, "to_digit", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Option<u32>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, NULL, NULL, NULL },
    { MB_RECV_CHAR, "is_digit", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "bool",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_char_to_digit",
      "mb_char_to_digit(({r}), ({0}), NULL)", NULL },
    { MB_RECV_CHAR, "cmp", MB_CORE_SELF_REF, 1u, 1u, false, false, "Ordering",
      MB_LOWER_BINARY_EXPR, MB_HDR_NONE, NULL,
      "(({r}) < ({0}) ? MB_ORD_LESS : (({r}) > ({0}) ? MB_ORD_GREATER : MB_ORD_EQUAL))", NULL },
    { MB_RECV_CHAR, "clamp", MB_CORE_SELF_VALUE, 2u, 2u, false, false, "char",
      MB_LOWER_BINARY_EXPR, MB_HDR_NONE, NULL,
      "(({r}) < ({0}) ? ({0}) : (({r}) > ({1}) ? ({1}) : ({r})))", NULL },

    /* =========================== Ptr (*const T / *mut T) =========================== */
    { MB_RECV_PTR, "is_null", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "bool",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "(({r}) == NULL)", NULL },
    { MB_RECV_PTR, "addr", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "usize",
      MB_LOWER_CAST, MB_HDR_NONE, NULL, "((size_t)(uintptr_t)({r}))", NULL },
    { MB_RECV_PTR, "with_addr", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "Self",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_PTR, "is_aligned", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "bool",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_PTR, "add", MB_CORE_SELF_VALUE, 1u, 1u, true, true, "Self",
      MB_LOWER_BINARY_EXPR, MB_HDR_NONE, NULL, "(({r}) + (size_t)({0}))", NULL },
    { MB_RECV_PTR, "sub", MB_CORE_SELF_VALUE, 1u, 1u, true, true, "Self",
      MB_LOWER_BINARY_EXPR, MB_HDR_NONE, NULL, "(({r}) - (size_t)({0}))", NULL },
    { MB_RECV_PTR, "offset", MB_CORE_SELF_VALUE, 1u, 1u, true, true, "Self",
      MB_LOWER_BINARY_EXPR, MB_HDR_NONE, NULL, "(({r}) + (ptrdiff_t)({0}))", NULL },
    { MB_RECV_PTR, "byte_add", MB_CORE_SELF_VALUE, 1u, 1u, true, true, "Self",
      MB_LOWER_BINARY_EXPR, MB_HDR_NONE, NULL,
      "((void *)((uint8_t *)({r}) + (size_t)({0})))", NULL },
    { MB_RECV_PTR, "byte_sub", MB_CORE_SELF_VALUE, 1u, 1u, true, true, "Self",
      MB_LOWER_BINARY_EXPR, MB_HDR_NONE, NULL,
      "((void *)((uint8_t *)({r}) - (size_t)({0})))", NULL },
    { MB_RECV_PTR, "wrapping_add", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_BINARY_EXPR, MB_HDR_NONE, NULL,
      "(({cty} *)((uintptr_t)({r}) + (uintptr_t)({0}) * sizeof(*({r}))))", NULL },
    { MB_RECV_PTR, "wrapping_sub", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_BINARY_EXPR, MB_HDR_NONE, NULL,
      "(({cty} *)((uintptr_t)({r}) - (uintptr_t)({0}) * sizeof(*({r}))))", NULL },
    { MB_RECV_PTR, "cast", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "*const U",
      MB_LOWER_CAST, MB_HDR_NONE, NULL, "(({cty} *)({r}))", NULL },
    { MB_RECV_PTR, "cast_const", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "*const T",
      MB_LOWER_CAST, MB_HDR_NONE, NULL, "((const {cty} *)({r}))", NULL },
    { MB_RECV_PTR, "cast_mut", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "*mut T",
      MB_LOWER_CAST, MB_HDR_NONE, NULL, "(({cty} *)({r}))", NULL },
    { MB_RECV_PTR, "read", MB_CORE_SELF_VALUE, 0u, 0u, true, true, "T",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "(*({r}))", NULL },
    { MB_RECV_PTR, "write", MB_CORE_SELF_VALUE, 1u, 1u, true, false, "()",
      MB_LOWER_BINARY_EXPR, MB_HDR_NONE, NULL, "(*({r}) = ({0}))", NULL },
    { MB_RECV_PTR, "read_unaligned", MB_CORE_SELF_VALUE, 0u, 0u, true, true, "T",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_read_unaligned_{ty}",
      "mb_read_unaligned_{ty}({r})", "u64" },
    { MB_RECV_PTR, "write_unaligned", MB_CORE_SELF_VALUE, 1u, 1u, true, false, "()",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_write_unaligned_{ty}",
      "mb_write_unaligned_{ty}(({r}), ({0}))", "u64" },
    { MB_RECV_PTR, "copy_to", MB_CORE_SELF_VALUE, 2u, 2u, true, false, "()",
      MB_LOWER_CALL_DIRECT, MB_HDR_INTRINSICS, "mb_memmove",
      "mb_memmove(({0}), ({r}), (size_t)({1}) * sizeof(*({r})))", NULL },
    { MB_RECV_PTR, "copy_to_nonoverlapping", MB_CORE_SELF_VALUE, 2u, 2u, true, false, "()",
      MB_LOWER_CALL_DIRECT, MB_HDR_INTRINSICS, "mb_memcpy_nonoverlapping",
      "mb_memcpy_nonoverlapping(({0}), ({r}), (size_t)({1}) * sizeof(*({r})))", NULL },
    { MB_RECV_PTR, "copy_from", MB_CORE_SELF_VALUE, 2u, 2u, true, false, "()",
      MB_LOWER_CALL_DIRECT, MB_HDR_INTRINSICS, "mb_memmove",
      "mb_memmove(({r}), ({0}), (size_t)({1}) * sizeof(*({r})))", NULL },
    { MB_RECV_PTR, "copy_from_nonoverlapping", MB_CORE_SELF_VALUE, 2u, 2u, true, false, "()",
      MB_LOWER_CALL_DIRECT, MB_HDR_INTRINSICS, "mb_memcpy_nonoverlapping",
      "mb_memcpy_nonoverlapping(({r}), ({0}), (size_t)({1}) * sizeof(*({r})))", NULL },
    { MB_RECV_PTR, "write_bytes", MB_CORE_SELF_VALUE, 2u, 2u, true, false, "()",
      MB_LOWER_CALL_DIRECT, MB_HDR_INTRINSICS, "mb_memset",
      "mb_memset(({r}), ({0}), (size_t)({1}) * sizeof(*({r})))", NULL },
    { MB_RECV_PTR, "align_offset", MB_CORE_SELF_VALUE, 1u, 1u, false, false, "usize",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_align_offset",
      "mb_align_offset(({r}), ({0}))", NULL },
    { MB_RECV_PTR, "read_volatile", MB_CORE_SELF_VALUE, 0u, 0u, true, false, "T",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_volatile_read_{ty}",
      "mb_volatile_read_{ty}({r})", "u64" },
    { MB_RECV_PTR, "write_volatile", MB_CORE_SELF_VALUE, 1u, 1u, true, false, "()",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_volatile_write_{ty}",
      "mb_volatile_write_{ty}(({r}), ({0}))", "u64" },
    { MB_RECV_PTR, "without_provenance", MB_CORE_SELF_ASSOC, 1u, 1u, false, true, "*const T",
      MB_LOWER_CAST, MB_HDR_NONE, NULL, "((const {cty} *)(uintptr_t)({0}))", NULL },
    { MB_RECV_PTR, "without_provenance_mut", MB_CORE_SELF_ASSOC, 1u, 1u, false, true, "*mut T",
      MB_LOWER_CAST, MB_HDR_NONE, NULL, "(({cty} *)(uintptr_t)({0}))", NULL },

    /* =========================== NonNull<T> =========================== */
    { MB_RECV_NON_NULL, "dangling", MB_CORE_SELF_ASSOC, 0u, 0u, false, true, "NonNull<T>",
      MB_LOWER_CAST, MB_HDR_NONE, NULL, "(({cty} *)(uintptr_t)sizeof({cty}))", NULL },
    { MB_RECV_NON_NULL, "new", MB_CORE_SELF_ASSOC, 1u, 1u, false, true, "Option<NonNull<T>>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_NON_NULL, "new_unchecked", MB_CORE_SELF_ASSOC, 1u, 1u, true, true, "NonNull<T>",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "({0})", NULL },
    { MB_RECV_NON_NULL, "as_ptr", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "*mut T",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "({r})", NULL },
    { MB_RECV_NON_NULL, "as_ref", MB_CORE_SELF_VALUE, 0u, 0u, true, true, "&T",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "({r})", NULL },
    { MB_RECV_NON_NULL, "as_mut", MB_CORE_SELF_MUT_REF, 0u, 0u, true, true, "&mut T",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "({r})", NULL },
    { MB_RECV_NON_NULL, "cast", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "NonNull<U>",
      MB_LOWER_CAST, MB_HDR_NONE, NULL, "(({cty} *)({r}))", NULL },
    { MB_RECV_NON_NULL, "add", MB_CORE_SELF_VALUE, 1u, 1u, true, true, "NonNull<T>",
      MB_LOWER_BINARY_EXPR, MB_HDR_NONE, NULL, "(({r}) + (size_t)({0}))", NULL },
    { MB_RECV_NON_NULL, "sub", MB_CORE_SELF_VALUE, 1u, 1u, true, true, "NonNull<T>",
      MB_LOWER_BINARY_EXPR, MB_HDR_NONE, NULL, "(({r}) - (size_t)({0}))", NULL },
    { MB_RECV_NON_NULL, "offset", MB_CORE_SELF_VALUE, 1u, 1u, true, true, "NonNull<T>",
      MB_LOWER_BINARY_EXPR, MB_HDR_NONE, NULL, "(({r}) + (ptrdiff_t)({0}))", NULL },
    { MB_RECV_NON_NULL, "byte_add", MB_CORE_SELF_VALUE, 1u, 1u, true, true, "NonNull<T>",
      MB_LOWER_BINARY_EXPR, MB_HDR_NONE, NULL,
      "((void *)((uint8_t *)({r}) + (size_t)({0})))", NULL },
    { MB_RECV_NON_NULL, "byte_sub", MB_CORE_SELF_VALUE, 1u, 1u, true, true, "NonNull<T>",
      MB_LOWER_BINARY_EXPR, MB_HDR_NONE, NULL,
      "((void *)((uint8_t *)({r}) - (size_t)({0})))", NULL },
    { MB_RECV_NON_NULL, "read", MB_CORE_SELF_VALUE, 0u, 0u, true, true, "T",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "(*({r}))", NULL },
    { MB_RECV_NON_NULL, "write", MB_CORE_SELF_VALUE, 1u, 1u, true, false, "()",
      MB_LOWER_BINARY_EXPR, MB_HDR_NONE, NULL, "(*({r}) = ({0}))", NULL },
    { MB_RECV_NON_NULL, "read_unaligned", MB_CORE_SELF_VALUE, 0u, 0u, true, true, "T",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_read_unaligned_{ty}",
      "mb_read_unaligned_{ty}({r})", "u64" },
    { MB_RECV_NON_NULL, "write_unaligned", MB_CORE_SELF_VALUE, 1u, 1u, true, false, "()",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_write_unaligned_{ty}",
      "mb_write_unaligned_{ty}(({r}), ({0}))", "u64" },
    { MB_RECV_NON_NULL, "copy_to", MB_CORE_SELF_VALUE, 2u, 2u, true, false, "()",
      MB_LOWER_CALL_DIRECT, MB_HDR_INTRINSICS, "mb_memmove",
      "mb_memmove(({0}), ({r}), (size_t)({1}) * sizeof(*({r})))", NULL },
    { MB_RECV_NON_NULL, "copy_to_nonoverlapping", MB_CORE_SELF_VALUE, 2u, 2u, true, false, "()",
      MB_LOWER_CALL_DIRECT, MB_HDR_INTRINSICS, "mb_memcpy_nonoverlapping",
      "mb_memcpy_nonoverlapping(({0}), ({r}), (size_t)({1}) * sizeof(*({r})))", NULL },
    { MB_RECV_NON_NULL, "slice_from_raw_parts", MB_CORE_SELF_ASSOC, 2u, 2u, false, true, "NonNull<[T]>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_NON_NULL, "without_provenance", MB_CORE_SELF_ASSOC, 1u, 1u, false, true, "NonNull<T>",
      MB_LOWER_CAST, MB_HDR_NONE, NULL, "(({cty} *)(uintptr_t)({0}))", NULL },

    /* =========================== NonZero* =========================== */
    { MB_RECV_NON_ZERO, "new", MB_CORE_SELF_ASSOC, 1u, 1u, false, true, "Option<Self>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_NON_ZERO, "new_unchecked", MB_CORE_SELF_ASSOC, 1u, 1u, true, true, "Self",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "({0})", NULL },
    { MB_RECV_NON_ZERO, "get", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "T",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "({r})", NULL },
    { MB_RECV_NON_ZERO, "leading_zeros", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "u32",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_leading_zeros_{ty}",
      "mb_leading_zeros_{ty}({r})", "u64" },
    { MB_RECV_NON_ZERO, "trailing_zeros", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "u32",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_trailing_zeros_{ty}",
      "mb_trailing_zeros_{ty}({r})", "u64" },
    { MB_RECV_NON_ZERO, "count_ones", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "u32",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_count_ones_{ty}",
      "mb_count_ones_{ty}({r})", "u64" },
    { MB_RECV_NON_ZERO, "is_power_of_two", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "bool",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_is_power_of_two_{ty}",
      "mb_is_power_of_two_{ty}({r})", "u64" },
    { MB_RECV_NON_ZERO, "checked_add", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Option<Self>",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_checked_add_{ty}",
      "mb_checked_add_{ty}(({r}), ({0}))", "u64" },
    { MB_RECV_NON_ZERO, "saturating_add", MB_CORE_SELF_VALUE, 1u, 1u, false, true, "Self",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_INTRINSICS, "mb_saturating_add_{ty}",
      "mb_saturating_add_{ty}(({r}), ({0}))", "u64" },

    /* =========================== Atomic* =========================== */
    { MB_RECV_ATOMIC, "new", MB_CORE_SELF_ASSOC, 1u, 1u, false, true, "Self",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_ATOMICS, "mb_atomic_{ty}_new",
      "mb_atomic_{ty}_new({0})", "u32" },
    { MB_RECV_ATOMIC, "into_inner", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "T",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_ATOMICS, "mb_atomic_{ty}_into_inner",
      "mb_atomic_{ty}_into_inner({r})", "u32" },
    { MB_RECV_ATOMIC, "get_mut", MB_CORE_SELF_MUT_REF, 0u, 0u, false, false, "&mut T",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_ATOMICS, "mb_atomic_{ty}_get_mut",
      "mb_atomic_{ty}_get_mut(&({r}))", "u32" },
    { MB_RECV_ATOMIC, "load", MB_CORE_SELF_REF, 1u, 1u, false, false, "T",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_ATOMICS, "mb_atomic_{ty}_load",
      "mb_atomic_{ty}_load(&({r}), ({0}))", "u32" },
    { MB_RECV_ATOMIC, "store", MB_CORE_SELF_REF, 2u, 2u, false, false, "()",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_ATOMICS, "mb_atomic_{ty}_store",
      "mb_atomic_{ty}_store(&({r}), ({0}), ({1}))", "u32" },
    { MB_RECV_ATOMIC, "swap", MB_CORE_SELF_REF, 2u, 2u, false, false, "T",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_ATOMICS, "mb_atomic_{ty}_swap",
      "mb_atomic_{ty}_swap(&({r}), ({0}), ({1}))", "u32" },
    { MB_RECV_ATOMIC, "compare_exchange", MB_CORE_SELF_REF, 4u, 4u, false, false, "Result<T, T>",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_ATOMICS, "mb_atomic_{ty}_compare_exchange",
      "mb_atomic_{ty}_compare_exchange(&({r}), ({0}), ({1}), ({2}), ({3}))", "u32" },
    { MB_RECV_ATOMIC, "compare_exchange_weak", MB_CORE_SELF_REF, 4u, 4u, false, false, "Result<T, T>",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_ATOMICS, "mb_atomic_{ty}_compare_exchange_weak",
      "mb_atomic_{ty}_compare_exchange_weak(&({r}), ({0}), ({1}), ({2}), ({3}))", "u32" },
    { MB_RECV_ATOMIC, "fetch_add", MB_CORE_SELF_REF, 2u, 2u, false, false, "T",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_ATOMICS, "mb_atomic_{ty}_fetch_add",
      "mb_atomic_{ty}_fetch_add(&({r}), ({0}), ({1}))", "u32" },
    { MB_RECV_ATOMIC, "fetch_sub", MB_CORE_SELF_REF, 2u, 2u, false, false, "T",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_ATOMICS, "mb_atomic_{ty}_fetch_sub",
      "mb_atomic_{ty}_fetch_sub(&({r}), ({0}), ({1}))", "u32" },
    { MB_RECV_ATOMIC, "fetch_and", MB_CORE_SELF_REF, 2u, 2u, false, false, "T",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_ATOMICS, "mb_atomic_{ty}_fetch_and",
      "mb_atomic_{ty}_fetch_and(&({r}), ({0}), ({1}))", "u32" },
    { MB_RECV_ATOMIC, "fetch_or", MB_CORE_SELF_REF, 2u, 2u, false, false, "T",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_ATOMICS, "mb_atomic_{ty}_fetch_or",
      "mb_atomic_{ty}_fetch_or(&({r}), ({0}), ({1}))", "u32" },
    { MB_RECV_ATOMIC, "fetch_xor", MB_CORE_SELF_REF, 2u, 2u, false, false, "T",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_ATOMICS, "mb_atomic_{ty}_fetch_xor",
      "mb_atomic_{ty}_fetch_xor(&({r}), ({0}), ({1}))", "u32" },
    { MB_RECV_ATOMIC, "fetch_max", MB_CORE_SELF_REF, 2u, 2u, false, false, "T",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_ATOMICS, "mb_atomic_{ty}_fetch_max",
      "mb_atomic_{ty}_fetch_max(&({r}), ({0}), ({1}))", "u32" },
    { MB_RECV_ATOMIC, "fetch_min", MB_CORE_SELF_REF, 2u, 2u, false, false, "T",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_ATOMICS, "mb_atomic_{ty}_fetch_min",
      "mb_atomic_{ty}_fetch_min(&({r}), ({0}), ({1}))", "u32" },
    { MB_RECV_ATOMIC, "fetch_nand", MB_CORE_SELF_REF, 2u, 2u, false, false, "T",
      MB_LOWER_CALL_TYPED_PFX, MB_HDR_ATOMICS, "mb_atomic_{ty}_fetch_nand",
      "mb_atomic_{ty}_fetch_nand(&({r}), ({0}), ({1}))", "u32" },
    { MB_RECV_ATOMIC, "fetch_update", MB_CORE_SELF_REF, 3u, 3u, false, false, "Result<T, T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_ATOMICS, NULL, NULL, "u32" },
    { MB_RECV_ATOMIC, "try_update", MB_CORE_SELF_REF, 3u, 3u, false, false, "Result<T, T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_ATOMICS, NULL, NULL, "u32" },

    /* =========================== Cell / UnsafeCell / RefCell =========================== */
    { MB_RECV_CELL, "new", MB_CORE_SELF_ASSOC, 1u, 1u, false, true, "Self",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "({0})", NULL },
    { MB_RECV_CELL, "get", MB_CORE_SELF_REF, 0u, 0u, false, false, "T",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "({r})", NULL },
    { MB_RECV_CELL, "set", MB_CORE_SELF_REF, 1u, 1u, false, false, "()",
      MB_LOWER_BINARY_EXPR, MB_HDR_NONE, NULL, "(({r}) = ({0}))", NULL },
    { MB_RECV_CELL, "replace", MB_CORE_SELF_REF, 1u, 1u, false, false, "T",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_CELL, "swap", MB_CORE_SELF_REF, 1u, 1u, false, false, "()",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "mb_mem_swap",
      "mb_mem_swap(&({r}), &({0}), sizeof({r}))", NULL },
    { MB_RECV_CELL, "take", MB_CORE_SELF_REF, 0u, 0u, false, false, "T",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_CELL, "into_inner", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "T",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "({r})", NULL },
    { MB_RECV_CELL, "as_ptr", MB_CORE_SELF_REF, 0u, 0u, false, true, "*mut T",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "(&({r}))", NULL },
    { MB_RECV_CELL, "get_mut", MB_CORE_SELF_MUT_REF, 0u, 0u, false, true, "&mut T",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "(&({r}))", NULL },
    { MB_RECV_CELL, "borrow", MB_CORE_SELF_REF, 0u, 0u, false, false, "Ref<T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_CELL, "borrow_mut", MB_CORE_SELF_REF, 0u, 0u, false, false, "RefMut<T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_CELL, "try_borrow", MB_CORE_SELF_REF, 0u, 0u, false, false, "Result<Ref<T>, BorrowError>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_CELL, "try_borrow_mut", MB_CORE_SELF_REF, 0u, 0u, false, false, "Result<RefMut<T>, BorrowMutError>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },

    /* =========================== ManuallyDrop<T> =========================== */
    { MB_RECV_MANUALLY_DROP, "new", MB_CORE_SELF_ASSOC, 1u, 1u, false, true, "ManuallyDrop<T>",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "({0})", NULL },
    { MB_RECV_MANUALLY_DROP, "into_inner", MB_CORE_SELF_ASSOC, 1u, 1u, false, true, "T",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "({0})", NULL },
    { MB_RECV_MANUALLY_DROP, "drop", MB_CORE_SELF_ASSOC, 1u, 1u, true, false, "()",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "((void)({0}))", NULL },
    { MB_RECV_MANUALLY_DROP, "take", MB_CORE_SELF_ASSOC, 1u, 1u, true, false, "T",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },

    /* =========================== MaybeUninit<T> =========================== */
    { MB_RECV_MAYBE_UNINIT, "new", MB_CORE_SELF_ASSOC, 1u, 1u, false, true, "MaybeUninit<T>",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "({0})", NULL },
    { MB_RECV_MAYBE_UNINIT, "uninit", MB_CORE_SELF_ASSOC, 0u, 0u, false, true, "MaybeUninit<T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_MAYBE_UNINIT, "zeroed", MB_CORE_SELF_ASSOC, 0u, 0u, false, true, "MaybeUninit<T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_MAYBE_UNINIT, "write", MB_CORE_SELF_MUT_REF, 1u, 1u, false, true, "&mut T",
      MB_LOWER_BINARY_EXPR, MB_HDR_NONE, NULL, "((*(&({r})) = ({0})), &({r}))", NULL },
    { MB_RECV_MAYBE_UNINIT, "assume_init", MB_CORE_SELF_VALUE, 0u, 0u, true, true, "T",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "({r})", NULL },
    { MB_RECV_MAYBE_UNINIT, "assume_init_read", MB_CORE_SELF_REF, 0u, 0u, true, true, "T",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "({r})", NULL },
    { MB_RECV_MAYBE_UNINIT, "assume_init_drop", MB_CORE_SELF_MUT_REF, 0u, 0u, true, true, "()",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_MAYBE_UNINIT, "assume_init_ref", MB_CORE_SELF_REF, 0u, 0u, true, true, "&T",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "(&({r}))", NULL },
    { MB_RECV_MAYBE_UNINIT, "assume_init_mut", MB_CORE_SELF_MUT_REF, 0u, 0u, true, true, "&mut T",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "(&({r}))", NULL },
    { MB_RECV_MAYBE_UNINIT, "as_ptr", MB_CORE_SELF_REF, 0u, 0u, false, true, "*const T",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "(&({r}))", NULL },
    { MB_RECV_MAYBE_UNINIT, "as_mut_ptr", MB_CORE_SELF_MUT_REF, 0u, 0u, false, true, "*mut T",
      MB_LOWER_UNARY_EXPR, MB_HDR_NONE, NULL, "(&({r}))", NULL },

    /* =========================== Layout =========================== */
    { MB_RECV_LAYOUT, "from_size_align", MB_CORE_SELF_ASSOC, 2u, 2u, false, true, "Result<Layout, LayoutError>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, "MbLayout__from_size_align", NULL, NULL },
    { MB_RECV_LAYOUT, "from_size_align_unchecked", MB_CORE_SELF_ASSOC, 2u, 2u, true, true, "Layout",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "MbLayout__from_size_align_unchecked",
      "MbLayout__from_size_align_unchecked(({0}), ({1}))", NULL },
    { MB_RECV_LAYOUT, "array", MB_CORE_SELF_ASSOC, 1u, 1u, false, true, "Result<Layout, LayoutError>",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "MbLayout__from_size_align_unchecked",
      "MbLayout__from_size_align_unchecked((size_t)({0}) * sizeof({cty}), sizeof({cty}))", NULL },
    { MB_RECV_LAYOUT, "new", MB_CORE_SELF_ASSOC, 0u, 0u, false, true, "Layout",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "MbLayout__from_size_align_unchecked",
      "MbLayout__from_size_align_unchecked(sizeof({cty}), sizeof({cty}))", NULL },
    { MB_RECV_LAYOUT, "for_value", MB_CORE_SELF_ASSOC, 1u, 1u, false, true, "Layout",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "MbLayout__from_size_align_unchecked",
      "MbLayout__from_size_align_unchecked(sizeof({0}), sizeof({0}))", NULL },
    { MB_RECV_LAYOUT, "size", MB_CORE_SELF_REF, 0u, 0u, false, true, "usize",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "MbLayout__size", "MbLayout__size({r})", NULL },
    { MB_RECV_LAYOUT, "align", MB_CORE_SELF_REF, 0u, 0u, false, true, "usize",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "MbLayout__align", "MbLayout__align({r})", NULL },
    { MB_RECV_LAYOUT, "pad_to_align", MB_CORE_SELF_REF, 0u, 0u, false, true, "Layout",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "MbLayout__pad_to_align",
      "MbLayout__pad_to_align({r})", NULL },
    { MB_RECV_LAYOUT, "align_to", MB_CORE_SELF_REF, 1u, 1u, false, true, "Result<Layout, LayoutError>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, "MbLayout__align_to", NULL, NULL },
    { MB_RECV_LAYOUT, "extend", MB_CORE_SELF_REF, 1u, 1u, false, true, "Result<(Layout, usize), LayoutError>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, NULL, NULL, NULL },
    { MB_RECV_LAYOUT, "repeat", MB_CORE_SELF_REF, 1u, 1u, false, true, "Result<(Layout, usize), LayoutError>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, NULL, NULL, NULL },
    { MB_RECV_LAYOUT, "dangling", MB_CORE_SELF_REF, 0u, 0u, false, true, "NonNull<u8>",
      MB_LOWER_CAST, MB_HDR_CORE, "MbLayout__align",
      "((uint8_t *)(uintptr_t)MbLayout__align({r}))", NULL },

    /* =========================== String =========================== */
    { MB_RECV_STRING, "new", MB_CORE_SELF_ASSOC, 0u, 0u, false, true, "String",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, "mb_string_new", NULL, NULL },
    { MB_RECV_STRING, "with_capacity", MB_CORE_SELF_ASSOC, 1u, 1u, false, false, "String",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, "mb_string_with_capacity", NULL, NULL },
    { MB_RECV_STRING, "from", MB_CORE_SELF_ASSOC, 1u, 1u, false, false, "String",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, "mb_string_from_cstr", NULL, NULL },
    { MB_RECV_STRING, "from_str_in", MB_CORE_SELF_ASSOC, 2u, 2u, false, false, "String",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_STRING, "as_str", MB_CORE_SELF_REF, 0u, 0u, false, false, "&str",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, "mb_string_as_str", NULL, NULL },
    { MB_RECV_STRING, "push", MB_CORE_SELF_MUT_REF, 1u, 1u, false, false, "()",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, "mb_string_push_char", NULL, NULL },
    { MB_RECV_STRING, "push_str", MB_CORE_SELF_MUT_REF, 1u, 1u, false, false, "()",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, "mb_string_push_str", NULL, NULL },
    { MB_RECV_STRING, "clear", MB_CORE_SELF_MUT_REF, 0u, 0u, false, false, "()",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, "mb_string_clear", NULL, NULL },
    { MB_RECV_STRING, "truncate", MB_CORE_SELF_MUT_REF, 1u, 1u, false, false, "()",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, "mb_string_truncate", NULL, NULL },
    { MB_RECV_STRING, "reserve", MB_CORE_SELF_MUT_REF, 1u, 1u, false, false, "()",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, "mb_string_reserve", NULL, NULL },

    /* =========================== OnceCell<T> =========================== */
    { MB_RECV_ONCE_CELL, "new", MB_CORE_SELF_ASSOC, 0u, 0u, false, true, "OnceCell<T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ONCE_CELL, "get", MB_CORE_SELF_REF, 0u, 0u, false, false, "Option<&T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ONCE_CELL, "get_mut", MB_CORE_SELF_MUT_REF, 0u, 0u, false, false, "Option<&mut T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ONCE_CELL, "set", MB_CORE_SELF_REF, 1u, 1u, false, false, "Result<(), T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ONCE_CELL, "get_or_init", MB_CORE_SELF_REF, 1u, 1u, false, false, "&T",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ONCE_CELL, "get_or_try_init", MB_CORE_SELF_REF, 1u, 1u, false, false, "Result<&T, E>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ONCE_CELL, "take", MB_CORE_SELF_MUT_REF, 0u, 0u, false, false, "Option<T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_ONCE_CELL, "into_inner", MB_CORE_SELF_VALUE, 0u, 0u, false, false, "Option<T>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },

    /* =========================== LocalKey<T> =========================== */
    { MB_RECV_LOCAL_KEY, "with", MB_CORE_SELF_REF, 1u, 1u, false, false, "R",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_LOCAL_KEY, "try_with", MB_CORE_SELF_REF, 1u, 1u, false, false, "Result<R, AccessError>",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },

    /* =========================== Location =========================== */
    { MB_RECV_LOCATION, "caller", MB_CORE_SELF_ASSOC, 0u, 0u, false, true, "&Location",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_CORE, NULL, NULL, NULL },
    { MB_RECV_LOCATION, "file", MB_CORE_SELF_REF, 0u, 0u, false, true, "&str",
      MB_LOWER_FIELD, MB_HDR_CORE, NULL, "({r}).file", NULL },
    { MB_RECV_LOCATION, "line", MB_CORE_SELF_REF, 0u, 0u, false, true, "u32",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "MbLocation__line", "MbLocation__line(&({r}))", NULL },
    { MB_RECV_LOCATION, "column", MB_CORE_SELF_REF, 0u, 0u, false, true, "u32",
      MB_LOWER_CALL_DIRECT, MB_HDR_CORE, "MbLocation__column", "MbLocation__column(&({r}))", NULL },

    /* =========================== Ipv4Addr =========================== */
    { MB_RECV_IPV4_ADDR, "new", MB_CORE_SELF_ASSOC, 4u, 4u, false, true, "Ipv4Addr",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_IPV4_ADDR, "octets", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "[u8; 4]",
      MB_LOWER_FIELD, MB_HDR_NONE, NULL, "({r}).octets", NULL },
    { MB_RECV_IPV4_ADDR, "from_bits", MB_CORE_SELF_ASSOC, 1u, 1u, false, true, "Ipv4Addr",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL },
    { MB_RECV_IPV4_ADDR, "to_bits", MB_CORE_SELF_VALUE, 0u, 0u, false, true, "u32",
      MB_LOWER_COMPILER_BUILTIN, MB_HDR_NONE, NULL, NULL, NULL }
};

#define MB_CORE_METHOD_TABLE_LEN (sizeof(k_core_methods) / sizeof(k_core_methods[0]))

const MbCoreMethodInfo *mb_core_lookup_method_exact(MbCoreRecvKind recv,
                                                    const char *method_name) {
    size_t i;
    if (recv == MB_RECV_NONE || (unsigned int)recv >= (unsigned int)MB_RECV_COUNT ||
        method_name == NULL || method_name[0] == '\0') {
        return NULL;
    }
    for (i = 0u; i < MB_CORE_METHOD_TABLE_LEN; ++i) {
        if (k_core_methods[i].recv == recv &&
            strcmp(k_core_methods[i].name, method_name) == 0) {
            return &k_core_methods[i];
        }
    }
    return NULL;
}

const MbCoreMethodInfo *mb_core_lookup_method(MbCoreRecvKind recv,
                                              const char *method_name) {
    const MbCoreMethodInfo *found = mb_core_lookup_method_exact(recv, method_name);
    if (found != NULL) {
        return found;
    }
    /* Rust &mut [T] inherits all immutable &[T] slice methods */
    if (recv == MB_RECV_MUT_SLICE) {
        return mb_core_lookup_method_exact(MB_RECV_SLICE, method_name);
    }
    /* Rust String derefs to &str */
    if (recv == MB_RECV_STRING) {
        return mb_core_lookup_method_exact(MB_RECV_STR, method_name);
    }
    return NULL;
}

size_t mb_core_method_count(void) {
    return MB_CORE_METHOD_TABLE_LEN;
}

const MbCoreMethodInfo *mb_core_method_at(size_t index) {
    if (index >= MB_CORE_METHOD_TABLE_LEN) {
        return NULL;
    }
    return &k_core_methods[index];
}

size_t mb_core_method_count_for_recv(MbCoreRecvKind recv) {
    size_t i;
    size_t count = 0u;
    if (recv == MB_RECV_NONE || (unsigned int)recv >= (unsigned int)MB_RECV_COUNT) {
        return 0u;
    }
    for (i = 0u; i < MB_CORE_METHOD_TABLE_LEN; ++i) {
        if (k_core_methods[i].recv == recv) {
            ++count;
        }
    }
    return count;
}

/* -------------------------------------------------------------------------
 * C99 Method Call Emitter (template expansion with strict bounds checking)
 * ------------------------------------------------------------------------- */

static bool mb_emit_append_bytes(char *out_buf,
                                 size_t out_cap,
                                 size_t *pos,
                                 const char *src,
                                 size_t src_len) {
    if (*pos >= out_cap || src_len >= out_cap - *pos) {
        return false;
    }
    if (src_len > 0u) {
        memcpy(out_buf + *pos, src, src_len);
        *pos += src_len;
    }
    out_buf[*pos] = '\0';
    return true;
}

static bool mb_emit_append_cstr(char *out_buf,
                                size_t out_cap,
                                size_t *pos,
                                const char *s) {
    if (s == NULL) {
        return false;
    }
    return mb_emit_append_bytes(out_buf, out_cap, pos, s, strlen(s));
}

size_t mb_core_emit_method_call(const MbCoreMethodInfo *method,
                                const MbCoreEmitCtx *ctx,
                                char *out_buf,
                                size_t out_cap) {
    size_t pos = 0u;
    size_t i;
    const char *tpl;
    const char *p;

    if (out_buf == NULL || out_cap == 0u) {
        return 0u;
    }
    out_buf[0] = '\0';

    if (method == NULL || ctx == NULL || method->c99_template == NULL) {
        return 0u;
    }

    if (method->self_mode != MB_CORE_SELF_ASSOC) {
        if (ctx->recv_expr == NULL || ctx->recv_expr[0] == '\0') {
            return 0u;
        }
    }

    if (ctx->arg_count < (size_t)method->min_args ||
        ctx->arg_count > (size_t)method->max_args) {
        return 0u;
    }

    if (ctx->arg_count > 0u) {
        if (ctx->args == NULL) {
            return 0u;
        }
        for (i = 0u; i < ctx->arg_count; ++i) {
            if (ctx->args[i] == NULL || ctx->args[i][0] == '\0') {
                return 0u;
            }
        }
    }

    tpl = method->c99_template;
    if (method->recv == MB_RECV_INT && method->name != NULL && ctx->type_suffix != NULL) {
        bool signed_wide = strcmp(ctx->type_suffix, "i128") == 0;
        if (strcmp(method->name, "is_multiple_of") == 0 && ctx->type_suffix[0] == 'i') {
            return 0u;
        }
        /* Wide helpers in mblaze_core.h put the type before the operation. */
        if (signed_wide || strcmp(ctx->type_suffix, "u128") == 0) {
            if (signed_wide && strcmp(method->name, "abs") == 0) {
                tpl = "mb_i128_abs(({r}))";
            } else if (strcmp(method->name, "div_ceil") == 0) {
                tpl = "mb_{ty}_div_ceil(({r}), ({0}))";
            } else if (strcmp(method->name, "next_multiple_of") == 0) {
                tpl = "mb_{ty}_next_multiple_of(({r}), ({0}))";
            } else if (strcmp(method->name, "is_multiple_of") == 0) {
                tpl = "mb_u128_is_multiple_of(({r}), ({0}))";
            }
        }
    }
    p = tpl;
    while (*p != '\0') {
        if (*p == '{') {
            const char *close = strchr(p + 1, '}');
            size_t tok_len;
            const char *tok;
            if (close == NULL) {
                out_buf[0] = '\0';
                return 0u;
            }
            tok = p + 1;
            tok_len = (size_t)(close - tok);

            if (mb_slice_eq_cstr(tok, tok_len, "r")) {
                if (ctx->recv_expr == NULL ||
                    !mb_emit_append_cstr(out_buf, out_cap, &pos, ctx->recv_expr)) {
                    out_buf[0] = '\0';
                    return 0u;
                }
            } else if (mb_slice_eq_cstr(tok, tok_len, "ty") ||
                       mb_slice_eq_cstr(tok, tok_len, "width")) {
                const char *ty = (ctx->type_suffix != NULL && ctx->type_suffix[0] != '\0')
                                     ? ctx->type_suffix
                                     : (method->default_type_suffix != NULL
                                            ? method->default_type_suffix
                                            : "u64");
                /* The bit conversion for abs takes u8..u64 or usize. */
                if (mb_slice_eq_cstr(tok, tok_len, "width")) { ty += 1; }
                if (!mb_emit_append_cstr(out_buf, out_cap, &pos, ty)) {
                    out_buf[0] = '\0';
                    return 0u;
                }
            } else if (mb_slice_eq_cstr(tok, tok_len, "cty")) {
                const char *cty = (ctx->elem_c_type != NULL && ctx->elem_c_type[0] != '\0')
                                      ? ctx->elem_c_type
                                      : "uint8_t";
                if (!mb_emit_append_cstr(out_buf, out_cap, &pos, cty)) {
                    out_buf[0] = '\0';
                    return 0u;
                }
            } else if (tok_len == 1u && tok[0] >= '0' && tok[0] <= '9') {
                size_t arg_idx = (size_t)(tok[0] - '0');
                if (arg_idx >= ctx->arg_count ||
                    !mb_emit_append_cstr(out_buf, out_cap, &pos, ctx->args[arg_idx])) {
                    out_buf[0] = '\0';
                    return 0u;
                }
            } else if (mb_slice_eq_cstr(tok, tok_len, "args") ||
                       mb_slice_eq_cstr(tok, tok_len, ",args")) {
                bool leading_comma = (tok[0] == ',');
                for (i = 0u; i < ctx->arg_count; ++i) {
                    if (i > 0u || leading_comma) {
                        if (!mb_emit_append_cstr(out_buf, out_cap, &pos, ", ")) {
                            out_buf[0] = '\0';
                            return 0u;
                        }
                    }
                    if (!mb_emit_append_cstr(out_buf, out_cap, &pos, ctx->args[i])) {
                        out_buf[0] = '\0';
                        return 0u;
                    }
                }
            } else {
                out_buf[0] = '\0';
                return 0u;
            }

            p = close + 1;
        } else {
            if (!mb_emit_append_bytes(out_buf, out_cap, &pos, p, 1u)) {
                out_buf[0] = '\0';
                return 0u;
            }
            ++p;
        }
    }

    return pos;
}

/* Host APIs are compiled with the program. Only the OS boundary is foreign.
 * One source fragment per module keeps C99 string literals below 4095 bytes. */
const char *const mb_std_host_source[] = {
    "mod __mb_host {\n"
    "pub mod collections {\n"
    "    pub struct BTreeMap<K,V> { entries: Vec<(K,V)> }\n"
    "    impl<K: Ord,V> BTreeMap<K,V> {\n"
    "        pub fn new() -> Self { Self { entries: Vec::new() } }\n"
    "        pub fn contains_key(&self, key: &K) -> bool { self.get(key).is_some() }\n"
    "        pub fn get(&self, key: &K) -> Option<&V> {\n"
    "            for entry in self.entries.iter() {\n"
    "                if entry.0 == *key { return Some(&entry.1); }\n"
    "            }\n"
    "            None\n"
    "        }\n"
    "        pub fn insert(&mut self, key: K, value: V) -> Option<V> {\n"
    "            for entry in self.entries.iter_mut() {\n"
    "                if entry.0 == key { return Some(core::mem::replace(&mut entry.1, value)); }\n"
    "            }\n"
    "            self.entries.push((key, value));\n"
    "            None\n"
    "        }\n"
    "    }\n"
    "}\n",
    "pub mod io {\n"
    "    pub struct Error { pub code: u32 }\n"
    "    pub enum ErrorKind { NotFound, Other }\n"
    "    extern \"C\" {\n"
    "        fn mb_host_error(code: u32) -> &str;\n"
    "        fn mb_host_write_stream(err: bool, bytes: &[u8]) -> u32;\n"
    "    }\n"
    "    impl Error {\n"
    "        pub fn kind(&self) -> ErrorKind {\n"
    "            if self.code == 2 { ErrorKind::NotFound } else { ErrorKind::Other }\n"
    "        }\n"
    "    }\n"
    "    impl Display for Error {\n"
    "        fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {\n"
    "            f.write_str(mb_host_error(self.code))\n"
    "        }\n"
    "    }\n"
    "    pub type Result<T> = core::result::Result<T, Error>;\n"
    "    pub fn checked(code: u32) -> Result<()> {\n"
    "        if code == 0 { Ok(()) } else { Err(Error { code }) }\n"
    "    }\n"
    "    pub struct Stdout; pub struct Stderr; pub struct StdoutLock; pub struct StderrLock;\n"
    "    pub fn stdout() -> Stdout { Stdout }\n"
    "    pub fn stderr() -> Stderr { Stderr }\n"
    "    impl Stdout { pub fn lock(&self) -> StdoutLock { StdoutLock } }\n"
    "    impl Stderr { pub fn lock(&self) -> StderrLock { StderrLock } }\n"
    "    impl StdoutLock { pub fn write_all(&mut self, buf: &[u8]) -> Result<()> { checked(mb_host_write_stream(false, buf)) } }\n"
    "    impl StderrLock { pub fn write_all(&mut self, buf: &[u8]) -> Result<()> { checked(mb_host_write_stream(true, buf)) } }\n"
    "}\n",
    "pub mod path {\n"
    "    pub struct Path { pub text: &str }\n"
    "    pub struct PathBuf { pub path: Path }\n"
    "    impl Clone for PathBuf { fn clone(&self) -> Self { self.path.to_path_buf() } }\n"
    "    pub struct PathDisplay { text: &str }\n"
    "    extern \"C\" {\n"
    "        fn mb_host_path(text: &str) -> &Path;\n"
    "        fn mb_host_join(base: &str, part: &str) -> &str;\n"
    "        fn mb_host_parent(text: &str) -> Option<&Path>;\n"
    "        fn mb_host_absolute(text: &str) -> bool;\n"
    "    }\n"
    "    impl Display for PathDisplay {\n"
    "        fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result { f.write_str(self.text) }\n"
    "    }\n"
    "    pub trait PathArg { fn host_text(&self) -> &str; }\n"
    "    impl PathArg for str { fn host_text(&self) -> &str { self } }\n"
    "    impl PathArg for String { fn host_text(&self) -> &str { self.as_str() } }\n"
    "    impl PathArg for Path { fn host_text(&self) -> &str { self.text } }\n"
    "    impl PathArg for PathBuf { fn host_text(&self) -> &str { self.path.text } }\n"
    "    impl Path {\n"
    "        pub fn new<S: AsRef<str> + ?Sized>(s: &S) -> &Path { mb_host_path(s.host_text()) }\n"
    "        pub fn display(&self) -> PathDisplay { PathDisplay { text: self.text } }\n"
    "        pub fn join<P: AsRef<Path>>(&self, p: P) -> PathBuf {\n"
    "            PathBuf { path: Path { text: mb_host_join(self.text, p.host_text()) } }\n"
    "        }\n"
    "        pub fn to_path_buf(&self) -> PathBuf { PathBuf { path: Path { text: mb_host_join(\"\", self.text) } } }\n"
    "        pub fn as_os_str(&self) -> &str { self.text }\n"
    "    }\n"
    "    impl PathBuf {\n"
    "        pub fn from<S: AsRef<str>>(s: S) -> PathBuf { PathBuf { path: Path { text: mb_host_join(\"\", s.host_text()) } } }\n"
    "        pub fn join<P: AsRef<Path>>(&self, p: P) -> PathBuf { self.path.join(p) }\n"
    "        pub fn parent(&self) -> Option<&Path> { mb_host_parent(self.path.text) }\n"
    "        pub fn is_absolute(&self) -> bool { mb_host_absolute(self.path.text) }\n"
    "    }\n"
    "    impl Deref for PathBuf { type Target = Path; fn deref(&self) -> &Path { &self.path } }\n"
    "}\n",
    "pub mod fs {\n"
    "    use super::io::{Result, Error, checked};\n"
    "    use super::path::{Path, PathArg};\n"
    "    pub struct Metadata { pub size: u64, pub mode: u32 }\n"
    "    pub struct Permissions { mode: u32 }\n"
    "    pub struct DirEntry { pub name: &str, pub dir: bool }\n"
    "    pub struct FileType { dir: bool }\n"
    "    pub struct ReadDir { pub entries: CopiedIter<DirEntry> }\n"
    "    pub struct OsString { text: &str }\n"
    "    extern \"C\" {\n"
    "        fn mb_host_read(p: &str) -> Result<Vec<u8>>;\n"
    "        fn mb_host_read_text(p: &str) -> Result<String>;\n"
    "        fn mb_host_metadata(p: &str) -> Result<Metadata>;\n"
    "        fn mb_host_permissions(p: &str, mode: u32) -> u32;\n"
    "        fn mb_host_mkdir(p: &str) -> u32;\n"
    "        fn mb_host_remove_file(p: &str) -> u32;\n"
    "        fn mb_host_write(p: &str, bytes: &[u8]) -> u32;\n"
    "        fn mb_host_read_dir(p: &str) -> Result<ReadDir>;\n"
    "    }\n"
    "    pub fn read<P: AsRef<Path>>(p: P) -> Result<Vec<u8>> { mb_host_read(p.host_text()) }\n"
    "    pub fn read_to_string<P: AsRef<Path>>(p: P) -> Result<String> { mb_host_read_text(p.host_text()) }\n"
    "    pub fn metadata<P: AsRef<Path>>(p: P) -> Result<Metadata> { mb_host_metadata(p.host_text()) }\n"
    "    pub fn set_permissions<P: AsRef<Path>>(p: P, perms: Permissions) -> Result<()> { checked(mb_host_permissions(p.host_text(), perms.mode)) }\n"
    "    pub fn create_dir_all<P: AsRef<Path>>(p: P) -> Result<()> { checked(mb_host_mkdir(p.host_text())) }\n"
    "    pub fn remove_file<P: AsRef<Path>>(p: P) -> Result<()> { checked(mb_host_remove_file(p.host_text())) }\n"
    "    pub fn write<P: AsRef<Path>>(p: P, bytes: &[u8]) -> Result<()> { checked(mb_host_write(p.host_text(), bytes)) }\n"
    "    pub fn read_dir<P: AsRef<Path>>(p: P) -> Result<ReadDir> { mb_host_read_dir(p.host_text()) }\n"
    "    impl ReadDir { pub fn flatten(self) -> CopiedIter<DirEntry> { self.entries } }\n"
    "    impl DirEntry {\n"
    "        pub fn file_name(&self) -> OsString { OsString { text: self.name } }\n"
    "        pub fn file_type(&self) -> Result<FileType> { Ok(FileType { dir: self.dir }) }\n"
    "    }\n"
    "    impl OsString { pub fn to_string_lossy(&self) -> Cow<str> { Cow::Borrowed(self.text) } }\n"
    "    impl FileType { pub fn is_dir(&self) -> bool { self.dir } }\n"
    "    impl Metadata {\n"
    "        pub fn len(&self) -> u64 { self.size }\n"
    "        pub fn permissions(&self) -> Permissions { Permissions { mode: self.mode } }\n"
    "    }\n"
    "    impl Permissions { pub fn set_mode(&mut self, mode: u32) { self.mode = mode; } }\n"
    "}\n",
    "pub mod env {\n"
    "    pub struct VarError;\n"
    "    extern \"C\" {\n"
    "        fn mb_host_args() -> CopiedIter<String>;\n"
    "        fn mb_host_cwd() -> super::io::Result<super::path::PathBuf>;\n"
    "        fn mb_host_var(key: &str) -> Result<String, VarError>;\n"
    "    }\n"
    "    impl Display for VarError {\n"
    "        fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result { f.write_str(\"environment variable missing or invalid\") }\n"
    "    }\n"
    "    pub fn args() -> CopiedIter<String> { mb_host_args() }\n"
    "    pub fn current_dir() -> super::io::Result<super::path::PathBuf> { mb_host_cwd() }\n"
    "    pub fn var(key: &str) -> Result<String, VarError> { mb_host_var(key) }\n"
    "}\n",
    "pub mod process {\n"
    "    pub struct ExitCode { code: u8 }\n"
    "    impl ExitCode {\n"
    "        pub const SUCCESS: ExitCode = ExitCode { code: 0 };\n"
    "        pub const FAILURE: ExitCode = ExitCode { code: 1 };\n"
    "        pub fn from(code: u8) -> ExitCode { ExitCode { code } }\n"
    "    }\n"
    "}\n"
    "}\n",
    NULL
};
