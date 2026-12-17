#include "core_prelude.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint32_t g_checks = 0u;
static uint32_t g_failures = 0u;

#define CHECK(cond)                                                            \
    do {                                                                       \
        ++g_checks;                                                            \
        if (!(cond)) {                                                         \
            ++g_failures;                                                      \
            (void)fprintf(stderr, "FAIL %s:%d: %s\n",                          \
                          __FILE__, __LINE__, #cond);                          \
        }                                                                      \
    } while (0)

#define CHECK_STR_EQ(actual, expected)                                         \
    do {                                                                       \
        const char *_act = (actual);                                           \
        const char *_exp = (expected);                                         \
        ++g_checks;                                                            \
        if (_act == NULL || _exp == NULL || strcmp(_act, _exp) != 0) {         \
            ++g_failures;                                                      \
            (void)fprintf(stderr, "FAIL %s:%d: got \"%s\", expected \"%s\"\n", \
                          __FILE__, __LINE__,                                  \
                          _act != NULL ? _act : "<NULL>",                      \
                          _exp != NULL ? _exp : "<NULL>");                     \
        }                                                                      \
    } while (0)

/* -------------------------------------------------------------------------
 * 1. Path parser & normalization tests
 * ------------------------------------------------------------------------- */

static void test_path_parsing(void) {
    MbCorePathParts parts;

    CHECK(mb_core_parse_path("Option", &parts));
    CHECK(parts.crate_kind == MB_CRATE_NONE);
    CHECK(parts.module_len == 0u);
    CHECK(parts.item_len == 6u && memcmp(parts.item_ptr, "Option", 6u) == 0);
    CHECK(!parts.has_generics);
    CHECK(!parts.is_prelude_path);

    CHECK(mb_core_parse_path("  ::core::cmp::Ordering  ", &parts));
    CHECK(parts.crate_kind == MB_CRATE_CORE);
    CHECK(parts.module_len == 3u && memcmp(parts.module_ptr, "cmp", 3u) == 0);
    CHECK(parts.item_len == 8u && memcmp(parts.item_ptr, "Ordering", 8u) == 0);
    CHECK(!parts.has_generics);

    CHECK(mb_core_parse_path("core::simd::Simd<f32, 4>", &parts));
    CHECK(parts.crate_kind == MB_CRATE_CORE);
    CHECK(parts.module_len == 4u && memcmp(parts.module_ptr, "simd", 4u) == 0);
    CHECK(parts.item_len == 4u && memcmp(parts.item_ptr, "Simd", 4u) == 0);
    CHECK(parts.has_generics);

    CHECK(mb_core_parse_path("alloc::borrow::Cow<'_, str>", &parts));
    CHECK(parts.crate_kind == MB_CRATE_ALLOC);
    CHECK(parts.module_len == 6u && memcmp(parts.module_ptr, "borrow", 6u) == 0);
    CHECK(parts.item_len == 3u && memcmp(parts.item_ptr, "Cow", 3u) == 0);
    CHECK(parts.has_generics);

    CHECK(mb_core_parse_path("core::option::Option::<u32>", &parts));
    CHECK(parts.crate_kind == MB_CRATE_CORE);
    CHECK(parts.module_len == 6u && memcmp(parts.module_ptr, "option", 6u) == 0);
    CHECK(parts.item_len == 6u && memcmp(parts.item_ptr, "Option", 6u) == 0);
    CHECK(parts.has_generics);

    CHECK(mb_core_parse_path("std::prelude::rust_2021::Vec", &parts));
    CHECK(parts.crate_kind == MB_CRATE_STD);
    CHECK(parts.is_prelude_path);
    CHECK(parts.item_len == 3u && memcmp(parts.item_ptr, "Vec", 3u) == 0);

    CHECK(mb_core_parse_path("std::sync::atomic::AtomicPtr<*mut u8>", &parts));
    CHECK(parts.crate_kind == MB_CRATE_STD);
    CHECK(parts.module_len == 12u && memcmp(parts.module_ptr, "sync::atomic", 12u) == 0);
    CHECK(parts.item_len == 9u && memcmp(parts.item_ptr, "AtomicPtr", 9u) == 0);
    CHECK(parts.has_generics);

    /* Nested generics */
    CHECK(mb_core_parse_path("core::option::Option<Result<u32, i32>>", &parts));
    CHECK(parts.has_generics);
    CHECK(parts.item_len == 6u && memcmp(parts.item_ptr, "Option", 6u) == 0);

    /* Invalid / malformed paths must be rejected cleanly */
    CHECK(!mb_core_parse_path(NULL, &parts));
    CHECK(!mb_core_parse_path("Option", NULL));
    CHECK(!mb_core_parse_path("", &parts));
    CHECK(!mb_core_parse_path("   \t\n ", &parts));
    CHECK(!mb_core_parse_path("::", &parts));
    CHECK(!mb_core_parse_path("core::", &parts));
    CHECK(!mb_core_parse_path("core::::Option", &parts));
    CHECK(!mb_core_parse_path("core:Option", &parts));
    CHECK(!mb_core_parse_path("Option<T", &parts));
    CHECK(!mb_core_parse_path("Option<T>>", &parts));
    CHECK(!mb_core_parse_path("Option<T>trailing", &parts));
    CHECK(!mb_core_parse_path("123Invalid", &parts));
    CHECK(!mb_core_parse_path("<u32>", &parts));
}

/* -------------------------------------------------------------------------
 * 2. Rank #6: Type Registry tests
 * ------------------------------------------------------------------------- */

static void test_type_registry(void) {
    static const char *const k_required_types[] = {
        "Option", "Result", "NonNull", "PhantomData", "ManuallyDrop",
        "MaybeUninit", "UnsafeCell", "Cell", "RefCell", "Pin",
        "Ordering", "Layout", "AllocError", "Allocator", "Global",
        "Formatter", "Arguments", "Error", "Cow", "Arc",
        "Box", "Vec", "String", "Range", "RangeInclusive",
        "RangeFrom", "RangeTo", "RangeToInclusive", "RangeFull", "Simd",
        "ControlFlow", "Duration", "Infallible",
        "NonZeroU8", "NonZeroU16", "NonZeroU32", "NonZeroU64",
        "NonZeroU128", "NonZeroUsize",
        "NonZeroI8", "NonZeroI16", "NonZeroI32", "NonZeroI64",
        "NonZeroI128", "NonZeroIsize", "NonZero",
        "AtomicBool", "AtomicU8", "AtomicU16", "AtomicU32",
        "AtomicU64", "AtomicUsize",
        "AtomicI8", "AtomicI16", "AtomicI32", "AtomicI64",
        "AtomicIsize", "AtomicPtr"
    };
    const size_t req_count = sizeof(k_required_types) / sizeof(k_required_types[0]);
    const size_t total = mb_core_type_count();
    size_t i;
    size_t j;
    const MbCoreTypeInfo *t;

    CHECK(total == (size_t)MB_CORE_TY_COUNT);
    CHECK(total >= 57u);
    CHECK(mb_core_type_at(total) == NULL);
    CHECK(mb_core_type_by_id(MB_CORE_TY_COUNT) == NULL);

    /* Every required bare name resolves */
    for (i = 0u; i < req_count; ++i) {
        t = mb_core_lookup_type(k_required_types[i]);
        CHECK(t != NULL);
        if (t != NULL) {
            CHECK_STR_EQ(t->name, k_required_types[i]);
        }
    }

    /* Table invariants: id == index, zero duplicate names or canonical paths, round-trip */
    for (i = 0u; i < total; ++i) {
        const MbCoreTypeInfo *ti = mb_core_type_at(i);
        const MbCoreTypeInfo *by_id;
        const MbCoreTypeInfo *by_canon;

        CHECK(ti != NULL);
        if (ti == NULL) {
            continue;
        }
        CHECK((size_t)ti->id == i);
        by_id = mb_core_type_by_id(ti->id);
        CHECK(by_id == ti);

        by_canon = mb_core_lookup_type(ti->canonical_path);
        CHECK(by_canon == ti);

        CHECK(ti->name != NULL && ti->name[0] != '\0');
        CHECK(ti->canonical_path != NULL && ti->canonical_path[0] != '\0');
        CHECK(ti->module_path != NULL && ti->module_path[0] != '\0');
        CHECK(ti->c99_type != NULL && ti->c99_type[0] != '\0');
        CHECK(mb_core_abi_kind_name(ti->abi_kind) != NULL);

        if (ti->is_zst) {
            CHECK(ti->known_size == 0u);
        }

        for (j = i + 1u; j < total; ++j) {
            const MbCoreTypeInfo *tj = mb_core_type_at(j);
            CHECK(strcmp(ti->name, tj->name) != 0);
            CHECK(strcmp(ti->canonical_path, tj->canonical_path) != 0);
        }
    }

    /* Path normalization across core::, alloc::, std::, relative modules, generics, preludes */
    t = mb_core_lookup_type("core::cmp::Ordering");
    CHECK(t != NULL && t->id == MB_CORE_TY_ORDERING);
    CHECK_STR_EQ(t->c99_type, "MbOrdering");

    t = mb_core_lookup_type("core::sync::atomic::Ordering");
    CHECK(t != NULL && t->id == MB_CORE_TY_ORDERING);

    t = mb_core_lookup_type("std::sync::atomic::Ordering");
    CHECK(t != NULL && t->id == MB_CORE_TY_ORDERING);

    t = mb_core_lookup_type("cmp::Ordering");
    CHECK(t != NULL && t->id == MB_CORE_TY_ORDERING);

    t = mb_core_lookup_type("core::num::NonZeroU32");
    CHECK(t != NULL && t->id == MB_CORE_TY_NON_ZERO_U32);
    CHECK(t->has_nonzero_niche && t->is_repr_transparent && t->known_size == 4u);
    CHECK_STR_EQ(t->c99_type, "uint32_t");

    t = mb_core_lookup_type("core::num::NonZero<u64>");
    CHECK(t != NULL && t->id == MB_CORE_TY_NON_ZERO);
    CHECK(t->type_param_count == 1u && t->has_nonzero_niche);

    t = mb_core_lookup_type("core::ptr::NonNull<u8>");
    CHECK(t != NULL && t->id == MB_CORE_TY_NON_NULL);
    CHECK(t->has_nonzero_niche && t->default_recv == MB_RECV_NON_NULL);

    t = mb_core_lookup_type("core::mem::ManuallyDrop<String>");
    CHECK(t != NULL && t->id == MB_CORE_TY_MANUALLY_DROP);
    CHECK(t->is_repr_transparent && t->default_recv == MB_RECV_MANUALLY_DROP);

    t = mb_core_lookup_type("core::alloc::Layout");
    CHECK(t != NULL && t->id == MB_CORE_TY_LAYOUT);
    CHECK_STR_EQ(t->c99_type, "MbLayout");
    CHECK(mb_core_lookup_type("alloc::alloc::Layout") == t);
    CHECK(mb_core_lookup_type("std::alloc::Layout") == t);
    CHECK(mb_core_lookup_type("alloc::Layout") == t);

    t = mb_core_lookup_type("core::simd::Simd<f32, 8>");
    CHECK(t != NULL && t->id == MB_CORE_TY_SIMD);
    CHECK(t->type_param_count == 1u && t->const_param_count == 1u);

    t = mb_core_lookup_type("alloc::borrow::Cow<'a, str>");
    CHECK(t != NULL && t->id == MB_CORE_TY_COW);
    CHECK(mb_core_lookup_type("std::borrow::Cow") == t);

    t = mb_core_lookup_type("alloc::sync::Arc<u32>");
    CHECK(t != NULL && t->id == MB_CORE_TY_ARC);
    CHECK(mb_core_lookup_type("std::sync::Arc") == t);

    t = mb_core_lookup_type("alloc::boxed::Box<dyn Debug>");
    CHECK(t != NULL && t->id == MB_CORE_TY_BOX);
    CHECK(mb_core_lookup_type("std::boxed::Box") == t);

    t = mb_core_lookup_type("fmt::Error");
    CHECK(t != NULL && t->id == MB_CORE_TY_FMT_ERROR);
    CHECK(mb_core_lookup_type("core::fmt::Error") == t);
    CHECK(mb_core_lookup_type("std::fmt::Error") == t);

    t = mb_core_lookup_type("::core::prelude::v1::Option<usize>");
    CHECK(t != NULL && t->id == MB_CORE_TY_OPTION);

    t = mb_core_lookup_type("std::prelude::rust_2024::Vec<u8>");
    CHECK(t != NULL && t->id == MB_CORE_TY_VEC);

    t = mb_core_lookup_type("core::sync::atomic::AtomicPtr<u8>");
    CHECK(t != NULL && t->id == MB_CORE_TY_ATOMIC_PTR);
    CHECK_STR_EQ(t->c99_type, "MbAtomicPtr");
    CHECK(t->abi_kind == MB_ABI_ATOMIC && t->default_recv == MB_RECV_ATOMIC);

    /* Reject wrong crate, wrong module, non-prelude in prelude path, and unknown types */
    CHECK(mb_core_lookup_type("core::vec::Vec") == NULL);
    CHECK(mb_core_lookup_type("core::borrow::Cow") == NULL);
    CHECK(mb_core_lookup_type("core::sync::Arc") == NULL);
    CHECK(mb_core_lookup_type("alloc::option::Option") == NULL);
    CHECK(mb_core_lookup_type("alloc::Option") == NULL);
    CHECK(mb_core_lookup_type("core::Option") == NULL);
    CHECK(mb_core_lookup_type("core::bogus::Option") == NULL);
    CHECK(mb_core_lookup_type("core::prelude::v1::Layout") == NULL);
    CHECK(mb_core_lookup_type("foo::bar::Ordering") == NULL);
    CHECK(mb_core_lookup_type("CompletelyUnknownType") == NULL);
    CHECK(mb_core_lookup_type("") == NULL);
    CHECK(mb_core_lookup_type(NULL) == NULL);
}

/* -------------------------------------------------------------------------
 * 3. Rank #7: Trait Registry & Associated Types tests
 * ------------------------------------------------------------------------- */

static void test_trait_registry(void) {
    static const char *const k_required_traits[] = {
        "Copy", "Clone", "Debug", "Display", "LowerHex", "UpperHex",
        "Binary", "Octal", "Pointer", "Default", "Drop", "Sized",
        "Send", "Sync", "Unpin", "PartialEq", "Eq", "PartialOrd",
        "Ord", "Hash", "Hasher", "From", "Into", "TryFrom", "TryInto",
        "AsRef", "AsMut", "Borrow", "BorrowMut", "Deref", "DerefMut",
        "Index", "IndexMut", "Iterator", "IntoIterator",
        "DoubleEndedIterator", "ExactSizeIterator", "FromIterator", "FusedIterator",
        "Extend", "Try", "FromResidual", "Error", "Fn", "FnMut",
        "FnOnce", "Add", "Sub", "Mul", "Div", "Rem", "Neg", "Not",
        "BitAnd", "BitOr", "BitXor", "Shl", "Shr", "AddAssign",
        "SubAssign", "MulAssign", "DivAssign", "RemAssign",
        "BitAndAssign", "BitOrAssign", "BitXorAssign", "ShlAssign",
        "ShrAssign", "Write", "Allocator", "BuildHasher", "FromStr", "SliceIndex"
    };
    const size_t req_count = sizeof(k_required_traits) / sizeof(k_required_traits[0]);
    const size_t total = mb_core_trait_count();
    size_t i;
    size_t j;
    const MbCoreTraitInfo *tr;

    CHECK(total == (size_t)MB_CORE_TR_COUNT);
    CHECK(total == req_count);
    CHECK(mb_core_trait_at(total) == NULL);
    CHECK(mb_core_trait_by_id(MB_CORE_TR_COUNT) == NULL);

    /* Every required bare trait name resolves */
    for (i = 0u; i < req_count; ++i) {
        tr = mb_core_lookup_trait(k_required_traits[i]);
        CHECK(tr != NULL);
        if (tr != NULL) {
            CHECK_STR_EQ(tr->name, k_required_traits[i]);
        }
    }

    /* Table invariants: id == index, zero duplicates, canonical round-trip */
    for (i = 0u; i < total; ++i) {
        const MbCoreTraitInfo *ti = mb_core_trait_at(i);
        CHECK(ti != NULL);
        if (ti == NULL) {
            continue;
        }
        CHECK((size_t)ti->id == i);
        CHECK(mb_core_trait_by_id(ti->id) == ti);
        CHECK(mb_core_lookup_trait(ti->canonical_path) == ti);
        CHECK(ti->supertrait_count <= MB_CORE_MAX_SUPERTRAITS);
        CHECK(ti->assoc_type_count <= MB_CORE_MAX_ASSOC_TYPES);
        CHECK(ti->primary_method_count <= MB_CORE_MAX_TRAIT_METHODS);

        for (j = i + 1u; j < total; ++j) {
            const MbCoreTraitInfo *tj = mb_core_trait_at(j);
            CHECK(strcmp(ti->name, tj->name) != 0);
            CHECK(strcmp(ti->canonical_path, tj->canonical_path) != 0);
        }
    }

    /* Canonical associated types */
    CHECK(mb_core_lookup_trait_assoc("Iterator", "Item", &tr) && tr->id == MB_CORE_TR_ITERATOR);
    CHECK(mb_core_lookup_trait_assoc("core::iter::Iterator", "Item", NULL));
    CHECK(mb_core_lookup_trait_assoc("std::ops::Deref", "Target", &tr) && tr->id == MB_CORE_TR_DEREF);
    CHECK(mb_core_lookup_trait_assoc("core::ops::Index<usize>", "Output", &tr) && tr->id == MB_CORE_TR_INDEX);
    CHECK(mb_core_lookup_trait_assoc("core::ops::Add", "Output", &tr) && tr->id == MB_CORE_TR_ADD);
    CHECK(mb_core_lookup_trait_assoc("core::ops::Sub", "Output", NULL));
    CHECK(mb_core_lookup_trait_assoc("core::ops::Mul", "Output", NULL));
    CHECK(mb_core_lookup_trait_assoc("core::ops::Div", "Output", NULL));
    CHECK(mb_core_lookup_trait_assoc("core::ops::Rem", "Output", NULL));
    CHECK(mb_core_lookup_trait_assoc("core::ops::Neg", "Output", NULL));
    CHECK(mb_core_lookup_trait_assoc("core::ops::Not", "Output", NULL));
    CHECK(mb_core_lookup_trait_assoc("core::ops::BitAnd", "Output", NULL));
    CHECK(mb_core_lookup_trait_assoc("core::ops::BitOr", "Output", NULL));
    CHECK(mb_core_lookup_trait_assoc("core::ops::BitXor", "Output", NULL));
    CHECK(mb_core_lookup_trait_assoc("core::ops::Shl", "Output", NULL));
    CHECK(mb_core_lookup_trait_assoc("core::ops::Shr", "Output", NULL));
    CHECK(mb_core_lookup_trait_assoc("core::ops::FnOnce", "Output", NULL));
    CHECK(mb_core_lookup_trait_assoc("core::convert::TryFrom", "Error", &tr) && tr->id == MB_CORE_TR_TRY_FROM);
    CHECK(mb_core_lookup_trait_assoc("core::convert::TryInto", "Error", NULL));
    CHECK(mb_core_lookup_trait_assoc("core::ops::Try", "Output", &tr) && tr->id == MB_CORE_TR_TRY);
    CHECK(mb_core_lookup_trait_assoc("core::ops::Try", "Residual", NULL));
    CHECK(mb_core_lookup_trait_assoc("core::iter::IntoIterator", "Item", &tr) && tr->id == MB_CORE_TR_INTO_ITERATOR);
    CHECK(mb_core_lookup_trait_assoc("core::iter::IntoIterator", "IntoIter", NULL));

    /* Negative associated type checks */
    CHECK(!mb_core_lookup_trait_assoc("Clone", "Item", &tr) && tr == NULL);
    CHECK(!mb_core_lookup_trait_assoc("Iterator", "Output", &tr) && tr == NULL);
    CHECK(!mb_core_lookup_trait_assoc("NoSuchTrait", "Item", NULL));
    CHECK(!mb_core_trait_has_assoc_type(NULL, "Item"));
    CHECK(!mb_core_trait_has_assoc_type(mb_core_trait_by_id(MB_CORE_TR_ITERATOR), NULL));
    CHECK(!mb_core_trait_has_assoc_type(mb_core_trait_by_id(MB_CORE_TR_ITERATOR), ""));

    /* Primary methods & trait metadata */
    tr = mb_core_lookup_trait("core::fmt::Write");
    CHECK(tr != NULL && tr->id == MB_CORE_TR_WRITE);
    CHECK(mb_core_trait_has_primary_method(tr, "write_str"));
    CHECK(mb_core_trait_has_primary_method(tr, "write_char"));
    CHECK(mb_core_trait_has_primary_method(tr, "write_fmt"));
    CHECK(!mb_core_trait_has_primary_method(tr, "flush"));

    tr = mb_core_lookup_trait("alloc::alloc::Allocator");
    CHECK(tr != NULL && tr->id == MB_CORE_TR_ALLOCATOR);
    CHECK(tr->is_unsafe);
    CHECK(mb_core_trait_has_primary_method(tr, "allocate"));
    CHECK(mb_core_trait_has_primary_method(tr, "deallocate"));
    CHECK(mb_core_trait_has_primary_method(tr, "grow"));
    CHECK(mb_core_trait_has_primary_method(tr, "shrink"));

    tr = mb_core_lookup_trait("core::marker::Send");
    CHECK(tr != NULL && tr->is_marker && tr->is_auto && tr->is_unsafe);

    tr = mb_core_lookup_trait("core::cmp::Ord");
    CHECK(tr != NULL && tr->supertrait_count == 2u);
    CHECK(mb_core_trait_has_primary_method(tr, "cmp"));
    CHECK(mb_core_trait_has_primary_method(tr, "clamp"));

    tr = mb_core_lookup_trait("core::error::Error");
    CHECK(tr != NULL && tr->id == MB_CORE_TR_ERROR);
    CHECK(mb_core_trait_has_primary_method(tr, "source"));

    /* Unknown / wrong-module traits rejected */
    CHECK(mb_core_lookup_trait("core::io::Write") == NULL);
    CHECK(mb_core_lookup_trait("alloc::marker::Copy") == NULL);
    CHECK(mb_core_lookup_trait("core::fmt::Error") == NULL);
    CHECK(mb_core_lookup_trait("NonExistentTrait") == NULL);
    CHECK(mb_core_lookup_trait(NULL) == NULL);
}

/* -------------------------------------------------------------------------
 * 4. Rank #5: Method Registry tests
 * ------------------------------------------------------------------------- */

static void check_methods_exist(MbCoreRecvKind recv,
                                const char *const *names,
                                size_t count) {
    size_t i;
    for (i = 0u; i < count; ++i) {
        const MbCoreMethodInfo *m = mb_core_lookup_method(recv, names[i]);
        CHECK(m != NULL);
        if (m != NULL) {
            CHECK_STR_EQ(m->name, names[i]);
            CHECK(m->min_args <= m->max_args);
            CHECK(m->ret_hint != NULL && m->ret_hint[0] != '\0');
        }
    }
}

static void test_method_registry(void) {
    static const char *const k_slice_methods[] = {
        "len", "is_empty", "as_ptr", "get", "get_unchecked",
        "first", "last", "split_first", "split_last", "split_at",
        "split_at_checked", "first_chunk", "last_chunk", "split_first_chunk",
        "split_last_chunk", "chunk_by", "as_rchunks",
        "trim_ascii", "trim_ascii_start", "trim_ascii_end",
        "chunks", "chunks_exact", "rchunks", "rchunks_exact", "windows",
        "iter", "starts_with", "ends_with", "contains",
        "binary_search", "binary_search_by", "binary_search_by_key",
        "partition_point", "as_chunks"
    };
    static const char *const k_mut_slice_methods[] = {
        "as_mut_ptr", "get_mut", "get_unchecked_mut",
        "first_mut", "last_mut", "split_at_mut", "chunks_exact_mut",
        "split_at_mut_checked", "first_chunk_mut", "as_chunks_mut",
        "last_chunk_mut", "split_first_chunk_mut", "split_last_chunk_mut",
        "chunk_by_mut", "as_rchunks_mut", "rchunks_exact_mut",
        "iter_mut", "copy_from_slice", "copy_within", "fill", "fill_with",
        "sort_unstable", "sort_unstable_by", "sort_unstable_by_key",
        "reverse", "swap",
        /* Inherited from Slice */
        "len", "is_empty", "as_ptr", "binary_search",
        "split_at_checked", "first_chunk", "as_chunks"
    };
    static const char *const k_str_methods[] = {
        "len", "is_empty", "as_bytes", "as_ptr", "chars", "bytes",
        "char_indices", "lines", "split", "split_once", "rsplit_once",
        "trim", "trim_start", "trim_end", "starts_with", "ends_with",
        "trim_ascii", "trim_ascii_start", "trim_ascii_end",
        "floor_char_boundary", "ceil_char_boundary",
        "strip_prefix", "strip_suffix", "find", "rfind", "contains",
        "split_at", "is_char_boundary", "get", "parse",
        "eq_ignore_ascii_case", "is_ascii"
    };
    static const char *const k_iter_methods[] = {
        "next", "next_back", "map", "filter", "filter_map", "flat_map",
        "take", "take_while", "skip", "skip_while", "enumerate", "zip",
        "rev", "chain", "copied", "cloned", "fold", "try_fold",
        "for_each", "find", "position", "rposition", "any", "all", "count",
        "sum", "min", "max", "collect", "nth", "peekable", "fuse"
    };
    static const char *const k_option_methods[] = {
        "is_some_and", "is_none_or",
        "is_some", "is_none", "unwrap", "expect", "unwrap_or",
        "unwrap_or_else", "unwrap_or_default", "unwrap_unchecked",
        "map", "map_or", "map_or_else", "and_then", "or_else",
        "ok_or", "ok_or_else", "as_ref", "as_mut", "take", "replace",
        "copied", "cloned", "transpose", "flatten", "filter"
    };
    static const char *const k_result_methods[] = {
        "is_ok_and", "is_err_and",
        "is_ok", "is_err", "unwrap", "expect", "unwrap_or",
        "unwrap_or_else", "unwrap_or_default", "unwrap_unchecked",
        "map", "map_or", "map_or_else", "map_err", "and_then", "or_else",
        "ok", "err", "as_ref", "as_mut", "copied", "cloned",
        "transpose", "flatten"
    };
    static const char *const k_int_methods[] = {
        "wrapping_add", "wrapping_sub", "wrapping_mul", "wrapping_div",
        "wrapping_rem", "wrapping_neg", "wrapping_shl", "wrapping_shr",
        "saturating_add", "saturating_sub", "saturating_mul", "saturating_div",
        "checked_add", "checked_sub", "checked_mul", "checked_div",
        "checked_next_power_of_two", "overflowing_add", "overflowing_sub",
        "overflowing_mul", "carrying_add", "borrowing_sub", "widening_mul",
        "leading_zeros", "trailing_zeros", "count_ones", "count_zeros",
        "swap_bytes", "reverse_bits", "rotate_left", "rotate_right",
        "to_le_bytes", "from_le_bytes", "to_be_bytes", "from_be_bytes",
        "to_ne_bytes", "from_ne_bytes", "next_power_of_two", "is_power_of_two",
        "div_ceil", "ilog2", "min", "max", "clamp", "abs", "abs_diff",
        "is_multiple_of", "next_multiple_of", "checked_next_multiple_of",
        "cast_signed", "cast_unsigned",
        "signum", "from_str_radix",
        "is_ascii", "is_ascii_digit", "is_ascii_hexdigit",
        "is_ascii_alphabetic", "is_ascii_alphanumeric", "is_ascii_whitespace",
        "is_ascii_graphic", "is_ascii_control", "is_ascii_punctuation",
        "is_ascii_lowercase", "is_ascii_uppercase",
        "to_ascii_lowercase", "to_ascii_uppercase"
    };
    static const char *const k_char_methods[] = {
        "escape_debug", "escape_default", "escape_unicode",
        "is_control", "is_whitespace",
        "is_ascii", "is_ascii_digit", "is_ascii_hexdigit",
        "is_ascii_alphabetic", "is_ascii_alphanumeric", "is_ascii_whitespace",
        "is_ascii_graphic", "is_ascii_control", "is_ascii_punctuation",
        "is_ascii_lowercase", "is_ascii_uppercase",
        "to_ascii_lowercase", "to_ascii_uppercase",
        "len_utf8", "encode_utf8", "from_u32"
    };
    static const char *const k_float_methods[] = {
        "to_bits", "from_bits", "is_nan", "is_infinite", "is_finite",
        "abs", "floor", "ceil", "round", "sqrt", "ln", "exp"
    };
    static const char *const k_ptr_methods[] = {
        "addr", "with_addr", "is_aligned",
        "is_null", "add", "sub", "offset", "byte_add", "byte_sub",
        "cast", "cast_const", "cast_mut", "read", "write",
        "read_unaligned", "write_unaligned", "copy_to",
        "copy_to_nonoverlapping"
    };
    static const char *const k_nonnull_methods[] = {
        "dangling", "new", "new_unchecked", "as_ptr", "cast",
        "add", "sub", "offset", "byte_add", "byte_sub",
        "read", "write", "read_unaligned", "write_unaligned",
        "copy_to", "copy_to_nonoverlapping"
    };
    static const char *const k_nonzero_methods[] = {
        "new", "new_unchecked", "get", "leading_zeros",
        "trailing_zeros", "count_ones", "is_power_of_two"
    };
    static const char *const k_atomic_methods[] = {
        "new", "into_inner", "get_mut", "load", "store", "swap",
        "compare_exchange", "compare_exchange_weak",
        "fetch_add", "fetch_sub", "fetch_and", "fetch_or",
        "fetch_xor", "fetch_max", "fetch_min"
    };
    static const char *const k_cell_methods[] = {
        "new", "get", "set", "replace", "swap", "take",
        "into_inner", "as_ptr", "get_mut", "borrow", "borrow_mut"
    };
    static const char *const k_manually_drop_methods[] = {
        "new", "into_inner", "drop", "take"
    };
    static const char *const k_maybe_uninit_methods[] = {
        "new", "uninit", "zeroed", "write", "assume_init",
        "assume_init_read", "assume_init_drop", "assume_init_ref",
        "assume_init_mut", "as_ptr", "as_mut_ptr"
    };
    static const char *const k_layout_methods[] = {
        "from_size_align", "from_size_align_unchecked", "array",
        "size", "align", "pad_to_align"
    };

    const size_t total = mb_core_method_count();
    size_t sum_by_recv = 0u;
    size_t i;
    size_t j;
    int r;

    check_methods_exist(MB_RECV_SLICE, k_slice_methods,
                        sizeof(k_slice_methods) / sizeof(k_slice_methods[0]));
    check_methods_exist(MB_RECV_MUT_SLICE, k_mut_slice_methods,
                        sizeof(k_mut_slice_methods) / sizeof(k_mut_slice_methods[0]));
    check_methods_exist(MB_RECV_STR, k_str_methods,
                        sizeof(k_str_methods) / sizeof(k_str_methods[0]));
    check_methods_exist(MB_RECV_ITER, k_iter_methods,
                        sizeof(k_iter_methods) / sizeof(k_iter_methods[0]));
    check_methods_exist(MB_RECV_OPTION, k_option_methods,
                        sizeof(k_option_methods) / sizeof(k_option_methods[0]));
    check_methods_exist(MB_RECV_RESULT, k_result_methods,
                        sizeof(k_result_methods) / sizeof(k_result_methods[0]));
    check_methods_exist(MB_RECV_INT, k_int_methods,
                        sizeof(k_int_methods) / sizeof(k_int_methods[0]));
    check_methods_exist(MB_RECV_CHAR, k_char_methods,
                        sizeof(k_char_methods) / sizeof(k_char_methods[0]));
    check_methods_exist(MB_RECV_FLOAT, k_float_methods,
                        sizeof(k_float_methods) / sizeof(k_float_methods[0]));
    check_methods_exist(MB_RECV_PTR, k_ptr_methods,
                        sizeof(k_ptr_methods) / sizeof(k_ptr_methods[0]));
    check_methods_exist(MB_RECV_NON_NULL, k_nonnull_methods,
                        sizeof(k_nonnull_methods) / sizeof(k_nonnull_methods[0]));
    check_methods_exist(MB_RECV_NON_ZERO, k_nonzero_methods,
                        sizeof(k_nonzero_methods) / sizeof(k_nonzero_methods[0]));
    check_methods_exist(MB_RECV_ATOMIC, k_atomic_methods,
                        sizeof(k_atomic_methods) / sizeof(k_atomic_methods[0]));
    check_methods_exist(MB_RECV_CELL, k_cell_methods,
                        sizeof(k_cell_methods) / sizeof(k_cell_methods[0]));
    check_methods_exist(MB_RECV_MANUALLY_DROP, k_manually_drop_methods,
                        sizeof(k_manually_drop_methods) / sizeof(k_manually_drop_methods[0]));
    check_methods_exist(MB_RECV_MAYBE_UNINIT, k_maybe_uninit_methods,
                        sizeof(k_maybe_uninit_methods) / sizeof(k_maybe_uninit_methods[0]));
    check_methods_exist(MB_RECV_LAYOUT, k_layout_methods,
                        sizeof(k_layout_methods) / sizeof(k_layout_methods[0]));

    /* MutSlice fallback vs exact lookup semantics */
    CHECK(mb_core_lookup_method(MB_RECV_MUT_SLICE, "len") != NULL);
    CHECK(mb_core_lookup_method_exact(MB_RECV_MUT_SLICE, "len") == NULL);
    CHECK(mb_core_lookup_method(MB_RECV_SLICE, "sort_unstable") == NULL);
    CHECK(mb_core_lookup_method(MB_RECV_SLICE, "get_mut") == NULL);
    CHECK(mb_core_lookup_method(MB_RECV_OPTION, "is_ok") == NULL);
    CHECK(mb_core_lookup_method(MB_RECV_RESULT, "is_some") == NULL);
    CHECK(mb_core_lookup_method(MB_RECV_NONE, "len") == NULL);
    CHECK(mb_core_lookup_method(MB_RECV_COUNT, "len") == NULL);
    CHECK(mb_core_lookup_method(MB_RECV_SLICE, NULL) == NULL);
    CHECK(mb_core_lookup_method(MB_RECV_SLICE, "") == NULL);
    CHECK(mb_core_lookup_method(MB_RECV_SLICE, "does_not_exist") == NULL);
    CHECK(mb_core_method_at(total) == NULL);

    /* Every receiver family has methods, and total matches sum */
    for (r = (int)MB_RECV_SLICE; r < (int)MB_RECV_COUNT; ++r) {
        size_t rc = mb_core_method_count_for_recv((MbCoreRecvKind)r);
        CHECK(rc > 0u);
        CHECK(mb_core_recv_kind_name((MbCoreRecvKind)r) != NULL);
        sum_by_recv += rc;
    }
    CHECK(sum_by_recv == total);
    CHECK(mb_core_method_count_for_recv(MB_RECV_NONE) == 0u);
    CHECK(mb_core_method_count_for_recv(MB_RECV_COUNT) == 0u);

    /* Zero duplicate (recv, name) pairs across the entire registry */
    for (i = 0u; i < total; ++i) {
        const MbCoreMethodInfo *mi = mb_core_method_at(i);
        CHECK(mi != NULL);
        if (mi == NULL) {
            continue;
        }
        CHECK(mb_core_lower_kind_name(mi->lower_kind) != NULL);
        CHECK(mb_core_header_name(mi->header) != NULL);
        if (mi->lower_kind != MB_LOWER_COMPILER_BUILTIN) {
            CHECK(mi->c99_template != NULL);
        }
        for (j = i + 1u; j < total; ++j) {
            const MbCoreMethodInfo *mj = mb_core_method_at(j);
            CHECK(!(mi->recv == mj->recv && strcmp(mi->name, mj->name) == 0));
        }
    }
}

/* -------------------------------------------------------------------------
 * 5. C99 Method Call Emitter tests
 * ------------------------------------------------------------------------- */

static void test_emit_method_calls(void) {
    char buf[256];
    size_t n;
    const MbCoreMethodInfo *m;
    MbCoreEmitCtx ctx;
    size_t i;

    /* Slice::len */
    m = mb_core_lookup_method(MB_RECV_SLICE, "len");
    memset(&ctx, 0, sizeof(ctx));
    ctx.recv_expr = "bytes";
    n = mb_core_emit_method_call(m, &ctx, buf, sizeof(buf));
    CHECK(n > 0u);
    CHECK_STR_EQ(buf, "(bytes).len");

    /* MutSlice::reverse */
    m = mb_core_lookup_method(MB_RECV_MUT_SLICE, "reverse");
    memset(&ctx, 0, sizeof(ctx));
    ctx.recv_expr = "arr";
    n = mb_core_emit_method_call(m, &ctx, buf, sizeof(buf));
    CHECK(n > 0u);
    CHECK_STR_EQ(buf, "mb_slice_reverse((arr).ptr, (arr).len, sizeof(*(arr).ptr))");

    /* MutSlice::swap */
    {
        const char *args[2] = { "i", "j" };
        m = mb_core_lookup_method(MB_RECV_MUT_SLICE, "swap");
        memset(&ctx, 0, sizeof(ctx));
        ctx.recv_expr = "arr";
        ctx.args = args;
        ctx.arg_count = 2u;
        n = mb_core_emit_method_call(m, &ctx, buf, sizeof(buf));
        CHECK(n > 0u);
        CHECK_STR_EQ(buf, "mb_mem_swap(&(arr).ptr[(i)], &(arr).ptr[(j)], sizeof(*(arr).ptr))");
    }

    /* Str::starts_with */
    {
        const char *args[1] = { "prefix" };
        m = mb_core_lookup_method(MB_RECV_STR, "starts_with");
        memset(&ctx, 0, sizeof(ctx));
        ctx.recv_expr = "haystack";
        ctx.args = args;
        ctx.arg_count = 1u;
        n = mb_core_emit_method_call(m, &ctx, buf, sizeof(buf));
        CHECK(n > 0u);
        CHECK_STR_EQ(buf, "mb_str_starts_with((haystack), (prefix))");
    }

    /* Option::is_some with custom monomorphized enum suffix */
    m = mb_core_lookup_method(MB_RECV_OPTION, "is_some");
    memset(&ctx, 0, sizeof(ctx));
    ctx.recv_expr = "opt";
    ctx.type_suffix = "Option_u32";
    n = mb_core_emit_method_call(m, &ctx, buf, sizeof(buf));
    CHECK(n > 0u);
    CHECK_STR_EQ(buf, "((opt).tag == (uint32_t)Option_u32__TAG_Some)");

    /* Result::is_err with default suffix */
    m = mb_core_lookup_method(MB_RECV_RESULT, "is_err");
    memset(&ctx, 0, sizeof(ctx));
    ctx.recv_expr = "res";
    n = mb_core_emit_method_call(m, &ctx, buf, sizeof(buf));
    CHECK(n > 0u);
    CHECK_STR_EQ(buf, "((res).tag == (uint32_t)Result__TAG_Err)");

    /* Int::wrapping_add -> mblaze_intrinsics.h */
    {
        const char *args[1] = { "rhs" };
        m = mb_core_lookup_method(MB_RECV_INT, "wrapping_add");
        memset(&ctx, 0, sizeof(ctx));
        ctx.recv_expr = "lhs";
        ctx.type_suffix = "u32";
        ctx.args = args;
        ctx.arg_count = 1u;
        n = mb_core_emit_method_call(m, &ctx, buf, sizeof(buf));
        CHECK(n > 0u);
        CHECK_STR_EQ(buf, "mb_wrapping_add_u32((lhs), (rhs))");
    }

    /* The native and two-limb integer helpers have different naming conventions. */
    {
        const char *args[1] = { "rhs" };
        memset(&ctx, 0, sizeof(ctx));
        ctx.recv_expr = "lhs";
        ctx.args = args;
        ctx.arg_count = 1u;
        m = mb_core_lookup_method(MB_RECV_INT, "div_ceil");
        ctx.type_suffix = "i32";
        CHECK(mb_core_emit_method_call(m, &ctx, buf, sizeof(buf)) > 0u);
        CHECK_STR_EQ(buf, "mb_div_ceil_i32((lhs), (rhs))");
        ctx.type_suffix = "i128";
        CHECK(mb_core_emit_method_call(m, &ctx, buf, sizeof(buf)) > 0u);
        CHECK_STR_EQ(buf, "mb_i128_div_ceil((lhs), (rhs))");
        m = mb_core_lookup_method(MB_RECV_INT, "next_multiple_of");
        CHECK(mb_core_emit_method_call(m, &ctx, buf, sizeof(buf)) > 0u);
        CHECK_STR_EQ(buf, "mb_i128_next_multiple_of((lhs), (rhs))");
        m = mb_core_lookup_method(MB_RECV_INT, "is_multiple_of");
        CHECK(mb_core_emit_method_call(m, &ctx, buf, sizeof(buf)) == 0u);
        ctx.type_suffix = "u128";
        CHECK(mb_core_emit_method_call(m, &ctx, buf, sizeof(buf)) > 0u);
        CHECK_STR_EQ(buf, "mb_u128_is_multiple_of((lhs), (rhs))");
    }

    /* Int::leading_zeros -> mblaze_intrinsics.h */
    m = mb_core_lookup_method(MB_RECV_INT, "leading_zeros");
    memset(&ctx, 0, sizeof(ctx));
    ctx.recv_expr = "x";
    ctx.type_suffix = "usize";
    n = mb_core_emit_method_call(m, &ctx, buf, sizeof(buf));
    CHECK(n > 0u);
    CHECK_STR_EQ(buf, "mb_leading_zeros_usize(x)");

    /* Float::to_bits -> mblaze_core.h */
    m = mb_core_lookup_method(MB_RECV_FLOAT, "to_bits");
    memset(&ctx, 0, sizeof(ctx));
    ctx.recv_expr = "val";
    ctx.type_suffix = "f32";
    n = mb_core_emit_method_call(m, &ctx, buf, sizeof(buf));
    CHECK(n > 0u);
    CHECK_STR_EQ(buf, "mb_f32_to_bits(val)");

    /* Float::from_bits (assoc fn) */
    {
        const char *args[1] = { "UINT64_C(0x3FF0000000000000)" };
        m = mb_core_lookup_method(MB_RECV_FLOAT, "from_bits");
        memset(&ctx, 0, sizeof(ctx));
        ctx.type_suffix = "f64";
        ctx.args = args;
        ctx.arg_count = 1u;
        n = mb_core_emit_method_call(m, &ctx, buf, sizeof(buf));
        CHECK(n > 0u);
        CHECK_STR_EQ(buf, "mb_f64_from_bits(UINT64_C(0x3FF0000000000000))");
    }

    /* Char::is_ascii_hexdigit -> mblaze_core.h */
    m = mb_core_lookup_method(MB_RECV_CHAR, "is_ascii_hexdigit");
    memset(&ctx, 0, sizeof(ctx));
    ctx.recv_expr = "ch";
    n = mb_core_emit_method_call(m, &ctx, buf, sizeof(buf));
    CHECK(n > 0u);
    CHECK_STR_EQ(buf, "mb_char_is_ascii_hexdigit(ch)");

    /* Ptr::copy_to_nonoverlapping -> mblaze_intrinsics.h */
    {
        const char *args[2] = { "dst", "count" };
        m = mb_core_lookup_method(MB_RECV_PTR, "copy_to_nonoverlapping");
        memset(&ctx, 0, sizeof(ctx));
        ctx.recv_expr = "src";
        ctx.args = args;
        ctx.arg_count = 2u;
        n = mb_core_emit_method_call(m, &ctx, buf, sizeof(buf));
        CHECK(n > 0u);
        CHECK_STR_EQ(buf, "mb_memcpy_nonoverlapping((dst), (src), (size_t)(count) * sizeof(*(src)))");
    }

    /* NonNull::dangling */
    m = mb_core_lookup_method(MB_RECV_NON_NULL, "dangling");
    memset(&ctx, 0, sizeof(ctx));
    ctx.elem_c_type = "uint64_t";
    n = mb_core_emit_method_call(m, &ctx, buf, sizeof(buf));
    CHECK(n > 0u);
    CHECK_STR_EQ(buf, "((uint64_t *)(uintptr_t)sizeof(uint64_t))");

    /* Atomic::compare_exchange -> mblaze_atomics.h */
    {
        const char *args[4] = { "cur", "next", "MB_ORD_ACQREL", "MB_ORD_ACQUIRE" };
        m = mb_core_lookup_method(MB_RECV_ATOMIC, "compare_exchange");
        memset(&ctx, 0, sizeof(ctx));
        ctx.recv_expr = "counter";
        ctx.type_suffix = "u64";
        ctx.args = args;
        ctx.arg_count = 4u;
        n = mb_core_emit_method_call(m, &ctx, buf, sizeof(buf));
        CHECK(n > 0u);
        CHECK_STR_EQ(
            buf,
            "mb_atomic_u64_compare_exchange(&(counter), (cur), (next), (MB_ORD_ACQREL), (MB_ORD_ACQUIRE))");
    }

    /* Layout::pad_to_align -> mblaze_core.h */
    m = mb_core_lookup_method(MB_RECV_LAYOUT, "pad_to_align");
    memset(&ctx, 0, sizeof(ctx));
    ctx.recv_expr = "lay";
    n = mb_core_emit_method_call(m, &ctx, buf, sizeof(buf));
    CHECK(n > 0u);
    CHECK_STR_EQ(buf, "MbLayout__pad_to_align(lay)");

    /* Layout::array */
    {
        const char *args[1] = { "n_elems" };
        m = mb_core_lookup_method(MB_RECV_LAYOUT, "array");
        memset(&ctx, 0, sizeof(ctx));
        ctx.elem_c_type = "uint32_t";
        ctx.args = args;
        ctx.arg_count = 1u;
        n = mb_core_emit_method_call(m, &ctx, buf, sizeof(buf));
        CHECK(n > 0u);
        CHECK_STR_EQ(
            buf,
            "MbLayout__from_size_align_unchecked((size_t)(n_elems) * sizeof(uint32_t), sizeof(uint32_t))");
    }

    /* Exhaustive smoke check: EVERY templated method emits cleanly with zero unexpanded braces */
    {
        const char *synth_args[4] = { "a0", "a1", "a2", "a3" };
        const size_t total = mb_core_method_count();
        size_t templated_count = 0u;

        for (i = 0u; i < total; ++i) {
            const MbCoreMethodInfo *mi = mb_core_method_at(i);
            if (mi->c99_template == NULL) {
                continue;
            }
            ++templated_count;
            memset(&ctx, 0, sizeof(ctx));
            ctx.recv_expr = (mi->self_mode == MB_CORE_SELF_ASSOC) ? NULL : "recv";
            ctx.type_suffix = mi->default_type_suffix != NULL ? mi->default_type_suffix : "u32";
            ctx.elem_c_type = "uint32_t";
            ctx.args = synth_args;
            ctx.arg_count = (size_t)mi->min_args;
            n = mb_core_emit_method_call(mi, &ctx, buf, sizeof(buf));
            CHECK(n > 0u);
            CHECK(n == strlen(buf));
            CHECK(strchr(buf, '{') == NULL);
            CHECK(strchr(buf, '}') == NULL);
        }
        CHECK(templated_count >= 120u);
    }

    /* Error handling & bounds checks */
    m = mb_core_lookup_method(MB_RECV_INT, "wrapping_add");
    {
        const char *args[1] = { "b" };
        memset(&ctx, 0, sizeof(ctx));
        ctx.recv_expr = "a";
        ctx.args = args;
        ctx.arg_count = 1u;

        /* Tiny buffer must fail cleanly without partial output */
        CHECK(mb_core_emit_method_call(m, &ctx, buf, 8u) == 0u);
        CHECK(buf[0] == '\0');
        CHECK(mb_core_emit_method_call(m, &ctx, buf, 0u) == 0u);
        CHECK(mb_core_emit_method_call(NULL, &ctx, buf, sizeof(buf)) == 0u);
        CHECK(mb_core_emit_method_call(m, NULL, buf, sizeof(buf)) == 0u);
        CHECK(mb_core_emit_method_call(m, &ctx, NULL, sizeof(buf)) == 0u);

        /* Missing receiver for non-assoc method */
        ctx.recv_expr = NULL;
        CHECK(mb_core_emit_method_call(m, &ctx, buf, sizeof(buf)) == 0u);
        ctx.recv_expr = "a";

        /* Wrong arg count */
        ctx.arg_count = 0u;
        CHECK(mb_core_emit_method_call(m, &ctx, buf, sizeof(buf)) == 0u);
        ctx.arg_count = 2u;
        CHECK(mb_core_emit_method_call(m, &ctx, buf, sizeof(buf)) == 0u);

        /* NULL arg pointer */
        ctx.arg_count = 1u;
        ctx.args = NULL;
        CHECK(mb_core_emit_method_call(m, &ctx, buf, sizeof(buf)) == 0u);
    }

    /* Compiler-builtin method has no direct template -> returns 0 */
    m = mb_core_lookup_method(MB_RECV_ITER, "map");
    {
        const char *args[1] = { "f" };
        memset(&ctx, 0, sizeof(ctx));
        ctx.recv_expr = "it";
        ctx.args = args;
        ctx.arg_count = 1u;
        CHECK(mb_core_emit_method_call(m, &ctx, buf, sizeof(buf)) == 0u);
        CHECK(buf[0] == '\0');
    }
}

int main(void) {
    test_path_parsing();
    test_type_registry();
    test_trait_registry();
    test_method_registry();
    test_emit_method_calls();

    if (g_failures != 0u) {
        (void)fprintf(stderr, "test_core_prelude: %lu/%lu checks FAILED\n",
                      (unsigned long)g_failures,
                      (unsigned long)g_checks);
        return EXIT_FAILURE;
    }

    (void)printf("test_core_prelude: ALL %lu checks PASSED "
                 "(types=%lu, traits=%lu, methods=%lu)\n",
                 (unsigned long)g_checks,
                 (unsigned long)mb_core_type_count(),
                 (unsigned long)mb_core_trait_count(),
                 (unsigned long)mb_core_method_count());
    return EXIT_SUCCESS;
}
