//! `parallel-buckets` (`blaze::parallel_buckets`): detects non-test structs holding `>= 3` vector
//! fields (`Vec`, `AVec`, `UnmanagedVec`, `FrameVec`, `SVec`) with the exact same normalized
//! element type `T` (e.g. `TypedSemanticDiff` originally holding 5 `UnmanagedVec<ItemKey>`
//! fields).
//!
//! Separate per-category vectors multiply heap allocations, capacities, and struct bloat. Pack
//! variable-length category buckets into 1 `bstd::brand::UnmanagedBuckets<'id, T, K>` or
//! `bstd::arena::FrameBuckets<'a, T, K>` (1 allocation + `[u32; K]` offsets), or `UnmanagedSoa`
//! when the columns always have equal length.
//!
//! Exempt in test code (`TestBits::ANY`).

use crate::rules::parallel_maps::{
    MIN_PARALLEL, TypeGroupCollector, extract_container_first_type_arg,
    for_each_struct_field_type, scan_struct_header,
};
use crate::rules::{Kind, Module, Sink, View};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::ParallelBuckets,
    template: Template::ParallelBuckets,
    name: "parallel-buckets",
    lint: "parallel_buckets",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "parallel-buckets",
        message: "3 or more vector fields share the same element type: pack into 1 `bstd::brand::UnmanagedBuckets<'id, T, K>` or `bstd::arena::FrameBuckets<'a, T, K>` (1 allocation + `[u32; K]` offsets), or `UnmanagedSoa` when equal-length columns",
    }],
    check,
};

const PARALLEL_BUCKETS: u8 = 0;

const VEC_TYPES: &[&str] = &["Vec", "AVec", "UnmanagedVec", "FrameVec", "SVec"];

/// Fused single-pass entry point called on `struct` when `SAW_BUCKET_VEC` is set.
#[inline]
pub(crate) fn check_struct_at(view: &View<'_>, sink: &mut Sink<'_, '_>, i: usize) -> Option<usize> {
    let (span, open, close, braced) = scan_struct_header(view, i)?;
    let mut collector = TypeGroupCollector::new();
    for_each_struct_field_type(view, open, close, braced, |ty_from, ty_to| {
        if let Some(elem) = extract_container_first_type_arg(view, ty_from, ty_to, VEC_TYPES) {
            collector.push(view, elem.0, elem.1);
        }
    });
    if collector.has_parallel_group(view, MIN_PARALLEL) {
        sink.report(span, PARALLEL_BUCKETS);
    }
    Some(close + 1)
}

fn check(view: &View<'_>, sink: &mut Sink<'_, '_>) {
    let n = view.len();
    let mut i = 0;
    // Bounded: each turn advances `i` strictly forward.
    while i < n {
        if view.is_ident(i, "struct")
            && let Some((span, open, close, braced)) = scan_struct_header(view, i)
        {
            let mut collector = TypeGroupCollector::new();
            for_each_struct_field_type(view, open, close, braced, |ty_from, ty_to| {
                if let Some(elem) = extract_container_first_type_arg(view, ty_from, ty_to, VEC_TYPES) {
                    collector.push(view, elem.0, elem.1);
                }
            });
            if collector.has_parallel_group(view, MIN_PARALLEL) {
                sink.report(span, PARALLEL_BUCKETS);
            }
            i = close + 1;
            continue;
        }
        i += 1;
    }
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, found, kinds, none};
    use crate::{Rule, Scope, Template, TestBits};

    const R: Rule = Rule::ParallelBuckets;

    #[test]
    fn registration_and_metadata() {
        assert_eq!(R.name(), "parallel-buckets");
        assert_eq!(Rule::from_lint("parallel_buckets"), Some(R));
        assert_eq!(Template::ParallelBuckets.rule(), R);
    }

    #[test]
    fn flags_typed_semantic_diff_five_unmanaged_vecs_and_mixed_vec_flavors() {
        // Exact original `TypedSemanticDiff` 5x `UnmanagedVec<ItemKey>` pattern (including non-adjacent fields).
        let typed_semantic_diff = r#"
pub struct TypedSemanticDiff<'id> {
    pub added: UnmanagedVec<'id, ItemKey>,
    pub removed: UnmanagedVec<'id, ItemKey>,
    pub changed_count: u32,
    pub sig_changed: UnmanagedVec<'id, ItemKey>,
    pub body_only_changed: UnmanagedVec<'id, ItemKey>,
    pub unchanged: UnmanagedVec<'id, ItemKey>,
}
"#;
        assert_eq!(
            found(R, typed_semantic_diff, FILE),
            [("parallel-buckets", "struct TypedSemanticDiff")]
        );

        // Mix of `Vec`, `AVec`, `FrameVec`, `SVec` and `Option<...>` wrapper with the same element type.
        let mixed = r#"
struct Buckets<'a> {
    hot: AVec<'a, u32>,
    warm: FrameVec<'a, u32>,
    cold: Option<SVec<'a, u32>>,
}
"#;
        assert_eq!(kinds(R, mixed), ["parallel-buckets"]);

        // Tuple struct with 3 `Vec<[u8; 32]>` fields.
        let tuple = "struct DigestBuckets(Vec<[u8; 32]>, Vec<[u8; 32]>, Vec<[u8; 32]>);";
        assert_eq!(found(R, tuple, FILE), [("parallel-buckets", "struct DigestBuckets")]);
    }

    #[test]
    fn stays_silent_on_distinct_element_types_two_vecs_and_tests() {
        none(
            R,
            &[
                // Distinct element types: 3+ Vecs, none sharing an element type.
                r#"
struct SoaLike<'id, 'a> {
    keys: UnmanagedVec<'id, ItemKey>,
    offsets: FrameVec<'a, u32>,
    names: AVec<'a, &'a str>,
    flags: Vec<u8>,
}
"#,
                // Only 2 Vecs of the same element type (below threshold 3).
                r#"
struct Pair<'id> {
    added: UnmanagedVec<'id, ItemKey>,
    removed: UnmanagedVec<'id, ItemKey>,
}
"#,
                // Packed `UnmanagedBuckets` (not flagged).
                r#"
pub struct TypedSemanticDiff<'id> {
    pub items: UnmanagedBuckets<'id, ItemKey, 5>,
}
"#,
                // Test module is exempt (`TestBits::ANY`).
                r#"
#[cfg(test)]
mod tests {
    struct TestBuckets<'id> {
        a: UnmanagedVec<'id, ItemKey>,
        b: UnmanagedVec<'id, ItemKey>,
        c: UnmanagedVec<'id, ItemKey>,
    }
}
"#,
            ],
        );

        let bad = "struct S<'id> { a: UnmanagedVec<'id, u32>, b: UnmanagedVec<'id, u32>, c: UnmanagedVec<'id, u32> }";
        assert!(found(R, bad, Scope::file(TestBits::CFG, false, false)).is_empty());
    }
}
