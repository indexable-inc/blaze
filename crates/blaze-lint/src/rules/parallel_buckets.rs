//! `parallel-buckets` (`blaze::parallel_buckets`): detects non-test structs holding `>= 3` vector
//! fields (`Vec`, `SVec`) with the same normalized element type, such as five `Vec<ItemKey>`
//! fields in a semantic diff.
//!
//! Separate per-category vectors multiply heap allocations, capacities, and struct bloat. Pack
//! variable-length category buckets into 1 `blaze_own::cap::Buckets<T, K>`
//! (one allocation and `[u32; K]` offsets), or `blaze_own::cap::Soa<Cols>` for equal lengths.
//!
//! Exempt in test code (`TestBits::ANY`).

use crate::rules::parallel_maps::{
    MIN_PARALLEL, TypeGroupCollector, extract_container_first_type_arg,
    for_each_struct_field_type, scan_struct_header,
};
use crate::rules::{Kind, Module, Sink, View};
use crate::sequences::BUCKET_VEC_TYPES;
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::ParallelBuckets,
    template: Template::ParallelBuckets,
    name: "parallel-buckets",
    lint: "parallel_buckets",
    version: 2,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "parallel-buckets",
        message: "3 or more vector fields share the same element type: pack into 1 `blaze_own::cap::Buckets<T, K>` (1 allocation + `[u32; K]` offsets), or `blaze_own::cap::Soa<Cols>` when equal-length columns",
    }],
};

const PARALLEL_BUCKETS: u8 = 0;

/// Fused single-pass entry point called on `struct` when `SAW_BUCKET_VEC` is set.
#[inline]
pub(crate) fn check_struct_at(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize) -> Option<usize> {
    let (span, open, close, braced) = scan_struct_header(view, i)?;
    let mut collector = TypeGroupCollector::new();
    for_each_struct_field_type(view, open, close, braced, |ty_from, ty_to| {
        if let Some(elem) = extract_container_first_type_arg(view, ty_from, ty_to, BUCKET_VEC_TYPES) {
            collector.push(view, elem.0, elem.1);
        }
    });
    if collector.has_parallel_group(view, MIN_PARALLEL) {
        sink.report(span, PARALLEL_BUCKETS);
    }
    Some(close + 1)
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
    fn flags_typed_semantic_diff_five_vecs_and_mixed_vec_flavors() {
        // The scalar between the vectors must not split the group.
        let typed_semantic_diff = r#"
pub struct TypedSemanticDiff {
    pub added: Vec<ItemKey>,
    pub removed: Vec<ItemKey>,
    pub changed_count: u32,
    pub sig_changed: Vec<ItemKey>,
    pub body_only_changed: Vec<ItemKey>,
    pub unchanged: Vec<ItemKey>,
}
"#;
        assert_eq!(
            found(R, typed_semantic_diff, FILE),
            [("parallel-buckets", "struct TypedSemanticDiff")]
        );

        // Mix of `Vec`, qualified `Vec`, `SVec` and `Option<...>` wrapper with the same element type.
        let mixed = r#"
struct Buckets<'a> {
    hot: Vec<u32>,
    warm: blaze_own::cap::Vec<u32>,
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
struct SoaLike<'a> {
    keys: Vec<ItemKey>,
    offsets: blaze_own::cap::Vec<u32>,
    names: Vec<&'a str>,
    flags: Vec<u8>,
}
"#,
                // Only 2 Vecs of the same element type (below threshold 3).
                r#"
struct Pair {
    added: Vec<ItemKey>,
    removed: Vec<ItemKey>,
}
"#,
                // Packed `Buckets` (not flagged).
                r#"
pub struct TypedSemanticDiff {
    pub items: Buckets<ItemKey, 5>,
}
"#,
                // Test module is exempt (`TestBits::ANY`).
                r#"
#[cfg(test)]
mod tests {
    struct TestBuckets {
        a: Vec<ItemKey>,
        b: Vec<ItemKey>,
        c: Vec<ItemKey>,
    }
}
"#,
            ],
        );

        let bad = "struct S { a: Vec<u32>, b: Vec<u32>, c: Vec<u32> }";
        assert!(found(R, bad, Scope::file(TestBits::CFG, false, false)).is_empty());
    }
}
