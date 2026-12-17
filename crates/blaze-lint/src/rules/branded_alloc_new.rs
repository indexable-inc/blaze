//! Only the allocator implementation may pair an allocator with an existing brand.

use super::{Kind, Module, Sink, View, scope_track};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::BrandedAllocNew,
    template: Template::BrandedAllocNew,
    name: "branded-alloc-new",
    lint: "branded_alloc_new",
    version: 2,
    exempt: TestBits::NONE,
    kinds: &[Kind {
        name: "branded-alloc-new",
        message: "reusing a brand can release storage through the wrong allocator and cause \
                  use-after-free. Use `BrandedAlloc::scope(storage, |alloc| ...)` for a fresh brand",
    }],
};

/// The stream dispatches on the type name outside the owner crate.
pub(crate) fn check_at(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize) {
    let mut end = i + 1;
    if view.colons(end) && view.punct(end + 2, b'<') {
        end += 2;
    }
    if view.punct(end, b'<') {
        let Some(close) = scope_track::matching_angle_close(view, end) else { return };
        end = close + 1;
    }
    let mut start = scope_track::path_start(view, i);
    if start >= 2 && view.colons(start - 2) {
        start -= 2;
    }
    let mut span_start = i;
    if view.punct(end, b'>') {
        if start == 0 || !view.punct(start - 1, b'<') || (start >= 3 && view.colons(start - 3)) {
            return;
        }
        start -= 1;
        span_start = start;
        end += 1;
    }
    let method = end + 2;
    if !view.colons(end) || view.path_ident(method) != Some("new") {
        return;
    }
    let mut call = method + 1;
    if view.colons(call) && view.punct(call + 2, b'<') {
        let Some(close) = scope_track::matching_angle_close(view, call + 2) else { return };
        call = close + 1;
    }
    // Each grouping must enclose just this path. Exclude function arguments.
    while view.punct(call, b')') {
        if start == 0 || view.opening(call) != Some(start - 1) {
            return;
        }
        start -= 1;
        if start > 0 {
            let prev = start - 1;
            if view.path_ident(prev).is_some_and(|s| !matches!(s, "return" | "break" | "yield"))
                || view.punct(prev, b')') || view.punct(prev, b']')
            {
                return;
            }
        }
        call += 1;
    }
    if view.punct(call, b'(') && !scope_track::is_locally_allowed(view, i, RULE.lint) {
        sink.report(view.span(span_start, method), 0);
    }
}

#[cfg(test)]
mod tests {
    use super::RULE;
    use crate::rules::tests::{FILE, found, none};
    use crate::{OwnHeads, statics_of_path};

    #[test]
    fn direct_and_qualified_constructors() {
        for (text, span) in [
            ("fn f() { BrandedAlloc::new(a, brand); }", "BrandedAlloc::new"),
            ("fn f() { <BrandedAlloc>::new(a, brand); }", "<BrandedAlloc>::new"),
            ("fn f() { <blaze_own::BrandedAlloc<'_, A>>::new(a, brand); }", "<blaze_own::BrandedAlloc<'_, A>>::new"),
            ("fn f() { (BrandedAlloc::new)(a, brand); }", "BrandedAlloc::new"),
            ("fn f() { ((BrandedAlloc::<A>::new))(a, brand); }", "BrandedAlloc::<A>::new"),
            ("fn f() { blaze_own::BrandedAlloc::<A>::new(a, b); }", "BrandedAlloc::<A>::new"),
            ("fn f() { BrandedAlloc::<'_, Pool<Vec<X>>>::new(a,b); }", "BrandedAlloc::<'_, Pool<Vec<X>>>::new"),
            ("fn f() { BrandedAlloc /* μ */ ::\n new (a,b); }", "BrandedAlloc /* μ */ ::\n new"),
            ("fn f() { <r#own::BrandedAlloc<A>>::new(a,b); }", "<r#own::BrandedAlloc<A>>::new"),
            ("fn f() { (BrandedAlloc::new::<Pool<X>>)(a,b); }", "BrandedAlloc::new"),
            ("#[test] fn f() { r#BrandedAlloc::r#new(a,b); }", "r#BrandedAlloc::r#new"),
        ] {
            assert_eq!(found(RULE.rule, text, FILE), [("branded-alloc-new", span)], "{text}");
        }
    }

    #[test]
    fn only_the_allocator_crate_owns_the_constructor() {
        let text = "fn f() { BrandedAlloc::new(a, b); }";
        let scope = |path| FILE.with_file_facts(OwnHeads::NONE, statics_of_path(path));
        let own = scope("crates/blaze-own/src/brand.rs");
        let other = scope("crates/blaze-own-extra/src/brand.rs");
        assert_ne!(own.key(), other.key());
        assert!(found(RULE.rule, text, own).is_empty());
        for path in [r"crates\blaze-own\src\brand.rs", r"crates/blaze-own\src/brand.rs", r"crates\blaze-own/src/brand.rs"] {
            assert!(found(RULE.rule, text, scope(path)).is_empty(), "{path}");
        }
        assert_eq!(statics_of_path(r"crates\blaze-core\src\lib.rs"), statics_of_path("crates/blaze-core/src/lib.rs"));
        assert_eq!(statics_of_path(r"crates\blaze-own-extra\src\lib.rs"), 0);
        assert!(found(RULE.rule, text, scope("crates/blaze-own/tests/api.rs")).is_empty());
        assert_eq!(found(RULE.rule, text, other), [("branded-alloc-new", "BrandedAlloc::new")]);
    }

    #[test]
    fn skips_text_non_calls_and_other_constructors() {
        none(RULE.rule, &[
            "fn f() { BrandedAlloc::scope(a, |alloc| use_it(alloc)); }",
            "fn f() { BrandedAlloc::<A>::scope(a, f); }",
            "fn f() { OtherBrandedAlloc::new(a, b); }",
            "fn f() { BrandedAlloc::new_in(a, b); }",
            "fn f() { let constructor = BrandedAlloc::new; }",
            "fn f() { let constructor = BrandedAlloc::new::<A>; }",
            "fn f() { let constructor = (BrandedAlloc::new); }",
            "fn f() { wrap(BrandedAlloc::new)(a, b); }",
            "fn f() { Other::<BrandedAlloc>::new(a, b); }",
            "fn f() { stringify!(BrandedAlloc::new(a, brand)); }",
            "fn f() { quote!(BrandedAlloc::new(a, brand)); }",
            "fn f() { BrandedAlloc::<A::new(a, b); }",
            "/* BrandedAlloc::new( */ fn f() {} // BrandedAlloc::<A>::new(",
            r#"fn f() { let _ = "BrandedAlloc::new("; }"#,
            r##"fn f() { let _ = r#"BrandedAlloc::<A>::new("#; }"##,
            "#[expect(blaze::branded_alloc_new, reason = \"fixture\")] fn f() { BrandedAlloc::new(a, b); }",
        ]);
    }
}
