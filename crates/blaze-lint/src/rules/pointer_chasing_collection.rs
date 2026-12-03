#![blaze::spelling_table = "flat container type names checked by the token-level pointer-chasing-collection lint"]
//! `pointer-chasing-collection` (`blaze::pointer_chasing_collection`): warns by default on
//! cache-hostile pointer-chasing collections (`LinkedList` and `Vec<Box<dyn ...>>`) that incur
//! pointer misses and defeat NEON vectorization and inlining, suggesting flat `Vec`/`VecDeque`,
//! a typed `enum`, or `Soa<T>`.
//!
//! Exempt in test code (`TestBits::ANY`) and locally suppressible with
//! `#[allow(blaze::pointer_chasing_collection)]` /
//! `#[expect(blaze::pointer_chasing_collection)]` /
//! `#![allow(blaze::pointer_chasing_collection)]`.

use crate::engine::K;
use crate::rules::scope_track::{is_locally_allowed, matching_angle_close, path_start};
use crate::rules::{Kind, Module, Sink, View};
use crate::sequences::{W_BOX, W_LINKED_LIST};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::PointerChasingCollection,
    template: Template::PointerChasingCollection,
    name: "pointer-chasing-collection",
    lint: "pointer_chasing_collection",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[
        Kind {
            name: "linked-list",
            message: "cache-hostile pointer-chasing `LinkedList` incurs pointer misses on every node \
                      and defeats NEON vectorization: prefer flat `Vec`/`VecDeque`, a typed `enum`, \
                      or `Soa<T>` (`#[allow(blaze::pointer_chasing_collection)]` to silence)",
        },
        Kind {
            name: "vec-box-dyn",
            message: "cache-hostile pointer-chasing `Vec<Box<dyn ...>>` adds per-element heap \
                      indirection and defeats NEON vectorization and inlining: prefer flat \
                      `Vec`/`VecDeque`, a typed `enum`, or `Soa<T>` \
                      (`#[allow(blaze::pointer_chasing_collection)]` to silence)",
        },
    ],
    check,
};

const LINKED_LIST: u8 = 0;
const VEC_BOX_DYN: u8 = 1;

const VEC_CONTAINERS: [&str; 8] = [
    "Vec",
    "AVec",
    "StdVec",
    "UnmanagedVec",
    "FrameVec",
    "SVec",
    "VecDeque",
    "ADeque",
];

/// Fused single-pass entry point called from `Pass::on_word` on `W_LINKED_LIST | W_BOX` when `!t.in_attr()`.
#[inline]
pub(crate) fn check_at(view: &View<'_>, sink: &mut Sink<'_, '_>, i: usize, word_id: u16) {
    let Some(tok) = view.tok(i) else { return };
    if tok.after_dot() || tok.is_decl_name() {
        return;
    }
    if word_id == W_LINKED_LIST {
        if !is_locally_allowed(view, i, "pointer_chasing_collection") {
            sink.report(linked_list_span(view, i), LINKED_LIST);
        }
    } else if word_id == W_BOX
        && let Some(span) = vec_box_dyn_span(view, i)
        && !is_locally_allowed(view, i, "pointer_chasing_collection")
    {
        sink.report(span, VEC_BOX_DYN);
    }
}

pub(crate) fn check(view: &View<'_>, sink: &mut Sink<'_, '_>) {
    let len = view.len();
    let mut i = 0;
    // Bounded: one turn per token.
    while i < len {
        if let Some(tok) = view.tok(i)
            && !tok.in_attr()
            && matches!(tok.word(), W_LINKED_LIST | W_BOX)
        {
            check_at(view, sink, i, tok.word());
        }
        i += 1;
    }
}

fn linked_list_span(view: &View<'_>, i: usize) -> crate::Span {
    let start = path_start(view, i);
    if view.colons(i + 1) {
        if view.punct(i + 3, b'<') {
            if let Some(gt) = matching_angle_close(view, i + 3) {
                if view.colons(gt + 1) && view.ident(gt + 3).is_some() {
                    return view.span(start, gt + 3);
                }
                return view.span(start, gt);
            }
        } else if view.ident(i + 3).is_some() {
            return view.span(start, i + 3);
        }
    }
    if view.punct(i + 1, b'<')
        && let Some(gt) = matching_angle_close(view, i + 1)
    {
        return view.span(start, gt);
    }
    view.span(start, i)
}

/// When `Box` at `i` is `Box<dyn ...>` (or `Box<(dyn ...)>`) directly as an element type of a
/// `Vec`/`AVec`/`VecDeque` (e.g. `Vec<Box<dyn Trait>>` or `AVec<'a, Box<dyn Trait>>`), returns
/// the span of the enclosing `Vec<Box<dyn ...>>`.
fn vec_box_dyn_span(view: &View<'_>, i: usize) -> Option<crate::Span> {
    if !view.punct(i + 1, b'<') {
        return None;
    }
    let inner = i + 2;
    let is_dyn = view.is_ident(inner, "dyn")
        || (view.punct(inner, b'(') && view.is_ident(inner + 1, "dyn"));
    if !is_dyn {
        return None;
    }
    let mut cur = path_start(view, i);
    if cur >= 2 && view.colons(cur - 2) {
        cur -= 2;
    }
    // Skip any leading lifetime generic arguments on the outer container (`AVec<'a, Box<dyn T>>`).
    // Bounded: `cur` strictly decreases by 2 each step.
    while cur >= 2 && view.punct(cur - 1, b',') && view.kind(cur - 2) == Some(K::Life) {
        cur -= 2;
    }
    if cur == 0 || !view.punct(cur - 1, b'<') {
        return None;
    }
    let lt = cur - 1;
    let vec_tok = if lt >= 3 && view.colons(lt - 2) {
        // Turbofish: `Vec::<Box<dyn Trait>>::new()`
        lt - 3
    } else if lt >= 1 {
        lt - 1
    } else {
        return None;
    };
    let vec_name = view.ident(vec_tok)?;
    if !VEC_CONTAINERS.contains(&vec_name) {
        return None;
    }
    let vec_start = path_start(view, vec_tok);
    let vec_end = matching_angle_close(view, lt)?;
    Some(view.span(vec_start, vec_end))
}

#[cfg(test)]
mod tests {
    use blaze_own::String as OwnString;

    use crate::rules::tests::{FILE, found, none};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint, show_message};

    const R: Rule = Rule::PointerChasingCollection;

    #[test]
    fn registration_metadata_and_steps() {
        assert!(R.name() == "pointer-chasing-collection");
        assert!(Rule::from_name("pointer-chasing-collection") == Some(R));
        assert!(R.lint() == Some("pointer_chasing_collection"));
        assert!(Rule::from_lint("pointer_chasing_collection") == Some(R));
        assert!(Template::PointerChasingCollection.rule() == R);
        assert!(!R.typed());
        assert!(crate::pgo::is_perf_rule(R));

        assert!(!Step::Rust.rules().runs(R));
        for step in [Step::Suggest, Step::Edition, Step::Strict] {
            assert!(step.rules().runs(R), "{} must run {}", step.name(), R.name());
            assert!(step.levels().of(R) == Level::Advice);
        }
        let allow = RootMarks::read("#![allow(blaze::pointer_chasing_collection)]\nfn f() {}");
        assert!(allow.levels(Step::Suggest.levels()).of(R) == Level::Off);
    }

    #[test]
    fn flags_linked_list_and_vec_box_dyn() {
        assert!(
            found(R, "use std::collections::LinkedList;", FILE)
                == [("linked-list", "std::collections::LinkedList")]
        );
        assert!(
            found(R, "struct Q { items: LinkedList<u64> }", FILE)
                == [("linked-list", "LinkedList<u64>")]
        );
        assert!(
            found(R, "fn f() { let _ = LinkedList::new(); }", FILE)
                == [("linked-list", "LinkedList::new")]
        );
        assert!(
            found(R, "struct Handlers { items: Vec<Box<dyn Handler>> }", FILE)
                == [("vec-box-dyn", "Vec<Box<dyn Handler>>")]
        );
        assert!(
            found(R, "fn f(xs: std::vec::Vec<std::boxed::Box<dyn Send + Sync + 'static>>) {}", FILE)
                == [("vec-box-dyn", "std::vec::Vec<std::boxed::Box<dyn Send + Sync + 'static>>")]
        );
        assert!(
            found(R, "struct S<'a> { h: AVec<'a, Box<dyn Pass>> }", FILE)
                == [("vec-box-dyn", "AVec<'a, Box<dyn Pass>>")]
        );
        assert!(
            found(R, "fn f() { let _ = Vec::<Box<dyn Fn()>>::new(); }", FILE)
                == [("vec-box-dyn", "Vec::<Box<dyn Fn()>>")]
        );

        let alloc = blaze_own::testing::heap().alloc();
        let src = "struct S { h: Vec<Box<dyn Handler>> }";
        let only = RuleSet::only(&[R]);
        let mut out = Findings::new_in(alloc);
        assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
        let mut msg = OwnString::new_in(alloc);
        show_message(&only, src, &out, &out.list[0], &mut msg);
        assert!(msg.as_str().contains("NEON"), "msg: {}", msg.as_str());
        assert!(msg.as_str().contains("Soa<T>"), "msg: {}", msg.as_str());
        assert!(msg.as_str().contains("#[allow(blaze::pointer_chasing_collection)]"), "msg: {}", msg.as_str());
    }

    #[test]
    fn suppresses_with_allow_and_stays_silent_on_flat_collections_and_tests() {
        none(
            R,
            &[
                // Flat collections, enums, SoA, and non-dyn or single Box<dyn>: zero warnings.
                "struct S { a: Vec<u32>, b: VecDeque<Event>, c: Soa<Row>, d: Box<dyn Error>, e: Vec<Box<ConcreteNode>> }",
                // Comments and strings never trigger.
                "const DOC: &str = \"LinkedList<u32> Vec<Box<dyn Foo>>\";",
                // Scoped allows.
                "#[allow(blaze::pointer_chasing_collection)]\nstruct S { l: LinkedList<u32>, h: Vec<Box<dyn Foo>> }",
                "struct S { #[allow(blaze::pointer_chasing_collection)] h: Vec<Box<dyn Foo>> }",
                "#[expect(blaze::pointer_chasing_collection, reason = \"plugin table\")]\nfn f(h: Vec<Box<dyn Plugin>>) {}",
                "#![allow(blaze::pointer_chasing_collection)]\nstruct S { l: LinkedList<u32> }",
                // Test code is exempt.
                "#[test]\nfn t() { let _: LinkedList<u32> = LinkedList::new(); }",
                "#[cfg(test)]\nmod tests { fn h(v: Vec<Box<dyn Fn()>>) {} }",
            ],
        );

        let partial = "struct S { #[allow(blaze::pointer_chasing_collection)] a: Vec<Box<dyn A>>, b: LinkedList<u32> }";
        assert!(found(R, partial, FILE) == [("linked-list", "LinkedList<u32>")]);
        assert!(found(R, "struct S { l: LinkedList<u32> }", Scope::file(TestBits::CFG, false, false)).is_empty());
    }
}
