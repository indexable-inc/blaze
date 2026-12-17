//! `query-option` (`blaze::query_option`; docs/plan/design/query-answers.md, class 2 of the
//! 2026-11-27 cleanup): a fact of a `#[blaze::query]` trait answered as `Option<_>` or `bool`.
//! A query against the world has three answers (have, absent, not made yet) and an `Option` or
//! a `bool` has two, so one of them says "no" for "not computed yet". The answer is
//! `blaze_query::Answer<T, Need>` (with errors outside: `Result<Answer<T, Need>, E>`), whose
//! `?` passes the need up and cannot go into an `Option` or a `bool`.
//!
//! The mark is the opt-in: a trait says `#[blaze::query]` once every fact of it answers
//! `Answer`, and from then on this rule holds it there. So the rule has no escape hatch: a fact
//! that is truly two-valued (a pure function of its arguments, no record read) does not belong
//! in a query trait.
//!
//! | kind | the fact returns |
//! |---|---|
//! | `option` | `Option<..>` (any path ending `Option`) |
//! | `bool` | `bool` |
//! | `result-option` | `Result<Option<..>, ..>` |
//! | `result-bool` | `Result<bool, ..>` |
//!
//! Where it looks: a fn signature (`fn name<..>(..) -> T`) directly in the braces of a trait
//! whose attributes in the unit say `#[blaze::query]`, and the unit's own fn signature when
//! the unit's scope says its trait is marked ([`crate::Scope::query`], set by the engine's
//! `hole` from [`marks_query`] over the trait's attributes, the same way `lock_reason` is).
//!
//! Missed (a type would tell): a return through a type alias (`-> Clauses<'_>` that is an
//! `Option`), an associated type, a `Self::` path; a fact that returns `(bool, T)` or
//! `Option` inside another wrapper than `Result`. No kind has a mechanical fix: what the need
//! names (`Q`) is the author's decision.

use blaze_own::cap::Vec;

use super::{Kind, Module, Sink, View};
use crate::engine::{Cand, K};
use crate::sequences::{W_FN, W_TRAIT};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::QueryOption,
    template: Template::QueryOption,
    name: "query-option",
    lint: "query_option",
    version: 2,
    exempt: TestBits::NONE,
    kinds: &KINDS,
};

const OPTION: u8 = 0;
const BOOL: u8 = 1;
const RESULT_OPTION: u8 = 2;
const RESULT_BOOL: u8 = 3;

const KINDS: [Kind; 4] = [
    Kind {
        name: "option",
        message: "a query's fact answered as `Option`: `None` is both \"there is none\" and \"not computed yet\"; \
                  return `blaze_query::Answer<T, Need>` (have / absent / need), errors outside in a `Result` \
                  (query-answers.md)",
    },
    Kind {
        name: "bool",
        message: "a query's fact answered as `bool`: `false` is both \"no\" and \"not computed yet\"; return \
                  `blaze_query::Answer<(), Need>` (have = yes, absent = no) or a typed answer (query-answers.md)",
    },
    Kind {
        name: "result-option",
        message: "a query's fact answered as `Result<Option<_>, _>`: the need is folded into `None` or the error; \
                  return `Result<blaze_query::Answer<T, Need>, E>` and read it with `??` (query-answers.md)",
    },
    Kind {
        name: "result-bool",
        message: "a query's fact answered as `Result<bool, _>`: the need is folded into `false` or the error; \
                  return `Result<blaze_query::Answer<(), Need>, E>` (query-answers.md)",
    },
];

/// How many tokens a signature's return type is read for (rule 18): a longer one is reported
/// on its head only.
const MOST_RETURN: usize = 256;

enum Trait {
    Search,
    Header,
    Body { close: usize, next: usize },
    Unclosed,
}

pub(crate) struct Stream {
    marked_trait: Trait,
    /// The next token at the unit root. A found signature or an unclosed group ends the search.
    root_next: usize,
}

impl Stream {
    pub(crate) const fn new() -> Self {
        Self { marked_trait: Trait::Search, root_next: 0 }
    }

    pub(crate) fn token(&mut self, v: &View<'_, '_>, sink: &mut Sink<'_, '_>, cands: &mut Vec<Cand>, i: usize) {
        let Some(token) = v.tok(i) else { return };
        if v.scope.query && i >= self.root_next {
            match token.k {
                K::P(b'{' | b'(' | b'[') => {
                    self.root_next = v.closing(i).map_or(usize::MAX, |close| close + 1);
                }
                K::Ident if token.word() == W_FN => {
                    fact(v, i, sink);
                    self.root_next = usize::MAX;
                }
                K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
            }
        }
        match &mut self.marked_trait {
            Trait::Search if token.k == K::Ident && token.word() == W_TRAIT && marks_query(v, i) => {
                self.marked_trait = Trait::Header;
            }
            Trait::Header if token.k == K::P(b'{') => {
                self.marked_trait = v.closing(i).map_or(Trait::Unclosed, |close| Trait::Body { close, next: i + 1 });
            }
            Trait::Body { close, .. } if i == *close => self.marked_trait = Trait::Search,
            Trait::Body { close, next } if i >= *next => match token.k {
                K::P(b'{' | b'(' | b'[') => *next = v.closing(i).map_or(*close, |end| end + 1),
                K::Ident if token.word() == W_FN => {
                    let mut trait_sink = Sink { refused: sink.refused, cands, template: Template::QueryOption, alloc: sink.alloc };
                    fact(v, i, &mut trait_sink);
                }
                K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
            },
            Trait::Search | Trait::Header | Trait::Body { .. } | Trait::Unclosed => {}
        }
    }
}

/// The attributes before the item whose keyword (or hole) is at `at` hold `#[blaze::query]`:
/// walked back over the item's qualifiers (`pub`, `pub(..)`, `unsafe`, `auto`) and its whole
/// `#[..]` attributes. What the engine's `hole` reads to set [`crate::Scope::query`] on a
/// marked trait's children, and this rule on a trait in the unit.
pub(crate) fn marks_query(v: &View<'_, '_>, at: usize) -> bool {
    let mut j = at;
    // Bounded: each turn moves `j` back over one qualifier or one attribute.
    loop {
        let Some(prev) = j.checked_sub(1) else { return false };
        match v.kind(prev) {
            Some(K::Ident) if matches!(v.str_at(prev), "pub" | "unsafe" | "auto") => j = prev,
            Some(K::P(b')')) => {
                // `pub(crate)`, `pub(in path)`.
                let Some(open) = v.opening(prev) else { return false };
                if !open.checked_sub(1).is_some_and(|p| v.is_ident(p, "pub")) {
                    return false;
                }
                j = open;
            }
            Some(K::P(b']')) => {
                let Some(open) = v.opening(prev) else { return false };
                let Some(hash) = open.checked_sub(1).filter(|&h| v.punct(h, b'#')) else { return false };
                if is_query_attr(v, open, prev) {
                    return true;
                }
                j = hash;
            }
            Some(K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other)
            | None => return false,
        }
    }
}

/// `[blaze::query]` from `open` to `close`.
fn is_query_attr(v: &View<'_, '_>, open: usize, close: usize) -> bool {
    close == open + 5 && v.is_ident(open + 1, "blaze") && v.colons(open + 2) && v.is_ident(open + 4, "query")
}

/// The fn whose keyword is at `f`: its return type, reported by its shape.
fn fact(v: &View<'_, '_>, f: usize, sink: &mut Sink<'_, '_>) {
    let Some((from, to)) = return_type(v, f) else { return };
    let Some(kind) = shape(v, from, to) else { return };
    sink.report(v.span(from, to), kind);
}

/// The tokens `from..=to` of the return type of the fn at `f` (`fn name<..>(..) -> T`), up to
/// its body, semicolon, effects, contracts or where clause.
fn return_type(v: &View<'_, '_>, f: usize) -> Option<(usize, usize)> {
    let mut j = f + 2;
    if v.punct(j, b'<') {
        j = crate::rules::scope_track::matching_angle_close(v, j)? + 1;
    }
    if !v.punct(j, b'(') {
        return None;
    }
    let after = v.closing(j)? + 1;
    if !v.pair(after, b'-', b'>') {
        return None;
    }
    let from = after + 2;
    let mut angle = 0usize;
    let mut k = from;
    // Bounded: at most `MOST_RETURN` tokens.
    while k < v.len() && k - from < MOST_RETURN {
        match v.kind(k) {
            Some(K::P(b'<')) => angle += 1,
            // A `->` inside (`Option<Box<dyn Fn() -> u8>>`) closes nothing.
            Some(K::P(b'>')) if !(v.punct(k - 1, b'-') && v.touching(k - 1)) => angle = angle.saturating_sub(1),
            Some(K::P(b'(' | b'[')) => {
                k = v.closing(k)? + 1;
                continue;
            }
            Some(K::P(b'{' | b';') | K::Hole) if angle == 0 => break,
            Some(K::Ident) if angle == 0 && k > from && !v.colons(k - 2)
                && matches!(v.ident(k), Some("where" | "using" | "requires" | "ensures" | "decreases" | "expect")) => break,
            Some(K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other)
            | None => {}
        }
        k += 1;
    }
    let to = k.checked_sub(1)?;
    (to >= from).then_some((from, to))
}

/// The kind of the type `from..=to`, if it is one this rule reports.
fn shape(v: &View<'_, '_>, from: usize, to: usize) -> Option<u8> {
    if from == to && v.is_ident(from, "bool") {
        return Some(BOOL);
    }
    let (head, open) = path_head(v, from)?;
    match head {
        "Option" => Some(OPTION),
        "Result" => {
            let first = open + 1;
            if v.is_ident(first, "bool") && (v.punct(first + 1, b',') || v.punct(first + 1, b'>')) {
                return Some(RESULT_BOOL);
            }
            (path_head(v, first)?.0 == "Option").then_some(RESULT_OPTION)
        }
        _ => None,
    }
}

/// The last segment of the path at `at` (`core::option::Option`), when generic arguments
/// follow it, and the index of their `<`.
fn path_head<'u>(v: &View<'u, '_>, at: usize) -> Option<(&'u str, usize)> {
    let mut j = at;
    if v.colons(j) {
        j += 2;
    }
    // Bounded: each turn moves `j` past one segment.
    loop {
        let word = v.ident(j)?;
        if v.colons(j + 1) {
            j += 3;
            continue;
        }
        return v.punct(j + 1, b'<').then_some((word, j + 1));
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::{FILE, found, kinds, none};
    use crate::{Rule, Template};

    const R: Rule = Rule::QueryOption;

    #[test]
    fn names_and_registration() {
        assert_eq!(R.name(), "query-option");
        assert_eq!(Rule::from_lint("query_option"), Some(R));
        assert_eq!(Template::QueryOption.rule(), R);
    }

    /// Each kind fires in a marked trait; the same trait unmarked is the control (removing
    /// `marks_query`'s `is_query_attr` arm flips both).
    #[test]
    fn each_kind_in_a_marked_trait_and_the_unmarked_control() {
        let marked = "#[blaze::query]\npub trait Facts {\n    fn impl_of(&self, k: Key) -> Option<Key>;\n    fn is_auto(&self, k: Key) -> bool;\n    fn read(&self, k: Key) -> Result<Option<&[u8]>, Unread>;\n    fn has(&self, k: Key) -> Result<bool, Unread>;\n    fn answer(&self, k: Key) -> Result<Answer<Key, Need>, Unread>;\n}";
        assert_eq!(
            found(R, marked, FILE),
            [("option", "Option<Key>"), ("bool", "bool"), ("result-option", "Result<Option<&[u8]>, Unread>"), ("result-bool", "Result<bool, Unread>")]
        );
        none(R, &[&marked["#[blaze::query]\n".len()..]]);
    }

    /// The answer type, a provided body, generics with `->` inside, `where`, and a fn nested in
    /// a body are read right; a path to `Option` is still `Option`.
    #[test]
    fn signatures_read_right() {
        let facts = "#[blaze::reflect] #[blaze::query] trait Facts {
            fn has(&self) -> bool using alloc: Alloc<'_>;
            fn get(&self) -> Option<Key> requires valid(self);
            comptime fn ty(&self) -> type;
            fn ok(&self) -> bool ensures ready(self);
        }";
        assert_eq!(found(R, facts, FILE.in_blaze_edition()), [
            ("bool", "bool"), ("option", "Option<Key>"), ("bool", "bool"),
        ]);
        none(
            R,
            &[
                "#[blaze::query]\ntrait F {\n    fn a(&self) -> Answer<u8, Need>;\n    fn b<G: Fn() -> bool>(&self, g: G) -> Result<Answer<(), Need>, E> where G: Copy { fn inner() -> bool { true } todo!() }\n    fn c(&self);\n}",
                // Not a query trait: another attribute.
                "#[blaze::sans_io]\ntrait F { fn a(&self) -> Option<u8>; }",
            ],
        );
        assert_eq!(kinds(R, "#[blaze::query]\npub(crate) trait F { fn a(&self) -> core::option::Option<u8>; }"), ["option"]);
        assert_eq!(kinds(R, "#[blaze::query]\n#[doc = \"x\"]\npub unsafe trait F { fn a<T>(&self) -> bool where T: Copy; }"), ["bool"]);
    }

    /// A marked trait whose fns are holes gives each `Scope::query` (and so a key apart), and
    /// the fn's own unit is read from it; the same trait unmarked gives none (the control).
    #[test]
    fn the_trait_mark_reaches_its_fns_through_the_scope() {
        use crate::{Findings, RuleSet, Span, Unit, lint};
        let children = |text: &str| {
            let alloc = blaze_own::testing::heap().alloc();
            let mut out = Findings::new_in(alloc);
            let method = "fn a(&self) -> bool;";
            let Some(at) = text.find(method) else { panic!("missing {method} in {text}") };
            let (Ok(first), Ok(end)) = (u32::try_from(at), u32::try_from(at + method.len())) else {
                panic!("method span exceeds u32 in {text}");
            };
            let holes = [Span::new(first, end)];
            let unit = Unit { text, holes: &holes, scope: FILE };
            match lint(&RuleSet::only(&[R]), &unit, alloc, &mut out) {
                Ok(linted) => crate::rules::tests::Rows::from_iter(linted.children.iter().map(|child| child.query)),
                Err(error) => panic!("lint refused {text:?}: {error:?}"),
            }
        };
        assert_eq!(children("#[blaze::query]\npub trait F {\n    fn a(&self) -> bool;\n}"), [true]);
        assert_eq!(children("pub trait F {\n    fn a(&self) -> bool;\n}"), [false]);
        let marked = crate::Scope { query: true, ..FILE };
        assert_ne!(marked.key(), FILE.key());
        assert_eq!(found(R, "fn a(&self) -> bool;", marked), [("bool", "bool")]);
        assert!(found(R, "fn a(&self) -> bool;", FILE).is_empty());
    }

    /// Test code is held too (`exempt: TestBits::NONE`): a query trait in a test is still one.
    #[test]
    fn test_code_is_not_exempt() {
        assert_eq!(kinds(R, "#[cfg(test)]\nmod t {\n#[blaze::query]\ntrait F { fn a(&self) -> bool; }\n}"), ["bool"]);
    }
}
