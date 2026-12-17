//! `blaze::freestanding_bound` (docs/plan/design/bounds-have-parents.md): a memory or time
//! bound that stands alone, sized by nobody's budget.
//!
//! - `root-constructor`: a root allocator made outside the places a root belongs (the program's
//!   entry, the scheduler's task frames, tests): `Frame::with_reserve(..)`, `Frame::new(..)`
//!   with a `Tag` among its arguments, `SharedBump::new(..)`, `Root::new(..)` with `RootOpts` or
//!   a `Tag` among its arguments. Anywhere else a bound is a share of its parent's:
//!   `frame.child(ChildOpts { name, share }, tag)` (blaze-mem bound.rs). Not reported in a bin's
//!   root (the entry) or a file marked `#![blaze::bound_root = "<why>"]` (the scheduler).
//! - `literal-reservation`: the bytes of such a constructor written as a literal expression
//!   (`1 << 30`, `64 * 1024 * 1024`), wherever it is: a bound says what it is derived from, so
//!   it is a named constant whose doc says so, or a share.
//! - `underived-bound`: `const <NAME>: usize = ..;` whose name says it is a bound (ends
//!   `FRAME`, `RESERVE`, `SCRATCH`, `ARENA`, `BOUND`) with no doc comment containing
//!   `derived` (its derivation: from which measured size, which parent, which other bound).
//! - `literal-wait`: a `Duration::from_secs(<int>)` / `from_millis` / `from_micros` /
//!   `from_nanos` written straight into a wait (`sleep`, `wait`, `wait_timeout`, `timeout`,
//!   `recv_timeout`, `park_timeout`): a wait takes a `Deadline` from its `Cx` (`cx.deadline()`,
//!   bstd cx.rs), whose bound its caller chose.
//!
//! Read from tokens: what a `use` renamed is missed (`use blaze_mem::Frame as F`), and the doc
//! comment of `underived-bound` is the text between the item's first token and the token
//! before it (comments are not tokens). Test code is not read.
//!
//! Denied in blaze-mem and blaze-own (no site left in either but their own root
//! constructors' definitions); every other crate falls by the ratchet
//! (`tools/ratchets/freestanding-bound.txt`, per-crate counts, only falling).

use crate::engine::K;
use crate::rules::{Kind, Module, Sink, View};
use crate::sequences::{W_CONST, W_FN, W_FRAME, W_ROOT, W_SHARED_BUMP, W_WAIT, word};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::FreestandingBound,
    template: Template::FreestandingBound,
    name: "freestanding-bound",
    lint: "freestanding_bound",
    version: 2,
    exempt: TestBits::ANY,
    kinds: &[
        Kind { name: "root-constructor", message: "a root allocator outside the entry, the scheduler and tests: make it a share of its parent's, `frame.child(ChildOpts { name, share }, tag)` (blaze-mem bound.rs), or mark the file `#![blaze::bound_root = \"<why>\"]` if it is the scheduler" },
        Kind { name: "literal-reservation", message: "a bound written as a literal: name it in a constant whose doc says what it is derived from, or take a share of the parent's (`Share::Fraction`, `Share::Rest`)" },
        Kind { name: "underived-bound", message: "a bound whose doc does not say what it is `derived` from (the measured size, the parent or the other bound it follows)" },
        Kind { name: "literal-wait", message: "a wait bounded by a literal `Duration`: take the `Deadline` its `Cx` carries (`cx.deadline()`), whose bound the caller chose" },
    ],
};

const ROOT_CONSTRUCTOR: u8 = 0;
const LITERAL_RESERVATION: u8 = 1;
const UNDERIVED_BOUND: u8 = 2;
const LITERAL_WAIT: u8 = 3;

/// The last words of a constant's name that say it is a bound.
const BOUND_NAMES: [&str; 5] = ["FRAME", "RESERVE", "SCRATCH", "ARENA", "BOUND"];

/// The calls a literal `Duration` must not bound.
const WAITS: [u16; 6] = [word("sleep"), W_WAIT, word("wait_timeout"), word("timeout"), word("recv_timeout"), word("park_timeout")];
const DURATION: u16 = word("Duration");

/// `Duration`'s constructors from a count.
const DURATIONS: [&str; 4] = ["from_secs", "from_millis", "from_micros", "from_nanos"];

/// Sized constructors and `const` bounds. Unsized constructors are decided at their close.
#[inline]
pub(crate) fn check_word(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize, word_id: u16, root_allowed: bool) {
    match word_id {
        W_FRAME => sized_constructor(view, sink, i, "with_reserve", root_allowed),
        W_SHARED_BUMP => sized_constructor(view, sink, i, "new", root_allowed),
        W_CONST => bound_const(view, sink, i),
        _ => {}
    }
}

pub(crate) struct Stream {
    open_waits: usize,
    last_tag: usize,
    last_opts: usize,
}

impl Stream {
    pub(crate) const fn new() -> Self {
        Self { open_waits: 0, last_tag: 0, last_opts: 0 }
    }

    /// Each duration has a single diagnostic site even under many nested waits.
    /// At a constructor close the most recent Tag or RootOpts determines membership
    /// in its arguments, including nested expressions, without rescanning the span.
    pub(crate) fn token(&mut self, view: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize) {
        let Some(token) = view.tok(i) else { return };
        match token.k {
            K::P(b'(') if wait_opener(view, i) && view.closing(i).is_some() => self.open_waits += 1,
            K::P(b')') => {
                let Some(open) = view.opening(i) else { return };
                if self.open_waits != 0 && wait_opener(view, open) {
                    self.open_waits -= 1;
                }
                let Some(start) = open.checked_sub(4) else { return };
                if !view.colons(start + 1) || !view.is_ident(start + 3, "new")
                    || view.scope.bin_root || view.scope.marks.has(super::BOUND_ROOT)
                {
                    return;
                }
                let owner = view.tok(start).filter(|t| t.k == K::Ident).map(|t| t.word());
                if (owner == Some(W_FRAME) && self.last_tag > open)
                    || (owner == Some(W_ROOT) && self.last_tag.max(self.last_opts) > open)
                {
                    sink.report(view.span(start, i), ROOT_CONSTRUCTOR);
                }
            }
            K::Ident if token.word() == DURATION && literal_duration(view, i) => {
                if self.open_waits != 0 || piped_wait(view, i + 6) {
                    sink.report(view.span(i, i + 6), LITERAL_WAIT);
                }
            }
            K::Ident if view.is_ident(i, "Tag") => self.last_tag = i,
            K::Ident if view.is_ident(i, "RootOpts") => self.last_opts = i,
            K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
        }
    }
}

fn wait_opener(view: &View<'_, '_>, open: usize) -> bool {
    let Some(name) = open.checked_sub(1) else { return false };
    view.tok(name).is_some_and(|token| WAITS.contains(&token.word()))
        && !name.checked_sub(1).and_then(|at| view.tok(at)).is_some_and(|token| token.word() == W_FN)
}

fn literal_duration(view: &View<'_, '_>, i: usize) -> bool {
    view.colons(i + 1)
        && view.ident(i + 3).is_some_and(|ctor| DURATIONS.contains(&ctor))
        && view.punct(i + 4, b'(')
        && view.kind(i + 5) == Some(K::Int)
        && view.punct(i + 6, b')')
}

fn piped_wait(view: &View<'_, '_>, last: usize) -> bool {
    if !view.pair(last + 1, b'|', b'>') || !view.direct_pipe_input(last) {
        return false;
    }
    let mut at = last + 3;
    if view.colons(at) {
        at += 2;
    }
    while view.path_ident(at).is_some() && view.colons(at + 1) && view.path_ident(at + 3).is_some() {
        at += 3;
    }
    view.tok(at).is_some_and(|t| WAITS.contains(&t.word())) && crate::loop_tokens::terminal_target(view, at)
}

fn sized_constructor(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize, name: &str, root_allowed: bool) {
    let open = i + 4;
    if !view.colons(i + 1) || !view.is_ident(i + 3, name) || !view.punct(open, b'(') {
        return;
    }
    let Some(close) = view.closing(open) else { return };
    if !root_allowed {
        sink.report(view.span(i, close), ROOT_CONSTRUCTOR);
    }
    if let Some(end) = literal_arg(view, open + 1, close) {
        sink.report(view.span(open + 1, end), LITERAL_RESERVATION);
    }
}

/// The last token of the first argument from `from` when it is a literal expression: integers
/// joined by `<<`, `*`, `+`, `-` and parentheses, at least one integer.
fn literal_arg(view: &View<'_, '_>, from: usize, close: usize) -> Option<usize> {
    let mut j = from;
    let mut ints = 0usize;
    let mut depth = 0usize;
    // Bounded: each turn moves `j` forward, to `close` at most.
    while j < close {
        match view.kind(j)? {
            K::Int => ints += 1,
            K::P(b'<' | b'*' | b'+' | b'-') => {}
            K::P(b'(') => depth += 1,
            K::P(b')') => depth = depth.checked_sub(1)?,
            K::P(b',') if depth == 0 => break,
            K::Ident | K::Raw | K::Life | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => return None,
        }
        j += 1;
    }
    (ints > 0 && j > from).then_some(j - 1)
}

fn bound_const(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize) {
    // `const NAME : usize =`, never `const fn` nor `const _`.
    let Some(name) = view.ident(i + 1) else { return };
    if !(view.punct(i + 2, b':') && view.is_ident(i + 3, "usize") && view.punct(i + 4, b'=')) {
        return;
    }
    if !BOUND_NAMES.iter().any(|end| name.ends_with(end)) {
        return;
    }
    if doc_before(view, item_start(view, i)).contains("derived") {
        return;
    }
    sink.report(view.span(i, i + 1), UNDERIVED_BOUND);
}

/// The first token of the item whose `const` is at `at`: back over its visibility
/// (`pub`, `pub(crate)`, `pub(in path)`) and its attributes (`#[..]`).
fn item_start(view: &View<'_, '_>, at: usize) -> usize {
    let mut start = at;
    // Bounded: each turn moves `start` back by at least one token.
    loop {
        let Some(before) = start.checked_sub(1) else { return start };
        if view.is_ident(before, "pub") {
            start = before;
        } else if view.punct(before, b')') && view.opening(before).is_some_and(|open| open > 0 && view.is_ident(open - 1, "pub")) {
            start = view.opening(before).map_or(before, |open| open - 1);
        } else if view.punct(before, b']') {
            let Some(open) = view.opening(before) else { return start };
            if open == 0 || !view.punct(open - 1, b'#') {
                return start;
            }
            start = open - 1;
        } else {
            return start;
        }
    }
}

/// The text between token `at` and the token before it (or the unit's start): where a doc
/// comment of the item at `at` is.
fn doc_before<'u>(view: &View<'u, '_>, at: usize) -> &'u str {
    let to = view.tok(at).map_or(view.text.len(), |t| crate::index(t.start));
    let from = at.checked_sub(1).and_then(|before| view.tok(before)).map_or(0, |t| crate::index(t.end));
    view.text.get(from..to).unwrap_or("")
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, found, none};
    use crate::{Rule, Scope, TestBits};

    const R: Rule = Rule::FreestandingBound;

    #[test]
    fn a_root_outside_its_places_is_reported_with_its_literal() {
        assert_eq!(
            found(R, "fn f() { let s = Frame::with_reserve(1 << 30, Tag::Infer); }", FILE),
            [("root-constructor", "Frame::with_reserve(1 << 30, Tag::Infer)"), ("literal-reservation", "1 << 30")],
        );
        assert_eq!(found(R, "fn f() { let s = blaze_mem::Frame::new(Tag::Other); }", FILE), [("root-constructor", "Frame::new(Tag::Other)")]);
        assert_eq!(found(R, "fn f() { let r = Root::new(RootOpts::TEST_ARENA); }", FILE), [("root-constructor", "Root::new(RootOpts::TEST_ARENA)")]);
        assert_eq!(
            found(R, "fn f() { let b = SharedBump::new(PAR_ARENA, Tag::Nameres); }", FILE),
            [("root-constructor", "SharedBump::new(PAR_ARENA, Tag::Nameres)")],
        );
        // The literal is reported in a bin's root too: the entry may make a root, never an
        // underived one (take `bin_root` out of `root_allowed` and the first kind is back).
        assert_eq!(
            found(R, "fn main() { let f = Frame::with_reserve(64 * 1024 * 1024, Tag::Other); }", Scope::file(TestBits::NONE, true, false)),
            [("literal-reservation", "64 * 1024 * 1024")],
        );
        // Test code is not read: `exempt: TestBits::ANY` (set NONE and this flips).
        assert!(found(R, "fn f() { let s = Frame::with_reserve(1 << 30, Tag::Infer); }", Scope::file(TestBits::ATTR, false, false)).is_empty());
    }

    #[test]
    fn a_bound_says_what_it_is_derived_from() {
        assert_eq!(found(R, "/// Big enough.\npub(crate) const SCOPE_FRAME: usize = 4 << 30;", FILE), [("underived-bound", "const SCOPE_FRAME")]);
        assert_eq!(found(R, "#[allow(dead_code)]\nconst CALL_SCRATCH: usize = 1 << 30;", FILE), [("underived-bound", "const CALL_SCRATCH")]);
        none(R, &[
            "/// Derived from the recorder's cap: derived, measured at 150 MB.\npub(crate) const BODY_SCRATCH: usize = 1 << 30;",
            "/// derived from the task frame's.\n#[allow(dead_code)]\npub const SIDE_ARENA: usize = 256 << 20;",
            // Not a bound by its name, not a `usize`, not a const item.
            "const MOST_READS: usize = 1 << 20;",
            "const ROUND_FRAME: u32 = 4;",
            "const fn frame() -> usize { 1 }",
        ]);
    }

    #[test]
    fn a_wait_takes_a_deadline_not_a_literal() {
        assert_eq!(found(R, "fn f() { std::thread::sleep(Duration::from_millis(50)); }", FILE), [("literal-wait", "Duration::from_millis(50)")]);
        assert_eq!(found(R, "fn f() { rx.recv_timeout(core::time::Duration::from_secs(5)); }", FILE), [("literal-wait", "Duration::from_secs(5)")]);
        assert_eq!(
            found(R, "fn f() { wait(timeout(Duration::from_secs(5))); }", FILE),
            [("literal-wait", "Duration::from_secs(5)")],
        );
        assert_eq!(
            found(R, "fn f() { Duration::from_secs(5) |> std::thread::sleep; }", FILE.in_blaze_edition()),
            [("literal-wait", "Duration::from_secs(5)")],
        );
        none(R, &[
            "fn f(cx: &Cx) { clock.sleep_until(cx, cx.deadline().at); }",
            "fn f(wait: Duration) { rx.recv_timeout(wait); }",
            "fn sleep(d: Duration) {}",
            "fn f() { Duration::from_secs(5) |> log; deadline |> sleep; }",
            "fn f() { Duration::from_secs(5) |> sleep!(); }",
            "const TICK: Duration = Duration::from_millis(50);",
        ]);
    }

    #[test]
    fn nested_waits_report_each_literal_once() {
        let mut src = blaze_own::FixedString::<16384>::new();
        assert!(src.try_push_str("fn f() { ").is_ok());
        for _ in 0..2048 {
            assert!(src.try_push_str("wait(").is_ok());
        }
        assert!(src.try_push_str("Duration::from_secs(3), Duration::from_secs(4)").is_ok());
        for _ in 0..2048 {
            assert!(src.try_push_str(")").is_ok());
        }
        assert!(src.try_push_str("; }").is_ok());
        assert_eq!(found(R, src.as_str(), FILE), [
            ("literal-wait", "Duration::from_secs(3)"),
            ("literal-wait", "Duration::from_secs(4)"),
        ]);
    }

    #[test]
    fn shares_and_other_frames_are_not_roots() {
        none(R, &[
            "fn f(frame: &Frame) { let c = frame.child(ChildOpts { name: \"x\", share: Share::Rest }, Tag::Infer); }",
            "fn f() { let h = HeadFrame::new(Tag::Infer); }",
            "fn f() { let s = StackFrame::new(1, 2); }",
            "fn f() { let r = Root::new(path); }",
            "fn f() { log(Tag::Other, RootOpts::X); Frame::new(Root::new(path)); }",
            "fn f() { let f = Frame::new(bytes, at); }",
        ]);
    }
}
