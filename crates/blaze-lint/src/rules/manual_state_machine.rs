#![blaze::spelling_table = "state enum and self.state match spellings checked by manual-state-machine"]
//! `manual-state-machine` (`blaze::manual_state_machine`, deny-by-default): denies hand-rolled
//! `enum *State` protocol enums and `match (self.state, ...)` / `match self.state` loops inside
//! `#![blaze::sans_io]` crates, pointing to Blaze's verified `machine` + `terminal state` syntax.
//!
//! Strictly item-local (`whole == split`), `#![no_std]`, `#![forbid(unsafe_code)]`, zero `as` casts.

use crate::rules::scope_track::is_locally_allowed;
use crate::rules::{Kind, Module, Sink, View};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::ManualStateMachine,
    template: Template::ManualStateMachine,
    name: "manual-state-machine",
    lint: "manual_state_machine",
    version: 2,
    exempt: TestBits::ANY,
    kinds: &[
        Kind {
            name: "manual-state-enum",
            message: "hand-rolled `enum *State` protocol state machine in a `#![blaze::sans_io]` \
                      crate: declare a compiler-verified `machine Name { state ...; terminal \
                      state ...; }` item so dead states, handle leaks, and liveness are checked \
                      at compile time",
        },
        Kind {
            name: "manual-state-match",
            message: "hand-rolled `match (self.state, ...)` transition loop in a \
                      `#![blaze::sans_io]` crate: use `machine` + `terminal state` instead so \
                      absorbing states and transitions are statically verified",
        },
    ],
};

const MANUAL_STATE_ENUM: u8 = 0;
const MANUAL_STATE_MATCH: u8 = 1;

pub(crate) fn check_at(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize, skip_until: &mut usize) {
    let Some(tok) = view.tok(i) else { return };
    if i < *skip_until || !view.scope.sans_io || tok.in_attr() || tok.after_colons() {
        return;
    }
    if !tok.after_dot() && view.is_ident(i, "enum")
        && view.ident(i + 1).is_some_and(is_state_enum_name)
        && !is_locally_allowed(view, i, "manual_state_machine")
    {
        sink.report(view.span(i, i + 1), MANUAL_STATE_ENUM);
    } else if view.is_ident(i, "match") {
        let (start, end) = if let Some(last) = view.match_receiver_end(i) {
            let Some(start) = postfix_state_start(view, last) else { return };
            if !tok.after_dot() && !view.direct_pipe_input(last) { return; }
            (start, i)
        } else if tok.after_dot() {
            return;
        } else {
            let Some(end) = match_self_state_scrutinee(view, i) else { return };
            (i, end)
        };
        if is_locally_allowed(view, i, "manual_state_machine") {
            return;
        }
        sink.report(view.span(start, end), MANUAL_STATE_MATCH);
        *skip_until = end + 1;
    }
}

/// `self.state.match` or `(self.state, event).match`. Call arguments are not a tuple receiver.
fn postfix_state_start(view: &View<'_, '_>, last: usize) -> Option<usize> {
    if !view.punct(last, b')') {
        let start = last.checked_sub(2)?;
        return is_self_dot_state(view, start, last + 1).then_some(start);
    }
    let open = view.opening(last)?;
    if !view.grouping_paren(open) {
        return None;
    }
    is_state_tuple(view, open, last).then_some(open)
}

fn is_state_tuple(view: &View<'_, '_>, open: usize, close: usize) -> bool {
    let inner = skip_ref_prefix(view, open + 1, close);
    is_self_dot_state(view, inner, close)
        && (inner + 3 == close || view.punct(inner + 3, b','))
}

#[inline]
fn is_state_enum_name(name: &str) -> bool {
    name.len() > "State".len() && name.ends_with("State")
}

/// Matches `match self.state {` or `match (self.state, ...) {` (with optional `&` / `&mut` /
/// `&uniq` prefix before `self.state`). Returns the end token index of the scrutinee.
fn match_self_state_scrutinee(view: &View<'_, '_>, match_idx: usize) -> Option<usize> {
    let cur = match_idx + 1;
    if view.punct(cur, b'(') {
        let close = view.closing(cur)?;
        return (view.punct(close + 1, b'{') && is_state_tuple(view, cur, close)).then_some(close);
    }
    let inner = skip_ref_prefix(view, cur, view.len());
    (is_self_dot_state(view, inner, view.len()) && view.punct(inner + 3, b'{')).then_some(inner + 2)
}

fn skip_ref_prefix(view: &View<'_, '_>, mut idx: usize, limit: usize) -> usize {
    if idx < limit && view.punct(idx, b'&') {
        idx += 1;
        if idx < limit && matches!(view.ident(idx), Some("mut" | "uniq")) {
            idx += 1;
        }
    }
    idx
}

#[inline]
fn is_self_dot_state(view: &View<'_, '_>, idx: usize, limit: usize) -> bool {
    idx + 2 < limit
        && view.is_ident(idx, "self")
        && view.punct(idx + 1, b'.')
        && view.is_ident(idx + 2, "state")
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, found};
    use crate::{Level, RootMarks, Rule, Scope, Step, Template, TestBits};

    const R: Rule = Rule::ManualStateMachine;

    fn sans_io_scope() -> Scope {
        RootMarks::read("#![blaze::sans_io]\n").scope(Scope::file(TestBits::NONE, false, false))
    }

    #[test]
    fn postfix_matches_require_the_state_receiver() {
        let scope = sans_io_scope().in_blaze_edition();
        for (src, span) in [
            ("fn step(self) { self.state.match { _ => {} } }", "self.state.match"),
            ("fn step(self) { self.state |> match { _ => {} } }", "self.state |> match"),
            ("fn step(self) { match self.state.match { _ => 1 } { _ => {} } }", "self.state.match"),
            ("fn step(self) { (self.state, ev).match { _ => {} } }", "(self.state, ev).match"),
        ] {
            assert_eq!(found(R, src, scope), [("manual-state-match", span)]);
        }
        for src in [
            "fn step(self) { other.state.match { _ => {} } }",
            "fn step(self) { old == self.state |> match { _ => {} } }",
            "fn step(self) { match self.state.tag() { _ => {} } }",
            "fn step(self) { next(self.state, ev).match { _ => {} } }",
            "fn step(self) { (self.state.tag(), ev).match { _ => {} } }",
            "fn step(self) { self.state.r#match() }",
            "fn step(self) { self.state.match() }",
        ] {
            assert!(found(R, src, scope).is_empty());
        }
    }

    #[test]
    fn registration_is_deny_by_default() {
        assert!(R.name() == "manual-state-machine");
        assert!(R.lint() == Some("manual_state_machine"));
        assert!(Template::ManualStateMachine.rule() == R);
        for step in [Step::Rust, Step::Suggest, Step::Edition, Step::Strict] {
            assert!(step.levels().of(R) == Level::Error);
        }
    }

    #[test]
    fn denies_manual_state_enum_and_match_in_sans_io() {
        let sio = sans_io_scope();
        assert!(
            found(R, "enum ConnState { Idle, Open, Closed }", sio)
                == [("manual-state-enum", "enum ConnState")]
        );
        assert!(
            found(
                R,
                "impl Conn { fn step(&mut self, ev: Ev) { match (self.state, ev) { _ => {} } } }",
                sio,
            ) == [("manual-state-match", "match (self.state, ev)")]
        );
        assert!(
            found(
                R,
                "impl Conn { fn step(&mut self) { match self.state { _ => {} } } }",
                sio,
            ) == [("manual-state-match", "match self.state")]
        );

        // Plain non-sans-IO crates and allowed items are not flagged.
        assert!(found(R, "enum ConnState { Idle, Open }", FILE).is_empty());
        assert!(
            found(R, "#[allow(blaze::manual_state_machine)]\nenum ConnState { Idle, Open }", sio)
                .is_empty()
        );
    }
}
