//! The answer's guarantees, each with a planted misuse or a control. The ones the compiler holds
//! (no `?` of an answer into an `Option` or a `bool` fn, no `match` on its variants) are not
//! tests: they are the absence of the impl and the privacy of `Form`, named in lib.rs.

use super::*;

/// What to make, in a test's words: a record's number.
type Q = u32;

/// A driver's stop reason: the need in a variant of its own, as blaze-borrow's `Refused::Unmade`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Stop {
    Unmade(Q),
    Failed,
}

impl From<Needed<Q>> for Stop {
    fn from(n: Needed<Q>) -> Stop {
        Stop::Unmade(n.hand_up())
    }
}

/// A caller reading an answer the short way: `?`.
fn read(answer: Answer<&'static str, Q>) -> Result<Option<&'static str>, Stop> {
    Ok(answer?)
}

/// A query that can fail, read the short way: `??`.
fn read_fallible(answer: Result<Answer<&'static str, Q>, Stop>) -> Result<Option<&'static str>, Stop> {
    Ok(answer??)
}

/// `?` gives have and absent as an `Option`, and sends a need up unchanged. Control: the same
/// three through `read`, which tells them apart; removing `Form::Need(n) =>
/// ControlFlow::Break(Err(n))` from `branch` cannot compile (the match is exhaustive), and
/// turning it into `Continue(None)` (the old "not read is absent") flips the third assert.
#[test]
fn question_mark_passes_the_need_up() {
    assert!(read(Answer::have("clause")) == Ok(Some("clause")));
    assert!(read(Answer::absent()) == Ok(None), "absent is a true None");
    assert!(read(Answer::need(7)) == Err(Stop::Unmade(7)), "PLANTED: a need read as absent would be Ok(None)");
}

/// The error leaves through the first `?`, the need through the second; neither becomes the
/// other. Control: an `Err` and a need give different stops.
#[test]
fn error_and_need_leave_by_their_own_channels() {
    assert!(read_fallible(Err(Stop::Failed)) == Err(Stop::Failed));
    assert!(read_fallible(Ok(Answer::need(3))) == Err(Stop::Unmade(3)));
    assert!(read_fallible(Ok(Answer::absent())) == Ok(None));
}

/// A query that asks a query passes the inner need up as its own answer's need.
#[test]
fn a_query_over_a_query_keeps_the_need() {
    fn outer(inner: Answer<u8, Q>) -> Answer<u16, Q> {
        let Some(byte) = inner? else { return Answer::absent() };
        Answer::have(u16::from(byte) * 2)
    }
    assert!(read(outer(Answer::have(4)).map(|_| "eight")) == Ok(Some("eight")));
    assert!(read(outer(Answer::absent()).map(|_| "none")) == Ok(None));
    assert!(read(outer(Answer::need(9)).map(|_| "unreached")) == Err(Stop::Unmade(9)));
}

#[test]
fn and_then_only_asks_again_for_a_fact() {
    let mut calls = 0;
    let mut ask = |key: Q| {
        calls += 1;
        Answer::need(key + 1)
    };
    assert!(read(Answer::have(5).and_then(&mut ask)) == Err(Stop::Unmade(6)));
    assert!(read(Answer::absent().and_then(&mut ask)) == Ok(None));
    assert!(read(Answer::need(5).and_then(&mut ask)) == Err(Stop::Unmade(5)));
    assert_eq!(calls, 1);
}

/// `require`: absence is the caller's error, the need stays a need. Control: have is the value.
#[test]
fn require_makes_absence_an_error_and_keeps_the_need() {
    fn must(answer: Answer<u8, Q>) -> Result<u8, Stop> {
        let Ok(made) = answer.require("the trait's clauses") else { return Err(Stop::Failed) };
        Ok(made?)
    }
    assert!(must(Answer::have(5)) == Ok(5));
    assert!(must(Answer::absent()) == Err(Stop::Failed), "absent is Missing");
    assert!(must(Answer::need(2)) == Err(Stop::Unmade(2)), "PLANTED: a need read as Missing would be Failed");
    match Answer::<u8, Q>::absent().require("what") {
        Err(Missing { what }) => assert!(what == "what", "the error names what was required"),
        Ok(_) => panic!("absent was not Missing"),
    }
}

/// A proof that records 1 and 2 are made.
struct Made12;

impl Covers<Q> for Made12 {
    fn covers(&self, need: &Q) -> bool {
        matches!(*need, 1 | 2)
    }
}

/// `have_or_absent` with a proof: have and absent are the fact; a need is a typed gap, never
/// an absence. Control: a need the proof covers is `Contradicted`, one it does not `Uncovered`.
#[test]
fn a_proof_turns_a_need_into_a_gap_never_an_absence() {
    assert!(matches!(Answer::<u8, Q>::have(1).have_or_absent(&Made12), Ok(Some(1))));
    assert!(matches!(Answer::<u8, Q>::absent().have_or_absent(&Made12), Ok(None)));
    assert!(matches!(Answer::<u8, Q>::need(2).have_or_absent(&Made12), Err(GateGap::Contradicted(2))));
    assert!(matches!(Answer::<u8, Q>::need(5).have_or_absent(&Made12), Err(GateGap::Uncovered(5))), "PLANTED: Ok(None) would read the need as absent");
}

/// `zip`: both have, or the first need, or absent. Control: a need beside an absence is the need
/// (an absence beside a record not made is not known to be an absence).
#[test]
fn zip_keeps_the_first_need_over_an_absence() {
    let have = |n: u8| Answer::<u8, Q>::have(n);
    let absent = || Answer::<u8, Q>::absent();
    let need = |q| Answer::<u8, Q>::need(q);
    assert!(read(have(1).zip(have(2)).map(|_| "both")) == Ok(Some("both")));
    assert!(read(have(1).zip(absent()).map(|_| "x")) == Ok(None));
    assert!(read(absent().zip(have(2)).map(|_| "x")) == Ok(None));
    assert!(read(absent().zip(absent()).map(|_| "x")) == Ok(None));
    assert!(read(have(1).zip(need(4)).map(|_| "x")) == Err(Stop::Unmade(4)));
    assert!(read(need(6).zip(have(2)).map(|_| "x")) == Err(Stop::Unmade(6)));
    assert!(read(absent().zip(need(4)).map(|_| "x")) == Err(Stop::Unmade(4)), "PLANTED: absent first would hide the need");
    assert!(read(need(6).zip(absent()).map(|_| "x")) == Err(Stop::Unmade(6)));
    assert!(read(need(6).zip(need(8)).map(|_| "x")) == Err(Stop::Unmade(6)));
}

/// `map_need` renames the need and keeps it; `transpose` takes an error out of the fact.
#[test]
fn map_need_and_transpose_keep_the_need() {
    let renamed: Answer<u8, (Q, &'static str)> = Answer::<u8, Q>::need(3).map_need(|q| (q + 100, "head"));
    let back: Answer<&'static str, Q> = renamed.map(|_| "x").map_need(|(q, _)| q);
    assert!(read(back) == Err(Stop::Unmade(103)));
    let failed: Answer<Result<u8, Stop>, Q> = Answer::have(Err(Stop::Failed));
    // Matched by variant: `matches!`'s `_` arm dropped the `Ok` answer, a need and all.
    match failed.transpose() {
        Err(Stop::Failed) => {}
        Err(Stop::Unmade(_)) => panic!("ORACLE: the fact's error became a need"),
        Ok(kept) => panic!("ORACLE: the fact's error was kept in the answer (read: {})", read(kept.map(|_| "kept")).is_ok()),
    }
    let need: Answer<Result<u8, Stop>, Q> = Answer::need(1);
    let Ok(need) = need.transpose() else { panic!("ORACLE: a need is not an error") };
    assert!(read(need.map(|_| "x")) == Err(Stop::Unmade(1)));
}

/// `outranked_by` gives back the error whatever the answer held: a need beside an error is set
/// aside, never passed up. Control: the need read through `?` instead is the need (the error
/// would be lost if `outranked_by` returned the need's stop).
#[test]
fn an_error_outranks_the_answer_beside_it() {
    assert!(Answer::<u8, Q>::need(5).outranked_by(Stop::Failed) == Stop::Failed, "PLANTED: a need passed up over the error");
    assert!(Answer::<u8, Q>::have(1).outranked_by(Stop::Failed) == Stop::Failed);
    assert!(Answer::<u8, Q>::absent().outranked_by(Stop::Failed) == Stop::Failed);
    assert!(read(Answer::<u8, Q>::need(5).map(|_| "x")) == Err(Stop::Unmade(5)), "the control: the same need read alone is the need");
}

#[test]
fn deep_zip_keeps_first_need_across_duplicates_and_absences() {
    let mut answer = Answer::<(), Q>::absent();
    let mut mapped = 0_u32;
    for key in [Q::MAX, Q::MAX, 0, 1].into_iter().cycle().take(65_536) {
        answer = answer.zip(Answer::<(), Q>::need(key)).map(|_| {
            mapped = mapped.saturating_add(1);
        });
    }
    assert!(read(answer.map(|_| "unexpected")) == Err(Stop::Unmade(Q::MAX)));
    assert_eq!(mapped, 0);
}

#[test]
fn opaque_keys_survive_transpose_and_map_need_once() {
    for key in ["", "\0\\\"\n", "量e\u{301}🙂אב\u{10ffff}", "(((["] {
        let answer: Answer<Result<&'static str, Stop>, &str> = Answer::need(key);
        let mut seen = None;
        let renamed = answer.map_need(|original| {
            assert!(seen.is_none());
            seen = Some(original);
            0_u32
        });
        assert!(read_fallible(renamed.transpose()) == Err(Stop::Unmade(0)));
        assert_eq!(seen, Some(key));
        assert!(read(Answer::have(key)) == Ok(Some(key)));
    }
}
