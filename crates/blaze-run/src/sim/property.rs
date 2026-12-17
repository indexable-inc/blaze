//! The parent's machine over a tape-search test's boards (docs/plan/design/test.md, "End
//! state: property, differential and end-to-end tests", A, "The case board"; G, piece 3). Each
//! child is simulated by the real child side, blaze-sim's `search_on_board`, on a fresh board in
//! a buffer: the first child runs the given tapes (a few passing, then one failing), and every
//! candidate and the final replay run in a fresh child on a board planning that tape alone. The
//! planted body fails when choice 0 is at least 2 and choice 4 is 255, so the one least tape is
//! `2 0 0 0 255`, printed `2 0*3 255`.
//!
//! Oracle: the verdict is `Failed`, its line is `FAILED x: least tape 2 0*3 255`, the least tape
//! fails the body when replayed, `write_tape` prints what `blaze_sim::text::print` prints, and no
//! more children ran than the shrink budget and the replay. The planted bug
//! (`PropPlant::AcceptUnfailed`: a candidate taken as failing though its child passed) leaves a
//! passing tape as the least, and its replay files `CaseNotAFunction`: caught.
//!
//! Expected lines (`lanecheck.sh blaze-run test sim::property`):
//! `test sim::property::a_returned_failure_shrinks_to_the_least_tape ... ok` (it prints
//! `property: least tape 2 0*3 255; plant AcceptUnfailed caught` in its doc's words, not on
//! stdout), `test sim::property::accepting_an_unfailed_candidate_is_caught ... ok`,
//! `test sim::property::a_case_that_ends_the_child_shrinks_from_its_prefix ... ok`.

use std::panic::{AssertUnwindSafe, catch_unwind};

use blaze_own::cap::Vec as CapVec;
use blaze_own::{DropWith, LinearGuard};
use blaze_sim::board::{Board, Budget, Bytes, Plan, Seeds, Shape, Spec, Writer, encode};
use blaze_sim::check::search_on_board;
use blaze_sim::{Broke, Config as SimConfig, Tape, Verdict, check, control};

use super::{harness, key, oracle};
use crate::test_support::must_ok;
use crate::guarded::GuardedVec;
use crate::TestId;
use crate::property::{ChildEnd, PropAct, PropPlant, PropVerdict, Property, PropertyConfig, PropertyError, write_tape};

/// The shrink runs each check declares; the parent's cap is above it.
const SHRINK: u32 = 500;
const LEAST: [u64; 5] = [2, 0, 0, 0, 255];
const LINE: &str = "FAILED x: least tape 2 0*3 255";

/// How the planted body fails.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Fails {
    /// It returns `Broke::Oracle`: the board keeps the case's record.
    Returns,
    /// It panics: the child ends in the case (simulated by catching the unwind and reporting
    /// an abort, as a build without unwinding ends).
    Panics,
}

/// Five byte draws; true when the case fails.
fn breaks(tape: &Tape) -> bool {
    let first = tape.below(256, "a");
    for _ in 0..3 {
        tape.below(256, "middle");
    }
    let last = tape.below(256, "e");
    first >= 2 && last == 255
}

fn returning(tape: &Tape) -> Result<(), Broke> {
    match breaks(tape) {
        true => Err(Broke::Oracle("choice 0 >= 2 and choice 4 = 255".to_owned())),
        false => Ok(()),
    }
}

fn panicking(tape: &Tape) {
    assert!(!breaks(tape), "choice 0 >= 2 and choice 4 = 255");
}

/// One child from the zygote: a fresh board of `spec`, check 1 run on it, the page after and
/// how the child ended.
fn child(spec: &Spec<'_>, fails: Fails) -> Result<(GuardedVec<'static, u8>, ChildEnd), Broke> {
    let shape = Shape::of(spec).map_err(harness)?;
    let mut page = GuardedVec::from_iter(core::iter::repeat_n(0u8, shape.end()));
    encode(spec, &mut page).map_err(harness)?;
    let front = GuardedVec::from_iter(page[..shape.tape_at()].iter().copied());
    let plan = Plan::open(&shape, &front).map_err(harness)?;
    let config = SimConfig::cases(16).shrink_runs(SHRINK);
    let mut writer = Writer::new(Bytes(&mut page), shape);
    let exit = |verdict| match verdict {
        Verdict::Passed(_) => ChildEnd::Exited(0),
        Verdict::Failed(_) | Verdict::NotAFunction { .. } | Verdict::DrewNothing { .. }
        | Verdict::AllDiscarded { .. } | Verdict::Unreached { .. } | Verdict::Misfit { .. } => ChildEnd::Exited(101),
    };
    let how = match fails {
        Fails::Returns => exit(search_on_board(config, 1, &plan, &mut writer, returning).map_err(harness)?),
        Fails::Panics => match catch_unwind(AssertUnwindSafe(|| search_on_board(config, 1, &plan, &mut writer, panicking))) {
            Ok(ran) => exit(ran.map_err(harness)?),
            // SIGABRT: a panic aborts where blaze builds without unwinding.
            Err(_) => ChildEnd::Signaled(6),
        },
    };
    drop(writer);
    Ok((page, how))
}

#[test]
fn replay_rejects_extra_seeds_and_another_cases_progress_without_consuming_the_run() {
    use blaze_sim::board::{Declared, TailWord, Tally};

    let given = [&LEAST[..]];
    let spec = Spec {
        target_check: 1, given: &given, seeds: Seeds::Range { first: 0, count: 0 },
        budget: Budget::NONE, record_cap: 64, coverage_bytes: 0,
    };
    let alloc = blaze_own::testing::heap().alloc();
    let config = PropertyConfig { most_shrink_runs: 0 };
    let mut property = with alloc = alloc { Property::new(TestId(key(1)), config) };
    let mut out = LinearGuard::new(CapVec::new(), |values: CapVec<PropAct>| values.drop_with(alloc));
    let (page, how) = must_ok(child(&spec, Fails::Returns), "initial failure");
    let board = must_ok(Board::open(&page), "first board");
    with alloc = alloc { must_ok(property.ended(&board, how, &mut out), "replay"); }
    let [PropAct::Replay(run)] = out.as_slice() else { panic!("expected one replay") };
    let run = *run;
    out.clear();
    assert_eq!(property.tape(), &LEAST[..]);
    let replay = run.spec(&given);
    let seeded = Spec { seeds: Seeds::Range { first: 0, count: 1 }, ..replay };
    let (extra, how) = must_ok(child(&seeded, Fails::Returns), "extra seed");
    let shape = must_ok(Shape::of(&replay), "shape");
    let mut wrong = GuardedVec::from_iter(core::iter::repeat_n(0u8, shape.end()));
    must_ok(encode(&replay, &mut wrong), "replay plan");
    let mut writer = Writer::new(Bytes(&mut wrong), shape);
    must_ok(
        writer.begin(1, 1, Declared { first: 0, cases: 1, shrink_runs: 0, most_choices: run.budget.most_choices }),
        "check",
    );
    must_ok(writer.start_case(1, Tally::ZERO, TailWord::Calm, &[9]), "other prefix");
    drop(writer);
    for page in [&extra, &wrong] {
        let board = must_ok(Board::open(page), "well-formed board");
        let result = with alloc = alloc { property.ran(run.id, &board, how, &mut out) };
        assert_eq!(result, Err(PropertyError::NotTheCandidate { id: run.id }));
        assert!(out.is_empty());
    }
    let (page, how) = must_ok(child(&replay, Fails::Returns), "correct replay");
    let board = must_ok(Board::open(&page), "replay board");
    with alloc = alloc { must_ok(property.ran(run.id, &board, how, &mut out), "accepted"); }
    assert!(matches!(out.as_slice(), [PropAct::Done(PropVerdict::Failed { .. })]));
}

/// Runs the first child on `given`, then every run the machine asks for, to its verdict;
/// checks the oracle.
fn drive(given: &[&[u64]], fails: Fails, plant: PropPlant) -> Result<(), Broke> {
    let spec = Spec {
        target_check: 1,
        given,
        seeds: Seeds::Range { first: 0, count: 0 },
        budget: Budget::NONE,
        record_cap: 64,
        coverage_bytes: 0,
    };
    let alloc = blaze_own::testing::heap().alloc();
    let mut property = with alloc = alloc { Property::planted(TestId(key(1)), PropertyConfig::DEFAULT, plant) };
    let mut out = LinearGuard::new(CapVec::new(), |values: CapVec<PropAct>| values.drop_with(alloc));
    let (page, how) = child(&spec, fails)?;
    let board = Board::open(&page).map_err(harness)?;
    with alloc = alloc { property.ended(&board, how, &mut out).map_err(harness)?; }
    let mut runs: u32 = 0;
    let verdict = loop {
        let [act] = out.as_slice() else {
            return Err(Broke::Harness(format!("the machine asked for {} acts at once, not one", out.len())));
        };
        let act = *act;
        out.clear();
        let rerun = match act {
            PropAct::Done(verdict) => break verdict,
            PropAct::RunCandidate(rerun) | PropAct::Replay(rerun) => rerun,
        };
        runs += 1;
        oracle(rerun.id == runs, || format!("rerun {} arrived at step {runs}", rerun.id))?;
        oracle(runs <= SHRINK + 1, || {
            format!("the machine ran {runs} children, past {SHRINK} shrink runs and the replay of the least tape")
        })?;
        let tapes = [property.tape()];
        let (page, how) = child(&rerun.spec(&tapes), fails)?;
        let board = Board::open(&page).map_err(harness)?;
        with alloc = alloc { property.ran(rerun.id, &board, how, &mut out).map_err(harness)?; }
    };
    let least = property.least();
    let mut line = String::new();
    property.write_verdict(&mut line, "x", &verdict).map_err(harness)?;
    oracle(matches!(verdict, PropVerdict::Failed { .. }) && line == LINE, || {
        format!("the verdict is {verdict:?}, printed {line:?}, not {LINE:?} (least tape {least:?})")
    })?;
    oracle(least == LEAST, || format!("the least tape is {least:?}, not {LEAST:?}"))?;
    oracle(breaks(&Tape::replay(least)), || format!("the least tape {least:?} does not fail the body"))?;
    let mut ours = String::new();
    write_tape(&mut ours, least).map_err(harness)?;
    let theirs = blaze_sim::text::print(least);
    oracle(ours == theirs.as_str(), || format!("write_tape printed the least tape {ours:?}; text.rs prints {theirs:?}"))
}

/// A first child with up to three passing given tapes, then one failing tape drawn from the case.
fn run(tape: &Tape, plant: PropPlant) -> Result<(), Broke> {
    let passing: GuardedVec<'static, [u64; 5]> = (0..tape.below(4, "passing tapes"))
        .map(|_| {
            [
                tape.below(256, "a"),
                tape.below(256, "m"),
                tape.below(256, "m"),
                tape.below(256, "m"),
                tape.below(255, "e below 255"),
            ]
        })
        .collect();
    let failing = [
        tape.range(2..256, "a at least 2"),
        tape.below(256, "m"),
        tape.below(256, "m"),
        tape.below(256, "m"),
        255,
    ];
    let mut given: GuardedVec<'static, &[u64]> = passing.iter().map(|values| &values[..]).collect();
    given.push(&failing);
    drive(&given, Fails::Returns, plant)
}

/// property: least tape 2 0*3 255.
#[test]
fn a_returned_failure_shrinks_to_the_least_tape() {
    check(SimConfig::cases(40), |tape| run(tape, PropPlant::None));
}

/// plant AcceptUnfailed caught.
#[test]
fn accepting_an_unfailed_candidate_is_caught() {
    control(SimConfig::cases(40), PropPlant::None, PropPlant::AcceptUnfailed, "least tape", run);
}

/// A body that panics: each failing child ends in its case (an abort), the board holds the
/// case's prefix, and the shrink reaches the same least tape. The panics print to stderr.
#[test]
fn a_case_that_ends_the_child_shrinks_from_its_prefix() {
    let failing: [u64; 5] = [9, 7, 5, 3, 255];
    if let Err(broke) = drive(&[&failing], Fails::Panics, PropPlant::None) {
        panic!("{broke}");
    }
}
