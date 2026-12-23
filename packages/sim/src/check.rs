//! The driver: runs a [`Search`] over a body, catches what the body panics with, and says the
//! verdict (docs/plan/design/sim.md, "The driver").
//!
//! [`search`] reads nothing from outside: its config is all. [`check`] is the one place
//! blaze-sim reads what the person gave (`BLAZE_SIM_SEED`, `BLAZE_SIM_SEEDS`,
//! `BLAZE_SIM_TAPE`), prints a pass and panics with [`report`] on anything else.
//!
//! A panic inside a body is the case's failure, not noise: a panic hook, installed once for the
//! process, keeps the place and message of a panic on a thread that is inside a `search` and
//! prints nothing; on any other thread, or outside a search, it calls the hook that was there
//! before.

use core::cell::Cell;
use core::fmt;
use core::panic::Location;
use core::sync::atomic::Ordering;
use std::panic::{self, AssertUnwindSafe, PanicHookInfo};
use std::sync::Once;
#[cfg(unix)]
use std::os::unix::fs::FileExt as _;
#[cfg(windows)]
use std::os::windows::fs::FileExt as _;
use std::{env, fs::File, io};

use blaze_own::{DropWith, cap::Vec as CapVec};

use crate::board::{
    self, BoardError, CaseOrigin, Declared, Ending, Page, PageError, Plan, Seeds, Shape, Tally,
    TailWord, Writer,
};
#[cfg(test)]
use crate::search::Plant;
use crate::search::{
    Broke, Broken, Config, Ended, Failed, Failure, Given, GivenError, Next, Origin, Passed, SEED,
    SEEDS, Search, TAPE, Verdict,
};
use crate::Root;
use crate::observe::{self, ObserveMode};
use crate::tape::{Record, Tail, Tape};
use crate::text;

#[cfg(test)]
mod board_tests;
#[cfg(test)]
mod tests;

/// What a case's body returns.
pub trait Outcome {
    fn ended(self) -> Ended;
}

impl Outcome for () {
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn ended(self) -> Ended {
        Ended::Passed
    }
}

impl Outcome for Result<(), Broke> {
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn ended(self) -> Ended {
        match self {
            Ok(()) => Ended::Passed,
            Err(Broke::Oracle(text)) => Ended::Failed(Failure { origin: Origin::Oracle, text }),
            Err(Broke::Harness(text)) => Ended::Failed(Failure { origin: Origin::Harness, text }),
        }
    }
}

impl<E: fmt::Display> Outcome for Result<(), Broken<E>> {
    /// The typed oracle's finding as the search records a failure: its origin is the oracle, its
    /// text the error's `Display` (a control judges the typed value itself, control.rs).
    #[blaze::pure(trusted = "error Display impls format values without external state or blocking")]
    #[blaze::nonblocking(trusted = "error Display impls do not block")]
    fn ended(self) -> Ended {
        match self {
            Ok(()) => Ended::Passed,
            Err(Broken::Oracle(broken)) => {
                Ended::Failed(Failure { origin: Origin::Oracle, text: broken.to_string() })
            }
            Err(Broken::Harness(text)) => Ended::Failed(Failure { origin: Origin::Harness, text }),
        }
    }
}

impl Outcome for Result<(), String> {
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn ended(self) -> Ended {
        match self {
            Ok(()) => Ended::Passed,
            Err(text) => Ended::Failed(Failure { origin: Origin::Error, text }),
        }
    }
}

/// A panic the hook kept: its `file:line:column` and its message.
struct Kept {
    at: String,
    message: String,
}

/// The thread-locals the panic hook and `search` share.
mod local {
    #![expect(
        blaze::global_state,
        blaze::std_use,
        reason = "the panic hook is process-wide and finds the search it serves through the panicking thread: how deep in searches the thread is, and the panic it kept"
    )]
    #![expect(
        blaze::process_static,
        reason = "the kept panic is one per thread, and the search that ran the case takes it before its next run: it holds at most one panic's message and place"
    )]

    use core::cell::Cell;

    use super::Kept;

    thread_local! {
        /// How many `search`es this thread is inside.
        pub(super) static DEPTH: Cell<u32> = const { Cell::new(0) };
        /// The last panic the hook kept on this thread.
        pub(super) static KEPT: Cell<Option<Kept>> = const { Cell::new(None) };
    }
}

use local::{DEPTH, KEPT};

/// Installs the hook once for the process.
#[expect(
    blaze::std_use,
    reason = "a panic hook is one per process: the process's one `Once` says whether it is installed"
)]
#[expect(
    blaze::effect_breadth,
    reason = "std's `Once::call_once` alone brings IO, blocking, locking, allocating and panicking: the function that installs the process's one hook once has all five, however it is split"
)]
fn install_hook() {
    #[expect(
        blaze::global_state,
        blaze::std_use,
        reason = "a panic hook is one per process: it is installed once, over the hook that was there before"
    )]
    static INSTALL: Once = Once::new();
    INSTALL.call_once(replace_hook);
}

/// Puts blaze-sim's hook over the one the process had, which it keeps to hand panics on to.
#[expect(
    blaze::effect_breadth,
    reason = "std's `take_hook` alone brings IO, blocking, locking, allocating and panicking: a function that takes the hook there was has all five, however it is split"
)]
fn replace_hook() {
    let before = panic::take_hook();
    // std's `Box`: the one type `panic::set_hook` takes.
    let hook = Box::new(move |info: &PanicHookInfo<'_>| on_panic(&before, info));
    panic::set_hook(hook);
}

/// What the hook does with a panic: keeps it when this thread is inside a search, else hands it
/// to `before`, the hook that was there before.
#[expect(
    blaze::std_use,
    reason = "the hook is process-wide and finds the search it serves through the panicking thread's depth"
)]
fn on_panic(before: &(dyn Fn(&PanicHookInfo<'_>) + Sync + Send), info: &PanicHookInfo<'_>) {
    // The `AccessError` is dropped on purpose: the hook can run while a thread is torn down,
    // when its thread-locals are gone and so is any search on it: no depth to read is depth 0.
    // (`blaze::discarded_error` does not see `try_with(..).unwrap_or(..)`: an `Option` has
    // `unwrap_or` too.)
    let inside = DEPTH.try_with(Cell::get).unwrap_or(0) > 0;
    if inside {
        keep(info);
    } else {
        before(info);
    }
}

/// Keeps a panic's place and message for the search on this thread.
#[expect(
    blaze::std_use,
    reason = "the hook hands a panic to the search on its thread through that thread's kept panic"
)]
fn keep(info: &PanicHookInfo<'_>) {
    let at = match info.location() {
        Some(at) => format!("{}:{}:{}", at.file(), at.line(), at.column()),
        None => "a place the panic did not give".to_owned(),
    };
    let payload = info.payload();
    let text = payload
        .downcast_ref::<&str>()
        .copied()
        .or_else(|| payload.downcast_ref::<String>().map(String::as_str));
    let message = match text {
        Some(text) => text.to_owned(),
        None => "a panic whose payload is not text".to_owned(),
    };
    // Teardown has no search to keep it for.
    let _gone = KEPT.try_with(|kept| kept.set(Some(Kept { at, message })));
}

/// Raises this thread's depth while a search runs; puts it back when dropped, a panic out of the
/// search among the ways.
struct Inside {
    /// The thread's depth outside this search, which the drop puts back.
    outer: u32,
}

impl Inside {
    #[expect(
        blaze::std_use,
        reason = "the depth is the thread's, so the process-wide hook can tell a panic inside a search from one outside"
    )]
    fn enter() -> Inside {
        let outer = DEPTH.with(Cell::get);
        DEPTH.with(|depth| depth.set(outer + 1));
        Inside { outer }
    }
}

impl Drop for Inside {
    #[blaze::noalloc(trusted = "const-init Cell<usize> thread-local never allocates")]
    #[blaze::nonblocking(trusted = "const-init Cell<usize> thread-local never blocks")]
    #[expect(
        blaze::std_use,
        reason = "the depth is the thread's, so the process-wide hook can tell a panic inside a search from one outside"
    )]
    fn drop(&mut self) {
        DEPTH.with(|depth| depth.set(self.outer));
    }
}

/// Runs the search over `body` and gives its verdict. Reads nothing from outside: `config` is all.
/// A verdict judges no observation, so `ObserveMode::Enforce` is refused by name here (the
/// driver's entry points, `check`, `simulate` and `controls`, judge it).
pub fn search<O: Outcome>(config: Config, body: impl FnMut(&Tape) -> O) -> Verdict {
    config.observe.refused_without_driver();
    drive(Search::new(config), body)
}

/// Observe the driver's decision and seed (`None` for supplied tapes and shrink runs).
pub(crate) fn search_with_case_observer<O: Outcome>(
    config: Config,
    body: impl FnMut(&Tape) -> O,
    observe: impl FnMut(Option<u64>, &Ended),
) -> Verdict {
    config.observe.refused_without_driver();
    drive_search(Search::new(config), body, observe).0
}

/// What `ObserveMode::Enforce` says of a run that passed: under `mode` Enforce, a passing
/// `verdict` whose `tally` has "never varied" lines fails, and this is the text it fails with
/// (D165), naming each label; `None` when the run is not failed by it.
pub(crate) fn enforced(
    mode: ObserveMode,
    verdict: &Verdict,
    tally: &observe::Tally,
    place: &str,
) -> Option<String> {
    match (mode, verdict) {
        (ObserveMode::Enforce, Verdict::Passed(passed)) => {
            let mut lines = observed_lines();
            if tally.never_varied_into(&mut lines) == 0 {
                return None;
            }
            Some(format!(
                "blaze-sim: `{place}`: under `ObserveMode::Enforce`, a draw that took one value in every passing case (of {} cases) fails the run, since none of its other values was tested (D165):\n{lines}",
                passed.cases
            ))
        }
        (ObserveMode::Observe, Verdict::Passed(_))
        | (
            ObserveMode::Observe | ObserveMode::Enforce,
            Verdict::Failed(_)
            | Verdict::NotAFunction { .. }
            | Verdict::DrewNothing { .. }
            | Verdict::AllDiscarded { .. }
            | Verdict::Unreached { .. }
            | Verdict::Misfit { .. },
        ) => None,
    }
}

/// `search` with a bug planted in the search, for a control.
#[cfg(test)]
pub(crate) fn search_planted<O: Outcome>(
    config: Config,
    plant: Plant,
    body: impl FnMut(&Tape) -> O,
) -> Verdict {
    drive(Search::planted(config, plant), body)
}

/// `search`, also giving back the search that ran, which holds what its passing cases drew
/// (`Search::tally`, observe.rs). Reads nothing from outside.
pub(crate) fn search_observing<O: Outcome>(
    config: Config,
    body: impl FnMut(&Tape) -> O,
) -> (Verdict, Search) {
    drive_observing(Search::new(config), body)
}

/// Runs `search`'s proposals on one tape and one record, kept across cases.
fn drive<O: Outcome>(search: Search, body: impl FnMut(&Tape) -> O) -> Verdict {
    drive_observing(search, body).0
}

/// `drive`, giving back the search with its verdict.
fn drive_observing<O: Outcome>(
    search: Search,
    body: impl FnMut(&Tape) -> O,
) -> (Verdict, Search) {
    drive_search(search, body, |_, _| {})
}

/// Runs proposals on one tape and record, returning the search with its verdict.
#[expect(
    blaze::std_use,
    reason = "the hook hands a body's panic to its search through this thread's kept panic: emptied before each run, taken after it"
)]
fn drive_search<O: Outcome>(
    mut search: Search,
    mut body: impl FnMut(&Tape) -> O,
    mut observe: impl FnMut(Option<u64>, &Ended),
) -> (Verdict, Search) {
    install_hook();
    let _inside = Inside::enter();
    let tape = Tape::new(&[], Tail::Calm, search.most_choices());
    let mut record = Record::new();
    let most_runs = search.most_runs();
    for runs in 0..=most_runs {
        let proposal = match search.next() {
            Next::Done(
                verdict @ (Verdict::Passed(_)
                | Verdict::Failed(_)
                | Verdict::NotAFunction { .. }
                | Verdict::DrewNothing { .. }
                | Verdict::AllDiscarded { .. }
                | Verdict::Unreached { .. }
                | Verdict::Misfit { .. }),
            ) => {
                let verdict = verdict.clone();
                return (verdict, search);
            }
            Next::Run(_) if runs == most_runs => break,
            Next::Run(proposal) => proposal,
        };
        // Before the first draw the stream state is exactly Search's generated seed.
        let seed = match &proposal.tail {
            // Only the planted KeepsNotSimpler bug seeds a shrink candidate.
            #[cfg(test)]
            Tail::Seeded(_) if proposal.phase != crate::search::Phase::Generate => None,
            Tail::Seeded(stream) => Some(stream.state()),
            Tail::Calm => None,
        };
        tape.reset(proposal.prefix, proposal.tail);
        KEPT.with(|kept| kept.set(None));
        let result = panic::catch_unwind(AssertUnwindSafe(|| body(&tape)));
        let kept = KEPT.with(Cell::take);
        tape.finish(&mut record);
        let ended = decide(&record, result, kept);
        observe(seed, &ended);
        search.ran(&record, ended);
    }
    (search.run_limit(), search)
}

/// Exhaustion takes precedence even if the body caught the panic and discarded the case.
fn decide<O: Outcome>(
    record: &Record,
    result: std::thread::Result<O>,
    kept: Option<Kept>,
) -> Ended {
    if record.overran {
        let text = match kept {
            Some(kept) => kept.message,
            None => "the case drew more than its bound of choices".to_owned(),
        };
        return Ended::Failed(Failure { origin: Origin::Overran, text });
    }
    if record.discarded {
        return Ended::Discarded;
    }
    match result {
        Ok(outcome) => outcome.ended(),
        Err(payload) => {
            let (at, text) = match kept {
                Some(kept) => (kept.at, kept.message),
                // Another hook took over after blaze-sim's was installed: the payload is all there is.
                None => {
                    let text =
                        match (payload.downcast_ref::<&str>(), payload.downcast_ref::<String>()) {
                            (Some(text), Some(_) | None) => (*text).to_owned(),
                            (None, Some(text)) => text.clone(),
                            (None, None) => "a panic whose payload is not text".to_owned(),
                        };
                    ("a place unknown: another panic hook replaced blaze-sim's".to_owned(), text)
                }
            };
            Ended::Failed(Failure { origin: Origin::Panic { at }, text })
        }
    }
}

/// `search` run from a case board (board.rs; test.md, "The case board"): the check numbered
/// `check` in its process tells `board` each case before the body runs it (its number, then its
/// tape: prefix and tail) and how the run ended; nothing is caught. A body that panics ends the
/// child where blaze builds it (no unwinding), and the board says which case was running and on
/// which tape; under an unwinding build the panic leaves this function with the board saying the
/// same. A discard or an overrun panics in the tape, so it ends the child too: the runner tells
/// it from a body's panic by the panic's place (wire.rs `Place`: `Tape::discard`, the draw).
///
/// When `check` is the board's target it runs the plan's given tapes first, each on a calm tail,
/// then the plan's seed range (or, under `Seeds::Declared`, the cases `config` declares), with
/// the plan's most choices when it gives some; any other check runs its declared cases. The run
/// stops at the first failure, unshrunk: on a board the runner shrinks, in fresh children. The
/// verdict numbers cases across the given tapes and the seeds. Reads nothing from outside.
pub fn search_on_board<O: Outcome, P: Page>(
    config: Config,
    check: u32,
    plan: &Plan<'_>,
    board: &mut Writer<P>,
    body: impl FnMut(&Tape) -> O,
) -> Result<Verdict, BoardError> {
    let mut observed = observe::Tally::new();
    search_on_board_observing(config, check, plan, board, body, &mut observed)
}

/// `search_on_board`, also leaving in `observed` what the passing cases of its seed phase drew
/// (observe.rs; the given tapes before it are not a run and are not tallied), for
/// `ObserveMode::Enforce`.
fn search_on_board_observing<O: Outcome, P: Page>(
    config: Config,
    check: u32,
    plan: &Plan<'_>,
    board: &mut Writer<P>,
    mut body: impl FnMut(&Tape) -> O,
    observed: &mut observe::Tally,
) -> Result<Verdict, BoardError> {
    let shape = board.shape();
    let target = check == shape.target_check;
    let declared = Declared {
        first: config.first,
        cases: config.cases,
        shrink_runs: config.shrink_runs,
        most_choices: config.most_choices,
    };
    let mut config = config.shrink_runs(0);
    let mut given_run = 0;
    if target {
        if shape.budget.most_choices != 0 {
            config = config.most_choices(shape.budget.most_choices);
        }
        match shape.seeds {
            Seeds::Declared => {}
            Seeds::Range { first, count } => {
                config.first = first;
                config.cases = count;
                config.given = Given::NOTHING;
            }
        }
        given_run = plan.tapes_len();
    }
    let seeds = match (&config.given.tape, config.given.seed) {
        (Some(_), Some(_) | None) | (None, Some(_)) => 1,
        (None, None) => config.given.seeds.unwrap_or(config.cases),
    };
    // One-based case numbers and the combined verdict must both fit the board's u32.
    let total = given_run.checked_add(seeds).ok_or(BoardError::OverCap {
        what: "given tapes plus seed cases",
        value: u64::from(given_run) + u64::from(seeds),
        cap: u64::from(u32::MAX),
    })?;
    board.begin(check, given_run, Declared { most_choices: config.most_choices, ..declared })?;
    let tape = Tape::new(&[], Tail::Calm, config.most_choices);
    let mut record = Record::new();
    let mut tally = Tally::ZERO;
    let mut case: u32 = 0;
    if given_run > 0 {
        let mut prefix = vec![0u64; plan.longest()];
        for given in plan.tapes() {
            case += 1;
            let values = given.copy_into(&mut prefix)?;
            board.start_case(case, tally, TailWord::Calm, values)?;
            tape.reset(values, Tail::Calm);
            let outcome = body(&tape);
            tape.finish(&mut record);
            tally.choices += drawn(&record);
            let ended = ended_on_board(&record, outcome);
            if record.clamped != 0 || record.unused != 0 {
                let verdict = Verdict::Misfit { clamped: record.clamped, unused: record.unused, ended };
                return end_on_board(board, case, tally, verdict);
            }
            match ended {
                Ended::Passed => tally.passed += 1,
                Ended::Discarded => tally.discarded += 1,
                Ended::Failed(failure) => {
                    let verdict = Verdict::Failed(Failed {
                        seed: None,
                        case,
                        cases: total,
                        failure,
                        first_len: u32::try_from(record.choices.len()).map_err(|_| BoardError::OverCap {
                            what: "choices drawn in a case",
                            value: drawn(&record),
                            cap: u64::from(u32::MAX),
                        })?,
                        least: record.clone(),
                        shrink_runs: 0,
                    });
                    return end_on_board(board, case, tally, verdict);
                }
            }
        }
    }
    let given_tally = tally;
    if seeds == 0 && given_run > 0 {
        let verdict = if tally.choices == 0 {
            Verdict::DrewNothing { cases: given_run }
        } else if tally.passed == 0 {
            Verdict::AllDiscarded { cases: given_run }
        } else {
            Verdict::Passed(Passed {
                cases: given_run,
                discarded: tally.discarded,
                choices: tally.choices,
            })
        };
        return end_on_board(board, case, tally, verdict);
    }
    let mut search = Search::new(config);
    for runs in 0..=seeds {
        let proposal = match search.next() {
            Next::Done(verdict) => {
                let verdict = with_given(verdict.clone(), given_run, given_tally);
                observed.clone_from(search.tally());
                return end_on_board(board, case, tally, verdict);
            }
            Next::Run(_) if runs == seeds => break,
            Next::Run(proposal) => proposal,
        };
        case += 1;
        let tail = match &proposal.tail {
            Tail::Calm => TailWord::Calm,
            // A proposal's stream is fresh: its state is its seed.
            Tail::Seeded(stream) => TailWord::Seeded(stream.state()),
        };
        board.start_case(case, tally, tail, proposal.prefix)?;
        tape.reset(proposal.prefix, proposal.tail);
        let outcome = body(&tape);
        tape.finish(&mut record);
        tally.choices += drawn(&record);
        let ended = ended_on_board(&record, outcome);
        match &ended {
            Ended::Passed => tally.passed += 1,
            Ended::Discarded => tally.discarded += 1,
            Ended::Failed(_) => {}
        }
        search.ran(&record, ended);
    }
    Err(BoardError::OverCap {
        what: "seed cases proposed on the case board",
        value: u64::from(seeds) + 1,
        cap: u64::from(seeds),
    })
}

#[test]
fn board_refuses_unrepresentable_case_numbers_before_running() -> Result<(), BoardError> {
    let spec = board::Spec {
        target_check: 1,
        given: &[&[1]],
        seeds: Seeds::Declared,
        budget: board::Budget::NONE,
        record_cap: 1,
        coverage_bytes: 0,
    };
    let shape = Shape::of(&spec)?;
    let mut bytes = vec![0; shape.end()];
    board::encode(&spec, &mut bytes)?;
    let front = bytes[..shape.tape_at()].to_vec();
    let plan = Plan::open(&shape, &front)?;
    let mut writer = Writer::new(board::Bytes(&mut bytes), shape);
    let result = search_on_board(Config::cases(u32::MAX), 1, &plan, &mut writer, |_| -> () {
        panic!("the first case must not run");
    });
    assert!(matches!(result, Err(BoardError::OverCap { .. })));
    Ok(())
}

/// The choices a record holds.
fn drawn(record: &Record) -> u64 {
    board::u64_of(record.choices.len())
}

/// How a case on a board ended: there is no panic to catch, and a discard or an overrun panics
/// in the tape, so what is left is what the body returned.
fn ended_on_board<O: Outcome>(record: &Record, outcome: O) -> Ended {
    if record.overran {
        let text = "the case drew more than its bound of choices".to_owned();
        return Ended::Failed(Failure { origin: Origin::Overran, text });
    }
    if record.discarded {
        return Ended::Discarded;
    }
    outcome.ended()
}

/// The seed phase's verdict with the given tapes before it counted in: a pass counts their
/// cases, a failure is numbered after them.
fn with_given(verdict: Verdict, given_run: u32, given: Tally) -> Verdict {
    match verdict {
        Verdict::Passed(passed) => Verdict::Passed(Passed {
            cases: passed.cases + given_run,
            discarded: passed.discarded + given.discarded,
            choices: passed.choices + given.choices,
        }),
        Verdict::Failed(failed) => Verdict::Failed(Failed {
            case: failed.case + given_run,
            cases: failed.cases + given_run,
            ..failed
        }),
        Verdict::DrewNothing { cases } => Verdict::DrewNothing { cases: cases + given_run },
        Verdict::AllDiscarded { cases } => Verdict::AllDiscarded { cases: cases + given_run },
        Verdict::Unreached { cases, missing } => {
            Verdict::Unreached { cases: cases + given_run, missing }
        }
        verdict @ (Verdict::NotAFunction { .. } | Verdict::Misfit { .. }) => verdict,
    }
}

/// Writes how the run ended after case `case` on the board, and gives the verdict back.
fn end_on_board<P: Page>(
    board: &mut Writer<P>,
    case: u32,
    tally: Tally,
    verdict: Verdict,
) -> Result<Verdict, BoardError> {
    let ending = match &verdict {
        Verdict::Passed(_) => Ending::Passed,
        Verdict::Failed(failed) => Ending::Failed {
            origin: CaseOrigin::of(&failed.failure.origin)?,
            record: &failed.least,
            text: &failed.failure.text,
        },
        Verdict::DrewNothing { .. } => Ending::DrewNothing,
        Verdict::AllDiscarded { .. } => Ending::AllDiscarded,
        Verdict::Unreached { missing, .. } => Ending::Unreached { missing: missing.as_slice() },
        Verdict::Misfit { clamped, unused, .. } => {
            Ending::Misfit { clamped: *clamped, unused: *unused }
        }
        Verdict::NotAFunction { .. } => return Err(BoardError::NotAFunction),
    };
    board.end(case, tally, ending)?;
    Ok(verdict)
}

/// The process's checks on its case board.
mod on_board {
    #![expect(
        blaze::global_state,
        blaze::process_static,
        reason = "a case board is one per process (descriptor 4): the count of the checks that took it numbers them for the runner, and the flag keeps two from writing it at once"
    )]

    use core::sync::atomic::{AtomicBool, AtomicU32};

    /// The checks that have taken the board: the next one is this plus 1.
    pub(super) static CHECKS: AtomicU32 = AtomicU32::new(0);
    /// A check is on the board now.
    pub(super) static BUSY: AtomicBool = AtomicBool::new(false);
}

/// A check's turn on the board: taken by `take`, given back when dropped (a panic's unwinding
/// among the ways).
struct OnBoard;

impl OnBoard {
    /// The turn and the check's number, from 1 in the process; a second check on the board at
    /// once is refused without disturbing the first check's turn.
    fn take() -> Result<(OnBoard, u32), &'static str> {
        if on_board::BUSY.swap(true, Ordering::AcqRel) {
            return Err(
                "blaze-sim: two checks at once on the case board (descriptor 4): a board tells one check's cases at a time, so under `blaze test` a test runs its checks one after another"
            );
        }
        let turn = OnBoard;
        // BUSY serializes this counter. Dropping the turn on overflow releases BUSY.
        let check = on_board::CHECKS.load(Ordering::Relaxed)
            .checked_add(1)
            .ok_or("case board check number overflow")?;
        on_board::CHECKS.store(check, Ordering::Relaxed);
        Ok((turn, check))
    }
}

impl Drop for OnBoard {
    #[blaze::noalloc]
    #[blaze::nonblocking]
    fn drop(&mut self) {
        on_board::BUSY.store(false, Ordering::Release);
    }
}

/// The board's descriptor as a page: each write a positioned write (`pwrite`) at its offset,
/// in call order, which the runner reads after the child has ended.
struct FilePage {
    file: File,
}

#[cfg(unix)]
#[expect(
    blaze::std_use,
    reason = "the board is a descriptor the runner gave: a positioned write is the one way to it without unsafe code, which this crate forbids"
)]
fn write_all_at(file: &File, bytes: &[u8], offset: u64) -> io::Result<()> {
    file.write_all_at(bytes, offset)
}

#[cfg(windows)]
#[expect(
    blaze::std_use,
    reason = "the board is a handle the runner gave: a positioned seek_write is the one way to it without unsafe code, which this crate forbids"
)]
fn write_all_at(file: &File, mut bytes: &[u8], mut offset: u64) -> io::Result<()> {
    while !bytes.is_empty() {
        let written = file.seek_write(bytes, offset)?;
        if written == 0 {
            return Err(io::Error::new(
                io::ErrorKind::WriteZero,
                "failed to write whole buffer to case board",
            ));
        }
        bytes = bytes.get(written..).ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidData, "case board write exceeded buffer")
        })?;
        offset = offset
            .checked_add(board::u64_of(written))
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "case board offset overflow"))?;
    }
    Ok(())
}

#[cfg(unix)]
#[expect(
    blaze::std_use,
    reason = "the board is a descriptor the runner gave: a positioned read is the one way to it without unsafe code, which this crate forbids"
)]
fn read_exact_at(file: &File, buf: &mut [u8], offset: u64) -> io::Result<()> {
    file.read_exact_at(buf, offset)
}

#[cfg(windows)]
#[expect(
    blaze::std_use,
    reason = "the board is a handle the runner gave: a positioned seek_read is the one way to it without unsafe code, which this crate forbids"
)]
fn read_exact_at(file: &File, mut buf: &mut [u8], mut offset: u64) -> io::Result<()> {
    while !buf.is_empty() {
        let read = file.seek_read(buf, offset)?;
        if read == 0 {
            return Err(io::Error::new(
                io::ErrorKind::UnexpectedEof,
                "failed to fill whole buffer from case board",
            ));
        }
        buf = buf.get_mut(read..).ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidData, "case board read exceeded buffer")
        })?;
        offset = offset
            .checked_add(board::u64_of(read))
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "case board offset overflow"))?;
    }
    Ok(())
}

impl Page for FilePage {
    #[expect(
        blaze::std_use,
        reason = "the board is a descriptor the runner gave: a positioned write is the one way to it without unsafe code, which this crate forbids"
    )]
    fn put(&mut self, at: usize, bytes: &[u8]) -> Result<(), PageError> {
        let refused = |os: Option<i32>| PageError { at, len: bytes.len(), os };
        let Ok(offset) = u64::try_from(at) else { return Err(refused(None)) };
        write_all_at(&self.file, bytes, offset).map_err(|error| refused(error.raw_os_error()))
    }
}

/// The board the runner gave, when [`board::SETTING`] says one is on descriptor 4: that
/// descriptor, opened through [`board::DESCRIPTOR_PATH`] (no unsafe code). A setting naming
/// another descriptor, or a descriptor that does not open, panics naming it (rule 3: never run
/// as if no board were given).
#[expect(
    clippy::disallowed_methods,
    reason = "the driver is the entry point: the one place blaze-sim reads what the runner gave"
)]
#[expect(
    blaze::std_use,
    reason = "the driver is the entry point: the runner's setting is read from the test process's environment, and its board is the descriptor it names"
)]
#[expect(
    blaze::env_read,
    reason = "the driver is the entry point: the board's setting is read here once, and the board handed to `check_on_board`"
)]
fn board_by_the_runner() -> Option<File> {
    let value = env::var_os(board::SETTING)?;
    if value != board::DESCRIPTOR {
        panic!(
            "blaze-sim: `{}` is `{}`: the case board is on descriptor {} alone (test.md, \"The case board\")",
            board::SETTING,
            value.display(),
            board::DESCRIPTOR
        );
    }
    match File::options().read(true).write(true).open(board::DESCRIPTOR_PATH) {
        Ok(file) => Some(file),
        Err(error) => panic!(
            "blaze-sim: `{}` says a case board is on descriptor {}, and `{}` did not open: {error}",
            board::SETTING,
            board::DESCRIPTOR,
            board::DESCRIPTOR_PATH
        ),
    }
}

/// Stops the check: the runner's board is refused, naming what of it.
fn board_refused(what: &str, error: &dyn fmt::Display) -> ! {
    panic!("blaze-sim: the case board on descriptor {}: {what}: {error}", board::DESCRIPTOR)
}

/// `check` on the runner's board in `file`: its header and plan read and checked, the check
/// numbered, `search_on_board`, then one line for a pass and `report` for anything else.
#[expect(
    blaze::std_use,
    reason = "the board is a descriptor the runner gave: its length and its plan are read with positioned reads"
)]
fn check_on_board<O: Outcome>(
    config: Config,
    file: File,
    at: &Location<'_>,
    body: impl FnMut(&Tape) -> O,
) -> Result<bool, String> {
    let page_len = match file.metadata() {
        Ok(metadata) => metadata.len(),
        Err(error) => board_refused("its length did not read", &error),
    };
    let Ok(page_len) = usize::try_from(page_len) else {
        board_refused("its length is past this machine's addresses", &page_len)
    };
    let mut head = [0u8; board::HEADER];
    let head_len = page_len.min(board::HEADER);
    let Some(header) = head.get_mut(..head_len) else {
        board_refused("invalid header length", &head_len)
    };
    if let Err(error) = read_exact_at(&file, header, 0) {
        board_refused("its header did not read", &error);
    }
    let shape = match Shape::open(header, page_len) {
        Ok(shape) => shape,
        Err(error) => board_refused("its header", &error),
    };
    let mut front = vec![0u8; shape.tape_at()];
    if let Err(error) = read_exact_at(&file, &mut front, 0) {
        board_refused("its plan did not read", &error);
    }
    let plan = match Plan::open(&shape, &front) {
        Ok(plan) => plan,
        Err(error) => board_refused("its plan", &error),
    };
    let (_turn, check) = match OnBoard::take() {
        Ok(turn) => turn,
        Err(error) => board_refused("cannot start check", &error),
    };
    let declared = if check != shape.target_check {
        given_is_declared(&config.given, config.cases)
    } else {
        let same_seeds = match shape.seeds {
            Seeds::Declared => given_is_declared(&config.given, config.cases),
            Seeds::Range { first, count } => first == config.first && count == config.cases,
        };
        plan.tapes_len() == 0 && same_seeds
    };
    let mut writer = Writer::new(FilePage { file }, shape);
    let mode = config.observe;
    let mut observed = observe::Tally::new();
    let verdict =
        match search_on_board_observing(config, check, &plan, &mut writer, body, &mut observed) {
            Ok(verdict) => verdict,
            Err(error) => board_refused("a write", &error),
        };
    finish_check(at, mode, &verdict, &observed)?;
    Ok(declared)
}

/// `search` with what the person gave in the environment, then: prints one line for a pass,
/// panics with `report` for anything else.
/// What the person gave in the environment replaces what `config` was given; when they gave
/// nothing, `config`'s own stands.
/// Under `blaze test`, when the runner gives a case board ([`board::SETTING`], descriptor 4),
/// the board's plan says which cases run (`search_on_board`) and nothing is caught; giving a
/// seed, a count or a tape as well is refused, naming both.
#[track_caller]
pub fn check<O: Outcome>(config: Config, body: impl FnMut(&Tape) -> O) {
    if let Err(report) = check_declared(config, body) {
        panic!("{report}");
    }
}

/// Whether a selection still runs the whole declared range. A one-case replay can
/// have exactly the same count and yet exercise a different input.
pub(crate) fn given_is_declared(given: &Given, cases: u32) -> bool {
    given.tape.is_none() && given.seed.is_none() && given.seeds.unwrap_or(cases) == cases
}

/// Run the check and tell the differential judge whether it saw the declared cases.
#[track_caller]
pub(crate) fn check_declared<O: Outcome>(config: Config, body: impl FnMut(&Tape) -> O) -> Result<bool, String> {
    let given = given_by_the_person();
    if let Some(file) = board_by_the_runner() {
        if given != Given::NOTHING {
            return Err(format!(
                "blaze-sim: a case board (`{}`) and `{SEED}`, `{SEEDS}` or `{TAPE}` were both given: under a board the runner's plan alone says which cases run",
                board::SETTING
            ));
        }
        return check_on_board(config, file, Location::caller(), body);
    }
    let given = if given == Given::NOTHING { config.given.clone() } else { given };
    let declared = given_is_declared(&given, config.cases);
    check_given(config, given, body)?;
    Ok(declared)
}

/// `check` with `given` in place of what the environment says: runs the search with
/// `config.given(given)`, prints one line for a pass, returns `report` for anything else.
/// Reads nothing from outside.
#[track_caller]
pub fn check_given<O: Outcome>(config: Config, given: Given, body: impl FnMut(&Tape) -> O) -> Result<(), String> {
    let at = Location::caller();
    let mode = config.observe;
    let (verdict, searched) = search_observing(config.given(given), body);
    let mut observed = observed_lines();
    searched.tally().lines_into(&mut observed);
    say_observed(at, &observed);
    finish_check(at, mode, &verdict, searched.tally())
}

fn finish_check(
    at: &Location<'_>,
    mode: ObserveMode,
    verdict: &Verdict,
    tally: &observe::Tally,
) -> Result<(), String> {
    let here = with_test_name(|test| place(at, test));
    if let Some(refused) = enforced(mode, verdict, tally, &here) {
        return Err(refused);
    }
    match verdict {
        Verdict::Passed(passed) => {
            say_passed(&here, passed.cases, passed.choices);
            Ok(())
        }
        Verdict::Failed(_)
        | Verdict::NotAFunction { .. }
        | Verdict::DrewNothing { .. }
        | Verdict::AllDiscarded { .. }
        | Verdict::Unreached { .. }
        | Verdict::Misfit { .. } => Err(report_here(verdict, at)),
    }
}

/// The name Rust's runtime gives the main thread: a thread's name, but no test's.
const MAIN_THREAD: &str = "main";

/// Runs `then` with the name of the test on this thread: the thread's name, unless the thread
/// has none or is the main thread.
#[expect(
    blaze::std_use,
    reason = "the test harness names the thread it runs a test on after the test: the thread's name is the one place the test's name is"
)]
pub(crate) fn with_test_name<R>(then: impl FnOnce(Option<&str>) -> R) -> R {
    let thread = std::thread::current();
    then(thread.name().filter(|name| *name != MAIN_THREAD))
}

/// `report` of `verdict`, from the check at `at`, named after the test on this thread.
pub(crate) fn report_here(verdict: &Verdict, at: &Location<'_>) -> String {
    with_test_name(|test| report(verdict, at, test))
}

/// The three settings, read once, as a `Given`; a refused one panics with why.
#[expect(
    clippy::disallowed_methods,
    reason = "the driver is the entry point: the one place blaze-sim reads what the person gave"
)]
#[expect(
    blaze::std_use,
    reason = "the driver is the entry point: the one place blaze-sim reads what the person gave, from the test process's environment"
)]
#[expect(
    blaze::error_debug,
    reason = "a setting that is not Unicode has no `Display`: `Debug`'s escaped form is the one that shows its bytes as they are"
)]
#[expect(
    blaze::env_read,
    reason = "the driver is the entry point: the three settings are read here once, as a `Given`, and handed to `check_given`"
)]
fn given_by_the_person() -> Given {
    let read = |setting: &'static str| match std::env::var(setting) {
        Ok(value) => Some(value),
        Err(std::env::VarError::NotPresent) => None,
        Err(std::env::VarError::NotUnicode(value)) => {
            panic!("blaze-sim: `{setting}` is not Unicode ({value:?}): give it as decimal text")
        }
    };
    let (seed, seeds, tape) = (read(SEED), read(SEEDS), read(TAPE));
    match Given::parse(seed.as_deref(), seeds.as_deref(), tape.as_deref()) {
        Ok(given) => given,
        Err(
            error @ (GivenError::NotANumber { .. }
            | GivenError::Tape { .. }
            | GivenError::TapeWith { .. }
            | GivenError::ZeroSeeds
            | GivenError::SeedWithSeeds),
        ) => panic!("blaze-sim: {error}"),
    }
}

/// Prints a check's pass line.
#[expect(clippy::print_stdout, reason = "a check's pass line goes to the test's own output")]
#[expect(
    blaze::std_use,
    reason = "a check's pass line goes to the test's own output, which the test harness captures through `println!` alone"
)]
#[expect(
    blaze::effect_breadth,
    reason = "one `println!`: std's `_print` brings IO, blocking, locking and allocating and its arguments' formatting panicking, so any function that prints a line has all five"
)]
fn say_passed(place: &str, cases: u32, choices: u64) {
    println!("blaze-sim: {place}: {cases} cases, {choices} choices");
}

/// Prints the observe block (observe.rs) of the check at `at`, when `lines` has any: once, after
/// the search and so after the test's own output, on standard error, where a failing check's
/// `report` goes. Fails nothing (`ObserveMode::Observe`).
#[expect(
    clippy::print_stderr,
    reason = "the observe block goes to standard error beside a check's report"
)]
#[expect(
    blaze::std_use,
    reason = "the observe block goes to the test's own standard error, which the test harness captures through `eprint!` alone"
)]
#[expect(
    blaze::effect_breadth,
    reason = "one `eprint!`: std's `_eprint` brings IO, blocking, locking and allocating and its arguments' formatting panicking, so any function that prints a line has all five"
)]
pub(crate) fn say_observed(at: &Location<'_>, lines: &str) {
    if lines.is_empty() {
        return;
    }
    let mut block = observed_lines();
    observe::block(&with_test_name(|test| place(at, test)), lines, &mut block);
    eprint!("{block}");
}

/// An empty buffer for observe lines (observe.rs) in the test root: the driver is the one place
/// that names the allocator they go in (see the crate's `blaze::hot_alloc` note).
pub(crate) fn observed_lines() -> blaze_own::String<Root> {
    blaze_own::String::new_in(Root::default())
}

/// The test's name, or else `file:line` of the check.
pub(crate) fn place(at: &Location<'_>, test: Option<&str>) -> String {
    match test {
        Some(test) => test.to_owned(),
        None => format!("{}:{}", at.file(), at.line()),
    }
}

/// What a verdict says to a person. `test` is the test's name when known.
#[blaze::pure(trusted = "formatting Verdict and Location into String never blocks, suspends, or mutates ambient state")]
#[blaze::nonblocking(trusted = "formatting Verdict and Location into String never blocks")]
pub fn report(verdict: &Verdict, at: &Location<'_>, test: Option<&str>) -> String {
    let place = place(at, test);
    match verdict {
        Verdict::Failed(failed) => report_failed(failed, &place, at),
        Verdict::Passed(passed) => {
            format!(
                "blaze-sim: `{place}` passed: {} cases ({} discarded), {} choices",
                passed.cases, passed.discarded, passed.choices
            )
        }
        Verdict::NotAFunction {
            seed,
            tape,
            first,
            again: again @ (Ended::Passed | Ended::Failed(_) | Ended::Discarded),
        } => report_not_a_function(&place, *seed, tape, first, again),
        Verdict::DrewNothing { cases } => format!(
            "blaze-sim: `{place}`: its {cases} cases drew no choice, so it is no property test: draw what varies from the tape"
        ),
        Verdict::AllDiscarded { cases } => format!(
            "blaze-sim: `{place}`: all {cases} cases were discarded, so nothing was tested: discard less, or draw what the case assumes"
        ),
        Verdict::Unreached { cases, missing } => report_unreached(&place, *cases, missing),
        Verdict::Misfit {
            clamped,
            unused,
            ended: how @ (Ended::Passed | Ended::Failed(_) | Ended::Discarded),
        } => format!(
            "blaze-sim: `{place}`: the given tape does not fit the case: {clamped} values lowered to fit their draws, {unused} never drawn; the case {}\n\
             a tape replays only the case it was recorded from: give the one the failure printed",
            ended(how)
        ),
    }
}

/// The report of a body that is not a function of its tape: its least tape failed with `first`,
/// and run once more it ended `again`.
fn report_not_a_function(
    place: &str,
    seed: Option<u64>,
    tape: &[u64],
    first: &Failure,
    again: &Ended,
) -> String {
    let alloc = crate::root_alloc();
    let tape_text = with alloc = alloc { text::tape_text(tape) };
    let tape = tape_text.as_str();
    let found = match seed {
        Some(seed) => format!(" {}", as_found(seed)),
        None => String::new(),
    };
    let report = format!(
        "blaze-sim: `{place}` is not a function of its tape: its least tape failed with `{}` ({}), and run once more it {}\n\
         it reads something outside its tape (a counter, a clock, a global); the tape: {TAPE}='{tape}'{found}",
        first.text,
        origin(&first.origin),
        ended(again),
    );
    tape_text.drop_with(alloc);
    report
}

/// The report of a search whose passing cases never reached the points `missing`.
fn report_unreached(place: &str, cases: u32, missing: &[&'static str]) -> String {
    let mut points = String::new();
    for (index, point) in missing.iter().enumerate() {
        if index > 0 {
            points.push_str(", ");
        }
        points.push('`');
        points.push_str(point);
        points.push('`');
    }
    format!("blaze-sim: `{place}`: in {cases} cases no passing case reached {points}")
}

/// The report of a failure: what failed, the least tape, its choices that are not calm, the
/// notes, and the line that replays it.
fn report_failed(failed: &Failed, place: &str, at: &Location<'_>) -> String {
    let alloc = crate::root_alloc();
    let mut values = CapVec::new();
    with alloc = alloc {
        failed.least.values_cap(&mut values);
    }
    let tape_text = with alloc = alloc { text::tape_text(&values) };
    let tape = tape_text.as_str();
    let mut out = failed_what(failed, place);
    failed_tape(&mut out, failed, tape);
    failed_not_calm(&mut out, &failed.least);
    failed_notes(&mut out, &failed.least);
    failed_replay(&mut out, tape, failed.seed);
    tape_text.drop_with(alloc);
    if let Err(error) = crate::kept::keep_lines(&mut out, failed, &values, place, at) {
        out.push_str(&format!("\nblaze-sim: could not format the kept tape: {error}"));
    }
    values.drop_with(alloc);
    out
}

/// The report's first two lines: what failed, at which seed or on the given tape, and where the
/// failure came from.
fn failed_what(failed: &Failed, place: &str) -> String {
    let mut out = match failed.seed {
        Some(seed) => format!(
            "blaze-sim: `{place}` failed at seed {seed} (case {} of {}): {}\n",
            failed.case, failed.cases, failed.failure.text
        ),
        None => format!("blaze-sim: `{place}` failed on the given tape: {}\n", failed.failure.text),
    };
    match &failed.failure.origin {
        Origin::Panic { at } => out.push_str(&format!("  at {at}\n")),
        other @ (Origin::Oracle | Origin::Harness | Origin::Error | Origin::Overran) => {
            out.push_str(&format!("  from {}\n", origin(other)));
        }
    }
    out
}

/// The report's tape lines: how many choices the least tape has, how it was found, and the tape
/// as text.
fn failed_tape(out: &mut String, failed: &Failed, tape: &str) {
    match failed.seed {
        Some(_) => out.push_str(&format!(
            "least tape: {} choices, from {}, in {} shrink runs\n",
            failed.least.choices.len(),
            failed.first_len,
            failed.shrink_runs
        )),
        None => out.push_str(&format!("tape: {} choices, as given\n", failed.least.choices.len())),
    }
    match tape.is_empty() {
        true => out.push_str("  (empty: every choice calm)\n"),
        false => out.push_str(&format!("  {tape}\n")),
    }
}

/// The report's line of the least tape's choices that are not calm, at most `NOT_CALM_SHOWN`.
fn failed_not_calm(out: &mut String, least: &Record) {
    out.push_str("not calm:");
    let mut shown = 0;
    for choice in least.choices.iter().filter(|choice| choice.value != 0) {
        if shown == NOT_CALM_SHOWN {
            out.push_str(" | ..");
            break;
        }
        out.push_str(match shown {
            0 => " ",
            _ => " | ",
        });
        out.push_str(&format!("{} = {} of 0..={}", choice.label, choice.value, choice.most));
        shown += 1;
    }
    if shown == 0 {
        out.push_str(" none");
    }
    out.push('\n');
}

/// The report's notes of the least tape, when it has any.
fn failed_notes(out: &mut String, least: &Record) {
    if !least.notes.is_empty() {
        out.push_str("notes:\n");
        for note in &least.notes {
            out.push_str(&format!("  [{}] {}\n", note.at, note.text));
        }
    }
}

/// The report's last line: the setting that replays the least tape, and the seed it was found at.
fn failed_replay(out: &mut String, tape: &str, seed: Option<u64>) {
    out.push_str(&format!("replay: {TAPE}='{tape}'"));
    if let Some(seed) = seed {
        out.push_str("   ");
        out.push_str(&as_found(seed));
    }
}

/// The words that give the seed a failing case was found at, as the setting that finds it again.
fn as_found(seed: u64) -> String {
    format!("(the case as found: {SEED}={seed})")
}

/// The most choices that are not calm a report lists.
const NOT_CALM_SHOWN: usize = 32;

/// Where a failure came from, in words.
fn origin(origin: &Origin) -> String {
    match origin {
        Origin::Panic { at } => format!("a panic at {at}"),
        Origin::Oracle => "the oracle (`Broke::Oracle`)".to_owned(),
        Origin::Harness => "the harness itself (`Broke::Harness`)".to_owned(),
        Origin::Error => "an `Err` the body returned".to_owned(),
        Origin::Overran => "the bound on a case's choices".to_owned(),
    }
}

/// The word that says a case passed, following "it".
const SAID_PASSED: &str = "passed";

/// How a case ended, in words that follow "it".
fn ended(ended: &Ended) -> String {
    match ended {
        Ended::Passed => SAID_PASSED.to_owned(),
        Ended::Discarded => "was discarded".to_owned(),
        Ended::Failed(failure) => {
            format!("failed with `{}` ({})", failure.text, origin(&failure.origin))
        }
    }
}

/// How many searches this thread is inside.
#[cfg(test)]
pub(crate) fn depth() -> u32 {
    DEPTH.with(Cell::get)
}

/// The panic the hook kept on this thread, taken.
#[cfg(test)]
pub(crate) fn take_kept() -> Option<(String, String)> {
    KEPT.with(Cell::take).map(|kept| (kept.at, kept.message))
}
