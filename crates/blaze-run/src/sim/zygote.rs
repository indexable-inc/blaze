//! The zygote's pool, the child's machine, the descriptor-3 form and the OS-call classifier
//! (test.md "End state", pieces 9 to 11).
//!
//! The simulation: ten test rows, each a scripted child (a pass; a panic; an exit with no
//! report; a report cut at a drawn byte; a report whose digest was changed; a signal; a hang
//! that answers or ignores the stacks request; a pass written only after the deadline; a pass
//! whose output pipe a leftover process holds), run by the REAL [`Pool`] at a drawn width, with
//! every pipe's bytes cut into drawn pieces and every ready event (a report chunk, an output
//! chunk, a close, a reap) of every child delivered in an order the tape draws. The oracle:
//! never more than `width` children at once; each row's result arrives exactly once, with its
//! row; each is the one its script must give. Controls: [`Plant::TrustTornReport`] (the digest
//! is not checked) and [`Plant::KilledReportStands`] (a killed child's report counts) are each
//! caught.
//!
//! Expected lines (`cargo test -p blaze-run zygote`): every test `... ok`; the controls print
//! nothing of their own (blaze-sim's `control` passes when the plant is caught with the text).

use std::collections::VecDeque;

use blaze_own::blaze_int::{Cast, idx};
use blaze_sim::{Broke, Config, Tape, check, control};

use super::{harness, key, oracle};
use crate::Plant;
use crate::child::{Child, ChildError, Ending, Spec, Step, read_name, seatbelt};
use crate::guarded::GuardedVec;
use crate::oscall::{Access, Allowed, Asked, Class, Clock, Kind, Observe, Op, Peer, RULES, Site, Where, classify, key as op_key, rule};
use crate::plan::{Exit, Failure, NotKept};
use crate::postings::{FnName, ReadName};
use crate::result::{Ended, OUTPUT_CAP, Place, Refusal, TEXT_CAP};
use crate::test_support::{must_ok, must_some};
use crate::wire::{self, Frame, HEADER, Message, Outcome, Report, STACKS_CAP, WireError, encode_stacks_into};
use crate::zygote::{ChildId, Effect, ForkError, GRACE, Gate, How, Pool, PoolError, Said, Status, Stream, width};
use crate::{Nanos, TestId};

const ROWS: usize = 10;
const BUDGET: Nanos = Nanos(1_000_000_000);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Script {
    Pass,
    Panic,
    ExitNoReport { code: i32 },
    /// A whole report cut to its first `keep` bytes, then exit 0.
    Cut { keep: usize },
    /// A whole report with one digest byte changed, then exit 0.
    BadDigest,
    Signal { number: i32 },
    Hang { answers: bool },
    /// A whole pass report written half a grace after the deadline; then it waits to be killed.
    SlowPass,
    /// A pass, but something it started holds its output pipe until its group is killed.
    Leftover,
}

fn entered_of(row: u32) -> [FnName; 2] {
    [FnName(key(u64::from(row) + 1)), FnName(key(u64::from(row) + 1_000))]
}

fn message_of(row: u32) -> String {
    format!("boom in row {row}")
}

fn report_of(row: u32, panics: bool) -> GuardedVec<'static, u8> {
    let message = message_of(row);
    let entered = entered_of(row);
    let reads = [ReadName(key(77))];
    let outcome = match panics {
        true => Outcome::Panicked { message: &message, at: Some(Place { item: FnName(key(9)), offset: 12 }) },
        false => Outcome::Returned,
    };
    let report = Report { row, outcome, keep: Ok(()), entered: &entered, reads: &reads };
    must_ok(wire::encode(&report, blaze_own::testing::heap().alloc()), "a sim report encodes")
}

fn draw_script(tape: &Tape, report_len: usize) -> Script {
    match tape.below(9, "script") {
        0 => Script::Pass,
        1 => Script::Panic,
        2 => Script::ExitNoReport { code: [0, 1, 101][tape.index(3, "exit code")] },
        3 => Script::Cut { keep: tape.index(report_len, "cut at") },
        4 => Script::BadDigest,
        5 => Script::Signal { number: [6, 11][tape.index(2, "signal")] },
        6 => Script::Hang { answers: tape.coin("answers stacks") },
        7 => Script::SlowPass,
        _ => Script::Leftover,
    }
}

#[derive(Clone, Debug)]
enum Ev {
    Bytes(GuardedVec<'static, u8>),
    Close,
    Exit(Status),
}

/// One scripted child: three ordered queues (its report pipe, its output pipe, its reap), each
/// event with the time it is ready.
struct Sim {
    row: u32,
    pid: ChildId,
    script: Script,
    report: VecDeque<(Nanos, Ev)>,
    output: VecDeque<(Nanos, Ev)>,
    exit: VecDeque<(Nanos, Ev)>,
    ended: bool,
    report_closed: bool,
    output_closed: bool,
}

fn chunks(tape: &Tape, at: Nanos, bytes: &[u8], into: &mut VecDeque<(Nanos, Ev)>) {
    let mut from = 0;
    while from < bytes.len() {
        let len = 1 + tape.index((bytes.len() - from).min(97), "chunk");
        into.push_back((at, Ev::Bytes(GuardedVec::from_iter(bytes[from..from + len].iter().copied()))));
        from += len;
    }
}

impl Sim {
    fn start(tape: &Tape, row: u32, pid: ChildId, script: Script, now: Nanos) -> Sim {
        let mut sim = Sim {
            row,
            pid,
            script,
            report: VecDeque::new(),
            output: VecDeque::new(),
            exit: VecDeque::new(),
            ended: false,
            report_closed: false,
            output_closed: false,
        };
        let t = Nanos(now.0 + tape.below(BUDGET.0 / 2, "when it ends"));
        let output = GuardedVec::from_iter(core::iter::repeat_n(b'o', tape.index(300, "output length")));
        chunks(tape, t, &output, &mut sim.output);
        let pass = report_of(row, false);
        let end = |sim: &mut Sim, at: Nanos, status: Status| {
            sim.report.push_back((at, Ev::Close));
            sim.output.push_back((at, Ev::Close));
            sim.exit.push_back((at, Ev::Exit(status)));
        };
        match script {
            Script::Pass => {
                chunks(tape, t, &pass, &mut sim.report);
                end(&mut sim, t, Status::Exited { code: 0 });
            }
            Script::Panic => {
                chunks(tape, t, &report_of(row, true), &mut sim.report);
                end(&mut sim, t, Status::Exited { code: 0 });
            }
            Script::ExitNoReport { code } => end(&mut sim, t, Status::Exited { code }),
            Script::Cut { keep } => {
                chunks(tape, t, &pass[..keep], &mut sim.report);
                end(&mut sim, t, Status::Exited { code: 0 });
            }
            Script::BadDigest => {
                let mut bad = pass.clone();
                bad[HEADER - 1] ^= 0x40;
                chunks(tape, t, &bad, &mut sim.report);
                end(&mut sim, t, Status::Exited { code: 0 });
            }
            Script::Signal { number } => end(&mut sim, t, Status::Signaled { number }),
            Script::Hang { .. } => {}
            Script::SlowPass => {
                let late = Nanos(now.0 + BUDGET.0 + GRACE.0 / 2);
                chunks(tape, late, &pass, &mut sim.report);
            }
            Script::Leftover => {
                chunks(tape, t, &pass, &mut sim.report);
                sim.report.push_back((t, Ev::Close));
                sim.exit.push_back((t, Ev::Exit(Status::Exited { code: 0 })));
            }
        }
        sim
    }

    /// The pool asked for its stacks.
    fn stacks(&mut self, now: Nanos) {
        if self.script == (Script::Hang { answers: true }) && !self.report_closed {
            let mut buffer = [0u8; STACKS_CAP];
            let len = must_ok(encode_stacks_into(self.row, &[0x1000, 0x2000, 0x3000], &mut buffer), "stacks fit");
            self.report.push_back((Nanos(now.0 + GRACE.0 / 4), Ev::Bytes(GuardedVec::from_iter(buffer[..len].iter().copied()))));
        }
    }

    /// The pool killed its group: whatever is left of it ends now.
    fn kill(&mut self, now: Nanos) {
        let pending_close = |queue: &VecDeque<(Nanos, Ev)>| queue.iter().any(|(_, ev)| matches!(ev, Ev::Close));
        if !self.report_closed && !pending_close(&self.report) {
            // Nothing more of its own is written once it is dead.
            self.report.retain(|(at, _)| *at <= now);
            self.report.push_back((now, Ev::Close));
        }
        if !self.output_closed && !pending_close(&self.output) {
            self.output.retain(|(at, _)| *at <= now);
            self.output.push_back((now, Ev::Close));
        }
        if !self.ended && self.exit.is_empty() {
            self.exit.push_back((now, Ev::Exit(Status::Signaled { number: 9 })));
        }
    }

    fn earliest(&self) -> Option<Nanos> {
        [&self.report, &self.output, &self.exit].iter().filter_map(|queue| queue.front().map(|(at, _)| *at)).min()
    }
}

fn expect_ok(sim: &Sim, how: How, finished: &crate::zygote::Finished<'_>) -> Result<(), Broke> {
    let row = sim.row;
    let script = sim.script;
    let wrong = |what: &str| Broke::Oracle(format!("row {row} ({script:?}) {what}: it ended as {how:?}"));
    match (script, how) {
        (Script::Pass | Script::Leftover, How::Reported(Said::Returned)) => {
            oracle(finished.entered.as_slice() == entered_of(row).as_slice(), || format!("row {row}: entered names lost"))
        }
        (Script::Panic, How::Reported(Said::Panicked { at })) => {
            oracle(finished.text() == message_of(row) && at.is_some(), || format!("row {row}: the panic's message or place lost"))
        }
        (Script::ExitNoReport { code }, How::NoReport { code: got, torn: 0 }) if code == got => Ok(()),
        (Script::Cut { keep }, How::NoReport { code: 0, torn }) if torn == Cast::<usize, u64>::widen(keep) => Ok(()),
        (Script::BadDigest, How::NoReport { code: 0, .. }) => Ok(()),
        (Script::BadDigest, How::Reported(_)) => Err(wrong("took a torn report")),
        (Script::Signal { number }, How::Signal { number: got }) if number == got => Ok(()),
        (Script::Hang { answers }, How::TimedOut { after }) => {
            oracle(after >= BUDGET, || format!("row {row}: killed {} ns in, before its deadline", after.0))?;
            oracle(finished.stacks.is_empty() != answers, || format!("row {row}: stacks {:?}, answers {answers}", finished.stacks.as_slice()))
        }
        (Script::SlowPass, How::TimedOut { after }) => oracle(after >= BUDGET, || format!("row {row}: killed before its deadline")),
        (Script::Hang { .. } | Script::SlowPass, _) => Err(wrong("a run past its deadline counted as")),
        (Script::Pass | Script::Leftover | Script::Panic | Script::ExitNoReport { .. }
        | Script::Cut { .. } | Script::BadDigest | Script::Signal { .. }, _) => Err(wrong("ended unlike its script")),
    }
}

fn run_with(tape: &Tape, plant: Plant, width_now: u32) -> Result<(), Broke> {
    let pass_len = report_of(0, false).len();
    let scripts: GuardedVec<'static, Script> = (0..ROWS).map(|_| draw_script(tape, pass_len)).collect();
    let mut pool = Pool::new(width_now, blaze_own::testing::heap().alloc()).map_err(harness)?;
    pool.plant = plant;
    for row in 0..u32::try_from(ROWS).map_err(harness)? {
        pool.ask(row, TestId(key(u64::from(row) + 500)), BUDGET).map_err(harness)?;
    }
    let mut sims: GuardedVec<'static, Sim> = GuardedVec::default();
    let mut seen = [false; ROWS];
    let mut now = Nanos(0);
    let mut next_pid = 100u32;
    let mut out: GuardedVec<'static, Effect> = GuardedVec::new_in(blaze_own::testing::heap().alloc());
    for _ in 0..200_000 {
        pool.pump(&mut out);
        pool.tick(now, &mut out);
        oracle(pool.running() <= idx(width_now), || format!("{} children at width {width_now}", pool.running()))?;
        for effect in out.drain(..) {
            match effect {
                Effect::Fork { row } => {
                    let pid = ChildId(next_pid);
                    next_pid += 1;
                    pool.forked(row, pid, now).map_err(harness)?;
                    sims.push(Sim::start(tape, row, pid, scripts[idx(row)], now));
                }
                Effect::Stacks { child } => {
                    let sim = sims.iter_mut().find(|sim| sim.pid == child).ok_or_else(|| harness("stacks of no child"))?;
                    sim.stacks(now);
                }
                Effect::Kill { child } => {
                    let sim = sims.iter_mut().find(|sim| sim.pid == child).ok_or_else(|| harness("kill of no child"))?;
                    sim.kill(now);
                }
            }
        }
        while let Some(finished) = pool.next_finished() {
            let row = idx(finished.row);
            oracle(row < ROWS && !seen[row], || format!("row {row}'s result arrived twice"))?;
            seen[row] = true;
            let sim = sims.iter().find(|sim| sim.row == finished.row).ok_or_else(|| harness("a result of no child"))?;
            expect_ok(sim, finished.how, &finished)?;
        }
        if pool.idle() {
            return oracle(seen.iter().all(|seen| *seen), || format!("rows never ended: {seen:?}"));
        }
        // Every ready head of every child's three queues; the tape picks one.
        let mut ready: GuardedVec<'static, (usize, usize)> = GuardedVec::default();
        for (at, sim) in sims.iter().enumerate() {
            for (which, queue) in [&sim.report, &sim.output, &sim.exit].into_iter().enumerate() {
                if queue.front().is_some_and(|(when, _)| *when <= now) {
                    ready.push((at, which));
                }
            }
        }
        let Some(&(at, which)) = tape.pick(&ready, "next event") else {
            let soonest = sims.iter().filter_map(Sim::earliest).chain(pool.next_wake()).min();
            match soonest {
                Some(next) if next > now => now = next,
                Some(_) => {}
                None => return Err(harness("nothing ready, nothing due, and the pool is not idle")),
            }
            continue;
        };
        let sim = &mut sims[at];
        let pid = sim.pid;
        let (_, ev) = match which {
            0 => sim.report.pop_front(),
            1 => sim.output.pop_front(),
            _ => sim.exit.pop_front(),
        }
        .ok_or_else(|| harness("a ready queue was empty"))?;
        let stream = if which == 0 { Stream::Report } else { Stream::Output };
        match ev {
            Ev::Bytes(bytes) => pool.bytes(pid, stream, &bytes, now, &mut out).map_err(harness)?,
            Ev::Close => {
                match stream {
                    Stream::Report => sim.report_closed = true,
                    Stream::Output => sim.output_closed = true,
                }
                pool.closed(pid, stream, now).map_err(harness)?;
            }
            Ev::Exit(status) => {
                sim.ended = true;
                pool.exited(pid, status, now, &mut out).map_err(harness)?;
            }
        }
    }
    Err(harness("the pool never went idle"))
}

fn run(tape: &Tape, plant: Plant) -> Result<(), Broke> {
    let width_now = 1 + u32::try_from(tape.below(5, "width")).map_err(harness)?;
    run_with(tape, plant, width_now)
}

/// The invariant: every test row finishes once with its child's verified report digest or typed non-pass outcome, never counting a killed or corrupt child as passed.
#[test]
fn each_row_ends_once_with_the_result_its_child_gives() {
    check(Config::cases(500), |tape| run(tape, Plant::None));
}

#[test]
fn ten_tests_at_width_four_end_in_any_order_each_once() {
    check(Config::cases(300), |tape| run_with(tape, Plant::None, 4));
}

#[test]
fn the_oracle_catches_a_report_taken_without_its_digest() {
    control(Config::cases(4_000), Plant::None, Plant::TrustTornReport, "took a torn report", run);
}

#[test]
fn the_oracle_catches_a_killed_child_counted_as_passed() {
    control(Config::cases(4_000), Plant::None, Plant::KilledReportStands, "past its deadline counted as", run);
}

#[test]
fn pending_rows_follow_decisions_even_when_reaping_lags() {
    let mut pool = must_ok(Pool::new(1, blaze_own::testing::heap().alloc()), "width 1");
    let mut out = GuardedVec::default();
    let test = TestId(key(1));
    for row in 0..1024 {
        must_ok(pool.ask(row, test, BUDGET), "queued once");
    }
    assert_eq!(pool.running(), 0);
    assert_eq!(pool.ask(1023, test, BUDGET), Err(PoolError::TwoAsked { row: 1023 }));
    pool.pump(&mut out);
    assert_eq!(pool.running(), 1);
    assert_eq!(pool.ask(0, test, BUDGET), Err(PoolError::TwoAsked { row: 0 }));
    must_ok(pool.forked(0, ChildId(1), Nanos(0)), "forked");
    pool.tick(BUDGET, &mut out);
    pool.tick(BUDGET.after(GRACE), &mut out);
    pool.tick(BUDGET.after(GRACE).after(GRACE), &mut out);
    assert_eq!(must_some(pool.next_finished(), "decided").row, 0);
    assert_eq!(pool.running(), 0);
    must_ok(pool.ask(0, test, BUDGET), "may ask again after decision");
    must_ok(pool.exited(ChildId(1), Status::Signaled { number: 9 }, Nanos(u64::MAX), &mut out), "late reap");
    assert_eq!(pool.ask(0, test, BUDGET), Err(PoolError::TwoAsked { row: 0 }));
    pool.pump(&mut out);
    assert_eq!(out.last(), Some(&Effect::Fork { row: 1 }));
}

#[test]
fn duplicate_reports_cannot_trigger_early_stack_completion() {
    let mut bytes = report_of(0, false).repeat(3);
    let mut stacks = [0; STACKS_CAP];
    let len = must_ok(encode_stacks_into(0, &[42], &mut stacks), "stacks");
    bytes.extend_from_slice(&stacks[..len]);
    for malformed in [bytes, stacks[..len].repeat(2)] {
        let mut pool = must_ok(Pool::new(1, blaze_own::testing::heap().alloc()), "width 1");
        let mut out = GuardedVec::default();
        let child = ChildId(1);
        must_ok(pool.ask(0, TestId(key(1)), BUDGET), "asked");
        pool.pump(&mut out);
        must_ok(pool.forked(0, child, Nanos(0)), "forked");
        pool.tick(BUDGET, &mut out);
        out.clear();
        must_ok(pool.bytes(child, Stream::Report, &malformed, BUDGET, &mut out), "malformed stream");
        assert!(out.is_empty());
        pool.tick(BUDGET.after(GRACE), &mut out);
        assert_eq!(out.as_slice(), &[Effect::Kill { child }]);
        must_ok(pool.exited(child, Status::Signaled { number: 9 }, BUDGET.after(GRACE), &mut out), "reap");
        assert_eq!(out.as_slice(), &[Effect::Kill { child }]);
    }
}

#[test]
fn reap_before_tick_obeys_deadline_even_if_pipes_close_later() {
    for now in [Nanos(BUDGET.0 - 1), BUDGET, Nanos(BUDGET.0 + 1)] {
        let mut pool = must_ok(Pool::new(1, blaze_own::testing::heap().alloc()), "width 1");
        let mut out = GuardedVec::default();
        let child = ChildId(1);
        must_ok(pool.ask(0, TestId(key(1)), BUDGET), "asked");
        pool.pump(&mut out);
        must_ok(pool.forked(0, child, Nanos(0)), "forked");
        must_ok(pool.bytes(child, Stream::Report, &report_of(0, false), now, &mut out), "report");
        must_ok(pool.exited(child, Status::Exited { code: 0 }, now, &mut out), "reap");
        must_ok(pool.closed(child, Stream::Report, now.after(GRACE)), "close");
        must_ok(pool.closed(child, Stream::Output, now.after(GRACE)), "close");
        let expected = if now < BUDGET { How::Reported(Said::Returned) } else { How::TimedOut { after: now } };
        assert_eq!(must_some(pool.next_finished(), "decided").how, expected);
        assert!(pool.idle());
    }
}

/// One child, its report cut at every byte, then exit 0: never a pass, always "no report" with
/// the bytes that came.
#[test]
fn a_report_cut_at_every_byte_is_no_report() {
    let whole = report_of(3, true);
    for keep in 0..whole.len() {
        let mut pool = must_ok(Pool::new(1, blaze_own::testing::heap().alloc()), "width 1");
        let mut out: GuardedVec<'static, Effect> = GuardedVec::new_in(blaze_own::testing::heap().alloc());
        must_ok(pool.ask(3, TestId(key(3)), BUDGET), "asked");
        pool.pump(&mut out);
        assert_eq!(out.as_slice(), &[Effect::Fork { row: 3 }]);
        let child = ChildId(7);
        must_ok(pool.forked(3, child, Nanos(0)), "forked");
        must_ok(pool.bytes(child, Stream::Report, &whole[..keep], Nanos(1), &mut out), "bytes");
        must_ok(pool.closed(child, Stream::Report, Nanos(2)), "closed");
        must_ok(pool.closed(child, Stream::Output, Nanos(2)), "closed");
        must_ok(pool.exited(child, Status::Exited { code: 0 }, Nanos(3), &mut out), "reaped");
        let finished = must_some(pool.next_finished(), "one result");
        assert_eq!(finished.how, How::NoReport { code: 0, torn: Cast::<usize, u64>::widen(keep) }, "cut at {keep}");
        assert_eq!(finished.exit(), Exit::NoReport { code: 0 });
        assert!(pool.idle());
    }
}

/// The plan's verdicts map onto the result record's endings, and a pair that does not fit is
/// refused by name.
#[test]
fn a_result_gives_the_plan_its_exit_and_the_record_its_ending() {
    let mut pool = must_ok(Pool::new(2, blaze_own::testing::heap().alloc()), "width 2");
    let mut out: GuardedVec<'static, Effect> = GuardedVec::new_in(blaze_own::testing::heap().alloc());
    must_ok(pool.ask(0, TestId(key(1)), BUDGET), "asked");
    assert_eq!(pool.ask(0, TestId(key(1)), BUDGET), Err(PoolError::TwoAsked { row: 0 }));
    pool.pump(&mut out);
    must_ok(pool.forked(0, ChildId(1), Nanos(0)), "forked");
    must_ok(pool.bytes(ChildId(1), Stream::Output, b"hello\n", Nanos(1), &mut out), "output");
    must_ok(pool.bytes(ChildId(1), Stream::Report, &report_of(0, true), Nanos(1), &mut out), "report");
    must_ok(pool.exited(ChildId(1), Status::Exited { code: 0 }, Nanos(2), &mut out), "reaped");
    must_ok(pool.closed(ChildId(1), Stream::Report, Nanos(3)), "closed");
    must_ok(pool.closed(ChildId(1), Stream::Output, Nanos(3)), "closed");
    let finished = must_some(pool.next_finished(), "a result");
    assert_eq!(finished.exit(), Exit::Panicked { text: "boom in row 0" });
    let ended = must_ok(finished.ended(Failure::Panicked), "fits");
    assert!(matches!(ended, Ended::Panicked { message: "boom in row 0", at: Some(_) }));
    assert!(finished.ended(Failure::DidNotPanic).is_err());
    let captured = finished.captured();
    assert_eq!((captured.total, captured.tail), (6, &b"hello\n"[..]));
}

#[test]
fn output_keeps_its_last_bytes_and_counts_all() {
    let mut pool = must_ok(Pool::new(1, blaze_own::testing::heap().alloc()), "width 1");
    let mut out: GuardedVec<'static, Effect> = GuardedVec::new_in(blaze_own::testing::heap().alloc());
    must_ok(pool.ask(0, TestId(key(1)), BUDGET), "asked");
    pool.pump(&mut out);
    must_ok(pool.forked(0, ChildId(1), Nanos(0)), "forked");
    let mut all = GuardedVec::default();
    for n in 0..5 * OUTPUT_CAP / 1000 {
        let piece = [must_ok(u8::try_from(n % 251), "residue below 251"); 1000];
        all.extend_from_slice(&piece);
        must_ok(pool.bytes(ChildId(1), Stream::Output, &piece, Nanos(1), &mut out), "output");
    }
    must_ok(pool.closed(ChildId(1), Stream::Report, Nanos(2)), "closed");
    must_ok(pool.closed(ChildId(1), Stream::Output, Nanos(2)), "closed");
    must_ok(pool.exited(ChildId(1), Status::Exited { code: 3 }, Nanos(3), &mut out), "reaped");
    let finished = must_some(pool.next_finished(), "a result");
    let captured = finished.captured();
    assert!(finished.ended(Failure::NoReport { code: 0 }).is_err());
    assert_eq!(captured.total, Cast::<usize, u64>::widen(all.len()));
    assert_eq!(captured.tail, &all[all.len() - OUTPUT_CAP..]);
    assert_eq!(captured.digest, blaze_blake3::hash(&all));
}

#[test]
fn the_gate_forks_only_as_one_thread() {
    let mut gate = Gate::new();
    assert!(gate.check(1).is_ok());
    assert!(gate.check(1).is_ok());
    assert_eq!(gate.check(3).map(|_| ()), Err(ForkError::Threads { count: 3, forks: 2 }));
    assert_eq!(gate.forks(), 2);
    assert_eq!(width(10, None), Ok(10));
    assert_eq!(width(0, None), Ok(1));
    assert_eq!(width(10, Some(2)), Ok(2));
    assert_eq!(width(10, Some(0)), Err(PoolError::NoWidth));
}

// The form on descriptor 3.

fn sample() -> (GuardedVec<'static, FnName>, GuardedVec<'static, ReadName>) {
    (GuardedVec::from_iter([FnName(key(1)), FnName(key(2)), FnName(key(9))]), GuardedVec::from_iter([ReadName(key(4)), ReadName(key(5))]))
}

#[test]
fn a_report_round_trips_and_every_cut_and_every_flip_is_refused() {
    let (entered, reads) = sample();
    let place = Some(Place { item: FnName(key(3)), offset: 40 });
    let outcomes = [
        Outcome::Returned,
        Outcome::Panicked { message: "it went bang ü", at: place },
        Outcome::Panicked { message: "", at: None },
        Outcome::Refused { refusal: Refusal::Write, what: "/etc/passwd" },
    ];
    for (n, outcome) in outcomes.into_iter().enumerate() {
        let keep = if n == 1 { Err(NotKept::Clock) } else { Ok(()) };
        let report = Report { row: 6, outcome, keep, entered: &entered, reads: &reads };
        let bytes = must_ok(wire::encode(&report, blaze_own::testing::heap().alloc()), "encodes");
        let bytes = bytes.as_slice();
        let Ok(Message::Ended(back)) = wire::open(bytes) else { panic!("does not open: {:?}", wire::open(bytes)) };
        assert_eq!((back.row, back.outcome, back.keep), (6, outcome, keep));
        assert!(back.entered().eq(entered.iter().copied()));
        assert!(back.reads().eq(reads.iter().copied()));
        assert_eq!(wire::frame(bytes), Ok(Frame::Whole { len: bytes.len() }));
        for cut in 0..bytes.len() {
            assert!(wire::open(&bytes[..cut]).is_err(), "a report cut at {cut} opened");
            assert!(matches!(wire::frame(&bytes[..cut]), Ok(Frame::Need { .. })), "cut at {cut}");
        }
        for at in 0..bytes.len() {
            let mut flipped = GuardedVec::from_iter(bytes.iter().copied());
            flipped[at] ^= 0x01;
            assert!(wire::open(&flipped).is_err(), "a report with byte {at} changed opened");
        }
    }
}

#[test]
fn stacks_round_trip_without_allocating() {
    let mut buffer = [0u8; STACKS_CAP];
    let frames: GuardedVec<'static, u64> = (0..300).map(|n| 0x1_0000 + n * 4).collect();
    let len = must_ok(encode_stacks_into(2, &frames, &mut buffer), "fits");
    let Ok(Message::Stacks(back)) = wire::open(&buffer[..len]) else { panic!("stacks do not open") };
    assert_eq!(back.row, 2);
    assert!(back.frames().eq(frames[..wire::FRAMES_CAP].iter().copied()));
    let mut small = [0u8; 16];
    assert!(matches!(encode_stacks_into(2, &frames, &mut small), Err(WireError::Buffer { .. })));
}

#[test]
fn a_report_refuses_lists_out_of_order_and_lengths_over_their_caps() {
    let unsorted = [FnName(key(2)), FnName(key(1))];
    let report = Report { row: 0, outcome: Outcome::Returned, keep: Ok(()), entered: &unsorted, reads: &[] };
    assert!(matches!(wire::encode(&report, blaze_own::testing::heap().alloc()), Err(WireError::Order { .. })));
    let long = "x".repeat(TEXT_CAP + 1);
    let report = Report { row: 0, outcome: Outcome::Panicked { message: &long, at: None }, keep: Ok(()), entered: &[], reads: &[] };
    assert!(matches!(wire::encode(&report, blaze_own::testing::heap().alloc()), Err(WireError::TooLong { .. })));
    // A header that claims a body past the cap is refused before its body is waited for.
    let mut bytes = report_of(0, false);
    bytes[16..20].copy_from_slice(&u32::MAX.to_le_bytes());
    assert!(matches!(wire::frame(&bytes), Err(WireError::TooLong { .. })));
    assert!(matches!(wire::open(&bytes), Err(WireError::TooLong { cap: wire::ENDED_BODY_CAP, .. })));
    let mut stacks = [0; STACKS_CAP];
    must_ok(encode_stacks_into(0, &[], &mut stacks), "empty stacks");
    stacks[16..20].copy_from_slice(&must_ok(u32::try_from(STACKS_CAP), "stack limit").to_le_bytes());
    assert!(matches!(wire::open(&stacks), Err(WireError::TooLong { cap, .. }) if cap == STACKS_CAP - HEADER));
}

// The child.

#[test]
fn only_distinct_reads_count_against_the_child_limit() {
    let alloc = blaze_own::testing::heap().alloc();
    let spec = Spec { row: 1, temp: "/tmp/t1", env: &[], control: None };
    let mut child = must_ok(Child::new(spec, alloc), "a good spec");
    while child.next().is_some() {}
    for n in 0..crate::oscall::MAX_READS_PER_TEST {
        assert_eq!(child.saw(Op::Env { name: &format!("VAR_{n}") }), Allowed::Go);
    }
    assert_eq!(child.saw(Op::Env { name: "VAR_0" }), Allowed::Go);
    assert_eq!(child.keep(), Ok(()));
    assert_eq!(child.saw(Op::Env { name: "EXTRA" }), Allowed::Go);
    let bytes = must_ok(child.report(Ending::Returned, &mut [], alloc), "bounded report");
    let Ok(Message::Ended(back)) = wire::open(bytes.as_slice()) else { panic!("expected a complete report") };
    assert_eq!(back.reads_len(), crate::oscall::MAX_READS_PER_TEST);
    assert_eq!(back.keep, Err(NotKept::Untraced));
}

#[test]
fn a_child_takes_its_steps_in_order_and_reports_once() {
    let env = [("HOME", "/nonexistent"), ("PATH", "/usr/bin")];
    let spec = Spec { row: 4, temp: "/tmp/blaze-test/t4", env: &env, control: None };
    let mut child = must_ok(Child::new(spec, blaze_own::testing::heap().alloc()), "a good spec");
    let mut names = GuardedVec::default();
    while let Some(step) = child.next() {
        names.push(step.index());
        if let Step::Sandbox { profile } = step {
            assert!(profile.contains("(deny default)") && profile.contains("(subpath \"/tmp/blaze-test/t4\")"));
            assert!(profile.contains("(allow file-write* (subpath \"/tmp/blaze-test/t4\") (subpath \"/private/tmp\") (literal \"/dev/null\"))"));
            assert!(profile.contains("(allow network-bind (local ip \"localhost:*\") (subpath \"/tmp/blaze-test/t4\") (subpath \"/private/tmp\"))"));
            assert!(profile.contains("(allow network-inbound (local ip \"localhost:*\") (subpath \"/tmp/blaze-test/t4\") (subpath \"/private/tmp\"))"));
            assert!(profile.contains("(allow network-outbound (remote ip \"localhost:*\") (subpath \"/tmp/blaze-test/t4\") (subpath \"/private/tmp\"))"));
        }
    }
    assert_eq!(names.as_slice(), &[0, 1, 2, 3, 4, 5, 7]);
    assert!(child.running());
    assert_eq!(child.saw(Op::Open { at: Where::Root("Cargo.toml"), access: Access::Read }), Allowed::Go);
    assert_eq!(child.saw(Op::Clock(Clock::Wall)), Allowed::Go);
    assert_eq!(child.saw(Op::Spawn { program: "/bin/sh" }), Allowed::Go);
    assert_eq!(child.keep(), Err(NotKept::Clock));
    let mut entered = [FnName(key(5)), FnName(key(1)), FnName(key(5))];
    let bytes = must_ok(child.report(Ending::Returned, &mut entered, blaze_own::testing::heap().alloc()), "reports");
    let Ok(Message::Ended(back)) = wire::open(bytes.as_slice()) else { panic!("the child's report does not open") };
    assert!(back.entered().eq([FnName(key(1)), FnName(key(5))]));
    assert!(back.reads().eq([read_name(&Asked::File("Cargo.toml"))]));
    assert_eq!(back.keep, Err(NotKept::Clock));
    assert!(child.report(Ending::Returned, &mut [], blaze_own::testing::heap().alloc()).is_err());
}

#[test]
fn a_refusal_decides_the_outcome_and_a_bad_spec_is_refused_before_the_fork() {
    let spec = Spec { row: 1, temp: "/tmp/t1", env: &[], control: Some("/tmp/launcher.sock") };
    let mut child = must_ok(Child::new(spec, blaze_own::testing::heap().alloc()), "a good spec");
    let mut steps = GuardedVec::default();
    while let Some(step) = child.next() {
        steps.push(step.index());
    }
    assert_eq!(steps.as_slice(), &[0, 1, 2, 3, 4, 5, 6, 7]);
    assert_eq!(child.saw(Op::Open { at: Where::Outside("/etc/hosts"), access: Access::Write }), Allowed::Stop);
    let bytes = must_ok(child.report(Ending::Panicked { message: "io error", at: None }, &mut [], blaze_own::testing::heap().alloc()), "reports");
    let Ok(Message::Ended(back)) = wire::open(bytes.as_slice()) else { panic!("does not open") };
    assert_eq!(back.outcome, Outcome::Refused { refusal: Refusal::Write, what: "/etc/hosts" });

    let unsorted = [("PATH", "/usr/bin"), ("HOME", "/h")];
    let bad = |spec| Child::new(spec, blaze_own::testing::heap().alloc()).err();
    assert_eq!(bad(Spec { row: 0, temp: "/tmp/t", env: &unsorted, control: None }), Some(ChildError::EnvOrder { at: 1 }));
    assert_eq!(bad(Spec { row: 0, temp: "/tmp/t", env: &[("TMPDIR", "/x")], control: None }), Some(ChildError::EnvTemp));
    assert_eq!(bad(Spec { row: 0, temp: "tmp/t", env: &[], control: None }), Some(ChildError::NotCanonical { path: "tmp/t" }));
    assert_eq!(bad(Spec { row: 0, temp: "/tmp/../t", env: &[], control: None }), Some(ChildError::NotCanonical { path: "/tmp/../t" }));
    assert!(matches!(seatbelt("/tmp/a\"b", None, blaze_own::testing::heap().alloc()), Err(ChildError::Unsayable { .. })));
}

// The classifier.

/// Every operation form the wrappers can give, for the coverage check.
fn every_op() -> GuardedVec<'static, Op<'static>> {
    let places = [Where::Root("src/a.txt"), Where::Temp, Where::Constant, Where::Random, Where::Outside("/etc/hosts")];
    let mut ops = GuardedVec::default();
    for at in places {
        ops.push(Op::Open { at, access: Access::Read });
        ops.push(Op::Open { at, access: Access::Write });
        ops.push(Op::Stat { at });
        ops.push(Op::ReadDir { at });
        ops.push(Op::Change { at });
        ops.push(Op::Connect { peer: Peer::Unix(at) });
    }
    ops.extend([
        Op::Clock(Clock::Wall),
        Op::Clock(Clock::Monotonic),
        Op::Clock(Clock::Cpu),
        Op::Env { name: "RUST_LOG" },
        Op::Random,
        Op::Connect { peer: Peer::OwnLoopback },
        Op::Connect { peer: Peer::HostLoopback },
        Op::Connect { peer: Peer::Remote("203.0.113.9:443") },
        Op::Bind { loopback: true },
        Op::Bind { loopback: false },
        Op::Spawn { program: "/bin/sh" },
        Op::UnseenDescriptor,
        Op::Foreign { symbol: "SecRandomCopyBytes" },
    ]);
    ops
}

#[test]
fn the_table_covers_every_op_once() {
    for (n, (kind, site, _)) in RULES.iter().enumerate() {
        let twice = RULES[n + 1..].iter().any(|(k, s, _)| k == kind && s == site);
        assert!(!twice, "({kind:?}, {site:?}) has two rows");
    }
    for op in every_op() {
        let (kind, site, _) = op_key(&op);
        assert!(rule(kind, site).is_some(), "{op:?} has no row");
    }
    assert_eq!(RULES.len(), every_op().len() + 1); // + (Spawn, WorkspaceBinary): only key_with with binaries gives it
}

#[test]
fn the_classifier_follows_its_table() {
    let rows: [(Op<'static>, Class<'static>); 16] = [
        (Op::Open { at: Where::Root("tests/data/x.json"), access: Access::Read }, Class::Ask(Asked::File("tests/data/x.json"))),
        (Op::Open { at: Where::Temp, access: Access::Write }, Class::Own),
        (Op::Open { at: Where::Root("out.txt"), access: Access::Write }, Class::Refused { refusal: Refusal::Write, what: "out.txt" }),
        (Op::Open { at: Where::Outside("/etc/hosts"), access: Access::Read }, Class::Ask(Asked::OutsideFile("/etc/hosts"))),
        (Op::Open { at: Where::Random, access: Access::Read }, Class::Own),
        (Op::Stat { at: Where::Root("src") }, Class::Ask(Asked::Facts("src"))),
        (Op::ReadDir { at: Where::Root("tests") }, Class::Ask(Asked::Listing("tests"))),
        (Op::Change { at: Where::Outside("/var/tmp/x") }, Class::Refused { refusal: Refusal::Write, what: "/var/tmp/x" }),
        (Op::Clock(Clock::Monotonic), Class::Own),
        (Op::Env { name: "HOME" }, Class::Ask(Asked::Var("HOME"))),
        (Op::Random, Class::Own),
        (Op::Connect { peer: Peer::OwnLoopback }, Class::Own),
        (Op::Connect { peer: Peer::HostLoopback }, Class::NotKept(NotKept::Network)),
        (Op::Connect { peer: Peer::Remote("203.0.113.9:443") }, Class::Refused { refusal: Refusal::Connect, what: "203.0.113.9:443" }),
        (Op::Spawn { program: "/usr/bin/git" }, Class::NotKept(NotKept::Foreign)),
        (Op::UnseenDescriptor, Class::NotKept(NotKept::Descriptor)),
    ];
    for (op, want) in rows {
        assert_eq!(classify(&op), want, "{op:?}");
    }
    // Sites and kinds no op gives have no row, and are refused by name, never guessed.
    assert_eq!(rule(Kind::ClockWall, Site::Root), None);
    // A file and a variable of one name are two reads.
    assert_ne!(read_name(&Asked::File("HOME")), read_name(&Asked::Var("HOME")));
}

#[test]
fn process_mode_parses_known_values_and_refuses_unknown() {
    use crate::zygote::ProcessMode;

    assert_eq!(ProcessMode::default(), ProcessMode::PerTest);
    assert_eq!(ProcessMode::parse(""), Some(ProcessMode::PerTest));
    assert_eq!(ProcessMode::parse("per-test"), Some(ProcessMode::PerTest));
    assert_eq!(ProcessMode::parse("one"), Some(ProcessMode::One));
    assert_eq!(ProcessMode::parse("threads"), None);
    assert_eq!(ProcessMode::parse("ONE"), None);
    assert_eq!(ProcessMode::PerTest.as_str(), "per-test");
    assert_eq!(ProcessMode::One.as_str(), "one");
}
