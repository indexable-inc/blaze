//! Tests and deterministic simulation proofs for `blaze-machine`:
//! 1. Real explicit `HttpExchange` transport machine (partial sends, partial reads, `Race<Recv, Timer>`
//!    timeout, mandatory linear `Close` on BOTH `Ok` and `Err` paths) driven by `Script` + `blaze-sim`,
//!    with planted-bug controls (short-send bug and skipped-close-on-error bug).
//! 2. `TaskFrame` zero-`Pin` cross-thread move with `CompactVec` + DMA-drain cancellation DST with
//!    planted-bug control (`ResetWhileDmaInFlight`).
//! 3. `Batch<R, 4>` fan-out request and `Call` / `run_sub` sub-machine composition.

use core::num::NonZeroU32;

use blaze_own::cap::{CompactVec, Vec};
use blaze_own::testing::heap;
use blaze_own::{Arena, BrandedAlloc, DropWith, Erased, FixedString, Inline};
use blaze_sim::{Broke, Config};

use crate::{
    Batch, BatchReady, BufferRing, CancelAction, CancelReason, Chain, ChainOutcome,
    CompiledMachine, CompiledResultMachine, DO_STATUS_ASK, DO_STATUS_DONE, DoStatus, DoStep,
    DoWorkflow, DriveError, DriveOpts, EdgeKind, FixedVec, FnDoWorkflow, GraceBudget, GraphEdge,
    GraphError, GraphPlant, HandleOp, HandleSlot, Handler, Join, LeaseError, LeasePlant, LeasedBuf,
    Machine, MachineGraph, Perform, Race, RaceOutcome, RecordHandler, Request, ReturnBuf,
    RingBufId, RingGroupId, ScopeBudget, Script, ScriptError, StateId, StateNode, Stopped,
    TaskFrame, TaskFramePlant, TranscriptEntry, Turn, decode_do_status, drive, drive_do,
    drive_do_result, emit_lean, run_sub, verify_graph, verify_graph_with, with_brand,
};

// ---------------------------------------------------------------------------
// 1. Real explicit transport machine (`HttpExchange`) with planted-bug controls
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct ConnToken {
    slot: u32,
    generation: NonZeroU32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum TransportReq {
    Send { conn: ConnToken, offset: usize, len: usize },
    RecvWithTimeout { conn: ConnToken, timeout_ms: u32 },
    Close { conn: ConnToken },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum NetErr {
    Reset,
    TimedOut,
    CloseFailed,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum TransportAns {
    Sent(Result<usize, NetErr>),
    RecvOrTimeout(RaceOutcome<Result<usize, NetErr>, ()>),
    Closed(Result<(), NetErr>),
}

impl Request for TransportReq {
    type Answer<'s> = TransportAns;
}

#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
enum ExchangePlant {
    #[default]
    None,
    /// Planted bug: assume full send on partial write (`sent = total_len` instead of `sent + n`).
    IgnoreShortSend,
    /// Planted bug: return `Fail(err)` directly on send/recv error without closing `conn`.
    SkipCloseOnError,
}

enum HttpExchange {
    Init { conn: ConnToken, req_len: usize, resp_target: usize, plant: ExchangePlant },
    Sending { conn: ConnToken, sent: usize, req_len: usize, resp_target: usize, plant: ExchangePlant },
    Receiving { conn: ConnToken, got: usize, resp_target: usize, plant: ExchangePlant },
    Closing { outcome: Result<usize, NetErr> },
}

impl HttpExchange {
    fn new(conn: ConnToken, req_len: usize, resp_target: usize, plant: ExchangePlant) -> Self {
        Self::Init { conn, req_len, resp_target, plant }
    }
}

impl Machine for HttpExchange {
    type Req = TransportReq;
    type Out = usize;
    type Err = NetErr;

    fn start(self, _cx: &mut ()) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
        match self {
            HttpExchange::Init { conn, req_len, resp_target, plant } => Turn::Ask {
                request: TransportReq::Send { conn, offset: 0, len: req_len },
                next: HttpExchange::Sending { conn, sent: 0, req_len, resp_target, plant },
            },
            HttpExchange::Sending { .. } | HttpExchange::Receiving { .. }
            | HttpExchange::Closing { .. } => unreachable!("start called on non-Init state"),
        }
    }

    fn resume(self, answer: TransportAns, _cx: &mut ()) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
        match (self, answer) {
            (
                HttpExchange::Sending { conn, sent, req_len, resp_target, plant },
                TransportAns::Sent(Ok(n)),
            ) => {
                let next_sent = if plant == ExchangePlant::IgnoreShortSend {
                    req_len
                } else {
                    sent.saturating_add(n)
                };
                if next_sent < req_len {
                    Turn::Ask {
                        request: TransportReq::Send { conn, offset: next_sent, len: req_len - next_sent },
                        next: HttpExchange::Sending { conn, sent: next_sent, req_len, resp_target, plant },
                    }
                } else {
                    Turn::Ask {
                        request: TransportReq::RecvWithTimeout { conn, timeout_ms: 500 },
                        next: HttpExchange::Receiving { conn, got: 0, resp_target, plant },
                    }
                }
            }
            (
                HttpExchange::Sending { conn, plant, .. },
                TransportAns::Sent(Err(e)),
            ) => {
                if plant == ExchangePlant::SkipCloseOnError {
                    Turn::Fail(e)
                } else {
                    Turn::Ask {
                        request: TransportReq::Close { conn },
                        next: HttpExchange::Closing { outcome: Err(e) },
                    }
                }
            }
            (
                HttpExchange::Receiving { conn, got, resp_target, plant },
                TransportAns::RecvOrTimeout(RaceOutcome::First(Ok(n))),
            ) => {
                let next_got = got.saturating_add(n);
                if next_got < resp_target && n > 0 {
                    Turn::Ask {
                        request: TransportReq::RecvWithTimeout { conn, timeout_ms: 500 },
                        next: HttpExchange::Receiving { conn, got: next_got, resp_target, plant },
                    }
                } else {
                    Turn::Ask {
                        request: TransportReq::Close { conn },
                        next: HttpExchange::Closing { outcome: Ok(next_got) },
                    }
                }
            }
            (
                HttpExchange::Receiving { conn, plant, .. },
                TransportAns::RecvOrTimeout(RaceOutcome::First(Err(e))),
            ) => {
                if plant == ExchangePlant::SkipCloseOnError {
                    Turn::Fail(e)
                } else {
                    Turn::Ask {
                        request: TransportReq::Close { conn },
                        next: HttpExchange::Closing { outcome: Err(e) },
                    }
                }
            }
            (
                HttpExchange::Receiving { conn, plant, .. },
                TransportAns::RecvOrTimeout(RaceOutcome::Second(())),
            ) => {
                if plant == ExchangePlant::SkipCloseOnError {
                    Turn::Fail(NetErr::TimedOut)
                } else {
                    Turn::Ask {
                        request: TransportReq::Close { conn },
                        next: HttpExchange::Closing { outcome: Err(NetErr::TimedOut) },
                    }
                }
            }
            (HttpExchange::Closing { outcome }, TransportAns::Closed(close_res)) => {
                match (outcome, close_res) {
                    (Ok(n), Ok(())) => Turn::Done(n),
                    (Ok(_), Err(close_err)) => Turn::Fail(close_err),
                    (Err(io_err), _) => Turn::Fail(io_err),
                }
            }
            (HttpExchange::Init { .. }, _)
            | (HttpExchange::Sending { .. }, TransportAns::RecvOrTimeout(_) | TransportAns::Closed(_))
            | (HttpExchange::Receiving { .. }, TransportAns::Sent(_) | TransportAns::Closed(_))
            | (HttpExchange::Closing { .. }, TransportAns::Sent(_) | TransportAns::RecvOrTimeout(_)) => {
                unreachable!("answer always matches active waiting state")
            }
        }
    }

    fn on_cancel(
        self,
        _stopped: Stopped,
        _cx: &mut (),
    ) -> CancelAction<Turn<Self, Self::Req, Self::Out, Self::Err>> {
        match self {
            HttpExchange::Sending { conn, .. } | HttpExchange::Receiving { conn, .. } => {
                CancelAction::Cleanup(Turn::Ask {
                    request: TransportReq::Close { conn },
                    next: HttpExchange::Closing { outcome: Err(NetErr::Reset) },
                })
            }
            HttpExchange::Init { .. } | HttpExchange::Closing { .. } => CancelAction::Abandon,
        }
    }
}

#[test]
fn http_exchange_handles_partial_writes_reads_timeout_and_closes_handle() {
    let conn = ConnToken { slot: 0, generation: NonZeroU32::new(1).unwrap() };

    // Partial send (4 + 6 = 10), partial recv (3 + 5 = 8), then linear Close -> Done(8).
    let mut script = Script::new();
    script.expect_answer(TransportReq::Send { conn, offset: 0, len: 10 }, TransportAns::Sent(Ok(4)));
    script.expect_answer(TransportReq::Send { conn, offset: 4, len: 6 }, TransportAns::Sent(Ok(6)));
    script.expect_answer(
        TransportReq::RecvWithTimeout { conn, timeout_ms: 500 },
        TransportAns::RecvOrTimeout(RaceOutcome::First(Ok(3))),
    );
    script.expect_answer(
        TransportReq::RecvWithTimeout { conn, timeout_ms: 500 },
        TransportAns::RecvOrTimeout(RaceOutcome::First(Ok(5))),
    );
    script.expect_answer(TransportReq::Close { conn }, TransportAns::Closed(Ok(())));

    let res = drive(
        &mut script,
        &mut (),
        HttpExchange::new(conn, 10, 8, ExchangePlant::None),
        DriveOpts { max_steps: 16 },
    );
    assert_eq!(res, Ok(8));
    assert_eq!(script.finish(), Ok(()));

    // Timeout on recv must still close the linear handle before failing with NetErr::TimedOut.
    let mut timeout_script = Script::new();
    timeout_script.expect_answer(TransportReq::Send { conn, offset: 0, len: 5 }, TransportAns::Sent(Ok(5)));
    timeout_script.expect_answer(
        TransportReq::RecvWithTimeout { conn, timeout_ms: 500 },
        TransportAns::RecvOrTimeout(RaceOutcome::Second(())),
    );
    timeout_script.expect_answer(TransportReq::Close { conn }, TransportAns::Closed(Ok(())));

    let res = drive(
        &mut timeout_script,
        &mut (),
        HttpExchange::new(conn, 5, 16, ExchangePlant::None),
        DriveOpts { max_steps: 16 },
    );
    assert_eq!(res, Err(DriveError::Machine(NetErr::TimedOut)));
    assert_eq!(timeout_script.finish(), Ok(()));

    // External cancel runs bounded graceful cleanup (`Close`).
    let mut cancel_script = Script::new();
    cancel_script.expect_stop(
        TransportReq::Send { conn, offset: 0, len: 5 },
        Stopped::cancelled(GraceBudget::DEFAULT),
    );
    cancel_script.expect_answer(TransportReq::Close { conn }, TransportAns::Closed(Ok(())));
    let res = drive(
        &mut cancel_script,
        &mut (),
        HttpExchange::new(conn, 5, 16, ExchangePlant::None),
        DriveOpts { max_steps: 16 },
    );
    assert_eq!(res, Err(DriveError::Machine(NetErr::Reset)));
    assert_eq!(cancel_script.finish(), Ok(()));
}

#[test]
fn the_oracle_catches_short_send_mishandling() {
    let conn = ConnToken { slot: 0, generation: NonZeroU32::new(1).unwrap() };
    let mut script = Script::new();
    script.expect_answer(TransportReq::Send { conn, offset: 0, len: 10 }, TransportAns::Sent(Ok(4)));
    script.expect_answer(TransportReq::Send { conn, offset: 4, len: 6 }, TransportAns::Sent(Ok(6)));
    let res = drive(
        &mut script,
        &mut (),
        HttpExchange::new(conn, 10, 8, ExchangePlant::IgnoreShortSend),
        DriveOpts { max_steps: 16 },
    );
    assert!(matches!(
        res,
        Err(DriveError::Handler(ScriptError::Mismatch { step: 1, .. }))
    ));
    assert_eq!(script.steps_run(), 1);
    assert_eq!(script.finish(), Err(ScriptError::UnconsumedSteps { step: 1, remaining: 1 }));
}

#[test]
fn the_oracle_catches_skipped_close_on_error() {
    let conn = ConnToken { slot: 0, generation: NonZeroU32::new(1).unwrap() };
    let mut script = Script::new();
    script.expect_answer(TransportReq::Send { conn, offset: 0, len: 10 }, TransportAns::Sent(Err(NetErr::Reset)));
    script.expect_answer(TransportReq::Close { conn }, TransportAns::Closed(Ok(())));

    let res = drive(
        &mut script,
        &mut (),
        HttpExchange::new(conn, 10, 8, ExchangePlant::SkipCloseOnError),
        DriveOpts { max_steps: 16 },
    );
    assert_eq!(res, Err(DriveError::Machine(NetErr::Reset)));
    assert_eq!(script.finish(), Err(ScriptError::UnconsumedSteps { step: 1, remaining: 1 }));
}

// ---------------------------------------------------------------------------
// 2. TaskFrame cross-thread move (zero Pin) + DMA cancellation drain DST
// ---------------------------------------------------------------------------

#[test]
fn task_frame_moves_across_threads_without_pin() {
    fn assert_send_and_unpin<T: Send + Unpin>(v: T) -> T {
        v
    }

    let frame = assert_send_and_unpin(TaskFrame::new(Inline::<256>::new(), 41u64));

    // Move `TaskFrame` by value into a `Send + Unpin` job: proves cross-thread transferability
    // with zero `Pin` and zero OS threads in unit tests (decision D72).
    let moved_job = assert_send_and_unpin(move || {
        let (inline, state) = frame.try_into_parts().expect("no DMA in flight");
        let erased = Erased::new(&inline);
        let arena = Arena::of_frame(&erased);
        with alloc = arena.alloc() {
            let mut buf = CompactVec::<u8>::new();
            buf.push(1);
            buf.push(2);
            assert_eq!(buf.as_slice(), &[1, 2]);
            buf.drop_with(arena);
        }
        state + 1
    });
    assert_eq!(moved_job(), 42);
}

/// The invariant: a `TaskFrame` arena is NEVER reset while any submitted or cancelled DMA buffer
/// remains in flight; once every `DmaTicket` drains, reset succeeds cleanly.
fn run_task_frame_dma_dst(plant: TaskFramePlant) {
    let h = heap();
    blaze_sim::check(Config::cases(200), |tape| {
        let mut frame = TaskFrame::with_plant(0u32, (), plant);
        let mut live = Vec::<crate::DmaTicket>::new();
        let mut result = Ok(());
        let ops = tape.below(32, "ops");
        for _ in 0..ops {
            let action = tape.below(4, "action");
            match action {
                0 => {
                    // Submit a new DMA read/write buffer from this frame.
                    let Ok(ticket) = frame.start_dma() else {
                        result = Err(Broke::Oracle("DMA submission refused below the ticket limit".into()));
                        break;
                    };
                    with alloc = h.alloc() { live.push(ticket) }
                }
                1 => {
                    // Kernel CQE arrives for one in-flight (or cancelled) DMA op in any order.
                    if !live.is_empty() {
                        let idx = (tape.below(live.len() as u64, "complete_idx") as usize)
                            .min(live.len() - 1);
                        let ticket = live.remove_swap(idx);
                        frame.complete_dma(ticket);
                    }
                }
                2 => {
                    // Attempt to reset the arena (e.g. immediately after cancellation).
                    let was_busy = !live.is_empty();
                    let res = frame.try_reset(|epoch| *epoch += 1);
                    if was_busy && res.is_ok() {
                        result = Err(Broke::Oracle(
                            "TaskFrame reset succeeded while DMA buffer was still in flight (DMA UAF)".into(),
                        ));
                        break;
                    }
                    if !was_busy && res.is_err() {
                        result = Err(Broke::Oracle(
                            "TaskFrame refused reset even though all DMA buffers had drained".into(),
                        ));
                        break;
                    }
                }
                _ => {
                    // Drain all remaining tickets then verify reset succeeds.
                    while let Some(ticket) = live.pop() {
                        frame.complete_dma(ticket);
                    }
                    if frame.try_reset(|epoch| *epoch += 1).is_err() {
                        result = Err(Broke::Oracle("drained TaskFrame refused reset".into()));
                        break;
                    }
                }
            }
        }
        // Return every ticket even when a planted bug trips the oracle.
        while let Some(ticket) = live.pop() {
            frame.complete_dma(ticket);
        }
        live.drop_with(h.alloc());
        result?;
        if frame.in_flight_dma() != 0 {
            return Err(Broke::Oracle("in_flight_dma counter leaked after full drain".into()));
        }
        Ok(())
    });
}

#[test]
fn drained_frame_drops_state_before_its_arena() {
    use core::cell::Cell;

    struct Witness<'a>(&'a Cell<u8>, u8);
    impl Drop for Witness<'_> {
        fn drop(&mut self) {
            self.0.set(self.0.get() * 10 + self.1);
        }
    }
    let order = Cell::new(0);
    let mut frame = TaskFrame::new(Witness(&order, 2), Witness(&order, 1));
    let ticket = frame.start_dma().unwrap();
    frame.complete_dma(ticket);
    assert_eq!(order.get(), 0);
    drop(frame);
    assert_eq!(order.get(), 12);
}

#[test]
#[should_panic(expected = "cannot replace arena during DMA")]
fn busy_frame_refuses_mutable_access_to_the_arena() {
    let mut frame = TaskFrame::new((), ());
    let ticket = frame.start_dma().unwrap();
    let _ = frame.parts_mut();
    frame.complete_dma(ticket);
}

#[test]
fn task_frame_dma_cancellation_drain_invariant() {
    run_task_frame_dma_dst(TaskFramePlant::None);
}

#[test]
#[should_panic(expected = "DMA UAF")]
fn the_oracle_catches_frame_reset_with_in_flight_dma() {
    run_task_frame_dma_dst(TaskFramePlant::ResetWhileDmaInFlight);
}

// ---------------------------------------------------------------------------
// 3. Batch<R, 4> fan-out request and sub-machine composition (`run_sub`)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct StatReq(u32);

impl Request for StatReq {
    type Answer<'s> = u64;
}

#[test]
fn cleanup_cannot_restart_on_a_fresh_stop() {
    let first = Stopped::deadline(GraceBudget { max_steps: 1, ..GraceBudget::DEFAULT });
    let mut script: Script<StatReq, u64> = Script::new();
    script.expect_stop(StatReq(0), first);
    script.expect_stop(StatReq(1), Stopped::cancelled(GraceBudget::DEFAULT));
    let workflow: FnDoWorkflow<(), StatReq, (), u32, _, _> = FnDoWorkflow::new(
        (),
        |_: &mut (), _: Option<u64>, _: &mut u32| -> DoStep<StatReq, ()> {
            DoStep::ask(StatReq(0), 0)
        },
        |_: &mut (), stopped: Stopped, callbacks: &mut u32| {
            let reason = if *callbacks == 0 { CancelReason::Deadline } else { CancelReason::Cancelled };
            assert_eq!(stopped.reason, reason);
            assert_eq!(stopped.grace.max_steps, if *callbacks == 0 { 1 } else { 0 });
            *callbacks += 1;
            CancelAction::Cleanup(DoStep::ask(StatReq(1), 1))
        },
    );
    let mut callbacks = 0;
    let result = drive_do(&mut script, &mut callbacks, workflow, DriveOpts { max_steps: 8 });
    assert_eq!(result, Err(DriveError::Stopped(first)));
    assert_eq!(callbacks, 2);
    assert_eq!(script.finish(), Ok(()));
}

#[test]
fn batch_refuses_the_first_unrepresentable_completion_index() {
    let mut batch = Batch::<(), 65537>::new();
    assert_eq!(batch.cap(), 65536);
    for i in 0..65536 {
        assert_eq!(batch.try_push(()), Ok(i));
    }
    assert_eq!(batch.try_push(()), Err(()));
    assert_eq!(batch.into_items().len(), 65536);
}

struct FanOutHandler;
impl Handler<Batch<StatReq, 4>> for FanOutHandler {
    type Error = ();

    fn perform<Out>(
        &mut self,
        request: Batch<StatReq, 4>,
        deliver: impl FnOnce(Perform<FixedVec<BatchReady<u64>, 4>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let mut out: FixedVec<BatchReady<u64>, 4> = FixedVec::new();
        for (i, req) in request.into_items().iter().enumerate() {
            let idx = u16::try_from(i).expect("batch index must fit");
            assert!(out.push(BatchReady { index: idx, answer: u64::from(req.0) * 10 }).is_ok());
        }
        Ok(deliver(Perform::Answered(out)))
    }
}

enum StatBatchMachine {
    Start,
    Waiting,
}

impl Machine for StatBatchMachine {
    type Req = Batch<StatReq, 4>;
    type Out = u64;
    type Err = ();

    fn start(self, _cx: &mut ()) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
        let mut batch: Batch<StatReq, 4> = Batch::new();
        for id in [1u32, 2, 3, 4] {
            assert!(batch.try_push(StatReq(id)).is_ok());
        }
        assert!(batch.try_push(StatReq(5)).is_err(), "bounded capacity 4 refuses 5th item");
        Turn::Ask { request: batch, next: StatBatchMachine::Waiting }
    }

    fn resume(
        self,
        answer: FixedVec<BatchReady<u64>, 4>,
        _cx: &mut (),
    ) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
        let sum: u64 = answer.iter().map(|r| r.answer).sum();
        Turn::Done(sum)
    }
}

#[test]
fn batch_fan_out_and_sub_machine_composition_work() {
    let mut handler = FanOutHandler;
    let total = run_sub(&mut handler, &mut (), StatBatchMachine::Start, DriveOpts { max_steps: 4 });
    assert_eq!(total, Ok(100));

    // Also verify `Race` request type plumbing cleanly compiles and matches both arms.
    let race = Race::new(StatReq(1), StatReq(2));
    let (a, b) = race.split();
    assert_eq!((a.0, b.0), (1, 2));
}

// ---------------------------------------------------------------------------
// 4. Linked `Chain<A, B>` (`IOSQE_IO_LINK`) request over `Script`
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct WriteReq {
    fd: u32,
    bytes: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct FlushReq {
    fd: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum DiskErr {
    NoSpace,
    FlushFailed,
    ShortCircuited,
}

impl Request for WriteReq {
    type Answer<'s> = Result<usize, DiskErr>;
}

impl Request for FlushReq {
    type Answer<'s> = Result<(), DiskErr>;
}

enum DurableWriteMachine {
    Start { fd: u32, bytes: usize },
    Waiting,
}

impl Machine for DurableWriteMachine {
    type Req = Chain<WriteReq, FlushReq>;
    type Out = usize;
    type Err = DiskErr;

    fn start(self, _cx: &mut ()) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
        match self {
            DurableWriteMachine::Start { fd, bytes } => Turn::Ask {
                request: Chain::new(WriteReq { fd, bytes }, FlushReq { fd }),
                next: DurableWriteMachine::Waiting,
            },
            DurableWriteMachine::Waiting => unreachable!("start called on Waiting state"),
        }
    }

    fn resume(
        self,
        answer: ChainOutcome<Result<usize, DiskErr>, Result<(), DiskErr>>,
        _cx: &mut (),
    ) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
        match answer {
            ChainOutcome::Both(Ok(n), Ok(())) => Turn::Done(n),
            ChainOutcome::Both(Ok(_), Err(e))
            | ChainOutcome::Both(Err(e), _)
            | ChainOutcome::FirstOnly(Err(e)) => Turn::Fail(e),
            ChainOutcome::FirstOnly(Ok(_)) => Turn::Fail(DiskErr::ShortCircuited),
        }
    }
}

fn consume_chain_drive(
    res: Result<usize, DriveError<DiskErr, ScriptError<Chain<WriteReq, FlushReq>>>>,
) -> Result<usize, DiskErr> {
    match res {
        Ok(v) => Ok(v),
        Err(DriveError::Machine(e)) => Err(e),
        Err(DriveError::Handler(ScriptError::UnexpectedRequest { actual, .. })) => {
            let _ = actual.split();
            panic!("unexpected chain request")
        }
        Err(DriveError::Handler(ScriptError::Mismatch { expected, actual, .. })) => {
            let _ = expected.split();
            let _ = actual.split();
            panic!("chain request mismatch")
        }
        Err(DriveError::Handler(ScriptError::CapacityExceeded { .. }
            | ScriptError::UnconsumedSteps { .. })) => panic!("chain script error"),
        Err(DriveError::Stopped(_)) => panic!("chain stopped"),
        Err(DriveError::StepBudgetExhausted { .. }) => panic!("chain step budget exhausted"),
    }
}

#[test]
fn chain_request_handles_both_and_first_only_short_circuit_over_script() {
    // Verify `Chain::new` and `Chain::split`.
    let chain = Chain::new(WriteReq { fd: 7, bytes: 64 }, FlushReq { fd: 7 });
    let (w, fl) = chain.split();
    assert_eq!(w, WriteReq { fd: 7, bytes: 64 });
    assert_eq!(fl, FlushReq { fd: 7 });

    // Happy path: both linked SQEs succeed (`ChainOutcome::Both`).
    let mut ok_script = Script::new();
    ok_script.expect_answer(
        Chain::new(WriteReq { fd: 3, bytes: 128 }, FlushReq { fd: 3 }),
        ChainOutcome::Both(Ok(128), Ok(())),
    );
    let res = consume_chain_drive(drive(
        &mut ok_script,
        &mut (),
        DurableWriteMachine::Start { fd: 3, bytes: 128 },
        DriveOpts { max_steps: 4 },
    ));
    assert_eq!(res, Ok(128));
    assert_eq!(ok_script.finish_with(|c| { let _ = c.split(); }), Ok(()));

    // Short-circuit path: `WriteReq` fails with `NoSpace`, so `FlushReq` is skipped/ECANCELED
    // and the driver delivers `ChainOutcome::FirstOnly`.
    let mut fail_script = Script::new();
    fail_script.expect_answer(
        Chain::new(WriteReq { fd: 3, bytes: 128 }, FlushReq { fd: 3 }),
        ChainOutcome::FirstOnly(Err(DiskErr::NoSpace)),
    );
    let res = consume_chain_drive(drive(
        &mut fail_script,
        &mut (),
        DurableWriteMachine::Start { fd: 3, bytes: 128 },
        DriveOpts { max_steps: 4 },
    ));
    assert_eq!(res, Err(DiskErr::NoSpace));
    assert_eq!(fail_script.finish_with(|c| { let _ = c.split(); }), Ok(()));

    // Second linked op fails after first succeeds.
    let mut flush_err_script = Script::new();
    flush_err_script.expect_answer(
        Chain::new(WriteReq { fd: 3, bytes: 128 }, FlushReq { fd: 3 }),
        ChainOutcome::Both(Ok(128), Err(DiskErr::FlushFailed)),
    );
    let res = consume_chain_drive(drive(
        &mut flush_err_script,
        &mut (),
        DurableWriteMachine::Start { fd: 3, bytes: 128 },
        DriveOpts { max_steps: 4 },
    ));
    assert_eq!(res, Err(DiskErr::FlushFailed));
    assert_eq!(flush_err_script.finish_with(|c| { let _ = c.split(); }), Ok(()));
}

// ---------------------------------------------------------------------------
// 5. Machine state-graph verifier + Lean 4 emitter + planted-bug controls
// ---------------------------------------------------------------------------

#[test]
fn verify_graph_valid_open_write_flush_close_and_emit_lean() {
    const INIT: StateId = StateId(0);
    const WRITING: StateId = StateId(1);
    const FLUSHING: StateId = StateId(2);
    const CLOSING: StateId = StateId(3);
    const FILE: HandleSlot = HandleSlot(0);

    const STATES: [StateNode; 4] = [
        StateNode { id: INIT, name: "Init", loop_state: false, initial_handles: 0 },
        StateNode { id: WRITING, name: "Writing", loop_state: false, initial_handles: 0 },
        StateNode { id: FLUSHING, name: "Flushing", loop_state: false, initial_handles: 0 },
        StateNode { id: CLOSING, name: "Closing", loop_state: false, initial_handles: 0 },
    ];
    const EDGES: [GraphEdge; 10] = [
        GraphEdge {
            from: INIT,
            kind: EdgeKind::Ask { to: WRITING },
            handle_op: HandleOp::Open(FILE),
            label: "open_ok",
        },
        GraphEdge {
            from: INIT,
            kind: EdgeKind::Fail,
            handle_op: HandleOp::None,
            label: "open_err",
        },
        GraphEdge {
            from: WRITING,
            kind: EdgeKind::Ask { to: WRITING },
            handle_op: HandleOp::None,
            label: "write_partial",
        },
        GraphEdge {
            from: WRITING,
            kind: EdgeKind::Ask { to: FLUSHING },
            handle_op: HandleOp::None,
            label: "write_done",
        },
        GraphEdge {
            from: WRITING,
            kind: EdgeKind::CancelCleanup { to: CLOSING },
            handle_op: HandleOp::Close(FILE),
            label: "write_cancel_close",
        },
        GraphEdge {
            from: FLUSHING,
            kind: EdgeKind::Ask { to: CLOSING },
            handle_op: HandleOp::Close(FILE),
            label: "flush_then_close",
        },
        GraphEdge {
            from: FLUSHING,
            kind: EdgeKind::CancelCleanup { to: CLOSING },
            handle_op: HandleOp::Close(FILE),
            label: "flush_cancel_close",
        },
        GraphEdge {
            from: CLOSING,
            kind: EdgeKind::Done,
            handle_op: HandleOp::None,
            label: "close_ok",
        },
        GraphEdge {
            from: CLOSING,
            kind: EdgeKind::Fail,
            handle_op: HandleOp::None,
            label: "close_err",
        },
        GraphEdge {
            from: CLOSING,
            kind: EdgeKind::Abandon,
            handle_op: HandleOp::None,
            label: "close_abandon",
        },
    ];

    let graph = MachineGraph {
        name: "DurableWrite",
        entry: INIT,
        grace_max_steps: 2,
        states: &STATES,
        edges: &EDGES,
    };
    assert_eq!(verify_graph(&graph), Ok(()));

    let mut lean = FixedString::<4096>::new();
    assert_eq!(emit_lean(&graph, &mut lean), Ok(()));
    let text = lean.text().expect("Lean output fits in 4096 bytes");
    assert!(text.contains("namespace DurableWrite"), "missing namespace:\n{text}");
    assert!(text.contains("inductive State where"), "missing inductive State:\n{text}");
    assert!(
        text.contains("inductive Step : State -> Nat -> State -> Nat -> Prop where"),
        "missing inductive Step:\n{text}"
    );
    assert!(text.contains("def legalTerminal"), "missing legalTerminal:\n{text}");
    assert!(
        text.contains("theorem verified_machine_no_leak"),
        "missing verified_machine_no_leak:\n{text}"
    );
    assert!(text.contains("| Writing"), "missing Writing constructor:\n{text}");
    assert!(text.contains("end DurableWrite"), "missing end namespace:\n{text}");
}

#[test]
fn verify_graph_accepts_abandon_with_live_handle_and_transfer_out() {
    const INIT: StateId = StateId(0);
    const OPENED: StateId = StateId(1);
    const FILE: HandleSlot = HandleSlot(0);

    const STATES: [StateNode; 2] = [
        StateNode { id: INIT, name: "Init", loop_state: false, initial_handles: 0 },
        StateNode { id: OPENED, name: "Opened", loop_state: false, initial_handles: 0 },
    ];
    const EDGES: [GraphEdge; 3] = [
        GraphEdge {
            from: INIT,
            kind: EdgeKind::Ask { to: OPENED },
            handle_op: HandleOp::Open(FILE),
            label: "open",
        },
        // External `Stopped` abandons the live handle to the driver's HandleTable.
        GraphEdge {
            from: OPENED,
            kind: EdgeKind::Abandon,
            handle_op: HandleOp::None,
            label: "abandon_live",
        },
        // Normal `Done` transfers ownership of the handle out to the caller.
        GraphEdge {
            from: OPENED,
            kind: EdgeKind::Done,
            handle_op: HandleOp::TransferOut(FILE),
            label: "return_file",
        },
    ];

    let graph = MachineGraph {
        name: "OpenAndReturn",
        entry: INIT,
        grace_max_steps: 1,
        states: &STATES,
        edges: &EDGES,
    };
    assert_eq!(verify_graph(&graph), Ok(()));
}

#[test]
fn verify_graph_catches_unmarked_cycle_and_plant_control_misses_it() {
    const INIT: StateId = StateId(0);
    const PING: StateId = StateId(1);
    const PONG: StateId = StateId(2);

    const CYCLIC_STATES: [StateNode; 3] = [
        StateNode { id: INIT, name: "Init", loop_state: false, initial_handles: 0 },
        StateNode { id: PING, name: "Ping", loop_state: false, initial_handles: 0 },
        StateNode { id: PONG, name: "Pong", loop_state: false, initial_handles: 0 },
    ];
    const EDGES: [GraphEdge; 3] = [
        GraphEdge {
            from: INIT,
            kind: EdgeKind::Ask { to: PING },
            handle_op: HandleOp::None,
            label: "start",
        },
        GraphEdge {
            from: PING,
            kind: EdgeKind::Ask { to: PONG },
            handle_op: HandleOp::None,
            label: "ping",
        },
        GraphEdge {
            from: PONG,
            kind: EdgeKind::Ask { to: PING },
            handle_op: HandleOp::None,
            label: "pong",
        },
    ];

    let cyclic = MachineGraph {
        name: "UnmarkedSpin",
        entry: INIT,
        grace_max_steps: 4,
        states: &CYCLIC_STATES,
        edges: &EDGES,
    };
    assert_eq!(verify_graph(&cyclic), Err(GraphError::UnmarkedCycle(PING)));
    // Planted-bug control: SkipCycleCheck misses the unmarked cycle.
    assert_eq!(verify_graph_with(&cyclic, GraphPlant::SkipCycleCheck), Ok(()));

    // Marking one state in the cycle `loop_state: true` explicitly accepts an intentional loop.
    const LOOP_STATES: [StateNode; 3] = [
        StateNode { id: INIT, name: "Init", loop_state: false, initial_handles: 0 },
        StateNode { id: PING, name: "Ping", loop_state: true, initial_handles: 0 },
        StateNode { id: PONG, name: "Pong", loop_state: false, initial_handles: 0 },
    ];
    let intentional_loop = MachineGraph {
        name: "ServerLoop",
        entry: INIT,
        grace_max_steps: 4,
        states: &LOOP_STATES,
        edges: &EDGES,
    };
    assert_eq!(verify_graph(&intentional_loop), Ok(()));
}

#[test]
fn verify_graph_catches_handle_leak_on_fail_and_done_with_plant_control() {
    const INIT: StateId = StateId(0);
    const WORKING: StateId = StateId(1);
    const FILE: HandleSlot = HandleSlot(2);

    const STATES: [StateNode; 2] = [
        StateNode { id: INIT, name: "Init", loop_state: false, initial_handles: 0 },
        StateNode { id: WORKING, name: "Working", loop_state: false, initial_handles: 0 },
    ];

    // Leak on Fail.
    const LEAK_ON_FAIL_EDGES: [GraphEdge; 3] = [
        GraphEdge {
            from: INIT,
            kind: EdgeKind::Ask { to: WORKING },
            handle_op: HandleOp::Open(FILE),
            label: "open",
        },
        GraphEdge {
            from: WORKING,
            kind: EdgeKind::Done,
            handle_op: HandleOp::Close(FILE),
            label: "ok_close",
        },
        GraphEdge {
            from: WORKING,
            kind: EdgeKind::Fail,
            handle_op: HandleOp::None,
            label: "fail_leak",
        },
    ];
    let leak_fail = MachineGraph {
        name: "LeakOnFail",
        entry: INIT,
        grace_max_steps: 2,
        states: &STATES,
        edges: &LEAK_ON_FAIL_EDGES,
    };
    assert_eq!(
        verify_graph(&leak_fail),
        Err(GraphError::HandleLeakedOnFail { from: WORKING, live_mask: 1 << 2 })
    );
    // Planted-bug control: SkipLeakCheck misses the leaked handle on Fail.
    assert_eq!(verify_graph_with(&leak_fail, GraphPlant::SkipLeakCheck), Ok(()));
    let mut lean = FixedString::<4096>::new();
    assert!(emit_lean(&leak_fail, &mut lean).is_err());
    assert_eq!(lean.text().unwrap(), "");

    // Leak on Done.
    const LEAK_ON_DONE_EDGES: [GraphEdge; 2] = [
        GraphEdge {
            from: INIT,
            kind: EdgeKind::Ask { to: WORKING },
            handle_op: HandleOp::Open(FILE),
            label: "open",
        },
        GraphEdge {
            from: WORKING,
            kind: EdgeKind::Done,
            handle_op: HandleOp::None,
            label: "done_leak",
        },
    ];
    let leak_done = MachineGraph {
        name: "LeakOnDone",
        entry: INIT,
        grace_max_steps: 2,
        states: &STATES,
        edges: &LEAK_ON_DONE_EDGES,
    };
    assert_eq!(
        verify_graph(&leak_done),
        Err(GraphError::HandleLeakedOnDone { from: WORKING, live_mask: 1 << 2 })
    );
    assert_eq!(verify_graph_with(&leak_done, GraphPlant::SkipLeakCheck), Ok(()));
}

#[test]
fn verify_graph_catches_unbounded_cancel_cleanup_with_plant_control() {
    const INIT: StateId = StateId(0);
    const C1: StateId = StateId(1);
    const C2: StateId = StateId(2);
    const C3: StateId = StateId(3);

    const STATES: [StateNode; 4] = [
        StateNode { id: INIT, name: "Init", loop_state: false, initial_handles: 0 },
        StateNode { id: C1, name: "Cleanup1", loop_state: false, initial_handles: 0 },
        StateNode { id: C2, name: "Cleanup2", loop_state: false, initial_handles: 0 },
        StateNode { id: C3, name: "Cleanup3", loop_state: false, initial_handles: 0 },
    ];

    // 3-step cleanup chain exceeds `grace_max_steps: 2`.
    const LONG_CLEANUP: [GraphEdge; 5] = [
        GraphEdge {
            from: INIT,
            kind: EdgeKind::Done,
            handle_op: HandleOp::None,
            label: "done",
        },
        GraphEdge {
            from: INIT,
            kind: EdgeKind::CancelCleanup { to: C1 },
            handle_op: HandleOp::None,
            label: "c1",
        },
        GraphEdge {
            from: C1,
            kind: EdgeKind::CancelCleanup { to: C2 },
            handle_op: HandleOp::None,
            label: "c2",
        },
        GraphEdge {
            from: C2,
            kind: EdgeKind::CancelCleanup { to: C3 },
            handle_op: HandleOp::None,
            label: "c3",
        },
        GraphEdge {
            from: C3,
            kind: EdgeKind::Fail,
            handle_op: HandleOp::None,
            label: "c_end",
        },
    ];
    let long_graph = MachineGraph {
        name: "TooLongCleanup",
        entry: INIT,
        grace_max_steps: 2,
        states: &STATES,
        edges: &LONG_CLEANUP,
    };
    assert_eq!(
        verify_graph(&long_graph),
        Err(GraphError::UnboundedCancelCleanup { start: INIT, steps: 3, max_steps: 2 })
    );
    // Planted-bug control: SkipCancelBoundCheck misses the unbounded cleanup chain.
    assert_eq!(verify_graph_with(&long_graph, GraphPlant::SkipCancelBoundCheck), Ok(()));

    // Cyclic cleanup loop caught even with a generous `grace_max_steps`.
    const CYCLIC_CLEANUP: [GraphEdge; 6] = [
        GraphEdge {
            from: INIT,
            kind: EdgeKind::Done,
            handle_op: HandleOp::None,
            label: "done",
        },
        GraphEdge {
            from: INIT,
            kind: EdgeKind::CancelCleanup { to: C1 },
            handle_op: HandleOp::None,
            label: "c1",
        },
        GraphEdge {
            from: C1,
            kind: EdgeKind::CancelCleanup { to: C2 },
            handle_op: HandleOp::None,
            label: "c2",
        },
        GraphEdge {
            from: C2,
            kind: EdgeKind::CancelCleanup { to: C1 },
            handle_op: HandleOp::None,
            label: "c_loop",
        },
        GraphEdge {
            from: C2,
            kind: EdgeKind::CancelCleanup { to: C3 },
            handle_op: HandleOp::None,
            label: "c3",
        },
        GraphEdge {
            from: C3,
            kind: EdgeKind::Fail,
            handle_op: HandleOp::None,
            label: "c_end",
        },
    ];
    let cyclic_cleanup = MachineGraph {
        name: "CyclicCleanup",
        entry: INIT,
        grace_max_steps: 16,
        states: &STATES,
        edges: &CYCLIC_CLEANUP,
    };
    assert_eq!(
        verify_graph(&cyclic_cleanup),
        Err(GraphError::UnboundedCancelCleanup { start: INIT, steps: 17, max_steps: 16 })
    );
    assert_eq!(verify_graph_with(&cyclic_cleanup, GraphPlant::SkipCancelBoundCheck), Ok(()));
    let max_grace = MachineGraph { grace_max_steps: u32::MAX, ..cyclic_cleanup };
    assert!(matches!(verify_graph(&max_grace), Err(GraphError::UnboundedCancelCleanup { .. })));
}

#[test]
fn verify_graph_catches_structural_and_handle_errors() {
    const S0: StateId = StateId(0);
    const S1: StateId = StateId(1);
    const S2: StateId = StateId(2);
    const MISSING: StateId = StateId(99);
    const H0: HandleSlot = HandleSlot(0);

    const TWO_STATES: [StateNode; 2] = [
        StateNode { id: S0, name: "S0", loop_state: false, initial_handles: 0 },
        StateNode { id: S1, name: "S1", loop_state: false, initial_handles: 0 },
    ];

    // 1. InvalidEntry.
    let bad_entry = MachineGraph {
        name: "BadEntry",
        entry: MISSING,
        grace_max_steps: 1,
        states: &TWO_STATES,
        edges: &[],
    };
    assert_eq!(verify_graph(&bad_entry), Err(GraphError::InvalidEntry(MISSING)));

    // 2. InvalidEdgeTarget.
    const BAD_TARGET_EDGES: [GraphEdge; 1] = [GraphEdge {
        from: S0,
        kind: EdgeKind::Ask { to: MISSING },
        handle_op: HandleOp::None,
        label: "dangling",
    }];
    let bad_target = MachineGraph {
        name: "BadTarget",
        entry: S0,
        grace_max_steps: 1,
        states: &TWO_STATES,
        edges: &BAD_TARGET_EDGES,
    };
    assert_eq!(
        verify_graph(&bad_target),
        Err(GraphError::InvalidEdgeTarget { from: S0, to: MISSING })
    );

    // 3. UnreachableState.
    const UNREACHABLE_EDGES: [GraphEdge; 1] = [GraphEdge {
        from: S0,
        kind: EdgeKind::Done,
        handle_op: HandleOp::None,
        label: "done",
    }];
    let unreachable_graph = MachineGraph {
        name: "Unreachable",
        entry: S0,
        grace_max_steps: 1,
        states: &TWO_STATES,
        edges: &UNREACHABLE_EDGES,
    };
    assert_eq!(verify_graph(&unreachable_graph), Err(GraphError::UnreachableState(S1)));

    // 4. DeadEnd.
    const DEAD_END_EDGES: [GraphEdge; 1] = [GraphEdge {
        from: S0,
        kind: EdgeKind::Ask { to: S1 },
        handle_op: HandleOp::None,
        label: "go",
    }];
    let dead_end = MachineGraph {
        name: "DeadEnd",
        entry: S0,
        grace_max_steps: 1,
        states: &TWO_STATES,
        edges: &DEAD_END_EDGES,
    };
    assert_eq!(verify_graph(&dead_end), Err(GraphError::DeadEnd(S1)));

    // 5. DoubleOpen.
    const DOUBLE_OPEN_EDGES: [GraphEdge; 2] = [
        GraphEdge {
            from: S0,
            kind: EdgeKind::Ask { to: S1 },
            handle_op: HandleOp::Open(H0),
            label: "open1",
        },
        GraphEdge {
            from: S1,
            kind: EdgeKind::Done,
            handle_op: HandleOp::Open(H0),
            label: "open2",
        },
    ];
    let double_open = MachineGraph {
        name: "DoubleOpen",
        entry: S0,
        grace_max_steps: 1,
        states: &TWO_STATES,
        edges: &DOUBLE_OPEN_EDGES,
    };
    assert_eq!(
        verify_graph(&double_open),
        Err(GraphError::DoubleOpen { from: S1, slot: H0 })
    );

    // 6. DoubleClose.
    const DOUBLE_CLOSE_EDGES: [GraphEdge; 2] = [
        GraphEdge {
            from: S0,
            kind: EdgeKind::Ask { to: S1 },
            handle_op: HandleOp::None,
            label: "go",
        },
        GraphEdge {
            from: S1,
            kind: EdgeKind::Done,
            handle_op: HandleOp::Close(H0),
            label: "close_unopened",
        },
    ];
    let double_close = MachineGraph {
        name: "DoubleClose",
        entry: S0,
        grace_max_steps: 1,
        states: &TWO_STATES,
        edges: &DOUBLE_CLOSE_EDGES,
    };
    assert_eq!(
        verify_graph(&double_close),
        Err(GraphError::DoubleClose { from: S1, slot: H0 })
    );

    // 7. HandleMaskConflict on state merge.
    const THREE_STATES: [StateNode; 3] = [
        StateNode { id: S0, name: "S0", loop_state: false, initial_handles: 0 },
        StateNode { id: S1, name: "S1", loop_state: false, initial_handles: 0 },
        StateNode { id: S2, name: "S2", loop_state: false, initial_handles: 0 },
    ];
    const CONFLICT_EDGES: [GraphEdge; 4] = [
        GraphEdge {
            from: S0,
            kind: EdgeKind::Ask { to: S1 },
            handle_op: HandleOp::Open(H0),
            label: "branch_open",
        },
        GraphEdge {
            from: S0,
            kind: EdgeKind::Ask { to: S2 },
            handle_op: HandleOp::None,
            label: "branch_none",
        },
        GraphEdge {
            from: S1,
            kind: EdgeKind::Ask { to: S2 },
            handle_op: HandleOp::None,
            label: "merge_open",
        },
        GraphEdge {
            from: S2,
            kind: EdgeKind::Done,
            handle_op: HandleOp::None,
            label: "done",
        },
    ];
    let conflict = MachineGraph {
        name: "MaskConflict",
        entry: S0,
        grace_max_steps: 1,
        states: &THREE_STATES,
        edges: &CONFLICT_EDGES,
    };
    assert!(matches!(
        verify_graph(&conflict),
        Err(GraphError::HandleMaskConflict { state: S2, a: 0, b: 1 })
            | Err(GraphError::HandleMaskConflict { state: S2, a: 1, b: 0 })
    ));
}

// ---------------------------------------------------------------------------
// 6. Structured concurrency `Join<A, B>` + `ScopeBudget` over `Script`
// ---------------------------------------------------------------------------

enum JoinWorkMachine {
    Start { stat_id: u32, fd: u32, bytes: usize },
    Waiting,
}

impl Machine for JoinWorkMachine {
    type Req = Join<StatReq, WriteReq>;
    type Out = (u64, usize);
    type Err = DiskErr;

    fn start(self, _cx: &mut ()) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
        match self {
            JoinWorkMachine::Start { stat_id, fd, bytes } => Turn::Ask {
                request: Join::new(StatReq(stat_id), WriteReq { fd, bytes }),
                next: JoinWorkMachine::Waiting,
            },
            JoinWorkMachine::Waiting => unreachable!("start called on Waiting state"),
        }
    }

    fn resume(
        self,
        answer: (u64, Result<usize, DiskErr>),
        _cx: &mut (),
    ) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
        match answer {
            (size, Ok(written)) => Turn::Done((size, written)),
            (_, Err(err)) => Turn::Fail(err),
        }
    }
}

fn consume_join_drive(
    res: Result<(u64, usize), DriveError<DiskErr, ScriptError<Join<StatReq, WriteReq>>>>,
) -> Result<(u64, usize), DiskErr> {
    match res {
        Ok(v) => Ok(v),
        Err(DriveError::Machine(e)) => Err(e),
        Err(DriveError::Handler(ScriptError::UnexpectedRequest { actual, .. })) => {
            let _ = actual.split();
            panic!("unexpected join request")
        }
        Err(DriveError::Handler(ScriptError::Mismatch { expected, actual, .. })) => {
            let _ = expected.split();
            let _ = actual.split();
            panic!("join request mismatch")
        }
        Err(DriveError::Handler(ScriptError::CapacityExceeded { .. }
            | ScriptError::UnconsumedSteps { .. })) => panic!("join script error"),
        Err(DriveError::Stopped(_)) => panic!("join stopped"),
        Err(DriveError::StepBudgetExhausted { .. }) => panic!("join step budget exhausted"),
    }
}

#[test]
fn join_request_drives_both_arms_through_script() {
    // Verify `ScopeBudget::DEFAULT` and `Join::new` / `Join::split`.
    let budget = ScopeBudget::DEFAULT;
    assert_eq!(budget.grace, GraceBudget::DEFAULT);
    assert!(budget.max_children > 0);

    let join = Join::new(StatReq(7), WriteReq { fd: 2, bytes: 64 });
    let (a, b) = join.split();
    assert_eq!(a, StatReq(7));
    assert_eq!(b, WriteReq { fd: 2, bytes: 64 });

    // Happy path: both arms complete and both answers are delivered together as a tuple.
    let mut ok_script = Script::new();
    ok_script.expect_answer(
        Join::new(StatReq(7), WriteReq { fd: 2, bytes: 64 }),
        (4096u64, Ok(64usize)),
    );
    let res = consume_join_drive(drive(
        &mut ok_script,
        &mut (),
        JoinWorkMachine::Start { stat_id: 7, fd: 2, bytes: 64 },
        DriveOpts { max_steps: 4 },
    ));
    assert_eq!(res, Ok((4096, 64)));
    assert_eq!(ok_script.finish_with(|j| { let _ = j.split(); }), Ok(()));

    // Second arm fails while first succeeded: machine sees both and fails cleanly.
    let mut err_script = Script::new();
    err_script.expect_answer(
        Join::new(StatReq(7), WriteReq { fd: 2, bytes: 64 }),
        (4096u64, Err(DiskErr::NoSpace)),
    );
    let res = consume_join_drive(drive(
        &mut err_script,
        &mut (),
        JoinWorkMachine::Start { stat_id: 7, fd: 2, bytes: 64 },
        DriveOpts { max_steps: 4 },
    ));
    assert_eq!(res, Err(DiskErr::NoSpace));
    assert_eq!(err_script.finish_with(|j| { let _ = j.split(); }), Ok(()));
}

// ---------------------------------------------------------------------------
// 7. Kernel provided-buffer ring (`BufferRing` / `LeasedBuf` / `ReturnBuf`)
// ---------------------------------------------------------------------------

enum ReturnLeaseMachine<'io> {
    Start(LeasedBuf<'io>),
    Waiting,
}

impl<'io> Machine for ReturnLeaseMachine<'io> {
    type Req = ReturnBuf<'io>;
    type Out = ();
    type Err = LeaseError;

    fn start(self, _cx: &mut ()) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
        match self {
            ReturnLeaseMachine::Start(lease) => Turn::Ask {
                request: lease.into_return(),
                next: ReturnLeaseMachine::Waiting,
            },
            ReturnLeaseMachine::Waiting => unreachable!("start called on Waiting state"),
        }
    }

    fn resume(
        self,
        answer: Result<(), LeaseError>,
        _cx: &mut (),
    ) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
        match self {
            ReturnLeaseMachine::Start(lease) => Turn::Ask {
                request: lease.into_return(),
                next: ReturnLeaseMachine::Waiting,
            },
            ReturnLeaseMachine::Waiting => match answer {
                Ok(()) => Turn::Done(()),
                Err(err) => Turn::Fail(err),
            },
        }
    }
}

#[test]
fn buffer_ring_lease_acquire_return_and_planted_controls() {
    with_brand(|brand| {
        let group = RingGroupId(3);
        assert_eq!(
            BufferRing::new(group, 513, brand).unwrap_err(),
            LeaseError::CapacityExceeded { requested: 513, max: 512 }
        );
        let mut ring = BufferRing::new(group, 2, brand).expect("capacity fits");
        assert_eq!(ring.group(), group);
        assert_eq!(ring.capacity(), 2);
        assert_eq!(ring.outstanding(), 0);
        assert_eq!(ring.available(), 2);
        assert_eq!(ring.verify_drained(), Ok(()));

        // Acquire both slots from the 2-buffer ring.
        let b0 = ring.acquire_for_rx(128).expect("slot 0 available");
        let b1 = ring.acquire_for_rx(256).expect("slot 1 available");
        assert_eq!(b0.group(), group);
        assert_eq!(b0.len(), 128);
        assert!(!b0.is_empty());
        assert_eq!(b1.len(), 256);
        assert_ne!(b0.buf_id(), b1.buf_id());
        assert!(ring.is_in_flight(b0.buf_id()));
        assert!(ring.is_in_flight(b1.buf_id()));
        assert_eq!(ring.outstanding(), 2);
        assert_eq!(ring.available(), 0);

        // Third acquire refuses cleanly with `RingEmpty`.
        match ring.acquire_for_rx(64) {
            Err(LeaseError::RingEmpty) => {}
            Err(other) => panic!("expected RingEmpty, got {other:?}"),
            Ok(unexpected) => {
                let _ = ring.release(unexpected.into_return());
                panic!("expected RingEmpty, acquired unexpected lease");
            }
        }

        // Leak check catches outstanding leases; `SkipLeakCheck` planted control misses it.
        assert_eq!(ring.verify_drained(), Err(LeaseError::LeakedLeases { outstanding: 2 }));
        assert_eq!(ring.verify_drained_with(LeasePlant::SkipLeakCheck), Ok(()));

        // Return `b0` cleanly.
        let id0 = b0.buf_id();
        assert_eq!(ring.release(ReturnBuf::new(b0)), Ok(()));
        assert!(!ring.is_in_flight(id0));
        assert_eq!(ring.outstanding(), 1);
        assert_eq!(ring.verify_drained(), Err(LeaseError::LeakedLeases { outstanding: 1 }));

        // Double-return is caught by `release`, and missed by `SkipDoubleReturnCheck` control.
        let ring_id = ring.ring_id();
        let dup1 = LeasedBuf::new_for_ring(ring_id, group, id0, 128, brand);
        assert_eq!(
            ring.release(ReturnBuf::new(dup1)),
            Err(LeaseError::AlreadyReturned { buf_id: id0 })
        );
        let dup2 = LeasedBuf::new_for_ring(ring_id, group, id0, 128, brand);
        assert_eq!(
            ring.release_with(ReturnBuf::new(dup2), LeasePlant::SkipDoubleReturnCheck),
            Ok(())
        );

        // Out-of-range buffer id, mismatched ring group, and foreign ring id are refused.
        let oob = LeasedBuf::new_for_ring(ring_id, group, RingBufId(2), 64, brand);
        assert_eq!(
            ring.release(ReturnBuf::new(oob)),
            Err(LeaseError::InvalidBufId { buf_id: RingBufId(2) })
        );
        let wrong_group = LeasedBuf::new_for_ring(ring_id, RingGroupId(9), id0, 64, brand);
        assert_eq!(
            ring.release(ReturnBuf::new(wrong_group)),
            Err(LeaseError::InvalidBufId { buf_id: id0 })
        );
        let mut peer_ring = BufferRing::new(group, 2, brand).expect("peer ring");
        let peer_lease = peer_ring.acquire_for_rx(32).expect("peer lease");
        let peer_id = peer_lease.buf_id();
        assert_eq!(
            ring.release(ReturnBuf::new(peer_lease)),
            Err(LeaseError::InvalidBufId { buf_id: peer_id })
        );

        // Re-acquire the freed slot and return it via `ReturnBuf` as a `Machine` request.
        let b2 = ring.acquire_for_rx(96).expect("returned slot is reusable");
        assert_eq!(b2.buf_id(), id0);
        assert_eq!(ring.outstanding(), 2);
        let driven = drive(
            &mut ring,
            &mut (),
            ReturnLeaseMachine::Start(b2),
            DriveOpts { max_steps: 4 },
        );
        assert_eq!(driven, Ok(()));
        assert_eq!(ring.outstanding(), 1);

        // Return the last live lease and verify the ring is completely drained.
        assert_eq!(ring.release(b1.into_return()), Ok(()));
        assert_eq!(ring.outstanding(), 0);
        assert_eq!(ring.verify_drained(), Ok(()));

        // A rejected request still owns its lease even before submission.
        let pending = ring.acquire_for_rx(96).unwrap();
        let rejected = drive(
            &mut ring,
            &mut (),
            ReturnLeaseMachine::Start(pending),
            DriveOpts { max_steps: 0 },
        );
        assert_eq!(rejected, Err(DriveError::StepBudgetExhausted { max_steps: 0 }));
        assert_eq!(ring.verify_drained(), Ok(()));
    });
}

// ---------------------------------------------------------------------------
// 8. Deterministic transcript recorder (`RecordHandler` -> `Script` replay)
// ---------------------------------------------------------------------------

struct LiveTransportHandler {
    step: usize,
    cancel_at_step: Option<usize>,
}

impl Handler<TransportReq> for LiveTransportHandler {
    type Error = ();

    fn perform<Out>(
        &mut self,
        request: TransportReq,
        deliver: impl FnOnce(Perform<TransportAns>) -> Out,
    ) -> Result<Out, Self::Error> {
        let cur = self.step;
        self.step += 1;
        if self.cancel_at_step == Some(cur) {
            return Ok(deliver(Perform::Stopped(Stopped::cancelled(GraceBudget::DEFAULT))));
        }
        let ans = match request {
            TransportReq::Send { len, .. } => TransportAns::Sent(Ok(len.min(4))),
            TransportReq::RecvWithTimeout { .. } => {
                TransportAns::RecvOrTimeout(RaceOutcome::First(Ok(3)))
            }
            TransportReq::Close { .. } => TransportAns::Closed(Ok(())),
        };
        Ok(deliver(Perform::Answered(ans)))
    }
}

impl crate::RecordableRequest for TransportReq {
    type Recorded = TransportAns;

    fn record_answer(answer: &Self::Answer<'_>) -> Self::Recorded {
        *answer
    }
}

#[test]
fn record_handler_replays_live_machine_as_zero_io_script() {
    let conn = ConnToken { slot: 0, generation: NonZeroU32::new(1).unwrap() };

    // 1. Record a full multi-step live run (3 partial sends + 3 partial recvs + 1 close = 7 steps).
    let mut live = LiveTransportHandler { step: 0, cancel_at_step: None };
    let mut recorder = RecordHandler::new(&mut live);
    let live_res = drive(
        &mut recorder,
        &mut (),
        HttpExchange::new(conn, 10, 8, ExchangePlant::None),
        DriveOpts { max_steps: 16 },
    );
    assert_eq!(live_res, Ok(9));
    assert_eq!(recorder.entries().len(), 7);
    assert!(matches!(
        recorder.entries().first(),
        Some(TranscriptEntry::Answered {
            req: TransportReq::Send { offset: 0, len: 10, .. },
            ans: TransportAns::Sent(Ok(4)),
        })
    ));

    // Convert the recording into a zero-IO `Script` and replay the exact same machine.
    let mut replay = recorder.into_script();
    let replay_res = drive(
        &mut replay,
        &mut (),
        HttpExchange::new(conn, 10, 8, ExchangePlant::None),
        DriveOpts { max_steps: 16 },
    );
    assert_eq!(replay_res, Ok(9));
    assert_eq!(replay.finish(), Ok(()));

    // Verify copy-pasteable `Script` source emission.
    let mut src = FixedString::<4096>::new();
    assert_eq!(recorder.emit_script_source(&mut src), Ok(()));
    let text = src.text().expect("recorded script source fits in 4096 bytes");
    assert!(text.contains("let mut script = Script::new();"), "missing header:\n{text}");
    assert!(text.contains("script.expect_answer("), "missing expect_answer:\n{text}");
    assert!(text.contains("Send {"), "missing Send request:\n{text}");
    assert!(text.contains("RecvWithTimeout {"), "missing RecvWithTimeout request:\n{text}");
    assert!(text.contains("Close {"), "missing Close request:\n{text}");

    // 2. Also record & replay a run with an external `Stopped` cancellation + graceful `Close`.
    let mut cancel_live = LiveTransportHandler { step: 0, cancel_at_step: Some(0) };
    let mut cancel_rec = RecordHandler::new(&mut cancel_live);
    let cancel_live_res = drive(
        &mut cancel_rec,
        &mut (),
        HttpExchange::new(conn, 10, 8, ExchangePlant::None),
        DriveOpts { max_steps: 16 },
    );
    assert_eq!(cancel_live_res, Err(DriveError::Machine(NetErr::Reset)));
    assert_eq!(cancel_rec.entries().len(), 2);
    assert!(matches!(
        cancel_rec.entries().first(),
        Some(TranscriptEntry::Stopped {
            req: TransportReq::Send { offset: 0, len: 10, .. },
            stopped,
        }) if *stopped == Stopped::cancelled(GraceBudget::DEFAULT)
    ));

    let mut cancel_replay = cancel_rec.into_script();
    let cancel_replay_res = drive(
        &mut cancel_replay,
        &mut (),
        HttpExchange::new(conn, 10, 8, ExchangePlant::None),
        DriveOpts { max_steps: 16 },
    );
    assert_eq!(cancel_replay_res, Err(DriveError::Machine(NetErr::Reset)));
    assert_eq!(cancel_replay.finish(), Ok(()));

    let mut cancel_src = FixedString::<2048>::new();
    assert_eq!(cancel_rec.emit_script_source(&mut cancel_src), Ok(()));
    let cancel_text = cancel_src.text().expect("cancel script source fits in 2048 bytes");
    assert!(cancel_text.contains("script.expect_stop("), "missing expect_stop:\n{cancel_text}");
    assert!(cancel_text.contains("Stopped::cancelled("), "missing Stopped::cancelled:\n{cancel_text}");

    let mut live = LiveTransportHandler { step: 0, cancel_at_step: None };
    let mut custom = RecordHandler::<_, TransportReq, TransportAns, 65>::with_capacity(&mut live);
    for _ in 0..65 {
        custom.perform(TransportReq::Close { conn }, |_| ()).unwrap();
    }
    let mut source = FixedString::<8192>::new();
    custom.emit_script_source(&mut source).unwrap();
    assert!(source.text().unwrap().starts_with("let mut script = Script::<_, _, 65>::with_capacity();"));
}

#[test]
fn unified_primitives_share_nominal_types_with_blaze_own() {
    use core::any::TypeId;

    assert_eq!(TypeId::of::<FixedVec<u32, 4>>(), TypeId::of::<blaze_own::FixedVec<u32, 4>>());
    assert_eq!(TypeId::of::<crate::Full<u32>>(), TypeId::of::<blaze_own::Full<u32>>());
    assert_eq!(TypeId::of::<crate::NoPlant>(), TypeId::of::<blaze_own::planted::NoPlant>());
    assert_eq!(
        TypeId::of::<crate::Plant<TaskFramePlant>>(),
        TypeId::of::<blaze_own::planted::Plant<TaskFramePlant>>()
    );

    // `Arena::of_frame` + `CompactVec::push` and `Brand` from
    // `blaze_machine::with_brand` interoperate directly with `blaze_own::BrandedAlloc`
    // and `blaze_machine::BufferRing` in the same branded scope.
    let inline = Inline::<256>::new();
    let erased = Erased::new(&inline);
    let arena = Arena::of_frame(&erased);
    with alloc = arena.alloc() {
        let mut v = CompactVec::<u32>::new();
        v.push(42);
        assert_eq!(v.as_slice(), &[42]);
        v.drop_with(arena);
    }
    with_brand(|brand| {
        assert_eq!(
            TypeId::of::<crate::Brand<'static>>(),
            TypeId::of::<blaze_own::Brand<'static>>()
        );
        let branded = BrandedAlloc::new(&inline, brand);
        let mut ring = BufferRing::<1>::with_words(RingGroupId(1), 4, branded.brand()).unwrap();
        let lease = ring.acquire_for_rx(16).unwrap();
        assert_eq!(ring.release(lease.into_return()), Ok(()));
        assert_eq!(ring.verify_drained(), Ok(()));
    });
}

// ---------------------------------------------------------------------------
// 8. Compiled `.do` workflow -> `Machine` / `Handler` caller bridge
// ---------------------------------------------------------------------------

/// Models the flat zero-`Pin` state frame produced by `split_do_machine_body_bounded` for a
/// 2-step workflow (`Send.do`, `RecvWithTimeout.do`, and `defer { Close.do }`).
#[derive(Debug)]
struct CompiledExchangeFrame {
    tag: u8,
    conn: ConnToken,
    req_len: usize,
    got: usize,
    outcome: Option<Result<usize, NetErr>>,
}

impl CompiledExchangeFrame {
    fn new(conn: ConnToken, req_len: usize) -> Self {
        Self { tag: 0, conn, req_len, got: 0, outcome: None }
    }
}

impl DoWorkflow for CompiledExchangeFrame {
    type Req = TransportReq;
    type Out = Result<usize, NetErr>;

    fn step(
        &mut self,
        answer: Option<TransportAns>,
        _cx: &mut (),
    ) -> DoStep<TransportReq, Result<usize, NetErr>> {
        match (self.tag, answer) {
            (0, None) => {
                self.tag = 1;
                DoStep::ask(TransportReq::Send { conn: self.conn, offset: 0, len: self.req_len }, 0)
            }
            (1, Some(TransportAns::Sent(Ok(n)))) => {
                self.tag = 2;
                let _ = n;
                DoStep::ask(
                    TransportReq::RecvWithTimeout { conn: self.conn, timeout_ms: 500 },
                    1,
                )
            }
            (1, Some(TransportAns::Sent(Err(e)))) => {
                self.tag = 3;
                self.outcome = Some(Err(e));
                DoStep::ask(TransportReq::Close { conn: self.conn }, 2)
            }
            (2, Some(TransportAns::RecvOrTimeout(RaceOutcome::First(Ok(n))))) => {
                self.got += n;
                self.tag = 3;
                self.outcome = Some(Ok(self.got));
                DoStep::ask(TransportReq::Close { conn: self.conn }, 2)
            }
            (2, Some(TransportAns::RecvOrTimeout(RaceOutcome::Second(())))) => {
                self.tag = 3;
                self.outcome = Some(Err(NetErr::TimedOut));
                DoStep::ask(TransportReq::Close { conn: self.conn }, 2)
            }
            (2, Some(TransportAns::RecvOrTimeout(RaceOutcome::First(Err(e))))) => {
                self.tag = 3;
                self.outcome = Some(Err(e));
                DoStep::ask(TransportReq::Close { conn: self.conn }, 2)
            }
            (3, Some(TransportAns::Closed(Ok(())))) => {
                self.tag = 4;
                DoStep::done(self.outcome.unwrap_or(Err(NetErr::CloseFailed)))
            }
            (3, Some(TransportAns::Closed(Err(e)))) => {
                self.tag = 4;
                DoStep::done(Err(e))
            }
            other => unreachable!("unexpected compiled workflow transition: {other:?}"),
        }
    }

    fn on_cancel(
        &mut self,
        _stopped: Stopped,
        _cx: &mut (),
    ) -> CancelAction<DoStep<TransportReq, Result<usize, NetErr>>> {
        // LIFO `defer { Close.do }` runs on cancellation from any open suspend point.
        if self.tag == 1 || self.tag == 2 {
            self.tag = 3;
            self.outcome = Some(Err(NetErr::Reset));
            CancelAction::Cleanup(DoStep::ask(TransportReq::Close { conn: self.conn }, 2))
        } else {
            CancelAction::Abandon
        }
    }
}

#[test]
fn compiled_do_workflow_drives_through_script_handler_and_cancellation() {
    fn assert_send_and_unpin<T: Send + Unpin>(v: T) -> T {
        v
    }

    // 1. Verify raw compiled `.do` status decoder matches `blaze_build::DO_STATUS_*`.
    assert_eq!(decode_do_status(DO_STATUS_ASK, 0), Some(DoStatus::Ask { point: 0 }));
    assert_eq!(decode_do_status(DO_STATUS_ASK, 7), Some(DoStatus::Ask { point: 7 }));
    assert_eq!(decode_do_status(DO_STATUS_ASK, u64::from(u32::MAX) + 1), None);
    assert_eq!(decode_do_status(DO_STATUS_DONE, 0), Some(DoStatus::Done));
    assert_eq!(decode_do_status(DO_STATUS_DONE, u64::MAX), None);
    assert_eq!(decode_do_status(2, 0), None);

    let conn = ConnToken { slot: 9, generation: NonZeroU32::new(3).unwrap() };

    // 2. Drive a fallible compiled `.do` workflow directly through `drive_do_result` + `Script`
    //    without any hand-written `Machine` impl, proving zero-`Pin` (`Send + Unpin`).
    let mut script: Script<TransportReq, TransportAns> = Script::new();
    script.expect_answer(TransportReq::Send { conn, offset: 0, len: 12 }, TransportAns::Sent(Ok(12)));
    script.expect_answer(
        TransportReq::RecvWithTimeout { conn, timeout_ms: 500 },
        TransportAns::RecvOrTimeout(RaceOutcome::First(Ok(24))),
    );
    script.expect_answer(TransportReq::Close { conn }, TransportAns::Closed(Ok(())));

    let machine = assert_send_and_unpin(CompiledResultMachine::new(CompiledExchangeFrame::new(conn, 12)));
    assert_eq!(machine.last_point(), None);
    let res = drive(&mut script, &mut (), machine, DriveOpts { max_steps: 8 });
    assert_eq!(res, Ok(24));
    assert_eq!(script.finish(), Ok(()));

    // 3. Drive the same workflow on an external `Stopped` cancellation and verify LIFO `on_cancel`
    //    `Close` runs cleanly via `drive_do_result`.
    let mut cancel_script: Script<TransportReq, TransportAns> = Script::new();
    cancel_script.expect_stop(
        TransportReq::Send { conn, offset: 0, len: 12 },
        Stopped::cancelled(GraceBudget::DEFAULT),
    );
    cancel_script.expect_answer(TransportReq::Close { conn }, TransportAns::Closed(Ok(())));

    let cancel_res = drive_do_result(
        &mut cancel_script,
        &mut (),
        CompiledExchangeFrame::new(conn, 12),
        DriveOpts { max_steps: 8 },
    );
    assert_eq!(cancel_res, Err(DriveError::Machine(NetErr::Reset)));
    assert_eq!(cancel_script.finish(), Ok(()));

    // 4. Drive a zero-boilerplate `FnDoWorkflow` via `drive_do` (and `CompiledMachine`), proving
    //    direct function-pointer / closure interoperability with `Handler` and `RecordHandler`.
    let mut fn_script: Script<TransportReq, TransportAns> = Script::new();
    fn_script.expect_answer(TransportReq::Send { conn, offset: 0, len: 4 }, TransportAns::Sent(Ok(4)));
    fn_script.expect_answer(TransportReq::Close { conn }, TransportAns::Closed(Ok(())));

    let wf = assert_send_and_unpin(FnDoWorkflow::new(
        (0u8, conn),
        |state: &mut (u8, ConnToken), ans: Option<TransportAns>, _cx: &mut ()| match (state.0, ans) {
            (0, None) => {
                state.0 = 1;
                DoStep::ask(TransportReq::Send { conn: state.1, offset: 0, len: 4 }, 0)
            }
            (1, Some(TransportAns::Sent(Ok(n)))) => {
                state.0 = 2;
                let _ = n;
                DoStep::ask(TransportReq::Close { conn: state.1 }, 1)
            }
            (2, Some(TransportAns::Closed(Ok(())))) => {
                state.0 = 3;
                DoStep::done(4usize)
            }
            other => unreachable!("unexpected FnDoWorkflow state: {other:?}"),
        },
        |_state: &mut (u8, ConnToken), _stopped: Stopped, _cx: &mut ()| CancelAction::Abandon,
    ));
    let mut rec = RecordHandler::new(&mut fn_script);
    let out = drive_do(&mut rec, &mut (), wf, DriveOpts { max_steps: 8 });
    assert_eq!(out, Ok(4));
    assert_eq!(rec.entries().len(), 2);
    assert_eq!(fn_script.finish(), Ok(()));

    // Confirm `CompiledMachine::new` also wraps `FnDoWorkflow` directly as `Send + Unpin`.
    let idle = assert_send_and_unpin(CompiledMachine::new(CompiledExchangeFrame::new(conn, 4)));
    assert_eq!(idle.workflow().tag, 0);
    let _ = idle.into_inner();
}

// ---------------------------------------------------------------------------
// 9. Myhill-Nerode Hopcroft minimizer & Büchi fair-liveness verifier + planted-bug controls
// ---------------------------------------------------------------------------

#[test]
fn minimization_preserves_handles_and_rejects_forged_quotients() {
    use crate::{MAX_GRAPH_STATES, NoPlant, minimize_graph_unverified_with, verify_minimality};

    const ENTRY: StateId = StateId(0);
    const LIVE: StateId = StateId(1);
    const EMPTY: StateId = StateId(2);
    const STATES: [StateNode; 3] = [
        StateNode { id: ENTRY, name: "Entry", loop_state: false, initial_handles: 0 },
        StateNode { id: LIVE, name: "Live", loop_state: false, initial_handles: 0 },
        StateNode { id: EMPTY, name: "Empty", loop_state: false, initial_handles: 0 },
    ];
    const EDGES: [GraphEdge; 4] = [
        GraphEdge { from: ENTRY, kind: EdgeKind::Ask { to: LIVE }, handle_op: HandleOp::Open(HandleSlot(0)), label: "open" },
        GraphEdge { from: ENTRY, kind: EdgeKind::Ask { to: EMPTY }, handle_op: HandleOp::None, label: "skip" },
        GraphEdge { from: LIVE, kind: EdgeKind::Abandon, handle_op: HandleOp::None, label: "stop" },
        GraphEdge { from: EMPTY, kind: EdgeKind::Abandon, handle_op: HandleOp::None, label: "stop" },
    ];
    let graph = MachineGraph {
        name: "DistinctObligations",
        entry: ENTRY,
        grace_max_steps: 1,
        states: &STATES,
        edges: &EDGES,
    };
    assert_eq!(verify_graph(&graph), Ok(()));
    let mut candidate = minimize_graph_unverified_with(&graph, NoPlant).unwrap();
    assert!(!candidate.map.are_equivalent(LIVE, EMPTY));
    assert_eq!(verify_graph(&candidate.graph.as_machine_graph()), Ok(()));
    assert!(verify_minimality(&graph, &candidate).is_ok());

    let mut oversized = [STATES[0]; MAX_GRAPH_STATES + 1];
    for (i, state) in oversized.iter_mut().enumerate() {
        state.id = StateId(u16::try_from(i).unwrap());
    }
    let too_many = MachineGraph { states: &oversized, ..graph };
    assert!(verify_minimality(&too_many, &candidate).is_err());
    candidate.graph.grace_max_steps = 2;
    assert!(verify_minimality(&graph, &candidate).is_err());
    candidate.graph.grace_max_steps = graph.grace_max_steps;
    let extra = GraphEdge { from: StateId(u16::MAX), ..EDGES[2] };
    assert!(candidate.graph.edges.push(extra).is_ok());
    assert!(verify_minimality(&graph, &candidate).is_err());
}

#[test]
fn myhill_nerode_collapses_bisimilar_states_prunes_unreachable_and_preserves_verify_graph() {
    use crate::{
        MinimizePlant, QuotientError, minimize_graph, minimize_graph_unverified_with,
        verify_minimality,
    };

    const INIT: StateId = StateId(0);
    const BRANCH_A: StateId = StateId(1);
    const BRANCH_B: StateId = StateId(2);
    const FINAL_A: StateId = StateId(3);
    const FINAL_B: StateId = StateId(4);
    const ORPHAN: StateId = StateId(99);
    const FILE: HandleSlot = HandleSlot(0);

    // BRANCH_A and BRANCH_B are symmetric clones; FINAL_A and FINAL_B are symmetric clones;
    // ORPHAN is unreachable from INIT.
    const STATES: [StateNode; 6] = [
        StateNode { id: INIT, name: "Init", loop_state: false, initial_handles: 0 },
        StateNode { id: BRANCH_A, name: "BranchA", loop_state: false, initial_handles: 0 },
        StateNode { id: BRANCH_B, name: "BranchB", loop_state: false, initial_handles: 0 },
        StateNode { id: FINAL_A, name: "FinalA", loop_state: false, initial_handles: 0 },
        StateNode { id: FINAL_B, name: "FinalB", loop_state: false, initial_handles: 0 },
        StateNode { id: ORPHAN, name: "Orphan", loop_state: false, initial_handles: 0 },
    ];
    const EDGES: [GraphEdge; 10] = [
        GraphEdge {
            from: INIT,
            kind: EdgeKind::Ask { to: BRANCH_A },
            handle_op: HandleOp::Open(FILE),
            label: "route_left",
        },
        GraphEdge {
            from: INIT,
            kind: EdgeKind::Ask { to: BRANCH_B },
            handle_op: HandleOp::Open(FILE),
            label: "route_right",
        },
        GraphEdge {
            from: BRANCH_A,
            kind: EdgeKind::Ask { to: FINAL_A },
            handle_op: HandleOp::Close(FILE),
            label: "flush",
        },
        GraphEdge {
            from: BRANCH_B,
            kind: EdgeKind::Ask { to: FINAL_B },
            handle_op: HandleOp::Close(FILE),
            label: "flush",
        },
        GraphEdge {
            from: BRANCH_A,
            kind: EdgeKind::CancelCleanup { to: FINAL_A },
            handle_op: HandleOp::Close(FILE),
            label: "cancel_close",
        },
        GraphEdge {
            from: BRANCH_B,
            kind: EdgeKind::CancelCleanup { to: FINAL_B },
            handle_op: HandleOp::Close(FILE),
            label: "cancel_close",
        },
        GraphEdge {
            from: FINAL_A,
            kind: EdgeKind::Done,
            handle_op: HandleOp::None,
            label: "ok",
        },
        GraphEdge {
            from: FINAL_B,
            kind: EdgeKind::Done,
            handle_op: HandleOp::None,
            label: "ok",
        },
        GraphEdge {
            from: ORPHAN,
            kind: EdgeKind::Fail,
            handle_op: HandleOp::None,
            label: "dead",
        },
        GraphEdge {
            from: INIT,
            kind: EdgeKind::Fail,
            handle_op: HandleOp::None,
            label: "open_err",
        },
    ];

    let graph = MachineGraph {
        name: "RedundantPipeline",
        entry: INIT,
        grace_max_steps: 2,
        states: &STATES,
        edges: &EDGES,
    };

    let minimized = minimize_graph(&graph).expect("minimization must succeed");
    assert_eq!(minimized.proof.original_states(), 6);
    assert_eq!(minimized.proof.reachable_states(), 5);
    assert_eq!(minimized.proof.minimized_states(), 3);
    assert_eq!(minimized.proof.collapsed_states(), 2);
    assert!(minimized.proof.is_deterministic());

    assert_eq!(minimized.map.unreachable_count(), 1);
    assert_eq!(minimized.map.map_state(ORPHAN), None);
    assert_eq!(minimized.map.map_state(INIT), Some(StateId(0)));
    assert!(minimized.map.are_equivalent(BRANCH_A, BRANCH_B));
    assert!(minimized.map.are_equivalent(FINAL_A, FINAL_B));
    assert!(!minimized.map.are_equivalent(BRANCH_A, FINAL_A));

    // Minimized quotient is directly verifiable by `verify_graph` with zero conversion.
    let min_view = minimized.graph.as_machine_graph();
    assert_eq!(verify_graph(&min_view), Ok(()));

    // Idempotence: minimizing the minimized graph collapses 0 states.
    let again = minimize_graph(&min_view).expect("idempotent minimization must succeed");
    assert_eq!(again.proof.minimized_states(), 3);
    assert_eq!(again.proof.collapsed_states(), 0);

    // Planted-bug control 1: `SplitEquivalent` preserves bisimulation but breaks minimality;
    // `verify_minimality` must catch `NotMinimal`.
    let non_minimal = minimize_graph_unverified_with(&graph, MinimizePlant::SplitEquivalent)
        .expect("unverified candidate builds");
    assert_eq!(non_minimal.graph.states.len(), 4);
    assert!(matches!(
        verify_minimality(&graph, &non_minimal),
        Err(QuotientError::NotMinimal { .. })
    ));

    // Planted-bug control 2: `CorruptMerge` breaks transition bisimulation; `verify_minimality`
    // must catch it.
    let corrupted = minimize_graph_unverified_with(&graph, MinimizePlant::CorruptMerge)
        .expect("corrupted candidate builds");
    assert!(verify_minimality(&graph, &corrupted).is_err());
}

#[test]
fn myhill_nerode_hopcroft_splits_identical_p0_states_and_catches_skip_refinement_plant() {
    use crate::{
        MinimizePlant, QuotientError, minimize_graph, minimize_graph_unverified_with,
        verify_minimality,
    };

    const ENTRY: StateId = StateId(0);
    const S_GOOD: StateId = StateId(1);
    const S_BAD: StateId = StateId(2);
    const TERM_OK: StateId = StateId(3);
    const TERM_ERR: StateId = StateId(4);

    // S_GOOD and S_BAD have IDENTICAL P_0 signatures (`loop_state: false`, no terminal edges,
    // same enabled symbol `"next"`), but `"next"` leads S_GOOD -> TERM_OK (Done) and
    // S_BAD -> TERM_ERR (Fail). Hopcroft refinement must split them!
    const STATES: [StateNode; 5] = [
        StateNode { id: ENTRY, name: "Entry", loop_state: false, initial_handles: 0 },
        StateNode { id: S_GOOD, name: "Good", loop_state: false, initial_handles: 0 },
        StateNode { id: S_BAD, name: "Bad", loop_state: false, initial_handles: 0 },
        StateNode { id: TERM_OK, name: "TermOk", loop_state: false, initial_handles: 0 },
        StateNode { id: TERM_ERR, name: "TermErr", loop_state: false, initial_handles: 0 },
    ];
    const EDGES: [GraphEdge; 6] = [
        GraphEdge { from: ENTRY, kind: EdgeKind::Ask { to: S_GOOD }, handle_op: HandleOp::None, label: "a" },
        GraphEdge { from: ENTRY, kind: EdgeKind::Ask { to: S_BAD }, handle_op: HandleOp::None, label: "b" },
        GraphEdge { from: S_GOOD, kind: EdgeKind::Ask { to: TERM_OK }, handle_op: HandleOp::None, label: "next" },
        GraphEdge { from: S_BAD, kind: EdgeKind::Ask { to: TERM_ERR }, handle_op: HandleOp::None, label: "next" },
        GraphEdge { from: TERM_OK, kind: EdgeKind::Done, handle_op: HandleOp::None, label: "done" },
        GraphEdge { from: TERM_ERR, kind: EdgeKind::Fail, handle_op: HandleOp::None, label: "fail" },
    ];

    let graph = MachineGraph {
        name: "RefinementNeeded",
        entry: ENTRY,
        grace_max_steps: 1,
        states: &STATES,
        edges: &EDGES,
    };

    let minimized = minimize_graph(&graph).expect("Hopcroft refinement must succeed");
    assert_eq!(minimized.proof.minimized_states(), 5);
    assert!(minimized.proof.refinement_splits() >= 1);
    assert!(!minimized.map.are_equivalent(S_GOOD, S_BAD));

    // Planted-bug control: skipping Hopcroft refinement leaves S_GOOD and S_BAD collapsed in P_0,
    // which `verify_minimality` must catch as `TransitionMismatch`!
    let unrefined = minimize_graph_unverified_with(&graph, MinimizePlant::SkipRefinement)
        .expect("unrefined candidate builds");
    assert!(unrefined.map.are_equivalent(S_GOOD, S_BAD));
    assert!(matches!(
        verify_minimality(&graph, &unrefined),
        Err(QuotientError::TransitionMismatch { .. })
    ));
}

#[test]
fn myhill_nerode_nondeterministic_bisimulation_collapses_exact_clones() {
    use crate::minimize_graph;

    const INIT: StateId = StateId(0);
    const ND_1: StateId = StateId(1);
    const ND_2: StateId = StateId(2);
    const OK: StateId = StateId(3);
    const ERR: StateId = StateId(4);

    // ND_1 and ND_2 both nondeterministically transition on `"step"` to `{OK, ERR}`.
    const STATES: [StateNode; 5] = [
        StateNode { id: INIT, name: "Init", loop_state: false, initial_handles: 0 },
        StateNode { id: ND_1, name: "Nd1", loop_state: false, initial_handles: 0 },
        StateNode { id: ND_2, name: "Nd2", loop_state: false, initial_handles: 0 },
        StateNode { id: OK, name: "Ok", loop_state: false, initial_handles: 0 },
        StateNode { id: ERR, name: "Err", loop_state: false, initial_handles: 0 },
    ];
    const EDGES: [GraphEdge; 8] = [
        GraphEdge { from: INIT, kind: EdgeKind::Ask { to: ND_1 }, handle_op: HandleOp::None, label: "go" },
        GraphEdge { from: INIT, kind: EdgeKind::Ask { to: ND_2 }, handle_op: HandleOp::None, label: "go" },
        GraphEdge { from: ND_1, kind: EdgeKind::Ask { to: OK }, handle_op: HandleOp::None, label: "step" },
        GraphEdge { from: ND_1, kind: EdgeKind::Ask { to: ERR }, handle_op: HandleOp::None, label: "step" },
        GraphEdge { from: ND_2, kind: EdgeKind::Ask { to: OK }, handle_op: HandleOp::None, label: "step" },
        GraphEdge { from: ND_2, kind: EdgeKind::Ask { to: ERR }, handle_op: HandleOp::None, label: "step" },
        GraphEdge { from: OK, kind: EdgeKind::Done, handle_op: HandleOp::None, label: "done" },
        GraphEdge { from: ERR, kind: EdgeKind::Fail, handle_op: HandleOp::None, label: "fail" },
    ];

    let graph = MachineGraph {
        name: "NondetBisim",
        entry: INIT,
        grace_max_steps: 1,
        states: &STATES,
        edges: &EDGES,
    };

    let minimized = minimize_graph(&graph).expect("nondet bisimulation must succeed");
    assert!(!minimized.proof.is_deterministic());
    assert_eq!(minimized.proof.minimized_states(), 4);
    assert!(minimized.map.are_equivalent(ND_1, ND_2));
    assert!(!minimized.map.are_equivalent(OK, ERR));
}

#[test]
fn buchi_proves_fair_retry_progress_and_catches_unfair_starvation_with_plant_controls() {
    use crate::{
        BuchiError, BuchiPlant, FairnessRule, LivenessSpec, verify_buchi_liveness,
        verify_buchi_liveness_with,
    };

    const INIT: StateId = StateId(0);
    const WAITING: StateId = StateId(1);

    const STATES: [StateNode; 2] = [
        StateNode { id: INIT, name: "Init", loop_state: false, initial_handles: 0 },
        StateNode { id: WAITING, name: "Waiting", loop_state: false, initial_handles: 0 },
    ];
    const EDGES: [GraphEdge; 3] = [
        GraphEdge { from: INIT, kind: EdgeKind::Ask { to: WAITING }, handle_op: HandleOp::None, label: "send" },
        GraphEdge { from: WAITING, kind: EdgeKind::Ask { to: WAITING }, handle_op: HandleOp::None, label: "timeout_retry" },
        GraphEdge { from: WAITING, kind: EdgeKind::Done, handle_op: HandleOp::None, label: "ack" },
    ];

    let graph = MachineGraph {
        name: "RetryClient",
        entry: INIT,
        grace_max_steps: 1,
        states: &STATES,
        edges: &EDGES,
    };

    const REQ: [StateId; 1] = [WAITING];
    const ACC: [StateId; 0] = [];

    // 1. Without fairness: `Waiting -> Waiting` is an infinite starvation cycle.
    let unfair_spec = LivenessSpec::new(&REQ, &ACC);
    let err = verify_buchi_liveness(&graph, &unfair_spec)
        .expect_err("without fairness, retry self-loop must violate liveness");
    let BuchiError::LivenessViolation(lasso) = err else {
        panic!("expected LivenessViolation, got {err:?}");
    };
    assert_eq!(lasso.trigger_state, WAITING);
    assert_eq!(lasso.prefix.as_slice(), &[INIT]);
    assert_eq!(lasso.cycle.as_slice(), &[WAITING]);
    assert!(lasso.verify(&graph, &unfair_spec));

    // Planted-bug control: skipping Red DFS misses the starvation cycle!
    assert!(verify_buchi_liveness_with(&graph, &unfair_spec, BuchiPlant::SkipRedDfs).is_ok());

    // 2. With strong fairness on `(Waiting, "ack")`: liveness holds!
    const STRONG_FAIR: [FairnessRule; 1] = [FairnessRule::StrongEdge { from: WAITING, label: "ack" }];
    let fair_spec = LivenessSpec::with_fairness(&REQ, &ACC, &STRONG_FAIR);
    let proof = verify_buchi_liveness(&graph, &fair_spec)
        .expect("with strong fairness on ack, retry loop must prove live");
    assert_eq!(proof.states_explored(), 2);
    assert_eq!(proof.request_states_monitored(), 1);
    assert_eq!(proof.fairness_rules_count(), 1);

    // Planted-bug control: ignoring fairness produces a spurious violation!
    assert!(matches!(
        verify_buchi_liveness_with(&graph, &fair_spec, BuchiPlant::IgnoreFairness),
        Err(BuchiError::LivenessViolation(_))
    ));

    // 3. With weak fairness justice on `Waiting`: pure self-loop is ruled out because `ack` escapes.
    const WEAK_FAIR: [FairnessRule; 1] = [FairnessRule::WeakState { state: WAITING }];
    let weak_spec = LivenessSpec::with_fairness(&REQ, &ACC, &WEAK_FAIR);
    assert!(verify_buchi_liveness(&graph, &weak_spec).is_ok());
    let mut repeated = lasso;
    assert!(repeated.cycle.push(WAITING).is_ok());
    assert!(!repeated.verify(&graph, &weak_spec));

    // A disabled cancel edge cannot force progress on a normal execution.
    let mut cancel_edges = EDGES;
    cancel_edges[2].kind = EdgeKind::CancelCleanup { to: INIT };
    let cancel_graph = MachineGraph { edges: &cancel_edges, ..graph };
    let err = verify_buchi_liveness(&cancel_graph, &fair_spec).unwrap_err();
    let BuchiError::LivenessViolation(witness) = err else {
        panic!("expected starvation on disabled cancel edge, got {err:?}");
    };
    assert!(witness.verify(&cancel_graph, &fair_spec));
}

#[test]
fn buchi_catches_livelock_cycle_even_under_fairness_and_composes_with_myhill_nerode() {
    use crate::{
        BuchiError, BuchiPlant, FairnessRule, LivenessSpec, minimize_graph, verify_buchi_liveness,
        verify_buchi_liveness_with,
    };

    const IDLE: StateId = StateId(0);
    const REQ: StateId = StateId(1);
    const PING: StateId = StateId(2);
    const PONG: StateId = StateId(3);

    const STATES: [StateNode; 4] = [
        StateNode { id: IDLE, name: "Idle", loop_state: true, initial_handles: 0 },
        StateNode { id: REQ, name: "Req", loop_state: false, initial_handles: 0 },
        StateNode { id: PING, name: "Ping", loop_state: false, initial_handles: 0 },
        StateNode { id: PONG, name: "Pong", loop_state: false, initial_handles: 0 },
    ];
    const EDGES: [GraphEdge; 5] = [
        GraphEdge { from: IDLE, kind: EdgeKind::Ask { to: REQ }, handle_op: HandleOp::None, label: "accept" },
        GraphEdge { from: REQ, kind: EdgeKind::Ask { to: IDLE }, handle_op: HandleOp::None, label: "fast_reply" },
        GraphEdge { from: REQ, kind: EdgeKind::Ask { to: PING }, handle_op: HandleOp::None, label: "slow_path" },
        GraphEdge { from: PING, kind: EdgeKind::Ask { to: PONG }, handle_op: HandleOp::None, label: "ping" },
        GraphEdge { from: PONG, kind: EdgeKind::Ask { to: PING }, handle_op: HandleOp::None, label: "pong" },
    ];

    let graph = MachineGraph {
        name: "ServerLivelock",
        entry: IDLE,
        grace_max_steps: 2,
        states: &STATES,
        edges: &EDGES,
    };

    const REQ_SET: [StateId; 1] = [REQ];
    const ACC_SET: [StateId; 1] = [IDLE];
    // Even with strong fairness on `(REQ, "fast_reply")`, once a run takes `slow_path` into
    // `Ping <-> Pong`, `REQ` is never revisited and `Ping <-> Pong` livelocks forever!
    const FAIR: [FairnessRule; 1] = [FairnessRule::StrongEdge { from: REQ, label: "fast_reply" }];
    let spec = LivenessSpec::with_fairness(&REQ_SET, &ACC_SET, &FAIR);

    let err = verify_buchi_liveness(&graph, &spec).expect_err("Ping<->Pong livelock must be caught");
    let BuchiError::LivenessViolation(lasso) = err else {
        panic!("expected LivenessViolation, got {err:?}");
    };
    assert_eq!(lasso.trigger_state, REQ);
    assert_eq!(lasso.cycle.len(), 2);
    assert!(lasso.cycle.as_slice().contains(&PING));
    assert!(lasso.cycle.as_slice().contains(&PONG));
    assert!(lasso.verify(&graph, &spec));

    // Planted-bug control: skipping Red DFS misses the livelock.
    assert!(verify_buchi_liveness_with(&graph, &spec, BuchiPlant::SkipRedDfs).is_ok());

    // Compose with Myhill-Nerode minimization: minimize a redundant fair daemon and verify
    // Büchi liveness directly on `minimized.graph.as_machine_graph()`.
    const D_IDLE: StateId = StateId(0);
    const D_WORK_A: StateId = StateId(1);
    const D_WORK_B: StateId = StateId(2);
    const D_STATES: [StateNode; 3] = [
        StateNode { id: D_IDLE, name: "Idle", loop_state: true, initial_handles: 0 },
        StateNode { id: D_WORK_A, name: "WorkA", loop_state: false, initial_handles: 0 },
        StateNode { id: D_WORK_B, name: "WorkB", loop_state: false, initial_handles: 0 },
    ];
    const D_EDGES: [GraphEdge; 4] = [
        GraphEdge { from: D_IDLE, kind: EdgeKind::Ask { to: D_WORK_A }, handle_op: HandleOp::None, label: "req_a" },
        GraphEdge { from: D_IDLE, kind: EdgeKind::Ask { to: D_WORK_B }, handle_op: HandleOp::None, label: "req_b" },
        GraphEdge { from: D_WORK_A, kind: EdgeKind::Ask { to: D_IDLE }, handle_op: HandleOp::None, label: "reply" },
        GraphEdge { from: D_WORK_B, kind: EdgeKind::Ask { to: D_IDLE }, handle_op: HandleOp::None, label: "reply" },
    ];
    let daemon = MachineGraph {
        name: "FairDaemon",
        entry: D_IDLE,
        grace_max_steps: 1,
        states: &D_STATES,
        edges: &D_EDGES,
    };
    let min_daemon = minimize_graph(&daemon).expect("daemon minimization succeeds");
    assert_eq!(min_daemon.proof.minimized_states(), 2);
    assert!(min_daemon.map.are_equivalent(D_WORK_A, D_WORK_B));

    let min_idle = min_daemon.map.map_state(D_IDLE).expect("idle mapped");
    let min_work = min_daemon.map.map_state(D_WORK_A).expect("work mapped");
    let min_reqs = [min_work];
    let min_accs = [min_idle];
    let min_spec = LivenessSpec::new(&min_reqs, &min_accs);
    let min_view = min_daemon.graph.as_machine_graph();
    assert!(verify_buchi_liveness(&min_view, &min_spec).is_ok());
}

#[test]
fn buchi_reports_oversized_fair_cycle_without_truncating_it() {
    use crate::{BuchiError, FairnessRule, LivenessSpec, MAX_GRAPH_STATES, verify_buchi_liveness};

    const ENTRY: StateId = StateId(0);
    let mut states = [StateNode { id: ENTRY, name: "Ring", loop_state: false, initial_handles: 0 }; MAX_GRAPH_STATES];
    let mut edges = [GraphEdge {
        from: ENTRY, kind: EdgeKind::Ask { to: ENTRY }, handle_op: HandleOp::None, label: "advance",
    }; MAX_GRAPH_STATES + 1];
    for (i, state) in states.iter_mut().enumerate() {
        state.id = StateId(u16::try_from(i).unwrap());
        edges[i].from = state.id;
        let to = StateId(u16::try_from((i + 1) % MAX_GRAPH_STATES).unwrap());
        edges[i].kind = EdgeKind::Ask { to };
    }
    edges[MAX_GRAPH_STATES].label = "wait";
    let graph = MachineGraph {
        name: "FairRing", entry: ENTRY, grace_max_steps: 1, states: &states, edges: &edges,
    };
    // Every fair period needs one full ring traversal and at least one extra self-loop.
    let rules = [
        FairnessRule::StrongEdge { from: ENTRY, label: "wait" },
        FairnessRule::StrongEdge { from: ENTRY, label: "advance" },
    ];
    let spec = LivenessSpec::with_fairness(&[ENTRY], &[], &rules);
    assert_eq!(verify_buchi_liveness(&graph, &spec), Err(BuchiError::WitnessLimit));
}

#[test]
fn buchi_handles_fair_edge_staying_inside_livelock_scc() {
    use crate::{BuchiError, FairnessRule, LivenessSpec, verify_buchi_liveness};

    const ENTRY: StateId = StateId(0);
    const SPIN_A: StateId = StateId(1);
    const SPIN_B: StateId = StateId(2);
    const DETOUR: StateId = StateId(3);

    // Even if `SPIN_A --fair_detour--> DETOUR` is fair, `DETOUR` loops right back to `SPIN_A`,
    // so a fair starvation cycle (`SPIN_A -> DETOUR -> SPIN_A`) still exists and must be caught!
    const STATES: [StateNode; 4] = [
        StateNode { id: ENTRY, name: "Entry", loop_state: false, initial_handles: 0 },
        StateNode { id: SPIN_A, name: "SpinA", loop_state: false, initial_handles: 0 },
        StateNode { id: SPIN_B, name: "SpinB", loop_state: false, initial_handles: 0 },
        StateNode { id: DETOUR, name: "Detour", loop_state: false, initial_handles: 0 },
    ];
    const EDGES: [GraphEdge; 5] = [
        GraphEdge { from: ENTRY, kind: EdgeKind::Ask { to: SPIN_A }, handle_op: HandleOp::None, label: "start" },
        GraphEdge { from: SPIN_A, kind: EdgeKind::Ask { to: SPIN_B }, handle_op: HandleOp::None, label: "ab" },
        GraphEdge { from: SPIN_B, kind: EdgeKind::Ask { to: SPIN_A }, handle_op: HandleOp::None, label: "ba" },
        GraphEdge { from: SPIN_A, kind: EdgeKind::Ask { to: DETOUR }, handle_op: HandleOp::None, label: "fair_detour" },
        GraphEdge { from: DETOUR, kind: EdgeKind::Ask { to: SPIN_A }, handle_op: HandleOp::None, label: "return" },
    ];

    let graph = MachineGraph {
        name: "FairDetourLivelock",
        entry: ENTRY,
        grace_max_steps: 1,
        states: &STATES,
        edges: &EDGES,
    };

    const REQS: [StateId; 1] = [SPIN_A];
    const ACCS: [StateId; 0] = [];
    const FAIR: [FairnessRule; 1] = [FairnessRule::StrongEdge { from: SPIN_A, label: "fair_detour" }];
    let spec = LivenessSpec::with_fairness(&REQS, &ACCS, &FAIR);

    let err = verify_buchi_liveness(&graph, &spec).expect_err("fair detour still livelocks");
    let BuchiError::LivenessViolation(lasso) = err else {
        panic!("expected LivenessViolation, got {err:?}");
    };
    assert!(lasso.cycle.as_slice().contains(&DETOUR));
    assert!(lasso.verify(&graph, &spec));

    // The first forced detour introduces another fairness obligation earlier in rule order.
    let mut nested_edges = EDGES;
    nested_edges[1].kind = EdgeKind::Ask { to: SPIN_A };
    nested_edges[2].kind = EdgeKind::Ask { to: DETOUR };
    let extra = GraphEdge { from: DETOUR, kind: EdgeKind::Ask { to: SPIN_B }, handle_op: HandleOp::None, label: "nested" };
    let edges = [nested_edges[0], nested_edges[1], nested_edges[2], nested_edges[3], nested_edges[4], extra];
    let nested = MachineGraph { edges: &edges, ..graph };
    let rules = [FairnessRule::StrongEdge { from: DETOUR, label: "nested" }, FAIR[0]];
    let spec = LivenessSpec::with_fairness(&REQS, &ACCS, &rules);
    let err = verify_buchi_liveness(&nested, &spec).unwrap_err();
    let BuchiError::LivenessViolation(witness) = err else {
        panic!("expected fair nested detour, got {err:?}");
    };
    assert!(witness.cycle.as_slice().contains(&SPIN_B));
    assert!(witness.verify(&nested, &spec));
}

// ---------------------------------------------------------------------------
// 11. Zero-alloc stackless `VerifiedRace` + linear `TransferHandle` DST &
//     absorbing `terminal state` checks across `graph`, `myhill_nerode`, `buchi`
// ---------------------------------------------------------------------------

struct ReplicaTransferBranch {
    handle: crate::TransferHandle<u64>,
    ready_at_step: u8,
    steps: u8,
    valid_checksum: bool,
    fail_with: Option<u8>,
}

impl ReplicaTransferBranch {
    const fn new(
        handle_id: u32,
        slot: HandleSlot,
        payload: u64,
        ready_at_step: u8,
        valid_checksum: bool,
        fail_with: Option<u8>,
    ) -> Self {
        Self {
            handle: crate::TransferHandle::open(handle_id, slot, payload),
            ready_at_step,
            steps: 0,
            valid_checksum,
            fail_with,
        }
    }
}

impl crate::RaceBranch for ReplicaTransferBranch {
    type Output = (u64, bool);
    type Error = u8;
    type CancelReceipt = Option<crate::CancelledTransfer<u64>>;

    #[blaze::consumes]
    fn poll_step(mut self, now_us: u64) -> crate::BranchStep<Self, Self::Output, Self::Error> {
        self.steps = self.steps.saturating_add(1);
        if self.steps < self.ready_at_step {
            return crate::BranchStep::Pending(self);
        }
        let ReplicaTransferBranch { handle, valid_checksum, fail_with, .. } = self;
        if let Some(code) = fail_with {
            let _ = handle.cancel(CancelReason::Cancelled, now_us);
            return crate::BranchStep::Failed(code);
        }
        let payload = handle.commit();
        crate::BranchStep::Candidate((payload, valid_checksum))
    }

    #[blaze::consumes]
    fn cancel_linear(self, stopped: Stopped, now_us: u64) -> Self::CancelReceipt {
        Some(self.handle.cancel(stopped.reason, now_us))
    }
}

fn run_verified_race_dst<P: crate::Planted<crate::RacePlant>>(plant: P) {
    blaze_sim::check(Config::cases(200), |tape| {
        let ready_a = u8::try_from(tape.below(5, "ready_a") + 1).unwrap_or(1);
        let ready_b = u8::try_from(tape.below(5, "ready_b") + 1).unwrap_or(1);
        let valid_a = tape.below(3, "valid_a") != 0;
        let valid_b = tape.below(3, "valid_b") != 0;

        let branch_a = ReplicaTransferBranch::new(10, HandleSlot(0), 0xAA, ready_a, valid_a, None);
        let branch_b = ReplicaTransferBranch::new(20, HandleSlot(1), 0xBB, ready_b, valid_b, None);

        let mut schedule: FixedVec<(crate::RaceSlot, u64), 32> = FixedVec::new();
        let mut clock_us: u64 = 100;
        for _ in 0..32 {
            let slot = if tape.below(2, "slot") == 0 {
                crate::RaceSlot::First
            } else {
                crate::RaceSlot::Second
            };
            let delta = u64::try_from(tape.below(50, "delta_us") + 1).unwrap_or(1);
            clock_us = clock_us.saturating_add(delta);
            let _ = schedule.push((slot, clock_us));
        }

        let verdict = Race::new(branch_a, branch_b)
            .into_verified(GraceBudget::DEFAULT)
            .drive_schedule_with(
                schedule.as_slice(),
                |&(_payload, ok)| ok,
                |&(_payload, ok)| ok,
                64,
                plant,
            );

        match verdict {
            crate::RaceVerdict::FirstWon {
                winner: (payload, ok),
                loser_cancel,
                verified_at_us,
                loser_cancelled_at_us,
                other_failure,
            } => {
                if !ok || payload != 0xAA {
                    return Err(Broke::Oracle("verified race accepted unverified first candidate".into()));
                }
                if other_failure.is_none() {
                    if loser_cancelled_at_us != Some(verified_at_us) {
                        return Err(Broke::Oracle("loser cancellation timestamp lagged winner verification".into()));
                    }
                    let Some(Some(receipt)) = loser_cancel else {
                        return Err(Broke::Oracle("losing TransferHandle was not linearly cancelled".into()));
                    };
                    if receipt.handle_id != 20
                        || receipt.reason != CancelReason::Cancelled
                        || receipt.cancelled_at_us != verified_at_us
                    {
                        return Err(Broke::Oracle("loser TransferHandle receipt mismatch".into()));
                    }
                }
            }
            crate::RaceVerdict::SecondWon {
                winner: (payload, ok),
                loser_cancel,
                verified_at_us,
                loser_cancelled_at_us,
                other_failure,
            } => {
                if !ok || payload != 0xBB {
                    return Err(Broke::Oracle("verified race accepted unverified second candidate".into()));
                }
                if other_failure.is_none() {
                    if loser_cancelled_at_us != Some(verified_at_us) {
                        return Err(Broke::Oracle("loser cancellation timestamp lagged winner verification".into()));
                    }
                    let Some(Some(receipt)) = loser_cancel else {
                        return Err(Broke::Oracle("losing TransferHandle was not linearly cancelled".into()));
                    };
                    if receipt.handle_id != 10
                        || receipt.reason != CancelReason::Cancelled
                        || receipt.cancelled_at_us != verified_at_us
                    {
                        return Err(Broke::Oracle("loser TransferHandle receipt mismatch".into()));
                    }
                }
            }
            crate::RaceVerdict::BothFailed { .. } => {
                if valid_a || valid_b {
                    return Err(Broke::Oracle("both failed despite a valid branch".into()));
                }
            }
            crate::RaceVerdict::StepBudgetExhausted { .. } => {}
        }
        Ok(())
    });
}

#[test]
fn verified_race_exact_microsecond_linear_cancel_dst() {
    run_verified_race_dst(crate::NoPlant);
}

#[test]
#[should_panic(expected = "lagged winner verification")]
fn verified_race_planted_skip_loser_cancel_caught() {
    run_verified_race_dst(crate::RacePlant::SkipLoserCancel);
}

#[test]
#[should_panic(expected = "lagged winner verification")]
fn verified_race_planted_delay_loser_cancel_caught() {
    run_verified_race_dst(crate::RacePlant::DelayLoserCancel);
}

#[test]
#[should_panic(expected = "accepted unverified")]
fn verified_race_planted_skip_predicate_caught() {
    run_verified_race_dst(crate::RacePlant::SkipPredicate);
}

#[test]
fn terminal_state_absorbing_enforced_in_graph_myhill_nerode_and_buchi() {
    use crate::{
        BuchiError, LivenessSpec, MinimizeError, minimize_graph_with_terminals,
        verify_buchi_liveness_with_terminals, verify_graph_with_terminals,
        verify_graph_with_terminals_planted,
    };

    const INIT: StateId = StateId(0);
    const OPEN: StateId = StateId(1);
    const CLOSED_A: StateId = StateId(2);
    const CLOSED_B: StateId = StateId(3);
    const TERMINALS: [StateId; 2] = [CLOSED_A, CLOSED_B];

    const VALID_STATES: [StateNode; 4] = [
        StateNode { id: INIT, name: "Init", loop_state: false, initial_handles: 0 },
        StateNode { id: OPEN, name: "Open", loop_state: false, initial_handles: 0 },
        StateNode { id: CLOSED_A, name: "ClosedA", loop_state: false, initial_handles: 0 },
        StateNode { id: CLOSED_B, name: "ClosedB", loop_state: false, initial_handles: 0 },
    ];
    const VALID_EDGES: [GraphEdge; 3] = [
        GraphEdge { from: INIT, kind: EdgeKind::Ask { to: OPEN }, handle_op: HandleOp::Open(HandleSlot(0)), label: "connect" },
        GraphEdge { from: OPEN, kind: EdgeKind::Ask { to: CLOSED_A }, handle_op: HandleOp::Close(HandleSlot(0)), label: "close_ok" },
        GraphEdge { from: OPEN, kind: EdgeKind::Ask { to: CLOSED_B }, handle_op: HandleOp::Close(HandleSlot(0)), label: "close_err" },
    ];
    let valid_graph = MachineGraph {
        name: "TerminalConn",
        entry: INIT,
        grace_max_steps: 2,
        states: &VALID_STATES,
        edges: &VALID_EDGES,
    };

    assert_eq!(verify_graph_with_terminals(&valid_graph, &TERMINALS), Ok(()));
    let terminal = [StateNode { initial_handles: 1, ..VALID_STATES[0] }];
    let terminal_entry = MachineGraph { states: &terminal, edges: &[], ..valid_graph };
    assert_eq!(
        verify_graph_with_terminals(&terminal_entry, &[INIT]),
        Err(GraphError::HandleLeakedOnTerminal { state: INIT, live_mask: 1 })
    );
    let minimized = minimize_graph_with_terminals(&valid_graph, &TERMINALS)
        .expect("valid terminal machine must minimize cleanly");
    // Equivalent absorbing terminal states CLOSED_A and CLOSED_B collapse into one class,
    // while never merging with non-terminal states INIT or OPEN.
    assert!(minimized.map.are_equivalent(CLOSED_A, CLOSED_B));
    assert!(!minimized.map.are_equivalent(OPEN, CLOSED_A));
    assert_eq!(minimized.proof.minimized_states(), 3);

    let spec = LivenessSpec::new(&[INIT, OPEN], &[]);
    let live_proof = verify_buchi_liveness_with_terminals(&valid_graph, &spec, &TERMINALS)
        .expect("all non-terminal states reach absorbing terminal states");
    assert_eq!(live_proof.states_explored(), 4);

    // Negative control 1: transition leaving a declared `terminal state` is refused by all 3 verifiers.
    const ESCAPE_EDGES: [GraphEdge; 4] = [
        GraphEdge { from: INIT, kind: EdgeKind::Ask { to: OPEN }, handle_op: HandleOp::None, label: "connect" },
        GraphEdge { from: OPEN, kind: EdgeKind::Ask { to: CLOSED_A }, handle_op: HandleOp::None, label: "close_ok" },
        GraphEdge { from: OPEN, kind: EdgeKind::Ask { to: CLOSED_B }, handle_op: HandleOp::None, label: "close_err" },
        GraphEdge { from: CLOSED_A, kind: EdgeKind::Ask { to: INIT }, handle_op: HandleOp::None, label: "reopen" },
    ];
    let escape_graph = MachineGraph {
        name: "EscapingTerminal",
        entry: INIT,
        grace_max_steps: 2,
        states: &VALID_STATES,
        edges: &ESCAPE_EDGES,
    };
    assert_eq!(
        verify_graph_with_terminals(&escape_graph, &TERMINALS),
        Err(GraphError::TransitionFromTerminalState { from: CLOSED_A })
    );
    assert_eq!(
        verify_graph_with_terminals_planted(&escape_graph, &TERMINALS, GraphPlant::SkipTerminalCheck),
        Ok(())
    );
    assert_eq!(
        minimize_graph_with_terminals(&escape_graph, &TERMINALS),
        Err(MinimizeError::TransitionFromTerminalState(CLOSED_A))
    );
    assert_eq!(
        verify_buchi_liveness_with_terminals(&escape_graph, &spec, &TERMINALS),
        Err(BuchiError::TransitionFromTerminalState(CLOSED_A))
    );

    // Negative control 2: non-terminal dead state with no outgoing edges is refused.
    const DEAD: StateId = StateId(4);
    const DEAD_STATES: [StateNode; 3] = [
        StateNode { id: INIT, name: "Init", loop_state: false, initial_handles: 0 },
        StateNode { id: DEAD, name: "Stuck", loop_state: false, initial_handles: 0 },
        StateNode { id: CLOSED_A, name: "Closed", loop_state: false, initial_handles: 0 },
    ];
    const DEAD_EDGES: [GraphEdge; 2] = [
        GraphEdge { from: INIT, kind: EdgeKind::Ask { to: DEAD }, handle_op: HandleOp::None, label: "stall" },
        GraphEdge { from: INIT, kind: EdgeKind::Ask { to: CLOSED_A }, handle_op: HandleOp::None, label: "finish" },
    ];
    let dead_graph = MachineGraph {
        name: "DeadState",
        entry: INIT,
        grace_max_steps: 2,
        states: &DEAD_STATES,
        edges: &DEAD_EDGES,
    };
    assert_eq!(
        verify_graph_with_terminals(&dead_graph, &[CLOSED_A]),
        Err(GraphError::DeadEnd(DEAD))
    );
    assert_eq!(
        verify_buchi_liveness_with_terminals(&dead_graph, &LivenessSpec::new(&[INIT], &[]), &[CLOSED_A]),
        Err(BuchiError::DeadNonTerminalState(DEAD))
    );
    let mut marked = DEAD_STATES;
    marked[1].loop_state = true;
    let marked_dead = MachineGraph { states: &marked, ..dead_graph };
    assert_eq!(
        verify_buchi_liveness_with_terminals(&marked_dead, &LivenessSpec::new(&[INIT], &[DEAD]), &[CLOSED_A]),
        Err(BuchiError::DeadNonTerminalState(DEAD))
    );

    // Negative control 3: leaking a linear handle into a `terminal state` is refused.
    const LEAK_EDGES: [GraphEdge; 2] = [
        GraphEdge { from: INIT, kind: EdgeKind::Ask { to: OPEN }, handle_op: HandleOp::Open(HandleSlot(0)), label: "open" },
        GraphEdge { from: OPEN, kind: EdgeKind::Ask { to: CLOSED_A }, handle_op: HandleOp::None, label: "leak_close" },
    ];
    const LEAK_STATES: [StateNode; 3] = [
        StateNode { id: INIT, name: "Init", loop_state: false, initial_handles: 0 },
        StateNode { id: OPEN, name: "Open", loop_state: false, initial_handles: 0 },
        StateNode { id: CLOSED_A, name: "Closed", loop_state: false, initial_handles: 0 },
    ];
    let leak_graph = MachineGraph {
        name: "LeakTerminal",
        entry: INIT,
        grace_max_steps: 2,
        states: &LEAK_STATES,
        edges: &LEAK_EDGES,
    };
    assert_eq!(
        verify_graph_with_terminals(&leak_graph, &[CLOSED_A]),
        Err(GraphError::HandleLeakedOnTerminal { state: CLOSED_A, live_mask: 1 })
    );
}
