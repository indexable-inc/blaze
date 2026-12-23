//! Batch, chain and join requests driven through scripts and sub-machines.

use crate::{
    Batch, BatchReady, CancelAction, CancelReason, Chain, ChainOutcome, DoStep, DriveError, DriveOpts,
    FixedVec, FnDoWorkflow, GraceBudget, Handler, Join, Machine, Perform, Race, Request, ScopeBudget,
    Script, ScriptError, Stopped, Turn, drive, drive_do, must_ok, run_sub,
};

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

#[derive(Default)]
struct FanOutHandler {
    finishes: usize,
}
impl Handler<Batch<StatReq, 4>> for FanOutHandler {
    type Error = ();

    fn finish_run(&mut self) -> Result<(), Self::Error> {
        self.finishes += 1;
        Ok(())
    }

    fn perform<Out>(
        &mut self,
        request: Batch<StatReq, 4>,
        deliver: impl FnOnce(Perform<FixedVec<BatchReady<u64>, 4>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let mut out: FixedVec<BatchReady<u64>, 4> = FixedVec::new();
        for (i, req) in request.into_items().iter().enumerate() {
            let idx = must_ok(u16::try_from(i));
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
    let mut handler = FanOutHandler::default();
    let total = run_sub(&mut handler, &mut (), StatBatchMachine::Start, DriveOpts { max_steps: 4 });
    assert_eq!(total, Ok(100));
    assert_eq!(handler.finishes, 0);
    let total = drive(&mut handler, &mut (), StatBatchMachine::Start, DriveOpts { max_steps: 4 });
    assert_eq!(total, Ok(100));
    assert_eq!(handler.finishes, 1);

    // Also verify `Race` request type plumbing cleanly compiles and matches both arms.
    let race = Race::new(StatReq(1), StatReq(2));
    let (a, b) = race.split();
    assert_eq!((a.0, b.0), (1, 2));
}

#[test]
fn zero_time_cleanup_discards_pending_request_before_finalizing() {
    struct StopHandler {
        stop: Stopped,
        discarded: Option<StatReq>,
        finished: bool,
    }
    impl Handler<StatReq> for StopHandler {
        type Error = ();

        fn perform<Out>(
            &mut self,
            request: StatReq,
            deliver: impl FnOnce(Perform<u64>) -> Out,
        ) -> Result<Out, Self::Error> {
            assert_eq!(request, StatReq(0));
            Ok(deliver(Perform::Stopped(self.stop)))
        }

        fn discard(&mut self, request: StatReq) -> Result<(), Self::Error> {
            assert_eq!(self.discarded.replace(request), None);
            Ok(())
        }

        fn finish_run(&mut self) -> Result<(), Self::Error> {
            assert_eq!(self.discarded, Some(StatReq(1)));
            assert!(!self.finished);
            self.finished = true;
            Ok(())
        }
    }

    let stop = Stopped::deadline(GraceBudget { max_ns: 0, ..GraceBudget::DEFAULT });
    let mut handler = StopHandler { stop, discarded: None, finished: false };
    let workflow: FnDoWorkflow<(), StatReq, (), (), _, _> = FnDoWorkflow::new(
        (),
        |_: &mut (), _: Option<u64>, _: &mut ()| DoStep::<StatReq, ()>::ask(StatReq(0), 0),
        |_: &mut (), _: Stopped, _: &mut ()| {
            CancelAction::Cleanup(DoStep::<StatReq, ()>::ask(StatReq(1), 1))
        },
    );
    let result = drive_do(&mut handler, &mut (), workflow, DriveOpts { max_steps: 1 });
    assert_eq!(result, Err(DriveError::Stopped(stop)));
    assert!(handler.finished);
}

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
