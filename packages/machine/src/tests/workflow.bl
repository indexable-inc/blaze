//! Compiled `.do` workflows driven through the machine and handler bridge.

use core::num::NonZeroU32;

use super::{ConnToken, NetErr, TransportAns, TransportReq};
use crate::{
    CancelAction, CompiledMachine, CompiledResultMachine, DO_STATUS_ASK, DO_STATUS_DONE, DoStatus,
    DoStep, DoWorkflow, DriveError, DriveOpts, FnDoWorkflow, GraceBudget, RaceOutcome, RecordHandler,
    Script, Stopped, decode_do_status, drive, drive_do, drive_do_result, must_some,
};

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

    let conn = ConnToken { slot: 9, generation: must_some(NonZeroU32::new(3)) };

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
