//! Partial sends, reads, timeouts and mandatory connection cleanup.

use core::num::NonZeroU32;

use super::{ConnToken, ExchangePlant, HttpExchange, NetErr, TransportAns, TransportReq};
use crate::{
    DriveError, DriveOpts, GraceBudget, RaceOutcome, Script, ScriptError, Stopped, drive, must_some,
};

#[test]
fn http_exchange_handles_partial_writes_reads_timeout_and_closes_handle() {
    let conn = ConnToken { slot: 0, generation: must_some(NonZeroU32::new(1)) };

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
    let conn = ConnToken { slot: 0, generation: must_some(NonZeroU32::new(1)) };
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
    let conn = ConnToken { slot: 0, generation: must_some(NonZeroU32::new(1)) };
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
