//! Deterministic transcript recording and replay through scripts.

use core::num::NonZeroU32;

use blaze_own::FixedString;

use super::{ConnToken, ExchangePlant, HttpExchange, NetErr, TransportAns, TransportReq};
use crate::{
    DriveError, DriveOpts, GraceBudget, Handler, Perform, RaceOutcome, RecordHandler, ScriptError,
    Stopped, TranscriptEntry, drive, must_ok, must_some,
};

#[test]
fn truncated_recording_rejects_even_an_empty_run() {
    let conn = ConnToken { slot: 0, generation: must_some(NonZeroU32::new(1)) };
    let mut live = LiveTransportHandler { step: 0, cancel_at_step: None };
    let mut recorder = RecordHandler::<_, TransportReq, TransportAns, 0>::with_capacity(&mut live);
    must_ok(recorder.perform(TransportReq::Close { conn }, |_| ()));
    let mut replay = recorder.into_script();
    assert_eq!(replay.finish_run(), Err(ScriptError::CapacityExceeded { cap: 0, dropped: 1 }));
    let mut source = FixedString::<128>::new();
    assert!(recorder.emit_script_source(&mut source).is_err());
}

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
    let conn = ConnToken { slot: 0, generation: must_some(NonZeroU32::new(1)) };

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
    let text = must_ok(src.text());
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
    let cancel_text = must_ok(cancel_src.text());
    assert!(cancel_text.contains("script.expect_stop("), "missing expect_stop:\n{cancel_text}");
    assert!(cancel_text.contains("Stopped::cancelled("), "missing Stopped::cancelled:\n{cancel_text}");

    let mut live = LiveTransportHandler { step: 0, cancel_at_step: None };
    let mut custom = RecordHandler::<_, TransportReq, TransportAns, 65>::with_capacity(&mut live);
    for _ in 0..65 {
        must_ok(custom.perform(TransportReq::Close { conn }, |_| ()));
    }
    let mut source = FixedString::<8192>::new();
    must_ok(custom.emit_script_source(&mut source));
    assert!(must_ok(source.text()).starts_with("let mut script = Script::<_, _, 65>::with_capacity();"));
}
