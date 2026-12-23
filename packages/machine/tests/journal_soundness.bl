#![forbid(unsafe_code)]

use blaze_machine::{
    CancelAction, DriveError, DriveOpts, DurableCodec, DurableError, DurableHandlerError,
    DurableJournal, DurableRecorder, DurableReplayHandler, DurableRequest, GraceBudget, Handler,
    JournalKind, Machine, Perform, Request, SchemaHash, Stopped, Turn, drive,
};

type Journal = DurableJournal<8, 16>;

#[derive(Debug, PartialEq, Eq)]
struct Empty;

impl DurableCodec for Empty {
    const SCHEMA_HASH: SchemaHash = SchemaHash([1; 32]);

    fn encode_durable(&self, _: &mut [u8]) -> Result<usize, DurableError> {
        Ok(0)
    }

    fn decode_durable(bytes: &[u8]) -> Result<Self, DurableError> {
        match bytes {
            [] => Ok(Self),
            _ => Err(DurableError::CodecDecode { why: "expected empty state" }),
        }
    }
}

#[test]
fn empty_state_requires_a_checkpoint_at_a_complete_step() -> Result<(), DurableError> {
    let mut journal = Journal::new(Empty::SCHEMA_HASH);
    assert!(journal.restore_state::<Empty>().is_err());
    assert!(matches!(journal.capture_state(0, &Empty), Err(DurableError::CodecDecode { .. })));
    journal.capture_state(7, &Empty)?;
    let mut buf = [0; 128];
    let len = journal.encode_cbor(&mut buf)?;
    let mut restored = Journal::decode_cbor(buf.split_at(len).0)?;
    assert_eq!(restored.restore_state::<Empty>(), Ok(Empty));
    assert!(matches!(restored.restore_state::<Byte>(), Err(DurableError::SchemaMismatch { .. })));
    let _ = restored.append(Byte::REQ_SCHEMA_HASH, JournalKind::Request, &[1])?;
    assert_eq!(restored.suspend_point_id(), 0);
    restored.set_snapshot(8, &[])?;
    let _ = restored.append(Byte::ANS_SCHEMA_HASH, JournalKind::Answer, &[2])?;
    assert_eq!(restored.suspend_point_id(), 0);
    assert!(restored.restore_state::<Empty>().is_err());
    let _ = restored.append(Byte::REQ_SCHEMA_HASH, JournalKind::Request, &[3])?;
    let _ = restored.append(Empty::SCHEMA_HASH, JournalKind::Event, b"event")?;
    restored.set_snapshot(9, &[])?;
    assert_eq!(restored.restore_state::<Empty>(), Err(DurableError::UnpairedRequest { seq: 2 }));
    Ok(())
}

#[test]
fn only_the_complete_exact_frame_is_accepted() -> Result<(), DurableError> {
    let mut journal = Journal::new(Empty::SCHEMA_HASH);
    let _ = journal.append(Byte::REQ_SCHEMA_HASH, JournalKind::Request, &[1])?;
    let _ = journal.append(Byte::ANS_SCHEMA_HASH, JournalKind::Answer, &[2])?;
    let mut buf = [0; 256];
    let len = journal.encode_cbor(&mut buf)?;
    assert_eq!(Journal::decode_cbor(&buf), Err(DurableError::TrailingBytes { at: len }));
    let (wire, _) = buf.split_at_mut(len);
    assert_eq!(Journal::decode_cbor(wire), Ok(journal));
    for cut in 0..len {
        assert!(Journal::decode_cbor(wire.split_at(cut).0).is_err());
    }
    let checksum = wire.last_mut().ok_or(DurableError::BadMagic)?;
    *checksum ^= 1;
    assert_eq!(Journal::decode_cbor(wire), Err(DurableError::IntegrityMismatch));
    *wire.last_mut().ok_or(DurableError::BadMagic)? ^= 1;
    // One root head, one byte-string head and eight magic bytes precede the version.
    *wire.get_mut(10).ok_or(DurableError::BadMagic)? = 2;
    assert_eq!(Journal::decode_cbor(wire), Err(DurableError::UnsupportedVersion { version: 2 }));
    Ok(())
}

#[derive(Debug, PartialEq, Eq)]
struct Byte(u8);

impl DurableCodec for Byte {
    const SCHEMA_HASH: SchemaHash = SchemaHash([2; 32]);

    fn encode_durable(&self, out: &mut [u8]) -> Result<usize, DurableError> {
        let Some(slot) = out.first_mut() else {
            return Err(DurableError::BufferTooSmall { needed: 1, available: 0 });
        };
        *slot = self.0;
        Ok(1)
    }

    fn decode_durable(bytes: &[u8]) -> Result<Self, DurableError> {
        match bytes {
            [255] => Err(DurableError::CodecDecode { why: "unreadable answer" }),
            [254] => Ok(Self(1)), // Noncanonical encoding of 1.
            [value] => Ok(Self(*value)),
            _ => Err(DurableError::CodecDecode { why: "invalid length" }),
        }
    }
}

#[test]
fn invalid_snapshot_cannot_replace_a_restorable_checkpoint() -> Result<(), DurableError> {
    let mut journal = Journal::new(Byte::SCHEMA_HASH);
    journal.capture_state(1, &Byte(7))?;
    for invalid in [254, 255] {
        assert!(journal.capture_state(2, &Byte(invalid)).is_err());
        assert_eq!(journal.suspend_point_id(), 1);
        assert_eq!(journal.restore_state::<Byte>(), Ok(Byte(7)));
    }
    journal.set_snapshot(3, &[254])?;
    assert!(journal.restore_state::<Byte>().is_err());
    Ok(())
}

impl Request for Byte {
    type Answer<'s> = Byte;
}

impl DurableRequest for Byte {
    const REQ_SCHEMA_HASH: SchemaHash = SchemaHash([3; 32]);
    const ANS_SCHEMA_HASH: SchemaHash = Byte::SCHEMA_HASH;
    type OwnedAnswer = Byte;

    fn encode_request(&self, out: &mut [u8]) -> Result<usize, DurableError> {
        self.encode_durable(out)
    }

    fn encode_answer(answer: &Self::Answer<'_>, out: &mut [u8]) -> Result<usize, DurableError> {
        // Live-only metadata is deliberately absent from the owned form.
        match answer.0 {
            253 => Byte(1).encode_durable(out),
            _ => answer.encode_durable(out),
        }
    }

    fn deliver_owned<Out>(
        owned: Self::OwnedAnswer,
        deliver: impl FnOnce(Perform<Self::Answer<'_>>) -> Out,
    ) -> Out {
        deliver(Perform::Answered(owned))
    }
}

#[derive(Default)]
struct Service {
    calls: usize,
    discarded: usize,
    finished: usize,
}

const STOP: Stopped = Stopped::deadline(GraceBudget { max_steps: 1, max_ns: 10 });

impl Handler<Byte> for Service {
    type Error = ();

    fn discard(&mut self, _: Byte) -> Result<(), ()> {
        self.discarded += 1;
        Ok(())
    }

    fn finish_run(&mut self) -> Result<(), ()> {
        self.finished += 1;
        Ok(())
    }

    fn perform<Out>(&mut self, req: Byte, deliver: impl FnOnce(Perform<Byte>) -> Out) -> Result<Out, ()> {
        self.calls += 1;
        Ok(deliver(match req.0 {
            0 if self.calls == 1 => Perform::Stopped(STOP),
            0 => Perform::Stopped(Stopped::cancelled(GraceBudget::DEFAULT)),
            _ => Perform::Answered(req),
        }))
    }
}

fn answer(perf: Perform<Byte>) -> Option<Byte> {
    match perf {
        Perform::Answered(value) => Some(value),
        Perform::Stopped(_) => None,
    }
}

#[test]
fn replay_discards_requests_and_only_submits_the_suffix() {
    let mut journal = Journal::new(Empty::SCHEMA_HASH);
    let mut svc = Service::default();
    let mut rec = DurableRecorder::new(&mut svc, &mut journal);
    assert_eq!(rec.perform(Byte(253), answer), Ok(Some(Byte(1))));
    let mut mismatch = DurableReplayHandler::new(&mut svc, &mut journal);
    assert_eq!(
        mismatch.perform(Byte(2), answer),
        Err(DurableHandlerError::Durable(DurableError::ReplayDivergence { seq: 0 }))
    );
    let mut replay = DurableReplayHandler::new(&mut svc, &mut journal);
    assert_eq!(replay.perform(Byte(253), answer), Ok(Some(Byte(1))));
    assert_eq!(replay.perform(Byte(2), answer), Ok(Some(Byte(2))));
    assert_eq!((replay.replayed_steps(), replay.live_steps()), (1, 1));
    assert_eq!(replay.finish_run(), Ok(()));
    assert_eq!((svc.calls, svc.discarded, journal.len()), (2, 2, 4));
}

#[test]
fn unreadable_or_noncanonical_answer_blocks_delivery_and_resubmission() {
    for invalid in [254, 255] {
        let mut journal = Journal::new(Empty::SCHEMA_HASH);
        let mut svc = Service::default();
        let mut rec = DurableRecorder::new(&mut svc, &mut journal);
        let mut delivered = false;
        let result = rec.perform(Byte(invalid), |_| delivered = true);
        assert!(matches!(result, Err(DurableHandlerError::Durable(DurableError::CodecDecode { .. }))));
        assert!(!delivered);
        for limit in [0, 1] {
            let mut replay = DurableReplayHandler::new(&mut svc, &mut journal);
            replay.set_hibernate_after_total(limit);
            assert_eq!(
                replay.perform(Byte(invalid), answer),
                Err(DurableHandlerError::Durable(DurableError::UnpairedRequest { seq: 0 }))
            );
        }
        assert_eq!((svc.calls, svc.discarded, journal.len()), (1, 2, 1));
    }

    // Once the first step has replayed, the limit must still expose a
    // failed submission immediately after that verified prefix.
    let mut journal = Journal::new(Empty::SCHEMA_HASH);
    let mut svc = Service::default();
    let mut rec = DurableRecorder::new(&mut svc, &mut journal);
    assert_eq!(rec.perform(Byte(7), answer), Ok(Some(Byte(7))));
    assert!(matches!(
        rec.perform(Byte(255), answer),
        Err(DurableHandlerError::Durable(DurableError::CodecDecode { .. }))
    ));
    let mut replay = DurableReplayHandler::new(&mut svc, &mut journal);
    replay.set_hibernate_after_total(1);
    assert_eq!(replay.perform(Byte(7), answer), Ok(Some(Byte(7))));
    assert_eq!(
        replay.perform(Byte(255), answer),
        Err(DurableHandlerError::Durable(DurableError::UnpairedRequest { seq: 2 }))
    );
    assert_eq!((svc.calls, svc.discarded, journal.len()), (2, 2, 3));
}

struct Cleanup;

impl Machine for Cleanup {
    type Req = Byte;
    type Out = ();
    type Err = ();

    fn start(self, _: &mut ()) -> Turn<Self, Byte, (), ()> {
        Turn::Ask { request: Byte(0), next: self }
    }

    fn resume(self, _: Byte, _: &mut ()) -> Turn<Self, Byte, (), ()> {
        Turn::Fail(())
    }

    fn on_cancel(self, _: Stopped, cx: &mut ()) -> CancelAction<Turn<Self, Byte, (), ()>> {
        CancelAction::Cleanup(self.start(cx))
    }
}

#[test]
fn fuel_and_journal_capacity_discard_without_a_live_submission() {
    let mut live = Service::default();
    let mut journal = DurableJournal::<1, 16>::new(Empty::SCHEMA_HASH);
    let mut rec = DurableRecorder::new(&mut live, &mut journal);
    assert_eq!(
        drive(&mut rec, &mut (), Cleanup, DriveOpts { max_steps: 0 }),
        Err(DriveError::StepBudgetExhausted { max_steps: 0 })
    );
    assert_eq!(
        drive(&mut rec, &mut (), Cleanup, DriveOpts { max_steps: 1 }),
        Err(DriveError::Handler(DurableHandlerError::Durable(
            DurableError::JournalFull { cap: 1 }
        )))
    );
    assert_eq!((live.calls, live.discarded, journal.len()), (0, 2, 0));
}

#[test]
fn a_second_stop_cannot_replenish_cleanup_or_change_the_original_reason() {
    let opts = DriveOpts { max_steps: 4 };
    let mut journal = Journal::new(Empty::SCHEMA_HASH);
    let mut live = Service::default();
    let mut rec = DurableRecorder::with_hibernate_after(&mut live, &mut journal, 1);
    assert_eq!(drive(&mut rec, &mut (), Cleanup, opts), Err(DriveError::Stopped(STOP)));
    assert_eq!((live.calls, live.discarded, live.finished), (2, 1, 1));
    let mut cold = Service::default();
    let mut replay = DurableReplayHandler::new(&mut cold, &mut journal);
    replay.set_hibernate_after_total(1);
    assert_eq!(drive(&mut replay, &mut (), Cleanup, opts), Err(DriveError::Stopped(STOP)));
    assert_eq!((cold.calls, cold.discarded, cold.finished), (0, 3, 1));
}

#[test]
fn stopped_outcome_invalidates_a_mid_step_snapshot() -> Result<(), DurableError> {
    let mut journal = Journal::new(Empty::SCHEMA_HASH);
    let mut live = Service::default();
    let mut rec = DurableRecorder::new(&mut live, &mut journal);
    assert_eq!(rec.perform(Byte(0), answer), Ok(None));
    let mut rebuilt = Journal::new(Empty::SCHEMA_HASH);
    for entry in journal.entries() {
        let _ = rebuilt.append(entry.schema_hash, entry.kind, entry.payload.as_slice())?;
        if entry.kind == JournalKind::Request {
            rebuilt.set_snapshot(7, &[])?;
        }
    }
    assert_eq!(rebuilt, journal);
    assert!(rebuilt.restore_state::<Empty>().is_err());
    Ok(())
}
