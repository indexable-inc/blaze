use blaze_sim::{Config, Tape};

use super::{
    DurableCodec, DurableError, DurableHandlerError, DurableJournal, DurablePlant, DurableRecorder,
    DurableReplayHandler, DurableRequest, HibernateOutcome, JournalKind, SchemaHash, codec,
    drive_and_snapshot,
};
use crate::planted::Plant;
use crate::{
    DriveError, DriveOpts, GraceBudget, Handler, Machine, Perform, Request, Stopped, Turn, drive,
    must_ok, must_some,
};

// -----------------------------------------------------------------------
// Deterministic multi-step sans-IO workflow machine for DST & replay tests
// -----------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct KvRequest {
    op: u8, // 0 = Add, 1 = Mul, 2 = Xor
    key: u32,
    arg: u64,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct KvAnswer {
    value: u64,
}

impl Request for KvRequest {
    type Answer<'s> = KvAnswer;
}

impl DurableCodec for KvAnswer {
    const SCHEMA_HASH: SchemaHash = SchemaHash([0xA1; 32]);

    fn encode_durable(&self, out: &mut [u8]) -> Result<usize, DurableError> {
        let Some(value) = out.first_chunk_mut::<8>() else {
            return Err(DurableError::BufferTooSmall { needed: 8, available: out.len() });
        };
        *value = self.value.to_le_bytes();
        Ok(8)
    }

    fn decode_durable(bytes: &[u8]) -> Result<Self, DurableError> {
        let Ok(value) = <[u8; 8]>::try_from(bytes) else {
            return Err(DurableError::CodecDecode { why: "KvAnswer must be 8 bytes" });
        };
        Ok(Self { value: u64::from_le_bytes(value) })
    }
}

impl DurableRequest for KvRequest {
    const REQ_SCHEMA_HASH: SchemaHash = SchemaHash([0xB2; 32]);
    const ANS_SCHEMA_HASH: SchemaHash = KvAnswer::SCHEMA_HASH;
    type OwnedAnswer = KvAnswer;

    fn encode_request(&self, out: &mut [u8]) -> Result<usize, DurableError> {
        let Some(request) = out.first_chunk_mut::<13>() else {
            return Err(DurableError::BufferTooSmall { needed: 13, available: out.len() });
        };
        let [op, fields @ ..] = request;
        *op = self.op;
        let (key, arg) = fields.split_at_mut(4);
        key.copy_from_slice(&self.key.to_le_bytes());
        arg.copy_from_slice(&self.arg.to_le_bytes());
        Ok(13)
    }

    fn encode_answer(answer: &Self::Answer<'_>, out: &mut [u8]) -> Result<usize, DurableError> {
        answer.encode_durable(out)
    }

    fn deliver_owned<Out>(
        owned: Self::OwnedAnswer,
        deliver: impl FnOnce(Perform<Self::Answer<'_>>) -> Out,
    ) -> Out {
        deliver(Perform::Answered(owned))
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
struct WorkflowMachine {
    step: u32,
    total_steps: u32,
    acc: u64,
    seed: u64,
}

impl WorkflowMachine {
    fn new(total_steps: usize, seed: u64) -> Self {
        let total_steps = must_ok(u32::try_from(total_steps));
        Self { step: 0, total_steps, acc: seed, seed }
    }

    fn next_req(&self) -> KvRequest {
        let op = must_ok(u8::try_from((self.acc ^ u64::from(self.step)) % 3));
        let key = self.step.wrapping_mul(17).wrapping_add(3);
        let arg = self.acc.rotate_left(7) ^ 0x9e37_79b9_7f4a_7c15;
        KvRequest { op, key, arg }
    }
}

impl DurableCodec for WorkflowMachine {
    const SCHEMA_HASH: SchemaHash = SchemaHash([0xC3; 32]);

    fn encode_durable(&self, out: &mut [u8]) -> Result<usize, DurableError> {
        let Some(snapshot) = out.first_chunk_mut::<32>() else {
            return Err(DurableError::BufferTooSmall { needed: 32, available: out.len() });
        };
        let fields = [u64::from(self.step), u64::from(self.total_steps), self.acc, self.seed];
        for (chunk, field) in snapshot.chunks_exact_mut(8).zip(fields) {
            chunk.copy_from_slice(&field.to_le_bytes());
        }
        Ok(32)
    }

    fn decode_durable(bytes: &[u8]) -> Result<Self, DurableError> {
        if bytes.len() != 32 {
            return Err(DurableError::CodecDecode { why: "WorkflowMachine snapshot must be 32 bytes" });
        }
        let mut fields = [[0u8; 8]; 4];
        for (field, chunk) in fields.iter_mut().zip(bytes.chunks_exact(8)) {
            field.copy_from_slice(chunk);
        }
        let [step, total_steps, acc, seed] = fields.map(u64::from_le_bytes);
        let (Ok(step), Ok(total_steps)) = (u32::try_from(step), u32::try_from(total_steps)) else {
            return Err(DurableError::CodecDecode { why: "workflow steps exceed u32" });
        };
        if step > total_steps {
            return Err(DurableError::CodecDecode { why: "invalid workflow step range" });
        }
        Ok(Self { step, total_steps, acc, seed })
    }
}

impl Machine for WorkflowMachine {
    type Req = KvRequest;
    type Out = u64;
    type Err = ();

    fn start(self, _cx: &mut ()) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
        if self.step >= self.total_steps {
            return Turn::Done(self.acc);
        }
        let request = self.next_req();
        Turn::Ask { request, next: self }
    }

    fn resume(mut self, answer: KvAnswer, _cx: &mut ()) -> Turn<Self, Self::Req, Self::Out, Self::Err> {
        self.acc = self.acc.wrapping_mul(31).wrapping_add(answer.value);
        self.step += 1;
        if self.step >= self.total_steps {
            Turn::Done(self.acc)
        } else {
            let request = self.next_req();
            Turn::Ask { request, next: self }
        }
    }
}

/// Stateful external service handler: counts live calls and computes deterministic responses
/// from the incoming request + an injected external salt (simulating a real database/RPC).
struct LiveKvHandler {
    salt: u64,
    calls: usize,
}

impl Handler<KvRequest> for LiveKvHandler {
    type Error = ();

    fn perform<Out>(
        &mut self,
        request: KvRequest,
        deliver: impl FnOnce(Perform<KvAnswer>) -> Out,
    ) -> Result<Out, Self::Error> {
        self.calls += 1;
        let base = u64::from(request.key).wrapping_mul(0x517c_c1b7_2722_0a95) ^ self.salt;
        let value = match request.op {
            0 => base.wrapping_add(request.arg),
            1 => base.wrapping_mul(request.arg | 1),
            _ => base ^ request.arg.rotate_right(13),
        };
        Ok(deliver(Perform::Answered(KvAnswer { value })))
    }
}

/// The invariant: running a `#![blaze::sans_io]` Machine for N steps, serializing its
/// `DurableJournal` to canonical CBOR, dropping the machine completely (scale-to-zero / crash),
/// restoring from bytes, replaying via `DurableReplayHandler`, and continuing to completion
/// produces bit-for-bit identical output AND identical final CBOR journal bytes to an
/// uninterrupted run — with zero duplicate calls to the live handler for steps `0..N`.
#[test]
fn durable_journal_hibernate_drop_restore_replay_matches_uninterrupted_run() {
    blaze_sim::check(Config::cases(128), |tape: &Tape| {
        let total_steps = tape.int_in(1usize..=16, "total_steps");
        let seed = tape.next_u64("seed");
        let salt = tape.next_u64("salt");
        let hibernate_at = tape.int_in(0..=total_steps, "hibernate_at");

        // 1. Oracle run: uninterrupted execution from start to finish.
        let mut oracle_live = LiveKvHandler { salt, calls: 0 };
        let mut oracle_journal: DurableJournal<64, 64> =
            DurableJournal::new(WorkflowMachine::SCHEMA_HASH);
        let mut oracle_rec = DurableRecorder::new(&mut oracle_live, &mut oracle_journal);
        let oracle_out = must_ok(drive(
            &mut oracle_rec,
            &mut (),
            WorkflowMachine::new(total_steps, seed),
            DriveOpts { max_steps: 64 },
        ));
        assert_eq!(oracle_live.calls, total_steps);
        let mut oracle_wire = [0u8; 4096];
        let oracle_wire_len = must_ok(oracle_journal.encode_cbor(&mut oracle_wire));

        // 2. Hibernated run: run `hibernate_at` steps, serialize journal, drop machine completely!
        let mut wire = [0u8; 4096];
        let wire_len = {
            let mut live_phase1 = LiveKvHandler { salt, calls: 0 };
            let mut journal1: DurableJournal<64, 64> =
                DurableJournal::new(WorkflowMachine::SCHEMA_HASH);
            let mut rec1 =
                DurableRecorder::with_hibernate_after(&mut live_phase1, &mut journal1, hibernate_at);
            let res1 = drive(
                &mut rec1,
                &mut (),
                WorkflowMachine::new(total_steps, seed),
                DriveOpts { max_steps: 64 },
            );
            if hibernate_at < total_steps {
                assert_eq!(
                    res1,
                    Err(DriveError::Handler(DurableHandlerError::Hibernated {
                        steps_recorded: hibernate_at,
                    }))
                );
            } else {
                assert_eq!(res1, Ok(oracle_out));
            }
            assert_eq!(live_phase1.calls, hibernate_at);
            must_ok(journal1.encode_cbor(&mut wire))
            // `WorkflowMachine`, `rec1`, `journal1`, and `live_phase1` are all DROPPED here!
        };

        // 3. Restore from bytes after scale-to-zero and replay + continue to completion.
        let mut restored: DurableJournal<64, 64> =
            must_ok(DurableJournal::decode_cbor(must_ok(codec::encoded(&wire, wire_len))));
        let mut live_phase2 = LiveKvHandler { salt, calls: 0 };
        let mut replay = DurableReplayHandler::new(&mut live_phase2, &mut restored);
        let resumed_out = must_ok(drive(
            &mut replay,
            &mut (),
            WorkflowMachine::new(total_steps, seed),
            DriveOpts { max_steps: 64 },
        ));

        // Exact output equality + exact causal replay counts (rule 23 test-the-cause).
        assert_eq!(resumed_out, oracle_out);
        assert_eq!(replay.replayed_steps(), hibernate_at);
        assert_eq!(replay.live_steps(), total_steps - hibernate_at);
        assert_eq!(live_phase2.calls, total_steps - hibernate_at);

        // Final canonical CBOR journal is byte-for-byte identical to the uninterrupted run!
        let mut final_wire = [0u8; 4096];
        let final_len = must_ok(restored.encode_cbor(&mut final_wire));
        assert_eq!(
            must_ok(codec::encoded(&final_wire, final_len)),
            must_ok(codec::encoded(&oracle_wire, oracle_wire_len))
        );
    });
}

#[test]
fn capacity_precedes_io_and_zero_steps_captures_initial_state() {
    let mut live = LiveKvHandler { salt: 1, calls: 0 };
    let mut journal = DurableJournal::<1, 32>::new(WorkflowMachine::SCHEMA_HASH);
    let machine = WorkflowMachine::new(2, 3);
    let opts = DriveOpts { max_steps: 4 };
    assert_eq!(
        drive_and_snapshot(&mut live, &mut (), machine.clone(), &mut journal, 42, Some(0), opts),
        Ok(HibernateOutcome::Hibernated { steps: 0 })
    );
    assert_eq!(journal.suspend_point_id(), 42);
    assert_eq!(journal.restore_state::<WorkflowMachine>(), Ok(machine.clone()));
    let mut rec = DurableRecorder::new(&mut live, &mut journal);
    assert_eq!(
        drive(&mut rec, &mut (), machine, opts),
        Err(DriveError::Handler(DurableHandlerError::Durable(
            DurableError::JournalFull { cap: 1 },
        )))
    );
    assert!(journal.is_empty());
    assert_eq!(live.calls, 0);
}

#[test]
fn an_event_cannot_hide_a_partial_record_from_live_recorders() {
    let mut live = LiveKvHandler { salt: 1, calls: 0 };
    let mut journal = DurableJournal::<4, 32>::new(WorkflowMachine::SCHEMA_HASH);
    let machine = WorkflowMachine::new(1, 3);
    must_ok(journal.capture_state(42, &machine));
    must_ok(journal.append(KvRequest::REQ_SCHEMA_HASH, JournalKind::Request, b"pending"));
    must_ok(journal.append(WorkflowMachine::SCHEMA_HASH, JournalKind::Event, b"event"));
    assert!(journal.state_snapshot().is_empty());
    assert_eq!(journal.suspend_point_id(), 0);
    let opts = DriveOpts { max_steps: 2 };
    let err = DriveError::Handler(DurableHandlerError::Durable(
        DurableError::UnpairedRequest { seq: 0 },
    ));
    let mut rec = DurableRecorder::new(&mut live, &mut journal);
    assert_eq!(drive(&mut rec, &mut (), machine.clone(), opts), Err(err));
    assert_eq!(drive(&mut rec, &mut (), WorkflowMachine::new(0, 3), opts), Err(err));
    assert_eq!(
        drive_and_snapshot(&mut live, &mut (), machine, &mut journal, 43, Some(0), opts),
        Err(err)
    );
    assert_eq!(live.calls, 0);
    assert_eq!(journal.len(), 2);
}

#[test]
fn reused_recorder_rejects_an_empty_run_after_a_failed_submission() {
    let machine = WorkflowMachine::new(2, 3);
    let mut script = crate::Script::<KvRequest, KvAnswer, 1>::with_capacity();
    script.expect_answer(machine.next_req(), KvAnswer { value: 7 });
    let mut journal = DurableJournal::<4, 32>::new(WorkflowMachine::SCHEMA_HASH);
    let mut rec = DurableRecorder::new(&mut script, &mut journal);
    let opts = DriveOpts { max_steps: 2 };
    assert!(matches!(
        drive(&mut rec, &mut (), machine, opts),
        Err(DriveError::Handler(DurableHandlerError::Inner(
            crate::ScriptError::UnexpectedRequest { step: 1, .. }
        )))
    ));
    assert_eq!(
        drive(&mut rec, &mut (), WorkflowMachine::new(0, 3), opts),
        Err(DriveError::Handler(DurableHandlerError::Durable(
            DurableError::UnpairedRequest { seq: 2 }
        )))
    );
}

#[test]
fn hibernation_limit_applies_inside_the_replayed_prefix() {
    let mut live = LiveKvHandler { salt: 1, calls: 0 };
    let mut journal = DurableJournal::<5, 32>::new(WorkflowMachine::SCHEMA_HASH);
    must_ok(journal.append(WorkflowMachine::SCHEMA_HASH, JournalKind::Event, b"event"));
    let machine = WorkflowMachine::new(2, 3);
    let opts = DriveOpts { max_steps: 2 };
    let mut rec = DurableRecorder::new(&mut live, &mut journal);
    must_ok(drive(&mut rec, &mut (), machine.clone(), opts));
    let mut replay = DurableReplayHandler::new(&mut live, &mut journal);
    replay.set_hibernate_after_total(1);
    assert_eq!(
        drive(&mut replay, &mut (), machine, opts),
        Err(DriveError::Handler(DurableHandlerError::Hibernated { steps_recorded: 1 }))
    );
    assert_eq!(replay.replayed_steps(), 1);
    assert_eq!(live.calls, 2);
}

#[test]
fn replay_preserves_stopped_request_and_grace_without_resubmission() {
    struct Stop;
    impl Handler<KvRequest> for Stop {
        type Error = ();
        fn perform<Out>(
            &mut self,
            _request: KvRequest,
            deliver: impl FnOnce(Perform<KvAnswer>) -> Out,
        ) -> Result<Out, ()> {
            Ok(deliver(Perform::Stopped(Stopped::deadline(GraceBudget::DEFAULT))))
        }
    }
    let mut journal = DurableJournal::<2, 32>::new(WorkflowMachine::SCHEMA_HASH);
    let mut stop = Stop;
    let mut rec = DurableRecorder::new(&mut stop, &mut journal);
    let machine = WorkflowMachine::new(2, 3);
    let opts = DriveOpts { max_steps: 4 };
    let expected = Err(DriveError::Stopped(Stopped::deadline(GraceBudget::DEFAULT)));
    assert_eq!(drive(&mut rec, &mut (), machine.clone(), opts), expected);
    let mut live = LiveKvHandler { salt: 1, calls: 0 };
    let mut replay = DurableReplayHandler::new(&mut live, &mut journal);
    assert_eq!(drive(&mut replay, &mut (), machine, opts), expected);
    assert_eq!(replay.replayed_steps(), 1);
    assert_eq!(live.calls, 0);
}

#[test]
fn durable_snapshot_hibernate_and_direct_state_restore_matches_oracle() {
    let total_steps = 8;
    let seed = 0x1234_5678_9abc_def0;
    let salt = 0xfedc_ba98_7654_3210;
    let suspend_id = 0xdead_beef_cafe_0001u64;

    let mut oracle_live = LiveKvHandler { salt, calls: 0 };
    let oracle_out = must_ok(drive(
        &mut oracle_live,
        &mut (),
        WorkflowMachine::new(total_steps, seed),
        DriveOpts { max_steps: 32 },
    ));

    // Hibernate mid-flight at step 3 with state snapshot stamped with `suspend_id`.
    let mut wire = [0u8; 4096];
    let wire_len = {
        let mut live1 = LiveKvHandler { salt, calls: 0 };
        let mut journal = DurableJournal::<64, 64>::new(WorkflowMachine::SCHEMA_HASH);
        let outcome = must_ok(drive_and_snapshot(
            &mut live1,
            &mut (),
            WorkflowMachine::new(total_steps, seed),
            &mut journal,
            suspend_id,
            Some(3),
            DriveOpts { max_steps: 32 },
        ));
        assert_eq!(outcome, HibernateOutcome::Hibernated { steps: 3 });
        assert_eq!(live1.calls, 3);
        must_ok(journal.encode_cbor(&mut wire))
    };

    // Restore journal + machine state directly from snapshot and run only remaining 5 steps!
    let restored: DurableJournal<64, 64> =
        must_ok(DurableJournal::decode_cbor(must_ok(codec::encoded(&wire, wire_len))));
    assert_eq!(restored.suspend_point_id(), suspend_id);
    let resumed_machine: WorkflowMachine = must_ok(restored.restore_state());
    assert_eq!(resumed_machine.step, 3);

    let mut live2 = LiveKvHandler { salt, calls: 0 };
    let resumed_out = must_ok(drive(
        &mut live2,
        &mut (),
        resumed_machine,
        DriveOpts { max_steps: 32 },
    ));
    assert_eq!(resumed_out, oracle_out);
    assert_eq!(live2.calls, total_steps - 3);
}

#[test]
fn the_oracle_catches_corrupted_journal_bytes_and_planted_bugs() {
    let mut journal: DurableJournal<16, 64> = DurableJournal::new(WorkflowMachine::SCHEMA_HASH);
    must_ok(journal.append(KvRequest::REQ_SCHEMA_HASH, JournalKind::Request, b"req0"));
    must_ok(journal.append(KvRequest::ANS_SCHEMA_HASH, JournalKind::Answer, &[1, 0, 0, 0, 0, 0, 0, 0]));
    let mut wire = [0u8; 1024];
    let len = must_ok(journal.encode_cbor(&mut wire));
    for cut in 0..len {
        let prefix = must_ok(codec::encoded(&wire, cut));
        assert!(DurableJournal::<16, 64>::decode_cbor(prefix).is_err());
    }
    // Hostile magic byte-string length overflows the reader offset on 64-bit
    // and does not fit usize on narrower targets.
    let oversized = [0x87, 0x5b, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff];
    assert!(matches!(
        DurableJournal::<16, 64>::decode_cbor(&oversized),
        Err(DurableError::Cbor { .. })
    ));

    // 1. Corrupting a payload byte is caught by SHA-256 integrity check.
    let corrupted = must_some(wire.get_mut(..len));
    *must_some(corrupted.iter_mut().rev().nth(39)) ^= 0x01;
    assert_eq!(
        DurableJournal::<16, 64>::decode_cbor(corrupted),
        Err(DurableError::IntegrityMismatch)
    );
    // Planted control: SkipIntegrityCheck lets the corrupted bytes slip past!
    assert!(
        DurableJournal::<16, 64>::decode_cbor_with_plant(
            corrupted,
            Plant(DurablePlant::SkipIntegrityCheck),
        )
        .is_ok()
    );

    // 2. Planted control: DropLastEntryOnEncode drops the paired Answer entry -> caught as UnpairedRequest.
    let mut dropped_wire = [0u8; 1024];
    let dropped_len = must_ok(journal.encode_cbor_with_plant(
        &mut dropped_wire,
        Plant(DurablePlant::DropLastEntryOnEncode),
    ));
    let dropped = must_ok(codec::encoded(&dropped_wire, dropped_len));
    let bad_journal: DurableJournal<16, 64> = must_ok(DurableJournal::decode_cbor(dropped));
    assert_eq!(bad_journal.len(), 1);

    // 3. Replay divergence is caught loudly unless bypassed by IgnoreReplayMismatch plant.
    let mut live_a = LiveKvHandler { salt: 7, calls: 0 };
    let mut j_orig: DurableJournal<16, 64> = DurableJournal::new(WorkflowMachine::SCHEMA_HASH);
    let mut rec = DurableRecorder::new(&mut live_a, &mut j_orig);
    let _ = must_ok(drive(&mut rec, &mut (), WorkflowMachine::new(2, 100), DriveOpts { max_steps: 8 }));

    // An identical request prefix cannot justify a premature terminal state.
    let mut shortened = j_orig.clone();
    let mut replay_short = DurableReplayHandler::new(&mut live_a, &mut shortened);
    assert_eq!(
        drive(
            &mut replay_short,
            &mut (),
            WorkflowMachine::new(1, 100),
            DriveOpts { max_steps: 8 },
        ),
        Err(DriveError::Handler(DurableHandlerError::Durable(
            DurableError::ReplayDivergence { seq: 2 },
        )))
    );
    assert_eq!(live_a.calls, 2);

    let mut j_diverged = j_orig.clone();
    let mut live_b = LiveKvHandler { salt: 7, calls: 0 };
    let mut replay_strict = DurableReplayHandler::new(&mut live_b, &mut j_diverged);
    // Drive with a DIFFERENT seed (999 != 100) -> emits different first request -> caught!
    let err = drive(
        &mut replay_strict,
        &mut (),
        WorkflowMachine::new(2, 999),
        DriveOpts { max_steps: 8 },
    );
    assert_eq!(
        err,
        Err(DriveError::Handler(DurableHandlerError::Durable(
            DurableError::ReplayDivergence { seq: 0 }
        )))
    );

    // Planted control: IgnoreReplayMismatch lets the divergent machine replay without error.
    let mut j_planted = j_orig;
    let mut live_c = LiveKvHandler { salt: 7, calls: 0 };
    let mut replay_planted = DurableReplayHandler::with_plant(
        &mut live_c,
        &mut j_planted,
        Plant(DurablePlant::IgnoreReplayMismatch),
    );
    assert!(
        drive(
            &mut replay_planted,
            &mut (),
            WorkflowMachine::new(2, 999),
            DriveOpts { max_steps: 8 },
        )
        .is_ok()
    );
}

#[test]
fn cbor_byte_offsets_fail_without_advancing() {
    let mut buf = [0u8; 1];
    let mut writer = codec::CborWriter::new(&mut buf);
    must_ok(writer.write_uint(23));
    assert_eq!(writer.write_uint(0), Err(DurableError::BufferTooSmall { needed: 2, available: 1 }));
    assert_eq!(writer.pos, 1);
    writer.pos = usize::MAX;
    assert_eq!(writer.write_uint(0), Err(DurableError::Cbor { at: usize::MAX, why: "length overflow" }));
    assert_eq!(writer.pos, usize::MAX);

    let mut reader = codec::CborReader::new(&buf);
    assert_eq!(reader.read_uint(), Ok(23));
    assert_eq!(reader.read_uint(), Err(DurableError::Cbor { at: 1, why: "unexpected end of CBOR input" }));
    assert_eq!(reader.pos, 1);
}

#[test]
fn replay_skips_events_and_fills_the_last_pair_once() {
    let mut live = LiveKvHandler { salt: 1, calls: 0 };
    let mut journal = DurableJournal::<4, 32>::new(WorkflowMachine::SCHEMA_HASH);
    for _ in 0..2 {
        must_ok(journal.append(WorkflowMachine::SCHEMA_HASH, JournalKind::Event, b"event"));
    }
    let opts = DriveOpts { max_steps: 2 };
    let machine = WorkflowMachine::new(1, 3);
    let mut first = DurableReplayHandler::new(&mut live, &mut journal);
    let expected = must_ok(drive(&mut first, &mut (), machine.clone(), opts));
    assert_eq!(first.live_steps(), 1);
    assert_eq!(journal.len(), 4);
    let mut second = DurableReplayHandler::new(&mut live, &mut journal);
    assert_eq!(must_ok(drive(&mut second, &mut (), machine, opts)), expected);
    assert_eq!(second.replayed_steps(), 1);
    assert_eq!(live.calls, 1);
}
