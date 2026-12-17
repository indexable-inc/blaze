//! Comprehensive `#![no_std]` unit tests for `blaze-replay`:
//! - `BZRL01` encode/decode round-trip across all 8 `BoundaryEvent` variants + `BZRSIG01` trailer
//! - 100% single-bit corruption rejection across every byte + truncation & trailing-byte checks
//! - Planted bug at `EventSeq(73)` with live recording -> full deterministic replay digest equality
//!   -> `step_back(1)` / `goto_seq(72)` / `reverse_until(invariant_broken)` / `reverse_until_changed`
//!   pinpointing exact `EventSeq(73)` -> O(log N) `bisect_divergence` + `watch_expr` + `timeline_summary`
//! - Logarithmic checkpoint thinning keeping memory strictly bounded on long traces
//! - `ReplayClock`, `ReplayRng`, and `ReplayEnv` record-vs-replay identity & divergence refusal
//! - Strict Ed25519 crash-bundle signature refusal via `blaze-ed25519`

use blaze_blake3::Hasher;

use crate::{
    BUNDLE_SIGNING_MESSAGE_LEN, BoundaryEvent, BundleSignature, BundleSigner, ClockProvider,
    EventSeq, FixedLogBuf, ReplayClock, ReplayConfig, ReplayEngine, ReplayEnv, ReplayError,
    ReplayReader, ReplayRecorder, ReplayRng, ReplayableState, RngProvider, SeededRng, StepOutcome,
    SyntheticClock, WatchChange, format_events_tab, format_log_summary_tab,
    verify_bundle_signature,
};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct LedgerState {
    last_mono_ns: u64,
    balance: i64,
    entropy_acc: u64,
    events_seen: u64,
    fault_code: u32,
    plant_bug_at_seq: Option<u64>,
}

impl LedgerState {
    const fn new(plant_bug_at_seq: Option<u64>) -> Self {
        Self {
            last_mono_ns: 0,
            balance: 1_000,
            entropy_acc: 0x9E37_79B9_7F4A_7C15,
            events_seen: 0,
            fault_code: 0,
            plant_bug_at_seq,
        }
    }

    const fn invariant_broken(&self) -> bool {
        self.balance < 0 || self.fault_code != 0
    }
}

impl ReplayableState for LedgerState {
    type Snapshot = LedgerState;

    fn apply(&mut self, seq: EventSeq, ev: &BoundaryEvent<'_>) -> StepOutcome {
        self.events_seen = self.events_seen.wrapping_add(1);
        match ev {
            BoundaryEvent::ClockTick { mono_ns } => {
                self.last_mono_ns = *mono_ns;
                self.balance = self.balance.saturating_add(5);
            }
            BoundaryEvent::RngDraw { bytes } => {
                let mut draw = 0u64;
                for (idx, &b) in bytes.iter().take(8).enumerate() {
                    let shift = u32::try_from(idx * 8).unwrap_or(0);
                    draw |= u64::from(b) << shift;
                }
                self.entropy_acc = self.entropy_acc.wrapping_mul(6364136223846793005).wrapping_add(draw);
                let delta = i64::from(u8::try_from(draw % 17).unwrap_or(0));
                self.balance = self.balance.saturating_add(delta);
            }
            BoundaryEvent::ActorIngress { dst, payload } => {
                self.entropy_acc ^= dst.wrapping_mul(0x517C_C1B7_2722_0A95);
                for &b in *payload {
                    self.entropy_acc = self.entropy_acc.rotate_left(7) ^ u64::from(b);
                }
                self.balance = self.balance.saturating_add(1);
            }
            BoundaryEvent::NetRecv { conn_id, payload } => {
                self.entropy_acc ^= *conn_id;
                let n = i64::try_from(payload.len()).unwrap_or(0);
                self.balance = self.balance.saturating_add(n);
            }
            BoundaryEvent::SyscallReturn { nr, ret, out_bytes } => {
                self.entropy_acc ^= u64::from(*nr) ^ ret.unsigned_abs();
                self.entropy_acc ^= u64::try_from(out_bytes.len()).unwrap_or(0);
            }
            BoundaryEvent::FsRead { path_hash, bytes } => {
                self.entropy_acc ^= u64::from(path_hash[0]);
                self.entropy_acc ^= u64::try_from(bytes.len()).unwrap_or(0);
            }
            BoundaryEvent::UserInput { bytes } => {
                for &b in *bytes {
                    self.entropy_acc = self.entropy_acc.wrapping_add(u64::from(b));
                }
            }
            BoundaryEvent::PanicMarker { site_hash, .. } => {
                self.fault_code = u32::from(site_hash[0]).max(1);
                return StepOutcome::Trapped { code: self.fault_code };
            }
        }

        if self.plant_bug_at_seq == Some(seq.as_u64()) {
            self.balance = -42_000;
            self.fault_code = 73;
            return StepOutcome::Trapped { code: 73 };
        }
        StepOutcome::Continue
    }

    fn snapshot(&self) -> Self::Snapshot {
        *self
    }

    fn restore(&mut self, snap: &Self::Snapshot) {
        *self = *snap;
    }

    fn state_digest(&self) -> [u8; 32] {
        let mut h = Hasher::new_derive_key("blaze-replay test ledger-state v1");
        h.update(&self.last_mono_ns.to_le_bytes());
        h.update(&self.balance.to_le_bytes());
        h.update(&self.entropy_acc.to_le_bytes());
        h.update(&self.events_seen.to_le_bytes());
        h.update(&self.fault_code.to_le_bytes());
        h.finalize()
    }
}

#[test]
fn bzrl01_roundtrip_all_variants_and_sealed_trailer() {
    let program_digest = blaze_blake3::hash(b"demo-actor-program");
    let mut rec = ReplayRecorder::new(FixedLogBuf::<4096>::new(), 0xCAFE_BABE, program_digest)
        .expect("recorder init");

    let path_hash = blaze_blake3::hash(b"/etc/blaze.conf");
    let site_hash = blaze_blake3::hash(b"ledger.rs:73");
    let events = [
        BoundaryEvent::ClockTick { mono_ns: 1_000_000 },
        BoundaryEvent::RngDraw { bytes: &[0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88] },
        BoundaryEvent::NetRecv { conn_id: 9, payload: b"IXTP01-hello" },
        BoundaryEvent::ActorIngress { dst: 42, payload: b"transfer:100" },
        BoundaryEvent::SyscallReturn { nr: 63, ret: 12, out_bytes: b"read-ok" },
        BoundaryEvent::FsRead { path_hash, bytes: b"mode=deterministic" },
        BoundaryEvent::UserInput { bytes: b"step-back\n" },
        BoundaryEvent::PanicMarker { site_hash, msg: "invariant balance >= 0 violated" },
    ];

    for (idx, ev) in events.iter().enumerate() {
        let seq = rec.record(ev).expect("record event");
        assert_eq!(seq, EventSeq(u64::try_from(idx).unwrap_or(0)));
    }
    let trailer = rec.seal().expect("seal trailer");
    assert_eq!(trailer.event_count, 8);
    assert_eq!(trailer.final_chain_hash, rec.chain_hash());
    assert!(rec.is_sealed());
    assert_eq!(rec.record(&BoundaryEvent::ClockTick { mono_ns: 2 }), Err(ReplayError::RecorderSealed));

    let buf = rec.into_sink();
    let verified = ReplayReader::verify_all(buf.as_slice()).expect("verify_all");
    assert_eq!(verified.event_count(), 8);
    assert_eq!(verified.header().initial_seed, 0xCAFE_BABE);
    assert_eq!(verified.header().program_digest, program_digest);
    assert_eq!(verified.counts().total(), 8);
    assert_eq!(verified.counts().panic_marker, 1);
    assert!(verified.trailer().is_some());

    let mut reader = verified.reader();
    for (idx, expected) in events.iter().enumerate() {
        let got = reader.next_event().expect("decode event").expect("some event");
        assert_eq!(got.seq, EventSeq(u64::try_from(idx).unwrap_or(0)));
        assert_eq!(&got.event, expected);
    }
    assert!(reader.next_event().expect("eof").is_none());

    let summary = format_log_summary_tab::<2048>(&verified);
    assert!(!summary.is_truncated());
    assert!(summary.as_str().contains("format: \"BZRL01\""));
    assert!(summary.as_str().contains("events: 8"));

    let table = format_events_tab::<4096>(&verified, EventSeq::ZERO, None, 16).expect("events tab");
    assert!(!table.is_truncated());
    assert!(table.as_str().contains("[[seq kind detail payload_bytes chain_prefix];"));
    assert!(table.as_str().contains("\"head=0x737465702d626163\""));
    assert!(table.as_str().contains("PanicMarker"));
}

#[test]
fn bundle_signing_message_preserves_wire_order() {
    let msg = crate::bundle_signing_message(&[0xaa; 32], &[0xbb; 32], 0x0102_0304_0506_0708);
    assert!(msg.starts_with(b"blaze-replay-bundle-v01\0"));
    assert_eq!(msg.get(24..56), Some([0xaa; 32].as_slice()));
    assert_eq!(msg.get(56..88), Some([0xbb; 32].as_slice()));
    assert!(msg.ends_with(&[8, 7, 6, 5, 4, 3, 2, 1]));
}

#[test]
fn bzrl01_rejects_every_single_bit_corruption_and_truncation() {
    let mut rec = ReplayRecorder::new(FixedLogBuf::<2048>::new(), 7, blaze_blake3::hash(b"prog"))
        .expect("init");
    let _ = rec.record(&BoundaryEvent::ClockTick { mono_ns: 123_456 }).expect("ev 0");
    let _ = rec.record(&BoundaryEvent::RngDraw { bytes: &[1, 2, 3, 4] }).expect("ev 1");
    let _ = rec.record(&BoundaryEvent::PanicMarker { site_hash: [0xAB; 32], msg: "boom" }).expect("ev 2");
    let _ = rec.seal().expect("seal");

    let clean = rec.into_sink();
    let raw = clean.as_slice();
    assert!(ReplayReader::verify_all(raw).expect("clean verifies").trailer().is_some());

    // Flip 1 bit in EVERY single byte across header, records, chain hashes, and trailer.
    let mut mutated = clean.clone();
    for byte_idx in 0..raw.len() {
        mutated.as_mut_slice()[byte_idx] ^= 0x01;
        let res = ReplayReader::verify_all(mutated.as_slice());
        assert!(res.is_err(), "1-bit flip at byte offset {byte_idx} must be rejected");
        mutated.as_mut_slice()[byte_idx] ^= 0x01;
    }

    // Truncating a sealed bundle at ANY prefix shorter than raw.len() must either fail verification
    // or lack the required trailer (any whole-event prefix looks like an unsealed stream).
    for prefix_len in 0..raw.len() {
        let verified_sealed = match ReplayReader::verify_all(&raw[..prefix_len]) {
            Ok(v) => v.trailer().is_some(),
            Err(_) => false,
        };
        assert!(!verified_sealed, "truncated sealed bundle of len {prefix_len} must not pass");
    }

    // Trailing garbage byte after trailer must be rejected with TrailingBytes.
    let mut with_extra = FixedLogBuf::<2048>::new();
    crate::LogSink::write_all(&mut with_extra, raw).expect("copy raw");
    crate::LogSink::write_all(&mut with_extra, &[0xFF]).expect("append garbage");
    assert_eq!(
        ReplayReader::verify_all(with_extra.as_slice()),
        Err(ReplayError::TrailingBytes { extra: 1 })
    );
}

#[test]
fn recorder_refuses_invalid_flags_and_incomplete_signed_logs() {
    let unknown = crate::LogHeader::with_flags(!crate::KNOWN_HEADER_FLAGS, 0, [0; 32]);
    assert!(matches!(
        ReplayRecorder::with_header(FixedLogBuf::<256>::new(), unknown),
        Err(ReplayError::UnknownHeaderFlags { .. })
    ));

    let header = crate::LogHeader::with_flags(crate::FLAG_SIGNED, 0, [0; 32]);
    let mut rec = ReplayRecorder::with_header(FixedLogBuf::<256>::new(), header).expect("header");
    rec.record(&BoundaryEvent::ClockTick { mono_ns: 1 }).expect("event");
    let buf = rec.into_sink();
    assert_eq!(ReplayReader::verify_all(buf.as_slice()), Err(ReplayError::UnexpectedSigner));
}

#[test]
fn partial_record_and_trailer_writes_close_the_stream() {
    // Only the first four bytes of a record or trailer fit after the header.
    for trailer in [false, true] {
        let mut rec = ReplayRecorder::new(FixedLogBuf::<60>::new(), 0, [0; 32]).expect("init");
        let tick = BoundaryEvent::ClockTick { mono_ns: 42 };
        if trailer {
            assert!(matches!(rec.seal(), Err(ReplayError::SinkFull { .. })));
        } else {
            assert!(matches!(rec.record(&tick), Err(ReplayError::SinkFull { .. })));
        }
        assert_eq!(rec.event_count(), 0);
        assert!(!rec.is_sealed());
        assert_eq!(rec.record(&tick), Err(ReplayError::RecorderPoisoned));
        assert_eq!(rec.seal(), Err(ReplayError::RecorderPoisoned));
        assert!(ReplayReader::verify_all(rec.sink().as_slice()).is_err());
    }
}

#[test]
fn checkpoint_must_be_a_frame_boundary_and_preserve_the_trailer() {
    let mut rec = ReplayRecorder::new(FixedLogBuf::<512>::new(), 0, [0; 32]).expect("init");
    // Imitate a preceding chain hash, body length and next sequence inside user bytes.
    let mut payload = [0u8; 44];
    payload[32..36].copy_from_slice(&9u32.to_le_bytes());
    payload[36..].copy_from_slice(&1u64.to_le_bytes());
    rec.record(&BoundaryEvent::UserInput { bytes: &payload }).expect("input");
    let offset = rec.bytes_written();
    let hash = rec.chain_hash();
    rec.record(&BoundaryEvent::ClockTick { mono_ns: 1 }).expect("clock");
    rec.seal().expect("seal");
    let buf = rec.into_sink();
    let log = ReplayReader::verify_all(buf.as_slice()).expect("verify");
    let fake = crate::HEADER_LEN + 12 + 5 + 32;
    assert!(log.reader_at(fake, 1, [0; 32]).is_err());
    assert!(log.reader_at(offset, 1, hash).is_ok());
    let mut end = log.reader_at(log.events_end_offset(), 2, log.final_chain_hash()).expect("end");
    assert!(end.next_event().expect("eof").is_none());
    assert_eq!(end.trailer(), log.trailer());
}

#[test]
fn reverse_until_finds_reentry_between_checkpoints() {
    let mut rec = ReplayRecorder::new(FixedLogBuf::<256>::new(), 0, [0; 32]).expect("init");
    rec.record(&BoundaryEvent::ClockTick { mono_ns: 1 }).expect("first");
    rec.record(&BoundaryEvent::ClockTick { mono_ns: 2 }).expect("second");
    let buf = rec.into_sink();
    let log = ReplayReader::verify_all(buf.as_slice()).expect("verify");
    let mut engine: ReplayEngine<'_, LedgerState, 4> =
        ReplayEngine::with_config(log, LedgerState::new(None), ReplayConfig::new(8));
    engine.replay_all().expect("replay");
    let hit = engine.reverse_until(|s| s.events_seen != 1).expect("reverse");
    assert_eq!(hit, Some(EventSeq(1)));
    assert_eq!(engine.state().events_seen, 2);
}

#[test]
fn planted_bug_at_event_73_full_time_travel_and_bisect() {
    const TOTAL_EVENTS: usize = 120;
    const BUG_SEQ: u64 = 73;

    let program_digest = blaze_blake3::hash(b"ledger-consensus-v1");
    let mut recorder = ReplayRecorder::new(FixedLogBuf::<16384>::new(), 0x2040, program_digest)
        .expect("init recorder");

    let mut live_clock = SyntheticClock::new(10_000, 1_000);
    let mut live_rng = SeededRng::new(0xDEAD_BEEF_1234_5678);

    // Record 120 interleaved boundary events live while tracking BOTH the buggy live run and the
    // clean reference model's state digests at every sequence number.
    let mut live_buggy = LedgerState::new(Some(BUG_SEQ));
    let mut clean_ref = LedgerState::new(None);
    let mut clean_digests = [[0u8; 32]; TOTAL_EVENTS];

    for step in 0..TOTAL_EVENTS {
        let seq_u64 = u64::try_from(step).unwrap_or(0);
        let seq = EventSeq(seq_u64);
        match step % 3 {
            0 => {
                let mono_ns = live_clock.now_mono_ns().expect("live clock");
                let ev = BoundaryEvent::ClockTick { mono_ns };
                let recorded_seq = recorder.record(&ev).expect("record clock");
                assert_eq!(recorded_seq, seq);
                let _ = live_buggy.apply(seq, &ev);
                let _ = clean_ref.apply(seq, &ev);
            }
            1 => {
                let mut bytes = [0u8; 8];
                live_rng.fill_bytes(&mut bytes).expect("live rng");
                let ev = BoundaryEvent::RngDraw { bytes: &bytes };
                let recorded_seq = recorder.record(&ev).expect("record rng");
                assert_eq!(recorded_seq, seq);
                let _ = live_buggy.apply(seq, &ev);
                let _ = clean_ref.apply(seq, &ev);
            }
            _ => {
                let msg = [u8::try_from(step & 0xFF).unwrap_or(0), 0x5A, 0xC3];
                let ev = BoundaryEvent::ActorIngress { dst: seq_u64 % 8, payload: &msg };
                let recorded_seq = recorder.record(&ev).expect("record ingress");
                assert_eq!(recorded_seq, seq);
                let _ = live_buggy.apply(seq, &ev);
                let _ = clean_ref.apply(seq, &ev);
            }
        }
        clean_digests[step] = clean_ref.state_digest();
    }
    let _ = recorder.seal().expect("seal log");
    let live_final_digest = live_buggy.state_digest();
    let log_buf = recorder.into_sink();

    // Verify BZRL01 log and replay from scratch.
    let verified = ReplayReader::verify_all(log_buf.as_slice()).expect("verify log");
    assert_eq!(verified.event_count(), u64::try_from(TOTAL_EVENTS).unwrap_or(0));

    let mut engine: ReplayEngine<'_, LedgerState, 64> =
        ReplayEngine::with_config(verified, LedgerState::new(Some(BUG_SEQ)), ReplayConfig::new(16));

    let _ = engine.replay_all().expect("replay_all");
    assert_eq!(engine.applied_events(), u64::try_from(TOTAL_EVENTS).unwrap_or(0));
    assert_eq!(engine.current_seq(), Some(EventSeq(119)));
    assert_eq!(
        engine.state_digest(),
        live_final_digest,
        "deterministic replay must match live final state_digest bit-for-bit"
    );
    assert!(engine.state().invariant_broken());

    // 1. Reverse-debug via `reverse_until(invariant_broken)` from the end of trace -> exact EventSeq(73)!
    let found_violation = engine
        .reverse_until(|s| s.invariant_broken())
        .expect("reverse_until");
    assert_eq!(found_violation, Some(EventSeq(BUG_SEQ)));
    assert_eq!(engine.current_seq(), Some(EventSeq(BUG_SEQ)));
    assert!(engine.state().invariant_broken());

    // 2. `step_back(1)` from EventSeq(73) -> lands on EventSeq(72), invariant still holds!
    let back = engine.step_back(1).expect("step_back(1)");
    assert_eq!(back, 1);
    assert_eq!(engine.current_seq(), Some(EventSeq(72)));
    assert!(!engine.state().invariant_broken());
    assert_eq!(engine.state_digest(), clean_digests[72]);

    // 3. `step_forward(1)` -> returns to EventSeq(73) where the bug triggers.
    let fwd = engine.step_forward(1).expect("step_forward(1)");
    assert_eq!(fwd, 1);
    assert_eq!(engine.current_seq(), Some(EventSeq(73)));
    assert!(engine.state().invariant_broken());

    // 4. Direct `goto_seq(72)` from end of trace restores nearest prior checkpoint and replays cleanly.
    let _ = engine.replay_all().expect("replay_all again");
    let _ = engine.goto_seq(EventSeq(72)).expect("goto_seq(72)");
    assert_eq!(engine.current_seq(), Some(EventSeq(72)));
    assert!(!engine.state().invariant_broken());
    assert_eq!(engine.state_digest(), clean_digests[72]);

    // 5. `reverse_until_changed` on `fault_code` from end of trace pinpoints exact EventSeq(73).
    let _ = engine.replay_all().expect("replay_all for watchpoint");
    let changed_at = engine
        .reverse_until_changed(|s| s.fault_code)
        .expect("reverse_until_changed");
    assert_eq!(changed_at, Some(EventSeq(BUG_SEQ)));

    // 6. `bisect_divergence` pinpoints exact EventSeq(73) in O(log N) probes!
    let report = engine
        .bisect_divergence(&clean_digests)
        .expect("bisect_divergence")
        .expect("must detect divergence");
    assert_eq!(report.seq, EventSeq(BUG_SEQ));
    assert_eq!(report.expected_digest, clean_digests[73]);
    assert_ne!(report.actual_digest, report.expected_digest);
    // Binary search over 120 events takes at most ceil(log2(120)) + 2 = 9 probes.
    assert!(report.probes <= 10, "expected O(log N) probes, got {}", report.probes);

    // 7. `watch_expr` and `timeline_summary` emit valid crisp `blaze-tab`.
    let mut changes = [WatchChange {
        seq: EventSeq::ZERO,
        event_kind: "",
        prev_value: 0,
        new_value: 0,
        state_digest: [0u8; 32],
    }; 16];
    let watch = engine
        .watch_expr::<_, 2048>("balance", EventSeq(70), EventSeq(76), |s| s.balance, &mut changes)
        .expect("watch_expr");
    assert!(watch.recorded > 0);
    assert_eq!(watch.recorded, watch.total_changes);
    assert!(changes[..watch.recorded].iter().any(|c| c.seq == EventSeq(73) && c.new_value == -42_000));
    assert!(!watch.tab.is_truncated());
    assert!(watch.tab.as_str().contains("expr: \"balance\""));
    assert!(watch.tab.as_str().contains("-42000"));

    let timeline = engine.timeline_summary::<4096>();
    assert!(!timeline.is_truncated());
    assert!(timeline.as_str().contains("total_events: 120"));
    assert!(timeline.as_str().contains("current_chain_hash:"));
    assert!(timeline.as_str().contains("checkpoints: [[applied byte_offset outcome state_digest_prefix];"));

    // A singleton interval has only one distinct endpoint to probe.
    let mut first = clean_digests[0];
    first[0] ^= 1;
    let report = engine
        .bisect_divergence_with(EventSeq::ZERO, |_| first)
        .expect("singleton interval")
        .expect("first digest differs");
    assert_eq!(report.seq, EventSeq::ZERO);
    assert_eq!(report.probes, 1);
}

#[test]
fn logarithmic_checkpoint_thinning_bounds_memory_on_long_trace() {
    let mut recorder =
        ReplayRecorder::new(FixedLogBuf::<16384>::new(), 99, blaze_blake3::hash(b"thin-test"))
            .expect("init");
    for i in 0u64..200 {
        let _ = recorder
            .record(&BoundaryEvent::ClockTick { mono_ns: i.saturating_mul(100) })
            .expect("record tick");
    }
    let _ = recorder.seal().expect("seal");
    let buf = recorder.into_sink();
    let verified = ReplayReader::verify_all(buf.as_slice()).expect("verify");

    // Tiny ring of 8 checkpoints with interval 4 over 200 events (50 checkpoints offered -> heavy thinning).
    let mut engine: ReplayEngine<'_, LedgerState, 8> =
        ReplayEngine::with_config(verified, LedgerState::new(Some(137)), ReplayConfig::new(4));
    let _ = engine.replay_all().expect("replay_all");

    assert!(engine.checkpoint_count() <= 8);
    assert!(engine.checkpoint_evictions() >= 40);

    // Reverse search across thinned checkpoints still pinpoints exact EventSeq(137)!
    let found = engine
        .reverse_until(|s| s.invariant_broken())
        .expect("reverse_until on thinned ring");
    assert_eq!(found, Some(EventSeq(137)));

    // Stepping all the way back to initial state still works via permanently anchored checkpoint 0.
    engine.goto_initial().expect("goto_initial");
    assert_eq!(engine.applied_events(), 0);
    assert_eq!(engine.current_seq(), None);
}

fn run_deterministic_actor_workload<E: ClockProvider + RngProvider>(env: &mut E) -> Result<[u8; 32], ReplayError> {
    let mut h = Hasher::new_derive_key("blaze-replay workload v1");
    for _ in 0..12 {
        let ts = env.now_mono_ns()?;
        let r = env.next_u64()?;
        let mut raw = [0u8; 5];
        env.fill_bytes(&mut raw)?;
        h.update(&ts.to_le_bytes());
        h.update(&r.to_le_bytes());
        h.update(&raw);
    }
    Ok(h.finalize())
}

#[test]
fn sealed_recorder_rejects_receive_before_consuming_live_input() {
    let mut rec = ReplayRecorder::new(FixedLogBuf::<256>::new(), 0, [0; 32]).expect("init");
    rec.seal().expect("seal");
    let mut env = ReplayEnv::recording(SyntheticClock::new(0, 1), SeededRng::new(1), &mut rec);
    let mut called = false;
    let mut out = [0u8; 1];
    let result = env.net_recv(
        |_| {
            called = true;
            Ok((7, 0))
        },
        &mut out,
    );
    assert_eq!(result, Err(ReplayError::RecorderSealed));
    assert!(!called);
}

#[test]
fn truncated_tab_keeps_only_the_contiguous_utf8_prefix() {
    let mut tab = crate::TabBuf::<2>::new();
    tab.push_str("aé");
    tab.push_byte(b'x');
    assert!(tab.is_truncated());
    assert_eq!(tab.as_str(), "a");
}

#[test]
fn adapters_record_and_replay_zero_code_changes_and_divergence_detection() {
    let mut recorder =
        ReplayRecorder::new(FixedLogBuf::<4096>::new(), 42, blaze_blake3::hash(b"actor-workload"))
            .expect("init");
    let live_digest = {
        let mut env = ReplayEnv::recording(
            SyntheticClock::new(500, 25),
            SeededRng::new(0x1122_3344_5566_7788),
            &mut recorder,
        );
        assert!(env.is_recording());
        run_deterministic_actor_workload(&mut env).expect("live run")
    };
    let _ = recorder.seal().expect("seal");
    let buf = recorder.into_sink();
    let verified = ReplayReader::verify_all(buf.as_slice()).expect("verify");

    let mut reader = verified.reader();
    let replay_digest = {
        let mut env: ReplayEnv<'_, '_, SyntheticClock, SeededRng, FixedLogBuf<4096>> =
            ReplayEnv::replaying(&mut reader);
        assert!(!env.is_recording());
        run_deterministic_actor_workload(&mut env).expect("replay run")
    };
    assert_eq!(live_digest, replay_digest);

    // Divergence detection: requesting RNG draw when next event is ClockTick must fail loudly
    // AND preserve the reader cursor so a subsequent ClockTick read succeeds.
    let mut bad_reader = verified.reader();
    {
        let mut wrong_rng: ReplayRng<'_, '_, SeededRng, FixedLogBuf<4096>> =
            ReplayRng::replaying(&mut bad_reader);
        let mut tmp = [0u8; 8];
        assert_eq!(
            wrong_rng.fill_bytes(&mut tmp),
            Err(ReplayError::UnexpectedEventKind {
                seq: EventSeq::ZERO,
                expected: "RngDraw",
                found: "ClockTick",
            })
        );
    }
    assert_eq!(bad_reader.next_seq(), EventSeq::ZERO);
    {
        let mut env: ReplayEnv<'_, '_, SyntheticClock, SeededRng, FixedLogBuf<4096>> =
            ReplayEnv::replaying(&mut bad_reader);
        assert_eq!(env.now_mono_ns(), Ok(500));
        let mut short = [0xAB; 4];
        assert_eq!(
            env.fill_bytes(&mut short),
            Err(ReplayError::PayloadLengthMismatch { seq: EventSeq(1), expected: 4, found: 8 })
        );
        assert_eq!(short, [0xAB; 4]);
        assert_eq!(env.next_u64(), SeededRng::new(0x1122_3344_5566_7788).next_u64());
    }
    assert_eq!(bad_reader.next_seq(), EventSeq(2));

    // Standalone ReplayClock round-trip.
    let mut clk_rec =
        ReplayRecorder::new(FixedLogBuf::<512>::new(), 1, [0u8; 32]).expect("clk rec");
    {
        let mut clk = ReplayClock::recording(SyntheticClock::new(77, 11), &mut clk_rec);
        assert_eq!(clk.now_mono_ns().expect("t0"), 77);
        assert_eq!(clk.now_mono_ns().expect("t1"), 88);
    }
    let clk_buf = clk_rec.into_sink();
    let mut clk_reader = ReplayReader::new(clk_buf.as_slice()).expect("clk reader");
    let mut replay_clk: ReplayClock<'_, '_, SyntheticClock, FixedLogBuf<512>> =
        ReplayClock::replaying(&mut clk_reader);
    assert_eq!(replay_clk.now_mono_ns().expect("rt0"), 77);
    assert_eq!(replay_clk.now_mono_ns().expect("rt1"), 88);
    assert_eq!(
        replay_clk.now_mono_ns(),
        Err(ReplayError::UnexpectedEndOfLog { expected_seq: EventSeq(2) })
    );
}

struct BogusSigner;

impl BundleSigner for BogusSigner {
    fn public_key(&self) -> [u8; 32] {
        // RFC 8032 test vector 1 public key (valid torsion-free curve point).
        [
            0xd7, 0x5a, 0x98, 0x01, 0x82, 0xb1, 0x0a, 0xb7,
            0xd5, 0x4b, 0xfe, 0xd3, 0xc9, 0x64, 0x07, 0x3a,
            0x0e, 0xe1, 0x72, 0xf3, 0xda, 0xa6, 0x23, 0x25,
            0xaf, 0x02, 0x1a, 0x68, 0xf7, 0x07, 0x51, 0x1a,
        ]
    }

    fn sign(&self, _message: &[u8; BUNDLE_SIGNING_MESSAGE_LEN]) -> [u8; 64] {
        [0u8; 64]
    }
}

#[test]
fn ed25519_signed_bundle_rejects_bogus_signatures_and_unsigned_bundles() {
    let mut rec = ReplayRecorder::new(FixedLogBuf::<512>::new(), 0, [0u8; 32]).expect("init");
    let _ = rec.record(&BoundaryEvent::ClockTick { mono_ns: 1 }).expect("ev0");

    // `seal_signed` self-verifies via `blaze-ed25519` and refuses bogus signatures before writing.
    let err = rec.seal_signed(&BogusSigner).expect_err("bogus signature refused");
    assert!(matches!(err, ReplayError::InvalidSignature(_)));
    assert!(!rec.is_sealed());

    // Unsigned sealed bundle fails `verify_with_key`.
    let _ = rec.seal().expect("unsigned seal");
    let buf = rec.into_sink();
    let verified = ReplayReader::verify_all(buf.as_slice()).expect("verify unsigned");
    let pk = BogusSigner.public_key();
    assert_eq!(verified.verify_with_key(&pk), Err(ReplayError::UnexpectedSigner));

    // Direct signature verification refuses forged signature cleanly.
    let bad_sig = BundleSignature { public_key: pk, signature: [0x11; 64] };
    let res = verify_bundle_signature(
        &verified.header().header_digest,
        &verified.final_chain_hash(),
        verified.event_count(),
        &bad_sig,
    );
    assert!(matches!(res, Err(ReplayError::InvalidSignature(_))));
}
