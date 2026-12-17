//! Deterministic simulation tests (DST) with planted-bug controls for `bstd::block`'s
//! TigerBeetle-style storage engine (`BlockIo`, `AlternatingSuperblock`, `RingWal`,
//! `AppendSlab`, `SimBlockIo`, and `MappedFileIo`).
//!
//! Every crash cuts power over 512-byte sectors (`SimBlock` `atomic = 1`, `volatile_cache =
//! true`) inside 4 KiB `BlockIo` writes, exercising:
//! - mid-write power cuts during WAL appends, slab writes, compaction, and superblock flips;
//! - dual-slot alternating superblock selection and `BlockKind::NoHead` on dual corruption;
//! - ring WAL wrap-around, torn-tail truncation, and zero-rehash compaction into `AppendSlab`;
//! - all four [`StoragePlant`] controls (`SkipPreFlipSync`, `BothSlotsInOneStep`, `SkipWalCrc`,
//!   `TornSuperblockWrite`), each proven to break the invariant oracle.

use std::alloc::System;
use std::fmt;

use blaze_mem::{Frame, Tag};
use blaze_own::{DropWith, Erased, LinearGuard};
use blaze_sim::{Broken, Config, Tape, check, controls};

use super::io::{BlockIo, BlockIoExt, StoragePlant};
use super::over_sim::SimBlockIo;
use super::slab::{AppendSlab, SlabConfig, SlabOffset};
use super::superblock::{AlternatingSuperblock, SUPERBLOCK_MAX_PAYLOAD};
use super::wal::{RingWal, WalConfig, WalWatermark};
use super::{BlockKind, Blocks, Lba};

const TEST_MAGIC: [u8; 8] = *b"BZST0001";
const TEST_VERSION: u32 = 1;

/// Superblock payload size spanning >2 512-byte sectors so any 512 B torn superblock write
/// splits header/sector 0 from sector 1..2.
const PAYLOAD_LEN: usize = 1024;

const WAL_CFG: WalConfig = WalConfig { base_lba: Lba(2), wal_blocks: Blocks(8) };
const SLAB_CFG: SlabConfig = SlabConfig { base_lba: Lba(10), max_blocks: Blocks(38) };
const TOTAL_PAGES: Blocks = Blocks(48);

/// Invariant violations checked by the DST oracle after every crash/reopen.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum StorageBroken {
    /// Both superblock slots became corrupt after a crash (`BlockKind::NoHead`).
    NoHeadAfterCrash,
    /// Superblock opened with a generation older than an already-acknowledged commit or newer
    /// than any attempted flip.
    GenerationOutOfRange { got: u64, min_durable: u64, max_attempted: u64 },
    /// Superblock payload was torn across 512-byte sectors (sector 0 tag disagreed with tail).
    SuperblockPayloadTorn { generation: u64 },
    /// A slab entry referenced by the recovered superblock read back corrupted or missing bytes.
    SlabDataCorrupt { index: usize },
    /// A recovered WAL record had a mismatched sequence number or corrupted payload bytes.
    WalRecordCorrupt { seq: u64 },
    /// A WAL record previously synced (`sync_all` succeeded) disappeared after crash.
    LostSyncedWalRecord { expected_seq: u64 },
}

impl fmt::Display for StorageBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::NoHeadAfterCrash => f.write_str("alternating superblock returned NoHead after crash"),
            Self::GenerationOutOfRange { got, min_durable, max_attempted } => write!(
                f,
                "recovered generation {got} outside [{min_durable}..={max_attempted}]"
            ),
            Self::SuperblockPayloadTorn { generation } => {
                write!(f, "superblock generation {generation} accepted a 512 B torn payload")
            }
            Self::SlabDataCorrupt { index } => {
                write!(f, "committed slab entry {index} read back corrupted bytes after crash")
            }
            Self::WalRecordCorrupt { seq } => {
                write!(f, "recovered WAL record seq={seq} contained corrupted bytes")
            }
            Self::LostSyncedWalRecord { expected_seq } => {
                write!(f, "synced WAL record seq={expected_seq} was lost after crash")
            }
        }
    }
}

blaze_sim::plants! {
    impl StoragePlant breaks StorageBroken {
        None,
        SkipPreFlipSync => StorageBroken::SlabDataCorrupt { .. },
        BothSlotsInOneStep => StorageBroken::NoHeadAfterCrash,
        SkipWalCrc => StorageBroken::WalRecordCorrupt { .. },
        TornSuperblockWrite => StorageBroken::SuperblockPayloadTorn { .. },
    }
}

#[derive(Clone, Copy, Debug)]
struct MetaPayload {
    watermark: WalWatermark,
    slab_cursor: u64,
    slab_count: u64,
    state_tag: u64,
}

impl MetaPayload {
    fn fresh() -> Self {
        Self { watermark: WalWatermark::FRESH, slab_cursor: 0, slab_count: 0, state_tag: 0 }
    }

    fn encode(&self) -> [u8; PAYLOAD_LEN] {
        let mut out = [0u8; PAYLOAD_LEN];
        out[0..24].copy_from_slice(&self.watermark.to_le_bytes());
        out[24..32].copy_from_slice(&self.slab_cursor.to_le_bytes());
        out[32..40].copy_from_slice(&self.slab_count.to_le_bytes());
        out[40..48].copy_from_slice(&self.state_tag.to_le_bytes());
        // Fill bytes 48..1016 (crossing the 512 B sector boundary!) with a tag-dependent pattern.
        let mut s = self.state_tag.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(1);
        for b in &mut out[48..1016] {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            *b = s.to_be_bytes()[0];
        }
        out[1016..1024].copy_from_slice(&self.state_tag.to_le_bytes());
        out
    }

    fn decode(bytes: &[u8], generation: u64) -> Result<Self, StorageBroken> {
        if generation == 0 && bytes.is_empty() {
            return Ok(Self::fresh());
        }
        if bytes.len() != PAYLOAD_LEN {
            return Err(StorageBroken::SuperblockPayloadTorn { generation });
        }
        let wm_arr: [u8; 24] = bytes[0..24].try_into().unwrap();
        let watermark = WalWatermark::from_le_bytes(&wm_arr);
        let slab_cursor = u64::from_le_bytes(bytes[24..32].try_into().unwrap());
        let slab_count = u64::from_le_bytes(bytes[32..40].try_into().unwrap());
        let state_tag = u64::from_le_bytes(bytes[40..48].try_into().unwrap());
        let tail_tag = u64::from_le_bytes(bytes[1016..1024].try_into().unwrap());
        if tail_tag != state_tag {
            return Err(StorageBroken::SuperblockPayloadTorn { generation });
        }
        let mut s = state_tag.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(1);
        for &b in &bytes[48..1016] {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            if b != s.to_be_bytes()[0] {
                return Err(StorageBroken::SuperblockPayloadTorn { generation });
            }
        }
        Ok(Self { watermark, slab_cursor, slab_count, state_tag })
    }
}

fn make_record_bytes(id: u64, len: usize) -> Vec<u8> {
    let mut out = vec![0u8; len];
    let mut x = id.wrapping_mul(0xD1B5_4A32_D192_ED03).wrapping_add(0x517C_C1B7_2722_0A95);
    for b in &mut out {
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        *b = x.wrapping_mul(0x2545_F491_4F6C_DD1D).to_be_bytes()[0] | 1;
    }
    out
}

/// The reference model: tracks durable and in-flight slab entries, WAL records, and generations.
struct Model {
    durable_gen: u64,
    max_attempted_gen: u64,
    /// Snapshots by generation: `slab_snapshots[g]` holds the exact slab entries for gen `g`.
    gen_slabs: Vec<Vec<(SlabOffset, Vec<u8>)>>,
    /// Every WAL record ever written, indexed by `seq -> payload` (1-based).
    wal_by_seq: Vec<Vec<u8>>,
    /// Highest WAL seq that has been made durable via `sync_all`.
    synced_wal_seq: u64,
    next_tag: u64,
}

impl Model {
    fn new() -> Self {
        Self {
            durable_gen: 0,
            max_attempted_gen: 0,
            gen_slabs: vec![Vec::new()],
            wal_by_seq: vec![Vec::new()], // index 0 unused; seq starts at 1
            synced_wal_seq: 0,
            next_tag: 1,
        }
    }

    fn record_wal_append(&mut self, seq: u64, data: Vec<u8>) {
        let idx = usize::try_from(seq).unwrap();
        if self.wal_by_seq.len() <= idx {
            self.wal_by_seq.resize(idx + 1, Vec::new());
        }
        self.wal_by_seq[idx] = data;
    }

    fn record_gen_attempt(&mut self, next_gen: u64, entries: Vec<(SlabOffset, Vec<u8>)>) {
        self.max_attempted_gen = self.max_attempted_gen.max(next_gen);
        let idx = usize::try_from(next_gen).unwrap();
        if self.gen_slabs.len() <= idx {
            self.gen_slabs.resize(idx + 1, Vec::new());
        }
        self.gen_slabs[idx] = entries;
    }

    fn current_slab_entries(&self) -> Vec<(SlabOffset, Vec<u8>)> {
        self.gen_slabs[usize::try_from(self.durable_gen).unwrap()].clone()
    }
}

#[derive(Clone, Copy, Debug)]
enum Step {
    WalAppend { len: usize, sync: bool, cut_during: bool },
    SlabAndFlip { len: usize, cut_at: Option<u32> },
    CompactAndFlip { cut_at: Option<u32> },
    Crash,
}

fn draw_plan(tape: &Tape) -> (u64, Vec<Step>) {
    let sim_seed = tape.next_u64("sim_seed");
    let count = 4 + tape.index(24, "steps");
    let mut steps = Vec::with_capacity(count);
    for _ in 0..count {
        let step = match tape.below(10, "op") {
            0..=3 => Step::WalAppend {
                // 600..1600 bytes: guaranteed to cross at least one 512 B sector boundary!
                len: 600 + tape.index(1000, "wal_len"),
                sync: tape.coin("wal_sync"),
                cut_during: tape.below(4, "wal_cut") == 0,
            },
            4..=6 => Step::SlabAndFlip {
                len: 600 + tape.index(1000, "slab_len"),
                cut_at: match tape.below(4, "flip_cut") {
                    0 => None,
                    k => Some(u32::try_from(k - 1).unwrap()),
                },
            },
            7..=8 => Step::CompactAndFlip {
                cut_at: match tape.below(4, "compact_cut") {
                    0 => None,
                    k => Some(u32::try_from(k - 1).unwrap()),
                },
            },
            _ => Step::Crash,
        };
        steps.push(step);
    }
    (sim_seed, steps)
}

fn verify_and_reopen(
    io: &mut SimBlockIo<System>,
    model: &mut Model,
    plant: StoragePlant,
    frame: &Frame,
) -> Result<(AlternatingSuperblock<StoragePlant>, RingWal<StoragePlant>, AppendSlab<StoragePlant>), Broken<StorageBroken>>
{
    io.disarm_power_cut();

    let sb = match AlternatingSuperblock::open_planted(io, TEST_MAGIC, TEST_VERSION, plant) {
        Ok(sb) => sb,
        Err(err) if matches!(err.kind, BlockKind::NoHead) => {
            return Err(Broken::Oracle(StorageBroken::NoHeadAfterCrash));
        }
        Err(err) => return Err(Broken::Harness(format!("superblock open: {err}"))),
    };

    let got_gen = sb.generation();
    if got_gen < model.durable_gen || got_gen > model.max_attempted_gen {
        return Err(Broken::Oracle(StorageBroken::GenerationOutOfRange {
            got: got_gen,
            min_durable: model.durable_gen,
            max_attempted: model.max_attempted_gen,
        }));
    }

    let meta = MetaPayload::decode(sb.payload(), got_gen).map_err(Broken::Oracle)?;
    let generation = usize::try_from(got_gen).unwrap();
    let expected_slab = &model.gen_slabs[generation];
    if crate::int::Cast::<usize, u64>::widen(expected_slab.len()) != meta.slab_count {
        return Err(Broken::Oracle(StorageBroken::SuperblockPayloadTorn { generation: got_gen }));
    }

    // Reopen slab at recovered cursor and verify every committed slab entry byte-for-byte.
    let slab = AppendSlab::open_planted(io, SLAB_CFG, meta.slab_cursor, plant)
        .map_err(|e| Broken::Harness(format!("slab open: {e}")))?;
    for (idx, (off, expected)) in expected_slab.iter().enumerate() {
        let mut actual = vec![0u8; expected.len()];
        if slab.read_into(io, *off, &mut actual).is_err() || actual != *expected {
            return Err(Broken::Oracle(StorageBroken::SlabDataCorrupt { index: idx }));
        }
        // Also verify `read_in_frame` returns identical bytes.
        let framed = slab
            .read_in_frame(io, frame, *off, expected.len())
            .map_err(|_| Broken::Oracle(StorageBroken::SlabDataCorrupt { index: idx }))?;
        if framed != expected.as_slice() {
            return Err(Broken::Oracle(StorageBroken::SlabDataCorrupt { index: idx }));
        }
    }

    // Recover WAL from watermark and verify every replayed record matches the exact bytes written.
    let mut recovered_wal: Vec<(u64, Vec<u8>)> = Vec::new();
    let wal = RingWal::recover_planted(io, WAL_CFG, meta.watermark, System, plant, |seq, data| {
        recovered_wal.push((seq, data.to_vec()));
    })
    .map_err(|e| Broken::Harness(format!("wal recover: {e}")))?;

    let mut expected_seq = meta.watermark.head_seq;
    for (seq, bytes) in &recovered_wal {
        if *seq != expected_seq {
            return Err(Broken::Oracle(StorageBroken::WalRecordCorrupt { seq: *seq }));
        }
        let Some(orig) = model.wal_by_seq.get(usize::try_from(*seq).unwrap()) else {
            return Err(Broken::Oracle(StorageBroken::WalRecordCorrupt { seq: *seq }));
        };
        if orig != bytes {
            return Err(Broken::Oracle(StorageBroken::WalRecordCorrupt { seq: *seq }));
        }
        expected_seq += 1;
    }

    // Every WAL record that was synced after `watermark.head_seq` MUST have survived.
    if model.synced_wal_seq >= meta.watermark.head_seq && expected_seq <= model.synced_wal_seq {
        return Err(Broken::Oracle(StorageBroken::LostSyncedWalRecord {
            expected_seq: model.synced_wal_seq,
        }));
    }

    // Sync model durable generation to what actually survived the crash.
    model.durable_gen = got_gen;
    model.max_attempted_gen = got_gen;
    model.gen_slabs.truncate(generation + 1);
    let max_recovered_seq = expected_seq.saturating_sub(1);
    model.synced_wal_seq = model.synced_wal_seq.min(max_recovered_seq);
    model.wal_by_seq.truncate(usize::try_from(expected_seq).unwrap());

    Ok((sb, wal, slab))
}

fn run_storage_dst(tape: &Tape, plant: StoragePlant) -> Result<(), Broken<StorageBroken>> {
    let (sim_seed, steps) = draw_plan(tape);
    let mut io = SimBlockIo::new_4k(TOTAL_PAGES, sim_seed, System)
        .map_err(|e| Broken::Harness(format!("SimBlockIo::new_4k: {e}")))?;
    let mut frame = Frame::with_reserve(1 << 20, Tag::Store)
        .map_err(|e| Broken::Harness(format!("Frame::with_reserve: {e}")))?;
    let mut model = Model::new();

    let mut sb = AlternatingSuperblock::open_planted(&mut io, TEST_MAGIC, TEST_VERSION, plant)
        .map_err(|e| Broken::Harness(format!("initial open: {e}")))?;
    let mut wal = RingWal::recover_planted(&mut io, WAL_CFG, WalWatermark::FRESH, System, plant, |_, _| {})
        .map_err(|e| Broken::Harness(format!("initial wal: {e}")))?;
    let mut slab = AppendSlab::open_planted(&mut io, SLAB_CFG, 0, plant)
        .map_err(|e| Broken::Harness(format!("initial slab: {e}")))?;

    for step in steps {
        frame.reset();
        match step {
            Step::WalAppend { len, sync, cut_during } => {
                let seq = wal.next_seq();
                let payload = make_record_bytes(seq ^ sim_seed, len);
                model.record_wal_append(seq, payload.clone());

                if cut_during {
                    io.arm_power_cut(0);
                }
                match wal.append(&mut io, &payload) {
                    Ok(got_seq) => {
                        io.disarm_power_cut();
                        debug_assert_eq!(got_seq, seq);
                        if sync {
                            match io.sync_all() {
                                Ok(()) => {
                                    model.synced_wal_seq = model.synced_wal_seq.max(seq);
                                }
                                Err(err) if matches!(err.kind, BlockKind::PowerLoss) => {
                                    (sb, wal, slab) = verify_and_reopen(&mut io, &mut model, plant, &frame)?;
                                }
                                Err(err) => return Err(Broken::Harness(format!("wal sync: {err}"))),
                            }
                        }
                    }
                    Err(err) if matches!(err.kind, BlockKind::WalFull) => {
                        io.disarm_power_cut();
                    }
                    Err(err) if matches!(err.kind, BlockKind::PowerLoss) => {
                        (sb, wal, slab) = verify_and_reopen(&mut io, &mut model, plant, &frame)?;
                    }
                    Err(err) => return Err(Broken::Harness(format!("wal append: {err}"))),
                }
            }

            Step::SlabAndFlip { len, cut_at } => {
                let mut next_entries = model.current_slab_entries();
                let data = make_record_bytes(model.next_tag ^ 0xCAFE, len);
                let off = match slab.append(&mut io, &data) {
                    Ok(off) => off,
                    Err(err) if matches!(err.kind, BlockKind::Past { .. }) => continue,
                    Err(err) => return Err(Broken::Harness(format!("slab append: {err}"))),
                };
                slab.flush_tail(&mut io)
                    .map_err(|e| Broken::Harness(format!("slab flush_tail: {e}")))?;
                next_entries.push((off, data));

                let next_gen = sb.generation() + 1;
                let tag = model.next_tag;
                model.next_tag += 1;
                let slab_count = crate::int::Cast::<usize, u64>::widen(next_entries.len());
                model.record_gen_attempt(next_gen, next_entries);

                let meta = MetaPayload {
                    watermark: wal.watermark(),
                    slab_cursor: slab.cursor(),
                    slab_count,
                    state_tag: tag,
                };
                let encoded = meta.encode();

                if let Some(ops) = cut_at {
                    io.arm_power_cut(ops);
                }
                match sb.commit_flip(&mut io, 0, &encoded) {
                    Ok(committed) => {
                        io.disarm_power_cut();
                        debug_assert_eq!(committed, next_gen);
                        model.durable_gen = next_gen;
                        model.synced_wal_seq = model.synced_wal_seq.max(wal.next_seq().saturating_sub(1));
                    }
                    Err(err) if matches!(err.kind, BlockKind::PowerLoss) => {
                        (sb, wal, slab) = verify_and_reopen(&mut io, &mut model, plant, &frame)?;
                    }
                    Err(err) => return Err(Broken::Harness(format!("commit_flip: {err}"))),
                }
            }

            Step::CompactAndFlip { cut_at } => {
                if wal.pending_records() == 0 {
                    continue;
                }
                // Compact verified WAL records straight to slab without re-hashing.
                let erased = Erased::new(System);
                let handle = erased.handle();
                let result = with alloc = handle { wal.compact_to_slab(&mut io, &mut slab) };
                let (compacted, next_wm) = match result {
                    Ok(res) => res,
                    Err(err) if matches!(err.kind, BlockKind::Past { .. }) => continue,
                    Err(err) => return Err(Broken::Harness(format!("compact_to_slab: {err}"))),
                };
                let compacted = LinearGuard::new(compacted, move |v| v.drop_with(handle));
                slab.flush_tail(&mut io)
                    .map_err(|e| Broken::Harness(format!("compact flush_tail: {e}")))?;

                let mut next_entries = model.current_slab_entries();
                for entry in compacted.as_slice() {
                    let orig = model.wal_by_seq[usize::try_from(entry.seq).unwrap()].clone();
                    next_entries.push((entry.slab_offset, orig));
                }

                let next_gen = sb.generation() + 1;
                let tag = model.next_tag;
                model.next_tag += 1;
                let slab_count = crate::int::Cast::<usize, u64>::widen(next_entries.len());
                model.record_gen_attempt(next_gen, next_entries);

                let meta = MetaPayload {
                    watermark: next_wm,
                    slab_cursor: slab.cursor(),
                    slab_count,
                    state_tag: tag,
                };
                let encoded = meta.encode();

                if let Some(ops) = cut_at {
                    io.arm_power_cut(ops);
                }
                match sb.commit_flip(&mut io, 0, &encoded) {
                    Ok(committed) => {
                        io.disarm_power_cut();
                        debug_assert_eq!(committed, next_gen);
                        wal.commit_compaction(next_wm)
                            .map_err(|e| Broken::Harness(format!("commit_compaction: {e}")))?;
                        model.durable_gen = next_gen;
                    }
                    Err(err) if matches!(err.kind, BlockKind::PowerLoss) => {
                        (sb, wal, slab) = verify_and_reopen(&mut io, &mut model, plant, &frame)?;
                    }
                    Err(err) => return Err(Broken::Harness(format!("compact commit_flip: {err}"))),
                }
            }

            Step::Crash => {
                io.crash();
                (sb, wal, slab) = verify_and_reopen(&mut io, &mut model, plant, &frame)?;
            }
        }
    }

    // Final power loss + reopen check at the end of every tape.
    io.crash();
    let _ = verify_and_reopen(&mut io, &mut model, plant, &frame)?;
    Ok(())
}

blaze_sim::kind_test! {
    /// The invariant: under arbitrary sequences of WAL appends, slab writes, compactions,
    /// alternating superblock flips, and mid-operation 512-byte-torn power cuts, recovery always
    /// opens a valid superblock, never loses an acknowledged commit or synced WAL record, and
    /// never exposes torn or corrupted slab/WAL bytes.
    simulation fn storage_engine_survives_torn_512b_power_cuts() {
        check(Config::cases(200), |tape: &Tape| run_storage_dst(tape, StoragePlant::None));
    }
}

blaze_sim::kind_test! {
    /// The oracle catches every one of the four planted bugs (`SkipPreFlipSync`,
    /// `BothSlotsInOneStep`, `SkipWalCrc`, `TornSuperblockWrite`).
    simulation fn the_oracle_catches_all_four_storage_plants() {
        controls(Config::cases(250), run_storage_dst);
    }
}

#[test]
fn both_corrupt_superblock_slots_fail_loudly_with_no_head() {
    let mut io = SimBlockIo::new_4k(Blocks(16), 42, System).expect("sim block");
    let mut sb = AlternatingSuperblock::open(&mut io, TEST_MAGIC, TEST_VERSION).expect("fresh open");
    assert!(sb.is_fresh());
    assert_eq!(sb.generation(), 0);

    // Commit gen 1 (LBA 1) and gen 2 (LBA 0) so both slots hold valid superblocks.
    assert_eq!(sb.commit_flip(&mut io, 0, b"gen1").expect("gen1"), 1);
    assert_eq!(sb.commit_flip(&mut io, 0, b"gen2").expect("gen2"), 2);

    // Corrupt slot 0: open MUST fall back to valid slot 1 (gen 1).
    io.corrupt_byte(Lba(0), 100, 0xFF).expect("corrupt slot 0");
    let recovered = AlternatingSuperblock::open(&mut io, TEST_MAGIC, TEST_VERSION).expect("recover gen 1");
    assert_eq!(recovered.generation(), 1);
    assert_eq!(recovered.payload(), b"gen1");

    // Corrupt slot 1 as well: open MUST refuse with `BlockKind::NoHead` (never silent empty!).
    io.corrupt_byte(Lba(1), 100, 0xFF).expect("corrupt slot 1");
    let err = AlternatingSuperblock::open(&mut io, TEST_MAGIC, TEST_VERSION)
        .err()
        .expect("both slots corrupt must fail");
    assert!(matches!(err.kind, BlockKind::NoHead), "expected NoHead, got {err}");

    // Oversized payload is refused cleanly.
    let too_big = vec![0xAAu8; SUPERBLOCK_MAX_PAYLOAD + 1];
    let mut sb_fresh = AlternatingSuperblock::open(&mut SimBlockIo::new_4k(Blocks(4), 1, System).unwrap(), TEST_MAGIC, TEST_VERSION).unwrap();
    let err = sb_fresh.commit_flip(&mut SimBlockIo::new_4k(Blocks(4), 1, System).unwrap(), 0, &too_big).unwrap_err();
    assert!(matches!(err.kind, BlockKind::InvalidArg { .. }));
}

#[test]
fn wal_wrap_around_compaction_and_stale_tail_truncation() {
    // Tight 4-block (16 KiB) WAL ring to force multiple full wrap-arounds.
    let wal_cfg = WalConfig { base_lba: Lba(2), wal_blocks: Blocks(4) };
    let slab_cfg = SlabConfig { base_lba: Lba(6), max_blocks: Blocks(32) };
    let mut io = SimBlockIo::new_4k(Blocks(38), 99, System).expect("sim");
    let mut sb = AlternatingSuperblock::open(&mut io, TEST_MAGIC, TEST_VERSION).expect("sb");
    let mut wal = RingWal::recover(&mut io, wal_cfg, WalWatermark::FRESH, System, |_, _| {}).expect("wal");
    let mut slab = AppendSlab::open(&mut io, slab_cfg, 0).expect("slab");

    let mut all_expected: Vec<(SlabOffset, Vec<u8>)> = Vec::new();
    let mut next_id = 1u64;

    // Run 6 full rounds (~48 KiB total through a 16 KiB ring = 3x wrap-around!).
    for round in 0..6u64 {
        for _ in 0..5 {
            let rec = make_record_bytes(next_id, 1500);
            next_id += 1;
            wal.append(&mut io, &rec).expect("append");
        }
        let erased = Erased::new(System);
        let handle = erased.handle();
        let result = with alloc = handle { wal.compact_to_slab(&mut io, &mut slab) };
        let (compacted, next_wm) = result.expect("compact");
        let compacted = LinearGuard::new(compacted, move |v| v.drop_with(handle));
        assert_eq!(compacted.len(), 5);
        slab.flush_tail(&mut io).expect("flush tail");

        for (i, entry) in compacted.as_slice().iter().enumerate() {
            let id = round * 5 + crate::int::Cast::<usize, u64>::widen(i) + 1;
            all_expected.push((entry.slab_offset, make_record_bytes(id, 1500)));
        }

        let mut wm_payload = [0u8; 32];
        wm_payload[0..24].copy_from_slice(&next_wm.to_le_bytes());
        wm_payload[24..32].copy_from_slice(&slab.cursor().to_le_bytes());
        sb.commit_flip(&mut io, 0, &wm_payload).expect("flip");
        wal.commit_compaction(next_wm).expect("commit compaction");
    }

    // Reopen fresh after 3 full ring wraps: WAL must be empty (0 stale replays) and all 30 slab
    // entries must read back identically.
    let sb2 = AlternatingSuperblock::open(&mut io, TEST_MAGIC, TEST_VERSION).expect("reopen sb");
    let wm2 = WalWatermark::from_le_bytes(&sb2.payload()[0..24].try_into().unwrap());
    let slab_cursor2 = u64::from_le_bytes(sb2.payload()[24..32].try_into().unwrap());
    let mut replayed = 0usize;
    let _wal2 = RingWal::recover(&mut io, wal_cfg, wm2, System, |_, _| {
        replayed += 1;
    })
    .expect("reopen wal");
    assert_eq!(replayed, 0, "stale pre-wrap WAL bytes must never replay");

    let slab2 = AppendSlab::open(&mut io, slab_cfg, slab_cursor2).expect("reopen slab");
    for (off, expected) in &all_expected {
        let mut got = vec![0u8; expected.len()];
        slab2.read_into(&mut io, *off, &mut got).expect("slab read");
        assert_eq!(&got, expected);
    }
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[test]
fn mapped_file_io_preallocate_zero_copy_and_reopen() {
    use std::ffi::CString;

    use super::mapped_file::MappedFileIo;

    let tmp_path = format!(
        "/tmp/blaze-bstd-block-mapped-{}-{}.db",
        std::process::id(),
        7777u32
    );
    let _ = std::fs::remove_file(&tmp_path);
    let cpath = CString::new(tmp_path.as_str()).expect("cstring");
    let sys_path = blaze_sys::Path::new(&cpath);

    let wal_cfg = WalConfig { base_lba: Lba(2), wal_blocks: Blocks(4) };
    let slab_cfg = SlabConfig { base_lba: Lba(6), max_blocks: Blocks(10) };

    let off1;
    let expected1 = make_record_bytes(101, 2048);
    let expected_wal = make_record_bytes(202, 777);

    {
        let mut io = MappedFileIo::open_or_create(sys_path, Blocks(16)).expect("open_or_create");
        assert_eq!(io.total_blocks(), Blocks(16));

        let mut sb = AlternatingSuperblock::open(&mut io, TEST_MAGIC, TEST_VERSION).expect("sb");
        let mut wal = RingWal::recover(&mut io, wal_cfg, WalWatermark::FRESH, System, |_, _| {}).expect("wal");
        let mut slab = AppendSlab::open(&mut io, slab_cfg, 0).expect("slab");

        off1 = slab.append(&mut io, &expected1).expect("slab append");
        slab.flush_tail(&mut io).expect("slab flush");
        let seq = wal.append(&mut io, &expected_wal).expect("wal append");
        assert_eq!(seq, 1);

        let mut payload = [0u8; 32];
        payload[0..24].copy_from_slice(&WalWatermark::FRESH.to_le_bytes());
        payload[24..32].copy_from_slice(&slab.cursor().to_le_bytes());
        assert_eq!(sb.commit_flip(&mut io, 0, &payload).expect("flip"), 1);

        // Zero-copy mmap slice read directly from kernel page cache!
        let mapped = slab.read_mapped(&io, off1, expected1.len()).expect("mapped_slice must be Some");
        assert_eq!(mapped, expected1.as_slice());

        // Grow backing file and verify mapping refreshes cleanly.
        io.grow(Blocks(24)).expect("grow");
        assert_eq!(io.total_blocks(), Blocks(24));
        let mapped_after_grow = slab.read_mapped(&io, off1, expected1.len()).expect("mapped after grow");
        assert_eq!(mapped_after_grow, expected1.as_slice());
    }

    // Reopen fresh from disk and verify superblock + WAL + zero-copy slab + Frame read.
    {
        let mut io = MappedFileIo::open_or_create(sys_path, Blocks(16)).expect("reopen");
        assert_eq!(io.total_blocks(), Blocks(24));

        let sb = AlternatingSuperblock::open(&mut io, TEST_MAGIC, TEST_VERSION).expect("reopen sb");
        assert_eq!(sb.generation(), 1);
        let wm = WalWatermark::from_le_bytes(&sb.payload()[0..24].try_into().unwrap());
        let cursor = u64::from_le_bytes(sb.payload()[24..32].try_into().unwrap());

        let mut replayed = Vec::new();
        let _wal = RingWal::recover(&mut io, wal_cfg, wm, System, |seq, bytes| {
            replayed.push((seq, bytes.to_vec()));
        })
        .expect("reopen wal");
        assert_eq!(replayed.len(), 1);
        assert_eq!(replayed[0].0, 1);
        assert_eq!(replayed[0].1, expected_wal);

        let slab = AppendSlab::open(&mut io, slab_cfg, cursor).expect("reopen slab");
        let mapped = slab.read_mapped(&io, off1, expected1.len()).expect("reopen mapped");
        assert_eq!(mapped, expected1.as_slice());

        let frame = Frame::with_reserve(64 * 1024, Tag::Store).expect("frame");
        let framed = slab.read_in_frame(&mut io, &frame, off1, expected1.len()).expect("read_in_frame");
        assert_eq!(framed, expected1.as_slice());
    }

    let _ = std::fs::remove_file(&tmp_path);
}
