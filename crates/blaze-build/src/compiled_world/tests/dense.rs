use alloc::alloc::Global;

use blaze_ids::ContentId;
use blaze_ids::extent::{ExtentManifestMode, ManifestHeader, ManifestRole, UnifiedExtentManifest};

use crate::compiled_world::{
    AirRow, AsyncShardFlusher, CheckedBodyRow, CompiledWorldBuilder, CrateIdx, DenseShardId,
    FlushError, HeadRow, InRamShardWorld, InsertError, LocalItemIdx, SHARD_TARGET_ITEMS,
    ShardId, ShardPersistSink, ShardPhase, WorldFnId, WorldFormatError,
};
use ShardPhase::{Bodies, Code, Heads, Lower};

#[derive(Default)]
struct Sim {
    writes: Vec<(DenseShardId, ContentId, Vec<u8>)>,
    fail_write: Option<usize>,
    fail_sync: bool,
    syncs: usize,
    durable: usize,
}

impl ShardPersistSink for &mut Sim {
    type Error = &'static str;

    fn write(&mut self, id: DenseShardId, digest: ContentId, bytes: &[u8]) -> Result<(), Self::Error> {
        if self.fail_write == Some(self.writes.len()) {
            // A retry would succeed and mask the original partial-write error.
            self.fail_write = None;
            return Err("write");
        }
        let manifest = match UnifiedExtentManifest::decode(bytes) {
            Ok(manifest) => manifest,
            Err(err) => panic!("invalid shard manifest: {err:?}"),
        };
        assert_eq!(ContentId(manifest.header.root), digest);
        self.writes.push((id, digest, bytes.to_vec()));
        Ok(())
    }

    fn sync(&mut self) -> Result<(), Self::Error> {
        self.syncs += 1;
        if self.fail_sync {
            return Err("sync");
        }
        self.durable = self.writes.len();
        Ok(())
    }
}

const PHASES: [ShardPhase; 4] = [Heads, Bodies, Lower, Code];

#[test]
fn live_world_borrows_function_phases_by_item_ordinal() {
    let mut builder = CompiledWorldBuilder::new_in(Global);
    for i in 0..2 {
        if let Err(err) = builder.push_outline(super::outline(u128::from(i))) {
            panic!("push outline: {err:?}");
        }
        let head = HeadRow { item_id: i, ..HeadRow::default() };
        if let Err(err) = builder.push_head(head, &i.to_le_bytes()) {
            panic!("push head: {err:?}");
        }
    }
    for i in [1, 0] {
        let body = CheckedBodyRow { fn_item: i, ..CheckedBodyRow::default() };
        let id = match builder.push_checked_body(body, b"body", &[], &[], &[], &[]) {
            Ok(id) => id,
            Err(err) => panic!("push body: {err:?}"),
        };
        let air = AirRow { fn_id: id.0, ..AirRow::default() };
        if let Err(err) = builder.push_air(air, b"air", &[]) {
            panic!("push AIR: {err:?}");
        }
    }
    let view = match builder.view() {
        Ok(view) => view,
        Err(err) => panic!("build world view: {err:?}"),
    };
    let mut world = match InRamShardWorld::new_in(&[2], 1, Global) {
        Ok(world) => world,
        Err(err) => panic!("create shard world: {err:?}"),
    };
    let krate = CrateIdx(0);
    for id in [WorldFnId(0), WorldFnId(1)] {
        let Some((item, phases)) = view.function_phases(id) else {
            panic!("missing phases for function {}", id.0);
        };
        assert_eq!(item.0, 1 - id.0);
        for (phase, bytes) in phases {
            assert_eq!(world.insert(krate, item, phase, bytes), Ok(()));
        }
        let Some(emit) = view.fn_emit_view(id) else {
            panic!("missing emit view for function {}", id.0);
        };
        assert!(world.bodies_by_idx(krate, item).is_some_and(|b| core::ptr::eq(b, emit.body_bytes)));
        assert!(world.lower_by_idx(krate, item).is_some_and(|b| core::ptr::eq(b, emit.air_bytes)));
        assert_eq!(world.heads_by_idx(krate, item), Some(&item.0.to_le_bytes()[..]));
        assert_eq!(world.insert(krate, item, Code, b"code"), Ok(()));
    }
    let mut sink = Sim::default();
    let flushed = AsyncShardFlusher::new(world, &mut sink).finish_and_sync();
    assert_eq!(flushed.map(|summary| summary.shards), Ok(1));
}

#[test]
fn interleaved_phase_completion_preserves_wire_bytes_and_borrows() {
    let mut data = Vec::new_in(Global);
    for i in 0..258u32 {
        data.push([
            i.to_le_bytes(),
            (i + 300).to_le_bytes(),
            (i + 600).to_le_bytes(),
            (i + 900).to_le_bytes(),
        ]);
    }
    let mut ordered = Sim::default();
    let mut interleaved = Sim::default();
    for (sink, reverse) in [(&mut ordered, false), (&mut interleaved, true)] {
        let world = match InRamShardWorld::new_in(&[257, 1], 3, Global) {
            Ok(world) => world,
            Err(err) => panic!("create shard world: {err:?}"),
        };
        let mut flush = AsyncShardFlusher::new(world, sink);
        // Stride five is coprime to 258. Each phase visits all items once,
        // with the last phase sealing the single-item second crate first.
        for step in 0usize..258 * 4 {
            let (i, p) = if reverse {
                (257 - (step * 5 % 258), 3 - step / 258)
            } else {
                (step / 4, step % 4)
            };
            let krate = CrateIdx(u32::from(i == 257));
            let Ok(index) = u32::try_from(i % 257) else { panic!("item index overflow") };
            let item = LocalItemIdx(index);
            assert_eq!(flush.insert(krate, item, PHASES[p], &data[i][p]), Ok(()));
            if reverse && step == 258 * 3 {
                assert_eq!(flush.step(), Ok(true));
            }
        }
        for (i, row) in data.iter().enumerate() {
            let k = CrateIdx(u32::from(i == 257));
            let Ok(index) = u32::try_from(i % 257) else { panic!("item index overflow") };
            let n = LocalItemIdx(index);
            let hot = flush.world();
            assert!(hot.heads_by_idx(k, n).is_some_and(|b| core::ptr::eq(b, &row[0][..])));
            assert!(hot.bodies_by_idx(k, n).is_some_and(|b| core::ptr::eq(b, &row[1][..])));
            assert!(hot.lower_by_idx(k, n).is_some_and(|b| core::ptr::eq(b, &row[2][..])));
            assert!(hot.code_by_idx(k, n).is_some_and(|b| core::ptr::eq(b, &row[3][..])));
        }
        assert_eq!(flush.finish_and_sync().map(|summary| summary.shards), Ok(3));
    }
    assert_eq!((ordered.syncs, interleaved.syncs), (1, 1));
    assert_ne!(ordered.writes[0].0, interleaved.writes[0].0);
    interleaved.writes.sort_unstable_by_key(|entry| entry.0);
    assert_eq!(ordered.writes, interleaved.writes);

    let mut warm = match InRamShardWorld::new_in(&[257, 1], 1, Global) {
        Ok(world) => world,
        Err(err) => panic!("create warm world: {err:?}"),
    };
    for (id, digest, bytes) in &ordered.writes {
        assert_eq!(warm.mount(*id, *digest, bytes), Ok(()));
    }
    for (i, row) in data.iter().enumerate() {
        let k = CrateIdx(u32::from(i == 257));
        let Ok(index) = u32::try_from(i % 257) else { panic!("item index overflow") };
        let n = LocalItemIdx(index);
        let shard = if i == 257 { 2 } else { i / SHARD_TARGET_ITEMS };
        let frame = &ordered.writes[shard].2;
        let phases = [
            warm.heads_by_idx(k, n),
            warm.bodies_by_idx(k, n),
            warm.lower_by_idx(k, n),
            warm.code_by_idx(k, n),
        ];
        for (phase, expected) in phases.into_iter().zip(row) {
            let Some(bytes) = phase else { panic!("missing mounted phase for item {i}") };
            assert_eq!(bytes, expected);
            assert!(frame.as_ptr_range().contains(&bytes.as_ptr()));
        }
    }
    assert_eq!(warm.heads_by_idx(CrateIdx(0), LocalItemIdx(257)), None);
    let mut clean = Sim::default();
    let flushed = AsyncShardFlusher::new(warm, &mut clean).finish_and_sync();
    assert_eq!(flushed.map(|summary| summary.shards), Ok(0));
    assert!(clean.writes.is_empty());

    // Reuse both shards of the first crate while replacing only the second.
    let mut mixed = match InRamShardWorld::new_in(&[257, 1], 1, Global) {
        Ok(world) => world,
        Err(err) => panic!("create mixed world: {err:?}"),
    };
    for (id, digest, bytes) in &ordered.writes[..2] {
        assert_eq!(mixed.mount(*id, *digest, bytes), Ok(()));
    }
    let mut changed = Sim::default();
    let mut driver = AsyncShardFlusher::new(mixed, &mut changed);
    for phase in PHASES {
        assert_eq!(driver.insert(CrateIdx(1), LocalItemIdx(0), phase, b"replacement"), Ok(()));
    }
    assert_eq!(driver.world().heads_by_idx(CrateIdx(0), LocalItemIdx(256)), Some(&data[256][0][..]));
    assert_eq!(driver.world().heads_by_idx(CrateIdx(1), LocalItemIdx(0)), Some(&b"replacement"[..]));
    assert_eq!(driver.finish_and_sync().map(|summary| summary.shards), Ok(1));
    assert_eq!(changed.writes[0].0, ordered.writes[2].0);
    assert_ne!(changed.writes[0].1, ordered.writes[2].1);
}

#[test]
fn dense_directory_is_checked_even_under_a_valid_manifest_root() {
    // Independent one-item wire fixture. Recompute the outer root after each
    // mutation so a rejected checksum cannot hide a missing directory check.
    let id = DenseShardId { krate: CrateIdx(1), shard: ShardId(0) };
    let mut contract = b"BZDENS01".to_vec();
    for word in [0u32, 1, 0, 1, 2, 3, 4] {
        contract.extend_from_slice(&word.to_le_bytes());
    }
    contract.extend_from_slice(b"hblc");
    for (len, at, value) in [
        (15, 0, b'B'), // truncated inner header
        (35, 0, b'B'), // truncated offset table
        (40, 0, 0),    // tag
        (40, 8, 1),    // shard ordinal
        (40, 12, 2),   // item count
        (40, 16, 1),   // nonzero start
        (40, 20, 255), // interior offset beyond the payload
        (40, 24, 0),   // descending pair within the payload
        (40, 32, 3),   // trailing payload byte
        (40, 32, 5),   // end past the payload
        (40, 0, b'B'), // intact control
    ] {
        let mut body = contract[..len].to_vec();
        body[at] = value;
        let header = match UnifiedExtentManifest::encode(
            ExtentManifestMode::InlineStream, ManifestRole::StoreBundle, &body, &[],
        ) {
            Ok(header) => header,
            Err(err) => panic!("encode manifest: {err:?}"),
        };
        let root = match ManifestHeader::parse(&header) {
            Ok(parsed) => ContentId(parsed.root),
            Err(err) => panic!("parse manifest: {err:?}"),
        };
        let mut frame = header.to_vec();
        frame.extend_from_slice(&body);
        let mut world = match InRamShardWorld::new_in(&[0, 1], 1, Global) {
            Ok(world) => world,
            Err(err) => panic!("create shard world: {err:?}"),
        };
        if body != contract {
            assert!(matches!(world.mount(id, root, &frame), Err(WorldFormatError::Invalid(_))));
            continue;
        }
        for end in 0..frame.len() {
            assert!(world.mount(id, root, &frame[..end]).is_err());
        }
        let empty = DenseShardId { krate: CrateIdx(0), shard: ShardId(0) };
        assert!(world.mount(empty, root, &frame).is_err());
        assert_eq!(world.mount(id, root, &frame), Ok(()));
        let item = LocalItemIdx(0);
        assert_eq!(world.heads_by_idx(id.krate, item), Some(&b"h"[..]));
        assert_eq!(world.bodies_by_idx(id.krate, item), Some(&b"b"[..]));
        assert_eq!(world.lower_by_idx(id.krate, item), Some(&b"l"[..]));
        assert_eq!(world.code_by_idx(id.krate, item), Some(&b"c"[..]));
        let mut sink = Sim::default();
        let flushed = AsyncShardFlusher::new(world, &mut sink).finish_and_sync();
        assert_eq!(flushed.map(|summary| summary.shards), Ok(0));
    }
}

#[test]
fn queue_pressure_retries_only_the_unpublished_slot() {
    let mut sink = Sim::default();
    let world = match InRamShardWorld::new_in(&[1, 1], 1, Global) {
        Ok(world) => world,
        Err(err) => panic!("create shard world: {err:?}"),
    };
    let mut flush = AsyncShardFlusher::new(world, &mut sink);
    let n = LocalItemIdx(0);
    assert_eq!(flush.insert(CrateIdx(0), LocalItemIdx(1), Heads, b""), Err(InsertError::InvalidIndex));
    for k in [CrateIdx(0), CrateIdx(1)] {
        for phase in [Heads, Bodies, Lower] {
            assert_eq!(flush.insert(k, n, phase, b""), Ok(()));
        }
    }
    assert_eq!(flush.insert(CrateIdx(0), n, Code, b"a"), Ok(()));
    assert_eq!(flush.insert(CrateIdx(0), n, Code, b"c"), Err(InsertError::Occupied));
    assert_eq!(flush.insert(CrateIdx(1), n, Code, b"b"), Err(InsertError::Full));
    assert_eq!(flush.world().code_by_idx(CrateIdx(1), n), None);
    assert_eq!(flush.step(), Ok(true));
    assert_eq!(flush.insert(CrateIdx(1), n, Code, b"b"), Ok(()));
    assert_eq!(flush.finish_and_sync().map(|summary| summary.shards), Ok(2));
    let (id, digest, image) = &sink.writes[0];
    let mut corrupt = image.clone();
    let Some(last) = corrupt.last_mut() else { panic!("empty shard image") };
    *last ^= 1;
    let mut warm = match InRamShardWorld::new_in(&[1], 1, Global) {
        Ok(world) => world,
        Err(err) => panic!("create warm world: {err:?}"),
    };
    assert!(warm.mount(*id, *digest, &corrupt).is_err());
    assert!(warm.mount(*id, *digest, &image[..image.len() - 1]).is_err());
    assert!(warm.mount(*id, sink.writes[1].1, image).is_err());
    assert_eq!(warm.mount(*id, *digest, image), Ok(()));
    assert_eq!(warm.insert(CrateIdx(0), n, Code, b"c"), Err(InsertError::Occupied));
    assert_eq!(warm.heads_by_idx(CrateIdx(0), n), Some(&b""[..]));
    assert_eq!(warm.code_by_idx(CrateIdx(0), n), Some(&b"a"[..]));
    let mut clean = Sim::default();
    let flushed = AsyncShardFlusher::new(warm, &mut clean).finish_and_sync();
    assert_eq!(flushed.map(|summary| summary.shards), Ok(0));
}

#[test]
fn interleaved_writes_wrap_the_ring_and_sync_only_after_the_last_submission() {
    blaze_sim::check(blaze_sim::Config::cases(64), |tape| {
        let capacity = tape.tiny_cap(1usize, 4, "queued shards");
        let mut order = [0u32, 1, 2, 3, 4, 5, 6, 7, 8];
        tape.shuffle(&mut order, "shard completion order");
        let mut sink = Sim::default();
        let world = match InRamShardWorld::new_in(&[1; 9], capacity, Global) {
            Ok(world) => world,
            Err(err) => panic!("create shard world: {err:?}"),
        };
        let mut flush = AsyncShardFlusher::new(world, &mut sink);
        for k in order {
            let mut phases = PHASES;
            tape.shuffle(&mut phases, "phase completion order");
            for phase in phases {
                let item = LocalItemIdx(0);
                let result = flush.insert(CrateIdx(k), item, phase, b"item");
                if result == Err(InsertError::Full) {
                    assert_eq!(flush.world().queue().len(), capacity);
                    assert_eq!(flush.step(), Ok(true));
                    assert_eq!(flush.insert(CrateIdx(k), item, phase, b"item"), Ok(()));
                } else {
                    assert_eq!(result, Ok(()));
                }
            }
            if tape.coin("advance writer") {
                assert_eq!(flush.step(), Ok(true));
            }
        }
        assert_eq!(flush.finish_and_sync().map(|summary| summary.shards), Ok(order.len()));
        assert_eq!(sink.syncs, 1);
        assert_eq!(sink.durable, order.len());
        assert_eq!(sink.writes.len(), order.len());
        for (entry, k) in sink.writes.iter().zip(order) {
            assert_eq!(entry.0.krate, CrateIdx(k));
            assert_eq!(entry.1, sink.writes[0].1);
            assert_eq!(entry.2, sink.writes[0].2);
        }
    });
}

#[test]
fn finish_reports_the_exact_failed_write_even_after_a_background_step() {
    for fault in 0..=3 {
        let mut sink = Sim { fail_write: Some(fault), fail_sync: fault == 0 || fault == 3, ..Sim::default() };
        let world = match InRamShardWorld::new_in(&[1, 1, 1], 3, Global) {
            Ok(world) => world,
            Err(err) => panic!("create shard world: {err:?}"),
        };
        let mut flush = AsyncShardFlusher::new(world, &mut sink);
        for k in 0..3 {
            for phase in PHASES {
                assert_eq!(flush.insert(CrateIdx(k), LocalItemIdx(0), phase, b"item"), Ok(()));
            }
        }
        if fault == 0 {
            assert!(matches!(flush.step(), Err(FlushError::Write(_, "write"))));
            assert!(matches!(flush.step(), Err(FlushError::Write(_, "write"))));
            assert_eq!(flush.insert(CrateIdx(0), LocalItemIdx(0), Code, b""), Err(InsertError::Failed));
        }
        let errors = match flush.finish_and_sync() {
            Err(errors) => errors,
            Ok(summary) => panic!("expected flush failure, got {summary:?}"),
        };
        assert_eq!(sink.syncs, 1);
        assert_eq!(sink.durable, if sink.fail_sync { 0 } else { 2 });
        if fault == 3 {
            assert_eq!(errors.as_slice(), &[FlushError::Sync("sync")]);
            assert_eq!(sink.writes.len(), 3);
        } else {
            let Ok(index) = u32::try_from(fault) else { panic!("crate index overflow") };
            let id = DenseShardId { krate: CrateIdx(index), shard: ShardId(0) };
            assert_eq!(errors[0], FlushError::Write(id, "write"));
            if fault == 0 {
                assert_eq!(&errors[1..], &[FlushError::Sync("sync")]);
            } else {
                assert_eq!(errors.len(), 1);
            }
            assert_eq!(sink.writes.len(), 2);
            assert!(sink.writes.iter().all(|entry| entry.0 != id));
        }
    }
    let mut sink = Sim::default();
    let world = match InRamShardWorld::new_in(&[1], 1, Global) {
        Ok(world) => world,
        Err(err) => panic!("create shard world: {err:?}"),
    };
    let mut flush = AsyncShardFlusher::new(world, &mut sink);
    assert_eq!(flush.insert(CrateIdx(0), LocalItemIdx(0), Heads, b"head"), Ok(()));
    let errors = match flush.finish_and_sync() {
        Err(errors) => errors,
        Ok(summary) => panic!("expected incomplete flush, got {summary:?}"),
    };
    assert_eq!(errors.as_slice(), &[FlushError::Incomplete(1)]);
}
