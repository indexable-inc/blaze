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
        let manifest = UnifiedExtentManifest::decode(bytes).unwrap();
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
        builder.push_outline(super::outline(u128::from(i))).unwrap();
        builder.push_head(HeadRow { item_id: i, ..HeadRow::default() }, &i.to_le_bytes()).unwrap();
    }
    for i in [1, 0] {
        let body = CheckedBodyRow { fn_item: i, ..CheckedBodyRow::default() };
        let id = builder.push_checked_body(body, b"body", &[], &[], &[], &[]).unwrap();
        builder.push_air(AirRow { fn_id: id.0, ..AirRow::default() }, b"air", &[]).unwrap();
    }
    let view = builder.view().unwrap();
    let mut world = InRamShardWorld::new_in(&[2], 1, Global).unwrap();
    let krate = CrateIdx(0);
    for id in [WorldFnId(0), WorldFnId(1)] {
        let (item, phases) = view.function_phases(id).unwrap();
        assert_eq!(item.0, 1 - id.0);
        for (phase, bytes) in phases {
            world.insert(krate, item, phase, bytes).unwrap();
        }
        let emit = view.fn_emit_view(id).unwrap();
        assert!(core::ptr::eq(world.bodies_by_idx(krate, item).unwrap(), emit.body_bytes));
        assert!(core::ptr::eq(world.lower_by_idx(krate, item).unwrap(), emit.air_bytes));
        assert_eq!(world.heads_by_idx(krate, item).unwrap(), item.0.to_le_bytes());
        world.insert(krate, item, Code, b"code").unwrap();
    }
    let mut sink = Sim::default();
    assert_eq!(AsyncShardFlusher::new(world, &mut sink).finish_and_sync().unwrap().shards, 1);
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
        let world = InRamShardWorld::new_in(&[257, 1], 3, Global).unwrap();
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
            let item = LocalItemIdx(u32::try_from(i % 257).unwrap());
            flush.insert(krate, item, PHASES[p], &data[i][p]).unwrap();
            if reverse && step == 258 * 3 {
                assert!(flush.step().unwrap());
            }
        }
        for (i, row) in data.iter().enumerate() {
            let k = CrateIdx(u32::from(i == 257));
            let n = LocalItemIdx(u32::try_from(i % 257).unwrap());
            let hot = flush.world();
            assert!(core::ptr::eq(hot.heads_by_idx(k, n).unwrap(), &row[0][..]));
            assert!(core::ptr::eq(hot.bodies_by_idx(k, n).unwrap(), &row[1][..]));
            assert!(core::ptr::eq(hot.lower_by_idx(k, n).unwrap(), &row[2][..]));
            assert!(core::ptr::eq(hot.code_by_idx(k, n).unwrap(), &row[3][..]));
        }
        assert_eq!(flush.finish_and_sync().unwrap().shards, 3);
    }
    assert_eq!((ordered.syncs, interleaved.syncs), (1, 1));
    assert_ne!(ordered.writes[0].0, interleaved.writes[0].0);
    interleaved.writes.sort_unstable_by_key(|entry| entry.0);
    assert_eq!(ordered.writes, interleaved.writes);

    let mut warm = InRamShardWorld::new_in(&[257, 1], 1, Global).unwrap();
    for (id, digest, bytes) in &ordered.writes {
        warm.mount(*id, *digest, bytes).unwrap();
    }
    for (i, row) in data.iter().enumerate() {
        let k = CrateIdx(u32::from(i == 257));
        let n = LocalItemIdx(u32::try_from(i % 257).unwrap());
        let shard = if i == 257 { 2 } else { i / SHARD_TARGET_ITEMS };
        let frame = &ordered.writes[shard].2;
        let phases = [
            warm.heads_by_idx(k, n),
            warm.bodies_by_idx(k, n),
            warm.lower_by_idx(k, n),
            warm.code_by_idx(k, n),
        ];
        for (phase, expected) in phases.into_iter().zip(row) {
            let bytes = phase.unwrap();
            assert_eq!(bytes, expected);
            assert!(frame.as_ptr_range().contains(&bytes.as_ptr()));
        }
    }
    assert_eq!(warm.heads_by_idx(CrateIdx(0), LocalItemIdx(257)), None);
    let mut clean = Sim::default();
    assert_eq!(AsyncShardFlusher::new(warm, &mut clean).finish_and_sync().unwrap().shards, 0);
    assert!(clean.writes.is_empty());

    // Reuse both shards of the first crate while replacing only the second.
    let mut mixed = InRamShardWorld::new_in(&[257, 1], 1, Global).unwrap();
    for (id, digest, bytes) in &ordered.writes[..2] {
        mixed.mount(*id, *digest, bytes).unwrap();
    }
    let mut changed = Sim::default();
    let mut driver = AsyncShardFlusher::new(mixed, &mut changed);
    for phase in PHASES {
        driver.insert(CrateIdx(1), LocalItemIdx(0), phase, b"replacement").unwrap();
    }
    assert_eq!(driver.world().heads_by_idx(CrateIdx(0), LocalItemIdx(256)).unwrap(), data[256][0]);
    assert_eq!(driver.world().heads_by_idx(CrateIdx(1), LocalItemIdx(0)).unwrap(), b"replacement");
    assert_eq!(driver.finish_and_sync().unwrap().shards, 1);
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
        let header = UnifiedExtentManifest::encode(
            ExtentManifestMode::InlineStream, ManifestRole::StoreBundle, &body, &[],
        ).unwrap();
        let root = ContentId(ManifestHeader::parse(&header).unwrap().root);
        let mut frame = header.to_vec();
        frame.extend_from_slice(&body);
        let mut world = InRamShardWorld::new_in(&[0, 1], 1, Global).unwrap();
        if body != contract {
            assert!(matches!(world.mount(id, root, &frame), Err(WorldFormatError::Invalid(_))));
            continue;
        }
        for end in 0..frame.len() {
            assert!(world.mount(id, root, &frame[..end]).is_err());
        }
        let empty = DenseShardId { krate: CrateIdx(0), shard: ShardId(0) };
        assert!(world.mount(empty, root, &frame).is_err());
        world.mount(id, root, &frame).unwrap();
        let item = LocalItemIdx(0);
        assert_eq!(world.heads_by_idx(id.krate, item).unwrap(), b"h");
        assert_eq!(world.bodies_by_idx(id.krate, item).unwrap(), b"b");
        assert_eq!(world.lower_by_idx(id.krate, item).unwrap(), b"l");
        assert_eq!(world.code_by_idx(id.krate, item).unwrap(), b"c");
        let mut sink = Sim::default();
        assert_eq!(AsyncShardFlusher::new(world, &mut sink).finish_and_sync().unwrap().shards, 0);
    }
}

#[test]
fn queue_pressure_retries_only_the_unpublished_slot() {
    let mut sink = Sim::default();
    let world = InRamShardWorld::new_in(&[1, 1], 1, Global).unwrap();
    let mut flush = AsyncShardFlusher::new(world, &mut sink);
    let n = LocalItemIdx(0);
    assert_eq!(flush.insert(CrateIdx(0), LocalItemIdx(1), Heads, b""), Err(InsertError::InvalidIndex));
    for k in [CrateIdx(0), CrateIdx(1)] {
        for phase in [Heads, Bodies, Lower] {
            flush.insert(k, n, phase, b"").unwrap();
        }
    }
    flush.insert(CrateIdx(0), n, Code, b"a").unwrap();
    assert_eq!(flush.insert(CrateIdx(0), n, Code, b"c"), Err(InsertError::Occupied));
    assert_eq!(flush.insert(CrateIdx(1), n, Code, b"b"), Err(InsertError::Full));
    assert_eq!(flush.world().code_by_idx(CrateIdx(1), n), None);
    assert!(flush.step().unwrap());
    flush.insert(CrateIdx(1), n, Code, b"b").unwrap();
    assert_eq!(flush.finish_and_sync().unwrap().shards, 2);
    let (id, digest, image) = &sink.writes[0];
    let mut corrupt = image.clone();
    *corrupt.last_mut().unwrap() ^= 1;
    let mut warm = InRamShardWorld::new_in(&[1], 1, Global).unwrap();
    assert!(warm.mount(*id, *digest, &corrupt).is_err());
    assert!(warm.mount(*id, *digest, &image[..image.len() - 1]).is_err());
    assert!(warm.mount(*id, sink.writes[1].1, image).is_err());
    warm.mount(*id, *digest, image).unwrap();
    assert_eq!(warm.insert(CrateIdx(0), n, Code, b"c"), Err(InsertError::Occupied));
    assert_eq!(warm.heads_by_idx(CrateIdx(0), n), Some(&b""[..]));
    assert_eq!(warm.code_by_idx(CrateIdx(0), n), Some(&b"a"[..]));
    let mut clean = Sim::default();
    assert_eq!(AsyncShardFlusher::new(warm, &mut clean).finish_and_sync().unwrap().shards, 0);
}

#[test]
fn interleaved_writes_wrap_the_ring_and_sync_only_after_the_last_submission() {
    blaze_sim::check(blaze_sim::Config::cases(64), |tape| {
        let capacity = tape.tiny_cap(1usize, 4, "queued shards");
        let mut order = [0u32, 1, 2, 3, 4, 5, 6, 7, 8];
        tape.shuffle(&mut order, "shard completion order");
        let mut sink = Sim::default();
        let world = InRamShardWorld::new_in(&[1; 9], capacity, Global).unwrap();
        let mut flush = AsyncShardFlusher::new(world, &mut sink);
        for k in order {
            let mut phases = PHASES;
            tape.shuffle(&mut phases, "phase completion order");
            for phase in phases {
                let item = LocalItemIdx(0);
                let result = flush.insert(CrateIdx(k), item, phase, b"item");
                if result == Err(InsertError::Full) {
                    assert_eq!(flush.world().queue().len(), capacity);
                    assert!(flush.step().unwrap());
                    flush.insert(CrateIdx(k), item, phase, b"item").unwrap();
                } else {
                    result.unwrap();
                }
            }
            if tape.coin("advance writer") {
                assert!(flush.step().unwrap());
            }
        }
        assert_eq!(flush.finish_and_sync().unwrap().shards, order.len());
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
        let world = InRamShardWorld::new_in(&[1, 1, 1], 3, Global).unwrap();
        let mut flush = AsyncShardFlusher::new(world, &mut sink);
        for k in 0..3 {
            for phase in PHASES {
                flush.insert(CrateIdx(k), LocalItemIdx(0), phase, b"item").unwrap();
            }
        }
        if fault == 0 {
            assert!(matches!(flush.step(), Err(FlushError::Write(_, "write"))));
            assert!(matches!(flush.step(), Err(FlushError::Write(_, "write"))));
            assert_eq!(flush.insert(CrateIdx(0), LocalItemIdx(0), Code, b""), Err(InsertError::Failed));
        }
        let errors = flush.finish_and_sync().unwrap_err();
        assert_eq!(sink.syncs, 1);
        assert_eq!(sink.durable, if sink.fail_sync { 0 } else { 2 });
        if fault == 3 {
            assert_eq!(errors.as_slice(), &[FlushError::Sync("sync")]);
            assert_eq!(sink.writes.len(), 3);
        } else {
            let id = DenseShardId { krate: CrateIdx(u32::try_from(fault).unwrap()), shard: ShardId(0) };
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
    let world = InRamShardWorld::new_in(&[1], 1, Global).unwrap();
    let mut flush = AsyncShardFlusher::new(world, &mut sink);
    flush.insert(CrateIdx(0), LocalItemIdx(0), Heads, b"head").unwrap();
    assert_eq!(flush.finish_and_sync().unwrap_err().as_slice(), &[FlushError::Incomplete(1)]);
}
