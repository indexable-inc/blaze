//! The command's store on the plain store, on blaze-core's simulation (rules 43 and 64): each
//! property has an oracle and, where this module adds the property, a planted bug it catches.
//! The plain store's own durability (torn segments, the flip, compaction's grace, the lazy open)
//! and `Lent`'s address promise are proven by blaze-cas (plain/tests.rs, plain/lazy_tests.rs,
//! plain/lent_tests.rs); these prove what this module adds on `Driven<Sim>`: records read in
//! place and reached by the next process through the commit after the answer, two values
//! refused, a crash that loses a command's records but never serves other bytes, and a pin
//! that keeps a running program's records through compaction past the cap.
//! The oracle is the model `value(n)` under `key(n)` (rule 8), never another store's answer.

use core::{cell::RefCell, time::Duration};

use blaze_cas::Key as CasKey;
use blaze_cas::plain::{Lent, LentError, Serial, Settings, record_crc};
use blaze_core::{Boot, Completion, Done, Driver, Effect, FileName, NoBoot, Tag, wait::Deadline};
use blaze_core::sim::{Faults, Sim};
use blaze_drive::Key;
use blaze_ids::ContentId;
use blaze_keyed::{kind::ReservedTag, store::{StoreError, StoreFile}};
use blaze_own::Share;
use blaze_sim::{Broken, Config as SimConfig, Point, Tape};
use blaze_sim::storage::{StorageFault, StorageFaultPoint, StorageFaultState, StorageFaultSwarm, StorageFaultTarget, TearGranularity};
use std::alloc::Global;

use super::{COMMIT_BYTES, Facts, PlaceError, PlacePlant, PlainPlace, StoreAlloc, after_answer, config, open, test_cx};

/// Why these tests drop an error on purpose ([`bstd::error::ignored`]).
#[derive(Clone, Copy)]
enum TestIgnore {
    /// The test made the refusal to read its printed line: the line is asserted and printed,
    /// and the refusal has no other use.
    LineAsserted,
    /// The test injected ENOSPC and verified the commit refused.
    NoSpace,
    /// A simulation oracle check observed an unexpected store error and returned a typed `Broken::Oracle`.
    OracleMismatch,
}

impl bstd::error::Why for TestIgnore {
    fn id(self) -> &'static str {
        match self {
            TestIgnore::LineAsserted => "line-asserted: the test built the refusal to assert its printed line, which it did; the refusal has no other use",
            TestIgnore::NoSpace => "no-space: the test verified that the injected space exhaustion refused the commit",
            TestIgnore::OracleMismatch => "oracle-mismatch: the simulation oracle converted an unexpected store error into its typed Broken::Oracle refusal",
        }
    }
}

fn key(n: u32) -> Key {
    Key(ContentId::of("plain place test key", &n.to_le_bytes()))
}

/// Record `n`'s one value (rule 21): 1 to 300 bytes, some ending inside a block.
fn value(n: u32) -> Vec<u8> {
    (0..1 + (bstd::int::idx(n) * 37) % 300).map(|i| bstd::int::idx(n).wrapping_mul(131).wrapping_add(i).to_le_bytes()[0]).collect()
}

/// Process `n` of the first boot over `sim`, with the store's cap at `cap_bytes`.
fn process(sim: Sim, n: u64, cap_bytes: u64) -> Lent<Sim, StoreAlloc> {
    process_in_boot(sim, n, cap_bytes, 1)
}

/// Process `n` of boot `boot` over `sim`. A `Sim::crash` is a power cut, so the process after
/// it is of the next boot: the boot fact is the driver's, and a machine that lost power boots
/// again (blaze-cas plain/tests.rs takes `boot + 1` after each crash). Opened in the same boot,
/// the store takes its own segments as proved by their rows (no byte read) and a torn one is
/// `StoreError::Changed` (something outside blaze changed it), not a loss.
fn process_in_boot(sim: Sim, n: u64, cap_bytes: u64, boot: u64) -> Lent<Sim, StoreAlloc> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut cfg = config(FileName::new("store").expect("a name"), &Settings::default(), Facts { boot: Some(boot), nonce: 9000 + n }, alloc);
    cfg.cap_bytes = cap_bytes;
    open(sim, cfg, alloc).expect("the store opens")
}

fn back(lent: Lent<Sim, StoreAlloc>) -> Sim {
    lent.into_store().into_driver()
}

/// What `place` holds under `n`: the bytes, copied for the oracle.
fn read(place: &PlainPlace<'_, Sim>, n: u32) -> Option<Vec<u8>> {
    place.get(key(n)).expect("a get with no failure").map(|held| held.bytes.to_vec())
}

/// A command's records are read in place from its arena before the commit, reach the next
/// process through the commit after the answer, and are read there in place from a segment;
/// other bytes under a committed key are refused by name (rule 21).
#[test]
fn records_are_read_in_place_and_reach_the_next_process_by_the_commit_after_the_answer() {
    let lent = process(Sim::new(1, Faults::default()), 1, u64::MAX);
    let mut place = PlainPlace::new(&lent, false);
    for n in 0..100 {
        place.put(key(n), false, &value(n)).expect("a put");
        assert_eq!(read(&place, n), Some(value(n)), "record {n} from the arena");
    }
    drop(place);
    let first = after_answer(&test_cx(), &lent, 0).expect("the commit after the answer");
    assert_eq!(first.segments_written, 1);
    let lent = process(back(lent), 2, u64::MAX);
    let mut place = PlainPlace::new(&lent, false);
    for n in 0..100 {
        assert_eq!(read(&place, n), Some(value(n)), "record {n} in the next process");
    }
    let counts = place.counts();
    assert_eq!((counts.lent.from_segments, counts.lent.from_puts), (100, 0), "{counts:?}");
    assert_eq!(read(&place, 5000), None);
    match place.put(key(7), false, &value(8)) {
        Err(PlaceError::Lent(LentError::TwoValues { .. })) => {}
        other => panic!("other bytes under a committed key were not refused: {other:?}"),
    }
    place.put(key(7), false, &value(7)).expect("equal bytes under a held key are left as they are");
    println!("plain place: 100 records read in place from the arena, then from a segment in the next process; two values refused");
}

#[test]
fn active_form_reopens_a_delta_chain_and_is_excluded_from_cleanup() {
    use super::{STORE_DIR, forms};
    use crate::store::{Home, HomeRoot};
    use blaze_cas::plain::PlaceName;
    use bstd::fs::{Content, Durable};
    use bstd::io::{Io, Limits, SimWorld};
    use bstd::mem::{Bytes, TASK_FRAME};
    use bstd::path::Path;

    let io = Io::simulated(SimWorld::new(84, Limits::USUAL));
    let cx = io.cx(bstd::test::BUDGET, TASK_FRAME).expect("context");
    let fs = io.need_fs().expect("files");
    let home = Home::of(&cx, &fs, Some(HomeRoot::UserHome("/h"))).expect("home");
    let alloc = blaze_own::testing::heap().alloc();
    let open = |nonce| home.open_store(&Settings::default(), Facts { boot: Some(1), nonce }, alloc).expect("open");
    assert_eq!(PlaceName::THIS.as_str(), "f8s4");
    for n in 1..=3u32 {
        let lent = open(u64::from(n));
        PlainPlace::new(&lent, false).put(key(n), false, &value(n)).expect("put");
        after_answer(&cx, &lent, 0).expect("commit");
        let head = lent.head_identity_on_disk().expect("read head").expect("committed head");
        assert_eq!(head.generation, u64::from(n));
        if n > 1 {
            let name = blaze_own::text::format(cx.frame(), core::format_args!("{STORE_DIR}/manifests-{:016x}", head.log));
            let path = Path::new(name.as_str()).expect("log path");
            let mut log = Bytes::new_in(cx.frame(), "manifest log");
            home.dir().read_all(&cx, &path, &mut log).expect("read log");
            let at = usize::try_from(head.manifest_at).expect("log offset");
            assert_eq!(&log.as_slice()[at..at + 4], b"BLPD");
        }
    }
    let reader = home.dir().read_only();
    let active = Path::new(STORE_DIR).expect("active store path");
    let entries = reader.entries_confined(&cx, &active).expect("list store").expect("active store");
    let index = entries.find("head").expect("head file");
    let head = crate::store_usage::inspect_store_head(&cx, &reader, &entries, index).expect("inspect delta chain");
    assert!(!head.recovered);
    let summary = head.committed.expect("committed manifest");
    assert_eq!(summary.generation, 3);
    assert!(summary.active_segments().next().is_some());

    {
        let lent = open(4);
        let place = PlainPlace::new(&lent, false);
        for n in 1..=3 {
            assert_eq!(place.get(key(n)).expect("get").expect("replayed record").bytes, value(n).as_slice());
        }
    }

    // Cut the last byte of generation three's slot. Generation two is itself
    // a delta, so accepting the surviving slot also requires replaying its log.
    let path = entries.path(index).expect("head path");
    let mut bytes = Bytes::new_in(cx.frame(), "test head");
    reader.read_all(&cx, &path, &mut bytes).expect("read whole head");
    let cut = &bytes.as_slice()[..blaze_cas::plain::HEAD_LEN - 1];
    home.dir().publish(&cx, &path, Content::bytes(cut), Durable::No).expect("cut newest slot");
    let entries = reader.entries_confined(&cx, &active).expect("list store").expect("active store");
    let index = entries.find("head").expect("cut head file");
    let head = crate::store_usage::inspect_store_head(&cx, &reader, &entries, index).expect("recover delta chain");
    assert!(head.recovered);
    assert_eq!(head.committed.expect("surviving manifest").generation, 2);

    let root = forms::root().expect("store root");
    let old = root.join(&Path::new("f7s4").expect("previous form"));
    home.dir().make_dir(&cx, &old, Durable::No).expect("other store");
    let others = forms::list(&cx, home.dir(), &root).expect("list other forms");
    assert_eq!(others.len(), 1);
    let forms::FormKind::Folder(name) = others.iter().next().expect("previous form").kind else {
        panic!("unexpected legacy store");
    };
    assert_eq!(name.as_str(), "f7s4");
}

/// A refused put names the record (rule 19): its kind and subject as the drive prints names,
/// each side's form, the first field the two differ in and, for a payload, its first differing
/// byte; a read list that differs names its first differing read. Prints
/// `plain place: a refused put names CrateScope(020202020202): payload at byte 2, reads at UnitGraph(050505050505)`.
#[test]
fn a_refused_put_names_its_record_and_where_the_two_differ() -> Result<(), blaze_drive::record::EncodeError> {
    use crate::store::{Clash, Form};
    use blaze_drive::record::write_plain;
    use blaze_keyed::store::{Holder, TwoValues};
    use blaze_drive::{Kind, Name};
    let frame = bstd::mem::Frame::with_reserve(1 << 16, bstd::mem::Tag::Other).expect("the test's frame");
    let erased = blaze_own::Erased::new(&frame);
    let alloc = erased.handle();
    let name = Name::new(Kind::CrateScope, ContentId([2; 32]));
    let graph = Name::new(Kind::UnitGraph, ContentId([5; 32]));
    let held = write_plain(name, ContentId([6; 32]), ContentId([7; 32]), &[], &[1, 2, 3, 4], alloc);
    let other = write_plain(name, ContentId([6; 32]), ContentId([7; 32]), &[], &[1, 2, 9, 4], alloc);
    let held = held.try_as_slice()?;
    let other = other.try_as_slice()?;
    let lent = process(Sim::new(3, Faults::default()), 1, u64::MAX);
    let mut place = PlainPlace::new(&lent, false);
    for step in ["first put", "equal bytes under a held key"] {
        if let Err(error) = place.put(key(1), false, held) {
            panic!("{step}: {error}");
        }
    }
    let refused = match place.put(key(1), false, other) {
        Err(PlaceError::Lent(refused @ LentError::TwoValues { two: TwoValues { held: Holder::ThisProcess, differs_at: Some(_), .. }, .. })) => refused,
        put => panic!("other bytes under an own key were not refused with both sides: {put:?}"),
    };
    let kept = place.get(key(1)).expect("a get").map(|held| held.bytes);
    let clash = Clash::of(kept, other);
    assert_eq!((clash.name, clash.held, clash.put, clash.field, clash.payload_at), (Some(name), Form::Whole, Form::Whole, "payload", Some(2)), "{clash}");
    let shown = clash.to_string();
    assert!(shown.starts_with(&std::format!("{name}")) && shown.contains("first differing in payload at payload byte 2"), "{shown}");
    // The command's printed line: the record by kind, subject and crate, both sizes, which side
    // is held, the first differing byte of the whole record, the rule and what to run.
    let mut labelled = Clash::of(kept, other);
    labelled.label = Some({
        let mut label = blaze_own::String::new_in(Global);
        label.push_str("crate hello_world");
        label
    });
    let labelled = |clash: &mut Clash| {
        let mut label = blaze_own::String::new_in(Global);
        label.push_str("crate hello_world");
        clash.label = Some(label);
    };
    let Some(at) = blaze_cas::plain::first_difference(held, other) else { panic!("the two records must differ") };
    let says = |refused: LentError, kept: Option<&[u8]>, side: &str, go_on: &str| {
        let mut clash = Clash::of(kept, other);
        labelled(&mut clash);
        let failure = crate::store::StoreFailure::TwoValues { key: key(1), lent: refused, clash };
        let line = failure.to_string();
        bstd::error::ignored(failure, TestIgnore::LineAsserted);
        for words in [
            std::format!("two values under one key {}: the record of {name} (crate hello_world) made now ({} bytes)", key(1), other.len()),
            std::format!("differs from the one the store holds ({} bytes, {side}), first at byte {at}", held.len()),
            "first differing in payload at payload byte 2".into(),
            "(rule 21: its key misses an input of its value). This is a bug in blaze: please report this line.".into(),
            go_on.into(),
        ] {
            assert!(line.contains(words.as_str()), "the refusal does not say {words:?}:\n{line}");
        }
        line
    };
    let own = says(refused, kept, "put earlier by this command", "so `blaze clean --store` does not get past it");
    println!("plain place: {own}");
    // Against a committed record (an earlier command's) the line says what to run.
    drop(place);
    after_answer(&test_cx(), &lent, 0).expect("the commit after the answer");
    let lent = process(back(lent), 2, u64::MAX);
    let mut place = PlainPlace::new(&lent, false);
    let refused = match place.put(key(1), false, other) {
        Err(PlaceError::Lent(refused @ LentError::TwoValues { two: TwoValues { held: Holder::Committed, differs_at: Some(_), .. }, .. })) => refused,
        put => panic!("other bytes under a committed key were not refused with both sides: {put:?}"),
    };
    let kept = place.get(key(1)).expect("a get").map(|held| held.bytes);
    let committed = says(refused, kept, "committed", "To go on: `blaze clean --store`, then run the command again.");
    println!("plain place: {committed}");
    // Two reads lists under one key: the first read apart is named.
    let a = write_plain(name, ContentId([6; 32]), ContentId([7; 32]), &[(graph, ContentId([8; 32]))], &[], alloc);
    let b = write_plain(name, ContentId([6; 32]), ContentId([7; 32]), &[], &[], alloc);
    let reads = Clash::of(Some(a.try_as_slice()?), b.try_as_slice()?);
    assert_eq!((reads.field, reads.names), ("reads", Some((Some(graph), None))), "{reads}");
    println!("plain place: a refused put names {name}: payload at byte 2, reads at {graph}");
    Ok(())
}

/// A crash at any point of a run of commands (the simulation's crash tears unsynced writes):
/// every key the next process holds has its own value, never other bytes. Many seeds.
#[test]
fn a_crash_loses_a_commands_records_but_never_serves_other_bytes() {
    let mut lost_some = false;
    for seed in 0..32u64 {
        let mut sim = Sim::new(100 + seed, Faults::default());
        for cmd in 0..4u32 {
            let lent = process(sim, u64::from(cmd) + 1, u64::MAX);
            let mut place = PlainPlace::new(&lent, false);
            for n in cmd * 20..cmd * 20 + 20 {
                place.put(key(n), false, &value(n)).expect("a put");
            }
            // The seed decides whether this command reached its commit.
            drop(place);
            if (seed >> cmd) & 1 == 1 {
                after_answer(&test_cx(), &lent, 1).expect("the commit after the answer");
            }
            sim = back(lent);
        }
        sim.crash();
        let lent = process_in_boot(sim, 99, u64::MAX, 2);
        let place = PlainPlace::new(&lent, false);
        for n in 0..80 {
            match read(&place, n) {
                Some(bytes) => assert_eq!(bytes, value(n), "seed {seed}: record {n} served other bytes after a crash"),
                None => lost_some = true,
            }
        }
    }
    assert!(lost_some, "no seed lost a record: the crash was not exercised");
    println!("plain place: 32 seeds crashed; every record held had its own bytes");
}

/// A pin keeps a running program's records through cleanup past the cap: records no root names
/// are swept (shown, so the sweep ran), every pinned one stays. Each process folds one slice
/// into its commit after the answer; two processes, so a store that keeps a command's records by
/// its lease until that commit (`Liveness::Reached`) sweeps them at the second. The planted pin
/// that does nothing is caught by the same oracle.
fn pinned_after_compaction(plant: PlacePlant) -> (Vec<u32>, usize) {
    // Past the whole store's bytes (about 30 KiB here), never past one commit's.
    const CAP: u64 = 16 << 10;
    let lent = process(Sim::new(7, Faults::default()), 1, CAP);
    let mut place = PlainPlace::planted(&lent, false, plant);
    // The first commit: pinned 0..20, unpinned 100..120.
    for n in (0..20).chain(100..120) {
        place.put(key(n), false, &value(n)).expect("a put");
    }
    let pinned: Vec<Key> = (0..20).map(key).collect();
    place.pin("program", &pinned).expect("a pin");
    place.commit().expect("the first commit");
    // More generations than the compaction's window, each a commit of its own.
    for round in 0..20u32 {
        for n in 1000 + round * 4..1004 + round * 4 {
            place.put(key(n), false, &value(n)).expect("a put");
        }
        place.commit().expect("a later commit");
    }
    drop(place);
    after_answer(&test_cx(), &lent, 1).expect("the first process's commit after the answer");
    let lent = process(back(lent), 2, CAP);
    after_answer(&test_cx(), &lent, 1).expect("the second process's slice past the cap");
    let lent = process(back(lent), 3, CAP);
    let place = PlainPlace::new(&lent, false);
    let missing: Vec<u32> = (0..20).filter(|n| read(&place, *n) != Some(value(*n))).collect();
    let pruned = (100..120).chain(1000..1080).filter(|n| read(&place, *n).is_none()).count();
    (missing, pruned)
}

#[test]
fn a_pin_keeps_a_programs_records_through_compaction_past_the_cap() {
    let (missing, pruned) = pinned_after_compaction(PlacePlant::None);
    assert!(pruned > 0, "nothing unpinned was pruned: the compaction past the cap did not run");
    assert!(missing.is_empty(), "pinned records lost to compaction: {missing:?}");
    println!("plain place: compaction past the cap pruned {pruned} unpinned records and kept all 20 pinned");
    let (missing, _) = pinned_after_compaction(PlacePlant::ForgetsPin);
    assert!(!missing.is_empty(), "the planted pin that does nothing went unseen");
    println!("plain place, planted ForgetsPin: caught ({} pinned records lost)", missing.len());
}

/// Lets the test inject a disk fault while the writer still owns its staged roots.
struct FlushDisk<'a> {
    disk: &'a RefCell<Sim>,
    trace: Option<&'a RefCell<CoalescedTrace>>,
}

impl Driver for FlushDisk<'_> {
    fn submit(&mut self, effects: &mut Vec<Effect>) {
        if let Some(trace) = self.trace {
            let mut trace = trace.borrow_mut();
            if trace.interrupted || effects.iter().any(|effect| trace.cut.is_some_and(|cut| cut.before(effect))) {
                trace.interrupted = true;
                // The power cut takes these requests and the writer's process. With no I/O
                // left in flight, Driven reports the unfinished commit to the test harness.
                effects.clear();
                return;
            }
            if let Some(at) = effects.iter().position(|effect| trace.cut.is_some_and(|cut| cut.after_first(effect))) {
                // Staged barriers are submitted together. Let exactly one reach Sim; the
                // cut happens when it completes, before any sibling barrier can complete.
                let effect = effects.remove(at);
                effects.clear();
                trace.partial_tag = Some(effect.tag());
                effects.push(effect);
            }
            for effect in effects.iter_mut() {
                if trace.skip_staged_barrier && trace.unordered_staged.is_none()
                    && let Effect::Barrier { file, tag } = effect
                    && file.as_str().starts_with(STAGE_PREFIX)
                {
                    trace.unordered_staged = Some(file.share());
                    trace.skipped_barrier_tag = Some(*tag);
                    // Plant the missing ordering on one staged inode only. WriteBack
                    // leaves its bytes unordered in Sim; the arena-tail barrier is real.
                    *effect = Effect::WriteBack { file: file.share(), tag: *tag };
                }
                trace.observe(effect);
            }
        }
        self.disk.borrow_mut().submit(effects);
    }

    fn poll(&mut self, out: &mut Vec<Completion>, until: Deadline) -> usize {
        let before = out.len();
        self.disk.borrow_mut().poll(out, until);
        if let Some(trace) = self.trace {
            let mut trace = trace.borrow_mut();
            for completion in &mut out[before..] {
                if trace.skipped_barrier_tag == Some(completion.tag) && matches!(completion.done, Done::WrittenBack) {
                    // Lie only to the writer, never to Sim's crash/barrier model.
                    completion.done = Done::Ordered;
                    trace.skipped_barrier_completed = true;
                }
                if trace.partial_tag == Some(completion.tag) && matches!(completion.done, Done::Ordered | Done::Renamed) {
                    trace.interrupted = true;
                }
            }
        }
        out.len() - before
    }

    fn in_flight(&self) -> usize {
        if self.trace.is_some_and(|trace| trace.borrow().interrupted) { 0 } else { self.disk.borrow().in_flight() }
    }

    fn now(&self) -> Duration {
        self.disk.borrow().now()
    }

    fn wall_ns(&self) -> u64 {
        self.disk.borrow().wall_ns()
    }

    fn boot(&self) -> Result<Boot, NoBoot> {
        self.disk.borrow().boot()
    }
}

fn flush_process(disk: &RefCell<Sim>, nonce: u64, boot: u64) -> Lent<FlushDisk<'_>, StoreAlloc> {
    open_flush_disk(FlushDisk { disk, trace: None }, nonce, boot)
}

fn open_flush_disk(driver: FlushDisk<'_>, nonce: u64, boot: u64) -> Lent<FlushDisk<'_>, StoreAlloc> {
    let alloc = blaze_own::testing::heap().alloc();
    let settings = Settings { durable: true, ..Settings::default() };
    let mut cfg = config(FileName::new("store").expect("store directory"), &settings, Facts { boot: Some(boot), nonce }, alloc);
    cfg.cap_bytes = u64::MAX;
    open(driver, cfg, alloc).expect("open a durable store")
}

fn seed_fate_group(disk: &RefCell<Sim>) {
    let lent = flush_process(disk, 1, 1);
    let mut place = PlainPlace::new(&lent, false);
    place.put(key(1), false, &value(1)).expect("put V1 head target");
    place.put(key(2), false, &value(2)).expect("put V1 reach target");
    place.pin("engine.ws", &[key(1)]).expect("stage V1 head");
    place.pin("engine.ws.reach", &[key(2)]).expect("stage V1 reach");
    after_answer(&test_cx(), &lent, 0).expect("commit V1");
}

fn stage_v2_reach(place: &mut PlainPlace<'_, FlushDisk<'_>>) {
    place.put(key(3), false, &value(3)).expect("put V2 reach target");
    place.pin("engine.ws.reach", &[key(3)]).expect("stage V2 reach");
}

fn fate_group_is<D: Driver>(place: &PlainPlace<'_, D>, head: u32, reach: &[Key]) -> bool {
    let head_bytes = key(head).0.0;
    let matches_head = place.root("engine.ws").expect("read head root")
        .is_some_and(|root| root.bytes == head_bytes.as_slice());
    let matches_reach = place.root("engine.ws.reach").expect("read reach root")
        .is_some_and(|root| {
            root.bytes.len() == reach.len() * 32
                && root.bytes.chunks_exact(32).zip(reach).all(|(bytes, key)| bytes == key.0.0.as_slice())
        });
    matches_head && matches_reach
}

fn assert_no_space(error: PlaceError, manifest: Option<u64>) {
    let PlaceError::Lent(LentError::Store { why: StoreError::Io { file, error: detail, .. }, .. }) = &error else {
        panic!("expected an ENOSPC I/O failure: {error:?}");
    };
    assert!(detail.contains("No space left on device"), "{error:?}");
    if let Some(id) = manifest {
        assert_eq!(*file, StoreFile::Log { id }, "{error:?}");
    }
    bstd::error::ignored(error, TestIgnore::NoSpace);
}

/// Issue #3074: the production watermark forces a flush with V2's reach already staged.
/// A full disk can refuse either that flush or the answer's closing commit.
#[test]
fn pending_roots_stay_atomic_when_incremental_or_closing_flush_hits_enospc() {
    for disk_already_full in [false, true] {
        let disk = RefCell::new(Sim::new(3074, Faults::default()));
        seed_fate_group(&disk);
        let lent = flush_process(&disk, 2, 1);
        let mut place = PlainPlace::new(&lent, false);
        stage_v2_reach(&mut place);
        let big = vec![0xab; 1 << 20];
        for n in 100..132 {
            place.put(key(n), false, &big).expect("stage up to the watermark");
        }
        assert!(lent.uncommitted_bytes() > COMMIT_BYTES);
        let dir = FileName::new("store").expect("store directory");
        if disk_already_full {
            disk.borrow_mut().fill(dir, 0);
            assert_no_space(place.put(key(132), false, &big).expect_err("incremental flush must fail"), None);
        } else {
            assert!(place.flush_puts_if_large().expect("stage flush"));
            assert_eq!(lent.uncommitted_bytes(), 0);
            assert_eq!(lent.counts().held_bytes, 0);
            assert!(lent.has_pending_roots());
            assert!(fate_group_is(&place, 1, &[key(2)]));
            place.put(key(4), false, &value(4)).expect("put V2 head target");
            place.pin("engine.ws", &[key(4)]).expect("stage V2 head");
            disk.borrow_mut().fill(dir, 0);
            let error = after_answer(&test_cx(), &lent, 0).expect_err("closing commit must fail");
            assert_no_space(error, None);
        }
        drop(place);
        drop(lent);
        disk.borrow_mut().crash();
        let reopened = flush_process(&disk, 3, 2);
        let place = PlainPlace::new(&reopened, false);
        assert!(fate_group_is(&place, 1, &[key(2)]), "V1 fate group must survive");
        assert_eq!(place.with_bytes(key(1), |bytes| bytes == value(1).as_slice()).expect("V1 head target"), Some(true));
        assert_eq!(place.with_bytes(key(2), |bytes| bytes == value(2).as_slice()).expect("V1 reach target"), Some(true));
    }
}

blaze_sim::points! {
    enum FlushPoint { Incremental, Batch, PowerCut, TornLogOnNoSpace, Completed, Reopened }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FlushBroken {
    PartialFateGroup,
    PendingRootsLost,
    LeaseLost,
    DirtyBytesOverWatermark,
    ArenaRetained,
    RecoveredManifest,
    MissingOrWrongRecord,
    DifferentStagedValueAccepted,
    IntermediateDurability,
    FinalDurability,
    FaultNotReached,
}

impl core::fmt::Display for FlushBroken {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{self:?}")
    }
}

fn require(condition: bool, why: FlushBroken) -> Result<(), Broken<FlushBroken>> {
    if condition { Ok(()) } else { Err(Broken::Oracle(why)) }
}

#[derive(Clone, Copy)]
enum FlushEnd {
    PowerCut,
    TornLogOnNoSpace,
    Completed,
}

const PAYLOAD_BYTES: usize = 257;
const PAYLOAD_BYTES_U64: u64 = bstd::int::Cast::<usize, u64>::widen(PAYLOAD_BYTES);
const PAYLOAD_START: u32 = 100;
const BATCH_START: u32 = 132;
const PAYLOAD_END: u32 = 164;
const BATCH_LEN: usize = bstd::int::idx(PAYLOAD_END - BATCH_START);

fn payload(n: u32) -> [u8; PAYLOAD_BYTES] {
    [n.to_le_bytes()[0]; PAYLOAD_BYTES]
}

fn staged_roots_stay_private(place: &PlainPlace<'_, FlushDisk<'_>>) -> Result<(), Broken<FlushBroken>> {
    require(fate_group_is(place, 1, &[key(2)]), FlushBroken::PartialFateGroup)?;
    require(place.lent.has_pending_roots(), FlushBroken::PendingRootsLost)
}

fn flush_history(tape: &Tape, plant: PlacePlant, end: FlushEnd) -> Result<(), Broken<FlushBroken>> {
    let watermark = tape.tiny_cap(128u64, 2048, "flush watermark");
    let disk = RefCell::new(Sim::new(tape.below(u64::MAX, "disk seed"), Faults::default()));
    seed_fate_group(&disk);
    let lent = flush_process(&disk, 2, 1);
    let mut place = PlainPlace::planted(&lent, false, plant);
    place.watermark = watermark;
    stage_v2_reach(&mut place);

    for n in PAYLOAD_START..BATCH_START {
        let commits = place.commits();
        place.put(key(n), false, &payload(n)).expect("put and auto-flush");
        require(lent.uncommitted_bytes() <= watermark + PAYLOAD_BYTES_U64, FlushBroken::DirtyBytesOverWatermark)?;
        if place.commits() > commits {
            staged_roots_stay_private(&place)?;
            require(lent.leases_len() == 0, FlushBroken::IntermediateDurability)?;
            // The put that triggered this flush is the only one still in an arena.
            require(lent.uncommitted_bytes() == PAYLOAD_BYTES_U64, FlushBroken::ArenaRetained)?;
            const ALIGNED_BYTES: u64 = (PAYLOAD_BYTES_U64 + 15) & !15;
            require(lent.counts().held_bytes == ALIGNED_BYTES, FlushBroken::ArenaRetained)?;
        }
    }
    assert!(place.commits() >= 2, "each history must cross the watermark repeatedly");
    tape.reach(FlushPoint::Incremental);

    let batch: [_; BATCH_LEN] = core::array::from_fn(|i| payload(BATCH_START + u32::try_from(i).expect("fixture index")));
    let items: [_; BATCH_LEN] = core::array::from_fn(|i| {
        let key = CasKey(key(BATCH_START + u32::try_from(i).expect("fixture index")).0);
        let tag = ReservedTag::Drive.tag();
        (key, tag, batch[i].as_slice(), record_crc(&key.0, tag, &batch[i]))
    });
    let before = lent.counts().commits;
    let written = PlainPlace::put_local_batch_with_watermark(&lent, &items, watermark, &Serial).expect("bounded batch put");
    assert_eq!(written, items.len());
    assert!(lent.counts().commits >= before + 2, "one batch must cross the watermark repeatedly");
    require(lent.uncommitted_bytes() <= watermark + PAYLOAD_BYTES_U64, FlushBroken::DirtyBytesOverWatermark)?;
    staged_roots_stay_private(&place)?;
    require(lent.leases_len() == 0, FlushBroken::IntermediateDurability)?;
    tape.reach(FlushPoint::Batch);

    // V2 reaches every payload, including payloads from the first intermediate segment.
    let mut all_reach: [_; 1 + bstd::int::idx(PAYLOAD_END - PAYLOAD_START)] =
        core::array::from_fn(|i| key(if i == 0 { 3 } else { PAYLOAD_START + u32::try_from(i).expect("fixture index") - 1 }));
    all_reach.sort_unstable_by_key(|key| key.0.0);
    place.pin("engine.ws.reach", &all_reach).expect("finish the V2 reach root");
    place.put(key(4), false, &value(4)).expect("put V2 head target");
    if !matches!(end, FlushEnd::PowerCut) {
        place.pin("engine.ws", &[key(4)]).expect("stage V2 head");
        lent.release_lease();
    }
    lent.flush_payloads_par(&Serial).expect("flush the last payloads before closing");
    staged_roots_stay_private(&place)?;
    require(lent.leases_len() == 1 && lent.staged_segments_len() == 0, FlushBroken::LeaseLost)?;
    require(lent.uncommitted_bytes() == 0 && lent.counts().held_bytes == 0, FlushBroken::ArenaRetained)?;

    let committed = match end {
        FlushEnd::PowerCut => {
            tape.reach(FlushPoint::PowerCut);
            false
        }
        FlushEnd::TornLogOnNoSpace => {
            let head = lent.head_identity_on_disk().expect("read head").expect("a committed manifest");
            let log = FileName::new(&std::format!("store/manifests-{:016x}", head.log)).expect("manifest log");
            let before = disk.borrow().contents(&log).len();
            let room = tape.tiny_cap(1u64, 63, "manifest bytes before ENOSPC");
            disk.borrow_mut().fill(log.share(), room);
            let error = after_answer(&test_cx(), &lent, 0).expect_err("short manifest write must fail the close");
            assert_no_space(error, Some(head.log));
            assert_eq!(disk.borrow().contents(&log).len(), before + usize::try_from(room).expect("fixture offset"), "manifest tail must actually tear");
            tape.reach(FlushPoint::TornLogOnNoSpace);
            false
        }
        FlushEnd::Completed => {
            after_answer(&test_cx(), &lent, 0).expect("publish both V2 roots");
            require(lent.leases_len() == 0, FlushBroken::LeaseLost)?;
            tape.reach(FlushPoint::Completed);
            true
        }
    };
    let generation = lent.generation();
    drop(place);
    drop(lent);
    disk.borrow_mut().crash();
    let reopened = flush_process(&disk, 3, 2);
    let place = PlainPlace::new(&reopened, false);
    place.map_all_for_maintenance().expect("verify payload segments after reboot");
    require(reopened.report_with(|report| report.whole == Some(generation) && report.lost.is_empty()), FlushBroken::RecoveredManifest)?;
    require(
        if committed { fate_group_is(&place, 4, &all_reach) } else { fate_group_is(&place, 1, &[key(2)]) },
        FlushBroken::PartialFateGroup,
    )?;
    for n in if committed { 3..=4 } else { 1..=2 } {
        let same = place.with_bytes(key(n), |bytes| bytes == value(n).as_slice()).expect("read recovered root target");
        require(same == Some(true), FlushBroken::MissingOrWrongRecord)?;
    }
    for n in PAYLOAD_START..PAYLOAD_END {
        let same = place.with_bytes(key(n), |bytes| bytes == payload(n).as_slice()).expect("read flushed payload");
        require(same == Some(true), FlushBroken::MissingOrWrongRecord)?;
    }
    tape.reach(FlushPoint::Reopened);
    Ok(())
}

/// The invariant: repeated payload flushes bound dirty bytes under pending roots. A power cut
/// before publication or after ENOSPC tears the closing manifest write preserves the whole V1
/// fate group. A successful close preserves all of V2 and every payload through reboot.
#[test]
fn bounded_flushes_recover_the_whole_answer_fate_group() {
    blaze_sim::check(SimConfig::cases(16).must_reach_points(FlushPoint::IDS), |tape| -> Result<(), Broken<FlushBroken>> {
        for end in [FlushEnd::PowerCut, FlushEnd::TornLogOnNoSpace, FlushEnd::Completed] {
            flush_history(tape, PlacePlant::None, end)?;
        }
        Ok(())
    });
}

#[test]
fn the_oracle_catches_an_incremental_flush_publishing_pending_roots() {
    blaze_sim::check(SimConfig::cases(8), |tape| {
        let result = flush_history(tape, PlacePlant::FlushPublishesPendingRoots, FlushEnd::PowerCut);
        assert!(matches!(result, Err(Broken::Oracle(FlushBroken::PartialFateGroup))), "{result:?}");
    });
}

const PHASES: usize = 6;
const HEAD_FILE: &str = "store/head";
const STAGE_PREFIX: &str = "store/stage-";
const SEGMENT_PREFIX: &str = "store/seg-";
const LOG_PREFIX: &str = "store/manifests-";

#[derive(Clone, Copy)]
enum FinalCut {
    DataBarrier,
    AfterFirstStagedBarrier,
    InstallSegment,
    AfterFirstStagedInstall,
    LogBarrier,
    DirectorySync,
    PublishHead,
    SyncHead,
}

impl FinalCut {
    fn after_first(self, effect: &Effect) -> bool {
        match self {
            Self::AfterFirstStagedBarrier => matches!(effect, Effect::Barrier { file, .. } if file.as_str().starts_with(STAGE_PREFIX)),
            Self::AfterFirstStagedInstall => matches!(effect, Effect::RenameUnsynced { from, to, .. }
                if from.as_str().starts_with(STAGE_PREFIX) && to.as_str().starts_with(SEGMENT_PREFIX)),
            Self::DataBarrier | Self::InstallSegment | Self::LogBarrier | Self::DirectorySync | Self::PublishHead | Self::SyncHead => false,
        }
    }

    fn before(self, effect: &Effect) -> bool {
        match self {
            Self::DataBarrier => matches!(effect, Effect::Barrier { file, .. } if file.as_str().starts_with(SEGMENT_PREFIX)),
            Self::InstallSegment => matches!(effect, Effect::RenameUnsynced { to, .. } if to.as_str().starts_with(SEGMENT_PREFIX)),
            Self::LogBarrier => matches!(effect, Effect::Barrier { file, .. } if file.as_str().starts_with(LOG_PREFIX)),
            Self::DirectorySync => matches!(effect, Effect::SyncDir { .. }),
            Self::PublishHead => matches!(effect, Effect::WriteAt { file, .. } if file.as_str() == HEAD_FILE),
            Self::SyncHead => matches!(effect, Effect::Sync { file, .. } if file.as_str() == HEAD_FILE),
            Self::AfterFirstStagedBarrier | Self::AfterFirstStagedInstall => false,
        }
    }
}

#[derive(Default)]
struct CoalescedTrace {
    cut: Option<FinalCut>,
    interrupted: bool,
    partial_tag: Option<Tag>,
    staged_barriers: usize,
    staged_installs: usize,
    skip_staged_barrier: bool,
    unordered_staged: Option<FileName>,
    skipped_barrier_tag: Option<Tag>,
    skipped_barrier_completed: bool,
    barriers: usize,
    syncs: usize,
    head_writes: usize,
    flip_locks: usize,
    log_writes: usize,
    first_segment: Option<FileName>,
}

impl CoalescedTrace {
    fn observe(&mut self, effect: &Effect) {
        if matches!(effect, Effect::Sync { .. } | Effect::SyncDir { .. } | Effect::Write { .. } | Effect::Rename { .. }) {
            self.syncs += 1;
        } else if let Effect::Barrier { file, .. } = effect {
            self.barriers += 1;
            self.staged_barriers += usize::from(file.as_str().starts_with(STAGE_PREFIX));
        } else if matches!(effect, Effect::Lock { file, .. } if file.as_str() == "store/flip") {
            self.flip_locks += 1;
        } else if matches!(effect, Effect::WriteAt { file, .. } if file.as_str() == HEAD_FILE) {
            self.head_writes += 1;
        } else if matches!(effect, Effect::WriteAt { file, .. } | Effect::Append { file, .. } if file.as_str().starts_with(LOG_PREFIX)) {
            self.log_writes += 1;
        } else if let Effect::WriteUnsynced { file, .. } | Effect::Truncate { file, .. } = effect {
            if file.as_str().starts_with(STAGE_PREFIX) {
                self.first_segment.get_or_insert_with(|| file.share());
            }
        } else if let Effect::RenameUnsynced { from, to, .. } = effect {
            if from.as_str().starts_with(STAGE_PREFIX) && to.as_str().starts_with(SEGMENT_PREFIX) {
                self.staged_installs += 1;
                if self.unordered_staged.as_ref() == Some(from) {
                    self.unordered_staged = Some(to.share());
                }
            }
        }
    }

    fn unpublished(&self) -> bool {
        self.head_writes == 0 && self.flip_locks == 0 && self.log_writes == 0 && self.syncs == 0 && self.barriers == 0
    }
}

struct CoalescedFault<'a> {
    disk: &'a mut Sim,
    file: &'a FileName,
    durable_prefix: usize,
    prior_head: &'a [u8],
}

impl StorageFaultTarget for CoalescedFault<'_> {
    type Error = Broken<FlushBroken>;

    fn inject_storage_fault(&mut self, fault: StorageFault) -> Result<(), Self::Error> {
        match fault {
            StorageFault::MissingArtifact { artifact_slot: 0 } => {
                require(self.disk.exists(self.file), FlushBroken::FaultNotReached)?;
                self.disk.delete(self.file);
            }
            StorageFault::TornTail { artifact_slot: 0, keep_bytes, .. } => {
                let bytes = self.disk.contents(self.file);
                let end = self.durable_prefix + keep_bytes;
                require(end < bytes.len(), FlushBroken::FaultNotReached)?;
                self.disk.change(self.file, &bytes[..end]);
            }
            StorageFault::StaleManifestRoot { lag_generations: 1 } => {
                require(self.disk.contents(self.file).as_slice() != self.prior_head, FlushBroken::FaultNotReached)?;
                self.disk.change(self.file, self.prior_head);
            }
            StorageFault::MissingArtifact { .. } | StorageFault::TornTail { .. } | StorageFault::StaleManifestRoot { .. }
            | StorageFault::ReorderedSync { .. } | StorageFault::CrashMidGc { .. } => return Err(Broken::Oracle(FlushBroken::FaultNotReached)),
        }
        Ok(())
    }
}

impl CoalescedFault<'_> {
    fn apply(&mut self, swarm: StorageFaultSwarm, tape: &Tape, required: StorageFault) -> Result<(), Broken<FlushBroken>> {
        let state = match required {
            StorageFault::MissingArtifact { .. } => StorageFaultState { artifacts: 1, ..StorageFaultState::default() },
            StorageFault::TornTail { .. } => StorageFaultState {
                artifacts: 1,
                unsynced_tail_bytes: self.disk.contents(self.file).len().saturating_sub(self.durable_prefix),
                ..StorageFaultState::default()
            },
            StorageFault::StaleManifestRoot { .. } => StorageFaultState { prior_generations: 1, ..StorageFaultState::default() },
            StorageFault::ReorderedSync { .. } | StorageFault::CrashMidGc { .. } => return Err(Broken::Oracle(FlushBroken::FaultNotReached)),
        };
        swarm.with(required.kind()).draw_fault(tape, state)
            .filter(|fault| fault.kind() == required.kind()).unwrap_or(required).apply(self, tape)
    }
}

#[derive(Clone, Copy)]
enum CoalescedEnd {
    Stage(usize),
    DuringClose(FinalCut),
    Completed,
    UnsyncedStagedSegment,
    StaleHead,
}

fn phase_payload(n: u32) -> [u8; 1025] {
    [n.to_le_bytes()[0]; 1025]
}

fn coalesced_history(tape: &Tape, swarm: StorageFaultSwarm, plant: PlacePlant, end: CoalescedEnd) -> Result<(), Broken<FlushBroken>> {
    let watermark = tape.tiny_cap(256u64, 1024, "coalesced staging watermark");
    let disk = RefCell::new(Sim::new(tape.below(u64::MAX, "disk seed"), Faults::default()));
    seed_fate_group(&disk);
    let trace = RefCell::new(CoalescedTrace::default());
    let lent = open_flush_disk(FlushDisk { disk: &disk, trace: Some(&trace) }, 2, 1);
    let generation = lent.generation();
    let head_file = FileName::new(HEAD_FILE).expect("head file");
    let prior_head = disk.borrow().contents(&head_file);
    let log_id = lent.head_identity_on_disk().expect("V1 head").expect("V1 generation").log;
    let log_file = FileName::new(&std::format!("{LOG_PREFIX}{log_id:016x}")).expect("V1 manifest log");
    let log_prefix = disk.borrow().contents(&log_file).len();
    *trace.borrow_mut() = CoalescedTrace {
        skip_staged_barrier: matches!(end, CoalescedEnd::UnsyncedStagedSegment),
        ..CoalescedTrace::default()
    };

    let mut place = PlainPlace::planted(&lent, false, plant);
    place.watermark = watermark;
    stage_v2_reach(&mut place);
    let phases = if let CoalescedEnd::Stage(n) = end { n.min(PHASES) } else { PHASES };
    for phase in 0..phases {
        let n = PAYLOAD_START + u32::try_from(phase).expect("fixture index");
        let bytes = phase_payload(n);
        place.put(key(n), false, &bytes).expect("put a phase payload");
        require(place.flush_puts_if_large_par(&Serial).expect("phase boundary"), FlushBroken::FaultNotReached)?;
        staged_roots_stay_private(&place)?;
        require(lent.staged_segments_len() == phase + 1, FlushBroken::FaultNotReached)?;
        require(lent.uncommitted_bytes() == 0 && lent.counts().held_bytes == 0, FlushBroken::ArenaRetained)?;
        require(trace.borrow().unpublished() && lent.generation() == generation, FlushBroken::IntermediateDurability)?;
        let snapshot = place.snapshot_in(Global).expect("next phase snapshot");
        let got = snapshot.get(&CasKey(key(n).0)).expect("staged phase record");
        require(got == Some(bytes.as_slice()), FlushBroken::MissingOrWrongRecord)?;
        place.put(key(n), false, &bytes).expect("an equal staged put is a no-op");
        require(lent.uncommitted_bytes() == 0, FlushBroken::ArenaRetained)?;
        let other = [bytes[0] ^ 0xff; 1025];
        match place.put(key(n), false, &other) {
            Err(PlaceError::Lent(LentError::TwoValues { .. })) => {}
            Err(err) => {
                bstd::error::ignored(err, TestIgnore::OracleMismatch);
                return Err(Broken::Oracle(FlushBroken::DifferentStagedValueAccepted));
            }
            Ok(()) => return Err(Broken::Oracle(FlushBroken::DifferentStagedValueAccepted)),
        }
    }

    let at_phase_cut = matches!(end, CoalescedEnd::Stage(n) if n <= PHASES);
    if !at_phase_cut {
        let batch: [_; BATCH_LEN] = core::array::from_fn(|i| payload(BATCH_START + u32::try_from(i).expect("fixture index")));
        let items: [_; BATCH_LEN] = core::array::from_fn(|i| {
            let key = CasKey(key(BATCH_START + u32::try_from(i).expect("fixture index")).0);
            let tag = ReservedTag::Drive.tag();
            (key, tag, batch[i].as_slice(), record_crc(&key.0, tag, &batch[i]))
        });
        let written = PlainPlace::put_local_batch_with_watermark(&lent, &items, watermark, &Serial).expect("stage oversized answer batch");
        require(written == BATCH_LEN && lent.staged_segments_len() >= PHASES + 2, FlushBroken::FaultNotReached)?;
        staged_roots_stay_private(&place)?;
        require(lent.uncommitted_bytes() <= watermark + PAYLOAD_BYTES_U64, FlushBroken::DirtyBytesOverWatermark)?;
        require(trace.borrow().unpublished() && lent.generation() == generation, FlushBroken::IntermediateDurability)?;
    }

    let phase_keys = PAYLOAD_START..PAYLOAD_START + u32::try_from(PHASES).expect("fixture index");
    let mut reach: Vec<Key> = core::iter::once(3).chain(phase_keys.clone()).chain(BATCH_START..PAYLOAD_END).map(key).collect();
    reach.sort_unstable_by_key(|key| key.0.0);
    if !matches!(end, CoalescedEnd::Stage(_)) {
        // The small tail still in the arena joins the staged segments in this same commit.
        place.watermark = COMMIT_BYTES;
        place.put(key(4), false, &value(4)).expect("put V2 head target");
        place.pin("engine.ws", &[key(4)]).expect("finish V2 head");
        place.pin("engine.ws.reach", &reach).expect("finish V2 reach");
        require(trace.borrow().unpublished(), FlushBroken::IntermediateDurability)?;
        let staged = lent.staged_segments_len();
        if let CoalescedEnd::DuringClose(cut) = end {
            trace.borrow_mut().cut = Some(cut);
            match after_answer(&test_cx(), &lent, 0) {
                Err(PlaceError::Lent(LentError::Store { why: StoreError::Unfinished { .. }, .. })) => {}
                Err(err) => {
                    bstd::error::ignored(err, TestIgnore::OracleMismatch);
                    return Err(Broken::Oracle(FlushBroken::FaultNotReached));
                }
                Ok(_) => return Err(Broken::Oracle(FlushBroken::FaultNotReached)),
            }
            require(trace.borrow().interrupted, FlushBroken::FaultNotReached)?;
            let trace = trace.borrow();
            match cut {
                FinalCut::AfterFirstStagedBarrier => require(trace.staged_barriers == 1 && trace.staged_installs == 0
                    && trace.partial_tag.is_some(), FlushBroken::FaultNotReached)?,
                FinalCut::AfterFirstStagedInstall => require(trace.staged_barriers == staged && trace.staged_installs == 1
                    && trace.partial_tag.is_some(), FlushBroken::FaultNotReached)?,
                FinalCut::DataBarrier | FinalCut::InstallSegment | FinalCut::LogBarrier | FinalCut::DirectorySync
                | FinalCut::PublishHead | FinalCut::SyncHead => {}
            }
        } else {
            after_answer(&test_cx(), &lent, 0).expect("one final durable flip");
            let trace = trace.borrow();
            let skipped = usize::from(matches!(end, CoalescedEnd::UnsyncedStagedSegment));
            require(trace.head_writes == 1 && trace.flip_locks == 1 && trace.log_writes == 1 && trace.syncs <= 2
                && trace.barriers + skipped >= staged + 2 && lent.generation() == generation + 1 && lent.staged_segments_len() == 0,
                FlushBroken::FinalDurability)?;
            if skipped != 0 {
                require(trace.skipped_barrier_completed && trace.staged_barriers + 1 == staged
                    && trace.unordered_staged.as_ref().is_some_and(|file| file.as_str().starts_with(SEGMENT_PREFIX)),
                    FlushBroken::FaultNotReached)?;
            }
        }
    }
    drop(place);
    drop(lent);

    let tear = StorageFault::TornTail { artifact_slot: 0, keep_bytes: 0, granularity: TearGranularity::AnyByte };
    {
        let mut disk = disk.borrow_mut();
        match end {
            CoalescedEnd::Stage(1 | 2) => {
                let trace = trace.borrow();
                let file = trace.first_segment.as_ref().expect("a private staging file");
                let required = if matches!(end, CoalescedEnd::Stage(1)) { StorageFault::MissingArtifact { artifact_slot: 0 } } else { tear };
                CoalescedFault { disk: &mut disk, file, durable_prefix: 0, prior_head: &[] }.apply(swarm, tape, required)?;
            }
            CoalescedEnd::DuringClose(FinalCut::LogBarrier) => {
                CoalescedFault { disk: &mut disk, file: &log_file, durable_prefix: log_prefix, prior_head: &[] }.apply(swarm, tape, tear)?;
            }
            CoalescedEnd::StaleHead => {
                CoalescedFault { disk: &mut disk, file: &head_file, durable_prefix: 0, prior_head: &prior_head }
                    .apply(swarm, tape, StorageFault::StaleManifestRoot { lag_generations: 1 })?;
            }
            CoalescedEnd::Stage(_) | CoalescedEnd::DuringClose(_) | CoalescedEnd::Completed | CoalescedEnd::UnsyncedStagedSegment => {}
        }
        disk.crash();
    }

    let reopened = flush_process(&disk, 3, 2);
    let place = PlainPlace::new(&reopened, false);
    match place.map_all_for_maintenance() {
        Ok(()) => {}
        Err(err) => {
            bstd::error::ignored(err, TestIgnore::OracleMismatch);
            return Err(Broken::Oracle(FlushBroken::MissingOrWrongRecord));
        }
    }
    let v2 = fate_group_is(&place, 4, &reach);
    let whole = match end {
        CoalescedEnd::Completed | CoalescedEnd::UnsyncedStagedSegment => v2,
        CoalescedEnd::DuringClose(FinalCut::SyncHead) => v2 || fate_group_is(&place, 1, &[key(2)]),
        CoalescedEnd::Stage(_) | CoalescedEnd::DuringClose(_) | CoalescedEnd::StaleHead => fate_group_is(&place, 1, &[key(2)]),
    };
    require(whole, FlushBroken::PartialFateGroup)?;
    for n in if v2 { 3..=4 } else { 1..=2 } {
        match place.with_bytes(key(n), |bytes| bytes == value(n).as_slice()) {
            Ok(Some(true)) => {}
            Ok(_) => return Err(Broken::Oracle(FlushBroken::MissingOrWrongRecord)),
            Err(err) => {
                bstd::error::ignored(err, TestIgnore::OracleMismatch);
                return Err(Broken::Oracle(FlushBroken::MissingOrWrongRecord));
            }
        }
    }
    if v2 {
        for n in phase_keys {
            match place.with_bytes(key(n), |bytes| bytes == phase_payload(n).as_slice()) {
                Ok(Some(true)) => {}
                Ok(_) => return Err(Broken::Oracle(FlushBroken::MissingOrWrongRecord)),
                Err(err) => {
                    bstd::error::ignored(err, TestIgnore::OracleMismatch);
                    return Err(Broken::Oracle(FlushBroken::MissingOrWrongRecord));
                }
            }
        }
        for n in BATCH_START..PAYLOAD_END {
            match place.with_bytes(key(n), |bytes| bytes == payload(n).as_slice()) {
                Ok(Some(true)) => {}
                Ok(_) => return Err(Broken::Oracle(FlushBroken::MissingOrWrongRecord)),
                Err(err) => {
                    bstd::error::ignored(err, TestIgnore::OracleMismatch);
                    return Err(Broken::Oracle(FlushBroken::MissingOrWrongRecord));
                }
            }
        }
    }
    Ok(())
}

#[test]
fn coalesced_stages_and_answer_survive_storage_faults_with_one_durable_flip() {
    const POINTS: &[blaze_sim::PointId] = &[
        StorageFaultPoint::MissingArtifact.id(), StorageFaultPoint::TornTail.id(), StorageFaultPoint::StaleManifestRoot.id(),
    ];
    blaze_sim::check(SimConfig::cases(16).must_reach_points(POINTS), |tape| -> Result<(), Broken<FlushBroken>> {
        let swarm = StorageFaultSwarm::draw(tape);
        for stage in 0..=PHASES + 1 {
            coalesced_history(tape, swarm, PlacePlant::None, CoalescedEnd::Stage(stage))?;
        }
        for cut in [FinalCut::DataBarrier, FinalCut::AfterFirstStagedBarrier, FinalCut::InstallSegment, FinalCut::AfterFirstStagedInstall,
            FinalCut::LogBarrier, FinalCut::DirectorySync, FinalCut::PublishHead, FinalCut::SyncHead] {
            coalesced_history(tape, swarm, PlacePlant::None, CoalescedEnd::DuringClose(cut))?;
        }
        coalesced_history(tape, swarm, PlacePlant::None, CoalescedEnd::Completed)?;
        coalesced_history(tape, swarm, PlacePlant::None, CoalescedEnd::StaleHead)
    });
}

#[test]
fn the_coalesced_answer_oracle_catches_early_publication() {
    blaze_sim::check(SimConfig::cases(8), |tape| {
        let result = coalesced_history(tape, StorageFaultSwarm::CALM, PlacePlant::FlushPublishesPendingRoots, CoalescedEnd::Stage(1));
        assert!(matches!(result, Err(Broken::Oracle(FlushBroken::PartialFateGroup))), "{result:?}");
    });
}

/// A durable V2 head cannot make an unordered staged inode durable. Skip just one
/// staged barrier (the selective equivalent of SkipDataSync), keeping the tail and
/// all other barriers real, and let Sim itself draw the crash's lost/torn bytes.
#[test]
fn the_oracle_catches_coalesced_unsynced_staged_segment() {
    blaze_sim::check(SimConfig::cases(8), |tape| {
        let mut caught = false;
        for _ in 0..32 {
            let result = coalesced_history(tape, StorageFaultSwarm::CALM, PlacePlant::None, CoalescedEnd::UnsyncedStagedSegment);
            match result {
                Err(Broken::Oracle(FlushBroken::MissingOrWrongRecord | FlushBroken::PartialFateGroup)) => {
                    caught = true;
                    break;
                }
                Ok(()) => {}
                other => panic!("the plant must reach crash recovery, not fail a trace assertion: {other:?}"),
            }
        }
        assert!(caught, "the crash oracle missed an unordered staged inode across 32 power cuts");
    });
}
