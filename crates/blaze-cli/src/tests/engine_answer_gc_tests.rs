//! Engine answer publication and collection share a real CAS on a simulated filesystem.

use super::{
    ANSWER_ROOT, CliError, CommandStore, ContentId, Cx, Kept, Key, Name, OMIT_PAGE_PAYLOAD, PagesError,
    Printed, REACH_ROOT, Rows, SaveBase, Sealed, SharedAlloc, Stored, StoredPages, Tools, Unreadable, held_root_bytes,
    load_pointer_from_lent, open_root_from_lent, pages, save_edit,
};
use super::reach_shard_tests::{test_head_payload, test_run_facts};
use crate::engine_check::{
    EngineCheckError, IGNORE_STORED_HEAD_MISSING, IGNORE_STORED_START_PAGE_MISSING, StoredRecovery,
    missing_carried_save_payload, pin_jit_cert_roots,
};
use crate::engine_run_answer::Records as RunAnswerRecords;
use crate::engine_seeds::{HeadEntry, HeadReadFault, HeadSource, RequestTable};
use crate::store::{CommandLent, Home, HomeRoot, Store as _};
use blaze_cas::plain::{CommitDurability, Liveness, Settings};
use blaze_drive::{Kind, Tool};
use blaze_engine::{Cause, Gen, Phase, Row, Stage};
use blaze_sim::{Broke, Config, Point, Tape, check, control, points};
use bstd::io::{Io, Limits, SimWorld};
use bstd::mem::TASK_FRAME;
use bstd::test::BUDGET;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Plant {
    None,
    OmitReach(Kind),
    IgnoreMissingStoredHead,
    DeduplicateCurrentHead,
}

points! {
    enum GcPoint {
        ConcurrentRollover,
        CutAfterPayloadCommit,
        CutAfterRootStaging,
        Compacted,
        StoredHeadRecovered,
        CurrentHeadRead,
        CarriedScopeSaveSkipped,
    }
}

const GC_CASES: Config = Config::cases(16).must_reach_points(<GcPoint as Point>::IDS);

#[derive(Clone, Copy)]
struct CheckedRefusal;

impl bstd::error::Why for CheckedRefusal {
    fn id(self) -> &'static str { "engine_answer_gc_checked_refusal" }
}

fn encode_failure(error: blaze_drive::record::EncodeError) -> Broke {
    Broke::Harness(format!("encode GC fixture: {error}"))
}

fn put_failure(action: &str, error: CliError) -> Broke {
    let failure = Broke::Harness(format!("{action}: {error}"));
    bstd::error::ignored(error, CheckedRefusal);
    failure
}

struct Records {
    tasks: [(Name, Key); 3],
    expansion: Key,
}

impl Records {
    fn new(revision: u8) -> Self {
        let task = |kind, label| {
            let id = ContentId::of(label, &[revision]);
            (Name::new(kind, id), Key(ContentId::of("gc dst payload", &id.0)))
        };
        Self {
            tasks: [
                task(Kind::CrateScope, "gc dst names"),
                task(Kind::Signature, "gc dst head"),
                task(Kind::BodyCheck, "gc dst body"),
            ],
            expansion: Key(ContentId::of("gc dst expansion", &[revision])),
        }
    }

    fn put(
        &self,
        cx: &Cx,
        store: &mut CommandStore<'_, '_, bstd::io::LentDriver>,
        alloc: SharedAlloc<'_>,
    ) -> Result<(), Broke> {
        let [(scope, names), (signature, head), (body, checked)] = self.tasks;
        store.put(cx, self.expansion, b"expanded source").expect("put expansion");
        let scope_record = super::reach_shard_tests::test_scope_record(scope, &[self.expansion], alloc);
        store.put(cx, names, &scope_record).expect("put names");
        for (name, key, payload) in [(signature, head, test_head_payload(alloc)), (body, checked, test_run_facts(alloc))] {
            let bytes = blaze_drive::record::write_plain(name, name.subject, key.0, &[], &payload, alloc.into());
            let bytes = bytes.try_as_slice().map_err(encode_failure)?;
            store.put(cx, key, bytes).map_err(|error| put_failure("put task payload", error))?;
        }
        Ok(())
    }

    fn kept<'a>(&self, serial: Gen, tools: &Tools, alloc: SharedAlloc<'a>) -> Kept<'a> {
        let mut kept = Kept::new_in(alloc);
        kept.answer.serial = serial;
        let file = Name::new(Kind::FileItems, self.tasks[0].0.subject);
        let mut tasks = blaze_own::Vec::new_in(alloc);
        for ((name, record), stage) in self.tasks.into_iter().zip([Stage::Names, Stage::Heads, Stage::Bodies]) {
            let source = name.subject;
            kept.answer.rows.insert(name, Row {
                key: tools.key(name, &source), phase: Phase::new(stage, 0), file, source,
                out: record.0, serial, defines: blaze_own::Vec::new_in(alloc),
                reads: blaze_own::Vec::new_in(alloc), by_cell: blaze_own::Vec::new_in(alloc),
                findings: 0, inline: false, failed: false,
            });
            kept.records.insert(name, record);
            kept.causes.insert(name, (serial, Cause::New));
            tasks.push(name);
        }
        tasks.sort_unstable();
        kept.answer.by_file.insert(file, tasks);
        kept
    }
}

fn visible(
    lent: &CommandLent,
    name: &str,
    expected: Key,
    records: &Records,
    alloc: SharedAlloc<'_>,
) -> Result<(), Broke> {
    let oracle = |what: &str| Broke::Oracle(format!("{name}: {what}"));
    let pointer = load_pointer_from_lent(lent, name).expect("read root")
        .ok_or_else(|| oracle("visible pointer is missing"))?
        .map_err(|why| {
            let failure = Broke::Oracle(format!("{name}: pointer unreadable: {why}"));
            bstd::error::ignored(why, CheckedRefusal);
            failure
        })?;
    if pointer.root != expected {
        return Err(oracle("visible answer changed without a committed flip"));
    }
    let root = open_root_from_lent(lent, pointer.root, alloc).expect("read directory")
        .map_err(|why| Broke::Oracle(format!("{name}: directory unreadable: {why:?}")))?;
    let decoded = pages::decode(pointer.root, |key| {
        lent.get(&blaze_cas::Key(key.0)).expect("read answer record")
            .map(|held| Sealed::hashed(key, held.bytes))
    }, alloc).map_err(|why| Broke::Oracle(format!("{name}: answer unreadable: {why:?}")))?;
    assert!(!root.is_radix(), "three rows fit in a flat answer");
    let reach_name = format!("{name}.{REACH_ROOT}");
    let reach = held_root_bytes(lent, &reach_name).expect("read reach root")
        .ok_or_else(|| oracle("visible answer lost its reach root"))?;
    let lists = |bytes: &[u8], key: blaze_cas::Key| bytes.chunks_exact(32).any(|chunk| chunk == &key.0.0);
    for (task, record) in records.tasks {
        if decoded.records.get(&task) != Some(&record) {
            return Err(oracle("visible row lost its record key"));
        }
        let page = root.pages[bstd::int::idx(pages::content_page_of(task, root.bits))];
        let index = blaze_cas::plain::beside_key(blaze_cas::Key(page.0));
        if !lists(reach, index) {
            return Err(oracle("reach root lost a page index"));
        }
        let held = lent.get(&index).expect("read page reach index").ok_or_else(|| oracle("missing page reach index"))?;
        if !lists(held.bytes, blaze_cas::Key(record.0)) {
            return Err(Broke::Oracle(format!("{name}: missing payload reach edge for {:?} {record}", task.kind)));
        }
        if task.kind == Kind::CrateScope && !lists(held.bytes, blaze_cas::Key(records.expansion.0)) {
            return Err(oracle("names expansion is missing from page reach"));
        }
        let mut owned = blaze_own::Vec::new_in(alloc);
        crate::engine_answer_rows::verify_page_record(lent, task, record, &mut owned)
            .map_err(|why| {
                let failure = Broke::Oracle(format!("{name}: {why}"));
                bstd::error::ignored(why, CheckedRefusal);
                failure
            })?;
        if lent.tag_of(&blaze_cas::Key(record.0)).expect("probe payload").is_none() {
            return Err(oracle("GC collected a visible payload"));
        }
    }
    Ok(())
}

fn history(tape: &Tape, plant: Plant) -> Result<(), Broke> {
    let io = Io::simulated(SimWorld::new(tape.below(1 << 20, "world seed"), Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("context");
    let fs = io.need_fs().expect("fs");
    let clock = io.need_clock().expect("clock");
    let err = io.need_err().expect("err");
    let home = Home::of(&cx, &fs, Some(HomeRoot::UserHome("/gc-dst"))).expect("home");
    let heap = blaze_own::testing::heap();
    let alloc = heap.shared();
    let frame = cx.frame();
    let erased = blaze_own::Erased::new(frame);
    let settings = Settings { max_store_bytes: Some(256 << 10), durable: true, ..Settings::default() };
    let open = |nonce| {
        let lent = home.open_store_with_liveness(&settings, crate::store::Facts { boot: Some(1), nonce }, Liveness::Reached, heap.alloc())
            .expect("open real CAS");
        // The crash oracle requires acknowledged root flips to survive the power cut.
        lent.set_commit_durability(CommitDurability::Full);
        lent
    };
    let tools = Tools([Tool(ContentId([37; 32])); blaze_drive::key::KINDS]);
    let toolchain = blaze_toolchain::ToolchainId([1; 32]);
    let target = crate::graph::TargetTriple::host().unwrap_or(crate::graph::TargetTriple::Aarch64AppleDarwin);
    let rows = Rows::new_in(frame);
    let journal = crate::journal_sweep::take(&cx, &fs, home.dir(), home.dir(), &clock, crate::journal_sweep::Stored::NONE, frame)
        .expect("journal");
    let lines = crate::engine_lines::Lines::new_in(alloc).record();
    let save = |lent: &CommandLent, name, kept: &Kept<'_>, plant| {
        let mut store = CommandStore::new(&cx, lent, false, 0, None, clock.clone(), &err, erased.handle()).expect("writer");
        let previous = OMIT_PAGE_PAYLOAD.replace(plant);
        let saved = save_edit(&cx, &mut store, lent, name, toolchain, target, &tools, kept,
            Printed { names: true, bodies_whole: true, replayable: true, lints_skipped: false },
            (lines.0, &lines.1), None, &rows, &journal, alloc, frame, &[],
            (None, core::num::NonZeroU32::MIN), SaveBase::Skip);
        OMIT_PAGE_PAYLOAD.set(previous);
        saved
    };
    let put = |lent: &CommandLent, records: &Records, padding| -> Result<(), Broke> {
        let mut store = CommandStore::new(&cx, lent, false, 0, None, clock.clone(), &err, erased.handle()).expect("payload writer");
        records.put(&cx, &mut store, alloc)?;
        if padding {
            let junk = [0xA5; 64 << 10];
            store.put(&cx, blaze_drive::key::content_key(&junk), &junk).expect("dead segment padding");
        }
        Ok(())
    };

    let stable = Records::new(1);
    let old = Records::new(2);
    let cut = Records::new(3);
    let stable_kept = stable.kept(Gen(1), &tools, alloc);
    let old_kept = old.kept(Gen(2), &tools, alloc);
    let cut_kept = cut.kept(Gen(3), &tools, alloc);
    let (stable_root, old_root) = {
        let writer = open(1);
        writer.release_lease();
        put(&writer, &stable, false)?;
        let mut missing_head = Records::new(1);
        let head_key = blaze_drive::key::content_key(b"missing signature during save");
        missing_head.tasks[1].1 = head_key;
        let before = writer.uncommitted_bytes();
        let refusal = save(&writer, "missing-head", &missing_head.kept(Gen(1), &tools, alloc), None)
            .expect_err("missing signature bars publication");
        assert!(matches!(&refusal, CliError::EngineCheck(EngineCheckError::MissingAnswerPayload { name, record, key })
            if (*name, *record, *key) == (missing_head.tasks[1].0, head_key, head_key)));
        assert_eq!(writer.uncommitted_bytes(), before);
        assert!(!writer.has_pending_roots());
        bstd::error::ignored(refusal, CheckedRefusal);
        let omit = match plant {
            Plant::OmitReach(kind) => stable.tasks.iter().find(|(name, _)| name.kind == kind).map(|(_, key)| *key),
            Plant::None | Plant::IgnoreMissingStoredHead | Plant::DeduplicateCurrentHead => None,
        };
        let a = save(&writer, "stable", &stable_kept, omit).expect("save stable");
        let other_writer = open(6);
        other_writer.release_lease();
        put(&other_writer, &old, true)?;
        let b = save(&other_writer, "old", &old_kept, None).expect("stage old while stable is staged");
        let first = writer.commit().expect("commit stable segment");
        let second = other_writer.commit().expect("commit old against the newer manifest");
        assert!(second.generation > first.generation);
        assert!(!first.segments.is_empty() && !second.segments.is_empty());
        assert!(first.segments.iter().all(|id| !second.segments.contains(id)));
        tape.reach(GcPoint::ConcurrentRollover);
        visible(&other_writer, "old", b.root, &old, alloc)?;
        if !matches!(plant, Plant::OmitReach(_)) {
            visible(&other_writer, "stable", a.root, &stable, alloc)?;
        }
        (a.root, b.root)
    };

    // New children can be durable while a replacement's root edit is still pending.
    {
        let writer = open(2);
        writer.release_lease();
        put(&writer, &cut, false)?;
        writer.commit().expect("commit replacement payload segment");
        let cut_at = if tape.coin("stage answer roots before the cut") {
            save(&writer, "stable", &cut_kept, None).expect("stage replacement");
            assert!(writer.has_pending_roots());
            GcPoint::CutAfterRootStaging
        } else {
            GcPoint::CutAfterPayloadCommit
        };
        assert!(io.crash());
        tape.reach(cut_at);
    }

    let reader = open(3);
    reader.release_lease();
    if !matches!(plant, Plant::OmitReach(_)) {
        visible(&reader, "stable", stable_root, &stable, alloc)?;
    }
    visible(&reader, "old", old_root, &old, alloc)?;
    let pointer = load_pointer_from_lent(&reader, "old").expect("read old").expect("old root").expect("old pointer");
    let root = open_root_from_lent(&reader, old_root, alloc).expect("read old").expect("old directory");
    let snapshot = reader.snapshot_in(alloc).expect("open the prior answer before collection");
    let stored = Stored::new(&root, &snapshot, &pointer.headers, pages::Check::Store, alloc);
    let [(scope, names), (signature, head), (_, body)] = old.tasks;
    assert_eq!(stored.header(signature).expect("old signature row").and_then(|row| row.record), Some(head));

    // A rerun of Heads produces the exact bytes still held by the old answer's segment.
    let heads_lent = open(7);
    let mut heads_store = CommandStore::new(&cx, &heads_lent, false, 0, None, clock.clone(), &err, erased.handle()).expect("Heads writer");
    let head_payload = test_head_payload(alloc);
    let signature_bytes = blaze_drive::record::write_plain(signature, signature.subject, head.0, &[], &head_payload, alloc.into());
    let signature_bytes = signature_bytes.try_as_slice().map_err(encode_failure)?;
    if plant == Plant::DeduplicateCurrentHead {
        heads_store.put(&cx, head, signature_bytes).map_err(|error| put_failure("put using older equal record", error))?;
    } else {
        let mut puts = [crate::engine_store::Put {
            key: head,
            name: signature,
            source: signature.subject,
            out: head.0,
            reads: &[],
            payload: &head_payload,
            head: crate::engine_store::PutHead::Build(None),
            extras: None,
            sidecars: &[],
        }];
        crate::engine_store::put_all(&cx, &mut heads_store, &mut puts, Stage::Heads, &mut crate::engine_store::Ledger::new(), erased.handle())
            .expect("publish current Heads record");
    }

    // The second handle removes the old checkout's roots and collects the old segment.
    // Tiny byte budgets and independently committed small segments force actual CAS slices.
    {
        let gc = open(4);
        gc.release_lease();
        for (name, _) in gc.roots() {
            if name.as_str() == "old" || name.as_str().starts_with("old.") {
                gc.unroot(name.as_str());
            }
        }
        gc.commit().expect("commit root eviction");
        gc.set_cap(tape.tiny_cap(32u64, 48, "GC budget in KiB") << 10);
        let slices = gc.compact_foreground(32).expect("compact unreachable segments");
        assert!(slices.iter().any(|slice| slice.segments > 0 && slice.dropped > 0));
        visible(&gc, "stable", stable_root, &stable, alloc)?;
        assert!(!gc.has_root("old"));
        for key in [head, names, old.expansion, body] {
            assert!(gc.tag_of(&blaze_cas::Key(key.0)).expect("probe evicted record").is_none(), "GC kept {key}");
        }
        tape.reach(GcPoint::Compacted);
    }

    // The reader adopts a newer manifest at a phase commit. Its prior answer still has old
    // row metadata, while the newly taken RequestTable snapshot can no longer read the payload.
    assert!(snapshot.get(&blaze_cas::Key(head.0)).expect("old snapshot remains readable").is_some());
    let mut store = CommandStore::new(&cx, &reader, false, 0, None, clock.clone(), &err, erased.handle()).expect("reader");
    let marker = b"reader phase commit after eviction";
    store.put(&cx, blaze_drive::key::content_key(marker), marker).expect("phase put");
    reader.commit().expect("reader adopts the GC manifest");
    assert!(reader.generation() > snapshot.generation());
    let missing = RequestTable::probe_stored_member(&cx, &mut store, &stored, None, signature, tools.0[signature.kind.index()])
        .expect_err("stored signature was evicted");
    assert!(matches!(&missing, CliError::EngineCheck(EngineCheckError::StoredHeadMissing { key, snapshot_gen })
        if *key == head && *snapshot_gen == reader.generation()));
    let previous = IGNORE_STORED_HEAD_MISSING.replace(plant == Plant::IgnoreMissingStoredHead);
    let recovery = StoredRecovery::Normal.after_missing(&missing, Some((pointer.key, false)), true);
    IGNORE_STORED_HEAD_MISSING.set(previous);
    bstd::error::ignored(missing, CheckedRefusal);
    if !matches!(recovery, Some((StoredRecovery::SkipOwn { exclude }, Unreadable::Missing { key }))
        if exclude == pointer.key && key == head)
    {
        return Err(Broke::Oracle(format!("stored head recovery did not exclude the old pointer for {head}")));
    }
    tape.reach(GcPoint::StoredHeadRecovered);
    let overlay = Some(HeadEntry::Record { key: head, source: HeadSource::Overlay });
    let hard = RequestTable::probe_stored_member(&cx, &mut store, &stored, overlay, signature, tools.0[signature.kind.index()])
        .expect_err("a missing current overlay is a hard error");
    assert!(matches!(&hard, CliError::EngineCheck(EngineCheckError::HeadRecord(
        HeadReadFault::Missing { key, snapshot_gen, source: HeadSource::Overlay }
    )) if *key == head && *snapshot_gen == reader.generation()));
    assert!(StoredRecovery::Normal.after_missing(&hard, None, false).is_none());
    bstd::error::ignored(hard, CheckedRefusal);
    drop(store);

    // Force the phase flip even in the plant where the equal head put staged no bytes.
    heads_store.put(&cx, blaze_drive::key::content_key(marker), marker).expect("Heads checkpoint marker");
    heads_lent.commit().expect("Heads checkpoint after the old head was collected");
    assert!(heads_lent.generation() > snapshot.generation());
    if let Err(why) = RequestTable::probe_stored_member(&cx, &mut heads_store, &stored, overlay, signature, tools.0[signature.kind.index()]) {
        let failure = Broke::Oracle(format!("current Heads overlay lost its republished record: {why}"));
        bstd::error::ignored(why, CheckedRefusal);
        return Err(failure);
    }
    tape.reach(GcPoint::CurrentHeadRead);

    // Restore both facts-bearing records so the missing scope is the only possible refusal.
    let mut store = CommandStore::new(&cx, &reader, false, 0, None, clock.clone(), &err, erased.handle()).expect("retry writer");
    store.put(&cx, head, signature_bytes).map_err(|error| put_failure("rebuild signature", error))?;
    let check = old.tasks[2].0;
    let body_bytes = blaze_drive::record::write_plain(check, check.subject, body.0, &[], &test_run_facts(alloc), alloc.into());
    let body_bytes = body_bytes.try_as_slice().map_err(encode_failure)?;
    store.put(&cx, body, body_bytes).map_err(|error| put_failure("rebuild body", error))?;
    drop(store);
    let before = reader.uncommitted_bytes();
    let missing = save(&reader, "old", &old_kept, None).expect_err("evicted names payload bars publication");
    assert_eq!(reader.uncommitted_bytes(), before);
    assert!(!reader.has_pending_roots());
    assert!(matches!(&missing, CliError::EngineCheck(EngineCheckError::MissingAnswerPayload { name, record, key })
        if (*name, *record, *key) == (scope, names, names)));
    assert!(missing.to_string().contains(&names.to_string()));
    assert!(matches!(StoredRecovery::Normal.after_missing(&missing, None, false),
        Some((StoredRecovery::Fresh, Unreadable::Missing { key })) if key == names));
    assert!(missing_carried_save_payload(&missing, true, |_| false));
    assert!(!missing_carried_save_payload(&missing, true, |name| name == scope));
    assert!(!missing_carried_save_payload(&missing, false, |_| false));
    bstd::error::ignored(missing, CheckedRefusal);
    tape.reach(GcPoint::CarriedScopeSaveSkipped);

    put(&reader, &old, false)?;
    let rebuilt = save(&reader, "old", &old_kept, None).expect("fresh save after dropping the old base");
    reader.commit().expect("commit rebuilt answer");
    let after = open(5);
    visible(&after, "stable", stable_root, &stable, alloc)?;
    visible(&after, "old", rebuilt.root, &old, alloc)
}

#[test]
fn multi_hop_engine_answer_survives_gc_and_recovers_evicted_payloads() {
    check(GC_CASES, |tape| history(tape, Plant::None));
}

#[test]
fn multi_hop_engine_answer_oracle_rejects_missing_payload_edges() {
    for kind in [Kind::CrateScope, Kind::Signature, Kind::BodyCheck] {
        control(GC_CASES, Plant::None, Plant::OmitReach(kind), "missing payload reach edge", history);
    }
}

#[test]
fn multi_hop_engine_answer_oracle_rejects_disabled_stored_head_recovery() {
    control(GC_CASES, Plant::None, Plant::IgnoreMissingStoredHead, "stored head recovery did not exclude", history);
}

#[test]
fn current_heads_overlay_survives_collection_of_an_equal_old_record() {
    control(GC_CASES, Plant::None, Plant::DeduplicateCurrentHead, "current Heads overlay lost its republished record", history);
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum UnitGraphPlant {
    None,
    SplitJitReach,
    IgnoreMissingStartPage,
}

points! {
    enum UnitGraphGcPoint {
        CutAfterJitStaging,
        CutAfterJitCommit,
        JitPinSurvivedGc,
        StartPageRecoveredSkipOwn,
        StartPageRecoveredFresh,
    }
}

const UNIT_GRAPH_GC_CASES: Config = Config::cases(16).must_reach_points(<UnitGraphGcPoint as Point>::IDS);

fn unit_graph_kept<'a>(serial: Gen, tools: &Tools, graph_key: Key, alloc: SharedAlloc<'a>) -> Kept<'a> {
    let mut kept = Kept::new_in(alloc);
    kept.answer.serial = serial;
    let graph = Name::unit_graph();
    let file = Name::new(Kind::FileItems, ContentId::of("unit-graph-dst-file", &serial.0.to_le_bytes()));
    kept.answer.rows.insert(graph, Row {
        key: tools.key(graph, &graph.subject),
        phase: Phase::new(Stage::Units, 0),
        file,
        source: graph.subject,
        out: graph_key.0,
        serial,
        defines: blaze_own::Vec::new_in(alloc),
        reads: blaze_own::Vec::new_in(alloc),
        by_cell: blaze_own::Vec::new_in(alloc),
        findings: 0,
        inline: false,
        failed: false,
    });
    kept.records.insert(graph, graph_key);
    kept.causes.insert(graph, (serial, Cause::New));
    let mut tasks = blaze_own::Vec::new_in(alloc);
    tasks.push(graph);
    kept.answer.by_file.insert(file, tasks);
    kept
}

fn unit_graph_gc_history(tape: &Tape, plant: UnitGraphPlant) -> Result<(), Broke> {
    let io = Io::simulated(SimWorld::new(tape.below(1 << 20, "unit graph world seed"), Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("context");
    let fs = io.need_fs().expect("fs");
    let clock = io.need_clock().expect("clock");
    let err = io.need_err().expect("err");
    let home = Home::of(&cx, &fs, Some(HomeRoot::UserHome("/unit-graph-gc-dst"))).expect("home");
    let heap = blaze_own::testing::heap();
    let alloc = heap.shared();
    let frame = cx.frame();
    let erased = blaze_own::Erased::new(frame);
    let settings = Settings { max_store_bytes: Some(256 << 10), durable: true, ..Settings::default() };
    let open = |nonce| {
        let lent = home.open_store_with_liveness(&settings, crate::store::Facts { boot: Some(1), nonce }, Liveness::Reached, heap.alloc())
            .expect("open real CAS");
        lent.set_commit_durability(CommitDurability::Full);
        lent
    };
    let tools = Tools([Tool(ContentId([41; 32])); blaze_drive::key::KINDS]);
    let toolchain = blaze_toolchain::ToolchainId([2; 32]);
    let target = crate::graph::TargetTriple::host().unwrap_or(crate::graph::TargetTriple::Aarch64AppleDarwin);
    let rows = Rows::new_in(frame);
    let journal = crate::journal_sweep::take(&cx, &fs, home.dir(), home.dir(), &clock, crate::journal_sweep::Stored::NONE, frame)
        .expect("journal");
    let lines = crate::engine_lines::Lines::new_in(alloc).record();
    let save = |lent: &CommandLent, name, kept: &Kept<'_>| {
        let mut store = CommandStore::new(&cx, lent, false, 0, None, clock.clone(), &err, erased.handle()).expect("writer");
        save_edit(&cx, &mut store, lent, name, toolchain, target, &tools, kept,
            Printed { names: true, bodies_whole: true, replayable: true, lints_skipped: false },
            (lines.0, &lines.1), None, &rows, &journal, alloc, frame, &[],
            (None, core::num::NonZeroU32::MIN), SaveBase::Skip)
    };

    let graph_name = Name::unit_graph();
    let graph_a_key = Key(ContentId::of("unit graph dst payload a", b"v1"));
    let graph_b_key = Key(ContentId::of("unit graph dst payload b", b"v2"));
    let kept_a = unit_graph_kept(Gen(1), &tools, graph_a_key, alloc);
    let kept_b = unit_graph_kept(Gen(2), &tools, graph_b_key, alloc);

    let cert_a = {
        let writer = open(10);
        writer.release_lease();
        let mut store = CommandStore::new(&cx, &writer, false, 0, None, clock.clone(), &err, erased.handle()).expect("writer");
        let bytes_a = blaze_drive::record::write_plain(graph_name, graph_name.subject, graph_a_key.0, &[], &[], alloc.into());
        let bytes_a = bytes_a.try_as_slice().map_err(encode_failure)?;
        store.put(&cx, graph_a_key, bytes_a).map_err(|error| put_failure("put unit graph a", error))?;
        let padding = [0x5Au8; 48 << 10];
        store.put(&cx, blaze_drive::key::content_key(&padding), &padding).expect("put dead padding");
        drop(store);
        let saved_a = save(&writer, "stable", &kept_a).expect("save stable");
        writer.commit().expect("commit stable answer");

        // Pin `saved_a` via `pin_jit_cert_roots` and crash either before or after commit.
        let pinner = open(11);
        pinner.release_lease();
        pin_jit_cert_roots(&pinner, Some("stable"), saved_a.root.0, frame).expect("pin jit cert roots");
        let cut_after_commit = tape.coin("commit jit pin before mid-run crash");
        if cut_after_commit {
            pinner.commit().expect("commit jit cert roots");
            assert!(io.crash());
            tape.reach(UnitGraphGcPoint::CutAfterJitCommit);
        } else {
            assert!(pinner.has_pending_roots());
            assert!(io.crash());
            tape.reach(UnitGraphGcPoint::CutAfterJitStaging);
        }
        saved_a.root
    };

    // After crash recovery: if the cut landed before commit, re-pin cleanly now.
    let jit_prefix = format!("jit.{}", blaze_hex::Hex(&cert_a.0.0[..8]));
    let jit_answer = format!("{jit_prefix}.{ANSWER_ROOT}");
    let jit_reach = format!("{jit_prefix}.{REACH_ROOT}");
    {
        let post = open(12);
        post.release_lease();
        if post.root_named(&jit_answer).is_none() {
            pin_jit_cert_roots(&post, Some("stable"), cert_a.0, frame).expect("re-pin after crash");
        }
        // Unroot `"stable"` so ONLY `jit.<cert>*` keeps `cert_a`'s `UnitGraph` page alive.
        for (name, _) in post.roots() {
            if name.as_str() == "stable" || name.as_str().starts_with("stable.") {
                post.unroot(name.as_str());
            }
        }
        if plant == UnitGraphPlant::SplitJitReach {
            post.unroot(&jit_prefix);
            post.unroot(&jit_reach);
        }
        post.commit().expect("commit post-crash roots");
        post.set_cap(tape.tiny_cap(24u64, 40, "unit graph GC budget in KiB") << 10);
        let _ = post.compact_foreground(32).expect("compact under tiny cap");

        // Oracle 1: `jit.<cert>` fate group must never split (all three roots share one fate).
        let ans_live = post.root_named(&jit_answer).is_some();
        let reach_live = post.root_named(&jit_reach).is_some();
        let head_live = post.root_named(&jit_prefix).is_some();
        if head_live != ans_live || ans_live != reach_live {
            return Err(Broke::Oracle(format!(
                "jit cert fate group split: head={head_live} answer={ans_live} reach={reach_live}"
            )));
        }
        if ans_live {
            let root_a = open_root_from_lent(&post, cert_a, alloc).expect("read cert_a root")
                .map_err(|why| Broke::Oracle(format!("live jit cert root unreadable: {why:?}")))?;
            let snap_a = post.snapshot_in(alloc).expect("snapshot");
            let headers_a = pages::Headers::Absent { since: Gen(0) };
            let stored_a = Stored::new(&root_a, &snap_a, &headers_a, pages::Check::Store, alloc);
            let got = RunAnswerRecords::record(&stored_a, graph_name)
                .map_err(|why| Broke::Oracle(format!("live jit cert UnitGraph page refused: {why}")))?;
            if got != Some(graph_a_key) {
                return Err(Broke::Oracle(format!("live jit cert UnitGraph key mismatch: {got:?}")));
            }
            tape.reach(UnitGraphGcPoint::JitPinSurvivedGc);
        }
    }

    // Oracle 2: Save `"evictable"` in its own segment, hold its root directory, then unroot and
    // compact so its `UnitGraph` page is swept from the store; reading `UnitGraph` via
    // `engine_run_answer::Records` fails with `PagesError::Missing`, which wraps into
    // `EngineCheckError::StartPage` and MUST recover cleanly via `StoredRecovery`
    // (`Normal -> SkipOwn { exclude } -> Fresh`).
    let (ptr_b_key, root_b_key) = {
        let writer_b = open(13);
        writer_b.release_lease();
        let mut store = CommandStore::new(&cx, &writer_b, false, 0, None, clock.clone(), &err, erased.handle()).expect("writer b");
        let bytes_b = blaze_drive::record::write_plain(graph_name, graph_name.subject, graph_b_key.0, &[], &[], alloc.into());
        let bytes_b = bytes_b.try_as_slice().map_err(encode_failure)?;
        store.put(&cx, graph_b_key, bytes_b).map_err(|error| put_failure("put unit graph b", error))?;
        let pad_b = [0xA5u8; 48 << 10];
        store.put(&cx, blaze_drive::key::content_key(&pad_b), &pad_b).expect("put evictable padding");
        drop(store);
        let saved_b = save(&writer_b, "evictable", &kept_b).expect("save evictable");
        writer_b.commit().expect("commit evictable");
        (saved_b.pointer_key, saved_b.root)
    };
    let reader = open(14);
    reader.release_lease();
    let root_b = open_root_from_lent(&reader, root_b_key, alloc).expect("read root_b").expect("root_b");
    {
        let gc = open(15);
        gc.release_lease();
        for (name, _) in gc.roots() {
            if name.as_str() == "evictable" || name.as_str().starts_with("evictable.") {
                gc.unroot(name.as_str());
            }
        }
        gc.commit().expect("unroot evictable");
        gc.set_cap(tape.tiny_cap(16u64, 32, "evictable GC cap in KiB") << 10);
        let _ = gc.compact_foreground(32).expect("sweep evictable");
    }
    let after = open(16);
    after.release_lease();
    let snap_b = after.snapshot_in(alloc).expect("post-gc snapshot");
    let headers_b = pages::Headers::Absent { since: Gen(0) };
    let stored_b = Stored::new(&root_b, &snap_b, &headers_b, pages::Check::Store, alloc);
    let page_err = RunAnswerRecords::record(&stored_b, graph_name)
        .expect_err("evicted UnitGraph page must report PagesError::Missing");
    if !matches!(page_err, PagesError::Missing { .. }) {
        return Err(Broke::Oracle(format!("expected PagesError::Missing for evicted UnitGraph page, got {page_err:?}")));
    }
    let start_err: CliError = EngineCheckError::StartPage {
        name: graph_name,
        why: blaze_engine::last::LastError::Pages(page_err),
    }.into();
    let prev_flag = IGNORE_STORED_START_PAGE_MISSING.replace(plant == UnitGraphPlant::IgnoreMissingStartPage);
    let first = StoredRecovery::Normal.after_missing(&start_err, Some((ptr_b_key, false)), true);
    let second = StoredRecovery::SkipOwn { exclude: ptr_b_key }.after_missing(&start_err, Some((ptr_b_key, false)), true);
    IGNORE_STORED_START_PAGE_MISSING.set(prev_flag);
    bstd::error::ignored(start_err, CheckedRefusal);
    if !matches!(first, Some((StoredRecovery::SkipOwn { exclude }, Unreadable::Pages(PagesError::Missing { .. }))) if exclude == ptr_b_key) {
        return Err(Broke::Oracle(format!("StartPage missing page did not recover to SkipOwn: {first:?}")));
    }
    tape.reach(UnitGraphGcPoint::StartPageRecoveredSkipOwn);
    if !matches!(second, Some((StoredRecovery::Fresh, Unreadable::Pages(PagesError::Missing { .. })))) {
        return Err(Broke::Oracle(format!("StartPage missing page did not escalate to Fresh: {second:?}")));
    }
    tape.reach(UnitGraphGcPoint::StartPageRecoveredFresh);
    Ok(())
}

#[test]
fn unit_graph_stored_answer_survives_jit_gc_and_recovers_missing_start_page() {
    check(UNIT_GRAPH_GC_CASES, |tape| unit_graph_gc_history(tape, UnitGraphPlant::None));
}

#[test]
fn unit_graph_oracle_rejects_split_jit_reach() {
    control(UNIT_GRAPH_GC_CASES, UnitGraphPlant::None, UnitGraphPlant::SplitJitReach, "jit cert fate group split", unit_graph_gc_history);
}

#[test]
fn unit_graph_oracle_rejects_disabled_start_page_recovery() {
    control(UNIT_GRAPH_GC_CASES, UnitGraphPlant::None, UnitGraphPlant::IgnoreMissingStartPage, "StartPage missing page did not recover", unit_graph_gc_history);
}
