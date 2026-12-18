//! Shared store and worker-equivalence fixtures, and crash recovery of page-backed answers.

use super::{BUDGET, Io, Limits, Path, Phases, SimWorld, TASK_FRAME, engine_check};

use blaze_answer::{CellDigest, Serial, TreeDigest};
use blaze_cas::plain::{CommitDurability, Liveness, Settings, beside_key};
use blaze_drive::{Key, Kind, Name, Tool};
use blaze_engine::last::{LastAnswer, LastRow};
use blaze_engine::pages::{self, Kept};
use blaze_engine::{Answer, Cause, CellId, Gen, Phase, Planned, Row, Stage, Tools};
use blaze_ids::ContentId;
use blaze_sim::{Broke, Config, Tape};

use crate::engine_answer::{self, Printed, REACH_ROOT, SaveBase, Stored};
use crate::store::{CommandLent, CommandStore, Home, HomeRoot, Store as _};

pub(super) type List<T> = std::vec::Vec<T>;

/// The command's store on the checkout `ws`, opened as `blaze why` opens it (engine_why.rs
/// `explain`), handed to `f`, then committed: what `f` put and pinned is visible to the next.
pub(super) fn with_store<R>(io: &Io, f: impl for<'m, 'r, 's> FnOnce(&bstd::Cx, &'s mut crate::store::CommandStore<'m, 'r, bstd::io::LentDriver>, &engine_check::Opts<'static>, &'m crate::store::CommandLent) -> R) -> R {
    let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
    let frame = cx.frame();
    let erased = blaze_own::Erased::new(frame);
    let opts = super::engine_check_tests::opts(io, 2, false);
    let root = io.need_fs().expect("files").open_dir(&cx, &Path::new("ws").expect("a path")).expect("open");
    let err = io.need_err().expect("err");
    let phases = Phases::new(io.need_clock().expect("a clock"));
    let fs = io.need_fs().expect("files");
    let host = io.need_host().expect("host");
    let mut rng = io.need_rng().expect("rng");
    let opened = match crate::store::open_for_command(&cx, &fs, &host, &mut rng, opts.place.home_root(), opts.place.max_store_bytes, &root, opts.place.checkout, phases.clock(), &err, opts.heap) {
        Ok(v) => v,
        Err(e) => panic!("the store opens: {e:?}"),
    };
    let mut store = match crate::store::CommandStore::new(&cx, &opened.lent, false, opened.open_ns, None, phases.clock().clone(), &err, erased.handle()) {
        Ok(v) => v,
        Err(e) => panic!("the command's store: {e:?}"),
    };
    let out = f(&cx, &mut store, &opts, &opened.lent);
    if let Err(e) = crate::store::Store::after_answer(&mut store, &cx, &mut blaze_drive::profile::Profile::default()) {
        panic!("the store commits: {e:?}");
    }
    drop(store);
    if let Err(e) = crate::store::after_answer_printed(&cx, opened.lent, &opened.home, false, phases.clock(), &err) {
        panic!("after the answer: {e:?}");
    }
    out
}

/// Every answer a form gives, in names (a form's own ids are its own), sorted where the forms
/// keep another order, and the serials (each form's own numbering) zeroed.
#[derive(PartialEq, Eq, Debug, Default)]
pub(super) struct Asked {
    pub(super) rows: List<(Name, Option<LastRow>)>,
    pub(super) reads: List<(Name, Option<List<CellId>>)>,
    pub(super) defines: List<(Name, Option<List<(CellId, CellDigest)>>)>,
    pub(super) stands: List<(Name, Option<bool>)>,
    pub(super) saw: List<(Name, CellId, bool)>,
    pub(super) digests: List<(CellId, CellDigest)>,
    pub(super) readers: List<(CellId, List<Name>)>,
    pub(super) file_tasks: List<(Name, List<Name>)>,
    pub(super) owed: List<Planned>,
    pub(super) owed_cells: List<CellId>,
    pub(super) with_findings: List<(Name, u32)>,
    /// The certificate for the tree the answer answers, and for another.
    pub(super) certificate: (bool, bool),
}

/// Every question of the seam, asked of `form` for each of `names`, `cells` and `files`.
pub(super) fn ask<L: LastAnswer>(form: &L, names: &[Name], cells: &[CellId], files: &[Name], tree: &TreeDigest, other: &TreeDigest) -> Asked {
    let alloc = blaze_own::testing::heap().alloc();
    let named = |task: L::Task| form.name(task).expect("every task a form lists has a name");
    let id_of = |cell: L::Cell| form.cell_id(cell).expect("every cell a form lists has an id");
    let mut asked = Asked::default();
    for name in names {
        let task = form.task(name);
        let row = task.and_then(|t| form.row(t).expect("a row reads")).map(|row| LastRow { serial: Serial(0), ..row });
        asked.rows.push((*name, row));
        let reads = task.and_then(|t| form.reads(t)).map(|reads| {
            let mut ids: List<CellId> = reads.map(|cell| id_of(cell)).collect();
            ids.sort();
            ids
        });
        asked.reads.push((*name, reads));
        let defines = task.and_then(|t| form.defines(t)).map(|defines| {
            let mut ids: List<(CellId, CellDigest)> = defines.map(|(cell, digest)| (id_of(cell), digest)).collect();
            ids.sort();
            ids
        });
        asked.defines.push((*name, defines));
        asked.stands.push((*name, task.and_then(|t| form.stands(t))));
        for cell in cells {
            let saw = match (task, form.cell(cell)) {
                (Some(t), Some(c)) => form.saw(t, c).expect("a read found by search"),
                (None, None | Some(_)) | (Some(_), None) => false,
            };
            asked.saw.push((*name, *cell, saw));
        }
    }
    for cell in cells {
        let found = form.cell(cell);
        asked.digests.push((*cell, found.map_or(CellDigest::ABSENT, |c| form.digest(c))));
        let mut readers: List<Name> = match found {
            Some(c) => crate::guarded::guard(with alloc = alloc { form.readers(c).expect("the readers read") }, alloc).0.iter().map(|task| named(*task)).collect(),
            None => List::new(),
        };
        readers.sort();
        asked.readers.push((*cell, readers));
    }
    for file in files {
        let mut tasks: List<Name> = match form.task(file) {
            Some(t) => crate::guarded::guard(with alloc = alloc { form.file_tasks(t).expect("a file's tasks read") }, alloc).0.iter().map(|task| named(*task)).collect(),
            None => List::new(),
        };
        tasks.sort();
        asked.file_tasks.push((*file, tasks));
    }
    asked.owed = crate::guarded::guard(with alloc = alloc { form.owed().expect("the owed tasks read") }, alloc).0.iter().copied().collect();
    asked.owed.sort_by_key(|planned| planned.name);
    asked.owed_cells = crate::guarded::guard(with alloc = alloc { form.owed_cells().expect("the owed cells read") }, alloc).0.iter().map(|(cell, _)| id_of(*cell)).collect();
    asked.owed_cells.sort();
    asked.with_findings = crate::guarded::guard(with alloc = alloc { form.with_findings().expect("the rows with findings read") }, alloc).0.iter().map(|(task, n)| (named(*task), *n)).collect();
    asked.with_findings.sort();
    asked.certificate = (form.certificate(tree), form.certificate(other));
    asked
}

/// What the questions are asked of: every name with a row or owed (and one with neither),
/// every cell read, defined or digested, every file with a plan.
pub(super) fn universe(answer: &Answer<'_>) -> (List<Name>, List<CellId>, List<Name>) {
    let mut names: List<Name> = answer.rows.keys().copied().chain(answer.owed_tasks.keys().copied()).collect();
    names.push(Name::new(Kind::BodyCheck, ContentId::of("engine_answer_rows_tests absent", b"none")));
    names.sort();
    names.dedup();
    let mut cells: List<CellId> = answer.cells.keys().copied().collect();
    for (name, row) in answer.rows.iter() {
        cells.extend(row.reads.iter().map(|(id, _)| *id));
        cells.extend(row.defines.iter().map(|(cell, _)| CellId { of: *name, cell: *cell }));
    }
    cells.sort();
    cells.dedup();
    (names, cells, answer.by_file.keys().copied().collect())
}

/// The scope owns exactly the extras filed by put_all. BSD1 is a page dependency
/// after that prefix, and the inline links digest is never a store key.
#[test]
fn scope_page_record_separates_d189_and_expansions_from_semantic_deps() -> Result<(), blaze_drive::record::EncodeError> {
    use blaze_cas::plain::Namespace;
    use blaze_drive::{Locate, Part, record};
    use blaze_keyed::kind::ReservedTag;
    use blaze_own::Vec;
    use blaze_scope::expansion_records::{DIRECTORY_FORM, DIRECTORY_ROW};

    use crate::engine_answer_rows::{PublishError, verify_page_record};
    use crate::engine_names::{effect_items_part_name, held_bodies_part_name, tree_record_part_name};
    use crate::unused_deps::{encode_semantic_deps, semantic_deps_key, semantic_deps_part_name};

    let io = Io::simulated(SimWorld::new(91, Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("context");
    let fs = io.need_fs().expect("fs");
    let home = Home::of(&cx, &fs, Some(HomeRoot::UserHome("/scope"))).expect("home");
    let alloc = blaze_own::testing::heap().alloc();
    let lent = home.open_store(&Settings::default(), crate::store::Facts { boot: Some(1), nonce: 91 }, alloc).expect("store");
    let cas = |key: Key| blaze_cas::Key(key.0);
    let put = |key: Key, bytes: &[u8]| {
        lent.put(&cas(key), Namespace::LOCAL, ReservedTag::Drive.tag(), bytes).expect("put scope fixture");
    };
    let deps = encode_semantic_deps(&[], alloc);
    let deps_key = semantic_deps_key(&deps);
    put(deps_key, &deps);

    let put_scope = |krate: Name, expansions: &[Key], hb: Key, tree: Option<Key>, fx: Key| -> Result<Key, record::EncodeError> {
        let count = u32::try_from(expansions.len()).expect("small expansion count");
        let mut directory = Vec::new_in(alloc);
        for word in [count, DIRECTORY_FORM, count, 0] {
            directory.extend_from_slice(&word.to_le_bytes());
        }
        for key in expansions {
            directory.extend_from_slice(&key.0.0);
        }
        for i in 0..count {
            let mut row = [0u8; DIRECTORY_ROW];
            row[..32].fill(u8::try_from(i + 1).expect("small call index"));
            row[32..36].copy_from_slice(&i.to_le_bytes());
            directory.extend_from_slice(&row);
        }
        let empty: &[u8] = &[];
        let payload = crate::names::sections::write(0, [empty, empty, empty, empty, empty, directory.as_slice(), empty, empty]);
        let mut parts = Vec::new_in(alloc);
        parts.push(Part { name: Name::links_of(krate), locate: Locate::Source(ContentId([99; 32])), place: 0 });
        parts.push(Part { name: semantic_deps_part_name(krate), locate: Locate::Source(deps_key.0), place: 0 });
        parts.push(Part { name: held_bodies_part_name(krate), locate: Locate::Source(hb.0), place: 1 });
        if let Some(tree) = tree {
            parts.push(Part { name: tree_record_part_name(krate), locate: Locate::Source(tree.0), place: 0 });
        }
        parts.push(Part { name: effect_items_part_name(krate), locate: Locate::Source(fx.0), place: 0 });
        let listed = record::Listed { parts: parts.as_slice(), paths: &[], findings: &[] };
        let encoded = record::write_listed_head(krate, krate.subject, ContentId::default(), &[], &listed, payload.len(), alloc);
        let head = encoded.try_as_slice()?;
        let mut bytes = Vec::with_capacity_in(head.len() + payload.len(), alloc);
        bytes.extend_from_slice(head);
        bytes.extend_from_slice(&payload);
        let key = blaze_drive::key::content_key(&bytes);
        put(key, &bytes);
        Ok(key)
    };

    // Directory record keys and call rows must both be strictly increasing.
    let [exp_1, exp_2, hb_a, tree_a, fx_a, hb_b, tree_b, fx_b] =
        [1, 2, 3, 4, 5, 6, 7, 8].map(|tag| Key(ContentId([tag; 32])));
    for child in [exp_1, exp_2, hb_a, tree_a, fx_a, hb_b, tree_b, fx_b] {
        put(child, &child.0.0);
    }
    let a = Name::new(Kind::CrateScope, ContentId([0x11; 32]));
    let b = Name::new(Kind::CrateScope, ContentId([0x22; 32]));
    let scope_a = put_scope(a, &[exp_1, exp_2], hb_a, Some(tree_a), fx_a)?;
    let scope_b = put_scope(b, &[], hb_b, Some(tree_b), fx_b)?;
    let partial = put_scope(a, &[exp_1, exp_2], hb_a, None, fx_a)?;
    lent.commit().expect("commit scopes and children");

    let mut out = Vec::new_in(alloc);
    assert_eq!(verify_page_record(&lent, a, scope_a, &mut out).expect("scope with expansions"), (5, false));
    assert_eq!(&out[..5], &[exp_1, exp_2, hb_a, tree_a, fx_a].map(cas));
    assert_eq!(&out[5..], &[cas(deps_key)]);

    out.clear();
    assert_eq!(verify_page_record(&lent, b, scope_b, &mut out).expect("scope without expansions"), (3, false));
    assert_eq!(&out[..3], &[hb_b, tree_b, fx_b].map(cas));
    assert_eq!(&out[3..], &[cas(deps_key)]);

    out.clear();
    assert!(matches!(verify_page_record(&lent, a, partial, &mut out), Err(PublishError::InvalidPayload { .. })));
    Ok(())
}

/// Commit a base, add a row, then republish with unchanged pages and new certificate
/// facts. Only a committed manifest advances the independently tracked answer.
fn payload_history(tape: &Tape, omit_carried: bool) -> Result<(), Broke> {
    let io = Io::simulated(SimWorld::new(tape.below(1 << 20, "world seed"), Limits::USUAL));
    let cx = io.cx(BUDGET, TASK_FRAME).expect("context");
    let fs = io.need_fs().expect("fs");
    let clock = io.need_clock().expect("clock");
    let err = io.need_err().expect("err");
    let home = Home::of(&cx, &fs, Some(HomeRoot::UserHome("/page-cuts"))).expect("home");
    let heap = blaze_own::testing::heap();
    let alloc = heap.shared();
    let frame = cx.frame();
    let erased = blaze_own::Erased::new(frame);
    let settings = Settings { durable: true, ..Settings::default() };
    let open = |nonce| {
        let lent = home.open_store_with_liveness(&settings, crate::store::Facts { boot: Some(1), nonce },
            Liveness::Reached, heap.alloc()).expect("open CAS");
        lent.set_commit_durability(CommitDurability::Full);
        lent.release_lease();
        lent
    };
    let tools = Tools([Tool(ContentId([37; 32])); blaze_drive::key::KINDS]);
    let target = crate::graph::TargetTriple::Aarch64AppleDarwin;
    let rows = crate::sweep::Rows::new_in(frame);
    let journal = crate::journal_sweep::take(&cx, &fs, home.dir(), home.dir(), &clock,
        crate::journal_sweep::Stored::NONE, frame).expect("journal");
    let lines = crate::engine_lines::Lines::new_in(alloc).record();
    let reach_name = format!("cut.{REACH_ROOT}");
    let page_index = |root: &pages::Root<'_>, name: Name| {
        let slot = bstd::int::idx(pages::content_page_of(name, root.bits));
        root.pages.get(slot).map(|page| beside_key(blaze_cas::Key(page.0)))
            .ok_or_else(|| Broke::Oracle(format!("missing page for {name:?}")))
    };
    let save = |lent: &CommandLent, kept: &Kept<'_>, last: Option<&Stored<'_>>, root, replayable| {
        let mut store = CommandStore::new(&cx, lent, false, 0, None, clock.clone(), &err, erased.handle()).expect("writer");
        engine_answer::save_edit(&cx, &mut store, lent, "cut", blaze_toolchain::ToolchainId([1; 32]),
            target, &tools, kept, Printed { names: true, bodies_whole: true, replayable, lints_skipped: false },
            (lines.0, &lines.1), last, &rows, &journal, alloc, frame, &[],
            (root, core::num::NonZeroU32::MIN), SaveBase::Skip).expect("stage answer")
    };
    let append = |lent: &CommandLent, kept: &mut Kept<'_>, revision: u8| {
        let mut store = CommandStore::new(&cx, lent, false, 0, None, clock.clone(), &err, erased.handle()).expect("payload writer");
        let source = ContentId::of("page cut file", &[revision]);
        let name = Name::new(Kind::FileItems, source);
        let record = blaze_drive::key::content_key(&source.0);
        store.put(&cx, record, &source.0).expect("put file payload");
        let serial = Gen(u64::from(revision));
        kept.answer.serial = serial;
        kept.answer.rows.insert(name, Row {
            key: tools.key(name, &source), phase: Phase::new(Stage::Outlines, 0), file: name,
            source, out: record.0, serial, defines: blaze_own::Vec::new_in(alloc),
            reads: blaze_own::Vec::new_in(alloc), by_cell: blaze_own::Vec::new_in(alloc),
            findings: 0, inline: false, failed: false,
        });
        kept.answer.by_file.entry(name).or_insert_with(|| blaze_own::Vec::new_in(alloc)).push(name);
        kept.records.insert(name, record);
        kept.causes.insert(name, (serial, Cause::New));
        (name, record)
    };

    let mut kept = Kept::new_in(alloc);
    let mut expected = List::new();
    let mut acknowledged = {
        let writer = open(1);
        expected.push(append(&writer, &mut kept, 1));
        let saved = save(&writer, &kept, None, None, true);
        writer.commit().expect("commit base");
        saved.pointer_key
    };
    let cut = tape.index(4, "cut after payload, staged edit, staged carry, or committed carry");
    {
        let writer = open(2);
        let added = append(&writer, &mut kept, 2);
        writer.commit().expect("commit new payload");
        for carry in [false, true].into_iter().take(cut) {
            let pointer = engine_answer::load_pointer_from_lent(&writer, "cut").expect("read").expect("base").expect("pointer");
            let root = engine_answer::open_root_from_lent(&writer, pointer.root, alloc).expect("read").expect("directory");
            let snapshot = writer.snapshot_in(alloc).expect("base snapshot");
            let last = Stored::new(&root, &snapshot, &pointer.headers, pages::Check::Store, alloc);
            let saved = save(&writer, &kept, Some(&last), Some(pointer.root), !carry);
            if carry {
                assert_eq!(saved.new_pages, 0, "unchanged pages must be carried");
                if omit_carried {
                    // Remove the carried page's index from the actual pending reach root.
                    let missing = page_index(&root, added.0)?;
                    let reach = writer.get_root(&reach_name).expect("read reach").expect("reach root");
                    let indexes: List<_> = reach.bytes.chunks_exact(32)
                        .map(|bytes| blaze_cas::Key(ContentId(bytes.try_into().expect("index key"))))
                        .filter(|key| *key != missing).collect();
                    writer.root_through(&reach_name, &indexes, blaze_cas::plain::ROOT_LIFE_NS).expect("plant missing edge");
                }
            }
            if cut == 1 || (carry && cut == 2) {
                break;
            }
            writer.commit().expect("acknowledge answer");
            acknowledged = saved.pointer_key;
            if !carry {
                expected.push(added);
            }
        }
        assert!(io.crash());
    }

    let reader = open(3);
    let pointer = engine_answer::load_pointer_from_lent(&reader, "cut").expect("read")
        .ok_or_else(|| Broke::Oracle("lost acknowledged answer".into()))?
        .map_err(|why| Broke::Oracle(format!("unreadable pointer: {why:?}")))?;
    if pointer.key != acknowledged {
        return Err(Broke::Oracle("cut changed the acknowledged pointer".into()));
    }
    let mut store = CommandStore::new(&cx, &reader, false, 0, None, clock.clone(), &err, erased.handle()).expect("reader");
    let (decoded, root) = engine_answer::load_answer(&cx, &mut store, pointer.root, alloc).expect("read")
        .map_err(|why| Broke::Oracle(format!("unreadable pages: {why:?}")))?;
    let reach = reader.get_root(&reach_name).expect("read reach")
        .ok_or_else(|| Broke::Oracle("lost reach root".into()))?;
    let lists = |bytes: &[u8], key: blaze_cas::Key| bytes.chunks_exact(32).any(|chunk| chunk == &key.0.0);
    for (name, record) in expected {
        let index = page_index(&root, name)?;
        let payload = blaze_cas::Key(record.0);
        if decoded.records.get(&name) != Some(&record)
            || !lists(reach.bytes, index)
            || !reader.get(&index).expect("read index").is_some_and(|held| lists(held.bytes, payload))
            || !reader.get(&payload).expect("read payload").is_some_and(|held| held.bytes == &name.subject.0)
        {
            return Err(Broke::Oracle(format!("lost a carried payload: {name:?}, record {record:?}")));
        }
    }
    Ok(())
}

#[test]
fn every_acknowledged_row_payload_is_reachable_after_a_cut() {
    blaze_sim::check(Config::cases(32), |tape| payload_history(tape, false));
}

#[test]
fn the_oracle_catches_an_unpinned_carried_payload() {
    blaze_sim::control(Config::cases(32), false, true, "lost a carried payload", payload_history);
}
