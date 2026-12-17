//! The stored answer's durable order (pages.rs, "Durable order"; rule 43): answers written one
//! after another into a model of the plain store's contract (blaze-cas plain: puts and pins are
//! durable only at a commit, which is one atomic flip; an early commit may come after any put,
//! as `PlainPlace::put` commits past `COMMIT_BYTES`; compaction keeps only what a root names),
//! a crash at every point of a write, then compaction, then a read. The oracle: the checkout's
//! root reads back whole, as the last committed answer, never a mix; or, when a crash tore a
//! segment it lies in, is refused naming that segment. The history half (sim.rs
//! `store_and_restore`) holds each restored answer to a fresh build.
//!
//! VERIFY ONCE (pages.rs, "Checked once"). The model keeps the store's segments and its boots
//! (blaze-cas plain verified.rs): a commit writes its batch as one new segment, not synced, and
//! the flip that names it records the boot that wrote it; a seal (a barrier, then a flip saying
//! so) makes a segment durable whole; a crash is a new boot, and an unsealed segment keeps its
//! bytes only up to a point the tape draws, zeros after (a write torn in place). A read proves a
//! record's segment once a boot and reads its pages by that proof, hashing nothing else: proved
//! when written or checked whole in this boot, or sealed; else checked whole now (its digest
//! over every byte), and refused by name when torn. The oracle holds every record the pages
//! accepted to be its key's bytes, a refusal to name a segment the crash really tore, and a
//! read in the boot of the last one to hash nothing. The control plants the boot ignored (a
//! proof of an earlier boot taken as this one's): a torn page is then accepted, and caught.

use crate::test_support::Require;
use ::alloc::collections::{BTreeMap, BTreeSet};
use ::alloc::format;
use ::alloc::vec::Vec as StdVec;
use core::sync::atomic::{AtomicUsize, Ordering};
use std::println;

use blaze_drive::cells::Cell;
use blaze_drive::key::{Key, Kind, Name, content_key};
use blaze_id::ContentId;
use blaze_own::{SharedAlloc, Vec};
use blaze_sim::{Broke, Config as SimConfig, Tape, check, control};

use crate::action_sched::u64_to_f64;
use crate::engine::{Cause, CellId, Gen, Phase, Row, Stage};
use crate::pages::bep7::{sat_u32, sat_u64, sat_usize};
use crate::pages::{Kept, PAGE_MAGIC, PagesError, PagesPlant, Sealed, StoreProof, decode, encode_planted};

fn alloc() -> SharedAlloc<'static> {
    blaze_own::testing::heap().shared()
}

const ROOT_NAME: &str = "last";

/// The model store's proof of a segment proved this boot ([`Store::prove`] makes the only
/// ones): blaze-cli plain_place.rs `Checked`'s stand-in.
#[derive(Clone, Copy)]
struct SimProof;

impl StoreProof for SimProof {}

/// The bugs this simulation plants: the pages' own, and the store's proof taken across a boot.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Plant {
    None,
    Pages(PagesPlant),
    /// A segment's proof of an earlier boot taken as this one's (the boot id ignored): a
    /// segment a crash tore is read unchecked.
    BootIgnored,
}

impl Plant {
    fn pages(self) -> PagesPlant {
        match self {
            Plant::Pages(plant) => plant,
            Plant::None | Plant::BootIgnored => PagesPlant::None,
        }
    }
}

/// One segment as the store holds it.
struct Segment {
    bytes: StdVec<u8>,
    /// What its manifest row names: the digest of the bytes as written.
    digest: ContentId,
    /// A barrier covered it before a flip said so: durable whole.
    sealed: bool,
    /// The boot it was written in or last checked whole in (its manifest row's).
    proved: u64,
    /// Checked whole and found torn: every read of it is refused by name.
    refused: bool,
}

/// What one read did: the profile's `pages: N read, M bytes, K hashed` (K counts the bytes the
/// store's once-a-boot check hashed, and any the pages hashed: none).
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
struct Counts {
    pages: u64,
    bytes: u64,
    hashed: u64,
}

impl Counts {
    fn line(&self) -> ::alloc::string::String {
        format!("pages: {} read, {} bytes, {} hashed", self.pages, self.bytes, self.hashed)
    }
}

/// What a read of the checkout's root found.
enum Outcome {
    /// No root is named.
    Nothing,
    /// The answer, whole.
    Whole(Kept<'static>),
    /// A segment holding a record the answer reaches was checked and is torn.
    Refused { segment: usize },
    /// The pages refused the answer.
    Pages(PagesError),
}

/// The plain store's contract, as the stored answer relies on it, down to its segments and
/// boots (the module docs, "Verify once").
#[derive(Default)]
struct Store {
    boot: u64,
    segments: StdVec<Segment>,
    /// Each committed record's place: its segment, offset and length.
    records: BTreeMap<Key, (usize, usize, usize)>,
    roots: BTreeMap<&'static str, StdVec<Key>>,
    pending: BTreeMap<Key, StdVec<u8>>,
    pending_roots: BTreeMap<&'static str, StdVec<Key>>,
    /// The segments a crash changed: the oracle's knowledge, never the reader's.
    torn: BTreeSet<usize>,
}

impl Store {
    /// The one flip: the batch as one new segment, unsynced, named with this boot; then the
    /// roots. A key already held in a segment not refused is not written again (the store's
    /// `Put::Same`).
    fn commit(&mut self) {
        let id = self.segments.len();
        let mut bytes = StdVec::new();
        for (key, record) in core::mem::take(&mut self.pending) {
            if self.records.get(&key).is_some_and(|place| !self.segments[place.0].refused) {
                continue;
            }
            self.records.insert(key, (id, bytes.len(), record.len()));
            bytes.extend_from_slice(&record);
        }
        if !bytes.is_empty() {
            let digest = ContentId::of("pages sim segment", &bytes);
            self.segments.push(Segment { bytes, digest, sealed: false, proved: self.boot, refused: false });
        }
        self.roots.append(&mut self.pending_roots);
    }

    /// A barrier over every segment, then the flip that says so (the exit tail).
    fn seal_all(&mut self) {
        for segment in self.segments.iter_mut() {
            segment.sealed = true;
        }
    }

    /// Segment `id` torn from byte `cut` on: zeros after it, as a write cut by a crash leaves
    /// a block it never reached. Recorded in [`Store::torn`] when a byte changed.
    fn tear(&mut self, id: usize, cut: usize) {
        let segment = &mut self.segments[id];
        let cut = cut.min(segment.bytes.len());
        if segment.bytes[cut..].iter().any(|&b| b != 0) {
            self.torn.insert(id);
        }
        segment.bytes[cut..].fill(0);
    }

    /// A crash: a new boot; what no commit made durable is gone; each unsealed segment kept to
    /// a point the tape draws; then compaction, the worst case: every record no root names goes.
    fn crash_and_compact(&mut self, tape: &Tape) {
        self.boot += 1;
        self.pending.clear();
        self.pending_roots.clear();
        for id in 0..self.segments.len() {
            let segment = &self.segments[id];
            if segment.sealed || segment.refused || !tape.one_in(2, "an unsealed segment torn") {
                continue;
            }
            let cut = tape.index(segment.bytes.len() + 1, "where the tear begins");
            self.tear(id, cut);
        }
        self.compact();
    }

    fn compact(&mut self) {
        let named: BTreeSet<Key> = self.roots.values().flatten().copied().collect();
        self.records.retain(|key, _| named.contains(key));
    }

    /// The store's proof of segment `id` for this boot (blaze-cas plain verified.rs): proved
    /// when written or checked whole in this boot, or sealed; else checked whole now, once,
    /// and refused by name when its bytes are not its digest's.
    fn prove(&mut self, id: usize, plant: Plant, counts: &mut Counts) -> Result<SimProof, usize> {
        let boot = self.boot;
        let segment = &mut self.segments[id];
        if segment.refused {
            return Err(id);
        }
        let recorded = segment.proved == boot || plant == Plant::BootIgnored;
        if recorded || segment.sealed {
            return Ok(SimProof);
        }
        counts.hashed += sat_u64(segment.bytes.len());
        if ContentId::of("pages sim segment", &segment.bytes) != segment.digest {
            // Refused whole and set aside: a later put of one of its records writes it again
            // ([`Store::commit`]); a root still naming it is refused again, by the same name.
            segment.refused = true;
            return Err(id);
        }
        segment.proved = boot;
        Ok(SimProof)
    }

    /// The record at `key` by its segment's proof: `None` when the store has none.
    fn get(&mut self, key: Key, plant: Plant, counts: &mut Counts) -> Option<Result<(SimProof, (usize, usize, usize)), usize>> {
        let place = *self.records.get(&key)?;
        Some(self.prove(place.0, plant, counts).map(|proof| (proof, place)))
    }

    fn bytes(&self, (id, at, len): (usize, usize, usize)) -> &[u8] {
        &self.segments[id].bytes[at..at + len]
    }

    /// The checkout's answer, every record by its segment's proof, the pages hashing nothing.
    /// A record the pages accepted that is not its key's bytes is the oracle's failure.
    fn read(&mut self, plant: Plant) -> Result<(Outcome, Counts), Broke> {
        let mut counts = Counts::default();
        let Some(&root) = self.roots.get(ROOT_NAME).and_then(|keys| keys.first()) else {
            return Ok((Outcome::Nothing, counts));
        };
        // Every record the answer reaches, proved first (the store's work), then read in place.
        let mut places = BTreeMap::new();
        let root_place = match self.get(root, plant, &mut counts) {
            None => return Ok((Outcome::Pages(PagesError::Missing { page: crate::pages::ROOT_PAGE, key: root }), counts)),
            Some(Err(segment)) => return Ok((Outcome::Refused { segment }, counts)),
            Some(Ok((_, place))) => place,
        };
        accepted(self, root, root_place)?;
        let directory = match crate::pages::decode_root(Sealed::by_store(root, self.bytes(root_place), SimProof), alloc()) {
            Ok(directory) => directory,
            Err(error) => return Ok((Outcome::Pages(error), counts)),
        };
        places.insert(root, root_place);
        for &key in directory.pages.iter().filter(|key| **key != Key::default()) {
            match self.get(key, plant, &mut counts) {
                None => {}
                Some(Err(segment)) => return Ok((Outcome::Refused { segment }, counts)),
                Some(Ok((_, place))) => {
                    accepted(self, key, place)?;
                    places.insert(key, place);
                }
            }
        }
        let store = &*self;
        let decoded = decode(root, |key| {
            let place = *places.get(&key)?;
            if key != root {
                counts.pages += 1;
                counts.bytes += sat_u64(place.2);
            }
            Some(Ok(Sealed::by_store(key, store.bytes(place), SimProof)))
        }, alloc());
        Ok((decoded.map_or_else(Outcome::Pages, Outcome::Whole), counts))
    }
}

/// The oracle on a record the pages are about to read by the store's proof: its bytes are its
/// key's. The reader never hashes them; the oracle does, to catch a proof that lied.
fn accepted(store: &Store, key: Key, place: (usize, usize, usize)) -> Result<(), Broke> {
    if content_key(store.bytes(place)) == key {
        return Ok(());
    }
    Err(Broke::Oracle(format!(
        "the pages accepted {key:?} by its proof, and its bytes are not its key's: segment {} torn, proved in boot {} and read in boot {}",
        place.0, store.segments[place.0].proved, store.boot,
    )))
}

fn name(kind: Kind, seed: u64, i: u64) -> Name {
    Name::new(kind, ContentId::of("pages sim name", &[seed.to_le_bytes(), i.to_le_bytes()].concat()))
}

fn id(seed: u64, i: u64, what: u8) -> ContentId {
    ContentId::of("pages sim digest", &[seed.to_le_bytes().as_slice(), &i.to_le_bytes(), &[what]].concat())
}

/// An answer of `rows` rows, row `i`'s contents a function of `(seed, version[i])`: big enough
/// to page by several bits, each row read by a few others.
fn answer(rows: &BTreeMap<u64, u64>, seed: u64, serial: u64) -> Kept<'static> {
    let a = alloc();
    let mut kept = Kept::new_in(a);
    kept.answer.serial = Gen(serial);
    let names: StdVec<u64> = rows.keys().copied().collect();
    let mut reader_pairs = Vec::new_in(a);
    for (&i, &version) in rows.iter() {
        let me = name(Kind::ModuleScope, seed, i);
        let file = name(Kind::FileItems, seed, i % 7);
        let mut defines: crate::engine::SVec<'static, (Cell, ContentId)> = Vec::new_in(a);
        for c in 0..u8::try_from(version % 3).require("three fixture cells") {
            defines.push((Cell([c; 16]), id(seed ^ version, i, c)));
            kept.answer.cells.insert(CellId { of: me, cell: Cell([c; 16]) }, (id(seed ^ version, i, c), Gen(serial)));
        }
        let mut reads: crate::engine::SVec<'static, (CellId, ContentId)> = Vec::new_in(a);
        let mut read_ids: StdVec<CellId> = (0..(version % 4))
            .map(|k| {
                let at = usize::try_from(i + k * 13).require("fixture name index") % names.len();
                CellId { of: name(Kind::ModuleScope, seed, names[at]), cell: Cell([0; 16]) }
            })
            .collect();
        read_ids.sort();
        read_ids.dedup();
        for read in read_ids {
            reads.push((read, id(seed, version, 9)));
            reader_pairs.push((read, me));
        }
        let findings = u32::from(version % 5 == 0);
        if findings > 0 {
            kept.answer.with_findings.insert(me);
        }
        let by_cell = crate::engine::by_cell(me, &reads, a).require("the fixture's reads are sorted and each once");
        kept.answer.rows.insert(
            me,
            Row {
                key: Key(id(seed, version, 1)),
                phase: Phase::new(Stage::Names, u16::try_from(i % 3).require("three phases")),
                file,
                source: id(seed, version, 2),
                out: id(seed, version, 3),
                serial: Gen(serial),
                defines,
                reads,
                by_cell,
                findings,
                inline: false,
                failed: false,
            },
        );
        let list = kept.answer.by_file.entry(file).or_insert_with(|| Vec::new_in(a));
        if let Err(at) = list.binary_search(&me) {
            list.insert_shift(at, me);
        }
        // Each file's place, by the file alone (a driver's place is the file's, not a row's).
        let at = i % 7;
        kept.places.insert(file, crate::pages::FilePlace {
            unit: name(Kind::FileItems, seed, 0),
            edition: u8::try_from(at % 3).require("three editions"),
            flags: u8::try_from(at % 4).require("four flags"),
        });
        let cause = match version % 3 {
            0 => Cause::New,
            1 => Cause::KeyMoved,
            _ => Cause::ReadMoved { read: CellId { of: file, cell: Cell([1; 16]) }, was: id(seed, version, 4), now: id(seed, version, 5) },
        };
        kept.causes.insert(me, (Gen(serial), cause));
    }
    kept.answer.readers = crate::engine::Readers::from_pairs(reader_pairs, a);
    kept
}

#[test]
fn whole_publication_rejects_poison_and_future_or_misnamed_entries() {
    let mut kept = answer(&BTreeMap::from([(0, 4)]), 7, 2);
    let task = name(Kind::ModuleScope, 7, 0);
    let encode = |kept: &Kept<'_>| crate::pages::encode(kept, None, alloc());
    let error = PagesError::Magic { page: 0 };
    kept.answer.read_audit = Some(Err(crate::LastError::Pages(error)));
    assert_eq!(encode(&kept).err(), Some(error));
    kept.answer.read_audit = None;
    kept.answer.serial = Gen(1);
    assert!(matches!(encode(&kept), Err(PagesError::Total { field: "future generation", .. })));
    kept.answer.serial = Gen(2);
    let row = kept.answer.rows.get(&task).require("one row");
    let plan = crate::RowFacts::of(row).planned(task);
    kept.answer.owed_tasks.insert(name(Kind::ModuleScope, 7, 1), plan);
    assert!(matches!(encode(&kept), Err(PagesError::Total { field: "owed task name", .. })));
}

#[test]
fn exhaustive_restore_rejects_mixed_directories_and_missing_absent_wakeups() {
    // Version nine observes its own absent selector. Its first definition
    // must still wake this task even though no cell record exists yet.
    let mut kept = answer(&BTreeMap::from([(0, 9)]), 7, 2);
    let task = name(Kind::ModuleScope, 7, 0);
    kept.answer.rows.get_mut(&task).require("one row").reads[0].1 = blaze_drive::key::ABSENT;
    for compact in [false, true] {
        let encoded = if compact {
            crate::pages::encode_compact(&kept, &mut crate::TaskTable::new_in(alloc()), None, alloc())
        } else {
            crate::pages::encode(&kept, None, alloc())
        }.require("two live pages");
        let get = |key| encoded.puts.iter().find(|p| p.0 == key).map(|p| Sealed::hashed(key, &p.1));
        let mut root = crate::pages::decode_root(get(encoded.root).require("root").require("seal"), alloc()).require("directory");
        let restore = |root: &crate::pages::Root<'_>| crate::pages::decode_at(root, get, alloc());
        assert!(restore(&root).is_ok());
        root.serial = Gen(1);
        assert!(matches!(restore(&root), Err(PagesError::Total { field: "future generation", .. })));
        root.serial = Gen(2);
        root.outlines = 1;
        assert!(matches!(restore(&root), Err(PagesError::Total { field: "row summary", .. })));
        root.outlines = 0;
        root.findings.insert(task, 1);
        assert!(matches!(restore(&root), Err(PagesError::Total { field: "row summary", .. })));
        root.findings.remove(&task);
        root.units.push(task);
        assert!(matches!(restore(&root), Err(PagesError::Total { field: "row summary", .. })));
        root.units.clear();
        root.files.insert(task, None);
        assert!(matches!(restore(&root), Err(PagesError::Total { field: "file directory", .. })));
        root.files.remove(&task);
        let file = name(Kind::FileItems, 7, 0);
        let original = root.files.insert(file, None).require("one file");
        assert!(matches!(restore(&root), Err(PagesError::Total { field: "file directory", .. })));
        root.files.insert(file, original);
        let readers = get(root.pages[1]).require("readers").require("seal");
        root.pages[1] = Key::default();
        root.live_pages -= 1;
        root.bytes -= sat_u64(readers.bytes().len());
        assert!(matches!(restore(&root), Err(PagesError::Total { field: "missing reverse edge", .. })));
    }
    kept.answer.readers = crate::engine::Readers::new_in(alloc());
    let mut table = crate::TaskTable::new_in(alloc());
    assert!(matches!(
        crate::pages::encode_compact(&kept, &mut table, None, alloc()),
        Err(PagesError::Total { field: "missing reverse edge", .. })
    ));
    assert_eq!((table.total_slots(), table.cell_count()), (0, 0));
}

#[test]
fn restore_checks_individual_file_claims_even_without_a_directory_digest() {
    let mut kept = answer(&BTreeMap::from([(0, 4), (7, 4)]), 7, 2);
    let file = name(Kind::FileItems, 7, 0);
    let owed = name(Kind::ModuleScope, 7, 7);
    let plan = crate::RowFacts::of(kept.answer.rows.get(&owed).require("member")).planned(owed);
    kept.answer.owed_tasks.insert(owed, plan);
    for compact in [false, true] {
        let mut table = crate::TaskTable::new_in(alloc());
        let encoded = if compact {
            crate::pages::encode_compact(&kept, &mut table, None, alloc())
        } else {
            crate::pages::encode(&kept, None, alloc())
        }.require("partial file");
        let get = |key| encoded.puts.iter().find(|p| p.0 == key).map(|p| Sealed::hashed(key, &p.1));
        let mut root = crate::pages::decode_root(get(encoded.root).require("root").require("seal"), alloc()).require("directory");
        assert_eq!(root.files.get(&file), Some(&None));
        let original = get(root.pages[0]).require("content").require("seal");
        let page = crate::pages::VerifiedPage::open(original, 0, root.bits).require("page");
        let tasks = compact.then_some(&table);
        let members = page.try_file_members(file, tasks).require("members").require("file");
        let mut bad = Vec::from_slice_in(original.bytes(), alloc());
        let start = bad.windows(members.len()).position(|window| window == members).require("members on page");
        // Change only the standing member's wave, keeping the row and file summary intact.
        let width = members.len() / 2;
        let standing = if members[4] == 1 { start } else { start + width };
        bad[standing + 10] ^= 1;
        let replacement = content_key(&bad);
        root.pages[0] = replacement;
        let restore = crate::pages::decode_at(&root, |key| {
            if key == replacement { Some(Sealed::hashed(key, &bad)) } else { get(key) }
        }, alloc());
        assert!(matches!(restore, Err(PagesError::Total { field: "file member claim", .. })));
    }
}

#[test]
fn compact_encoding_cannot_certify_a_stale_observation() {
    let mut kept = answer(&BTreeMap::from([(0, 1)]), 7, 2);
    let task = name(Kind::ModuleScope, 7, 0);
    let id = CellId { of: task, cell: Cell([0; 16]) };
    let (current, moved) = *kept.answer.cells.get(&id).require("defined cell");
    let mut tasks = crate::TaskTable::new_in(alloc());
    assert!(matches!(
        crate::pages::encode_compact(&kept, &mut tasks, None, alloc()),
        Err(PagesError::Total { field: "stale compact observation", .. })
    ));
    assert_eq!((tasks.total_slots(), tasks.cell_count()), (0, 0));
    kept.answer.rows.get_mut(&task).require("one row").serial = Gen(1);
    let encoded = crate::pages::encode_compact(&kept, &mut tasks, None, alloc()).require("move after observation");
    let get = |key| encoded.puts.iter().find(|p| p.0 == key).map(|p| Sealed::hashed(key, &p.1));
    let restored = decode(encoded.root, get, alloc()).require("restore debt");
    assert!(restored.answer.owed_tasks.contains_key(&task));
    let row = kept.answer.rows.get_mut(&task).require("one row");
    row.serial = moved;
    row.reads[0].1 = current;
    assert!(crate::pages::encode_compact(&kept, &mut tasks, None, alloc()).is_ok());
}

#[test]
fn sparse_definitions_need_move_stamps_only_when_observed() {
    let mut kept = answer(&BTreeMap::from([(0, 4)]), 7, 2);
    let task = name(Kind::ModuleScope, 7, 0);
    let id = CellId { of: task, cell: Cell([0; 16]) };
    let (digest, _) = kept.answer.cells.remove(&id).require("one definition");
    for compact in [false, true] {
        let encoded = if compact {
            crate::pages::encode_compact(&kept, &mut crate::TaskTable::new_in(alloc()), None, alloc())
        } else {
            crate::pages::encode(&kept, None, alloc())
        }.require("sparse producer");
        let get = |key| encoded.puts.iter().find(|p| p.0 == key).map(|p| Sealed::hashed(key, &p.1));
        let restored = decode(encoded.root, get, alloc()).require("unobserved cell");
        assert_eq!(restored.answer.cells.get(&id), Some(&(digest, Gen(2))));
    }
    kept.answer.readers.insert(id, task);
    assert!(matches!(crate::pages::encode(&kept, None, alloc()),
        Err(PagesError::Total { field: "missing cell generation", .. })));
    kept.answer.cells.insert(id, (blaze_drive::key::ABSENT, Gen(2)));
    assert!(matches!(crate::pages::encode(&kept, None, alloc()),
        Err(PagesError::Total { field: "cell definition digest", .. })));
}

fn writes(tape: &Tape, plant: Plant) -> Result<(), Broke> {
    let seed = sat_u64(tape.index(1 << 16, "seed"));
    let mut rows: BTreeMap<u64, u64> = (0..sat_u64(tape.index(1200, "rows"))).map(|i| (i, i)).collect();
    let mut store = Store::default();
    let mut committed: Option<Key> = None;
    let mut last_root = None;
    // The last read found the answer whole: every record a root names was proved this boot.
    let mut last_whole = false;
    for serial in 1..2 + sat_u64(tape.index(4, "requests")) {
        // An edit: a few rows changed, removed or added.
        for _ in 0..tape.index(8, "rows edited") {
            let i = sat_u64(tape.index(1300, "the row"));
            match tape.index(3, "how") {
                0 => {
                    rows.remove(&i);
                }
                _ => {
                    rows.insert(i, i + serial * 1000);
                }
            }
        }
        let kept = answer(&rows, seed, serial);
        let encoded = encode_planted(&kept, last_root.as_ref(), plant.pages(), alloc());
        let pins: StdVec<Key> = encoded.pins().collect();
        // The write: each put (an early commit may follow any), the pin, the one commit.
        let steps = encoded.puts.len() + 2;
        let crash_at = match tape.one_in(2, "a crash") {
            true => Some(tape.index(steps + 1, "the crash point")),
            false => None,
        };
        let mut step = 0;
        let mut crashed = false;
        for (key, bytes) in encoded.puts.iter() {
            if crash_at == Some(step) {
                crashed = true;
                break;
            }
            store.pending.insert(*key, bytes.iter().copied().collect());
            step += 1;
            if tape.one_in(3, "an early commit") {
                store.commit();
            }
        }
        if !crashed && crash_at == Some(step) {
            crashed = true;
        }
        if !crashed {
            store.pending_roots.insert(ROOT_NAME, pins);
            step += 1;
            if crash_at == Some(step) {
                crashed = true;
            } else {
                store.commit();
                committed = Some(encoded.root);
            }
        }
        // The exit tail may seal what was written before the crash point (a barrier, a flip).
        if !crashed && tape.one_in(3, "the exit tail seals") {
            store.seal_all();
        }
        // A crash is a new boot; with none the process ends and the next runs in this boot.
        let rebooted = crashed || tape.one_in(4, "a machine crash after the command");
        if rebooted {
            store.crash_and_compact(tape);
        } else {
            store.compact();
        }
        // The read: the last committed answer, whole, or refused naming a torn segment.
        let (outcome, counts) = store.read(plant)?;
        // Every record a root reaches was read whole by the last read or written since: in the
        // same boot, nothing is checked again (rule 77).
        if !rebooted && last_whole && counts.hashed != 0 {
            return Err(Broke::Oracle(format!("request {serial}: a read in the boot of the last one hashed ({}): a proof was not kept", counts.line())));
        }
        last_whole = matches!(outcome, Outcome::Whole(_));
        match (outcome, committed) {
            (Outcome::Nothing, None) => {}
            (Outcome::Whole(read), Some(root)) => {
                let again = crate::pages::encode(&read, None, alloc())
                    .map_err(|why| Broke::Oracle(format!("re-encode restored answer: {why}")))?;
                if again.root != root {
                    return Err(Broke::Oracle(format!("request {serial}: the stored answer reads back as another one than the last committed")));
                }
                let place = store.records[&root];
                last_root = Some(crate::pages::decode_root_hashed(root, store.bytes(place), alloc()).map_err(|error| Broke::Harness(format!("{error}")))?);
            }
            (Outcome::Refused { segment }, Some(_)) => {
                if !store.torn.contains(&segment) {
                    return Err(Broke::Oracle(format!("request {serial}: the read refused segment {segment}, which no crash tore")));
                }
                // Refused by name: the command reports it and answers in full; the next write
                // starts from no answer.
                last_root = None;
                committed = None;
            }
            (Outcome::Pages(error), Some(_) | None) => return Err(Broke::Oracle(format!("request {serial}: after a crash at {crash_at:?} the stored answer does not read: {error}"))),
            // The answer refused before, its rewrite cut by a crash: the root still names it,
            // and it is refused again by the same name.
            (Outcome::Refused { segment }, None) => {
                if !store.torn.contains(&segment) {
                    return Err(Broke::Oracle(format!("request {serial}: the read refused segment {segment}, which no crash tore")));
                }
            }
            (Outcome::Whole(_), None) | (Outcome::Nothing, Some(_)) => {
                return Err(Broke::Oracle(format!("request {serial}: the store's root and the last commit {committed:?} disagree")));
            }
        }
        // The next request starts from what stands, crashed or not.
    }
    Ok(())
}

/// The invariant: a crash at any point of a page-backed answer write leaves the last committed answer whole, pins every live page, and never trusts a segment proof from an earlier boot.
#[test]
fn a_crash_at_any_point_of_a_write_leaves_the_last_committed_answer_whole() {
    check(SimConfig::cases(200), |tape| writes(tape, Plant::None));
}

#[test]
fn the_oracle_catches_pages_not_pinned() {
    control(SimConfig::cases(200), Plant::None, Plant::Pages(PagesPlant::PagesNotPinned), "does not read", writes);
}

/// The planted bug: a segment's proof of an earlier boot taken as this one's. A segment a
/// crash tore is then read unchecked, and the oracle catches a torn page accepted.
#[test]
fn the_oracle_catches_the_boot_ignored() {
    control(SimConfig::cases(300), Plant::None, Plant::BootIgnored, "its bytes are not its key's", writes);
}

/// The cost claim, before and after, on one answer: the old reader hashed every page it read
/// (K = M); this one hashes nothing in the boot that wrote or checked a segment, and after a
/// reboot hashes each reached segment once, at its first read, never again that boot. A
/// segment a crash tore is refused by name; with the boot ignored it would be read.
#[test]
fn a_page_is_hashed_once_a_boot_by_its_segment_and_a_torn_one_is_refused_by_name() {
    let rows: BTreeMap<u64, u64> = (0..900).map(|i| (i, i)).collect();
    let kept = answer(&rows, 5, 1);
    let encoded = crate::pages::encode(&kept, None, alloc()).require("encode whole answer");
    let mut store = Store::default();
    for (key, bytes) in encoded.puts.iter() {
        store.pending.insert(*key, bytes.iter().copied().collect());
    }
    store.pending_roots.insert(ROOT_NAME, encoded.pins().collect());
    store.commit();
    let whole = |outcome: &Outcome| matches!(outcome, Outcome::Whole(read) if crate::pages::encode(read, None, alloc()).require("encode whole answer").root == encoded.root);
    // The boot that wrote it: proved by its manifest row.
    let (outcome, written) = store.read(Plant::None).require("the oracle holds");
    assert!(whole(&outcome), "the answer reads back whole");
    assert!(written.pages > 1 && written.hashed == 0, "{}", written.line());
    // A reboot with the segment unsealed and whole: checked once, then never again this boot.
    store.boot += 1;
    let (outcome, first) = store.read(Plant::None).require("the oracle holds");
    assert!(whole(&outcome));
    let segment_bytes = sat_u64(store.segments[0].bytes.len());
    assert_eq!(first.hashed, segment_bytes, "the first read after a reboot checks the segment whole, once: {}", first.line());
    let (outcome, again) = store.read(Plant::None).require("the oracle holds");
    assert!(whole(&outcome));
    assert_eq!(again.hashed, 0, "a second read of the boot hashes nothing: {}", again.line());
    // Sealed by the exit tail: a reboot checks nothing.
    store.seal_all();
    store.boot += 1;
    let (_, sealed) = store.read(Plant::None).require("the oracle holds");
    assert_eq!(sealed.hashed, 0, "a sealed segment is proved by its seal: {}", sealed.line());
    // Unsealed, torn by a crash in the page past the root: refused by name; with the boot
    // ignored, the torn page is accepted and the oracle says so.
    store.segments[0].sealed = false;
    let page = *encoded.pages.iter().find(|key| **key != Key::default()).require("a page");
    let (_, at, len) = store.records[&page];
    store.tear(0, at + len / 2);
    store.boot += 1;
    let mut planted = Store { boot: store.boot, ..Store::default() };
    planted.segments.push(Segment { bytes: store.segments[0].bytes.clone(), digest: store.segments[0].digest, sealed: false, proved: store.segments[0].proved, refused: false });
    planted.records = store.records.clone();
    planted.roots = store.roots.clone();
    match store.read(Plant::None).require("the oracle holds") {
        (Outcome::Refused { segment: 0 }, counts) => assert_eq!(counts.hashed, segment_bytes, "{}", counts.line()),
        (Outcome::Nothing | Outcome::Whole(_) | Outcome::Refused { .. } | Outcome::Pages(_), _) => {
            panic!("a torn segment of an earlier boot is refused by name")
        }
    }
    let caught = planted.read(Plant::BootIgnored).err().require("the boot ignored reads a torn page, and the oracle catches it");
    assert!(format!("{caught:?}").contains("its bytes are not its key's"), "{caught:?}");
}

#[test]
fn the_history_oracle_catches_files_not_stored() {
    control(SimConfig::cases(300), PagesPlant::None, PagesPlant::FilesDropped, "read back differs in its files", crate::sim::histories_every);
}

/// The file places (D187: the ready edit re-plans an edited file from its place alone) are in
/// the root's bytes and read back equal (rule 26). CONTROLS (rule 23): one place moved gives
/// another root, so the round trip's equality covers them; a place of no planned file is not
/// written, so a root never names one (`read_directory` refuses such a root by name).
#[test]
fn file_places_are_in_the_root_and_read_back_equal() {
    let rows: BTreeMap<u64, u64> = (0..300).map(|i| (i, i)).collect();
    let kept = answer(&rows, 5, 1);
    assert_eq!(kept.places.len(), 7, "the fixture places each of its seven files");
    let encoded = crate::pages::encode(&kept, None, alloc()).require("encode whole answer");
    let records: BTreeMap<Key, StdVec<u8>> = encoded.puts.iter().map(|(key, bytes)| (*key, bytes.iter().copied().collect())).collect();
    let back = decode(encoded.root, |key| records.get(&key).map(|bytes| Sealed::hashed(key, bytes)), alloc()).require("the answer reads back");
    assert!(back.places.iter().eq(kept.places.iter()), "every place reads back as written");
    assert_eq!(crate::pages::encode(&back, None, alloc()).require("encode whole answer").root, encoded.root, "a restore equals the write in bytes (rule 26)");
    let mut moved = answer(&rows, 5, 1);
    let first = *moved.places.keys().next().require("a place");
    moved.places.insert(first, crate::pages::FilePlace { edition: 9, ..*kept.places.get(&first).require("its place") });
    assert_ne!(crate::pages::encode(&moved, None, alloc()).require("encode whole answer").root, encoded.root, "CONTROL: a moved place moves the root, or the round trip sees no place");
    let mut stray = answer(&rows, 5, 1);
    stray.places.insert(name(Kind::FileItems, 5, 999), crate::pages::FilePlace { unit: name(Kind::FileItems, 5, 0), edition: 0, flags: 0 });
    assert_eq!(crate::pages::encode(&stray, None, alloc()).require("encode whole answer").root, encoded.root, "a place of no planned file is not written");
}

/// A flipped bit or a cut page is a typed refusal naming the page, never an answer.
#[test]
fn a_flipped_or_cut_page_is_refused_by_name() {
    let rows: BTreeMap<u64, u64> = (0..900).map(|i| (i, i)).collect();
    let kept = answer(&rows, 3, 1);
    let encoded = crate::pages::encode(&kept, None, alloc()).require("encode whole answer");
    assert!(encoded.bits > 0, "the fixture pages by more than one page");
    let records: BTreeMap<Key, StdVec<u8>> = encoded.puts.iter().map(|(key, bytes)| (*key, bytes.iter().copied().collect())).collect();
    let back = decode(encoded.root, |key| records.get(&key).map(|bytes| Sealed::hashed(key, bytes)), alloc()).require("the answer reads back");
    assert_eq!(crate::pages::encode(&back, None, alloc()).require("encode whole answer").root, encoded.root, "a restore equals the write in bytes (rule 26)");
    let page = *encoded.pages.iter().find(|key| **key != Key::default()).require("a page");
    let index = sat_u32(encoded.pages.iter().position(|key| *key == page).require("its index"));
    // A flipped bit.
    let mut flipped = records.clone();
    flipped.get_mut(&page).require("the page")[40] ^= 1;
    match decode(encoded.root, |key| flipped.get(&key).map(|bytes| Sealed::hashed(key, bytes)), alloc()) {
        Err(PagesError::Digest { page: at, .. }) => assert_eq!(at, index),
        other @ (Ok(_) | Err(_)) => panic!("a flipped page read as {:?}", other.map(|_| ())),
    }
    // A cut page whose key is its own bytes' (so the form's own checks are what refuse it).
    let mut cut = records.get(&page).require("the page").clone();
    cut.truncate(cut.len() - 5);
    assert!(cut.starts_with(PAGE_MAGIC));
    let error = crate::pages::decode_page_for_test(&cut, index, encoded.bits).expect_err("a cut page is refused");
    // BEP4: the start table's last word is the page's length, so a cut is caught at the head.
    assert!(matches!(error, PagesError::Starts { page: at, .. } if at == index), "a cut page fails its start table, got {error:?}");
    // A missing page.
    let mut missing = records.clone();
    missing.remove(&page);
    match decode(encoded.root, |key| missing.get(&key).map(|bytes| Sealed::hashed(key, bytes)), alloc()) {
        Err(PagesError::Missing { page: at, key }) => assert_eq!((at, key), (index, page)),
        other @ (Ok(_) | Err(_)) => panic!("a missing page read as {:?}", other.map(|_| ())),
    }
}

/// Previous persisted roots through `BER8` are rejected by magic before any page is read.
#[test]
fn previous_root_magic_ber4_is_rejected() {
    for old_magic in [b"BER4", b"BER5", b"BER6", b"BER7", b"BER8"] {
        let mut old = StdVec::from(&old_magic[..]);
        old.extend_from_slice(&[0u8; 64]);
        let key = content_key(&old);
        let err = crate::pages::decode_root_hashed(key, &old, alloc())
            .err()
            .require("previous root magic must be rejected");
        assert_eq!(err, PagesError::Magic { page: crate::pages::ROOT_PAGE });
    }
}

/// Previous persisted pages including `BEP8` with incomplete page reach are rejected by magic.
#[test]
fn previous_page_magic_bep5_is_rejected() {
    for old_magic in [b"BEP5", b"BEP6", b"BEP7", b"BEP8"] {
        let mut old_page = StdVec::from(&old_magic[..]);
        old_page.push(1); // bits
        old_page.extend_from_slice(&0u32.to_le_bytes()); // index
        old_page.extend_from_slice(&[0u8; 4 * 12]); // header counts + start[0]
        let sealed = Sealed::hashed(content_key(&old_page), &old_page).require("hashed");
        assert_eq!(
            crate::pages::VerifiedPage::open(sealed, 0, 1).err(),
            Some(PagesError::Magic { page: 0 }),
            "previous page magic must be rejected by VerifiedPage::open"
        );
        assert_eq!(
            crate::pages::VerifiedPage::open_whole(sealed, 0, 1).err(),
            Some(PagesError::Magic { page: 0 }),
            "previous page magic must be rejected by VerifiedPage::open_whole"
        );
    }
}

/// `BEP9` compact SoA + global chunked `TaskTable`/`CellTable` (`BEX2`) eliminates 100% of
/// per-page `names_dict` AND `cells_dict` duplication, delta-varint compresses `ROWS.reads` and
/// `READERS`, stores 16-byte `CELLS` prefixes, and round-trips deterministically (Rule 25 & Rule 26).
#[test]
fn bep7_compact_soa_page_density_and_task_table() {
    let kept = answer(&(0..600).map(|i| (i, i)).collect(), 11, 1);
    let encoded = crate::pages::encode(&kept, None, alloc()).require("encode whole answer");
    let task_puts = sat_usize(encoded.task_puts);
    assert!(task_puts > 0);
    for (key, bytes) in encoded.puts.iter().take(task_puts) {
        assert!(bytes.starts_with(b"BEP9"), "page must use BEP9 magic");
        let mut old = StdVec::from(&bytes[..]);
        old[..4].copy_from_slice(b"BEP8");
        assert_ne!(*key, content_key(&old), "the old page's incomplete reach index must have a distinct owner");
    }
    let a = alloc();
    let mut store: blaze_own::BTreeMap<Key, blaze_own::Vec<u8, _>, _> = blaze_own::BTreeMap::new_in(a);
    for (k, b) in encoded.puts.iter() {
        let mut copy = blaze_own::Vec::with_capacity_in(b.len(), a);
        copy.extend_from_slice(b);
        store.insert(*k, copy);
    }
    let back = decode(encoded.root, |k| store.get(&k).map(|b| Sealed::hashed(k, b)), a).require("decode BEP7");
    assert_eq!(crate::pages::encode(&back, None, a).require("encode whole answer").root, encoded.root);

    // Realistic workspace fixture: 400 body tasks in 4 files sharing 16 common cells and `Cause::New`.
    let mut ws = Kept::new_in(a);
    ws.answer.serial = Gen(1);
    let shared_cells: StdVec<(CellId, ContentId)> = (0..16u64)
        .map(|k| (CellId { of: name(Kind::CrateScope, 7, k / 4), cell: Cell([u8::try_from(k).require("16 shared cells"); 16]) }, id(7, k, 1)))
        .collect();
    for &(cid, dig) in shared_cells.iter() {
        ws.answer.cells.insert(cid, (dig, Gen(1)));
    }
    let mut ws_reader_pairs = Vec::with_capacity_in(400 * shared_cells.len(), a);
    for i in 0..400u64 {
        let me = name(Kind::BodyCheck, 7, i);
        let file = name(Kind::FileItems, 7, i % 4);
        let mut reads = Vec::with_capacity_in(shared_cells.len(), a);
        for &(cid, dig) in shared_cells.iter() {
            reads.push((cid, dig));
            ws_reader_pairs.push((cid, me));
        }
        reads.sort_unstable_by_key(|(c, _)| *c);
        let by_cell = crate::engine::by_cell(me, &reads, a).require("sorted reads");
        ws.answer.rows.insert(
            me,
            Row {
                key: Key(id(7, i, 2)),
                phase: Phase::new(Stage::Bodies, 0),
                file,
                source: id(7, i, 3),
                out: id(7, i, 4),
                serial: Gen(1),
                defines: Vec::new_in(a),
                reads,
                by_cell,
                findings: 0,
                inline: false,
                failed: false,
            },
        );
        ws.causes.insert(me, (Gen(1), Cause::New));
        ws.records.insert(me, Key(id(7, i, 5)));
        ws.answer.by_file.entry(file).or_insert_with(|| Vec::new_in(a)).push(me);
    }
    ws.answer.readers = crate::engine::Readers::from_pairs(ws_reader_pairs, a);
    for members in ws.answer.by_file.values_mut() {
        members.sort_unstable();
    }
    let ws_enc = crate::pages::encode(&ws, None, a).require("encode whole answer");
    let bep5_lower_bound = 932_400u64;
    assert!(
        ws_enc.bytes * 11 <= bep5_lower_bound * 4,
        "self-contained BEP7/BER7 must achieve >= 2.75x compression: got {} bytes vs BEP5 >= {} bytes",
        ws_enc.bytes,
        bep5_lower_bound,
    );

    // Compact TaskTable SoA BEP7/BER7 mode: ZERO per-page names_dict, 4 B/read, 4 B/edge READERS!
    let mut tasks = crate::TaskTable::new_in(a);
    let compact_enc = crate::pages::encode_compact(&ws, &mut tasks, None, a).require("encode_compact");
    assert!(!compact_enc.task_chunks.is_empty(), "compact BER7 must emit BEXT TaskTable chunks");
    let mut compact_store: blaze_own::BTreeMap<Key, blaze_own::Vec<u8, _>, _> = blaze_own::BTreeMap::new_in(a);
    for (k, b) in compact_enc.puts.iter() {
        let mut copy = blaze_own::Vec::with_capacity_in(b.len(), a);
        copy.extend_from_slice(b);
        compact_store.insert(*k, copy);
    }
    let compact_root = crate::pages::decode_root_with(
        Sealed::hashed(compact_enc.root, &compact_store[&compact_enc.root]).require("compact root"),
        |k| compact_store.get(&k).map(|b| Sealed::hashed(k, b)),
        a,
    )
    .require("decode compact root");
    assert!(compact_root.is_compact());
    let mut checked_pages = 0usize;
    for (idx, &pk) in compact_root.pages.iter().enumerate() {
        if pk == Key::default() {
            continue;
        }
        let vp = crate::pages::VerifiedPage::open_whole_compact(
            Sealed::hashed(pk, &compact_store[&pk]).require("compact page"),
            u32::try_from(idx).unwrap_or(u32::MAX),
            compact_root.bits,
            &tasks,
        )
        .require("open_whole_compact");
        assert!(vp.is_compact(), "page {idx} must set PAGE_FLAG_COMPACT");
        assert_eq!(vp.names_dict_len(), 0, "compact page {idx} must have ZERO names_dict entries (100% dedup)");
        assert_eq!(vp.cells_dict_len(), 0, "compact page {idx} must have ZERO cells_dict entries (100% dedup)");
        checked_pages += 1;
    }
    assert!(checked_pages > 0);
    assert!(
        compact_enc.bytes * 4 <= bep5_lower_bound,
        "compact BEP7/BER7 must achieve >= 4.0x compression over BEP5: got {} bytes vs {} bytes ({:.2}x)",
        compact_enc.bytes,
        bep5_lower_bound,
        u64_to_f64(bep5_lower_bound) / u64_to_f64(compact_enc.bytes.max(1)),
    );
    assert!(
        compact_enc.bytes < ws_enc.bytes,
        "compact TaskTable BEP7 ({}) must be strictly smaller than self-contained BEP7 ({})",
        compact_enc.bytes,
        ws_enc.bytes,
    );
    let (decoded_ws, decoded_tasks) =
        crate::pages::decode_compact(compact_enc.root, |k| compact_store.get(&k).map(|b| Sealed::hashed(k, b)), a)
            .require("decode_compact");
    assert_eq!(decoded_ws.answer.rows.len(), ws.answer.rows.len());
    assert_eq!(decoded_ws.answer.readers.edges(), ws.answer.readers.edges());
    assert_eq!(decoded_tasks.live_count(), tasks.live_count());
    for (&cid, &(full_dig, gen_at)) in ws.answer.cells.iter() {
        let (got_dig, got_gen) = decoded_ws.answer.cells.get(&cid).copied().require("decoded cell");
        assert_eq!(&got_dig.0[..16], &crate::pages::digest_prefix16(&full_dig)[..]);
        assert_eq!(got_gen, gen_at);
    }

    let mut ws_store: blaze_own::BTreeMap<Key, blaze_own::Vec<u8, _>, _> = blaze_own::BTreeMap::new_in(a);
    for (k, b) in ws_enc.puts.iter() {
        let mut copy = blaze_own::Vec::with_capacity_in(b.len(), a);
        copy.extend_from_slice(b);
        ws_store.insert(*k, copy);
    }
    let ws_back = decode(ws_enc.root, |k| ws_store.get(&k).map(|b| Sealed::hashed(k, b)), a).require("decode ws BEP7");
    assert_eq!(crate::pages::encode(&ws_back, None, a).require("encode whole answer").root, ws_enc.root);
}

struct MapStored<'a> {
    bits: u8,
    pages: &'a BTreeMap<u32, crate::pages::VerifiedPage<'a>>,
    tasks: Option<&'a crate::TaskTable<'a>>,
    watched: Option<Name>,
    lookups: AtomicUsize,
    reader_lists: AtomicUsize,
}

impl crate::StoredPages for MapStored<'_> {
    fn page(&self, name: Name) -> Result<Option<&crate::pages::VerifiedPage<'_>>, PagesError> {
        Ok(self.pages.get(&crate::pages::content_page_of(name, self.bits)))
    }
    fn page_for(&self, name: Name, ask: crate::Ask) -> Result<Option<&crate::pages::VerifiedPage<'_>>, PagesError> {
        if self.watched == Some(name)
            && matches!(ask, crate::Ask::Row | crate::Ask::Header)
            && self.lookups.fetch_add(1, Ordering::Relaxed) != 0
        {
            return Err(PagesError::Magic { page: crate::pages::content_page_of(name, self.bits) });
        }
        if ask == crate::Ask::Readers {
            self.reader_lists.fetch_add(1, Ordering::Relaxed);
        }
        Ok(self.pages.get(&crate::pages::page_for_ask(name, ask, self.bits)))
    }
    fn task_table(&self) -> Result<Option<&crate::TaskTable<'_>>, PagesError> { Ok(self.tasks) }
    fn finding(&self, _: Name) -> Option<u32> { None }
    fn refusal(&self) -> Option<PagesError> { None }
    fn visit_rows(&self, visit: &mut dyn FnMut(Name) -> Result<(), crate::LastError>) -> Result<(), crate::LastError> {
        for page in self.pages.values() {
            if let Some(tasks) = self.tasks {
                for task in page.row_task_ids() {
                    if let Some(name) = tasks.name_of(task) {
                        visit(name)?;
                    }
                }
            } else {
                for name in page.row_names() {
                    visit(name)?;
                }
            }
        }
        Ok(())
    }
}

#[test]
fn retiring_two_paged_producers_opens_their_shared_reader_once() {
    // Version 4 defines one cell and has no reads. Give row zero both other cells.
    let mut kept = answer(&BTreeMap::from([(0, 4), (1, 4), (2, 4)]), 11, 1);
    let reader = name(Kind::ModuleScope, 11, 0);
    let row = kept.answer.rows.get_mut(&reader).require("shared reader");
    for (&cell, &(digest, _)) in kept.answer.cells.iter() {
        if cell.of != reader {
            row.reads.push((cell, digest));
        }
    }
    assert_eq!(row.reads.len(), 2);
    row.by_cell = crate::engine::by_cell(reader, &row.reads, alloc()).require("reader index");
    kept.answer.readers = crate::engine::Readers::from_rows(&kept.answer.rows, alloc());
    let files: [(Name, &[crate::Planned]); 2] = [1, 2].map(|i| (name(Kind::FileItems, 11, i), &[][..]));
    for compact in [false, true] {
        let mut tasks = crate::TaskTable::new_in(alloc());
        let encoded = if compact {
            crate::pages::encode_compact(&kept, &mut tasks, None, alloc()).require("compact answer")
        } else {
            crate::pages::encode(&kept, None, alloc()).require("encode whole answer")
        };
        let mut pages = BTreeMap::new();
        for (index, &key) in (0u32..).zip(encoded.pages.iter()) {
            if key == Key::default() {
                continue;
            }
            let (_, bytes) = encoded.puts.iter().find(|(k, _)| *k == key).require("cold page");
            let sealed = Sealed::hashed(key, bytes).require("page digest");
            let page = if compact {
                crate::pages::VerifiedPage::open_whole_compact(sealed, index, encoded.bits, &tasks)
            } else {
                crate::pages::VerifiedPage::open_whole(sealed, index, encoded.bits)
            }.require("verified page");
            pages.insert(index, page);
        }
        let stored = MapStored {
            bits: encoded.bits, pages: &pages, tasks: compact.then_some(&tasks),
            watched: Some(reader), lookups: AtomicUsize::new(0), reader_lists: AtomicUsize::new(0),
        };
        let tools = crate::Tools([blaze_drive::key::Tool(ContentId([7; 32])); blaze_drive::key::KINDS]);
        let prior = crate::Answer::from_pages(&stored, Gen(1), alloc());
        let mut engine = crate::Engine::new_in(
            tools, prior, &crate::Edit { files: &files }, crate::Everything, crate::Plant::None, alloc(),
        ).require("retirement");
        let mut candidates = StdVec::new();
        engine.take_candidates(|name| candidates.push(name));
        assert_eq!(candidates, [reader]);
        assert_eq!(stored.reader_lists.load(Ordering::Relaxed), 2, "compact={compact}");
        assert_eq!(stored.lookups.load(Ordering::Relaxed), 1, "compact={compact}");

        // Refuse the next attempt to resolve the same reader. A failed row
        // lookup must propagate even when the store has no sticky refusal.
        let prior = crate::Answer::from_pages(&stored, Gen(1), alloc());
        let result = crate::Engine::new_in(
            tools, prior, &crate::Edit { files: &files }, crate::Everything, crate::Plant::None, alloc(),
        );
        let error = crate::LastError::Pages(PagesError::Magic { page: crate::pages::content_page_of(reader, encoded.bits) });
        assert_eq!(result.err(), Some(crate::EngineError::Last { error }));
    }
}

/// A 65,536-page (`bits = 16`) 2-level 256×256 radix answer round-trips deterministically,
/// `decode_root_with` reads zero page leaf shards, and an incremental 4-page edit reads at most 4
/// leaf shards and writes `<= 45 KiB` of root+leaf+directory metadata (instead of 2.1 MiB flat).
#[test]
fn radix_65536_page_root_round_trips_and_four_page_edit_writes_under_45kb_metadata() {
    // Build a clean 4-page incremental edit using the real `Engine` over `StoredPages`:
    // edit 4 tasks belonging to 4 distinct files (1 task changed per file), each on its own
    // page across 4 distinct leaf shards, with zero changes to `places`, `units`, or `findings`.
    let tools = crate::Tools([blaze_drive::key::Tool(ContentId([7; 32])); blaze_drive::key::KINDS]);
    let mut cold = Kept::new_in(alloc());
    cold.answer.serial = Gen(1);
    let phase = Phase::new(Stage::Bodies, 0);
    let old_source = ContentId([1; 32]);
    let old_rec = Key(ContentId([11; 32]));
    let mut all_files: StdVec<Name> = StdVec::new();
    let mut file_tasks: BTreeMap<Name, StdVec<Name>> = BTreeMap::new();
    for f in 0..32u64 {
        let fl = name(Kind::FileItems, 99, f);
        all_files.push(fl);
        cold.places.insert(fl, crate::pages::FilePlace { unit: name(Kind::Units, 99, 0), edition: 3, flags: 1 });
    }
    for i in 0..320u64 {
        let fl = all_files[usize::try_from(i).require("fixture file index") % all_files.len()];
        let tn = name(Kind::BodyCheck, 99, i);
        file_tasks.entry(fl).or_default().push(tn);
        cold.answer.rows.insert(tn, Row {
            key: tools.key(tn, &old_source), phase, file: fl, source: old_source, out: old_rec.0, serial: Gen(1),
            defines: blaze_own::Vec::new_in(alloc()), reads: blaze_own::Vec::new_in(alloc()), by_cell: blaze_own::Vec::new_in(alloc()),
            findings: 0, inline: false, failed: false,
        });
        cold.causes.insert(tn, (Gen(1), Cause::New));
        cold.records.insert(tn, old_rec);
    }
    for (fl, mut members) in file_tasks {
        members.sort_unstable();
        cold.answer.by_file.insert(fl, blaze_own::Vec::from_slice_in(&members, alloc()));
    }
    let encoded = crate::pages::encode_at_bits(&cold, 16, alloc());
    assert!(encoded.is_radix(), "bits = 16 must use the 2-level radix root");
    assert_eq!(encoded.bits, 16);
    assert!(encoded.pages.is_empty(), "radix encoded keeps flat pages empty (0 bytes)");
    assert_eq!(encoded.page_shards.len(), 256, "65,536 / 256 = 256 leaf shards");
    assert!(!encoded.tree_keys().is_empty(), "tree_keys pins all non-zero shards and dir sub-records");

    let mut store: BTreeMap<Key, StdVec<u8>> = encoded.puts.iter().map(|(k, b)| (*k, b.iter().copied().collect())).collect();

    // Full decode round-trip matches cold encode bit-for-bit.
    let decoded = decode(encoded.root, |key| store.get(&key).map(|bytes| Sealed::hashed(key, bytes)), alloc()).require("radix decode");
    assert_eq!(
        crate::pages::encode_at_bits(&decoded, 16, alloc()).root,
        encoded.root,
        "radix answer round-trips identically (rule 26)"
    );

    // `decode_root_with` reads ONLY the top root + directory sub-records, ZERO `BEX1` leaf shards.
    let mut leaf_reads_at_open = 0usize;
    let root_v1 = crate::pages::decode_root_with(
        Sealed::hashed(encoded.root, &store[&encoded.root]).require("root sealed"),
        |key| {
            let bytes = store.get(&key)?;
            if bytes.starts_with(crate::pages::RADIX_SHARD_MAGIC) {
                leaf_reads_at_open += 1;
            }
            Some(Sealed::hashed(key, bytes))
        },
        alloc(),
    )
    .require("decode radix root");
    assert_eq!(leaf_reads_at_open, 0, "opening radix root must read 0 page leaf shards");
    assert!(root_v1.pages.is_empty(), "radix Root does not materialize 65,536 flat keys");
    assert_eq!(root_v1.page_shards.len(), 256);

    // Pick 3 tasks in one file whose pages + the file's own page are 4 distinct pages across 4
    // distinct leaf shards -> editing those 3 tasks touches EXACTLY 4 task pages (3 task pages + 1
    // file page) in 4 distinct leaf shards, and 1 file-directory shard (places & summary unchanged)!
    let chosen_file = all_files[0];
    let mut picked_tasks: StdVec<Name> = StdVec::new();
    let mut used_shards: BTreeSet<usize> = BTreeSet::new();
    let file_page = crate::pages::content_page_of(chosen_file, 16);
    used_shards.insert(crate::pages::Root::shard_of(sat_usize(file_page)).0);
    for &tn in cold.answer.by_file[&chosen_file].iter() {
        let p = crate::pages::content_page_of(tn, 16);
        let (s, _) = crate::pages::Root::shard_of(sat_usize(p));
        if used_shards.insert(s) {
            picked_tasks.push(tn);
            if picked_tasks.len() == 3 {
                break;
            }
        }
    }
    assert_eq!(picked_tasks.len(), 3, "must find 3 tasks in chosen_file across 3 distinct leaf shards");

    // Pre-open ONLY the pages for our chosen file + its members.
    let mut preloaded_pages: BTreeMap<u32, crate::pages::VerifiedPage<'_>> = BTreeMap::new();
    let mut preload = |p_idx: u32| {
        if preloaded_pages.contains_key(&p_idx) {
            return;
        }
        let (shard_idx, slot_idx) = crate::pages::Root::shard_of(sat_usize(p_idx));
        let shard_key = root_v1.page_shards[shard_idx];
        if shard_key == Key::default() {
            return;
        }
        let shard = crate::pages::decode_radix_shard(
            Sealed::hashed(shard_key, &store[&shard_key]).require("shard"),
            sat_u32(shard_idx),
            root_v1.bits,
            alloc(),
        )
        .require("decode shard");
        let page_key = shard.keys[slot_idx];
        if page_key != Key::default() {
            let vp = crate::pages::VerifiedPage::open(
                Sealed::hashed(page_key, &store[&page_key]).require("page"),
                p_idx,
                root_v1.bits,
            )
            .require("open page");
            preloaded_pages.insert(p_idx, vp);
        }
    };
    preload(file_page);
    for &tn in cold.answer.by_file[&chosen_file].iter() {
        preload(crate::pages::content_page_of(tn, 16));
    }

    let stored_view = MapStored {
        bits: 16, pages: &preloaded_pages, tasks: None, watched: None,
        lookups: AtomicUsize::new(0), reader_lists: AtomicUsize::new(0),
    };
    let new_source = ContentId([2; 32]);
    let new_rec = Key(ContentId([22; 32]));
    let mut members: StdVec<crate::Planned> = StdVec::new();
    for &tn in cold.answer.by_file[&chosen_file].iter() {
        let src = if picked_tasks.contains(&tn) { new_source } else { old_source };
        members.push(crate::Planned { name: tn, phase, file: chosen_file, source: src });
    }
    members.sort_unstable_by_key(|p| p.name);
    let edit = crate::Edit { files: &[(chosen_file, &members)] };
    let mut eng = crate::Engine::new_in(tools, crate::Answer::from_pages(&stored_view, Gen(1), alloc()), &edit, crate::Everything, crate::Plant::None, alloc()).require("engine");
    assert_eq!(eng.next_phase().require("phase"), Some(phase));
    assert_eq!(eng.tasks().len(), 3);
    let mut batch = crate::Buffer::new_in(alloc());
    let mut payloads = blaze_own::BTreeMap::new_in(alloc());
    for task in eng.tasks() {
        batch.done.push(crate::Done {
            name: task.planned.name, key: task.key, out: new_rec.0,
            defines: blaze_own::Vec::new_in(alloc()), reads: blaze_own::Vec::new_in(alloc()),
            findings: 0, failed: false,
        });
        payloads.insert(task.planned.name, new_rec);
    }
    eng.merge(core::slice::from_mut(&mut batch)).require("merge");
    assert_eq!(eng.next_phase().require("settled"), None);
    let crate::Finished { answer: edit_answer, causes: edit_causes, .. } = eng.finish().require("finish");
    let edit_kept = Kept::after(blaze_own::BTreeMap::new_in(alloc()), edit_answer, &edit_causes, payloads);

    let mut shards_fetched = 0usize;
    let edited = crate::pages::encode_changes_radix(
        &edit_kept,
        &root_v1,
        alloc(),
        |key| {
            let bytes = store.get(&key)?;
            if bytes.starts_with(crate::pages::RADIX_SHARD_MAGIC) {
                shards_fetched += 1;
            }
            Some(Sealed::hashed(key, bytes))
        },
        |jobs| {
            let mut out = blaze_own::Vec::with_capacity_in(jobs.len(), alloc());
            for job in jobs {
                out.push(job.run(alloc()));
            }
            out
        },
    )
    .require("incremental radix encode");

    assert_eq!(shards_fetched, 4, "4-page edit across 4 shards must fetch only those 4 leaf shards");
    assert_eq!(edited.task_puts, 4, "only the 4 changed task pages (3 tasks + 1 file) were written");
    let task_puts = sat_usize(edited.task_puts);
    let meta_bytes: usize = edited.puts[task_puts..].iter().map(|(_, b)| b.len()).sum();
    // 4 leaf shards (4 * 8,201 = 32,804 B) + 1 file shard (~300 B) + 1 top root (~8,814 B) = ~41.9 KiB <= 45 KiB!
    // (places, summary, and the other 15 file shards were UNCHANGED -> 0 bytes written!)
    assert!(
        meta_bytes <= 45 * 1024,
        "4-page edit metadata must be <= 45 KiB (got {meta_bytes} bytes; flat was 2,097+ KiB)"
    );
    assert_eq!(edited.page_deltas.as_ref().map(|d| d.len()), Some(4), "exact 4 page deltas reported");

    // Release borrows of `store` from `preloaded_pages` / `edit_kept`, then insert the new puts
    // and assert full decode round-trips to the exact same root key as a cold `encode_at_bits`.
    drop(edit_kept);
    drop(edit_causes);
    drop(stored_view);
    drop(preloaded_pages);
    for (k, b) in edited.puts.iter() {
        store.insert(*k, b.iter().copied().collect());
    }
    let restored = decode(edited.root, |key| store.get(&key).map(|bytes| Sealed::hashed(key, bytes)), alloc()).require("decode edited radix answer");
    assert_eq!(
        crate::pages::encode_at_bits(&restored, 16, alloc()).root,
        edited.root,
        "incremental radix edit produces the exact same root key as a cold encode"
    );
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum CompactBug {
    None,
    DropBloomBit,
    StaleTaskIdReuse,
    SkipGenerationBump,
}

/// Rule-43 `blaze-sim` DST verifying `BEP7`/`BER7` compact SoA pages + global chunked `BEXT`
/// `TaskTable` (append-only tombstones, dirty-only chunk rewrites) + generation-checked
/// `ROWS.reads` (`cell.moved_at <= row.serial`) + 16-byte `CELLS` prefixes + `ModBloom` forward
/// wake + store crash/compaction against an unpruned in-memory `Answer` oracle.
fn compact_bep7_dst(tape: &Tape, bug: CompactBug) -> Result<(), Broke> {
    let a = alloc();
    let seed = sat_u64(tape.index(1 << 16, "compact dst seed"));
    let sym_count = 32usize;
    let sym_hashes: StdVec<u64> = (0..sym_count)
        .map(|s| {
            let dig = ContentId::of("compact dst sym", &[seed.to_le_bytes().as_slice(), &sat_u64(s).to_le_bytes()].concat());
            let mut w = [0u8; 8];
            w.copy_from_slice(&dig.0[..8]);
            u64::from_le_bytes(w)
        })
        .collect();

    let table_plant = match bug {
        CompactBug::StaleTaskIdReuse => crate::TaskTablePlant::StaleTaskIdReuse,
        CompactBug::None | CompactBug::DropBloomBit | CompactBug::SkipGenerationBump => crate::TaskTablePlant::None,
    };
    let engine_plant = match bug {
        CompactBug::DropBloomBit => crate::Plant::DropBloomBit,
        CompactBug::SkipGenerationBump => crate::Plant::SkipGenerationBump,
        CompactBug::None | CompactBug::StaleTaskIdReuse => crate::Plant::None,
    };

    let mut tasks = crate::TaskTable::with_plant_in(table_plant, a);
    let mut store: BTreeMap<Key, StdVec<u8>> = BTreeMap::new();
    let mut last_root: Option<crate::pages::Root<'static>> = None;
    let mut last_root_key: Option<Key> = None;

    // Unpruned in-memory oracle state across requests.
    let mod_owner = name(Kind::ModuleScope, seed, 0);
    let mod_cell = CellId { of: mod_owner, cell: Cell([0xAA; 16]) };
    let mut mod_digest = id(seed, 0, 1);
    let mut mod_moved_at = Gen(1);
    let mut next_id = 10u64;
    // Live reader tasks: task_num -> (row_serial, seen_digest, queried_symbols)
    let mut live_readers: BTreeMap<u64, (Gen, ContentId, StdVec<usize>)> = BTreeMap::new();
    // Historical retired TaskId -> original Name (to verify append-only tombstone immutability).
    let mut retired_ids: BTreeMap<crate::TaskId, Name> = BTreeMap::new();

    let initial_readers = 12 + tape.index(20, "initial readers");
    for _ in 0..initial_readers {
        let tid_num = next_id;
        next_id += 1;
        let k = 2 + tape.index(3, "reader sym count");
        let mut syms = StdVec::with_capacity(k);
        for _ in 0..k {
            syms.push(tape.index(sym_count, "initial sym"));
        }
        live_readers.insert(tid_num, (Gen(1), mod_digest, syms));
    }

    let requests = 3 + sat_u64(tape.index(4, "compact requests"));
    for serial in 1..=requests {
        // 1. Mutate a module symbol on requests > 1.
        let mutated_sym = tape.index(sym_count, "mutated sym");
        let mut cell_changed = false;
        if serial > 1 && tape.one_in(2, "mutate module cell") {
            let next_dig = id(seed ^ serial, sat_u64(mutated_sym), 77);
            if next_dig != mod_digest {
                mod_digest = next_dig;
                cell_changed = true;
                if bug != CompactBug::SkipGenerationBump {
                    mod_moved_at = Gen(serial);
                }
            }
        }

        // 2. Retire 1..=2 readers (tombstoning their TaskIds) and add 1..=2 new readers.
        if serial > 1 && live_readers.len() > 4 {
            let retire_count = 1 + tape.index(2, "retire count");
            for _ in 0..retire_count {
                let keys: StdVec<u64> = live_readers.keys().copied().collect();
                if keys.len() <= 2 {
                    break;
                }
                let victim_num = keys[tape.index(keys.len(), "retire victim")];
                live_readers.remove(&victim_num);
                let victim_name = name(Kind::BodyCheck, seed, victim_num);
                if let Some(old_tid) = tasks.id_of(victim_name) {
                    let _ = tasks.tombstone(victim_name);
                    retired_ids.insert(old_tid, victim_name);
                }
            }
            let add_count = 1 + tape.index(2, "add count");
            for _ in 0..add_count {
                let tid_num = next_id;
                next_id += 1;
                let k = 2 + tape.index(3, "new reader syms");
                let mut syms = StdVec::with_capacity(k);
                for _ in 0..k {
                    syms.push(tape.index(sym_count, "new sym"));
                }
                live_readers.insert(tid_num, (Gen(serial), mod_digest, syms));
            }
        }

        // 3. Build unpruned oracle `Kept` for this request.
        let mut kept = Kept::new_in(a);
        kept.answer.serial = Gen(serial);
        kept.answer.cells.insert(mod_cell, (mod_digest, mod_moved_at));
        let mod_file = name(Kind::FileItems, seed, 0);
        let mut mod_defines = Vec::new_in(a);
        mod_defines.push((mod_cell.cell, mod_digest));
        kept.answer.rows.insert(
            mod_owner,
            Row {
                key: Key(id(seed, serial, 10)),
                phase: Phase::new(Stage::Names, 0),
                file: mod_file,
                source: id(seed, serial, 11),
                out: mod_digest,
                serial: Gen(serial),
                defines: mod_defines,
                reads: Vec::new_in(a),
                by_cell: Vec::new_in(a),
                findings: 0,
                inline: false,
                failed: false,
            },
        );
        kept.causes.insert(mod_owner, (Gen(serial), Cause::New));
        kept.records.insert(mod_owner, Key(id(seed, serial, 12)));
        kept.answer.by_file.entry(mod_file).or_insert_with(|| Vec::new_in(a)).push(mod_owner);
        kept.places.insert(mod_file, crate::pages::FilePlace { unit: mod_file, edition: 3, flags: 0 });

        let mut reader_pairs = Vec::new_in(a);
        for (&rnum, &(row_serial, seen_dig, ref syms)) in live_readers.iter() {
            let rname = name(Kind::BodyCheck, seed, rnum);
            let rfile = name(Kind::FileItems, seed, 1 + (rnum % 3));
            let mut bloom = crate::ModBloom::EMPTY;
            for &s in syms.iter() {
                bloom.insert_hash(sym_hashes[s]);
            }
            let mut reads = Vec::new_in(a);
            reads.push((mod_cell, seen_dig));
            let by_cell = crate::engine::by_cell(rname, &reads, a).require("single read");
            kept.answer.rows.insert(
                rname,
                Row {
                    key: Key(id(seed, rnum, 20)),
                    phase: Phase::new(Stage::Bodies, 0),
                    file: rfile,
                    source: id(seed, rnum, 21),
                    out: id(seed, rnum, 22),
                    serial: row_serial,
                    defines: Vec::new_in(a),
                    reads,
                    by_cell,
                    findings: 0,
                    inline: false,
                    failed: false,
                },
            );
            kept.causes.insert(rname, (row_serial, Cause::New));
            kept.records.insert(rname, Key(id(seed, rnum, 23)));
            kept.answer.by_file.entry(rfile).or_insert_with(|| Vec::new_in(a)).push(rname);
            kept.places.insert(rfile, crate::pages::FilePlace { unit: mod_file, edition: 3, flags: 1 });
            reader_pairs.push((mod_cell, rname));
            kept.answer.reader_blooms.insert((mod_cell, rname), bloom);
        }
        kept.answer.readers = crate::engine::Readers::from_pairs(reader_pairs, a);
        for members in kept.answer.by_file.values_mut() {
            members.sort_unstable();
        }

        // 4. Encode compact BER7/BEP7 + dirty BEXT chunks.
        let encoded = crate::pages::encode_compact(&kept, &mut tasks, last_root.as_ref(), a)
            .map_err(|e| Broke::Oracle(format!("request {serial}: encode_compact failed: {e}")))?;

        // Check append-only tombstone immutability (catches StaleTaskIdReuse immediately!).
        for (&old_tid, &old_name) in retired_ids.iter() {
            if tasks.raw_name_of(old_tid) != Some(old_name) || tasks.is_live(old_tid) {
                return Err(Broke::Oracle(format!(
                    "request {serial}: stale TaskId reuse detected: {old_tid:?} was retired from {old_name:?} but now resolves to {:?} (live={})",
                    tasks.raw_name_of(old_tid),
                    tasks.is_live(old_tid),
                )));
            }
        }

        // Simulate durable puts with optional mid-write crash (before root flip).
        let crashed = serial > 1 && last_root_key.is_some() && tape.one_in(4, "crash before compact root flip");
        if crashed {
            // Crash before commit: write only a prefix of puts, do NOT flip root; last_root_key must still decode cleanly!
            let cut = tape.index(encoded.puts.len().max(1), "compact crash cut");
            for (k, bytes) in encoded.puts.iter().take(cut) {
                store.insert(*k, bytes.iter().copied().collect());
            }
            let prev_key = last_root_key.require("checked Some");
            let (_prev_kept, _prev_tasks) = crate::pages::decode_compact(
                prev_key,
                |k| store.get(&k).map(|b| Sealed::hashed(k, b)),
                a,
            )
            .map_err(|e| Broke::Oracle(format!("request {serial}: crash broke previous committed compact root: {e}")))?;
            continue;
        }

        for (k, bytes) in encoded.puts.iter() {
            store.insert(*k, bytes.iter().copied().collect());
        }
        // Compaction: keep ONLY keys pinned by `encoded.pins()`.
        let pinned: BTreeSet<Key> = encoded.pins().collect();
        store.retain(|k, _| pinned.contains(k));
        last_root_key = Some(encoded.root);

        // 5. Decode compact root + TaskTable + pages and verify every invariant against the oracle!
        let root_decoded = crate::pages::decode_root_with(
            Sealed::hashed(encoded.root, &store[&encoded.root]).require("sealed compact root"),
            |k| store.get(&k).map(|b| Sealed::hashed(k, b)),
            a,
        )
        .map_err(|e| Broke::Oracle(format!("request {serial}: decode_root_with failed: {e}")))?;
        if !root_decoded.is_compact() {
            return Err(Broke::Oracle(format!("request {serial}: compact root missing compact flag")));
        }

        let (decoded, decoded_tasks) = crate::pages::decode_compact(
            encoded.root,
            |k| store.get(&k).map(|b| Sealed::hashed(k, b)),
            a,
        )
        .map_err(|e| Broke::Oracle(format!("request {serial}: decode_compact failed: {e}")))?;

        if decoded.answer.rows.len() != kept.answer.rows.len() {
            return Err(Broke::Oracle(format!(
                "request {serial}: decoded row count {} != oracle {}",
                decoded.answer.rows.len(),
                kept.answer.rows.len()
            )));
        }
        if decoded.answer.readers.edges() != kept.answer.readers.edges() {
            return Err(Broke::Oracle(format!(
                "request {serial}: decoded reader edges {} != oracle {}",
                decoded.answer.readers.edges(),
                kept.answer.readers.edges()
            )));
        }
        if decoded.answer.reader_blooms != kept.answer.reader_blooms {
            return Err(Broke::Oracle(format!("request {serial}: decoded reader_blooms differ from oracle")));
        }

        // Verify compact cell prefix & generation-checked staleness rule (`cell.moved_at <= row.serial`)!
        let cell_page_idx = crate::pages::content_page_of(mod_cell.of, root_decoded.bits);
        let cell_page_key = root_decoded.pages[sat_usize(cell_page_idx)];
        let cell_vp = crate::pages::VerifiedPage::open_whole_compact(
            Sealed::hashed(cell_page_key, &store[&cell_page_key]).require("cell page"),
            cell_page_idx,
            root_decoded.bits,
            &decoded_tasks,
        )
        .map_err(|e| Broke::Oracle(format!("request {serial}: open_whole_compact cell page failed: {e}")))?;
        if cell_vp.names_dict_len() != 0 {
            return Err(Broke::Oracle(format!("request {serial}: compact cell page had non-empty names_dict")));
        }
        let (got_prefix, got_moved_at) = cell_vp
            .cell_prefix(&mod_cell, Some(&decoded_tasks))
            .ok_or_else(|| Broke::Oracle(format!("request {serial}: mod_cell missing from compact page")))?;
        if got_prefix != crate::pages::digest_prefix16(&mod_digest) {
            return Err(Broke::Oracle(format!("request {serial}: cell 16-byte prefix mismatch")));
        }
        // Generation-checked rule check (catches SkipGenerationBump immediately!):
        if cell_changed {
            for (&rnum, &(row_serial, seen_dig, _)) in live_readers.iter() {
                if seen_dig != mod_digest && got_moved_at <= row_serial {
                    return Err(Broke::Oracle(format!(
                        "request {serial}: generation check stale row! reader {rnum} saw old digest at {row_serial:?} but cell moved_at={got_moved_at:?} <= row.serial"
                    )));
                }
            }
        }

        // Verify SoA READERS Bloom-filtered wake directly from the compact BEP7 page (catches DropBloomBit)!
        let rpage_idx = crate::pages::readers_page_of(&mod_cell, root_decoded.bits);
        let rpage_key = root_decoded.pages[sat_usize(rpage_idx)];
        let rpage = crate::pages::VerifiedPage::open_whole_compact(
            Sealed::hashed(rpage_key, &store[&rpage_key]).require("readers page"),
            rpage_idx,
            root_decoded.bits,
            &decoded_tasks,
        )
        .map_err(|e| Broke::Oracle(format!("request {serial}: open_whole_compact readers page failed: {e}")))?;
        if rpage.names_dict_len() != 0 {
            return Err(Broke::Oracle(format!("request {serial}: compact readers page had non-empty names_dict")));
        }
        let delta = crate::CellDelta::masked(mod_cell, crate::ModBloom::bit_for_hash(sym_hashes[mutated_sym]).0)
            .with_plant(engine_plant);
        let mut woken = crate::last::guard_column(blaze_own::cap::Vec::new(), a.local());
        with alloc = a.local() {
            rpage.wake_with_mask(delta, Some(&decoded_tasks), &mut woken)
                .map_err(|why| Broke::Harness(format!("collect matching readers: {why}")))?;
        }
        let woken_set: BTreeSet<Name> = woken.iter().copied().collect();
        for (&rnum, &(_, _, ref syms)) in live_readers.iter() {
            let rname = name(Kind::BodyCheck, seed, rnum);
            if syms.contains(&mutated_sym) && !woken_set.contains(&rname) {
                return Err(Broke::Oracle(format!(
                    "request {serial}: compact BEP7 wake_with_mask false negative for reader {rname:?} on sym {mutated_sym}"
                )));
            }
        }

        last_root = Some(root_decoded);
    }
    Ok(())
}

#[test]
fn bep7_compact_task_table_and_bloom_wake_dst() {
    check(SimConfig::cases(200), |tape| compact_bep7_dst(tape, CompactBug::None));
}

#[test]
fn control_drop_bloom_bit_is_caught() {
    control(
        SimConfig::cases(200),
        CompactBug::None,
        CompactBug::DropBloomBit,
        "false negative",
        compact_bep7_dst,
    );
}

#[test]
fn control_stale_task_id_reuse_is_caught() {
    control(
        SimConfig::cases(200),
        CompactBug::None,
        CompactBug::StaleTaskIdReuse,
        "stale TaskId reuse",
        compact_bep7_dst,
    );
}

#[test]
fn control_skip_generation_bump_is_caught() {
    control(
        SimConfig::cases(200),
        CompactBug::None,
        CompactBug::SkipGenerationBump,
        "stale compact observation",
        compact_bep7_dst,
    );
}

/// Realistic `scripts`-proportioned scale benchmark: 10,000 tasks, 40,000 unique cells,
/// 3,000,000 read edges (300 reads/task, mix of hot shared core/bstd cells + module cells,
/// plus sparse `ModBloom`s on 2% of cells). Measures exact total bytes, page count, bits,
/// task-chunk bytes, and single-core encode wall time (`ms`, cold).
#[test]
#[ignore = "scale benchmark: run explicitly with --release -- --ignored --nocapture"]
fn bench_compact_answer_scale() {
    let a = alloc();
    let n_files: u64 = 200;
    let n_tasks: u64 = 10_000;
    let cells_per_task: u64 = 4;
    let reads_per_task: usize = 300;
    let n_cells = usize::try_from(n_tasks * cells_per_task).require("fixture cell count"); // 40,000 unique cells

    let mut kept = Kept::new_in(a);
    kept.answer.serial = Gen(1);

    let files: StdVec<Name> = (0..n_files).map(|f| name(Kind::FileItems, 42, f)).collect();
    let tasks_names: StdVec<Name> = (0..n_tasks).map(|t| name(Kind::BodyCheck, 42, t)).collect();
    let mut all_cells: StdVec<(CellId, ContentId)> = StdVec::with_capacity(n_cells);
    for (ti, &tn) in tasks_names.iter().enumerate() {
        for c in 0..cells_per_task {
            let mut raw = [0u8; 16];
            raw[..8].copy_from_slice(&sat_u64(ti).to_le_bytes());
            raw[8..].copy_from_slice(&c.to_le_bytes());
            let cid = CellId { of: tn, cell: Cell(raw) };
            let dig = id(42, sat_u64(ti), u8::try_from(c).require("four cells per task") + 10);
            all_cells.push((cid, dig));
            kept.answer.cells.insert(cid, (dig, Gen(1)));
        }
    }

    let cells_per_task = usize::try_from(cells_per_task).require("four cells per task");
    let mut reader_pairs: Vec<(CellId, Name), _> = Vec::with_capacity_in(tasks_names.len() * reads_per_task, a);
    for (ti, &tn) in tasks_names.iter().enumerate() {
        let file = files[ti % files.len()];
        let mut defines = Vec::with_capacity_in(cells_per_task, a);
        for c in 0..cells_per_task {
            let (cid, dig) = all_cells[ti * cells_per_task + c];
            defines.push((cid.cell, dig));
        }
        defines.sort_unstable_by_key(|(c, _)| *c);

        // Mix of 150 hot shared core/bstd cells (indices 0..4000) + 150 local crate/module cells.
        let mut reads = Vec::with_capacity_in(reads_per_task, a);
        let base_hot = (ti * 7) % 3_500;
        for k in 0..150usize {
            let idx = (base_hot + k * 3) % 4_000;
            let (cid, dig) = all_cells[idx];
            reads.push((cid, dig));
            reader_pairs.push((cid, tn));
        }
        let crate_base = (ti / 50) * 200; // 50 tasks per crate -> 200 cells per crate
        for k in 0..150usize {
            let idx = (crate_base + (ti * 13 + k) % 400) % n_cells;
            let (cid, dig) = all_cells[idx];
            reads.push((cid, dig));
            reader_pairs.push((cid, tn));
        }
        reads.sort_unstable_by_key(|(c, _)| *c);
        reads.dedup_by_key(|(c, _)| *c);
        let by_cell = crate::engine::by_cell(tn, &reads, a).require("sorted reads");

        // Sparse ModBlooms: 2% of hot cells, 15% of their readers have non-ALL blooms.
        if ti % 7 == 0 {
            for &(cid, _) in reads.iter().take(6) {
                kept.answer.reader_blooms.insert((cid, tn), crate::ModBloom(1u128 << (ti % 128)));
            }
        }

        kept.answer.rows.insert(
            tn,
            Row {
                key: Key(id(42, sat_u64(ti), 1)),
                phase: Phase::new(Stage::Bodies, 0),
                file,
                source: id(42, sat_u64(ti), 2),
                out: id(42, sat_u64(ti), 3),
                serial: Gen(1),
                defines,
                reads,
                by_cell,
                findings: 0,
                inline: false,
                failed: false,
            },
        );
        kept.causes.insert(tn, (Gen(1), Cause::New));
        kept.records.insert(tn, Key(id(42, sat_u64(ti), 1)));
        kept.answer.by_file.entry(file).or_insert_with(|| Vec::new_in(a)).push(tn);
    }
    // Rebuild reader_pairs strictly from deduped rows so oracle matches exact edge count.
    reader_pairs.clear();
    let mut total_reads = 0usize;
    for (&tn, row) in kept.answer.rows.iter() {
        total_reads += row.reads.len();
        for &(cid, _) in row.reads.iter() {
            reader_pairs.push((cid, tn));
        }
    }
    kept.answer.readers = crate::engine::Readers::from_pairs(reader_pairs, a);
    for members in kept.answer.by_file.values_mut() {
        members.sort_unstable();
    }

    let mut tasks = crate::TaskTable::new_in(a);
    let encoded = crate::pages::encode_compact(&kept, &mut tasks, None, a).require("encode_compact");

    let total_put_bytes: u64 = encoded.puts.iter().map(|(_, b)| sat_u64(b.len())).sum();
    let chunk_bytes: u64 = encoded
        .puts
        .iter()
        .filter(|(k, _)| encoded.task_chunks.contains(k))
        .map(|(_, b)| sat_u64(b.len()))
        .sum();
    let task_page_bytes: u64 = encoded.puts.iter().take(sat_usize(encoded.task_puts)).map(|(_, b)| sat_u64(b.len())).sum();
    let mut sum_cells_dict_bytes = 0u64;
    let mut sum_ids_dict_bytes = 0u64;
    let mut sum_content_pages_bytes = 0u64;
    let mut sum_readers_pages_bytes = 0u64;
    let half = crate::pages::half_pages(encoded.bits);
    for (_, b) in encoded.puts.iter().take(sat_usize(encoded.task_puts)) {
        if b.len() >= 22 && &b[0..4] == PAGE_MAGIC {
            let idx = u32::from_le_bytes([b[5], b[6], b[7], b[8]]);
            let cells_cnt = u64::from(u32::from_le_bytes([b[14], b[15], b[16], b[17]]));
            let ids_cnt = u64::from(u32::from_le_bytes([b[18], b[19], b[20], b[21]]));
            sum_cells_dict_bytes += cells_cnt * 20;
            sum_ids_dict_bytes += ids_cnt * 32;
            if idx < half {
                sum_content_pages_bytes += sat_u64(b.len());
            } else {
                sum_readers_pages_bytes += sat_u64(b.len());
            }
        }
    }

    println!(
        "=== SCALE BENCH (10k tasks, 40k cells, {} edges, {} blooms) ===\n\
         bits={} live_pages={} total_puts={} task_chunks={}\n\
         total_put_bytes={:.2} MiB ({} B) | task_pages={:.2} MiB (content={:.2} MiB, readers={:.2} MiB) | chunks={:.2} MiB\n\
         per-page cells_dict={:.2} MiB | ids_dict={:.2} MiB | bytes/edge={:.2}",
        total_reads,
        kept.answer.reader_blooms.len(),
        encoded.bits,
        encoded.live_pages,
        encoded.puts.len(),
        encoded.task_chunks.len(),
        u64_to_f64(total_put_bytes) / (1024.0 * 1024.0),
        total_put_bytes,
        u64_to_f64(task_page_bytes) / (1024.0 * 1024.0),
        u64_to_f64(sum_content_pages_bytes) / (1024.0 * 1024.0),
        u64_to_f64(sum_readers_pages_bytes) / (1024.0 * 1024.0),
        u64_to_f64(chunk_bytes) / (1024.0 * 1024.0),
        u64_to_f64(sum_cells_dict_bytes) / (1024.0 * 1024.0),
        u64_to_f64(sum_ids_dict_bytes) / (1024.0 * 1024.0),
        u64_to_f64(total_put_bytes) / u64_to_f64(sat_u64(total_reads.max(1))),
    );
    assert_eq!(sum_cells_dict_bytes, 0, "compact BEP9 must emit zero per-page cells_dict bytes");
    assert!(encoded.live_pages <= 256, "compact BEP9 live_pages should stay <= 256 (was 2,048 in BEP7)");
    assert!(
        total_put_bytes <= 16 * 1024 * 1024,
        "compact BEP9 total_put_bytes {} must stay <= 16 MiB (was 83.30 MiB in BEP7)",
        total_put_bytes
    );
}
