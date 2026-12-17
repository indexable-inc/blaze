//! `RunIds` over a crate table made here (no world, no files): two toolchain crates, two locked
//! crates (`b` depends on `a`) and one checkout crate, over a store that holds nothing. Each test
//! says what it asserts.

use super::{
    ABSENT, Alloc, Answer, Asked, BODY_ROW, BodyFacts, BodyIds, BodyReads, BodyScratch, ByNeed,
    CRATE_DIGEST_ROW, CRATE_ROW, Cell, Checked, CliError, ContentId, CrateItemKey, CrateTable, Cx,
    Eager, Edge, Grain, HEADER, Hasher, ItemKey, Key, Kind, LastError, MOST_ROWS, Missing, Most,
    Name, NonZeroU32, NotRunnable, Place, Proof, ProofFold, READ, Read, Reading, ReadsFrom,
    ReuseOracle, RunIds, RunIdsError, SHARD_DIR_ROW, SHARD_HEADER, SHARD_KEY_DOMAIN, Seen,
    SortedToday, Store, TABLE_VERSION, TableError, Today, Tool, ToolchainId, UnitRoot, UnitView,
    Unread, VerdictTag, ViewKey, WalkFrom, Walked, WorkspaceBody, at_view, body_bucket,
    edge_bucket, fact_of, mark_page_bit, prefix_of, table_key, toolchain_fact, unit_roots,
    workspace_of,
};
use blaze_drive::profile::Profile;
use blaze_drive::view::{Full, ViewPlan as _};
use blaze_world::Side;
use blaze_world::crate_list::{CrateList, HEADER_LEN, NONE, ROW, TEST, VERSION};
use bstd::io::{Io, Limits, SimWorld};

/// One crate of the table: its key's byte (the whole key that byte, so its prefix too), name,
/// place and dependencies.
struct Row {
    byte: u8,
    name: &'static str,
    place: Place,
    deps: &'static [usize],
}

struct Table(std::vec::Vec<Row>);

impl CrateTable<'static> for Table {
    fn len(&self) -> usize {
        self.0.len()
    }
    fn key(&self, at: usize) -> CrateItemKey {
        CrateItemKey(ContentId([self.0[at].byte; 32]))
    }
    fn name(&self, at: usize) -> &'static str {
        self.0[at].name
    }
    fn place(&self, at: usize) -> Place {
        self.0[at].place
    }
    fn each_dep(&self, at: usize, each: &mut dyn FnMut(usize)) {
        for dep in self.0[at].deps {
            each(*dep);
        }
    }
}

const CORE: u8 = 0x11;
const STD: u8 = 0x12;
const DEP_A: u8 = 0x21;
const DEP_B: u8 = 0x22;
const APP: u8 = 0x31;

fn fetched(byte: u8) -> Place {
    Place::Fetched { source: ContentId([byte; 32]), files: [byte ^ 0xff; 32] }
}

/// The table; `a_files` is crate `a`'s pack files' BLAKE3.
fn table(a_files: [u8; 32]) -> Table {
    Table(std::vec![
        Row { byte: CORE, name: "core", place: Place::Toolchain, deps: &[] },
        Row { byte: STD, name: "std", place: Place::Toolchain, deps: &[0] },
        Row { byte: DEP_A, name: "a", place: Place::Fetched { source: ContentId([DEP_A; 32]), files: a_files }, deps: &[1] },
        Row { byte: DEP_B, name: "b", place: fetched(DEP_B), deps: &[2, 1] },
        Row { byte: APP, name: "app", place: Place::Checkout, deps: &[3, 1] },
    ])
}

/// A checker key of the crate whose key is `byte` everywhere: its prefix, then `low`.
fn item(byte: u8, low: u64) -> ItemKey {
    let mut b = [byte; 16];
    b[8..].copy_from_slice(&low.to_be_bytes());
    ItemKey(u128::from_be_bytes(b))
}

/// A store with no record.
struct Empty;

impl<'m> Store<'m> for Empty {
    fn get(&mut self, _cx: &Cx, _key: Key) -> Result<Option<crate::store::Held<'m>>, CliError> {
        Ok(None)
    }
    fn put(&mut self, _cx: &Cx, _key: Key, _bytes: &[u8]) -> Result<(), CliError> {
        Ok(())
    }
    fn map_all_for_maintenance(&mut self, _cx: &Cx) -> Result<(), CliError> {
        Ok(())
    }
    fn after_answer(&mut self, _cx: &Cx, _profile: &mut Profile) -> Result<(), CliError> {
        Ok(())
    }
    fn public_crates(&mut self, _subjects: &[ContentId]) {}
    fn toolchain_crates(&mut self, _subjects: &[ContentId]) {}
    fn keep_with_toolchain(&mut self, _key: Key) -> Result<(), CliError> {
        Ok(())
    }
    fn index_beside(&mut self, _cx: &Cx, _owner: Key, _keys: &[Key]) -> Result<(), CliError> {
        Ok(())
    }
    fn put_parts(&mut self, _cx: &Cx, _key: Key, _parts: &[&[u8]]) -> Result<(), CliError> {
        Ok(())
    }
    fn put_record(&mut self, _cx: &Cx, _key: Key, _tag: blaze_keyed::kind::Tag, _owner: &[&[u8]], _bytes: &[u8]) -> Result<blaze_keyed::store::Put, CliError> {
        Ok(blaze_keyed::store::Put::Written)
    }
    fn kept(&self) -> crate::store::StoreKept {
        crate::store::StoreKept::default()
    }
}

fn tools() -> [Tool; blaze_drive::key::KINDS] {
    core::array::from_fn(|at| Tool(ContentId([u8::try_from(at).expect("fixture index"); 32])))
}

/// The one workspace body: `app`'s `main`.
fn main_body() -> WorkspaceBody {
    WorkspaceBody {
        item: item(APP, 1),
        check: Name::new(Kind::BodyCheck, ContentId([0x5a; 32])),
        text: ContentId([0x5b; 32]),
        file: Name::new(Kind::FileItems, ContentId([0x5c; 32])),
    }
}

const GRAPH_OUT: ContentId = ContentId([0x61; 32]);
const OWNERS_OUT: ContentId = ContentId([0x62; 32]);

/// Today's outs of the `UnitGraph` and of `main`'s file's `Owners` (when `owners`), sorted.
fn outs(owners: bool) -> std::vec::Vec<(Name, ContentId)> {
    let mut outs = std::vec![(Name::unit_graph(), GRAPH_OUT)];
    if owners {
        outs.push((blaze_drive::key::owners_of(main_body().file), OWNERS_OUT));
    }
    outs.sort_by_key(|(name, _)| *name);
    outs
}

/// `RunIds` of `table` under `toolchain`, the store empty, today `outs`.
fn ids_with(toolchain: ToolchainId, table: &Table, outs: &[(Name, ContentId)]) -> RunIds<'static> {
    ids_after(toolchain, table, outs, None)
}

/// `ids_with`, walked forward from the table `previous`.
fn ids_after(toolchain: ToolchainId, table: &Table, outs: &[(Name, ContentId)], previous: Option<&RunIds<'_>>) -> RunIds<'static> {
    let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
    let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("a root context");
    let tools = tools();
    let today = bstd::test::expect_ok(SortedToday::new(outs));
    let tree = [Edge::Walked(Name::units()), Edge::Part { parent: Name::units(), child: main_body().file }];
    bstd::test::expect_ok(RunIds::new(&cx, toolchain, table, &tools, &[main_body()], &tree, &mut Looked(today), previous, Most::USUAL, blaze_own::testing::bump()))
}

/// `RunIds` of `table` under `toolchain`, the store empty, the graph and main's owners known.
fn ids(toolchain: ToolchainId, table: &Table) -> RunIds<'static> {
    ids_with(toolchain, table, &outs(true))
}

/// A toolchain item's `BodyId` is equal across two constructions (its key is made from the
/// toolchain, the crate and the item, nothing of the run), reads exactly the toolchain fact, and
/// moves when the toolchain's id moves (key and read digest both).
#[test]
fn a_toolchain_body_id_is_stable_and_moves_with_the_toolchain() {
    let first = ids(ToolchainId([7; 32]), &table([1; 32]));
    let again = ids(ToolchainId([7; 32]), &table([1; 32]));
    let other = ids(ToolchainId([8; 32]), &table([1; 32]));
    let f = item(STD, 42);
    let (a, b, c) = (first.body_check(f).expect("std's item"), again.body_check(f).expect("std's item"), other.body_check(f).expect("std's item"));
    assert_eq!(a.key, b.key, "two constructions under one toolchain give one key");
    assert_eq!(a.reads, b.reads);
    assert_eq!(a.reads, &[Read { fact: toolchain_fact(), digest: [7; 32] }], "one read: the toolchain, its digest the id");
    assert_ne!(a.key, c.key, "another toolchain is another key");
    assert_ne!(a.reads[0].digest, c.reads[0].digest, "another toolchain is another digest of the one fact");
    assert_eq!(first.grain(f), Some(Grain::Toolchain));
}

/// `today` of the toolchain fact is the toolchain's id, the digest its bodies' read carries, so
/// the walk keys them; and `crate_fact` of a toolchain item is that same read.
#[test]
fn today_of_the_toolchain_fact_is_its_digest() {
    let ids = ids(ToolchainId([7; 32]), &table([1; 32]));
    let f = item(CORE, 3);
    let read = ids.body_check(f).expect("core's item").reads[0];
    assert_eq!(ids.today(&read.fact), Some(read.digest));
    assert_eq!(ids.today(&toolchain_fact()), Some([7; 32]));
    assert_eq!(ids.crate_fact(f), Some(read));
}

/// A workspace item with no record in the store has empty reads (the walk then makes it
/// unkeyed, `Unkeyed::NoRecord`), says why (`Missing::NoRecord`), and is not `Clean`, so the
/// parent refuses it; its key is the one the answer hands ([`Answer::body`]: here
/// [`looked_key`], the crate list and the file's owners folded in), never a guess. An item of
/// the checkout the caller did not name has no `BodyId` at all.
#[test]
fn a_workspace_item_with_no_record_has_empty_reads() {
    let ids = ids(ToolchainId([7; 32]), &table([1; 32]));
    let main = main_body();
    let body = ids.body_check(main.item).expect("app's main is named");
    assert!(body.reads.is_empty(), "no record: no reads");
    let tool = tools()[Kind::BodyCheck.index()];
    let key = looked_key(tool, main.check, main.text, main.file, GRAPH_OUT, OWNERS_OUT);
    assert_eq!(body.key, key, "the key is the answer's own BodyCheck key");
    let other = looked_key(tool, main.check, main.text, main.file, GRAPH_OUT, GRAPH_OUT);
    assert_ne!(body.key, other, "control: another owners out is another key, so the key is the answer's for today");
    assert_eq!(ids.missing(main.item), Some(Missing::NoRecord));
    assert_eq!(ids.checked(main.item), Some(Checked::Absent(Missing::NoRecord)));
    assert_eq!(ids.grain(main.item), Some(Grain::Workspace));
    assert!(ids.body_check(item(APP, 2)).is_none(), "an unnamed workspace body has no id");
    assert_eq!(ids.crate_fact(main.item), None, "no CrateScope known today: no crate fact");
}

/// What the table holds beside a fn it has no row for (`no_row`, the parent's refusal words,
/// rule 19) tells the two gaps apart. A fn of `app` with no row (`main`'s sibling, a local fn
/// no covers list): `app` is a workspace crate row, with one body row. A fn under a prefix the
/// table has no workspace row for (another unit's key, D152): that prefix is none of the rows.
/// CONTROL: `main` itself has a row, so the gate never asks.
#[test]
fn a_fn_with_no_row_says_which_gap_it_is() {
    let ids = ids(ToolchainId([7; 32]), &table([1; 32]));
    let main = main_body();
    assert!(ids.checked(main.item).is_some(), "control: main has a row");
    let sibling = ids.no_row(item(APP, 2));
    assert_eq!((sibling.workspace, sibling.named, sibling.crates[0]), (1, 1, [APP; 8]), "the one workspace crate row: app");
    assert_eq!((sibling.called_held, sibling.under_called), (true, 1));
    let shown = std::format!("{sibling}");
    assert!(shown.contains("with 1 body row(s), none this fn's"), "{shown}");
    let other_unit = ids.no_row(item(0x32, 1));
    assert_eq!((other_unit.called_held, other_unit.under_called), (false, 0));
    let shown = std::format!("{other_unit}");
    assert!(shown.contains("is none of them"), "{shown}");
}

/// THE GATE BY GRAIN (states.md item 13): a toolchain body and a locked body each get their
/// grain's proof, naming them; a workspace body with no record is refused with its verdict; a
/// workspace fn with no row is refused with what the table holds; a fn of no crate of the list
/// is `NoGrain` naming it. CAUSE REMOVED (rule 23): the same `NoRecord` verdict under the
/// planted test proof runs, so the refusal is the verdict's, not the item's.
#[test]
fn the_gate_gives_each_grain_its_own_proof() {
    let ids = ids(ToolchainId([7; 32]), &table([1; 32]));
    let symbol = blaze_launch::wire::run::Symbol([0; 32]);
    let std_fn = item(STD, 42);
    let toolchain = ids.runnable(std_fn).unwrap_or_else(|why| panic!("a toolchain body runs: {why}"));
    assert!(toolchain.covers(std_fn, symbol) && !toolchain.covers(item(STD, 43), symbol), "it names its body");
    let locked = ids.runnable(item(DEP_A, 9)).unwrap_or_else(|why| panic!("a locked body runs: {why}"));
    assert_ne!(locked, toolchain, "each grain's own maker");
    let main = main_body();
    assert_eq!(ids.runnable(main.item), Err(NotRunnable::Checked(Checked::Absent(Missing::NoRecord))));
    assert!(matches!(ids.runnable(item(APP, 2)), Err(NotRunnable::NoRow(held)) if held.called_held), "a fn of app with no row");
    let stray = item(0x32, 1);
    assert_eq!(ids.runnable(stray), Err(NotRunnable::NoGrain { function: stray }));
    assert!(Checked::Clean.runs(main.item).is_ok_and(|proof| proof.covers(main.item, symbol)), "control: a clean verdict runs");
}

/// Every compiler-synthesized crate-less item (`blaze_build::synthetic_item::FIXED_KEYS` and
/// `witness_byval_foreign_key`) must pass both `RunIds::runnable` and `BodyIds::body_check`
/// (with live `today` reads) so no synthetic shim such as `VWT_ENUM_TAG_ITEM` (`blaze-build vwe1`)
/// can ever be refused as `NoGrain` or `WalkError::NoBody`.
#[test]
fn synthetic_items_pass_runnable_gate_and_body_check() {
    let ids = ids(ToolchainId([7; 32]), &table([1; 32]));
    let symbol = blaze_launch::wire::run::Symbol([0; 32]);
    let byval = blaze_ladder::body_ids::witness_byval_foreign_key(0);
    for &key in blaze_ladder::body_ids::SYNTHETIC_FIXED_KEYS.iter().chain(core::iter::once(&byval)) {
        let proof = ids.runnable(key).unwrap_or_else(|why| panic!("synthetic key {:#x} must be runnable: {why}", key.0));
        assert!(proof.covers(key, symbol), "synthetic proof must cover {:#x}", key.0);
        let body = ids.body_check(key).unwrap_or_else(|| panic!("synthetic key {:#x} must have a BodyId", key.0));
        assert!(!body.reads.is_empty(), "synthetic BodyId for {:#x} must carry a live read", key.0);
        for read in body.reads {
            assert_eq!(ids.today(&read.fact), Some(read.digest), "synthetic BodyId read must match today");
        }
    }
    let stray = item(0x32, 1);
    assert_eq!(ids.runnable(stray), Err(NotRunnable::NoGrain { function: stray }));
    assert!(ids.body_check(stray).is_none());
}

/// Helper: returns `(dir_row_offset, shard_start_offset, shard_len)` for the first shard with
/// `body_count > 0` of a bundled `BZRM` v6 table (`flags == 1`).
fn bundled_first_body_shard(bytes: &[u8]) -> (usize, usize, usize) {
    let n_crates = bstd::int::idx(u32::from_le_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]));
    let n_today = bstd::int::idx(u32::from_le_bytes([bytes[16], bytes[17], bytes[18], bytes[19]]));
    let n_shards = bstd::int::idx(u32::from_le_bytes([bytes[24], bytes[25], bytes[26], bytes[27]]));
    let n_digests = bstd::int::idx(u32::from_le_bytes([bytes[28], bytes[29], bytes[30], bytes[31]]));
    assert!(n_shards > 0, "expected at least one shard");
    let dir_base = HEADER + n_crates * CRATE_ROW + n_digests * CRATE_DIGEST_ROW;
    let mut shard_offset = dir_base + n_shards * SHARD_DIR_ROW + n_today * READ;
    for i in 0..n_shards {
        let dir_row = dir_base + i * SHARD_DIR_ROW;
        let body_count = u32::from_le_bytes([bytes[dir_row + 4], bytes[dir_row + 5], bytes[dir_row + 6], bytes[dir_row + 7]]);
        let shard_len = bstd::int::idx(u32::from_le_bytes([bytes[dir_row + 12], bytes[dir_row + 13], bytes[dir_row + 14], bytes[dir_row + 15]]));
        if body_count > 0 {
            return (dir_row, shard_offset, shard_len);
        }
        shard_offset += shard_len;
    }
    panic!("expected at least one shard with body_count > 0");
}

fn reseal_shard_key(bytes: &mut [u8], dir_start: usize, shard_start: usize, shard_len: usize) {
    let key = ContentId::of(SHARD_KEY_DOMAIN, &bytes[shard_start..shard_start + shard_len]);
    bytes[dir_start + 16..dir_start + 48].copy_from_slice(&key.0);
}

/// An `Errors` verdict with no error is no verdict (finding 13): the table's read refuses that
/// row by name. CONTROL: the same row with one error reads as `Errors` of one; mutating without
/// updating the shard's manifest digest fails `TableError::ShardDigest`.
#[test]
fn an_errors_row_with_no_error_is_refused() {
    let heap = blaze_own::testing::heap();
    let mut bytes = ids(ToolchainId([7; 32]), &table([1; 32])).write(heap.alloc()).to_vec();
    let (dir_start, shard_start, shard_len) = bundled_first_body_shard(&bytes);
    let row = shard_start + SHARD_HEADER;
    bytes[row + 56] = VerdictTag::Errors.wire_byte();
    bytes[row + 60..row + 64].copy_from_slice(&0u32.to_le_bytes());
    // Without resealing `dir.key`, digest verification catches the tamper immediately.
    assert!(matches!(RunIds::read(&bytes, blaze_own::testing::bump()), Err(TableError::ShardDigest { .. })), "tampered shard: digest refused");
    reseal_shard_key(&mut bytes, dir_start, shard_start, shard_len);
    assert!(matches!(RunIds::read(&bytes, blaze_own::testing::bump()), Err(TableError::NoErrors { at: 0 })), "no error: refused");
    bytes[row + 60..row + 64].copy_from_slice(&1u32.to_le_bytes());
    reseal_shard_key(&mut bytes, dir_start, shard_start, shard_len);
    let read = bstd::test::expect_ok(RunIds::read(&bytes, blaze_own::testing::bump()));
    assert_eq!(read.checked(main_body().item), Some(Checked::Errors { errors: NonZeroU32::MIN, first: 0 }), "control: one error");
}

/// Two items of equal text (equal low bytes) in two crates get different keys, for two locked
/// crates and for two toolchain crates: the crate is in the key. CONTROL: one item asked twice
/// gives one key.
#[test]
fn equal_items_in_two_crates_get_different_keys() {
    let ids = ids(ToolchainId([7; 32]), &table([1; 32]));
    let key = |byte: u8| ids.body_check(item(byte, 9)).expect("an item of the table").key;
    assert_ne!(key(DEP_A), key(DEP_B), "two locked crates");
    assert_ne!(key(CORE), key(STD), "two toolchain crates");
    assert_eq!(key(DEP_A), key(DEP_A), "control: one item, one key");
    assert_eq!(ids.grain(item(DEP_A, 9)), Some(Grain::Dependency));
}

/// A locked crate's one read covers its closure: `b` depends on `a`, so a change of `a`'s pack
/// files alone moves `b`'s read digest (and `a`'s), and leaves `b`'s key (from identity) equal.
#[test]
fn a_locked_crate_read_moves_with_a_dependency_pack() {
    let before = ids(ToolchainId([7; 32]), &table([1; 32]));
    let after = ids(ToolchainId([7; 32]), &table([2; 32]));
    let b = item(DEP_B, 5);
    let (x, y) = (before.body_check(b).expect("b's item"), after.body_check(b).expect("b's item"));
    assert_eq!(x.key, y.key, "the key is identity");
    assert_eq!(x.reads[0].fact, y.reads[0].fact, "one fact, the crate's");
    assert_ne!(x.reads[0].digest, y.reads[0].digest, "a dependency's pack moved the closure digest");
    assert_eq!(after.today(&y.reads[0].fact), Some(y.reads[0].digest), "today is the digest it carries");
}

/// A locked crate that depends on a checkout crate whose `CrateScope` inputs are unknown is refused
/// by name (never guessed); when `CrateScope` inputs ARE known, the locked crate hashes them
/// coarsely and moves whenever the checkout crate moves while the checkout crate keeps
/// `Grain::Workspace`.
#[test]
fn a_locked_crate_on_the_checkout_without_scope_inputs_is_refused_by_name() {
    let mut t = table([1; 32]);
    t.0[4].deps = &[1];
    t.0[3].deps = &[4];
    let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
    let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("a root context");
    let tools = tools();
    match RunIds::new(&cx, ToolchainId([7; 32]), &t, &tools, &[], &[], &mut Looked(SortedToday::EMPTY), None, Most::USUAL, blaze_own::testing::bump()) {
        Err(RunIdsError::LockedReadsWorkspace { krate: "b", dep: "app" }) => {}
        Err(other) => panic!("refused otherwise: {other}"),
        Ok(_) => panic!("a locked crate on a checkout crate with unknown scope inputs was keyed"),
    }
}

/// Under a scoped start, a locked crate outside the active unit closure that depends on a
/// checkout crate with unknown `CrateScope` inputs is skipped rather than refusing the whole start;
/// when that locked crate IS in scope, it is still refused by name.
#[test]
fn a_scoped_run_ids_skips_out_of_scope_locked_crate_on_the_checkout() {
    let mut t = table([1; 32]);
    t.0[4].deps = &[1];
    t.0[3].deps = &[4];
    let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
    let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("a root context");
    let tools = tools();
    let heap = blaze_own::testing::heap();
    let out_of_scope = crate::engine_check::ScopedUnits::from_allowed(&[true, true, true, false, true], heap.alloc());
    let ids = match RunIds::new_scoped(&cx, ToolchainId([7; 32]), &t, Some(&out_of_scope), &tools, &[], &[], &mut Looked(SortedToday::EMPTY), None, Most::USUAL, blaze_own::testing::bump()) {
        Ok(value) => value,
        Err(e) => panic!("out-of-scope locked crate blocked scoped RunIds: {e}"),
    };
    assert_eq!(ids.grain(item(DEP_A, 1)), Some(Grain::Dependency), "in-scope locked crate is keyed");
    assert_eq!(ids.grain(item(APP, 1)), Some(Grain::Workspace), "in-scope checkout crate is keyed");
    assert_eq!(ids.grain(item(DEP_B, 1)), None, "out-of-scope locked crate is omitted from the scoped table");
    let in_scope = crate::engine_check::ScopedUnits::from_allowed(&[true, true, true, true, true], heap.alloc());
    match RunIds::new_scoped(&cx, ToolchainId([7; 32]), &t, Some(&in_scope), &tools, &[], &[], &mut Looked(SortedToday::EMPTY), None, Most::USUAL, blaze_own::testing::bump()) {
        Err(RunIdsError::LockedReadsWorkspace { krate: "b", dep: "app" }) => {}
        Err(other) => panic!("control refused otherwise: {other}"),
        Ok(_) => panic!("control: in-scope locked crate on a checkout crate with unknown scope inputs was keyed"),
    }
}

/// A locked crate or `[patch.crates-io]` `Place::CheckoutDep` crate depending on a workspace
/// member (`Place::Checkout`, e.g. `vendor/rustls -> blaze-ed25519`) is keyed coarsely from the
/// workspace crate's `CrateScope` inputs, moves whenever those inputs change (even under
/// `unit_graph_unchanged = true` delta reuse), and keeps the workspace crate itself at
/// `Grain::Workspace`.
#[test]
fn a_locked_crate_on_a_workspace_crate_is_keyed_and_moves_with_it() {
    struct ScopeDigests {
        entries: [(Name, Option<[u8; 32]>); 2],
    }
    impl Today for ScopeDigests {
        fn out(&self, _name: Name) -> Result<Option<ContentId>, LastError> {
            Ok(None)
        }
        fn cell(&self, _name: Name, _cell: Cell) -> Option<ContentId> {
            None
        }
    }
    impl Answer for ScopeDigests {
        fn open(&mut self, _cx: &Cx, _name: Name, _seen: &mut dyn FnMut(Seen<'_>) -> Result<(), RunIdsError<'static>>) -> Result<bool, RunIdsError<'static>> {
            Ok(false)
        }
        fn skipped(&self, _file: Name) -> bool {
            false
        }
        fn body(&mut self, _cx: &Cx, _check: Name, _tool: Tool, _known: Option<(ContentId, Name)>, out: &mut BodyScratch<'_>) -> Result<Option<BodyFacts>, RunIdsError<'static>> {
            out.clear();
            Ok(None)
        }
        fn checkout_dep_digest(&self, scope: Name, _alloc: Alloc<'_>) -> Result<Option<[u8; 32]>, RunIdsError<'static>> {
            for (name, digest) in self.entries {
                if name == scope {
                    return Ok(digest);
                }
            }
            Ok(None)
        }
    }
    const VENDOR: u8 = 6;
    let vendor_scope = blaze_drive::key::crate_scope_name(&CrateItemKey(ContentId([VENDOR; 32])));
    let app_scope = blaze_drive::key::crate_scope_name(&CrateItemKey(ContentId([APP; 32])));
    let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
    let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("a root context");
    let tools = tools();

    // Case 1: transitive `Fetched (b) -> CheckoutDep (vendor_dep) -> Checkout (app)` (matches `quinn -> vendor/rustls -> blaze-ed25519`).
    let mut transitive = table([1; 32]);
    transitive.0[4].deps = &[1]; // `app` depends only on `core` (acyclic)
    transitive.0.push(Row { byte: VENDOR, name: "vendor_dep", place: Place::CheckoutDep, deps: &[4, 1] });
    transitive.0[3].deps = &[5]; // locked crate `b` depends on `vendor_dep`
    let run_transitive = |app_digest: Option<[u8; 32]>| {
        let mut ans = ScopeDigests { entries: [(vendor_scope, Some([0xaa; 32])), (app_scope, app_digest)] };
        RunIds::new(&cx, ToolchainId([7; 32]), &transitive, &tools, &[], &[], &mut ans, None, Most::USUAL, blaze_own::testing::bump())
    };
    let t_before = match run_transitive(Some([0x11; 32])) {
        Ok(value) => value,
        Err(e) => panic!("transitive before: {e}"),
    };
    let t_after = match run_transitive(Some([0x22; 32])) {
        Ok(value) => value,
        Err(e) => panic!("transitive after: {e}"),
    };
    assert_eq!(t_before.grain(item(APP, 1)), Some(Grain::Workspace), "workspace dep retains fine-grained Workspace grain");
    assert_eq!(t_before.grain(item(VENDOR, 1)), Some(Grain::Dependency));
    assert_eq!(t_before.grain(item(DEP_B, 1)), Some(Grain::Dependency));
    assert_ne!(
        t_before.body_check(item(VENDOR, 1)).expect("vendor before").reads[0].digest,
        t_after.body_check(item(VENDOR, 1)).expect("vendor after").reads[0].digest,
        "CheckoutDep closure digest must move when its workspace dep changes",
    );
    assert_ne!(
        t_before.body_check(item(DEP_B, 1)).expect("b before").reads[0].digest,
        t_after.body_check(item(DEP_B, 1)).expect("b after").reads[0].digest,
        "Fetched closure digest must move transitively when its workspace dep changes",
    );

    // Case 2: direct `Fetched (b) -> Checkout (app)` with delta reuse (`unit_graph_unchanged = true`)
    // MUST recompute `b`'s locked digest rather than reusing stale cached locked rows.
    let mut direct = table([1; 32]);
    direct.0[4].deps = &[1];
    direct.0[3].deps = &[4];
    let page_bits = 9u8;
    let mut ans_before = ScopeDigests { entries: [(vendor_scope, None), (app_scope, Some([0x33; 32]))] };
    let d_before = match RunIds::new_with_page_bits(
        &cx,
        ToolchainId([7; 32]),
        &direct,
        None,
        &tools,
        &[],
        &[],
        &mut ans_before,
        None,
        page_bits,
        Most::USUAL,
        blaze_own::testing::bump(),
    ) {
        Ok(value) => value,
        Err(e) => panic!("direct before: {e}"),
    };
    let mut ans_after = ScopeDigests { entries: [(vendor_scope, None), (app_scope, Some([0x44; 32]))] };
    let oracle = ShardedTestOracle { changed: &[], page_bits, unit_graph_unchanged: true };
    let d_delta = match RunIds::build_sharded_delta(
        &cx,
        ToolchainId([7; 32]),
        &direct,
        None,
        &tools,
        &[],
        WalkFrom::UnitRoots,
        &mut ans_after,
        &d_before,
        &oracle,
        None,
        Most::USUAL,
        blaze_own::testing::bump(),
    ) {
        Ok(value) => value,
        Err(e) => panic!("direct delta: {e}"),
    };
    assert_ne!(
        d_before.body_check(item(DEP_B, 1)).expect("direct b before").reads[0].digest,
        d_delta.body_check(item(DEP_B, 1)).expect("direct b delta").reads[0].digest,
        "unit_graph_unchanged delta must NOT reuse stale locked digest when a Fetched crate depends on a workspace crate",
    );
}

/// A locked crate depending on a non-member checkout dependency (`Place::CheckoutDep`, e.g. a
/// `[patch.crates-io]` vendored crate) is keyed coarsely as `Grain::Dependency`, and both its
/// digest and the checkout dep's digest move when the checkout dep's inputs change.
#[test]
fn a_locked_crate_on_a_checkout_dep_is_keyed_and_moves_with_it() {
    struct DepAnswer {
        scope: Name,
        digest: Option<[u8; 32]>,
    }
    impl Today for DepAnswer {
        fn out(&self, _name: Name) -> Result<Option<ContentId>, LastError> {
            Ok(None)
        }
        fn cell(&self, _name: Name, _cell: Cell) -> Option<ContentId> {
            None
        }
    }
    impl Answer for DepAnswer {
        fn open(&mut self, _cx: &Cx, _name: Name, _seen: &mut dyn FnMut(Seen<'_>) -> Result<(), RunIdsError<'static>>) -> Result<bool, RunIdsError<'static>> {
            Ok(false)
        }
        fn skipped(&self, _file: Name) -> bool {
            false
        }
        fn body(&mut self, _cx: &Cx, _check: Name, _tool: Tool, _known: Option<(ContentId, Name)>, out: &mut BodyScratch<'_>) -> Result<Option<BodyFacts>, RunIdsError<'static>> {
            out.clear();
            Ok(None)
        }
        fn checkout_dep_digest(&self, scope: Name, _alloc: Alloc<'_>) -> Result<Option<[u8; 32]>, RunIdsError<'static>> {
            Ok((scope == self.scope).then_some(self.digest).flatten())
        }
    }
    const VENDOR: u8 = 6;
    let mut t = table([1; 32]);
    t.0.push(Row { byte: VENDOR, name: "vendor_dep", place: Place::CheckoutDep, deps: &[1] });
    t.0[3].deps = &[5]; // locked crate `b` depends on `vendor_dep`
    let scope = blaze_drive::key::crate_scope_name(&CrateItemKey(ContentId([VENDOR; 32])));
    let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
    let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("a root context");
    let tools = tools();
    let run = |digest: Option<[u8; 32]>| {
        let mut ans = DepAnswer { scope, digest };
        RunIds::new(&cx, ToolchainId([7; 32]), &t, &tools, &[], &[], &mut ans, None, Most::USUAL, blaze_own::testing::bump())
    };
    let before = match run(Some([0x11; 32])) {
        Ok(value) => value,
        Err(e) => panic!("before: {e}"),
    };
    let after = match run(Some([0x22; 32])) {
        Ok(value) => value,
        Err(e) => panic!("after: {e}"),
    };
    assert_eq!(before.grain(item(VENDOR, 1)), Some(Grain::Dependency));
    assert_eq!(before.grain(item(DEP_B, 1)), Some(Grain::Dependency));
    let b_before = before.body_check(item(DEP_B, 1)).expect("b before");
    let b_after = after.body_check(item(DEP_B, 1)).expect("b after");
    assert_ne!(b_before.reads[0].digest, b_after.reads[0].digest, "checkout dep change must move locked crate digest");
    // Control: missing checkout dep digest is refused by name, never guessed.
    // Matched by variant with the rest bound: `matches!`'s `_` arm drops a must-handle error unread.
    match run(None) {
        Err(RunIdsError::Unplaced { krate: "vendor_dep", .. }) => {}
        Err(other) => panic!("refused otherwise: {other}"),
        Ok(_) => panic!("a missing checkout dep digest was guessed"),
    }
}

/// A body whose file's `Owners` out (or the `UnitGraph`'s) the command does not know today is
/// not keyed with a guessed `ABSENT`: it is `NotToday` naming the missing name, and not `Clean`.
/// CONTROL: with both known it is `NoRecord` (the empty store), not `NotToday`.
#[test]
fn a_body_whose_owners_are_not_known_today_names_them() {
    let main = main_body();
    let no_owners = ids_with(ToolchainId([7; 32]), &table([1; 32]), &outs(false));
    assert_eq!(no_owners.checked(main.item), Some(Checked::Absent(Missing::NotToday { name: blaze_drive::key::owners_of(main.file) })));
    let nothing = ids_with(ToolchainId([7; 32]), &table([1; 32]), &[]);
    assert_eq!(nothing.checked(main.item), Some(Checked::Absent(Missing::NotToday { name: Name::unit_graph() })));
    let both = ids(ToolchainId([7; 32]), &table([1; 32]));
    assert_eq!(both.checked(main.item), Some(Checked::Absent(Missing::NoRecord)), "control");
}

/// Today's list must be sorted by name, one each: a repeated name is refused at its row.
#[test]
fn an_unsorted_today_is_refused() {
    let name = Name::unit_graph();
    match SortedToday::new(&[(name, GRAPH_OUT), (name, OWNERS_OUT)]) {
        Err(RunIdsError::TodayUnsorted { at: 1 }) => {}
        Err(other) => panic!("refused otherwise: {other}"),
        Ok(_) => panic!("a repeated name was taken"),
    }
}

/// The items every query is asked of: a body of each crate, an unnamed workspace body and an
/// item of no crate.
fn probes() -> [ItemKey; 7] {
    [item(CORE, 3), item(STD, 42), item(DEP_A, 9), item(DEP_B, 5), main_body().item, item(APP, 2), item(0x99, 1)]
}

/// Every query's answer of `ids` over `probes`, and `today` of every fact they read plus one
/// no body reads, as one comparable list.
fn answers(ids: &RunIds<'_>) -> std::vec::Vec<std::string::String> {
    let mut out = std::vec::Vec::new();
    for probe in probes() {
        let body = ids.body_check(probe).map(|b| (b.key, b.reads.to_vec()));
        out.push(std::format!("{probe:?}: {body:?} {:?} {:?} {:?}", ids.crate_fact(probe), ids.grain(probe), ids.checked(probe)));
        if let Some((_, reads)) = body {
            for read in reads {
                out.push(std::format!("today {:?}: {:?}", read.fact, ids.today(&read.fact)));
            }
        }
    }
    out.push(std::format!("today toolchain: {:?}", ids.today(&toolchain_fact())));
    out.push(std::format!("today other: {:?}", ids.today(&[0xee; 32])));
    out
}

/// Tables of three kinds of run: every row known, one with a `NotToday` row (its name kept in
/// the row), one with nothing known today.
fn tables() -> [RunIds<'static>; 3] {
    [
        ids(ToolchainId([7; 32]), &table([1; 32])),
        ids_with(ToolchainId([7; 32]), &table([1; 32]), &outs(false)),
        ids_with(ToolchainId([8; 32]), &table([2; 32]), &[]),
    ]
}

/// Written then read, a table answers every query (`body_check`, `today`, `crate_fact`,
/// `grain`, `checked`) as the built one does, and writes equal bytes again (rule 25). CONTROL:
/// two different tables write different bytes, so the equality is not vacuous.
#[test]
fn a_written_table_reads_back_equal() {
    let heap = blaze_own::testing::heap();
    let built = tables();
    for ids in built.iter() {
        let bytes = ids.write(heap.alloc());
        let back = bstd::test::expect_ok(RunIds::read(&bytes, blaze_own::testing::bump()));
        assert_eq!(answers(&back), answers(ids), "the record answers as the built table does");
        assert_eq!(&back.write(heap.alloc())[..], &bytes[..], "a rewrite is the same bytes");
    }
    assert_ne!(&built[0].write(heap.alloc())[..], &built[1].write(heap.alloc())[..], "control: two tables, two byte strings");
}

/// `put` writes dirty `BZRC` radix shards + the thin `BZRM` manifest at `table_key(cert, ..)`
/// + `index_beside(manifest_key, &all_shard_keys)`; a store with no table at a certificate is
/// `Ok(None)` from `from_record`, never a table guessed.
#[test]
fn a_table_is_put_at_its_certificate_and_absent_is_none() {
    struct Puts {
        records: std::vec::Vec<(Key, std::vec::Vec<u8>)>,
        beside: std::vec::Vec<(Key, std::vec::Vec<Key>)>,
    }
    impl<'m> Store<'m> for Puts {
        fn get(&mut self, _cx: &Cx, _key: Key) -> Result<Option<crate::store::Held<'m>>, CliError> {
            Ok(None)
        }
        fn put(&mut self, _cx: &Cx, key: Key, bytes: &[u8]) -> Result<(), CliError> {
            self.records.push((key, bytes.to_vec()));
            Ok(())
        }
        fn map_all_for_maintenance(&mut self, _cx: &Cx) -> Result<(), CliError> {
            Ok(())
        }
        fn after_answer(&mut self, _cx: &Cx, _profile: &mut Profile) -> Result<(), CliError> {
            Ok(())
        }
        fn public_crates(&mut self, _subjects: &[ContentId]) {}
        fn toolchain_crates(&mut self, _subjects: &[ContentId]) {}
        fn keep_with_toolchain(&mut self, _key: Key) -> Result<(), CliError> {
            Ok(())
        }
        fn index_beside(&mut self, _cx: &Cx, owner: Key, keys: &[Key]) -> Result<(), CliError> {
            self.beside.push((owner, keys.to_vec()));
            Ok(())
        }
        fn put_parts(&mut self, _cx: &Cx, key: Key, parts: &[&[u8]]) -> Result<(), CliError> {
            self.records.push((key, parts.concat()));
            Ok(())
        }
        fn put_record(&mut self, _cx: &Cx, key: Key, _tag: blaze_keyed::kind::Tag, _owner: &[&[u8]], bytes: &[u8]) -> Result<blaze_keyed::store::Put, CliError> {
            self.records.push((key, bytes.to_vec()));
            Ok(blaze_keyed::store::Put::Written)
        }
        fn kept(&self) -> crate::store::StoreKept {
            let bytes = self.records.iter().map(|(_, bytes)| bstd::int::Cast::<usize, u64>::widen(bytes.len())).sum();
            crate::store::StoreKept { copies: bstd::int::Cast::<usize, u64>::widen(self.records.len()), copy_bytes: bytes, held_bytes: bytes, kept_arenas: 0 }
        }
    }
    let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
    let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("a root context");
    let heap = blaze_own::testing::heap();
    let tools = tools();
    let ids = ids(ToolchainId([7; 32]), &table([1; 32]));
    let cert = Key(ContentId([0x77; 32]));
    let manifest_key = table_key(cert, ToolchainId([7; 32]), &tools);
    let mut store = Puts { records: std::vec::Vec::new(), beside: std::vec::Vec::new() };
    bstd::test::expect_ok(ids.put(&cx, &mut store, cert, &tools, heap.alloc()));
    let n_shards = ids.shard_dir().len();
    let expected_shards = if body_bucket(main_body().item) == edge_bucket(Name::units()) { 1 } else { 2 };
    assert_eq!(n_shards, expected_shards, "single body and root edges occupy {expected_shards} radix shard(s)");
    assert_eq!(store.records.len(), n_shards + 1, "puts dirty BZRC shard(s) + 1 thin BZRM manifest");
    for (i, dir) in ids.shard_dir().iter().enumerate() {
        assert_eq!(store.records[i].0, dir.key, "shard {i} stored under its BZRC digest key");
        assert_eq!(&store.records[i].1[0..4], b"BZRC", "shard {i} magic");
    }
    assert_eq!(store.records[n_shards].0, manifest_key, "manifest stored under table_key");
    assert_eq!(&store.records[n_shards].1[..], &ids.write_manifest(heap.alloc())[..], "manifest bytes match write_manifest (flags = 0)");
    assert_eq!(store.beside.len(), 1, "index_beside written once for manifest");
    assert_eq!(store.beside[0].0, manifest_key);
    let expected_keys: std::vec::Vec<Key> = ids.shard_dir().iter().map(|d| d.key).collect();
    assert_eq!(store.beside[0].1, expected_keys);
    assert_ne!(table_key(cert, ToolchainId([8; 32]), &tools), manifest_key, "control: the toolchain is in the key");
    match RunIds::from_record(&cx, &mut Empty, cert, ToolchainId([7; 32]), &tools, blaze_own::testing::bump()) {
        Ok(None) => {}
        Ok(Some(_)) => panic!("a table was read from an empty store"),
        Err(e) => panic!("refused: {e}"),
    }
}

/// Truncated, oversized, another version and another magic are typed errors, each its own.
#[test]
fn a_broken_table_is_a_typed_error() {
    let heap = blaze_own::testing::heap();
    let bytes = ids(ToolchainId([7; 32]), &table([1; 32])).write(heap.alloc()).to_vec();
    let read = |b: &[u8]| RunIds::read(b, blaze_own::testing::bump()).err();
    assert!(matches!(read(&bytes[..HEADER - 1]), Some(TableError::Short { .. })), "shorter than the header");
    assert!(matches!(read(&bytes[..bytes.len() - 1]), Some(TableError::Size { .. })), "truncated rows");
    let mut longer = bytes.clone();
    longer.push(0);
    assert!(matches!(read(&longer), Some(TableError::Size { .. })), "oversized");
    let mut version = bytes.clone();
    version[4..8].copy_from_slice(&(TABLE_VERSION + 1).to_le_bytes());
    assert!(matches!(read(&version), Some(TableError::Version { found }) if found == TABLE_VERSION + 1), "another version");
    let mut magic = bytes.clone();
    magic[0] ^= 1;
    assert!(matches!(read(&magic), Some(TableError::Magic)), "another magic");
    let mut many = bytes.clone();
    many[8..12].copy_from_slice(&(MOST_ROWS + 1).to_le_bytes());
    assert!(matches!(read(&many), Some(TableError::TooMany { what: "crate rows", .. })), "past the cap");
    assert!(read(&bytes).is_none(), "control: the table itself reads");
}

/// A forward walk that cannot key `main` today (its file's `Owners` not reached: `NotToday`)
/// takes `main`'s row from the last answer's table as it stands: its key and verdict. CONTROL:
/// with no `previous` it stays `NotToday`.
#[test]
fn a_body_the_walk_did_not_reach_is_carried_from_the_last_table() {
    let main = main_body().item;
    let last = ids(ToolchainId([7; 32]), &table([1; 32]));
    let walked = ids_after(ToolchainId([7; 32]), &table([1; 32]), &outs(false), Some(&last));
    assert_eq!(walked.checked(main), last.checked(main), "the last answer's verdict stands");
    assert_eq!(walked.body_check(main).map(|b| b.key), last.body_check(main).map(|b| b.key), "and its key");
    let alone = ids_with(ToolchainId([7; 32]), &table([1; 32]), &outs(false));
    assert!(matches!(alone.checked(main), Some(Checked::Absent(Missing::NotToday { .. }))), "control");
}

/// What a `BodyCheck` task of a held answer covered: its file, its entry's text and the checker
/// keys, sorted (what engine_body_facts.rs files for the engine's answer).
struct Covered {
    file: Name,
    text: ContentId,
    keys: std::vec::Vec<ItemKey>,
}

/// An answer held in memory: each known name's parts, and a `BodyCheck`'s cover (`None`: the
/// check filed a failure, or the name is no check). It says no file is skipped ([`Skipping`]
/// says some are).
struct Held(std::vec::Vec<(Name, std::vec::Vec<blaze_drive::Part>, Option<Covered>)>);

impl Today for Held {
    fn out(&self, _name: Name) -> Result<Option<ContentId>, LastError> {
        Ok(None)
    }
    fn cell(&self, _name: Name, _cell: Cell) -> Option<ContentId> {
        None
    }
}

impl Answer for Held {
    fn open(&mut self, _cx: &Cx, name: Name, seen: &mut dyn FnMut(Seen<'_>) -> Result<(), RunIdsError<'static>>) -> Result<bool, RunIdsError<'static>> {
        let Some((_, parts, _)) = self.0.iter().find(|(n, _, _)| *n == name) else { return Ok(false) };
        for part in parts {
            seen(Seen::Part(*part))?;
        }
        seen(Seen::Payload(&[]))?;
        Ok(true)
    }

    fn skipped(&self, _file: Name) -> bool {
        false
    }

    /// The join only: the check's cover names the file, text and covered keys; no key, no
    /// reads (this answer holds no checked record).
    fn body(
        &mut self,
        _cx: &Cx,
        check: Name,
        _tool: Tool,
        _known: Option<(ContentId, Name)>,
        out: &mut BodyScratch<'_>,
    ) -> Result<Option<BodyFacts>, RunIdsError<'static>> {
        out.clear();
        let Some((_, _, covered)) = self.0.iter().find(|(n, _, _)| *n == check) else { return Ok(None) };
        let none = BodyFacts { key: ABSENT, checked: Checked::Absent(Missing::NoRecord), text: ABSENT, file: check };
        let Some(covered) = covered else { return Ok(Some(none)) };
        out.extend_covers(covered.keys.iter().copied());
        Ok(Some(BodyFacts { text: covered.text, file: covered.file, ..none }))
    }
}

/// The key [`Looked`] hands for a body known today: the answer's own (the engine's task row
/// key), here a hash of the check, its text and file, and today's `UnitGraph` and `Owners` outs.
fn looked_key(tool: Tool, check: Name, text: ContentId, file: Name, graph: ContentId, owners: ContentId) -> ContentId {
    let mut h = Hasher::new("blaze-cli run ids tests looked key 1");
    h.id(&tool.0).update(&[check.kind.wire_byte()]).id(&check.subject).id(&text).update(&[file.kind.wire_byte()]).id(&file.subject).id(&graph).id(&owners);
    h.finish()
}

/// `RunIds::new`'s answer: today's outs, and no checked record. A body whose `UnitGraph` or
/// file's `Owners` out is not known today is `NotToday` naming it; one with both is keyed
/// ([`looked_key`]) and `NoRecord`.
struct Looked<'t>(SortedToday<'t>);

impl Today for Looked<'_> {
    fn out(&self, name: Name) -> Result<Option<ContentId>, LastError> {
        self.0.out(name)
    }
    fn cell(&self, name: Name, cell: Cell) -> Option<ContentId> {
        self.0.cell(name, cell)
    }
}

impl Answer for Looked<'_> {
    fn open(&mut self, _cx: &Cx, _name: Name, _seen: &mut dyn FnMut(Seen<'_>) -> Result<(), RunIdsError<'static>>) -> Result<bool, RunIdsError<'static>> {
        Ok(false)
    }

    fn skipped(&self, _file: Name) -> bool {
        false
    }

    fn body(
        &mut self,
        _cx: &Cx,
        check: Name,
        tool: Tool,
        known: Option<(ContentId, Name)>,
        out: &mut BodyScratch<'_>,
    ) -> Result<Option<BodyFacts>, RunIdsError<'static>> {
        out.clear();
        let Some((text, file)) = known else { return Ok(None) };
        let (graph, owners) = (Name::unit_graph(), blaze_drive::key::owners_of(file));
        let lookup = |name| self.0.out(name).map_err(|why| RunIdsError::EngineAnswer { name, why });
        let (key, checked) = match (lookup(graph)?, lookup(owners)?) {
            (Some(g), Some(o)) => (looked_key(tool, check, text, file, g, o), Checked::Absent(Missing::NoRecord)),
            (None, _) => (ABSENT, Checked::Absent(Missing::NotToday { name: graph })),
            (Some(_), None) => (ABSENT, Checked::Absent(Missing::NotToday { name: owners })),
        };
        Ok(Some(BodyFacts { key, checked, text, file }))
    }
}

fn part(name: Name, locate: blaze_drive::Locate) -> blaze_drive::Part {
    blaze_drive::Part { name, locate, place: 0 }
}

/// A `BodyCheck` task's cover: `file`, `text` and the sorted `keys`.
fn payload(file: Name, text: ContentId, keys: &[ItemKey]) -> Option<Covered> {
    Some(Covered { file, text, keys: keys.to_vec() })
}

const OUTER: u64 = 10;
const INNER: u64 = 11;
const HELPER: u64 = 12;

/// The two-file fixture: the root units list `app`'s units, whose crate root `src/main.rs`
/// holds `fn outer() { fn inner() {} }` (one `BodyCheck`, covering both) and `mod util;`, and
/// `src/util.rs` holds `fn helper()` (its own check) beside an `include_str!` data file and a
/// body whose check filed a failure (no cover).
struct Fixture {
    answer: Held,
    main_rs: Name,
    util_rs: Name,
    outer_check: Name,
    helper_check: Name,
}

fn fixture() -> Fixture {
    let units = Name::units();
    let app = Name::manifest(b"app/Cargo.toml");
    let (main_rs, util_rs, data) = (Name::file(b"app/src/main.rs"), Name::file(b"app/src/util.rs"), Name::file(b"app/src/words.txt"));
    let outer_check = Name::new(Kind::BodyCheck, ContentId([0x71; 32]));
    let helper_check = Name::new(Kind::BodyCheck, ContentId([0x72; 32]));
    let failed_check = Name::new(Kind::BodyCheck, ContentId([0x73; 32]));
    let rust = blaze_drive::Locate::File { edition: 2 };
    let source = blaze_drive::Locate::Source(ContentId([0x70; 32]));
    let answer = Held(std::vec![
        (units, std::vec![part(app, source)], None),
        (app, std::vec![part(main_rs, rust)], None),
        (main_rs, std::vec![part(outer_check, source), part(util_rs, rust), part(Name::new(Kind::Surface, main_rs.subject), source)], None),
        (
            util_rs,
            std::vec![part(helper_check, source), part(failed_check, source), part(data, blaze_drive::Locate::File { edition: blaze_drive::record::DATA_FILE })],
            None
        ),
        (outer_check, std::vec::Vec::new(), payload(main_rs, ContentId([0x81; 32]), &[item(APP, OUTER), item(APP, INNER)])),
        (helper_check, std::vec::Vec::new(), payload(util_rs, ContentId([0x82; 32]), &[item(APP, HELPER)])),
        (failed_check, std::vec::Vec::new(), None),
    ]);
    Fixture { answer, main_rs, util_rs, outer_check, helper_check }
}

/// The rows a walk found, sorted by item.
fn rows_of(walk: &Walked<'_>) -> std::vec::Vec<WorkspaceBody> {
    let mut rows = walk.bodies.to_vec();
    rows.sort_by_key(|row| row.item);
    rows
}

/// A fn with a nested fn is checked: the table built from the answer has both checker keys
/// under the one `BodyCheck` (its text and file from its record), so both get its key; the
/// other file's body has its own. The data file is not walked, the failed check covers nothing.
/// CONTROL: a key no record names has no row.
#[test]
fn a_nested_fn_is_keyed_by_the_check_that_covered_it() {
    let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
    let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("a root context");
    let heap = blaze_own::testing::heap();
    let mut f = fixture();
    let walk = bstd::test::expect_ok(workspace_of(&cx, &mut f.answer, tools()[Kind::BodyCheck.index()], &[], None, heap.alloc()));
    let (outer_text, helper_text) = (ContentId([0x81; 32]), ContentId([0x82; 32]));
    assert_eq!(
        rows_of(&walk),
        std::vec![
            WorkspaceBody { item: item(APP, OUTER), check: f.outer_check, text: outer_text, file: f.main_rs },
            WorkspaceBody { item: item(APP, INNER), check: f.outer_check, text: outer_text, file: f.main_rs },
            WorkspaceBody { item: item(APP, HELPER), check: f.helper_check, text: helper_text, file: f.util_rs },
        ],
        "both of main.rs's fns under its one check, util.rs's under its own"
    );
    assert!(walk.edges.iter().all(|edge| edge.pair().1 != Name::file(b"app/src/words.txt")), "the data file is not walked");

    let mut outs = std::vec![(Name::unit_graph(), GRAPH_OUT), (blaze_drive::key::owners_of(f.main_rs), OWNERS_OUT), (blaze_drive::key::owners_of(f.util_rs), OWNERS_OUT)];
    outs.sort_by_key(|(name, _)| *name);
    let today = bstd::test::expect_ok(SortedToday::new(&outs));
    let tools = tools();
    let ids = bstd::test::expect_ok(RunIds::new(&cx, ToolchainId([7; 32]), &table([1; 32]), &tools, &walk.bodies, &walk.edges, &mut Looked(today), None, Most::USUAL, blaze_own::testing::bump()));
    let key = |low: u64| ids.body_check(item(APP, low)).map(|b| b.key);
    let tool = tools[Kind::BodyCheck.index()];
    let outer_key = looked_key(tool, f.outer_check, outer_text, f.main_rs, GRAPH_OUT, OWNERS_OUT);
    assert_eq!((key(OUTER), key(INNER)), (Some(outer_key), Some(outer_key)), "the nested fn is keyed by the check that covered it");
    assert_ne!(key(HELPER), Some(outer_key), "another check, another key");
    assert!(key(HELPER).is_some());
    let back = bstd::test::expect_ok(RunIds::read(&ids.write(heap.alloc()), blaze_own::testing::bump()).map(|t| t.workspace_rows(heap.alloc()).to_vec()));
    assert_eq!(back, rows_of(&walk), "the table names each row's check, text and file");
    assert_eq!(key(13), None, "control: a fn no record covers has no row");
}

/// A forward walk that knows only `main.rs` and its check carries the rest from the last
/// answer's table (its edges and its rows of `helper`'s check) and finds the same bodies.
/// CONTROL: with no last table the first unknown record is refused by name.
#[test]
fn a_forward_walk_crosses_what_it_did_not_reach_by_the_last_table() {
    let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
    let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("a root context");
    let heap = blaze_own::testing::heap();
    let tools = tools();
    let mut f = fixture();
    let tool = tools[Kind::BodyCheck.index()];
    let full = bstd::test::expect_ok(workspace_of(&cx, &mut f.answer, tool, &[], None, heap.alloc()));
    let known = outs(false);
    let today = bstd::test::expect_ok(SortedToday::new(&known));
    let last = bstd::test::expect_ok(RunIds::new(&cx, ToolchainId([7; 32]), &table([1; 32]), &tools, &full.bodies, &full.edges, &mut Looked(today), None, Most::USUAL, blaze_own::testing::bump()));
    let mut forward = Held(f.answer.0.into_iter().filter(|(name, _, _)| *name == f.main_rs || *name == f.outer_check).collect());
    let walk = bstd::test::expect_ok(workspace_of(&cx, &mut forward, tool, &[], Some(&last), heap.alloc()));
    assert_eq!(rows_of(&walk), rows_of(&full), "the same bodies");
    let mut edges = walk.edges.to_vec();
    edges.sort_unstable();
    assert_eq!(edges, full.edges.to_vec(), "the same tree");
    match workspace_of(&cx, &mut forward, tool, &[], None, heap.alloc()) {
        Err(RunIdsError::NotWalked { name }) => assert_eq!(name, Name::units()),
        Err(other) => panic!("refused otherwise: {other}"),
        Ok(_) => panic!("control: a walk with no last table took unknown records as empty"),
    }
}

/// [`Held`] with the files the answer says the check planned no body task of
/// (`Answer::skipped`: engine_check.rs `PLACE_SKIPPED`, a features-skipped target's files).
struct Skipping {
    held: Held,
    skipped: std::vec::Vec<Name>,
}

impl Today for Skipping {
    fn out(&self, name: Name) -> Result<Option<ContentId>, LastError> {
        self.held.out(name)
    }
    fn cell(&self, name: Name, cell: Cell) -> Option<ContentId> {
        self.held.cell(name, cell)
    }
}

impl Answer for Skipping {
    fn open(&mut self, cx: &Cx, name: Name, seen: &mut dyn FnMut(Seen<'_>) -> Result<(), RunIdsError<'static>>) -> Result<bool, RunIdsError<'static>> {
        self.held.open(cx, name, seen)
    }
    fn skipped(&self, file: Name) -> bool {
        self.skipped.contains(&file)
    }
    fn body(&mut self, cx: &Cx, check: Name, tool: Tool, known: Option<(ContentId, Name)>, out: &mut BodyScratch<'_>) -> Result<Option<BodyFacts>, RunIdsError<'static>> {
        self.held.body(cx, check, tool, known, out)
    }
}

/// THE TEMPO CASE (2026-11-21, binary c0545wave91: `blaze test -p tempo-hardfork` after a whole
/// `blaze check`, exit 125, "the walk reached BodyCheck(00a930d79f39), which this request did not
/// settle and the last answer's body id table did not walk"): a member's units record lists
/// every target root, a bin whose `required-features` are off too (tempo's `localnet`); the check
/// outlines its files and plans no body task of them, so its `BodyCheck` parts have no row. The
/// answer says so (`Answer::skipped`), and the walk keeps the bin's root as a part of the units
/// and does not open it: the bodies are the fixture's own. PLANTED: the same answer not saying
/// it (a skipped file's place lost, or a standing body row dropped) is the typed refusal naming
/// the body part, never a quiet skip (rule 3).
#[test]
fn a_features_skipped_targets_bodies_are_not_walked() {
    let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
    let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("a root context");
    let heap = blaze_own::testing::heap();
    let tool = tools()[Kind::BodyCheck.index()];
    let mut plain = fixture();
    let full = bstd::test::expect_ok(workspace_of(&cx, &mut plain.answer, tool, &[], None, heap.alloc()));
    // The fixture again, its units listing a skipped bin root whose one body has no row.
    let app = Name::manifest(b"app/Cargo.toml");
    let extra = Name::file(b"app/src/bin/extra.rs");
    let unchecked = Name::new(Kind::BodyCheck, ContentId([0x74; 32]));
    let source = blaze_drive::Locate::Source(ContentId([0x70; 32]));
    let with_bin = || {
        let mut f = fixture();
        for (name, parts, _) in f.answer.0.iter_mut() {
            if *name == app {
                parts.push(part(extra, blaze_drive::Locate::File { edition: 2 }));
            }
        }
        f.answer.0.push((extra, std::vec![part(unchecked, source)], None));
        f.answer
    };
    let mut skipping = Skipping { held: with_bin(), skipped: std::vec![extra] };
    let walk = match workspace_of(&cx, &mut skipping, tool, &[], None, heap.alloc()) {
        Ok(value) => value,
        Err(e) => panic!("the skipped bin stopped the walk: {e}"),
    };
    assert_eq!(rows_of(&walk), rows_of(&full), "the bodies are the checked targets' alone");
    assert!(walk.edges.contains(&Edge::Part { parent: app, child: extra }), "the skipped root stays a part of its units");
    assert!(!walk.edges.contains(&Edge::Walked(extra)), "the skipped root is not walked");
    assert!(walk.edges.iter().all(|edge| edge.pair().1 != unchecked), "no body part of it is listed");
    // PLANTED: the answer does not say the bin is skipped: its row-less body part is refused by name.
    let mut silent = Skipping { held: with_bin(), skipped: std::vec::Vec::new() };
    match workspace_of(&cx, &mut silent, tool, &[], None, heap.alloc()) {
        Err(RunIdsError::NotWalked { name }) => assert_eq!(name, unchecked, "the refusal names the body part with no row"),
        Err(other) => panic!("refused otherwise: {other}"),
        Ok(_) => panic!("planted: a body part with no row was walked past"),
    }
}

// --- Each unit's rows at its view (D191) ---

const LIB: u8 = 0x41;
const LIB_TEST: u8 = 0x42;
const BIN: u8 = 0x43;

fn unit(byte: u8, root: Name) -> UnitRoot {
    let key = CrateItemKey(ContentId([byte; 32]));
    UnitRoot { root, view: unit_view(byte), prefix: key.prefix(), test_atom: blaze_expand::Tri::of(byte == LIB_TEST) }
}

/// The view of the unit `byte` (blaze-drive view.rs `ViewKey::of_member`: its own root, the
/// package's name, the test flag of `LIB_TEST`).
fn unit_view(byte: u8) -> ViewKey {
    ViewKey::of_member(blaze_drive::view::MemberView::simple(&[byte], b"pkg", byte == LIB_TEST))
}

/// `check`'s name at the view of the unit `byte`.
fn view_name(check: Name, byte: u8) -> Name {
    at_view(check, UnitView::At(unit_view(byte)))
}

/// The package of three units D191 plans rows for: the library `pkg` (root `src/lib.rs`, which
/// holds `f` and `mod shared;`), its test build (the same root), and a bin (root `src/main.rs`,
/// which holds `main` and `mod shared;` too); `src/shared.rs` holds `g`. The rows `Full` plans
/// (rank: the lib, the bin, then the test build): `f` plain under the lib and at the test
/// build's view; `g` plain under the lib, at the bin's view and at the test build's; `main`
/// plain under the bin. `g`'s test-build row covers its own text (`cfg!(test)` read in it).
/// `planned`: false is the rule before D191 (the first holder checks alone): plain rows only.
struct Views {
    answer: Held,
    units: std::vec::Vec<UnitRoot>,
    f: Name,
    g: Name,
    main: Name,
}

fn views(planned: bool) -> Views {
    let rust = blaze_drive::Locate::File { edition: 2 };
    let source = blaze_drive::Locate::Source(ContentId([0x70; 32]));
    let pkg = Name::manifest(b"pkg/Cargo.toml");
    let (lib_rs, main_rs, shared_rs) = (Name::file(b"pkg/src/lib.rs"), Name::file(b"pkg/src/main.rs"), Name::file(b"pkg/src/shared.rs"));
    let (f, g, main) = (Name::new(Kind::BodyCheck, ContentId([0x91; 32])), Name::new(Kind::BodyCheck, ContentId([0x92; 32])), Name::new(Kind::BodyCheck, ContentId([0x93; 32])));
    let units = std::vec![unit(LIB, lib_rs), unit(LIB_TEST, lib_rs), unit(BIN, main_rs)];
    let at = view_name;
    let mut rows = std::vec![
        (Name::units(), std::vec![part(pkg, source)], None),
        (pkg, std::vec![part(lib_rs, rust), part(main_rs, rust)], None),
        (lib_rs, std::vec![part(f, source), part(shared_rs, rust)], None),
        (main_rs, std::vec![part(main, source), part(shared_rs, rust)], None),
        (shared_rs, std::vec![part(g, source)], None),
        (f, std::vec::Vec::new(), payload(lib_rs, ContentId([0xa1; 32]), &[item(LIB, 1)])),
        (g, std::vec::Vec::new(), payload(shared_rs, ContentId([0xa2; 32]), &[item(LIB, 2)])),
        (main, std::vec::Vec::new(), payload(main_rs, ContentId([0xa3; 32]), &[item(BIN, 3)])),
    ];
    if planned {
        rows.push((at(f, LIB_TEST), std::vec::Vec::new(), payload(lib_rs, ContentId([0xa1; 32]), &[item(LIB_TEST, 1)])));
        rows.push((at(g, BIN), std::vec::Vec::new(), payload(shared_rs, ContentId([0xa2; 32]), &[item(BIN, 2)])));
        rows.push((at(g, LIB_TEST), std::vec::Vec::new(), payload(shared_rs, ContentId([0xb2; 32]), &[item(LIB_TEST, 2)])));
    }
    Views { answer: Held(rows), units, f, g, main }
}

/// D191: every unit that holds a body has a row of its own, found at its view. The test build's
/// `f` and `g` (what a `#[cfg(test)] mod tests` test calls through the test build's keys) and
/// the bin's `g` (a file a lib and a bin both `mod`) each have a row under that unit's prefix,
/// named at its view; each base row stays under its own unit. PLANTED (the rule before D191, the
/// first holder checks alone): the test build's and the bin's keys have no row, and the base
/// rows (the library's keys) are not taken for them. CONTROL: without the units the walk reads
/// the plain rows alone, which this fixture's planned rows do not change.
#[test]
fn each_unit_that_holds_a_body_has_its_own_row_at_its_view() {
    let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
    let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("a root context");
    let heap = blaze_own::testing::heap();
    let tool = tools()[Kind::BodyCheck.index()];
    let mut v = views(true);
    let walk = bstd::test::expect_ok(workspace_of(&cx, &mut v.answer, tool, &v.units, None, heap.alloc()));
    let rows = rows_of(&walk);
    let row = |key: ItemKey| rows.iter().find(|row| row.item == key).map(|row| row.check);
    let at = view_name;
    assert_eq!(row(item(LIB, 1)), Some(v.f), "the library's f: the base row, plain");
    assert_eq!(row(item(LIB_TEST, 1)), Some(at(v.f, LIB_TEST)), "the test build's f: at its view");
    assert_eq!(row(item(LIB, 2)), Some(v.g), "the library's g: the base row");
    assert_eq!(row(item(BIN, 2)), Some(at(v.g, BIN)), "the bin's g: at its view");
    assert_eq!(row(item(LIB_TEST, 2)), Some(at(v.g, LIB_TEST)), "the test build's g: at its view");
    assert_eq!(row(item(BIN, 3)), Some(v.main), "the bin's main, one holder: plain");
    assert_eq!(rows.len(), 6, "one row a (body, holder): {rows:?}");
    let g_test = rows.iter().find(|row| row.item == item(LIB_TEST, 2)).map(|row| row.text);
    assert_eq!(g_test, Some(ContentId([0xb2; 32])), "the test build's g is its own check's, not the base's");
    // Every library key is under a plain name (the base rows): none under a view's.
    for row in rows.iter().filter(|row| prefix_of(row.item) == [LIB; 8]) {
        assert!(row.check == v.f || row.check == v.g, "a library key under a view's name: {row:?}");
    }

    // PLANTED: the first holder checks alone. The test build's and the bin's keys have no row;
    // nothing of the library's is taken for them.
    let mut old = views(false);
    let walk = bstd::test::expect_ok(workspace_of(&cx, &mut old.answer, tool, &old.units, None, heap.alloc()));
    let rows = rows_of(&walk);
    for key in [item(LIB_TEST, 1), item(LIB_TEST, 2), item(BIN, 2)] {
        assert!(rows.iter().all(|row| row.item != key), "planted: {key:?} has a row under the old rule");
    }
    assert_eq!(rows.len(), 3, "the base rows alone: {rows:?}");
    // The table built from those rows: a test-build call is refused with no row at its view.
    let mut held = table([1; 32]);
    held.0.push(Row { byte: LIB, name: "pkg", place: Place::Checkout, deps: &[] });
    held.0.push(Row { byte: LIB_TEST, name: "pkg (test)", place: Place::Checkout, deps: &[] });
    held.0.push(Row { byte: BIN, name: "pkg (bin)", place: Place::Checkout, deps: &[] });
    let today = bstd::test::expect_ok(SortedToday::new(&[]));
    let tools = tools();
    let ids = bstd::test::expect_ok(RunIds::new(&cx, ToolchainId([7; 32]), &held, &tools, &walk.bodies, &walk.edges, &mut Looked(today), None, Most::USUAL, blaze_own::testing::bump()));
    match ids.runnable(item(LIB_TEST, 1)) {
        Err(NotRunnable::NoRow(no_row)) => assert!(std::format!("{no_row}").contains("no row at this unit's view"), "{no_row}"),
        other => panic!("planted: the test build's f was {other:?}"),
    }

    // CONTROL: without the units, the planned answer gives the plain rows alone.
    let mut plain = views(true);
    let walk = bstd::test::expect_ok(workspace_of(&cx, &mut plain.answer, tool, &[], None, heap.alloc()));
    assert_eq!(rows_of(&walk).len(), 3, "the plain rows alone");
}

/// A row at a unit's view whose keys are another unit's (a planner that checked the view under
/// the base unit) is refused by name, never taken. CONTROL: the fixture as planned walks.
#[test]
fn a_view_row_of_another_units_keys_is_refused() {
    let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
    let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("a root context");
    let heap = blaze_own::testing::heap();
    let tool = tools()[Kind::BodyCheck.index()];
    let mut v = views(true);
    let wrong = view_name(v.f, LIB_TEST);
    for (name, _, covered) in v.answer.0.iter_mut() {
        if *name == wrong {
            *covered = payload(Name::file(b"pkg/src/lib.rs"), ContentId([0xa1; 32]), &[item(LIB, 1)]);
        }
    }
    match workspace_of(&cx, &mut v.answer, tool, &v.units, None, heap.alloc()) {
        Err(RunIdsError::ViewOfAnotherUnit { check, unit: at, covered }) => {
            assert_eq!((check, at, covered), (wrong, [LIB_TEST; 8], [LIB; 8]), "the refusal names the view, its unit and the keys' crate");
        }
        Err(other) => panic!("refused otherwise: {other}"),
        Ok(_) => panic!("a view row of the library's keys was taken for the test build"),
    }
    let mut ok = views(true);
    // The control: the same views over the test build's own keys are taken.
    bstd::test::expect_ok(workspace_of(&cx, &mut ok.answer, tool, &ok.units, None, heap.alloc()));
}

// --- A workspace body's reads, BY NEED (the module doc, case 3) ---

/// The byte of member `at`'s crate key (and of its one body's check, text and file).
fn member(at: usize) -> u8 {
    0x80 + u8::try_from(at).expect("fixture index")
}

/// `n` workspace members, each a checkout crate with one body (`item(member(i), 1)`), beside
/// `core`; and those bodies.
fn members(n: usize) -> (Table, std::vec::Vec<WorkspaceBody>) {
    let mut rows = std::vec![Row { byte: CORE, name: "core", place: Place::Toolchain, deps: &[] }];
    let mut bodies = std::vec::Vec::new();
    for at in 0..n {
        let byte = member(at);
        let name: &'static str = std::boxed::Box::leak(std::format!("member{at}").into_boxed_str());
        rows.push(Row { byte, name, place: Place::Checkout, deps: &[0] });
        bodies.push(member_body(byte, 1));
    }
    (Table(rows), bodies)
}

/// A body of the member whose byte is `byte`, its check named by `byte` and `low`.
fn member_body(byte: u8, low: u64) -> WorkspaceBody {
    let mut subject = [byte; 32];
    subject[..8].copy_from_slice(&low.to_le_bytes());
    WorkspaceBody {
        item: item(byte, low),
        check: Name::new(Kind::BodyCheck, ContentId(subject)),
        text: ContentId([byte; 32]),
        file: Name::new(Kind::FileItems, ContentId([byte; 32])),
    }
}

/// An answer that checked every body clean: a body's key is its check's subject, its verdict
/// `Clean`. Its reads are not this seam's (`BodyReads`).
struct Cleanly;

impl Today for Cleanly {
    fn out(&self, _name: Name) -> Result<Option<ContentId>, LastError> {
        Ok(None)
    }
    fn cell(&self, _name: Name, _cell: Cell) -> Option<ContentId> {
        None
    }
}

impl Answer for Cleanly {
    fn open(&mut self, _cx: &Cx, _name: Name, _seen: &mut dyn FnMut(Seen<'_>) -> Result<(), RunIdsError<'static>>) -> Result<bool, RunIdsError<'static>> {
        Ok(false)
    }
    fn skipped(&self, _file: Name) -> bool {
        false
    }
    fn body(&mut self, _cx: &Cx, check: Name, _tool: Tool, known: Option<(ContentId, Name)>, out: &mut BodyScratch<'_>) -> Result<Option<BodyFacts>, RunIdsError<'static>> {
        out.clear();
        let Some((text, file)) = known else { return Ok(None) };
        Ok(Some(BodyFacts { key: check.subject, checked: Checked::Clean, text, file }))
    }
}

/// A source of proofs that counts each check it is asked, and has no row of `dropped`. Each
/// row reads `each` cells, every one standing today.
struct Counted {
    asked: core::cell::RefCell<std::vec::Vec<Name>>,
    dropped: Option<Name>,
    each: u32,
}

impl Counted {
    fn new(dropped: Option<Name>) -> Counted {
        Counted { asked: core::cell::RefCell::new(std::vec::Vec::new()), dropped, each: 3 }
    }
}

impl BodyReads for Counted {
    fn proof(&self, check: Name, most: u32) -> Result<Proof, Unread> {
        self.asked.borrow_mut().push(check);
        if self.dropped == Some(check) {
            return Err(Unread::NoRow { check });
        }
        if self.each > most {
            return Err(Unread::TooManyReads { check, count: bstd::int::idx(self.each), most });
        }
        let mut fold = ProofFold::new(check);
        for k in 0..self.each {
            let digest = ContentId([k.to_le_bytes()[0] ^ check.subject.0[0]; 32]);
            fold.read(&[k.to_le_bytes()[0]; 32], &digest, &digest);
        }
        Ok(fold.finish())
    }
}

/// The table of `n` members, built with the caps `most`.
fn members_ids(n: usize, most: Most) -> Result<RunIds<'static>, RunIdsError<'static>> {
    let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
    let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("a root context");
    let (table, bodies) = members(n);
    let table: &'static Table = std::boxed::Box::leak(std::boxed::Box::new(table));
    RunIds::new(&cx, ToolchainId([7; 32]), table, &tools(), &bodies, &[], &mut Cleanly, None, most, blaze_own::testing::bump())
}

/// What a run that reaches members 0 and 1 sees, by `R`: each one's gate, its id (key and
/// reads) and today's digest of its one read; and the checks the source was asked.
fn reach_two<R: Reading>(n: usize) -> (std::vec::Vec<(ContentId, std::vec::Vec<Read>)>, u32, usize) {
    let ids = bstd::test::expect_ok(members_ids(n, Most::USUAL));
    let (source, asked) = (Counted::new(None), Asked::default());
    let ids = bstd::test::expect_ok(ids.reading::<R>(ReadsFrom::new(&source, &asked, Most::USUAL)));
    let mut seen = std::vec::Vec::new();
    for at in 0..2 {
        let body = item(member(at), 1);
        let _ran = ids.runnable(body).unwrap_or_else(|why| panic!("member {at} runs: {why}"));
        let id = ids.body_check(body).expect("a member's body has an id");
        assert_eq!(id.reads.len(), 1, "one read: its check's proof");
        assert_eq!(ids.today(&id.reads[0].fact), Some(id.reads[0].digest), "every read stands, so the proof does");
        seen.push((id.key, id.reads.to_vec()));
    }
    let asked_of = source.asked.borrow().len();
    (seen, asked.bodies(), asked_of)
}

/// (a) A run that reaches 2 of the workspace's bodies reads exactly those 2 bodies' reads,
/// whether the workspace has 8 members or 64: the table holds no read, the gate reads by need.
/// CONTROL: the `Eager` strategy (the old table's work) reads every member's, and hands the 2
/// reached bodies the same keys and reads.
#[test]
fn a_run_reads_only_the_bodies_it_reaches() {
    let (small, small_read, small_asked) = reach_two::<ByNeed>(8);
    let (large, large_read, large_asked) = reach_two::<ByNeed>(64);
    assert_eq!((small_read, small_asked), (2, 2), "8 members: the 2 reached");
    assert_eq!((large_read, large_asked), (2, 2), "64 members: still the 2 reached");
    assert_eq!(small, large, "the 2 bodies' ids do not depend on the members around them");
    let (eager, eager_read, eager_asked) = reach_two::<Eager>(64);
    assert_eq!((eager_read, eager_asked), (64, 64), "control: the eager table reads every member's");
    assert_eq!(eager, large, "control: equal keys and reads");
}

/// (b) A body whose row the stored answer no longer has is refused at its call with a typed
/// `Unread::NoRow` naming its check, asked once (not retried); the other body runs. CONTROL:
/// with the row there it runs.
#[test]
fn a_dropped_row_refuses_its_call_only() {
    let dropped = member_body(member(1), 1).check;
    let ids = bstd::test::expect_ok(members_ids(8, Most::USUAL));
    let (source, asked) = (Counted::new(Some(dropped)), Asked::default());
    let ids = bstd::test::expect_ok(ids.reading::<ByNeed>(ReadsFrom::new(&source, &asked, Most::USUAL)));
    let gone = item(member(1), 1);
    assert_eq!(ids.runnable(gone).err(), Some(NotRunnable::Unread(Unread::NoRow { check: dropped })), "refused by name");
    assert_eq!(ids.runnable(gone).err(), Some(NotRunnable::Unread(Unread::NoRow { check: dropped })), "the same refusal again");
    assert!(ids.body_check(gone).is_none(), "no id for a body whose reads cannot be read");
    assert_eq!(source.asked.borrow().iter().filter(|check| **check == dropped).count(), 1, "asked once, never retried");
    assert!(ids.runnable(item(member(0), 1)).is_ok(), "the other body runs");
    let whole = bstd::test::expect_ok(members_ids(8, Most::USUAL));
    let (source, asked) = (Counted::new(None), Asked::default());
    let whole = bstd::test::expect_ok(whole.reading::<ByNeed>(ReadsFrom::new(&source, &asked, Most::USUAL)));
    assert!(whole.runnable(gone).is_ok(), "control: with its row it runs");
}

/// A table handed no source refuses a body whose check runs with `NoSource`, never a guess.
#[test]
fn a_table_with_no_source_reads_nothing() {
    let ids = bstd::test::expect_ok(members_ids(2, Most::USUAL));
    let check = member_body(member(0), 1).check;
    assert_eq!(ids.runnable(item(member(0), 1)).err(), Some(NotRunnable::Unread(Unread::NoSource { check })));
}

/// (d) Past the body cap the table is a typed error naming the crate with the most rows and
/// the count, made before any row; past the reads cap a proof is a typed error at the call.
/// CONTROL: the usual caps build and run the same input.
#[test]
fn a_planted_cap_is_a_typed_error() {
    let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
    let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("a root context");
    let (table, mut bodies) = members(8);
    bodies.push(member_body(member(2), 2));
    bodies.push(member_body(member(2), 3));
    let tiny = Most { bodies: 4, reads: Most::USUAL.reads };
    match RunIds::new(&cx, ToolchainId([7; 32]), &table, &tools(), &bodies, &[], &mut Cleanly, None, tiny, blaze_own::testing::bump()) {
        Err(RunIdsError::TooManyBodies { krate, rows, count, most }) => {
            assert_eq!((krate, rows, count, most), ("member2", 3, 10, 4), "names the crate, its rows, the count and the cap");
        }
        Err(other) => panic!("refused otherwise: {other}"),
        Ok(_) => panic!("10 bodies past a cap of 4 were taken"),
    }
    let ids = match RunIds::new(&cx, ToolchainId([7; 32]), &table, &tools(), &bodies, &[], &mut Cleanly, None, Most::USUAL, blaze_own::testing::bump()) {
        Ok(value) => value,
        Err(e) => panic!("control: {e}"),
    };
    let (source, asked) = (Counted::new(None), Asked::default());
    let few = Most { bodies: Most::USUAL.bodies, reads: 2 };
    let capped = bstd::test::expect_ok(ids.reading::<ByNeed>(ReadsFrom::new(&source, &asked, few)));
    let check = member_body(member(0), 1).check;
    assert_eq!(capped.runnable(item(member(0), 1)).err(), Some(NotRunnable::Unread(Unread::TooManyReads { check, count: 3, most: 2 })));
    let ids = bstd::test::expect_ok(members_ids(8, Most::USUAL));
    let usual = bstd::test::expect_ok(ids.reading::<ByNeed>(ReadsFrom::new(&source, &asked, Most::USUAL)));
    assert!(usual.runnable(item(member(0), 1)).is_ok(), "control: the usual cap folds 3 reads");
}

/// A table with non-zero body-row padding bytes (49..56) or header reserved bytes (32..40) is a
/// typed error, never accepted silently. CONTROL: the table itself reads.
#[test]
fn a_body_row_of_the_last_form_is_a_typed_error() {
    let heap = blaze_own::testing::heap();
    let bytes = ids(ToolchainId([7; 32]), &table([1; 32])).write(heap.alloc()).to_vec();
    let (dir_start, shard_start, shard_len) = bundled_first_body_shard(&bytes);
    let mut old = bytes.clone();
    old[shard_start + SHARD_HEADER + 52] = 1;
    reseal_shard_key(&mut old, dir_start, shard_start, shard_len);
    assert!(matches!(RunIds::read(&old, blaze_own::testing::bump()).err(), Some(TableError::BodyPadding { at: 0 })), "a body row's zero bytes");
    let mut header = bytes.clone();
    header[32] = 1;
    assert!(matches!(RunIds::read(&header, blaze_own::testing::bump()).err(), Some(TableError::Padding)), "the header's zero bytes");
    assert!(RunIds::read(&bytes, blaze_own::testing::bump()).is_ok(), "control");
}

// --- A constructor's row is its ADT's head task's (engine_heads.rs `ctor_facts`) ---

/// A tuple struct's constructor key in `app` (a struct's is a member key, front2 keys.rs
/// `member_key_of`; here any key of `app` no body covers).
const CTOR: u64 = 20;

/// An answer whose head task `head` (a `Signature`) files run facts of class `checked`; every
/// other check is clean ([`Cleanly`]'s rule). A check's key is its subject.
struct HeadFacts {
    head: Name,
    checked: Checked,
}

impl Today for HeadFacts {
    fn out(&self, _name: Name) -> Result<Option<ContentId>, LastError> {
        Ok(None)
    }
    fn cell(&self, _name: Name, _cell: Cell) -> Option<ContentId> {
        None
    }
}

impl Answer for HeadFacts {
    fn open(&mut self, _cx: &Cx, _name: Name, _seen: &mut dyn FnMut(Seen<'_>) -> Result<(), RunIdsError<'static>>) -> Result<bool, RunIdsError<'static>> {
        Ok(false)
    }
    fn skipped(&self, _file: Name) -> bool {
        false
    }
    fn body(&mut self, _cx: &Cx, check: Name, _tool: Tool, known: Option<(ContentId, Name)>, out: &mut BodyScratch<'_>) -> Result<Option<BodyFacts>, RunIdsError<'static>> {
        out.clear();
        let Some((text, file)) = known else { return Ok(None) };
        let checked = if check == self.head { self.checked } else { Checked::Clean };
        Ok(Some(BodyFacts { key: check.subject, checked, text, file }))
    }
}

/// A CONSTRUCTOR is keyed and gated by its ADT's head task. The fixture's `main.rs` lists the
/// ADT's head task (a `Signature` part) whose run facts cover the constructor's key: the walk
/// gives the constructor a row under that task's name, its text and file; the gate lets it run
/// on the head row's proof (the source is asked that task's name); the table written and read
/// back keeps the check's kind (form 5). TWIN: the head task's facts `Untyped`
/// (`TYPES_NOT_CHECKED`: an ADT's head that did not freeze) refuse the call with that verdict.
/// CONTROL, the cause removed: the same answer with no `Signature` part listed gives the
/// constructor no row, and the call is `NoRow` (what a constructor met before: "the body ids
/// hold nothing for ... none this fn's"); the bodies' rows are as they were.
#[test]
fn a_constructor_is_keyed_and_gated_by_its_adts_head_task() {
    let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
    let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("a root context");
    let heap = blaze_own::testing::heap();
    let tool = tools()[Kind::BodyCheck.index()];
    let head = Name::new(Kind::Signature, ContentId([0x75; 32]));
    let head_text = ContentId([0x83; 32]);
    let ctor = item(APP, CTOR);
    let mut listed = fixture();
    let main_rs = listed.main_rs;
    for (name, parts, _) in listed.answer.0.iter_mut() {
        if *name == main_rs {
            parts.push(part(head, blaze_drive::Locate::Source(ContentId([0x70; 32]))));
        }
    }
    listed.answer.0.push((head, std::vec::Vec::new(), payload(main_rs, head_text, &[ctor])));
    let walk = bstd::test::expect_ok(workspace_of(&cx, &mut listed.answer, tool, &[], None, heap.alloc()));
    let rows = rows_of(&walk);
    assert!(rows.contains(&WorkspaceBody { item: ctor, check: head, text: head_text, file: main_rs }), "the constructor's row is its ADT's head task's: {rows:?}");

    let mut plain = fixture();
    let without = bstd::test::expect_ok(workspace_of(&cx, &mut plain.answer, tool, &[], None, heap.alloc()));
    let plain_rows = rows_of(&without);
    assert!(plain_rows.iter().all(|row| row.item != ctor), "control: with no `Signature` part the constructor has no row");
    assert_eq!(rows.iter().filter(|row| row.item != ctor).copied().collect::<std::vec::Vec<_>>(), plain_rows, "control: the bodies' rows are as they were");

    let tools = tools();
    let ids_of = |bodies: &[WorkspaceBody], edges: &[Edge], checked: Checked| {
        bstd::test::expect_ok(RunIds::new(&cx, ToolchainId([7; 32]), &table([1; 32]), &tools, bodies, edges, &mut HeadFacts { head, checked }, None, Most::USUAL, blaze_own::testing::bump()))
    };
    let clean = ids_of(&walk.bodies, &walk.edges, Checked::Clean);
    let back = bstd::test::expect_ok(RunIds::read(&clean.write(heap.alloc()), blaze_own::testing::bump()).map(|t| t.workspace_rows(heap.alloc()).to_vec()));
    assert_eq!(back.iter().find(|row| row.item == ctor).map(|row| row.check), Some(head), "the table read back names the head task, its kind with it");
    let (source, asked) = (Counted::new(None), Asked::default());
    let clean = bstd::test::expect_ok(clean.reading::<ByNeed>(ReadsFrom::new(&source, &asked, Most::USUAL)));
    assert!(clean.runnable(ctor).is_ok(), "a constructor of a head that froze runs");
    assert!(source.asked.borrow().contains(&head), "on the head row's proof");

    let untyped = Checked::Incomplete { rule: crate::body_types::TYPES_NOT_CHECKED };
    let broken = ids_of(&walk.bodies, &walk.edges, untyped);
    assert_eq!(broken.runnable(ctor), Err(NotRunnable::Checked(untyped)), "twin: an ADT's head not frozen refuses its constructor");

    let bare = ids_of(&without.bodies, &without.edges, Checked::Clean);
    assert!(matches!(bare.runnable(ctor), Err(NotRunnable::NoRow(_))), "control: no `Signature` part, no row (`hold nothing`)");
}

/// Member row for the minimal `BZCL` v9 fixture with no deps, packs, or scripts.
struct MemberRowSpec<'a> {
    key_byte: u8,
    name: &'a str,
    pkg: &'a str,
    dir: &'a str,
    root: &'a str,
    side: Side,
    is_test: bool,
}

/// Regression test for D191 `ViewOfAnotherUnit` when a workspace library is compiled on BOTH
/// `Side::Target` and `Side::Macro` (a library a workspace proc-macro crate depends on) as well as
/// `test = true`, plus the residual collision path where two member units share every `MemberView`
/// field (e.g. a lib and an example on the same root/name/package).
///
/// CONTROL (rule 23): giving the Target and Macro units the same `ViewKey` (the pre-fix bug where
/// `ViewKey::of_member` hashed only `(root, name, test)`) reproduces `RunIdsError::ViewOfAnotherUnit`.
#[test]
fn target_and_macro_side_member_units_get_distinct_views_and_walk_without_clash() {
    let io = Io::simulated(SimWorld::new(3, Limits::USUAL));
    let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("a root context");
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();

    let encode_list = |specs: &[MemberRowSpec<'_>]| -> crate::guarded::Scratch<'_, u8> {
        with alloc = alloc {
            let mut str_heap = crate::guarded::Scratch::new();
            let mut put_str = |s: &str| -> [u8; 8] {
                let off = u32::try_from(str_heap.len()).unwrap();
                let len = u32::try_from(s.len()).unwrap();
                with alloc = alloc {
                    str_heap.extend_from_slice(s.as_bytes());
                }
                let mut out = [0u8; 8];
                out[..4].copy_from_slice(&off.to_le_bytes());
                out[4..].copy_from_slice(&len.to_le_bytes());
                out
            };
            let mut rows = crate::guarded::Scratch::with_capacity(specs.len() * ROW);
            for spec in specs {
                let start = rows.len();
                rows.extend_from_slice(&[spec.key_byte; 32]); // key
                rows.extend_from_slice(&put_str(spec.name)); // name
                rows.extend_from_slice(&put_str(spec.root)); // root
                rows.extend_from_slice(&put_str("/0/")); // shown_from
                rows.extend_from_slice(&0u32.to_le_bytes()); // deps start
                rows.extend_from_slice(&0u32.to_le_bytes()); // deps count
                rows.push(match spec.side {
                    Side::Target => 0,
                    Side::Macro => 1,
                });
                // MEMBER = 4, TEST = 16
                rows.push(4u8 | if spec.is_test { TEST } else { 0 });
                rows.extend_from_slice(&[0u8; 34]); // no script
                // EnvFacts at offset 100
                rows.extend_from_slice(&put_str(spec.name)); // crate_name
                rows.extend_from_slice(&put_str(spec.pkg)); // package
                rows.extend_from_slice(&put_str("0.1.0")); // version
                rows.extend_from_slice(&put_str("")); // bin
                rows.extend_from_slice(&put_str(spec.dir)); // member dir
                // ENV_PACKAGE (1) | ENV_MEMBER (16) = 17
                rows.extend_from_slice(&[17u8, 0, 0, 0]);
                for _ in 0..8 {
                    rows.extend_from_slice(&put_str("")); // meta
                }
                rows.extend_from_slice(&put_str("")); // bin_exes
                assert_eq!(rows.len() - start, ROW);
            }
            let mut by_key = crate::guarded::Scratch::with_capacity(specs.len());
            by_key.extend_from_iter(0..specs.len());
            by_key.sort_unstable_by_key(|&i| [specs[i].key_byte; 32]);
            let mut out = crate::guarded::Scratch::with_capacity(HEADER_LEN + rows.len() + specs.len() * 4 + str_heap.len());
            out.extend_from_slice(b"BZCL");
            out.extend_from_slice(&VERSION.to_le_bytes());
            out.extend_from_slice(&[0, 0]);
            out.extend_from_slice(&u32::try_from(specs.len()).unwrap().to_le_bytes()); // n
            out.extend_from_slice(&0u32.to_le_bytes()); // d
            out.extend_from_slice(&u32::try_from(str_heap.len()).unwrap().to_le_bytes()); // heap
            for _ in 0..5 {
                out.extend_from_slice(&NONE.to_le_bytes()); // sysroot
            }
            for _ in 0..6 {
                out.extend_from_slice(&0u32.to_le_bytes()); // t, c, m, u, q, p
            }
            assert_eq!(out.len(), HEADER_LEN);
            out.extend_from_slice(&rows);
            for &idx in by_key.iter() {
                out.extend_from_slice(&u32::try_from(idx).unwrap().to_le_bytes());
            }
            out.extend_from_slice(&str_heap);
            out
        }
    };

    let encoded = encode_list(&[
        MemberRowSpec { key_byte: 0x11, name: "blaze_int", pkg: "blaze-int", dir: "crates/blaze-int", root: "/0/crates/blaze-int/src/lib.rs", side: Side::Target, is_test: false },
        MemberRowSpec { key_byte: 0x22, name: "blaze_int", pkg: "blaze-int", dir: "crates/blaze-int", root: "/0/crates/blaze-int/src/lib.rs", side: Side::Macro, is_test: false },
        MemberRowSpec { key_byte: 0x33, name: "blaze_int", pkg: "blaze-int", dir: "crates/blaze-int", root: "/0/crates/blaze-int/src/lib.rs", side: Side::Target, is_test: true },
        // Residual collision: two distinct crates sharing every MemberView field (e.g. Lib + Example).
        MemberRowSpec { key_byte: 0x44, name: "dup", pkg: "dup", dir: "crates/dup", root: "/0/crates/dup/src/lib.rs", side: Side::Target, is_test: false },
        MemberRowSpec { key_byte: 0x55, name: "dup", pkg: "dup", dir: "crates/dup", root: "/0/crates/dup/src/lib.rs", side: Side::Target, is_test: false },
    ]);
    let list = bstd::test::expect_ok(CrateList::open(&encoded));

    // 1. All five member units receive strictly distinct ViewKeys via `unit_roots` -> `unit_view`.
    let roots = bstd::test::expect_ok(unit_roots(&list, alloc));
    assert_eq!(roots.len(), 5);
    let [u_target, u_macro, u_test, u_dup0, u_dup1] = [roots[0], roots[1], roots[2], roots[3], roots[4]];
    assert_ne!(u_target.view, u_macro.view, "Target and Macro side units sharing (root, name, test) must have distinct ViewKeys");
    assert_ne!(u_target.view, u_test.view, "Target and Test units must have distinct ViewKeys");
    assert_ne!(u_macro.view, u_test.view, "Macro and Test units must have distinct ViewKeys");
    assert_ne!(u_dup0.view, u_dup1.view, "residual MemberView collision must be disambiguated by crate key");

    // 2. Plan rows under `Full` for `blaze-int`'s three units and verify `workspace_of` resolves all three.
    let rust = blaze_drive::Locate::File { edition: 2 };
    let source = blaze_drive::Locate::Source(ContentId([0x70; 32]));
    let pkg = Name::manifest(b"crates/blaze-int/Cargo.toml");
    let lib_rs = Name::file(b"crates/blaze-int/src/lib.rs");
    let body = Name::new(Kind::BodyCheck, ContentId([0x99; 32]));
    let body_text = ContentId([0xaa; 32]);
    let views = [u_target.view, u_macro.view, u_test.view];
    let row_target = at_view(body, Full::view_of(&views, 0));
    let row_macro = at_view(body, Full::view_of(&views, 1));
    let row_test = at_view(body, Full::view_of(&views, 2));
    assert_eq!(row_target, body, "rank 0 is the base row");
    assert_ne!(row_macro, row_target);
    assert_ne!(row_test, row_target);
    assert_ne!(row_macro, row_test);

    let mk_held = |r0: Name, r1: Name, r2: Name| {
        let mut entries = std::vec::Vec::new();
        for (n, p) in [(Name::units(), part(pkg, source)), (pkg, part(lib_rs, rust)), (lib_rs, part(body, source))] {
            entries.push((n, [p].into(), None));
        }
        for (r, k) in [(r0, 0x11), (r1, 0x22), (r2, 0x33)] {
            entries.push((r, [].into(), payload(lib_rs, body_text, &[item(k, 1)])));
        }
        Held(entries)
    };
    let mut answer = mk_held(row_target, row_macro, row_test);
    let tool = tools()[Kind::BodyCheck.index()];
    let active = [u_target, u_macro, u_test];
    let walk = match workspace_of(&cx, &mut answer, tool, &active, None, alloc) {
        Ok(value) => value,
        Err(e) => panic!("expected clean walk: {e}"),
    };
    let rows = rows_of(&walk);
    assert_eq!(rows.len(), 3, "every holder (Target, Macro, Test) resolves its own body row: {rows:?}");
    assert_eq!(rows.iter().find(|r| r.item == item(0x11, 1)).map(|r| r.check), Some(row_target));
    assert_eq!(rows.iter().find(|r| r.item == item(0x22, 1)).map(|r| r.check), Some(row_macro));
    assert_eq!(rows.iter().find(|r| r.item == item(0x33, 1)).map(|r| r.check), Some(row_test));

    // 3. PLANTED CONTROL (rule 23): collapsing Target and Macro onto the same ViewKey (pre-fix bug)
    //    causes `workspace_of` to trip `RunIdsError::ViewOfAnotherUnit` when querying Target's view.
    let colliding_macro = UnitRoot { view: u_target.view, ..u_macro };
    let bad_views = [u_target.view, colliding_macro.view, u_test.view];
    let bad_macro_row = at_view(body, Full::view_of(&bad_views, 1));
    let mut bad_answer = mk_held(body, bad_macro_row, row_test);
    let bad_active = [u_target, colliding_macro, u_test];
    match workspace_of(&cx, &mut bad_answer, tool, &bad_active, None, alloc) {
        Err(RunIdsError::ViewOfAnotherUnit { check, unit, covered }) => {
            assert_eq!(check, bad_macro_row);
            assert_eq!(unit, u_target.prefix);
            assert_eq!(covered, u_macro.prefix);
        }
        Err(other) => panic!("planted control: expected ViewOfAnotherUnit, got: {other}"),
        Ok(_) => panic!("planted control: colliding Target/Macro views unexpectedly passed"),
    }
}

// --- Sharded `BZRM` v6 + `BZRC` v1 bounded ItemKey-radix tests ---

/// Helper oracle for sharded delta tests: tracks changed names, optional `page_bits` Bloom mask,
/// and `unit_graph_unchanged` flag.
struct ShardedTestOracle<'a> {
    changed: &'a [Name],
    page_bits: u8,
    unit_graph_unchanged: bool,
}

impl ReuseOracle for ShardedTestOracle<'_> {
    fn unchanged(&self, name: Name) -> bool {
        !self.changed.contains(&name)
    }

    fn changed_page_mask(&self) -> Option<(u8, [u64; 8])> {
        if self.page_bits == 0 {
            return None;
        }
        let mut mask = [0u64; 8];
        for &n in self.changed {
            mark_page_bit(&mut mask, n, self.page_bits);
        }
        Some((self.page_bits, mask))
    }

    fn unit_graph_unchanged(&self) -> bool {
        self.unit_graph_unchanged
    }
}

/// Counting `Store` wrapper over a real `CommandStore` so tests can count exact `put` calls on delta writes.
struct CountingStore<'a, 'm, 'r, D: blaze_core::Driver, S: crate::store::Sharing> {
    inner: &'a mut crate::store::CommandStore<'m, 'r, D, S>,
    puts: std::vec::Vec<Key>,
    beside_calls: std::vec::Vec<(Key, usize)>,
}

impl<'m, D: blaze_core::Driver, S: crate::store::Sharing> Store<'m> for CountingStore<'_, 'm, '_, D, S> {
    fn snapshot(&self) -> Result<Option<crate::store::SharedSnapshot>, CliError> {
        self.inner.snapshot()
    }
    fn commit_for_body_reads(&mut self) -> Result<crate::store::SharedSnapshot, CliError> {
        self.inner.commit_for_body_reads()
    }
    fn get(&mut self, cx: &Cx, key: Key) -> Result<Option<crate::store::Held<'m>>, CliError> {
        self.inner.get(cx, key)
    }
    fn put(&mut self, cx: &Cx, key: Key, bytes: &[u8]) -> Result<(), CliError> {
        self.puts.push(key);
        self.inner.put(cx, key, bytes)
    }
    fn put_parts(&mut self, cx: &Cx, key: Key, parts: &[&[u8]]) -> Result<(), CliError> {
        self.puts.push(key);
        self.inner.put_parts(cx, key, parts)
    }
    fn put_record(&mut self, cx: &Cx, key: Key, tag: blaze_keyed::kind::Tag, owner: &[&[u8]], bytes: &[u8]) -> Result<blaze_keyed::store::Put, CliError> {
        self.puts.push(key);
        self.inner.put_record(cx, key, tag, owner, bytes)
    }
    fn index_beside(&mut self, cx: &Cx, owner: Key, keys: &[Key]) -> Result<(), CliError> {
        self.beside_calls.push((owner, keys.len()));
        self.inner.index_beside(cx, owner, keys)
    }
    fn map_all_for_maintenance(&mut self, cx: &Cx) -> Result<(), CliError> {
        self.inner.map_all_for_maintenance(cx)
    }
    fn after_answer(&mut self, cx: &Cx, profile: &mut Profile) -> Result<(), CliError> {
        self.inner.after_answer(cx, profile)
    }
    fn public_crates(&mut self, subjects: &[ContentId]) {
        self.inner.public_crates(subjects);
    }
    fn toolchain_crates(&mut self, subjects: &[ContentId]) {
        self.inner.toolchain_crates(subjects);
    }
    fn keep_with_toolchain(&mut self, key: Key) -> Result<(), CliError> {
        self.inner.keep_with_toolchain(key)
    }
    fn kept(&self) -> crate::store::StoreKept {
        self.inner.kept()
    }
}

/// Answer backing a large single workspace crate (`APP`) with `N` distinct body checks.
struct BigCrateAnswer {
    lib_rs: Name,
    pkg: Name,
    checks: std::vec::Vec<(Name, ItemKey, ContentId, Checked)>,
    scope_out: Result<Option<ContentId>, LastError>,
    body_reads: core::cell::Cell<usize>,
}

impl BigCrateAnswer {
    fn new(n: usize) -> Self {
        let pkg = Name::manifest(b"big/Cargo.toml");
        let lib_rs = Name::file(b"big/src/lib.rs");
        let mut checks = std::vec::Vec::with_capacity(n);
        for i in 0..n {
            let i = bstd::int::Cast::<usize, u64>::widen(i);
            let chk = Name::new(Kind::BodyCheck, ContentId::of("big crate check", &i.to_le_bytes()));
            let it = item(APP, i + 1);
            let key = ContentId::of("big crate key", &i.to_le_bytes());
            checks.push((chk, it, key, Checked::Clean));
        }
        Self { pkg, lib_rs, checks, scope_out: Ok(Some(ContentId([0xaa; 32]))), body_reads: core::cell::Cell::new(0) }
    }

    fn edges(&self) -> std::vec::Vec<Edge> {
        let mut e = std::vec::Vec::new();
        e.push(Edge::Walked(Name::units()));
        e.push(Edge::Part { parent: Name::units(), child: self.pkg });
        e.push(Edge::Walked(self.pkg));
        e.push(Edge::Part { parent: self.pkg, child: self.lib_rs });
        e.push(Edge::Walked(self.lib_rs));
        for &(chk, _, _, _) in &self.checks {
            e.push(Edge::Part { parent: self.lib_rs, child: chk });
        }
        e.sort_unstable();
        e.dedup();
        e
    }

    fn workspace_bodies(&self) -> std::vec::Vec<WorkspaceBody> {
        self.checks
            .iter()
            .enumerate()
            .map(|(i, &(chk, it, _, _))| WorkspaceBody {
                item: it,
                check: chk,
                text: ContentId::of("big crate text", &bstd::int::Cast::<usize, u64>::widen(i).to_le_bytes()),
                file: self.lib_rs,
            })
            .collect()
    }
}

impl Today for BigCrateAnswer {
    fn out(&self, name: Name) -> Result<Option<ContentId>, LastError> {
        if name == blaze_drive::key::crate_scope_name(&CrateItemKey(ContentId([APP; 32]))) {
            self.scope_out
        } else {
            Ok(None)
        }
    }
    fn cell(&self, _name: Name, _cell: Cell) -> Option<ContentId> {
        None
    }
}

impl Answer for BigCrateAnswer {
    fn open(&mut self, _cx: &Cx, name: Name, seen: &mut dyn FnMut(Seen<'_>) -> Result<(), RunIdsError<'static>>) -> Result<bool, RunIdsError<'static>> {
        let rust = blaze_drive::Locate::File { edition: 2 };
        let src = blaze_drive::Locate::Source(ContentId([0x40; 32]));
        if name == Name::units() {
            seen(Seen::Part(blaze_drive::Part { name: self.pkg, locate: src, place: 0 }))?;
        } else if name == self.pkg {
            seen(Seen::Part(blaze_drive::Part { name: self.lib_rs, locate: rust, place: 0 }))?;
        } else if name == self.lib_rs {
            for &(chk, _, _, _) in &self.checks {
                seen(Seen::Part(blaze_drive::Part { name: chk, locate: src, place: 0 }))?;
            }
        } else {
            return Ok(false);
        }
        seen(Seen::Payload(&[]))?;
        Ok(true)
    }
    fn body(
        &mut self,
        _cx: &Cx,
        check: Name,
        _tool: Tool,
        _known: Option<(ContentId, Name)>,
        out: &mut BodyScratch<'_>,
    ) -> Result<Option<BodyFacts>, RunIdsError<'static>> {
        self.body_reads.set(self.body_reads.get() + 1);
        out.clear();
        let Some((i, &(_, it, key, checked))) = self.checks.iter().enumerate().find(|(_, (c, _, _, _))| *c == check) else {
            return Ok(None);
        };
        out.extend_covers([it]);
        Ok(Some(BodyFacts {
            key,
            checked,
            text: ContentId::of("big crate text", &bstd::int::Cast::<usize, u64>::widen(i).to_le_bytes()),
            file: self.lib_rs,
        }))
    }
    fn skipped(&self, _file: Name) -> bool {
        false
    }
}

#[test]
fn refused_workspace_out_cannot_reuse_a_previous_digest() {
    let io = Io::simulated(SimWorld::new(71, Limits::USUAL));
    let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root cx");
    let crates = table([1; 32]);
    let tools = tools();
    let tc = ToolchainId([7; 32]);
    let scope = blaze_drive::key::crate_scope_name(&CrateItemKey(ContentId([APP; 32])));
    let mut answer = BigCrateAnswer::new(0);
    let previous = bstd::test::expect_ok(RunIds::new(
        &cx, tc, &crates, &tools, &[], &[], &mut answer, None, Most::USUAL, blaze_own::testing::bump(),
    ));
    assert_eq!(previous.today_row(&fact_of(scope)).map(|read| read.digest), Some([0xaa; 32]));

    let refusal = LastError::Stage { found: 255 };
    answer.scope_out = Err(refusal);
    let result = RunIds::new(
        &cx, tc, &crates, &tools, &[], &[], &mut answer, Some(&previous), Most::USUAL, blaze_own::testing::bump(),
    );
    assert!(matches!(&result, Err(RunIdsError::EngineAnswer { name, why }) if *name == scope && *why == refusal));
    bstd::test::assert_err(result);
}

/// CRITICAL INVARIANT (Rule 60): a single large workspace crate (512 bodies in ONE crate `APP`)
/// splits cleanly across bounded `ItemKey`-radix buckets (NEVER 1 shard per crate!).
/// Editing 1 body mounts ZERO non-intersecting shards, writes ONLY 1 dirty `BZRC` shard + 1 thin
/// `BZRM` manifest, produces 100% byte-identical output to a fresh build, and updates
/// `crate_bodies_digest(prefix)` in O(log C) with ZERO shard mounts!
#[test]
fn sharded_single_large_crate_one_edit_writes_one_shard_and_zero_unchanged_mounts() {
    let io = Io::simulated(SimWorld::new(71, Limits::USUAL));
    let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root cx");
    let fs = io.need_fs().expect("fs");
    let err = io.need_err().expect("err");
    let clock = io.need_clock().expect("clock");
    let home = crate::store::Home::of(&cx, &fs, Some(crate::store::HomeRoot::UserHome("/h"))).expect("home");
    let heap = blaze_own::testing::heap();
    let lent = home
        .open_store(&blaze_cas::plain::Settings::default(), crate::store::Facts { boot: Some(1), nonce: 71 }, heap.alloc())
        .expect("open store");
    let frame = cx.frame();
    let erased = blaze_own::Erased::new(frame);
    let mut cmd_store = crate::store::CommandStore::new(&cx, &lent, false, 0, None, clock, &err, erased.handle()).expect("command store");

    let tools = tools();
    let tc = ToolchainId([7; 32]);
    let crates = table([1; 32]);
    let page_bits = 12u8;
    let mut ans = BigCrateAnswer::new(512);
    let edges = ans.edges();
    let bodies = ans.workspace_bodies();
    let unit = UnitRoot {
        root: ans.lib_rs,
        view: ViewKey::of_member(blaze_drive::view::MemberView::simple(&[APP], b"big", false)),
        prefix: [APP; 8],
        test_atom: blaze_expand::Tri::No,
    };

    let base_ids = bstd::test::expect_ok(RunIds::new_with_page_bits(
        &cx, tc, &crates, None, &tools, &bodies, &edges, &mut ans, None, page_bits, Most::USUAL, blaze_own::testing::bump(),
    ));
    let total_shards = base_ids.shard_dir().len();
    assert!(total_shards > 128, "single 512-body crate must split across >128 radix shards, got {total_shards}");
    let cert1 = Key(ContentId([0x11; 32]));
    bstd::test::expect_ok(base_ids.put(&cx, &mut cmd_store, cert1, &tools, heap.alloc()));
    cmd_store.commit_puts().expect("commit v1");
    let snap = cmd_store.snapshot().expect("snapshot").expect("some snapshot");

    // Lazy read over committed snapshot mounts 0 shards up front, and `crate_bodies_digest` mounts 0 shards!
    let prev_ids = bstd::test::expect_ok(RunIds::from_record_with_snapshot(
        &cx, &mut cmd_store, &snap, cert1, tc, &tools, blaze_own::testing::bump(),
    ))
    .expect("v1 manifest exists");
    assert_eq!(prev_ids.mounted_shard_count(), 0, "lazy read must mount 0 shards up front");
    let base_digest = prev_ids.crate_bodies_digest([APP; 8]).expect("manifest has APP digest");
    assert_eq!(prev_ids.mounted_shard_count(), 0, "crate_bodies_digest must mount 0 shards");
    assert_eq!(base_digest, base_ids.crate_bodies_digest([APP; 8]).expect("base digest"));

    // Edit exactly 1 body (`checks[0]`) and build sharded delta over `snap`.
    let edited_chk = ans.checks[0].0;
    ans.checks[0].2 = ContentId([0xfe; 32]);
    ans.checks[0].3 = Checked::Incomplete { rule: 77 };
    ans.body_reads.set(0);
    let changed = [edited_chk];
    let oracle = ShardedTestOracle { changed: &changed, page_bits, unit_graph_unchanged: true };

    let delta_ids = bstd::test::expect_ok(RunIds::build_sharded_delta(
        &cx, tc, &crates, None, &tools, &[unit], WalkFrom::Workspace, &mut ans, &prev_ids, &oracle, Some(&snap), Most::USUAL, blaze_own::testing::bump(),
    ));
    assert_eq!(ans.body_reads.get(), 1, "only the 1 edited BodyCheck is queried");
    assert_eq!(delta_ids.dirty_shard_count(), 1, "1-body edit marks EXACTLY 1 radix shard dirty");
    assert_eq!(delta_ids.mounted_shard_count(), 1, "reused clean shards remain unmounted in delta_ids");
    assert!(
        prev_ids.mounted_shard_count() < total_shards / 4,
        "Bloom page_mask must skip >75% of shards without mounting (mounted {} of {total_shards})",
        prev_ids.mounted_shard_count()
    );

    // `put` writes ONLY the 1 dirty `BZRC` shard + 1 thin `BZRM` manifest + `index_beside` of ALL shards!
    let cert2 = Key(ContentId([0x22; 32]));
    let mut counting = CountingStore { inner: &mut cmd_store, puts: std::vec::Vec::new(), beside_calls: std::vec::Vec::new() };
    bstd::test::expect_ok(delta_ids.put(&cx, &mut counting, cert2, &tools, heap.alloc()));
    assert_eq!(counting.puts.len(), 2, "put writes ONLY 1 dirty BZRC shard + 1 thin BZRM manifest");
    assert_eq!(counting.beside_calls.len(), 1, "index_beside written once");
    assert_eq!(counting.beside_calls[0].1, total_shards, "index_beside keeps ALL shards (dirty + reused)");

    // Fresh build must be 100% byte-identical (manifest + all shards + crate_bodies_digest)!
    let fresh_bodies = ans.workspace_bodies();
    let fresh_ids = bstd::test::expect_ok(RunIds::new_with_page_bits(
        &cx, tc, &crates, None, &tools, &fresh_bodies, &edges, &mut ans, None, page_bits, Most::USUAL, blaze_own::testing::bump(),
    ));
    assert_eq!(delta_ids.crate_bodies_digest([APP; 8]), fresh_ids.crate_bodies_digest([APP; 8]), "incremental additive crate_bodies_digest matches fresh");
    assert_ne!(delta_ids.crate_bodies_digest([APP; 8]), Some(base_digest), "crate_bodies_digest reflects edited body");
    assert_eq!(delta_ids.write_manifest(heap.alloc()).as_slice(), fresh_ids.write_manifest(heap.alloc()).as_slice(), "external BZRM manifest byte-identical to fresh");
    assert_eq!(delta_ids.write(heap.alloc()).as_slice(), fresh_ids.write(heap.alloc()).as_slice(), "bundled BZRM+BZRC byte-identical to fresh");
}

/// Decoupling the `UnitGraph` cliff: when `!reuse.unit_graph_unchanged()` (e.g., a locked dep's
/// pack files changed) with 0 workspace body edits, `build_sharded_delta` recomputes locked dep
/// closures while mounting ZERO and writing ZERO workspace `BZRC` shards!
#[test]
fn sharded_delta_decouples_unit_graph_change_without_remounting_workspace_shards() {
    let io = Io::simulated(SimWorld::new(72, Limits::USUAL));
    let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("root cx");
    let fs = io.need_fs().expect("fs");
    let err = io.need_err().expect("err");
    let clock = io.need_clock().expect("clock");
    let home = crate::store::Home::of(&cx, &fs, Some(crate::store::HomeRoot::UserHome("/h"))).expect("home");
    let heap = blaze_own::testing::heap();
    let lent = home
        .open_store(&blaze_cas::plain::Settings::default(), crate::store::Facts { boot: Some(1), nonce: 72 }, heap.alloc())
        .expect("open store");
    let frame = cx.frame();
    let erased = blaze_own::Erased::new(frame);
    let mut cmd_store = crate::store::CommandStore::new(&cx, &lent, false, 0, None, clock, &err, erased.handle()).expect("command store");

    let tools = tools();
    let tc = ToolchainId([7; 32]);
    let page_bits = 12u8;
    let mut ans = BigCrateAnswer::new(128);
    let edges = ans.edges();
    let bodies = ans.workspace_bodies();
    let unit = UnitRoot {
        root: ans.lib_rs,
        view: ViewKey::of_member(blaze_drive::view::MemberView::simple(&[APP], b"big", false)),
        prefix: [APP; 8],
        test_atom: blaze_expand::Tri::No,
    };

    let base_crates = table([1; 32]);
    let base_ids = bstd::test::expect_ok(RunIds::new_with_page_bits(
        &cx, tc, &base_crates, None, &tools, &bodies, &edges, &mut ans, None, page_bits, Most::USUAL, blaze_own::testing::bump(),
    ));
    let cert1 = Key(ContentId([0x31; 32]));
    bstd::test::expect_ok(base_ids.put(&cx, &mut cmd_store, cert1, &tools, heap.alloc()));
    cmd_store.commit_puts().expect("commit");
    let snap = cmd_store.snapshot().expect("snapshot").expect("some snapshot");
    let prev_ids = bstd::test::expect_ok(RunIds::from_record_with_snapshot(
        &cx, &mut cmd_store, &snap, cert1, tc, &tools, blaze_own::testing::bump(),
    ))
    .expect("prev");

    // Locked dep `DEP_A` pack files moved -> `UnitGraph` changed (`unit_graph_unchanged = false`),
    // 0 workspace edits (`changed = &[]`).
    let moved_crates = table([9; 32]);
    let oracle = ShardedTestOracle { changed: &[], page_bits, unit_graph_unchanged: false };
    ans.body_reads.set(0);
    let delta_ids = bstd::test::expect_ok(RunIds::build_sharded_delta(
        &cx, tc, &moved_crates, None, &tools, &[unit], WalkFrom::Workspace, &mut ans, &prev_ids, &oracle, Some(&snap), Most::USUAL, blaze_own::testing::bump(),
    ));
    assert_eq!(ans.body_reads.get(), 0, "0 workspace BodyChecks queried");
    assert_eq!(prev_ids.mounted_shard_count(), 0, "0 workspace shards mounted when UnitGraph changed");
    assert_eq!(delta_ids.dirty_shard_count(), 0, "0 workspace shards marked dirty");
    assert_eq!(delta_ids.mounted_shard_count(), 0, "0 workspace shards mounted in delta");
    assert_ne!(
        delta_ids.body_check(item(DEP_A, 9)).expect("dep_a").reads[0].digest,
        prev_ids.body_check(item(DEP_A, 9)).expect("dep_a prev").reads[0].digest,
        "locked dep closure digest updated when UnitGraph changed",
    );
    let fresh_ids = bstd::test::expect_ok(RunIds::new_with_page_bits(
        &cx, tc, &moved_crates, None, &tools, &bodies, &edges, &mut ans, None, page_bits, Most::USUAL, blaze_own::testing::bump(),
    ));
    assert_eq!(delta_ids.write(heap.alloc()).as_slice(), fresh_ids.write(heap.alloc()).as_slice(), "UnitGraph-changed delta byte-identical to fresh");
}

/// Corruption, tamper, bucket-mismatch, unsorted-shard, missing-shard, and external-without-snapshot
/// checks on `BZRM` v6 + `BZRC` v1.
#[test]
fn sharded_corruption_tamper_and_external_refusal_are_typed_errors() {
    let heap = blaze_own::testing::heap();
    let built = ids(ToolchainId([7; 32]), &table([1; 32]));

    // 1. External manifest (`flags = 0`, `n_shards > 0`) passed to `RunIds::read` is refused.
    let ext = built.write_manifest(heap.alloc()).to_vec();
    assert!(
        matches!(RunIds::read(&ext, blaze_own::testing::bump()), Err(TableError::ExternalShardsNeedSnapshot)),
        "external BZRM without StoreSnapshot must fail closed"
    );

    let bundled = built.write(heap.alloc()).to_vec();
    let (dir_start, shard_start, shard_len) = bundled_first_body_shard(&bundled);

    // 2. Corrupt BZRC magic (with resealed digest) -> ShardHeader.
    let mut bad_magic = bundled.clone();
    bad_magic[shard_start] ^= 0xff;
    reseal_shard_key(&mut bad_magic, dir_start, shard_start, shard_len);
    assert!(matches!(RunIds::read(&bad_magic, blaze_own::testing::bump()), Err(TableError::ShardHeader { .. })));

    // 3. Wrong BZRC bucket byte (with resealed digest) -> ShardHeader.
    let mut bad_bucket = bundled.clone();
    bad_bucket[shard_start + 8] ^= 1;
    reseal_shard_key(&mut bad_bucket, dir_start, shard_start, shard_len);
    assert!(matches!(RunIds::read(&bad_bucket, blaze_own::testing::bump()), Err(TableError::ShardHeader { .. })));

    // 4. Body row whose ItemKey hashes to a different radix bucket -> ShardBucketMismatch.
    let mut wrong_row_bucket = bundled.clone();
    let orig_bucket = wrong_row_bucket[shard_start + 8];
    let mut alt_low = 100u64;
    while body_bucket(item(APP, alt_low)) == orig_bucket {
        alt_low += 1;
    }
    wrong_row_bucket[shard_start + SHARD_HEADER..shard_start + SHARD_HEADER + 16]
        .copy_from_slice(&item(APP, alt_low).0.to_be_bytes());
    reseal_shard_key(&mut wrong_row_bucket, dir_start, shard_start, shard_len);
    assert!(matches!(RunIds::read(&wrong_row_bucket, blaze_own::testing::bump()), Err(TableError::ShardBucketMismatch { .. })));

    // 5. Unsorted body rows inside one BZRC shard -> Unsorted("body rows").
    let target_bucket = body_bucket(item(APP, 1));
    let mut second_low = 2u64;
    while body_bucket(item(APP, second_low)) != target_bucket {
        second_low += 1;
    }
    let io = Io::simulated(SimWorld::new(73, Limits::USUAL));
    let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("cx");
    let two_bodies = [
        WorkspaceBody { item: item(APP, 1), check: Name::new(Kind::BodyCheck, ContentId([1; 32])), text: ContentId([1; 32]), file: Name::file(b"a.rs") },
        WorkspaceBody { item: item(APP, second_low), check: Name::new(Kind::BodyCheck, ContentId([2; 32])), text: ContentId([2; 32]), file: Name::file(b"a.rs") },
    ];
    let two_ids = bstd::test::expect_ok(RunIds::new(&cx, ToolchainId([7; 32]), &table([1; 32]), &tools(), &two_bodies, &[], &mut Cleanly, None, Most::USUAL, blaze_own::testing::bump()));
    let mut two_bytes = two_ids.write(heap.alloc()).to_vec();
    let (d2, s2, l2) = bundled_first_body_shard(&two_bytes);
    let r0_start = s2 + SHARD_HEADER;
    let r1_start = r0_start + BODY_ROW;
    let row0 = two_bytes[r0_start..r0_start + BODY_ROW].to_vec();
    let row1 = two_bytes[r1_start..r1_start + BODY_ROW].to_vec();
    two_bytes[r0_start..r0_start + BODY_ROW].copy_from_slice(&row1);
    two_bytes[r1_start..r1_start + BODY_ROW].copy_from_slice(&row0);
    reseal_shard_key(&mut two_bytes, d2, s2, l2);
    assert!(matches!(RunIds::read(&two_bytes, blaze_own::testing::bump()), Err(TableError::Unsorted { what: "body rows", at: 1 })));

    // 6. Missing shard in StoreSnapshot -> MissingShard on lazy mount.
    let fs = io.need_fs().expect("fs");
    let err = io.need_err().expect("err");
    let clock = io.need_clock().expect("clock");
    let home = crate::store::Home::of(&cx, &fs, Some(crate::store::HomeRoot::UserHome("/h2"))).expect("home");
    let lent = home.open_store(&blaze_cas::plain::Settings::default(), crate::store::Facts { boot: Some(1), nonce: 73 }, heap.alloc()).expect("open");
    let frame = cx.frame();
    let erased = blaze_own::Erased::new(frame);
    let mut cmd_store = crate::store::CommandStore::new(&cx, &lent, false, 0, None, clock, &err, erased.handle()).expect("store");
    let manifest_key = table_key(Key(ContentId([0x44; 32])), ToolchainId([7; 32]), &tools());
    // Put ONLY the external manifest, intentionally omitting the BZRC shard!
    cmd_store.put(&cx, manifest_key, &ext).expect("put manifest only");
    cmd_store.commit_puts().expect("commit");
    let snap = cmd_store.snapshot().expect("snap").expect("some");
    let loaded = bstd::test::expect_ok(RunIds::read_with_snapshot(&ext, &snap, blaze_own::testing::bump()));
    assert!(matches!(loaded.verify_all_shards(), Err(TableError::MissingShard { .. })), "missing shard refused on lazy mount");
}

/// GC reachability under `Liveness::Reached`: both `roots::keep_program` (via `today.tables`
/// beside index) and `roots::keep_run_ids_anchor` (via manifest + beside index) keep EVERY
/// reused and freshly-written `BZRC` radix shard alive across `compact_foreground` sweeps!
/// CONTROL: an unrooted `BZRC` shard IS swept by `Liveness::Reached`.
#[test]
fn sharded_run_ids_reused_shards_survive_liveness_reached_gc() {
    use blaze_cas::Key as CasKey;
    use blaze_cas::plain::{Liveness, Settings};
    use blaze_core::sim::{Faults, Sim};
    use crate::start_list::{Certificate, ListName, Today as ListToday};
    use crate::store::plain_place::{Facts, config, open};
    use crate::store::roots::{keep_program, keep_run_ids_anchor};

    let io = Io::simulated(SimWorld::new(74, Limits::USUAL));
    let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("cx");
    let err = io.need_err().expect("err");
    let clock = io.need_clock().expect("clock");
    let heap = blaze_own::testing::heap();

    let sim = Sim::new(74, Faults::default());
    let dir = blaze_core::FileName::new("gc_store").expect("dir");
    let mut cfg = config(dir, &Settings::default(), Facts { boot: Some(1), nonce: 7400 }, heap.alloc());
    cfg.liveness = Liveness::Reached;
    let lent = open(sim, cfg, heap.alloc()).expect("open reached store");
    let frame = cx.frame();
    let erased = blaze_own::Erased::new(frame);
    let mut cmd_store = crate::store::CommandStore::new(&cx, &lent, false, 0, None, clock, &err, erased.handle()).expect("cmd store");

    let tools = tools();
    let tc = ToolchainId([7; 32]);
    let crates = table([1; 32]);
    let page_bits = 12u8;
    let mut ans = BigCrateAnswer::new(64);
    let edges = ans.edges();
    let bodies = ans.workspace_bodies();
    let unit = UnitRoot {
        root: ans.lib_rs,
        view: ViewKey::of_member(blaze_drive::view::MemberView::simple(&[APP], b"big", false)),
        prefix: [APP; 8],
        test_atom: blaze_expand::Tri::No,
    };

    // 1. Put v1 sharded RunIds + commit + root via `keep_program` (today.tables[0]).
    let v1 = bstd::test::expect_ok(RunIds::new_with_page_bits(
        &cx, tc, &crates, None, &tools, &bodies, &edges, &mut ans, None, page_bits, Most::USUAL, blaze_own::testing::bump(),
    ));
    let cert1 = Key(ContentId([0x51; 32]));
    let table1 = table_key(cert1, tc, &tools);
    bstd::test::expect_ok(v1.put(&cx, &mut cmd_store, cert1, &tools, heap.alloc()));
    let dummy_names = Key(ContentId([0x52; 32]));
    cmd_store.put(&cx, dummy_names, b"names").expect("put names");
    cmd_store.commit_puts().expect("commit v1");

    let today1 = ListToday {
        certificate: Certificate::for_tests([0x51; 32]),
        name: ListName::of(&ContentId([0x51; 32])),
        tables: [CasKey(table1.0), CasKey(dummy_names.0)],
    };
    let _ = keep_program(&lent, &today1, None, &[]).expect("keep_program v1");

    // 2. Put an UNROOTED control shard (must be swept by Liveness::Reached!).
    let unrooted_key = Key(ContentId::of("unrooted shard control", b"garbage"));
    let mut unrooted_payload = std::vec::Vec::with_capacity(64 * 1024);
    unrooted_payload.resize(64 * 1024, 0xcd);
    cmd_store.put(&cx, unrooted_key, &unrooted_payload).expect("put unrooted");
    cmd_store.commit_puts().expect("commit unrooted");

    // 3. Build v2 sharded delta (1 dirty shard + all other shards reused from v1!), put + commit +
    //    root via `keep_run_ids_anchor`!
    let snap1 = cmd_store.snapshot().expect("snap1").expect("some");
    let prev = bstd::test::expect_ok(RunIds::from_record_with_snapshot(&cx, &mut cmd_store, &snap1, cert1, tc, &tools, blaze_own::testing::bump())).expect("prev");
    let edited = ans.checks[0].0;
    ans.checks[0].2 = ContentId([0xee; 32]);
    let changed = [edited];
    let oracle = ShardedTestOracle { changed: &changed, page_bits, unit_graph_unchanged: true };
    let v2 = bstd::test::expect_ok(RunIds::build_sharded_delta(
        &cx, tc, &crates, None, &tools, &[unit], WalkFrom::Workspace, &mut ans, &prev, &oracle, Some(&snap1), Most::USUAL, blaze_own::testing::bump(),
    ));
    assert_eq!(v2.dirty_shard_count(), 1);
    let cert2 = Key(ContentId([0x61; 32]));
    let table2 = table_key(cert2, tc, &tools);
    bstd::test::expect_ok(v2.put(&cx, &mut cmd_store, cert2, &tools, heap.alloc()));
    let anchor_key = CasKey(ContentId([0x62; 32]));
    cmd_store.put(&cx, Key(anchor_key.0), b"anchor").expect("put anchor");
    cmd_store.commit_puts().expect("commit v2");
    let _ = keep_run_ids_anchor(&lent, CasKey(ContentId([0x63; 32])), anchor_key, CasKey(table2.0)).expect("keep_run_ids_anchor v2");
    lent.commit().expect("commit roots");

    // Drop the old snapshot so no lease holds unrooted segments, then compact aggressively under Liveness::Reached.
    drop(snap1);
    let _ = lent.compact_foreground(16).expect("compact foreground");

    // 4. Verify BOTH v1 (via `keep_program`) and v2 (via `keep_run_ids_anchor`) mount ALL shards cleanly!
    let snap_after = cmd_store.snapshot().expect("snap after").expect("some");
    let v1_after = bstd::test::expect_ok(RunIds::from_record_with_snapshot(&cx, &mut cmd_store, &snap_after, cert1, tc, &tools, blaze_own::testing::bump())).expect("v1 survived GC");
    bstd::test::expect_ok(v1_after.verify_all_shards());
    let v2_after = bstd::test::expect_ok(RunIds::from_record_with_snapshot(&cx, &mut cmd_store, &snap_after, cert2, tc, &tools, blaze_own::testing::bump())).expect("v2 survived GC");
    bstd::test::expect_ok(v2_after.verify_all_shards());
    assert_eq!(v2_after.body(ans.checks[0].1).expect("edited body").key, ContentId([0xee; 32]));

    // 5. Planted control: unrooted segment record WAS swept by `Liveness::Reached`.
    assert!(snap_after.get(unrooted_key).expect("get unrooted").is_none(), "control: unrooted record swept by Liveness::Reached");
}
