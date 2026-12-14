//! Incremental selective testing cache for `blaze test` (docs/plan/design/test.md, "End state").
//!
//! Persists per-suite test heads (`BZTH`, `TestIndex`), postings (`BZPS`, `TestPostings`),
//! read-addressed result records (`BZTR`, `TestRun`), and the entered-function identity map
//! (`SuiteState`) in the command's CAS store (`blaze_cas::plain::Lent`), rooted under
//! `test.<suite_id>` (`store/roots.rs::keep_test_suite`).
//!
//! Soundness (rules 4, 21, 25):
//! - A test pass is kept ONLY when it ran sandboxed, harnessed, without loading any native C
//!   library (suites with a native image that overrides no pure libc symbol load it lazily only
//!   if the test actually publishes an impure/foreign record or datum, running any C initializers
//!   lazily before entering the first foreign function), every entered Rust function and static was keyed (`CodeKey`), and every entered code record
//!   and datum passed [`check_record_purity`] / [`check_datum_purity`] (no impure foreign C
//!   symbols, no raw `svc`/system-reg instructions). Any test that touches wall clock, filesystem,
//!   env, randomness, network, threads, or unknown foreign code is marked `NotKept` by name and
//!   always reruns.
//! - On a subsequent run, every previously entered function's current [`CodeKey`] is recomputed
//!   from `RunIds` via [`blaze_ladder::body_ids::instance_key`] (pure hashing, zero compilation).
//!   Unchanged tests are reused via `blaze-run::plan::Plan`'s coarse proof without running;
//!   changed functions trigger forward postings lookup (`Postings`), and undone edits hit
//!   previously filed `BZTR` passes via `Effect::Look`.


use blaze_cas::Key as CasKey;
use blaze_cas::plain::{INDEX_KEYS_MOST, Lent, LentError, Namespace, ROOT_LIFE_NS};
use blaze_code::datum::DatumView;
use blaze_code::record::{Space, Symbol as CodeSymbol};
use blaze_tier::record::{RecordView, RelocKind, read as read_record};
use blaze_core::Driver;
use blaze_hash::{BuildKeyHasher, FixedState, Map, MapOpts, Set};
use blaze_ids::{ContentId, Hasher};
use blaze_keyed::kind::{Kind as _, TestIndex, TestPostings, TestRun};
use blaze_ladder::Covariant;
use blaze_ladder::body_ids::{BodyIds as _, each_item, instance_key};
use blaze_ladder::code_records::{Builder, CodeKey, EntryView, PanicStrategy, TierName, statics::{STATIC_ENTRY_MAGIC, StaticEntryView}, triple};
use blaze_own::Alloc;
use blaze_own::cap::{String, Vec};
use blaze_run::head::{Head, ReadDigest};
use blaze_run::oscall::{ReadKind, is_valid_checkout_rel_path};
use blaze_run::plan::{Address, Last, NotKept};
use blaze_run::postings::{Ask, FnName, Postings, ReadName};
use blaze_run::result::{self, AtAddress, Slot, Verdict};
use blaze_run::TestId;
use blaze_scope::tests_record::{ShouldPanic, TestRow};
use blaze_typeck::ItemKey;

use crate::engine_listing_record::dedup_sorted_by_key;
use bstd::int::Int as _;
use crate::guarded::{Scratch, dedup_sorted};
use crate::run_ids::RunIds;
use crate::run_names::TestUnit;
use crate::store::plain_place::StoreAlloc;
use crate::store::roots::{self, RootError};
use crate::test_drive::{DriveError, Filed};
use crate::test_loop::SuiteId;
use crate::test_run::{Answers, RunError};

// Older heads can contain untraced JIT passes or stale passes carried through fail-fast.
// Neither can be identified reliably from the persisted row alone.
const SUITE_ID_DOMAIN: &str = "blaze test suite identity 3";
const CHECKOUT_HASH_DOMAIN: &str = "blaze test checkout hash 1";
const SUITE_HEAD_PTR_DOMAIN: &str = "blaze test head pointer 1";
const CHECKOUT_SUITE_ROOT_DOMAIN: &str = "blaze test checkout suite root 1";
const SUITE_STATE_DOMAIN: &str = "blaze test suite state 1";
const VERIFIED_PTR_DOMAIN: &str = "blaze test verified pointer 1";
const VERIFIED_STATE_DOMAIN: &str = "blaze test verified state 1";
const HEAD_KEY_DOMAIN: &str = "blaze test head record 1";
const POSTINGS_KEY_DOMAIN: &str = "blaze test postings record 1";
// Slots omit suite identity. Isolate untraced JIT passes from genuinely empty dependency sets.
const RESULT_SLOT_DOMAIN: &str = "blaze test result slot 2";
const TEST_ID_DOMAIN: &str = "blaze test: package target and test 4";
const GRANTS_DIGEST_DOMAIN: &str = "blaze test grants digest 1";
const ADDRESS_DOMAIN: &str = "blaze test address v2";
const TOOLS_DIGEST_DOMAIN: &str = "blaze test tools digest 1";
const SUITE_CERT_DOMAIN: &str = "blaze test suite cert 1";
const CLOSED_CRATES_DIGEST_DOMAIN: &str = "blaze test closed crates digest 1";
const READ_FILE_BYTES_DOMAIN: &str = "blaze test read file bytes 1";
const READ_FILE_STAT_DOMAIN: &str = "blaze test read file stat 1";
const READ_DIR_LISTING_DOMAIN: &str = "blaze test read dir listing 1";
const READ_ENV_VAR_DOMAIN: &str = "blaze test read env var 1";
const READ_WORKSPACE_BIN_DOMAIN: &str = "blaze test read workspace bin 1";

/// Magic bytes of v4 `SuiteState` / `SuiteReceipt` records (`BZSR`, distinct from
/// `blaze_scope::tests_record::MAGIC` = `BZTS`).
pub(crate) const STATE_MAGIC: [u8; 4] = *b"BZSR";
/// Version 4: extends v3 with persisted `ReadCatalog` (for reboot-proof `Head::moved_reads` and
/// `Ask::Read` answering), reverse `item_to_fns` CSR index + `workspace_crates` facts (for
/// `O(edited_items)` `TestCache::open`), and per-checkout head pointers (`test.head.<checkout>.<suite_id>`).
pub(crate) const STATE_VERSION: u32 = 4;
const VERIFIED_MAGIC: [u8; 4] = *b"BZTV";
/// Version 2: splits verified `(instance_key, content_key)` pairs into closed/toolchain entries
/// keyed by `closed_crates_digest` (preserved across workspace edits) and workspace entries keyed
/// by per-suite `suite_cert`.
const VERIFIED_VERSION: u32 = 2;
/// Cap on verified `(instance_key, content_key)` pairs persisted per section (`closed` and `workspace`) per suite.
const MOST_VERIFIED_PERSISTED: usize = 524_288;
/// Cap on historical `BZTR` result keys kept per suite beyond those referenced by the current
/// `Head` (bounded MRU undo-history ring so `SuiteState` and CAS roots never grow unboundedly).
const MOST_EXTRA_RESULT_KEYS: usize = 64;

/// Per-suite invalidation digests computed from the suite's crate dependency closure (Rule 21):
/// - `suite_cert` covers every crate, file plan, workspace body row, and settled answer input in
///   the suite's closure so untouched suites hit O(1) `same_cert` without opening `BodyCheck` rows.
/// - `closed_crates_digest` covers only settled non-workspace (`Toolchain` + `Dependency`) crates
///   in the suite's closure plus toolchain/tools/builder so closed `BZTV` verifications survive
///   workspace edits.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct SuiteDigests {
    pub(crate) suite_cert: [u8; 32],
    pub(crate) closed_crates_digest: [u8; 32],
}

/// Precomputed workspace-wide index shared across all suites in one `blaze test` invocation so
/// [`compute_suite_digests_with_ctx`] avoids O(suites × total_files) `root.places` scans and
/// redundant `root.units` sorting while producing byte-for-byte identical [`SuiteDigests`].
pub(crate) struct SuiteDigestContext<'a> {
    settled_units: Option<Scratch<'a, (blaze_drive::Name, Option<ContentId>)>>,
    /// Sorted by `(unit_subject, file_name)` for O(log F) lookup of files owned by each workspace
    /// crate's root unit.
    places_by_unit: Scratch<'a, ([u8; 32], blaze_drive::Name)>,
}

impl<'a> SuiteDigestContext<'a> {
    pub(crate) fn new(
        engine_root: Option<&blaze_engine::pages::Root<'_>>,
        standing_errors: u32,
        alloc: Alloc<'a>,
    ) -> SuiteDigestContext<'a> {
        let Some(root) = engine_root.filter(|root| {
            standing_errors == 0 && root.owed_tasks.is_empty() && root.owed_cells.is_empty()
        }) else {
            return SuiteDigestContext { settled_units: None, places_by_unit: with alloc = alloc { Scratch::new() } };
        };
        with alloc = alloc {
            let mut unit_names = Scratch::with_capacity(root.units.len());
            unit_names.extend_from_slice(root.units.as_slice());
            unit_names.sort_unstable();
            dedup_sorted(&mut unit_names);
            let mut settled_units = Scratch::with_capacity(unit_names.len());
            for &u in unit_names.iter() {
                settled_units.push((u, root.files.get(&u).copied().flatten()));
            }
            let mut places_by_unit = Scratch::with_capacity(root.places.len());
            for (&file_name, place) in root.places.iter() {
                places_by_unit.push((place.unit.subject.0, file_name));
            }
            places_by_unit.sort_unstable();
            SuiteDigestContext { settled_units: Some(settled_units), places_by_unit }
        }
    }
}

/// Computes deterministic per-suite [`SuiteDigests`] reusing a precomputed [`SuiteDigestContext`].
#[expect(clippy::too_many_arguments, reason = "computes closed and full suite closure digests from engine standing state")]
pub(crate) fn compute_suite_digests_with_ctx(
    unit: TestUnit<'_>,
    builder: &Builder,
    list: &blaze_world::crate_list::CrateList<'_>,
    ids: &RunIds<'_>,
    tools_digest: [u8; 32],
    standing_root: ContentId,
    engine_root: Option<&blaze_engine::pages::Root<'_>>,
    ctx: &SuiteDigestContext<'_>,
    alloc: Alloc<'_>,
) -> SuiteDigests {
    compute_unit_closure_digest(unit.at, unit.key, builder, list, ids, tools_digest, standing_root, engine_root, ctx, alloc)
}

/// Computes deterministic [`SuiteDigests`] over any unit (`unit_at`, `unit_key`) and its
/// transitive crate dependency closure in `list` (rules 21, 25, 30). Shared by test suites
/// ([`compute_suite_digests_with_ctx`]) and workspace `[[bin]]` targets (`ReadKind::WorkspaceBin`).
#[expect(clippy::too_many_arguments, reason = "computes closed and full unit closure digests from engine standing state")]
pub(crate) fn compute_unit_closure_digest(
    unit_at: usize,
    unit_key: blaze_id::CrateItemKey,
    builder: &Builder,
    list: &blaze_world::crate_list::CrateList<'_>,
    ids: &RunIds<'_>,
    tools_digest: [u8; 32],
    standing_root: ContentId,
    engine_root: Option<&blaze_engine::pages::Root<'_>>,
    ctx: &SuiteDigestContext<'_>,
    alloc: Alloc<'_>,
) -> SuiteDigests {
    use blaze_world::crate_list::CrateGraph as _;

    let n = list.len();
    let mut visited: Scratch<'_, bool> = with alloc = alloc { Scratch::with_capacity(n) };
    with alloc = alloc { visited.resize(n, false); }
    let mut stack: Scratch<'_, usize> = with alloc = alloc { Scratch::new() };
    let mut closure: Scratch<'_, usize> = with alloc = alloc { Scratch::new() };
    if let Some(slot) = visited.get_mut(unit_at) {
        *slot = true;
        with alloc = alloc { stack.push(unit_at); }
    }
    while let Some(at) = stack.pop() {
        with alloc = alloc { closure.push(at); }
        for dep in list.deps(at) {
            if let Some(slot) = visited.get_mut(dep).filter(|seen| !**seen) {
                *slot = true;
                with alloc = alloc { stack.push(dep); }
            }
        }
    }
    closure.sort_unstable_by_key(|&at| list.key(at).0);

    // 1. `closed_crates_digest`: covers toolchain, producers, tools, builder, and every non-member
    // crate in `closure` (Toolchain, Fetched, CheckoutDep). Independent of workspace edits.
    let closed_crates_digest = compute_closed_crates_digest(builder, list, closure.as_slice(), ids, tools_digest);

    // 2. `suite_cert`: covers `closed_crates_digest`, `unit_key`, all Stage::Units rows (UnitGraph,
    // manifests, Given env!/include_str! data files), and every workspace crate in `closure`
    // (its CrateRow, all RunIds BodyRows, and every source file's plan digest + FilePlace).
    // When check had errors or unsettled owed tasks/cells (or no root), fold `standing_root`.
    let mut suite_h = Hasher::new(SUITE_CERT_DOMAIN);
    suite_h.update(&closed_crates_digest);
    suite_h.id(&unit_key.0);
    match (engine_root, ctx.settled_units.as_ref()) {
        (Some(root), Some(settled_units)) => {
            suite_h.update(&[1]);
            suite_h.update(&u64::try_from(settled_units.len()).unwrap_or(u64::MAX).to_le_bytes());
            for &(u, digest) in settled_units.iter() {
                suite_h.part(u.kind.name().as_bytes()).id(&u.subject);
                match digest {
                    Some(digest) => {
                        suite_h.update(&[1]);
                        suite_h.id(&digest);
                    }
                    None => {
                        suite_h.update(&[0]);
                    }
                }
            }

            let mut root_subjects: Scratch<'_, [u8; 32]> = with alloc = alloc { Scratch::new() };
            let mut fstack: Scratch<'_, blaze_drive::Name> = with alloc = alloc { Scratch::new() };
            let mut seen_files: Set<[u8; 32], BuildKeyHasher, Alloc<'_>> =
                Set::new(blaze_hash::SetOpts { hasher: BuildKeyHasher::default(), alloc, capacity: None });
            let mut member_count = 0u64;
            for &at in closure.iter() {
                if !list.member(at) {
                    continue;
                }
                member_count = member_count.saturating_add(1);
                let key = list.key(at);
                let prefix = key.prefix();
                suite_h.id(&key.0);
                match ids.crate_row_bytes(prefix) {
                    Some(row) => {
                        suite_h.update(&[1]);
                        suite_h.update(row);
                    }
                    None => {
                        suite_h.update(&[0]);
                    }
                }
                let bodies = ids.crate_bodies_bytes(prefix);
                suite_h.update(&u64::try_from(bodies.len()).unwrap_or(u64::MAX).to_le_bytes());
                suite_h.update(bodies);
                if let Some(rel) = list.root(at).strip_prefix("/0/") {
                    let root_file = blaze_drive::Name::file(rel.as_bytes());
                    with alloc = alloc { root_subjects.push(root_file.subject.0); }
                    if seen_files.insert(root_file.subject.0) {
                        with alloc = alloc { fstack.push(root_file); }
                    }
                }
            }
            suite_h.update(&member_count.to_le_bytes());

            // Also include any file whose `FilePlace::unit` belongs to a workspace crate in `closure`
            // (covers macro-generated `mod` files in addition to `ids.edges`) in O(log F + owned).
            root_subjects.sort_unstable();
            dedup_sorted(&mut root_subjects);
            for &subj in root_subjects.iter() {
                let start = ctx.places_by_unit.partition_point(|&(u, _)| u < subj);
                if let Some(tail) = ctx.places_by_unit.get(start..) {
                    for &(u, file_name) in tail {
                        if u != subj {
                            break;
                        }
                        if seen_files.insert(file_name.subject.0) {
                            with alloc = alloc { fstack.push(file_name); }
                        }
                    }
                }
            }
            let mut files: Scratch<'_, blaze_drive::Name> = with alloc = alloc { Scratch::new() };
            while let Some(file) = fstack.pop() {
                with alloc = alloc { files.push(file); }
                if let Some(children) = ids.children(file) {
                    for child in children {
                        if child.kind == blaze_drive::Kind::FileItems && seen_files.insert(child.subject.0) {
                            with alloc = alloc { fstack.push(child); }
                        }
                    }
                }
            }
            files.sort_unstable();
            dedup_sorted(&mut files);
            suite_h.update(&u64::try_from(files.len()).unwrap_or(u64::MAX).to_le_bytes());
            for &file in files.iter() {
                suite_h.id(&file.subject);
                match root.files.get(&file).copied().flatten() {
                    Some(digest) => {
                        suite_h.update(&[1]);
                        suite_h.id(&digest);
                    }
                    None => {
                        suite_h.update(&[0]);
                    }
                }
                match root.places.get(&file) {
                    Some(place) => {
                        suite_h.update(&[1, place.edition, place.flags]);
                    }
                    None => {
                        suite_h.update(&[0]);
                    }
                }
            }
        }
        (None, _) | (Some(_), None) => {
            suite_h.update(&[0]);
            suite_h.id(&standing_root);
        }
    }
    SuiteDigests { suite_cert: suite_h.finish().0, closed_crates_digest }
}

/// Sans-IO test helper computing per-suite [`SuiteDigests`] over `ids` when no full `CrateList`
/// or engine `Root` is present (used by `test_drive.rs` zero-spawn unit tests).
#[cfg(test)]
pub(crate) fn test_suite_digests(
    unit_key: blaze_id::CrateItemKey,
    builder: &Builder,
    ids: &RunIds<'_>,
    tools_digest: [u8; 32],
) -> SuiteDigests {
    let mut closed_h = Hasher::new(CLOSED_CRATES_DIGEST_DOMAIN);
    closed_h.update(&tools_digest);
    closed_h.update(&ids.toolchain().0);
    closed_h.id(&ids.producers());
    hash_builder(&mut closed_h, builder);
    let closed_crates_digest = closed_h.finish().0;

    let mut suite_h = Hasher::new(SUITE_CERT_DOMAIN);
    suite_h.update(&closed_crates_digest);
    suite_h.id(&unit_key.0);
    if let Some(row) = ids.crate_row_bytes(unit_key.prefix()) {
        suite_h.update(&[1]);
        suite_h.update(row);
    } else {
        suite_h.update(&[0]);
    }
    let bodies = ids.crate_bodies_bytes(unit_key.prefix());
    suite_h.update(&u64::try_from(bodies.len()).unwrap_or(u64::MAX).to_le_bytes());
    suite_h.update(bodies);
    SuiteDigests { suite_cert: suite_h.finish().0, closed_crates_digest }
}

/// Computes a deterministic 32-byte digest over [`crate::run_ids::TABLE_KINDS`] tool identities
/// (`CHECK_KINDS` + `Units`/`UnitGraph`/`FileItems`/`Surface`/`ImplBucket`; excluding `Lint`,
/// `Test`, `Native`, and `Code` which `builder` covers separately) so `SuiteState` and
/// `closed_crates_digest` stay warm across unrelated stage edits (rules 21, 30).
pub(crate) fn tools_digest(tools: &[blaze_drive::Tool; blaze_drive::key::KINDS]) -> [u8; 32] {
    let mut h = Hasher::new(TOOLS_DIGEST_DOMAIN);
    for kind in crate::run_ids::TABLE_KINDS {
        h.id(&tools[kind.index()].0);
    }
    h.finish().0
}

/// Returns `true` iff crate `at` is treated as closed (`Toolchain` or `Dependency`) under `ids`
/// (including non-target workspace dependencies deferred via `Standing::lazy_dep_bodies`, Rule 21).
#[inline]
fn crate_is_closed_in_ids(list: &blaze_world::crate_list::CrateList<'_>, at: usize, ids: &RunIds<'_>) -> bool {
    if !list.member(at) {
        return true;
    }
    let p = list.key(at).prefix();
    let probe = ItemKey(u128::from_be_bytes([p[0], p[1], p[2], p[3], p[4], p[5], p[6], p[7], 0, 0, 0, 0, 0, 0, 0, 0]));
    matches!(ids.grain(probe), Some(crate::run_ids::Grain::Toolchain | crate::run_ids::Grain::Dependency))
}

/// Computes the deterministic `closed_crates_digest` over a sorted crate-index closure `closure`
/// (sorted ascending by `list.key(at).0`): covers tools, toolchain, producers, code builder
/// settings, and every closed (`Toolchain`/`Dependency`) crate's key and `RunIds` `CrateRow`.
/// Independent of target workspace source edits (rules 21, 30).
pub(crate) fn compute_closed_crates_digest(
    builder: &Builder,
    list: &blaze_world::crate_list::CrateList<'_>,
    closure: &[usize],
    ids: &RunIds<'_>,
    tools_digest: [u8; 32],
) -> [u8; 32] {
    let mut closed_h = Hasher::new(CLOSED_CRATES_DIGEST_DOMAIN);
    closed_h.update(&tools_digest);
    closed_h.update(&ids.toolchain().0);
    closed_h.id(&ids.producers());
    hash_builder(&mut closed_h, builder);
    let mut closed_count = 0u64;
    for &at in closure.iter() {
        if !crate_is_closed_in_ids(list, at, ids) {
            continue;
        }
        closed_count = closed_count.saturating_add(1);
        let key = list.key(at);
        closed_h.id(&key.0);
        match ids.crate_row_bytes(key.prefix()) {
            Some(row) => {
                closed_h.update(&[1]);
                closed_h.update(row);
            }
            None => {
                closed_h.update(&[0]);
            }
        }
    }
    closed_h.update(&closed_count.to_le_bytes());
    closed_h.finish().0
}

/// Convenience wrapper for `blaze run` / `blaze build`: computes `closed_crates_digest` from a
/// crate list's closed (`Toolchain`/`Dependency`) crates (sorted deterministically by `list.key(at).0`).
pub(crate) fn closed_crates_digest_of_list(
    builder: &Builder,
    list: &blaze_world::crate_list::CrateList<'_>,
    ids: &RunIds<'_>,
    tools: &[blaze_drive::Tool; blaze_drive::key::KINDS],
    alloc: Alloc<'_>,
) -> [u8; 32] {
    use blaze_world::crate_list::CrateGraph as _;
    let mut closure: Scratch<'_, usize> = with alloc = alloc { Scratch::with_capacity(list.len()) };
    for at in 0..list.len() {
        if crate_is_closed_in_ids(list, at, ids) {
            with alloc = alloc { closure.push(at); }
        }
    }
    closure.sort_unstable_by_key(|&at| list.key(at).0);
    compute_closed_crates_digest(builder, list, closure.as_slice(), ids, tools_digest(tools))
}

/// Returns `true` iff `item` belongs to a settled non-workspace (`Toolchain` or `Dependency`) crate.
pub(crate) fn is_closed_item(item: ItemKey, ids: &RunIds<'_>) -> bool {
    matches!(ids.grain(item), Some(crate::run_ids::Grain::Toolchain | crate::run_ids::Grain::Dependency))
}

use blaze_ladder::body_ids::is_synthetic_item_key;

/// Returns `true` iff `(tabled, name, entry)` touches ONLY settled `Toolchain` / `Dependency`
/// crates (zero `Workspace` items in `tabled`, generic args `name`, read-list questions, declared
/// callees/statics/thread-locals, or `PositionRow` source items), proving its `Verdict::Holds`,
/// emitted code/data, and resolved source positions remain 100% invariant across workspace edits
/// whenever `closed_crates_digest` stands (rules 21, 30, 74).
pub(crate) fn is_closed_verified_entry(
    tabled: ItemKey, name: &[u8], entry: &[u8], ids: &RunIds<'_>,
    proof: Option<blaze_tier::record::VerifiedRecordBytes<'_>>,
) -> bool {
    if !is_synthetic_item_key(tabled) && !is_closed_item(tabled, ids) {
        return false;
    }
    let mut ok = true;
    if entry.get(..8).map_or(false, |magic| magic == STATIC_ENTRY_MAGIC) {
        if !name.is_empty()
            && (each_item(name, |item| {
                if ok && !is_closed_item(item, ids) {
                    ok = false;
                }
            })
            .is_err()
                || !ok)
        {
            return false;
        }
        let Ok(view) = StaticEntryView::read(entry) else {
            return false;
        };
        view.each_static(|item| {
            if ok && !is_closed_item(item, ids) {
                ok = false;
            }
        });
        if !ok {
            return false;
        }
        let decl_ok = view
            .each_declared(
                |d| {
                    if !is_synthetic_item_key(d.tabled) && !is_closed_item(d.tabled, ids) {
                        ok = false;
                    }
                    if ok && each_item(d.name, |item| {
                        if ok && !is_closed_item(item, ids) {
                            ok = false;
                        }
                    })
                    .is_err()
                    {
                        ok = false;
                    }
                    Ok::<(), ()>(())
                },
                |_| (),
            )
            .is_ok();
        return decl_ok && ok;
    }
    if each_item(name, |item| {
        if ok && !is_closed_item(item, ids) {
            ok = false;
        }
    })
    .is_err()
        || !ok
    {
        return false;
    }
    let Ok(view) = EntryView::read_pinned(entry, proof) else {
        return false;
    };
    for idx in 0..view.record.position_slots() {
        let pos = view.record.position_slot(idx);
        if !is_closed_item(ItemKey(pos.item), ids) {
            return false;
        }
    }
    view.each_static(|item| {
        if ok && !is_closed_item(item, ids) {
            ok = false;
        }
    });
    if !ok {
        return false;
    }
    view.each_thread_local(|item| {
        if ok && !is_closed_item(item, ids) {
            ok = false;
        }
    });
    if !ok {
        return false;
    }
    let decl_ok = view
        .each_declared(
            |d| {
                if !is_synthetic_item_key(d.tabled) && !is_closed_item(d.tabled, ids) {
                    ok = false;
                }
                if ok && each_item(d.name, |item| {
                    if ok && !is_closed_item(item, ids) {
                        ok = false;
                    }
                })
                .is_err()
                {
                    ok = false;
                }
                Ok::<(), ()>(())
            },
            |_| (),
        )
        .is_ok();
    if !decl_ok || !ok {
        return false;
    }
    use blaze_ladder::code_records::reads::ReadKind;
    for row in view.reads() {
        let Ok((question, _)) = row else {
            return false;
        };
        // Read-list question layout (`code_reads.rs::question_head`): 1-byte kind + 8-byte extra + instance name.
        // `ReadKind::DropImpl` encodes sentinel head `ItemKey(0)` with the queried type in its
        // argument list (`code_reads.rs`); skip only that sentinel while checking every real item.
        let is_drop_impl = question.first().copied().and_then(ReadKind::of) == Some(ReadKind::DropImpl);
        let Some(q_name) = question.get(9..) else {
            return false;
        };
        if each_item(q_name, |item| {
            if is_drop_impl && item == ItemKey(0) {
                return;
            }
            if ok && !is_closed_item(item, ids) {
                ok = false;
            }
        })
        .is_err()
            || !ok
        {
            return false;
        }
    }
    true
}

/// Shared persisted `BZTV` v2 verified-entry cache for `blaze run`, `blaze build`, and `blaze test`
/// (Rule 30: one home). Splits verified `(instance_key, content_key)` pairs into:
/// - `closed`: entries touching only `Toolchain`/`Dependency` crates, surviving all workspace edits
///   while `closed_crates_digest` stands;
/// - `workspace`: entries touching workspace items, valid while `cert` stands.
pub(crate) struct VerifiedCache {
    pub(crate) closed: Set<([u8; 32], [u8; 32]), FixedState, Alloc<'static>>,
    pub(crate) workspace: Set<([u8; 32], [u8; 32]), FixedState, Alloc<'static>>,
    pub(crate) dirty: bool,
}

impl VerifiedCache {
    pub(crate) fn new(alloc: Alloc<'static>) -> Self {
        Self {
            closed: Set::new(blaze_hash::SetOpts { hasher: FixedState::default(), alloc, capacity: None }),
            workspace: Set::new(blaze_hash::SetOpts { hasher: FixedState::default(), alloc, capacity: None }),
            dirty: false,
        }
    }

    pub(crate) fn contains(&self, key: CodeKey, under: CodeKey) -> bool {
        let pair = (key.0.0, under.0.0);
        self.closed.contains(&pair) || self.workspace.contains(&pair)
    }

    pub(crate) fn record_verified(
        &mut self,
        key: CodeKey,
        under: CodeKey,
        tabled: ItemKey,
        name: &[u8],
        entry: &[u8],
        ids: &RunIds<'_>,
        proof: Option<blaze_tier::record::VerifiedRecordBytes<'_>>,
    ) {
        let pair = (key.0.0, under.0.0);
        let inserted = if is_closed_verified_entry(tabled, name, entry, ids, proof) {
            self.closed.insert(pair)
        } else {
            self.workspace.insert(pair)
        };
        if inserted {
            self.dirty = true;
        }
    }

    #[expect(clippy::too_many_arguments, reason = "records a newly compiled keyed entry into VerifiedCache")]
    pub(crate) fn record_made(
        &mut self,
        symbol: CodeSymbol,
        tabled: ItemKey,
        name: &[u8],
        entry: &[u8],
        under: CodeKey,
        ids: &RunIds<'_>,
        builder: &Builder,
        alloc: Alloc<'_>,
    ) {
        if let Some(ik) = instance_key(symbol, tabled, name, ids, builder, &builder.producer, alloc) {
            self.record_verified(ik, under, tabled, name, entry, ids, None);
        }
    }

    /// Returns the proof set of verified closed entry content keys (`under`), for O(1) filtering
    /// of closed groups in `start_list::Symbols::closed_groups`.
    pub(crate) fn closed_contents<'a>(&self, alloc: Alloc<'a>) -> VerifiedClosedContents<'a> {
        let mut out = Set::new(blaze_hash::SetOpts {
            hasher: BuildKeyHasher::default(),
            alloc,
            capacity: Some(self.closed.len()),
        });
        for &(_, under) in self.closed.iter() {
            out.insert(under);
        }
        VerifiedClosedContents(out)
    }

    /// Loads `closed` (if `closed_crates_digest` matches) and `workspace` (if `cert` also matches)
    /// from the store under `id`. Returns `Ok((0, 0))` on genuine cold miss or digest mismatch;
    /// corrupt payloads or store I/O failures return `Err(CacheError)`.
    pub(crate) fn load_split<D: Driver>(
        &mut self,
        lent: &Lent<D, StoreAlloc>,
        id: ContentId,
        cert: [u8; 32],
        closed_crates_digest: [u8; 32],
    ) -> Result<(usize, usize), CacheError> {
        let read = read_verified(lent, id, cert, closed_crates_digest, &mut self.closed, &mut self.workspace)?;
        Ok(read.map_or((0, 0), |r| r.loaded))
    }

    /// Persists and pins `closed` + `workspace` under `(id, cert, closed_crates_digest)` when
    /// `self.dirty` is set and at least one pair is present.
    pub(crate) fn save_split<D: Driver>(
        &self,
        lent: &Lent<D, StoreAlloc>,
        id: ContentId,
        cert: [u8; 32],
        closed_crates_digest: [u8; 32],
        alloc: Alloc<'_>,
    ) -> Result<(), CacheError> {
        if !self.dirty || (self.closed.is_empty() && self.workspace.is_empty()) {
            return Ok(());
        }
        let mut closed_list: Scratch<'_, ([u8; 32], [u8; 32])> = with alloc = alloc { Scratch::new() };
        for &pair in self.closed.iter() {
            if closed_list.len() >= MOST_VERIFIED_PERSISTED {
                break;
            }
            with alloc = alloc { closed_list.push(pair); }
        }
        let mut ws_list: Scratch<'_, ([u8; 32], [u8; 32])> = with alloc = alloc { Scratch::new() };
        for &pair in self.workspace.iter() {
            if ws_list.len() >= MOST_VERIFIED_PERSISTED {
                break;
            }
            with alloc = alloc { ws_list.push(pair); }
        }
        closed_list.sort_unstable();
        dedup_sorted(&mut closed_list);
        ws_list.sort_unstable();
        dedup_sorted(&mut ws_list);
        let mut vbytes: Scratch<'_, u8> = with alloc = alloc { Scratch::new() };
        with alloc = alloc { encode_verified(cert, closed_crates_digest, closed_list.as_slice(), ws_list.as_slice(), &mut vbytes); }
        let vstate_key = CasKey(ContentId::of(VERIFIED_STATE_DOMAIN, vbytes.as_slice()));
        let vptr_key = verified_ptr_key(id);
        lent.put(&vstate_key, Namespace::LOCAL, TestIndex::TAG, vbytes.as_slice()).map_err(CacheError::Store)?;
        lent.point(TestIndex::TAG, &vptr_key, &vstate_key).map_err(CacheError::Store)?;
        roots::keep_test_suite(lent, &id, &[vptr_key, vstate_key]).map_err(CacheError::Root)?;
        Ok(())
    }
}

/// Proof set of `CodeKey` content digests verified under today's `closed_crates_digest` as
/// touching ONLY settled `Toolchain`/`Dependency` items (`is_closed_verified_entry`), constructed
/// only from [`VerifiedCache::closed_contents`] (rules 21, 73, 74).
pub(crate) struct VerifiedClosedContents<'a>(Set<[u8; 32], BuildKeyHasher, Alloc<'a>>);

impl<'a> VerifiedClosedContents<'a> {
    pub(crate) fn empty(alloc: Alloc<'a>) -> Self {
        Self(Set::new(blaze_hash::SetOpts { hasher: BuildKeyHasher::default(), alloc, capacity: None }))
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub(crate) fn contains(&self, under: &[u8; 32]) -> bool {
        self.0.contains(under)
    }

    #[cfg(test)]
    pub(crate) fn for_tests(keys: &[[u8; 32]], alloc: Alloc<'a>) -> Self {
        let mut out = Set::new(blaze_hash::SetOpts {
            hasher: BuildKeyHasher::default(),
            alloc,
            capacity: Some(keys.len()),
        });
        for &k in keys {
            out.insert(k);
        }
        Self(out)
    }
}

/// Typed store error from persisting or reading incremental test cache records (rule 19).
#[derive(Debug)]
pub(crate) enum CacheError {
    Store(LentError),
    Root(RootError),
    Corrupt(&'static str),
}

impl core::fmt::Display for CacheError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            CacheError::Store(e) => core::fmt::Display::fmt(e, f),
            CacheError::Root(e) => core::fmt::Display::fmt(e, f),
            CacheError::Corrupt(what) => f.write_str(what),
        }
    }
}

/// One Rust function or static instance entered during a test run.
pub(crate) struct EnteredFn<'a> {
    pub symbol: FnName,
    pub code_key: [u8; 32],
    pub tabled: ItemKey,
    pub name: Scratch<'a, u8>,
}

/// Deterministic digest of the `--grant`/`--grants` wire specification (`None` = default sandbox
/// with no extra grants), hashed into both [`suite_id`] and [`test_id`] so changing capability
/// grants never reuses cached passes or failures from another grant set (Rule 21).
pub(crate) fn grants_digest(wire: Option<&str>) -> [u8; 32] {
    let mut h = Hasher::new(GRANTS_DIGEST_DOMAIN);
    match wire {
        Some(wire) => {
            h.part(&[1]).part(wire.as_bytes());
        }
        None => {
            h.part(&[0]);
        }
    }
    h.finish().0
}

/// Both allowed `sysconf` queries are observable even when no read is traced. Bind their
/// answers to the suite head and every result address, including across host changes.
#[cfg(any(target_os = "macos", target_os = "linux"))]
pub(crate) fn execution_digest(grants: [u8; 32], page_size: core::ffi::c_long, online_cpus: core::ffi::c_long) -> [u8; 32] {
    Hasher::new("blaze test execution inputs 1")
        .part(&grants)
        .part(&page_size.to_le_bytes())
        .part(&online_cpus.to_le_bytes())
        .finish().0
}

/// Pure sans-IO diff between the previous checked [`RunIds`] and the current checked [`RunIds`],
/// returning the sorted, deduplicated set of workspace [`ItemKey`]s whose identity, verdict, or
/// body-check proof changed (or was added/removed) for `O(edited_items)` [`TestCache::open_with`].
///
/// For items present in both tables whose `(check, text, file, checked)` metadata matches:
/// - If `oracle.unchanged(curr.check)` holds, the item is proven unchanged in O(1) with zero CAS
///   `BodyCheck` reads.
/// - Otherwise both tables' [`BodyIds::body_check`] proofs are compared; if either table cannot
///   produce a proof (e.g. an unread `prev_ids`) or `(key, reads)` differ, the item is
///   conservatively reported as changed (Rule 21: never miss a moved item).
pub(crate) fn compute_changed_items<'a>(
    prev_ids: &RunIds<'_>,
    curr_ids: &RunIds<'_>,
    oracle: &dyn crate::run_ids::ReuseOracle,
    previous_reads: Option<&dyn crate::run_ids::BodyReads>,
    alloc: Alloc<'a>,
) -> Result<Scratch<'a, ItemKey>, crate::run_ids::TableError> {
    use blaze_ladder::body_ids::BodyIds as _;

    let prev = prev_ids.workspace_delta_rows(curr_ids, oracle, alloc)?;
    let curr = curr_ids.workspace_delta_rows(prev_ids, oracle, alloc)?;

    let mut changed: Scratch<'a, ItemKey> = with alloc = alloc { Scratch::new() };
    let (mut i, mut j) = (0usize, 0usize);
    while i < prev.len() && j < curr.len() {
        let p = prev[i];
        let c = curr[j];
        match p.item.0.cmp(&c.item.0) {
            core::cmp::Ordering::Less => {
                with alloc = alloc { changed.push(p.item); }
                i += 1;
            }
            core::cmp::Ordering::Greater => {
                with alloc = alloc { changed.push(c.item); }
                j += 1;
            }
            core::cmp::Ordering::Equal => {
                let meta_same = p.check == c.check
                    && p.text == c.text
                    && p.file == c.file
                    && prev_ids.workspace_body_key(p.item) == curr_ids.workspace_body_key(c.item)
                    && prev_ids.checked(p.item) == curr_ids.checked(c.item);
                let unchanged = if !meta_same {
                    false
                } else if oracle.unchanged(c.check) {
                    true
                } else {
                    curr_ids.body_check(c.item).map_or(false, |curr| {
                        if let Some(reads) = previous_reads {
                            reads.proof(p.check, crate::run_ids::Most::USUAL.reads)
                                .is_ok_and(|prior| curr.reads == core::slice::from_ref(&prior.read))
                        } else {
                            prev_ids.body_check(p.item).map_or(false, |prior| prior.reads == curr.reads)
                        }
                    })
                };
                if !unchanged {
                    with alloc = alloc { changed.push(c.item); }
                }
                i += 1;
                j += 1;
            }
        }
    }
    while i < prev.len() {
        with alloc = alloc { changed.push(prev[i].item); }
        i += 1;
    }
    while j < curr.len() {
        with alloc = alloc { changed.push(curr[j].item); }
        j += 1;
    }
    changed.sort_unstable_by_key(|item| item.0);
    dedup_sorted(&mut changed);
    Ok(changed)
}

/// Computes the stable suite identity covering unit settings, package, target, grants, and code builder.
pub(crate) fn suite_id(unit: TestUnit<'_>, builder: &Builder, grants_digest: [u8; 32]) -> ContentId {
    let mut h = Hasher::new(SUITE_ID_DOMAIN);
    h.part(unit.package.as_bytes())
        .part(unit.target.as_bytes())
        .id(&unit.key.0)
        .part(&[u8::from(unit.tests.harnessed())])
        .part(&grants_digest);
    hash_builder(&mut h, builder);
    h.finish()
}

/// Computes the stable suite identity for a workspace `[[bin]]` stub served via `CARGO_BIN_EXE_*`
/// so its `SuiteCache::verified` (`BZTV`) set persists across runs under today's `Certificate`.
pub(crate) fn bin_cache_id(package: &str, bin_name: &str, key: blaze_id::CrateItemKey, builder: &Builder) -> ContentId {
    let mut h = Hasher::new(SUITE_ID_DOMAIN);
    h.part(package.as_bytes())
        .part(b"bin-exe:")
        .part(bin_name.as_bytes())
        .id(&key.0)
        .part(&[2]);
    hash_builder(&mut h, builder);
    h.finish()
}

/// Loads previously verified `(instance_key, content_key)` pairs for an arbitrary suite/binary
/// identity `id` if and only if they were recorded under today's exact `certificate`.
/// Returns `Ok((0, 0))` only on a genuine cold miss (no pointer or certificate mismatch); store
/// I/O errors, dangling pointers, wrong tags, and corrupt `BZTV` payloads are returned as typed
/// errors.
pub(crate) fn load_verified_by_id<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    id: ContentId,
    certificate: &crate::start_list::Certificate,
    into_closed: &mut Set<([u8; 32], [u8; 32]), FixedState, Alloc<'static>>,
    into_workspace: &mut Set<([u8; 32], [u8; 32]), FixedState, Alloc<'static>>,
) -> Result<(usize, usize), DriveError> {
    let cert = *certificate.bytes();
    let read = read_verified(lent, id, cert, cert, into_closed, into_workspace)
        .map_err(|why| DriveError::CacheStore { what: "reading binary stub verified cache", why })?;
    Ok(read.map_or((0, 0), |r| r.loaded))
}

/// One verified-pairs record read from the store ([`read_verified`]).
struct VerifiedRead {
    /// The pointer's key and the record's.
    ptr_key: CasKey,
    state_key: CasKey,
    /// `(closed_loaded, workspace_loaded)`.
    loaded: (usize, usize),
}

/// The one reader of a verified-pairs (`BZTV`) record for the identity `id`: `Ok(None)` for a
/// genuine miss (no pointer, or the record was written under another `closed_crates_digest`);
/// a store refusal, a pointer naming a missing record, a record of another tag and a payload
/// that does not decode are typed errors (rule 3), never read as a miss.
fn read_verified<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    id: ContentId,
    cert: [u8; 32],
    closed_crates_digest: [u8; 32],
    into_closed: &mut Set<([u8; 32], [u8; 32]), FixedState, Alloc<'static>>,
    into_workspace: &mut Set<([u8; 32], [u8; 32]), FixedState, Alloc<'static>>,
) -> Result<Option<VerifiedRead>, CacheError> {
    let ptr_key = verified_ptr_key(id);
    let Some(state_key) = lent.pointed(TestIndex::TAG, &ptr_key).map_err(CacheError::Store)? else {
        return Ok(None);
    };
    let Some(lend) = lent.get(&state_key).map_err(CacheError::Store)? else {
        return Err(CacheError::Corrupt("verified cache pointer names a missing record"));
    };
    if lend.tag != TestIndex::TAG {
        return Err(CacheError::Corrupt("verified cache record has unexpected store tag"));
    }
    match decode_verified_status(lend.bytes, cert, closed_crates_digest, into_closed, into_workspace) {
        VerifiedDecode::Loaded(closed, ws) => Ok(Some(VerifiedRead { ptr_key, state_key, loaded: (closed, ws) })),
        VerifiedDecode::StaleCertificate => Ok(None),
        VerifiedDecode::Corrupt => Err(CacheError::Corrupt("malformed BZTV verified cache payload")),
    }
}

/// Persists and pins verified `(instance_key, content_key)` pairs for a workspace binary identity
/// Returns `true` iff `key` is currently held in `lent` (either as a plain record or a pointer
/// record), without copying or lending its bytes. Prevents pinning absent/pre-swept keys in a root
/// index (`Driven::root_names_held`).
/// Any other refusal of the probe is returned, never read as "not held" (rule 3).
fn cas_key_held<D: Driver>(lent: &Lent<D, StoreAlloc>, key: &CasKey) -> Result<bool, LentError> {
    match lent.tag_of(key) {
        Ok(Some(_)) => Ok(true),
        Ok(None) => Ok(false),
        Err(LentError::PointerTag { .. }) => Ok(true),
        Err(why) => Err(why),
    }
}

/// Keeps in `pairs` (in order) the pairs whose both keys [`cas_key_held`] says are held; the
/// first refused probe is returned with `pairs` partly kept.
fn keep_held_pairs<D: Driver>(lent: &Lent<D, StoreAlloc>, pairs: &mut Vec<([u8; 32], [u8; 32])>) -> Result<(), LentError> {
    let mut kept = 0;
    for at in 0..pairs.len() {
        let (ik, ck) = pairs[at];
        if cas_key_held(lent, &CasKey(ContentId(ik)))? && cas_key_held(lent, &CasKey(ContentId(ck)))? {
            pairs[kept] = (ik, ck);
            kept += 1;
        }
    }
    pairs.truncate(kept);
    Ok(())
}

/// Persists verified `(instance_key, content_key)` pairs (`BZTV`) for an arbitrary standalone cache
/// `id` under today's exact `certificate`, pinning both the `BZTV` metadata and every held code
/// pointer/content record under `test.<id>` so background GC never sweeps warm compiled code.
pub(crate) fn save_verified_by_id<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    id: ContentId,
    certificate: &crate::start_list::Certificate,
    closed_pairs: impl Iterator<Item = ([u8; 32], [u8; 32])>,
    workspace_pairs: impl Iterator<Item = ([u8; 32], [u8; 32])>,
    extra_code_keys: impl Iterator<Item = CasKey>,
    alloc: Alloc<'_>,
) -> Result<(), DriveError> {
    let store_err = |e: LentError| DriveError::CacheStore { what: "writing binary stub verified cache", why: CacheError::Store(e) };
    let root_err = |e: RootError| DriveError::CacheStore { what: "pinning binary stub verified cache", why: CacheError::Root(e) };
    let mut closed_list: Scratch<'_, ([u8; 32], [u8; 32])> = with alloc = alloc { Scratch::new() };
    for pair in closed_pairs {
        if closed_list.len() >= MOST_VERIFIED_PERSISTED {
            break;
        }
        if cas_key_held(lent, &CasKey(ContentId(pair.0))).map_err(store_err)? && cas_key_held(lent, &CasKey(ContentId(pair.1))).map_err(store_err)? {
            with alloc = alloc { closed_list.push(pair); }
        }
    }
    let mut ws_list: Scratch<'_, ([u8; 32], [u8; 32])> = with alloc = alloc { Scratch::new() };
    for pair in workspace_pairs {
        if ws_list.len() >= MOST_VERIFIED_PERSISTED {
            break;
        }
        if cas_key_held(lent, &CasKey(ContentId(pair.0))).map_err(store_err)? && cas_key_held(lent, &CasKey(ContentId(pair.1))).map_err(store_err)? {
            with alloc = alloc { ws_list.push(pair); }
        }
    }
    let mut extra_held: Scratch<'_, CasKey> = with alloc = alloc { Scratch::new() };
    for key in extra_code_keys {
        if cas_key_held(lent, &key).map_err(store_err)? {
            with alloc = alloc { extra_held.push(key); }
        }
    }
    if closed_list.is_empty() && ws_list.is_empty() && extra_held.is_empty() {
        return Ok(());
    }
    closed_list.sort_unstable();
    dedup_sorted(&mut closed_list);
    ws_list.sort_unstable();
    dedup_sorted(&mut ws_list);
    let mut pinned: Scratch<'_, CasKey> =
        with alloc = alloc { Scratch::with_capacity(2 + (closed_list.len() + ws_list.len()) * 2 + extra_held.len()) };
    if !closed_list.is_empty() || !ws_list.is_empty() {
        let cert = *certificate.bytes();
        let mut vbytes: Scratch<'_, u8> = with alloc = alloc { Scratch::new() };
        with alloc = alloc { encode_verified(cert, cert, closed_list.as_slice(), ws_list.as_slice(), &mut vbytes); }
        let vstate_key = CasKey(ContentId::of(VERIFIED_STATE_DOMAIN, vbytes.as_slice()));
        let vptr_key = verified_ptr_key(id);
        lent.put(&vstate_key, Namespace::LOCAL, TestIndex::TAG, vbytes.as_slice()).map_err(store_err)?;
        lent.point(TestIndex::TAG, &vptr_key, &vstate_key).map_err(store_err)?;
        with alloc = alloc { pinned.push(vptr_key); }
        with alloc = alloc { pinned.push(vstate_key); }
    }
    let base_len = pinned.len();
    let mut code_pins: Scratch<'_, CasKey> =
        with alloc = alloc { Scratch::with_capacity((closed_list.len() + ws_list.len()) * 2 + extra_held.len()) };
    for &(ik, ck) in closed_list.iter().chain(ws_list.iter()) {
        with alloc = alloc { code_pins.push(CasKey(ContentId(ik))); }
        with alloc = alloc { code_pins.push(CasKey(ContentId(ck))); }
    }
    with alloc = alloc { code_pins.extend_from_slice(extra_held.as_slice()); }
    code_pins.sort_unstable();
    dedup_sorted(&mut code_pins);
    let cap = INDEX_KEYS_MOST.saturating_sub(base_len);
    if code_pins.len() > cap {
        code_pins.truncate(cap);
    }
    with alloc = alloc { pinned.extend_from_slice(code_pins.as_slice()); }
    roots::keep_test_suite(lent, &id, pinned.as_slice()).map_err(root_err)?;
    Ok(())
}

/// Computes the stable base [`TestId`] for one test row, covering every input that affects its
/// verdict independently of its code (rule 21).
pub(crate) fn test_id(
    unit: TestUnit<'_>,
    row: TestRow<'_>,
    builder: &Builder,
    grants_digest: [u8; 32],
    args: &[&str],
    output: crate::test_args::OutputMode,
) -> TestId {
    let mut h = Hasher::new(TEST_ID_DOMAIN);
    h.part(unit.package.as_bytes())
        .part(unit.target.as_bytes())
        .id(&unit.key.0)
        .id(&row.key.0)
        .part(&[u8::from(unit.tests.harnessed())])
        .part(&grants_digest);
    match row.should_panic {
        ShouldPanic::No => {
            h.part(&[0]);
        }
        ShouldPanic::Yes => {
            h.part(&[1]);
        }
        ShouldPanic::WithMessage(text) => {
            h.part(&[2]);
            h.part(text.as_bytes());
        }
    }
    hash_builder(&mut h, builder);
    if unit.tests.harnessed() {
        h.part(&[match output {
            crate::test_args::OutputMode::Quiet => 0,
            crate::test_args::OutputMode::Show => 1,
            crate::test_args::OutputMode::NoCapture => 2,
        }]);
    } else {
        for arg in args {
            h.part(arg.as_bytes());
        }
    }
    TestId(h.finish().0)
}

fn hash_builder(h: &mut Hasher, builder: &Builder) {
    builder.hash_tls(h);
    let panic: u8 = match builder.settings.panic {
        PanicStrategy::Unwind => 0,
        PanicStrategy::Abort => 1,
    };
    let tier: u8 = match builder.tier {
        TierName::Reference => 0,
        TierName::Fast => 1,
        TierName::Optimizer => 2,
    };
    h.part(triple(builder.isa).as_bytes())
        .part(&[u8::from(builder.isa.lse), tier, u8::from(builder.settings.overflow_checks.on()), u8::from(builder.settings.debug_assertions), panic])
        .part(&builder.toolchain.0)
        .id(builder.producer.id());
}

/// Identifies a local checkout/worktree for mutable suite head pointers
/// (`test.head.<checkout_hash>.<suite_id>`), keeping `BZTR` `Slot::Pass` records globally
/// shared across all worktrees and remote R2/P2P caches.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct CheckoutHash(pub(crate) ContentId);

impl CheckoutHash {
    /// Default checkout identity when no distinct checkout root path was provided.
    pub(crate) const DEFAULT: CheckoutHash = CheckoutHash(ContentId([0u8; 32]));

    /// Deterministic hash of a canonical checkout/worktree root path.
    #[cfg_attr(not(test), allow(dead_code, reason = "used by worktree-scoped callers and unit/DST tests"))]
    pub(crate) fn of_path(checkout_root: &str) -> CheckoutHash {
        CheckoutHash(ContentId::of(CHECKOUT_HASH_DOMAIN, checkout_root.as_bytes()))
    }
}

/// Formats the logical per-checkout head name `test.head.<checkout_hash>.<suite_id>`.
#[cfg_attr(not(test), allow(dead_code, reason = "diagnostic and cache-naming helper"))]
pub(crate) fn suite_head_name<'a>(checkout: CheckoutHash, suite: ContentId, alloc: Alloc<'a>) -> Covariant<'a, String> {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    with alloc = alloc {
        let mut out = Covariant::new(String::with_capacity(10 + 64 + 1 + 64), alloc);
        out.push_str("test.head.");
        for byte in checkout.0.0 {
            out.push(char::from(HEX[usize::from(byte >> 4)]));
            out.push(char::from(HEX[usize::from(byte & 15)]));
        }
        out.push('.');
        for byte in suite.0 {
            out.push(char::from(HEX[usize::from(byte >> 4)]));
            out.push(char::from(HEX[usize::from(byte & 15)]));
        }
        out
    }
}

/// Per-checkout mutable suite head pointer key (`test.head.<checkout_hash>.<suite_id>`).
pub(crate) fn suite_head_ptr_key(checkout: CheckoutHash, suite: ContentId) -> CasKey {
    let mut h = Hasher::new(SUITE_HEAD_PTR_DOMAIN);
    h.part(b"test.head.").id(&checkout.0).part(b".").id(&suite);
    CasKey(h.finish())
}

/// Per-checkout suite root id for `roots::keep_test_suite`, isolating each worktree's mutable
/// `(BZTH, BZPS, BZTS)` pin set so worktree B never unpins worktree A's head.
pub(crate) fn checkout_suite_root_id(checkout: CheckoutHash, suite: ContentId) -> ContentId {
    let mut h = Hasher::new(CHECKOUT_SUITE_ROOT_DOMAIN);
    h.part(b"test.head.").id(&checkout.0).part(b".").id(&suite);
    h.finish()
}

fn verified_ptr_key(suite: ContentId) -> CasKey {
    CasKey(ContentId::of(VERIFIED_PTR_DOMAIN, &suite.0))
}

/// Globally shared content-addressed result slot key: identical across all worktrees and R2/P2P.
pub(crate) fn result_slot_key(address: Address, slot: Slot) -> CasKey {
    let mut h = Hasher::new(RESULT_SLOT_DOMAIN);
    h.update(&address.0);
    h.update(&[match slot {
        Slot::Pass => 0,
        Slot::Failure => 1,
    }]);
    CasKey(h.finish())
}

/// Both the pre-run lookup and the post-run filing decision require a reusable pass.
/// Only an absent slot is a miss. A pass rejected by `result::file` cannot attest a hit.
fn read_pass<D: Driver>(lent: &Lent<D, StoreAlloc>, test: TestId, address: Address) -> Result<Option<result::Passed>, RunError> {
    let slot = Slot::Pass;
    let Some(record) = lent.get(&result_slot_key(address, slot))
        .map_err(|why| RunError::ResultStore { test, slot, why })? else {
        return Ok(None);
    };
    if record.tag != TestRun::TAG {
        return Err(RunError::ResultMisfiled { test, slot });
    }
    match result::open(record.bytes) {
        Ok(Verdict::Pass(pass)) if pass.kept.is_ok() => Ok(Some(pass)),
        Ok(Verdict::Pass(_) | Verdict::Fail(_)) => Err(RunError::ResultMisfiled { test, slot }),
        Err(why) => Err(RunError::ResultRecord { test, slot, why }),
    }
}

const PASS_OUTPUT_HEADER: usize = 44;
const PASS_OUTPUT_MAGIC: &[u8; 4] = b"BZTO";

pub(crate) fn encode_pass_output<'a>(output: result::Captured<'_>, alloc: Alloc<'a>) -> Scratch<'a, u8> {
    with alloc = alloc {
        let mut bytes = Scratch::with_capacity(PASS_OUTPUT_HEADER + output.tail.len());
        bytes.extend_from_slice(PASS_OUTPUT_MAGIC);
        bytes.extend_from_slice(&output.total.to_le_bytes());
        bytes.extend_from_slice(&output.digest);
        bytes.extend_from_slice(output.tail);
        bytes
    }
}

pub(crate) fn pass_output_key(bytes: &[u8]) -> CasKey {
    CasKey(ContentId::of("blaze test output blob 1", bytes))
}

fn decode_pass_output(bytes: &[u8]) -> Option<result::Captured<'_>> {
    let header = bytes.get(..PASS_OUTPUT_HEADER)?;
    if &header[..4] != PASS_OUTPUT_MAGIC {
        return None;
    }
    let total = u64::from_le_bytes(header[4..12].try_into().ok()?);
    let digest = header[12..].try_into().ok()?;
    let tail = &bytes[PASS_OUTPUT_HEADER..];
    (total != 0 && tail.len().widen_to::<u64>() == total.min(result::OUTPUT_CAP.widen_to::<u64>()))
        .then_some(result::Captured { digest, total, tail })
}

/// Computes `H("blaze test address v2", test, sorted fns, sorted reads)` deterministically (rules 21, 25).
fn compute_address(test: TestId, asks: &[(FnName, [u8; 32])], reads: &[(ReadName, ReadDigest)]) -> Address {
    let mut h = Hasher::new(ADDRESS_DOMAIN);
    h.update(&test.0);
    let fn_len = u64::try_from(asks.len()).unwrap_or(u64::MAX);
    h.update(&fn_len.to_le_bytes());
    for (name, key) in asks {
        h.update(&name.0);
        h.update(key);
    }
    let read_len = u64::try_from(reads.len()).unwrap_or(u64::MAX);
    h.update(&read_len.to_le_bytes());
    for (name, digest) in reads {
        h.update(&name.0);
        h.update(&digest.0);
    }
    Address(h.finish().0)
}

/// Portable file kind for [`ReadKind::FileStat`] digests (never includes mtime, ctime, or inode).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub(crate) enum StatKind {
    File = 0,
    Dir = 1,
    Symlink = 2,
    Other = 3,
}

/// Deterministic digest for [`ReadKind::FileBytes`] (`None` = absent).
pub(crate) fn digest_file_bytes(bytes: Option<&[u8]>) -> ReadDigest {
    let mut h = Hasher::new(READ_FILE_BYTES_DOMAIN);
    match bytes {
        Some(data) => {
            h.update(&[1]);
            h.update(data);
        }
        None => {
            h.update(&[0]);
        }
    }
    ReadDigest(h.finish().0)
}

/// Deterministic digest for [`ReadKind::FileStat`] covering ONLY `(kind, len, exec_bit)` — NEVER
/// mtime, ctime, inode, or device (rule 21).
pub(crate) fn digest_file_stat(stat: Option<(StatKind, u64, bool)>) -> ReadDigest {
    let mut h = Hasher::new(READ_FILE_STAT_DOMAIN);
    match stat {
        Some((kind, len, exec_bit)) => {
            let kind_tag: u8 = match kind {
                StatKind::File => 0,
                StatKind::Dir => 1,
                StatKind::Symlink => 2,
                StatKind::Other => 3,
            };
            h.update(&[1, kind_tag, u8::from(exec_bit)]);
            h.update(&len.to_le_bytes());
        }
        None => {
            h.update(&[0]);
        }
    }
    ReadDigest(h.finish().0)
}

/// Deterministic digest for [`ReadKind::DirListing`] over sorted entry names (`None` = absent).
pub(crate) fn digest_dir_listing(entries: Option<&[&str]>, alloc: Alloc<'_>) -> ReadDigest {
    let mut h = Hasher::new(READ_DIR_LISTING_DOMAIN);
    match entries {
        Some(names) => {
            let mut sorted: Scratch<'_, &str> = with alloc = alloc { Scratch::with_capacity(names.len()) };
            with alloc = alloc { sorted.extend_from_slice(names); }
            sorted.sort_unstable();
            dedup_sorted(&mut sorted);
            h.update(&[1]);
            h.update(&u64::try_from(sorted.len()).unwrap_or(u64::MAX).to_le_bytes());
            for name in sorted.iter() {
                h.update(&u32::try_from(name.len()).unwrap_or(u32::MAX).to_le_bytes());
                h.update(name.as_bytes());
            }
        }
        None => {
            h.update(&[0]);
        }
    }
    ReadDigest(h.finish().0)
}

/// Deterministic, per-install keyed digest for [`ReadKind::EnvVar`] (`None` = unset), using
/// BLAKE3 `KEYED_HASH` under `<BLAZE_HOME>/env-secret` so local store digests resist offline
/// rainbow-table recovery of secret environment variable values (issue #1623).
pub(crate) fn digest_env_var(secret: &crate::store::env_secret::EnvSecret, value: Option<&str>) -> ReadDigest {
    ReadDigest(secret.hash_env_opt(READ_ENV_VAR_DOMAIN, value.map(str::as_bytes)))
}

/// Deterministic digest for [`ReadKind::WorkspaceBin`] (`None` = absent).
pub(crate) fn digest_workspace_bin(bin_digest: Option<[u8; 32]>) -> ReadDigest {
    let mut h = Hasher::new(READ_WORKSPACE_BIN_DOMAIN);
    match bin_digest {
        Some(digest) => {
            h.update(&[1]);
            h.update(&digest);
        }
        None => {
            h.update(&[0]);
        }
    }
    ReadDigest(h.finish().0)
}

/// Sans-IO seam answering checkout-relative / logical reads with deterministic [`ReadDigest`]s
/// (rules 14, 75: no ambient filesystem or environment reads).
pub(crate) trait ReadSource {
    fn eval(&self, kind: ReadKind, target: &str) -> Option<ReadDigest>;
}

/// Default read source when no checkout directory / environment capability was attached.
pub(crate) struct EmptyReadSource;

impl ReadSource for EmptyReadSource {
    fn eval(&self, _kind: ReadKind, _target: &str) -> Option<ReadDigest> {
        None
    }
}

pub(crate) static EMPTY_READ_SOURCE: EmptyReadSource = EmptyReadSource;

/// Production [`ReadSource`] backed by the command's checkout [`bstd::fs::Dir`],
/// [`bstd::env::Env`], and workspace binary digests (never reads mtime/inode).
#[cfg_attr(not(test), allow(dead_code, reason = "wired when checkout Dir and Env are passed into OpenOpts"))]
pub(crate) struct FsEnvReadSource<'a> {
    pub(crate) cx: &'a bstd::Cx,
    pub(crate) checkout: Option<&'a bstd::fs::Dir<bstd::fs::ReadWrite>>,
    pub(crate) env: Option<&'a bstd::env::Env>,
    pub(crate) env_secret: &'a crate::store::env_secret::EnvSecret,
    pub(crate) bins: &'a [(&'a str, [u8; 32])],
    pub(crate) frame: &'a bstd::mem::Frame,
    pub(crate) alloc: Alloc<'a>,
}

impl ReadSource for FsEnvReadSource<'_> {
    fn eval(&self, kind: ReadKind, target: &str) -> Option<ReadDigest> {
        match kind {
            ReadKind::FileBytes => {
                if !is_valid_checkout_rel_path(target) || target.is_empty() {
                    return None;
                }
                let dir = self.checkout?;
                let path = bstd::path::Path::new(target).ok()?;
                let mut bytes = bstd::mem::Bytes::new_in(self.frame, "blaze test read file bytes");
                match dir.read_all(self.cx, &path, &mut bytes) {
                    Ok(_) => Some(digest_file_bytes(Some(bytes.as_slice()))),
                    Err(err) if err.kind == bstd::fs::FsKind::NotFound => Some(digest_file_bytes(None)),
                    Err(_) => None,
                }
            }
            ReadKind::FileStat => {
                if !is_valid_checkout_rel_path(target) {
                    return None;
                }
                let dir = self.checkout?;
                if target.is_empty() {
                    return Some(digest_file_stat(Some((StatKind::Dir, 0, true))));
                }
                let path = bstd::path::Path::new(target).ok()?;
                let looks = dir.looks(self.cx, [&path]).ok()?;
                let look = looks.get(0)?;
                let stat = match look.kind {
                    bstd::fs::EntryKind::Gone => None,
                    bstd::fs::EntryKind::File => Some((StatKind::File, look.len, looks.executable(0))),
                    bstd::fs::EntryKind::Dir => Some((StatKind::Dir, look.len, looks.executable(0))),
                    bstd::fs::EntryKind::Link => Some((StatKind::Symlink, look.len, looks.executable(0))),
                    bstd::fs::EntryKind::Other => Some((StatKind::Other, look.len, looks.executable(0))),
                    bstd::fs::EntryKind::Unknown => return None,
                };
                Some(digest_file_stat(stat))
            }
            ReadKind::DirListing => {
                if !is_valid_checkout_rel_path(target) {
                    return None;
                }
                let dir = self.checkout?;
                let entries = if target.is_empty() {
                    match dir.own_entries(self.cx) {
                        Ok(entries) => Some(entries),
                        Err(err) if err.kind == bstd::fs::FsKind::NotFound => None,
                        Err(_) => return None,
                    }
                } else {
                    let path = bstd::path::Path::new(target).ok()?;
                    match dir.entries(self.cx, &path) {
                        Ok(entries) => entries,
                        Err(err) if err.kind == bstd::fs::FsKind::NotFound => None,
                        Err(_) => return None,
                    }
                };
                match entries {
                    Some(entries) => {
                        let mut names: Scratch<'_, &str> = with alloc = self.alloc { Scratch::with_capacity(entries.len()) };
                        for i in 0..entries.len() {
                            with alloc = self.alloc { names.push(entries.name(i)); }
                        }
                        Some(digest_dir_listing(Some(names.as_slice()), self.alloc))
                    }
                    None => Some(digest_dir_listing(None, self.alloc)),
                }
            }
            ReadKind::EnvVar => {
                let env = self.env?;
                let var = bstd::env::VarName::new(target).ok()?;
                let val = env.get(&var).ok()?;
                Some(digest_env_var(self.env_secret, val))
            }
            ReadKind::WorkspaceBin => {
                let found = self.bins.iter().find(|(name, _)| *name == target).map(|(_, d)| *d);
                Some(digest_workspace_bin(found))
            }
        }
    }
}

/// Exact cause behind a static purity rejection from [`check_record_purity_detail`] or
/// [`check_datum_purity_detail`]. Zero-allocation in the pure fast path; formatted once per
/// impure function or datum so `not kept` lines always name the exact offending symbol or instruction.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum PurityDetail<'a> {
    Symbol(&'a str),
    WeakOutside(&'a str),
    UnnamedOutside,
    Svc,
    Mrs(u32),
    Malformed,
}

/// Formats a [`PurityDetail`] into an owned display string for `not kept` diagnostics.
pub(crate) fn format_purity_detail(detail: PurityDetail<'_>, alloc: Alloc<'static>) -> Covariant<'static, String> {
    with alloc = alloc {
        let mut out = Covariant::new(String::new(), alloc);
        match detail {
            PurityDetail::Symbol(name) => out.push_str(name),
            PurityDetail::WeakOutside(name) => {
                blaze_own::text::format_into(&mut out, format_args!("weak extern `{name}`"));
            }
            PurityDetail::UnnamedOutside => out.push_str("unnamed foreign symbol"),
            PurityDetail::Svc => out.push_str("aarch64 svc"),
            PurityDetail::Mrs(sysreg) => {
                blaze_own::text::format_into(&mut out, format_args!("aarch64 mrs(0x{sysreg:08x})"));
            }
            PurityDetail::Malformed => out.push_str("malformed record"),
        }
        out
    }
}

/// Narrow static purity grant for specific pinned-toolchain `std` items whose C targets are
/// provably deterministic/isolated in `blaze test` ONLY at those exact `std` items (rule 21).
///
/// Never granted to user crates or arbitrary `std` items:
/// - [`StdPurityGrant::StdEnvEnviron`] (`std::sys::env::unix::environ` in the pinned toolchain):
///   permits `_NSGetEnviron` (macOS) / `environ` (Linux). Its private `std` callers without other
///   taints are `std::sys::provider::given` (`__BLAZE_PROVIDER`, seeded from the test key) and
///   `std::sys::provider::caps` (`__BLAZE_GRANTS`, covered by `TestId`). `std::env::vars()` calls
///   `walked()` (`WeakOutside("__blaze_environ_walked") -> Untraced`), `std::env::var()` calls
///   `getenv` (`Foreign`), and process spawns call `posix_spawn`/`fork` (`Foreign`).
/// - [`StdPurityGrant::StdFdWrite`] (`std::sys::fd::unix::FileDesc::{write, write_vectored}` in
///   the pinned toolchain): permits `write` / `writev`. Opening any file, socket, or pipe already
///   enters `open`/`openat`/`socket`/`pipe` (`Foreign`/`Network`), so a pure test reaches
///   `FileDesc::write` only via `Stdout`/`Stderr` (`println!`/`eprintln!`/`dbg!`), writing solely
///   to its own captured test pipes.
/// - [`StdPurityGrant::StdLinuxTlsDtor`] (`std::sys::thread_local::destructors::linux_like::register`
///   in the pinned toolchain): permits weak extern `__cxa_thread_atexit_impl`. Linux `std` links
///   `__cxa_thread_atexit_impl` weakly solely to register thread-local destructors with glibc
///   (falling back to `super::list::register` on older glibc) and never exposes host libc
///   presence to user code.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum StdPurityGrant {
    None,
    StdEnvEnviron,
    StdFdWrite,
    StdLinuxTlsDtor,
}

impl StdPurityGrant {
    fn permits(self, symbol: &str) -> bool {
        match self {
            StdPurityGrant::None | StdPurityGrant::StdLinuxTlsDtor => false,
            StdPurityGrant::StdEnvEnviron => matches!(symbol, "_NSGetEnviron" | "environ"),
            StdPurityGrant::StdFdWrite => matches!(symbol, "write" | "writev"),
        }
    }

    // The x86 emitter records effects as weak targets without relocations or words.
    // Classify them from the complete target table, independent of the host ISA.
    fn check_weak<'a>(self, symbol: Option<&'a str>) -> Result<(), (NotKept, PurityDetail<'a>)> {
        let Some(name) = symbol else {
            return Err((NotKept::Untraced, PurityDetail::UnnamedOutside));
        };
        let why = match name {
            "__blaze_x86_64_rdtsc" | "__blaze_x86_64_rdtscp" => NotKept::Clock,
            "__blaze_x86_64_rdrand" | "__blaze_x86_64_rdseed" | "__blaze_x86_64_syscall"
            | "__blaze_x86_64_xgetbv" | "__blaze_x86_64_impure_asm" => NotKept::Foreign,
            "__cxa_thread_atexit_impl" if self == Self::StdLinuxTlsDtor => return Ok(()),
            // The launcher and ELF/Mach-O linkers always synthesize a non-null
            // image identity, including for std's weak TLS destructor reference.
            "__dso_handle" => return Ok(()),
            // Even allowlisted weak symbols expose host libc presence.
            _ => NotKept::Untraced,
        };
        Err((why, PurityDetail::WeakOutside(name)))
    }
}

mod a64;
mod x86;

/// The two host facts included in test identity. No other selector, including values
/// forwarded by a generic libc wrapper, is covered by that identity.
fn is_pure_sysconf_record(view: &RecordView<'_>, target: usize) -> bool {
    #[cfg(any(target_os = "macos", target_os = "linux"))]
    {
        use blaze_sys::posix::thread::{_SC_NPROCESSORS_ONLN, _SC_PAGESIZE};
        proves_calls(view, target, |[selector, ..]| {
            matches!(selector.and_then(|n| i32::try_from(n).ok()), Some(_SC_PAGESIZE | _SC_NPROCESSORS_ONLN))
        })
    }
    #[cfg(not(any(target_os = "macos", target_os = "linux")))]
    {
        let _ = (view, target);
        false
    }
}

fn is_pure_anon_mmap_record(view: &RecordView<'_>, target: usize) -> bool {
    // fd is a C int (a write to W4/R8D zero-extends), offset is a full off_t.
    cfg!(any(target_os = "macos", target_os = "linux"))
        && proves_calls(view, target, |[_, fd, offset]| {
            matches!(fd, Some(0xffff_ffff | u64::MAX)) && offset == Some(0)
        })
}

/// Prove *every* use is a call with the required arguments. Record validation already
/// checks relocation ordering, field bounds, non-overlap and outside-symbol addends.
/// Reject address-taken local labels and mutable text slots before decoding instructions.
fn proves_calls(view: &RecordView<'_>, target: usize, check: impl Fn([Option<u64>; 3]) -> bool) -> bool {
    use blaze_code::record::{OWN_CODE, PositionPart};
    let Ok(target) = u32::try_from(target) else { return false };
    if (0..view.words()).any(|i| {
        let word = view.word(i);
        word.target == target || word.target == OWN_CODE
    }) || (0..view.position_slots()).any(|i| view.position_slot(i).part == PositionPart::Code)
        || (0..view.relocs()).any(|i| view.reloc(i).target == OWN_CODE)
    {
        return false;
    }
    // Each proof scans all local edges, including those after the call. Bound
    // rescans even on a record with thousands of calls to one libc routine.
    const MAX_PROOFS: usize = 16;
    let mut proofs = 0;
    let mut next = 0;
    for i in 0..view.relocs() {
        let r = view.reloc(i);
        if r.target != target {
            continue;
        }
        if r.in_relro {
            return false;
        }
        if i < next {
            continue;
        }
        let Ok(at) = usize::try_from(r.at) else { return false };
        proofs += 1;
        if proofs > MAX_PROOFS {
            return false;
        }
        match r.kind {
            RelocKind::Pc32 | RelocKind::GotPc32 if view.is_x86_64() => {
                if x86::proves_call(view, at, r.kind == RelocKind::GotPc32, &check).is_none() {
                    return false;
                }
            }
            RelocKind::Branch26 | RelocKind::GotPage21 if !view.is_x86_64() => {
                let Some(last) = a64::proves_call(view, i, &check) else {
                    return false;
                };
                next = last + 1;
            }
            RelocKind::Page21 | RelocKind::PageOff12 { .. } | RelocKind::Abs64 | RelocKind::GotPageOff12
            | RelocKind::Pc32 | RelocKind::GotPc32 | RelocKind::Branch26 | RelocKind::GotPage21 => return false,
        };
    }
    proofs != 0
}

/// Checks whether a compiled `CodeRecord`'s machine code and external C targets are provably pure
/// (no wall clock, filesystem, environment, randomness, network, threads, process spawn, or
/// unknown foreign calls), honoring an optional pinned-toolchain [`StdPurityGrant`]. Any impure or
/// unknown target returns the specific [`NotKept`] reason together with its exact [`PurityDetail`].
pub(crate) fn check_record_purity_with_grant<'a>(
    bytes: &'a [u8],
    grant: StdPurityGrant,
) -> Result<(), (NotKept, PurityDetail<'a>)> {
    let Ok(view) = read_record(bytes) else {
        return Err((NotKept::Untraced, PurityDetail::Malformed));
    };
    for i in 0..view.targets() {
        let target = view.target(i);
        match target.space {
            Space::WeakOutside => grant.check_weak(view.name(target.symbol))?,
            Space::Outside => {
                let Some(name) = view.name(target.symbol) else {
                    return Err((NotKept::Foreign, PurityDetail::UnnamedOutside));
                };
                if !grant.permits(name)
                    && !(name == "sysconf" && is_pure_sysconf_record(&view, i))
                    && !(name == "mmap" && is_pure_anon_mmap_record(&view, i))
                {
                    classify_outside_symbol(name).map_err(|why| (why, PurityDetail::Symbol(name)))?;
                }
            }
            Space::Func | Space::Static | Space::Vtable | Space::Tls => {}
        }
    }
    // Check 4-byte-aligned AArch64 instruction words for raw `svc` syscalls or impure `mrs`
    // system-register reads. Trailing read-only literal data at the end of `view.code()` need not
    // be 4-byte-length-aligned, so `chunks_exact(4)` covers every executable instruction word.
    if !view.is_x86_64() {
        for chunk in view.code().chunks_exact(4) {
            let inst = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
            // `svc #imm`: bits [31:21] == 0b11010100000, bits [4:0] == 0b00001
            if (inst & 0xFFE0_001F) == 0xD400_0001 {
                return Err((NotKept::Foreign, PurityDetail::Svc));
            }
            // `mrs Xt, sysreg`: bits [31:20] == 0xD53
            if (inst & 0xFFF0_0000) == 0xD530_0000 {
                let sysreg = inst & 0xFFFF_FFE0;
                match sysreg {
                    // Thread pointers (`tpidr_el0` on Linux, `tpidrro_el0` on macOS) and arithmetic/FP flags.
                    0xD53B_D040 | 0xD53B_D060 | 0xD53B_4200 | 0xD53B_4400 | 0xD53B_4420 => {}
                    // Architectural timers (`cntfrq_el0`, `cntpct_el0`, `cntvct_el0`, `cntpctss_el0`, `cntvctss_el0`).
                    0xD53B_E000 | 0xD53B_E020 | 0xD53B_E040 | 0xD53B_E0A0 | 0xD53B_E0C0 => {
                        return Err((NotKept::Clock, PurityDetail::Mrs(sysreg)));
                    }
                    _ => return Err((NotKept::Foreign, PurityDetail::Mrs(sysreg))),
                }
            }
        }
    }
    Ok(())
}

/// Checks whether a compiled `CodeRecord`'s machine code and external C targets are provably pure
/// without any pinned-toolchain `std` grant.
pub(crate) fn check_record_purity_detail<'a>(bytes: &'a [u8]) -> Result<(), (NotKept, PurityDetail<'a>)> {
    check_record_purity_with_grant(bytes, StdPurityGrant::None)
}

/// Checks whether a compiled `CodeRecord`'s machine code and external C targets are provably pure.
#[cfg(test)]
pub(crate) fn check_record_purity(bytes: &[u8]) -> Result<(), NotKept> {
    check_record_purity_detail(bytes).map_err(|(why, _)| why)
}

/// Checks whether a static, thread-local, or vtable [`DatumView`] references only provably pure
/// external C symbols (no function pointers to foreign C code or addresses of foreign C globals),
/// returning the exact [`PurityDetail`] on rejection.
pub(crate) fn check_datum_purity_detail<'a>(bytes: &'a [u8]) -> Result<(), (NotKept, PurityDetail<'a>)> {
    let Ok(view) = DatumView::read(bytes) else {
        return Err((NotKept::Untraced, PurityDetail::Malformed));
    };
    for i in 0..view.targets() {
        let target = view.target(i);
        match target.space {
            Space::WeakOutside => StdPurityGrant::None.check_weak(view.name(target.symbol))?,
            Space::Outside => {
                let Some(name) = view.name(target.symbol) else {
                    return Err((NotKept::Foreign, PurityDetail::UnnamedOutside));
                };
                if let Err(why) = classify_outside_symbol(name) {
                    return Err((why, PurityDetail::Symbol(name)));
                }
            }
            Space::Func | Space::Static | Space::Vtable | Space::Tls => {}
        }
    }
    Ok(())
}

/// Checks whether a static, thread-local, or vtable [`DatumView`] references only provably pure
/// external C symbols.
#[cfg(test)]
pub(crate) fn check_datum_purity(bytes: &[u8]) -> Result<(), NotKept> {
    check_datum_purity_detail(bytes).map_err(|(why, _)| why)
}

/// Lexicographically sorted allowlist of provably pure external C/runtime symbols:
/// safepoint poll page, strictly monotonic process-relative clocks (`Instant::now()`, D81),
/// memory/allocator, IEEE-754 math, compiler-rt builtins, single-process sync/TLS/scheduling,
/// and unwind hooks.
/// Note: `write`/`writev`/`fstat`/`isatty`/`mmap`/`sysconf` are intentionally NOT listed
/// because they can target arbitrary fds or observe host state without dynamic interception.
static PURE_OUTSIDE_SYMBOLS: &[&str] = &[
    "_Unwind_Backtrace",
    "_Unwind_DeleteException",
    "_Unwind_GetCFA",
    "_Unwind_GetDataRelBase",
    "_Unwind_GetIP",
    "_Unwind_GetIPInfo",
    "_Unwind_GetLanguageSpecificData",
    "_Unwind_GetRegionStart",
    "_Unwind_GetTextRelBase",
    "_Unwind_RaiseException",
    "_Unwind_Resume",
    "_Unwind_SetGR",
    "_Unwind_SetIP",
    "___chkstk_darwin",
    "__addtf3",
    "__ashlti3",
    "__ashrti3",
    "__assert_fail",
    "__assert_rtn",
    "__bswapdi2",
    "__bswapsi2",
    "__bzero",
    "__chkstk",
    "__clzdi2",
    "__clzsi2",
    "__clzti2",
    "__ctzdi2",
    "__ctzsi2",
    "__ctzti2",
    "__cxa_thread_atexit_impl",
    "__divmodti4",
    "__divtf3",
    "__divti3",
    "__dso_handle",
    "__eqtf2",
    "__errno_location",
    "__error",
    "__extenddftf2",
    "__extendhfsf2",
    "__extendsftf2",
    "__fixdfti",
    "__fixsfti",
    "__fixtfdi",
    "__fixtfsi",
    "__fixtfti",
    "__fixunsdfti",
    "__fixunssfti",
    "__fixunstfdi",
    "__fixunstfsi",
    "__fixunstfti",
    "__floatditf",
    "__floatsitf",
    "__floattidf",
    "__floattisf",
    "__floattitf",
    "__floatunditf",
    "__floatunsitf",
    "__floatuntidf",
    "__floatuntisf",
    "__floatuntitf",
    "__getf2",
    "__gnu_f2h_ieee",
    "__gnu_h2f_ieee",
    "__gttf2",
    "__letf2",
    "__lshrti3",
    "__lttf2",
    "__memcpy_chk",
    "__memmove_chk",
    "__memset_chk",
    "__modti3",
    "__mulodi4",
    "__mulosi4",
    "__muloti4",
    "__multf3",
    "__multi3",
    "__netf2",
    "__popcountdi2",
    "__popcountsi2",
    "__popcountti2",
    "__powidf2",
    "__powisf2",
    "__powitf2",
    "__rust_probestack",
    "__sincos_stret",
    "__sincosf_stret",
    "__subtf3",
    "__truncdfhf2",
    "__truncsfhf2",
    "__trunctfdf2",
    "__trunctfsf2",
    "__udivmodti4",
    "__udivti3",
    "__umodti3",
    "__unordtf2",
    "__xpg_strerror_r",
    "_exit",
    "_tlv_atexit",
    "_tlv_bootstrap",
    "abort",
    "acos",
    "acosf",
    "acosh",
    "acoshf",
    "aligned_alloc",
    "asin",
    "asinf",
    "asinh",
    "asinhf",
    "atan",
    "atan2",
    "atan2f",
    "atanf",
    "atanh",
    "atanhf",
    "bcmp",
    "blaze_poll_page",
    "bzero",
    "calloc",
    "cbrt",
    "cbrtf",
    "ceil",
    "ceilf",
    "copysign",
    "copysignf",
    "cos",
    "cosf",
    "cosh",
    "coshf",
    "dispatch_release",
    "dispatch_semaphore_create",
    "dispatch_semaphore_signal",
    "dispatch_semaphore_wait",
    "erf",
    "erfc",
    "erfcf",
    "erff",
    "exit",
    "exp",
    "exp2",
    "exp2f",
    "expf",
    "expm1",
    "expm1f",
    "fabs",
    "fabsf",
    "fdim",
    "fdimf",
    "floor",
    "floorf",
    "fma",
    "fmaf",
    "fmax",
    "fmaxf",
    "fmin",
    "fminf",
    "fmod",
    "fmodf",
    "free",
    "frexp",
    "frexpf",
    "gai_strerror",
    "hypot",
    "hypotf",
    "ilogb",
    "ilogbf",
    "ldexp",
    "ldexpf",
    "lgamma",
    "lgamma_r",
    "lgammaf",
    "lgammaf_r",
    "log",
    "log10",
    "log10f",
    "log1p",
    "log1pf",
    "log2",
    "log2f",
    "logb",
    "logbf",
    "logf",
    "mach_absolute_time",
    "mach_approximate_time",
    "mach_continuous_time",
    "mach_error_string",
    "mach_timebase_info",
    "madvise",
    "malloc",
    "malloc_good_size",
    "malloc_size",
    "malloc_usable_size",
    "memalign",
    "memchr",
    "memcmp",
    "memcpy",
    "memmem",
    "memmove",
    "memrchr",
    "memset",
    "memset_pattern16",
    "memset_pattern4",
    "memset_pattern8",
    "modf",
    "modff",
    "munmap",
    "nearbyint",
    "nearbyintf",
    "nextafter",
    "nextafterf",
    "os_sync_wait_on_address",
    "os_sync_wake_by_address_all",
    "os_sync_wake_by_address_any",
    "os_unfair_lock_assert_not_owner",
    "os_unfair_lock_assert_owner",
    "os_unfair_lock_lock",
    "os_unfair_lock_trylock",
    "os_unfair_lock_unlock",
    "posix_memalign",
    "pow",
    "powf",
    "pthread_attr_destroy",
    "pthread_attr_getguardsize",
    "pthread_attr_getstack",
    "pthread_attr_init",
    "pthread_attr_setstacksize",
    "pthread_cond_broadcast",
    "pthread_cond_destroy",
    "pthread_cond_init",
    "pthread_cond_signal",
    "pthread_cond_wait",
    "pthread_condattr_destroy",
    "pthread_condattr_init",
    "pthread_equal",
    "pthread_get_stackaddr_np",
    "pthread_get_stacksize_np",
    "pthread_getattr_np",
    "pthread_getspecific",
    "pthread_key_create",
    "pthread_key_delete",
    "pthread_mutex_destroy",
    "pthread_mutex_init",
    "pthread_mutex_lock",
    "pthread_mutex_trylock",
    "pthread_mutex_unlock",
    "pthread_mutexattr_destroy",
    "pthread_mutexattr_gettype",
    "pthread_mutexattr_init",
    "pthread_mutexattr_settype",
    "pthread_once",
    "pthread_rwlock_destroy",
    "pthread_rwlock_init",
    "pthread_rwlock_rdlock",
    "pthread_rwlock_unlock",
    "pthread_rwlock_wrlock",
    "pthread_rwlockattr_destroy",
    "pthread_rwlockattr_init",
    "pthread_self",
    "pthread_setspecific",
    "pthread_yield_np",
    "realloc",
    "reallocf",
    "remainder",
    "remainderf",
    "remquo",
    "remquof",
    "rint",
    "rintf",
    "round",
    "roundeven",
    "roundevenf",
    "roundf",
    "scalbln",
    "scalblnf",
    "scalbn",
    "scalbnf",
    "sched_yield",
    "sigaddset",
    "sigemptyset",
    "sin",
    "sincos",
    "sincosf",
    "sinf",
    "sinh",
    "sinhf",
    "sqrt",
    "sqrtf",
    "strchr",
    "strcmp",
    "strerror_r",
    "strlen",
    "strncmp",
    "strnlen",
    "strrchr",
    "strstr",
    "tan",
    "tanf",
    "tanh",
    "tanhf",
    "tgamma",
    "tgammaf",
    "trunc",
    "truncf",
    "valloc",
];

pub(crate) fn classify_outside_symbol(raw: &str) -> Result<(), NotKept> {
    if PURE_OUTSIDE_SYMBOLS.binary_search(&raw).is_ok() {
        return Ok(());
    }
    match raw {
        // Wall-clock reads, ambiguous clock-id reads, and sleeps.
        // Note: `clock_gettime` and `clock_gettime_nsec_np` accept `CLOCK_REALTIME` (wall clock)
        // as well as monotonic clocks; because this static checker does not inspect the `clk_id`
        // argument, they stay `NotKept::Clock` (rule 21). Strictly monotonic symbols
        // (`mach_absolute_time`, `mach_continuous_time`, `mach_approximate_time`,
        // `mach_timebase_info`) are classified `Ok(())` in `PURE_OUTSIDE_SYMBOLS` above,
        // matching `blaze-run/src/oscall.rs` (`Kind::ClockMonotonic => Rule::Own`, D81).
        "clock_gettime"
        | "gettimeofday"
        | "time"
        | "clock_gettime_nsec_np"
        | "nanosleep"
        | "clock_nanosleep"
        | "mach_wait_until"
        | "usleep"
        | "sleep"
        | "dispatch_time" => Err(NotKept::Clock),

        // Thread spawning.
        "pthread_create" | "pthread_spawn" => Err(NotKept::Threads),

        // Networking.
        "socket"
        | "socketpair"
        | "connect"
        | "bind"
        | "listen"
        | "accept"
        | "accept4"
        | "sendto"
        | "recvfrom"
        | "send"
        | "recv"
        | "sendmsg"
        | "recvmsg"
        | "getaddrinfo" => Err(NotKept::Network),

        _ => Err(NotKept::Foreign),
    }
}

/// Crate fact persisted in `SuiteState`: `(crate_prefix, fact, digest)`.
type CrateFactRow = ([u8; 8], [u8; 32], [u8; 32]);

/// One checkout-relative or logical outside read recorded during a test run, handed from
/// `test_drive` to [`TestCache::record_reads`].
pub(crate) struct RecordedRead<'a> {
    pub kind: ReadKind,
    pub target: Covariant<'a, String>,
}

struct ReadEntry<'a> {
    name: ReadName,
    kind: ReadKind,
    target: Covariant<'a, String>,
    now_digest: Option<ReadDigest>,
}

/// Reverse CSR index (`ItemKey -> [fn_idx]`) persisted inside `BZTS` v4 so `TestCache::open_with`
/// re-hashes ONLY functions touched by `changed_items` (`O(edited_items)`).
struct ItemToFnsCsr<'a> {
    item_keys: Scratch<'a, ItemKey>,
    offsets: Scratch<'a, u32>,
    fn_indices: Scratch<'a, u32>,
}

impl<'a> ItemToFnsCsr<'a> {
    fn lookup(&self, item: ItemKey) -> &[u32] {
        let Ok(pos) = self.item_keys.binary_search(&item) else {
            return &[];
        };
        let Some(start) = self.offsets.get(pos).and_then(|&v| usize::try_from(v).ok()) else {
            return &[];
        };
        let Some(end) = self.offsets.get(pos + 1).and_then(|&v| usize::try_from(v).ok()) else {
            return &[];
        };
        self.fn_indices.get(start..end).unwrap_or(&[])
    }
}

/// Options for [`TestCache::open_with`]: per-checkout head isolation, `O(edited_items)` changed
/// item set, and sans-IO [`ReadSource`] for answering `Ask::Read`.
#[derive(Clone, Copy)]
pub(crate) struct OpenOpts<'r, 'c> {
    pub(crate) checkout: CheckoutHash,
    pub(crate) changed_items: Option<&'c dyn Fn([u8; 32]) -> Option<&'c [ItemKey]>>,
    pub(crate) reads: &'r dyn ReadSource,
    #[cfg(test)]
    pub(crate) plant: TestCachePlant,
}

impl Default for OpenOpts<'static, 'static> {
    fn default() -> Self {
        Self {
            checkout: CheckoutHash::DEFAULT,
            changed_items: None,
            reads: &EMPTY_READ_SOURCE,
            #[cfg(test)]
            plant: TestCachePlant::None,
        }
    }
}

/// Planted bugs for DST/unit controls (rule 23 & 43); never active outside `#[cfg(test)]`.
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub(crate) enum TestCachePlant {
    #[default]
    None,
    /// Omits `(ReadName, ReadDigest)` from `compute_address` so fixture/env edits collide with
    /// stale `BZTR` passes.
    IgnoreReadDigest,
    /// Skips querying the `item_to_fns` CSR for `changed_items` in `TestCache::open_with`.
    SkipChangedItemIndex,
    /// Substitutes empty `grants_digest(None)` for `spec.grants_digest` in `suite_id`/`test_id`
    /// so `--grant` changes collide with stale passes from another grant set.
    IgnoreGrantsDigest,
}

const FN_FLAG_CLOSED: u8 = 1 << 0;
const FN_FLAG_INDEXED_IN_CSR: u8 = 1 << 1;

struct FnEntry<'a> {
    symbol: FnName,
    old_key: [u8; 32],
    now_key: Option<[u8; 32]>,
    tabled: ItemKey,
    name: Scratch<'a, u8>,
    /// True iff `tabled` and every item referenced in `name` belong exclusively to `Toolchain` or
    /// `Dependency` crates (zero `Workspace` items), allowing `TestCache::open` to skip re-hashing
    /// when all recorded `closed_crates` facts and `tools_digest` are unchanged.
    closed: bool,
    /// True iff every `ItemKey` of this non-closed entry was indexed in `BZTS` v4's `item_to_fns`
    /// CSR; false forces conservative re-hashing even under `changed_items`.
    indexed_in_csr: bool,
}

struct SuiteSlot<'a, 'm> {
    id: ContentId,
    suite_cert: [u8; 32],
    closed_crates_digest: [u8; 32],
    /// Validated once over the store loan. A cold suite has no rows.
    head: Head<'m>,
    /// Persisted postings key from the previously committed `SuiteState`, reused on head-only
    /// incremental commits when postings did not change.
    loaded_postings_key: Option<CasKey>,
    /// Existing pinned keys loaded for this suite (ptr, state, head, postings, results) so a
    /// verified-only commit preserves them under the per-checkout suite root.
    loaded_root_keys: Scratch<'a, CasKey>,
    fns: Scratch<'a, FnEntry<'a>>,
    fn_index: Map<[u8; 32], usize, BuildKeyHasher, Alloc<'a>>,
    /// Persisted and newly recorded checkout-relative / logical reads (`ReadCatalog`).
    reads: Scratch<'a, ReadEntry<'a>>,
    read_index: Map<[u8; 32], usize, BuildKeyHasher, Alloc<'a>>,
    /// Historical result keys loaded from previous `SuiteState` (oldest..newest).
    result_keys: Scratch<'a, CasKey>,
    /// Result keys newly filed during this command invocation.
    new_result_keys: Scratch<'a, CasKey>,
    new_head: Option<(CasKey, Scratch<'a, u8>)>,
    new_postings: Option<CasKey>,
    dirty: bool,
    /// Existing persisted `(verified_ptr, verified_state)` keys if already in CAS for today's
    /// closed or full suite digest.
    loaded_verified_keys: Option<(CasKey, CasKey)>,
    /// Code pointer & content keys referenced by `loaded_verified_keys` so a commit that updates
    /// `SuiteState` or `extra_code_keys` without rewriting `BZTV` still keeps all previously
    /// verified code records pinned.
    loaded_verified_code_keys: Scratch<'a, CasKey>,
    /// Newly verified `(closed_pairs, workspace_pairs)` to persist under today's
    /// `(suite_cert, closed_crates_digest)` on [`TestCache::commit`].
    verified_to_save: Option<(Scratch<'a, ([u8; 32], [u8; 32])>, Scratch<'a, ([u8; 32], [u8; 32])>)>,
    /// Non-toolchain CAS keys reached or written via `HomeCodeStore` during this command
    /// (captures special non-pointer entries like `getter`/`ender`/personality/datums alongside
    /// verified `(code_key, content_key)` pairs).
    extra_code_keys: Scratch<'a, CasKey>,
}

impl SuiteSlot<'_, '_> {
    /// No cache read or write may be issued for an omitted suite.
    fn active(slots: &mut [Option<Self>], suite: SuiteId) -> Result<&mut Self, DriveError> {
        usize::try_from(suite.0).ok().and_then(|idx| slots.get_mut(idx))
            .and_then(Option::as_mut).ok_or_else(|| DriveError::NoSuite { suite })
    }
}

/// CAS-backed incremental cache for all suites in one `blaze test` invocation.
pub(crate) struct TestCache<'a, 'm, D: Driver> {
    lent: &'m Lent<D, StoreAlloc>,
    checkout: CheckoutHash,
    cert: [u8; 32],
    tools_digest: [u8; 32],
    toolchain: Option<blaze_toolchain::ToolchainId>,
    toolchain_code_keys: Scratch<'a, CasKey>,
    /// Preserve the inventory's SuiteId numbering without opening filtered suites.
    suites: Scratch<'a, Option<SuiteSlot<'a, 'm>>>,
    /// Sorted `(TestId, SuiteId)` mapping for resolving the owning suite when the shared
    /// inventory pool (`SuiteId(u32::MAX)`) calls `Answers::answer`.
    owners: Scratch<'a, (TestId, SuiteId)>,
    read_source: &'a dyn ReadSource,
    rehashed_fns: usize,
    #[cfg(test)]
    plant: TestCachePlant,
    alloc: Alloc<'a>,
}

impl<'a, 'm, D: Driver> TestCache<'a, 'm, D> {
    /// Opens previously persisted heads, postings, and entered-function identity maps for each
    /// suite with default [`OpenOpts`].
    pub(crate) fn open(
        lent: &'m Lent<D, StoreAlloc>,
        suite_specs: &[crate::test_drive::SuiteSpec<'_>],
        ids: &RunIds<'_>,
        certificate: &crate::start_list::Certificate,
        tools_digest: [u8; 32],
        alloc: Alloc<'a>,
    ) -> Result<(TestCache<'a, 'm, D>, Scratch<'a, Head<'m>>, Scratch<'a, Postings<'m>>, Scratch<'a, Ask>), DriveError> {
        Self::open_with(lent, suite_specs, ids, certificate, tools_digest, OpenOpts::default(), alloc)
    }

    /// Opens previously persisted heads, postings, read catalogs, and `item_to_fns` CSR maps for
    /// each suite under `opts.checkout`, evaluates `Head::moved_reads` against `opts.reads`, and
    /// computes moved functions in `O(edited_items)` whenever `opts.changed_items` is supplied.
    pub(crate) fn open_with(
        lent: &'m Lent<D, StoreAlloc>,
        suite_specs: &[crate::test_drive::SuiteSpec<'_>],
        ids: &RunIds<'_>,
        certificate: &crate::start_list::Certificate,
        tools_digest: [u8; 32],
        opts: OpenOpts<'a, '_>,
        alloc: Alloc<'a>,
    ) -> Result<(TestCache<'a, 'm, D>, Scratch<'a, Head<'m>>, Scratch<'a, Postings<'m>>, Scratch<'a, Ask>), DriveError> {
        let store_err = |e: LentError| DriveError::CacheStore { what: "reading test suite cache", why: CacheError::Store(e) };
        let cert = *certificate.bytes();
        let mut suites = with alloc = alloc { Scratch::with_capacity(suite_specs.len()) };
        let mut heads = with alloc = alloc { Scratch::with_capacity(suite_specs.len()) };
        let mut postings_list = with alloc = alloc { Scratch::with_capacity(suite_specs.len()) };
        let mut moved = with alloc = alloc { Scratch::new() };
        let mut rehashed_fns = 0usize;

        for spec in suite_specs {
            let Some(digests) = spec.digests else {
                with alloc = alloc {
                    suites.push(None);
                    heads.push(Head::EMPTY);
                    postings_list.push(Postings::EMPTY);
                }
                continue;
            };
            let unit = &spec.unit;
            let builder = &spec.builder;
            #[cfg(test)]
            let effective_grants = if opts.plant == TestCachePlant::IgnoreGrantsDigest {
                grants_digest(None)
            } else {
                spec.grants_digest
            };
            #[cfg(not(test))]
            let effective_grants = spec.grants_digest;
            let sid = suite_id(*unit, builder, effective_grants);
            let mut slot = SuiteSlot {
                id: sid,
                suite_cert: digests.suite_cert,
                closed_crates_digest: digests.closed_crates_digest,
                head: Head::EMPTY,
                loaded_postings_key: None,
                loaded_root_keys: with alloc = alloc { Scratch::new() },
                fns: with alloc = alloc { Scratch::new() },
                fn_index: Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc, capacity: None }),
                reads: with alloc = alloc { Scratch::new() },
                read_index: Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc, capacity: None }),
                result_keys: with alloc = alloc { Scratch::new() },
                new_result_keys: with alloc = alloc { Scratch::new() },
                new_head: None,
                new_postings: None,
                dirty: false,
                loaded_verified_keys: None,
                loaded_verified_code_keys: with alloc = alloc { Scratch::new() },
                verified_to_save: None,
                extra_code_keys: with alloc = alloc { Scratch::new() },
            };
            let mut postings = Postings::EMPTY;

            if let Some(loaded) = load_suite_state(lent, opts.checkout, sid, alloc).map_err(store_err)? {
                slot.head = loaded.head;
                postings = loaded.postings;
                slot.loaded_postings_key = Some(loaded.postings_key);
                with alloc = alloc {
                    slot.loaded_root_keys.push(loaded.ptr_key);
                    slot.loaded_root_keys.push(loaded.state_key);
                    slot.loaded_root_keys.push(loaded.head_key);
                    slot.loaded_root_keys.push(loaded.postings_key);
                    slot.loaded_root_keys.extend_from_slice(loaded.result_keys.as_slice());
                }
                slot.result_keys = loaded.result_keys;

                // Load persisted `ReadCatalog` and evaluate `Head::moved_reads` (even on `same_cert`,
                // so fixture file or env var edits without `.rs` changes still invalidate accurately;
                // zero work for pure suites whose `head.reads()` is empty).
                slot.reads = loaded.reads;
                for (at, entry) in slot.reads.iter().enumerate() {
                    slot.read_index.insert(entry.name.0, at);
                }
                for (rname, then) in slot.head.reads() {
                    let evaluated = slot.read_index.get(&rname.0).copied().and_then(|at| {
                        let entry = slot.reads.get_mut(at)?;
                        let now = opts.reads.eval(entry.kind, entry.target.as_str());
                        entry.now_digest = now;
                        now
                    });
                    if evaluated != Some(then) {
                        with alloc = alloc { moved.push(Ask::Read(rname)); }
                    }
                }

                // Fast path 1: exact Standing::root certificate OR per-suite closure `suite_cert`
                // and check tools digest match -> every crate, file, and body in this suite's
                // closure is identical (zero `instance_key` hashing and zero `BodyCheck` opens).
                let same_cert = loaded.tools_digest == tools_digest
                    && (loaded.cert == cert || loaded.suite_cert == digests.suite_cert);
                // Fast path 2: on edits inside this suite's closure, skip re-hashing pure
                // toolchain/dependency fns whose generic arguments touch no workspace crate
                // whenever their crate facts stand.
                let closed_ok = !same_cert
                    && loaded.tools_digest == tools_digest
                    && closed_crates_unchanged(loaded.closed_crates.as_slice(), ids);
                // Fast path 3 (`O(edited_items)`): when `changed_items` is supplied and all closed
                // and workspace crate-level facts stand, query `BZTS` v4's reverse `item_to_fns`
                // CSR to re-hash ONLY the `FnEntry`s referencing a changed `ItemKey`!
                let ws_crates_ok = closed_ok
                    && workspace_crates_unchanged(loaded.workspace_crates.as_slice(), ids);
                let mut csr_touched: Option<Scratch<'_, bool>> = None;
                if let Some(changed) = opts.changed_items.filter(|_| ws_crates_ok).and_then(|items| items(loaded.cert)) {
                    let mut touched: Scratch<'_, bool> = with alloc = alloc { Scratch::with_capacity(loaded.fns.len()) };
                    with alloc = alloc { touched.resize(loaded.fns.len(), false); }
                    #[cfg(test)]
                    let skip_csr = opts.plant == TestCachePlant::SkipChangedItemIndex;
                    #[cfg(not(test))]
                    let skip_csr = false;
                    if !skip_csr {
                        for &item in changed {
                            for &fn_idx in loaded.item_to_fns.lookup(item) {
                                if let Ok(idx) = usize::try_from(fn_idx) {
                                    if let Some(flag) = touched.get_mut(idx) {
                                        *flag = true;
                                    }
                                }
                            }
                        }
                    }
                    for (flag, f) in touched.iter_mut().zip(loaded.fns.iter()) {
                        if !f.closed && !f.indexed_in_csr {
                            *flag = true;
                        }
                    }
                    csr_touched = Some(touched);
                }

                slot.fns = loaded.fns;
                for (at, f) in slot.fns.iter_mut().enumerate() {
                    let skip_rehash = if same_cert || (closed_ok && f.closed) {
                        true
                    } else if let Some(touched) = csr_touched.as_ref() {
                        !touched.get(at).copied().unwrap_or(true)
                    } else {
                        false
                    };
                    if skip_rehash {
                        f.now_key = Some(f.old_key);
                    } else {
                        rehashed_fns = rehashed_fns.saturating_add(1);
                        let now = instance_key(
                            CodeSymbol(f.symbol.0),
                            f.tabled,
                            f.name.as_slice(),
                            ids,
                            builder,
                            &builder.producer,
                            alloc,
                        )
                        .map(|k| k.0.0);
                        f.now_key = now;
                        if now != Some(f.old_key) {
                            with alloc = alloc { moved.push(Ask::Fn(f.symbol)); }
                        }
                    }
                    slot.fn_index.insert(f.symbol.0, at);
                }
            }
            with alloc = alloc {
                heads.push(slot.head);
                suites.push(Some(slot));
                postings_list.push(postings);
            }
        }

        moved.sort_unstable();
        dedup_sorted(&mut moved);
        let toolchain = suite_specs.iter().find(|s| s.digests.is_some()).map(|s| s.builder.toolchain);
        Ok((
            TestCache {
                lent,
                checkout: opts.checkout,
                cert,
                tools_digest,
                toolchain,
                toolchain_code_keys: with alloc = alloc { Scratch::new() },
                suites,
                owners: with alloc = alloc { Scratch::new() },
                read_source: opts.reads,
                rehashed_fns,
                #[cfg(test)]
                plant: opts.plant,
                alloc,
            },
            heads,
            postings_list,
            moved,
        ))
    }

    pub(crate) fn suite_cert(&self, suite: SuiteId) -> Option<[u8; 32]> {
        Some(self.suites.get(usize::try_from(suite.0).ok()?)?.as_ref()?.suite_cert)
    }

    /// Number of `FnEntry`s whose `instance_key` was recomputed during [`Self::open_with`].
    #[cfg(test)]
    pub(crate) fn rehashed_fns(&self) -> usize {
        self.rehashed_fns
    }

    /// Registers the `(TestId, SuiteId)` ownership table for the shared inventory pool.
    pub(crate) fn set_owners(&mut self, asked: &[blaze_run::plan::Asked<'_>], owners: &[SuiteId]) {
        self.owners.clear();
        for (one, &suite) in asked.iter().zip(owners.iter()) {
            with alloc = self.alloc { self.owners.push((one.test, suite)); }
        }
        self.owners.sort_unstable_by_key(|&(id, _)| id);
    }

    fn resolve_suite(&self, suite: SuiteId, test: TestId) -> SuiteId {
        if suite.0 == u32::MAX {
            if let Ok(at) = self.owners.binary_search_by_key(&test, |&(id, _)| id) {
                return self.owners[at].1;
            }
        }
        suite
    }

    /// Loads previously verified `(instance_key, content_key)` pairs for `suite`:
    /// - Closed/toolchain entries load whenever `closed_crates_digest` stands (surviving workspace
    ///   edits so `std`/`core`/`alloc`/dep callees skip `verify_instance` in O(1)).
    /// - Workspace entries load only when the suite's full `suite_cert` also stands.
    /// Returns `(closed_loaded, workspace_loaded)`; `(0, 0)` only for a genuine miss
    /// ([`read_verified`]). A suite outside the cache, a store refusal and a malformed record are
    /// typed errors, never read as nothing verified.
    pub(crate) fn load_verified(
        &mut self,
        suite: SuiteId,
        into_closed: &mut Set<([u8; 32], [u8; 32]), FixedState, Alloc<'static>>,
        into_workspace: &mut Set<([u8; 32], [u8; 32]), FixedState, Alloc<'static>>,
    ) -> Result<(usize, usize), DriveError> {
        let slot = SuiteSlot::active(&mut self.suites, suite)?;
        let read = read_verified(self.lent, slot.id, slot.suite_cert, slot.closed_crates_digest, into_closed, into_workspace)
            .map_err(|why| DriveError::CacheStore { what: "reading a suite's verified cache", why })?;
        let Some(VerifiedRead { ptr_key, state_key, loaded }) = read else { return Ok((0, 0)) };
        slot.loaded_verified_keys = Some((ptr_key, state_key));
        slot.loaded_verified_code_keys.clear();
        with alloc = self.alloc {
            slot.loaded_verified_code_keys.reserve((into_closed.len() + into_workspace.len()) * 2);
            for &(ik, ck) in into_closed.iter().chain(into_workspace.iter()) {
                slot.loaded_verified_code_keys.push(CasKey(ContentId(ik)));
                slot.loaded_verified_code_keys.push(CasKey(ContentId(ck)));
            }
        }
        Ok(loaded)
    }

    /// Records CAS keys reached or written via `HomeCodeStore` for `suite` (program-class keys
    /// pinned under the suite's root, toolchain-class writes rooted under `tool.<toolchain_id>`).
    pub(crate) fn record_code_keys(
        &mut self,
        suite: SuiteId,
        reached: impl Iterator<Item = CasKey>,
        toolchain_made: impl Iterator<Item = CasKey>,
    ) {
        let Ok(idx) = usize::try_from(suite.0) else { return };
        let Some(Some(slot)) = self.suites.get_mut(idx) else { return };
        for key in reached {
            with alloc = self.alloc { slot.extra_code_keys.push(key); }
        }
        for key in toolchain_made {
            with alloc = self.alloc { self.toolchain_code_keys.push(key); }
        }
    }

    /// Schedules the full sets of closed and workspace verified `(instance_key, content_key)`
    /// pairs for `suite` to be persisted under today's `(suite_cert, closed_crates_digest)` on
    /// [`Self::commit`].
    pub(crate) fn record_verified(
        &mut self,
        suite: SuiteId,
        closed_pairs: impl Iterator<Item = ([u8; 32], [u8; 32])>,
        workspace_pairs: impl Iterator<Item = ([u8; 32], [u8; 32])>,
    ) {
        let Ok(idx) = usize::try_from(suite.0) else { return };
        let Some(Some(slot)) = self.suites.get_mut(idx) else { return };
        let mut closed = with alloc = self.alloc { Scratch::new() };
        for pair in closed_pairs {
            if closed.len() >= MOST_VERIFIED_PERSISTED {
                break;
            }
            with alloc = self.alloc { closed.push(pair); }
        }
        let mut workspace = with alloc = self.alloc { Scratch::new() };
        for pair in workspace_pairs {
            if workspace.len() >= MOST_VERIFIED_PERSISTED {
                break;
            }
            with alloc = self.alloc { workspace.push(pair); }
        }
        if !closed.is_empty() || !workspace.is_empty() {
            slot.verified_to_save = Some((closed, workspace));
        }
    }

    /// Records the walked function metadata observed during a test run so [`Answers::answer`] and
    /// [`Self::commit`] know every entered function's identity and `instance_name`.
    pub(crate) fn record_entered(&mut self, suite: SuiteId, entered: &[EnteredFn<'a>]) {
        let Ok(idx) = usize::try_from(suite.0) else { return };
        let Some(Some(slot)) = self.suites.get_mut(idx) else { return };
        for e in entered {
            if let Some(&at) = slot.fn_index.get(&e.symbol.0) {
                if let Some(entry) = slot.fns.get_mut(at) {
                    entry.now_key = Some(e.code_key);
                    entry.old_key = e.code_key;
                    entry.tabled = e.tabled;
                    entry.name.clear();
                    with alloc = self.alloc { entry.name.extend_from_slice(e.name.as_slice()); }
                }
            } else {
                let mut name = with alloc = self.alloc { Scratch::with_capacity(e.name.len()) };
                with alloc = self.alloc { name.extend_from_slice(e.name.as_slice()); }
                let at = slot.fns.len();
                slot.fn_index.insert(e.symbol.0, at);
                with alloc = self.alloc {
                    slot.fns.push(FnEntry {
                        symbol: e.symbol,
                        old_key: e.code_key,
                        now_key: Some(e.code_key),
                        tabled: e.tabled,
                        name,
                        closed: false,
                        indexed_in_csr: false,
                    });
                }
            }
        }
    }

    /// Records checkout-relative / logical outside reads observed during a test run so
    /// [`Answers::answer`] and [`Self::commit`] can evaluate and persist them in `ReadCatalog`.
    pub(crate) fn record_reads(&mut self, suite: SuiteId, reads: &[RecordedRead<'_>]) {
        let Ok(idx) = usize::try_from(suite.0) else { return };
        let Some(Some(slot)) = self.suites.get_mut(idx) else { return };
        for r in reads {
            if matches!(r.kind, ReadKind::FileBytes | ReadKind::FileStat | ReadKind::DirListing)
                && !is_valid_checkout_rel_path(r.target.as_str())
            {
                continue;
            }
            let name = r.kind.read_name(r.target.as_str());
            let now_digest = self.read_source.eval(r.kind, r.target.as_str());
            if let Some(&at) = slot.read_index.get(&name.0) {
                if let Some(entry) = slot.reads.get_mut(at) {
                    entry.now_digest = now_digest;
                }
            } else {
                let target = with alloc = self.alloc { Covariant::new(String::from_str(r.target.as_str()), self.alloc) };
                let at = slot.reads.len();
                slot.read_index.insert(name.0, at);
                with alloc = self.alloc {
                    slot.reads.push(ReadEntry {
                        name,
                        kind: r.kind,
                        target,
                        now_digest,
                    });
                }
            }
        }
    }

    #[cfg(test)]
    pub(crate) fn look(&self, suite: SuiteId, test: TestId) -> Result<bool, DriveError> {
        Ok(self.look_pass(suite, test)?.is_some())
    }

    /// Answers `Effect::Look` using today's answers to the previous run's asks.
    pub(crate) fn look_pass(
        &self,
        suite: SuiteId,
        test: TestId,
    ) -> Result<Option<result::Passed>, DriveError> {
        let suite = self.resolve_suite(suite, test);
        let Ok(idx) = usize::try_from(suite.0) else { return Ok(None) };
        let Some(Some(slot)) = self.suites.get(idx) else { return Ok(None) };
        let Some(row) = slot.head.row(test) else { return Ok(None) };
        let mut fn_pairs: Scratch<'_, (FnName, [u8; 32])> = with alloc = self.alloc { Scratch::new() };
        let mut read_pairs: Scratch<'_, (ReadName, ReadDigest)> = with alloc = self.alloc { Scratch::new() };
        for ask in slot.head.asks(row) {
            match ask {
                Ask::Fn(name) => {
                    let Some(&at) = slot.fn_index.get(&name.0) else {
                        return Ok(None);
                    };
                    let Some(now) = slot.fns.get(at).and_then(|f| f.now_key) else {
                        return Ok(None);
                    };
                    with alloc = self.alloc { fn_pairs.push((name, now)); }
                }
                Ask::Read(name) => {
                    let Some(&at) = slot.read_index.get(&name.0) else {
                        return Ok(None);
                    };
                    let Some(digest) = slot.reads.get(at).and_then(|r| r.now_digest) else {
                        return Ok(None);
                    };
                    with alloc = self.alloc { read_pairs.push((name, digest)); }
                }
            }
        }
        fn_pairs.sort_unstable_by_key(|(name, _)| *name);
        dedup_sorted_by_key(&mut fn_pairs, |pair| pair.0);
        read_pairs.sort_unstable_by_key(|(name, _)| *name);
        dedup_sorted_by_key(&mut read_pairs, |pair| pair.0);
        #[cfg(test)]
        let address = if self.plant == TestCachePlant::IgnoreReadDigest {
            compute_address(test, &fn_pairs, &[])
        } else {
            compute_address(test, &fn_pairs, &read_pairs)
        };
        #[cfg(not(test))]
        let address = compute_address(test, &fn_pairs, &read_pairs);
        read_pass(self.lent, test, address).map_err(DriveError::from)
    }

    pub(crate) fn put_pass_output(&self, bytes: &[u8]) -> Result<(), DriveError> {
        self.lent.put(&pass_output_key(bytes), Namespace::LOCAL, TestRun::TAG, bytes)
            .map_err(|why| DriveError::CacheStore { what: "writing a test's output blob", why: CacheError::Store(why) })?;
        Ok(())
    }

    pub(crate) fn pass_output(&self, digest: [u8; 32]) -> Result<result::Captured<'m>, DriveError> {
        let key = CasKey(ContentId(digest));
        let corrupt = |what| DriveError::CacheStore { what: "reading a test's output blob", why: CacheError::Corrupt(what) };
        let record = self.lent.get(&key)
            .map_err(|why| DriveError::CacheStore { what: "reading a test's output blob", why: CacheError::Store(why) })?
            .ok_or_else(|| corrupt("the pass names a missing output blob"))?;
        if record.tag != TestRun::TAG || pass_output_key(record.bytes) != key {
            return Err(corrupt("the output blob has the wrong tag or digest"));
        }
        decode_pass_output(record.bytes).ok_or_else(|| corrupt("the output blob has an invalid header or length"))
    }

    /// Commits every dirty suite's `SuiteState` (`BZTS` v4), verified-entry cache (`BZTV`),
    /// per-checkout head pointer (`test.head.<checkout>.<suite_id>`), and per-checkout root into
    /// `Lent`, while keeping result records shared across worktrees.
    pub(crate) fn commit(mut self, ids: &RunIds<'_>) -> Result<(), DriveError> {
        let store_err = |e: LentError| DriveError::CacheStore { what: "writing test suite cache", why: CacheError::Store(e) };
        let root_err = |e: RootError| DriveError::CacheStore { what: "pinning test suite root", why: CacheError::Root(e) };
        for slot in self.suites.iter_mut().flatten() {
            let root_id = checkout_suite_root_id(self.checkout, slot.id);
            let mut verified_keys = slot.loaded_verified_keys;
            let mut verified_changed = false;
            let mut code_pins: Scratch<'_, CasKey> = with alloc = self.alloc { Scratch::new() };
            if let Some((mut closed_pairs, mut ws_pairs)) = slot.verified_to_save.take()
                .filter(|(closed, ws)| !closed.is_empty() || !ws.is_empty())
            {
                keep_held_pairs(self.lent, &mut closed_pairs).map_err(store_err)?;
                keep_held_pairs(self.lent, &mut ws_pairs).map_err(store_err)?;
                if !closed_pairs.is_empty() || !ws_pairs.is_empty() {
                    closed_pairs.sort_unstable();
                    dedup_sorted(&mut closed_pairs);
                    ws_pairs.sort_unstable();
                    dedup_sorted(&mut ws_pairs);
                    let mut vbytes: Scratch<'_, u8> = with alloc = self.alloc { Scratch::new() };
                    with alloc = self.alloc {
                        encode_verified(
                            slot.suite_cert,
                            slot.closed_crates_digest,
                            closed_pairs.as_slice(),
                            ws_pairs.as_slice(),
                            &mut vbytes,
                        );
                    }
                    let vstate_key = CasKey(ContentId::of(VERIFIED_STATE_DOMAIN, vbytes.as_slice()));
                    let vptr_key = verified_ptr_key(slot.id);
                    self.lent.put(&vstate_key, Namespace::LOCAL, TestIndex::TAG, vbytes.as_slice()).map_err(store_err)?;
                    self.lent.point(TestIndex::TAG, &vptr_key, &vstate_key).map_err(store_err)?;
                    verified_keys = Some((vptr_key, vstate_key));
                    verified_changed = true;
                    with alloc = self.alloc {
                        code_pins.reserve((closed_pairs.len() + ws_pairs.len()) * 2);
                        for &(ik, ck) in closed_pairs.iter().chain(ws_pairs.iter()) {
                            code_pins.push(CasKey(ContentId(ik)));
                            code_pins.push(CasKey(ContentId(ck)));
                        }
                    }
                }
            } else if verified_keys.is_some() {
                with alloc = self.alloc { code_pins.reserve(slot.loaded_verified_code_keys.len()); }
                for key in slot.loaded_verified_code_keys.iter() {
                    if cas_key_held(self.lent, key).map_err(store_err)? {
                        with alloc = self.alloc { code_pins.push(*key); }
                    }
                }
            }
            let has_extra_code = !slot.extra_code_keys.is_empty();
            if has_extra_code {
                with alloc = self.alloc { code_pins.reserve(slot.extra_code_keys.len()); }
                for key in slot.extra_code_keys.iter() {
                    if cas_key_held(self.lent, key).map_err(store_err)? {
                        with alloc = self.alloc { code_pins.push(*key); }
                    }
                }
            }
            code_pins.sort_unstable();
            dedup_sorted(&mut code_pins);

            let append_code_pins = |pinned: &mut Vec<CasKey>, code_pins: &[CasKey]| {
                let cap = INDEX_KEYS_MOST.saturating_sub(pinned.len());
                let take = code_pins.len().min(cap);
                with alloc = self.alloc { pinned.extend_from_slice(&code_pins[..take]); }
            };

            if !slot.dirty {
                if verified_changed || has_extra_code {
                    let mut pinned: Scratch<'_, CasKey> =
                        with alloc = self.alloc { Scratch::with_capacity(slot.loaded_root_keys.len() + 2 + code_pins.len()) };
                    with alloc = self.alloc { pinned.extend_from_slice(slot.loaded_root_keys.as_slice()); }
                    if let Some((vptr_key, vstate_key)) = verified_keys {
                        with alloc = self.alloc { pinned.push(vptr_key); }
                        with alloc = self.alloc { pinned.push(vstate_key); }
                    }
                    append_code_pins(&mut pinned, code_pins.as_slice());
                    if !pinned.is_empty() {
                        roots::keep_test_suite(self.lent, &root_id, pinned.as_slice()).map_err(root_err)?;
                    }
                } else if verified_keys.is_some() {
                    let root = roots::RootName::test_suite(&root_id);
                    let _ = self.lent.renew_root(root.as_str(), ROOT_LIFE_NS);
                }
                continue;
            }
            let (head_key, head_bytes_slice): (CasKey, &[u8]) = match &slot.new_head {
                Some((key, bytes)) => (*key, bytes.as_slice()),
                None => {
                    if verified_changed || has_extra_code {
                        let mut pinned: Scratch<'_, CasKey> =
                            with alloc = self.alloc { Scratch::with_capacity(slot.loaded_root_keys.len() + 2 + code_pins.len()) };
                        with alloc = self.alloc { pinned.extend_from_slice(slot.loaded_root_keys.as_slice()); }
                        if let Some((vptr_key, vstate_key)) = verified_keys {
                            with alloc = self.alloc { pinned.push(vptr_key); }
                            with alloc = self.alloc { pinned.push(vstate_key); }
                        }
                        append_code_pins(&mut pinned, code_pins.as_slice());
                        if !pinned.is_empty() {
                            roots::keep_test_suite(self.lent, &root_id, pinned.as_slice()).map_err(root_err)?;
                        }
                    }
                    continue;
                }
            };
            let Some(postings_key) = slot.new_postings.or(slot.loaded_postings_key) else { continue };
            // Keep only `FnEntry` and `ReadEntry` rows still referenced by the new head, and
            // collect live head result keys (`Last::Passed` and `Last::Unsettled` stay pinned for
            // undo lookups).
            let mut live_fns: Scratch<'_, FnName> = with alloc = self.alloc { Scratch::new() };
            let mut live_reads: Scratch<'_, ReadName> = with alloc = self.alloc { Scratch::new() };
            let mut head_results: Scratch<'_, CasKey> = with alloc = self.alloc { Scratch::new() };
            if let Ok(head) = Head::open(head_bytes_slice) {
                for row in head.rows() {
                    if let Last::Passed { address } | Last::Unsettled { address } = row.kept.last {
                        with alloc = self.alloc { head_results.push(result_slot_key(address, Slot::Pass)); }
                    }
                    for ask in head.asks(row) {
                        match ask {
                            Ask::Fn(name) => with alloc = self.alloc { live_fns.push(name) },
                            Ask::Read(name) => with alloc = self.alloc { live_reads.push(name) },
                        }
                    }
                }
            }
            live_fns.sort_unstable();
            dedup_sorted(&mut live_fns);
            live_reads.sort_unstable();
            dedup_sorted(&mut live_reads);

            // Prune historical `BZTR` pins to all current head rows plus a bounded MRU undo ring.
            let live_results = prune_result_keys(
                slot.result_keys.as_slice(),
                slot.new_result_keys.as_slice(),
                head_results.as_slice(),
                MOST_EXTRA_RESULT_KEYS,
                self.alloc,
            );

            let mut kept_fns: Scratch<'_, usize> = with alloc = self.alloc { Scratch::new() };
            for (i, f) in slot.fns.iter().enumerate() {
                if live_fns.binary_search(&f.symbol).is_ok() && f.now_key.is_some() {
                    with alloc = self.alloc { kept_fns.push(i); }
                }
            }
            kept_fns.sort_unstable_by_key(|&i| slot.fns.get(i).map(|f| f.symbol));

            let mut closed_crates: Scratch<'_, CrateFactRow> = with alloc = self.alloc { Scratch::new() };
            let mut workspace_crates: Scratch<'_, CrateFactRow> = with alloc = self.alloc { Scratch::new() };
            let mut kept_flags: Scratch<'_, (usize, u8)> = with alloc = self.alloc { Scratch::with_capacity(kept_fns.len()) };
            let mut raw_csr_edges: Scratch<'_, (ItemKey, u32)> = with alloc = self.alloc { Scratch::new() };
            for (out_idx, &i) in kept_fns.iter().enumerate() {
                let Some(f) = slot.fns.get(i) else { continue };
                let closed = with alloc = self.alloc { classify_closed_entry(f.tabled, f.name.as_slice(), ids, &mut closed_crates) };
                let mut flags = u8::from(closed);
                if !closed {
                    with alloc = self.alloc { collect_workspace_crate_facts(f.tabled, f.name.as_slice(), ids, &mut workspace_crates); }
                    if let Ok(fn_idx) = u32::try_from(out_idx) {
                        let edge_start = raw_csr_edges.len();
                        with alloc = self.alloc { raw_csr_edges.push((f.tabled, fn_idx)); }
                        let parsed = each_item(f.name.as_slice(), |item| {
                            with alloc = self.alloc { raw_csr_edges.push((item, fn_idx)); }
                        });
                        if parsed.is_ok() {
                            flags |= FN_FLAG_INDEXED_IN_CSR;
                        } else {
                            raw_csr_edges.truncate(edge_start);
                        }
                    }
                }
                with alloc = self.alloc { kept_flags.push((i, flags)); }
            }
            closed_crates.sort_unstable();
            dedup_sorted(&mut closed_crates);
            workspace_crates.sort_unstable();
            dedup_sorted(&mut workspace_crates);
            let csr = build_item_to_fns_csr(raw_csr_edges, self.alloc);

            let mut kept_reads: Scratch<'_, usize> = with alloc = self.alloc { Scratch::new() };
            for (i, r) in slot.reads.iter().enumerate() {
                if live_reads.binary_search(&r.name).is_ok() {
                    with alloc = self.alloc { kept_reads.push(i); }
                }
            }
            kept_reads.sort_unstable_by_key(|&i| slot.reads.get(i).map(|r| r.name));

            // Encode SuiteState v4 deterministically (sorted by `symbol`, `ReadName`, `ItemKey`, rule 25).
            let mut state_bytes: Scratch<'_, u8> = with alloc = self.alloc { Scratch::new() };
            with alloc = self.alloc {
                encode_suite_state(
                    self.cert,
                    slot.suite_cert,
                    self.tools_digest,
                    head_key,
                    postings_key,
                    slot.fns.as_slice(),
                    kept_flags.as_slice(),
                    closed_crates.as_slice(),
                    workspace_crates.as_slice(),
                    live_results.as_slice(),
                    slot.reads.as_slice(),
                    kept_reads.as_slice(),
                    &csr,
                    &mut state_bytes,
                );
            }

            let state_key = CasKey(ContentId::of(SUITE_STATE_DOMAIN, state_bytes.as_slice()));
            let ptr_key = suite_head_ptr_key(self.checkout, slot.id);
            self.lent.put(&state_key, Namespace::LOCAL, TestIndex::TAG, state_bytes.as_slice()).map_err(store_err)?;
            self.lent.point(TestIndex::TAG, &ptr_key, &state_key).map_err(store_err)?;

            let mut pinned: Scratch<'_, CasKey> =
                with alloc = self.alloc { Scratch::with_capacity(6 + live_results.len() + code_pins.len()) };
            with alloc = self.alloc {
                pinned.push(ptr_key);
                pinned.push(state_key);
                pinned.push(head_key);
                pinned.push(postings_key);
                pinned.extend_from_slice(live_results.as_slice());
            }
            for key in live_results.iter() {
                let record = self.lent.get(key).map_err(store_err)?;
                if let Some(record) = record.filter(|r| r.tag == TestRun::TAG) {
                    if let Ok(Verdict::Pass(pass)) = result::open(record.bytes) {
                        if let Some(digest) = pass.output {
                            with alloc = self.alloc { pinned.push(CasKey(ContentId(digest))); }
                        }
                    }
                }
            }
            if let Some((vptr_key, vstate_key)) = verified_keys {
                with alloc = self.alloc { pinned.push(vptr_key); }
                with alloc = self.alloc { pinned.push(vstate_key); }
            }
            append_code_pins(&mut pinned, code_pins.as_slice());
            roots::keep_test_suite(self.lent, &root_id, pinned.as_slice()).map_err(root_err)?;
        }
        if let Some(toolchain) = self.toolchain.filter(|_| !self.toolchain_code_keys.is_empty()) {
            let mut kept = 0;
            for at in 0..self.toolchain_code_keys.len() {
                let key = self.toolchain_code_keys[at];
                if cas_key_held(self.lent, &key).map_err(store_err)? {
                    self.toolchain_code_keys[kept] = key;
                    kept += 1;
                }
            }
            self.toolchain_code_keys.truncate(kept);
            self.toolchain_code_keys.sort_unstable();
            dedup_sorted(&mut self.toolchain_code_keys);
            if self.toolchain_code_keys.len() > INDEX_KEYS_MOST {
                self.toolchain_code_keys.truncate(INDEX_KEYS_MOST);
            }
            if !self.toolchain_code_keys.is_empty() {
                roots::keep_toolchain(self.lent, toolchain, self.toolchain_code_keys.as_slice(), &[])
                    .map_err(|e| DriveError::CacheStore { what: "pinning test toolchain code root", why: CacheError::Root(e) })?;
            }
        }
        Ok(())
    }
}

impl<D: Driver> Answers for TestCache<'_, '_, D> {
    fn answer<'s>(
        &'s mut self,
        suite: SuiteId,
        test: TestId,
        entered: &[FnName],
        reads: &[ReadName],
        digests: &mut Vec<(ReadName, ReadDigest)>,
    ) -> Result<(Address, AtAddress<'s>), RunError> using alloc: Alloc<'_> {
        let suite = self.resolve_suite(suite, test);
        let Some(Some(slot)) = usize::try_from(suite.0).ok().and_then(|i| self.suites.get_mut(i)) else {
            return Ok((Address(ContentId::of(ADDRESS_DOMAIN, &test.0).0), AtAddress::EMPTY));
        };
        let mut fn_pairs: Scratch<'_, (FnName, [u8; 32])> = with alloc = self.alloc { Scratch::with_capacity(entered.len()) };
        for &name in entered {
            if let Some(key) = slot.fn_index.get(&name.0).and_then(|&at| slot.fns.get(at)).and_then(|f| f.now_key) {
                with alloc = self.alloc { fn_pairs.push((name, key)); }
            }
        }
        fn_pairs.sort_unstable_by_key(|(name, _)| *name);
        dedup_sorted_by_key(&mut fn_pairs, |pair| pair.0);

        let mut read_pairs: Scratch<'_, (ReadName, ReadDigest)> = with alloc = self.alloc { Scratch::with_capacity(reads.len()) };
        for &rname in reads {
            let Some(&at) = slot.read_index.get(&rname.0) else {
                return Err(RunError::Seam { call: "missing catalog entry for outside read", errno: 0, suite: Some(suite) });
            };
            let Some(entry) = slot.reads.get_mut(at) else {
                return Err(RunError::Seam { call: "missing catalog entry for outside read", errno: 0, suite: Some(suite) });
            };
            let digest = match entry.now_digest {
                Some(d) => d,
                None => match self.read_source.eval(entry.kind, entry.target.as_str()) {
                    Some(d) => {
                        entry.now_digest = Some(d);
                        d
                    }
                    None => {
                        return Err(RunError::Seam { call: "evaluating outside read digest", errno: 0, suite: Some(suite) });
                    }
                },
            };
            with alloc = self.alloc { read_pairs.push((rname, digest)); }
        }
        read_pairs.sort_unstable_by_key(|(name, _)| *name);
        dedup_sorted_by_key(&mut read_pairs, |pair| pair.0);
        digests.extend_from_slice(read_pairs.as_slice());

        #[cfg(test)]
        let address = if self.plant == TestCachePlant::IgnoreReadDigest {
            compute_address(test, &fn_pairs, &[])
        } else {
            compute_address(test, &fn_pairs, &read_pairs)
        };
        #[cfg(not(test))]
        let address = compute_address(test, &fn_pairs, &read_pairs);

        // Only "no record under the slot's key" is no answer (the test runs). A store that fails
        // to read, a record that does not read, or one that is not this slot's verdict stops the
        // command by name: never read as absent, so a test is never silently run again over it.
        let pass = read_pass(self.lent, test, address)?;
        let failure = match self.lent.get(&result_slot_key(address, Slot::Failure)) {
            Ok(None) => None,
            Ok(Some(lend)) if lend.tag == TestRun::TAG => match result::open(lend.bytes) {
                Ok(Verdict::Fail(failed)) => Some(failed),
                Ok(Verdict::Pass(_)) => return Err(RunError::ResultMisfiled { test, slot: Slot::Failure }),
                Err(why) => return Err(RunError::ResultRecord { test, slot: Slot::Failure, why }),
            },
            Ok(Some(_)) => return Err(RunError::ResultMisfiled { test, slot: Slot::Failure }),
            Err(why) => return Err(RunError::ResultStore { test, slot: Slot::Failure, why }),
        };
        Ok((address, AtAddress { pass, failure }))
    }
}

impl<D: Driver> Filed for TestCache<'_, '_, D> {
    fn file(&mut self, suite: SuiteId, test: TestId, address: Address, slot: Slot, bytes: &[u8]) -> Result<(), DriveError> {
        let suite = self.resolve_suite(suite, test);
        let s = SuiteSlot::active(&mut self.suites, suite)?;
        let key = result_slot_key(address, slot);
        let store_err = |e: LentError| DriveError::CacheStore { what: "writing test result record", why: CacheError::Store(e) };
        self.lent.put(&key, Namespace::LOCAL, TestRun::TAG, bytes).map_err(store_err)?;
        with alloc = self.alloc { s.new_result_keys.push(key); }
        s.dirty = true;
        Ok(())
    }

    fn flaky(&mut self, _suite: SuiteId, _test: TestId) -> Result<(), DriveError> {
        Ok(())
    }

    fn head(&mut self, suite: SuiteId, bytes: &[u8]) -> Result<(), DriveError> {
        let s = SuiteSlot::active(&mut self.suites, suite)?;
        let key = CasKey(ContentId::of(HEAD_KEY_DOMAIN, bytes));
        let store_err = |e: LentError| DriveError::CacheStore { what: "writing test head record", why: CacheError::Store(e) };
        self.lent.put(&key, Namespace::LOCAL, TestIndex::TAG, bytes).map_err(store_err)?;
        let mut copy = with alloc = self.alloc { Scratch::with_capacity(bytes.len()) };
        with alloc = self.alloc { copy.extend_from_slice(bytes); }
        s.new_head = Some((key, copy));
        s.dirty = true;
        Ok(())
    }

    fn postings(&mut self, suite: SuiteId, bytes: &[u8]) -> Result<(), DriveError> {
        let s = SuiteSlot::active(&mut self.suites, suite)?;
        let key = CasKey(ContentId::of(POSTINGS_KEY_DOMAIN, bytes));
        let store_err = |e: LentError| DriveError::CacheStore { what: "writing test postings record", why: CacheError::Store(e) };
        self.lent.put(&key, Namespace::LOCAL, TestPostings::TAG, bytes).map_err(store_err)?;
        s.new_postings = Some(key);
        s.dirty = true;
        Ok(())
    }
}

struct LoadedState<'a, 'm> {
    ptr_key: CasKey,
    state_key: CasKey,
    cert: [u8; 32],
    suite_cert: [u8; 32],
    tools_digest: [u8; 32],
    head_key: CasKey,
    postings_key: CasKey,
    head: Head<'m>,
    postings: Postings<'m>,
    fns: Scratch<'a, FnEntry<'a>>,
    closed_crates: Scratch<'a, CrateFactRow>,
    workspace_crates: Scratch<'a, CrateFactRow>,
    result_keys: Scratch<'a, CasKey>,
    reads: Scratch<'a, ReadEntry<'a>>,
    item_to_fns: ItemToFnsCsr<'a>,
}

/// Decoded payload of a `SuiteState` v4 record (before resolving `head_key`/`postings_key` in CAS).
struct DecodedSuiteState<'a> {
    cert: [u8; 32],
    suite_cert: [u8; 32],
    tools_digest: [u8; 32],
    head_key: CasKey,
    postings_key: CasKey,
    fns: Scratch<'a, FnEntry<'a>>,
    closed_crates: Scratch<'a, CrateFactRow>,
    workspace_crates: Scratch<'a, CrateFactRow>,
    result_keys: Scratch<'a, CasKey>,
    reads: Scratch<'a, ReadEntry<'a>>,
    item_to_fns: ItemToFnsCsr<'a>,
}

/// Checks whether a walked function `(tabled, name)` touches ONLY `Toolchain` and `Dependency`
/// crates (zero `Workspace` items in either `tabled` or any generic argument in `name`). When true,
/// appends every referenced crate's `(prefix, fact, digest)` to `crates_out`.
fn classify_closed_entry(
    tabled: ItemKey,
    name: &[u8],
    ids: &RunIds<'_>,
    crates_out: &mut Vec<CrateFactRow>,
) -> bool using alloc: Alloc<'_> {
    let check_item = |item: ItemKey| -> Option<CrateFactRow> {
        match ids.grain(item)? {
            crate::run_ids::Grain::Toolchain | crate::run_ids::Grain::Dependency => {
                let read = ids.crate_fact(item)?;
                let b = item.0.to_be_bytes();
                let prefix = [b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]];
                Some((prefix, read.fact, read.digest))
            }
            crate::run_ids::Grain::Workspace => None,
        }
    };
    let start = crates_out.len();
    if !is_synthetic_item_key(tabled) {
        let Some(head_crate) = check_item(tabled) else { return false };
        crates_out.push(head_crate);
    }
    let mut all_closed = true;
    let parsed = each_item(name, |item| {
        if all_closed {
            match check_item(item) {
                Some(entry) => with alloc = alloc { crates_out.push(entry) },
                None => all_closed = false,
            }
        }
    });
    if parsed.is_err() || !all_closed {
        crates_out.truncate(start);
        return false;
    }
    true
}

/// Appends `(prefix, fact, digest)` for every `Workspace` crate referenced by `(tabled, name)` so
/// `TestCache::open_with` knows whether crate-level facts moved before applying `item_to_fns` CSR.
fn collect_workspace_crate_facts(
    tabled: ItemKey,
    name: &[u8],
    ids: &RunIds<'_>,
    crates_out: &mut Vec<CrateFactRow>,
) using alloc: Alloc<'_> {
    let mut record = |item: ItemKey| {
        if matches!(ids.grain(item), Some(crate::run_ids::Grain::Workspace)) {
            let Some(read) = ids.crate_fact(item) else { return };
            let b = item.0.to_be_bytes();
            let prefix = [b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]];
            with alloc = alloc { crates_out.push((prefix, read.fact, read.digest)); }
        }
    };
    if !is_synthetic_item_key(tabled) {
        record(tabled);
    }
    let _ = each_item(name, record);
}

/// Returns true iff every non-workspace crate recorded in `closed_crates` still has a `Toolchain`
/// or `Dependency` grain and the exact same `Read { fact, digest }` in today's `ids`.
fn closed_crates_unchanged(closed_crates: &[CrateFactRow], ids: &RunIds<'_>) -> bool {
    for &(prefix, fact, digest) in closed_crates {
        let probe = ItemKey(u128::from_be_bytes([
            prefix[0], prefix[1], prefix[2], prefix[3],
            prefix[4], prefix[5], prefix[6], prefix[7],
            0, 0, 0, 0, 0, 0, 0, 0,
        ]));
        let is_non_workspace = matches!(
            ids.grain(probe),
            Some(crate::run_ids::Grain::Toolchain | crate::run_ids::Grain::Dependency)
        );
        if !is_non_workspace {
            return false;
        }
        let Some(read) = ids.crate_fact(probe) else { return false };
        if read.fact != fact || read.digest != digest {
            return false;
        }
    }
    true
}

/// Returns true iff every workspace crate recorded in `workspace_crates` still has `Workspace`
/// grain and the exact same crate-level `Read { fact, digest }` in today's `ids`.
fn workspace_crates_unchanged(workspace_crates: &[CrateFactRow], ids: &RunIds<'_>) -> bool {
    for &(prefix, fact, digest) in workspace_crates {
        let probe = ItemKey(u128::from_be_bytes([
            prefix[0], prefix[1], prefix[2], prefix[3],
            prefix[4], prefix[5], prefix[6], prefix[7],
            0, 0, 0, 0, 0, 0, 0, 0,
        ]));
        if !matches!(ids.grain(probe), Some(crate::run_ids::Grain::Workspace)) {
            return false;
        }
        let Some(read) = ids.crate_fact(probe) else { return false };
        if read.fact != fact || read.digest != digest {
            return false;
        }
    }
    true
}

/// Builds a canonical, strictly sorted [`ItemToFnsCsr`] from raw `(ItemKey, fn_idx)` pairs.
fn build_item_to_fns_csr<'a>(mut edges: Scratch<'a, (ItemKey, u32)>, alloc: Alloc<'a>) -> ItemToFnsCsr<'a> {
    edges.sort_unstable();
    dedup_sorted(&mut edges);
    with alloc = alloc {
        let mut item_keys: Scratch<'a, ItemKey> = Scratch::new();
        let mut offsets: Scratch<'a, u32> = Scratch::new();
        let mut fn_indices: Scratch<'a, u32> = Scratch::with_capacity(edges.len());
        offsets.push(0);
        let mut i = 0usize;
        while i < edges.len() {
            let Some(&(item, _)) = edges.get(i) else { break };
            item_keys.push(item);
            while let Some(&(cur_item, fn_idx)) = edges.get(i) {
                if cur_item != item {
                    break;
                }
                fn_indices.push(fn_idx);
                i += 1;
            }
            offsets.push(u32::try_from(fn_indices.len()).unwrap_or(u32::MAX));
        }
        ItemToFnsCsr { item_keys, offsets, fn_indices }
    }
}

/// Builds the bounded set of `BZTR` result keys to persist and pin for a suite:
/// - Every `Slot::Pass` key referenced by the current `Head` (`Last::Passed | Last::Unsettled`) is
///   always retained (never pruned).
/// - Up to `cap` additional historical keys (from `prior` and `newly_filed`) are retained in MRU
///   order (`oldest..newest`) so undo-edits and flakiness checks stay hot while CAS pins remain
///   strictly bounded on long-lived workspaces.
///
/// Output layout: `[history_tail (oldest..newest)..., head_sorted...]`, zero duplicates,
/// deterministic regardless of parallel test completion order (rule 25).
fn prune_result_keys<'a>(
    prior: &[CasKey],
    newly_filed: &[CasKey],
    head_results: &[CasKey],
    cap: usize,
    alloc: Alloc<'a>,
) -> Scratch<'a, CasKey> {
    let mut head_sorted: Scratch<'_, CasKey> = with alloc = alloc { Scratch::with_capacity(head_results.len()) };
    with alloc = alloc { head_sorted.extend_from_slice(head_results); }
    head_sorted.sort_unstable();
    dedup_sorted(&mut head_sorted);

    let mut new_sorted: Scratch<'_, CasKey> = with alloc = alloc { Scratch::with_capacity(newly_filed.len()) };
    with alloc = alloc { new_sorted.extend_from_slice(newly_filed); }
    new_sorted.sort_unstable();
    dedup_sorted(&mut new_sorted);

    let mut history: Scratch<'_, CasKey> = with alloc = alloc { Scratch::new() };
    let mut seen: Set<[u8; 32], BuildKeyHasher, Alloc<'a>> = Set::new(blaze_hash::SetOpts {
        hasher: BuildKeyHasher::default(),
        alloc,
        capacity: Some(prior.len().saturating_add(new_sorted.len())),
    });
    for &k in prior {
        if head_sorted.binary_search(&k).is_err()
            && new_sorted.binary_search(&k).is_err()
            && seen.insert(k.0.0)
        {
            with alloc = alloc { history.push(k); }
        }
    }
    for &k in new_sorted.iter() {
        if head_sorted.binary_search(&k).is_err() && seen.insert(k.0.0) {
            with alloc = alloc { history.push(k); }
        }
    }
    let drop_n = history.len().saturating_sub(cap);
    let tail = history.get(drop_n..).unwrap_or(&[]);

    with alloc = alloc {
        let mut out: Scratch<'a, CasKey> = Scratch::with_capacity(tail.len().saturating_add(head_sorted.len()));
        out.extend_from_slice(tail);
        out.extend_from_slice(head_sorted.as_slice());
        out
    }
}

#[expect(clippy::too_many_arguments, reason = "deterministic SuiteState v4 encoder")]
fn encode_suite_state(
    cert: [u8; 32],
    suite_cert: [u8; 32],
    tools_digest: [u8; 32],
    head_key: CasKey,
    postings_key: CasKey,
    fns: &[FnEntry<'_>],
    kept_flags: &[(usize, u8)],
    closed_crates: &[CrateFactRow],
    workspace_crates: &[CrateFactRow],
    live_results: &[CasKey],
    reads: &[ReadEntry<'_>],
    kept_reads: &[usize],
    csr: &ItemToFnsCsr<'_>,
    out: &mut Vec<u8>,
) using alloc: Alloc<'_> {
    out.extend_from_slice(&STATE_MAGIC);
    out.extend_from_slice(&STATE_VERSION.to_le_bytes());
    out.extend_from_slice(&cert);
    out.extend_from_slice(&suite_cert);
    out.extend_from_slice(&tools_digest);
    out.extend_from_slice(&head_key.0.0);
    out.extend_from_slice(&postings_key.0.0);
    let fn_count = u32::try_from(kept_flags.len()).unwrap_or(u32::MAX);
    let res_count = u32::try_from(live_results.len()).unwrap_or(u32::MAX);
    let crate_count = u32::try_from(closed_crates.len()).unwrap_or(u32::MAX);
    let read_count = u32::try_from(kept_reads.len()).unwrap_or(u32::MAX);
    let csr_item_count = u32::try_from(csr.item_keys.len()).unwrap_or(u32::MAX);
    let csr_edge_count = u32::try_from(csr.fn_indices.len()).unwrap_or(u32::MAX);
    let ws_crate_count = u32::try_from(workspace_crates.len()).unwrap_or(u32::MAX);
    out.extend_from_slice(&fn_count.to_le_bytes());
    out.extend_from_slice(&res_count.to_le_bytes());
    out.extend_from_slice(&crate_count.to_le_bytes());
    out.extend_from_slice(&read_count.to_le_bytes());
    out.extend_from_slice(&csr_item_count.to_le_bytes());
    out.extend_from_slice(&csr_edge_count.to_le_bytes());
    out.extend_from_slice(&ws_crate_count.to_le_bytes());

    for &(i, flags) in kept_flags {
        let Some(f) = fns.get(i) else { continue };
        let Some(key) = f.now_key else { continue };
        out.extend_from_slice(&f.symbol.0);
        out.extend_from_slice(&key);
        out.extend_from_slice(&f.tabled.0.to_le_bytes());
        out.push(flags);
        out.extend_from_slice(&[0u8; 3]);
        let nlen = u32::try_from(f.name.len()).unwrap_or(u32::MAX);
        out.extend_from_slice(&nlen.to_le_bytes());
        out.extend_from_slice(f.name.as_slice());
    }
    for &(prefix, fact, digest) in closed_crates {
        out.extend_from_slice(&prefix);
        out.extend_from_slice(&fact);
        out.extend_from_slice(&digest);
    }
    for &(prefix, fact, digest) in workspace_crates {
        out.extend_from_slice(&prefix);
        out.extend_from_slice(&fact);
        out.extend_from_slice(&digest);
    }
    for rk in live_results {
        out.extend_from_slice(&rk.0.0);
    }
    for &i in kept_reads {
        let Some(r) = reads.get(i) else { continue };
        out.extend_from_slice(&r.name.0);
        out.push(r.kind.tag());
        out.extend_from_slice(&[0u8; 3]);
        let tlen = u32::try_from(r.target.len()).unwrap_or(u32::MAX);
        out.extend_from_slice(&tlen.to_le_bytes());
        out.extend_from_slice(r.target.as_bytes());
    }
    for &item in csr.item_keys.iter() {
        out.extend_from_slice(&item.0.to_le_bytes());
    }
    for &off in csr.offsets.iter() {
        out.extend_from_slice(&off.to_le_bytes());
    }
    for &fn_idx in csr.fn_indices.iter() {
        out.extend_from_slice(&fn_idx.to_le_bytes());
    }
}

/// Zero-allocation scanner checking whether a `BZSR` v4 `SuiteState` record contains any
/// `ReadKind::EnvVar` entries (whose digests are keyed by the local per-install `EnvSecret` and
/// therefore must never be published to remote or shared caches, issue #1623).
pub(crate) fn state_has_env_var_reads(bytes: &[u8]) -> Option<bool> {
    let read_u32 = |buf: &[u8], off: usize| -> Option<u32> {
        Some(u32::from_le_bytes(buf.get(off..off.checked_add(4)?)?.try_into().ok()?))
    };
    let header_len = 4 + 4 + 32 * 5 + 4 * 7;
    if bytes.len() < header_len || bytes.get(0..4) != Some(&STATE_MAGIC) || read_u32(bytes, 4)? != STATE_VERSION {
        return None;
    }
    let fn_count = usize::try_from(read_u32(bytes, 168)?).ok()?;
    let res_count = usize::try_from(read_u32(bytes, 172)?).ok()?;
    let crate_count = usize::try_from(read_u32(bytes, 176)?).ok()?;
    let read_count = usize::try_from(read_u32(bytes, 180)?).ok()?;
    let ws_crate_count = usize::try_from(read_u32(bytes, 192)?).ok()?;
    if read_count == 0 {
        return Some(false);
    }
    let mut at = header_len;
    let fixed_fn = 32 + 32 + 16 + 4 + 4;
    for _ in 0..fn_count {
        let nlen = usize::try_from(read_u32(bytes, at.checked_add(84)?)?).ok()?;
        at = at.checked_add(fixed_fn)?.checked_add(nlen)?;
    }
    at = at
        .checked_add(crate_count.checked_mul(72)?)?
        .checked_add(ws_crate_count.checked_mul(72)?)?
        .checked_add(res_count.checked_mul(32)?)?;
    let fixed_read = 32 + 4 + 4;
    for _ in 0..read_count {
        let kind = ReadKind::from_tag(*bytes.get(at.checked_add(32)?)?)?;
        if kind == ReadKind::EnvVar {
            return Some(true);
        }
        let tlen = usize::try_from(read_u32(bytes, at.checked_add(36)?)?).ok()?;
        at = at.checked_add(fixed_read)?.checked_add(tlen)?;
    }
    Some(false)
}

fn decode_suite_state<'a>(bytes: &[u8], alloc: Alloc<'a>) -> Option<DecodedSuiteState<'a>> {
    let read_u32 = |buf: &[u8], off: usize| -> Option<u32> {
        let slice: [u8; 4] = buf.get(off..off.checked_add(4)?)?.try_into().ok()?;
        Some(u32::from_le_bytes(slice))
    };
    let read_u128 = |buf: &[u8], off: usize| -> Option<u128> {
        let slice: [u8; 16] = buf.get(off..off.checked_add(16)?)?.try_into().ok()?;
        Some(u128::from_le_bytes(slice))
    };
    let read_8 = |buf: &[u8], off: usize| -> Option<[u8; 8]> {
        buf.get(off..off.checked_add(8)?)?.try_into().ok()
    };
    let read_32 = |buf: &[u8], off: usize| -> Option<[u8; 32]> {
        buf.get(off..off.checked_add(32)?)?.try_into().ok()
    };

    let header_len = 4 + 4 + 32 * 5 + 4 * 7;
    if bytes.len() < header_len || bytes.get(0..4) != Some(&STATE_MAGIC) {
        return None;
    }
    let version = read_u32(bytes, 4)?;
    if version != STATE_VERSION {
        return None;
    }
    let cert = read_32(bytes, 8)?;
    let suite_cert = read_32(bytes, 40)?;
    let tools_digest = read_32(bytes, 72)?;
    let head_key = CasKey(ContentId(read_32(bytes, 104)?));
    let postings_key = CasKey(ContentId(read_32(bytes, 136)?));
    let fn_count = usize::try_from(read_u32(bytes, 168)?).ok()?;
    let res_count = usize::try_from(read_u32(bytes, 172)?).ok()?;
    let crate_count = usize::try_from(read_u32(bytes, 176)?).ok()?;
    let read_count = usize::try_from(read_u32(bytes, 180)?).ok()?;
    let csr_item_count = usize::try_from(read_u32(bytes, 184)?).ok()?;
    let csr_edge_count = usize::try_from(read_u32(bytes, 188)?).ok()?;
    let ws_crate_count = usize::try_from(read_u32(bytes, 192)?).ok()?;

    let mut at = header_len;
    let fixed_fn = 32 + 32 + 16 + 4 + 4;
    if fn_count > bytes.len().checked_sub(at)? / fixed_fn {
        return None;
    }
    let mut fns = with alloc = alloc { Scratch::with_capacity(fn_count) };
    for _ in 0..fn_count {
        if bytes.len().checked_sub(at)? < fixed_fn {
            return None;
        }
        let symbol = FnName(read_32(bytes, at)?);
        let old_key = read_32(bytes, at.checked_add(32)?)?;
        let tabled = ItemKey(read_u128(bytes, at.checked_add(64)?)?);
        let flags = *bytes.get(at.checked_add(80)?)?;
        if (flags & !(FN_FLAG_CLOSED | FN_FLAG_INDEXED_IN_CSR)) != 0
            || bytes.get(at.checked_add(81)?..at.checked_add(84)?) != Some(&[0u8; 3])
        {
            return None;
        }
        let nlen = usize::try_from(read_u32(bytes, at.checked_add(84)?)?).ok()?;
        at = at.checked_add(fixed_fn)?;
        let end = at.checked_add(nlen)?;
        let name_slice = bytes.get(at..end)?;
        let mut name = with alloc = alloc { Scratch::with_capacity(nlen) };
        with alloc = alloc { name.extend_from_slice(name_slice); }
        at = end;
        with alloc = alloc {
            fns.push(FnEntry {
                symbol,
                old_key,
                now_key: None,
                tabled,
                name,
                closed: (flags & FN_FLAG_CLOSED) != 0,
                indexed_in_csr: (flags & FN_FLAG_INDEXED_IN_CSR) != 0,
            });
        }
    }

    let crates_needed = crate_count.checked_mul(72)?;
    let ws_crates_needed = ws_crate_count.checked_mul(72)?;
    let res_needed = res_count.checked_mul(32)?;
    let fixed_tail = crates_needed.checked_add(ws_crates_needed)?.checked_add(res_needed)?;
    if bytes.len().checked_sub(at)? < fixed_tail {
        return None;
    }
    let mut closed_crates = with alloc = alloc { Scratch::with_capacity(crate_count) };
    for _ in 0..crate_count {
        let prefix = read_8(bytes, at)?;
        let fact = read_32(bytes, at.checked_add(8)?)?;
        let digest = read_32(bytes, at.checked_add(40)?)?;
        at = at.checked_add(72)?;
        with alloc = alloc { closed_crates.push((prefix, fact, digest)); }
    }
    let mut workspace_crates = with alloc = alloc { Scratch::with_capacity(ws_crate_count) };
    for _ in 0..ws_crate_count {
        let prefix = read_8(bytes, at)?;
        let fact = read_32(bytes, at.checked_add(8)?)?;
        let digest = read_32(bytes, at.checked_add(40)?)?;
        at = at.checked_add(72)?;
        with alloc = alloc { workspace_crates.push((prefix, fact, digest)); }
    }
    let mut result_keys = with alloc = alloc { Scratch::with_capacity(res_count) };
    for _ in 0..res_count {
        let k = CasKey(ContentId(read_32(bytes, at)?));
        at = at.checked_add(32)?;
        with alloc = alloc { result_keys.push(k); }
    }

    let fixed_read = 32 + 4 + 4;
    if read_count > bytes.len().checked_sub(at)? / fixed_read {
        return None;
    }
    let mut reads = with alloc = alloc { Scratch::with_capacity(read_count) };
    let mut prev_read: Option<ReadName> = None;
    for _ in 0..read_count {
        if bytes.len().checked_sub(at)? < fixed_read {
            return None;
        }
        let name = ReadName(read_32(bytes, at)?);
        if prev_read.map_or(false, |prev| prev >= name) {
            return None;
        }
        prev_read = Some(name);
        let kind = ReadKind::from_tag(*bytes.get(at.checked_add(32)?)?)?;
        if bytes.get(at.checked_add(33)?..at.checked_add(36)?) != Some(&[0u8; 3]) {
            return None;
        }
        let tlen = usize::try_from(read_u32(bytes, at.checked_add(36)?)?).ok()?;
        at = at.checked_add(fixed_read)?;
        let end = at.checked_add(tlen)?;
        let target_str = core::str::from_utf8(bytes.get(at..end)?).ok()?;
        if matches!(kind, ReadKind::FileBytes | ReadKind::FileStat | ReadKind::DirListing)
            && !is_valid_checkout_rel_path(target_str)
        {
            return None;
        }
        if kind.read_name(target_str) != name {
            return None;
        }
        let target = with alloc = alloc { Covariant::new(String::from_str(target_str), alloc) };
        at = end;
        with alloc = alloc { reads.push(ReadEntry { name, kind, target, now_digest: None }); }
    }

    let csr_offsets_count = csr_item_count.checked_add(1)?;
    let csr_bytes = csr_item_count
        .checked_mul(16)?
        .checked_add(csr_offsets_count.checked_mul(4)?)?
        .checked_add(csr_edge_count.checked_mul(4)?)?;
    if bytes.len().checked_sub(at)? != csr_bytes {
        return None;
    }
    let mut item_keys = with alloc = alloc { Scratch::with_capacity(csr_item_count) };
    let mut prev_item: Option<ItemKey> = None;
    for _ in 0..csr_item_count {
        let item = ItemKey(read_u128(bytes, at)?);
        if prev_item.map_or(false, |prev| prev >= item) {
            return None;
        }
        prev_item = Some(item);
        at = at.checked_add(16)?;
        with alloc = alloc { item_keys.push(item); }
    }
    let mut offsets = with alloc = alloc { Scratch::with_capacity(csr_offsets_count) };
    let mut prev_off = 0u32;
    for idx in 0..csr_offsets_count {
        let off = read_u32(bytes, at)?;
        if idx == 0 && off != 0 {
            return None;
        }
        if off < prev_off {
            return None;
        }
        prev_off = off;
        at = at.checked_add(4)?;
        with alloc = alloc { offsets.push(off); }
    }
    if usize::try_from(prev_off).ok()? != csr_edge_count {
        return None;
    }
    let mut fn_indices = with alloc = alloc { Scratch::with_capacity(csr_edge_count) };
    for _ in 0..csr_edge_count {
        let fn_idx = read_u32(bytes, at)?;
        if usize::try_from(fn_idx).ok()? >= fn_count {
            return None;
        }
        at = at.checked_add(4)?;
        with alloc = alloc { fn_indices.push(fn_idx); }
    }

    Some(DecodedSuiteState {
        cert,
        suite_cert,
        tools_digest,
        head_key,
        postings_key,
        fns,
        closed_crates,
        workspace_crates,
        result_keys,
        reads,
        item_to_fns: ItemToFnsCsr { item_keys, offsets, fn_indices },
    })
}

pub(crate) fn encode_verified(
    suite_cert: [u8; 32],
    closed_crates_digest: [u8; 32],
    closed_pairs: &[([u8; 32], [u8; 32])],
    workspace_pairs: &[([u8; 32], [u8; 32])],
    out: &mut Vec<u8>,
) using alloc: Alloc<'_> {
    let closed_count = closed_pairs.len().min(MOST_VERIFIED_PERSISTED);
    let workspace_count = workspace_pairs.len().min(MOST_VERIFIED_PERSISTED);
    let header_len = 4 + 4 + 32 + 32 + 4 + 4;
    out.reserve(header_len + (closed_count + workspace_count) * 64);
    out.extend_from_slice(&VERIFIED_MAGIC);
    out.extend_from_slice(&VERIFIED_VERSION.to_le_bytes());
    out.extend_from_slice(&suite_cert);
    out.extend_from_slice(&closed_crates_digest);
    out.extend_from_slice(&u32::try_from(closed_count).unwrap_or(u32::MAX).to_le_bytes());
    out.extend_from_slice(&u32::try_from(workspace_count).unwrap_or(u32::MAX).to_le_bytes());
    for &(key, under) in closed_pairs.iter().take(closed_count) {
        out.extend_from_slice(&key);
        out.extend_from_slice(&under);
    }
    for &(key, under) in workspace_pairs.iter().take(workspace_count) {
        out.extend_from_slice(&key);
        out.extend_from_slice(&under);
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum VerifiedDecode {
    Loaded(usize, usize),
    StaleCertificate,
    Corrupt,
}

pub(crate) fn decode_verified_status(
    bytes: &[u8],
    suite_cert: [u8; 32],
    closed_crates_digest: [u8; 32],
    into_closed: &mut Set<([u8; 32], [u8; 32]), FixedState, Alloc<'static>>,
    into_workspace: &mut Set<([u8; 32], [u8; 32]), FixedState, Alloc<'static>>,
) -> VerifiedDecode {
    let header_len = 4 + 4 + 32 + 32 + 4 + 4;
    if bytes.len() < header_len || bytes.get(0..4) != Some(&VERIFIED_MAGIC) {
        return VerifiedDecode::Corrupt;
    }
    let Some(version_bytes) = bytes.get(4..8).and_then(|s| <[u8; 4]>::try_from(s).ok()) else {
        return VerifiedDecode::Corrupt;
    };
    if u32::from_le_bytes(version_bytes) != VERIFIED_VERSION {
        return VerifiedDecode::Corrupt;
    }
    let Some(stored_suite_cert) = bytes.get(8..40) else {
        return VerifiedDecode::Corrupt;
    };
    let Some(stored_closed_digest) = bytes.get(40..72) else {
        return VerifiedDecode::Corrupt;
    };
    let Some(closed_count_bytes) = bytes.get(72..76).and_then(|s| <[u8; 4]>::try_from(s).ok()) else {
        return VerifiedDecode::Corrupt;
    };
    let Some(ws_count_bytes) = bytes.get(76..80).and_then(|s| <[u8; 4]>::try_from(s).ok()) else {
        return VerifiedDecode::Corrupt;
    };
    let Ok(closed_count) = usize::try_from(u32::from_le_bytes(closed_count_bytes)) else {
        return VerifiedDecode::Corrupt;
    };
    let Ok(workspace_count) = usize::try_from(u32::from_le_bytes(ws_count_bytes)) else {
        return VerifiedDecode::Corrupt;
    };
    let Some(total_pairs) = closed_count.checked_add(workspace_count) else {
        return VerifiedDecode::Corrupt;
    };
    let Some(payload) = total_pairs.checked_mul(64) else {
        return VerifiedDecode::Corrupt;
    };
    if bytes.len().checked_sub(header_len) != Some(payload) {
        return VerifiedDecode::Corrupt;
    }
    if stored_closed_digest != closed_crates_digest.as_slice() {
        return VerifiedDecode::StaleCertificate;
    }
    let mut at = header_len;
    let mut loaded_closed = 0usize;
    for _ in 0..closed_count {
        let Some(key) = bytes.get(at..at + 32).and_then(|s| <[u8; 32]>::try_from(s).ok()) else {
            return VerifiedDecode::Corrupt;
        };
        let Some(under) = bytes.get(at + 32..at + 64).and_then(|s| <[u8; 32]>::try_from(s).ok()) else {
            return VerifiedDecode::Corrupt;
        };
        at += 64;
        if into_closed.insert((key, under)) {
            loaded_closed += 1;
        }
    }
    let mut loaded_workspace = 0usize;
    if stored_suite_cert == suite_cert.as_slice() {
        for _ in 0..workspace_count {
            let Some(key) = bytes.get(at..at + 32).and_then(|s| <[u8; 32]>::try_from(s).ok()) else {
                return VerifiedDecode::Corrupt;
            };
            let Some(under) = bytes.get(at + 32..at + 64).and_then(|s| <[u8; 32]>::try_from(s).ok()) else {
                return VerifiedDecode::Corrupt;
            };
            at += 64;
            if into_workspace.insert((key, under)) {
                loaded_workspace += 1;
            }
        }
    }
    VerifiedDecode::Loaded(loaded_closed, loaded_workspace)
}

/// The suite's persisted state, or `Ok(None)` for a miss: no pointer, a pointer whose target was
/// let go (`LentError::TargetGone`, compaction over the cap), an absent record, a record of
/// another tag, or a payload that does not decode. Any other refusal of the store is returned
/// (rule 3), never read as a miss.
fn suite_state_bytes<'m, D: Driver>(
    lent: &'m Lent<D, StoreAlloc>,
    ptr_key: &CasKey,
) -> Result<Option<(CasKey, &'m [u8])>, LentError> {
    let key = match lent.pointed(TestIndex::TAG, ptr_key) {
        Ok(Some(key)) => key,
        Ok(None) | Err(LentError::TargetGone { .. }) => return Ok(None),
        Err(why) => return Err(why),
    };
    Ok(lent.get(&key)?.filter(|lend| lend.tag == TestIndex::TAG).map(|lend| (key, lend.bytes)))
}

/// Read only the identity header. The full suite state is opened once during preparation.
pub(crate) fn prior_suite_certificate<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    checkout: CheckoutHash,
    spec: &crate::test_drive::SuiteSpec<'_>,
    current: [u8; 32],
    tools: [u8; 32],
) -> Result<Option<[u8; 32]>, LentError> {
    let Some(digests) = spec.digests else { return Ok(None) };
    let suite = suite_id(spec.unit, &spec.builder, spec.grants_digest);
    let Some((_, bytes)) = suite_state_bytes(lent, &suite_head_ptr_key(checkout, suite))? else { return Ok(None) };
    if bytes.get(..4) != Some(&STATE_MAGIC)
        || bytes.get(4..8) != Some(STATE_VERSION.to_le_bytes().as_slice())
        || bytes.get(72..104) != Some(tools.as_slice())
        || bytes.get(40..72) == Some(digests.suite_cert.as_slice())
    {
        return Ok(None);
    }
    let prior = bytes.get(8..40).and_then(|bytes| <[u8; 32]>::try_from(bytes).ok());
    Ok(prior.filter(|prior| *prior != current))
}

fn load_suite_state<'a, 'm, D: Driver>(
    lent: &'m Lent<D, StoreAlloc>,
    checkout: CheckoutHash,
    suite: ContentId,
    alloc: Alloc<'a>,
) -> Result<Option<LoadedState<'a, 'm>>, LentError> {
    let ptr_key = suite_head_ptr_key(checkout, suite);
    let Some((state_key, bytes)) = suite_state_bytes(lent, &ptr_key)? else { return Ok(None) };
    let Some(decoded) = decode_suite_state(bytes, alloc) else { return Ok(None) };
    let Some(head_lend) = lent.get(&decoded.head_key)? else { return Ok(None) };
    if head_lend.tag != TestIndex::TAG {
        return Ok(None);
    }
    let Some(postings_lend) = lent.get(&decoded.postings_key)? else { return Ok(None) };
    if postings_lend.tag != TestPostings::TAG {
        return Ok(None);
    }
    let Ok(head) = Head::open(head_lend.bytes) else { return Ok(None) };
    let Ok(postings) = Postings::open(postings_lend.bytes) else { return Ok(None) };
    Ok(Some(LoadedState {
        ptr_key,
        state_key,
        cert: decoded.cert,
        suite_cert: decoded.suite_cert,
        tools_digest: decoded.tools_digest,
        head_key: decoded.head_key,
        postings_key: decoded.postings_key,
        head,
        postings,
        fns: decoded.fns,
        closed_crates: decoded.closed_crates,
        workspace_crates: decoded.workspace_crates,
        result_keys: decoded.result_keys,
        reads: decoded.reads,
        item_to_fns: decoded.item_to_fns,
    }))
}

#[cfg(test)]
mod tests {
    use super::{
        Address, Alloc, Answers, Ask, AtAddress, BuildKeyHasher, Builder, CacheError, CasKey, CheckoutHash,
        CodeKey, CodeSymbol, ContentId, Covariant, EMPTY_READ_SOURCE, EnteredFn, FN_FLAG_CLOSED,
        FN_FLAG_INDEXED_IN_CSR, Filed, FixedState, FnEntry, FnName, Head, ItemKey, Last,
        MOST_EXTRA_RESULT_KEYS, Map, MapOpts, Namespace, NotKept, OpenOpts, PURE_OUTSIDE_SYMBOLS,
        PurityDetail, ReadDigest, ReadEntry, ReadKind, ReadSource, RecordedRead, RelocKind, RunError, RunIds,
        STATE_MAGIC, Scratch, Set, ShouldPanic, Slot, StatKind, StdPurityGrant, String, SuiteDigests, SuiteId,
        SuiteSlot, TestCache, TestCachePlant, TestId, TestIndex, TestRow, TestRun, TestUnit, VERIFIED_MAGIC,
        VERIFIED_STATE_DOMAIN, Verdict, VerifiedCache, VerifiedDecode, VerifiedRead, build_item_to_fns_csr,
        check_datum_purity, check_datum_purity_detail, check_record_purity, check_record_purity_detail,
        check_record_purity_with_grant, checkout_suite_root_id, classify_outside_symbol, compute_address,
        compute_changed_items, decode_suite_state, decode_verified_status, digest_dir_listing, digest_env_var,
        digest_file_bytes, digest_file_stat, digest_workspace_bin, encode_pass_output, encode_suite_state,
        encode_verified, execution_digest, format_purity_detail, grants_digest, instance_key,
        load_suite_state, pass_output_key, prior_suite_certificate, prune_result_keys, read_pass, read_record,
        read_verified, result, result_slot_key, roots, suite_head_name, suite_head_ptr_key, suite_id, test_id,
        test_suite_digests, tools_digest, verified_ptr_key,
    };
    use blaze_keyed::kind::Kind as _;

    #[test]
    fn outside_symbol_classification_separates_pure_and_impure() {
        for pure in [
            "memcpy",
            "malloc",
            "free",
            "sin",
            "asinh",
            "roundeven",
            "memset_pattern16",
            "blaze_poll_page",
            "mach_absolute_time",
            "mach_continuous_time",
            "mach_approximate_time",
            "mach_timebase_info",
            "sched_yield",
            "pthread_yield_np",
            "os_sync_wait_on_address",
            "___chkstk_darwin",
            "__udivti3",
            "_Unwind_Resume",
            "__error",
            "_tlv_bootstrap",
        ] {
            assert_eq!(classify_outside_symbol(pure), Ok(()), "{pure} should be pure");
        }
        for clock in ["clock_gettime", "clock_gettime_nsec_np", "gettimeofday", "time", "nanosleep", "dispatch_time"] {
            assert_eq!(classify_outside_symbol(clock), Err(NotKept::Clock), "{clock} should be Clock");
        }
        for net in ["socket", "connect", "getaddrinfo", "sendto"] {
            assert_eq!(classify_outside_symbol(net), Err(NotKept::Network), "{net} should be Network");
        }
        assert_eq!(classify_outside_symbol("pthread_create"), Err(NotKept::Threads));
        for foreign in [
            "open",
            "openat",
            "stat",
            "fstat",
            "isatty",
            "getenv",
            "arc4random_buf",
            "getrandom",
            "posix_spawn",
            "write",
            "writev",
            "mmap",
            "sysconf",
            "custom_ffi_fn",
        ] {
            assert_eq!(classify_outside_symbol(foreign), Err(NotKept::Foreign), "{foreign} should be Foreign");
        }
    }

    #[test]
    fn prune_result_keys_keeps_all_head_rows_and_caps_undo_history() {
        let alloc = blaze_own::testing::heap().alloc();
        let mk_key = |v: u16| -> CasKey {
            let mut b = [0u8; 32];
            let le = v.to_le_bytes();
            b[0] = le[0];
            b[1] = le[1];
            CasKey(ContentId(b))
        };

        // 80 prior historical keys (0..80) + 20 newly filed keys (80..100) + 3 live head keys (200..203).
        let mut prior: Scratch<'_, CasKey> = with alloc = alloc { Scratch::new() };
        for i in 0u16..80 {
            with alloc = alloc { prior.push(mk_key(i)); }
        }
        let mut newly_a: Scratch<'_, CasKey> = with alloc = alloc { Scratch::new() };
        for i in 80u16..100 {
            with alloc = alloc { newly_a.push(mk_key(i)); }
        }
        let mut newly_b: Scratch<'_, CasKey> = with alloc = alloc { Scratch::new() };
        for i in (80u16..100).rev() {
            with alloc = alloc { newly_b.push(mk_key(i)); }
        }
        let head = [mk_key(202), mk_key(200), mk_key(201)];

        let pruned_a = prune_result_keys(prior.as_slice(), newly_a.as_slice(), &head, MOST_EXTRA_RESULT_KEYS, alloc);
        let pruned_b = prune_result_keys(prior.as_slice(), newly_b.as_slice(), &head, MOST_EXTRA_RESULT_KEYS, alloc);
        // Rule 25: parallel completion order of `newly_filed` must produce identical output.
        assert_eq!(pruned_a.as_slice(), pruned_b.as_slice());
        assert_eq!(pruned_a.len(), MOST_EXTRA_RESULT_KEYS + head.len());
        // Oldest 36 keys (0..36) evicted; newest 64 (36..100) retained; all 3 head keys retained.
        assert!(!pruned_a.as_slice().contains(&mk_key(0)));
        assert!(!pruned_a.as_slice().contains(&mk_key(35)));
        assert!(pruned_a.as_slice().contains(&mk_key(36)));
        assert!(pruned_a.as_slice().contains(&mk_key(99)));
        for h in head {
            assert!(pruned_a.as_slice().contains(&h), "every head key must remain pinned");
        }
        // Even if Head has more than cap rows (e.g., 100 live tests), NONE of the head rows are pruned.
        let mut big_head: Scratch<'_, CasKey> = with alloc = alloc { Scratch::new() };
        for i in 500u16..600 {
            with alloc = alloc { big_head.push(mk_key(i)); }
        }
        let pruned_big = prune_result_keys(prior.as_slice(), &[], big_head.as_slice(), MOST_EXTRA_RESULT_KEYS, alloc);
        assert_eq!(pruned_big.len(), MOST_EXTRA_RESULT_KEYS + big_head.len());
        for h in big_head.iter() {
            assert!(pruned_big.as_slice().contains(h));
        }
    }

    #[test]
    fn suite_state_v4_round_trips_read_catalog_item_to_fns_csr_and_rejects_v3() {
        let alloc = blaze_own::testing::heap().alloc();
        let cert = [0x11u8; 32];
        let suite_cert = [0x12u8; 32];
        let tools = [0x22u8; 32];
        let head_key = CasKey(ContentId([0x33u8; 32]));
        let postings_key = CasKey(ContentId([0x44u8; 32]));
        let mut name0 = with alloc = alloc { Scratch::new() };
        with alloc = alloc { name0.extend_from_slice(&[1, 2, 3, 4]); }
        let mut name1 = with alloc = alloc { Scratch::new() };
        with alloc = alloc { name1.extend_from_slice(&[5, 6, 7, 8, 9]); }
        let mut fns = with alloc = alloc { Scratch::new() };
        with alloc = alloc {
            fns.push(FnEntry {
                symbol: FnName([0x55; 32]),
                old_key: [0x66; 32],
                now_key: Some([0x66; 32]),
                tabled: ItemKey(0x1234),
                name: name0,
                closed: true,
                indexed_in_csr: false,
            });
            fns.push(FnEntry {
                symbol: FnName([0x77; 32]),
                old_key: [0x88; 32],
                now_key: Some([0x88; 32]),
                tabled: ItemKey(0x5678),
                name: name1,
                closed: false,
                indexed_in_csr: true,
            });
        }
        let kept_flags = [(0usize, FN_FLAG_CLOSED), (1usize, FN_FLAG_INDEXED_IN_CSR)];
        let closed_crates = [([1u8; 8], [2u8; 32], [3u8; 32])];
        let ws_crates = [([4u8; 8], [5u8; 32], [6u8; 32])];
        let results = [CasKey(ContentId([0x99u8; 32]))];

        let r0_name = ReadKind::FileBytes.read_name("tests/fixtures/a.json");
        let r1_name = ReadKind::EnvVar.read_name("MY_FIXTURE");
        let mut reads: Scratch<'_, ReadEntry<'_>> = with alloc = alloc { Scratch::new() };
        with alloc = alloc {
            reads.push(ReadEntry {
                name: r0_name,
                kind: ReadKind::FileBytes,
                target: Covariant::new(String::from_str("tests/fixtures/a.json"), alloc),
                now_digest: None,
            });
            reads.push(ReadEntry {
                name: r1_name,
                kind: ReadKind::EnvVar,
                target: Covariant::new(String::from_str("MY_FIXTURE"), alloc),
                now_digest: None,
            });
        }
        let mut kept_reads = [0usize, 1usize];
        kept_reads.sort_unstable_by_key(|&i| reads[i].name);

        let mut edges = with alloc = alloc { Scratch::new() };
        with alloc = alloc { edges.push((ItemKey(0x5678), 1u32)); }
        let csr = build_item_to_fns_csr(edges, alloc);

        let mut bytes: Scratch<'_, u8> = with alloc = alloc { Scratch::new() };
        with alloc = alloc {
            encode_suite_state(
                cert,
                suite_cert,
                tools,
                head_key,
                postings_key,
                fns.as_slice(),
                &kept_flags,
                &closed_crates,
                &ws_crates,
                &results,
                reads.as_slice(),
                &kept_reads,
                &csr,
                &mut bytes,
            );
        }

        let decoded = decode_suite_state(bytes.as_slice(), alloc);
        assert!(decoded.is_some(), "valid SuiteState v4 must decode");
        if let Some(d) = decoded {
            assert_eq!(d.cert, cert);
            assert_eq!(d.suite_cert, suite_cert);
            assert_eq!(d.tools_digest, tools);
            assert_eq!(d.head_key, head_key);
            assert_eq!(d.postings_key, postings_key);
            assert_eq!(d.fns.len(), 2);
            assert_eq!(
                d.fns.first().map(|f| (f.symbol, f.old_key, f.closed, f.indexed_in_csr)),
                Some((FnName([0x55; 32]), [0x66; 32], true, false)),
            );
            assert_eq!(
                d.fns.get(1).map(|f| (f.symbol, f.old_key, f.closed, f.indexed_in_csr)),
                Some((FnName([0x77; 32]), [0x88; 32], false, true)),
            );
            assert_eq!(d.closed_crates.as_slice(), &closed_crates);
            assert_eq!(d.workspace_crates.as_slice(), &ws_crates);
            assert_eq!(d.result_keys.as_slice(), &results);
            assert_eq!(d.reads.len(), 2);
            assert_eq!(d.item_to_fns.lookup(ItemKey(0x5678)), &[1u32]);
            assert_eq!(d.item_to_fns.lookup(ItemKey(0x1234)), &[]);
        }

        // Planted control: v3 version byte must be rejected cleanly so old homes rebuild.
        let mut v3 = with alloc = alloc { Scratch::new() };
        with alloc = alloc { v3.extend_from_slice(bytes.as_slice()); }
        if let Some(ver) = v3.get_mut(4..8) {
            ver.copy_from_slice(&3u32.to_le_bytes());
        }
        assert!(decode_suite_state(v3.as_slice(), alloc).is_none());
    }

    #[cfg(any(target_os = "macos", target_os = "linux"))]
    #[test]
    fn libc_purity_requires_literal_arguments_at_every_call() {
        use blaze_code::a64::{self as arm, Reg};
        use blaze_code::record::Word;
        use blaze_sys::posix::thread::{_SC_NPROCESSORS_ONLN, _SC_PAGESIZE};
        use blaze_tier::record::{Emitted, Reloc, encoded, seal};
        use RelocKind::{Abs64, Branch26, GotPage21, GotPageOff12};

        let alloc = blaze_own::testing::heap().alloc();
        let verify = |name: &str, code: &[u32], sites: &[(u32, RelocKind)], taken: bool, pure: bool| with alloc = alloc {
            let mut rec = Emitted::new_in(alloc);
            let target = rec.outside(name);
            for inst in code {
                rec.code.extend_from_slice(&inst.to_le_bytes());
            }
            rec.relro.extend_from_slice(&[0; 8]);
            for &(at, kind) in sites {
                rec.relocs.push(Reloc { at, kind, target, in_relro: kind == Abs64, addend: 0 });
            }
            if taken {
                rec.words.push(Word { at: 0, target, addend: 0 });
            }
            let sealed = seal(rec).expect("valid synthetic libc call");
            let bytes = encoded(&sealed, alloc);
            let expected = if pure { Ok(()) } else { Err((NotKept::Foreign, PurityDetail::Symbol(name))) };
            assert_eq!(check_record_purity_with_grant(bytes.as_slice(), StdPurityGrant::None), expected, "{name} {code:x?}");
        };
        let x0 = Reg::new(0);
        let x9 = Reg::new(9);
        let bl = arm::BL.1;
        let direct = [(4, Branch26)];
        let got = [(8, GotPage21), (12, GotPageOff12)];
        for selector in [_SC_PAGESIZE, _SC_NPROCESSORS_ONLN] {
            let n = u16::try_from(selector).expect("small host selector");
            verify("sysconf", &[arm::movz_w(x0, n, 0), bl], &direct, false, true);
            // Via a register copy and the emitter's pinned ADRP/LDR/BLR sequence.
            let mut code = [arm::movz(x9, n, 0), arm::mov(x0, x9), 0x9000_0010, 0xf940_0210, arm::BLR_X16];
            verify("sysconf", &code, &got, false, true);
            verify("sysconf", &code, &got[..1], false, false);
            code[4] = arm::BR_X16;
            verify("sysconf", &code, &got, false, false);
            // Baseline pass.rs::constant and ld use the same SP-relative cell.
            verify("sysconf", &[arm::movz(x9, n, 0), 0xf900_07e9, 0xf940_07e0, bl], &[(12, Branch26)], false, true);
        }
        let page = arm::movz(x0, u16::try_from(_SC_PAGESIZE).expect("page selector"), 0);
        for setup in [arm::movz(x0, 0, 0), arm::movz_w(x0, 99, 0), arm::mov(x0, x9)] {
            verify("sysconf", &[setup, bl], &direct, false, false);
        }
        verify("sysconf", &[page, bl], &[], false, false);
        verify("sysconf", &[page, bl], &direct, true, false);
        verify("sysconf", &[page, bl], &[(0, Abs64), (4, Branch26)], false, false);
        verify("sysconf", &[page, bl, bl], &[(4, Branch26), (8, Branch26)], false, false);
        // Forward and backward edges to the call bypass the selector assignment.
        verify("sysconf", &[0xb400_0041, page, bl], &[(8, Branch26)], false, false);
        verify("sysconf", &[page, bl, 0x17ff_ffff], &direct, false, false);
        verify("sysconf", &[page, arm::BR_X16, bl], &[(8, Branch26)], false, false);
        // A branch into another import's BLR lets the incoming x16 jump
        // straight to sysconf, bypassing the selector assignment.
        with alloc = alloc {
            let mut rec = Emitted::new_in(alloc);
            for inst in [0xb400_00a1, page, bl, 0x9000_0010, 0xf940_0210, arm::BLR_X16] {
                rec.code.extend_from_slice(&inst.to_le_bytes());
            }
            let query = rec.outside("sysconf");
            let other = rec.outside("malloc");
            for (at, kind, target) in [(8, Branch26, query), (12, GotPage21, other), (16, GotPageOff12, other)] {
                rec.relocs.push(Reloc { at, kind, target, in_relro: false, addend: 0 });
            }
            let bytes = encoded(&seal(rec).expect("valid mixed import record"), alloc);
            assert_eq!(check_record_purity_detail(bytes.as_slice()), Err((NotKept::Foreign, PurityDetail::Symbol("sysconf"))));
        }
        // ORR SP, XZR, #0xffffffff changes the base of the apparent reload.
        verify("sysconf", &[page, 0xf900_07e0, 0xb240_7fff, 0xf940_07e0, bl], &[(16, Branch26)], false, false);

        let fd = Reg::new(4);
        let offset = Reg::new(5);
        let zero = arm::movz(offset, 0, 0);
        for (value, pass) in [
            (arm::movn_w(fd, 0, 0), true),
            (arm::movn(fd, 0, 0), true),
            (0xb240_7fe4, true),
            (arm::movz(fd, 3, 0), false),
            (arm::mov(fd, x9), false),
        ] {
            verify("mmap", &[value, zero, bl], &[(8, Branch26)], false, pass);
        }
        let anon = arm::movn_w(fd, 0, 0);
        verify("mmap", &[anon, zero, bl], &[(8, Branch26)], true, false);
        verify("mmap", &[anon, arm::movz(offset, 1, 2), bl], &[(8, Branch26)], false, false);
        verify("mmap", &[anon, arm::mov(offset, x9), bl], &[(8, Branch26)], false, false);
        for name in ["munmap", "madvise", "open", "getenv", "pcre2_compile_8"] {
            verify(name, &[page, bl], &direct, false, matches!(name, "munmap" | "madvise"));
        }
        assert!(PURE_OUTSIDE_SYMBOLS.windows(2).all(|pair| pair[0] < pair[1]));
    }

    #[test]
    fn check_record_purity_rejects_bad_bytes_and_aarch64_impure_instructions() {
        assert_eq!(check_record_purity(b"not a code record"), Err(NotKept::Untraced));

        let alloc = blaze_own::testing::heap().alloc();
        let build_record = |code: &[u8], outside: Option<&str>| with alloc = alloc {
            let mut rec = blaze_tier::record::Emitted::new_in(alloc);
            rec.code.extend_from_slice(code);
            if let Some(name) = outside {
                let _ = rec.outside(name);
            }
            let sealed = blaze_tier::record::seal(rec).expect("seal synthetic bzcode10 record");
            blaze_tier::record::encoded(&sealed, alloc)
        };

        // Pure `ret` (0xd65f03c0) + 3 trailing rodata bytes (non-4-aligned total length).
        let pure_with_rodata = [0xc0, 0x03, 0x5f, 0xd6, b'a', b'b', b'c'];
        assert_eq!(check_record_purity(build_record(&pure_with_rodata, None).as_slice()), Ok(()));
        assert_eq!(check_record_purity(build_record(&pure_with_rodata, Some("blaze_poll_page")).as_slice()), Ok(()));
        assert_eq!(check_record_purity(build_record(&pure_with_rodata, Some("clock_gettime")).as_slice()), Err(NotKept::Clock));
        assert_eq!(check_record_purity(build_record(&pure_with_rodata, Some("open")).as_slice()), Err(NotKept::Foreign));

        // `mrs x11, tpidrro_el0` (macOS TLS) + `mrs x11, tpidr_el0` (Linux TLS) + `ret`
        let mut tls_code = with alloc = alloc { Scratch::new() };
        with alloc = alloc {
            tls_code.extend_from_slice(&0xD53B_D06Bu32.to_le_bytes());
            tls_code.extend_from_slice(&0xD53B_D04Bu32.to_le_bytes());
            tls_code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes());
        }
        assert_eq!(check_record_purity(build_record(tls_code.as_slice(), None).as_slice()), Ok(()));

        // `mrs x0, cntvct_el0` -> Clock
        assert_eq!(check_record_purity(build_record(&0xD53B_E040u32.to_le_bytes(), None).as_slice()), Err(NotKept::Clock));
        // `mrs x0, rndr` -> Foreign
        assert_eq!(check_record_purity(build_record(&0xD53B_2400u32.to_le_bytes(), None).as_slice()), Err(NotKept::Foreign));
        // `svc #0x80` -> Foreign
        assert_eq!(check_record_purity(build_record(&0xD400_1001u32.to_le_bytes(), None).as_slice()), Err(NotKept::Foreign));
    }

    #[test]
    fn unreferenced_x86_effects_reject_every_std_grant() {
        use blaze_code::datum::{Datum, Place};
        use blaze_tier::record::{Emitted, encoded, seal_x86_64};

        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            // Pure x86-64 code containing an aligned 4-byte immediate equal to AArch64 `svc #0x80`
            // (`0xd400_1001`) must never trigger AArch64 instruction scanning.
            let mut pure_x86 = Emitted::new_in(alloc);
            pure_x86.code.extend_from_slice(&[0x90, 0x90, 0x90, 0xb8, 0x01, 0x10, 0x00, 0xd4, 0xc3]);
            let pure_bytes = encoded(&seal_x86_64(pure_x86).expect("seal pure x86 leaf"), alloc);
            assert!(read_record(pure_bytes.as_slice()).expect("read pure x86 leaf").is_x86_64());
            assert_eq!(check_record_purity_with_grant(pure_bytes.as_slice(), StdPurityGrant::None), Ok(()));

            for (name, why) in [
                ("__blaze_x86_64_rdtsc", NotKept::Clock),
                ("__blaze_x86_64_rdtscp", NotKept::Clock),
                ("__blaze_x86_64_rdrand", NotKept::Foreign),
                ("__blaze_x86_64_rdseed", NotKept::Foreign),
                ("__blaze_x86_64_syscall", NotKept::Foreign),
                ("__blaze_x86_64_xgetbv", NotKept::Foreign),
                ("__blaze_x86_64_impure_asm", NotKept::Foreign),
            ] {
                let mut rec = Emitted::new_in(alloc);
                rec.code.push(0xc3); // ret
                let _ = rec.outside("memcpy");
                let _ = rec.weak_outside(name);
                let bytes = encoded(&seal_x86_64(rec).expect("seal x86 leaf"), alloc);
                let view = read_record(bytes.as_slice()).expect("read x86 leaf");
                assert!(view.is_x86_64());
                assert_eq!((view.targets(), view.relocs(), view.words()), (2, 0, 0));
                let expected = (why, PurityDetail::WeakOutside(name));
                for grant in [
                    StdPurityGrant::None,
                    StdPurityGrant::StdEnvEnviron,
                    StdPurityGrant::StdFdWrite,
                    StdPurityGrant::StdLinuxTlsDtor,
                ] {
                    let error = check_record_purity_with_grant(bytes.as_slice(), grant).expect_err("impure x86 leaf");
                    assert_eq!(error, expected, "{name} under {grant:?}");
                    assert_eq!(format_purity_detail(error.1, alloc).as_str(), std::format!("weak extern `{name}`").as_str());
                }

                let mut datum = Datum::new_in(Place::ReadOnly, 8, alloc);
                datum.bytes.extend_from_slice(&[0; 8]);
                let _ = datum.weak_outside(name);
                let mut data = Scratch::new();
                datum.seal().expect("seal unreferenced weak target").encode(&mut (&mut *data, alloc));
                assert_eq!(check_datum_purity_detail(&data), Err(expected));
            }
        }
    }

    #[test]
    fn check_record_purity_with_grant_allows_only_audited_std_symbols_and_names_foreign_offender() {
        let alloc = blaze_own::testing::heap().alloc();
        let ret = [0xc0, 0x03, 0x5f, 0xd6];
        let build_record = |outside: &str| with alloc = alloc {
            let mut rec = blaze_tier::record::Emitted::new_in(alloc);
            rec.code.extend_from_slice(&ret);
            let _ = rec.outside(outside);
            let sealed = blaze_tier::record::seal(rec).expect("seal bzcode10 record");
            blaze_tier::record::encoded(&sealed, alloc)
        };
        let build_weak_record = |outside: &str| with alloc = alloc {
            let mut rec = blaze_tier::record::Emitted::new_in(alloc);
            rec.code.extend_from_slice(&ret);
            let _ = rec.weak_outside(outside);
            let sealed = blaze_tier::record::seal(rec).expect("seal weak bzcode10 record");
            blaze_tier::record::encoded(&sealed, alloc)
        };

        // 1. Pure memory/allocator/sync primitives are ALWAYS allowed without any grant.
        for sym in [
            "malloc",
            "free",
            "realloc",
            "calloc",
            "posix_memalign",
            "memcpy",
            "memmove",
            "memset",
            "memcmp",
            "memchr",
            "bcmp",
            "strlen",
            "os_unfair_lock_lock",
            "pthread_key_create",
        ] {
            let rec = build_record(sym);
            assert_eq!(
                check_record_purity_with_grant(rec.as_slice(), StdPurityGrant::None),
                Ok(()),
                "pure runtime primitive `{sym}` must stay cacheable"
            );
        }

        // 2. Without a pinned-toolchain std grant, `_NSGetEnviron`, `environ`, `write`, `writev`,
        //    and all arbitrary C FFI calls (`pcre2_compile_8`, `open`, `getenv`, `CCRandomGenerateBytes`)
        //    MUST be refused AND name the exact offending foreign symbol.
        for sym in [
            "_NSGetEnviron",
            "environ",
            "write",
            "writev",
            "CCRandomGenerateBytes",
            "getrandom",
            "getenv",
            "open",
            "openat",
            "pcre2_compile_8",
        ] {
            let rec = build_record(sym);
            assert_eq!(
                check_record_purity_with_grant(rec.as_slice(), StdPurityGrant::None),
                Err((NotKept::Foreign, PurityDetail::Symbol(sym))),
                "user/ungranted call to `{sym}` must be refused by exact symbol name"
            );
        }
        assert_eq!(
            check_record_purity_detail(build_record("clock_gettime").as_slice()),
            Err((NotKept::Clock, PurityDetail::Symbol("clock_gettime"))),
        );
        assert_eq!(
            check_record_purity_detail(build_record("socket").as_slice()),
            Err((NotKept::Network, PurityDetail::Symbol("socket"))),
        );
        assert_eq!(
            check_record_purity_detail(build_record("pthread_create").as_slice()),
            Err((NotKept::Threads, PurityDetail::Symbol("pthread_create"))),
        );
        let weak_rec = build_weak_record("getrandom");
        assert_eq!(
            check_record_purity_detail(weak_rec.as_slice()),
            Err((NotKept::Untraced, PurityDetail::WeakOutside("getrandom"))),
        );
        assert_eq!(
            format_purity_detail(PurityDetail::WeakOutside("getrandom"), alloc).as_str(),
            "weak extern `getrandom`"
        );

        // 3. `StdPurityGrant::StdEnvEnviron` permits ONLY `_NSGetEnviron`/`environ`, never `getenv`/`open`/`pcre2_compile_8`/`write`.
        assert_eq!(check_record_purity_with_grant(build_record("_NSGetEnviron").as_slice(), StdPurityGrant::StdEnvEnviron), Ok(()));
        assert_eq!(check_record_purity_with_grant(build_record("environ").as_slice(), StdPurityGrant::StdEnvEnviron), Ok(()));
        for refused in ["getenv", "CCRandomGenerateBytes", "write", "open", "pcre2_compile_8"] {
            let rec = build_record(refused);
            assert_eq!(
                check_record_purity_with_grant(rec.as_slice(), StdPurityGrant::StdEnvEnviron),
                Err((NotKept::Foreign, PurityDetail::Symbol(refused))),
                "StdEnvEnviron must never permit `{refused}`"
            );
        }

        // 4. `StdPurityGrant::StdFdWrite` permits ONLY `write`/`writev`, never `open`/`read`/`_NSGetEnviron`/`pcre2_compile_8`.
        assert_eq!(check_record_purity_with_grant(build_record("write").as_slice(), StdPurityGrant::StdFdWrite), Ok(()));
        assert_eq!(check_record_purity_with_grant(build_record("writev").as_slice(), StdPurityGrant::StdFdWrite), Ok(()));
        for refused in ["open", "openat", "read", "_NSGetEnviron", "pcre2_compile_8"] {
            let rec = build_record(refused);
            assert_eq!(
                check_record_purity_with_grant(rec.as_slice(), StdPurityGrant::StdFdWrite),
                Err((NotKept::Foreign, PurityDetail::Symbol(refused))),
                "StdFdWrite must never permit `{refused}`"
            );
        }

        // 5. `StdPurityGrant::StdLinuxTlsDtor` permits ONLY weak extern `__cxa_thread_atexit_impl`,
        //    never unrelated weak externs or ungranted strong foreign symbols; other grants still
        //    reject weak extern `__cxa_thread_atexit_impl`.
        let weak_tls_dtor = build_weak_record("__cxa_thread_atexit_impl");
        assert_eq!(
            check_record_purity_with_grant(weak_tls_dtor.as_slice(), StdPurityGrant::StdLinuxTlsDtor),
            Ok(()),
            "StdLinuxTlsDtor must permit weak extern `__cxa_thread_atexit_impl`"
        );
        for other_grant in [StdPurityGrant::None, StdPurityGrant::StdEnvEnviron, StdPurityGrant::StdFdWrite] {
            assert_eq!(
                check_record_purity_with_grant(weak_tls_dtor.as_slice(), other_grant),
                Err((NotKept::Untraced, PurityDetail::WeakOutside("__cxa_thread_atexit_impl"))),
                "{other_grant:?} must still reject weak extern `__cxa_thread_atexit_impl`"
            );
        }
        for refused_weak in ["getrandom", "memcpy", "blaze_poll_page", "__blaze_environ_walked"] {
            let rec = build_weak_record(refused_weak);
            assert_eq!(
                check_record_purity_with_grant(rec.as_slice(), StdPurityGrant::StdLinuxTlsDtor),
                Err((NotKept::Untraced, PurityDetail::WeakOutside(refused_weak))),
                "StdLinuxTlsDtor must never permit unrelated weak extern `{refused_weak}`"
            );
        }
        for refused_strong in ["write", "environ", "open", "getenv", "pcre2_compile_8"] {
            let rec = build_record(refused_strong);
            assert_eq!(
                check_record_purity_with_grant(rec.as_slice(), StdPurityGrant::StdLinuxTlsDtor),
                Err((NotKept::Foreign, PurityDetail::Symbol(refused_strong))),
                "StdLinuxTlsDtor must never permit strong foreign symbol `{refused_strong}`"
            );
        }
    }

    #[test]
    fn verified_cache_v2_preserves_closed_across_workspace_edit_and_invalidates_on_closed_change() {
        let alloc = blaze_own::testing::heap().alloc();
        let suite_a = [0xaa; 32];
        let suite_edited = [0xbb; 32];
        let closed_a = [0xcc; 32];
        let closed_moved = [0xdd; 32];
        let closed_pairs = [([1u8; 32], [2u8; 32]), ([3u8; 32], [4u8; 32])];
        let ws_pairs = [([5u8; 32], [6u8; 32])];
        let mut bytes = with alloc = alloc { Scratch::new() };
        with alloc = alloc { encode_verified(suite_a, closed_a, &closed_pairs, &ws_pairs, &mut bytes); }

        // 1. Exact match: both closed and workspace verified pairs load.
        let mut loaded_closed = Set::new(blaze_hash::SetOpts { hasher: FixedState, alloc, capacity: None });
        let mut loaded_ws = Set::new(blaze_hash::SetOpts { hasher: FixedState, alloc, capacity: None });
        assert_eq!(decode_verified_status(bytes.as_slice(), suite_a, closed_a, &mut loaded_closed, &mut loaded_ws), VerifiedDecode::Loaded(2, 1));
        assert!(loaded_closed.contains(&([1u8; 32], [2u8; 32])));
        assert!(loaded_closed.contains(&([3u8; 32], [4u8; 32])));
        assert!(loaded_ws.contains(&([5u8; 32], [6u8; 32])));

        // 2. Workspace edit (`suite_cert` moved, `closed_crates_digest` unchanged):
        // all closed/toolchain pairs are preserved in O(1); workspace pairs are invalidated.
        let mut after_ws_closed = Set::new(blaze_hash::SetOpts { hasher: FixedState, alloc, capacity: None });
        let mut after_ws_ws = Set::new(blaze_hash::SetOpts { hasher: FixedState, alloc, capacity: None });
        assert_eq!(
            decode_verified_status(bytes.as_slice(), suite_edited, closed_a, &mut after_ws_closed, &mut after_ws_ws),
            VerifiedDecode::Loaded(2, 0),
        );
        assert!(after_ws_closed.contains(&([1u8; 32], [2u8; 32])));
        assert!(after_ws_closed.contains(&([3u8; 32], [4u8; 32])));
        assert!(after_ws_ws.is_empty(), "workspace edit must invalidate workspace verified entries");

        // 3. Planted control: changing `closed_crates_digest` invalidates BOTH closed and workspace entries.
        let mut stale_closed = Set::new(blaze_hash::SetOpts { hasher: FixedState, alloc, capacity: None });
        let mut stale_ws = Set::new(blaze_hash::SetOpts { hasher: FixedState, alloc, capacity: None });
        assert_eq!(
            decode_verified_status(bytes.as_slice(), suite_a, closed_moved, &mut stale_closed, &mut stale_ws),
            VerifiedDecode::StaleCertificate,
        );
        assert!(stale_closed.is_empty());
        assert!(stale_ws.is_empty());
    }

    #[test]
    fn decode_verified_refuses_previous_v1_layout() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut raw = with alloc = alloc { Scratch::new() };
        with alloc = alloc {
            raw.extend_from_slice(&VERIFIED_MAGIC);
            raw.extend_from_slice(&1u32.to_le_bytes());
            raw.extend_from_slice(&[0xaa; 32]);
            raw.extend_from_slice(&0u32.to_le_bytes());
        }
        let mut closed = Set::new(blaze_hash::SetOpts { hasher: FixedState, alloc, capacity: None });
        let mut ws = Set::new(blaze_hash::SetOpts { hasher: FixedState, alloc, capacity: None });
        assert_eq!(
            decode_verified_status(raw.as_slice(), [0xaa; 32], [0xcc; 32], &mut closed, &mut ws),
            VerifiedDecode::Corrupt,
            "v1 BZTV must be refused, never loaded as v2 pairs",
        );
    }

    #[test]
    fn only_an_absent_pass_slot_is_a_miss() {
        use blaze_cas::plain::Settings;
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use blaze_run::result::Passed;
        use crate::store::plain_place::{Facts, config, open};

        let alloc = blaze_own::testing::heap().alloc();
        let cfg = config(FileName::new("store").expect("a store name"), &Settings::default(), Facts { boot: Some(1), nonce: 1 }, alloc);
        let lent = bstd::test::expect_ok(open(Sim::new(42, Faults::default()), cfg, alloc));
        let test = TestId([7; 32]);
        let address = Address([1; 32]);
        assert_eq!(bstd::test::expect_ok(read_pass(&lent, test, address)), None);
        let bytes = bstd::test::expect_ok(Verdict::Pass(Passed::KEPT).encode(alloc));
        let key = result_slot_key(address, Slot::Pass);
        let _put = bstd::test::expect_ok(lent.put(&key, Namespace::LOCAL, TestRun::TAG, bytes.as_slice()));
        assert_eq!(bstd::test::expect_ok(read_pass(&lent, test, address)), Some(Passed::KEPT));

        let broken = Address([2; 32]);
        let key = result_slot_key(broken, Slot::Pass);
        let _put = bstd::test::expect_ok(lent.put(&key, Namespace::LOCAL, TestRun::TAG, b"bad"));
        match read_pass(&lent, test, broken) {
            Err(RunError::ResultRecord { test: id, slot: Slot::Pass, why: result::ResultError::Short { len: 3, .. } }) => assert_eq!(id, test),
            other => panic!("expected a truncated pass record, got {other:?}"),
        }

        let unkept = Passed::canonical(Err(NotKept::Clock));
        let rejected = bstd::test::expect_ok(Verdict::Pass(unkept).encode(alloc));
        for (at, tag, payload) in [
            (Address([3; 32]), TestIndex::TAG, bytes.as_slice()),
            (Address([4; 32]), TestRun::TAG, rejected.as_slice()),
        ] {
            let key = result_slot_key(at, Slot::Pass);
            let _put = bstd::test::expect_ok(lent.put(&key, Namespace::LOCAL, tag, payload));
            match read_pass(&lent, test, at) {
                Err(RunError::ResultMisfiled { test: id, slot: Slot::Pass }) => assert_eq!(id, test),
                other => panic!("expected a misfiled pass, got {other:?}"),
            }
        }
    }

    /// RULE 3 at the one verified-pairs reader (`read_verified`, behind `TestCache::load_verified`,
    /// `load_verified_by_id` and `VerifiedCache::load_split`): a pointer at a record that does
    /// not decode is refused (`CacheError::Corrupt`), never read as nothing verified. CONTROLS:
    /// no pointer is the one miss (`Ok(None)`), and the same pointer moved to a well-formed
    /// record loads its pair. THE PLANT: the `VerifiedDecode::Corrupt` arm read as `Ok(None)`
    /// (what `TestCache::load_verified` did before) fails the second assertion.
    #[test]
    fn a_verified_record_that_does_not_decode_is_refused_not_a_miss() {
        use blaze_cas::plain::Settings as StoreSettings;
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use crate::store::plain_place::{Facts, config, open};

        let alloc = blaze_own::testing::heap().alloc();
        let cfg = config(FileName::new("store").expect("a store name"), &StoreSettings::default(), Facts { boot: Some(1), nonce: 1 }, alloc);
        let lent = bstd::test::expect_ok(open(Sim::new(41, Faults::default()), cfg, alloc));
        let id = ContentId([0x5a; 32]);
        let cert = [0xa1; 32];
        let mut closed = Set::new(blaze_hash::SetOpts { hasher: FixedState, alloc, capacity: None });
        let mut ws = Set::new(blaze_hash::SetOpts { hasher: FixedState, alloc, capacity: None });

        // Matched by variant with the rest bound (as plain_place_tests.rs does): `matches!`'s `_` arm drops a
        // must-handle `LentError` unread.
        match read_verified(&lent, id, cert, cert, &mut closed, &mut ws) {
            Ok(None) => {}
            other => panic!("no pointer is a miss: {:?}", other.map(|read| read.is_some())),
        }

        let junk: &[u8] = b"not a BZTV record";
        let junk_key = CasKey(ContentId::of(VERIFIED_STATE_DOMAIN, junk));
        let _put = bstd::test::expect_ok(lent.put(&junk_key, Namespace::LOCAL, TestIndex::TAG, junk));
        let _pointed = bstd::test::expect_ok(lent.point(TestIndex::TAG, &verified_ptr_key(id), &junk_key));
        match read_verified(&lent, id, cert, cert, &mut closed, &mut ws) {
            Err(CacheError::Corrupt(_)) => {}
            other => panic!("a record that does not decode must be refused, not read as nothing verified: {:?}", other.map(|read| read.is_some())),
        }

        let mut good = with alloc = alloc { Scratch::new() };
        with alloc = alloc { encode_verified(cert, cert, &[([1; 32], [2; 32])], &[], &mut good); }
        let good_key = CasKey(ContentId::of(VERIFIED_STATE_DOMAIN, good.as_slice()));
        let _put = bstd::test::expect_ok(lent.put(&good_key, Namespace::LOCAL, TestIndex::TAG, good.as_slice()));
        let _pointed = bstd::test::expect_ok(lent.point(TestIndex::TAG, &verified_ptr_key(id), &good_key));
        match read_verified(&lent, id, cert, cert, &mut closed, &mut ws) {
            Ok(Some(VerifiedRead { loaded: (1, 0), .. })) => {}
            Ok(Some(VerifiedRead { loaded, .. })) => panic!("a well-formed record loaded {loaded:?}, not its one closed pair"),
            Ok(None) => panic!("a well-formed record under today's certificate read as a miss"),
            Err(why) => panic!("a well-formed record refused: {why}"),
        }
    }

    #[test]
    fn check_datum_purity_separates_pure_and_foreign_datums() {
        assert_eq!(check_datum_purity(b"not a datum"), Err(NotKept::Untraced));

        let alloc = blaze_own::testing::heap().alloc();
        let build_datum = |outside: Option<&str>| with alloc = alloc {
            let mut d = blaze_code::datum::Datum::new_in(blaze_code::datum::Place::ReadOnly, 8, alloc);
            d.bytes.extend_from_slice(&[0u8; 8]);
            if let Some(name) = outside {
                let target = d.outside(name);
                d.words.push(blaze_code::record::Word { at: 0, target, addend: 0 });
            }
            let sealed = d.seal().expect("seal synthetic Datum");
            let mut out = Scratch::new();
            sealed.encode(&mut (&mut *out, alloc));
            out
        };

        assert_eq!(check_datum_purity(&build_datum(None)), Ok(()));
        assert_eq!(check_datum_purity(&build_datum(Some("memcpy"))), Ok(()));
        assert_eq!(check_datum_purity(&build_datum(Some("clock_gettime"))), Err(NotKept::Clock));
        assert_eq!(check_datum_purity(&build_datum(Some("secp256k1_ecdsa_verify"))), Err(NotKept::Foreign));
    }

    #[test]
    fn check_purity_rejects_weak_outside_even_when_allowlisted() {
        let alloc = blaze_own::testing::heap().alloc();
        // Pure `ret` (0xd65f03c0).
        let pure_code = 0xD65F_03C0u32.to_le_bytes();
        let build_record = |name: &str, weak: bool| with alloc = alloc {
            let mut rec = blaze_tier::record::Emitted::new_in(alloc);
            rec.code.extend_from_slice(&pure_code);
            if weak {
                let _ = rec.weak_outside(name);
            } else {
                let _ = rec.outside(name);
            }
            let sealed = blaze_tier::record::seal(rec).expect("seal synthetic bzcode10 record");
            blaze_tier::record::encoded(&sealed, alloc)
        };
        let build_datum = |name: &str, weak: bool| with alloc = alloc {
            let mut d = blaze_code::datum::Datum::new_in(blaze_code::datum::Place::ReadOnly, 8, alloc);
            d.bytes.extend_from_slice(&[0u8; 8]);
            let target = if weak { d.weak_outside(name) } else { d.outside(name) };
            d.words.push(blaze_code::record::Word { at: 0, target, addend: 0 });
            let sealed = d.seal().expect("seal synthetic Datum");
            let mut out = Scratch::new();
            sealed.encode(&mut (&mut *out, alloc));
            out
        };

        // Allowlisted symbols remain cacheable under strong `Space::Outside`,
        // but MUST be rejected as unkeyed (`NotKept::Untraced`) under `Space::WeakOutside`.
        for name in ["memcpy", "blaze_poll_page", "__cxa_thread_atexit_impl"] {
            assert_eq!(
                check_record_purity(build_record(name, false).as_slice()),
                Ok(()),
                "control: strong allowlisted symbol {name} must stay cacheable in CodeRecord",
            );
            assert_eq!(
                check_record_purity(build_record(name, true).as_slice()),
                Err(NotKept::Untraced),
                "weak allowlisted symbol {name} must be rejected as unkeyed in CodeRecord",
            );
            assert_eq!(
                check_datum_purity(&build_datum(name, false)),
                Ok(()),
                "control: strong allowlisted symbol {name} must stay cacheable in Datum",
            );
            assert_eq!(
                check_datum_purity(&build_datum(name, true)),
                Err(NotKept::Untraced),
                "weak allowlisted symbol {name} must be rejected as unkeyed in Datum",
            );
        }

        // Linker/launcher-synthesized `__dso_handle` is unconditionally non-null and immutable
        // across all Linux/macOS test runs (used via `extern_weak` in Linux `std` TLS destructors),
        // so both strong and weak references stay cacheable.
        assert_eq!(
            check_record_purity(build_record("__dso_handle", false).as_slice()),
            Ok(()),
            "strong __dso_handle must be cacheable in CodeRecord",
        );
        assert_eq!(
            check_record_purity(build_record("__dso_handle", true).as_slice()),
            Ok(()),
            "weak __dso_handle must be cacheable in CodeRecord",
        );
        assert_eq!(
            check_datum_purity(&build_datum("__dso_handle", false)),
            Ok(()),
            "strong __dso_handle must be cacheable in Datum",
        );
        assert_eq!(
            check_datum_purity(&build_datum("__dso_handle", true)),
            Ok(()),
            "weak __dso_handle must be cacheable in Datum",
        );
    }

    #[test]
    fn decode_state_refuses_previous_v1_layout() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut raw = with alloc = alloc { Scratch::new() };
        with alloc = alloc {
            raw.extend_from_slice(&STATE_MAGIC);
            raw.extend_from_slice(&1u32.to_le_bytes());
            raw.extend_from_slice(&0u32.to_le_bytes());
        }
        assert!(decode_suite_state(&raw, alloc).is_none(), "v1 SuiteState must be rejected so v3 rebuilds cleanly");
    }

    #[test]
    fn decode_state_refuses_previous_v2_layout() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut raw = with alloc = alloc { Scratch::new() };
        with alloc = alloc {
            raw.extend_from_slice(&STATE_MAGIC);
            raw.extend_from_slice(&2u32.to_le_bytes());
            // Full 152-byte v2 header with 0 fns, 0 results, 0 closed crates.
            raw.extend_from_slice(&[0u8; 32 * 4 + 4 * 4]);
        }
        assert!(decode_suite_state(&raw, alloc).is_none(), "v2 SuiteState must be rejected so v3 rebuilds cleanly");
    }

    #[test]
    fn verified_cache_split_preserves_closed_across_cert_edits_and_invalidates_on_closed_digest_change() {
        let alloc = blaze_own::testing::heap().alloc();
        let closed_pair = ([0x11; 32], [0x22; 32]);
        let ws_pair = ([0x33; 32], [0x44; 32]);
        let cert1 = [0xa1; 32];
        let cert2 = [0xa2; 32];
        let closed_digest1 = [0xb1; 32];
        let closed_digest2 = [0xb2; 32];

        let mut encoded = with alloc = alloc { Scratch::new() };
        with alloc = alloc { encode_verified(cert1, closed_digest1, &[closed_pair], &[ws_pair], &mut encoded); }

        // 1. Exact cert + closed_digest: loads BOTH closed and workspace pairs.
        let mut cache_same = VerifiedCache::new(alloc);
        assert_eq!(
            decode_verified_status(&encoded, cert1, closed_digest1, &mut cache_same.closed, &mut cache_same.workspace),
            VerifiedDecode::Loaded(1, 1),
        );
        assert!(cache_same.contains(CodeKey(ContentId(closed_pair.0)), CodeKey(ContentId(closed_pair.1))));
        assert!(cache_same.contains(CodeKey(ContentId(ws_pair.0)), CodeKey(ContentId(ws_pair.1))));

        // 2. Workspace edit (cert changed, closed_digest unchanged): closed pair SURVIVES,
        // workspace pair is DISCARDED, and closed_contents contains ONLY closed_pair.1.
        let mut cache_ws_edit = VerifiedCache::new(alloc);
        assert_eq!(
            decode_verified_status(&encoded, cert2, closed_digest1, &mut cache_ws_edit.closed, &mut cache_ws_edit.workspace),
            VerifiedDecode::Loaded(1, 0),
        );
        assert!(cache_ws_edit.contains(CodeKey(ContentId(closed_pair.0)), CodeKey(ContentId(closed_pair.1))));
        assert!(!cache_ws_edit.contains(CodeKey(ContentId(ws_pair.0)), CodeKey(ContentId(ws_pair.1))));
        let contents = cache_ws_edit.closed_contents(alloc);
        assert!(contents.contains(&closed_pair.1));
        assert!(!contents.contains(&ws_pair.1));

        // 3. Invalidation control (closed_digest changed): BOTH closed and workspace are rejected.
        let mut cache_stale = VerifiedCache::new(alloc);
        assert_eq!(
            decode_verified_status(&encoded, cert1, closed_digest2, &mut cache_stale.closed, &mut cache_stale.workspace),
            VerifiedDecode::StaleCertificate,
        );
        assert!(cache_stale.closed.is_empty());
        assert!(cache_stale.workspace.is_empty());
    }

    #[test]
    fn test_cache_commit_and_save_verified_keep_code_records_across_gc() {
        use core::time::Duration;
        use blaze_cas::plain::{GRACE_NS, LEASE_NS, Liveness, Settings as StoreSettings};
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use blaze_ladder::code_records::{CodeClass, CodeStore, entry_of};
        use blaze_cli_store_ops::code_store::HomeCodeStore;
        use crate::store::plain_place::{Facts, after_answer, config, open, test_cx};

        let run_case = |pin_code: bool| -> (usize, usize, usize) {
            let alloc = blaze_own::testing::heap().alloc();
            let open_proc = |sim: Sim, nonce: u64| {
                let mut cfg = config(
                    FileName::new("store").expect("dir"),
                    &StoreSettings::default(),
                    Facts { boot: Some(1), nonce },
                    alloc,
                );
                cfg.liveness = Liveness::Reached;
                open(sim, cfg, alloc).expect("open store")
            };
            let code_key = |tag: &'static str, n: u32| CodeKey(ContentId::of(tag, &n.to_le_bytes()));
            let payload = |n: u32| -> std::vec::Vec<u8> {
                (0..1024).map(|i| n.wrapping_mul(131).wrapping_add(i).to_le_bytes()[0]).collect()
            };
            let content_key = |bytes: &[u8]| CodeKey(ContentId::of("test gc code content", bytes));

            let sim = Sim::new(91, Faults::default());
            let lent = open_proc(sim, 1);

            let mut codes = HomeCodeStore::new(&lent);
            let mut ws_pairs: Scratch<'_, ([u8; 32], [u8; 32])> = with alloc = alloc { Scratch::new() };
            let mut closed_pairs: Scratch<'_, ([u8; 32], [u8; 32])> = with alloc = alloc { Scratch::new() };
            for i in 0..6u32 {
                let bytes = payload(i);
                let ck = content_key(&bytes);
                let ik = code_key("test ws prog key", i);
                codes.put(CodeClass::Program, ck, &bytes).expect("put prog");
                codes.point(CodeClass::Program, ik, ck).expect("point prog");
                with alloc = alloc { ws_pairs.push((ik.0.0, ck.0.0)); }
            }
            for i in 100..104u32 {
                let bytes = payload(i);
                let ck = content_key(&bytes);
                let ik = code_key("test tc key", i);
                codes.put(CodeClass::Toolchain, ck, &bytes).expect("put tc");
                codes.point(CodeClass::Toolchain, ik, ck).expect("point tc");
                with alloc = alloc { closed_pairs.push((ik.0.0, ck.0.0)); }
            }
            // Also a standalone non-pointer special entry (`getter` / `ender` style).
            let special_bytes = payload(200);
            let special_key = code_key("test special entry", 200);
            codes.put(CodeClass::Program, special_key, &special_bytes).expect("put special");

            let reached = codes.reached();
            let tc_made = codes.toolchain_made();
            drop(codes);

            let suite_id = ContentId::of("test gc suite id", b"tempo-e2e/deferred");
            let cert = crate::start_list::Certificate::for_tests([0x55; 32]);
            if pin_code {
                // Simulate a `!slot.dirty` foreign-code suite (like `tempo-e2e`) committing
                // verified pairs + reached special code keys + toolchain writes.
                let mut slot = SuiteSlot {
                    id: suite_id,
                    suite_cert: [0x55; 32],
                    closed_crates_digest: [0x66; 32],
                    head: Head::EMPTY,
                    loaded_postings_key: None,
                    loaded_root_keys: with alloc = alloc { Scratch::new() },
                    fns: with alloc = alloc { Scratch::new() },
                    fn_index: Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc, capacity: None }),
                    reads: with alloc = alloc { Scratch::new() },
                    read_index: Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc, capacity: None }),
                    result_keys: with alloc = alloc { Scratch::new() },
                    new_result_keys: with alloc = alloc { Scratch::new() },
                    new_head: None,
                    new_postings: None,
                    dirty: false,
                    loaded_verified_keys: None,
                    loaded_verified_code_keys: with alloc = alloc { Scratch::new() },
                    verified_to_save: None,
                    extra_code_keys: with alloc = alloc { Scratch::new() },
                };
                // Also include a pre-swept/absent pair to prove `cas_key_held` skips it cleanly
                // without triggering a holed-root refusal.
                let mut closed_with_absent = with alloc = alloc { Scratch::new() };
                with alloc = alloc { closed_with_absent.extend_from_slice(closed_pairs.as_slice()); }
                with alloc = alloc { closed_with_absent.push(([0xde; 32], [0xad; 32])); }
                slot.verified_to_save = Some((closed_with_absent, ws_pairs));
                let mut suites = with alloc = alloc { Scratch::new() };
                with alloc = alloc { suites.push(Some(slot)); }
                let mut tc = TestCache {
                    lent: &lent,
                    checkout: CheckoutHash::DEFAULT,
                    cert: *cert.bytes(),
                    tools_digest: [0x77; 32],
                    toolchain: Some(blaze_toolchain::PINNED),
                    toolchain_code_keys: with alloc = alloc { Scratch::new() },
                    suites,
                    owners: with alloc = alloc { Scratch::new() },
                    read_source: &EMPTY_READ_SOURCE,
                    rehashed_fns: 0,
                    plant: TestCachePlant::None,
                    alloc,
                };
                tc.record_code_keys(SuiteId(0), reached.iter().copied(), tc_made.iter().copied());
                let empty_ids = RunIds::empty_for_tests();
                tc.commit(&empty_ids).expect("TestCache::commit");
            } else {
                // Control (rule 23): pre-fix behavior that pinned ONLY `[vptr_key, vstate_key]`
                // without pinning any code records.
                let mut vbytes: Scratch<'_, u8> = with alloc = alloc { Scratch::new() };
                with alloc = alloc { encode_verified([0x55; 32], [0x66; 32], closed_pairs.as_slice(), ws_pairs.as_slice(), &mut vbytes); }
                let vstate_key = CasKey(ContentId::of(VERIFIED_STATE_DOMAIN, vbytes.as_slice()));
                let vptr_key = verified_ptr_key(suite_id);
                lent.put(&vstate_key, Namespace::LOCAL, TestIndex::TAG, vbytes.as_slice()).expect("put vstate");
                lent.point(TestIndex::TAG, &vptr_key, &vstate_key).expect("point vptr");
                roots::keep_test_suite(&lent, &suite_id, &[vptr_key, vstate_key]).expect("pre-fix root");
            }

            after_answer(&test_cx(), &lent, 0).expect("commit lent");
            let mut sim = lent.into_store().into_driver();

            // Run two full GC compaction rounds past lease + grace.
            sim.advance(Duration::from_nanos(LEASE_NS.max(GRACE_NS)) + Duration::from_secs(60));
            let gc1 = open_proc(sim, 2);
            let _ = gc1.compact_foreground(32).expect("gc1");
            let mut sim = gc1.into_store().into_driver();
            sim.advance(Duration::from_nanos(GRACE_NS) + Duration::from_secs(60));
            let gc2 = open_proc(sim, 3);
            let _ = gc2.compact_foreground(32).expect("gc2");
            let sim = gc2.into_store().into_driver();

            // Reopen and verify survival.
            let verify = open_proc(sim, 4);
            let codes = HomeCodeStore::new(&verify);
            let mut ws_hits = 0usize;
            for i in 0..6u32 {
                if entry_of(&codes, code_key("test ws prog key", i)).expect("read ws") == Some(payload(i).as_slice()) {
                    ws_hits += 1;
                }
            }
            let mut tc_hits = 0usize;
            for i in 100..104u32 {
                if entry_of(&codes, code_key("test tc key", i)).expect("read tc") == Some(payload(i).as_slice()) {
                    tc_hits += 1;
                }
            }
            let special_hit = usize::from(
                entry_of(&codes, special_key).expect("read special") == Some(special_bytes.as_slice()),
            );
            (ws_hits, tc_hits, special_hit)
        };

        assert_eq!(
            run_case(true),
            (6, 4, 1),
            "TestCache::commit must keep all program, toolchain, and special code records alive across GC",
        );
        assert_eq!(
            run_case(false),
            (0, 0, 0),
            "control: without code record pinning, background GC sweeps every compiled test code record",
        );
    }

    struct MemReadSource<'a> {
        files: &'a [(&'a str, &'a [u8])],
        stats: &'a [(&'a str, Option<(StatKind, u64, bool)>)],
        dirs: &'a [(&'a str, &'a [&'a str])],
        envs: &'a [(&'a str, &'a str)],
        bins: &'a [(&'a str, [u8; 32])],
        alloc: Alloc<'a>,
    }

    impl ReadSource for MemReadSource<'_> {
        fn eval(&self, kind: ReadKind, target: &str) -> Option<ReadDigest> {
            match kind {
                ReadKind::FileBytes => {
                    let found = self.files.iter().find(|(p, _)| *p == target).map(|(_, b)| *b);
                    Some(digest_file_bytes(found))
                }
                ReadKind::FileStat => {
                    let found = self.stats.iter().find(|(p, _)| *p == target).and_then(|(_, s)| *s);
                    Some(digest_file_stat(found))
                }
                ReadKind::DirListing => {
                    let found = self.dirs.iter().find(|(p, _)| *p == target).map(|(_, entries)| *entries);
                    Some(digest_dir_listing(found, self.alloc))
                }
                ReadKind::EnvVar => {
                    const TEST_SECRET: crate::store::env_secret::EnvSecret =
                        crate::store::env_secret::EnvSecret::from_bytes([0xA5; 32]);
                    let found = self.envs.iter().find(|(k, _)| *k == target).map(|(_, v)| *v);
                    Some(digest_env_var(&TEST_SECRET, found))
                }
                ReadKind::WorkspaceBin => {
                    let found = self.bins.iter().find(|(k, _)| *k == target).map(|(_, d)| *d);
                    Some(digest_workspace_bin(found))
                }
            }
        }
    }

    fn test_builder_for_cache() -> Builder {
        let producer = blaze_ids::producer::Producers::for_tests(b"test_cache v2")
            .get::<blaze_ids::producer::CodeBuilder>();
        let isa = blaze_emit::Isa {
            arch: blaze_emit::Arch::Arm64,
            os: blaze_emit::Os::MacOs,
            lse: true,
        };
        let Ok(builder) = crate::run_parent::builder_for(
            "2024",
            blaze_ladder::run::OverflowChecks::On,
            blaze_ladder::run::Panic::Unwind,
            producer,
            isa,
        ) else {
            panic!("builder_for must succeed");
        };
        builder
    }

    /// Proves:
    /// (a) Two worktrees (`wt-a`, `wt-b`) writing `Slot::Pass` at the same `Address` with
    ///     different `CheckoutKey` and `micros` produce byte-identical empty-capture
    ///     pass records (ZERO `LentError::TwoValues`).
    /// (b) Per-checkout head pointers (`test.head.<checkout>.<suite_id>`) isolate each worktree's
    ///     mutable `(BZTH, BZPS, BZTS)` state so `wt-b` never overwrites `wt-a`'s head while both
    ///     share the global pass record.
    #[test]
    fn two_worktrees_share_empty_capture_pass_without_two_values_or_head_clobber() {
        use blaze_cas::plain::Settings as StoreSettings;
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use blaze_run::CheckoutKey;
        use blaze_run::head::{HeadRow, encode as encode_head};
        use blaze_run::postings::encode as encode_postings;
        use blaze_run::result::Passed;
        use crate::store::plain_place::{Facts, after_answer, config, open, test_cx};

        let alloc = blaze_own::testing::heap().alloc();
        let open_store = |sim: Sim, nonce: u64| {
            let Some(name) = FileName::new("store") else { panic!("store name") };
            let cfg = config(name, &StoreSettings::default(), Facts { boot: Some(1), nonce }, alloc);
            let Ok(lent) = open(sim, cfg, alloc) else { panic!("open store") };
            lent
        };
        let lent = open_store(Sim::new(201, Faults::default()), 1);

        let wt_a = CheckoutHash::of_path("/Users/dev/wt-a");
        let wt_b = CheckoutHash::of_path("/Users/dev/wt-b");
        let suite = ContentId::of("test wt suite", b"pkg/tests");
        assert_ne!(suite_head_ptr_key(wt_a, suite), suite_head_ptr_key(wt_b, suite));
        assert_ne!(checkout_suite_root_id(wt_a, suite), checkout_suite_root_id(wt_b, suite));
        assert!(suite_head_name(wt_a, suite, alloc).starts_with("test.head."));

        let test_id = TestId([0x42; 32]);
        let fn_sym = FnName([0x55; 32]);
        let fn_key = [0x66; 32];
        let address = compute_address(test_id, &[(fn_sym, fn_key)], &[]);
        let slot_key = result_slot_key(address, Slot::Pass);

        // Worktree A encodes & puts pass with CheckoutKey(0xAA), micros=123.
        let Ok(bytes_a) = Verdict::Pass(Passed { run: CheckoutKey([0xAA; 32]), micros: 123, kept: Ok(()), output: None }).encode(alloc) else {
            panic!("encode wt_a pass");
        };
        // Worktree B encodes & puts pass with CheckoutKey(0xBB), micros=999_999.
        let Ok(bytes_b) = Verdict::Pass(Passed { run: CheckoutKey([0xBB; 32]), micros: 999_999, kept: Ok(()), output: None }).encode(alloc) else {
            panic!("encode wt_b pass");
        };
        assert_eq!(bytes_a.len(), result::PASS_LEN);
        assert_eq!(bytes_a.as_slice(), bytes_b.as_slice());

        // Writing BOTH into the shared CAS store under the same `slot_key` succeeds with ZERO TwoValues!
        bstd::test::expect_ok(lent.put(&slot_key, Namespace::LOCAL, TestRun::TAG, bytes_a.as_slice()));
        bstd::test::expect_ok(lent.put(&slot_key, Namespace::LOCAL, TestRun::TAG, bytes_b.as_slice()));

        // Commit distinct per-checkout heads (`wt_a` has micros=123, `wt_b` has micros=999_999).
        let asks = [Ask::Fn(fn_sym)];
        let Ok(head_a) = encode_head(&[HeadRow { test: test_id, last: Last::Passed { address }, micros: 123, asks: &asks }], &[], alloc) else {
            panic!("head_a");
        };
        let Ok(head_b) = encode_head(&[HeadRow { test: test_id, last: Last::Passed { address }, micros: 999_999, asks: &asks }], &[], alloc) else {
            panic!("head_b");
        };
        let Ok(postings) = encode_postings(&[(Ask::Fn(fn_sym), test_id)], alloc) else { panic!("postings") };

        let commit_head = |checkout: CheckoutHash, head_bytes: &[u8]| {
            let mut slot = SuiteSlot {
                id: suite,
                suite_cert: [0x11; 32],
                closed_crates_digest: [0x22; 32],
                head: Head::EMPTY,
                loaded_postings_key: None,
                loaded_root_keys: with alloc = alloc { Scratch::new() },
                fns: with alloc = alloc { Scratch::new() },
                fn_index: Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc, capacity: None }),
                reads: with alloc = alloc { Scratch::new() },
                read_index: Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc, capacity: None }),
                result_keys: with alloc = alloc { Scratch::new() },
                new_result_keys: with alloc = alloc { Scratch::new() },
                new_head: None,
                new_postings: None,
                dirty: false,
                loaded_verified_keys: None,
                loaded_verified_code_keys: with alloc = alloc { Scratch::new() },
                verified_to_save: None,
                extra_code_keys: with alloc = alloc { Scratch::new() },
            };
            slot.fn_index.insert(fn_sym.0, 0);
            with alloc = alloc {
                slot.fns.push(FnEntry {
                    symbol: fn_sym,
                    old_key: fn_key,
                    now_key: Some(fn_key),
                    tabled: ItemKey(1),
                    name: Scratch::new(),
                    closed: false,
                    indexed_in_csr: false,
                });
            }
            let mut suites = with alloc = alloc { Scratch::new() };
            with alloc = alloc { suites.push(Some(slot)); }
            let mut cache = TestCache {
                lent: &lent,
                checkout,
                cert: [0x11; 32],
                tools_digest: [0x33; 32],
                toolchain: None,
                toolchain_code_keys: with alloc = alloc { Scratch::new() },
                suites,
                owners: with alloc = alloc { Scratch::new() },
                read_source: &EMPTY_READ_SOURCE,
                rehashed_fns: 0,
                plant: TestCachePlant::None,
                alloc,
            };
            bstd::test::expect_ok(cache.head(SuiteId(0), head_bytes));
            bstd::test::expect_ok(cache.postings(SuiteId(0), postings.as_slice()));
            bstd::test::expect_ok(cache.commit(&RunIds::empty_for_tests()));
        };

        commit_head(wt_a, head_a.as_slice());
        commit_head(wt_b, head_b.as_slice());
        bstd::test::expect_ok(after_answer(&test_cx(), &lent, 0));

        // Reopen and prove BOTH worktrees kept their own independent heads (`micros` preserved!)
        // while reading the exact same shared pass record.
        let lent2 = open_store(lent.into_store().into_driver(), 2);
        let Ok(Some(loaded_a)) = load_suite_state(&lent2, wt_a, suite, alloc) else { panic!("wt_a head missing") };
        let Ok(Some(loaded_b)) = load_suite_state(&lent2, wt_b, suite, alloc) else { panic!("wt_b head missing") };
        assert_eq!(loaded_a.head.row(test_id).map(|r| r.kept.micros), Some(123));
        assert_eq!(loaded_b.head.row(test_id).map(|r| r.kept.micros), Some(999_999));
        let Ok(Some(pass_lend)) = lent2.get(&slot_key) else { panic!("shared pass missing") };
        assert_eq!(pass_lend.bytes.len(), 16);
        assert_eq!(result::open(pass_lend.bytes), Ok(Verdict::Pass(Passed::KEPT)));
    }

    /// Proves:
    /// (a) Fixture file (`FileBytes`), `FileStat` `(kind, len, exec_bit)` (invariant to mtime/inode!),
    ///     `DirListing`, `EnvVar`, and `WorkspaceBin` digests flow through `ReadCatalog` (`BZTS` v4),
    ///     `Answers::answer`, `TestCache::open_with` (`Head::moved_reads`), and `TestCache::look`.
    /// (b) Editing a fixture file or `env::var` invalidates ONLY the reading test while the pure
    ///     sibling stays cached; reverting hits `TestCache::look`.
    /// (c) Planted bug `TestCachePlant::IgnoreReadDigest` is caught by the oracle!
    /// (d) Impure `NotKept::Clock` (`CLOCK_REALTIME`) refuses filing and always reruns.
    #[test]
    fn read_catalog_invalidates_only_reading_test_catches_planted_bug_and_clock_is_not_kept() {
        use blaze_cas::plain::Settings as StoreSettings;
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use blaze_run::head::{HeadRow, encode as encode_head};
        use blaze_run::postings::encode as encode_postings;
        use blaze_run::result::{FileError, Passed};
        use crate::run_names::TestRows;
        use crate::store::plain_place::{Facts, after_answer, config, open, test_cx};

        let alloc = blaze_own::testing::heap().alloc();
        let open_store = |sim: Sim, nonce: u64| {
            let Some(name) = FileName::new("store") else { panic!("store name") };
            let cfg = config(name, &StoreSettings::default(), Facts { boot: Some(1), nonce }, alloc);
            let Ok(lent) = open(sim, cfg, alloc) else { panic!("open store") };
            lent
        };

        // FileStat invariance: only (kind, len, exec_bit) matter — changing exec_bit or len moves digest.
        assert_eq!(
            digest_file_stat(Some((StatKind::File, 42, false))),
            digest_file_stat(Some((StatKind::File, 42, false))),
        );
        assert_ne!(
            digest_file_stat(Some((StatKind::File, 42, false))),
            digest_file_stat(Some((StatKind::File, 42, true))),
            "exec_bit change must move FileStat digest",
        );
        assert_ne!(
            digest_file_stat(Some((StatKind::File, 42, false))),
            digest_file_stat(Some((StatKind::File, 43, false))),
            "len change must move FileStat digest",
        );

        let lent = open_store(Sim::new(202, Faults::default()), 1);
        let builder = test_builder_for_cache();
        let unit = TestUnit {
            at: 0,
            key: blaze_id::CrateItemKey(ContentId([0x71; 32])),
            package: "fixture_pkg",
            target: "tests",
            tests: TestRows::Main(blaze_id::ItemKey(ContentId([0x72; 32]))),
            edition: blaze_surface::Edition::E2024,
            expose_bins: false,
        };
        let digests = SuiteDigests { suite_cert: [0x11; 32], closed_crates_digest: [0x22; 32] };
        let specs = [crate::test_drive::SuiteSpec { unit, builder, digests: Some(digests), grants_digest: grants_digest(None) }];
        let cert = crate::start_list::Certificate::for_tests([0x11; 32]);
        let tools_digest = [0x33; 32];
        let checkout = CheckoutHash::of_path("/work/wt-reads");
        let empty_ids = RunIds::empty_for_tests();

        let test_reader = TestId([0xA1; 32]);
        let test_pure = TestId([0xA2; 32]);
        let test_clock = TestId([0xA3; 32]);
        let fn_reader = FnName([0xB1; 32]);
        let fn_pure = FnName([0xB2; 32]);
        let fn_clock = FnName([0xB3; 32]);
        let r_file = ReadKind::FileBytes.read_name("tests/data.json");
        let r_env = ReadKind::EnvVar.read_name("FIXTURE_MODE");

        // 1. Cold run: record entered fns + reads, answer digests, file canonical passes, commit BZTS v4.
        let src_v1 = MemReadSource {
            files: &[("tests/data.json", b"{\"v\":1}")],
            stats: &[],
            dirs: &[],
            envs: &[("FIXTURE_MODE", "strict")],
            bins: &[],
            alloc,
        };
        let (mut cache1, _, _, _) = TestCache::open_with(
            &lent,
            &specs,
            &empty_ids,
            &cert,
            tools_digest,
            OpenOpts { checkout, changed_items: None, reads: &src_v1, plant: TestCachePlant::None },
            alloc,
        )
        .expect("open_with v1");
        let mk_fn = |symbol: FnName, code_key: [u8; 32], id: u128| EnteredFn {
            symbol,
            code_key,
            tabled: ItemKey(id),
            name: with alloc = alloc { Scratch::new() },
        };
        cache1.record_entered(
            SuiteId(0),
            &[
                mk_fn(fn_reader, [0xC1; 32], 1),
                mk_fn(fn_pure, [0xC2; 32], 2),
                mk_fn(fn_clock, [0xC3; 32], 3),
            ],
        );
        cache1.record_reads(
            SuiteId(0),
            &[
                RecordedRead { kind: ReadKind::FileBytes, target: with alloc = alloc { Covariant::new(String::from_str("tests/data.json"), alloc) } },
                RecordedRead { kind: ReadKind::EnvVar, target: with alloc = alloc { Covariant::new(String::from_str("FIXTURE_MODE"), alloc) } },
            ],
        );
        let mut reader_digests = with alloc = alloc { Scratch::new() };
        let (addr_reader_v1, _) = with alloc = alloc {
            cache1.answer(SuiteId(0), test_reader, &[fn_reader], &[r_file, r_env], &mut reader_digests).expect("answer test_reader")
        };
        assert_eq!(reader_digests.len(), 2, "both read digests must be answered");
        let mut pure_digests = with alloc = alloc { Scratch::new() };
        let (addr_pure, _) = with alloc = alloc {
            cache1.answer(SuiteId(0), test_pure, &[fn_pure], &[], &mut pure_digests).expect("answer test_pure")
        };
        let Ok(pass_bytes) = Verdict::Pass(Passed::KEPT).encode(alloc) else { panic!("encode pass") };
        bstd::test::expect_ok(cache1.file(SuiteId(0), test_reader, addr_reader_v1, Slot::Pass, pass_bytes.as_slice()));
        bstd::test::expect_ok(cache1.file(SuiteId(0), test_pure, addr_pure, Slot::Pass, pass_bytes.as_slice()));

        // Impure CLOCK_REALTIME test is refused by `result::file` and stored as `Last::NotKept(NotKept::Clock)`.
        assert_eq!(
            result::file(test_clock, Address([0x99; 32]), &AtAddress::EMPTY, &Verdict::Pass(Passed::canonical(Err(NotKept::Clock)))),
            Err(FileError::NotKept { test: test_clock, why: NotKept::Clock }),
        );

        let reader_asks = [Ask::Fn(fn_reader), Ask::Read(r_file), Ask::Read(r_env)];
        let pure_asks = [Ask::Fn(fn_pure)];
        let clock_asks = [Ask::Fn(fn_clock)];
        let Ok(head_bytes) = encode_head(
            &[
                HeadRow { test: test_reader, last: Last::Passed { address: addr_reader_v1 }, micros: 10, asks: &reader_asks },
                HeadRow { test: test_pure, last: Last::Passed { address: addr_pure }, micros: 5, asks: &pure_asks },
                HeadRow { test: test_clock, last: Last::NotKept(NotKept::Clock), micros: 7, asks: &clock_asks },
            ],
            reader_digests.as_slice(),
            alloc,
        ) else {
            panic!("encode head");
        };
        let Ok(post_bytes) = encode_postings(
            &[
                (Ask::Fn(fn_reader), test_reader),
                (Ask::Read(r_file), test_reader),
                (Ask::Read(r_env), test_reader),
                (Ask::Fn(fn_pure), test_pure),
                (Ask::Fn(fn_clock), test_clock),
            ],
            alloc,
        ) else {
            panic!("encode postings");
        };
        bstd::test::expect_ok(cache1.head(SuiteId(0), head_bytes.as_slice()));
        bstd::test::expect_ok(cache1.postings(SuiteId(0), post_bytes.as_slice()));
        bstd::test::expect_ok(cache1.commit(&empty_ids));
        bstd::test::expect_ok(after_answer(&test_cx(), &lent, 0));

        // 2. Cold reboot + edit `tests/data.json` (even with `same_cert`!): ONLY `r_file` moves ->
        //    `test_reader` misses `look`, `test_pure` stays cached, `test_clock` is NotKept(Clock).
        let lent2 = open_store(lent.into_store().into_driver(), 2);
        let src_v2 = MemReadSource {
            files: &[("tests/data.json", b"{\"v\":2}")],
            stats: &[],
            dirs: &[],
            envs: &[("FIXTURE_MODE", "strict")],
            bins: &[],
            alloc,
        };
        let (cache2, heads2, postings2, moved2) = TestCache::open_with(
            &lent2,
            &specs,
            &empty_ids,
            &cert,
            tools_digest,
            OpenOpts { checkout, changed_items: None, reads: &src_v2, plant: TestCachePlant::None },
            alloc,
        )
        .expect("open_with v2");
        assert_eq!(moved2.as_slice(), &[Ask::Read(r_file)], "only edited fixture file ask must move");
        let mut affected = blaze_run::guarded::GuardedVec::new_in(alloc);
        postings2[0].tests_of(Ask::Read(r_file), &mut affected);
        assert_eq!(affected.as_slice(), &[test_reader], "only reading test is affected by fixture edit");
        assert!(!bstd::test::expect_ok(cache2.look(SuiteId(0), test_reader)), "edited fixture misses BZTR cache");
        assert!(bstd::test::expect_ok(cache2.look(SuiteId(0), test_pure)), "pure sibling stays cached");
        assert_eq!(heads2[0].row(test_clock).map(|r| r.kept.last), Some(Last::NotKept(NotKept::Clock)));

        // 3. Edit `FIXTURE_MODE` env var -> ONLY `r_env` moves -> `test_reader` misses.
        let src_env_v2 = MemReadSource {
            files: &[("tests/data.json", b"{\"v\":1}")],
            stats: &[],
            dirs: &[],
            envs: &[("FIXTURE_MODE", "loose")],
            bins: &[],
            alloc,
        };
        let (cache_env, _, _, moved_env) = TestCache::open_with(
            &lent2,
            &specs,
            &empty_ids,
            &cert,
            tools_digest,
            OpenOpts { checkout, changed_items: None, reads: &src_env_v2, plant: TestCachePlant::None },
            alloc,
        )
        .expect("open_with env_v2");
        assert_eq!(moved_env.as_slice(), &[Ask::Read(r_env)]);
        assert!(!bstd::test::expect_ok(cache_env.look(SuiteId(0), test_reader)));
        assert!(bstd::test::expect_ok(cache_env.look(SuiteId(0), test_pure)));

        // 4. Undo fixture & env back to v1 -> `TestCache::look` recomputes exact Address and HITS!
        let (cache_undo, _, _, moved_undo) = TestCache::open_with(
            &lent2,
            &specs,
            &empty_ids,
            &cert,
            tools_digest,
            OpenOpts { checkout, changed_items: None, reads: &src_v1, plant: TestCachePlant::None },
            alloc,
        )
        .expect("open_with undo");
        assert!(moved_undo.is_empty());
        assert!(bstd::test::expect_ok(cache_undo.look(SuiteId(0), test_reader)));

        // 5. Planted-bug control (`IgnoreReadDigest`): when read digests are dropped from
        //    `compute_address`, editing `tests/data.json` falsely produces the SAME address!
        let addr_planted_v1 = compute_address(test_reader, &[(fn_reader, [0xC1; 32])], &[]);
        let ok_pass = Verdict::Pass(Passed::KEPT).encode(alloc);
        if let Ok(bytes) = ok_pass {
            bstd::test::expect_ok(lent2.put(&result_slot_key(addr_planted_v1, Slot::Pass), Namespace::LOCAL, TestRun::TAG, bytes.as_slice()));
        }
        let (cache_planted, _, _, _) = TestCache::open_with(
            &lent2,
            &specs,
            &empty_ids,
            &cert,
            tools_digest,
            OpenOpts { checkout, changed_items: None, reads: &src_v2, plant: TestCachePlant::IgnoreReadDigest },
            alloc,
        )
        .expect("open_with planted");
        assert!(
            bstd::test::expect_ok(cache_planted.look(SuiteId(0), test_reader)),
            "planted bug control: ignoring read digest falsely hits stale pass after fixture edit",
        );
    }

    /// Proves `O(edited_items)` `TestCache::open_with` via `BZTS` v4's `item_to_fns` CSR:
    /// on a 64-function suite where 1 workspace item changes, `TestCache::open_with` re-hashes
    /// ONLY 1 function (instead of all 64!), and catches `TestCachePlant::SkipChangedItemIndex`.
    #[test]
    fn suite_certificate_delta_rehashes_only_touched_fns() {
        use blaze_cas::plain::Settings as StoreSettings;
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use blaze_drive::{Cell as DriveCell, Kind, Name, Tool};
        use blaze_id::CrateItemKey;
        use blaze_run::head::{HeadRow, encode as encode_head};
        use blaze_run::postings::encode as encode_postings;
        use blaze_run::result::Passed;
        use blaze_toolchain::ToolchainId;
        use crate::run_ids::{
            Answer as IdsAnswer, Asked as IdsAsked, BodyFacts, BodyReads, BodyScratch, ByNeed, Checked,
            CrateTable, Most, Place, Proof, ProofFold, ReadableRunIds, ReadsFrom, RunIdsError, Seen, Today, Unread,
            WorkspaceBody,
        };
        use crate::run_names::TestRows;
        use crate::store::plain_place::{Facts, after_answer, config, open, test_cx};

        const S0: u8 = 0x51;
        const N_FNS: usize = 64;

        fn item_of(idx: usize) -> ItemKey {
            let mut b = [0u8; 16];
            b[0..8].copy_from_slice(&[S0; 8]);
            b[15] = u8::try_from(idx + 1).unwrap_or(u8::MAX);
            ItemKey(u128::from_be_bytes(b))
        }
        fn inst_name(item: ItemKey) -> [u8; 20] {
            let mut out = [0u8; 20];
            out[..16].copy_from_slice(&item.0.to_le_bytes());
            out
        }

        struct OneCrate;
        impl CrateTable<'static> for OneCrate {
            fn len(&self) -> usize { 1 }
            fn key(&self, _at: usize) -> CrateItemKey { CrateItemKey(ContentId([S0; 32])) }
            fn name(&self, _at: usize) -> &'static str { "big_suite" }
            fn place(&self, _at: usize) -> Place { Place::Checkout }
            fn each_dep(&self, _at: usize, _each: &mut dyn FnMut(usize)) {}
        }
        struct StandingProofs;
        impl BodyReads for StandingProofs {
            fn proof(&self, check: Name, _most: u32) -> Result<Proof, Unread> {
                let mut fold = ProofFold::new(check);
                let digest = ContentId([0x33; 32]);
                fold.read(&[0x12; 32], &digest, &digest);
                Ok(fold.finish())
            }
        }
        struct CleanAns;
        impl Today for CleanAns {
            fn out(&self, _name: Name) -> Result<Option<ContentId>, blaze_engine::last::LastError> {
                Ok(Some(ContentId([0x77; 32])))
            }
            fn cell(&self, _name: Name, _cell: DriveCell) -> Option<ContentId> {
                None
            }
        }
        impl IdsAnswer for CleanAns {
            fn open(
                &mut self,
                _cx: &bstd::Cx,
                _name: Name,
                _seen: &mut dyn FnMut(Seen<'_>) -> Result<(), RunIdsError<'static>>,
            ) -> Result<bool, RunIdsError<'static>> {
                Ok(false)
            }
            fn skipped(&self, _file: Name) -> bool {
                false
            }
            fn body(
                &mut self,
                _cx: &bstd::Cx,
                _check: Name,
                _tool: Tool,
                known: Option<(ContentId, Name)>,
                out: &mut BodyScratch<'_>,
            ) -> Result<Option<BodyFacts>, RunIdsError<'static>> {
                out.clear();
                let Some((text, file)) = known else { return Ok(None) };
                Ok(Some(BodyFacts { key: text, checked: Checked::Clean, text, file }))
            }
        }

        let alloc = blaze_own::testing::heap().alloc();
        let cx = test_cx();
        let tools: [Tool; blaze_drive::key::KINDS] = core::array::from_fn(|i| Tool(ContentId([u8::try_from(i).unwrap_or(0); 32])));
        let td = tools_digest(&tools);
        let builder = test_builder_for_cache();
        let proofs = StandingProofs;
        let asked1 = IdsAsked::default();
        let asked2 = IdsAsked::default();

        fn mk_ids<'a>(
            cx: &bstd::Cx,
            tools: &[Tool; blaze_drive::key::KINDS],
            edited_idx: Option<usize>,
            proofs: &'a StandingProofs,
            asked: &'a IdsAsked,
            alloc: Alloc<'a>,
            bump: blaze_own::Bump<'a>,
        ) -> ReadableRunIds<'a> {
            let file = Name::file(b"src/lib.rs");
            let mut bodies = with alloc = alloc { Scratch::with_capacity(N_FNS) };
            for i in 0..N_FNS {
                let mut chk_bytes = [0x40u8; 32];
                chk_bytes[0] = u8::try_from(i).unwrap_or(0);
                let mut text_bytes = [0x10u8; 32];
                text_bytes[0] = u8::try_from(i).unwrap_or(0);
                if edited_idx == Some(i) {
                    text_bytes[1] = 0xFE;
                }
                with alloc = alloc {
                    bodies.push(WorkspaceBody {
                        item: item_of(i),
                        check: Name::new(Kind::BodyCheck, ContentId(chk_bytes)),
                        text: ContentId(text_bytes),
                        file,
                    });
                }
            }
            let mut ans = CleanAns;
            let Ok(raw) = RunIds::new(cx, ToolchainId(blaze_toolchain::PINNED.0), &OneCrate, tools, bodies.as_slice(), &[], &mut ans, None, Most::USUAL, bump) else {
                panic!("RunIds::new");
            };
            let Ok(ids) = raw.reading::<ByNeed>(ReadsFrom::new(proofs, asked, Most::USUAL)) else { panic!("reading") };
            ids
        }

        let ids1 = mk_ids(&cx, &tools, None, &proofs, &asked1, alloc, blaze_own::testing::bump());
        let ids2 = mk_ids(&cx, &tools, Some(17), &proofs, &asked2, alloc, blaze_own::testing::bump());

        let open_store = |sim: Sim, nonce: u64| {
            let Some(name) = FileName::new("store") else { panic!("store") };
            let cfg = config(name, &StoreSettings::default(), Facts { boot: Some(1), nonce }, alloc);
            let Ok(lent) = open(sim, cfg, alloc) else { panic!("open") };
            lent
        };
        let lent1 = open_store(Sim::new(203, Faults::default()), 1);

        let unit = TestUnit {
            at: 0,
            key: CrateItemKey(ContentId([S0; 32])),
            package: "big_suite",
            target: "lib",
            tests: TestRows::Main(blaze_id::ItemKey(ContentId([0x88; 32]))),
            edition: blaze_surface::Edition::E2024,
            expose_bins: false,
        };
        let specs1 = [crate::test_drive::SuiteSpec {
            unit,
            builder,
            digests: Some(test_suite_digests(unit.key, &builder, &ids1, td)),
            grants_digest: grants_digest(None),
        }];
        let specs2 = [crate::test_drive::SuiteSpec {
            unit,
            builder,
            digests: Some(test_suite_digests(unit.key, &builder, &ids2, td)),
            grants_digest: grants_digest(None),
        }];
        let cert1 = crate::start_list::Certificate::for_tests([0xA1; 32]);
        let cert2 = crate::start_list::Certificate::for_tests([0xA2; 32]);
        let checkout = CheckoutHash::of_path("/work/wt-csr");

        // 1. Cold commit with 64 distinct workspace functions.
        let (mut cache1, _, _, _) = TestCache::open_with(
            &lent1,
            &specs1,
            &ids1,
            &cert1,
            td,
            OpenOpts { checkout, changed_items: None, reads: &EMPTY_READ_SOURCE, plant: TestCachePlant::None },
            alloc,
        )
        .expect("open_with csr1");
        let mut asks_storage: Scratch<'_, [Ask; 1]> = with alloc = alloc { Scratch::with_capacity(N_FNS) };
        let mut head_rows = with alloc = alloc { Scratch::with_capacity(N_FNS) };
        let mut post_pairs = with alloc = alloc { Scratch::with_capacity(N_FNS) };
        let Ok(pass_bytes) = Verdict::Pass(Passed::KEPT).encode(alloc) else { panic!("pass") };
        for i in 0..N_FNS {
            let item = item_of(i);
            let mut sym_b = [0u8; 32];
            sym_b[0] = 0xD0;
            sym_b[1] = u8::try_from(i).unwrap_or(0);
            let sym = FnName(sym_b);
            let iname = inst_name(item);
            let Some(ck) = instance_key(CodeSymbol(sym.0), item, &iname, &ids1, &builder, &builder.producer, alloc).map(|k| k.0.0) else {
                panic!("instance_key {i}");
            };
            let mut name_vec = with alloc = alloc { Scratch::with_capacity(iname.len()) };
            with alloc = alloc { name_vec.extend_from_slice(&iname); }
            cache1.record_entered(SuiteId(0), &[EnteredFn { symbol: sym, code_key: ck, tabled: item, name: name_vec }]);
            let mut tid_b = [0u8; 32];
            tid_b[0] = 0xE0;
            tid_b[1] = u8::try_from(i).unwrap_or(0);
            let tid = TestId(tid_b);
            let addr = compute_address(tid, &[(sym, ck)], &[]);
            bstd::test::expect_ok(cache1.file(SuiteId(0), tid, addr, Slot::Pass, pass_bytes.as_slice()));
            with alloc = alloc { asks_storage.push([Ask::Fn(sym)]); }
            with alloc = alloc { post_pairs.push((Ask::Fn(sym), tid)); }
        }
        for i in 0..N_FNS {
            let mut tid_b = [0u8; 32];
            tid_b[0] = 0xE0;
            tid_b[1] = u8::try_from(i).unwrap_or(0);
            let tid = TestId(tid_b);
            let mut sym_b = [0u8; 32];
            sym_b[0] = 0xD0;
            sym_b[1] = u8::try_from(i).unwrap_or(0);
            let sym = FnName(sym_b);
            let item = item_of(i);
            let iname = inst_name(item);
            let Some(ck) = instance_key(CodeSymbol(sym.0), item, &iname, &ids1, &builder, &builder.producer, alloc).map(|k| k.0.0) else {
                panic!("ck2");
            };
            let addr = compute_address(tid, &[(sym, ck)], &[]);
            with alloc = alloc { head_rows.push(HeadRow { test: tid, last: Last::Passed { address: addr }, micros: 1, asks: &asks_storage[i] }); }
        }
        let Ok(hbytes) = encode_head(head_rows.as_slice(), &[], alloc) else { panic!("head") };
        let Ok(pbytes) = encode_postings(post_pairs.as_slice(), alloc) else { panic!("postings") };
        bstd::test::expect_ok(cache1.head(SuiteId(0), hbytes.as_slice()));
        bstd::test::expect_ok(cache1.postings(SuiteId(0), pbytes.as_slice()));
        bstd::test::expect_ok(cache1.commit(&ids1));
        bstd::test::expect_ok(after_answer(&cx, &lent1, 0));

        // 2. The edited tree's RunIds are already available. Get the baseline from the stored
        // suite and apply its delta, so only fn 17 is re-hashed and reported as moved.
        let lent2 = open_store(lent1.into_store().into_driver(), 2);
        assert_eq!(
            prior_suite_certificate(&lent2, checkout, &specs2[0], *cert2.bytes(), td).expect("suite certificate"),
            Some(*cert1.bytes()),
        );
        let changed = [item_of(17)];
        let (cache2, _, _, moved2) = TestCache::open_with(
            &lent2,
            &specs2,
            &ids2,
            &cert2,
            td,
            OpenOpts { checkout, changed_items: Some(&|prior| (prior == *cert1.bytes()).then_some(changed.as_slice())), reads: &EMPTY_READ_SOURCE, plant: TestCachePlant::None },
            alloc,
        )
        .expect("open_with csr2");
        let mut expected_sym = [0u8; 32];
        expected_sym[0] = 0xD0;
        expected_sym[1] = 17;
        assert_eq!(cache2.rehashed_fns(), 1, "O(edited_items): must re-hash ONLY the 1 touched function, not all {N_FNS}");
        assert_eq!(moved2.as_slice(), &[Ask::Fn(FnName(expected_sym))]);

        let (stale, _, _, stale_moved) = TestCache::open_with(
            &lent2,
            &specs2,
            &ids2,
            &cert2,
            td,
            OpenOpts { checkout, changed_items: Some(&|prior| (prior == *cert2.bytes()).then_some(&[][..])), reads: &EMPTY_READ_SOURCE, plant: TestCachePlant::None },
            alloc,
        )
        .expect("open_with unrelated delta");
        assert_eq!(stale.rehashed_fns(), N_FNS, "an unrelated delta cannot certify any workspace function");
        assert_eq!(stale_moved.as_slice(), moved2.as_slice());

        // 3. Planted-bug control (`SkipChangedItemIndex`): skipping the CSR misses the edited fn!
        let (cache_planted, _, _, moved_planted) = TestCache::open_with(
            &lent2,
            &specs2,
            &ids2,
            &cert2,
            td,
            OpenOpts { checkout, changed_items: Some(&|prior| (prior == *cert1.bytes()).then_some(changed.as_slice())), reads: &EMPTY_READ_SOURCE, plant: TestCachePlant::SkipChangedItemIndex },
            alloc,
        )
        .expect("open_with csr planted");
        assert_eq!(cache_planted.rehashed_fns(), 0);
        assert!(moved_planted.is_empty(), "planted bug control: skipping CSR misses edited function 17");
    }

    /// Reboot-proof `Sim` DST for `compute_changed_items` + `O(edited_items)` `TestCache::open_with`
    /// + edit-and-revert `BZTR` hit across store close/reopen boundaries.
    #[test]
    fn reboot_proof_changed_items_edit_and_revert_hits_bztr() {
        use blaze_cas::plain::Settings as StoreSettings;
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use blaze_drive::{Cell as DriveCell, Kind, Name, Tool};
        use blaze_id::CrateItemKey;
        use blaze_run::head::{HeadRow, encode as encode_head};
        use blaze_run::postings::encode as encode_postings;
        use blaze_run::result::Passed;
        use blaze_toolchain::ToolchainId;
        use crate::run_ids::{
            Answer as IdsAnswer, Asked as IdsAsked, BodyFacts, BodyReads, BodyScratch, ByNeed, Checked,
            CrateTable, Most, Place, Proof, ProofFold, ReadableRunIds, ReadsFrom, ReuseOracle, RunIdsError, Seen,
            Today, Unread, WorkspaceBody,
        };
        use crate::run_names::TestRows;
        use crate::store::plain_place::{Facts, after_answer, config, open, test_cx};

        const S0: u8 = 0x62;
        const N_FNS: usize = 32;

        fn item_of(idx: usize) -> ItemKey {
            let mut b = [0u8; 16];
            b[0..8].copy_from_slice(&[S0; 8]);
            b[15] = u8::try_from(idx + 1).unwrap_or(u8::MAX);
            ItemKey(u128::from_be_bytes(b))
        }
        fn inst_name(item: ItemKey) -> [u8; 20] {
            let mut out = [0u8; 20];
            out[..16].copy_from_slice(&item.0.to_le_bytes());
            out
        }

        struct OneCrate;
        impl CrateTable<'static> for OneCrate {
            fn len(&self) -> usize { 1 }
            fn key(&self, _at: usize) -> CrateItemKey { CrateItemKey(ContentId([S0; 32])) }
            fn name(&self, _at: usize) -> &'static str { "revert_suite" }
            fn place(&self, _at: usize) -> Place { Place::Checkout }
            fn each_dep(&self, _at: usize, _each: &mut dyn FnMut(usize)) {}
        }
        struct StandingProofs;
        impl BodyReads for StandingProofs {
            fn proof(&self, check: Name, _most: u32) -> Result<Proof, Unread> {
                let mut fold = ProofFold::new(check);
                let digest = ContentId([0x44; 32]);
                fold.read(&[0x19; 32], &digest, &digest);
                Ok(fold.finish())
            }
        }
        struct CleanAns;
        impl Today for CleanAns {
            fn out(&self, _name: Name) -> Result<Option<ContentId>, blaze_engine::last::LastError> {
                Ok(Some(ContentId([0x77; 32])))
            }
            fn cell(&self, _name: Name, _cell: DriveCell) -> Option<ContentId> { None }
        }
        impl IdsAnswer for CleanAns {
            fn open(&mut self, _cx: &bstd::Cx, _name: Name, _seen: &mut dyn FnMut(Seen<'_>) -> Result<(), RunIdsError<'static>>) -> Result<bool, RunIdsError<'static>> {
                Ok(false)
            }
            fn skipped(&self, _file: Name) -> bool { false }
            fn body(&mut self, _cx: &bstd::Cx, _check: Name, _tool: Tool, known: Option<(ContentId, Name)>, out: &mut BodyScratch<'_>) -> Result<Option<BodyFacts>, RunIdsError<'static>> {
                out.clear();
                let Some((text, file)) = known else { return Ok(None) };
                Ok(Some(BodyFacts { key: text, checked: Checked::Clean, text, file }))
            }
        }
        struct ExactOracle {
            dirty_check: Option<Name>,
        }
        impl ReuseOracle for ExactOracle {
            fn unchanged(&self, name: Name) -> bool {
                self.dirty_check != Some(name)
            }
        }

        let alloc = blaze_own::testing::heap().alloc();
        let cx = test_cx();
        let tools: [Tool; blaze_drive::key::KINDS] = core::array::from_fn(|i| Tool(ContentId([u8::try_from(i).unwrap_or(0); 32])));
        let td = tools_digest(&tools);
        let builder = test_builder_for_cache();
        let proofs = StandingProofs;
        let asked1 = IdsAsked::default();
        let asked2 = IdsAsked::default();
        let asked3 = IdsAsked::default();

        fn mk_ids<'a>(
            cx: &bstd::Cx,
            tools: &[Tool; blaze_drive::key::KINDS],
            edited_idx: Option<usize>,
            proofs: &'a StandingProofs,
            asked: &'a IdsAsked,
            alloc: Alloc<'a>,
            bump: blaze_own::Bump<'a>,
        ) -> ReadableRunIds<'a> {
            let file = Name::file(b"src/lib.rs");
            let mut bodies = with alloc = alloc { Scratch::with_capacity(N_FNS) };
            for i in 0..N_FNS {
                let mut chk_bytes = [0x45u8; 32];
                chk_bytes[0] = u8::try_from(i).unwrap_or(0);
                let mut text_bytes = [0x15u8; 32];
                text_bytes[0] = u8::try_from(i).unwrap_or(0);
                if edited_idx == Some(i) {
                    text_bytes[1] = 0xFD;
                }
                with alloc = alloc {
                    bodies.push(WorkspaceBody {
                        item: item_of(i),
                        check: Name::new(Kind::BodyCheck, ContentId(chk_bytes)),
                        text: ContentId(text_bytes),
                        file,
                    });
                }
            }
            let mut ans = CleanAns;
            let Ok(raw) = RunIds::new(cx, ToolchainId(blaze_toolchain::PINNED.0), &OneCrate, tools, bodies.as_slice(), &[], &mut ans, None, Most::USUAL, bump) else {
                panic!("RunIds::new");
            };
            let Ok(ids) = raw.reading::<ByNeed>(ReadsFrom::new(proofs, asked, Most::USUAL)) else { panic!("reading") };
            ids
        }

        let ids1 = mk_ids(&cx, &tools, None, &proofs, &asked1, alloc, blaze_own::testing::bump());
        let ids2 = mk_ids(&cx, &tools, Some(9), &proofs, &asked2, alloc, blaze_own::testing::bump());
        let ids3 = mk_ids(&cx, &tools, None, &proofs, &asked3, alloc, blaze_own::testing::bump());

        let mut chk9 = [0x45u8; 32];
        chk9[0] = 9;
        let oracle = ExactOracle { dirty_check: Some(Name::new(Kind::BodyCheck, ContentId(chk9))) };
        let changed12 = compute_changed_items(&ids1, &ids2, &oracle, None, alloc).expect("delta from v1");
        assert_eq!(changed12.as_slice(), &[item_of(9)], "compute_changed_items must identify only edited item 9");
        let changed23 = compute_changed_items(&ids2, &ids3, &oracle, None, alloc).expect("delta from v2");
        assert_eq!(changed23.as_slice(), &[item_of(9)], "revert must identify only reverted item 9");

        let open_store = |sim: Sim, boot: u64, nonce: u64| {
            let Some(name) = FileName::new("store") else { panic!("store") };
            let cfg = config(name, &StoreSettings::default(), Facts { boot: Some(boot), nonce }, alloc);
            let Ok(lent) = open(sim, cfg, alloc) else { panic!("open") };
            lent
        };
        let lent1 = open_store(Sim::new(301, Faults::default()), 1, 1);

        let unit = TestUnit {
            at: 0,
            key: CrateItemKey(ContentId([S0; 32])),
            package: "revert_suite",
            target: "lib",
            tests: TestRows::Main(blaze_id::ItemKey(ContentId([0x89; 32]))),
            edition: blaze_surface::Edition::E2024,
            expose_bins: false,
        };
        let gd = grants_digest(None);
        let specs1 = [crate::test_drive::SuiteSpec { unit, builder, digests: Some(test_suite_digests(unit.key, &builder, &ids1, td)), grants_digest: gd }];
        let specs2 = [crate::test_drive::SuiteSpec { unit, builder, digests: Some(test_suite_digests(unit.key, &builder, &ids2, td)), grants_digest: gd }];
        let cert1 = crate::start_list::Certificate::for_tests([0xB1; 32]);
        let cert2 = crate::start_list::Certificate::for_tests([0xB2; 32]);
        let cert3 = crate::start_list::Certificate::for_tests([0xB3; 32]);
        let checkout = CheckoutHash::of_path("/work/wt-revert");

        // 1. Cold commit v1 across all 32 functions.
        let (mut cache1, _, _, _) = TestCache::open_with(
            &lent1, &specs1, &ids1, &cert1, td,
            OpenOpts { checkout, changed_items: None, reads: &EMPTY_READ_SOURCE, plant: TestCachePlant::None },
            alloc,
        ).expect("open v1");
        let Ok(pass_bytes) = Verdict::Pass(Passed::KEPT).encode(alloc) else { panic!("pass") };
        let output = result::Captured::of([0x61; 32], b"stdout\nstderr\n");
        let blob = encode_pass_output(output, alloc);
        let output_digest = pass_output_key(blob.as_slice()).0.0;
        let Ok(pass_with_output) = Verdict::Pass(Passed { output: Some(output_digest), ..Passed::KEPT }).encode(alloc) else {
            panic!("pass with output");
        };
        bstd::test::expect_ok(cache1.put_pass_output(blob.as_slice()));
        let mut asks_storage: Scratch<'_, [Ask; 1]> = with alloc = alloc { Scratch::with_capacity(N_FNS) };
        let mut head_rows = with alloc = alloc { Scratch::with_capacity(N_FNS) };
        let mut post_pairs = with alloc = alloc { Scratch::with_capacity(N_FNS) };
        let mut addr9_v1 = Address([0u8; 32]);
        let mut sym9 = FnName([0u8; 32]);
        let mut tid9 = TestId([0u8; 32]);
        for i in 0..N_FNS {
            let item = item_of(i);
            let mut sym_b = [0u8; 32];
            sym_b[0] = 0xD1;
            sym_b[1] = u8::try_from(i).unwrap_or(0);
            let sym = FnName(sym_b);
            let iname = inst_name(item);
            let Some(ck) = instance_key(CodeSymbol(sym.0), item, &iname, &ids1, &builder, &builder.producer, alloc).map(|k| k.0.0) else { panic!("ck") };
            let mut name_vec = with alloc = alloc { Scratch::with_capacity(iname.len()) };
            with alloc = alloc { name_vec.extend_from_slice(&iname); }
            cache1.record_entered(SuiteId(0), &[EnteredFn { symbol: sym, code_key: ck, tabled: item, name: name_vec }]);
            let mut tid_b = [0u8; 32];
            tid_b[0] = 0xE1;
            tid_b[1] = u8::try_from(i).unwrap_or(0);
            let tid = TestId(tid_b);
            let addr = compute_address(tid, &[(sym, ck)], &[]);
            let bytes = if i == 9 { pass_with_output.as_slice() } else { pass_bytes.as_slice() };
            bstd::test::expect_ok(cache1.file(SuiteId(0), tid, addr, Slot::Pass, bytes));
            if i == 9 {
                addr9_v1 = addr;
                sym9 = sym;
                tid9 = tid;
            }
            with alloc = alloc { asks_storage.push([Ask::Fn(sym)]); }
            with alloc = alloc { post_pairs.push((Ask::Fn(sym), tid)); }
            with alloc = alloc { head_rows.push(HeadRow { test: tid, last: Last::Passed { address: addr }, micros: 1, asks: &[] }); }
        }
        for i in 0..N_FNS {
            head_rows[i].asks = &asks_storage[i];
        }
        let Ok(h1) = encode_head(head_rows.as_slice(), &[], alloc) else { panic!("h1") };
        let Ok(p1) = encode_postings(post_pairs.as_slice(), alloc) else { panic!("p1") };
        bstd::test::expect_ok(cache1.head(SuiteId(0), h1.as_slice()));
        bstd::test::expect_ok(cache1.postings(SuiteId(0), p1.as_slice()));
        bstd::test::expect_ok(cache1.commit(&ids1));
        bstd::test::expect_ok(after_answer(&cx, &lent1, 0));

        // 2. Simulated reboot + 1-item edit -> rehashed_fns == 1, file v2 pass & commit.
        let lent2 = open_store(lent1.into_store().into_driver(), 2, 2);
        let (mut cache2, _, _, moved2) = TestCache::open_with(
            &lent2, &specs2, &ids2, &cert2, td,
            OpenOpts { checkout, changed_items: Some(&|_| Some(changed12.as_slice())), reads: &EMPTY_READ_SOURCE, plant: TestCachePlant::None },
            alloc,
        ).expect("open v2");
        assert_eq!(cache2.rehashed_fns(), 1);
        assert_eq!(moved2.as_slice(), &[Ask::Fn(sym9)]);
        let mut digs2 = with alloc = alloc { Scratch::new() };
        let (addr9_v2, at_v2) = with alloc = alloc {
            cache2.answer(SuiteId(0), tid9, &[sym9], &[], &mut digs2).expect("answer v2")
        };
        assert_ne!(addr9_v2, addr9_v1, "edited item 9 must hash to a new Address");
        assert!(at_v2.pass.is_none(), "edited item 9 must miss v1 BZTR");
        bstd::test::expect_ok(cache2.file(SuiteId(0), tid9, addr9_v2, Slot::Pass, pass_bytes.as_slice()));
        head_rows[9].last = Last::Passed { address: addr9_v2 };
        let Ok(h2) = encode_head(head_rows.as_slice(), &[], alloc) else { panic!("h2") };
        bstd::test::expect_ok(cache2.head(SuiteId(0), h2.as_slice()));
        bstd::test::expect_ok(cache2.commit(&ids2));
        bstd::test::expect_ok(after_answer(&cx, &lent2, 0));

        // 3. Simulated second reboot + revert item 9 back to v1 -> rehashed_fns == 1 AND BZTR hits v1 pass!
        let lent3 = open_store(lent2.into_store().into_driver(), 3, 3);
        let (mut cache3, _, _, moved3) = TestCache::open_with(
            &lent3, &specs1, &ids3, &cert3, td,
            OpenOpts { checkout, changed_items: Some(&|_| Some(changed23.as_slice())), reads: &EMPTY_READ_SOURCE, plant: TestCachePlant::None },
            alloc,
        ).expect("open v3");
        assert_eq!(cache3.rehashed_fns(), 1);
        assert_eq!(moved3.as_slice(), &[Ask::Fn(sym9)]);
        let mut digs3 = with alloc = alloc { Scratch::new() };
        let (addr9_reverted, at_reverted) = with alloc = alloc {
            cache3.answer(SuiteId(0), tid9, &[sym9], &[], &mut digs3).expect("answer revert")
        };
        assert_eq!(addr9_reverted, addr9_v1, "reverted item 9 must compute identical v1 Address");
        let Some(pass) = at_reverted.pass else { panic!("reverted item 9 must hit preserved v1 BZTR pass across reboot") };
        assert_eq!(pass.output, Some(output_digest));
        let cached = cache3.pass_output(output_digest).expect("undo pass can replay its pinned output");
        assert_eq!(cached, output);
    }

    /// `Sim` DST verifying `ReadKind::WorkspaceBin` (`CARGO_BIN_EXE_*`) invalidation across reboot
    /// when a workspace binary's closure digest changes, and `BZTR` hit when reverted.
    #[test]
    fn workspace_bin_read_invalidation_and_revert_hit() {
        use blaze_cas::plain::Settings as StoreSettings;
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use blaze_run::head::{HeadRow, encode as encode_head};
        use blaze_run::postings::encode as encode_postings;
        use blaze_run::result::Passed;
        use crate::run_names::TestRows;
        use crate::store::plain_place::{Facts, after_answer, config, open, test_cx};

        let alloc = blaze_own::testing::heap().alloc();
        let cx = test_cx();
        let open_store = |sim: Sim, boot: u64, nonce: u64| {
            let Some(name) = FileName::new("store") else { panic!("store") };
            let cfg = config(name, &StoreSettings::default(), Facts { boot: Some(boot), nonce }, alloc);
            let Ok(lent) = open(sim, cfg, alloc) else { panic!("open") };
            lent
        };
        let lent1 = open_store(Sim::new(302, Faults::default()), 1, 1);

        let builder = test_builder_for_cache();
        let unit = TestUnit {
            at: 0,
            key: blaze_id::CrateItemKey(ContentId([0x73; 32])),
            package: "cli_integration",
            target: "tests",
            tests: TestRows::Main(blaze_id::ItemKey(ContentId([0x74; 32]))),
            edition: blaze_surface::Edition::E2024,
            expose_bins: true,
        };
        let digests = SuiteDigests { suite_cert: [0x41; 32], closed_crates_digest: [0x42; 32] };
        let specs = [crate::test_drive::SuiteSpec { unit, builder, digests: Some(digests), grants_digest: grants_digest(None) }];
        let cert = crate::start_list::Certificate::for_tests([0x41; 32]);
        let td = [0x43; 32];
        let checkout = CheckoutHash::of_path("/work/wt-bin");
        let empty_ids = RunIds::empty_for_tests();

        let tid = TestId([0xA8; 32]);
        let fn_sym = FnName([0xB8; 32]);
        let r_bin = ReadKind::WorkspaceBin.read_name("my_tool");

        let bin_v1 = MemReadSource { files: &[], stats: &[], dirs: &[], envs: &[], bins: &[("my_tool", [0x11; 32])], alloc };
        let bin_v2 = MemReadSource { files: &[], stats: &[], dirs: &[], envs: &[], bins: &[("my_tool", [0x22; 32])], alloc };

        // 1. Cold run with `my_tool` digest v1.
        let (mut cache1, _, _, _) = TestCache::open_with(
            &lent1, &specs, &empty_ids, &cert, td,
            OpenOpts { checkout, changed_items: None, reads: &bin_v1, plant: TestCachePlant::None },
            alloc,
        ).expect("open bin v1");
        cache1.record_entered(SuiteId(0), &[EnteredFn { symbol: fn_sym, code_key: [0xC8; 32], tabled: ItemKey(1), name: with alloc = alloc { Scratch::new() } }]);
        cache1.record_reads(SuiteId(0), &[RecordedRead { kind: ReadKind::WorkspaceBin, target: with alloc = alloc { Covariant::new(String::from_str("my_tool"), alloc) } }]);
        let mut digs1 = with alloc = alloc { Scratch::new() };
        let (addr_v1, _) = with alloc = alloc {
            cache1.answer(SuiteId(0), tid, &[fn_sym], &[r_bin], &mut digs1).expect("answer v1")
        };
        let Ok(pass_bytes) = Verdict::Pass(Passed::KEPT).encode(alloc) else { panic!("pass") };
        bstd::test::expect_ok(cache1.file(SuiteId(0), tid, addr_v1, Slot::Pass, pass_bytes.as_slice()));
        let asks = [Ask::Fn(fn_sym), Ask::Read(r_bin)];
        let Ok(h1) = encode_head(&[HeadRow { test: tid, last: Last::Passed { address: addr_v1 }, micros: 1, asks: &asks }], digs1.as_slice(), alloc) else { panic!("h1") };
        let Ok(p1) = encode_postings(&[(Ask::Fn(fn_sym), tid), (Ask::Read(r_bin), tid)], alloc) else { panic!("p1") };
        bstd::test::expect_ok(cache1.head(SuiteId(0), h1.as_slice()));
        bstd::test::expect_ok(cache1.postings(SuiteId(0), p1.as_slice()));
        bstd::test::expect_ok(cache1.commit(&empty_ids));
        bstd::test::expect_ok(after_answer(&cx, &lent1, 0));

        // 2. Reboot + binary closure digest changes to v2 -> `r_bin` moves and misses v1 BZTR.
        let lent2 = open_store(lent1.into_store().into_driver(), 2, 2);
        let (mut cache2, _, _, moved2) = TestCache::open_with(
            &lent2, &specs, &empty_ids, &cert, td,
            OpenOpts { checkout, changed_items: None, reads: &bin_v2, plant: TestCachePlant::None },
            alloc,
        ).expect("open bin v2");
        assert!(moved2.contains(&Ask::Read(r_bin)), "changed WorkspaceBin digest must appear in moved");
        let mut digs2 = with alloc = alloc { Scratch::new() };
        let (addr_v2, at_v2) = with alloc = alloc {
            cache2.answer(SuiteId(0), tid, &[fn_sym], &[r_bin], &mut digs2).expect("answer v2")
        };
        assert_ne!(addr_v2, addr_v1, "WorkspaceBin edit must change Address");
        assert!(at_v2.pass.is_none(), "WorkspaceBin edit must miss v1 BZTR");
        bstd::test::expect_ok(cache2.file(SuiteId(0), tid, addr_v2, Slot::Pass, pass_bytes.as_slice()));
        let Ok(h2) = encode_head(&[HeadRow { test: tid, last: Last::Passed { address: addr_v2 }, micros: 1, asks: &asks }], digs2.as_slice(), alloc) else { panic!("h2") };
        bstd::test::expect_ok(cache2.head(SuiteId(0), h2.as_slice()));
        bstd::test::expect_ok(cache2.commit(&empty_ids));
        bstd::test::expect_ok(after_answer(&cx, &lent2, 0));

        // 3. Reboot + revert binary back to v1 -> `BZTR` hits v1 pass!
        let lent3 = open_store(lent2.into_store().into_driver(), 3, 3);
        let (mut cache3, _, _, moved3) = TestCache::open_with(
            &lent3, &specs, &empty_ids, &cert, td,
            OpenOpts { checkout, changed_items: None, reads: &bin_v1, plant: TestCachePlant::None },
            alloc,
        ).expect("open bin v1 revert");
        assert!(moved3.contains(&Ask::Read(r_bin)));
        let mut digs3 = with alloc = alloc { Scratch::new() };
        let (addr_rev, at_rev) = with alloc = alloc {
            cache3.answer(SuiteId(0), tid, &[fn_sym], &[r_bin], &mut digs3).expect("answer rev")
        };
        assert_eq!(addr_rev, addr_v1);
        assert!(at_rev.pass.is_some(), "reverted WorkspaceBin must hit preserved v1 BZTR pass");
    }

    #[cfg(any(target_os = "macos", target_os = "linux"))]
    #[test]
    fn execution_digest_covers_grants_and_both_host_queries() {
        let grants = grants_digest(None);
        let base = execution_digest(grants, 4096, 8);
        assert_ne!(base, execution_digest(grants, 16384, 8));
        assert_ne!(base, execution_digest(grants, 4096, 4));
        assert_ne!(base, execution_digest(grants_digest(Some("net:tcp")), 4096, 8));
    }

    #[test]
    fn harnessed_test_ids_distinguish_output_flags() {
        use crate::run_names::TestRows;
        #[repr(align(16))]
        struct Aligned([u8; 64]);
        let mut bytes = Aligned([0; 64]);
        bytes.0[..4].copy_from_slice(&blaze_scope::tests_record::MAGIC);
        bytes.0[4..8].copy_from_slice(&1u32.to_le_bytes());
        bytes.0[12..16].copy_from_slice(&64u32.to_le_bytes());
        let Ok(record) = blaze_scope::tests_record::TestsRecord::open(&bytes.0) else { panic!("harness test record") };
        let unit = TestUnit {
            at: 0,
            key: blaze_id::CrateItemKey(ContentId([0x75; 32])),
            package: "pkg",
            target: "tests",
            tests: TestRows::Harness(record),
            edition: blaze_surface::Edition::E2024,
            expose_bins: false,
        };
        let row = TestRow {
            key: blaze_id::ItemKey(ContentId([0x77; 32])),
            path: "pkg::prints",
            should_panic: ShouldPanic::No,
            ignore: None,
            bench: false,
        };
        let builder = test_builder_for_cache();
        let alloc = blaze_own::testing::heap().alloc();
        let id = |args: &[&str]| {
            let Ok(parsed) = crate::test_args::parse(args, alloc) else { panic!("output mode parses") };
            test_id(unit, row, &builder, grants_digest(None), args, parsed.output_mode())
        };
        let quiet = id(&[]);
        let show = id(&["--show-output"]);
        let nocapture = id(&["--nocapture"]);
        assert_ne!(quiet, show);
        assert_ne!(quiet, nocapture);
        assert_ne!(show, nocapture);
        assert_eq!(nocapture, id(&["--no-capture"]));
        assert_eq!(show, id(&["--show-output", "--exact", "pkg::prints"]));
    }

    /// Rule-21 `Sim` DST verifying `--grant`/`--grants` invalidates BOTH `suite_id` and `test_id`
    /// across reboots, with `TestCachePlant::IgnoreGrantsDigest` planted-bug control.
    #[test]
    fn grants_digest_invalidates_suite_and_test_with_planted_control() {
        use blaze_cas::plain::Settings as StoreSettings;
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use blaze_run::head::{HeadRow, encode as encode_head};
        use blaze_run::postings::encode as encode_postings;
        use blaze_run::result::Passed;
        use crate::run_names::TestRows;
        use crate::store::plain_place::{Facts, after_answer, config, open, test_cx};

        let alloc = blaze_own::testing::heap().alloc();
        let cx = test_cx();
        let builder = test_builder_for_cache();
        let unit = TestUnit {
            at: 0,
            key: blaze_id::CrateItemKey(ContentId([0x75; 32])),
            package: "grant_pkg",
            target: "tests",
            tests: TestRows::Main(blaze_id::ItemKey(ContentId([0x76; 32]))),
            edition: blaze_surface::Edition::E2024,
            expose_bins: false,
        };
        let row = TestRow {
            key: blaze_id::ItemKey(ContentId([0x77; 32])),
            path: "grant_pkg::net_test",
            should_panic: ShouldPanic::No,
            ignore: None,
            bench: false,
        };
        let g_none = grants_digest(None);
        let g_net = grants_digest(Some("net:tcp"));
        assert_ne!(g_none, g_net, "grants_digest must distinguish None vs Some");
        assert_ne!(suite_id(unit, &builder, g_none), suite_id(unit, &builder, g_net), "suite_id must cover grants_digest");
        use crate::test_args::OutputMode;
        let id = |grants| test_id(unit, row, &builder, grants, &[], OutputMode::Quiet);
        assert_ne!(id(g_none), id(g_net), "test_id must cover grants_digest");

        let open_store = |sim: Sim, boot: u64, nonce: u64| {
            let Some(name) = FileName::new("store") else { panic!("store") };
            let cfg = config(name, &StoreSettings::default(), Facts { boot: Some(boot), nonce }, alloc);
            let Ok(lent) = open(sim, cfg, alloc) else { panic!("open") };
            lent
        };
        let lent1 = open_store(Sim::new(303, Faults::default()), 1, 1);

        let digests = SuiteDigests { suite_cert: [0x51; 32], closed_crates_digest: [0x52; 32] };
        let specs_none = [crate::test_drive::SuiteSpec { unit, builder, digests: Some(digests), grants_digest: g_none }];
        let specs_net = [crate::test_drive::SuiteSpec { unit, builder, digests: Some(digests), grants_digest: g_net }];
        let cert = crate::start_list::Certificate::for_tests([0x51; 32]);
        let td = [0x53; 32];
        let checkout = CheckoutHash::of_path("/work/wt-grants");
        let empty_ids = RunIds::empty_for_tests();

        let tid_none = id(g_none);
        let fn_sym = FnName([0xB9; 32]);
        let (mut cache1, _, _, _) = TestCache::open_with(
            &lent1, &specs_none, &empty_ids, &cert, td,
            OpenOpts { checkout, changed_items: None, reads: &EMPTY_READ_SOURCE, plant: TestCachePlant::None },
            alloc,
        ).expect("open grants none");
        cache1.record_entered(SuiteId(0), &[EnteredFn { symbol: fn_sym, code_key: [0xC9; 32], tabled: ItemKey(1), name: with alloc = alloc { Scratch::new() } }]);
        let addr_none = compute_address(tid_none, &[(fn_sym, [0xC9; 32])], &[]);
        let Ok(pass_bytes) = Verdict::Pass(Passed::KEPT).encode(alloc) else { panic!("pass") };
        bstd::test::expect_ok(cache1.file(SuiteId(0), tid_none, addr_none, Slot::Pass, pass_bytes.as_slice()));
        let asks = [Ask::Fn(fn_sym)];
        let Ok(h1) = encode_head(&[HeadRow { test: tid_none, last: Last::Passed { address: addr_none }, micros: 1, asks: &asks }], &[], alloc) else { panic!("h1") };
        let Ok(p1) = encode_postings(&[(Ask::Fn(fn_sym), tid_none)], alloc) else { panic!("p1") };
        bstd::test::expect_ok(cache1.head(SuiteId(0), h1.as_slice()));
        bstd::test::expect_ok(cache1.postings(SuiteId(0), p1.as_slice()));
        bstd::test::expect_ok(cache1.commit(&empty_ids));
        bstd::test::expect_ok(after_answer(&cx, &lent1, 0));

        // Reopen with `--grant net:tcp`: MUST NOT reuse the `grants=None` head!
        let lent2 = open_store(lent1.into_store().into_driver(), 2, 2);
        let (_, heads_net, _, _) = TestCache::open_with(
            &lent2, &specs_net, &empty_ids, &cert, td,
            OpenOpts { checkout, changed_items: None, reads: &EMPTY_READ_SOURCE, plant: TestCachePlant::None },
            alloc,
        ).expect("open grants net");
        assert!(heads_net[0].rows().next().is_none(), "different --grant must isolate suite head completely");

        // Planted-bug control (`IgnoreGrantsDigest`): ignoring grants_digest falsely loads the stale head!
        let (_, heads_planted, _, _) = TestCache::open_with(
            &lent2, &specs_net, &empty_ids, &cert, td,
            OpenOpts { checkout, changed_items: None, reads: &EMPTY_READ_SOURCE, plant: TestCachePlant::IgnoreGrantsDigest },
            alloc,
        ).expect("open grants planted");
        assert!(heads_planted[0].rows().next().is_some(), "planted bug control: ignoring grants_digest falsely reuses grants=None head");
    }

    #[test]
    fn digest_env_var_is_keyed_by_per_install_secret() {
        let secret_a = crate::store::env_secret::EnvSecret::from_bytes([0x11; 32]);
        let secret_b = crate::store::env_secret::EnvSecret::from_bytes([0x22; 32]);
        assert_eq!(digest_env_var(&secret_a, Some("token-xyz")), digest_env_var(&secret_a, Some("token-xyz")));
        assert_ne!(digest_env_var(&secret_a, Some("token-xyz")), digest_env_var(&secret_b, Some("token-xyz")));
        assert_ne!(digest_env_var(&secret_a, Some("token-xyz")), digest_env_var(&secret_a, Some("token-abc")));
        assert_ne!(digest_env_var(&secret_a, None), digest_env_var(&secret_a, Some("")));
    }
}
