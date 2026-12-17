//! Suite-wide in-memory publication, verification, and batch pre-publishing cache for `blaze test`.
//!
//! All harnessed tests in one `Suite` (`TestUnit`) share the same checked workspace snapshot,
//! `NamesRecords`, `RunIds`, and `Builder`. Without suite-level caching, running `N` tests in a
//! crate (e.g. 145 tests in `tempo-ext`, 32 in `tempo-chainspec`) constructs `N` fresh `Walk`s and
//! `Maker`s and re-runs `Maker::verify` + CAS lookups + purity checks + `instance_key` hashing
//! `N × 6,000` times over.
//!
//! [`SuiteCache`] keeps ONE `Walk`, ONE lazy `SerialMaker`, ONE `(instance_key, content_key)` verified
//! set (pre-seeded from `test_cache.rs` under today's unforgeable `Certificate`), and ONE map of
//! already-resolved [`CachedPub`] functions and [`CachedDatum`] statics/vtables per suite.
//!
//! Soundness invariants preserved:
//! - Every test still runs in its own isolated OS process with fresh memory and globals.
//! - Every refusal (`NotChecked`, `WalkError`, `NoPersonality`, `Unresolved`) leaves the row
//!   uncached so every test that calls a refused symbol still fails with the exact same `NOT RUN`.
//! - Pure tests (`keep.is_ok()`) NEVER receive pre-published `CodeClass::Program` functions they
//!   did not call (preserving exact `TestCache` selective invalidation and purity verdicts).
//! - Impure tests (`keep.is_err()`) batch-pre-publish the suite's warm functions (`warm_order`,
//!   excluding each test's own entry symbol so every test issues at least one `Up::Need` and
//!   signal reports always name the test entry).

use core::alloc::Allocator;
use core::cell::RefCell;

use blaze_code::datum::DatumView;
use blaze_code::record::{Space, Symbol as CodeSymbol};
use blaze_tier::record::read as read_record;
use blaze_engine::SVec;
use blaze_hash::{BuildKeyHasher, FixedState, Map, MapOpts, Set, SetOpts};
use blaze_ladder::body_ids::{
    Begun, BodyIds as _, DeclaredList, EntryBuffer, EntryForm, Form as _, How, Make, Order, Pending, RowKind, Scratch, Stepped, Unkeyed, Walk, WalkError, each_item,
    instance_key,
};
use blaze_ladder::body_ids::is_synthetic_item_key;
use blaze_ladder::code_records::statics::{STATIC_ENTRY_MAGIC, each_static_named, each_vtable_datum, entry_record};
use blaze_ladder::code_records::{Builder, CodeKey, CodeStore, PolyCanonicalArtifact, content_key};
use blaze_ladder::code_records::reads::Verdict;
use blaze_ladder::run::make_one::{ByKind, MOST_WALKED, MakeWatch, NamesRecords};
use blaze_ladder::run::special::{MakerKind, MakerStart, Roots, StartHead};
use blaze_ladder::run::RunError as LadderRunError;
use blaze_launch::wire::RecordId;
use blaze_launch::wire::data::Datum;
use blaze_launch::wire::run::{BYTES_PART_MOST, Symbol};
use blaze_ladder::Covariant;
use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, SharedAlloc};
use crate::guarded::{Scratch as CapScratch, dedup_sorted, guard};
use blaze_run::plan::NotKept;
use blaze_run::postings::FnName;
use blaze_scope::blocks::ModuleOrigin;
use blaze_scope::items_record::{ItemsRecordError, ModuleRow};
use blaze_screen::{Answered, Step, Watch};
use blaze_typeck::ItemKey;
use bstd::Cx;

use crate::boot_image::{DatumInput, GroupInput, ImageView, build_image};
use crate::code_pool::{CodePool, SerialMaker, SuiteRequest};
use crate::run_bytes::Sent;
use crate::run_fault::{Named, Places, SiteShown};
use crate::run_ids::{ReadableRunIds, RunIds, Runnable};
use crate::run_parent::{
    self, Codes, FIRST_CALL_SPAN, HOW_FOUND, HOW_MADE, HOW_NO_RECORD, HOW_SPECIAL, HOW_STALE, Needs, ParentError, Resolve,
    Resolved, Start as _, Tally,
};
use crate::test_cache::{
    EnteredFn, StdPurityGrant, check_datum_purity_detail, check_record_purity_detail, check_record_purity_with_grant,
    format_purity_detail,
};
use crate::test_loop::SuiteId;

/// Coordinator-side lazy serial maker sealed through [`CodePool::serial_maker`].
type SuiteSerialMaker<'h> =
    SerialMaker<'h, Runnable, ByKind<crate::engine_body_record::StoreTyped<'h>>>;

/// Cap on warm suite functions queued for batch pre-publishing per suite (rule 18).
pub(super) const WARM_CAP: usize = 16_384;

/// Match named components from the item's home back to the crate root. A block
/// can occur anywhere in the chain, even when its own display path is absent.
fn audited_module_is<'a>(
    mut module: blaze_id::ItemKey,
    root: blaze_id::ItemKey,
    modules: usize,
    want: &[&str],
    read: impl Fn(blaze_id::ItemKey) -> Result<Option<ModuleRow<'a>>, ItemsRecordError>,
) -> Result<bool, ParentError> {
    let mut names = want.iter().rev();
    for _ in 0..modules {
        let row = read(module).map_err(|error| ParentError::Names {
            shown: std::format!("reading purity grant module {module:?}: {error:?}").into_boxed_str(),
        })?;
        let Some(row) = row else { return Ok(false) };
        match row.origin {
            ModuleOrigin::Named => {
                let Some(name) = names.next() else { return Ok(false) };
                if row.path.and_then(|path| path.rsplit("::").next()) != Some(*name) {
                    return Ok(false);
                }
            }
            ModuleOrigin::AnonBlock => {}
        }
        match row.parent {
            Some(parent) => module = parent,
            None => return Ok(module == root && names.next().is_none()),
        }
    }
    Err(ParentError::Names {
        shown: std::format!("cycle in purity grant module ancestry at {module:?}").into_boxed_str(),
    })
}

fn copy_bytes<'a>(bytes: &[u8]) -> CapScratch<'a, u8> using alloc: Alloc<'a> {
    let mut copy = CapScratch::with_capacity(bytes.len());
    copy.extend_from_slice(bytes);
    copy
}

/// Cached `EnteredFn` identity computed once per walked function or static in the suite.
pub(crate) struct CachedEntered {
    pub symbol: FnName,
    pub code_key: [u8; 32],
    pub tabled: ItemKey,
    pub name: CapScratch<'static, u8>,
}

/// Cached static or vtable datum resolved once per suite.
struct CachedDatum {
    record: RecordId,
    bytes: CapScratch<'static, u8>,
    declares: CapScratch<'static, Symbol>,
    named: CapScratch<'static, Symbol>,
    entered: Option<CachedEntered>,
    unkeyed: bool,
    purity: Result<(), NotKept>,
    purity_detail: Option<Covariant<'static, String>>,
}

/// Cached function publication resolved once per suite.
pub(crate) struct CachedPub {
    pub key: CodeKey,
    pub record: RecordId,
    pub bytes: CapScratch<'static, u8>,
    pub declares: CapScratch<'static, Symbol>,
    pub named: CapScratch<'static, Symbol>,
    pub values: Covariant<'static, Vec<u8>>,
    pub lands: bool,
    pub purity: Result<(), NotKept>,
    pub purity_detail: Option<Covariant<'static, String>>,
    pub entered: Option<CachedEntered>,
    pub unkeyed: bool,
    pub tabled: Option<ItemKey>,
}

/// Where a cached `RecordId`'s bytes live (for crash report disassembly).
#[derive(Clone, Copy)]
enum CachedRecord {
    Fn([u8; 32]),
    Datum([u8; 32]),
}

/// Counts produced by one `ensure_cached` call (for signal report `FirstCall` accounting).
#[derive(Clone, Copy, Default)]
pub(crate) struct StepCounts {
    pub made: usize,
    pub found: usize,
    pub unkeyed: usize,
}

use crate::test_cache::is_closed_verified_entry;

/// Lazily-initialized [`Make`] adapter that consults `SuiteCache`'s verified sets in O(1) before
/// ever constructing the command-thread [`SuiteSerialMaker`]. On warm `BZTV` hits (including closed
/// `std`/`core`/`alloc`/dep hits across workspace edits) and on cold `Codes::Pooled` misses
/// (dispatched to off-thread `code_pool` workers), no command-thread `Maker` is constructed.
struct LazyVerifyingMaker<'a, 'h> {
    names: NamesRecords<'h>,
    builder: &'h Builder,
    typed: crate::engine_body_record::TypedFrom<'h>,
    tables: Alloc<'static>,
    make_watch: MakeWatch<'static>,
    entry: Option<ItemKey>,
    start: MakerStart,
    ids: ReadableRunIds<'h>,
    enclosers: LocalEnclosers,
    shared_front: Option<&'a blaze_ladder::front2::program::lazy::SharedLazyFrontHandle>,
    maker: &'a mut Option<SuiteSerialMaker<'h>>,
    // Keep the walk's digest without constructing the serial maker until make starts.
    checked_body_digest: Option<blaze_ids::ContentId>,
    verified_closed: &'a mut Set<([u8; 32], [u8; 32]), FixedState, Alloc<'static>>,
    verified_workspace: &'a mut Set<([u8; 32], [u8; 32]), FixedState, Alloc<'static>>,
    verified_dirty: &'a mut bool,
}

impl<'h> LazyVerifyingMaker<'_, 'h> {
    fn ensure_maker(&mut self) -> Result<&mut SuiteSerialMaker<'h>, LadderRunError> {
        let want = MakerKind::of(self.entry, self.start);
        let shared_front = self.shared_front;
        let maker = self.maker.get_or_insert_with(|| {
            CodePool::serial_maker::<Runnable, _>(
                self.names,
                self.entry,
                self.start,
                ByKind::new(self.typed.over(self.ids)),
                self.builder,
                Some(self.make_watch),
                shared_front,
                None,
                None,
                self.tables,
            )
        });
        if maker.made_for() != want
            || (matches!(self.start, MakerStart::Direct(_)) && !maker.set_direct_entry(self.entry, self.start))
        {
            return Err(LadderRunError::OneBody {
                key: self.entry.unwrap_or(ItemKey(0)),
                why: "the suite maker was made for another entry or start than this test's roots say (test_suite_cache.rs `SuiteCache`)",
            });
        }
        Ok(maker)
    }
}

impl Make for LazyVerifyingMaker<'_, '_> {
    type Error = LadderRunError;
    type Grant = crate::code_pool::PoolGrant<Runnable>;

    fn set_checked_body_digest(&mut self, digest: Option<blaze_ids::ContentId>) {
        self.checked_body_digest = digest;
    }

    fn take_poly_artifact(&mut self) -> Option<PolyCanonicalArtifact> {
        self.maker.as_mut().and_then(Make::take_poly_artifact)
    }

    fn make(&mut self, grant: &Self::Grant, tabled: ItemKey, name: &[u8], entry: &mut EntryBuffer<'_>) -> Result<(), Self::Error> {
        let enclosers = self.enclosers;
        let checked_body_digest = self.checked_body_digest.take();
        let maker = self.ensure_maker()?;
        maker.prepare_local(enclosers.locals(), enclosers.enclosers());
        maker.set_checked_body_digest(checked_body_digest);
        maker.make(grant, tabled, name, entry)
    }

    fn make_static(&mut self, grant: &Self::Grant, item: ItemKey, entry: &mut EntryBuffer<'_>) -> Result<(), Self::Error> {
        let enclosers = self.enclosers;
        let maker = self.ensure_maker()?;
        maker.prepare_local(enclosers.locals(), enclosers.enclosers());
        maker.make_static(grant, item, entry)
    }

    fn make_thread_local(&mut self, grant: &Self::Grant, item: ItemKey, entry: &mut EntryBuffer<'_>) -> Result<(), Self::Error> {
        let enclosers = self.enclosers;
        let maker = self.ensure_maker()?;
        maker.prepare_local(enclosers.locals(), enclosers.enclosers());
        maker.make_thread_local(grant, item, entry)
    }

    fn verify(&mut self, tabled: ItemKey, name: &[u8], entry: &[u8]) -> Result<Option<Verdict>, Self::Error> {
        let enclosers = self.enclosers;
        let maker = self.ensure_maker()?;
        maker.prepare_local(enclosers.locals(), enclosers.enclosers());
        maker.verify(tabled, name, entry)
    }

    fn verify_keyed(
        &mut self,
        key: CodeKey,
        under: CodeKey,
        tabled: ItemKey,
        name: &[u8],
        entry: &[u8],
    ) -> Result<Option<Verdict>, Self::Error> {
        self.verify_pinned(key, under, tabled, name, entry, None)
    }

    fn verify_pinned(
        &mut self, key: CodeKey, under: CodeKey, tabled: ItemKey, name: &[u8], entry: &[u8],
        proof: Option<blaze_tier::record::VerifiedRecordBytes<'_>>,
    ) -> Result<Option<Verdict>, Self::Error> {
        let pair = (key.0.0, under.0.0);
        if self.verified_closed.contains(&pair) || self.verified_workspace.contains(&pair) {
            return Ok(Some(Verdict::Holds));
        }
        let enclosers = self.enclosers;
        let maker = self.ensure_maker()?;
        maker.prepare_local(enclosers.locals(), enclosers.enclosers());
        let verdict = maker.verify_pinned(key, under, tabled, name, entry, proof)?;
        if matches!(verdict, Some(Verdict::Holds)) {
            let inserted = if is_closed_verified_entry(tabled, name, entry, &self.ids, proof) {
                self.verified_closed.insert(pair)
            } else {
                self.verified_workspace.insert(pair)
            };
            if inserted {
                *self.verified_dirty = true;
            }
        }
        Ok(verdict)
    }
}

pub(crate) use blaze_ladder::body_ids::{LocalEnclosers, local_enclosers_of};

/// In-flight pooled build for one `Walk` row currently in `How::Making`.
struct InFlight {
    pending: Pending,
    /// Monotonic epoch token distinguishing this build attempt from any later retry of the
    /// same row after an abandon/refusal.
    epoch: u64,
    key: Option<CodeKey>,
    order: Order,
    proof: Runnable,
    symbol: [u8; 32],
    entry: Option<ItemKey>,
    start: MakerStart,
    enclosers: LocalEnclosers,
    /// Number of children currently parked on `CodeRelay` (`peer: false`) for this row.
    waiters: usize,
    /// Whether one child in this suite has already switched this row to a suite-private
    /// (`key: None`) retry after rejecting a cross-suite `CodeRelay` entry.
    private_active: bool,
}

/// Verdict of verifying a cross-suite `CodeRelay` entry against this suite's `RunIds` and
/// `LazyProgram` before accepting it into `SuiteCache`'s `Walk`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum CrossSuiteVerdict {
    /// Another child in this suite already finished or abandoned `(row, epoch)`.
    AlreadyDone,
    /// The foreign suite's compiled entry holds under this suite's crates and bindings.
    Holds,
    /// The foreign suite's entry does not hold under this suite (e.g. differing
    /// `#[global_allocator]`, `#[panic_handler]`, or crate set); retry suite-privately.
    Retry,
}

/// Action for a child whose cross-suite `MultiSuitePool` answer did not verify against this suite.
pub(crate) enum RetryDecision {
    /// Another child in this suite already finished or abandoned `(row, epoch)`.
    AlreadyDone,
    /// Another child in this suite already submitted the suite-private retry for `(row, epoch)`.
    WaitPeer,
    /// This child owns the suite-private retry (`MultiSuitePool::ask(child, None, job)`).
    Submit(SuiteRequest),
}

/// Payload for submitting a cold row to `CodeRelay` from the child's turn.
#[derive(Clone, Copy)]
pub(crate) struct NeedAsk {
    pub row: usize,
    pub epoch: u64,
    pub symbol: [u8; 32],
    pub key: Option<CodeKey>,
    pub order: Order,
    pub proof: Runnable,
    pub entry: Option<ItemKey>,
    pub start: MakerStart,
    pub enclosers: LocalEnclosers,
}

/// What a child must wait for when `SuiteCache::ensure_cached` hits a cold miss under
/// `Codes::Pooled`.
#[derive(Clone, Copy)]
pub(crate) enum NeedCode {
    /// Ask `CodeRelay` for this job (deduplicated across children/suites when `key.is_some()`).
    Ask(NeedAsk),
    /// Another child in this suite already submitted an unkeyed (`key.is_none()`) ask for `row`;
    /// park until `SuiteCache::is_in_flight(row, epoch)` becomes false without submitting a duplicate.
    WaitPeer { row: usize, epoch: u64, symbol: [u8; 32] },
}

/// Result of `SuiteCache::ensure_cached`.
pub(crate) enum EnsureCached {
    Ready(StepCounts),
    Unknown,
    NeedCode(NeedCode),
}

enum StepRow {
    Ready(Stepped, CapScratch<'static, u8>),
    Need(NeedCode),
}

/// A first visit either completes the row or transfers its pending make to a worker.
enum StartedRow {
    Ready(Stepped),
    Ask(NeedAsk),
}

pub(crate) enum SpeculativeStep {
    CachedReady,
    Ask(NeedAsk),
    AlreadyDone,
    Skipped,
}

/// Per-child tracking of which statics/vtables and inline record bytes have been sent to THIS
/// child process.
pub(crate) struct ChildSent<'a> {
    told: Set<[u8; 32], BuildKeyHasher, Alloc<'a>>,
    sent_records: Set<[u8; 32], BuildKeyHasher, Alloc<'a>>,
    /// Index into `SuiteCache::warm_order` already pre-published to this impure child.
    pub warm_cursor: usize,
}

/// Why test_suite_cache.rs drops an error on purpose ([`bstd::error::ignored`]).
#[derive(Clone, Copy)]
enum Ignore {
    /// A static entry in an already-validated `ImageView` cannot fail decoding.
    BootImageStaticEntry,
    CleanupDiagnostic,
    SpeculativeRefusal,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::CleanupDiagnostic => "a dropped waiter cannot return a stderr failure while reporting failed cleanup",
            Ignore::SpeculativeRefusal => "speculative-refusal: the first actual call retries the lookup and reports refusals",
            Ignore::BootImageStaticEntry => "boot-image-static-entry: ImageView::read already verified every static entry row",
        }
    }
}

impl<'a> ChildSent<'a> {
    pub(crate) fn new(alloc: Alloc<'a>) -> ChildSent<'a> {
        ChildSent {
            told: Set::new(SetOpts { hasher: BuildKeyHasher::default(), alloc, capacity: None }),
            sent_records: Set::new(SetOpts { hasher: BuildKeyHasher::default(), alloc, capacity: None }),
            warm_cursor: 0,
        }
    }

    /// Marks statics already placed by BZEX01. Needs tracks the placed function slots separately.
    /// A slab holds relocated code, so its record IDs do not seed the inline byte cache. A cold
    /// slot can need the same record as a warm slot (for example, two symbols with identical code).
    pub(crate) fn mark_boot_image(&mut self, view: &crate::boot_image::ImageView<'_>, warm_cursor: usize) {
        for i in 0..view.static_count() {
            match view.static_entry(i) {
                Ok(st) => {
                    self.told.insert(st.symbol);
                }
                Err(why) => bstd::error::ignored(why, Ignore::BootImageStaticEntry),
            }
        }
        self.warm_cursor = warm_cursor;
    }
}

/// Shared suite-level resolver state across all tests of one `Suite`.
pub(crate) struct SuiteCache<'h> {
    names: NamesRecords<'h>,
    builder: &'h Builder,
    typed: crate::engine_body_record::TypedFrom<'h>,
    tables: Alloc<'static>,
    make_watch: MakeWatch<'static>,
    shared_front: Option<blaze_ladder::front2::program::lazy::SharedLazyFrontHandle>,
    walk: Walk<'static>,
    scratch: Scratch<'static>,
    list: DeclaredList<'static>,
    maker: Option<SuiteSerialMaker<'h>>,
    verified_closed: Set<([u8; 32], [u8; 32]), FixedState, Alloc<'static>>,
    verified_workspace: Set<([u8; 32], [u8; 32]), FixedState, Alloc<'static>>,
    verified_dirty: bool,
    /// Non-toolchain CAS keys reached or written via `HomeCodeStore` during this command so
    /// `TestCache::commit` pins special non-pointer entries (`getter`/`ender`/personality/datums)
    /// alongside verified `(code_key, content_key)` pairs under `test.<suite_id>`.
    code_keys: Set<[u8; 32], FixedState, Alloc<'static>>,
    /// Toolchain-class CAS keys written via `HomeCodeStore` during this command so
    /// `TestCache::commit` roots them under `tool.<toolchain_id>` (`roots::keep_toolchain`).
    toolchain_keys: Set<[u8; 32], FixedState, Alloc<'static>>,
    code_keys_dirty: bool,
    pubs: Map<[u8; 32], CachedPub, BuildKeyHasher, Alloc<'static>>,
    datums: Map<[u8; 32], CachedDatum, BuildKeyHasher, Alloc<'static>>,
    by_record: Map<[u8; 32], CachedRecord, BuildKeyHasher, Alloc<'static>>,
    warm_order: CapScratch<'static, Symbol>,
    /// Rows currently being compiled on `CodePool` workers (`How::Making`), keyed by walk row.
    in_flight: Map<usize, InFlight, FixedState, Alloc<'static>>,
    /// Entry bytes for `How::Done(Stepped::Unkeyed(_))` rows finished by a worker before their
    /// `CachedPub` / `CachedDatum` has been finalized (unkeyed rows are not stored in CAS).
    unkeyed_entries: Map<usize, CapScratch<'static, u8>, FixedState, Alloc<'static>>,
    next_epoch: u64,
}

impl<'h> SuiteCache<'h> {
    pub(crate) fn new(
        names: NamesRecords<'h>,
        builder: Builder,
        typed: crate::engine_body_record::TypedFrom<'h>,
        tables: Alloc<'static>,
        make_watch: MakeWatch<'static>,
        shared_front: Option<blaze_ladder::front2::program::lazy::SharedLazyFrontHandle>,
    ) -> SuiteCache<'h> {
        let builder: &'h Builder = names.frame.alloc(builder);
        SuiteCache {
            names,
            builder,
            typed,
            tables,
            make_watch,
            shared_front,
            walk: Walk::new_in(tables),
            scratch: Scratch::new_in(tables),
            list: DeclaredList::new_in(tables),
            maker: None,
            verified_closed: Set::new(SetOpts { hasher: FixedState, alloc: tables, capacity: None }),
            verified_workspace: Set::new(SetOpts { hasher: FixedState, alloc: tables, capacity: None }),
            verified_dirty: false,
            code_keys: Set::new(SetOpts { hasher: FixedState, alloc: tables, capacity: None }),
            toolchain_keys: Set::new(SetOpts { hasher: FixedState, alloc: tables, capacity: None }),
            code_keys_dirty: false,
            pubs: Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: tables, capacity: None }),
            datums: Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: tables, capacity: None }),
            by_record: Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: tables, capacity: None }),
            warm_order: with alloc = tables { CapScratch::new() },
            in_flight: Map::new(MapOpts { hasher: FixedState, alloc: tables, capacity: None }),
            unkeyed_entries: Map::new(MapOpts { hasher: FixedState, alloc: tables, capacity: None }),
            next_epoch: 1,
        }
    }

    pub(crate) fn verified_sets_mut(
        &mut self,
    ) -> (
        &mut Set<([u8; 32], [u8; 32]), FixedState, Alloc<'static>>,
        &mut Set<([u8; 32], [u8; 32]), FixedState, Alloc<'static>>,
    ) {
        (&mut self.verified_closed, &mut self.verified_workspace)
    }

    pub(crate) fn verified_dirty(&self) -> bool {
        self.verified_dirty
    }

    pub(crate) fn verified_closed_pairs(&self) -> impl Iterator<Item = ([u8; 32], [u8; 32])> + '_ {
        self.verified_closed.iter().copied()
    }

    pub(crate) fn verified_workspace_pairs(&self) -> impl Iterator<Item = ([u8; 32], [u8; 32])> + '_ {
        self.verified_workspace.iter().copied()
    }

    pub(crate) fn toolchain(&self) -> blaze_toolchain::ToolchainId {
        self.builder.toolchain
    }

    pub(crate) fn record_code_keys(&mut self, reached: &[blaze_cas::Key], toolchain_made: &[blaze_cas::Key]) {
        for key in reached {
            if self.code_keys.insert(key.0.0) {
                self.code_keys_dirty = true;
            }
        }
        for key in toolchain_made {
            if self.toolchain_keys.insert(key.0.0) {
                self.code_keys_dirty = true;
            }
        }
    }

    pub(crate) fn code_keys_dirty(&self) -> bool {
        self.code_keys_dirty
    }

    pub(crate) fn reached_code_keys(&self) -> impl Iterator<Item = blaze_cas::Key> + '_ {
        self.code_keys.iter().map(|&raw| blaze_cas::Key(blaze_ids::ContentId(raw)))
    }

    pub(crate) fn toolchain_code_keys(&self) -> impl Iterator<Item = blaze_cas::Key> + '_ {
        self.toolchain_keys.iter().map(|&raw| blaze_cas::Key(blaze_ids::ContentId(raw)))
    }

    fn record_verified_entry(&mut self, pair: ([u8; 32], [u8; 32]), tabled: ItemKey, name: &[u8], entry: &[u8], ids: &RunIds<'_>) {
        let inserted = if is_closed_verified_entry(tabled, name, entry, ids, None) {
            self.verified_closed.insert(pair)
        } else {
            self.verified_workspace.insert(pair)
        };
        if inserted {
            self.verified_dirty = true;
        }
    }

    pub(crate) fn warm_len(&self) -> usize {
        self.warm_order.len()
    }

    /// The SFI executor calls only the validated unit entry. A report shim may share
    /// its test's tabled item but requires the launcher's C main calling convention.
    pub(crate) fn cached_pure_code_for_root(&self, head: StartHead) -> Option<&[u8]> {
        if head.line.form != blaze_ladder::run::special::EntryForm::Unit {
            return None;
        }
        self.pubs
            .get(&head.line.symbol.0)
            .filter(|entry| entry.purity.is_ok())
            .map(|entry| entry.bytes.as_slice())
    }

    /// Roots a test's root instances into the shared walk (idempotent for already-rooted symbols).
    /// Returns the first root's symbol (the test function itself for harnessed tests), or zero.
    pub(crate) fn root_test(&mut self, roots: &Roots<'_>) -> Result<[u8; 32], ParentError> {
        let fallback = roots.head().line.symbol.0;
        let mut first = [0u8; 32];
        for i in 0..roots.root_count() {
            let row = self
                .walk
                .root::<LadderRunError>(roots.root_row(i), MOST_WALKED)
                .map_err(|why| ParentError::Walk { symbol: fallback, why })?;
            if i == 0 {
                first = self.walk.symbol(row).0;
            }
        }
        Ok(first)
    }

    /// Ensures `symbol` (and every transitive static/vtable it references) is cached in `self`.
    /// Under `Codes::Pooled`, returns [`EnsureCached::NeedCode`] on a cold miss (after marking the
    /// row `How::Making`) so the calling child submits the job to `CodeRelay` and parks.
    #[expect(clippy::too_many_arguments, reason = "borrows the test's roots, ids, store and trace context")]
    pub(crate) fn ensure_cached(
        &mut self,
        symbol: Symbol,
        test_entry: [u8; 32],
        codes: Codes,
        roots: &Roots<'_>,
        ids: &ReadableRunIds<'h>,
        store: &mut dyn CodeStore,
        cx: &Cx,
        watch: &dyn Watch,
        alloc: Alloc<'_>,
    ) -> Result<EnsureCached, ParentError> {
        if self.pubs.contains_key(&symbol.0) {
            return Ok(EnsureCached::Ready(StepCounts { made: 0, found: 1, unkeyed: 0 }));
        }
        let code_sym = CodeSymbol(symbol.0);
        let head = roots.head();
        let Some(row) = self.walk.row_of(&code_sym) else {
            let Some(made) = roots.special(&code_sym, self.builder, store, alloc)? else {
                return Ok(EnsureCached::Unknown);
            };
            cx.span(FIRST_CALL_SPAN).event(HOW_SPECIAL);
            let entry = store
                .get(made.key)
                .map_err(|why| ParentError::Store { symbol: symbol.0, why })?
                .ok_or_else(|| ParentError::NotStored { symbol: symbol.0 })?;
            let record = entry_record(entry).map_err(|why| ParentError::Entry { symbol: symbol.0, why })?;
            let mut values = Covariant::new(Vec::new(), self.tables);
            let lands = with alloc = self.tables {
                run_parent::record_publication(symbol.0, record, head.personality.is_none(), &mut values, || Ok(self.names))?
            };
            if lands && head.personality.is_none() {
                return Err(ParentError::NoPersonality { function: None, path: None, symbol: symbol.0 });
            }
            self.list.clear();
            EntryForm.declared(entry, &mut self.list).map_err(|why| ParentError::Entry { symbol: symbol.0, why })?;
            if !self.list.statics().is_empty() || !self.list.thread_locals().is_empty() {
                return Err(ParentError::SpecialStatic { symbol: symbol.0 });
            }
            let mut named = with alloc = self.tables { CapScratch::new() };
            each_static_named(entry, |s| with alloc = self.tables { named.push(Symbol(s.0)) })
                .map_err(|why| ParentError::Entry { symbol: symbol.0, why })?;
            named.sort_unstable();
            dedup_sorted(&mut named);
            let mut declares = with alloc = self.tables { CapScratch::with_capacity(self.list.len()) };
            for i in 0..self.list.len() {
                let callee = self
                    .walk
                    .root::<LadderRunError>(self.list.row(i), MOST_WALKED)
                    .map_err(|why| ParentError::Walk { symbol: symbol.0, why })?;
                with alloc = self.tables { declares.push(Symbol(self.walk.symbol(callee).0)); }
            }
            let record_id = RecordId(blaze_blake3::hash(record));
            let bytes = with alloc = self.tables { copy_bytes(record) };
            let (purity, purity_detail) = match check_record_purity_detail(record) {
                Ok(()) => (Ok(()), None),
                Err((why, detail)) => (Err(why), Some(format_purity_detail(detail, self.tables))),
            };
            watch.see(Step::Answered(if made.found { Answered::Found } else { Answered::Made }));
            let cached = CachedPub {
                key: made.key,
                record: record_id,
                bytes,
                declares,
                named,
                values,
                lands,
                purity,
                purity_detail,
                entered: None,
                unkeyed: false,
                tabled: None,
            };
            self.by_record.insert(record_id.0, CachedRecord::Fn(symbol.0));
            self.pubs.insert(symbol.0, cached);
            // Do not add per-test C entry shims to `warm_order`.
            let is_entry_shim = symbol.0 == head.line.symbol.0;
            if !is_entry_shim && symbol.0 != test_entry && self.warm_order.len() < WARM_CAP {
                with alloc = self.tables { self.warm_order.push(symbol); }
            }
            return Ok(EnsureCached::Ready(StepCounts { made: usize::from(!made.found), found: usize::from(made.found), unkeyed: 0 }));
        };

        if matches!(self.walk.kind(row), RowKind::Static | RowKind::ThreadLocal) {
            return Ok(EnsureCached::Unknown);
        }

        let mut counts = StepCounts::default();
        let tabled = self.walk.tabled(row);
        let (stepped, entry_copy) = match self.step_or_begin_row(row, codes, roots, ids, store, cx, watch, &mut counts)? {
            StepRow::Ready(stepped, copy) => (stepped, copy),
            StepRow::Need(need) => return Ok(EnsureCached::NeedCode(need)),
        };
        let entry = entry_copy.as_slice();
        let record = entry_record(entry).map_err(|why| ParentError::Entry { symbol: symbol.0, why })?;
        let mut values = Covariant::new(Vec::new(), self.tables);
        let lands = with alloc = self.tables {
            run_parent::record_publication(symbol.0, record, head.personality.is_none(), &mut values, || Ok(self.names))?
        };
        if lands && head.personality.is_none() {
            let path = self.shown_of(tabled).and_then(|s| s.path().map(Into::into));
            return Err(ParentError::NoPersonality { function: Some(tabled), path, symbol: symbol.0 });
        }
        let unkeyed_step = matches!(stepped, Stepped::Unkeyed(_));
        let key = match stepped {
            Stepped::Found(k) | Stepped::Made(k) => k,
            Stepped::Unkeyed(_) => content_key(entry),
        };
        let record_id = RecordId(blaze_blake3::hash(record));
        let bytes = with alloc = self.tables { copy_bytes(record) };

        let mut declares = with alloc = self.tables { CapScratch::new() };
        let mut static_work: CapScratch<'_, usize> = with alloc = alloc { CapScratch::new() };
        for &callee in self.walk.declared(row) {
            let callee = usize::try_from(callee).unwrap_or(0);
            match self.walk.kind(callee) {
                RowKind::Instance => with alloc = self.tables { declares.push(Symbol(self.walk.symbol(callee).0)) },
                RowKind::Static | RowKind::ThreadLocal => with alloc = alloc { static_work.push(callee) },
            }
        }
        let mut named = with alloc = self.tables { CapScratch::new() };
        each_static_named(entry, |s| with alloc = self.tables { named.push(Symbol(s.0)) })
            .map_err(|why| ParentError::Entry { symbol: symbol.0, why })?;
        named.sort_unstable();
        dedup_sorted(&mut named);

        // Stage and resolve every transitive static/thread-local row not already in `self.datums`.
        // Under `Codes::Pooled`, a cold transitive static returns `NeedCode` BEFORE inserting any
        // staged datum into `self.datums` (or mutating `self.pubs`) so a retry never skips an
        // already-cached parent static whose child static was still cold (`StaticUnsent`).
        struct StagedDatum {
            at: usize,
            sym: [u8; 32],
            stepped: Stepped,
            entry: CapScratch<'static, u8>,
        }
        let mut staged = with alloc = alloc { CapScratch::new() };
        let mut seen_statics: Set<[u8; 32], FixedState, Alloc<'_>> = Set::new_in(alloc);
        let mut next = 0usize;
        while let Some(&at) = static_work.get(next) {
            next += 1;
            let static_sym = self.walk.symbol(at).0;
            if self.datums.contains_key(&static_sym) || !seen_statics.insert(static_sym) {
                continue;
            }
            let (s_stepped, s_entry_copy) = match self.step_or_begin_row(at, codes, roots, ids, store, cx, watch, &mut counts)? {
                StepRow::Ready(stepped, copy) => (stepped, copy),
                StepRow::Need(need) => return Ok(EnsureCached::NeedCode(need)),
            };
            for &callee in self.walk.declared(at) {
                let callee = usize::try_from(callee).unwrap_or(0);
                if matches!(self.walk.kind(callee), RowKind::Static | RowKind::ThreadLocal) {
                    let csym = self.walk.symbol(callee).0;
                    if !self.datums.contains_key(&csym) {
                        with alloc = alloc { static_work.push(callee); }
                    }
                }
            }
            with alloc = alloc {
                staged.push(Some(StagedDatum { at, sym: static_sym, stepped: s_stepped, entry: s_entry_copy }));
            }
        }

        // Commit all staged datums atomically now that the entire transitive static closure is ready.
        // Take in insertion order, releasing each temporary entry as its permanent copy lands.
        for item in staged.iter_mut().filter_map(Option::take) {
            let at = item.at;
            let static_sym = item.sym;
            let s_stepped = item.stepped;
            let s_entry = item.entry.as_slice();
            let s_datum = entry_record(s_entry).map_err(|why| ParentError::Entry { symbol: static_sym, why })?;
            let s_record = RecordId(blaze_blake3::hash(s_datum));
            let s_bytes = with alloc = self.tables { copy_bytes(s_datum) };

            let mut s_declares = with alloc = self.tables { CapScratch::new() };
            for &callee in self.walk.declared(at) {
                let callee = usize::try_from(callee).unwrap_or(0);
                if matches!(self.walk.kind(callee), RowKind::Instance) {
                    with alloc = self.tables { s_declares.push(Symbol(self.walk.symbol(callee).0)); }
                }
            }
            let mut s_named = with alloc = self.tables { CapScratch::new() };
            each_static_named(s_entry, |s| with alloc = self.tables { s_named.push(Symbol(s.0)) })
                .map_err(|why| ParentError::Entry { symbol: static_sym, why })?;
            s_named.sort_unstable();
            dedup_sorted(&mut s_named);
            self.cache_vtables(static_sym, s_entry)?;

            let s_unkeyed_step = matches!(s_stepped, Stepped::Unkeyed(_));
            let s_tabled = self.walk.tabled(at);
            let s_entered = if s_unkeyed_step {
                None
            } else {
                let s_name = self.walk.name(at);
                let ik = instance_key(CodeSymbol(static_sym), s_tabled, s_name, ids, self.builder, &self.builder.producer, self.tables);
                let entered = ik.map(|ik| {
                    let name_copy = with alloc = self.tables { copy_bytes(s_name) };
                    CachedEntered { symbol: FnName(static_sym), code_key: ik.0.0, tabled: s_tabled, name: name_copy }
                });
                if let (Stepped::Made(under), Some(ik)) = (s_stepped, ik) {
                    let name_slice = entered.as_ref().map_or(&[][..], |e| e.name.as_slice());
                    self.record_verified_entry((ik.0.0, under.0.0), s_tabled, name_slice, s_entry, ids);
                }
                entered
            };
            let s_unkeyed = s_unkeyed_step || s_entered.is_none();
            let (s_purity, s_purity_detail) = if s_unkeyed {
                let detail = with alloc = self.tables { Covariant::new(String::from_str("unkeyed static datum"), self.tables) };
                (Err(NotKept::Untraced), Some(detail))
            } else {
                match check_datum_purity_detail(s_datum) {
                    Ok(()) => (Ok(()), None),
                    Err((why, detail)) => (Err(why), Some(format_purity_detail(detail, self.tables))),
                }
            };
            let _ = self.unkeyed_entries.remove(&at);
            self.by_record.insert(s_record.0, CachedRecord::Datum(static_sym));
            self.datums.insert(
                static_sym,
                CachedDatum {
                    record: s_record,
                    bytes: s_bytes,
                    declares: s_declares,
                    named: s_named,
                    entered: s_entered,
                    unkeyed: s_unkeyed,
                    purity: s_purity,
                    purity_detail: s_purity_detail,
                },
            );
        }

        // Cache any vtable datums carried by this entry.
        self.cache_vtables(symbol.0, entry)?;

        // Compute `EnteredFn` metadata once for this function (and record newly made verified pair).
        let entered = if unkeyed_step {
            None
        } else {
            let name_slice = self.walk.name(row);
            let inst_key = instance_key(code_sym, tabled, name_slice, ids, self.builder, &self.builder.producer, self.tables);
            let entered = inst_key.map(|ik| {
                let name_copy = with alloc = self.tables { copy_bytes(name_slice) };
                CachedEntered { symbol: FnName(symbol.0), code_key: ik.0.0, tabled, name: name_copy }
            });
            if let (Stepped::Made(under), Some(ik)) = (stepped, inst_key) {
                let name_bytes = entered.as_ref().map_or(&[][..], |e| e.name.as_slice());
                self.record_verified_entry((ik.0.0, under.0.0), tabled, name_bytes, entry, ids);
            }
            entered
        };
        let unkeyed = unkeyed_step || entered.is_none();
        let (purity, purity_detail) = if unkeyed {
            let detail = with alloc = self.tables { Covariant::new(String::from_str("unkeyed code entry"), self.tables) };
            (Err(NotKept::Untraced), Some(detail))
        } else {
            let grant = self.std_purity_grant(tabled, ids)?;
            match check_record_purity_with_grant(record, grant) {
                Ok(()) => (Ok(()), None),
                Err((why, detail)) => (Err(why), Some(format_purity_detail(detail, self.tables))),
            }
        };

        let _ = self.unkeyed_entries.remove(&row);
        self.by_record.insert(record_id.0, CachedRecord::Fn(symbol.0));
        self.pubs.insert(
            symbol.0,
            CachedPub {
                key,
                record: record_id,
                bytes,
                declares,
                named,
                values,
                lands,
                purity,
                purity_detail,
                entered,
                unkeyed,
                tabled: Some(tabled),
            },
        );
        if symbol.0 != test_entry && self.warm_order.len() < WARM_CAP {
            with alloc = self.tables { self.warm_order.push(symbol); }
        }
        Ok(EnsureCached::Ready(counts))
    }

    fn cache_vtables(&mut self, owner_symbol: [u8; 32], entry: &[u8]) -> Result<(), ParentError> {
        let tables = self.tables;
        let datums = &mut self.datums;
        let by_record = &mut self.by_record;
        each_vtable_datum(
            entry,
            |vtable, vdatum| {
                if datums.contains_key(&vtable.0) {
                    return Ok(());
                }
                let record = RecordId(blaze_blake3::hash(vdatum));
                let bytes = with alloc = tables { copy_bytes(vdatum) };
                let mut declares = with alloc = tables { CapScratch::new() };
                let mut named = with alloc = tables { CapScratch::new() };
                if let Ok(view) = DatumView::read(vdatum) {
                    for i in 0..view.targets() {
                        let t = view.target(i);
                        match t.space {
                            Space::Func => with alloc = tables { declares.push(Symbol(t.symbol.0)) },
                            Space::Static | Space::Vtable | Space::Tls => with alloc = tables { named.push(Symbol(t.symbol.0)) },
                            Space::Outside | Space::WeakOutside => {}
                        }
                    }
                }
                named.sort_unstable();
                dedup_sorted(&mut named);
                let (v_purity, v_purity_detail) = match check_datum_purity_detail(vdatum) {
                    Ok(()) => (Ok(()), None),
                    Err((why, detail)) => (Err(why), Some(format_purity_detail(detail, tables))),
                };
                by_record.insert(record.0, CachedRecord::Datum(vtable.0));
                datums.insert(
                    vtable.0,
                    CachedDatum {
                        record,
                        bytes,
                        declares,
                        named,
                        entered: None,
                        unkeyed: false,
                        purity: v_purity,
                        purity_detail: v_purity_detail,
                    },
                );
                Ok(())
            },
            |why| ParentError::Entry { symbol: owner_symbol, why },
        )
    }

    /// Direct function edges in declaration order. No publication, static traversal or
    /// child-specific accounting happens on this path.
    pub(crate) fn declared_instance_callees<'a>(
        &self,
        symbol: [u8; 32],
        alloc: Alloc<'a>,
    ) -> CapScratch<'a, (usize, [u8; 32], ItemKey)> {
        let mut callees = with alloc = alloc { CapScratch::new() };
        let Some(row) = self.walk.row_of(&CodeSymbol(symbol)) else { return callees };
        for &child in self.walk.declared(row) {
            let Ok(child) = usize::try_from(child) else { continue };
            match self.walk.kind(child) {
                RowKind::Static | RowKind::ThreadLocal => continue,
                RowKind::Instance => {}
            }
            let sym = self.walk.symbol(child).0;
            let tabled = self.walk.tabled(child);
            if !crate::code_pool::Locality::cold(tabled, self.shared_front.as_ref(), || self.name_of(sym)) {
                with alloc = alloc { callees.push((child, sym, tabled)); }
            }
        }
        callees
    }

    /// A speculative hit only needs the walk's declarations. Leave copying the entry,
    /// preparing its publication, and reporting refusals to the actual first call.
    pub(crate) fn try_begin_speculative(
        &mut self,
        row: usize,
        roots: &Roots<'_>,
        ids: &ReadableRunIds<'h>,
        store: &mut dyn CodeStore,
        cx: &Cx,
        watch: &dyn Watch,
    ) -> SpeculativeStep {
        match self.walk.how(row) {
            How::Done(_) => return SpeculativeStep::AlreadyDone,
            How::Making => return SpeculativeStep::Skipped,
            How::Waiting => {}
        }
        let span = cx.span(FIRST_CALL_SPAN);
        match self.begin_waiting_row(row, Codes::Pooled, roots, ids, store, watch) {
            Ok(StartedRow::Ready(_)) => {
                span.event(HOW_FOUND);
                watch.see(Step::Answered(Answered::Found));
                SpeculativeStep::CachedReady
            }
            Ok(StartedRow::Ask(need)) => SpeculativeStep::Ask(need),
            Err(error) => {
                bstd::error::ignored(error, Ignore::SpeculativeRefusal);
                SpeculativeStep::Skipped
            }
        }
    }

    /// Steps `row` in the shared walk if `How::Waiting`, returns its stored/unkeyed entry if
    /// already `How::Done`, or returns [`StepRow::Need`] under `Codes::Pooled` on a cold miss (or
    /// when another child in this suite already began compiling `row`).
    #[expect(clippy::too_many_arguments, reason = "borrows walk state, ids, store and trace context")]
    fn step_or_begin_row(
        &mut self,
        row: usize,
        codes: Codes,
        roots: &Roots<'_>,
        ids: &ReadableRunIds<'h>,
        store: &mut dyn CodeStore,
        cx: &Cx,
        watch: &dyn Watch,
        counts: &mut StepCounts,
    ) -> Result<StepRow, ParentError> {
        let symbol = self.walk.symbol(row).0;
        match self.walk.how(row) {
            How::Done(stepped @ (Stepped::Found(key) | Stepped::Made(key))) => {
                let bytes = store
                    .get(key)
                    .map_err(|why| ParentError::Store { symbol, why })?
                    .ok_or_else(|| ParentError::NotStored { symbol })?;
                let copy = with alloc = self.tables { copy_bytes(bytes) };
                if matches!(stepped, Stepped::Made(_)) {
                    counts.made += 1;
                } else {
                    counts.found += 1;
                }
                Ok(StepRow::Ready(stepped, copy))
            }
            How::Done(stepped @ Stepped::Unkeyed(_)) => {
                let bytes = self.unkeyed_entries.get(&row).ok_or_else(|| ParentError::ResolvedTwice { symbol })?;
                let copy = with alloc = self.tables { copy_bytes(bytes.as_slice()) };
                counts.unkeyed += 1;
                Ok(StepRow::Ready(stepped, copy))
            }
            How::Making => {
                let Some(flight) = self.in_flight.get_mut(&row) else {
                    return Err(ParentError::ResolvedTwice { symbol });
                };
                if flight.key.is_some() {
                    flight.waiters += 1;
                    Ok(StepRow::Need(NeedCode::Ask(NeedAsk {
                        row,
                        epoch: flight.epoch,
                        symbol: flight.symbol,
                        key: flight.key,
                        order: flight.order,
                        proof: flight.proof,
                        entry: flight.entry,
                        start: flight.start,
                        enclosers: flight.enclosers,
                    })))
                } else {
                    Ok(StepRow::Need(NeedCode::WaitPeer { row, epoch: flight.epoch, symbol: flight.symbol }))
                }
            }
            How::Waiting => {
                let span = cx.span(FIRST_CALL_SPAN);
                let stepped = match self.begin_waiting_row(row, codes, roots, ids, store, watch)? {
                    StartedRow::Ready(stepped) => stepped,
                    StartedRow::Ask(need) => return Ok(StepRow::Need(NeedCode::Ask(need))),
                };
                match stepped {
                    Stepped::Found(_) => {
                        span.event(HOW_FOUND);
                        watch.see(Step::Answered(Answered::Found));
                        counts.found += 1;
                    }
                    Stepped::Made(_) => {
                        span.event(HOW_MADE);
                        watch.see(Step::Answered(Answered::Made));
                        counts.made += 1;
                    }
                    Stepped::Unkeyed(Unkeyed::NoRecord) => {
                        span.event(HOW_NO_RECORD);
                        watch.see(Step::Answered(Answered::Unkeyed));
                        counts.unkeyed += 1;
                    }
                    Stepped::Unkeyed(Unkeyed::Stale { .. }) => {
                        span.event(HOW_STALE);
                        watch.see(Step::Answered(Answered::Unkeyed));
                        counts.unkeyed += 1;
                    }
                }
                let raw = match stepped {
                    Stepped::Found(key) => store
                        .get(key)
                        .map_err(|why| ParentError::Store { symbol, why })?
                        .ok_or_else(|| ParentError::NotStored { symbol })?,
                    Stepped::Made(_) | Stepped::Unkeyed(_) => self.scratch.made(),
                };
                let copy = with alloc = self.tables { copy_bytes(raw) };
                Ok(StepRow::Ready(stepped, copy))
            }
        }
    }

    /// Demand and speculation share the runnable proof, stored-entry validation, and
    /// ownership of a newly issued make. Only a waiting row can acquire its first waiter.
    fn begin_waiting_row(
        &mut self,
        row: usize,
        codes: Codes,
        roots: &Roots<'_>,
        ids: &ReadableRunIds<'h>,
        store: &mut dyn CodeStore,
        watch: &dyn Watch,
    ) -> Result<StartedRow, ParentError> {
        let symbol = self.walk.symbol(row).0;
        let tabled = self.walk.tabled(row);
        let proof = ids.runnable(tabled).map_err(|why| ParentError::NotChecked {
            function: tabled,
            path: self.shown_of(tabled).and_then(|s| s.path().map(Into::into)),
            symbol,
            why,
        })?;
        let shown = watch.paths().then(|| self.shown_of(tabled)).flatten();
        let path = shown.as_ref().and_then(|s| s.path());
        watch.see(Step::Resolving { path: path.as_deref() });
        let enclosers = self.local_enclosers(row, tabled);
        let entry = roots.maker_entry();
        let start = roots.maker_start;
        let mut vm = LazyVerifyingMaker {
            names: self.names,
            builder: self.builder,
            typed: self.typed,
            tables: self.tables,
            make_watch: self.make_watch,
            entry,
            start,
            ids: *ids,
            enclosers,
            shared_front: self.shared_front.as_ref(),
            maker: &mut self.maker,
            checked_body_digest: None,
            verified_closed: &mut self.verified_closed,
            verified_workspace: &mut self.verified_workspace,
            verified_dirty: &mut self.verified_dirty,
        };
        let stale_before = self.walk.counts().stale_reads;
        let pending = match codes {
            Codes::Serial => {
                let one = CodePool::walk_one(
                    &mut self.walk, row, ids, store, self.builder, &self.builder.producer, &mut vm,
                    &proof, &EntryForm, MOST_WALKED, &mut self.scratch,
                ).map_err(|why| ParentError::Walk { symbol, why })?;
                return Ok(StartedRow::Ready(one.stepped));
            }
            Codes::Pooled => match self.walk.begin(
                row, ids, store, self.builder, &self.builder.producer, &mut vm,
                &EntryForm, MOST_WALKED, &mut self.scratch,
            ).map_err(|why| ParentError::Walk { symbol, why })? {
                Begun::Stepped(one) => return Ok(StartedRow::Ready(one.stepped)),
                Begun::Make(pending) => pending,
            },
        };
        let epoch = self.next_epoch;
        self.next_epoch = self.next_epoch.wrapping_add(1).max(1);
        // A stale shared entry (e.g. different global allocator) requires a private make.
        let key = if self.walk.counts().stale_reads > stale_before { None } else { pending.key() };
        let order = pending.order();
        self.in_flight.insert(row, InFlight {
            pending, epoch, key, order, proof, symbol, entry, start, enclosers,
            waiters: 1,
            private_active: false,
        });
        Ok(StartedRow::Ask(NeedAsk { row, epoch, symbol, key, order, proof, entry, start, enclosers }))
    }

    /// Collects any body-local keys (`LibKey::INNER` set) in `tabled` or the encoded generic
    /// arguments of `row`, together with their outermost-first same-crate declarer chain from
    /// `Walk::declarer` (fast-path returns empty in ~20 ns when no key is local).
    fn local_enclosers(&self, row: usize, key: ItemKey) -> LocalEnclosers {
        local_enclosers_of(&self.walk, row, key)
    }

    /// Builds a `code_pool` [`SuiteRequest`] for `need`, copying the row's instance name into `alloc`.
    pub(crate) fn job_for(&self, suite: SuiteId, need: &NeedAsk, alloc: SharedAlloc<'static>) -> SuiteRequest {
        let name_slice = self.walk.name(need.row);
        let mut name = SVec::with_capacity_in(name_slice.len(), alloc);
        name.extend_from_slice(name_slice);
        SuiteRequest { suite, order: need.order, name, proof: need.proof, entry: need.entry, start: need.start, enclosers: need.enclosers }
    }

    /// Verifies a `CodeRelay` entry produced by another suite before accepting it into this
    /// suite's `Walk`. Two suites can share a `CodeKey` for a toolchain item while differing in
    /// global bindings (`#[global_allocator]`, `#[panic_handler]`, `#[rustc_std_internal_symbol]`)
    /// or dependency features; accepting an unverified cross-suite entry would inject foreign
    /// items or wrong bindings into this suite's walk.
    pub(crate) fn verify_cross_suite_in_flight(
        &mut self,
        row: usize,
        epoch: u64,
        entry: &[u8],
        ids: &ReadableRunIds<'h>,
        scratch_alloc: Alloc<'_>,
    ) -> Result<CrossSuiteVerdict, ParentError> {
        let Some(flight) = self.in_flight.get(&row).filter(|flight| flight.epoch == epoch) else {
            return Ok(CrossSuiteVerdict::AlreadyDone);
        };
        if flight.private_active {
            return Ok(CrossSuiteVerdict::Retry);
        }
        let key = flight.key;
        let symbol = flight.symbol;
        let maker_entry = flight.entry;
        let maker_start = flight.start;
        let enclosers = flight.enclosers;

        // Fast check: every declared callee (and its name's items), static, and thread-local
        // must belong to a crate present in this suite's `RunIds`.
        let mut declared = DeclaredList::new_in(scratch_alloc);
        if EntryForm.declared(entry, &mut declared).is_err() {
            return Ok(CrossSuiteVerdict::Retry);
        }
        for i in 0..declared.len() {
            let (callee, callee_name) = declared.row(i);
            if !is_synthetic_item_key(callee) && ids.crate_fact(callee).is_none() {
                return Ok(CrossSuiteVerdict::Retry);
            }
            let mut all_present = true;
            if each_item(callee_name, |item| {
                if ids.crate_fact(item).is_none() {
                    all_present = false;
                }
            })
            .is_err()
                || !all_present
            {
                return Ok(CrossSuiteVerdict::Retry);
            }
        }
        if declared.statics().iter().any(|&item| ids.crate_fact(item).is_none())
            || declared.thread_locals().iter().any(|&item| ids.crate_fact(item).is_none())
        {
            return Ok(CrossSuiteVerdict::Retry);
        }

        let Ok(rows) = EntryForm.reads(entry) else {
            return Ok(CrossSuiteVerdict::Retry);
        };
        if rows == 0 {
            return Ok(CrossSuiteVerdict::Holds);
        }

        let tabled = self.walk.tabled(row);
        let name_slice = self.walk.name(row);
        let mut vm = LazyVerifyingMaker {
            names: self.names,
            builder: self.builder,
            typed: self.typed,
            tables: self.tables,
            make_watch: self.make_watch,
            entry: maker_entry,
            start: maker_start,
            ids: *ids,
            enclosers,
            shared_front: self.shared_front.as_ref(),
            maker: &mut self.maker,
            checked_body_digest: None,
            verified_closed: &mut self.verified_closed,
            verified_workspace: &mut self.verified_workspace,
            verified_dirty: &mut self.verified_dirty,
        };
        // Propagate genuine suite-local maker construction errors, then treat any read-list
        // mismatch or foreign-crate lookup error during verification as `Retry`.
        vm.ensure_maker()
            .map_err(|why| ParentError::Walk { symbol, why: WalkError::Make { tabled, why } })?;
        let verdict = match key {
            Some(key) => vm.verify_keyed(key, content_key(entry), tabled, name_slice, entry),
            None => vm.verify(tabled, name_slice, entry),
        };
        Ok(match verdict {
            Ok(Some(Verdict::Holds)) => CrossSuiteVerdict::Holds,
            Ok(Some(Verdict::Stale { .. } | Verdict::Needs { .. })) | Ok(None) | Err(_) => CrossSuiteVerdict::Retry,
        })
    }

    /// Transitions an in-flight `(row, epoch)` to a suite-private (`key: None`) `CodeRelay` ask
    /// after a cross-suite answer was rejected or refused. At most one child submits the private
    /// job (`RetryDecision::Submit`); peers waiting on the same `(row, epoch)` convert to
    /// `RetryDecision::WaitPeer` and release their `CodeRelay` waiter count.
    pub(crate) fn begin_suite_private_retry(
        &mut self,
        suite: SuiteId,
        row: usize,
        epoch: u64,
        alloc: SharedAlloc<'static>,
    ) -> RetryDecision {
        let Some(flight) = self.in_flight.get_mut(&row).filter(|flight| flight.epoch == epoch) else {
            return RetryDecision::AlreadyDone;
        };
        if flight.private_active {
            flight.waiters = flight.waiters.saturating_sub(1);
            return RetryDecision::WaitPeer;
        }
        flight.private_active = true;
        flight.key = None;
        let order = flight.order;
        let proof = flight.proof;
        let entry = flight.entry;
        let start = flight.start;
        let enclosers = flight.enclosers;
        let name_slice = self.walk.name(row);
        let mut name = SVec::with_capacity_in(name_slice.len(), alloc);
        name.extend_from_slice(name_slice);
        RetryDecision::Submit(SuiteRequest { suite, order, name, proof, entry, start, enclosers })
    }

    /// Finishes an in-flight pooled row when a worker returns `entry`: stores into CAS via
    /// `Walk::finish`, records `(instance_key, content_key)` in `self.verified` for `BZTV`, and
    /// retains unkeyed bytes in `self.unkeyed_entries` until `ensure_cached` caches the row.
    /// Idempotent across multiple waiters sharing the same `(row, epoch)`.
    #[expect(clippy::too_many_arguments, reason = "finishes a worker's entry into the shared walk, CAS store, and verified cache")]
    pub(crate) fn finish_in_flight(
        &mut self,
        row: usize,
        epoch: u64,
        entry: &[u8],
        poly_artifact: Option<&PolyCanonicalArtifact>,
        ids: &ReadableRunIds<'h>,
        store: &mut dyn CodeStore,
        cx: &Cx,
        watch: &dyn Watch,
    ) -> Result<(), ParentError> {
        if !self.in_flight.get(&row).map_or(false, |flight| flight.epoch == epoch) {
            return Ok(());
        }
        let Some(flight) = self.in_flight.remove(&row) else {
            return Ok(());
        };
        let one = self
            .walk
            .finish_with_poly::<LadderRunError>(
                flight.pending, entry, poly_artifact, ids, store, &EntryForm, MOST_WALKED, &mut self.scratch,
            )
            .map_err(|why| ParentError::Walk { symbol: flight.symbol, why })?;
        let stepped = one.stepped;
        let span = cx.span(FIRST_CALL_SPAN);
        match stepped {
            Stepped::Found(_) => {
                span.event(HOW_FOUND);
                watch.see(Step::Answered(Answered::Found));
            }
            Stepped::Made(under) => {
                span.event(HOW_MADE);
                watch.see(Step::Answered(Answered::Made));
                let tabled = self.walk.tabled(row);
                let name_slice = self.walk.name(row);
                if let Some(ik) = instance_key(CodeSymbol(flight.symbol), tabled, name_slice, ids, self.builder, &self.builder.producer, self.tables) {
                    let is_closed = is_closed_verified_entry(tabled, name_slice, entry, ids, None);
                    let inserted = if is_closed {
                        self.verified_closed.insert((ik.0.0, under.0.0))
                    } else {
                        self.verified_workspace.insert((ik.0.0, under.0.0))
                    };
                    if inserted {
                        self.verified_dirty = true;
                    }
                }
            }
            Stepped::Unkeyed(Unkeyed::NoRecord) => {
                span.event(HOW_NO_RECORD);
                watch.see(Step::Answered(Answered::Unkeyed));
                let copy = with alloc = self.tables { copy_bytes(entry) };
                self.unkeyed_entries.insert(row, copy);
            }
            Stepped::Unkeyed(Unkeyed::Stale { .. }) => {
                span.event(HOW_STALE);
                watch.see(Step::Answered(Answered::Unkeyed));
                let copy = with alloc = self.tables { copy_bytes(entry) };
                self.unkeyed_entries.insert(row, copy);
            }
        }
        Ok(())
    }

    /// Abandons an in-flight pooled row when a worker refuses it so the row returns cleanly to
    /// `How::Waiting` (refusals are never cached). Idempotent across multiple waiters.
    pub(crate) fn refused_in_flight(&mut self, row: usize, epoch: u64) -> Result<(), ParentError> {
        if !self.in_flight.get(&row).map_or(false, |flight| flight.epoch == epoch) {
            return Ok(());
        }
        let Some(flight) = self.in_flight.remove(&row) else {
            return Ok(());
        };
        self.walk
            .abandon::<LadderRunError>(flight.pending)
            .map_err(|why| ParentError::Walk { symbol: flight.symbol, why })
    }

    /// Releases one child's waiter count on `(row, epoch)` (e.g. on child drop, timeout, or late
    /// wake). Abandons the underlying `Walk` row only when the last waiter leaves.
    pub(crate) fn release_in_flight(&mut self, row: usize, epoch: u64, private_retry: bool) {
        let blaze_hash::hash_map::Entry::Occupied(mut entry) = self.in_flight.entry(row) else { return };
        let flight = entry.get_mut();
        if flight.epoch != epoch {
            return;
        }
        if private_retry {
            flight.private_active = false;
        }
        flight.waiters = flight.waiters.saturating_sub(1);
        if flight.waiters == 0 {
            let flight = entry.remove();
            if let Err(why) = self.walk.abandon::<LadderRunError>(flight.pending) {
                use std::io::Write;
                if let Err(error) = writeln!(std::io::stderr().lock(), "blaze: abandoning suite row {row} at epoch {epoch} failed: {why}") {
                    bstd::error::ignored(error, Ignore::CleanupDiagnostic);
                }
            }
        }
    }

    /// Whether `(row, epoch)` is still actively in flight on a worker.
    pub(crate) fn is_in_flight(&self, row: usize, epoch: u64) -> bool {
        self.in_flight.get(&row).map_or(false, |flight| flight.epoch == epoch)
    }

    /// Gathers all unsent datums, transitive declares, named statics, inline byte slices,
    /// `EnteredFn` refs, and datum purity for publishing cached `symbol` to a specific child.
    #[expect(clippy::too_many_arguments, reason = "fills reusable output buffers for one child publication")]
    pub(crate) fn gather_for_child<'s>(
        &'s self,
        symbol: Symbol,
        head: StartHead,
        child: &mut ChildSent<'_>,
        out_declares: &mut Vec<Symbol>,
        out_data: &mut Vec<Datum>,
        out_named: &mut Vec<Symbol>,
        out_inline: &mut Vec<(RecordId, &'s [u8])>,
        out_entered: &mut Vec<&'s CachedEntered>,
        any_unkeyed: &mut bool,
        datums_purity: &mut Result<(), NotKept>,
        datums_purity_detail: &mut Option<&'s str>,
    ) -> Result<Option<&'s CachedPub>, ParentError> using alloc: Alloc<'_> {
        let Some(entry) = self.pubs.get(&symbol.0) else {
            return Ok(None);
        };
        if entry.lands && head.personality.is_none() {
            let path = entry.tabled.and_then(|item| self.shown_of(item)).and_then(|s| s.path().map(Into::into));
            return Err(ParentError::NoPersonality { function: entry.tabled, path, symbol: symbol.0 });
        }
        out_declares.clear();
        out_data.clear();
        out_named.clear();
        out_inline.clear();
        out_entered.clear();
        *any_unkeyed = entry.unkeyed;
        *datums_purity = Ok(());
        *datums_purity_detail = None;

        out_declares.extend_from_slice(entry.declares.as_slice());
        out_named.extend_from_slice(entry.named.as_slice());
        if let Some(entered) = entry.entered.as_ref() {
            out_entered.push(entered);
        }
        if child.sent_records.insert(entry.record.0) {
            out_inline.push((entry.record, entry.bytes.as_slice()));
        }

        let descriptor = blaze_ladder::symbols::tls_desc_symbol().0;
        let mut idx = 0usize;
        while let Some(&static_sym) = out_named.get(idx) {
            idx += 1;
            if static_sym.0 == descriptor {
                continue;
            }
            if !child.told.insert(static_sym.0) {
                continue;
            }
            let Some(datum) = self.datums.get(&static_sym.0) else {
                // Missing datum: leave for `Needs::publish` to report `StaticUnsent`.
                continue;
            };
            if datum.unkeyed {
                *any_unkeyed = true;
            }
            if datums_purity.is_ok() {
                if let Err(why) = datum.purity {
                    *datums_purity = Err(why);
                    *datums_purity_detail = datum.purity_detail.as_ref().map(|detail| detail.as_str());
                }
            }
            out_data.push(Datum { symbol: static_sym, record: datum.record });
            if child.sent_records.insert(datum.record.0) {
                out_inline.push((datum.record, datum.bytes.as_slice()));
            }
            out_declares.extend_from_slice(datum.declares.as_slice());
            out_named.extend_from_slice(datum.named.as_slice());
            if let Some(entered) = datum.entered.as_ref() {
                out_entered.push(entered);
            }
        }
        out_named.sort_unstable();
        dedup_sorted(out_named);
        Ok(Some(entry))
    }

    /// Batch-pre-publishes warm functions from `self.warm_order` into `out` via `needs` for an
    /// impure child (`keep.is_err()`). Pure tests never receive pre-published functions so their
    /// `entered_fns` and `BZTR` addresses stay exact and deterministic across runs (rule 25).
    #[expect(clippy::too_many_arguments, reason = "pre-publishes cached suite entries into one impure child's wire buffer")]
    pub(crate) fn prepublish_warm<A: Allocator>(
        &self,
        test_entry: [u8; 32],
        head: StartHead,
        child: &mut ChildSent<'_>,
        needs: &mut Needs<'_>,
        out: &mut crate::run_parent::WireOut<A>,
        tally: &mut Tally,
        scratch_alloc: Alloc<'_>,
    ) -> Result<usize, ParentError> {
        self.prepublish_warm_bounded(test_entry, head, child, needs, out, tally, usize::MAX, scratch_alloc)
    }

    /// Bounded variant of [`Self::prepublish_warm`] that stops before `out.len()` exceeds
    /// `max_out_len`, preflighting every byte of the complete unsent publication (function bytes,
    /// all unsent transitive static datums, and wire framing) without mutating `child` so any
    /// remaining warm functions are published in later turns or served on demand (rule 18).
    #[expect(clippy::too_many_arguments, reason = "pre-publishes cached suite entries into one impure child's wire buffer under a byte cap")]
    pub(crate) fn prepublish_warm_bounded<A: Allocator>(
        &self,
        test_entry: [u8; 32],
        head: StartHead,
        child: &mut ChildSent<'_>,
        needs: &mut Needs<'_>,
        out: &mut crate::run_parent::WireOut<A>,
        tally: &mut Tally,
        max_out_len: usize,
        scratch_alloc: Alloc<'_>,
    ) -> Result<usize, ParentError> {
        let start = child.warm_cursor;
        let total = self.warm_order.len();
        if start >= total {
            return Ok(0);
        }
        let mut declares = with alloc = scratch_alloc { CapScratch::new() };
        let mut data = with alloc = scratch_alloc { CapScratch::new() };
        let mut named = with alloc = scratch_alloc { CapScratch::new() };
        let mut inline = with alloc = scratch_alloc { CapScratch::new() };
        let mut entered = with alloc = scratch_alloc { CapScratch::new() };
        let mut published = 0usize;
        let mut next_cursor = start;
        for &sym in self.warm_order.iter().skip(start) {
            if out.len() >= max_out_len {
                break;
            }
            next_cursor += 1;
            if sym.0 == test_entry || needs.is_settled(&sym) {
                continue;
            }
            let Some(entry) = self.pubs.get(&sym.0) else { continue };
            if entry.lands && head.personality.is_none() {
                continue;
            }
            // Preflight EVERY byte the complete unsent publication (function inline bytes, all
            // unsent transitive static datums, and wire framing) would append BEFORE mutating
            // `child.sent_records` or `child.told`, including on the very first warm entry.
            if max_out_len < usize::MAX {
                let needed = preflight_entry_wire_bytes(entry, &self.datums, child, scratch_alloc);
                if out.len().saturating_add(needed) > max_out_len {
                    next_cursor -= 1;
                    break;
                }
            }
            let mut any_unkeyed = false;
            let mut datums_purity = Ok(());
            let mut datums_purity_detail = None;
            let gathered = with alloc = scratch_alloc {
                self.gather_for_child(
                    sym,
                    head,
                    child,
                    &mut declares,
                    &mut data,
                    &mut named,
                    &mut inline,
                    &mut entered,
                    &mut any_unkeyed,
                    &mut datums_purity,
                    &mut datums_purity_detail,
                )
            };
            let Some(entry) = gathered? else {
                continue;
            };
            if needs.publish_precomputed(
                sym,
                entry.record,
                declares.as_slice(),
                data.as_slice(),
                named.as_slice(),
                entry.values.as_slice(),
                inline.as_slice(),
                out,
            )? {
                published += 1;
                let rows = 1 + data.len();
                tally.reached += rows;
                tally.found += rows;
            }
        }
        child.warm_cursor = next_cursor;
        Ok(published)
    }

    pub(crate) fn read_record(&self, record: &RecordId, into: &mut bstd::mem::Bytes<'_>) -> Result<(), ParentError> {
        let Some(&which) = self.by_record.get(&record.0) else {
            return Err(ParentError::NotStored { symbol: record.0 });
        };
        let bytes = match which {
            CachedRecord::Fn(sym) => self.pubs.get(&sym).map(|p| p.bytes.as_slice()),
            CachedRecord::Datum(sym) => self.datums.get(&sym).map(|d| d.bytes.as_slice()),
        }
        .ok_or_else(|| ParentError::NotStored { symbol: record.0 })?;
        into.try_extend(bytes).map_err(|_| ParentError::Sent {
            record: record.0,
            why: crate::run_bytes::SentWhy::NoRoom { len: bytes.len() },
        })
    }

    fn shown_of(&self, item: ItemKey) -> Option<blaze_ladder::front2::item_shown::ItemShown> {
        use blaze_ladder::front2::source::NamesSource;
        let lib = self.names.records.key_beginning(item.0.to_be_bytes())?;
        Some(blaze_ladder::front2::item_shown::ItemShown::of_lib(self.names.records, lib))
    }

    /// Returns the narrow [`StdPurityGrant`] for `tabled` iff it is one of the audited items in
    /// the pinned toolchain's `std` crate (`CodeClass::Toolchain` + `lang_crates`), never for any
    /// user crate.
    fn std_purity_grant(&self, tabled: ItemKey, ids: &ReadableRunIds<'h>) -> Result<StdPurityGrant, ParentError> {
        use blaze_ladder::code_records::CodeClass;
        use blaze_ladder::front2::source::NamesSource;
        if ids.class(tabled) != CodeClass::Toolchain {
            return Ok(StdPurityGrant::None);
        }
        let Some(lib) = self.names.records.key_beginning(tabled.0.to_be_bytes()) else {
            return Ok(StdPurityGrant::None);
        };
        let Some(krate) = self.names.records.crate_of(lib) else {
            return Ok(StdPurityGrant::None);
        };
        if !self.names.lang_crates.contains(&krate) {
            return Ok(StdPurityGrant::None);
        }
        let module_is = |item: blaze_id::ItemKey, want: &[&str]| {
            let Some(module) = self.names.records.home_of(item) else {
                return Ok(false);
            };
            let Some(record) = self.names.records.items_record(krate) else {
                return Ok(false);
            };
            audited_module_is(module, record.root_module(), record.modules(), want, |key| record.module(key))
        };
        if self.names.records.name_of(lib) == Some("environ")
            && module_is(lib, &["std", "sys", "env", "unix"])?
        {
            return Ok(StdPurityGrant::StdEnvEnviron);
        }
        if let Some((owner, member)) = self.names.records.member_owner(lib) {
            if matches!(member, "write" | "write_vectored")
                && module_is(owner, &["std", "sys", "fd", "unix"])?
            {
                return Ok(StdPurityGrant::StdFdWrite);
            }
        }
        if self.names.records.name_of(lib) == Some("register")
            && module_is(lib, &["std", "sys", "thread_local", "destructors", "linux_like"])?
        {
            return Ok(StdPurityGrant::StdLinuxTlsDtor);
        }
        Ok(StdPurityGrant::None)
    }

    pub(crate) fn name_of(&self, symbol: [u8; 32]) -> Named {
        let Some(row) = self.walk.row_of(&CodeSymbol(symbol)) else {
            return Named::NoRow;
        };
        let tabled = self.walk.tabled(row);
        let name = self.walk.name(row);
        if let Some(shown) = self.maker.as_ref().and_then(|maker| maker.instance_shown(tabled, name)) {
            return Named::Shown { item: shown.item, args: shown.args };
        }
        self.named_from_records(tabled)
    }

    fn named_from_records(&self, item: ItemKey) -> Named {
        match self.shown_of(item) {
            Some(item) => Named::Shown { item, args: None },
            None => Named::Item(item),
        }
    }

    pub(crate) fn site_of(&self, item: ItemKey, site: u32) -> Option<SiteShown> {
        let (file, line, column) = self.maker.as_ref()?.site_shown(item, site)?;
        Some(SiteShown { file: file.into(), line, column })
    }

    /// Builds a deterministic, content-addressed `BZEX01` warm-boot slab (`out_image`) and its
    /// matching `BZBF01` stubbed-slot walk frontier (`out_frontier`) directly from the warm
    /// functions and datums already cached in `self` (zero extra CAS reads).
    ///
    /// Returns the number of bound warm functions embedded in the slab (`0` when no complete warm
    /// function group is ready yet).
    pub(crate) fn build_warm_boot_image(
        &self,
        head: StartHead,
        geom: crate::boot_image::Geometry,
        test_calls: Option<&[Symbol]>,
        scratch: Alloc<'_>,
        out_image: &mut Vec<u8>,
        out_frontier: &mut Vec<u8>,
    ) -> Result<usize, crate::boot_image::BootImageError> {
        // Test entry shims and test functions are deliberately absent from warm_order. Use
        // this child's own demands, including its entry, without baking sibling code into it.
        let warm = test_calls.unwrap_or(self.warm_order.as_slice());
        if warm.is_empty() {
            return Ok(0);
        }
        let tls_desc_sym = blaze_ladder::symbols::tls_desc_symbol().0;
        let entry_sym = head.line.symbol.0;

        // Canonical deterministic ordering (Rule 25): entry symbol first (if warm), then every
        // other warm symbol sorted ascending and deduplicated.
        let mut syms = with alloc = scratch { CapScratch::with_capacity(warm.len()) };
        for &sym in warm {
            if self.pubs.contains_key(&sym.0) {
                with alloc = scratch {
                    syms.push(sym.0);
                }
            }
        }
        syms.sort_unstable();
        dedup_sorted(&mut syms);
        if let Ok(pos) = syms.binary_search(&entry_sym) {
            syms[..=pos].rotate_right(1);
        }

        let mut flat_datums = with alloc = scratch { CapScratch::new() };
        let mut group_meta = with alloc = scratch { CapScratch::with_capacity(syms.len()) };
        let mut queue = with alloc = scratch { CapScratch::new() };
        let mut seen_statics = guard(blaze_hash::cap::Set::with_hasher(BuildKeyHasher::default()), scratch);

        for &sym in syms.iter() {
            let Some(entry) = self.pubs.get(&sym) else {
                continue;
            };
            if entry.lands && head.personality.is_none() {
                continue;
            }
            let code_view = read_record(entry.bytes.as_slice())
                .map_err(|why| crate::boot_image::BootImageError::DecodeCode { symbol: sym, why })?;

            let mut names_tls_desc = false;
            queue.clear();
            seen_statics.0.clear();
            for &s in entry.named.iter() {
                if s.0 == tls_desc_sym {
                    names_tls_desc = true;
                } else {
                    with alloc = scratch {
                        queue.push(s.0);
                    }
                }
            }
            for t in 0..code_view.targets() {
                let target = code_view.target(t);
                match target.space {
                    Space::Tls => {
                        names_tls_desc = true;
                        with alloc = scratch {
                            queue.push(target.symbol.0);
                        }
                    }
                    Space::Static | Space::Vtable => {
                        if target.symbol.0 == tls_desc_sym {
                            names_tls_desc = true;
                        } else {
                            with alloc = scratch {
                                queue.push(target.symbol.0);
                            }
                        }
                    }
                    Space::Func | Space::Outside | Space::WeakOutside => {}
                }
            }

            let datum_from = flat_datums.len();
            let mut complete = true;
            let mut q_idx = 0usize;
            while let Some(&static_sym) = queue.get(q_idx) {
                q_idx += 1;
                if static_sym == tls_desc_sym {
                    names_tls_desc = true;
                    continue;
                }
                if !(with alloc = scratch { seen_statics.0.insert(static_sym) }) {
                    continue;
                }
                let Some(datum) = self.datums.get(&static_sym) else {
                    complete = false;
                    break;
                };
                let dview = DatumView::read(datum.bytes.as_slice())
                    .map_err(|why| crate::boot_image::BootImageError::DecodeDatum { symbol: static_sym, why })?;
                with alloc = scratch {
                    flat_datums.push(DatumInput { symbol: static_sym, bytes: datum.bytes.as_slice() });
                }
                for &s in datum.named.iter() {
                    if s.0 == tls_desc_sym {
                        names_tls_desc = true;
                    } else {
                        with alloc = scratch {
                            queue.push(s.0);
                        }
                    }
                }
                for t in 0..dview.targets() {
                    let target = dview.target(t);
                    if matches!(target.space, Space::Static | Space::Vtable) {
                        if target.symbol.0 == tls_desc_sym {
                            names_tls_desc = true;
                        } else {
                            with alloc = scratch {
                                queue.push(target.symbol.0);
                            }
                        }
                    }
                }
            }
            if !complete {
                flat_datums.truncate(datum_from);
                continue;
            }
            with alloc = scratch {
                group_meta.push((sym, entry, datum_from, flat_datums.len(), names_tls_desc, code_view.verified_bytes()));
            }
        }

        if group_meta.is_empty() {
            return Ok(0);
        }

        let mut inputs = with alloc = scratch { CapScratch::with_capacity(group_meta.len()) };
        for &(sym, entry, from, to, names_tls_desc, proof) in group_meta.iter() {
            with alloc = scratch {
                inputs.push(GroupInput {
                    symbol: sym,
                    record_id: entry.record.0,
                    code_bytes: proof.bytes(),
                    proof: Some(proof),
                    values: entry.values.as_slice(),
                    datums: flat_datums.get(from..to).ok_or_else(|| crate::boot_image::BootImageError::BadSection { what: "warm group datums" })?,
                    names_tls_desc,
                    slot_flags: 0,
                });
            }
        }
        let start = out_image.len();
        build_image(head, inputs.as_slice(), geom, false, scratch, out_image)?;
        let image = out_image.get(start..).ok_or_else(|| crate::boot_image::BootImageError::BadSection { what: "warm image" })?;
        let view = ImageView::read(image)?;
        with alloc = scratch { encode_boot_frontier(&self.walk, &view, out_frontier); }
        Ok(inputs.len())
    }

    /// Seeds `self.walk` with the stubbed-slot `(tabled, name, declarer)` chains persisted in a
    /// `BZBF01` frontier record so cold misses from a CAS-loaded `BZEX01` slab resolve cleanly
    /// including body-local closures (`local_enclosers_of`).
    ///
    /// Returns `Ok(true)` when valid and seeded, or `Ok(false)` when the frontier bytes fail
    /// magic/digest/structural checks (caller treats as a cache miss).
    pub(crate) fn seed_boot_frontier(
        &mut self,
        frontier_bytes: &[u8],
        scratch: Alloc<'_>,
    ) -> Result<bool, ParentError> {
        let Some(rows) = (with alloc = scratch { decode_boot_frontier(frontier_bytes) }) else {
            return Ok(false);
        };
        let mut walk_rows = with alloc = scratch { CapScratch::with_capacity(rows.len()) };
        for row in rows.iter() {
            let walk_row = match row.declarer {
                None => self
                    .walk
                    .root::<LadderRunError>((row.tabled, row.name), MOST_WALKED)
                    .map_err(|why| ParentError::Walk { symbol: [0; 32], why })?,
                Some(parent_idx) => {
                    let Some(&parent_walk_row) = walk_rows.get(parent_idx) else {
                        return Ok(false);
                    };
                    self.walk
                        .root_from::<LadderRunError>(parent_walk_row, (row.tabled, row.name), MOST_WALKED)
                        .map_err(|why| ParentError::Walk { symbol: [0; 32], why })?
                }
            };
            with alloc = scratch {
                walk_rows.push(walk_row);
            }
        }
        Ok(true)
    }
}

/// Magic header for the `BZBF01` stubbed-slot walk frontier paired with a `BZEX01` image.
const BOOT_FRONTIER_MAGIC: [u8; 8] = *b"BZBF01\0\0";
const BOOT_FRONTIER_HEADER_LEN: usize = 44;
const BOOT_FRONTIER_MAX_NAME: usize = 64 * 1024;
const BOOT_FRONTIER_MAX_CHAIN: usize = 64;

struct FrontierRow<'a> {
    tabled: ItemKey,
    declarer: Option<usize>,
    name: &'a [u8],
}

fn encode_boot_frontier(
    walk: &Walk<'_>,
    view: &crate::boot_image::ImageView<'_>,
    out: &mut Vec<u8>,
) using alloc: Alloc<'_> {
    let mut row_to_idx = guard(blaze_hash::cap::Map::new(), alloc);
    let mut ordered = CapScratch::new();
    let mut chain = CapScratch::new();

    for i in 0..view.slot_count() {
        let slot = view.slot(i);
        if slot.code_off != crate::boot_image::NONE_U32 {
            continue;
        }
        let Some(walk_row) = walk.row_of(&CodeSymbol(slot.symbol)) else {
            continue;
        };
        if row_to_idx.0.contains_key(&walk_row) {
            continue;
        }
        chain.clear();
        let mut cur = Some(walk_row);
        for _ in 0..BOOT_FRONTIER_MAX_CHAIN {
            let Some(r) = cur else { break };
            if row_to_idx.0.contains_key(&r) {
                break;
            }
            chain.push(r);
            cur = walk.declarer(r);
        }
        for &r in chain.iter().rev() {
            if row_to_idx.0.contains_key(&r) {
                continue;
            }
            let parent_idx = walk.declarer(r).and_then(|p| row_to_idx.0.get(&p).copied());
            let Ok(idx) = u32::try_from(ordered.len()) else {
                break;
            };
            row_to_idx.0.insert(r, idx);
            ordered.push((r, parent_idx));
        }
    }

    let start = out.len();
    out.extend_from_slice(&BOOT_FRONTIER_MAGIC);
    let count_u32 = u32::try_from(ordered.len()).unwrap_or(u32::MAX);
    out.extend_from_slice(&count_u32.to_le_bytes());
    out.extend_from_slice(&[0u8; 32]); // digest placeholder

    for &(walk_row, parent_idx) in ordered.iter() {
        let tabled = walk.tabled(walk_row).0;
        let name = walk.name(walk_row);
        let decl = parent_idx.unwrap_or(u32::MAX);
        let name_len = u32::try_from(name.len()).unwrap_or(u32::MAX);
        out.extend_from_slice(&tabled.to_le_bytes());
        out.extend_from_slice(&decl.to_le_bytes());
        out.extend_from_slice(&name_len.to_le_bytes());
        out.extend_from_slice(name);
    }

    let payload = out.get(start + BOOT_FRONTIER_HEADER_LEN..).unwrap_or(&[]);
    let digest = blaze_blake3::hash(payload);
    if let Some(dst) = out.get_mut(start + 12..start + 44) {
        dst.copy_from_slice(&digest);
    }
}

fn decode_boot_frontier<'b, 'a>(bytes: &'b [u8]) -> Option<CapScratch<'a, FrontierRow<'b>>> using alloc: Alloc<'a> {
    if bytes.len() < BOOT_FRONTIER_HEADER_LEN || bytes.get(0..8) != Some(BOOT_FRONTIER_MAGIC.as_slice()) {
        return None;
    }
    let count_raw = bytes.get(8..12)?;
    let count = usize::try_from(u32::from_le_bytes([count_raw[0], count_raw[1], count_raw[2], count_raw[3]])).ok()?;
    if count > MOST_WALKED {
        return None;
    }
    let stored_digest = bytes.get(12..44)?;
    let payload = bytes.get(BOOT_FRONTIER_HEADER_LEN..)?;
    // Every row needs a 16-byte item, declarer and name length before the name itself.
    if count > payload.len() / 24 {
        return None;
    }
    let computed = blaze_blake3::hash(payload);
    if stored_digest != computed.as_slice() {
        return None;
    }

    let mut rows = CapScratch::with_capacity(count);
    let mut at = BOOT_FRONTIER_HEADER_LEN;
    for row_idx in 0..count {
        let tabled_bytes: [u8; 16] = bytes.get(at..at + 16)?.try_into().ok()?;
        let decl_bytes: [u8; 4] = bytes.get(at + 16..at + 20)?.try_into().ok()?;
        let len_bytes: [u8; 4] = bytes.get(at + 20..at + 24)?.try_into().ok()?;
        at += 24;
        let tabled = ItemKey(u128::from_le_bytes(tabled_bytes));
        let decl_raw = u32::from_le_bytes(decl_bytes);
        let declarer = if decl_raw == u32::MAX {
            None
        } else {
            let parent = usize::try_from(decl_raw).ok()?;
            if parent >= row_idx {
                return None;
            }
            Some(parent)
        };
        let name_len = usize::try_from(u32::from_le_bytes(len_bytes)).ok()?;
        if name_len > BOOT_FRONTIER_MAX_NAME {
            return None;
        }
        let end = at.checked_add(name_len)?;
        let name = bytes.get(at..end)?;
        at = end;
        rows.push(FrontierRow { tabled, declarer, name });
    }
    if at != bytes.len() {
        return None;
    }
    Some(rows)
}

impl Places<std::boxed::Box<str>> for SuiteCache<'_> {
    fn named(&mut self, symbol: [u8; 32]) -> Named {
        self.name_of(symbol)
    }

    fn site(&mut self, item: ItemKey, at: u32) -> Option<SiteShown> {
        self.site_of(item, at)
    }

    fn item(&mut self, item: ItemKey) -> Named {
        if let Some(shown) = self.maker.as_ref().and_then(|maker| maker.instance_shown(item, &[])) {
            return Named::Shown { item: shown.item, args: shown.args };
        }
        self.named_from_records(item)
    }
}

/// Answer captured from one `ChildResolver::publication` call for `run_captured`.
pub(crate) enum ChildAnswer {
    Ready {
        symbol: Symbol,
        counts: StepCounts,
    },
    Unresolved(Symbol),
    Waiting(NeedCode),
}

/// Short-lived per-serve [`Resolve`] adapter over [`SuiteCache`] for one child turn.
/// Borrows `cache` strictly inside `publication` (never across `.await`, rule 27).
pub(crate) struct ChildResolver<'r, 'c, 'h, 'a> {
    pub cache: &'r RefCell<SuiteCache<'h>>,
    pub child: &'r mut ChildSent<'a>,
    pub roots: &'r Roots<'a>,
    pub test_entry: [u8; 32],
    pub codes: Codes,
    pub ids: &'r ReadableRunIds<'h>,
    pub store: &'r mut dyn CodeStore,
    pub cx: &'r Cx,
    pub watch: &'r dyn Watch,
    pub tally: &'r mut Tally,
    pub keep: &'r mut Result<(), NotKept>,
    pub keep_detail: &'r mut Option<Covariant<'static, String>>,
    pub entered_fns: &'r mut Vec<EnteredFn<'c>>,
    pub cache_alloc: Alloc<'c>,
    pub alloc: Alloc<'a>,
    pub requested: Option<ChildAnswer>,
    // Reusable scratch buffers backing `Resolved::Record` slices.
    declares: CapScratch<'a, Symbol>,
    data: CapScratch<'a, Datum>,
    named: CapScratch<'a, Symbol>,
    sent_records: CapScratch<'a, ([u8; 32], usize)>,
    sent_bytes: CapScratch<'a, u8>,
}

impl<'r, 'c, 'h, 'a> ChildResolver<'r, 'c, 'h, 'a> {
    #[expect(clippy::too_many_arguments, reason = "binds one turn's child state to the shared suite cache")]
    pub(crate) fn new(
        cache: &'r RefCell<SuiteCache<'h>>,
        child: &'r mut ChildSent<'a>,
        roots: &'r Roots<'a>,
        test_entry: [u8; 32],
        codes: Codes,
        ids: &'r ReadableRunIds<'h>,
        store: &'r mut dyn CodeStore,
        cx: &'r Cx,
        watch: &'r dyn Watch,
        tally: &'r mut Tally,
        keep: &'r mut Result<(), NotKept>,
        keep_detail: &'r mut Option<Covariant<'static, String>>,
        entered_fns: &'r mut Vec<EnteredFn<'c>>,
        cache_alloc: Alloc<'c>,
        alloc: Alloc<'a>,
    ) -> ChildResolver<'r, 'c, 'h, 'a> {
        ChildResolver {
            cache,
            child,
            roots,
            test_entry,
            codes,
            ids,
            store,
            cx,
            watch,
            tally,
            keep,
            keep_detail,
            entered_fns,
            cache_alloc,
            alloc,
            requested: None,
            declares: with alloc = alloc { CapScratch::new() },
            data: with alloc = alloc { CapScratch::new() },
            named: with alloc = alloc { CapScratch::new() },
            sent_records: with alloc = alloc { CapScratch::new() },
            sent_bytes: with alloc = alloc { CapScratch::new() },
        }
    }
}

impl Resolve for ChildResolver<'_, '_, '_, '_> {
    #[cfg(test)]
    fn resolve(&mut self, symbol: &Symbol) -> Result<Resolved<'_>, ParentError> {
        let mut values = Covariant::new(Vec::new(), self.alloc);
        let mut needs_native = false;
        self.publication_with_native(symbol, &mut values, &mut needs_native)
    }

    fn publication(&mut self, symbol: &Symbol, values: &mut Covariant<'_, Vec<u8>>) -> Result<Resolved<'_>, ParentError> {
        let mut needs_native = false;
        self.publication_with_native(symbol, values, &mut needs_native)
    }

    fn publication_with_native(
        &mut self,
        symbol: &Symbol,
        values: &mut Covariant<'_, Vec<u8>>,
        needs_native: &mut bool,
    ) -> Result<Resolved<'_>, ParentError> {
        let mut cache = self.cache.borrow_mut();
        let counts = match cache.ensure_cached(
            *symbol,
            self.test_entry,
            self.codes,
            self.roots,
            self.ids,
            self.store,
            self.cx,
            self.watch,
            self.alloc,
        )? {
            EnsureCached::Ready(counts) => counts,
            EnsureCached::Unknown => {
                self.requested = Some(ChildAnswer::Unresolved(*symbol));
                return Ok(Resolved::Unknown);
            }
            EnsureCached::NeedCode(need) => {
                self.requested = Some(ChildAnswer::Waiting(need));
                return Ok(Resolved::Waiting);
            }
        };
        let mut inline = with alloc = self.alloc { CapScratch::new() };
        let mut entered = with alloc = self.alloc { CapScratch::new() };
        let mut any_unkeyed = false;
        let mut datums_purity = Ok(());
        let mut datums_purity_detail = None;
        let head = self.roots.head();
        let gathered = with alloc = self.alloc {
            cache.gather_for_child(
                *symbol,
                head,
                self.child,
                &mut self.declares,
                &mut self.data,
                &mut self.named,
                &mut inline,
                &mut entered,
                &mut any_unkeyed,
                &mut datums_purity,
                &mut datums_purity_detail,
            )
        };
        let Some(entry) = gathered? else {
            self.requested = Some(ChildAnswer::Unresolved(*symbol));
            return Ok(Resolved::Unknown);
        };
        let owner = values.get().1;
        with alloc = owner {
            values.extend_from_slice(entry.values.as_slice());
        }
        self.sent_records.clear();
        self.sent_bytes.clear();
        with alloc = self.alloc {
            for &(rec, bytes) in inline.iter() {
                self.sent_bytes.extend_from_slice(bytes);
                self.sent_records.push((rec.0, self.sent_bytes.len()));
            }
        }
        let rows = 1 + self.data.len();
        self.tally.reached += rows;
        self.tally.made += counts.made;
        self.tally.unkeyed += counts.unkeyed;
        self.tally.found += rows.saturating_sub(counts.made + counts.unkeyed);
        let combined_purity = entry.purity.and(datums_purity);
        if any_unkeyed || combined_purity.is_err() {
            *needs_native = true;
        }
        if self.keep.is_ok() {
            if any_unkeyed {
                *self.keep = Err(NotKept::Untraced);
                let detail = entry
                    .purity_detail
                    .as_ref().map(|detail| detail.as_str())
                    .or(datums_purity_detail)
                    .unwrap_or("unkeyed code entry");
                *self.keep_detail = Some(with alloc = cache.tables { Covariant::new(String::from_str(detail), cache.tables) });
            } else if let Err(why) = combined_purity {
                *self.keep = Err(why);
                let detail = if entry.purity.is_err() {
                    entry.purity_detail.as_ref().map(|detail| detail.as_str())
                } else {
                    datums_purity_detail
                };
                if let Some(detail) = detail {
                    *self.keep_detail = Some(with alloc = cache.tables { Covariant::new(String::from_str(detail), cache.tables) });
                }
            } else {
                with alloc = self.cache_alloc {
                    for e in entered.iter() {
                        let name = copy_bytes(e.name.as_slice());
                        self.entered_fns.push(EnteredFn {
                            symbol: e.symbol,
                            code_key: e.code_key,
                            tabled: e.tabled,
                            name,
                        });
                    }
                }
            }
        }
        let key = entry.key;
        let record = entry.record;
        self.requested = Some(ChildAnswer::Ready { symbol: *symbol, counts });
        Ok(Resolved::Record {
            key,
            record,
            declares: self.declares.as_slice(),
            data: self.data.as_slice(),
            named: self.named.as_slice(),
            sent: Sent::from_parts(self.sent_records.as_slice(), self.sent_bytes.as_slice()),
        })
    }

    fn watch(&self) -> &dyn Watch {
        self.watch
    }
}

/// Computes a strict upper bound on the wire bytes `Needs::publish_precomputed` will append for
/// `entry` — covering the function's inline bytes, every unsent transitive static/vtable datum's
/// inline bytes (including `BYTES_PART_MOST` chunk headers), `Down::Declare`, `Down::Data`,
/// `Down::ThreadLocals`, and `Down::Publish`/`Down::Positioned` — WITHOUT mutating `child`.
fn preflight_entry_wire_bytes(
    entry: &CachedPub,
    datums: &Map<[u8; 32], CachedDatum, BuildKeyHasher, Alloc<'static>>,
    child: &ChildSent<'_>,
    scratch_alloc: Alloc<'_>,
) -> usize {
    const FRAME_OVERHEAD: usize = 96;
    const BYTES_PART_OVERHEAD: usize = 192;
    const DECLARE_PAIR_BYTES: usize = 64;
    const DATA_ITEM_BYTES: usize = 96;
    const TLS_FRAME_BYTES: usize = 256;
    const PUBLISH_BASE_BYTES: usize = 224;

    let part_limit = usize::try_from(BYTES_PART_MOST).unwrap_or(4 << 20);
    let inline_bytes_cost = |len: usize| -> usize {
        if len == 0 {
            return 0;
        }
        let parts = 1 + (len - 1) / part_limit;
        len.saturating_add(parts.saturating_mul(BYTES_PART_OVERHEAD))
    };

    let mut seen_told: Set<[u8; 32], BuildKeyHasher, Alloc<'_>> =
        Set::new(SetOpts { hasher: BuildKeyHasher::default(), alloc: scratch_alloc, capacity: None });
    let mut seen_records: Set<[u8; 32], BuildKeyHasher, Alloc<'_>> =
        Set::new(SetOpts { hasher: BuildKeyHasher::default(), alloc: scratch_alloc, capacity: None });
    let mut work_named: CapScratch<'_, Symbol> = with alloc = scratch_alloc { CapScratch::with_capacity(entry.named.len()) };
    with alloc = scratch_alloc { work_named.extend_from_slice(entry.named.as_slice()); }

    let mut total = 0usize;
    if !child.sent_records.contains(&entry.record.0) && seen_records.insert(entry.record.0) {
        total = total.saturating_add(inline_bytes_cost(entry.bytes.len()));
    }

    let mut declares_count = 1usize.saturating_add(entry.declares.len());
    let mut data_count = 0usize;
    let mut touches_tls = false;
    let descriptor = blaze_ladder::symbols::tls_desc_symbol().0;
    let mut idx = 0usize;
    while let Some(&static_sym) = work_named.get(idx) {
        idx += 1;
        if static_sym.0 == descriptor {
            touches_tls = true;
            continue;
        }
        if child.told.contains(&static_sym.0) || !seen_told.insert(static_sym.0) {
            continue;
        }
        let Some(datum) = datums.get(&static_sym.0) else {
            continue;
        };
        data_count = data_count.saturating_add(1);
        declares_count = declares_count.saturating_add(datum.declares.len());
        if !child.sent_records.contains(&datum.record.0) && seen_records.insert(datum.record.0) {
            total = total.saturating_add(inline_bytes_cost(datum.bytes.len()));
        }
        with alloc = scratch_alloc { work_named.extend_from_slice(datum.named.as_slice()); }
    }

    total = total.saturating_add(FRAME_OVERHEAD.saturating_add(declares_count.saturating_mul(DECLARE_PAIR_BYTES)));
    if data_count > 0 {
        total = total.saturating_add(FRAME_OVERHEAD.saturating_add(data_count.saturating_mul(DATA_ITEM_BYTES)));
    }
    if touches_tls {
        total = total.saturating_add(TLS_FRAME_BYTES);
    }
    total = total.saturating_add(PUBLISH_BASE_BYTES.saturating_add(entry.values.len()));
    total
}

#[cfg(test)]
mod purity_module_tests {
    use super::{ModuleOrigin, ModuleRow, ParentError, audited_module_is};
    use blaze_id::{ContentId, ItemKey as ModuleKey};

    #[test]
    fn only_anonymous_ancestors_disappear_from_the_audited_path() {
        let root = ModuleKey(ContentId([1; 32]));
        let middle = ModuleKey(ContentId([2; 32]));
        let leaf = ModuleKey(ContentId([3; 32]));
        let matches_path = |origin, path: Option<&'static str>, want: &[&str]| {
            let rows = [
                ModuleRow {
                    key: root, parent: None, origin: ModuleOrigin::Named, path: Some("std"),
                    listed: true, made: false, sans_io: false,
                },
                ModuleRow {
                    key: middle, parent: Some(root), origin, path,
                    listed: true, made: true, sans_io: false,
                },
                ModuleRow {
                    key: leaf, parent: Some(middle), origin: ModuleOrigin::Named,
                    path: Some("std::__blaze_block_7::sys"), listed: true, made: true, sans_io: false,
                },
            ];
            audited_module_is(leaf, root, rows.len(), want, |key| {
                Ok(rows.iter().find(|row| row.key == key).copied())
            }).expect("valid module chain")
        };
        let path = Some("std::__blaze_block_7");
        let short = &["std", "sys"];
        assert!(matches_path(ModuleOrigin::AnonBlock, path, short));
        assert!(matches_path(ModuleOrigin::AnonBlock, None, short));
        assert!(!matches_path(ModuleOrigin::Named, path, short));
        assert!(matches_path(ModuleOrigin::Named, path, &["std", "__blaze_block_7", "sys"]));
    }

    #[test]
    fn anonymous_parent_cycle_cannot_grant_purity() -> Result<(), ParentError> {
        let root = ModuleKey(ContentId([1; 32]));
        let block = ModuleKey(ContentId([2; 32]));
        let other = ModuleKey(ContentId([3; 32]));
        let result = audited_module_is(block, root, 3, &["std"], |key| {
            Ok(Some(ModuleRow {
                key, parent: Some(if key == block { other } else { block }),
                origin: ModuleOrigin::AnonBlock, path: None, listed: true, made: true, sans_io: false,
            }))
        });
        match result {
            Err(ParentError::Names { shown }) => {
                assert!(shown.contains("cycle in purity grant module ancestry"));
                Ok(())
            }
            Err(error) => Err(error),
            Ok(_) => panic!("accepted a cycle in the module ancestry"),
        }
    }
}

#[cfg(test)]
mod preflight_tests {
    use super::{
        Alloc, BuildKeyHasher, CachedDatum, CachedPub, CapScratch, ChildSent, CodeKey, Covariant, Datum, Map,
        MapOpts, Needs, RecordId, Symbol, Vec, preflight_entry_wire_bytes,
    };
    use crate::run_parent::wire_out;

    #[test]
    fn preflight_accounts_for_transitive_datums_and_framing_without_mutating_child() {
        let alloc = blaze_own::testing::heap().alloc();
        let fn_sym = Symbol([0x10; 32]);
        let fn_rec = RecordId([0x11; 32]);
        let d1_sym = Symbol([0x20; 32]);
        let d1_rec = RecordId([0x21; 32]);
        let d2_sym = Symbol([0x30; 32]);
        let d2_rec = RecordId([0x31; 32]);

        let mut fn_bytes = with alloc = alloc { CapScratch::with_capacity(512) };
        with alloc = alloc { fn_bytes.resize(512, 0xAA); }
        let mut d1_bytes = with alloc = alloc { CapScratch::with_capacity(256 * 1024) };
        with alloc = alloc { d1_bytes.resize(256 * 1024, 0xBB); }
        // Second transitive datum spans two `BYTES_PART_MOST` (4 MiB) wire chunks.
        let mut d2_bytes = with alloc = alloc { CapScratch::with_capacity((4 << 20) + 128 * 1024) };
        with alloc = alloc { d2_bytes.resize((4 << 20) + 128 * 1024, 0xCC); }

        let mut d1_named = with alloc = alloc { CapScratch::new() };
        with alloc = alloc { d1_named.push(d2_sym); }
        let mut datums: Map<[u8; 32], CachedDatum, BuildKeyHasher, Alloc<'static>> =
            Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc, capacity: None });
        datums.insert(
            d1_sym.0,
            CachedDatum {
                record: d1_rec,
                bytes: d1_bytes,
                declares: with alloc = alloc { CapScratch::new() },
                named: d1_named,
                entered: None,
                unkeyed: false,
                purity: Ok(()),
                purity_detail: None,
            },
        );
        datums.insert(
            d2_sym.0,
            CachedDatum {
                record: d2_rec,
                bytes: d2_bytes,
                declares: with alloc = alloc { CapScratch::new() },
                named: with alloc = alloc { CapScratch::new() },
                entered: None,
                unkeyed: false,
                purity: Ok(()),
                purity_detail: None,
            },
        );

        let mut fn_named = with alloc = alloc { CapScratch::new() };
        with alloc = alloc { fn_named.push(d1_sym); }
        let mut fn_declares = with alloc = alloc { CapScratch::new() };
        with alloc = alloc { fn_declares.push(Symbol([0x40; 32])); }
        let entry = CachedPub {
            key: CodeKey(blaze_ids::ContentId([0x01; 32])),
            record: fn_rec,
            bytes: fn_bytes,
            declares: fn_declares,
            named: fn_named,
            values: Covariant::new(Vec::new(), alloc),
            lands: false,
            purity: Ok(()),
            purity_detail: None,
            entered: None,
            unkeyed: false,
            tabled: None,
        };

        let child = ChildSent::new(alloc);
        let estimated = preflight_entry_wire_bytes(&entry, &datums, &child, alloc);
        // Must NOT mutate `child` and MUST account for both transitive datums (> 4.3 MiB),
        // not just the 512-byte function record.
        assert!(child.told.is_empty());
        assert!(child.sent_records.is_empty());
        assert!(estimated > (4 << 20) + 384 * 1024, "preflight missed transitive datums: {estimated}");

        // Publish the exact same records via `Needs::publish_precomputed` and verify the
        // preflight estimate is a true upper bound (`actual <= estimated`).
        let d1 = datums.get(&d1_sym.0).expect("d1");
        let d2 = datums.get(&d2_sym.0).expect("d2");
        let data = [
            Datum { symbol: d1_sym, record: d1_rec },
            Datum { symbol: d2_sym, record: d2_rec },
        ];
        let named = [d1_sym, d2_sym];
        let inline = [
            (fn_rec, entry.bytes.as_slice()),
            (d1_rec, d1.bytes.as_slice()),
            (d2_rec, d2.bytes.as_slice()),
        ];
        let mut needs = Needs::new(alloc);
        let mut out = wire_out(alloc);
        assert!(
            needs
                .publish_precomputed(
                    fn_sym,
                    fn_rec,
                    entry.declares.as_slice(),
                    &data,
                    &named,
                    entry.values.as_slice(),
                    &inline,
                    &mut out,
                )
                .expect("publish_precomputed")
        );
        assert!(
            out.len() <= estimated,
            "actual encoded wire bytes ({}) exceeded preflight upper bound ({estimated})",
            out.len(),
        );
    }
}
