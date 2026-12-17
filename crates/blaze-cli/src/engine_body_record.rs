//! Persisted AIR and checked-body records.
//!
//! The code pool opens cached dependency Stage A bodies in place from BZAIR01.
//! The Bodies stage keeps the checked-body records used to prepare native instances.

use bstd::int::Int;
use crate::guarded::Scratch;
use core::alloc::Allocator;
use core::fmt;

use blaze_typeck::typed_body::{self, AirBodyRecordError, AirRecordView, OpenAirBody};
use blaze_drive::{Key, Name};
use bstd::cx::Cx;


/// Why engine_body_record.rs drops an error on purpose ([`bstd::error::ignored`]): one variant per reason.
#[derive(Clone, Copy)]
enum Ignore {
    /// A store error of persisting a dep/toolchain typed record after the first: the first is
    /// kept ([`StoreTyped::persist_error`]) and fails the command (engine_export.rs `keep_roots`).
    AfterTheFirst,
    /// A [`TypedReadError`] formatted into [`ShownTypedReadError`] for `TypedGap::Read`'s boxed
    /// `dyn core::error::Error`: its full message is preserved and returned in `TypedGap::Read`.
    BoxedAsWords,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::AfterTheFirst => "after-the-first: the first persist error of the pass is kept and returned (engine_export.rs `keep_roots`), so the command fails by it",
            Ignore::BoxedAsWords => "boxed-as-words: TypedReadError is formatted into ShownTypedReadError and returned inside TypedGap::Read; no error is lost",
        }
    }
}

/// Formatted [`TypedReadError`] carried inside `TypedGap::Read`'s `Box<dyn core::error::Error>`.
#[derive(Debug)]
struct ShownTypedReadError(blaze_own::String<blaze_own::Alloc<'static>>);

impl fmt::Display for ShownTypedReadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.0.as_str())
    }
}

impl core::error::Error for ShownTypedReadError {}

/// Store domain for content-addressed Stage A BZAIR01 records.
#[cfg(test)]
const BODY_IR_FORM: &str = "blaze-cli engine body air key 1";

/// Content key of the canonical AIR bytes.
#[cfg(test)]
pub(crate) fn body_ir_key(bytes: &[u8]) -> blaze_cas::Key {
    let mut h = blaze_ids::Hasher::new(BODY_IR_FORM);
    h.update(&typed_body::BZAIR_MAGIC)
        .update(&typed_body::BZAIR_VERSION.to_le_bytes())
        .update(&bytes.len().widen_to::<u64>().to_le_bytes())
        .update(bytes);
    blaze_cas::Key(h.finish())
}

#[derive(Debug)]
pub(crate) enum BodyIrError {
    #[cfg(test)]
    WrongBytes { body: Name, key: blaze_cas::Key, found: blaze_cas::Key },
    WrongStage { body: Name, key: blaze_cas::Key },
    Record { body: Name, key: blaze_cas::Key, why: AirBodyRecordError },
}

impl fmt::Display for BodyIrError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            #[cfg(test)]
            BodyIrError::WrongBytes { body, key, found } => {
                write!(f, "{body:?}: the BZAIR01 record at {key:?} hashes to {found:?} (rule 21)")
            }
            BodyIrError::WrongStage { body, key } => {
                write!(f, "{body:?}: expected Stage A AIR at {key:?}, found Stage B")
            }
            BodyIrError::Record { body, key, why } => {
                write!(f, "{body:?}: the BZAIR01 record at {key:?} failed verification: {why}")
            }
        }
    }
}

impl core::error::Error for BodyIrError {}

/// Open a workspace body's Stage A record after verifying its content key.
#[cfg(test)]
pub(crate) fn open_body_ir(body: Name, key: blaze_cas::Key, bytes: &[u8]) -> Result<OpenAirBody<'_>, BodyIrError> {
    let found = body_ir_key(bytes);
    if found != key {
        return Err(BodyIrError::WrongBytes { body, key, found });
    }
    open_stage_a(body, key, bytes)
}

/// Open a Stage A record at a producer-keyed dependency or toolchain slot.
pub(crate) fn open_stage_a(body: Name, key: blaze_cas::Key, bytes: &[u8]) -> Result<OpenAirBody<'_>, BodyIrError> {
    match typed_body::open_air_record(bytes).map_err(|why| BodyIrError::Record { body, key, why })? {
        AirRecordView::StageA(opened) => Ok(opened),
        AirRecordView::StageB(_) => Err(BodyIrError::WrongStage { body, key }),
    }
}

#[cfg(test)]
pub(crate) fn test_air_body(bits: u128, alloc: blaze_own::Alloc<'_>) -> std::vec::Vec<u8, blaze_own::Alloc<'_>> {
    use blaze_typeck::typed_body::{
        AirBody, AirBodyBuilder, BlockDecl, BlockKind, ConstDecl, ConstId, ConstKind, Local, LocalDecl,
        LocalKind, Operand, Place, PlaceId, PortableTy, PortableTys, Range, Span, Statement, StmtKind, Value,
    };
    use blaze_own::{DropWith, LinearGuard};

    with alloc = alloc {
        let mut types = PortableTys::new();
        let ty = types.push(PortableTy::U8);
        let mut body = AirBodyBuilder::new(types);
        body.locals.push(LocalDecl { ty, kind: LocalKind::Return, mutable: false, drop_context: None, region_alloc: false });
        body.places.push(Place { local: Local(0), parent: None, projection: None, ty });
        body.consts.push(ConstDecl { ty, kind: ConstKind::Scalar { bits } });
        let span = Span { lo: 0, hi: 0 };
        body.statements.push(Statement {
            kind: StmtKind::Assign { dest: PlaceId(0), value: Value::Use(Operand::Const(ConstId(0))) },
            span,
        });
        body.statements.push(Statement { kind: StmtKind::Return, span });
        body.blocks.push(BlockDecl { stmts: Range { start: 0, end: 2 }, kind: BlockKind::Normal });
        let body = LinearGuard::new(body.finish(), |body: AirBody| body.drop_with(alloc));
        let proof = body.verify().expect("AIR body");
        typed_body::encode_air_record(&proof, alloc)
    }
}

// ---- THE TYPED RECORD: a body's checked columns (D163 part 2, D159 "one body record") ------
//
// What a run reads in place of checking a body again: blaze-typeck checked_record.rs's record
// of the body's clean `Checked` (`encode`, `decode`). THE KEY (rule 21, revised 2026-11-20):
// the record's OWN BYTES, hashed under [`TYPED_FORM`] ([`typed_key`]), so two values can never
// meet under one key. The first key, (the check's name, the row's `out`), missed an input: a
// clean body's `out` is its verdict's digest, which does not move when an edit adds an
// expression and leaves the verdict clean (`fn two() -> u8 { 2 }` to `{ let _ = 0u8; 2 }`),
// while the record's expression column does; the second command's put was refused with
// `TwoValues { differs_at: 24 }`, the record's `ExprTy` row count (blaze-cli tests, wave-1119
// t26). How a reader finds the key: the body's run facts record names it (engine_body_facts.rs
// `BodyFacts::typed`), and the facts record is keyed by its bytes (engine_check.rs, the Bodies
// put), so the facts record moves with the typed record and an unchanged one is found by its key.
//
// WHICH BODIES HAVE ONE (D197 root 1): every workspace root body whose types `check` found
// clean, whatever its borrows say (front2 tables/task.rs `keeps_typed`). A body of a kind with
// no record yet (a toolchain's or a dependency's body, a fn declared in a body, a body whose
// stalled goals were decided after its record) is the run's own check, named and counted by
// kind ([`StoreTyped`]'s `source`), never a refusal and never a second check of a body that
// has a record.

/// The form of a typed record's key: raised with blaze-typeck's `CHECKED_RECORD_MAGIC`, so a
/// record of another form is never found under a new key. Form 2: the key of the bytes (form 1
/// keyed (check, out), which missed the record's columns; see THE KEY above).
const TYPED_FORM: &str = "blaze-cli engine typed body key 2";

/// The store key of the typed record `bytes`: their length and every byte hashed under
/// [`TYPED_FORM`], so equal records meet under one key (rule 25) and other bytes never do (rule
/// 21). The put (engine_bodies.rs, the Bodies stage) calls it; a reader takes the key from the
/// body's run facts ([`StoreTyped`]).
pub(crate) fn typed_key(bytes: &[u8]) -> Key {
    let mut h = blaze_ids::Hasher::new(TYPED_FORM);
    h.update(&bytes.len().widen_to::<u64>().to_le_bytes()).update(bytes);
    Key(h.finish())
}

/// Encodes a body's raw `Checked` record bytes through the selective `BZR1` fast-Zstd envelope
/// (`>= 4 KiB` and `< 85%` of raw size -> compressed; small/incompressible -> raw zero-copy) and
/// computes its content key [`typed_key`]. Deterministic across runs (rule 25).
pub(crate) fn prepare_typed_in<'a, A: Allocator + Copy>(
    raw: &'a [u8],
    alloc: A,
) -> Result<(Key, crate::store::record_codec::Encoded<'a, A>), crate::store::record_codec::RecordCodecError> {
    let encoded = crate::store::record_codec::encode_selective_in(
        raw,
        crate::store::record_codec::DEFAULT_MAX_DECODED_BYTES,
        alloc,
    )?;
    let key = typed_key(encoded.as_slice());
    Ok((key, encoded))
}

/// Why the store did not hand a body's typed record over: names the body's check and the key.
#[derive(Debug)]
pub(crate) enum TypedReadError {
    /// The command's store refused the get of `key` (its facts record or its typed record).
    Store { body: Name, key: Key, why: blaze_cas::plain::LentError },
    /// The read-only store snapshot refused the get of `key` on a code worker.
    Snapshot { body: Name, key: Key, why: blaze_cas::plain::SnapshotError },
    /// The body's run facts record, which names the typed record, did not read: what refused it.
    Facts { body: Name, what: &'static str },
    /// The stored answer's page that holds the body's row, and so the key of its run facts
    /// record, was refused: `why` (engine_run_answer.rs `Records::record`).
    FactsPage { body: Name, why: blaze_engine::pages::PagesError },
    /// The facts name a typed record the store does not hold: a record lost, never a cue to
    /// check the body again (rule 3).
    Missing { body: Name, key: Key },
    /// The `BZR1` Zstd envelope wrapping the typed record failed validation or decompression.
    Decompress { body: Name, key: Key, why: crate::store::record_codec::RecordCodecError },
}

impl fmt::Display for TypedReadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TypedReadError::Store { body, key, why } => write!(f, "{body:?}: its record {key:?} could not be read: {why} (rule: engine_body_record.rs)"),
            TypedReadError::Snapshot { body, key, why } => write!(f, "{body:?}: its record {key:?} could not be read from the store snapshot: {why} (rule: engine_body_record.rs)"),
            TypedReadError::Facts { body, what } => write!(f, "{body:?}: its run facts record, which names its typed record, could not be read: {what} (engine_body_facts.rs, engine_body_record.rs)"),
            TypedReadError::FactsPage { body, why } => write!(f, "{body:?}: the stored answer's page holding its run facts record's key was refused: {why} (engine_run_answer.rs `Records::record`, engine_body_record.rs)"),
            TypedReadError::Missing { body, key } => write!(f, "{body:?}: its run facts name the typed record {key:?}, which the store does not hold (rule 3: engine_body_record.rs)"),
            TypedReadError::Decompress { body, key, why } => write!(f, "{body:?}: its typed record {key:?} failed BZR1 decompression: {why} (rule 21: engine_body_record.rs)"),
        }
    }
}

impl core::error::Error for TypedReadError {}

/// What the run's typed reader is made of besides the body ids: the parent hands it the ids at
/// the maker's making (run_parent.rs `CommandFront::maker`), when they exist.
#[derive(Clone, Copy)]
pub(crate) struct TypedFrom<'h> {
    pub(crate) cx: &'h Cx,
    /// The command's store, read through its lent handle: this command's own puts (a check in
    /// the same command) and the committed generation alike (blaze-cas plain/lent.rs `get`).
    pub(crate) lent: &'h crate::store::CommandLent,
    /// Where each row's record is: a body's is its run facts record (engine_check.rs
    /// `Standing::records`).
    pub(crate) records: &'h dyn crate::engine_run_answer::Records,
    /// Where each decoded `Checked` lives: the run's (rule 75).
    pub(crate) alloc: blaze_own::Alloc<'static>,
}

impl<'h> TypedFrom<'h> {
    /// The reader over the run's body ids `ids` (a second view of the parent's table, no row
    /// copied: run_ids.rs `ReadableRunIds` is `Copy`).
    pub(crate) fn over(self, ids: crate::run_ids::ReadableRunIds<'h>) -> StoreTyped<'h> {
        StoreTyped {
            from: self,
            ids,
            kept_program: with alloc = self.alloc { Scratch::new() },
            kept_toolchain: with alloc = self.alloc { Scratch::new() },
            persist_error: None,
        }
    }

    /// `Send + Sync` worker-side handle over the standing answer's `Records` and immutable
    /// [`IdsLookup`](crate::run_ids::IdsLookup), paired per-worker with the suite's
    /// [`StoreSnapshot`](crate::store::StoreSnapshot) (zero lock contention on reads).
    pub(crate) fn sync_over(self, ids: crate::run_ids::ReadableRunIds<'h>) -> SyncTypedFrom<'h> {
        SyncTypedFrom { records: self.records, ids: ids.lookup() }
    }
}

/// One newly typechecked dependency or toolchain body encoded into a `BZR1`-selective buffer on
/// a parallel export worker, awaiting main-thread `Lent::put` and root registration.
pub(crate) struct PendingTypedPut {
    pub(crate) key: Key,
    pub(crate) class: blaze_ladder::code_records::CodeClass,
    pub(crate) bytes: blaze_own::Box<[u8], blaze_own::SharedAlloc<'static>>,
}

/// Per-job batch of encoded dependency/toolchain typed-body puts and cache hits drained from a
/// parallel export worker's [`SnapshotTyped`] into `ExportDone`.
pub(crate) struct WorkerTypedBatch {
    pub(crate) puts: std::vec::Vec<PendingTypedPut, blaze_own::SharedAlloc<'static>>,
    pub(crate) hit_program: std::vec::Vec<blaze_cas::Key, blaze_own::SharedAlloc<'static>>,
    pub(crate) hit_toolchain: std::vec::Vec<blaze_cas::Key, blaze_own::SharedAlloc<'static>>,
}

impl WorkerTypedBatch {
    fn new_in(shared: blaze_own::SharedAlloc<'static>) -> Self {
        Self {
            puts: std::vec::Vec::new_in(shared),
            hit_program: std::vec::Vec::new_in(shared),
            hit_toolchain: std::vec::Vec::new_in(shared),
        }
    }

    fn is_empty(&self) -> bool {
        self.puts.is_empty() && self.hit_program.is_empty() && self.hit_toolchain.is_empty()
    }
}

/// Namespace for a persisted dependency/toolchain artifact (`Typed`, `BZAIR01`, `BLZLIR02`, opt):
/// `Namespace::PUBLIC` when `class == CodeClass::Toolchain && crate::store::TRUSTED_BUILDER`,
/// `Namespace::LOCAL` otherwise.
#[inline]
pub(crate) fn namespace_for_class(class: blaze_ladder::code_records::CodeClass) -> blaze_keyed::kind::Namespace {
    if class == blaze_ladder::code_records::CodeClass::Toolchain && crate::store::TRUSTED_BUILDER {
        blaze_keyed::kind::Namespace::PUBLIC
    } else {
        blaze_keyed::kind::Namespace::LOCAL
    }
}

/// Puts an encoded dependency/toolchain typed-body record into `lent` under `key` in `namespace`
/// if absent, returning `Ok(true)` when a new write occurred and `Ok(false)` when already stored.
/// Refuses loudly on any store error (including `TwoValues`, rules 3 and 21).
pub(crate) fn put_dep_typed_if_absent_ns<D: blaze_core::Driver>(
    lent: &blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    key: Key,
    namespace: blaze_keyed::kind::Namespace,
    bytes: &[u8],
) -> Result<bool, blaze_cas::plain::LentError> {
    let cas_key = blaze_cas::Key(key.0);
    if lent.tag_of(&cas_key)?.is_some() {
        return Ok(false);
    }
    lent.put(
        &cas_key,
        namespace,
        blaze_keyed::kind::ReservedTag::Drive.tag(),
        bytes,
    )?;
    Ok(true)
}

/// Puts an encoded dependency/toolchain typed-body record into `lent` under `key` if absent,
/// placing `CodeClass::Toolchain` records (`std` + `bstd` transitive closure) in
/// `Namespace::PUBLIC` when `TRUSTED_BUILDER` is set and `Namespace::LOCAL` otherwise.
/// Refuses loudly on any store error (including `TwoValues`, rules 3 and 21).
pub(crate) fn put_dep_typed_if_absent<D: blaze_core::Driver>(
    lent: &blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    key: Key,
    class: blaze_ladder::code_records::CodeClass,
    bytes: &[u8],
) -> Result<bool, blaze_cas::plain::LentError> {
    put_dep_typed_if_absent_ns(lent, key, namespace_for_class(class), bytes)
}

/// `Send + Sync` typed-record lookup inputs shared read-only across all `CodePool` workers.
#[derive(Clone, Copy)]
pub(crate) struct SyncTypedFrom<'h> {
    pub(crate) records: &'h dyn crate::engine_run_answer::Records,
    pub(crate) ids: crate::run_ids::IdsLookup<'h>,
}

const _: fn() = || {
    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<SyncTypedFrom<'static>>();
    fn assert_send<T: Send>() {}
    assert_send::<WorkerTypedBatch>();
};

/// Covariant object-safe view over [`crate::run_ids::IdsLookup`], erasing `IdsLookup`'s
/// invariance in its shard-table lifetime so `SyncTypedFrom<'h>` can build `SnapshotTyped<'w>`
/// whenever `'h: 'w`.
trait IdsLookupView: Send + Sync {
    fn grain(&self, key: blaze_typeck::ItemKey) -> Option<crate::run_ids::Grain>;
    fn dep_typed_key(&self, key: blaze_typeck::ItemKey) -> Option<(Key, blaze_ladder::code_records::CodeClass)>;
    fn check_of(&self, key: blaze_typeck::ItemKey) -> Option<Name>;
}

impl IdsLookupView for crate::run_ids::IdsLookup<'_> {
    fn grain(&self, key: blaze_typeck::ItemKey) -> Option<crate::run_ids::Grain> {
        crate::run_ids::IdsLookup::grain(self, key)
    }

    fn dep_typed_key(&self, key: blaze_typeck::ItemKey) -> Option<(Key, blaze_ladder::code_records::CodeClass)> {
        crate::run_ids::IdsLookup::dep_typed_key(self, key)
    }

    fn check_of(&self, key: blaze_typeck::ItemKey) -> Option<Name> {
        crate::run_ids::IdsLookup::check_of(self, key)
    }
}

impl<'h> SyncTypedFrom<'h> {
    /// Constructs a lock-free [`SnapshotTyped`] reader on a code worker over its `cx`, the
    /// suite's post-check [`StoreSnapshot`](crate::store::StoreSnapshot), and its table allocator.
    pub(crate) fn reader<'w>(
        self,
        cx: &'w Cx,
        snapshot: &'w crate::store::StoreSnapshot,
        alloc: blaze_own::Alloc<'static>,
    ) -> SnapshotTyped<'w>
    where
        'h: 'w,
    {
        let ids: blaze_own::Box<dyn IdsLookupView + 'w, blaze_own::Alloc<'static>> =
            blaze_own::Box::new_in(self.ids, alloc);
        SnapshotTyped { cx, snapshot, records: self.records, ids, alloc, pending: None }
    }

    /// Constructs a lock-free [`SnapshotTyped`] reader on a parallel export worker that also
    /// buffers newly typechecked dependency/toolchain `Checked` records and program-class cache
    /// hits in `shared` for main-thread CAS persistence and GC rooting.
    pub(crate) fn reader_persisting<'w>(
        self,
        cx: &'w Cx,
        snapshot: &'w crate::store::StoreSnapshot,
        alloc: blaze_own::Alloc<'static>,
        shared: blaze_own::SharedAlloc<'static>,
    ) -> SnapshotTyped<'w>
    where
        'h: 'w,
    {
        let ids: blaze_own::Box<dyn IdsLookupView + 'w, blaze_own::Alloc<'static>> =
            blaze_own::Box::new_in(self.ids, alloc);
        SnapshotTyped {
            cx,
            snapshot,
            records: self.records,
            ids,
            alloc,
            pending: Some((shared, core::cell::RefCell::new(WorkerTypedBatch::new_in(shared)))),
        }
    }
}

/// Lock-free read-only [`KeptBodies`](blaze_ladder::front2::program::lazy::typed::KeptBodies)
/// reader for parallel `CodePool` workers: reads both committed segments and uncommitted check
/// puts (`Visibility::InArena`) straight from [`StoreSnapshot`](crate::store::StoreSnapshot) with
/// zero locks, avoiding redundant workspace, dependency, and toolchain re-typechecking on worker
/// threads. When constructed via [`SyncTypedFrom::reader_persisting`], newly checked dependency
/// and toolchain bodies are encoded into [`WorkerTypedBatch`] for coordinator persistence.
pub(crate) struct SnapshotTyped<'h> {
    cx: &'h Cx,
    snapshot: &'h crate::store::StoreSnapshot,
    records: &'h dyn crate::engine_run_answer::Records,
    ids: blaze_own::Box<dyn IdsLookupView + 'h, blaze_own::Alloc<'static>>,
    alloc: blaze_own::Alloc<'static>,
    pending: Option<(blaze_own::SharedAlloc<'static>, core::cell::RefCell<WorkerTypedBatch>)>,
}

impl SnapshotTyped<'_> {
    /// Drains any pending dep/toolchain typed-body puts and program-class cache hits accumulated
    /// since the previous drain. Returns `None` when nothing was queued (zero allocation).
    pub(crate) fn take_pending(&self) -> Option<WorkerTypedBatch> {
        let (shared, batch_cell) = self.pending.as_ref()?;
        let mut batch = batch_cell.borrow_mut();
        if batch.is_empty() {
            return None;
        }
        Some(core::mem::replace(&mut *batch, WorkerTypedBatch::new_in(*shared)))
    }
}

/// THE READER of the typed records, kind by kind (blaze-ladder lazy/typed.rs `KeptBodies`), what
/// the run's maker reads through (run_parent.rs `RunMaker`, blaze-ladder make_one.rs `ByKind`):
///
/// - a non-local toolchain or dependency body (`RunIds::grain`, `IdsLookup::dep_typed_key`):
///   probes the CAS under its deterministic input-complete key; reads `Checked` on hit, or checks
///   once on miss and persists the `BZR1`-selective `Checked` record via `keep_checked`;
/// - a fn declared in a body (its key's inner bit, typed.rs `is_local`): checked by the run
///   because its check is its root's and reading the root's record under the local's key would be
///   two values under one key (rule 21);
/// - a workspace root body: its row (`RunIds::check_of`), the check's run facts record where the
///   answer names it (`Records::record`), the typed record's key the facts hold
///   (engine_body_facts.rs `BodyFacts::typed`), the record from the store, decoded once
///   (blaze-typeck `checked_record::decode`, which refuses bytes of another form by name). Facts
///   that name no typed record are `RunChecked::Unrecorded`, the run's own check; a row, a facts
///   record or a named record that is not there is a typed gap (rule 3: never a check in its
///   place).
///
/// A body local to another as a closure or an async block is never asked: its columns are its
/// owner's (typed.rs, "Body-local items").
pub(crate) struct StoreTyped<'h> {
    from: TypedFrom<'h>,
    ids: crate::run_ids::ReadableRunIds<'h>,
    kept_program: Scratch<'static, blaze_cas::Key>,
    kept_toolchain: Scratch<'static, blaze_cas::Key>,
    persist_error: Option<blaze_cas::plain::LentError>,
}

impl StoreTyped<'_> {
    /// Program-class (`Grain::Dependency`) typed-body keys read or written by this reader, for
    /// `keep_program` GC rooting before store commit.
    pub(crate) fn kept_program(&self) -> &[blaze_cas::Key] {
        self.kept_program.as_slice()
    }

    /// Newly written toolchain-class (`Grain::Toolchain`) typed-body keys, for `keep_toolchain`
    /// GC rooting before store commit.
    pub(crate) fn kept_toolchain(&self) -> &[blaze_cas::Key] {
        self.kept_toolchain.as_slice()
    }

    /// First store error encountered while persisting a dep/toolchain typed record, if any.
    pub(crate) fn persist_error(&self) -> Option<&blaze_cas::plain::LentError> {
        self.persist_error.as_ref()
    }

    /// Keeps `why` as the persist error when none is kept; a later one is ignored by name (the
    /// first fails the command).
    fn keep_persist_error(&mut self, why: blaze_cas::plain::LentError) {
        match self.persist_error {
            None => self.persist_error = Some(why),
            Some(_) => bstd::error::ignored(why, Ignore::AfterTheFirst),
        }
    }
}

/// Single shared decode path for [`StoreTyped`] and [`SnapshotTyped`] (rule 30).
fn decode_body_source<'s>(
    cx: &Cx,
    ids: &dyn IdsLookupView,
    records: &dyn crate::engine_run_answer::Records,
    alloc: blaze_own::Alloc<'static>,
    key: blaze_typeck::ItemKey,
    mut get: impl FnMut(Name, Key) -> Result<Option<&'s [u8]>, TypedReadError>,
    mut on_dep_hit: impl FnMut(Key, blaze_ladder::code_records::CodeClass),
) -> Result<blaze_ladder::front2::program::lazy::typed::BodySource, blaze_ladder::front2::program::lazy::typed::TypedGap> {
    use blaze_ladder::front2::program::lazy::typed::{BodySource, RunChecked, TypedGap, is_local};
    use crate::run_ids::Grain;
    let grain = match ids.grain(key) {
        Some(grain) => grain,
        // No crate row: the run gate refused it before any make (run_ids.rs `runnable`).
        None => return Err(TypedGap::NoRecord { key }),
    };
    let run_kind = match grain {
        Grain::Toolchain => RunChecked::Toolchain,
        Grain::Dependency => RunChecked::Dependency,
        Grain::Workspace => RunChecked::Local,
    };
    if is_local(key) {
        return Ok(BodySource::Run(run_kind));
    }
    let read = |why: TypedReadError| {
        let shown = blaze_own::text::format(alloc, core::format_args!("{why}"));
        bstd::error::ignored(why, Ignore::BoxedAsWords);
        TypedGap::Read { key, why: Box::new(ShownTypedReadError(shown)) }
    };
    match grain {
        Grain::Toolchain | Grain::Dependency => {
            let Some((dep_key, class)) = ids.dep_typed_key(key) else {
                return Ok(BodySource::Run(run_kind));
            };
            let check = Name::new(blaze_drive::Kind::BodyCheck, dep_key.0);
            let _cx = cx.span("engine: a dep/toolchain body's typed record read");
            let Some(bytes) = get(check, dep_key).map_err(read)? else {
                return Ok(BodySource::Run(run_kind));
            };
            let decoded = crate::store::record_codec::decode_if_envelope_in(
                bytes,
                crate::store::record_codec::DEFAULT_MAX_DECODED_BYTES,
                alloc,
            )
            .map_err(|why| read(TypedReadError::Decompress { body: check, key: dep_key, why }))?;
            let checked = blaze_typeck::checked_record::decode(decoded.as_slice(), alloc)
                .map_err(|why| TypedGap::Record { key, why })?;
            on_dep_hit(dep_key, class);
            return Ok(BodySource::Read(checked));
        }
        Grain::Workspace => {}
    }
    let facts_refused = |check: Name, what: &'static str| read(TypedReadError::Facts { body: check, what });
    let Some(check) = ids.check_of(key) else { return Err(TypedGap::NoRecord { key }) };
    let Some(facts_at) = records.record(check).map_err(|why| read(TypedReadError::FactsPage { body: check, why }))? else { return Err(TypedGap::NoRecord { key }) };
    let _cx = cx.span("engine: a body's typed record read");
    // The facts record: a plain drive record whose payload is the run facts (engine_check.rs,
    // the Bodies put), which name the typed record by its key.
    let Some(facts) = get(check, facts_at).map_err(read)? else { return Err(facts_refused(check, "the answer names a facts record the store does not hold")) };
    let whole = match blaze_drive::record::open(facts) {
        Ok(blaze_drive::record::Stored::Whole(whole)) => whole,
        Ok(blaze_drive::record::Stored::Shape(_)) => return Err(facts_refused(check, "its facts record is a shape record, which holds no payload")),
        Err(_) => return Err(facts_refused(check, "its facts record is not a drive record")),
    };
    let facts = crate::engine_run_answer::facts_of(check, whole.payload).map_err(|what| facts_refused(check, what))?;
    let typed = crate::engine_body_facts::read(facts).map_err(|_| facts_refused(check, "its facts payload does not read (engine_body_facts.rs `read`)"))?.typed;
    // `check` ran and kept no record of it: the run's one check, counted.
    let Some(at) = typed else { return Ok(BodySource::Run(RunChecked::Unrecorded)) };
    let Some(bytes) = get(check, at).map_err(read)? else { return Err(read(TypedReadError::Missing { body: check, key: at })) };
    let decoded = crate::store::record_codec::decode_if_envelope_in(
        bytes,
        crate::store::record_codec::DEFAULT_MAX_DECODED_BYTES,
        alloc,
    )
    .map_err(|why| read(TypedReadError::Decompress { body: check, key: at, why }))?;
    blaze_typeck::checked_record::decode(decoded.as_slice(), alloc).map(BodySource::Read).map_err(|why| TypedGap::Record { key, why })
}

impl blaze_ladder::front2::program::lazy::typed::KeptBodies for StoreTyped<'_> {
    fn source(&mut self, key: blaze_typeck::ItemKey) -> Result<blaze_ladder::front2::program::lazy::typed::BodySource, blaze_ladder::front2::program::lazy::typed::TypedGap> {
        let lent = self.from.lent;
        let kept_program = &mut self.kept_program;
        let kept_toolchain = &mut self.kept_toolchain;
        decode_body_source(
            self.from.cx,
            &self.ids.lookup(),
            self.from.records,
            self.from.alloc,
            key,
            |check, at| match lent.get(&blaze_cas::Key(at.0)) {
                Ok(found) => Ok(found.map(|lend| lend.bytes)),
                Err(why) => Err(TypedReadError::Store { body: check, key: at, why }),
            },
            |dep_key, class| match class {
                blaze_ladder::code_records::CodeClass::Program => {
                    with alloc = self.from.alloc { kept_program.push(blaze_cas::Key(dep_key.0)); }
                }
                blaze_ladder::code_records::CodeClass::Toolchain if crate::store::TRUSTED_BUILDER => {
                    with alloc = self.from.alloc { kept_toolchain.push(blaze_cas::Key(dep_key.0)); }
                }
                blaze_ladder::code_records::CodeClass::Toolchain => {}
            },
        )
    }

    fn keep_checked(
        &mut self,
        key: blaze_typeck::ItemKey,
        kind: blaze_ladder::front2::program::lazy::typed::RunChecked,
        checked: &blaze_typeck::Checked<'static>,
    ) {
        use blaze_ladder::code_records::CodeClass;
        use blaze_ladder::front2::program::lazy::typed::RunChecked;
        if !matches!(kind, RunChecked::Toolchain | RunChecked::Dependency) {
            return;
        }
        let Some((dep_key, class)) = self.ids.lookup().dep_typed_key(key) else {
            return;
        };
        let cas_key = blaze_cas::Key(dep_key.0);
        match self.from.lent.tag_of(&cas_key) {
            Ok(Some(_)) => {
                match class {
                    CodeClass::Program => with alloc = self.from.alloc { self.kept_program.push(cas_key) },
                    CodeClass::Toolchain if crate::store::TRUSTED_BUILDER => with alloc = self.from.alloc { self.kept_toolchain.push(cas_key) },
                    CodeClass::Toolchain => {}
                }
                return;
            }
            Ok(None) => {}
            Err(why) => {
                self.keep_persist_error(why);
                return;
            }
        }
        let _span = self.from.cx.span("engine: persist dep/toolchain typed record");
        let Ok(raw) = blaze_typeck::checked_record::encode(checked, self.from.alloc) else {
            return;
        };
        let Ok(encoded) = crate::store::record_codec::encode_selective_in(
            raw.as_slice(),
            crate::store::record_codec::DEFAULT_MAX_DECODED_BYTES,
            self.from.alloc,
        ) else {
            return;
        };
        match put_dep_typed_if_absent(self.from.lent, dep_key, class, encoded.as_slice()) {
            Ok(wrote) => match class {
                CodeClass::Program => with alloc = self.from.alloc { self.kept_program.push(cas_key) },
                CodeClass::Toolchain if wrote || crate::store::TRUSTED_BUILDER => with alloc = self.from.alloc { self.kept_toolchain.push(cas_key) },
                CodeClass::Toolchain => {}
            },
            Err(why) => self.keep_persist_error(why),
        }
    }
}

impl blaze_ladder::front2::program::lazy::typed::KeptBodies for SnapshotTyped<'_> {
    fn source(&mut self, key: blaze_typeck::ItemKey) -> Result<blaze_ladder::front2::program::lazy::typed::BodySource, blaze_ladder::front2::program::lazy::typed::TypedGap> {
        let snapshot = self.snapshot;
        let pending = self.pending.as_ref();
        decode_body_source(
            self.cx,
            &*self.ids,
            self.records,
            self.alloc,
            key,
            |check, at| snapshot.get(at).map_err(|why| TypedReadError::Snapshot { body: check, key: at, why }),
            |dep_key, class| {
                if let Some((_, batch)) = pending {
                    match class {
                        blaze_ladder::code_records::CodeClass::Program => {
                            batch.borrow_mut().hit_program.push(blaze_cas::Key(dep_key.0));
                        }
                        blaze_ladder::code_records::CodeClass::Toolchain if crate::store::TRUSTED_BUILDER => {
                            batch.borrow_mut().hit_toolchain.push(blaze_cas::Key(dep_key.0));
                        }
                        blaze_ladder::code_records::CodeClass::Toolchain => {}
                    }
                }
            },
        )
    }

    fn keep_checked(
        &mut self,
        key: blaze_typeck::ItemKey,
        kind: blaze_ladder::front2::program::lazy::typed::RunChecked,
        checked: &blaze_typeck::Checked<'static>,
    ) {
        use blaze_ladder::front2::program::lazy::typed::RunChecked;
        if !matches!(kind, RunChecked::Toolchain | RunChecked::Dependency) {
            return;
        }
        let Some((shared, ref batch)) = self.pending else {
            return;
        };
        let Some((dep_key, class)) = self.ids.dep_typed_key(key) else {
            return;
        };
        let _span = self.cx.span("engine: encode dep/toolchain typed record");
        let Ok(raw) = blaze_typeck::checked_record::encode(checked, self.alloc) else {
            return;
        };
        let Ok(encoded) = crate::store::record_codec::encode_selective_in(
            raw.as_slice(),
            crate::store::record_codec::DEFAULT_MAX_DECODED_BYTES,
            shared,
        ) else {
            return;
        };
        let bytes = match encoded {
            crate::store::record_codec::Encoded::Compressed(buf) => buf.into_boxed_slice(),
            crate::store::record_codec::Encoded::Raw(slice) => blaze_own::Box::from_slice_in(slice, shared),
        };
        batch.borrow_mut().puts.push(PendingTypedPut { key: dep_key, class, bytes });
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use blaze_drive::Name;
    use blaze_run::guarded::GuardedVec;

    /// A body task's name, as an error names it.
    fn a_body() -> Name {
        Name::new(blaze_drive::Kind::BodyCheck, blaze_ids::ContentId::of("engine_body_record test", b"f"))
    }

    /// The typed record's key covers every byte of the record (rule 21): two records of one
    /// check whose verdict is equal (a clean body that gained an expression: the second
    /// command's `TwoValues { differs_at: 24 }`, wave-1119 t26) are two keys, one byte apart or
    /// one byte longer; equal bytes are one key (rule 25). The cause, removed: form 1 keyed
    /// (check, out), which gave these two records one key.
    #[test]
    fn a_typed_key_moves_with_every_byte_of_the_record() {
        let one: &[u8] = b"bzchkd01 one record";
        let mut moved = one.to_vec();
        moved[24 % one.len()] ^= 1;
        let mut longer = one.to_vec();
        longer.push(0);
        assert_ne!(super::typed_key(one), super::typed_key(&moved), "two records one byte apart share a key");
        assert_ne!(super::typed_key(one), super::typed_key(&longer), "two records one byte longer share a key");
        assert_eq!(super::typed_key(one), super::typed_key(&one.to_vec()), "control: equal bytes, one key");
        assert_ne!(super::typed_key(one).0, super::body_ir_key(one).0, "typed and AIR records have distinct key domains");
    }

    /// Selective `BZR1` compression for `TypedBody` records: small payloads stay raw with the
    /// exact same `typed_key`, large compressible payloads compress cleanly and decode back
    /// byte-for-byte identically into the caller's scratch allocator.
    #[test]
    fn prepare_typed_compresses_large_records_deterministically_and_round_trips() {
        let alloc = blaze_own::testing::heap().alloc();

        // Small record (< 4 KiB): untouched raw slice, identical key.
        let small = b"BZCHKD07 small typed body";
        let (small_key, small_enc) = super::prepare_typed_in(small, alloc).expect("prepare small");
        assert!(!small_enc.is_compressed());
        assert_eq!(small_enc.as_slice(), small);
        assert_eq!(small_key, super::typed_key(small));

        // Large compressible record (16 KiB): compressed into BZR1, deterministic, round-trips.
        let mut large = GuardedVec::with_capacity_in(16384, alloc);
        large.extend_from_slice(b"BZCHKD07");
        for i in 0..4094u32 {
            let entry = ((i % 8) << 16) | ((i / 32) % 16);
            large.extend_from_slice(&entry.to_le_bytes());
        }
        let (k1, enc1) = super::prepare_typed_in(large.as_slice(), alloc).expect("prepare 1");
        let (k2, enc2) = super::prepare_typed_in(large.as_slice(), alloc).expect("prepare 2");
        assert!(enc1.is_compressed(), "large structured typed record should compress");
        assert_eq!(k1, k2, "prepared typed key must be deterministic");
        assert_eq!(enc1.as_slice(), enc2.as_slice(), "prepared typed bytes must be deterministic");
        assert!(enc1.as_slice().len() * 2 < large.len(), "expected >50% size reduction");
        let dec = crate::store::record_codec::decode_if_envelope_in(
            enc1.as_slice(),
            crate::store::record_codec::DEFAULT_MAX_DECODED_BYTES,
            alloc,
        )
        .expect("decode prepared typed record");
        assert_eq!(dec.as_slice(), large.as_slice());
    }

    /// Minimal valid `CheckedRecord` raw bytes with 2 type nodes (`Bool`, `Uint(U8)`) and
    /// `expr_count` `ExprTy` rows alternating between `PTy(0)` and `PTy(1)`.
    pub(crate) fn sample_checked_bytes(expr_count: u32, alloc: blaze_own::Alloc<'static>) -> GuardedVec<'static, u8> {
        use blaze_typeck::checked_record::{CHECKED_RECORD_MAGIC, COL_ALIGN, COLS, Col, HEADER_LEN};
        let mut raw = GuardedVec::new_in(alloc);
        raw.extend_from_slice(&CHECKED_RECORD_MAGIC);
        raw.extend_from_slice(&u32::try_from(COLS.len()).expect("column count fits u32").to_le_bytes());
        for col in COLS {
            let rows: u32 = match col {
                Col::TyNodes => 2,
                Col::ExprTy => expr_count,
                Col::TyLists | Col::TyListRows | Col::PatTy | Col::LocalTy | Col::Adjusts
                | Col::Callees | Col::ExprDefs | Col::ConstArgs | Col::PatConstArgs | Col::PatDefs
                | Col::Fields | Col::Captures | Col::Closures | Col::Hidden | Col::Promoted
                | Col::CoroutineWitnesses | Col::Awaited | Col::Selected | Col::FruFields
                | Col::DefaultFields | Col::IndexMut | Col::NeedQuestions | Col::NeedMissing
                | Col::NeedFirst | Col::CapturePlaces | Col::CaptureProjs | Col::TyRecordSchemas
                | Col::TyRecordNames | Col::UnionPats | Col::BoundsElided | Col::CallUsingArgs
                | Col::LocalRegionOwners => 0,
            };
            raw.extend_from_slice(&rows.to_le_bytes());
        }
        raw.resize(HEADER_LEN, 0);
        // Node 0: PNode::Bool (tag 0), width 40
        let mut n0 = [0u8; 40];
        n0[0] = 0;
        raw.extend_from_slice(&n0);
        // Node 1: PNode::Uint(UintTy::U8) (tag 3, uint tag 1), width 40
        let mut n1 = [0u8; 40];
        n1[0] = 3;
        n1[1] = 1;
        raw.extend_from_slice(&n1);
        while raw.len() % COL_ALIGN != 0 {
            raw.push(0);
        }
        // ExprTy rows
        for i in 0..expr_count {
            raw.extend_from_slice(&(i & 1).to_le_bytes());
        }
        while raw.len() % COL_ALIGN != 0 {
            raw.push(0);
        }
        // Validate round-trip through `decode` -> `encode`.
        let checked = blaze_typeck::checked_record::decode(raw.as_slice(), alloc).expect("sample checked decodes");
        let reencoded = blaze_typeck::checked_record::encode(&checked, alloc).expect("sample checked re-encodes");
        assert_eq!(reencoded.as_slice(), raw.as_slice());
        raw
    }

    struct EmptyRecords;

    impl crate::engine_run_answer::Records for EmptyRecords {
        fn record(&self, _name: Name) -> Result<Option<blaze_drive::Key>, blaze_engine::pages::PagesError> {
            Ok(None)
        }
        fn skipped(&self, _file: Name) -> bool {
            false
        }
    }

    struct TestCrates;

    impl crate::run_ids::CrateTable<'static> for TestCrates {
        fn len(&self) -> usize {
            3
        }
        fn key(&self, at: usize) -> blaze_id::CrateItemKey {
            let b = match at {
                0 => 0x11,
                1 => 0x21,
                _ => 0x31,
            };
            blaze_id::CrateItemKey(blaze_ids::ContentId([b; 32]))
        }
        fn name(&self, at: usize) -> &'static str {
            match at {
                0 => "core",
                1 => "dep",
                _ => "ws",
            }
        }
        fn place(&self, at: usize) -> crate::run_ids::Place {
            match at {
                0 => crate::run_ids::Place::Toolchain,
                1 => crate::run_ids::Place::Fetched { source: blaze_ids::ContentId([0x21; 32]), files: [0xee; 32] },
                _ => crate::run_ids::Place::Checkout,
            }
        }
        fn each_dep(&self, at: usize, each: &mut dyn FnMut(usize)) {
            if at == 1 {
                each(0);
            } else if at == 2 {
                each(1);
                each(0);
            }
        }
    }

    struct EmptyAnswer;

    impl crate::run_ids::Today for EmptyAnswer {
        fn out(&self, _name: Name) -> Result<Option<blaze_ids::ContentId>, blaze_engine::last::LastError> {
            Ok(None)
        }
        fn cell(&self, _name: Name, _cell: blaze_drive::Cell) -> Option<blaze_ids::ContentId> {
            None
        }
    }

    impl crate::run_ids::Answer for EmptyAnswer {
        fn open(
            &mut self,
            _cx: &bstd::cx::Cx,
            _name: Name,
            _seen: &mut dyn FnMut(crate::run_ids::Seen<'_>) -> Result<(), crate::run_ids::RunIdsError<'static>>,
        ) -> Result<bool, crate::run_ids::RunIdsError<'static>> {
            Ok(false)
        }
        fn skipped(&self, _file: Name) -> bool {
            false
        }
        fn body(
            &mut self,
            _cx: &bstd::cx::Cx,
            _check: Name,
            _tool: blaze_drive::Tool,
            _known: Option<(blaze_ids::ContentId, Name)>,
            _out: &mut crate::run_ids::BodyScratch<'_>,
        ) -> Result<Option<crate::run_ids::BodyFacts>, crate::run_ids::RunIdsError<'static>> {
            Ok(None)
        }
    }

    fn make_item(prefix_byte: u8, low: u64) -> blaze_typeck::ItemKey {
        let mut b = [prefix_byte; 16];
        b[8..16].copy_from_slice(&low.to_be_bytes());
        blaze_typeck::ItemKey(u128::from_be_bytes(b))
    }

    #[test]
    fn dep_typed_round_trip_read_miss_hit_bzr1_and_corrupt_refusal() {
        use blaze_ladder::code_records::CodeClass;
        use blaze_ladder::front2::program::lazy::typed::{BodySource, RunChecked, TypedGap};

        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(11, bstd::io::Limits::USUAL));
        let Ok(cx) = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME) else { panic!("root context") };
        let alloc = blaze_own::testing::heap().alloc();
        let tools: [blaze_drive::Tool; blaze_drive::key::KINDS] =
            core::array::from_fn(|at| blaze_drive::Tool(blaze_ids::ContentId([u8::try_from(at).unwrap_or(u8::MAX); 32])));
        let mut ans = EmptyAnswer;
        let ids = crate::run_ids::RunIds::new_scoped(
            &cx,
            blaze_toolchain::ToolchainId([0xaa; 32]),
            &TestCrates,
            None,
            &tools,
            &[],
            &[],
            &mut ans,
            None,
            crate::run_ids::Most::USUAL,
            blaze_own::testing::bump(),
        )
        .expect("RunIds::new_scoped");
        let lookup = ids.lookup();

        let tc_item = make_item(0x11, 7);
        let dep_item = make_item(0x21, 9);
        let dep_local = make_item(0x21, 9 | (u64::from(blaze_id::ItemKey::INNER) << 56));
        let (tc_key, tc_class) = lookup.dep_typed_key(tc_item).expect("tc dep_typed_key");
        let (dep_key, dep_class) = lookup.dep_typed_key(dep_item).expect("dep dep_typed_key");
        assert_eq!(tc_class, CodeClass::Toolchain);
        assert_eq!(dep_class, CodeClass::Program);

        // 1. Cache miss returns `BodySource::Run(Toolchain | Dependency)` with zero dep hits.
        let mut hits = 0usize;
        let miss_tc = super::decode_body_source(&cx, &lookup, &EmptyRecords, alloc, tc_item, |_, _| Ok(None), |_, _| hits += 1)
            .expect("miss tc");
        assert!(matches!(miss_tc, BodySource::Run(RunChecked::Toolchain)));
        let miss_dep = super::decode_body_source(&cx, &lookup, &EmptyRecords, alloc, dep_item, |_, _| Ok(None), |_, _| hits += 1)
            .expect("miss dep");
        assert!(matches!(miss_dep, BodySource::Run(RunChecked::Dependency)));
        assert_eq!(hits, 0);

        // Local fn in a dependency crate always returns `BodySource::Run(Dependency)` without probing.
        let local_dep = super::decode_body_source(
            &cx,
            &lookup,
            &EmptyRecords,
            alloc,
            dep_local,
            |_, _| panic!("local dep fn must not probe store"),
            |_, _| hits += 1,
        )
        .expect("local dep");
        assert!(matches!(local_dep, BodySource::Run(RunChecked::Dependency)));

        // 2. Hit with small raw Checked record (Toolchain).
        let small_raw = sample_checked_bytes(4, alloc);
        let small_enc = crate::store::record_codec::encode_selective_in(
            small_raw.as_slice(),
            crate::store::record_codec::DEFAULT_MAX_DECODED_BYTES,
            alloc,
        )
        .expect("encode small");
        assert!(!small_enc.is_compressed());
        let mut saw_hit = None;
        let hit_tc = super::decode_body_source(
            &cx,
            &lookup,
            &EmptyRecords,
            alloc,
            tc_item,
            |_, at| {
                assert_eq!(at, tc_key);
                Ok(Some(small_enc.as_slice()))
            },
            |k, c| saw_hit = Some((k, c)),
        )
        .expect("hit tc");
        match hit_tc {
            BodySource::Read(checked) => {
                let again = blaze_typeck::checked_record::encode(&checked, alloc).expect("re-encode tc");
                assert_eq!(again.as_slice(), small_raw.as_slice());
            }
            BodySource::Run(_) => panic!("expected BodySource::Read on cache hit"),
        }
        assert_eq!(saw_hit, Some((tc_key, CodeClass::Toolchain)));

        // 3. Hit with large BZR1-compressed Checked record (Dependency).
        let large_raw = sample_checked_bytes(2048, alloc);
        let large_enc = crate::store::record_codec::encode_selective_in(
            large_raw.as_slice(),
            crate::store::record_codec::DEFAULT_MAX_DECODED_BYTES,
            alloc,
        )
        .expect("encode large");
        assert!(large_enc.is_compressed(), "large checked record should use BZR1 Zstd envelope");
        saw_hit = None;
        let hit_dep = super::decode_body_source(
            &cx,
            &lookup,
            &EmptyRecords,
            alloc,
            dep_item,
            |_, at| {
                assert_eq!(at, dep_key);
                Ok(Some(large_enc.as_slice()))
            },
            |k, c| saw_hit = Some((k, c)),
        )
        .expect("hit dep");
        match hit_dep {
            BodySource::Read(checked) => {
                let again = blaze_typeck::checked_record::encode(&checked, alloc).expect("re-encode dep");
                assert_eq!(again.as_slice(), large_raw.as_slice());
            }
            BodySource::Run(_) => panic!("expected BodySource::Read on BZR1 cache hit"),
        }
        assert_eq!(saw_hit, Some((dep_key, CodeClass::Program)));

        // 4. Corrupt BZR1 envelope fails loudly (`TypedGap::Read` wrapping `Decompress`), never falls back (Rule 3).
        let mut bad_bzr1 = large_enc.as_slice().to_vec();
        let last = bad_bzr1.len() - 1;
        bad_bzr1[last] ^= 0xff;
        let err_bzr1 = super::decode_body_source(
            &cx,
            &lookup,
            &EmptyRecords,
            alloc,
            dep_item,
            |_, _| Ok(Some(bad_bzr1.as_slice())),
            |_, _| panic!("corrupt bytes must not register hit"),
        );
        assert!(matches!(err_bzr1, Err(TypedGap::Read { key, .. }) if key == dep_item), "corrupt BZR1 must fail loudly");

        // 5. Corrupt raw Checked record fails loudly (`TypedGap::Record`), never falls back (Rule 3).
        let bad_raw = b"not a valid bzchkd07 record";
        let err_raw = super::decode_body_source(
            &cx,
            &lookup,
            &EmptyRecords,
            alloc,
            tc_item,
            |_, _| Ok(Some(bad_raw.as_slice())),
            |_, _| panic!("corrupt raw bytes must not register hit"),
        );
        assert!(matches!(err_raw, Err(TypedGap::Record { key, .. }) if key == tc_item), "corrupt checked bytes must fail loudly");
    }

    #[test]
    fn air_body_key_and_open_round_trip_and_wrong_key_refusal() {
        let alloc = blaze_own::testing::heap().alloc();
        let raw1 = super::test_air_body(1, alloc);
        let raw2 = super::test_air_body(2, alloc);
        let k1 = super::body_ir_key(raw1.as_slice());
        let k2 = super::body_ir_key(raw2.as_slice());
        assert_ne!(k1, k2);
        let opened = super::open_body_ir(a_body(), k1, raw1.as_slice()).expect("open_body_ir");
        assert!(matches!(opened.consts().next().expect("constant").kind, blaze_typeck::typed_body::ConstKind::Scalar { bits: 1 }));
        match super::open_body_ir(a_body(), k1, raw2.as_slice()) {
            Err(super::BodyIrError::WrongBytes { found, .. }) => assert_eq!(found, k2),
            Err(error) => panic!("expected wrong bytes, got {error}"),
            Ok(opened) => panic!("accepted the wrong AIR record with {} constants", opened.consts().len()),
        }
    }

    #[test]
    fn put_dep_typed_if_absent_ns_places_toolchain_in_public_and_program_in_local() {
        use blaze_cas::plain::{Namespace, Settings as StoreSettings};
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use crate::store::plain_place::{Facts, config, open};

        let alloc = blaze_own::testing::heap().alloc();
        let store_name = FileName::new("store").expect("store name");
        let settings = StoreSettings { trusted_writer: true, ..StoreSettings::default() };
        let cfg = config(store_name, &settings, Facts { boot: Some(1), nonce: 11 }, alloc);
        let lent = open(Sim::new(11, Faults::default()), cfg, alloc).expect("open sim lent");

        let tc_key = blaze_drive::Key(blaze_ids::ContentId([0x11; 32]));
        let prog_key = blaze_drive::Key(blaze_ids::ContentId([0x22; 32]));
        assert!(super::put_dep_typed_if_absent_ns(&lent, tc_key, Namespace::PUBLIC, b"bzchkd08-tc").expect("put tc"));
        assert!(!super::put_dep_typed_if_absent_ns(&lent, tc_key, Namespace::PUBLIC, b"bzchkd08-tc").expect("dup tc"));
        assert!(super::put_dep_typed_if_absent_ns(&lent, prog_key, Namespace::LOCAL, b"bzchkd08-prog").expect("put prog"));

        assert_eq!(lent.get(&blaze_cas::Key(tc_key.0)).expect("get tc").expect("present").namespace, Namespace::PUBLIC);
        assert_eq!(lent.get(&blaze_cas::Key(prog_key.0)).expect("get prog").expect("present").namespace, Namespace::LOCAL);
    }
}
