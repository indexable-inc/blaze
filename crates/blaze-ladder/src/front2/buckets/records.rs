//! E3, the impl tables (docs/plan/design/end-state.md, D157, D131): each crate's impls filed ONCE,
//! by a pure function of its impl rows and the names, into blaze-surface's records (the
//! buckets, the directory and `NoImplsOf`), and read through blaze-impls' lookups. They replace
//! the per-job [`Buckets`] filing and the items record's bucket section, which go when the
//! engine runs `check`; until then [`BucketSource`] is the seam both stand behind (rule 78), and
//! tests/front2_buckets_order.rs holds them equal.
//!
//! **The writer** ([`write_impl_tables`]) files every row of a crate as [`Buckets::admit`] did
//! ([`file_rows`]: by the row, else the header's text, else what the row read) and writes each
//! filing as one [`surface::ImplRow`]:
//!
//! | Filed | row |
//! |---|---|
//! | `Trait(t, s, bare)` | trait `t`, shape `s`, `BARE` when bare |
//! | `Negative(t, s)` | trait `t`, shape `s`, `NEGATIVE`: in the shape's bucket, never every one of the trait's |
//! | `Inherent(s)` | no trait, shape `s` |
//! | `Unread(why, s)`, a trait impl | `TRAIT_UNREAD` at `s`, `BARE` when its trait is written bare, why |
//! | `Unread(why, _)`, any other | `BLIND`, why |
//! | `NoCheckerType` | none (counted) |
//!
//! A shape not read (`None`) is [`SelfShape::BLANKET`]: with no flag for a blanket by its
//! tokens (`impl<T> Tr for T`), `SELF_NO_TYPE` for a self path read to no constructor (its
//! [`PathSelf`] bound is a fact of the row and the reader's crates), `SELF_UNREAD` otherwise.
//! A checker key (16 bytes) is written as the library key it begins
//! ([`NamesSource::key_beginning`]); a shape the writer cannot write is a typed refusal, never a
//! row left out. The row's header id is the digest of the items record's row the impl was filed
//! from ([`row_digest`]), and the tables' key is the digest of all of them: from text, before
//! the work.
//!
//! **The reader** ([`Buckets::admit_tables`]) asks blaze-impls' `candidates_in` /
//! `inherent_candidates_in` over the crates the question's home admits (the orphan rules, as
//! [`Buckets::admit_asked`] chose them), at each shape the question's shape stands for, and
//! files each row found as a [`Filing`] again. Every read a lookup makes is the question's read
//! list ([`BucketRead`]).
//!
//! A negative impl is found at its own shape (and the trait's blanket bucket), so
//! [`Buckets::negative_of`] answers by the question's shape on both sources. What differs from
//! the index by design, the answers equal: a trait row whose lowered header names no trait is the question's gap
//! ([`Buckets::by_text`] holds every trait row), never an impl left out unseen.

use core::cell::{Cell, RefCell};
use core::fmt;
use core::mem::ManuallyDrop;
use std::sync::OnceLock;

use blaze_drive as drive;
use blaze_format::zero_copy::{ZeroCopySlice, ZeroCopyTable, align_up};
use blaze_ids::Hasher;
use blaze_impls::{ImplLookupError, ImplRead, ImplRecords, Probe, RecordKind, candidates_in, inherent_candidates_in};
use blaze_own::Alloc;
use blaze_scope::items_record::SelfHead;
use blaze_surface::{self as surface, ContentId, CrateImpls, CrateItemKey, FloatWidth, ImplIndexError, IntWidth, Mutability, SelfShape, UintWidth};
use blaze_typeck::{FloatTy, IntTy, UintTy};

use super::{
    Ask, Box, BucketIndex, BucketRead, Buckets, CapVec, Covariant, FileCounts, Filed, Filing,
    Global, Home, Homes, INCOHERENT_FACT, ImplRow, ItemKey, Keys, LibKey, Map, Mutbl,
    NamesSource, OnceCell, OwnedVec, PathSelf, PrimShape, Shape, ShapeHead, Unread, Vec,
    arbitrary_widths, asked, checker_of, classify_shape_head, file_rows, fits,
};
use crate::guarded::{dedup_sorted, dedup_sorted_by};
use crate::front2::source::Records;
use crate::front2::tables::recorder::{PlacedCell, ReadsFull, Recorder, RecorderOpts, TableRead};
use crate::front2::tables::task::{ReadKeyer, TaskError};
use crate::front2::tables::view::{Tables, TablesOpts};

/// The domain of [`row_digest`].
const ROW_DOMAIN: &str = "blaze-ladder impl table row 1";
/// The domain of [`ImplTables::key`].
const TABLES_DOMAIN: &str = "blaze-ladder impl tables 1";
/// The domain of a [`Probe::Trait`]'s name in a [`BucketRead`].
const PROBE_DOMAIN: &str = "blaze-ladder impl table probe 1";
/// The domain of a [`Probe::Bucket`]'s name in a [`BucketRead`].
const PROBE_BUCKET_DOMAIN: &str = "blaze-ladder impl table bucket probe 1";

/// One crate's impl tables as [`write_impl_tables`] made them.
pub struct ImplTables<'a> {
    pub krate: CrateItemKey,
    /// What the tables are found by: the digest of the crate's key and its impl rows' digests
    /// ([`row_digest`]), sorted by impl key. From text, before the work; the names the filing
    /// read are [`ImplTables::named`].
    pub key: ContentId,
    pub records: CrateImpls<'a>,
    /// The crates whose items the rows were resolved to (each trait's, each nominal self
    /// type's), sorted: what of the names the filing's answers name. A path walked through
    /// another crate's re-export reads that crate's names too, which only the names' cell
    /// reads will list (end-state.md D158); until then a reader that must be sound takes the
    /// crate's dependencies' names records as the reads.
    pub named: Covariant<'a, CapVec<CrateItemKey>>,
    pub counts: FileCounts,
    /// Impls on a self type the checker has no type for (blaze's `i80`): in no bucket.
    pub no_checker_type: u32,
    /// The cells the tables define (drive cells.rs: a 128-bit key and its digest), sorted by
    /// key: one per bucket ([`bucket_cell`]: the bucket's hash, its record's content id) and one
    /// per known trait ([`trait_cell`], [`TRAIT_HELD`]). A crate with any unread trait or
    /// blind impl also defines the shared [`Probe::UnreadTrait`] cell. A lookup's reads
    /// map onto them by [`cell_read`]; a cell a reader finds no row for is absent, a value it
    /// reads, so an impl added at a new shape or of a new trait dirties exactly the readers
    /// that probed that bucket or that trait.
    pub defines: Covariant<'a, CapVec<([u8; 16], ContentId)>>,
}

/// The domain of [`trait_cell`].
const TRAIT_CELL_DOMAIN: &str = "blaze-ladder impl tables trait cell 1";

/// What a [`trait_cell`] holds when the crate has an impl of the trait.
pub const TRAIT_HELD: ContentId = ContentId([1; 32]);

/// The crate-wide part of the trait precheck. The first unread or blind bucket defines
/// the cell, the last one's removal makes it absent, and each bucket has its own content cell.
const UNREAD_TRAIT_CELL: [u8; 16] = *b"unread traits v1";

/// The cell of the tables that says whether the crate has an impl of `trait_`: what a
/// `NoImplsOf` trait probe reads.
pub fn trait_cell(trait_: LibKey) -> [u8; 16] {
    let id = ContentId::of(TRAIT_CELL_DOMAIN, &trait_.0.0);
    id.fingerprint().0.to_le_bytes()
}

/// The cell of the tables for the bucket `hash`: what a directory lookup (and a `NoImplsOf`
/// bucket probe) reads. Its digest is the bucket record's content id, so a bucket record's
/// own read is covered by it.
pub fn bucket_cell(hash: surface::BucketHash) -> [u8; 16] {
    hash.0
}

fn probe_cell(probe: Probe) -> [u8; 16] {
    match probe {
        Probe::Trait(t) => trait_cell(t),
        Probe::UnreadTrait => UNREAD_TRAIT_CELL,
        Probe::Bucket(hash) => bucket_cell(hash),
    }
}

/// The cell of its crate's tables one lookup read maps to (module docs): `None` for a bucket
/// record's read, which its directory cell covers.
pub fn cell_read(read: &ImplRead) -> Option<[u8; 16]> {
    match read {
        ImplRead::Filter { probe, .. } => Some(probe_cell(*probe)),
        ImplRead::Directory { bucket, .. } => Some(bucket_cell(*bucket)),
        ImplRead::Bucket { .. } => None,
    }
}

/// Maps a physical lookup note to the task read a body's recorder lists (front2
/// tables/recorder.rs [`TableRead::Impls`]): the crate's impl tables (its key's first 16 bytes:
/// [`ReadOf::Impls`](crate::front2::tables::recorder::ReadOf::Impls), whose record is the crate's
/// [`impl_tables_name`]) at the cell [`cell_read`] gives. A body that found NO impl reads a cell
/// too: the trait's cell where `NoImplsOf` said none, the bucket's where the directory has none;
/// both are absent today, and an impl added there makes them present, which dirties the body
/// (rule 21).
pub fn cells_of(read: &ImplRead) -> Option<TableRead> {
    let krate = match read {
        ImplRead::Filter { krate, .. } | ImplRead::Directory { krate, .. } | ImplRead::Bucket { krate, .. } => *krate,
    };
    let k = krate.0.fingerprint().0.to_le_bytes();
    cell_read(read).map(|bucket| TableRead::Impls { krate: k, bucket })
}

/// The domain of [`impl_tables_name`]'s subject.
const SUBJECT_DOMAIN: &str = "blaze-ladder impl tables subject 1";
/// The domain of [`ImplTablesDone::out`].
const OUT_DOMAIN: &str = "blaze-ladder impl tables out 1";

/// The engine's name of crate `krate`'s impl tables task (`Kind::ImplBucket`, one per crate):
/// the record a body's [`TableRead::Impls`] of that crate is a read of.
pub fn impl_tables_name(krate: CrateItemKey) -> drive::Name {
    drive::Name::new(drive::Kind::ImplBucket, ContentId::of(SUBJECT_DOMAIN, &krate.0.0))
}

/// Why the impl tables task failed: its row is the failure, its `defines` empty.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ImplTablesFailed {
    Tables(TablesError),
    Reads(ReadsFull),
}

/// The impl tables task's result in the engine's form (blaze-engine engine.rs `Done`): what
/// the driver turns into its `Done` by allocator and by naming each read's record.
pub struct ImplTablesDone<'a> {
    /// [`impl_tables_name`].
    pub name: drive::Name,
    /// [`ImplTables::key`]: from the rows' text, before the work.
    pub key: drive::Key,
    /// The digest of the three records (the directory names every bucket's content id).
    pub out: ContentId,
    /// The records; `None` when the task failed.
    pub records: Option<CrateImpls<'a>>,
    /// [`ImplTables::defines`] as drive cells, sorted; empty when failed.
    pub defines: Covariant<'a, CapVec<(drive::Cell, ContentId)>>,
    /// What the filing read, sorted and each once: the names cells its walks and rows consulted
    /// and each header text it lowered (front2 tables/view.rs records them). A read's record is
    /// [`TableRead::of`] and its cell [`TableRead::cell`]; its digest is decided by the merge
    /// from the same tables a later run checks it against (names_cells.rs `seen_in`).
    pub reads: Covariant<'a, CapVec<TableRead>>,
    pub counts: FileCounts,
    pub failed: Option<ImplTablesFailed>,
}

/// The digest of a crate's written impl tables (`OUT_DOMAIN`).
pub fn impl_tables_out(records: &CrateImpls<'_>) -> ContentId {
    tables_digest(&records.directory, &records.no_impls_of)
}

fn tables_digest(directory: &[u8], no_impls_of: &[u8]) -> ContentId {
    let mut out = Hasher::new(OUT_DOMAIN);
    out.part(directory).part(no_impls_of);
    out.finish()
}

/// THE TASK: crate `krate`'s impl tables from its impl rows `rows` (the task's input, which its
/// key covers), each name the filing asks answered through the read-only view over `records`
/// with its cells recorded, its buffers in `alloc`. Pure in (rows, records, alloc).
pub fn impl_tables_task<'n, 'a>(records: &'n Records<'n>, krate: usize, rows: &[ImplRow<'n>], alloc: Alloc<'a>) -> ImplTablesDone<'a> {
    let recorder = Recorder::new(RecorderOpts { alloc });
    // The writer asks no impl question and names no lang item: no tables, no lang crates.
    let view = Tables::new(TablesOpts { records, impls: None, lang_crates: &[], reads: &recorder });
    let written = write_impl_tables(view, krate, rows, alloc);
    let reads = recorder.finish();
    let failed = match (written, reads) {
        (Ok(t), Ok(reads)) => {
            let out = impl_tables_out(&t.records);
            let mut defines = with alloc = alloc { Covariant::new(CapVec::with_capacity(t.defines.len()), alloc) };
            with alloc = alloc { defines.extend_from_iter(t.defines.iter().map(|(cell, digest)| (drive::Cell(*cell), *digest))); }
            return ImplTablesDone { name: impl_tables_name(t.krate), key: drive::Key(t.key), out, records: Some(t.records), defines, reads, counts: t.counts, failed: None };
        }
        (Err(e), _) => ImplTablesFailed::Tables(e),
        (Ok(_), Err(e)) => ImplTablesFailed::Reads(e),
    };
    // A crate with no key fails as `NoCrateKey`; its row is named by the all-zero key.
    let crate_key = NamesSource::crate_key(records, krate).unwrap_or(CrateItemKey(ContentId([0; 32])));
    ImplTablesDone {
        name: impl_tables_name(crate_key),
        key: drive::Key(rows_key(crate_key, rows)),
        out: ContentId::of(OUT_DOMAIN, b"failed"),
        records: None,
        defines: Covariant::new(CapVec::new(), alloc),
        reads: Covariant::new(CapVec::new(), alloc),
        counts: FileCounts::default(),
        failed: Some(failed),
    }
}

/// Why a crate's impl tables were not written.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TablesError {
    /// The source names no key for the crate.
    NoCrateKey { krate: usize },
    /// A filing names an impl that is none of the crate's rows.
    NoRow { impl_: LibKey },
    /// A checker key the filing of `impl_` named begins no library key the source holds.
    LibKey { impl_: LibKey, key: ItemKey },
    /// A self type's shape no impl row is written at (a fn item, an opaque type, a parameter,
    /// `{integer}`): the filing gave one the writer has no form for.
    Shape { impl_: LibKey, shape: Shape },
    /// A blanket impl by its tokens filed at a shape: the two readings of one header disagree.
    BlanketAtShape { impl_: LibKey, shape: Shape },
    /// The definition's key is refused as a shape.
    SelfShape { impl_: LibKey, error: surface::ShapeError },
    /// blaze-surface refused the index as a whole.
    Index(ImplIndexError),
    PreviousFrame(ShelfError),
    PreviousRecord(blaze_format::FormatError),
}

impl fmt::Display for TablesError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TablesError::NoCrateKey { krate } => write!(f, "the crate {krate} has no key in the source; its impl tables are not written"),
            TablesError::NoRow { impl_ } => write!(f, "the impl {impl_:x} was filed but is none of its crate's impl rows"),
            TablesError::LibKey { impl_, key } => write!(f, "the impl {impl_:x} names the checker key {key:?}, which begins no library key of the records"),
            TablesError::Shape { impl_, shape } => write!(f, "the impl {impl_:x} was filed at {shape:?}, a shape no impl row is written at"),
            TablesError::BlanketAtShape { impl_, shape } => write!(f, "the impl {impl_:x} is a blanket impl by its header's tokens but was filed at {shape:?}"),
            TablesError::SelfShape { impl_, error } => write!(f, "the self shape of the impl {impl_:x}: {error}"),
            TablesError::Index(error) => write!(f, "the impl index: {error}"),
            TablesError::PreviousFrame(error) => write!(f, "previous impl frame failed validation ({error})"),
            TablesError::PreviousRecord(error) => write!(f, "previous impl record failed validation ({error})"),
        }
    }
}

impl std::error::Error for TablesError {}

/// The digest of an items record's impl row: every fact the impl is filed from that is the
/// row's own (its key, module, paths and roots as written, its head and flags). The row's
/// header id in the tables.
pub fn row_digest(row: &ImplRow<'_>) -> ContentId {
    let mut h = Hasher::new(ROW_DOMAIN);
    h.update(&row.key.0.0).update(&row.module.0.0);
    h.opt_part(row.trait_path).opt_part(row.self_path);
    h.update(&row.flags.bits().to_le_bytes());
    h.update(&[u8::from(row.has_trait), u8::from(row.bare), u8::from(row.header_unread), u8::from(row.trait_unread), u8::from(row.refused_call)]);
    let (head, n) = match row.head {
        SelfHead::Path => (1u8, 0u16),
        SelfHead::Param => (2, 0),
        SelfHead::Ref => (3, 0),
        SelfHead::RefMut => (4, 0),
        SelfHead::PtrConst => (5, 0),
        SelfHead::PtrMut => (6, 0),
        SelfHead::Slice => (7, 0),
        SelfHead::Array => (8, 0),
        SelfHead::Never => (9, 0),
        SelfHead::Tuple(n) => (10, n),
        SelfHead::Other => (11, 0),
    };
    h.update(&[head]).update(&n.to_le_bytes());
    h.opt_part(row.trait_root.map(|k| k.0.0)).opt_part(row.self_root.map(|k| k.0.0));
    h.finish()
}

/// [`ImplTables::key`]: the crate's key, then its rows' digests in impl key order.
fn key_of(crate_key: CrateItemKey, digests: impl Iterator<Item = ContentId>) -> ContentId {
    let mut key = Hasher::new(TABLES_DOMAIN);
    key.update(&crate_key.0.0);
    for digest in digests {
        key.id(&digest);
    }
    key.finish()
}

/// [`key_of`] of `rows` in any order.
pub fn rows_key(crate_key: CrateItemKey, rows: &[ImplRow<'_>]) -> ContentId {
    blaze_mem::frame::task(blaze_mem::Tag::Infer, |frame| {
        let scratch = blaze_own::Erased::new(frame);
        let mut by_key = OwnedVec::with_capacity_in(rows.len(), scratch.handle());
        by_key.extend(rows.iter().map(|row| (row.key, row_digest(row))));
        by_key.sort_unstable_by_key(|it| it.0);
        key_of(crate_key, by_key.iter().map(|it| it.1))
    })
}

/// One contiguous chunk of a crate's impl rows filed independently ([`file_impl_rows_chunk`]),
/// combined with every other chunk by [`finish_impl_tables`] so large crates can file impls in
/// parallel across workers while keeping identical output bytes.
pub struct ImplChunk<A: core::alloc::Allocator> {
    // Keep one allocator for all three buffers. A chunk crosses worker boundaries,
    // so its allocator must retain A's Send guarantees through teardown.
    alloc: A,
    key_digests: ManuallyDrop<CapVec<(LibKey, ContentId)>>,
    out: ManuallyDrop<CapVec<surface::ImplRow>>,
    named: ManuallyDrop<CapVec<CrateItemKey>>,
    pub counts: FileCounts,
    pub no_checker_type: u32,
}

impl<A: core::alloc::Allocator> Drop for ImplChunk<A> {
    fn drop(&mut self) {
        fn release<T, A: core::alloc::Allocator>(buffer: &mut ManuallyDrop<CapVec<T>>, alloc: &A) {
            let owned = core::mem::replace(buffer, ManuallyDrop::new(CapVec::new()));
            ManuallyDrop::into_inner(owned).drop_with_fn(alloc, drop);
        }
        release(&mut self.key_digests, &self.alloc);
        release(&mut self.out, &self.alloc);
        release(&mut self.named, &self.alloc);
    }
}

/// Files one contiguous slice `rows` of crate `krate`'s impl rows against `names`, returning its
/// filed rows and row digests for [`finish_impl_tables`].
pub fn file_impl_rows_chunk<'n, A: core::alloc::Allocator + Copy, S: NamesSource<'n>>(names: S, krate: usize, rows: &[ImplRow<'n>], alloc: A) -> Result<ImplChunk<A>, TablesError> {
    let scratch = blaze_own::Erased::new(alloc);
    let owner = scratch.handle();
    let mut by_key = OwnedVec::with_capacity_in(rows.len(), owner);
    by_key.extend_in(rows.iter().map(|row| (row.key, row_digest(row), row.flags.intersect(surface::ImplFlags::HEADER))));
    by_key.sort_unstable_by_key(|it| it.0);
    let mut chunk = ImplChunk {
        alloc,
        key_digests: ManuallyDrop::new(CapVec::new()),
        out: ManuallyDrop::new(CapVec::new()),
        named: ManuallyDrop::new(CapVec::new()),
        counts: FileCounts::default(),
        no_checker_type: 0,
    };
    with alloc = owner {
        chunk.key_digests.extend_from_iter(by_key.iter().map(|it| (it.0, it.1)));
        chunk.out.reserve(rows.len());
    }
    let (counts, no_checker_type) = file_indexed_rows(
        names, krate, rows, owner,
        |key| {
            let at = by_key.binary_search_by_key(&key, |it| it.0).ok()?;
            let &(_, header, flags) = by_key.as_slice().get(at)?;
            Some((header, flags, ()))
        },
        |c| with alloc = owner { chunk.named.push(c); },
        |row, ()| with alloc = owner { chunk.out.push(row); },
    )?;
    chunk.counts = counts;
    chunk.no_checker_type = no_checker_type;
    Ok(chunk)
}

/// Resolve each filing against its caller's sorted index. The delta path can carry
/// the module through the lookup and emit directly into its final buffers.
fn file_indexed_rows<'n, S: NamesSource<'n>, M>(
    names: S, krate: usize, rows: &[ImplRow<'n>], scratch: Alloc<'_>,
    lookup: impl Fn(LibKey) -> Option<(ContentId, surface::ImplFlags, M)>,
    mut named: impl FnMut(CrateItemKey),
    mut emit: impl FnMut(surface::ImplRow, M),
) -> Result<(FileCounts, u32), TablesError> {
    let mut no_checker_type = 0u32;
    let mut failed: Option<TablesError> = None;
    let counts = file_rows(names, krate, rows, &mut |filing| {
        if failed.is_some() {
            return;
        }
        let Some((header, flags, meta)) = lookup(filing.key) else {
            failed = Some(TablesError::NoRow { impl_: filing.key });
            return;
        };
        match table_row(names, &filing, header, flags) {
            Ok(Some(row)) => {
                for k in row.trait_.into_iter().chain(row.shape.def()) {
                    if let Some(c) = names.crate_of(k).and_then(|c| names.crate_key(c)) {
                        named(c);
                    }
                }
                emit(row, meta);
            }
            Ok(None) => no_checker_type += 1,
            Err(error) => failed = Some(error),
        }
    }, scratch);
    if let Some(error) = failed {
        return Err(error);
    }
    Ok((counts, no_checker_type))
}

/// Combines filed chunks ([`file_impl_rows_chunk`]) of crate `crate_key` into deterministic
/// [`ImplTables`] (order-independent across chunk splits).
pub fn finish_impl_tables<'a, A: core::alloc::Allocator>(crate_key: CrateItemKey, chunks: &[ImplChunk<A>], alloc: Alloc<'a>) -> Result<ImplTables<'a>, TablesError> {
    let total_digests: usize = chunks.iter().map(|c| c.key_digests.len()).sum();
    let mut all_digests = with alloc = alloc { Covariant::new(CapVec::with_capacity(total_digests), alloc) };
    for c in chunks.iter() {
        with alloc = alloc { all_digests.extend_from_slice(c.key_digests.as_slice()); }
    }
    all_digests.sort_unstable_by_key(|it| it.0);
    let key = key_of(crate_key, all_digests.iter().map(|it| it.1));
    let total_out: usize = chunks.iter().map(|c| c.out.len()).sum();
    let mut out = with alloc = alloc { Covariant::new(CapVec::with_capacity(total_out), alloc) };
    let mut named = Covariant::new(CapVec::new(), alloc);
    let mut counts = FileCounts::default();
    let mut no_checker_type = 0u32;
    for c in chunks.iter() {
        with alloc = alloc { out.extend_from_slice(c.out.as_slice()); }
        with alloc = alloc { named.extend_from_slice(c.named.as_slice()); }
        counts.from_rows = counts.from_rows.saturating_add(c.counts.from_rows);
        counts.from_text = counts.from_text.saturating_add(c.counts.from_text);
        for (dst, src) in counts.row_misses.iter_mut().zip(c.counts.row_misses.iter()) {
            *dst = dst.saturating_add(*src);
        }
        no_checker_type = no_checker_type.saturating_add(c.no_checker_type);
    }
    named.sort_unstable();
    dedup_sorted(&mut named);
    let records = surface::build_impl_index(crate_key, &out, alloc).map_err(TablesError::Index)?;
    let defines = defines_of(&records, alloc);
    Ok(ImplTables { krate: crate_key, key, records, named, counts, no_checker_type, defines })
}

/// Crate `krate`'s impl tables from its impl rows `rows` (its items record's, in any order)
/// and the names `names` resolves them by: a pure function of the two, its buffers in
/// `alloc`. Every row is filed once ([`file_rows`]); a row blaze-surface refuses is in
/// [`CrateImpls::refused`], named.
pub fn write_impl_tables<'n, 'a, S: NamesSource<'n>>(names: S, krate: usize, rows: &[ImplRow<'n>], alloc: Alloc<'a>) -> Result<ImplTables<'a>, TablesError> {
    let crate_key = names.crate_key(krate).ok_or(TablesError::NoCrateKey { krate })?;
    let chunk = file_impl_rows_chunk(names, krate, rows, alloc)?;
    finish_impl_tables(crate_key, &[chunk], alloc)
}

/// Builds `defines` cells from a finished [`CrateImpls`] record set (shared by `finish_impl_tables`
/// and [`delta_impl_tables`], Rule 30).
fn defines_of<'a>(records: &CrateImpls<'_>, alloc: Alloc<'a>) -> Covariant<'a, CapVec<([u8; 16], ContentId)>> {
    let mut defines = with alloc = alloc { Covariant::new(CapVec::with_capacity(records.buckets.len().saturating_mul(2) + 1), alloc) };
    with alloc = alloc {
        defines.extend_from_iter(records.buckets.iter().map(|b| (bucket_cell(b.hash), b.id)));
        defines.extend_from_iter(records.buckets.iter().filter_map(|b| b.key.trait_()).map(|t| (trait_cell(t), TRAIT_HELD)));
        if records.buckets.iter().any(|b| b.key.is_unread()) {
            defines.push((UNREAD_TRAIT_CELL, TRAIT_HELD));
        }
    }
    defines.sort_unstable();
    dedup_sorted(&mut defines);
    defines
}

// The ABI alignment of u128 can be less than the frame alignment.
#[repr(C, align(16))]
#[derive(Clone, Copy)]
struct FramedBlock([u8; FRAMED_ALIGN]);

const _: () = assert!(core::mem::size_of::<FramedBlock>() == FRAMED_ALIGN);
const _: () = assert!(core::mem::align_of::<FramedBlock>() == FRAMED_ALIGN);

fn framed_bytes_of(blocks: &[FramedBlock]) -> &[u8] {
    // SAFETY: FramedBlock is exactly one initialized byte array without padding.
    // The slice covers only these blocks and borrows them for the same lifetime.
    unsafe { core::slice::from_raw_parts(blocks.as_ptr().cast::<u8>(), core::mem::size_of_val(blocks)) }
}

fn align_16<'b>(bytes: &'b [u8], scratch: &'b mut Covariant<'_, CapVec<FramedBlock>>) -> &'b [u8] {
    if bytes.as_ptr().align_offset(FRAMED_ALIGN) == 0 {
        return bytes;
    }
    scratch.clear();
    with alloc = scratch.get().1 {
        scratch.extend_from_iter(bytes.chunks(FRAMED_ALIGN).map(|chunk| {
            let mut block = FramedBlock([0; FRAMED_ALIGN]);
            for (dst, &src) in block.0.iter_mut().zip(chunk) {
                *dst = src;
            }
            block
        }));
    }
    framed_bytes_of(scratch).get(..bytes.len()).unwrap_or_default()
}

/// Incremental impl tables builder: diffs `rows` against `prev_framed`'s `bzimpl3`
/// `row_index`, files ONLY rows whose `module` is in `changed_modules` or whose `(impl_key,
/// row_digest, module)` changed/was added, carries unchanged sibling rows in dirty buckets from
/// `prev_framed` without re-filing, and reuses all untouched buckets verbatim via
/// [`CrateImpls::build_with_reuse`]. Validation reads the previous image once
/// and checks each stored row against the sorted index. An image written by
/// [`framed`] has no row index, so all current rows need filing in that case.
///
/// Returns `(ImplTables, sorted_row_index)` ready for [`framed_with_rows`].
fn delta_impl_tables<'n, 'a, S: NamesSource<'n>>(
    names: S,
    krate: usize,
    rows: &[ImplRow<'n>],
    prev_framed: &[u8],
    changed_modules: &[LibKey],
    alloc: Alloc<'a>,
) -> Result<(ImplTables<'a>, Covariant<'a, CapVec<(LibKey, ContentId, surface::BucketHash, LibKey)>>), TablesError> {
    let crate_key = names.crate_key(krate).ok_or(TablesError::NoCrateKey { krate })?;
    let mut prev_align = Covariant::new(CapVec::new(), alloc);
    let prev_bytes = align_16(prev_framed, &mut prev_align);
    let prev = SharedPages::open_buckets(crate_key, prev_bytes).map_err(TablesError::PreviousFrame)?;
    let prev_dir = surface::DirectoryView::read(prev.directory()).map_err(TablesError::PreviousRecord)?;
    let filter = surface::NoImplsOfView::read(prev.no_impls_of()).map_err(TablesError::PreviousRecord)?;
    let invalid = |what: &'static str| TablesError::PreviousRecord(blaze_format::FormatError::Invalid { at: 0, what });
    if prev_dir.krate() != crate_key || filter.krate() != crate_key {
        return Err(invalid("impl directory or filter belongs to another crate"));
    }
    if prev_dir.len() != prev.bucket_count() {
        return Err(invalid("impl directory and frame have different bucket counts"));
    }

    let mut changed_mods = with alloc = alloc { Covariant::new(CapVec::from_slice(changed_modules), alloc) };
    changed_mods.sort_unstable();
    dedup_sorted(&mut changed_mods);

    // Sort current rows by `row.key` and compute each row's digest once.
    let mut curr = with alloc = alloc { Covariant::new(CapVec::with_capacity(rows.len()), alloc) };
    for (idx, row) in rows.iter().enumerate() {
        with alloc = alloc { curr.push((row.key, row_digest(row), idx)); }
    }
    curr.sort_unstable_by_key(|it| it.0);
    let key = key_of(crate_key, curr.iter().map(|it| it.1));

    // Linear merge against previous sorted `row_index` to identify deleted, added, and changed rows.
    let prev_n = prev.row_count();
    let mut dirty_buckets = Covariant::new(CapVec::new(), alloc);
    let mut unchanged = with alloc = alloc { Covariant::new(CapVec::with_capacity(curr.len()), alloc) };
    let mut dirty_inputs = Covariant::new(CapVec::new(), alloc);

    let (mut pi, mut ci) = (0usize, 0usize);
    while pi < prev_n || ci < curr.len() {
        let p_opt = if pi < prev_n { prev.row_index_entry(pi) } else { None };
        let c_opt = curr.as_slice().get(ci).copied();
        match (p_opt, c_opt) {
            (Some((pk, _pd, pb, _pm)), Some((ck, _cd, _cidx))) if pk < ck => {
                // Deleted row: its previous bucket must be rebuilt.
                with alloc = alloc { dirty_buckets.push(pb); }
                pi += 1;
            }
            (Some((pk, _pd, _pb, _pm)), Some((ck, _cd, cidx))) if ck < pk => {
                // Added row: must be filed.
                let row = *rows.get(cidx).ok_or_else(|| invalid("added impl row missing"))?;
                with alloc = alloc { dirty_inputs.push(row); }
                ci += 1;
            }
            (Some((pk, pd, pb, pm)), Some((ck, cd, cidx))) => {
                let row = *rows.get(cidx).ok_or_else(|| invalid("current impl row missing"))?;
                let mod_changed = row.module != pm || changed_mods.binary_search(&pm).is_ok();
                // A duplicate must be refused as a group, even if the first
                // occurrence is byte-identical to a previously accepted row.
                if mod_changed || cd != pd || curr.as_slice().get(ci + 1).is_some_and(|next| next.0 == ck) {
                    with alloc = alloc { dirty_buckets.push(pb); }
                    with alloc = alloc { dirty_inputs.push(row); }
                } else {
                    with alloc = alloc { unchanged.push((pk, pd, pb, pm)); }
                }
                pi += 1;
                ci += 1;
            }
            (Some((_pk, _pd, pb, _pm)), None) => {
                with alloc = alloc { dirty_buckets.push(pb); }
                pi += 1;
            }
            (None, Some((_ck, _cd, cidx))) => {
                let row = *rows.get(cidx).ok_or_else(|| invalid("trailing impl row missing"))?;
                with alloc = alloc { dirty_inputs.push(row); }
                ci += 1;
            }
            (None, None) => break,
        }
    }

    // File only dirty/added rows, reusing the digest and row position in curr.
    let mut dirty_surface_rows = with alloc = alloc { Covariant::new(CapVec::with_capacity(dirty_inputs.len()), alloc) };
    let mut named = Covariant::new(CapVec::new(), alloc);
    let mut final_row_index = unchanged;
    let unchanged_count = final_row_index.len();
    let (counts, no_checker_type) = file_indexed_rows(
        names, krate, &dirty_inputs, alloc,
        |key| {
            let at = curr.binary_search_by_key(&key, |entry| entry.0).ok()?;
            let &(_, header, idx) = curr.as_slice().get(at)?;
            let row = rows.get(idx)?;
            Some((header, row.flags.intersect(surface::ImplFlags::HEADER), row.module))
        },
        |c| with alloc = alloc { named.push(c) },
        |srow, module| with alloc = alloc {
            let bhash = surface::BucketKey::of(&srow).hash();
            dirty_buckets.push(bhash);
            final_row_index.push((srow.impl_, srow.header, bhash, module));
            dirty_surface_rows.push(srow);
        },
    )?;
    dirty_buckets.sort_unstable();
    dedup_sorted(&mut dirty_buckets);

    // Each directory hit must resolve to the precise bucket it describes.
    // Dropping a failed read here would silently remove unchanged impls.
    let reserve = prev_dir.len().min(4096);
    let mut reused = with alloc = alloc { Covariant::new(CapVec::with_capacity(reserve), alloc) };
    let mut traits = Covariant::new(CapVec::new(), alloc);
    let mut marks = with alloc = alloc { Covariant::new(CapVec::with_capacity(reserve), alloc) };
    let unchanged_rows = final_row_index.as_slice().get(..unchanged_count).ok_or_else(|| invalid("missing unchanged impl rows"))?;
    let mut unread = (0u32, 0u32);
    let mut previous_hash = None;
    let mut seen = 0usize;
    for hit in prev_dir.hits() {
        if previous_hash.is_some_and(|hash| hash >= hit.hash) || hit.rows == 0 {
            return Err(invalid("unordered or empty impl directory entry"));
        }
        previous_hash = Some(hit.hash);
        let bytes = prev.bucket(hit.bucket).ok_or_else(|| invalid("missing impl bucket"))?;
        if blaze_format::buffer_id(bytes) != hit.bucket {
            return Err(invalid("impl bucket content id mismatch"));
        }
        let bucket = surface::BucketView::read(bytes).map_err(TablesError::PreviousRecord)?;
        let key = bucket.key();
        if bucket.hash() != hit.hash || key.hash() != hit.hash || usize::try_from(hit.rows) != Ok(bucket.len()) {
            return Err(invalid("impl bucket disagrees with directory"));
        }
        with alloc = alloc { marks.push(hit.hash.mark()); }
        match key {
            surface::BucketKey::Trait { trait_, .. } | surface::BucketKey::Blanket { trait_ } => {
                with alloc = alloc { traits.push(blaze_impls::trait_mark(trait_)); }
            }
            surface::BucketKey::UnreadTrait { .. } => unread.0 = unread.0.checked_add(hit.rows).ok_or_else(|| invalid("unread count overflow"))?,
            surface::BucketKey::Blind => unread.1 = unread.1.checked_add(hit.rows).ok_or_else(|| invalid("blind count overflow"))?,
            surface::BucketKey::Inherent { .. } => {}
        }
        let reuse = prev_n != 0 && dirty_buckets.binary_search(&hit.hash).is_err();
        let mut retained = false;
        let mut previous_key = None;
        for i in 0..bucket.len() {
            let row = bucket.row(i).ok_or_else(|| invalid("missing impl row"))?
                .map_err(TablesError::PreviousRecord)?;
            if !row.impl_.is_of(crate_key) || previous_key.is_some_and(|k| k >= row.impl_) || surface::BucketKey::of(&row) != key {
                return Err(invalid("impl row has wrong crate, order or bucket"));
            }
            previous_key = Some(row.impl_);
            if prev_n == 0 {
                continue;
            }
            let (header, hash, _) = prev.find_row_index(row.impl_).ok_or_else(|| invalid("missing impl row index entry"))?;
            if header != row.header || hash != hit.hash {
                return Err(invalid("impl row index disagrees with bucket"));
            }
            seen += 1;
            if !reuse && unchanged_rows.binary_search_by_key(&row.impl_, |entry| entry.0).is_ok() {
                retained = true;
                with alloc = alloc { dirty_surface_rows.push(row); }
            }
        }
        if reuse {
            with alloc = alloc { reused.push((hit.hash, key, hit.bucket, hit.rows, bytes)); }
        }
        if reuse || retained {
            for item in key.trait_().into_iter().chain(key.shape().def()) {
                if let Some(c) = names.crate_of(item).and_then(|c| names.crate_key(c)) {
                    with alloc = alloc { named.push(c); }
                }
            }
        }
    }
    if seen != prev_n {
        return Err(invalid("orphan impl row index entry"));
    }
    traits.sort_unstable();
    dedup_sorted(&mut traits);
    marks.sort_unstable();
    dedup_sorted(&mut marks);
    if filter.trait_marks() != traits.as_slice() || filter.bucket_marks() != marks.as_slice() || filter.unread() != unread {
        return Err(invalid("impl filter disagrees with directory"));
    }

    let records = CrateImpls::build_with_reuse(crate_key, &dirty_surface_rows, &reused, &dirty_buckets, alloc)
        .map_err(TablesError::Index)?;
    let defines = defines_of(&records, alloc);

    named.sort_unstable();
    dedup_sorted(&mut named);
    if !records.refused.is_empty() {
        // Only the rows accepted by blaze-surface belong in the persisted index.
        let mut refused = with alloc = alloc { Covariant::new(CapVec::with_capacity(records.refused.len()), alloc) };
        for &error in records.refused.iter() {
            match error {
                ImplIndexError::ForeignImpl { impl_, .. }
                | ImplIndexError::DuplicateImpl { impl_ }
                | ImplIndexError::PlaceholderSelf { impl_ }
                | ImplIndexError::InherentBlanket { impl_ }
                | ImplIndexError::InherentFlags { impl_, .. }
                | ImplIndexError::ReadFlags { impl_, .. } => with alloc = alloc { refused.push(impl_); },
                ImplIndexError::TooManyRows { .. } | ImplIndexError::BucketHashClash { .. } => return Err(TablesError::Index(error)),
            }
        }
        refused.sort_unstable();
        final_row_index.retain_mut(|entry| refused.binary_search(&entry.0).is_err());
    }
    if unchanged_count != final_row_index.len() {
        final_row_index.sort_unstable_by_key(|entry| entry.0);
    }

    let tables = ImplTables {
        krate: crate_key,
        key,
        records,
        named,
        counts,
        no_checker_type,
        defines,
    };
    Ok((tables, final_row_index))
}

impl<'a> ImplTables<'a> {
    /// Extracts the sorted `bzimpl3` `row_index` `(impl_key, row_digest, bucket_hash, module)`
    /// from a freshly built [`CrateImpls`] and its source [`ImplRow`] slice.
    pub fn row_index_of(
        records: &CrateImpls<'_>,
        rows: &[ImplRow<'_>],
        alloc: Alloc<'a>,
    ) -> Covariant<'a, CapVec<(LibKey, ContentId, surface::BucketHash, LibKey)>> {
        let mut mods = with alloc = alloc { Covariant::new(CapVec::with_capacity(rows.len()), alloc) };
        for row in rows.iter() {
            with alloc = alloc { mods.push((row.key, row.module)); }
        }
        mods.sort_unstable_by_key(|&(k, _)| k);
        let mut out = with alloc = alloc { Covariant::new(CapVec::with_capacity(rows.len()), alloc) };
        let mut scratch = Covariant::new(CapVec::new(), alloc);
        for b in records.buckets.iter() {
            let aligned = align_16(&b.bytes, &mut scratch);
            let Ok(view) = surface::BucketView::read(aligned) else { continue };
            for i in 0..view.len() {
                if let Some(Ok(srow)) = view.row(i) {
                    if let Ok(at) = mods.binary_search_by_key(&srow.impl_, |&(k, _)| k) {
                        if let Some(&(_, module)) = mods.as_slice().get(at) {
                            with alloc = alloc { out.push((srow.impl_, srow.header, b.hash, module)); }
                        }
                    }
                }
            }
        }
        out.sort_unstable_by_key(|&(k, ..)| k);
        out
    }

    /// Encodes `records` and `row_index` as a 16-byte-aligned `bzimpl3` payload.
    /// Returns empty bytes if the frame cannot be represented or reserved.
    pub fn framed_with_rows<A: core::alloc::Allocator>(
        records: &CrateImpls<'_>,
        row_index: &[(LibKey, ContentId, surface::BucketHash, LibKey)],
        alloc: A,
    ) -> std::vec::Vec<u8, A> {
        framed_with_rows(records, row_index, alloc)
    }

    /// Incremental builder over a previous framed image and the changed modules.
    pub fn delta<'n, S: NamesSource<'n>>(
        names: S,
        krate: usize,
        rows: &[ImplRow<'n>],
        prev_framed: &[u8],
        changed_modules: &[LibKey],
        alloc: Alloc<'a>,
    ) -> Result<(ImplTables<'a>, Covariant<'a, CapVec<(LibKey, ContentId, surface::BucketHash, LibKey)>>), TablesError> {
        delta_impl_tables(names, krate, rows, prev_framed, changed_modules, alloc)
    }
}

/// The table row of one filing (module docs' table); `None` for an impl filed nowhere.
fn table_row<'n, S: NamesSource<'n>>(names: S, f: &Filing, header: ContentId, header_flags: surface::ImplFlags) -> Result<Option<surface::ImplRow>, TablesError> {
    use surface::ImplFlags as F;
    let impl_ = f.key;
    let begun = |k: ItemKey| names.key_beginning(k.0.to_be_bytes());
    let lib = |k: ItemKey| begun(k).ok_or(TablesError::LibKey { impl_, key: k });
    // A shape not read: blanket by tokens, a self path read to no constructor, or unread.
    let not_read = if f.blanket {
        F::NONE
    } else if f.path_self.is_some() {
        F::SELF_NO_TYPE
    } else {
        F::SELF_UNREAD
    };
    let at = |s: Option<Shape>| -> Result<(SelfShape, F), TablesError> {
        match s {
            None => Ok((SelfShape::BLANKET, not_read)),
            Some(shape) if f.blanket => Err(TablesError::BlanketAtShape { impl_, shape }),
            Some(shape) => match self_shape(shape, &begun) {
                Ok(written) => Ok((written, F::NONE)),
                Err(Unwritten::Lib(key)) => Err(TablesError::LibKey { impl_, key }),
                Err(Unwritten::Shape) => Err(TablesError::Shape { impl_, shape }),
                Err(Unwritten::Refused(error)) => Err(TablesError::SelfShape { impl_, error }),
            },
        }
    };
    let bare = |b: bool| if b { F::BARE } else { F::NONE };
    let (trait_, (shape, read), flags) = match &f.filed {
        Filed::NoCheckerType => return Ok(None),
        Filed::Trait(t, s, b) => (Some(lib(*t)?), at(*s)?, bare(*b)),
        Filed::Negative(t, s) => (Some(lib(*t)?), at(*s)?, F::NEGATIVE),
        Filed::Inherent(s) => (None, at(*s)?, F::NONE),
        Filed::Unread(why, s) if why.is_trait_impl() => (None, at(*s)?, F::TRAIT_UNREAD.union(bare(f.unread_bare)).with_why(why.why_byte())),
        // Not read far enough to tell trait from inherent: blind, its self type unread.
        Filed::Unread(why, _) => (None, (SelfShape::BLANKET, F::SELF_UNREAD), F::BLIND.with_why(why.why_byte())),
    };
    Ok(Some(surface::ImplRow { impl_: f.key, trait_, shape, flags: header_flags.union(read).union(flags), header }))
}

/// Why a checker shape has no row shape ([`self_shape`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Unwritten {
    /// The checker key of its definition begins no library key.
    Lib(ItemKey),
    /// No impl row is written at it.
    Shape,
    Refused(surface::ShapeError),
}

/// A checker shape as an impl row's, its definition's library key from `lib`, using the
/// canonical [`classify_shape_head`] classification shared with `buckets/asked.rs`.
pub(super) fn self_shape(shape: Shape, lib: &dyn Fn(ItemKey) -> Option<LibKey>) -> Result<SelfShape, Unwritten> {
    use surface::Shape as S;
    let lib = |k: ItemKey| lib(k).ok_or(Unwritten::Lib(k));
    let mutability = |m: Mutbl| match m {
        Mutbl::Not => Mutability::Not,
        Mutbl::Mut => Mutability::Mut,
    };
    let written = match classify_shape_head(&shape) {
        ShapeHead::Primitive(prim) => prim.surface_shape(),
        ShapeHead::Never => S::Never,
        ShapeHead::Tuple(n) => S::Tuple(n),
        ShapeHead::Ref(m) => S::Ref(mutability(m)),
        ShapeHead::Ptr(m) => S::Ptr(mutability(m)),
        ShapeHead::Array => S::Array,
        ShapeHead::Slice => S::Slice,
        ShapeHead::Def(k) => S::Def(lib(k)?),
        ShapeHead::TableOnly(t) => t.surface_shape(),
        ShapeHead::AnyInt | ShapeHead::AnyFloat | ShapeHead::Placeholder => return Err(Unwritten::Shape),
    };
    SelfShape::new(written).map_err(Unwritten::Refused)
}

const INTS: [IntTy; 6] = [IntTy::Isize, IntTy::I8, IntTy::I16, IntTy::I32, IntTy::I64, IntTy::I128];
const UINTS: [UintTy; 6] = [UintTy::Usize, UintTy::U8, UintTy::U16, UintTy::U32, UintTy::U64, UintTy::U128];
const FLOATS: [FloatTy; 4] = [FloatTy::F16, FloatTy::F32, FloatTy::F64, FloatTy::F128];

/// A table row's shape as the checker's: `None` for [`SelfShape::BLANKET`]; `Err` for a shape
/// the writer never writes.
fn checker_shape(shape: SelfShape) -> Result<Option<Shape>, ()> {
    use surface::Shape as S;
    let m = |m: Mutability| match m {
        Mutability::Not => Mutbl::Not,
        Mutability::Mut => Mutbl::Mut,
    };
    Ok(Some(match shape.shape() {
        S::Blanket => return Ok(None),
        // The writer writes a definition only for a nominal type (`shape_step`, `row_self`).
        S::Def(k) => Shape::Adt(checker_of(k)),
        S::Bool => Shape::Bool,
        S::Char => Shape::Char,
        S::Int(w) => Shape::Int(*INTS.get(INT_WIDTHS.iter().position(|x| *x == w).ok_or(())?).ok_or(())?),
        S::Uint(w) => Shape::Uint(*UINTS.get(UINT_WIDTHS.iter().position(|x| *x == w).ok_or(())?).ok_or(())?),
        S::IntBits(w) => Shape::Int(IntTy::Bits(w)),
        S::UintBits(w) => Shape::Uint(UintTy::Bits(w)),
        S::Float(w) => Shape::Float(*FLOATS.get(FLOAT_WIDTHS.iter().position(|x| *x == w).ok_or(())?).ok_or(())?),
        S::Str => Shape::Str,
        S::Array => Shape::Array,
        S::Slice => Shape::Slice,
        S::Ref(x) => Shape::Ref(m(x)),
        S::Ptr(x) => Shape::Ptr(m(x)),
        S::Never => Shape::Never,
        S::Tuple(n) => Shape::Tuple(n),
        S::FnPtr(n) => Shape::FnPtr(n),
        S::DynMarker => Shape::Dynamic(None),
        S::Closure => Shape::Closure,
        S::Pat => Shape::Pat,
        S::Coroutine | S::CoroutineWitness | S::UnsafeBinder | S::Placeholder => return Err(()),
    }))
}

/// Whether a table row at `shape` can answer a question at the checker's `asked`, as
/// [`Buckets::negative_of`] judges a filed negative: a blanket row always, a row at `asked`,
/// an integer or float row for `{integer}` or `{float}`. False for a shape the writer never
/// writes.
pub fn row_answers(shape: SelfShape, asked: Shape) -> bool {
    match checker_shape(shape) {
        Ok(filed) => fits(filed, asked),
        Err(()) => false,
    }
}

const INT_WIDTHS: [IntWidth; 6] = [IntWidth::Isize, IntWidth::I8, IntWidth::I16, IntWidth::I32, IntWidth::I64, IntWidth::I128];
const UINT_WIDTHS: [UintWidth; 6] = [UintWidth::Usize, UintWidth::U8, UintWidth::U16, UintWidth::U32, UintWidth::U64, UintWidth::U128];
const FLOAT_WIDTHS: [FloatWidth; 4] = [FloatWidth::F16, FloatWidth::F32, FloatWidth::F64, FloatWidth::F128];

/// The row shapes a question at the checker's `shape` reads: one, but every width for
/// `{integer}` and `{float}`, and [`SelfShape::PLACEHOLDER`] (the blanket and unread buckets
/// alone) for a shape no impl is filed at (a fn item, an opaque type, a parameter). Refused by
/// name where the shape has no row shape: a nominal type whose library key the key map and the
/// records do not give, or a shape blaze-surface refuses. Never an empty answer in its place:
/// a question that reads no bucket answers "no impl", which is not what is known (D193 point 5).
pub(super) fn asked_shapes_with_lib(
    shape: Shape,
    lib: &dyn Fn(ItemKey) -> Option<LibKey>,
    alloc: Alloc<'static>,
) -> Result<Covariant<'static, CapVec<SelfShape>>, ImplQuestionError> {
    let mut out = Covariant::new(CapVec::new(), alloc);
    let mut put = |s: Shape| -> Result<(), ImplQuestionError> {
        let written = self_shape(s, lib).map_err(|why| match why {
            Unwritten::Lib(key) => ImplQuestionError::NoLibraryKey { of: "the nominal type an impl question is about", key },
            Unwritten::Shape => ImplQuestionError::AskedShape { shape: s },
            Unwritten::Refused(error) => ImplQuestionError::AskedShapeRefused { shape: s, error },
        })?;
        with alloc = alloc { out.push(written); }
        Ok(())
    };
    match classify_shape_head(&shape) {
        ShapeHead::AnyInt => {
            for prim in PrimShape::ALL_INTS {
                put(prim.checker_shape())?;
            }
            for w in arbitrary_widths() {
                put(Shape::Int(IntTy::Bits(w)))?;
                put(Shape::Uint(UintTy::Bits(w)))?;
            }
        }
        ShapeHead::AnyFloat => {
            for prim in PrimShape::ALL_FLOATS {
                put(prim.checker_shape())?;
            }
        }
        ShapeHead::Placeholder => with alloc = alloc { out.push(SelfShape::PLACEHOLDER); },
        ShapeHead::Primitive(_)
        | ShapeHead::Never
        | ShapeHead::Tuple(_)
        | ShapeHead::Ref(_)
        | ShapeHead::Ptr(_)
        | ShapeHead::Array
        | ShapeHead::Slice
        | ShapeHead::Def(_)
        | ShapeHead::TableOnly(_) => put(shape)?,
    }
    Ok(out)
}

fn asked_shapes<'n, S: NamesSource<'n>>(names: S, keys: &Keys, shape: Shape, alloc: Alloc<'static>) -> Result<Covariant<'static, CapVec<SelfShape>>, ImplQuestionError> {
    asked_shapes_with_lib(shape, &|k| keys.library_in(names, k), alloc)
}

/// What a reader could not have of a crate's impl tables.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoTables {
    pub krate: CrateItemKey,
    pub record: RecordKind,
    /// Present when the source supplied an invalid frame for this record.
    pub frame: Option<ShelfError>,
}

impl fmt::Display for NoTables {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(error) = self.frame {
            return error.fmt(f);
        }
        write!(f, "no {} of the crate {:x} is held: its impl tables were not written", self.record, self.krate)
    }
}

/// Why a question could not be filed from the impl tables: a fault of the TABLES (or of the
/// crate list they are asked over), so every question that reads them meets it; a run stops
/// on it (blaze-ladder scope.rs `CheckFail::scope`). A fault of one question is an
/// [`ImplQuestionError`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TablesReadError {
    Lookup(ImplLookupError<NoTables>),
    /// A row at a shape the writer never writes.
    Shape { impl_: LibKey, shape: SelfShape },
    /// A row of a crate the question did not ask.
    Crate { impl_: LibKey },
    /// A crate the question's home admits has no key in the source, so its tables cannot be
    /// asked: its impls are unknown, never none (D193 point 5). Over the records the key is
    /// the crate list's, so this is a crate index past the list: the engine's fault.
    NoCrateKey { krate: usize },
}

impl fmt::Display for TablesReadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TablesReadError::Lookup(error) => write!(f, "an impl table lookup: {error}"),
            TablesReadError::Shape { impl_, shape } => write!(f, "the impl table row of {impl_:x} is at {shape:?}, which no table writer writes"),
            TablesReadError::Crate { impl_ } => write!(f, "the impl table row of {impl_:x} is of no crate the question asked"),
            TablesReadError::NoCrateKey { krate } => write!(f, "crate {krate} may hold impls of the question, and the source names no key for it, so its impl tables cannot be asked"),
        }
    }
}

impl std::error::Error for TablesReadError {}

/// Why ONE impl question could not be asked, of the impl tables or of the bucket index: a fault
/// of that question's trait or self type, never of the tables, which answer every other
/// question. The body that asked it is refused by name (`CheckFail::ImplQuestion`: that test's
/// NOT RUN), never answered "no impl" (D193 point 5).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ImplQuestionError {
    /// The question names `key` (`of` says what it is), and the key map and the records give
    /// no library key for it, so no bucket of it can be asked.
    NoLibraryKey { of: &'static str, key: ItemKey },
    /// The question's shape has no row shape ([`self_shape`]).
    AskedShape { shape: Shape },
    /// blaze-surface refused the question's shape as a row shape.
    AskedShapeRefused { shape: Shape, error: surface::ShapeError },
}

impl fmt::Display for ImplQuestionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ImplQuestionError::NoLibraryKey { of, key } => write!(f, "{of} ({:x}) has no library key in the key map or the records, so no impl of it can be asked for", key.0),
            ImplQuestionError::AskedShape { shape } => write!(f, "an impl question at {shape:?}, a shape no impl table row is written at"),
            ImplQuestionError::AskedShapeRefused { shape, error } => write!(f, "an impl question at {shape:?}, which is no impl table row shape: {error}"),
        }
    }
}

impl std::error::Error for ImplQuestionError {}

/// Why a question's impls could not be filed ([`BucketSource::admit`]): the tables' fault or the
/// question's, kept apart so a run can tell the suite's stop from one test's NOT RUN.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AdmitError {
    Tables(TablesReadError),
    Question(ImplQuestionError),
}

impl From<TablesReadError> for AdmitError {
    fn from(error: TablesReadError) -> AdmitError {
        AdmitError::Tables(error)
    }
}

impl From<ImplQuestionError> for AdmitError {
    fn from(error: ImplQuestionError) -> AdmitError {
        AdmitError::Question(error)
    }
}

impl fmt::Display for AdmitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AdmitError::Tables(error) => write!(f, "{error}"),
            AdmitError::Question(error) => write!(f, "{error}"),
        }
    }
}

impl std::error::Error for AdmitError {}

/// Builds a 256-way first-byte prefix offset table over a sorted slice of uniform hash keys
/// (`ContentId` / `CrateItemKey`), narrowing lookups to ~`len / 256` entries in one L1 load with
/// zero heap allocation.
fn prefix_index(len: usize, first_byte: impl Fn(usize) -> u8) -> [u32; 257] {
    let mut offsets = [0u32; 257];
    let mut i = 0usize;
    for b in 0..=255usize {
        if let Some(slot) = offsets.get_mut(b) {
            *slot = u32::try_from(i).unwrap_or(u32::MAX);
        }
        while i < len && usize::from(first_byte(i)) <= b {
            i += 1;
        }
    }
    if let Some(end) = offsets.get_mut(256) {
        *end = u32::try_from(len).unwrap_or(u32::MAX);
    }
    offsets
}

fn prefix_range(prefix: &[u32; 257], byte: u8, len: usize) -> core::ops::Range<usize> {
    let b = usize::from(byte);
    let lo = prefix.get(b).and_then(|&v| usize::try_from(v).ok()).unwrap_or(0).min(len);
    let hi = prefix.get(b + 1).and_then(|&v| usize::try_from(v).ok()).unwrap_or(len).min(len);
    lo..hi.max(lo)
}

type ShelfAlloc = Global;

/// Every crate's impl tables of one request, made ONCE by the Heads stage's tasks and read in
/// place by every body on every worker (end-state.md D157): each record's bytes held in
/// `Global`, because a task's `Alloc` is not `Sync`; immutable once the stage has put them, so
/// `Sync` by its fields. A reader reads it through a [`TableSet::lent`], which notes its reads.
pub struct ImplShelf {
    /// All framed payloads, with each payload starting on a 16-byte boundary.
    slab: std::vec::Vec<FramedBlock, ShelfAlloc>,
    /// Sorted by crate key, one each.
    tables: std::vec::Vec<Shelved, ShelfAlloc>,
    /// 256-way first-byte index into `tables` by `krate.0.0[0]`.
    prefix: [u32; 257],
}

/// One crate's span in the workspace slab and its pre-validated section offsets. The framed
/// bucket IDs and their offset/length columns provide the second level of the index.
struct Shelved {
    krate: CrateItemKey,
    start: usize,
    len: usize,
    layout: PageLayout,
    digest: OnceLock<ContentId>,
    filter: Validation,
    directory: Validation,
    buckets: Vec<Validation, ShelfAlloc>,
}

/// Only offsets survive a slab move. For mapped pages the source pins the
/// identical range, so every worker can also share this descriptor and digest.
struct PageDescriptor {
    digest: OnceLock<ContentId>,
    layout: PageLayout,
}

struct PageLayout {
    dir_off: usize,
    dir_len: usize,
    no_impls_off: usize,
    no_impls_len: usize,
    toc: BucketToc,
}

impl PageLayout {
    fn new(view: &FramedView<'_>) -> Self {
        Self {
            dir_off: view.dir_off,
            dir_len: view.dir_len,
            no_impls_off: view.no_impls_off,
            no_impls_len: view.no_impls_len,
            toc: view.toc,
        }
    }

    fn directory<'a>(&self, bytes: &'a [u8]) -> &'a [u8] {
        bytes.get(self.dir_off..self.dir_off + self.dir_len).unwrap_or_default()
    }

    fn no_impls_of<'a>(&self, bytes: &'a [u8]) -> &'a [u8] {
        bytes.get(self.no_impls_off..self.no_impls_off + self.no_impls_len).unwrap_or_default()
    }

    fn digest(&self, bytes: &[u8]) -> ContentId {
        tables_digest(self.directory(bytes), self.no_impls_of(bytes))
    }

    fn open(krate: CrateItemKey, bytes: &[u8], missing: NoTables) -> Result<Self, NoTables> {
        let view = FramedView::open_header(krate, bytes).map_err(|error| NoTables { frame: Some(error), ..missing })?;
        Ok(Self::new(&view))
    }
}

// Each slot is private to one fixed record range and one root/schema. Keep failures
// out of line so valid shelves pay no FormatError-sized cost per bucket.
type Validation = OnceLock<Result<(), Box<blaze_format::FormatError, ShelfAlloc>>>;

/// [`ImplShelf::new`]'s choices: none yet (rule 83).
pub struct ImplShelfOpts {}

const WIDEN_REPLY_MAGIC: [u8; 7] = *b"BLZWID1";

impl ImplShelf {
    /// Bucket selector representing a crate's whole `ImplBucket` record (`Cell([0; 16])`,
    /// matching `blaze-cli`'s `WHOLE` cell). Covers every trait, bucket, and unread cell of
    /// that crate's impl tables (Rule 21).
    pub const WHOLE_BUCKET: [u8; 16] = [0; 16];

    /// Sentinel `TableRead::Impls { krate: [0; 16], bucket: ImplShelf::WIDEN_PROBE }` queried
    /// once per stretch by [`BucketIndex::flush_bulk_tables_cache_reads`] to discover whether the
    /// active [`ReadKeyer`] enables adaptive per-crate `ImplBucket` widening and what its
    /// `(impl_kind, foreign_limit, own_limit)` thresholds are (Rule 30: one shared protocol).
    pub const WIDEN_PROBE: [u8; 16] = *b"impl widen cap v";

    /// Encodes `(impl_kind, foreign_limit, own_limit)` into a [`PlacedCell`] reply for
    /// [`Self::WIDEN_PROBE`] (`kind == 0`, `subject == [0; 32]`).
    #[inline]
    pub const fn encode_widen_limits(impl_kind: u8, foreign_limit: u32, own_limit: u32) -> PlacedCell {
        let [m0, m1, m2, m3, m4, m5, m6] = WIDEN_REPLY_MAGIC;
        let [f0, f1, f2, f3] = foreign_limit.to_le_bytes();
        let [o0, o1, o2, o3] = own_limit.to_le_bytes();
        PlacedCell {
            kind: 0,
            subject: [0; 32],
            cell: [m0, m1, m2, m3, m4, m5, m6, impl_kind, f0, f1, f2, f3, o0, o1, o2, o3],
        }
    }

    /// Decodes `(impl_kind, foreign_limit, own_limit)` from a [`Self::WIDEN_PROBE`] reply.
    /// Returns `None` when the keyer does not support widening (or disabled it via `fine_buckets`).
    #[inline]
    pub fn decode_widen_limits(placed: PlacedCell) -> Option<(u8, u32, u32)> {
        let [m0, m1, m2, m3, m4, m5, m6, impl_kind, f0, f1, f2, f3, o0, o1, o2, o3] = placed.cell;
        if placed.kind != 0 || placed.subject != [0; 32] || [m0, m1, m2, m3, m4, m5, m6] != WIDEN_REPLY_MAGIC {
            return None;
        }
        let foreign = u32::from_le_bytes([f0, f1, f2, f3]);
        let own = u32::from_le_bytes([o0, o1, o2, o3]);
        Some((impl_kind, foreign, own))
    }
}

/// The shelf refused a crate. The legacy `put` result only carries its key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShelvedTwice {
    pub krate: CrateItemKey,
}

impl fmt::Display for ShelvedTwice {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "crate {:x}'s impl tables were already on the shelf or could not be framed (front2 buckets/records.rs `ImplShelf::put`)", self.krate.0)
    }
}

impl std::error::Error for ShelvedTwice {}

/// Why a crate's framed tables ([`framed`]) were not put on a shelf.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShelfError {
    Twice(ShelvedTwice),
    /// The bytes are not [`framed`]'s form: cut short, not its magic, or padding that is not
    /// zeros, at byte `at`.
    Malformed { krate: CrateItemKey, at: usize },
    /// The form, but at an address not aligned to [`FRAMED_ALIGN`]: its parts cannot be read in
    /// place ([`check_framed`]; a store payload is aligned, blaze-drive record.rs
    /// `PAYLOAD_ALIGN`).
    Unaligned { krate: CrateItemKey },
}

impl fmt::Display for ShelfError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ShelfError::Twice(twice) => write!(f, "crate {:x}'s impl tables were put on the request's shelf twice (front2 buckets/records.rs `ImplShelf::put`)", twice.krate.0),
            ShelfError::Malformed { krate, at } => write!(f, "crate {:x}'s framed impl tables are malformed at byte {at} (front2 buckets/records.rs `framed`)", krate.0),
            ShelfError::Unaligned { krate } => write!(
                f,
                "crate {:x}'s framed impl tables are not at an address aligned to {FRAMED_ALIGN} bytes, so their records cannot be read in place (front2 buckets/records.rs `check_framed`)",
                krate.0
            ),
        }
    }
}

impl std::error::Error for ShelfError {}

/// Where a reader ([`TableSet::paged`]) finds a crate its shelf does not hold: the [`framed`]
/// payload of that crate's Heads record, read on the first ask (the ready edit, D187: only the
/// crates a body probes are read, never every crate before the bodies run). `None` means the
/// crate has no tables (its task failed, or it has no row), and the same ask answers the same
/// again. Bytes that are not [`framed`]'s form are the source's to refuse ([`check_framed`])
/// before it hands them on. A reader also reports invalid headers through [`NoTables::frame`].
pub trait ShelfSource: Sync {
    fn framed(&self, krate: CrateItemKey) -> Option<&[u8]>;

    /// Shared readers can pin a single source for the duration of a body phase.
    fn shared_pages(&self) -> Option<&SharedPages<'_>> {
        None
    }
}

type PageChecks = blaze_hash::Map<(usize, usize, u8), (), blaze_hash::FixedState, ShelfAlloc>;
type PageLayouts = blaze_hash::Map<(usize, usize), usize, blaze_hash::FixedState, ShelfAlloc>;

/// The source borrow pins all of its immutable ranges until the last reader is done.
/// Checks never cross a source or phase boundary, even if an address is recycled.
pub struct SharedPages<'a> {
    source: &'a dyn ShelfSource,
    checks: [blaze_core::lock::Lock<PageChecks>; 32],
    layouts: blaze_core::lock::Lock<PageLayouts>,
    descriptors: blaze_own::SharedSegs<PageDescriptor, ShelfAlloc>,
}

impl<'a> SharedPages<'a> {
    /// Admit independent mapped payloads at their own granularity. The
    /// source's bzimpl3 frame contains only buckets, never file or solver
    /// state. Returned views borrow the caller's page for its entire lifetime.
    pub fn open_zir(bytes: &'a [u8]) -> Result<blaze_zir::ZirFlatView<'a>, blaze_zir::ZirRecordError> {
        blaze_zir::ZirFlatView::from_bytes(bytes)
    }

    pub fn open_pool(bytes: &'a [u8]) -> Result<blaze_ty::InternPoolView<'a>, blaze_ty::PoolSnapshotError> {
        blaze_ty::InternPoolView::open_verified(bytes)
    }

    pub fn open_impl_index(bytes: &'a [u8]) -> Result<blaze_ty::TraitImplIndexView<'a>, blaze_ty::ImplIndexError> {
        blaze_ty::TraitImplIndexView::open_verified(bytes)
    }

    /// Keep the result for repeated lookups on this immutable page.
    pub fn open_buckets(krate: CrateItemKey, bytes: &'a [u8]) -> Result<FramedView<'a>, ShelfError> {
        let view = FramedView::open_header_unaligned(krate, bytes)?;
        view.check_full()?;
        if bytes.as_ptr().align_offset(FRAMED_ALIGN) != 0 {
            return Err(ShelfError::Unaligned { krate });
        }
        Ok(view)
    }

    pub fn new(source: &'a dyn ShelfSource) -> Self {
        Self {
            source,
            descriptors: blaze_own::SharedSegs::new_in(Global),
            layouts: blaze_core::lock::Lock::new("paged impl layouts", blaze_hash::Map::new(
                blaze_hash::MapOpts { hasher: blaze_hash::FixedState, alloc: Global, capacity: None },
            )),
            checks: core::array::from_fn(|_| blaze_core::lock::Lock::new("paged impl validation", blaze_hash::Map::new(
                blaze_hash::MapOpts { hasher: blaze_hash::FixedState, alloc: Global, capacity: None },
            ))),
        }
    }

    fn pinned(&self, krate: CrateItemKey) -> Option<&'a [u8]> {
        self.source.framed(krate)
    }

    fn open(&self, krate: CrateItemKey, missing: NoTables) -> Result<OpenedPage<'_>, NoTables> {
        let bytes = self.pinned(krate).ok_or(missing)?;
        // This address identifies an immutable range only inside its owner.
        // Neither the digest nor the iteration order depends on it. Do not
        // hold the map lock while asking the source or hashing the page.
        let range = (bytes.as_ptr().addr(), bytes.len());
        let mut layouts = self.layouts.lock();
        // The header has no crate field. Keep only offsets and the digest,
        // never a crate-specific diagnosis or a caller's crate key.
        let index = match layouts.get(&range) {
            Some(&index) => index,
            None => {
                let layout = PageLayout::open(krate, bytes, missing)?;
                let descriptor = PageDescriptor { layout, digest: OnceLock::new() };
                let index = self.descriptors.appender().ok_or(missing)?.push(descriptor);
                layouts.insert(range, index);
                index
            }
        };
        let layout = self.descriptors.get(index).ok_or(missing)?;
        Ok(OpenedPage { bytes, layout: LayoutOwner::Shared(layout) })
    }
}

impl ShelfSource for SharedPages<'_> {
    fn framed(&self, krate: CrateItemKey) -> Option<&[u8]> {
        self.pinned(krate)
    }

    fn shared_pages(&self) -> Option<&SharedPages<'_>> {
        Some(self)
    }
}

/// `bytes` read as `bzimpl3`'s form, refused where they are not, all in one pass, and refused
/// at an address its parts cannot be read in place at ([`ShelfError::Unaligned`]). A
/// [`ShelfSource`] calls it before handing bytes on.
pub fn check_framed(krate: CrateItemKey, bytes: &[u8]) -> Result<(), ShelfError> {
    SharedPages::open_buckets(krate, bytes).map(|_| ())
}

/// Where each part of `bzimpl3`'s form starts: a multiple of this from the payload's first
/// byte. A part is a blaze-format record, read in place only at an address aligned to 16
/// (blaze-format-core `header`, `ALIGN`); the store hands a record's payload at an address
/// aligned to `PAYLOAD_ALIGN` (blaze-drive record.rs), so a part of it is aligned too.
const FRAMED_ALIGN: usize = drive::record::PAYLOAD_ALIGN;

/// Fixed `bzimpl3` header length (64 bytes, 16-byte aligned).
const FRAMED_HEADER_LEN: usize = 64;
/// Byte offset of the 256-way `prefix: [u32; 257]` table (starts right after the 64-byte header).
const FRAMED_PREFIX_OFF: usize = FRAMED_HEADER_LEN;
/// Byte length of `prefix: [u32; 257]` (1028 bytes) padded to 16 bytes (1040 bytes).
const FRAMED_PREFIX_BYTES: usize = 257 * 4;
const FRAMED_PREFIX_PADDED: usize = 1040;
/// Byte offset where `buckets_toc` begins (`64 + 1040 = 1104`, 16-byte aligned).
const FRAMED_TOC_OFF: usize = FRAMED_PREFIX_OFF + FRAMED_PREFIX_PADDED;

const _: () = assert!(FRAMED_ALIGN == 16, "bzimpl3 layout assumes 16-byte alignment");
const _: () = assert!(FRAMED_HEADER_LEN % FRAMED_ALIGN == 0, "bzimpl3 header aligned to 16");
const _: () = assert!(FRAMED_PREFIX_PADDED == 1040 && FRAMED_PREFIX_PADDED % FRAMED_ALIGN == 0, "bzimpl3 prefix aligned to 16");
const _: () = assert!(FRAMED_TOC_OFF % FRAMED_ALIGN == 0, "bzimpl3 toc aligned to 16");

/// The first bytes of `bzimpl3`'s form, one aligned word. Form 3 replaces `bzimpl2` with a
/// zero-scan 16B-aligned SoA layout (header + 256-way prefix + sorted `buckets_toc` + sorted
/// `row_index` + aligned payloads) for O(1) header open and O(delta) incremental rebuilds.
const FRAMED_MAGIC: &[u8; FRAMED_ALIGN] = b"bzimpl3\0\0\0\0\0\0\0\0\0";

#[inline]
fn read_u32_le(bytes: &[u8], at: usize) -> u32 {
    // Header and column extents are validated before reading. A short
    // field cannot designate a valid aligned section or prefix.
    match bytes.get(at..) {
        Some(&[a, b, c, d, ..]) => u32::from_le_bytes([a, b, c, d]),
        Some(_) | None => u32::MAX,
    }
}

#[inline]
fn all_zeros(bytes: &[u8], start: usize, end: usize) -> bool {
    bytes.get(start..end).is_some_and(|s| s.iter().all(|&b| b == 0))
}

/// Relative locations survive slab moves. The paged and slab readers use
/// exactly the same prefix and range lookup, including checked end arithmetic.
#[derive(Clone, Copy, Debug)]
struct BucketToc {
    count: usize,
    offsets: usize,
    lengths: usize,
}

impl BucketToc {
    fn ids(self, bytes: &[u8]) -> Option<&[[u8; 32]]> {
        blaze_own::pod::cast_slice(bytes.get(FRAMED_TOC_OFF..self.offsets)?).ok()
    }

    fn lookup(self, bytes: &[u8], id: ContentId) -> Option<(usize, &[u8])> {
        let lead = usize::from(*id.0.first()?);
        let lo = usize::try_from(read_u32_le(bytes, FRAMED_PREFIX_OFF + lead * 4)).ok()?;
        let hi = usize::try_from(read_u32_le(bytes, FRAMED_PREFIX_OFF + (lead + 1) * 4)).ok()?;
        let idx = lo + self.ids(bytes)?.get(lo..hi)?.binary_search(&id.0).ok()?;
        let off = usize::try_from(read_u32_le(bytes, self.offsets + idx * 4)).ok()?;
        let len = usize::try_from(read_u32_le(bytes, self.lengths + idx * 4)).ok()?;
        Some((idx, bytes.get(off..off.checked_add(len)?)?))
    }
}

/// Zero-copy, O(1)-open view over a 16-byte-aligned `bzimpl3` framed impl tables payload.
#[derive(Clone, Copy, Debug)]
pub struct FramedView<'a> {
    krate: CrateItemKey,
    bytes: &'a [u8],
    dir_off: usize,
    dir_len: usize,
    no_impls_off: usize,
    no_impls_len: usize,
    toc: BucketToc,
    keys: ZeroCopySlice<'a, [u8; 32]>,
    digests: ZeroCopySlice<'a, [u8; 32]>,
    hashes: ZeroCopySlice<'a, [u8; 16]>,
    modules: ZeroCopySlice<'a, [u8; 32]>,
}

impl<'a> FramedView<'a> {
    /// Opens a `bzimpl3` payload in O(1) with zero allocation, checking magic, alignment, header
    /// offsets, and section bounds without scanning bucket payloads.
    pub fn open_header(krate: CrateItemKey, bytes: &'a [u8]) -> Result<FramedView<'a>, ShelfError> {
        let view = Self::open_header_unaligned(krate, bytes)?;
        if bytes.as_ptr().align_offset(FRAMED_ALIGN) != 0 {
            return Err(ShelfError::Unaligned { krate });
        }
        Ok(view)
    }

    fn open_header_unaligned(krate: CrateItemKey, bytes: &'a [u8]) -> Result<FramedView<'a>, ShelfError> {
        if !bytes.starts_with(FRAMED_MAGIC) {
            return Err(ShelfError::Malformed { krate, at: 0 });
        }
        if bytes.len() < FRAMED_TOC_OFF {
            return Err(ShelfError::Malformed { krate, at: bytes.len() });
        }
        let field = |at| usize::try_from(read_u32_le(bytes, at)).map_err(|_| ShelfError::Malformed { krate, at });
        let dir_off = field(16)?;
        let dir_len = field(20)?;
        let no_impls_off = field(24)?;
        let no_impls_len = field(28)?;
        let bucket_count = field(32)?;
        let buckets_toc_off = field(36)?;
        let row_count = field(40)?;
        let row_index_off = field(44)?;
        let payloads_off = field(48)?;
        let total_len = field(52)?;
        if !all_zeros(bytes, 56, FRAMED_HEADER_LEN) {
            return Err(ShelfError::Malformed { krate, at: 56 });
        }
        if total_len != bytes.len() {
            return Err(ShelfError::Malformed { krate, at: 52 });
        }
        if !all_zeros(bytes, FRAMED_PREFIX_OFF + FRAMED_PREFIX_BYTES, FRAMED_TOC_OFF) {
            return Err(ShelfError::Malformed { krate, at: FRAMED_PREFIX_OFF + FRAMED_PREFIX_BYTES });
        }
        if buckets_toc_off != FRAMED_TOC_OFF {
            return Err(ShelfError::Malformed { krate, at: 36 });
        }
        let ids_len = bucket_count.checked_mul(32).ok_or(ShelfError::Malformed { krate, at: 32 })?;
        let u32_arr_len = bucket_count.checked_mul(4).ok_or(ShelfError::Malformed { krate, at: 32 })?;
        let u32_arr_padded = align_up(u32_arr_len, FRAMED_ALIGN)
            .map_err(|_| ShelfError::Malformed { krate, at: 32 })?;
        let ids_off = buckets_toc_off;
        let offsets_off = ids_off.checked_add(ids_len).ok_or(ShelfError::Malformed { krate, at: 32 })?;
        let lens_off = offsets_off.checked_add(u32_arr_padded).ok_or(ShelfError::Malformed { krate, at: 32 })?;
        let expected_row_index_off = lens_off.checked_add(u32_arr_padded).ok_or(ShelfError::Malformed { krate, at: 32 })?;
        if row_index_off != expected_row_index_off || row_index_off > bytes.len() {
            return Err(ShelfError::Malformed { krate, at: 44 });
        }
        if !all_zeros(bytes, offsets_off + u32_arr_len, lens_off) {
            return Err(ShelfError::Malformed { krate, at: offsets_off + u32_arr_len });
        }
        if !all_zeros(bytes, lens_off + u32_arr_len, expected_row_index_off) {
            return Err(ShelfError::Malformed { krate, at: lens_off + u32_arr_len });
        }

        let r32 = row_count.checked_mul(32).ok_or(ShelfError::Malformed { krate, at: 40 })?;
        let r16 = row_count.checked_mul(16).ok_or(ShelfError::Malformed { krate, at: 40 })?;
        let row_keys_off = row_index_off;
        let row_digests_off = row_keys_off.checked_add(r32).ok_or(ShelfError::Malformed { krate, at: 40 })?;
        let row_buckets_off = row_digests_off.checked_add(r32).ok_or(ShelfError::Malformed { krate, at: 40 })?;
        let row_modules_off = row_buckets_off.checked_add(r16).ok_or(ShelfError::Malformed { krate, at: 40 })?;
        let expected_payloads_off = row_modules_off.checked_add(r32).ok_or(ShelfError::Malformed { krate, at: 40 })?;
        if payloads_off != expected_payloads_off || payloads_off > bytes.len() {
            return Err(ShelfError::Malformed { krate, at: 48 });
        }

        if dir_off != payloads_off {
            return Err(ShelfError::Malformed { krate, at: 16 });
        }
        if dir_len < blaze_format::HEADER_LEN {
            return Err(ShelfError::Malformed { krate, at: 20 });
        }
        let dir_end = dir_off.checked_add(dir_len).filter(|&e| e <= bytes.len()).ok_or(ShelfError::Malformed { krate, at: 20 })?;
        let dir_padded_end = align_up(dir_end, FRAMED_ALIGN).map_err(|_| ShelfError::Malformed { krate, at: dir_end })?;
        if dir_padded_end > bytes.len() || !all_zeros(bytes, dir_end, dir_padded_end) {
            return Err(ShelfError::Malformed { krate, at: dir_end });
        }
        if no_impls_off != dir_padded_end {
            return Err(ShelfError::Malformed { krate, at: 24 });
        }
        if no_impls_len < blaze_format::HEADER_LEN {
            return Err(ShelfError::Malformed { krate, at: 28 });
        }
        let no_end = no_impls_off.checked_add(no_impls_len).filter(|&e| e <= bytes.len()).ok_or(ShelfError::Malformed { krate, at: 28 })?;
        let no_padded_end = align_up(no_end, FRAMED_ALIGN).map_err(|_| ShelfError::Malformed { krate, at: no_end })?;
        if no_padded_end > bytes.len() || !all_zeros(bytes, no_end, no_padded_end) {
            return Err(ShelfError::Malformed { krate, at: no_end });
        }

        Ok(FramedView {
            krate,
            bytes,
            dir_off,
            dir_len,
            no_impls_off,
            no_impls_len,
            toc: BucketToc { count: bucket_count, offsets: offsets_off, lengths: lens_off },
            keys: ZeroCopySlice::from_bytes(bytes, row_keys_off, row_count)
                .map_err(|_| ShelfError::Malformed { krate, at: row_keys_off })?,
            digests: ZeroCopySlice::from_bytes(bytes, row_digests_off, row_count)
                .map_err(|_| ShelfError::Malformed { krate, at: row_digests_off })?,
            hashes: ZeroCopySlice::from_bytes(bytes, row_buckets_off, row_count)
                .map_err(|_| ShelfError::Malformed { krate, at: row_buckets_off })?,
            modules: ZeroCopySlice::from_bytes(bytes, row_modules_off, row_count)
                .map_err(|_| ShelfError::Malformed { krate, at: row_modules_off })?,
        })
    }

    /// Full structural check of prefix table, sorted `buckets_toc`, contiguous aligned bucket
    /// payloads with zero padding, and sorted `row_index`.
    pub fn check_full(&self) -> Result<(), ShelfError> {
        let krate = self.krate;
        let bytes = self.bytes;
        let field = |at| usize::try_from(read_u32_le(bytes, at)).map_err(|_| ShelfError::Malformed { krate, at });
        let mut prev_p = 0usize;
        for slot in 0..=256usize {
            let p = field(FRAMED_PREFIX_OFF + slot * 4)?;
            if slot == 0 && p != 0 {
                return Err(ShelfError::Malformed { krate, at: FRAMED_PREFIX_OFF });
            }
            if p < prev_p || p > self.toc.count {
                return Err(ShelfError::Malformed { krate, at: FRAMED_PREFIX_OFF + slot * 4 });
            }
            prev_p = p;
        }
        if prev_p != self.toc.count {
            return Err(ShelfError::Malformed { krate, at: FRAMED_PREFIX_OFF + 256 * 4 });
        }
        let ids = self.toc.ids(bytes).ok_or(ShelfError::Malformed { krate, at: FRAMED_TOC_OFF })?;
        let no_end = self.no_impls_off.checked_add(self.no_impls_len).ok_or(ShelfError::Malformed { krate, at: 28 })?;
        let mut cursor = align_up(no_end, FRAMED_ALIGN).map_err(|_| ShelfError::Malformed { krate, at: no_end })?;
        let mut previous = None;
        for (i, id) in ids.iter().enumerate() {
            if previous.is_some_and(|prev| prev >= id) {
                return Err(ShelfError::Malformed { krate, at: FRAMED_TOC_OFF + i * 32 });
            }
            previous = Some(id);
            let &[first, ..] = id;
            let lead = usize::from(first);
            let lo = field(FRAMED_PREFIX_OFF + lead * 4)?;
            let hi = field(FRAMED_PREFIX_OFF + (lead + 1) * 4)?;
            if i < lo || i >= hi {
                return Err(ShelfError::Malformed { krate, at: FRAMED_PREFIX_OFF + lead * 4 });
            }
            let off = field(self.toc.offsets + i * 4)?;
            let len = field(self.toc.lengths + i * 4)?;
            if off != cursor {
                return Err(ShelfError::Malformed { krate, at: self.toc.offsets + i * 4 });
            }
            if len < blaze_format::HEADER_LEN {
                return Err(ShelfError::Malformed { krate, at: self.toc.lengths + i * 4 });
            }
            let end = off.checked_add(len).filter(|&e| e <= bytes.len()).ok_or(ShelfError::Malformed { krate, at: self.toc.lengths + i * 4 })?;
            let padded = align_up(end, FRAMED_ALIGN).map_err(|_| ShelfError::Malformed { krate, at: end })?;
            if padded > bytes.len() || !all_zeros(bytes, end, padded) {
                return Err(ShelfError::Malformed { krate, at: end });
            }
            cursor = padded;
        }
        if cursor != bytes.len() {
            return Err(ShelfError::Malformed { krate, at: cursor });
        }
        let row_start = field(44)?;
        ZeroCopyTable::new(self.keys, self.digests).map_err(|_| {
            // Preserve the offending byte offset in the existing shelf diagnostic.
            let keys = self.keys.as_bytes().chunks_exact(32);
            let row = keys.clone().zip(keys.skip(1)).position(|(a, b)| a >= b).map_or(0, |i| i + 1);
            ShelfError::Malformed { krate, at: row_start + row * 32 }
        })?;
        Ok(())
    }

    pub fn krate(&self) -> CrateItemKey {
        self.krate
    }

    pub fn directory(&self) -> &'a [u8] {
        self.bytes.get(self.dir_off..self.dir_off + self.dir_len).unwrap_or_default()
    }

    pub fn no_impls_of(&self) -> &'a [u8] {
        self.bytes.get(self.no_impls_off..self.no_impls_off + self.no_impls_len).unwrap_or_default()
    }

    pub fn bucket_count(&self) -> usize {
        self.toc.count
    }

    /// O(log(buckets / 256)) zero-alloc lookup of bucket payload bytes by ContentId.
    pub fn bucket(&self, id: ContentId) -> Option<&'a [u8]> {
        self.toc.lookup(self.bytes, id).map(|(_, bytes)| bytes)
    }

    pub fn row_count(&self) -> usize {
        self.keys.len()
    }

    /// Read only the requested row. All four columns borrow the same page.
    pub fn row_index_entry(&self, idx: usize) -> Option<(LibKey, ContentId, surface::BucketHash, LibKey)> {
        Some((
            LibKey(ContentId(self.keys.get(idx)?)),
            ContentId(self.digests.get(idx)?),
            surface::BucketHash(self.hashes.get(idx)?),
            LibKey(ContentId(self.modules.get(idx)?)),
        ))
    }

    pub fn find_row_index(&self, impl_key: LibKey) -> Option<(ContentId, surface::BucketHash, LibKey)> {
        let keys: &[[u8; 32]] = blaze_own::pod::cast_slice(self.keys.as_bytes()).ok()?;
        let idx = keys.binary_search(&impl_key.0.0).ok()?;
        let (_, d, b, m) = self.row_index_entry(idx)?;
        Some((d, b, m))
    }
}

/// Encodes `records` as a 16-byte-aligned `bzimpl3` payload with an empty `row_index`
/// (delegates to [`framed_with_rows`], Rule 30).
/// An unrepresentable frame yields empty bytes, rejected by every frame reader.
pub fn framed<A: core::alloc::Allocator>(records: &CrateImpls<'_>, alloc: A) -> std::vec::Vec<u8, A> {
    framed_with_rows(records, &[], alloc)
}

/// Encodes `records` and sorted `row_index` (`(impl_key, row_digest, bucket_hash, module)`) as a
/// single 16-byte-aligned zero-scan `bzimpl3` SoA payload.
fn framed_with_rows<A: core::alloc::Allocator>(
    records: &CrateImpls<'_>,
    row_index: &[(LibKey, ContentId, surface::BucketHash, LibKey)],
    alloc: A,
) -> std::vec::Vec<u8, A> {
    let mut out = std::vec::Vec::new_in(alloc);
    let encoded = blaze_mem::frame::task(blaze_mem::Tag::Infer, |frame| {
        let scratch = blaze_own::Erased::new(frame);
        let mut order = OwnedVec::with_capacity_in(records.buckets.len(), scratch.handle());
        order.extend_in(records.buckets.iter());
        order.sort_unstable_by_key(|bucket| bucket.id);

        let mut rows = OwnedVec::from_slice_in(row_index, scratch.handle());
        rows.sort_unstable_by_key(|&(k, ..)| k);
        dedup_sorted_by(&mut rows, |a, b| a.0 == b.0);

        let bucket_count = order.len();
        let row_count = rows.len();
        let prefix = prefix_index(bucket_count, |i| order.as_slice().get(i).and_then(|b| b.id.0.first()).copied().unwrap_or(0));

        // The public writer returns bytes directly. Reject unrepresentable
        // sections before reserving output or emitting a truncated offset.
        let field = |value: usize| u32::try_from(value).ok();
        let section_end = |base: usize, count: usize, width: usize| {
            let end = base.checked_add(count.checked_mul(width)?)?;
            align_up(end, FRAMED_ALIGN).ok()
        };
        let ids_end = section_end(FRAMED_TOC_OFF, bucket_count, 32)?;
        let u32_arr_padded = section_end(0, bucket_count, 4)?;
        let row_index_off = section_end(ids_end, 2, u32_arr_padded)?;
        let payloads_off = section_end(row_index_off, row_count, 32 + 32 + 16 + 32)?;

        let dir_off = payloads_off;
        let dir_len = records.directory.len();
        let no_impls_off = section_end(dir_off, dir_len, 1)?;
        let no_impls_len = records.no_impls_of.len();
        let mut cursor = section_end(no_impls_off, no_impls_len, 1)?;

        let mut offsets = OwnedVec::with_capacity_in(bucket_count, scratch.handle());
        let mut lens = OwnedVec::with_capacity_in(bucket_count, scratch.handle());
        for &bucket in order.iter() {
            let blen = bucket.bytes.len();
            offsets.push_in(field(cursor)?);
            lens.push_in(field(blen)?);
            cursor = section_end(cursor, blen, 1)?;
        }
        let total_len = cursor;
        let header = [
            field(dir_off)?, field(dir_len)?, field(no_impls_off)?, field(no_impls_len)?,
            field(bucket_count)?, field(FRAMED_TOC_OFF)?, field(row_count)?,
            field(row_index_off)?, field(payloads_off)?, field(total_len)?,
        ];
        out.try_reserve_exact(total_len).ok()?;

        // 1. Fixed 64-byte header.
        out.extend_from_slice(FRAMED_MAGIC);
        for w in header {
            out.extend_from_slice(&w.to_le_bytes());
        }
        out.resize(FRAMED_HEADER_LEN, 0);

        // 2. 256-way prefix table + pad to 16B.
        for &p in prefix.iter() {
            out.extend_from_slice(&p.to_le_bytes());
        }
        out.resize(FRAMED_TOC_OFF, 0);

        // 3. Sorted `buckets_toc` SoA: `ids`, aligned `offsets`, aligned `lens`.
        for &bucket in order.iter() {
            out.extend_from_slice(&bucket.id.0);
        }
        let off_start = out.len();
        for &off in offsets.iter() {
            out.extend_from_slice(&off.to_le_bytes());
        }
        out.resize(off_start + u32_arr_padded, 0);
        let len_start = out.len();
        for &len in lens.iter() {
            out.extend_from_slice(&len.to_le_bytes());
        }
        out.resize(len_start + u32_arr_padded, 0);
        if out.len() != row_index_off {
            return None;
        }

        // 4. Sorted `row_index` SoA: `impl_keys`, `row_digests`, `bucket_hashes`, `modules`.
        for &(k, ..) in rows.iter() {
            out.extend_from_slice(&k.0.0);
        }
        for &(_, d, ..) in rows.iter() {
            out.extend_from_slice(&d.0);
        }
        for &(_, _, b, _) in rows.iter() {
            out.extend_from_slice(&b.0);
        }
        for &(_, _, _, m) in rows.iter() {
            out.extend_from_slice(&m.0.0);
        }
        if out.len() != payloads_off {
            return None;
        }

        // 5. Aligned payloads: `directory`, `no_impls_of`, and buckets in sorted `id` order.
        out.extend_from_slice(&records.directory);
        out.resize(no_impls_off, 0);
        out.extend_from_slice(&records.no_impls_of);
        for (&bucket, &offset) in order.iter().zip(offsets.iter()) {
            out.resize(usize::try_from(offset).ok()?, 0);
            out.extend_from_slice(&bucket.bytes);
        }
        out.resize(total_len, 0);
        Some(())
    });
    if encoded.is_none() {
        out.clear();
    }
    out
}

impl ImplShelf {
    pub fn new(_opts: ImplShelfOpts) -> ImplShelf {
        ImplShelf { slab: Default::default(), tables: Default::default(), prefix: [0u32; 257] }
    }

    /// Holds crate `krate`'s three kinds of record, copied once into a single aligned `bzimpl3` slab.
    /// A duplicate or invalid frame is refused. Use [`Self::put_framed`] for the precise cause.
    pub fn put(&mut self, krate: CrateItemKey, records: &CrateImpls<'_>) -> Result<(), ShelvedTwice> {
        let res = blaze_mem::frame::task(blaze_mem::Tag::Infer, |frame| self.put_framed(krate, &framed(records, frame)));
        match res {
            Ok(()) => Ok(()),
            Err(ShelfError::Twice(twice)) => Err(twice),
            Err(ShelfError::Malformed { krate, .. } | ShelfError::Unaligned { krate }) => Err(ShelvedTwice { krate }),
        }
    }

    fn append_framed(&mut self, krate: CrateItemKey, bytes: &[u8]) -> Result<Shelved, ShelfError> {
        let view = FramedView::open_header_unaligned(krate, bytes)?;
        view.check_full()?;
        // Full validation ended on a framed boundary, including the final padding.
        let blocks = blaze_own::pod::cast_slice::<u8, [u8; FRAMED_ALIGN]>(bytes)
            .map_err(|_| ShelfError::Malformed { krate, at: bytes.len() - bytes.len() % FRAMED_ALIGN })?;
        let start = self.slab.len();
        if blocks.len() > self.slab.capacity() - start {
            // reserve may replace the allocation, including by growing it in place.
            // A typed proof cannot follow bytes through a reallocation.
            for table in &mut self.tables {
                table.filter = OnceLock::new();
                table.directory = OnceLock::new();
                for bucket in &mut table.buckets {
                    *bucket = OnceLock::new();
                }
            }
        }
        self.slab.extend(blocks.iter().copied().map(FramedBlock));
        Ok(Shelved {
            krate,
            start,
            len: bytes.len(),
            layout: PageLayout::new(&view),
            digest: OnceLock::new(),
            filter: OnceLock::new(),
            directory: OnceLock::new(),
            buckets: (0..view.toc.count).map(|_| OnceLock::new()).collect(),
        })
    }

    /// Holds crate `krate`'s records from their `bzimpl3` payload (the store's record of its
    /// Heads task), appended to the workspace's aligned slab. Refuses a duplicate crate with
    /// [`ShelfError::Twice`].
    pub fn put_framed(&mut self, krate: CrateItemKey, bytes: &[u8]) -> Result<(), ShelfError> {
        let at = match self.tables.binary_search_by_key(&krate, |t| t.krate) {
            Ok(_) => return Err(ShelfError::Twice(ShelvedTwice { krate })),
            Err(at) => at,
        };
        let entry = self.append_framed(krate, bytes)?;
        self.tables.insert(at, entry);
        self.prefix = prefix_index(self.tables.len(), |i| self.tables.get(i).and_then(|t| t.krate.0.0.first()).copied().unwrap_or(0));
        Ok(())
    }

    /// Holds or replaces crate `krate`'s `bzimpl3` payload on the shelf. Used by Heads wave
    /// re-entry so a crate whose `ImplBucket` task runs again after a head moved publishes its
    /// fresh tables in place instead of failing with [`ShelfError::Twice`] or retaining stale
    /// wave-0 tables.
    pub fn upsert_framed(&mut self, krate: CrateItemKey, bytes: &[u8]) -> Result<(), ShelfError> {
        let entry = self.append_framed(krate, bytes)?;
        match self.tables.binary_search_by_key(&krate, |t| t.krate) {
            Ok(at) => {
                *self.tables.get_mut(at).ok_or(ShelfError::Malformed { krate, at: 0 })? = entry;
            }
            Err(at) => {
                self.tables.insert(at, entry);
                self.prefix = prefix_index(self.tables.len(), |i| self.tables.get(i).and_then(|t| t.krate.0.0.first()).copied().unwrap_or(0));
            }
        }
        Ok(())
    }

    /// Returns the 16-byte-aligned `bzimpl3` payload bytes held for `krate`, if shelved.
    pub fn framed_bytes(&self, krate: CrateItemKey) -> Option<&[u8]> {
        self.of(krate, RecordKind::Directory).ok().map(ShelvedView::bytes)
    }

    /// Whether crate `krate`'s tables are on the shelf.
    pub fn holds(&self, krate: CrateItemKey) -> bool {
        let [lead, ..] = krate.0.0;
        let range = prefix_range(&self.prefix, lead, self.tables.len());
        self.tables.get(range).is_some_and(|slice| slice.binary_search_by_key(&krate, |t| t.krate).is_ok())
    }

    /// How many crates' tables it holds.
    pub fn len(&self) -> usize {
        self.tables.len()
    }

    pub fn is_empty(&self) -> bool {
        self.tables.is_empty()
    }

    fn of(&self, krate: CrateItemKey, record: RecordKind) -> Result<ShelvedView<'_>, NoTables> {
        let [lead, ..] = krate.0.0;
        let range = prefix_range(&self.prefix, lead, self.tables.len());
        let missing = NoTables { krate, record, frame: None };
        let slice = self.tables.get(range).ok_or(missing)?;
        let at = slice.binary_search_by_key(&krate, |t| t.krate).map_err(|_| missing)?;
        let table = slice.get(at).ok_or(missing)?;
        let end = table.start.checked_add(table.len / FRAMED_ALIGN).ok_or(missing)?;
        let blocks = self.slab.get(table.start..end).ok_or(missing)?;
        let bytes = framed_bytes_of(blocks);
        Ok(ShelvedView { table, bytes })
    }
}

struct ShelvedView<'a> {
    table: &'a Shelved,
    bytes: &'a [u8],
}

impl<'a> ShelvedView<'a> {
    fn content_id(&self) -> ContentId {
        *self.table.digest.get_or_init(|| self.table.layout.digest(self.bytes))
    }

    #[inline]
    fn bytes(self) -> &'a [u8] {
        self.bytes
    }

    #[inline]
    fn directory(&self) -> &'a [u8] {
        self.table.layout.directory(self.bytes)
    }

    #[inline]
    fn no_impls_of(&self) -> &'a [u8] {
        self.table.layout.no_impls_of(self.bytes)
    }

    fn bucket(self, bucket: ContentId) -> Option<&'a [u8]> {
        self.bucket_with_proof(bucket).map(|(bytes, _)| bytes)
    }

    fn bucket_with_proof(self, bucket: ContentId) -> Option<(&'a [u8], &'a Validation)> {
        let (idx, bytes) = self.table.layout.toc.lookup(self.bytes, bucket)?;
        Some((bytes, self.table.buckets.get(idx)?))
    }
}

/// Where a [`TableSet`]'s tables are.
enum Held<'a> {
    /// A rejected write invalidates this reader, including any cached answers.
    Refused(CrateItemKey),
    /// Its own, put one by one ([`TableSet::put`]): one reader's set (the fixtures' tests).
    Own {
        /// Sorted by crate key.
        tables: Covariant<'a, CapVec<ImplTables<'a>>>,
        /// Per table, its buckets' content ids with their places, sorted.
        ids: Covariant<'a, CapVec<(Covariant<'a, CapVec<(ContentId, usize)>>, OnceCell<ContentId>)>>,
    },
    /// A request's shelf, shared read-only by every reader ([`TableSet::lent`]).
    Lent(&'a ImplShelf),
    /// A request's shelf, and on a miss its source's framed tables, opened in place in O(1) on this
    /// reader's first ask of the crate and kept for its later asks ([`TableSet::paged`]).
    Paged { shelf: &'a ImplShelf, source: &'a dyn ShelfSource, opened: OpenPages<'a> },
}

// Keep only page descriptors. A sorted Vec would shift every previous
// descriptor on reverse-order probes.
type OpenPages<'a> = RefCell<blaze_own::BTreeMap<CrateItemKey, OpenedPage<'a>, Alloc<'a>>>;

struct OpenedPage<'a> {
    bytes: &'a [u8],
    layout: LayoutOwner<'a>,
}

// Readers may be reclaimed by resetting a worker frame without running Drop.
// SharedSegs pins shared layouts until the owning phase ends. A standalone
// reader keeps its own descriptor inline, with no heap owner to release.
enum LayoutOwner<'a> {
    Shared(&'a PageDescriptor),
    Local(PageLayout, OnceCell<ContentId>),
}

const _: () = assert!(!core::mem::needs_drop::<OpenedPage<'static>>());

impl OpenedPage<'_> {
    fn layout(&self) -> &PageLayout {
        match &self.layout {
            LayoutOwner::Shared(descriptor) => &descriptor.layout,
            LayoutOwner::Local(layout, _) => layout,
        }
    }

    fn content_id(&self) -> ContentId {
        let compute = || self.layout().digest(self.bytes);
        match &self.layout {
            LayoutOwner::Shared(descriptor) => *descriptor.digest.get_or_init(compute),
            LayoutOwner::Local(_, digest) => *digest.get_or_init(compute),
        }
    }
}

/// Group-shared, immutable, lock-free (`Send + Sync`) inverted index over all linked crates'
/// `NoImplsOf` records, built ONCE per member group across all worker threads instead of
/// rebuilding `AnyFilterCache` 32× per stretch (Rule 100).
pub struct SharedAnyFilter {
    linked: Vec<(CrateItemKey, usize), blaze_own::SharedAlloc<'static>>,
    krate_ids: Vec<(u128, [u8; 16]), blaze_own::SharedAlloc<'static>>,
    all_unread_reads: Vec<BucketRead, blaze_own::SharedAlloc<'static>>,
    unread_positions: Vec<usize, blaze_own::SharedAlloc<'static>>,
    by_trait_mark: blaze_hash::Map<u64, Vec<usize, blaze_own::SharedAlloc<'static>>, blaze_hash::FixedState, blaze_own::SharedAlloc<'static>>,
    by_bucket_mark: blaze_hash::Map<u64, Vec<usize, blaze_own::SharedAlloc<'static>>, blaze_hash::FixedState, blaze_own::SharedAlloc<'static>>,
}

impl SharedAnyFilter {
    /// Builds one immutable `SharedAnyFilter` over `linked` crates from `shelf` (and optional
    /// paging `source`) in `alloc`.
    pub fn build(
        shelf: &ImplShelf,
        source: Option<&dyn ShelfSource>,
        linked: &[(CrateItemKey, usize)],
        alloc: blaze_own::SharedAlloc<'static>,
    ) -> Result<Self, TablesReadError> {
        let local = alloc.local();
        let tables = match source {
            Some(src) => TableSet::paged(shelf, src, local),
            None => TableSet::lent(shelf, local),
        };
        let mut linked_copy: Vec<(CrateItemKey, usize), blaze_own::SharedAlloc<'static>> =
            Vec::with_capacity_in(linked.len(), alloc);
        linked_copy.extend_from_slice(linked);
        let mut krate_ids: Vec<(u128, [u8; 16]), blaze_own::SharedAlloc<'static>> =
            Vec::with_capacity_in(linked.len(), alloc);
        let mut all_unread_reads: Vec<BucketRead, blaze_own::SharedAlloc<'static>> =
            Vec::with_capacity_in(linked.len(), alloc);
        let mut unread_positions: Vec<usize, blaze_own::SharedAlloc<'static>> = Vec::new_in(alloc);
        let mut by_trait_mark: blaze_hash::Map<
            u64,
            Vec<usize, blaze_own::SharedAlloc<'static>>,
            blaze_hash::FixedState,
            blaze_own::SharedAlloc<'static>,
        > = blaze_hash::Map::new(blaze_hash::MapOpts { hasher: blaze_hash::FixedState, alloc, capacity: None });
        let mut by_bucket_mark: blaze_hash::Map<
            u64,
            Vec<usize, blaze_own::SharedAlloc<'static>>,
            blaze_hash::FixedState,
            blaze_own::SharedAlloc<'static>,
        > = blaze_hash::Map::new(blaze_hash::MapOpts { hasher: blaze_hash::FixedState, alloc, capacity: None });

        for (pos, &(key, _)) in linked.iter().enumerate() {
            let filter = read_no_impls_of(&tables, key)?;
            let krate_id = first16(key.0);
            krate_ids.push((krate_id, krate_id.to_be_bytes()));
            let has_unread = filter.has_unread();
            all_unread_reads.push(BucketRead {
                krate: krate_id,
                bucket: ProbeName::UNREAD.fact,
                answer: u64::from(has_unread),
            });
            if has_unread {
                unread_positions.push(pos);
            } else {
                for &mark in filter.trait_marks() {
                    by_trait_mark
                        .entry(mark)
                        .or_insert_with(|| Vec::new_in(alloc))
                        .push(pos);
                }
            }
            for &bmark in filter.bucket_marks() {
                by_bucket_mark
                    .entry(bmark)
                    .or_insert_with(|| Vec::new_in(alloc))
                    .push(pos);
            }
        }
        Ok(Self {
            linked: linked_copy,
            krate_ids,
            all_unread_reads,
            unread_positions,
            by_trait_mark,
            by_bucket_mark,
        })
    }

    #[inline]
    pub fn linked(&self) -> &[(CrateItemKey, usize)] {
        self.linked.as_slice()
    }
}

/// Stretch-level inverted index over linked crates' `NoImplsOf` records, shared across every
/// body checked through one [`TableSet`]. Decodes each crate's `NoImplsOfView` once per stretch
/// (invalidated on [`TableSet::put`]) and caches per-trait and per-bucket-mark holder lists.
struct AnyFilterCache<'a> {
    linked: Covariant<'a, CapVec<(CrateItemKey, usize)>>,
    krate_ids: Covariant<'a, CapVec<(u128, [u8; 16])>>,
    all_unread_reads: Covariant<'a, CapVec<BucketRead>>,
    unread_positions: Covariant<'a, CapVec<usize>>,
    by_trait_mark: Covariant<'a, Map<u64, Covariant<'a, CapVec<usize>>>>,
    by_bucket_mark: Covariant<'a, Map<u64, Covariant<'a, CapVec<usize>>>>,
    traits: Covariant<'a, Map<LibKey, CachedTraitAny<'a>>>,
}

struct CachedTraitAny<'a> {
    name: ProbeName,
    crates: Covariant<'a, CapVec<CrateItemKey>>,
    indexes: Covariant<'a, CapVec<usize>>,
    reads: Covariant<'a, CapVec<BucketRead>>,
}

/// The impl tables of a set of crates as ONE reader reads them: the [`ImplRecords`] the reader
/// reads ([`Buckets::admit_tables`]), and every read it made noted. Never shared between
/// threads (its notes); many readers share one [`ImplShelf`].
pub struct TableSet<'a> {
    held: Held<'a>,
    // Owned records live until put, paged records stay borrowed in Held::Paged.
    // The request shelf keeps its own shared slots instead.
    pages: Option<&'a SharedPages<'a>>,
    local_checks: RefCell<blaze_own::BTreeMap<(usize, usize, u8), (), Alloc<'a>>>,
    notes: RefCell<Covariant<'a, CapVec<ImplRead>>>,
    hashes: RefCell<blaze_own::BTreeMap<surface::BucketKey, surface::BucketHash, Alloc<'a>>>,
    probes: RefCell<Covariant<'a, Map<ProbeKey, ProbeName>>>,
    probe_derivations: Cell<usize>,
    any_cache: RefCell<Option<AnyFilterCache<'a>>>,
    shared_any: Option<&'a SharedAnyFilter>,
    shared_traits: RefCell<Covariant<'a, Map<LibKey, CachedTraitAny<'a>>>>,
    alloc: Alloc<'a>,
}

/// The marks used for an in-memory probe. Equality still compares the complete key,
/// including the trait key's crate and all bytes beyond its mark.
#[derive(Clone, Copy, PartialEq, Eq)]
struct ProbeKey(Probe);

impl core::hash::Hash for ProbeKey {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        match self.0 {
            Probe::Trait(t) => state.write_u64(blaze_impls::trait_mark(t)),
            Probe::UnreadTrait => state.write(&UNREAD_TRAIT_CELL),
            Probe::Bucket(hash) => state.write_u64(hash.mark()),
        }
    }
}

/// The stable names published by the two read-list consumers. Neither includes the
/// observing crate or the current answer.
#[derive(Clone, Copy)]
struct ProbeName {
    fact: u64,
    cell: [u8; 16],
}

impl ProbeName {
    // A fixed name for the one crate-wide bit. No table probe or hash derivation is needed.
    const UNREAD: Self = Self { fact: u64::from_be_bytes(*b"unreadT1"), cell: UNREAD_TRAIT_CELL };

    fn of(probe: Probe) -> Self {
        let fact = match probe {
            Probe::Trait(t) => ContentId::of(PROBE_DOMAIN, &t.0.0),
            Probe::UnreadTrait => return Self::UNREAD,
            Probe::Bucket(hash) => ContentId::of(PROBE_BUCKET_DOMAIN, &hash.0),
        };
        Self { fact: first8(&fact.0), cell: probe_cell(probe) }
    }
}

/// The dense slot exists only in this list. A body records the stable cell bytes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct ProbeId(usize);

impl<'a> TableSet<'a> {
    /// Same identity as the writer, without a candidate probe or a body read.
    /// The directory commits to every bucket, including blanket and inherent rows.
    pub fn content_id(&self, krate: CrateItemKey) -> Result<ContentId, NoTables> {
        match &self.held {
            Held::Refused(key) => Err(NoTables { krate: *key, record: RecordKind::Directory, frame: None }),
            Held::Own { tables, ids } => {
                let missing = NoTables { krate, record: RecordKind::Directory, frame: None };
                let at = tables.binary_search_by_key(&krate, |t| t.krate).map_err(|_| missing)?;
                let table = tables.as_slice().get(at).ok_or(missing)?;
                let entry = ids.as_slice().get(at).ok_or(missing)?;
                Ok(*entry.1.get_or_init(|| impl_tables_out(&table.records)))
            }
            Held::Lent(shelf) => Ok(shelf.of(krate, RecordKind::Directory)?.content_id()),
            Held::Paged { shelf, source, opened } => match shelf.of(krate, RecordKind::Directory) {
                Ok(row) => Ok(row.content_id()),
                Err(missing) => self.with_page(*source, opened, krate, missing, |page| Ok(page.content_id())),
            },
        }
    }

    fn with_page<R>(
        &self,
        source: &'a dyn ShelfSource,
        opened: &OpenPages<'a>,
        krate: CrateItemKey,
        missing: NoTables,
        read: impl FnOnce(&OpenedPage<'a>) -> Result<R, NoTables>,
    ) -> Result<R, NoTables> {
        if let Some(page) = opened.borrow().get(&krate) {
            return read(page);
        }
        let page = match self.pages {
            Some(pages) => pages.open(krate, missing)?,
            None => {
                let bytes = source.framed(krate).ok_or(missing)?;
                let layout = PageLayout::open(krate, bytes, missing)?;
                OpenedPage { bytes, layout: LayoutOwner::Local(layout, OnceCell::new()) }
            }
        };
        let result = read(&page);
        opened.borrow_mut().insert(krate, page);
        result
    }

    pub fn new(alloc: Alloc<'a>) -> TableSet<'a> {
        Self::reader(Held::Own { tables: Covariant::new(CapVec::new(), alloc), ids: Covariant::new(CapVec::new(), alloc) }, alloc)
    }

    /// A reader of the shelf `shelf`, its notes in `alloc`: O(1), nothing copied.
    pub fn lent(shelf: &'a ImplShelf, alloc: Alloc<'a>) -> TableSet<'a> {
        Self::reader(Held::Lent(shelf), alloc)
    }

    /// A reader of the shelf `shelf` that reads a crate the shelf lacks from `source` on its
    /// first ask ([`ShelfSource`]): only the crates its body probes are ever read. It answers
    /// as [`TableSet::lent`] over a shelf holding every crate (front2_tables_task.rs
    /// `a_paged_shelf_answers_as_the_whole_one`).
    pub fn paged(shelf: &'a ImplShelf, source: &'a dyn ShelfSource, alloc: Alloc<'a>) -> TableSet<'a> {
        let opened = RefCell::new(blaze_own::BTreeMap::new_in(alloc));
        let mut reader = Self::reader(Held::Paged { shelf, source, opened }, alloc);
        reader.pages = source.shared_pages();
        reader
    }

    /// Crate `krate`'s directory and `NoImplsOf` from the source, opened in O(1) once a reader, and
    /// with `bucket`, that bucket's bytes. `missing` when the source has no tables for it or the
    /// bucket is not among them. A malformed header identifies the frame error.
    fn paged_of(&self, source: &'a dyn ShelfSource, opened: &OpenPages<'a>, krate: CrateItemKey, bucket: Option<ContentId>, missing: NoTables) -> Result<(&'a [u8], &'a [u8], Option<&'a [u8]>), NoTables> {
        self.with_page(source, opened, krate, missing, |page| {
            let layout = page.layout();
            let found = match bucket {
                Some(id) => Some(layout.toc.lookup(page.bytes, id).ok_or(missing)?.1),
                None => None,
            };
            Ok((layout.directory(page.bytes), layout.no_impls_of(page.bytes), found))
        })
    }

    /// Attaches a group-shared immutable [`SharedAnyFilter`] so this worker's `TableSet` skips
    /// per-stretch `NoImplsOf` decoding and inverted-index construction completely.
    pub fn with_shared_any(mut self, shared: &'a SharedAnyFilter) -> Self {
        self.shared_any = Some(shared);
        self
    }

    fn reader(held: Held<'a>, alloc: Alloc<'a>) -> Self {
        Self {
            held,
            pages: None,
            local_checks: RefCell::new(blaze_own::BTreeMap::new_in(alloc)),
            notes: RefCell::new(Covariant::new(CapVec::new(), alloc)),
            hashes: RefCell::new(blaze_own::BTreeMap::new_in(alloc)),
            probes: RefCell::new(Covariant::new(Map::new(), alloc)),
            probe_derivations: Cell::new(0),
            any_cache: RefCell::new(None),
            shared_any: None,
            shared_traits: RefCell::new(Covariant::new(Map::new(), alloc)),
            alloc,
        }
    }

    fn ensure_readable(&self) -> Result<(), TablesReadError> {
        if let Held::Refused(krate) = &self.held {
            let record = RecordKind::NoImplsOf;
            let error = NoTables { krate: *krate, record, frame: None };
            return Err(TablesReadError::Lookup(ImplLookupError::Records { krate: *krate, record, error }));
        }
        Ok(())
    }

    fn ensure_any_cache(&self, linked: &[(CrateItemKey, usize)]) -> Result<(), TablesReadError> {
        if self.any_cache.borrow().as_ref().is_some_and(|c| c.linked.as_slice() == linked) {
            return Ok(());
        }
        let alloc = self.alloc;
        let linked_copy = with alloc = alloc {
            Covariant::new(CapVec::from_slice(linked), alloc)
        };
        let mut krate_ids = with alloc = alloc { Covariant::new(CapVec::with_capacity(linked.len()), alloc) };
        let mut all_unread_reads = with alloc = alloc { Covariant::new(CapVec::with_capacity(linked.len()), alloc) };
        let mut unread_positions = Covariant::new(CapVec::new(), alloc);
        let mut by_trait_mark = Covariant::new(Map::new(), alloc);
        let mut by_bucket_mark = Covariant::new(Map::new(), alloc);
        for (pos, &(key, _)) in linked.iter().enumerate() {
            let filter = read_no_impls_of(self, key)?;
            let krate_id = first16(key.0);
            with alloc = alloc { krate_ids.push((krate_id, krate_id.to_be_bytes())); }
            let has_unread = filter.has_unread();
            with alloc = alloc {
                all_unread_reads.push(BucketRead {
                    krate: krate_id,
                    bucket: ProbeName::UNREAD.fact,
                    answer: u64::from(has_unread),
                });
            }
            if has_unread {
                with alloc = alloc { unread_positions.push(pos); }
            } else {
                for &mark in filter.trait_marks() {
                    with alloc = alloc {
                        by_trait_mark.entry(mark).or_insert_with(|| Covariant::new(CapVec::new(), alloc)).push(pos);
                    }
                }
            }
            for &bmark in filter.bucket_marks() {
                with alloc = alloc {
                    by_bucket_mark.entry(bmark).or_insert_with(|| Covariant::new(CapVec::new(), alloc)).push(pos);
                }
            }
        }
        *self.any_cache.borrow_mut() = Some(AnyFilterCache {
            linked: linked_copy,
            krate_ids,
            all_unread_reads,
            unread_positions,
            by_trait_mark,
            by_bucket_mark,
            traits: Covariant::new(Map::new(), alloc),
        });
        Ok(())
    }

    /// Inverted lookup over `linked` crates for `hash` via `AnyFilterCache::by_bucket_mark`.
    /// Appends matching `(CrateItemKey, usize)` holders to `out_holders` in O(holders) while
    /// preserving exact Rule-21 `TableRead::Impls { krate, bucket }` reads for every crate in
    /// `linked` in `out_reads`.
    pub fn any_bucket_holders(
        &self,
        linked: &[(CrateItemKey, usize)],
        hash: surface::BucketHash,
        out_holders: &mut Covariant<'_, CapVec<(CrateItemKey, usize)>>,
        out_reads: &mut Covariant<'_, CapVec<TableRead>>,
    ) -> Result<(), TablesReadError> {
        self.ensure_readable()?;
        let cell = bucket_cell(hash);
        if let Some(shared) = self.shared_any.filter(|shared| shared.linked.as_slice() == linked) {
            for &(_, krate_bytes) in shared.krate_ids.iter() {
                with alloc = out_reads.get().1 { out_reads.push(TableRead::Impls { krate: krate_bytes, bucket: cell }); }
            }
            if let Some(positions) = shared.by_bucket_mark.get(&hash.mark()) {
                for &pos in positions.iter() {
                    if let Some(&pair) = shared.linked.as_slice().get(pos) {
                        with alloc = out_holders.get().1 { out_holders.push(pair); }
                    }
                }
            }
            return Ok(());
        }
        self.ensure_any_cache(linked)?;
        let guard = self.any_cache.borrow();
        let Some(cache) = guard.as_ref() else {
            return Err(TablesReadError::NoCrateKey { krate: 0 });
        };
        for &(_, krate_bytes) in cache.krate_ids.iter() {
            with alloc = out_reads.get().1 { out_reads.push(TableRead::Impls { krate: krate_bytes, bucket: cell }); }
        }
        if let Some(positions) = cache.by_bucket_mark.get().0.get(&hash.mark()) {
            for &pos in positions.iter() {
                if let Some(&pair) = cache.linked.as_slice().get(pos) {
                    with alloc = out_holders.get().1 { out_holders.push(pair); }
                }
            }
        }
        Ok(())
    }

    fn with_any_unread<R>(
        &self,
        linked: &[(CrateItemKey, usize)],
        f: impl FnOnce(&[(u128, [u8; 16])], &[BucketRead]) -> R,
    ) -> Result<R, TablesReadError> {
        self.ensure_readable()?;
        if let Some(shared) = self.shared_any.filter(|shared| shared.linked.as_slice() == linked) {
            return Ok(f(shared.krate_ids.as_slice(), shared.all_unread_reads.as_slice()));
        }
        self.ensure_any_cache(linked)?;
        let guard = self.any_cache.borrow();
        let Some(cache) = guard.as_ref() else {
            return Err(TablesReadError::NoCrateKey { krate: 0 });
        };
        Ok(f(&cache.krate_ids, &cache.all_unread_reads))
    }

    fn with_any_trait<R>(
        &self,
        linked: &[(CrateItemKey, usize)],
        lib_trait: LibKey,
        f: impl FnOnce(&[(u128, [u8; 16])], ProbeName, &[CrateItemKey], &[usize], &[BucketRead]) -> R,
    ) -> Result<R, TablesReadError> {
        self.ensure_readable()?;
        if let Some(shared) = self.shared_any.filter(|shared| shared.linked.as_slice() == linked) {
            let need_build = !self.shared_traits.borrow().contains_key(&lib_trait);
            if need_build {
                let name = self.probe(Probe::Trait(lib_trait));
                let mark = blaze_impls::trait_mark(lib_trait);
                let alloc = self.alloc;
                let mut reads = with alloc = alloc { Covariant::new(CapVec::with_capacity(shared.linked.len()), alloc) };
                for &(krate_id, _) in shared.krate_ids.iter() {
                    with alloc = alloc { reads.push(BucketRead { krate: krate_id, bucket: name.fact, answer: 0 }); }
                }
                let marked: &[usize] = shared.by_trait_mark.get(&mark).map_or(&[], |v| v.as_slice());
                let unread: &[usize] = shared.unread_positions.as_slice();
                let capacity = unread.len().saturating_add(marked.len()).min(shared.linked.len());
                let mut crates = with alloc = alloc { Covariant::new(CapVec::with_capacity(capacity), alloc) };
                let mut indexes = with alloc = alloc { Covariant::new(CapVec::with_capacity(capacity), alloc) };
                let (mut ui, mut mi) = (0usize, 0usize);
                while ui < unread.len() || mi < marked.len() {
                    let pos = match (unread.get(ui), marked.get(mi)) {
                        (Some(&u), Some(&m)) if u < m => { ui += 1; u }
                        (Some(&u), Some(&m)) if m < u => { mi += 1; m }
                        (Some(&u), Some(_)) => { ui += 1; mi += 1; u }
                        (Some(&u), None) => { ui += 1; u }
                        (None, Some(&m)) => { mi += 1; m }
                        (None, None) => break,
                    };
                    if let Some(row) = reads.as_mut_slice().get_mut(pos) {
                        row.answer = 1;
                    }
                    if let Some(&(key, krate)) = shared.linked.as_slice().get(pos) {
                        with alloc = alloc { crates.push(key); }
                        with alloc = alloc { indexes.push(krate); }
                    }
                }
                let mut guard = self.shared_traits.borrow_mut();
                with alloc = alloc {
                    guard.insert(lib_trait, CachedTraitAny { name, crates, indexes, reads });
                }
            }
            let guard = self.shared_traits.borrow();
            let Some(entry) = guard.get().0.get(&lib_trait) else {
                return Err(TablesReadError::NoCrateKey { krate: 0 });
            };
            return Ok(f(shared.krate_ids.as_slice(), entry.name, &entry.crates, &entry.indexes, &entry.reads));
        }
        self.ensure_any_cache(linked)?;
        let need_build = self.any_cache.borrow().as_ref().is_some_and(|c| !c.traits.contains_key(&lib_trait));
        if need_build {
            let name = self.probe(Probe::Trait(lib_trait));
            let mark = blaze_impls::trait_mark(lib_trait);
            let alloc = self.alloc;
            let mut guard = self.any_cache.borrow_mut();
            if let Some(cache) = guard.as_mut() {
                let mut reads = with alloc = alloc { Covariant::new(CapVec::with_capacity(cache.linked.len()), alloc) };
                for &(krate_id, _) in cache.krate_ids.iter() {
                    with alloc = alloc { reads.push(BucketRead { krate: krate_id, bucket: name.fact, answer: 0 }); }
                }
                let marked: &[usize] = cache.by_trait_mark.get().0.get(&mark).map_or(&[], |v| v.as_slice());
                let unread: &[usize] = cache.unread_positions.as_slice();
                let capacity = unread.len().saturating_add(marked.len()).min(cache.linked.len());
                let mut crates = with alloc = alloc { Covariant::new(CapVec::with_capacity(capacity), alloc) };
                let mut indexes = with alloc = alloc { Covariant::new(CapVec::with_capacity(capacity), alloc) };
                let (mut ui, mut mi) = (0usize, 0usize);
                while ui < unread.len() || mi < marked.len() {
                    let pos = match (unread.get(ui), marked.get(mi)) {
                        (Some(&u), Some(&m)) if u < m => {
                            ui += 1;
                            u
                        }
                        (Some(&u), Some(&m)) if m < u => {
                            mi += 1;
                            m
                        }
                        (Some(&u), Some(_)) => {
                            ui += 1;
                            mi += 1;
                            u
                        }
                        (Some(&u), None) => {
                            ui += 1;
                            u
                        }
                        (None, Some(&m)) => {
                            mi += 1;
                            m
                        }
                        (None, None) => break,
                    };
                    if let Some(row) = reads.as_mut_slice().get_mut(pos) {
                        row.answer = 1;
                    }
                    if let Some(&(key, krate)) = cache.linked.as_slice().get(pos) {
                        with alloc = alloc { crates.push(key); }
                        with alloc = alloc { indexes.push(krate); }
                    }
                }
                with alloc = alloc {
                    cache.traits.insert(lib_trait, CachedTraitAny { name, crates, indexes, reads });
                }
            }
        }
        let guard = self.any_cache.borrow();
        let Some(cache) = guard.as_ref() else {
            return Err(TablesReadError::NoCrateKey { krate: 0 });
        };
        let Some(entry) = cache.traits.get().0.get(&lib_trait) else {
            return Err(TablesReadError::NoCrateKey { krate: 0 });
        };
        Ok(f(&cache.krate_ids, entry.name, &entry.crates, &entry.indexes, &entry.reads))
    }

    fn probe(&self, probe: Probe) -> ProbeName {
        if probe == Probe::UnreadTrait {
            return ProbeName::UNREAD;
        }
        let mut probes = self.probes.borrow_mut();
        with alloc = self.alloc {
            *probes.entry(ProbeKey(probe)).or_insert_with(|| {
                self.probe_derivations.set(self.probe_derivations.get() + 1);
                ProbeName::of(probe)
            })
        }
    }

    /// Stable names derived in the stretch. The unread-impl probe has a constant name.
    pub fn probe_ids_derived(&self) -> usize {
        self.probe_derivations.get()
    }

    fn refuse_put(&mut self, tables: ImplTables<'a>) {
        self.held = Held::Refused(tables.krate);
        self.pages = None;
        let owner = tables.defines.get().1;
        blaze_own::DropWith::drop_with(tables.records, owner);
    }

    /// Holds `tables`, replacing the crate's earlier ones. A write to a read-only
    /// set invalidates the reader so later lookups report the rejected crate.
    pub fn put(&mut self, tables: ImplTables<'a>) {
        *self.any_cache.get_mut() = None;
        self.local_checks.get_mut().clear();
        self.shared_any = None;
        *self.shared_traits.get_mut() = Covariant::new(Map::new(), self.alloc);
        let Held::Own { tables: held, ids: held_ids } = &mut self.held else {
            return self.refuse_put(tables);
        };
        let mut ids = with alloc = self.alloc { Covariant::new(CapVec::with_capacity(tables.records.buckets.len()), self.alloc) };
        with alloc = self.alloc { ids.extend_from_iter(tables.records.buckets.iter().enumerate().map(|(at, b)| (b.id, at))); }
        ids.sort_unstable();
        match held.binary_search_by_key(&tables.krate, |t| t.krate) {
            Ok(at) => {
                // The old index and its defines share the writer's allocator,
                // which need not be the allocator of the table set.
                if let (Some(slot), Some(index)) = (held.as_mut_slice().get_mut(at), held_ids.as_mut_slice().get_mut(at)) {
                    let owner = slot.defines.get().1;
                    with alloc = owner { *slot = tables; }
                    *index = (ids, OnceCell::new());
                } else {
                    self.refuse_put(tables);
                }
            }
            Err(at) => {
                with alloc = self.alloc { held.insert_shift(at, tables); }
                with alloc = self.alloc { held_ids.insert_shift(at, (ids, OnceCell::new())); }
            }
        }
    }

    /// The crate's tables as written, in a set of its own ([`TableSet::new`]); `None` in a lent
    /// one, whose shelf holds the records' bytes alone.
    pub fn of(&self, krate: CrateItemKey) -> Option<&ImplTables<'a>> {
        let Held::Own { tables, .. } = &self.held else { return None };
        let at = tables.binary_search_by_key(&krate, |t| t.krate).ok()?;
        tables.as_slice().get(at)
    }

    /// The shelf lends each range with its own shared slot. Paged/owned bytes
    /// stay in this reader, which is single threaded.
    ///
    /// # Safety
    /// `check` must run the full typed read for `part` before returning success.
    /// Every future reader of this part relies on that validation.
    unsafe fn open_impl<'s, V>(
        &'s self,
        krate: CrateItemKey,
        part: ImplPart,
        check: impl FnOnce(&'s [u8]) -> Result<V, blaze_format::FormatError>,
        verified: impl FnOnce(&'s [u8]) -> Result<V, blaze_format::FormatError>,
    ) -> Result<V, ImplLookupError<NoTables>> {
        // Never derive a validation slot by truncating a foreign discriminant.
        let (record, tag) = match part {
            ImplPart::Filter => (RecordKind::NoImplsOf, 0u8),
            ImplPart::Directory => (RecordKind::Directory, 1u8),
            ImplPart::Bucket(_) => (RecordKind::Bucket, 2u8),
        };
        let missing = |error| ImplLookupError::Records { krate, record, error };
        let invalid = |error| ImplLookupError::Format { krate, record, error };
        let shelved = match &self.held {
            Held::Own { .. } | Held::Refused(_) => None,
            Held::Lent(shelf) => Some(shelf.of(krate, record).map_err(missing)?),
            Held::Paged { shelf, .. } => match shelf.of(krate, record) {
                Ok(one) => Some(one),
                Err(_) => None, // Look up the unshelved crate in its pinned page below.
            },
        };
        if let Some(one) = shelved {
            let table = one.table;
            let (bytes, proof) = match part {
                ImplPart::Filter => (one.no_impls_of(), &table.filter),
                ImplPart::Directory => (one.directory(), &table.directory),
                ImplPart::Bucket(id) => one.bucket_with_proof(id).ok_or_else(|| missing(NoTables { krate, record, frame: None }))?,
            };
            let mut initial = None;
            let result = proof.get_or_init(|| check(bytes).map(|view| initial = Some(view)).map_err(Box::new));
            if let Err(error) = result {
                return Err(invalid((**error).clone()));
            }
            return match initial {
                Some(view) => Ok(view),
                None => verified(bytes).map_err(invalid),
            };
        }
        let bytes = match part {
            ImplPart::Filter => self.no_impls_of(krate),
            ImplPart::Directory => self.directory(krate),
            ImplPart::Bucket(id) => self.bucket(krate, id),
        }.map_err(missing)?;
        let key = (bytes.as_ptr().addr(), bytes.len(), tag);
        if self.local_checks.borrow().contains_key(&key) {
            return verified(bytes).map_err(invalid);
        }
        // Only first reads in this worker consult the shared set. These three
        // record checks inspect fixed-size roots and never reenter the reader.
        let view = if let Some(pages) = self.pages {
            let shard = (key.0 >> 4) % pages.checks.len();
            let mut checked = pages.checks.get(shard).ok_or_else(|| missing(NoTables { krate, record, frame: None }))?.lock();
            if checked.contains_key(&key) {
                verified(bytes).map_err(invalid)?
            } else {
                let view = check(bytes).map_err(invalid)?;
                checked.insert(key, ());
                view
            }
        } else {
            check(bytes).map_err(invalid)?
        };
        self.local_checks.borrow_mut().insert(key, ());
        Ok(view)
    }

    /// The reads noted since the last call, and none kept.
    pub fn take_notes(&self) -> Covariant<'a, CapVec<ImplRead>> {
        core::mem::replace(&mut *self.notes.borrow_mut(), Covariant::new(CapVec::new(), self.alloc))
    }
}

#[derive(Clone, Copy)]
enum ImplPart {
    Filter,
    Directory,
    Bucket(ContentId),
}

impl<'a> ImplRecords for TableSet<'a> {
    type Error = NoTables;

    fn filter_view(&self, krate: CrateItemKey) -> Result<surface::NoImplsOfView<'_>, ImplLookupError<NoTables>> {
        // SAFETY: the filter slot runs NoImplsOfView::read and only serves trusted
        // reads of that same immutable filter range at the same address.
        unsafe {
            self.open_impl(krate, ImplPart::Filter, surface::NoImplsOfView::read, |bytes| Ok(surface::NoImplsOfView::trusted(bytes)))
        }
    }

    fn directory_view(&self, krate: CrateItemKey) -> Result<surface::DirectoryView<'_>, ImplLookupError<NoTables>> {
        // SAFETY: the directory slot runs DirectoryView::read and only serves trusted
        // reads of that same immutable directory range at the same address.
        unsafe {
            self.open_impl(krate, ImplPart::Directory, surface::DirectoryView::read, |bytes| Ok(surface::DirectoryView::trusted(bytes)))
        }
    }

    fn bucket_view(&self, krate: CrateItemKey, id: ContentId) -> Result<surface::BucketView<'_>, ImplLookupError<NoTables>> {
        // SAFETY: each bucket slot runs BucketView::read and only serves trusted
        // reads of that same immutable bucket range at the same address.
        unsafe {
            self.open_impl(krate, ImplPart::Bucket(id), surface::BucketView::read, |bytes| surface::BucketView::trusted(bytes))
        }
    }

    fn bucket_hash(&self, key: surface::BucketKey) -> surface::BucketHash {
        *self.hashes.borrow_mut().entry(key).or_insert_with(|| key.hash())
    }

    fn no_impls_of(&self, krate: CrateItemKey) -> Result<&[u8], NoTables> {
        let record = RecordKind::NoImplsOf;
        match &self.held {
            Held::Refused(key) => Err(NoTables { krate: *key, record, frame: None }),
            Held::Own { .. } => self.of(krate).map(|t| t.records.no_impls_of.as_slice()).ok_or(NoTables { krate, record, frame: None }),
            Held::Lent(shelf) => Ok(shelf.of(krate, record)?.no_impls_of()),
            Held::Paged { shelf, source, opened } => match shelf.of(krate, record) {
                Ok(one) => Ok(one.no_impls_of()),
                Err(missing) => self.paged_of(*source, opened, krate, None, missing).map(|(_, no_impls_of, _)| no_impls_of),
            },
        }
    }

    fn directory(&self, krate: CrateItemKey) -> Result<&[u8], NoTables> {
        let record = RecordKind::Directory;
        match &self.held {
            Held::Refused(key) => Err(NoTables { krate: *key, record, frame: None }),
            Held::Own { .. } => self.of(krate).map(|t| t.records.directory.as_slice()).ok_or(NoTables { krate, record, frame: None }),
            Held::Lent(shelf) => Ok(shelf.of(krate, record)?.directory()),
            Held::Paged { shelf, source, opened } => match shelf.of(krate, record) {
                Ok(one) => Ok(one.directory()),
                Err(missing) => self.paged_of(*source, opened, krate, None, missing).map(|(directory, _, _)| directory),
            },
        }
    }

    fn bucket(&self, krate: CrateItemKey, bucket: ContentId) -> Result<&[u8], NoTables> {
        let missing = NoTables { krate, record: RecordKind::Bucket, frame: None };
        match &self.held {
            Held::Refused(key) => Err(NoTables { krate: *key, ..missing }),
            Held::Own { tables, ids } => {
                let at = tables.binary_search_by_key(&krate, |t| t.krate).map_err(|_| missing)?;
                let ids = &ids.as_slice().get(at).ok_or(missing)?.0;
                let place = ids.binary_search_by_key(&bucket, |it| it.0).map_err(|_| missing)?;
                let index = ids.as_slice().get(place).ok_or(missing)?.1;
                let table = tables.as_slice().get(at).ok_or(missing)?;
                let bucket = table.records.buckets.as_slice().get(index).ok_or(missing)?;
                Ok(&bucket.bytes)
            }
            Held::Lent(shelf) => shelf.of(krate, RecordKind::Bucket)?.bucket(bucket).ok_or(missing),
            Held::Paged { shelf, source, opened } => match shelf.of(krate, RecordKind::Bucket) {
                Ok(one) => one.bucket(bucket).ok_or(missing),
                Err(_) => self.paged_of(*source, opened, krate, Some(bucket), missing).and_then(|(_, _, found)| found.ok_or(missing)),
            },
        }
    }

    fn note(&self, read: ImplRead) {
        with alloc = self.alloc { self.notes.borrow_mut().push(read); }
    }
}

fn first8(bytes: &[u8; 32]) -> u64 {
    let [a, b, c, d, e, f, g, h, ..] = *bytes;
    u64::from_be_bytes([a, b, c, d, e, f, g, h])
}

fn first16(id: ContentId) -> u128 {
    id.fingerprint().0.swap_bytes()
}

/// Mark a probe in one body's crate row. A directory hit or miss reads the same cell
/// as its preceding bucket filter. The directory digest covers the contents too.
fn first_read<A: core::alloc::Allocator>(words: &mut Vec<u64, A>, ProbeId(id): ProbeId) -> bool {
    const WORD_BITS: usize = core::mem::size_of::<u64>() * 8;
    let word = id / WORD_BITS;
    if word >= words.len() {
        words.resize(word + 1, 0);
    }
    let bit = 1u64 << (id % WORD_BITS);
    // Keep a dependency unless the bitset proves it was already recorded.
    let Some(word) = words.get_mut(word) else { return true };
    let first = *word & bit == 0;
    *word |= bit;
    first
}

/// A compact bitset union for one list of impl reads, with a flat 1-word-per-crate fast path
/// (~1 ns/probe, zero nested `Vec` allocs for the first 64 distinct bucket probes) and lazy
/// overflow for mega-bodies past 64 distinct probes.
pub struct BucketReadUnion<A: core::alloc::Allocator + Copy> {
    cells: blaze_hash::IndexSet<u128, A>,
    crate_keys: blaze_hash::IndexSet<u128, A>,
    /// Inline 64-bit mask per crate index for probe IDs `0..64` (1 array load, ~1 ns/probe).
    fast_words: Vec<u64, A>,
    /// Lazy overflow words per crate for probe IDs `>= 64` (empty for 99%+ of bodies).
    overflow: Vec<Vec<u64, A>, A>,
    alloc: A,
}

impl<A: core::alloc::Allocator + Copy> BucketReadUnion<A> {
    pub fn new(alloc: A) -> Self {
        Self {
            cells: blaze_hash::IndexSet::new_in(alloc),
            crate_keys: blaze_hash::IndexSet::new_in(alloc),
            fast_words: Vec::new_in(alloc),
            overflow: Vec::new_in(alloc),
            alloc,
        }
    }

    /// Keep each impl dependency once for the group. Other read kinds pass through.
    pub fn keep(&mut self, read: TableRead) -> bool {
        let TableRead::Impls { krate, bucket } = read else { return true };
        self.insert(u128::from_be_bytes(krate), u128::from_be_bytes(bucket))
    }

    /// Keep a question's bucket fact in the checker's read list. Include its answer so
    /// that differing answers reach the existing TwoAnswers check.
    pub fn keep_fact(&mut self, read: &BucketRead) -> bool {
        self.insert(read.krate, (u128::from(read.bucket) << 64) | u128::from(read.answer))
    }

    fn insert(&mut self, krate: u128, cell: u128) -> bool {
        let (krate, _) = self.crate_keys.insert_full(krate);
        let id = self.id(cell);
        self.mark(krate, id)
    }

    fn id(&mut self, cell: u128) -> ProbeId {
        ProbeId(self.cells.insert_full(cell).0)
    }

    #[inline]
    fn mark(&mut self, krate: usize, id: ProbeId) -> bool {
        if id.0 < 64 {
            if self.fast_words.len() <= krate {
                self.fast_words.resize(krate + 1, 0u64);
            }
            let bit = 1u64 << id.0;
            let Some(word) = self.fast_words.get_mut(krate) else { return true };
            let first = (*word & bit) == 0;
            *word |= bit;
            return first;
        }
        if self.overflow.len() <= krate {
            let alloc = self.alloc;
            self.overflow.resize_with(krate + 1, || Vec::new_in(alloc));
        }
        let Some(words) = self.overflow.get_mut(krate) else { return true };
        first_read(words, ProbeId(id.0 - 64))
    }
}

/// A table row as a [`Filing`] again: the inverse of [`table_row`] on what the questions read.
fn filing_of<'n, S: NamesSource<'n>>(names: S, row: &surface::ImplRow) -> Result<Filing, TablesReadError> {
    use surface::ImplFlags as F;
    let shape = checker_shape(row.shape).map_err(|()| TablesReadError::Shape { impl_: row.impl_, shape: row.shape })?;
    let flags = row.flags;
    let bare = flags.contains(F::BARE);
    let blanket = row.is_param_self();
    let unread_bare = bare && flags.contains(F::TRAIT_UNREAD);
    let filed = if flags.contains(F::BLIND) {
        Filed::Unread(Unread::Indexed { trait_impl: false, class: flags.why() }, None)
    } else if flags.contains(F::TRAIT_UNREAD) {
        Filed::Unread(Unread::Indexed { trait_impl: true, class: flags.why() }, shape)
    } else {
        match row.trait_ {
            Some(t) if flags.contains(F::NEGATIVE) => Filed::Negative(checker_of(t), shape),
            Some(t) => Filed::Trait(checker_of(t), shape, bare),
            None => Filed::Inherent(shape),
        }
    };
    let path_self = match (flags.contains(F::SELF_NO_TYPE), row.trait_) {
        (false, _) => None,
        (true, Some(t)) => Some(PathSelf::Trait { of: names.crate_of(t), bare }),
        (true, None) => Some(PathSelf::Inherent),
    };
    // Every trait row: one whose lowered header names no trait is the question's gap.
    let by_text = row.trait_.is_some() || flags.contains(F::TRAIT_UNREAD);
    Ok(Filing { key: row.impl_, filed, blanket, by_text, unread_bare, path_self })
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct WidenLimits {
    impl_kind: u8,
    foreign_limit: u32,
    own_limit: u32,
}

/// Stretch-scoped cache for `Home::Any` trait lookups over impl tables, allocated in
/// `BucketIndex.alloc` (`HEADS_STRETCH_FRAME` under stretch reuse). Probing `NoImplsOf` for
/// `Probe::UnreadTrait` once per stretch and `Probe::Trait(t)` once per distinct trait avoids
/// rescanning all linked crates and reallocating ~1,000 `BucketRead` rows on every body and
/// every `(trait, shape)` question.
pub(super) struct TablesCache {
    alloc: Alloc<'static>,
    /// Whether `linked_crates`, `krate_bytes`, `linked_mask`, and `all_unread_reads` have been
    /// populated (false for a lazy bulk-mode shell created before the first `Home::Any` ask).
    initialized: bool,
    /// Whether `BodyWorldGuard` will bulk-seed pre-placed root/unread/trait reads via
    /// `Recorder::seed_preplaced` at body end instead of re-offering each crate individually.
    bulk_enabled: bool,
    /// Whether the current body touched `TablesCache` base reads (roots `0..n` + `UNREAD`).
    body_used_base: bool,
    /// Traits whose `Home::Any` filter reads the current body touched (deduped via `BodyReplay`).
    body_used_traits: Covariant<'static, CapVec<ItemKey>>,
    /// All linked crates in index order (`(crate_key, crate_index)`).
    linked_crates: Covariant<'static, CapVec<(CrateItemKey, usize)>>,
    /// First 16 bytes of each linked crate's key, aligned 1:1 with `linked_crates`, for O(K)
    /// per-body `TableRead::Impls` replay without touching `TableSet`.
    krate_bytes: Covariant<'static, CapVec<[u8; 16]>>,
    /// Bitmask of linked crates with index `< 64` (memoized once per `BucketIndex`).
    linked_mask: u64,
    /// `Probe::UnreadTrait` fact row for every linked crate, probed once per stretch.
    all_unread_reads: Covariant<'static, CapVec<BucketRead>>,
    /// Cached result of [`ImplShelf::WIDEN_PROBE`]: `None` before probing; `Some(None)` when
    /// adaptive per-crate `ImplBucket` widening is inactive; `Some(Some(limits))` when active.
    widen_limits: Option<Option<WidenLimits>>,
    /// Pre-placed, deduplicated `(TableRead, Option<PlacedCell>)` list for all `0..n`
    /// `NameCell::Root` reads + all linked crates' `Probe::UnreadTrait` reads, built once per
    /// stretch when bulk pre-placed seeding is active.
    preplaced_base: Option<Covariant<'static, CapVec<(TableRead, Option<PlacedCell>)>>>,
    /// Sorted `PlacedCell`s already covered by `preplaced_base`, used to strip coarse-grain
    /// duplicate cells when building per-trait `preplaced_reads`.
    preplaced_base_cells: Covariant<'static, CapVec<PlacedCell>>,
    /// Pre-placed base for bodies with `foreign_limit <= body_used_traits.len() < own_limit`:
    /// all `0..n` `Root` reads, own crate's `UNREAD` read, and `ImplShelf::WHOLE_BUCKET` for
    /// every foreign linked crate (`krate_idx != 0`).
    preplaced_base_foreign_wide: Option<Covariant<'static, CapVec<(TableRead, Option<PlacedCell>)>>>,
    /// Pre-placed base for bodies with `body_used_traits.len() >= own_limit`:
    /// all `0..n` `Root` reads and `ImplShelf::WHOLE_BUCKET` for every linked crate.
    preplaced_base_all_wide: Option<Covariant<'static, CapVec<(TableRead, Option<PlacedCell>)>>>,
    /// Per trait (keyed by checker `ItemKey`), the linked crates whose `NoImplsOf` filter may
    /// hold the trait, its 16-byte `Probe::Trait` cell for replay, plus the `Probe::Trait`
    /// fact row for every linked crate.
    trait_any_filter: Covariant<'static, Map<ItemKey, TraitAnyFilter>>,
}

struct TraitAnyFilter {
    probe_cell: [u8; 16],
    crates: Covariant<'static, CapVec<CrateItemKey>>,
    indexes: Covariant<'static, CapVec<usize>>,
    reads: Covariant<'static, CapVec<BucketRead>>,
    /// Pre-placed, deduplicated `(TableRead, Option<PlacedCell>)` list for this trait's
    /// `Probe::Trait` reads across linked crates, excluding any `PlacedCell` already in
    /// `TablesCache::preplaced_base_cells`. Built once per stretch per distinct trait.
    preplaced_reads: Option<Covariant<'static, CapVec<(TableRead, Option<PlacedCell>)>>>,
}

impl TablesCache {
    fn empty_bulk(alloc: Alloc<'static>) -> Self {
        Self {
            alloc,
            initialized: false,
            bulk_enabled: true,
            body_used_base: false,
            body_used_traits: Covariant::new(CapVec::new(), alloc),
            linked_crates: Covariant::new(CapVec::new(), alloc),
            krate_bytes: Covariant::new(CapVec::new(), alloc),
            linked_mask: 0,
            all_unread_reads: Covariant::new(CapVec::new(), alloc),
            widen_limits: None,
            preplaced_base: None,
            preplaced_base_cells: Covariant::new(CapVec::new(), alloc),
            preplaced_base_foreign_wide: None,
            preplaced_base_all_wide: None,
            trait_any_filter: Covariant::new(Map::new(), alloc),
        }
    }

    pub(super) fn all_unread_reads(&self) -> &[BucketRead] {
        &self.all_unread_reads
    }

    pub(super) fn trait_reads_for(&self, trait_: ItemKey) -> &[BucketRead] {
        self.trait_any_filter.get().0.get(&trait_).map_or(&[], |entry| &entry.reads)
    }
}

fn read_no_impls_of<'a>(tables: &'a TableSet<'_>, krate: CrateItemKey) -> Result<surface::NoImplsOfView<'a>, TablesReadError> {
    let filter = tables.filter_view(krate).map_err(TablesReadError::Lookup)?;
    if filter.krate() != krate {
        return Err(TablesReadError::Lookup(ImplLookupError::WrongCrate {
            krate,
            record: RecordKind::NoImplsOf,
            found: filter.krate(),
        }));
    }
    Ok(filter)
}

#[inline]
fn normalize_impl_read(read: TableRead, placed: Option<PlacedCell>, impl_kind: Option<u8>) -> TableRead {
    if let (TableRead::Impls { krate, bucket }, Some(cell), Some(kind)) = (read, placed, impl_kind) {
        if bucket != ImplShelf::WHOLE_BUCKET && cell.kind == kind && cell.cell == ImplShelf::WHOLE_BUCKET {
            return TableRead::Impls { krate, bucket: ImplShelf::WHOLE_BUCKET };
        }
    }
    read
}

fn dedup_preplaced(items: &mut CapVec<(TableRead, Option<PlacedCell>)>) {
    items.sort_unstable_by(|a, b| match (a.1, b.1) {
        (Some(ca), Some(cb)) => ca.cmp(&cb).then_with(|| a.0.cmp(&b.0)),
        (Some(_), None) => core::cmp::Ordering::Less,
        (None, Some(_)) => core::cmp::Ordering::Greater,
        (None, None) => a.0.cmp(&b.0),
    });
    dedup_sorted_by(items, |a, b| match (a.1, b.1) {
        (Some(ca), Some(cb)) => ca == cb,
        (None, None) => a.0 == b.0,
        (None, Some(_)) | (Some(_), None) => false,
    });
}

#[expect(clippy::too_many_arguments, reason = "stretch base preplacement inputs, each named")]
fn build_preplaced_base<'n>(
    crate_count: usize,
    linked_crates: &[(CrateItemKey, usize)],
    krate_bytes: &[[u8; 16]],
    tables: Tables<'_, 'n>,
    keyer: &dyn ReadKeyer,
    impl_kind: Option<u8>,
    widen_foreign: bool,
    widen_own: bool,
    cache_alloc: Alloc<'static>,
) -> Result<(Covariant<'static, CapVec<(TableRead, Option<PlacedCell>)>>, Covariant<'static, CapVec<PlacedCell>>), TaskError> {
    let mut out =
        with alloc = cache_alloc { Covariant::new(CapVec::with_capacity(crate_count.saturating_add(krate_bytes.len())), cache_alloc) };
    for krate in 0..crate_count {
        let Some(key) = NamesSource::crate_key(tables, krate) else {
            continue;
        };
        let read = TableRead::Names(blaze_scope::names_cells::NameCell::Root { krate: key.prefix() });
        let placed = keyer.key(tables, read)?;
        with alloc = cache_alloc { out.push((read, placed)); }
    }
    for (&(_, krate_idx), &kb) in linked_crates.iter().zip(krate_bytes.iter()) {
        let widen_this = if krate_idx == 0 { widen_own } else { widen_foreign };
        let bucket = if widen_this { ImplShelf::WHOLE_BUCKET } else { ProbeName::UNREAD.cell };
        let read = TableRead::Impls { krate: kb, bucket };
        let placed = keyer.key(tables, read)?;
        let read = normalize_impl_read(read, placed, impl_kind);
        with alloc = cache_alloc { out.push((read, placed)); }
    }
    dedup_preplaced(&mut out);
    let mut base_cells = with alloc = cache_alloc { Covariant::new(CapVec::with_capacity(out.len()), cache_alloc) };
    for &(_, placed) in out.iter() {
        if let Some(cell) = placed {
            with alloc = cache_alloc { base_cells.push(cell); }
        }
    }
    Ok((out, base_cells))
}

impl BucketIndex {
    /// Enables stretch-level pre-placed bulk recording of `TablesCache` root, `UNREAD`, and
    /// `Probe::Trait` reads for the upcoming body check (`Recorder::seed_preplaced` at body end).
    pub(crate) fn enable_bulk_tables_cache_reads(&mut self) {
        let alloc = self.alloc;
        let cache = self.tables_cache.get_or_insert_with(|| TablesCache::empty_bulk(alloc));
        cache.bulk_enabled = true;
        cache.body_used_base = false;
        cache.body_used_traits.clear();
    }

    /// Disables bulk `TablesCache` recording (used when no `ReadKeyer` is active or `plant_drop`
    /// is set) and resets per-body pending markers.
    pub(crate) fn disable_bulk_tables_cache_reads(&mut self) {
        if let Some(cache) = self.tables_cache.as_mut() {
            cache.bulk_enabled = false;
            cache.body_used_base = false;
            cache.body_used_traits.clear();
        }
    }

    /// Flushes any `TablesCache` root, `UNREAD`, and `Probe::Trait` reads touched by the current
    /// body directly into `recorder` via `Recorder::seed_preplaced`, building each stretch-cached
    /// pre-placed slice at most once per stretch and collapsing duplicate `PlacedCell`s (rule 21).
    ///
    /// When the active `keyer` advertises adaptive per-crate `ImplBucket` widening via
    /// [`ImplShelf::WIDEN_PROBE`] (`foreign_limit`, `own_limit`), bodies touching `>= foreign_limit`
    /// distinct `Home::Any` traits seed one [`ImplShelf::WHOLE_BUCKET`] per foreign non-frozen crate
    /// (and, at `>= own_limit`, for the own crate too) instead of `O(traits × crates)` fine cells.
    pub(crate) fn flush_bulk_tables_cache_reads<'n>(
        &mut self,
        tables: Tables<'_, 'n>,
        recorder: &Recorder<'_>,
        keyer: Option<&dyn ReadKeyer>,
    ) -> Result<(), TaskError> {
        let Some(cache) = self.tables_cache.as_mut() else {
            return Ok(());
        };
        let used_base = cache.body_used_base;
        cache.body_used_base = false;
        if !cache.bulk_enabled || !cache.initialized {
            cache.body_used_traits.clear();
            return Ok(());
        }
        let Some(keyer) = keyer else {
            cache.body_used_traits.clear();
            return Ok(());
        };
        if !used_base && cache.body_used_traits.is_empty() {
            return Ok(());
        }
        let cache_alloc = cache.alloc;
        let crate_count = self.crate_state.len();
        let limits = match cache.widen_limits {
            Some(cached) => cached,
            None => {
                let probe = TableRead::Impls { krate: [0; 16], bucket: ImplShelf::WIDEN_PROBE };
                let probed = keyer
                    .key(tables, probe)?
                    .and_then(ImplShelf::decode_widen_limits)
                    .map(|(impl_kind, foreign_limit, own_limit)| WidenLimits { impl_kind, foreign_limit, own_limit });
                cache.widen_limits = Some(probed);
                probed
            }
        };
        let traits_used = u32::try_from(cache.body_used_traits.len()).unwrap_or(u32::MAX);
        if let Some(wl) = limits.filter(|wl| used_base && traits_used >= wl.own_limit) {
            if cache.preplaced_base_all_wide.is_none() {
                let (out, _) = build_preplaced_base(
                    crate_count,
                    &cache.linked_crates,
                    &cache.krate_bytes,
                    tables,
                    keyer,
                    Some(wl.impl_kind),
                    true,
                    true,
                    cache_alloc,
                )?;
                cache.preplaced_base_all_wide = Some(out);
            }
            if let Some(base) = cache.preplaced_base_all_wide.as_ref() {
                recorder.seed_preplaced(base);
            }
            cache.body_used_traits.clear();
            return Ok(());
        }
        if let Some(wl) = limits.filter(|wl| used_base && traits_used >= wl.foreign_limit) {
            if cache.preplaced_base_foreign_wide.is_none() {
                let (out, _) = build_preplaced_base(
                    crate_count,
                    &cache.linked_crates,
                    &cache.krate_bytes,
                    tables,
                    keyer,
                    Some(wl.impl_kind),
                    true,
                    false,
                    cache_alloc,
                )?;
                cache.preplaced_base_foreign_wide = Some(out);
            }
            if let Some(base) = cache.preplaced_base_foreign_wide.as_ref() {
                recorder.seed_preplaced(base);
            }
            let own_kb = cache
                .linked_crates
                .iter()
                .zip(cache.krate_bytes.iter())
                .find_map(|(&(_, idx), &kb)| (idx == 0).then_some(kb));
            if let Some(own_kb) = own_kb {
                for &trait_ in cache.body_used_traits.iter() {
                    let Some(entry) = cache.trait_any_filter.get().0.get(&trait_) else {
                        continue;
                    };
                    let read = TableRead::Impls { krate: own_kb, bucket: entry.probe_cell };
                    let placed = keyer.key(tables, read)?;
                    let normalized = normalize_impl_read(read, placed, Some(wl.impl_kind));
                    recorder.seed_preplaced_one(normalized, placed);
                    if normalized != read {
                        // Own crate has widened to `WHOLE_BUCKET`; all remaining traits are covered.
                        break;
                    }
                }
            }
            cache.body_used_traits.clear();
            return Ok(());
        }
        let impl_kind = limits.map(|wl| wl.impl_kind);
        if cache.preplaced_base.is_none() {
            let (out, base_cells) = build_preplaced_base(
                crate_count,
                &cache.linked_crates,
                &cache.krate_bytes,
                tables,
                keyer,
                impl_kind,
                false,
                false,
                cache_alloc,
            )?;
            cache.preplaced_base_cells = base_cells;
            cache.preplaced_base = Some(out);
        }
        if let Some(base) = cache.preplaced_base.as_ref() {
            recorder.seed_preplaced(base);
        }
        let base_cells = &cache.preplaced_base_cells;
        let krate_bytes = &cache.krate_bytes;
        for &trait_ in cache.body_used_traits.iter() {
            let Some(entry) = (&mut *cache.trait_any_filter).get_mut(&trait_) else {
                continue;
            };
            if entry.preplaced_reads.is_none() {
                let probe_cell = entry.probe_cell;
                let mut out = with alloc = cache_alloc { Covariant::new(CapVec::with_capacity(krate_bytes.len()), cache_alloc) };
                for &kb in krate_bytes.iter() {
                    let read = TableRead::Impls { krate: kb, bucket: probe_cell };
                    let placed = keyer.key(tables, read)?;
                    if placed.is_some_and(|cell| base_cells.binary_search(&cell).is_ok()) {
                        continue;
                    }
                    let normalized = normalize_impl_read(read, placed, impl_kind);
                    with alloc = cache_alloc { out.push((normalized, placed)); }
                }
                dedup_preplaced(&mut out);
                entry.preplaced_reads = Some(out);
            }
            if let Some(items) = entry.preplaced_reads.as_ref().filter(|items| !items.is_empty()) {
                recorder.seed_preplaced(items);
            }
        }
        cache.body_used_traits.clear();
        Ok(())
    }

    /// Replays `names.incoherent_crates()` once per body when stretch-reused.
    fn replay_incoherent<'n, S: NamesSource<'n>>(&mut self, names: S) {
        if let Some(replay) = self.body_replay.as_mut().filter(|replay| !replay.incoherent_recorded) {
            replay.incoherent_recorded = true;
            if names.incoherent_crates().is_none() {
                names.gap("which crates may write an incoherent inherent impl (the records were named no lang crates: `Records::name_lang_crates`)", None);
            }
        }
    }

    /// Replays `names.proc_macro(krate)` (`NameCell::Root`) once per body/crate when stretch-reused.
    fn replay_root<'n, S: NamesSource<'n>>(&mut self, names: S, krate: usize) {
        if self.body_replay.as_mut().is_some_and(|r| r.mark_root(krate)) {
            let _ = names.proc_macro(krate);
        }
    }

    /// Replays per-body `NameCell::Root` (`0..n`) and `Probe::UnreadTrait` reads associated with
    /// [`BucketIndex::tables_cache`], at most once per body. No-op when not stretch-reused.
    fn replay_tables_cache_reads<'n, S: NamesSource<'n>>(&mut self, names: S, work_alloc: Alloc<'static>) {
        if self.tables_cache.as_ref().is_some_and(|c| c.bulk_enabled && c.initialized) {
            if let Some(r) = self.body_replay.as_mut() {
                r.all_roots_recorded = true;
                r.unread_recorded = true;
            }
            if let Some(cache) = self.tables_cache.as_mut() {
                cache.body_used_base = true;
            }
            return;
        }
        let n = self.crate_state.len();
        if self.body_replay.as_ref().is_some_and(|r| !r.all_roots_recorded) {
            for krate in 0..n {
                self.replay_root(names, krate);
            }
            if let Some(r) = self.body_replay.as_mut() {
                r.all_roots_recorded = true;
            }
        }
        let need_unread = self.body_replay.as_mut().is_some_and(|r| {
            if r.unread_recorded {
                false
            } else {
                r.unread_recorded = true;
                true
            }
        });
        if let Some(cache) = self.tables_cache.as_ref().filter(|cache| need_unread && cache.initialized) {
            let probes = self.table_reads.get_or_insert_with(|| BucketReadUnion::new(work_alloc));
            let unread_id = probes.id(u128::from_be_bytes(ProbeName::UNREAD.cell));
            for (&(_, krate), &krate_bytes) in cache.linked_crates.iter().zip(cache.krate_bytes.iter()) {
                if probes.mark(krate, unread_id) {
                    names.impls_read(TableRead::Impls { krate: krate_bytes, bucket: ProbeName::UNREAD.cell });
                }
            }
        }
    }

    /// Replays per-body `TablesCache` and `Probe::Trait` reads for `trait_`, at most once per
    /// body/trait. No-op when not stretch-reused.
    fn replay_trait_any_filter_reads<'n, S: NamesSource<'n>>(&mut self, names: S, trait_: ItemKey, work_alloc: Alloc<'static>) {
        self.replay_tables_cache_reads(names, work_alloc);
        let need_trait = self.body_replay.as_mut().is_some_and(|r| r.any_traits_recorded.insert(trait_));
        if !need_trait {
            return;
        }
        if let Some(cache) = self.tables_cache.as_mut().filter(|cache| {
            cache.bulk_enabled && cache.initialized && cache.trait_any_filter.contains_key(&trait_)
        }) {
            with alloc = cache.body_used_traits.get().1 { cache.body_used_traits.push(trait_); }
            return;
        }
        let Some(cache) = self.tables_cache.as_ref().filter(|c| c.initialized) else { return };
        let Some(entry) = cache.trait_any_filter.get().0.get(&trait_) else { return };
        let probe_cell = entry.probe_cell;
        let probes = self.table_reads.get_or_insert_with(|| BucketReadUnion::new(work_alloc));
        let probe_id = probes.id(u128::from_be_bytes(probe_cell));
        for (&(_, krate), &krate_bytes) in cache.linked_crates.iter().zip(cache.krate_bytes.iter()) {
            if probes.mark(krate, probe_id) {
                names.impls_read(TableRead::Impls { krate: krate_bytes, bucket: probe_cell });
            }
        }
    }

    /// Replays every `NamesSource` / `Recorder` read recorded for a previously admitted question
    /// in O(K) with zero `TableSet` lookups, zero decoding, zero `ix.take` inserts, and zero
    /// sorting (rule 21).
    fn replay_cached_question<'n, S: NamesSource<'n>>(&mut self, names: S, ask: Ask, work_alloc: Alloc<'static>) {
        if self.body_replay.is_none() {
            return;
        }
        let (uses_any_filter, trait_for_filter, used_incoherent) = match ask {
            Ask::Trait(t, shape) => match self.indexed.trait_reads.get(&(t, shape)) {
                Some(entry) => (entry.uses_any_filter, Some(t), entry.replay.used_incoherent),
                None => return,
            },
            Ask::Inherent(shape) => match self.indexed.inherent_reads.get(&shape) {
                Some(entry) => (false, None, entry.replay.used_incoherent),
                None => return,
            },
        };
        if used_incoherent {
            self.replay_incoherent(names);
        }
        if let (true, Some(t)) = (uses_any_filter, trait_for_filter) {
            self.replay_trait_any_filter_reads(names, t, work_alloc);
        }
        let replay = match ask {
            Ask::Trait(t, shape) => match self.indexed.trait_reads.get(&(t, shape)) {
                Some(entry) => &entry.replay,
                None => return,
            },
            Ask::Inherent(shape) => match self.indexed.inherent_reads.get(&shape) {
                Some(entry) => &entry.replay,
                None => return,
            },
        };
        if let Some(body) = self.body_replay.as_mut() {
            for &krate in replay.root_crates.iter() {
                if body.mark_root(krate) {
                    let _ = names.proc_macro(krate);
                }
            }
        }
        for &krate in replay.incoherent_checked_crates.iter() {
            let _ = names.may_write_incoherent(krate);
        }
        if !replay.cells.is_empty() {
            let probes = self.table_reads.get_or_insert_with(|| BucketReadUnion::new(work_alloc));
            for &(krate_idx, krate_bytes, cell_bytes) in replay.cells.iter() {
                let id = probes.id(u128::from_be_bytes(cell_bytes));
                if probes.mark(krate_idx, id) {
                    names.impls_read(TableRead::Impls { krate: krate_bytes, bucket: cell_bytes });
                }
            }
        }
    }

    /// Initializes [`BucketIndex::tables_cache`] in `self.alloc` (`HEADS_STRETCH_FRAME` under
    /// stretch reuse) on the first `Home::Any` trait question, and replays per-body
    /// `NameCell::Root` (`0..n`) + `Probe::UnreadTrait` reads on subsequent bodies in the stretch.
    fn ensure_tables_cache<'n, S: NamesSource<'n>>(&mut self, names: S, tables: &TableSet<'_>, alloc: Alloc<'static>) -> Result<(), TablesReadError> {
        if self.tables_cache.as_ref().is_some_and(|c| c.initialized) {
            self.replay_tables_cache_reads(names, alloc);
            return Ok(());
        }
        let bulk_enabled = self.tables_cache.as_ref().is_some_and(|c| c.bulk_enabled);
        let cache_alloc = self.alloc;
        let n = self.crate_state.len();
        let mut linked_crates = with alloc = cache_alloc { Covariant::new(CapVec::with_capacity(n), cache_alloc) };
        let mut linked_mask = 0u64;
        for krate in 0..n {
            if !self.crate_linked(names, krate) {
                continue;
            }
            if krate < 64 {
                linked_mask |= 1u64 << krate;
            }
            let key = names.crate_key(krate).ok_or(TablesReadError::NoCrateKey { krate })?;
            with alloc = cache_alloc { linked_crates.push((key, krate)); }
        }
        if let Some(r) = self.body_replay.as_mut() {
            r.all_roots_recorded = true;
        }
        let mut krate_bytes = with alloc = cache_alloc { Covariant::new(CapVec::with_capacity(linked_crates.len()), cache_alloc) };
        let mut all_unread_reads = with alloc = cache_alloc { Covariant::new(CapVec::with_capacity(linked_crates.len()), cache_alloc) };
        let mut probes = (!bulk_enabled).then(|| self.table_reads.get_or_insert_with(|| BucketReadUnion::new(alloc)));
        let unread_id = probes.as_deref_mut().map(|p| p.id(u128::from_be_bytes(ProbeName::UNREAD.cell)));
        tables.with_any_unread(&linked_crates, |krate_ids, cached_reads| {
            for (&(_, krate), &(_, bytes)) in linked_crates.iter().zip(krate_ids.iter()) {
                with alloc = cache_alloc { krate_bytes.push(bytes); }
                if let (Some(probes), Some(unread_id)) = (probes.as_deref_mut(), unread_id) {
                    if probes.mark(krate, unread_id) {
                        names.impls_read(TableRead::Impls { krate: bytes, bucket: ProbeName::UNREAD.cell });
                    }
                }
            }
            with alloc = cache_alloc { all_unread_reads.extend_from_slice(cached_reads); }
        })?;
        if let Some(r) = self.body_replay.as_mut() {
            r.unread_recorded = true;
        }
        self.tables_cache = Some(TablesCache {
            alloc: cache_alloc,
            initialized: true,
            bulk_enabled,
            body_used_base: bulk_enabled,
            body_used_traits: Covariant::new(CapVec::new(), cache_alloc),
            linked_crates,
            krate_bytes,
            linked_mask,
            all_unread_reads,
            widen_limits: None,
            preplaced_base: None,
            preplaced_base_cells: Covariant::new(CapVec::new(), cache_alloc),
            preplaced_base_foreign_wide: None,
            preplaced_base_all_wide: None,
            trait_any_filter: Covariant::new(Map::new(), cache_alloc),
        });
        Ok(())
    }

    /// Ensures `trait_any_filter` holds `trait_` (in `cache.alloc` = `HEADS_STRETCH_FRAME` under
    /// stretch reuse), probing `NoImplsOf::may_hold_trait(lib_trait)` once across all linked
    /// crates and replaying `Probe::Trait(lib_trait)` once per body/trait into `names`.
    fn ensure_trait_any_filter<'n, S: NamesSource<'n>>(
        &mut self,
        names: S,
        trait_: ItemKey,
        lib_trait: LibKey,
        tables: &TableSet<'_>,
        alloc: Alloc<'static>,
    ) -> Result<(), TablesReadError> {
        self.ensure_tables_cache(names, tables, alloc)?;
        if self.tables_cache.as_ref().is_some_and(|c| c.trait_any_filter.contains_key(&trait_)) {
            self.replay_trait_any_filter_reads(names, trait_, alloc);
            return Ok(());
        }
        let Some(cache) = self.tables_cache.as_mut() else { return Ok(()) };
        let cache_alloc = cache.alloc;
        let bulk_enabled = cache.bulk_enabled;
        let mut probes = (!bulk_enabled).then(|| self.table_reads.get_or_insert_with(|| BucketReadUnion::new(alloc)));
        let entry = tables.with_any_trait(&cache.linked_crates, lib_trait, |krate_ids, name, cached_crates, cached_indexes, cached_reads| {
            if let Some(probes) = probes.as_deref_mut() {
                let probe_id = probes.id(u128::from_be_bytes(name.cell));
                for (&(_, krate), &(_, krate_bytes)) in cache.linked_crates.iter().zip(krate_ids.iter()) {
                    if probes.mark(krate, probe_id) {
                        names.impls_read(TableRead::Impls { krate: krate_bytes, bucket: name.cell });
                    }
                }
            }
            let crates = with alloc = cache_alloc { Covariant::new(CapVec::from_slice(cached_crates), cache_alloc) };
            let indexes = with alloc = cache_alloc { Covariant::new(CapVec::from_slice(cached_indexes), cache_alloc) };
            let reads = with alloc = cache_alloc { Covariant::new(CapVec::from_slice(cached_reads), cache_alloc) };
            TraitAnyFilter { probe_cell: name.cell, crates, indexes, reads, preplaced_reads: None }
        })?;
        with alloc = cache_alloc { cache.trait_any_filter.insert(trait_, entry); }
        if bulk_enabled {
            with alloc = cache.body_used_traits.get().1 { cache.body_used_traits.push(trait_); }
        }
        if let Some(r) = self.body_replay.as_mut() {
            r.any_traits_recorded.insert(trait_);
        }
        Ok(())
    }

    /// Files what the question `ask` at `home` can be answered from, from the impl tables
    /// `tables` (module docs): the crates `home` admits, as [`Buckets::admit_asked`] chooses
    /// them, each asked through blaze-impls' lookups at every shape `ask`'s stands for. A
    /// question asked before is not asked again; under stretch reuse its exact `Recorder` reads
    /// are replayed in O(K) via [`Self::replay_cached_question`]. Returns how many rows this call
    /// filed.
    pub fn admit_tables<'n, S: NamesSource<'n>>(&mut self, names: S, keys: &Keys, home: Homes, ask: Ask, tables: &TableSet<'_>, alloc: Alloc<'static>) -> Result<usize, AdmitError> {
        tables.ensure_readable()?;
        let asked = match ask {
            Ask::Trait(t, shape) => self.indexed.trait_reads.contains_key(&(t, shape)),
            Ask::Inherent(shape) => self.indexed.inherent_reads.contains_key(&shape),
        };
        if asked {
            self.replay_cached_question(names, ask, alloc);
            return Ok(0);
        }
        let Homes { all, bare, blanket, local: _ } = home;
        let record_replay = self.body_replay.is_some();
        let persistent = self.indexed.alloc;
        // Under stretch reuse, build and deduplicate temporary lists in `alloc` (`BODY_SCRATCH`)
        // before copying exact-sized slices into `persistent` (`HEADS_STRETCH_FRAME`) so bump
        // vector growth wastes zero bytes in the stretch frame.
        let read_alloc = if record_replay { alloc } else { persistent };
        let mut reads = Covariant::new(CapVec::new(), read_alloc);
        let mut replay_cells = Covariant::new(CapVec::new(), alloc);
        let mut replay_roots = Covariant::new(CapVec::new(), alloc);
        let mut replay_incoherent_checked = Covariant::new(CapVec::new(), alloc);
        let mut used_incoherent = false;
        if [all, bare, blanket].contains(&Home::Incoherent) {
            used_incoherent = true;
            if let Some(digest) = self.indexed.incoherent {
                self.replay_incoherent(names);
                with alloc = read_alloc { reads.push(BucketRead { krate: 0, bucket: INCOHERENT_FACT, answer: digest }); }
            } else {
                if let Some(body) = self.body_replay.as_mut() {
                    body.incoherent_recorded = true;
                }
                match names.incoherent_crates() {
                    Some((crates, digest)) => {
                        for (krate, state) in self.crate_state.as_mut_slice().iter_mut().enumerate() {
                            state.incoherent = crates.contains(&krate);
                        }
                        let answer = first8(&digest.0);
                        self.indexed.incoherent = Some(answer);
                        with alloc = read_alloc { reads.push(BucketRead { krate: 0, bucket: INCOHERENT_FACT, answer }); }
                    }
                    None => names.gap("which crates may write an incoherent inherent impl (the records were named no lang crates: `Records::name_lang_crates`)", None),
                }
            }
        }
        let (trait_, shape) = match ask {
            Ask::Trait(t, shape) => (Some(t), shape),
            Ask::Inherent(shape) => (None, shape),
        };
        // A question no bucket of which can be asked is refused by name: answered from no
        // bucket it would read "no impl", which is not what is known (D193 point 5). These were
        // a names-log gap and `Ok(0)`, so the body went on to that wrong answer.
        let shapes = asked_shapes(names, keys, shape, alloc)?;
        let lib_trait = match trait_ {
            Some(t) => Some(keys.library_in(names, t).ok_or(ImplQuestionError::NoLibraryKey { of: "the trait an impl question is about", key: t })?),
            None => None,
        };
        // When `home` admits all linked crates for a trait question, share the stretch
        // `NoImplsOf` precheck across shapes so `candidates_in` only visits matching holders.
        let uses_any_filter = matches!((trait_, lib_trait), (Some(_), Some(_))) && [all, bare, blanket].contains(&Home::Any);
        let mut crates = Covariant::new(CapVec::new(), alloc);
        let mut indexes = Covariant::new(CapVec::new(), alloc);
        if let (true, Some(t), Some(lib_t)) = (uses_any_filter, trait_, lib_trait) {
            self.ensure_trait_any_filter(names, t, lib_t, tables, alloc)?;
            if let Some(entry) = self.tables_cache.as_ref().and_then(|c| c.trait_any_filter.get().0.get(&t)) {
                with alloc = alloc {
                    crates.extend_from_slice(&entry.crates);
                    indexes.extend_from_slice(&entry.indexes);
                }
            }
        } else {
            // Fast path when all homes are narrow `Home::In(..)`: at most 6 distinct crate indices,
            // avoiding scanning all crates (48..1100) on every 1-param trait or inherent lookup.
            let homes = [all, bare, blanket];
            let all_narrow = homes.iter().all(|h| matches!(h, Home::In(..)));
            if all_narrow {
                let mut cand = [usize::MAX; 6];
                let mut len = 0usize;
                for h in homes {
                    if let Home::In(a, b) = h {
                        if let Some(slot) = cand.get_mut(len) {
                            *slot = a;
                            len += 1;
                        }
                        if let (Some(b), Some(slot)) = (b, cand.get_mut(len)) {
                            *slot = b;
                            len += 1;
                        }
                    }
                }
                if let Some(slice) = cand.get_mut(..len) {
                    slice.sort_unstable();
                    let mut prev: Option<usize> = None;
                    for &krate in slice.iter() {
                        if prev == Some(krate) || krate >= self.crate_state.len() {
                            continue;
                        }
                        prev = Some(krate);
                        if record_replay {
                            with alloc = alloc { replay_roots.push(krate); }
                        }
                        let cached_mask = self.tables_cache.as_ref().filter(|c| c.initialized).map(|c| c.linked_mask);
                        let linked = match cached_mask {
                            Some(mask) if krate < 64 => {
                                self.replay_root(names, krate);
                                (mask & (1u64 << krate)) != 0
                            }
                            Some(_) | None => self.crate_linked(names, krate),
                        };
                        if !linked {
                            continue;
                        }
                        let key = names.crate_key(krate).ok_or(TablesReadError::NoCrateKey { krate })?;
                        with alloc = alloc { crates.push(key); }
                        with alloc = alloc { indexes.push(krate); }
                    }
                }
            } else {
                // The crates asked, in index order: those `home` admits that the program links.
                for krate in 0..self.crate_state.len() {
                    if !(self.admits(all, krate) || self.admits(bare, krate) || self.admits(blanket, krate)) {
                        continue;
                    }
                    if record_replay {
                        with alloc = alloc { replay_roots.push(krate); }
                    }
                    let cached_mask = self.tables_cache.as_ref().filter(|c| c.initialized).map(|c| c.linked_mask);
                    let linked = match cached_mask {
                        Some(mask) if krate < 64 => {
                            self.replay_root(names, krate);
                            (mask & (1u64 << krate)) != 0
                        }
                        Some(_) | None => self.crate_linked(names, krate),
                    };
                    if !linked {
                        continue;
                    }
                    // Never skipped without a word: a crate the home admits whose tables are not asked
                    // would leave its impls out of the answer unseen.
                    let key = names.crate_key(krate).ok_or(TablesReadError::NoCrateKey { krate })?;
                    with alloc = alloc { crates.push(key); }
                    with alloc = alloc { indexes.push(krate); }
                }
            }
        }
        let mut filed = 0usize;
        for (width, s) in shapes.iter().enumerate() {
            if crates.is_empty() {
                break;
            }
            // A trait rejection covers every width of a numeric survey. Only holders
            // that passed the first width's trait check need the remaining heads.
            // Under `uses_any_filter`, every crate in `crates` already passed the trait check.
            let narrow = !uses_any_filter && width == 0 && shapes.len() > 1 && lib_trait.is_some();
            let remaining = RefCell::new(Covariant::new(CapVec::new(), alloc));
            // Candidates reports the holder when opening each bucket, before
            // yielding its rows. Reuse that index instead of searching all crates.
            let bucket_holder = Cell::new(usize::MAX);
            // Slots are local to a concrete shape. Its nth want is the same probe in
            // every holder, so only the first holder needs the stretch interner.
            let slots = [const { OnceCell::new() }; Probe::SLOTS];
            let ix = RefCell::new(&mut *self);
            let lookups = Cell::new(0u32);
            let rows = RefCell::new(&mut reads);
            let cells_log = RefCell::new(&mut replay_cells);
            let missing_holder = Cell::new(None);
            let note = |holder: usize, slot: usize, read: ImplRead| {
                let row = match read {
                    ImplRead::Filter { krate, probe, may_hold } => {
                        if (uses_any_filter || width != 0) && matches!(probe, Probe::Trait(_) | Probe::UnreadTrait) {
                            return;
                        }
                        let Some(&krate_idx) = indexes.as_slice().get(holder) else {
                            missing_holder.set(Some(holder));
                            return;
                        };
                        if narrow && may_hold && matches!(probe, Probe::Trait(_)) {
                            with alloc = alloc { remaining.borrow_mut().push(holder); }
                        }
                        let mut ix = ix.borrow_mut();
                        let probes = ix.table_reads.get_or_insert_with(|| BucketReadUnion::new(alloc));
                        let uncached = OnceCell::new();
                        let &(id, name) = slots.get(slot).unwrap_or(&uncached).get_or_init(|| {
                            let name = tables.probe(probe);
                            (probes.id(u128::from_be_bytes(name.cell)), name)
                        });
                        let krate = first16(krate.0);
                        let krate_bytes = krate.to_be_bytes();
                        if record_replay {
                            with alloc = alloc { cells_log.borrow_mut().push((krate_idx, krate_bytes, name.cell)); }
                        }
                        if probes.mark(krate_idx, id) {
                            names.impls_read(TableRead::Impls { krate: krate_bytes, bucket: name.cell });
                        }
                        BucketRead { krate, bucket: name.fact, answer: u64::from(may_hold) }
                    }
                    ImplRead::Directory { krate, bucket, found } => BucketRead {
                        krate: first16(krate.0),
                        bucket: bucket.mark(),
                        answer: found.map_or(0, |id| first8(&id.0)),
                    },
                    ImplRead::Bucket { krate, bucket } => {
                        bucket_holder.set(holder);
                        lookups.set(lookups.get() + 1);
                        let digest = first8(&bucket.0);
                        BucketRead { krate: first16(krate.0), bucket: digest, answer: digest }
                    }
                };
                with alloc = read_alloc { rows.borrow_mut().push(row); }
            };
            let found = match lib_trait {
                Some(t) => candidates_in(&crates, t, *s, tables),
                None => inherent_candidates_in(&crates, *s, tables),
            };
            // The first width has already filed and recorded the blanket, unread-at-any
            // and blind buckets. Every following width adds only its shaped buckets.
            let found = if width == 0 { found } else { found.only_at_shape() };
            for row in found.recording(&note) {
                let row = row.map_err(TablesReadError::Lookup)?;
                let at = bucket_holder.get();
                if !crates.as_slice().get(at).is_some_and(|c| row.impl_.is_of(*c)) {
                    return Err(TablesReadError::Crate { impl_: row.impl_ }.into());
                }
                let &krate = indexes.as_slice().get(at).ok_or(TablesReadError::Crate { impl_: row.impl_ })?;
                let filing = filing_of(names, &row)?;
                if record_replay && matches!(filing.path_self, Some(PathSelf::Inherent)) {
                    with alloc = alloc { replay_incoherent_checked.push(krate); }
                }
                ix.borrow_mut().take(names, krate, filing);
                filed += 1;
            }
            if let Some(krate) = missing_holder.get() {
                return Err(TablesReadError::NoCrateKey { krate }.into());
            }
            ix.borrow_mut().indexed.lookups += lookups.get();
            if narrow {
                let kept = remaining.into_inner();
                for (to, &from) in kept.iter().enumerate() {
                    let key = *crates.as_slice().get(from).ok_or(TablesReadError::NoCrateKey { krate: from })?;
                    let index = *indexes.as_slice().get(from).ok_or(TablesReadError::NoCrateKey { krate: from })?;
                    *crates.as_mut_slice().get_mut(to).ok_or(TablesReadError::NoCrateKey { krate: to })? = key;
                    *indexes.as_mut_slice().get_mut(to).ok_or(TablesReadError::NoCrateKey { krate: to })? = index;
                }
                crates.truncate(kept.len());
                indexes.truncate(kept.len());
            }
        }
        self.indexed.asks += 1;
        // This diagnostic counter saturates. The exact count is returned below.
        self.indexed.from_index = self.indexed.from_index.saturating_add(u32::try_from(filed).unwrap_or(u32::MAX));
        reads.sort_unstable();
        dedup_sorted(&mut reads);
        let (own, replay) = if record_replay {
            let own = with alloc = persistent { Covariant::new(CapVec::from_slice(&reads), persistent) };
            replay_cells.sort_unstable();
            dedup_sorted(&mut replay_cells);
            let cells = with alloc = persistent { Covariant::new(CapVec::from_slice(&replay_cells), persistent) };
            replay_roots.sort_unstable();
            dedup_sorted(&mut replay_roots);
            let root_crates = with alloc = persistent { Covariant::new(CapVec::from_slice(&replay_roots), persistent) };
            replay_incoherent_checked.sort_unstable();
            dedup_sorted(&mut replay_incoherent_checked);
            let incoherent_checked_crates = with alloc = persistent { Covariant::new(CapVec::from_slice(&replay_incoherent_checked), persistent) };
            (own, asked::ImplsCellReplay { cells, root_crates, incoherent_checked_crates, used_incoherent })
        } else {
            (reads, asked::ImplsCellReplay::empty_in(persistent))
        };
        match ask {
            Ask::Trait(t, shape) => {
                self.indexed.trait_reads.insert((t, shape), asked::TraitReads { own, uses_any_filter, replay });
            }
            Ask::Inherent(shape) => {
                self.indexed.inherent_reads.insert(shape, asked::InherentReads { own, replay });
            }
        }
        Ok(filed)
    }
}

/// Where a job's index files a question's impls from: the one seam the old index and the impl
/// tables stand behind (rule 78), each tested equal (tests/front2_buckets_order.rs).
pub trait BucketSource {
    /// Files what `ask` at `home` can be answered from; how many impls it filed.
    fn admit<'n, S: NamesSource<'n>>(&self, b: &mut Buckets, names: S, keys: &Keys, home: Homes, ask: Ask, alloc: Alloc<'static>) -> Result<usize, AdmitError>;
}

/// Today's index: whole crates by their rows ([`Buckets::admit`]), else the items records'
/// bucket section ([`Buckets::admit_asked`]). Deleted with them.
pub struct ItemsIndex;

impl BucketSource for ItemsIndex {
    fn admit<'n, S: NamesSource<'n>>(&self, b: &mut Buckets, names: S, keys: &Keys, home: Homes, ask: Ask, _alloc: Alloc<'static>) -> Result<usize, AdmitError> {
        let whole = b.admit(names, home);
        Ok(whole + b.admit_asked(names, keys, home, ask)?)
    }
}

impl BucketSource for TableSet<'_> {
    fn admit<'n, S: NamesSource<'n>>(&self, b: &mut Buckets, names: S, keys: &Keys, home: Homes, ask: Ask, alloc: Alloc<'static>) -> Result<usize, AdmitError> {
        b.admit_tables(names, keys, home, ask, self, alloc)
    }
}

#[cfg(test)]
mod read_id_tests {
    use blaze_ty::{ImplId, SelfShapeKey, TraitId};
    use super::{
        BucketRead, BucketReadUnion, CapVec, Cell, ContentId, Covariant, CrateItemKey,
        FRAMED_ALIGN, FramedView, Global, Held, ImplIndexError, ImplLookupError, ImplPart,
        ImplRead, ImplRecords, ImplShelf, ImplShelfOpts, ImplTables, IntTy, ItemKey,
        LayoutOwner, LibKey, NoTables, PlacedCell, Probe, RecordKind, SelfShape, Shape,
        SharedPages, ShelfError, ShelfSource, TableRead, TableSet, TablesError, UintTy, Vec,
        align_16, asked, asked_shapes_with_lib, bucket_cell, candidates_in, check_framed,
        checker_shape, dedup_sorted, delta_impl_tables, first16, first_read, framed,
        framed_with_rows, impl_tables_out, read_u32_le, row_answers, self_shape, surface,
        write_impl_tables,
    };

    #[test]
    fn arbitrary_integer_heads_match_exact_and_inferred_queries_in_both_indexes() {
        use blaze_scope::items_record::buckets::Head;

        let alloc = blaze_own::testing::heap().alloc();
        let lib = |_: ItemKey| None;
        let width = crate::must_some(core::num::NonZeroU8::new(56), "nonzero width");
        let signed = Shape::Int(IntTy::Bits(width));
        let unsigned = Shape::Uint(UintTy::Bits(width));
        for (name, shape, opposite, surface) in [
            ("i56", signed, unsigned, surface::Shape::IntBits(width)),
            ("u56", unsigned, signed, surface::Shape::UintBits(width)),
        ] {
            let row = crate::must_ok(SelfShape::new(surface), "integer shape");
            assert_eq!(self_shape(shape, &lib), Ok(row));
            assert_eq!(checker_shape(row), Ok(Some(shape)));
            assert!(row_answers(row, shape) && row_answers(row, Shape::AnyInt));
            assert!(!row_answers(row, opposite));
            assert_eq!(crate::must_ok(asked_shapes_with_lib(shape, &lib, alloc), "integer rows").as_slice(), &[row]);
            let head = Head::Named(crate::must_some(blaze_scope::builtin_type_in(name, true), "integer builtin").key);
            assert_eq!(crate::must_ok(asked::heads_of_with_lib(shape, &lib, alloc), "integer heads").as_slice(), &[(head, shape)]);
        }

        let rows = crate::must_ok(asked_shapes_with_lib(Shape::AnyInt, &lib, alloc), "inferred integer rows");
        let heads = crate::must_ok(asked::heads_of_with_lib(Shape::AnyInt, &lib, alloc), "inferred integer heads");
        // Every width 1..=128, plus the pointer-sized type, for each sign.
        assert_eq!(rows.len(), 2 * (128 + 1));
        assert_eq!(heads.len(), rows.len());
        for (i, &(head, shape)) in heads.iter().enumerate() {
            assert!(!heads[..i].iter().any(|&(h, s)| h == head || s == shape));
            assert_eq!(checker_shape(rows[i]), Ok(Some(shape)));
            assert!(row_answers(rows[i], Shape::AnyInt));
        }
    }

    #[test]
    fn two_probe_keys_with_the_same_mark_require_two_read_ids() {
        let tables = TableSet::new(blaze_own::testing::heap().alloc());
        let first = surface::BucketHash([0; 16]);
        let mut second = first;
        second.0[15] = 1;
        assert_eq!(first.mark(), second.mark());
        let a = tables.probe(Probe::Bucket(first)).cell;
        let b = tables.probe(Probe::Bucket(second)).cell;
        let mut body = BucketReadUnion::new(tables.alloc);
        let id_a = body.id(u128::from_be_bytes(a));
        let id_b = body.id(u128::from_be_bytes(b));
        assert_eq!(body.id(u128::from_be_bytes(tables.probe(Probe::Bucket(first)).cell)), id_a);
        assert_eq!(tables.probe_ids_derived(), 2);

        // The oracle compares writer-visible names. Plant the first slot on the second
        // bucket before marking it, exactly where an alias would lose its dependency.
        let collected = |second_slot| {
            let mut words = Vec::new();
            [(id_a, a), (second_slot, b)].into_iter()
                .filter_map(|(id, cell)| first_read(&mut words, id).then_some(cell))
                .collect::<Vec<_>>()
        };
        assert_eq!(collected(id_b), [first.0, second.0]);
        assert_eq!(collected(id_a), [first.0]);
        assert_ne!(collected(id_a), [first.0, second.0]);
    }

    #[test]
    fn expansion_items_share_one_bucket_union_only_inside_their_task() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut group = BucketReadUnion::new(alloc);
        let mut next = BucketReadUnion::new(alloc);
        for item in 0..3 {
            for i in 0..130u128 {
                for krate in [[1; 16], [2; 16]] {
                    let cell = TableRead::Impls { krate, bucket: i.to_be_bytes() };
                    assert_eq!(group.keep(cell), item == 0);
                    if item == 2 {
                        assert!(next.keep(cell));
                    }
                }
            }
        }
        let head = TableRead::Head { item: [1; 16], part: 0 };
        assert!(group.keep(head) && group.keep(head));
        let mut facts = BucketReadUnion::new(alloc);
        let missing = BucketRead { krate: 1, bucket: 7, answer: 0 };
        assert!(facts.keep_fact(&missing));
        assert!(!facts.keep_fact(&missing));
        assert!(facts.keep_fact(&BucketRead { answer: 1, ..missing }));
    }

    #[test]
    fn independent_pages_keep_their_own_schema_and_lifetime() {
        use blaze_own::DropWith;
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let file = crate::must_ok(blaze_zir::ZirFile::parse("fn mapped() {}"), "parse mapped function");
            let encoded = blaze_format::to_bytes(&file, blaze_format::Own(alloc));
            file.drop_with(alloc);
            let mut words = Covariant::new(CapVec::new(), alloc);
            let image = align_16(&encoded, &mut words);
            let zir = crate::must_ok(SharedPages::open_zir(image), "open ZIR page");
            assert_eq!(zir.item_name_text(0), "mapped");
            assert!(zir.tags.as_ptr().addr().wrapping_sub(image.as_ptr().addr()) < image.len());
        }
        let mut pool = blaze_ty::InternPool::new_in(alloc);
        pool.intern_ty_primitive(47);
        let pool_bytes = pool.encode_flat_aligned(alloc);
        let pool_view = crate::must_ok(SharedPages::open_pool(&pool_bytes), "open pool page");
        assert_eq!(pool_view.payload(blaze_ty::InternId::from_raw(0)), 47);

        let mut builder = blaze_ty::TraitImplIndexBuilder::new_in(alloc);
        builder.insert(TraitId(1), SelfShapeKey::BOOL, ImplId(17));
        let index_bytes = crate::must_ok(builder.build().encode_flat_aligned(alloc), "encode index");
        let index = crate::must_ok(SharedPages::open_impl_index(&index_bytes), "open index page");
        assert_eq!(index.lookup(TraitId(1), SelfShapeKey::BOOL).exact.get(0), Some(ImplId(17)));
        assert!(SharedPages::open_pool(&index_bytes).is_err());
        assert!(SharedPages::open_impl_index(&pool_bytes).is_err());
        assert!(SharedPages::open_zir(&pool_bytes).is_err());
    }

    #[test]
    fn bzimpl3_roundtrip_o1_lookup_and_single_slab_shelf() {
        let alloc = blaze_own::testing::heap().alloc();
        let krate = CrateItemKey(ContentId([0x33; 32]));
        let item = |id: u8| {
            let mut b = [0u8; 32];
            b[..8].copy_from_slice(&krate.0.0[..8]);
            b[16] = id;
            LibKey(ContentId(b))
        };
        let shape = |id: u8| crate::must_ok(SelfShape::new(surface::Shape::Def(item(id))), "valid shape");
        let rows = [
            surface::ImplRow { impl_: item(1), trait_: Some(item(100)), shape: shape(200), flags: surface::ImplFlags::NONE, header: ContentId([1; 32]) },
            surface::ImplRow { impl_: item(2), trait_: None, shape: shape(201), flags: surface::ImplFlags::NONE, header: ContentId([2; 32]) },
            surface::ImplRow { impl_: item(3), trait_: Some(item(101)), shape: SelfShape::BLANKET, flags: surface::ImplFlags::NONE, header: ContentId([3; 32]) },
        ];
        let built = crate::must_ok(surface::build_impl_index(krate, &rows, alloc), "build_impl_index");
        let mut row_idx = Covariant::new(CapVec::new(), alloc);
        for (id, r) in (50u8..).zip(&rows) {
            with alloc = alloc { row_idx.push((r.impl_, r.header, surface::BucketKey::of(r).hash(), item(id))); }
        }
        let raw = framed_with_rows(&built, &row_idx, Global);

        #[repr(align(16))]
        struct Page([u8; 16384]);
        let mut page = Page([0; 16384]);
        let mut scratch = Covariant::new(CapVec::new(), alloc);
        for shift in [1, 2, 3, 7] {
            let bytes = &mut page.0[shift..shift + raw.len()];
            bytes.copy_from_slice(&raw);
            assert_eq!(check_framed(krate, bytes), Err(ShelfError::Unaligned { krate }));
            assert_eq!(check_framed(krate, align_16(bytes, &mut scratch)), Ok(()));
            assert_eq!(align_16(&bytes[..raw.len() - 1], &mut scratch), &raw[..raw.len() - 1]);
        }
        let aligned_bytes = &mut page.0[..raw.len()];
        aligned_bytes.copy_from_slice(&raw);
        let view = crate::must_ok(SharedPages::open_buckets(krate, aligned_bytes), "valid bzimpl3");
        let base = aligned_bytes.as_ptr().addr();
        assert!(view.keys.as_bytes().as_ptr().addr().wrapping_sub(base) < aligned_bytes.len());
        assert!(view.directory().as_ptr().addr().wrapping_sub(base) < aligned_bytes.len());
        let first_length = view.toc.lengths;
        assert_eq!(view.row_index_entry(usize::MAX), None);
        assert_eq!(view.directory(), &built.directory[..]);
        assert_eq!(view.no_impls_of(), &built.no_impls_of[..]);
        assert_eq!(view.bucket_count(), built.buckets.len());
        assert_eq!(view.row_count(), rows.len());
        for b in built.buckets.iter() {
            assert_eq!(view.bucket(b.id), Some(&b.bytes[..]));
        }
        for &(ik, rd, bh, md) in row_idx.iter() {
            assert_eq!(view.find_row_index(ik), Some((rd, bh, md)));
        }

        assert!(check_framed(krate, &aligned_bytes[..raw.len() - 1]).is_err());
        aligned_bytes[first_length..first_length + 4].fill(0);
        assert_eq!(check_framed(krate, aligned_bytes), Err(ShelfError::Malformed { krate, at: first_length }));
        aligned_bytes.copy_from_slice(&raw);
        let row_at = blaze_own::blaze_int::idx(read_u32_le(aligned_bytes, 44));
        aligned_bytes.copy_within(row_at..row_at + 32, row_at + 32);
        assert_eq!(check_framed(krate, aligned_bytes),
            Err(ShelfError::Malformed { krate, at: row_at + 32 }));
        for at in [16, 32, 40, 44, 48] {
            aligned_bytes.copy_from_slice(&raw);
            aligned_bytes[at..at + 4].fill(255);
            assert!(matches!(check_framed(krate, aligned_bytes), Err(ShelfError::Malformed { .. })));
        }
        aligned_bytes.copy_from_slice(&raw);
        aligned_bytes[52..56].reverse();
        assert_eq!(check_framed(krate, aligned_bytes), Err(ShelfError::Malformed { krate, at: 52 }));

        // Put onto the workspace slab and verify reads.
        let mut shelf = ImplShelf::new(ImplShelfOpts {});
        crate::must_ok(shelf.put_framed(krate, &raw), "put_framed");
        let set = TableSet::lent(&shelf, alloc);
        assert_eq!(crate::must_ok(set.directory(krate), "dir"), &built.directory[..]);
        assert_eq!(crate::must_ok(set.no_impls_of(krate), "no_impls"), &built.no_impls_of[..]);
        for b in built.buckets.iter() {
            assert_eq!(crate::must_ok(set.bucket(krate, b.id), "bucket"), &b.bytes[..]);
        }

        // Old `bzimpl2` magic must be refused cleanly.
        assert!(matches!(check_framed(krate, b"bzimpl2\0\0\0\0\0\0\0\0\0"), Err(ShelfError::Malformed { at: 0, .. })));
    }

    #[test]
    fn shelf_proofs_are_shared_by_readers_and_expire_on_replacement() {
        let alloc = blaze_own::testing::heap().alloc();
        let krate = CrateItemKey(ContentId([0x42; 32]));
        let built = crate::must_ok(surface::build_impl_index(krate, &[], alloc), "empty index");
        let mut raw = framed(&built, Global);
        let mut shelf = ImplShelf::new(ImplShelfOpts {});
        crate::must_ok(shelf.put_framed(krate, &raw), "insert");
        let checks = Cell::new(0);
        for _ in 0..3 {
            let reader = TableSet::lent(&shelf, alloc);
            assert_eq!(reader.content_id(krate), Ok(impl_tables_out(&built)));
            assert!(reader.take_notes().is_empty());
            // SAFETY: the directory checker is the real DirectoryView::read, with
            // a counter. The same slot retains the identical immutable range.
            let view = crate::must_ok(unsafe {
                reader.open_impl(krate, ImplPart::Directory, |bytes| {
                    checks.set(checks.get() + 1);
                    surface::DirectoryView::read(bytes)
                }, |bytes| Ok(surface::DirectoryView::trusted(bytes)))
            }, "verified directory");
            assert_eq!(view.krate(), krate);
        }
        assert_eq!(checks.get(), 1);
        struct Pages<'a>(&'a [u8]);
        impl ShelfSource for Pages<'_> {
            fn framed(&self, _: CrateItemKey) -> Option<&[u8]> { Some(self.0) }
        }
        let source = Pages(crate::must_some(shelf.framed_bytes(krate), "framed bytes"));
        let shared = SharedPages::new(&source);
        let empty = ImplShelf::new(ImplShelfOpts {});
        let malformed = Pages(b"cut");
        assert!(matches!(TableSet::paged(&empty, &malformed, alloc).directory(krate),
            Err(NoTables { frame: Some(ShelfError::Malformed { at: 0, .. }), .. })));
        let missing = NoTables { krate, record: RecordKind::Directory, frame: None };
        let page = crate::must_ok(shared.open(krate, missing), "pin layout");
        let LayoutOwner::Shared(descriptor) = &page.layout else { panic!("expected shared page") };
        assert!(descriptor.digest.get().is_none(), "ordinary lookups do not hash the page");
        let expected = impl_tables_out(&built);
        for _ in 0..3 {
            let reader = TableSet::paged(&empty, &shared, alloc);
            assert_eq!(reader.content_id(krate), Ok(expected));
            assert_eq!(descriptor.digest.get(), Some(&expected));
            let Held::Paged { opened, .. } = &reader.held else { panic!("expected paged reader") };
            assert!(core::ptr::eq(crate::must_some(opened.borrow().get(&krate), "cached page").layout(), page.layout()));
            assert!(reader.take_notes().is_empty());
            // SAFETY: the directory check validates the exact range borrowed from source.
            crate::must_ok(unsafe {
                reader.open_impl(krate, ImplPart::Directory, |bytes| {
                    checks.set(checks.get() + 1);
                    surface::DirectoryView::read(bytes)
                }, |bytes| Ok(surface::DirectoryView::trusted(bytes)))
            }, "verified paged directory");
        }
        assert_eq!(checks.get(), 2, "one check per owner across all paged readers");
        drop(shared);
        let table = &shelf.tables[0];
        assert!(table.filter.get().is_none(), "the directory cannot verify a filter");
        raw[table.layout.dir_off] ^= 1;
        crate::must_ok(shelf.upsert_framed(krate, &raw), "valid framing with corrupt directory");
        let reader = TableSet::lent(&shelf, alloc);
        assert!(matches!(reader.directory_view(krate), Err(ImplLookupError::Format { record: RecordKind::Directory, .. })));
        assert_eq!(crate::must_ok(reader.filter_view(krate), "separate valid filter").krate(), krate);
    }

    #[test]
    fn upsert_framed_replaces_existing_crate_tables_on_reentry() {
        let alloc = blaze_own::testing::heap().alloc();
        let krate = CrateItemKey(ContentId([0x42; 32]));
        let item = |b: u8| {
            let mut bytes = [0u8; 32];
            bytes[..8].copy_from_slice(&krate.0.0[..8]);
            bytes[16] = b;
            LibKey(ContentId(bytes))
        };
        let shape = |id: u8| crate::must_ok(SelfShape::new(surface::Shape::Def(item(id))), "valid shape");
        let row_v1 = [surface::ImplRow {
            impl_: item(1),
            trait_: None,
            shape: shape(10),
            flags: surface::ImplFlags::NONE,
            header: ContentId([1; 32]),
        }];
        let row_v2 = [
            row_v1[0],
            surface::ImplRow {
                impl_: item(2),
                trait_: Some(item(20)),
                shape: shape(11),
                flags: surface::ImplFlags::NONE,
                header: ContentId([2; 32]),
            },
        ];
        let built_v1 = crate::must_ok(surface::build_impl_index(krate, &row_v1, alloc), "build v1");
        let built_v2 = crate::must_ok(surface::build_impl_index(krate, &row_v2, alloc), "build v2");
        let raw_v1 = framed(&built_v1, Global);
        let raw_v2 = framed(&built_v2, Global);

        let mut shelf = ImplShelf::new(ImplShelfOpts {});
        crate::must_ok(shelf.upsert_framed(krate, &raw_v1), "wave 0 upsert");
        let before = crate::must_ok(TableSet::lent(&shelf, alloc).content_id(krate), "original snapshot");
        assert_eq!(before, impl_tables_out(&built_v1));
        assert!(matches!(shelf.put_framed(krate, &raw_v2), Err(ShelfError::Twice(_))), "strict put_framed still refuses duplicates");
        crate::must_ok(shelf.upsert_framed(krate, &raw_v2), "wave 1 re-entry upsert must replace instead of failing Twice");
        assert_eq!(shelf.len(), 1);
        let set = TableSet::lent(&shelf, alloc);
        assert_ne!(before, crate::must_ok(set.content_id(krate), "replacement snapshot"));
        assert_eq!(set.content_id(krate), Ok(impl_tables_out(&built_v2)));
        assert_eq!(crate::must_ok(set.directory(krate), "dir"), &built_v2.directory[..]);
        assert_eq!(crate::must_ok(set.no_impls_of(krate), "no_impls"), &built_v2.no_impls_of[..]);
        for b in built_v2.buckets.iter() {
            assert_eq!(crate::must_ok(set.bucket(krate, b.id), "bucket"), &b.bytes[..]);
        }
    }

    #[test]
    fn any_bucket_holders_uses_inverted_index_and_preserves_rule21_reads() {
        let alloc = blaze_own::testing::heap().alloc();
        let k1 = CrateItemKey(ContentId([0x11; 32]));
        let k2 = CrateItemKey(ContentId([0x22; 32]));
        let item_in = |k: CrateItemKey, id: u8| {
            let mut b = [0u8; 32];
            b[..8].copy_from_slice(&k.0.0[..8]);
            b[16] = id;
            LibKey(ContentId(b))
        };
        let tr = item_in(k1, 90);
        let sh1 = crate::must_ok(SelfShape::new(surface::Shape::Def(item_in(k1, 80))), "sh1");
        let sh2 = crate::must_ok(SelfShape::new(surface::Shape::Def(item_in(k2, 81))), "sh2");
        let r1 = [surface::ImplRow { impl_: item_in(k1, 1), trait_: Some(tr), shape: sh1, flags: surface::ImplFlags::NONE, header: ContentId([1; 32]) }];
        let r2 = [surface::ImplRow { impl_: item_in(k2, 2), trait_: Some(tr), shape: sh2, flags: surface::ImplFlags::NONE, header: ContentId([2; 32]) }];
        let b1 = crate::must_ok(surface::build_impl_index(k1, &r1, alloc), "b1");
        let b2 = crate::must_ok(surface::build_impl_index(k2, &r2, alloc), "b2");

        let mut shelf = ImplShelf::new(ImplShelfOpts {});
        crate::must_ok(shelf.put(k2, &b2), "put k2");
        crate::must_ok(shelf.put(k1, &b1), "put k1");
        // The sorted crate index is independent of append order and both framed
        // records occupy adjacent, non-overlapping spans of the one allocation.
        let bytes2 = crate::must_some(shelf.framed_bytes(k2), "crate 2 span");
        let bytes1 = crate::must_some(shelf.framed_bytes(k1), "crate 1 span");
        assert_eq!(bytes2.as_ptr(), shelf.slab.as_ptr().cast::<u8>());
        assert_eq!(bytes2.as_ptr().wrapping_add(bytes2.len()), bytes1.as_ptr());
        assert_eq!(bytes1.len() + bytes2.len(), shelf.slab.len() * FRAMED_ALIGN);
        let set = TableSet::lent(&shelf, alloc);
        for (krate, records) in [(k1, &b1), (k2, &b2)] {
            for bucket in records.buckets.iter() {
                assert_eq!(crate::must_ok(set.bucket(krate, bucket.id), "packed bucket"), &bucket.bytes[..]);
            }
        }
        let linked = [(k1, 0usize), (k2, 1usize)];

        // A row's source is the last bucket notification, even when a preceding
        // holder passed the trait filter but had no row of the requested shape.
        let listed = [k1, k2];
        let holder = Cell::new(usize::MAX);
        let note = |at, _, read| {
            if let ImplRead::Bucket { .. } = read {
                holder.set(at);
            }
        };
        let mut found = candidates_in(&listed, tr, sh2, &set).recording(&note);
        assert_eq!(crate::must_ok(crate::must_some(found.next(), "shape in second crate"), "impl row").impl_, r2[0].impl_);
        assert_eq!(holder.get(), 1);
        assert!(found.next().is_none());

        let h1 = surface::BucketKey::of(&r1[0]).hash();
        let mut holders = Covariant::new(CapVec::new(), alloc);
        let mut reads = Covariant::new(CapVec::new(), alloc);
        crate::must_ok(set.any_bucket_holders(&linked, h1, &mut holders, &mut reads), "any_bucket_holders");
        assert_eq!(holders.as_slice(), &[(k1, 0)]);
        assert_eq!(reads.len(), 2, "Rule 21: must record TableRead::Impls for every linked crate");
        assert_eq!(reads[0], TableRead::Impls { krate: first16(k1.0).to_be_bytes(), bucket: bucket_cell(h1) });
        assert_eq!(reads[1], TableRead::Impls { krate: first16(k2.0).to_be_bytes(), bucket: bucket_cell(h1) });

        // Absent bucket returns 0 holders while still recording Rule-21 reads for every linked crate.
        let absent = surface::BucketKey::Inherent { shape: crate::must_ok(SelfShape::new(surface::Shape::Bool), "bool") }.hash();
        holders.clear();
        reads.clear();
        crate::must_ok(set.any_bucket_holders(&linked, absent, &mut holders, &mut reads), "absent bucket");
        assert!(holders.is_empty());
        assert_eq!(reads.len(), 2);
    }

    #[test]
    fn delta_impl_tables_matches_full_build_bit_for_bit() {
        use blaze_scope::graph::Sysroot;
        use blaze_scope::items_record::{ItemsRecord, encode_for};
        use blaze_scope::resolve::{CrateInput, SourceTexts, aligned, resolve_crates};
        use blaze_scope::task::Serial;
        use blaze_surface::Edition;
        use blaze_unit_graph::{Implicit, Prelude, StdIs};

        struct Single(&'static str);
        impl SourceTexts<'static> for Single {
            fn read(&self, _: usize, path: &str) -> Option<&'static str> {
                (path == "/0/src/lib.rs").then_some(self.0)
            }
        }

        let krate_key = CrateItemKey(ContentId::of("delta_impl_tables test", b"demo"));
        let make_input = || CrateInput {
            name: "demo",
            key: krate_key,
            edition: Edition::E2021,
            implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false },
            root: "/0/src/lib.rs",
            shown_from: "/0/",
            features: &[],
            deps: &[],
            cfg: &[],
            script: None,
        };
        let src_v1: &'static str = "#![no_core]\npub trait Tr {}\npub struct A;\npub struct B;\nmod m1 {\n    use super::{A, Tr};\n    impl Tr for A {}\n    impl A { pub fn f() {} }\n}\nmod m2 {\n    use super::{B, Tr};\n    impl Tr for B {}\n}\n";
        let src_v2: &'static str = "#![no_core]\npub trait Tr {}\npub struct A;\npub struct B;\npub struct C;\nmod m1 {\n    use super::{A, Tr};\n    impl Tr for A {}\n    impl A { pub fn f() {} }\n}\nmod m2 {\n    use super::{B, C, Tr};\n    impl Tr for B {}\n    impl Tr for C {}\n    impl C { pub fn g() {} }\n}\n";

        let bump = blaze_own::testing::bump();
        let alloc = blaze_own::testing::heap().alloc();
        let names_v1: &'static blaze_scope::resolve::Names<'static> =
            bump.alloc_val(crate::must_ok(resolve_crates(&[make_input()], Sysroot::default(), &Single(src_v1), &Serial, bump), "v1"));
        let names_v2: &'static blaze_scope::resolve::Names<'static> =
            bump.alloc_val(crate::must_ok(resolve_crates(&[make_input()], Sysroot::default(), &Single(src_v2), &Serial, bump), "v2"));

        // Solved Names have no items-record rows. Exercise the same serialized
        // rows that the delta task receives from the records-backed source.
        let rows_of = |names: &'static blaze_scope::resolve::Names<'static>| {
            let encoded = crate::must_ok(encode_for(names.crates()[0], false, alloc), "encode impl rows");
            let items = crate::must_ok(ItemsRecord::open(aligned(&encoded, bump), alloc), "open impl rows");
            let mut rows = with alloc = alloc { Covariant::new(CapVec::with_capacity(items.impls()), alloc) };
            for i in 0..items.impls() {
                with alloc = alloc { rows.push(crate::must_some(crate::must_ok(items.impl_at(i), "read impl"), "impl row")); }
            }
            rows
        };
        let rows_v1 = rows_of(names_v1);
        assert_eq!(rows_v1.len(), 3);
        let full_v1 = crate::must_ok(write_impl_tables(names_v1, 0, &rows_v1, alloc), "full_v1");
        let idx_v1 = ImplTables::row_index_of(&full_v1.records, &rows_v1, alloc);
        assert_eq!(idx_v1.len(), rows_v1.len());
        let mut framed_v1 = framed_with_rows(&full_v1.records, &idx_v1, Global);
        // A malformed nested record must never become a deleted impl in a
        // successful delta, even when the outer frame still checks out.
        let frame = crate::must_ok(FramedView::open_header_unaligned(krate_key, &framed_v1), "open previous frame");
        let first_bucket = blaze_own::blaze_int::idx(read_u32_le(&framed_v1, frame.toc.offsets));
        let digest_at = blaze_own::blaze_int::idx(read_u32_le(&framed_v1, 44)) + frame.row_count() * 32;
        let hash_at = digest_at + frame.row_count() * 32;
        for at in [first_bucket, frame.no_impls_off, digest_at, hash_at] {
            framed_v1[at] ^= 1;
            assert!(matches!(
                delta_impl_tables(names_v1, 0, &rows_v1, &framed_v1, &[], alloc),
                Err(TablesError::PreviousRecord(_))
            ));
            framed_v1[at] ^= 1;
        }
        let (same, same_index) = crate::must_ok(delta_impl_tables(names_v1, 0, &rows_v1, &framed_v1, &[], alloc), "reuse");
        assert_eq!(same.named.as_slice(), full_v1.named.as_slice());
        assert_eq!(same_index.as_slice(), idx_v1.as_slice());
        let duplicate = rows_v1[0];
        let repeated = [duplicate, duplicate];
        let (refused, index) = crate::must_ok(delta_impl_tables(names_v1, 0, &repeated, &framed_v1, &[], alloc), "duplicate");
        assert_eq!(refused.records.refused.as_slice(), &[ImplIndexError::DuplicateImpl { impl_: duplicate.key }]);
        assert!(index.is_empty() && refused.records.buckets.is_empty());

        let rows_v2 = rows_of(names_v2);
        assert_eq!(rows_v2.len(), 5);
        let full_v2 = crate::must_ok(write_impl_tables(names_v2, 0, &rows_v2, alloc), "full_v2");

        // Collect only `m2`'s module key as changed.
        let mut changed_mods = Covariant::new(CapVec::new(), alloc);
        for r in rows_v2.iter() {
            if idx_v1.binary_search_by_key(&r.key, |entry| entry.0).is_err() {
                with alloc = alloc { changed_mods.push(r.module); }
            }
        }
        changed_mods.sort_unstable();
        dedup_sorted(&mut changed_mods);

        let (delta_v2, delta_idx) = crate::must_ok(delta_impl_tables(names_v2, 0, &rows_v2, &framed_v1, &changed_mods, alloc), "delta_v2");
        assert_eq!(delta_v2.key, full_v2.key);
        assert_eq!(delta_v2.records.directory, full_v2.records.directory);
        assert_eq!(delta_v2.records.no_impls_of, full_v2.records.no_impls_of);
        assert_eq!(delta_v2.defines.as_slice(), full_v2.defines.as_slice());
        assert_eq!(delta_v2.records.buckets.len(), full_v2.records.buckets.len());
        for (a, b) in delta_v2.records.buckets.iter().zip(full_v2.records.buckets.iter()) {
            assert_eq!(a.id, b.id);
            assert_eq!(a.hash, b.hash);
            assert_eq!(a.bytes, b.bytes);
        }
        assert_eq!(delta_idx.len(), rows_v2.len());
    }

    #[test]
    fn impl_widen_limits_probe_codec_round_trips_and_rejects_unrelated_cells() {
        let encoded = ImplShelf::encode_widen_limits(9, 2, 32);
        assert_eq!(ImplShelf::decode_widen_limits(encoded), Some((9, 2, 32)));
        let wrong_kind = PlacedCell { kind: 9, ..encoded };
        assert_eq!(ImplShelf::decode_widen_limits(wrong_kind), None);
        let wrong_subject = PlacedCell { subject: [1; 32], ..encoded };
        assert_eq!(ImplShelf::decode_widen_limits(wrong_subject), None);
        let wrong_magic = PlacedCell { cell: ImplShelf::WIDEN_PROBE, ..encoded };
        assert_eq!(ImplShelf::decode_widen_limits(wrong_magic), None);
    }
}
