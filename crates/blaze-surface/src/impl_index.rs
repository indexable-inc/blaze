//! A crate's impl index: its impls filed in buckets, a directory of the buckets, and the
//! crate's `NoImplsOf`, each a record of its own.
//!
//! - **A bucket** (`BucketRoot`, version 1) holds the impls of one [`BucketKey`]: the impls
//!   of a trait for one self shape, a trait's blanket impls (`impl<T> Tr for T`), or the
//!   inherent impls of one shape. Its key is written once at its head (kind, trait, shape),
//!   then its rows (`StoredRow`: impl key, header hash, flags; 68 bytes), sorted by impl key,
//!   so a row is found by a binary search in place. A bucket is addressed by its content id:
//!   two crates, or two checkouts, with equal impls of a key share it.
//! - **The directory** (`DirectoryRoot`, version 1) maps each bucket's [`BucketHash`] (16
//!   bytes of a hash of its key) to the bucket's content id and row count, sorted by hash: a
//!   lookup is one binary search, and a key with no bucket is a definite miss there. Two keys
//!   of one hash are a typed refusal ([`ImplIndexError::BucketHashClash`]), so a hash names
//!   one bucket; the bucket's own key is still compared by the reader.
//! - **`NoImplsOf`** (`NoImplsRoot`, version 2) is two sorted columns of `u64`: a mark per
//!   trait the crate has an impl of ([`trait_mark`]) and a mark per bucket (the first 8 bytes
//!   of its hash). A mark absent is an exact "none": every impl puts its trait's mark and its
//!   bucket's mark in. A mark present that is another key's (two keys' marks equal) sends the
//!   reader to the directory, which answers exactly: the false positive is one wasted probe,
//!   never a wrong answer. It is 8 bytes a bucket, a seventh of the directory, so the crates a
//!   lookup cannot use are passed over on a record that stays in the page cache.
//!
//! - **What the writer did not read** is filed too, never dropped (bucket version 2,
//!   `NoImplsOf` version 2; lane BK, 2026-11-17): a trait impl whose trait path did not
//!   resolve is in [`BucketKey::UnreadTrait`] by its self shape, a header not read to trait or
//!   inherent in [`BucketKey::Blind`], and a self type not read to a shape is filed as
//!   [`SelfShape::BLANKET`] with [`ImplFlags::SELF_UNREAD`] or [`ImplFlags::SELF_NO_TYPE`]
//!   (inherent ones too, under `Inherent { BLANKET }`). While a crate holds an unread row its
//!   `NoImplsOf` rules no trait out ([`NoImplsOfView::may_hold_trait`]).
//!
//! [`build_impl_index`] takes the rows in any order and writes equal bytes for every order.
//! Adding an impl changes its one bucket, the directory and, when its trait or bucket is new
//! to the crate, `NoImplsOf`: no other bucket, and no other crate's records.

use core::fmt;
#[cfg(test)]
use core::mem::offset_of;

use blaze_format::{FormatError, Part, Record, SchemaHash, Slice, Writer, WriterOpts, schema_of};
use blaze_hash::cap::Set;
use blaze_id::{ContentId, CrateItemKey, ItemKey, Portable};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith, Int, LinearGuard};

use crate::scratch::ScratchVec;

use crate::column::{Layout, RecordBytes, at_of_record, check_increasing, wide};
use crate::crate_graph::slice_field;
use crate::impl_row::{ImplFlags, ImplRow};
use crate::shape::SelfShape;

/// The most impl rows one crate's index holds.
pub const MAX_ROWS: usize = 1 << 22;

/// The domain of a bucket key's hash.
const BUCKET_DOMAIN: &str = "blaze-impls bucket key 1";

const KIND_TRAIT: u32 = 1;
const KIND_BLANKET: u32 = 2;
const KIND_INHERENT: u32 = 3;
const KIND_UNREAD_TRAIT: u32 = 4;
const KIND_BLIND: u32 = 5;

/// 16 bytes of the hash of a [`BucketKey`]: what the directory is sorted and searched by.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct BucketHash(pub [u8; 16]);

// SAFETY: bytes of a content hash.
unsafe impl Portable for BucketHash {}

impl BucketHash {
    /// Its first 8 bytes: the bucket's mark in `NoImplsOf`.
    pub fn mark(self) -> u64 {
        let [a, b, c, d, e, f, g, h, ..] = self.0;
        u64::from_le_bytes([a, b, c, d, e, f, g, h])
    }
}

impl fmt::Display for BucketHash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&blaze_hex::Hex(&self.0), f)
    }
}

/// The mark of `trait_` in `NoImplsOf`: 8 bytes of its key's hash, past the crate prefix and
/// the inner bit, so traits of one crate do not share it.
pub fn trait_mark(trait_: ItemKey) -> u64 {
    let bytes = trait_.0.0;
    u64::from_le_bytes([
        bytes[16], bytes[17], bytes[18], bytes[19], bytes[20], bytes[21], bytes[22], bytes[23],
    ])
}

/// What a bucket files: the key of a lookup.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum BucketKey {
    /// The impls of a trait for one self shape (never a blanket's or a placeholder's).
    Trait { trait_: ItemKey, shape: SelfShape },
    /// A trait's blanket impls.
    Blanket { trait_: ItemKey },
    /// The inherent impls of one self shape; under [`SelfShape::BLANKET`], those whose self
    /// type was not read to a shape ([`ImplFlags::SELF_UNREAD`], [`ImplFlags::SELF_NO_TYPE`]).
    Inherent { shape: SelfShape },
    /// The trait impls whose trait path the writer did not resolve ([`ImplFlags::TRAIT_UNREAD`]),
    /// by their self shape ([`SelfShape::BLANKET`] where that was not read either): a
    /// candidate of every trait question at that shape.
    UnreadTrait { shape: SelfShape },
    /// The impls whose header was not read far enough to tell a trait impl from an inherent
    /// one ([`ImplFlags::BLIND`]): a candidate of every question.
    Blind,
}

// SAFETY: keys and a shape, each `Portable`.
unsafe impl Portable for BucketKey {}

impl BucketKey {
    /// The bucket `row` is filed in.
    pub fn of(row: &ImplRow) -> BucketKey {
        if row.flags.contains(ImplFlags::BLIND) {
            return BucketKey::Blind;
        }
        if row.flags.contains(ImplFlags::TRAIT_UNREAD) {
            return BucketKey::UnreadTrait { shape: row.shape };
        }
        match row.trait_ {
            Some(trait_) if row.shape.is_blanket() => BucketKey::Blanket { trait_ },
            Some(trait_) => BucketKey::Trait { trait_, shape: row.shape },
            None => BucketKey::Inherent { shape: row.shape },
        }
    }

    /// Its kind, trait and shape as a bucket's head holds them: zeros for no trait.
    fn parts(self) -> (u32, [u8; 32], [u8; 32]) {
        match self {
            BucketKey::Trait { trait_, shape } => (KIND_TRAIT, trait_.0.0, shape.to_bytes()),
            BucketKey::Blanket { trait_ } => (KIND_BLANKET, trait_.0.0, SelfShape::BLANKET.to_bytes()),
            BucketKey::Inherent { shape } => (KIND_INHERENT, [0; 32], shape.to_bytes()),
            BucketKey::UnreadTrait { shape } => (KIND_UNREAD_TRAIT, [0; 32], shape.to_bytes()),
            BucketKey::Blind => (KIND_BLIND, [0; 32], SelfShape::BLANKET.to_bytes()),
        }
    }

    /// The key a bucket's head holds, refused when no key writes it.
    fn from_parts(kind: u32, trait_: [u8; 32], shape: [u8; 32]) -> Option<BucketKey> {
        let shape = SelfShape::from_bytes(shape).ok()?;
        let trait_key = ItemKey(ContentId(trait_));
        match kind {
            KIND_TRAIT if !shape.files_no_impl() => Some(BucketKey::Trait { trait_: trait_key, shape }),
            KIND_BLANKET if shape.is_blanket() => Some(BucketKey::Blanket { trait_: trait_key }),
            KIND_INHERENT if trait_ == [0; 32] && shape != SelfShape::PLACEHOLDER => {
                Some(BucketKey::Inherent { shape })
            }
            KIND_UNREAD_TRAIT if trait_ == [0; 32] && shape != SelfShape::PLACEHOLDER => {
                Some(BucketKey::UnreadTrait { shape })
            }
            KIND_BLIND if trait_ == [0; 32] && shape.is_blanket() => Some(BucketKey::Blind),
            _ => None,
        }
    }

    /// The trait it files impls of, none for inherent impls and unread ones.
    pub fn trait_(self) -> Option<ItemKey> {
        match self {
            BucketKey::Trait { trait_, .. } | BucketKey::Blanket { trait_ } => Some(trait_),
            BucketKey::Inherent { .. } | BucketKey::UnreadTrait { .. } | BucketKey::Blind => None,
        }
    }

    /// The self shape of its rows.
    pub fn shape(self) -> SelfShape {
        match self {
            BucketKey::Trait { shape, .. } | BucketKey::Inherent { shape } | BucketKey::UnreadTrait { shape } => shape,
            BucketKey::Blanket { .. } | BucketKey::Blind => SelfShape::BLANKET,
        }
    }

    /// Whether its rows' trait is not known ([`BucketKey::UnreadTrait`], [`BucketKey::Blind`]):
    /// a crate holding one is never passed over by its `NoImplsOf`'s trait column alone.
    pub fn is_unread(self) -> bool {
        matches!(self, BucketKey::UnreadTrait { .. } | BucketKey::Blind)
    }

    /// The hash the directory finds it by: of its kind, trait and shape.
    pub fn hash(self) -> BucketHash {
        let (kind, trait_, shape) = self.parts();
        let mut bytes = [0u8; 68];
        bytes[..4].copy_from_slice(&kind.to_le_bytes());
        bytes[4..36].copy_from_slice(&trait_);
        bytes[36..].copy_from_slice(&shape);
        let id = ContentId::of(BUCKET_DOMAIN, &bytes);
        let mut hash = [0u8; 16];
        hash.copy_from_slice(&id.0[..16]);
        BucketHash(hash)
    }
}

/// Why a hash cannot identify a single verified bucket.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BucketConflict {
    Keys { first: ItemKey, second: ItemKey },
    InvalidRecord,
    ContentIdMismatch,
    MetadataMismatch,
    ConflictingRecords,
}

/// Why rows are not a crate's impl index ([`ImplIndexError::TooManyRows`],
/// [`ImplIndexError::BucketHashClash`]), or why one row is left out of it (the others, each
/// naming its impl, in [`CrateImpls::refused`]): one refused impl is a finding on that impl,
/// never an empty index for the crate.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ImplIndexError {
    TooManyRows { krate: CrateItemKey, count: usize },
    /// An impl whose key is not of the crate whose index is built. For an invalid
    /// owner with the reserved zero prefix, the crate key itself stands in for the
    /// item key because even an empty index must reject that owner.
    ForeignImpl { krate: CrateItemKey, impl_: ItemKey },
    /// Every fresh row of a duplicate key is left out. A collision with a surviving
    /// bucket rejects the merge because omitting its row would change the bucket ID.
    DuplicateImpl { impl_: ItemKey },
    /// An impl for a placeholder: a goal's shape, which no impl's self type simplifies to.
    PlaceholderSelf { impl_: ItemKey },
    /// `impl<T> T { .. }`: an inherent impl for a parameter (rustc's E0118).
    InherentBlanket { impl_: ItemKey },
    /// An inherent impl with a flag only a trait impl has (`unsafe`, `!`, `default`, a
    /// reservation, a derive). `const impl Type { .. }` is an inherent impl's own form.
    InherentFlags { impl_: ItemKey, flags: ImplFlags },
    /// The hash has conflicting keys or inconsistent record claims.
    BucketHashClash { hash: BucketHash, why: BucketConflict },
    /// What the writer read of a header, said in flags that do not go together: a self type
    /// both read and not read to a shape, an unread row with a trait, a why on a read row.
    ReadFlags { impl_: ItemKey, flags: ImplFlags },
}

/// The flags an inherent impl may have: `const impl Type { .. }`, and a self type not read to a
/// shape.
const INHERENT_FLAGS: ImplFlags =
    ImplFlags::CONST.union(ImplFlags::SELF_UNREAD).union(ImplFlags::SELF_NO_TYPE);

impl fmt::Display for ImplIndexError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ImplIndexError::TooManyRows { krate, count } => write!(
                f,
                "the crate {krate:x} has {count} impls, past the impl index's bound of {MAX_ROWS}"
            ),
            ImplIndexError::ForeignImpl { krate, impl_ } => {
                if krate.prefix() == [0; 8] {
                    return write!(f, "the impl index's crate {krate:x} has the reserved zero prefix");
                }
                write!(f, "the impl {impl_:x} is not of the crate {krate:x} whose impl index is built")
            }
            ImplIndexError::DuplicateImpl { impl_ } => {
                write!(f, "the impl {impl_:x} is given to the impl index twice")
            }
            ImplIndexError::PlaceholderSelf { impl_ } => write!(
                f,
                "the impl {impl_:x} has a placeholder for its self shape, which only a goal's has"
            ),
            ImplIndexError::InherentBlanket { impl_ } => write!(
                f,
                "the inherent impl {impl_:x} is for a type parameter (E0118): no shape files it"
            ),
            ImplIndexError::InherentFlags { impl_, flags } => write!(
                f,
                "the inherent impl {impl_:x} has the flags {:#x}, which only a trait impl has",
                flags.bits()
            ),
            ImplIndexError::BucketHashClash { hash, why } => {
                write!(f, "invalid impl bucket {hash}: {why:?}")
            }
            ImplIndexError::ReadFlags { impl_, flags } => write!(
                f,
                "the impl {impl_:x} has the flags {:#x}: what its header's writer read does not go together",
                flags.bits()
            ),
        }
    }
}

impl core::error::Error for ImplIndexError {}

blaze_format::record! {
    #[derive(Clone, Copy, Debug)]
    struct StoredRow: 1 {
        impl_: ContentId,
        header: ContentId,
        flags: u32,
    }
}

blaze_format::record! {
    #[derive(Clone, Copy)]
    struct BucketRoot: 1 {
        hash: [u8; 16],
        trait_: ContentId,
        shape: [u8; 32],
        kind: u32,
        rows: Slice<StoredRow>,
    }
}

type BucketRootOffsets = crate::RecordOffsets<
    BucketRoot, { blaze_format::declared::Reflected::<BucketRoot>::COUNT },
>;

blaze_format::record! {
    #[derive(Clone, Copy, Debug)]
    struct DirEntry: 1 {
        hash: [u8; 16],
        bucket: ContentId,
        rows: u32,
        kind: u32,
    }
}

blaze_format::record! {
    #[derive(Clone, Copy)]
    struct DirectoryRoot: 1 {
        krate: ContentId,
        entries: Slice<DirEntry>,
    }
}

type DirectoryRootOffsets = crate::RecordOffsets<
    DirectoryRoot, { blaze_format::declared::Reflected::<DirectoryRoot>::COUNT },
>;

blaze_format::record! {
    #[derive(Clone, Copy)]
    struct NoImplsRoot: 2 {
        krate: ContentId,
        traits: Slice<u64>,
        buckets: Slice<u64>,
        /// How many rows of the crate's are [`ImplFlags::TRAIT_UNREAD`]: while any is, the
        /// trait column rules no trait out.
        unread_trait: u32,
        /// How many rows of the crate's are [`ImplFlags::BLIND`].
        blind: u32,
    }
}

type NoImplsRootOffsets = crate::RecordOffsets<
    NoImplsRoot, { blaze_format::declared::Reflected::<NoImplsRoot>::COUNT },
>;

/// The schema of an impl bucket's buffer. Version 2 (lane BK, 2026-11-17): the bucket kinds
/// [`BucketKey::UnreadTrait`] and [`BucketKey::Blind`], inherent rows under
/// [`SelfShape::BLANKET`], and the flags of what the writer read ([`ImplFlags::BARE`] on).
pub const BUCKET_SCHEMA: SchemaHash =
    schema_of(&[Part::Str("ImplBucket"), Part::U64(2), Part::Schema(BucketRoot::SCHEMA)]);

/// The schema of an impl directory's buffer.
pub const DIRECTORY_SCHEMA: SchemaHash =
    schema_of(&[Part::Str("ImplDirectory"), Part::U64(1), Part::Schema(DirectoryRoot::SCHEMA)]);

/// The schema of a `NoImplsOf` buffer. Version 2: the counts of unread rows.
pub const NO_IMPLS_SCHEMA: SchemaHash =
    schema_of(&[Part::Str("NoImplsOf"), Part::U64(2), Part::Schema(NoImplsRoot::SCHEMA)]);

/// One bucket a build wrote: its content id (what the directory names it by), its key and
/// its buffer.
#[derive(Clone, Debug)]
pub struct Bucket<'a> {
    pub id: ContentId,
    pub hash: BucketHash,
    pub key: BucketKey,
    pub bytes: RecordBytes<'a>,
}

/// A Crate's impl index as [`build_impl_index`] writes it: three kinds of record, each a
/// buffer of its own. The buckets are in the directory's order.
#[blaze::linear]
#[derive(Debug)]
pub struct CrateImpls<'a> {
    pub directory: RecordBytes<'a>,
    pub no_impls_of: RecordBytes<'a>,
    pub buckets: Vec<Bucket<'a>>,
    /// The rows left out, each a finding on its impl, by impl key: the index holds the rest.
    pub refused: Vec<ImplIndexError>,
}

impl DropWith<Alloc<'_>> for CrateImpls<'_> {
    fn drop_with(self, alloc: Alloc<'_>) {
        let Self { directory: _directory, no_impls_of: _no_impls_of, buckets, refused } = self;
        buckets.drop_with(alloc);
        refused.drop_with(alloc);
    }
}

/// A previously encoded impl bucket claimed for [`VerifiedReuseBucket::verify`].
///
/// Verified buckets copy their `BucketRoot` bytes and `ContentId` verbatim without re-encoding,
/// while contributing their `BucketKey` trait/bucket marks and unread row counts to
/// the rebuilt `DirectoryRoot` and `NoImplsRoot`.
#[derive(Clone, Copy, Debug)]
pub struct ReuseBucket<'a> {
    pub hash: BucketHash,
    pub key: BucketKey,
    pub id: ContentId,
    pub rows: u32,
    pub bytes: &'a [u8],
}

/// An immutable bucket whose bytes, content ID, header and rows agree.
/// Crate ownership and uniqueness across buckets are checked at each merge.
#[derive(Clone, Copy, Debug)]
pub struct VerifiedReuseBucket<'a> {
    raw: ReuseBucket<'a>,
    view: BucketView<'a>,
}

impl<'a> VerifiedReuseBucket<'a> {
    /// Validate a directory claim once, before inspecting or reusing its rows.
    pub fn verify(rb: ReuseBucket<'a>) -> Result<Self, ImplIndexError> {
        let conflict = |why| ImplIndexError::BucketHashClash { hash: rb.hash, why };
        let view = BucketView::read(rb.bytes).map_err(|_| conflict(BucketConflict::InvalidRecord))?;
        let verified = Self::from_verified(view)?;
        if verified.id() != rb.id {
            return Err(conflict(BucketConflict::ContentIdMismatch));
        }
        if view.key() != rb.key || view.hash() != rb.hash || verified.raw.rows != rb.rows {
            return Err(conflict(BucketConflict::MetadataMismatch));
        }
        Ok(verified)
    }

    /// Hash the exact bytes accepted by the reader without decoding them again.
    pub fn from_verified(view: BucketView<'a>) -> Result<Self, ImplIndexError> {
        let hash = view.hash();
        let rows = u32::try_from(view.len()).map_err(|_| ImplIndexError::BucketHashClash {
            hash,
            why: BucketConflict::InvalidRecord,
        })?;
        let bytes = view.buffer;
        let raw = ReuseBucket { hash, key: view.key(), id: blaze_format::buffer_id(bytes), rows, bytes };
        Ok(Self { raw, view })
    }

    pub fn id(&self) -> ContentId {
        self.raw.id
    }

    pub fn view(&self) -> BucketView<'a> {
        self.view
    }
}

/// Delay opening untrusted records until the merge decides which claims matter.
trait BucketClaim<'a> {
    fn raw(&self) -> &ReuseBucket<'a>;
    fn verified(&self) -> Result<VerifiedReuseBucket<'a>, ImplIndexError>;

    fn validate(&self, krate: CrateItemKey) -> Result<BucketView<'a>, ImplIndexError> {
        let rb = self.raw();
        if wide(rb.rows) > MAX_ROWS {
            return Err(ImplIndexError::TooManyRows { krate, count: wide(rb.rows) });
        }
        let view = self.verified()?.view();
        // The reader proves the whole bucket has one nonzero crate prefix.
        let first = view.rows.first().ok_or(ImplIndexError::BucketHashClash {
            hash: rb.hash,
            why: BucketConflict::InvalidRecord,
        })?;
        let impl_ = ItemKey(first.impl_);
        if !impl_.is_of(krate) {
            return Err(ImplIndexError::ForeignImpl { krate, impl_ });
        }
        Ok(view)
    }
}

impl<'a> BucketClaim<'a> for ReuseBucket<'a> {
    fn raw(&self) -> &ReuseBucket<'a> {
        self
    }

    fn verified(&self) -> Result<VerifiedReuseBucket<'a>, ImplIndexError> {
        VerifiedReuseBucket::verify(*self)
    }
}

impl<'a> BucketClaim<'a> for VerifiedReuseBucket<'a> {
    fn raw(&self) -> &ReuseBucket<'a> {
        &self.raw
    }

    fn verified(&self) -> Result<VerifiedReuseBucket<'a>, ImplIndexError> {
        Ok(*self)
    }
}

/// Planted-bug control for incremental bucket reuse (Rule 43).
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DeltaPlant {
    None,
    /// Reuses a previous bucket even when its hash is in `dirty_buckets`.
    SkipDirtyCheck,
}

impl<'a> CrateImpls<'a> {
    /// Incremental impl index builder accepting pre-encoded untouched bucket tuples
    /// `(hash, key, id, rows, bytes)` alongside dirty rows and dirty bucket hashes.
    /// For records already verified, use [`Self::build_with_verified_reuse`].
    pub fn build_with_reuse<'b>(
        krate: CrateItemKey,
        dirty_rows: &[ImplRow],
        reused: &[(BucketHash, BucketKey, ContentId, u32, &'b [u8])],
        dirty_buckets: &[BucketHash],
        alloc: Alloc<'a>,
    ) -> Result<CrateImpls<'a>, ImplIndexError> {
        let items = ScratchVec::from_iter_in(
            reused.iter().map(|&(hash, key, id, rows, bytes)| ReuseBucket { hash, key, id, rows, bytes }),
            alloc,
        );
        build_impl_index_with_reuse(krate, dirty_rows, &items, dirty_buckets, alloc)
    }

    /// Merge validated buckets without hashing their bytes or decoding their rows again.
    pub fn build_with_verified_reuse(
        krate: CrateItemKey,
        dirty_rows: &[ImplRow],
        reused: &[VerifiedReuseBucket<'_>],
        dirty_buckets: &[BucketHash],
        alloc: Alloc<'a>,
    ) -> Result<CrateImpls<'a>, ImplIndexError> {
        build_impl_index_with_reuse_inner(krate, dirty_rows, reused, dirty_buckets, alloc, false)
    }
}

/// Refuses `row` as a row of `krate`'s index.
fn check_row(krate: CrateItemKey, row: &ImplRow) -> Result<(), ImplIndexError> {
    let impl_ = row.impl_;
    if !impl_.is_of(krate) {
        return Err(ImplIndexError::ForeignImpl { krate, impl_ });
    }
    check_header(row)
}

fn check_header(row: &ImplRow) -> Result<(), ImplIndexError> {
    let impl_ = row.impl_;
    if row.shape == SelfShape::PLACEHOLDER {
        return Err(ImplIndexError::PlaceholderSelf { impl_ });
    }
    let flags = row.flags;
    let self_unread = flags.contains(ImplFlags::SELF_UNREAD);
    let self_no_type = flags.contains(ImplFlags::SELF_NO_TYPE);
    let trait_unread = flags.contains(ImplFlags::TRAIT_UNREAD);
    let blind = flags.contains(ImplFlags::BLIND);
    let refused = row.trait_.map_or(false, |key| key.crate_prefix() == [0; 8])
        || (self_unread && self_no_type)
        // A self type not read to a shape is filed as for any type.
        || ((self_unread || self_no_type) && !row.shape.is_blanket())
        // An unread row has no trait, and is one kind of unread.
        || ((trait_unread || blind) && row.trait_.is_some())
        || (trait_unread && blind)
        // A blind row has no self shape read either.
        || (blind && (!row.shape.is_blanket() || self_no_type))
        // A why only on an unread row.
        || (flags.why() != 0 && !trait_unread && !blind)
        // `BARE` is a trait's, read or unread.
        || (flags.contains(ImplFlags::BARE) && row.trait_.is_none() && !trait_unread);
    if refused {
        return Err(ImplIndexError::ReadFlags { impl_, flags });
    }
    if trait_unread || blind {
        return Ok(());
    }
    if row.trait_.is_none() {
        if row.is_param_self() {
            return Err(ImplIndexError::InherentBlanket { impl_ });
        }
        if !INHERENT_FLAGS.contains(row.flags) {
            return Err(ImplIndexError::InherentFlags { impl_, flags: row.flags });
        }
    }
    Ok(())
}

/// `krate`'s impl index of `rows`, in any order, its buffers in `alloc`: equal bytes for
/// every order of the same rows. A row [`check_row`] refuses, or an impl given twice, is
/// left out and named in [`CrateImpls::refused`]; only a reserved crate prefix or a bound of the whole index
/// ([`ImplIndexError::TooManyRows`], [`ImplIndexError::BucketHashClash`]) refuses it all.
pub fn build_impl_index<'a>(
    krate: CrateItemKey,
    rows: &[ImplRow],
    alloc: Alloc<'a>,
) -> Result<CrateImpls<'a>, ImplIndexError> {
    build_impl_index_with_reuse(krate, rows, &[], &[], alloc)
}

/// Builds `krate`'s impl index incrementally from `dirty_rows` and previously encoded `reused`
/// buckets. Surviving records and competing claims for one hash are verified before
/// reuse. An impl shared across output buckets refuses the merge because dropping a
/// row from a reused bucket would invalidate its content ID. Any bucket whose hash
/// appears in `dirty_buckets` is rebuilt from `dirty_rows` (or
/// omitted if all its rows were removed).
pub fn build_impl_index_with_reuse<'a, 'b>(
    krate: CrateItemKey,
    dirty_rows: &[ImplRow],
    reused: &[ReuseBucket<'b>],
    dirty_buckets: &[BucketHash],
    alloc: Alloc<'a>,
) -> Result<CrateImpls<'a>, ImplIndexError> {
    build_impl_index_with_reuse_inner(krate, dirty_rows, reused, dirty_buckets, alloc, false)
}

#[cfg(test)]
fn build_impl_index_with_reuse_planted<'a, 'b>(
    krate: CrateItemKey,
    dirty_rows: &[ImplRow],
    reused: &[ReuseBucket<'b>],
    dirty_buckets: &[BucketHash],
    alloc: Alloc<'a>,
    plant: DeltaPlant,
) -> Result<CrateImpls<'a>, ImplIndexError> {
    let skip_dirty = plant == DeltaPlant::SkipDirtyCheck;
    build_impl_index_with_reuse_inner(krate, dirty_rows, reused, dirty_buckets, alloc, skip_dirty)
}

fn build_impl_index_with_reuse_inner<'a, 'b, C: BucketClaim<'b>>(
    krate: CrateItemKey,
    dirty_rows: &[ImplRow],
    reused: &[C],
    dirty_buckets: &[BucketHash],
    alloc: Alloc<'a>,
    skip_dirty: bool,
) -> Result<CrateImpls<'a>, ImplIndexError> {
    if krate.prefix() == [0; 8] {
        return Err(ImplIndexError::ForeignImpl { krate, impl_: ItemKey(krate.0) });
    }
    if dirty_rows.len() > MAX_ROWS {
        return Err(ImplIndexError::TooManyRows { krate, count: dirty_rows.len() });
    }
    with alloc = alloc {
        build_impl_records(krate, dirty_rows, reused, dirty_buckets, skip_dirty)
    }
}

fn build_impl_records<'a, 'b, C: BucketClaim<'b>>(
    krate: CrateItemKey,
    dirty_rows: &[ImplRow],
    reused: &[C],
    dirty_buckets: &[BucketHash],
    skip_dirty: bool,
) -> Result<CrateImpls<'a>, ImplIndexError> using alloc: Alloc<'a> {
    let mut dirty_sorted: ScratchVec<'a, BucketHash> = ScratchVec::with_capacity_in(dirty_buckets.len(), alloc);
    dirty_sorted.extend_from_iter(dirty_buckets.iter().copied());
    dirty_sorted.sort_unstable();
    dirty_sorted.dedup();

    // The rows by impl key: a key given twice is refused whole, whichever row came first.
    let mut sorted: ScratchVec<'a, ImplRow> = ScratchVec::with_capacity_in(dirty_rows.len(), alloc);
    sorted.extend_from_iter(dirty_rows.iter().copied());
    sorted.sort_unstable();
    let mut kept: ScratchVec<'a, ImplRow> = ScratchVec::with_capacity_in(dirty_rows.len(), alloc);
    let mut refused = LinearGuard::new(Vec::new(), |v: Vec<ImplIndexError>| v.drop_with(alloc));
    let mut reused_keys = LinearGuard::new(Set::<ItemKey>::new(), |keys: Set<ItemKey>| keys.drop_with(alloc));
    let mut pending = sorted.iter().peekable();
    while let Some(row) = pending.next() {
        let checked = if pending.next_if(|next| next.impl_ == row.impl_).is_some() {
            while pending.next_if(|next| next.impl_ == row.impl_).is_some() {}
            Err(ImplIndexError::DuplicateImpl { impl_: row.impl_ })
        } else {
            check_row(krate, row)
        };
        match checked {
            Ok(()) => kept.push(*row),
            Err(error) => {
                refused.push(error);
                // A surviving bucket must never restore a refused dirty key.
                if !reused.is_empty() {
                    reused_keys.insert(row.impl_);
                }
            }
        }
    }
    sorted.free();
    let rows = &kept[..];
    // Every row with its bucket, by the bucket's hash and then the impl's key.
    let mut keyed: ScratchVec<'a, (BucketHash, BucketKey, ImplRow)> =
        ScratchVec::with_capacity_in(rows.len(), alloc);
    keyed.extend_from_iter(rows.iter().map(|row| {
        let key = BucketKey::of(row);
        (key.hash(), key, *row)
    }));
    keyed.sort_unstable_by(|a, b| (a.0, a.2.impl_).cmp(&(b.0, b.2.impl_)));

    // Group dirty rows into (hash, key, range_start, range_end) runs while checking hash clashes.
    let mut groups: ScratchVec<'a, (BucketHash, BucketKey, usize, usize)> = ScratchVec::new_in(alloc);
    let mut start = 0;
    while start < keyed.len() {
        let (hash, key, first) = keyed[start];
        let mut end = start + 1;
        while end < keyed.len() && keyed[end].0 == hash {
            if keyed[end].1 != key {
                return Err(ImplIndexError::BucketHashClash {
                    hash,
                    why: BucketConflict::Keys { first: first.impl_, second: keyed[end].2.impl_ },
                });
            }
            end += 1;
        }
        groups.push((hash, key, start, end));
        start = end;
    }

    // A lone superseded record contributes no bytes. Competing claims must still
    // agree, even for a dirty hash, before they can be treated as one bucket.
    let mut claims = ScratchVec::from_iter_in(reused.iter(), alloc);
    claims.sort_unstable_by_key(|claim| claim.raw().hash);
    let mut kept_reused = ScratchVec::new_in(alloc);
    let mut total_rows = rows.len();
    let mut pending_groups = groups.iter().peekable();
    for run in claims.as_slice().chunk_by(|a, b| a.raw().hash == b.raw().hash) {
        let Some((&claim, rest)) = run.split_first() else { continue };
        let rb = claim.raw();
        while pending_groups.next_if(|group| group.0 < rb.hash).is_some() {}
        let fresh = pending_groups.next_if(|group| group.0 == rb.hash);
        if fresh.is_some_and(|group| group.1 != rb.key) {
            return Err(ImplIndexError::BucketHashClash {
                hash: rb.hash,
                why: BucketConflict::MetadataMismatch,
            });
        }
        let replaced = !skip_dirty && (fresh.is_some() || dirty_sorted.binary_search(&rb.hash).is_ok());
        if replaced && rest.is_empty() {
            continue;
        }
        let view = claim.validate(krate)?;
        for other in rest {
            other.validate(krate)?;
            if other.raw().bytes != rb.bytes {
                return Err(ImplIndexError::BucketHashClash {
                    hash: rb.hash,
                    why: BucketConflict::ConflictingRecords,
                });
            }
        }
        if replaced {
            continue;
        }
        total_rows = total_rows.checked_add(view.len())
            .ok_or(ImplIndexError::TooManyRows { krate, count: usize::MAX })?;
        if total_rows > MAX_ROWS {
            return Err(ImplIndexError::TooManyRows { krate, count: total_rows });
        }
        for stored in view.rows {
            let impl_ = ItemKey(stored.impl_);
            if !reused_keys.insert(impl_) {
                return Err(ImplIndexError::DuplicateImpl { impl_ });
            }
        }
        kept_reused.push(*rb);
    }
    claims.free();
    dirty_sorted.free();

    let est_buckets = groups.len().checked_add(kept_reused.len())
        .ok_or(ImplIndexError::TooManyRows { krate, count: usize::MAX })?;
    let mut buckets = LinearGuard::new(Vec::with_capacity(est_buckets), |v: Vec<Bucket<'a>>| v.drop_with(alloc));
    let mut entries: ScratchVec<'a, DirEntry> = ScratchVec::with_capacity_in(est_buckets, alloc);
    let mut stored: ScratchVec<'a, StoredRow> = ScratchVec::new_in(alloc);
    let mut traits: ScratchVec<'a, u64> = ScratchVec::with_capacity_in(est_buckets, alloc);
    let mut unread = Unread { trait_: 0, blind: 0 };

    let mut gi = 0usize;
    let mut ri = 0usize;
    while gi < groups.len() || ri < kept_reused.len() {
        let take_reuse = match (groups.get(gi), kept_reused.get(ri)) {
            (Some(&(gh, ..)), Some(rb)) => {
                // Only the planted dirty-check omission keeps both copies.
                if gh == rb.hash {
                    gi += 1;
                }
                gh >= rb.hash
            }
            (Some(_), None) => false,
            (None, Some(_)) => true,
            (None, None) => break,
        };
        let count = if take_reuse {
            kept_reused[ri].rows
        } else {
            let (_, _, start, end) = groups[gi];
            u32::try_from(end - start).map_err(|_| ImplIndexError::TooManyRows { krate, count: end - start })?
        };
        let (hash, key, id, bytes) = if take_reuse {
            let rb = kept_reused[ri];
            ri += 1;
            let mut bytes = RecordBytes::with_capacity_in(rb.bytes.len(), alloc);
            bytes.extend_from_slice(rb.bytes);
            (rb.hash, rb.key, rb.id, bytes)
        } else {
            let (hash, key, gstart, gend) = groups[gi];
            gi += 1;
            if !kept_reused.is_empty() {
                for (_, _, row) in &keyed[gstart..gend] {
                    if reused_keys.contains(&row.impl_) {
                        return Err(ImplIndexError::DuplicateImpl { impl_: row.impl_ });
                    }
                }
            }
            stored.clear();
            stored.extend_from_iter(keyed[gstart..gend].iter().map(|(_, _, row)| StoredRow {
                impl_: row.impl_.0,
                header: row.header,
                flags: row.flags.bits(),
            }));
            let bytes = write_bucket(hash, key, &stored, alloc);
            (hash, key, blaze_format::buffer_id(&bytes), bytes)
        };
        let (kind, _, _) = key.parts();
        entries.push(DirEntry { hash: hash.0, bucket: id, rows: count, kind });
        buckets.push(Bucket { id, hash, key, bytes });
        if let Some(trait_) = key.trait_() {
            traits.push(trait_mark(trait_));
        }
        let counter = match key {
            BucketKey::UnreadTrait { .. } => &mut unread.trait_,
            BucketKey::Blind => &mut unread.blind,
            BucketKey::Trait { .. } | BucketKey::Blanket { .. } | BucketKey::Inherent { .. } => continue,
        };
        *counter = counter.checked_add(count)
            .ok_or(ImplIndexError::TooManyRows { krate, count: total_rows })?;
    }
    stored.free();
    groups.free();
    keyed.free();
    kept_reused.free();
    LinearGuard::dismiss(reused_keys).drop_with(alloc);

    traits.sort_unstable();
    traits.dedup();
    let mut marks: ScratchVec<'a, u64> = ScratchVec::with_capacity_in(entries.len(), alloc);
    marks.extend_from_iter(entries.iter().map(|entry| BucketHash(entry.hash).mark()));
    marks.sort_unstable();
    marks.dedup();

    Ok(CrateImpls {
        directory: write_directory(krate, &entries, alloc),
        no_impls_of: write_no_impls(krate, &traits, &marks, unread, alloc),
        buckets: LinearGuard::dismiss(buckets),
        refused: LinearGuard::dismiss(refused),
    })
}

fn write_bucket<'a>(hash: BucketHash, key: BucketKey, rows: &[StoredRow], alloc: Alloc<'a>) -> RecordBytes<'a> {
    let (kind, trait_, shape) = key.parts();
    let mut out = Writer::new(WriterOpts { schema: BUCKET_SCHEMA, alloc: alloc, capacity: None });
    let rows_at = out.push_slice(rows);
    let at = out.next::<BucketRoot>();
    let root = BucketRoot {
        hash: hash.0,
        trait_: ContentId(trait_),
        shape,
        kind,
        rows: slice_field(at, const { BucketRootOffsets::field("rows") }, rows_at, rows.len()),
    };
    let written = out.push(&root);
    debug_assert_eq!(written, at);
    out.finish(at)
}

fn write_directory<'a>(krate: CrateItemKey, entries: &[DirEntry], alloc: Alloc<'a>) -> RecordBytes<'a> {
    let mut out = Writer::new(WriterOpts { schema: DIRECTORY_SCHEMA, alloc: alloc, capacity: None });
    let entries_at = out.push_slice(entries);
    let at = out.next::<DirectoryRoot>();
    let root = DirectoryRoot {
        krate: krate.0,
        entries: slice_field(at, const { DirectoryRootOffsets::field("entries") }, entries_at, entries.len()),
    };
    let written = out.push(&root);
    debug_assert_eq!(written, at);
    out.finish(at)
}

/// How many of a crate's rows are unread, by kind ([`NoImplsRoot`]).
#[derive(Clone, Copy)]
struct Unread {
    trait_: u32,
    blind: u32,
}

fn write_no_impls<'a>(krate: CrateItemKey, traits: &[u64], buckets: &[u64], unread: Unread, alloc: Alloc<'a>) -> RecordBytes<'a> {
    let mut out = Writer::new(WriterOpts { schema: NO_IMPLS_SCHEMA, alloc: alloc, capacity: None });
    let traits_at = out.push_slice(traits);
    let buckets_at = out.push_slice(buckets);
    let at = out.next::<NoImplsRoot>();
    let root = NoImplsRoot {
        krate: krate.0,
        traits: slice_field(at, const { NoImplsRootOffsets::field("traits") }, traits_at, traits.len()),
        buckets: slice_field(at, const { NoImplsRootOffsets::field("buckets") }, buckets_at, buckets.len()),
        unread_trait: unread.trait_,
        blind: unread.blind,
    };
    let written = out.push(&root);
    debug_assert_eq!(written, at);
    out.finish(at)
}

/// Where the directory says a bucket is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DirHit {
    pub hash: BucketHash,
    /// The bucket's content id.
    pub bucket: ContentId,
    pub rows: u32,
}

/// A crate's impl directory read in place.
#[derive(Clone, Copy, Debug)]
pub struct DirectoryView<'a> {
    krate: CrateItemKey,
    entries: &'a [DirEntry],
}

impl<'a> DirectoryView<'a> {
    /// Check the complete directory before using its hashes for binary search.
    pub fn read(buffer: &'a [u8]) -> Result<DirectoryView<'a>, FormatError> {
        let root = blaze_format::open_as::<DirectoryRoot>(buffer, DIRECTORY_SCHEMA)?;
        let mut layout = Layout::new(buffer);
        let view = Self { krate: CrateItemKey(root.krate), entries: layout.pushed(&root.entries)? };
        layout.finish::<DirectoryRoot>()?;
        let at = blaze_format::Verified::at(root).widen_to::<u64>();
        if view.krate.prefix() == [0; 8] || view.entries.len() > MAX_ROWS {
            return Err(FormatError::Invalid { at, what: "invalid impl directory crate or entry count" });
        }
        check_increasing(view.entries, buffer, "impl directory hashes not strictly increasing", |entry| entry.hash)?;
        let mut total = 0usize;
        let blind = BucketKey::Blind.hash();
        for entry in view.entries {
            let bad = |what| FormatError::Invalid { at: at_of_record(entry, buffer), what };
            if !matches!(entry.kind, KIND_TRAIT | KIND_BLANKET | KIND_INHERENT | KIND_UNREAD_TRAIT | KIND_BLIND)
                || (entry.kind == KIND_BLIND) != (entry.hash == blind.0)
            {
                return Err(bad("invalid impl directory bucket kind or blind hash"));
            }
            total = total.checked_add(wide(entry.rows))
                .filter(|&n| entry.rows != 0 && n <= MAX_ROWS)
                .ok_or_else(|| bad("empty impl bucket or too many impl rows"))?;
        }
        Ok(view)
    }

    /// # Safety
    /// `Self::read` succeeded for this exact immutable slice at this address.
    // SAFETY: the caller preserves the directory's validated bytes and alignment.
    pub unsafe fn trusted(buffer: &'a [u8]) -> Self {
        // SAFETY: read accepted this identical, unchanged range at the same address
        // with open_as::<DirectoryRoot>(buffer, DIRECTORY_SCHEMA).
        Self::view(unsafe { blaze_format::reopen::<DirectoryRoot>(buffer) })
    }

    fn view(root: &'a blaze_format::Verified<DirectoryRoot>) -> Self {
        Self { krate: CrateItemKey(root.krate), entries: blaze_format::field!(root, DirectoryRoot, entries).items().as_slice() }
    }

    /// The crate whose directory it is.
    pub fn krate(&self) -> CrateItemKey {
        self.krate
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// The bucket of `hash`, none when the crate has no impl of its key.
    pub fn lookup(&self, hash: BucketHash) -> Option<DirHit> {
        let at = self.entries.binary_search_by(|entry| entry.hash.cmp(&hash.0)).ok()?;
        let entry = &self.entries[at];
        Some(DirHit { hash, bucket: entry.bucket, rows: entry.rows })
    }

    /// Every bucket, by hash.
    pub fn hits(&self) -> impl Iterator<Item = DirHit> + 'a {
        let entries: &'a [DirEntry] = self.entries;
        entries.iter().map(|entry| DirHit {
            hash: BucketHash(entry.hash),
            bucket: entry.bucket,
            rows: entry.rows,
        })
    }
}

/// An impl bucket read in place.
#[derive(Clone, Copy, Debug)]
pub struct BucketView<'a> {
    buffer: &'a [u8],
    hash: BucketHash,
    key: BucketKey,
    rows: &'a [StoredRow],
    at: u64,
}

impl<'a> BucketView<'a> {
    /// Check the key and every row before exposing a searchable bucket.
    pub fn read(buffer: &'a [u8]) -> Result<BucketView<'a>, FormatError> {
        let root = blaze_format::open_as::<BucketRoot>(buffer, BUCKET_SCHEMA)?;
        let mut layout = Layout::new(buffer);
        layout.pushed(&root.rows)?;
        layout.finish::<BucketRoot>()?;
        let view = Self::view(root, buffer)?;
        if view.hash != view.key.hash() || view.rows.is_empty() || view.rows.len() > MAX_ROWS {
            return Err(FormatError::Invalid { at: view.at, what: "invalid impl bucket hash or row count" });
        }
        check_increasing(view.rows, buffer, "impl keys not strictly increasing", |row| row.impl_)?;
        let prefix = ItemKey(view.rows[0].impl_).crate_prefix();
        for stored in view.rows {
            let row = view.decode(stored)?;
            if prefix == [0; 8] || row.impl_.crate_prefix() != prefix
                || check_header(&row).is_err() || BucketKey::of(&row) != view.key
            {
                return Err(FormatError::Invalid {
                    at: at_of_record(stored, buffer),
                    what: "impl row disagrees with its crate, header or bucket",
                });
            }
        }
        Ok(view)
    }

    /// # Safety
    /// `Self::read` succeeded for this exact immutable slice at this address.
    // SAFETY: the caller preserves the bucket's validated bytes and alignment.
    pub unsafe fn trusted(buffer: &'a [u8]) -> Result<Self, FormatError> {
        // SAFETY: read accepted this identical, unchanged range at the same address
        // with open_as::<BucketRoot>(buffer, BUCKET_SCHEMA).
        Self::view(unsafe { blaze_format::reopen::<BucketRoot>(buffer) }, buffer)
    }

    fn view(root: &'a blaze_format::Verified<BucketRoot>, buffer: &'a [u8]) -> Result<Self, FormatError> {
        let at = blaze_format::Verified::at(root).widen_to::<u64>();
        let Some(key) = BucketKey::from_parts(root.kind, root.trait_.0, root.shape) else {
            return Err(FormatError::Invalid { at, what: "an impl bucket's key that no bucket writes" });
        };
        let rows = blaze_format::field!(root, BucketRoot, rows).items().as_slice();
        Ok(BucketView { buffer, hash: BucketHash(root.hash), key, rows, at })
    }

    pub fn key(&self) -> BucketKey {
        self.key
    }

    pub fn hash(&self) -> BucketHash {
        self.hash
    }

    pub fn len(&self) -> usize {
        self.rows.len()
    }

    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    /// Row `at`, by impl key's order.
    pub fn row(&self, at: usize) -> Option<Result<ImplRow, FormatError>> {
        self.rows.get(at).map(|stored| self.decode(stored))
    }

    fn decode(&self, stored: &StoredRow) -> Result<ImplRow, FormatError> {
        match ImplFlags::from_bits(stored.flags) {
            Ok(flags) => Ok(ImplRow {
                impl_: ItemKey(stored.impl_),
                trait_: self.key.trait_(),
                shape: self.key.shape(),
                flags,
                header: stored.header,
            }),
            Err(_) => Err(FormatError::Invalid { at: self.at, what: "an impl row with flags blaze does not know" }),
        }
    }

    /// The row of `impl_`, by a binary search.
    pub fn find(&self, impl_: ItemKey) -> Option<Result<ImplRow, FormatError>> {
        let at = self.rows.binary_search_by(|row| row.impl_.cmp(&impl_.0)).ok()?;
        self.row(at)
    }
}

/// A crate's `NoImplsOf` read in place.
#[derive(Clone, Copy, Debug)]
pub struct NoImplsOfView<'a> {
    krate: CrateItemKey,
    traits: &'a [u64],
    buckets: &'a [u64],
    unread_trait: u32,
    blind: u32,
}

impl<'a> NoImplsOfView<'a> {
    /// Check both search columns and the row budget for unread impls.
    pub fn read(buffer: &'a [u8]) -> Result<NoImplsOfView<'a>, FormatError> {
        let root = blaze_format::open_as::<NoImplsRoot>(buffer, NO_IMPLS_SCHEMA)?;
        let mut layout = Layout::new(buffer);
        let view = Self {
            krate: CrateItemKey(root.krate),
            traits: layout.pushed(&root.traits)?,
            buckets: layout.pushed(&root.buckets)?,
            unread_trait: root.unread_trait,
            blind: root.blind,
        };
        layout.finish::<NoImplsRoot>()?;
        let at = blaze_format::Verified::at(root).widen_to::<u64>();
        let bad = |what| FormatError::Invalid { at, what };
        let unread = view.unread_trait.checked_add(view.blind)
            .filter(|&count| wide(count) <= MAX_ROWS)
            .ok_or_else(|| bad("too many unread impl rows"))?;
        // Trait marks may collide, as may bucket marks. Each distinct trait needs at
        // least one read row. All blind rows share one bucket.
        if view.krate.prefix() == [0; 8]
            || view.traits.len() > MAX_ROWS - wide(unread)
            || view.buckets.len() > MAX_ROWS - wide(view.blind) + usize::from(view.blind != 0)
            || (view.buckets.is_empty() && (!view.traits.is_empty() || unread != 0))
        {
            return Err(bad("invalid impl filter crate or mark counts"));
        }
        check_increasing(view.traits, buffer, "trait marks not strictly increasing", |&mark| mark)?;
        check_increasing(view.buckets, buffer, "bucket marks not strictly increasing", |&mark| mark)?;
        if view.blind != 0 && !view.may_hold_bucket(BucketKey::Blind.hash()) {
            return Err(bad("missing blind impl bucket mark"));
        }
        Ok(view)
    }

    /// # Safety
    /// `Self::read` succeeded for this exact immutable slice at this address.
    // SAFETY: the caller preserves the no-impls record's validated bytes and alignment.
    pub unsafe fn trusted(buffer: &'a [u8]) -> Self {
        // SAFETY: read accepted this identical, unchanged range at the same address
        // with open_as::<NoImplsRoot>(buffer, NO_IMPLS_SCHEMA).
        Self::view(unsafe { blaze_format::reopen::<NoImplsRoot>(buffer) })
    }

    fn view(root: &'a blaze_format::Verified<NoImplsRoot>) -> Self {
        Self {
            krate: CrateItemKey(root.krate),
            traits: blaze_format::field!(root, NoImplsRoot, traits).items().as_slice(),
            buckets: blaze_format::field!(root, NoImplsRoot, buckets).items().as_slice(),
            unread_trait: root.unread_trait,
            blind: root.blind,
        }
    }

    pub fn krate(&self) -> CrateItemKey {
        self.krate
    }

    /// The sorted `trait_mark` table of traits implemented in this crate.
    pub fn trait_marks(&self) -> &'a [u64] {
        self.traits
    }

    /// The sorted bucket-hash mark table of buckets held in this crate.
    pub fn bucket_marks(&self) -> &'a [u64] {
        self.buckets
    }

    /// False when the crate has no impl of `trait_`: exact. True when it may, and always
    /// while the crate has an impl whose trait was not read ([`ImplFlags::TRAIT_UNREAD`],
    /// [`ImplFlags::BLIND`]): that impl may be of `trait_`.
    pub fn may_hold_trait(&self, trait_: ItemKey) -> bool {
        self.has_unread() || self.traits.binary_search(&trait_mark(trait_)).is_ok()
    }

    /// Whether the crate has an impl whose trait was not read.
    pub fn has_unread(&self) -> bool {
        self.unread_trait != 0 || self.blind != 0
    }

    /// How many of the crate's impls are [`ImplFlags::TRAIT_UNREAD`] and [`ImplFlags::BLIND`].
    pub fn unread(&self) -> (u32, u32) {
        (self.unread_trait, self.blind)
    }

    /// False when the crate has no bucket of `hash`: exact. True when it may.
    pub fn may_hold_bucket(&self, hash: BucketHash) -> bool {
        self.buckets.binary_search(&hash.mark()).is_ok()
    }
}

#[cfg(test)]
mod reuse_tests {
    use super::{
        Alloc, BUCKET_SCHEMA, BucketConflict, BucketHash, BucketKey, BucketRoot, BucketView, ContentId, CrateImpls,
        CrateItemKey, DIRECTORY_SCHEMA, DeltaPlant, DirEntry, DirectoryRoot, DirectoryView, DropWith,
        ImplFlags, ImplIndexError, ImplRow, ItemKey, KIND_BLIND, KIND_TRAIT, LinearGuard, MAX_ROWS,
        NoImplsOfView, NoImplsRoot, ReuseBucket, ScratchVec, SelfShape, StoredRow, Unread, VerifiedReuseBucket,
        at_of_record, build_impl_index, build_impl_index_with_reuse, build_impl_index_with_reuse_planted,
        offset_of, write_bucket, write_directory, write_no_impls,
    };
    use blaze_sim::{Broke, Config, Tape};

    fn item_in(krate: CrateItemKey, id: u8) -> ItemKey {
        let mut bytes = [0u8; 32];
        bytes[..8].copy_from_slice(&krate.0.0[..8]);
        bytes[16] = id;
        bytes[31] = id.wrapping_mul(17).wrapping_add(1);
        ItemKey(ContentId(bytes))
    }

    fn trait_key(id: u8) -> ItemKey {
        let mut bytes = [0u8; 32];
        bytes[0] = 0xAA;
        bytes[16] = id;
        bytes[17] = id.wrapping_mul(31);
        ItemKey(ContentId(bytes))
    }

    fn def_shape(krate: CrateItemKey, id: u8) -> SelfShape {
        let Ok(shape) = SelfShape::new(crate::shape::Shape::Def(item_in(krate, id))) else {
            panic!("expected non-zero crate prefix");
        };
        shape
    }

    #[test]
    fn directory_rejects_bad_order_kinds_and_counts() {
        let alloc = blaze_own::testing::heap().alloc();
        let krate = CrateItemKey(ContentId([1; 32]));
        let a = DirEntry { hash: [1; 16], bucket: ContentId([2; 32]), rows: 1, kind: KIND_TRAIT };
        let b = DirEntry { hash: [2; 16], bucket: ContentId([3; 32]), ..a };
        let mut bytes = write_directory(krate, &[a, b], alloc);
        assert!(DirectoryView::read(&bytes).is_ok());
        assert!(DirectoryView::read(&bytes[..bytes.len() - 1]).is_err());
        // A sorted prefix still fits, but leaves an unreferenced entry before the root.
        let Ok(root) = blaze_format::open_as::<DirectoryRoot>(&bytes, DIRECTORY_SCHEMA) else {
            panic!("invalid directory fixture");
        };
        let Ok(len) = usize::try_from(at_of_record(&root.entries.len, &bytes)) else {
            panic!("directory length offset exceeds usize");
        };
        bytes[len..len + 4].copy_from_slice(&1u32.to_le_bytes());
        assert!(blaze_format::open_as::<DirectoryRoot>(&bytes, DIRECTORY_SCHEMA).is_ok());
        assert!(DirectoryView::read(&bytes).is_err());
        bytes[len..len + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(DirectoryView::read(&bytes).is_err());
        let blind = DirEntry { hash: BucketKey::Blind.hash().0, ..a };
        assert!(DirectoryView::read(&write_directory(krate, &[blind], alloc)).is_err());
        let reserved = CrateItemKey(ContentId([0; 32]));
        assert!(DirectoryView::read(&write_directory(reserved, &[a], alloc)).is_err());
        match build_impl_index(reserved, &[], alloc) {
            Ok(index) => {
                index.drop_with(alloc);
                panic!("reserved impl index owner accepted");
            }
            Err(error) => assert!(matches!(error, ImplIndexError::ForeignImpl { krate, .. } if krate == reserved)),
        }
        let Ok(max_rows) = u32::try_from(MAX_ROWS) else { panic!("row bound exceeds u32") };
        for entries in [
            [a, a],
            [b, a],
            [a, DirEntry { rows: 0, ..b }],
            [a, DirEntry { rows: max_rows, ..b }],
            [a, DirEntry { rows: u32::MAX, ..b }],
            [a, DirEntry { kind: u32::MAX, ..b }],
            [a, DirEntry { kind: KIND_BLIND, ..b }],
        ] {
            assert!(DirectoryView::read(&write_directory(krate, &entries, alloc)).is_err());
        }
    }

    #[test]
    fn blind_bucket_does_not_prove_a_parameter_self() {
        let alloc = blaze_own::testing::heap().alloc();
        let krate = CrateItemKey(ContentId([1; 32]));
        let key = BucketKey::Blind;
        let stored = StoredRow {
            impl_: item_in(krate, 1).0,
            header: ContentId([3; 32]),
            flags: ImplFlags::BLIND.with_why(7).bits(),
        };
        let bytes = write_bucket(key.hash(), key, &[stored], alloc);
        let Ok(view) = BucketView::read(&bytes) else { panic!("invalid bucket fixture") };
        let Some(Ok(row)) = view.row(0) else { panic!("missing or invalid first row") };
        assert!(row.is_blanket());
        assert!(!row.is_param_self());
        // A failed trait lookup alone does not erase a known type parameter.
        assert!(ImplRow { flags: ImplFlags::TRAIT_UNREAD, ..row }.is_param_self());
    }

    #[test]
    fn bucket_rejects_invalid_keys_rows_and_flags_on_open() {
        let alloc = blaze_own::testing::heap().alloc();
        let krate = CrateItemKey(ContentId([1; 32]));
        let key = BucketKey::Inherent { shape: def_shape(krate, 3) };
        let a = StoredRow { impl_: item_in(krate, 1).0, header: ContentId([3; 32]), flags: 0 };
        let b = StoredRow { impl_: item_in(krate, 2).0, ..a };
        let mut bytes = write_bucket(key.hash(), key, &[a, b], alloc);
        assert!(BucketView::read(&bytes).is_ok());
        assert!(BucketView::read(&bytes[..bytes.len() - 1]).is_err());
        let Ok(root) = blaze_format::open_as::<BucketRoot>(&bytes, BUCKET_SCHEMA) else {
            panic!("invalid bucket fixture");
        };
        let at = blaze_format::Verified::at(root);
        let Ok(len) = usize::try_from(at_of_record(&root.rows.len, &bytes)) else {
            panic!("row count offset exceeds usize");
        };
        bytes[len..len + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(BucketView::read(&bytes).is_err());
        bytes[len..len + 4].copy_from_slice(&2u32.to_le_bytes());
        bytes[at + offset_of!(BucketRoot, kind)..][..4].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(BucketView::read(&bytes).is_err());
        assert!(BucketView::read(&write_bucket(key.hash(), key, &[], alloc)).is_err());
        assert!(BucketView::read(&write_bucket(BucketKey::Blind.hash(), key, &[a], alloc)).is_err());
        let placeholder = BucketKey::Inherent { shape: SelfShape::PLACEHOLDER };
        assert!(BucketView::read(&write_bucket(placeholder.hash(), placeholder, &[a], alloc)).is_err());
        let reserved = BucketKey::Blanket { trait_: ItemKey(ContentId([0; 32])) };
        assert!(BucketView::read(&write_bucket(reserved.hash(), reserved, &[a], alloc)).is_err());
        let unread = BucketKey::UnreadTrait { shape: key.shape() };
        // A valid inherent row cannot be filed as an unread trait even with a matching hash.
        assert!(BucketView::read(&write_bucket(unread.hash(), unread, &[a], alloc)).is_err());
        for rows in [
            [a, a],
            [b, a],
            [a, StoredRow { impl_: ContentId([2; 32]), ..b }],
            [a, StoredRow { flags: u32::MAX, ..b }],
            [a, StoredRow { flags: ImplFlags::UNSAFE.bits(), ..b }],
            [a, StoredRow { flags: ImplFlags::TRAIT_UNREAD.bits(), ..b }],
            [a, StoredRow { flags: ImplFlags::SELF_UNREAD.bits(), ..b }],
        ] {
            assert!(BucketView::read(&write_bucket(key.hash(), key, &rows, alloc)).is_err());
        }
    }

    #[test]
    fn reuse_checks_competing_claims_even_for_dirty_hashes() {
        let alloc = blaze_own::testing::heap().alloc();
        let krate = CrateItemKey(ContentId([1; 32]));
        let key = BucketKey::Inherent { shape: def_shape(krate, 3) };
        let hash = key.hash();
        let row = StoredRow { impl_: item_in(krate, 1).0, header: ContentId([3; 32]), flags: 0 };
        let bytes = write_bucket(hash, key, &[row], alloc);
        let changed = write_bucket(hash, key, &[StoredRow { header: ContentId([4; 32]), ..row }], alloc);
        let id = blaze_format::buffer_id(&bytes);
        let other = blaze_format::buffer_id(&changed);
        let valid = (hash, key, id, 1, bytes.as_slice());
        for (claim, expected) in [
            ((hash, key, other, 1, bytes.as_slice()), BucketConflict::ContentIdMismatch),
            ((hash, key, id, 1, changed.as_slice()), BucketConflict::ContentIdMismatch),
            ((hash, key, id, 1, &[][..]), BucketConflict::InvalidRecord),
            ((hash, key, id, 0, bytes.as_slice()), BucketConflict::MetadataMismatch),
            ((hash, BucketKey::Blind, id, 1, bytes.as_slice()), BucketConflict::MetadataMismatch),
            ((BucketKey::Blind.hash(), key, id, 1, bytes.as_slice()), BucketConflict::MetadataMismatch),
            ((hash, key, other, 1, changed.as_slice()), BucketConflict::ConflictingRecords),
        ] {
            let result = match CrateImpls::build_with_reuse(krate, &[], &[valid, claim], &[hash], alloc) {
                Ok(index) => Ok(index.drop_with(alloc)),
                Err(error) => Err(error),
            };
            assert_eq!(result, Err(ImplIndexError::BucketHashClash { hash: claim.0, why: expected }));
        }
    }

    #[test]
    fn reuse_checks_survivors_and_skips_superseded_bytes() {
        let alloc = blaze_own::testing::heap().alloc();
        let krate = CrateItemKey(ContentId([1; 32]));
        let key = BucketKey::Inherent { shape: def_shape(krate, 3) };
        let hash = key.hash();
        let old = ReuseBucket { hash, key, id: ContentId([2; 32]), rows: 1, bytes: &[] };
        let fresh = ImplRow {
            impl_: item_in(krate, 1), trait_: None, shape: key.shape(),
            flags: ImplFlags::NONE, header: ContentId([3; 32]),
        };
        let build = |rows: &[ImplRow], dirty: &[BucketHash]| -> Result<(), ImplIndexError> {
            let index = build_impl_index_with_reuse(krate, rows, &[old], dirty, alloc)?;
            index.drop_with(alloc);
            Ok(())
        };
        assert_eq!(build(&[], &[]), Err(ImplIndexError::BucketHashClash {
            hash, why: BucketConflict::InvalidRecord,
        }));
        assert_eq!(build(&[], &[hash]), Ok(()));
        assert_eq!(build(&[fresh], &[]), Ok(()));
    }

    #[test]
    fn reused_impl_cannot_appear_in_another_surviving_or_fresh_bucket() -> Result<(), ImplIndexError> {
        let alloc = blaze_own::testing::heap().alloc();
        let krate = CrateItemKey(ContentId([1; 32]));
        let impl_ = item_in(krate, 1);
        let stored = StoredRow { impl_: impl_.0, header: ContentId([3; 32]), flags: 0 };
        let a = BucketKey::Inherent { shape: def_shape(krate, 3) };
        let b = BucketKey::Inherent { shape: def_shape(krate, 4) };
        let first = write_bucket(a.hash(), a, &[stored], alloc);
        let second = write_bucket(b.hash(), b, &[stored], alloc);
        let old = ReuseBucket { hash: a.hash(), key: a, id: blaze_format::buffer_id(&first), rows: 1, bytes: &first };
        let other = ReuseBucket { hash: b.hash(), key: b, id: blaze_format::buffer_id(&second), rows: 1, bytes: &second };
        let fresh = ImplRow { impl_, trait_: None, shape: b.shape(), flags: ImplFlags::NONE, header: stored.header };
        let build = |rows: &[ImplRow], reused: &[ReuseBucket<'_>], dirty: &[BucketHash]| -> Result<(), ImplIndexError> {
            let index = build_impl_index_with_reuse(krate, rows, reused, dirty, alloc)?;
            index.drop_with(alloc);
            Ok(())
        };
        let duplicate = Err(ImplIndexError::DuplicateImpl { impl_ });
        assert_eq!(build(&[], &[old, other], &[]), duplicate);
        assert_eq!(build(&[fresh], &[old], &[]), duplicate);
        assert_eq!(build(&[fresh, fresh], &[old], &[]), duplicate);
        assert_eq!(build(&[fresh, fresh], &[old], &[old.hash]), Ok(()));
        assert_eq!(build(&[fresh], &[old], &[old.hash]), Ok(()));
        assert_eq!(build(&[], &[old, old], &[]), Ok(()));

        let verified = VerifiedReuseBucket::verify(old)?;
        assert_eq!(verified.id(), old.id);
        assert_eq!(verified.view().key(), old.key);
        let index = CrateImpls::build_with_verified_reuse(krate, &[], &[verified], &[], alloc)?;
        let index = LinearGuard::new(index, |index: CrateImpls<'_>| index.drop_with(alloc));
        assert_eq!(index.buckets.len(), 1);
        let copied = index.buckets.first().map(|bucket| (bucket.id, bucket.bytes.as_slice()));
        assert_eq!(copied, Some((old.id, old.bytes)));
        let merge = |owner, rows: &[ImplRow]| -> Result<(), ImplIndexError> {
            let index = CrateImpls::build_with_verified_reuse(owner, rows, &[verified], &[], alloc)?;
            index.drop_with(alloc);
            Ok(())
        };
        assert_eq!(merge(krate, &[fresh, fresh]), duplicate);
        let placeholder = ImplRow { shape: SelfShape::PLACEHOLDER, ..fresh };
        let rebuilt = CrateImpls::build_with_verified_reuse(krate, &[placeholder], &[verified], &[old.hash], alloc)?;
        let rebuilt = LinearGuard::new(rebuilt, |index: CrateImpls<'_>| index.drop_with(alloc));
        assert_eq!(rebuilt.refused.as_slice(), &[ImplIndexError::PlaceholderSelf { impl_ }]);
        assert!(rebuilt.buckets.is_empty());
        assert_eq!(merge(krate, &[placeholder]), duplicate);
        assert_eq!(build(&[placeholder], &[old], &[]), duplicate);
        let foreign = CrateItemKey(ContentId([2; 32]));
        assert_eq!(merge(foreign, &[]), Err(ImplIndexError::ForeignImpl { krate: foreign, impl_ }));
        Ok(())
    }

    #[test]
    fn reused_bucket_cannot_hide_a_fresh_group_or_overflow_the_budget() {
        let alloc = blaze_own::testing::heap().alloc();
        let krate = CrateItemKey(ContentId([1; 32]));
        let shape = def_shape(krate, 3);
        let key = BucketKey::Inherent { shape };
        let hash = key.hash();
        let impl_ = item_in(krate, 1);
        let stored = StoredRow { impl_: impl_.0, header: ContentId([3; 32]), flags: 0 };
        let bytes = write_bucket(hash, key, &[stored], alloc);
        let old = ReuseBucket { hash, key, id: blaze_format::buffer_id(&bytes), rows: 1, bytes: &bytes };
        let fresh = ImplRow { impl_, trait_: None, shape, flags: ImplFlags::NONE, header: ContentId([4; 32]) };
        let Ok(index) = build_impl_index_with_reuse(krate, &[fresh], &[old], &[], alloc) else {
            panic!("failed to rebuild index with fresh row");
        };
        let index = LinearGuard::new(index, |index: CrateImpls<'_>| index.drop_with(alloc));
        let Ok(view) = BucketView::read(&index.buckets[0].bytes) else { panic!("invalid rebuilt bucket") };
        let Some(Ok(row)) = view.find(impl_) else { panic!("missing or invalid rebuilt row") };
        assert_eq!(row, fresh);
        let oversized = ReuseBucket { rows: u32::MAX, ..old };
        let result = build_impl_index_with_reuse(krate, &[], &[oversized], &[], alloc);
        match result {
            Ok(index) => {
                index.drop_with(alloc);
                panic!("oversized bucket accepted");
            }
            Err(error) => assert!(matches!(error, ImplIndexError::TooManyRows { .. })),
        }
    }

    #[test]
    fn filter_rejects_invalid_partitions_marks_and_unread_counts() {
        let alloc = blaze_own::testing::heap().alloc();
        let krate = CrateItemKey(ContentId([1; 32]));
        let none = Unread { trait_: 0, blind: 0 };
        let mut bytes = write_no_impls(krate, &[1, 2], &[3, 4], none, alloc);
        assert!(NoImplsOfView::read(&bytes).is_ok());
        assert!(NoImplsOfView::read(&bytes[..bytes.len() - 1]).is_err());
        let Ok(header) = blaze_format::header(&bytes) else { panic!("invalid filter header") };
        let Ok(root) = usize::try_from(header.root) else { panic!("filter root offset exceeds usize") };
        let buckets = root + offset_of!(NoImplsRoot, buckets);
        let Ok(encoded) = bytes[buckets..buckets + 4].try_into() else { panic!("expected a four-byte offset") };
        let offset = i32::from_le_bytes(encoded);
        // Both columns still increase when the second aliases the last trait.
        for invalid in [offset - 8, i32::MIN, i32::MAX] {
            bytes[buckets..buckets + 4].copy_from_slice(&invalid.to_le_bytes());
            assert!(NoImplsOfView::read(&bytes).is_err());
        }
        bytes[buckets..buckets + 4].copy_from_slice(&offset.to_le_bytes());
        bytes[buckets + 4..buckets + 8].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(NoImplsOfView::read(&bytes).is_err());
        for marks in [[1, 1], [2, 1]] {
            assert!(NoImplsOfView::read(&write_no_impls(krate, &marks, &[3, 4], none, alloc)).is_err());
            assert!(NoImplsOfView::read(&write_no_impls(krate, &[], &marks, none, alloc)).is_err());
        }
        assert!(NoImplsOfView::read(&write_no_impls(krate, &[1], &[], none, alloc)).is_err());
        let missing = BucketKey::Blind.hash().mark() ^ 1;
        let Ok(max_rows) = u32::try_from(MAX_ROWS) else { panic!("row bound exceeds u32") };
        for unread in [
            Unread { trait_: u32::MAX, blind: 1 },
            Unread { trait_: max_rows, blind: 0 },
            Unread { trait_: 0, blind: 1 },
        ] {
            assert!(NoImplsOfView::read(&write_no_impls(krate, &[1], &[missing], unread, alloc)).is_err());
        }
    }

    fn draw_row(tape: &Tape, krate: CrateItemKey, slot: u8) -> ImplRow {
        let impl_ = item_in(krate, slot);
        let Ok(byte) = u8::try_from(tape.range(0..256, "hdr")) else { panic!("header draw exceeds u8") };
        let header = ContentId([byte; 32]);
        let key_index = |label: &'static str| {
            let Ok(index) = u8::try_from(tape.index(4, label)) else { panic!("key draw exceeds u8") };
            index
        };
        match tape.index(5, "kind") {
            0 => ImplRow {
                impl_,
                trait_: Some(trait_key(key_index("tr"))),
                shape: def_shape(krate, 100 + key_index("sh")),
                flags: ImplFlags::NONE,
                header,
            },
            1 => ImplRow {
                impl_,
                trait_: Some(trait_key(key_index("tr"))),
                shape: SelfShape::BLANKET,
                flags: ImplFlags::NONE,
                header,
            },
            2 => ImplRow {
                impl_,
                trait_: None,
                shape: def_shape(krate, 100 + key_index("sh")),
                flags: ImplFlags::NONE,
                header,
            },
            3 => ImplRow {
                impl_,
                trait_: None,
                shape: def_shape(krate, 100 + key_index("sh")),
                flags: ImplFlags::TRAIT_UNREAD,
                header,
            },
            _ => ImplRow {
                impl_,
                trait_: None,
                shape: SelfShape::BLANKET,
                flags: ImplFlags::BLIND,
                header,
            },
        }
    }

    fn reuse_matches_full(tape: &Tape, plant: DeltaPlant) -> Result<(), Broke> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            check_reuse(tape, plant)
        }
    }

    fn check_reuse(tape: &Tape, plant: DeltaPlant) -> Result<(), Broke> using alloc: Alloc<'_> {
        let krate = CrateItemKey(ContentId([0x42; 32]));
        let n = 2 + tape.index(12, "rows");
        let mut before = ScratchVec::with_capacity_in(n, alloc);
        for i in 0..n {
            let Ok(slot) = u8::try_from(i + 1) else { panic!("row slot exceeds u8") };
            before.push(draw_row(tape, krate, slot));
        }
        let base = match build_impl_index(krate, &before, alloc) {
            Ok(index) => index,
            Err(e) => return Err(Broke::Oracle(std::format!("base: {e}"))),
        };
        let base = LinearGuard::new(base, |index: CrateImpls<'_>| index.drop_with(alloc));

        // Apply a random edit: mutate at least one row (or delete/add) so dirty_buckets is non-empty.
        let mut after = ScratchVec::with_capacity_in(n + 2, alloc);
        after.extend_from_iter(before.iter().copied());
        let mut dirty: ScratchVec<'_, BucketHash> = ScratchVec::new_in(alloc);
        let victim = tape.index(after.len(), "victim");
        dirty.push(BucketKey::of(&after[victim]).hash());
        if tape.bool("mutate") && after.len() > 1 {
            // Mutate header or move bucket.
            let Ok(slot) = u8::try_from(victim + 1) else { panic!("victim slot exceeds u8") };
            let mut mutated = draw_row(tape, krate, slot);
            mutated.header.0[0] ^= 0xFF;
            dirty.push(BucketKey::of(&mutated).hash());
            after[victim] = mutated;
        } else {
            // Delete the victim row and optionally add a fresh row.
            after.remove_shift(victim);
            if tape.bool("add") {
                let Ok(slot) = u8::try_from(n + 20) else { panic!("fresh slot exceeds u8") };
                let fresh = draw_row(tape, krate, slot);
                dirty.push(BucketKey::of(&fresh).hash());
                after.push(fresh);
            }
        }
        dirty.sort_unstable();
        dirty.dedup();

        // Build full reference and incremental reuse from only dirty rows + previous buckets.
        let full = match build_impl_index(krate, &after, alloc) {
            Ok(index) => index,
            Err(e) => return Err(Broke::Oracle(std::format!("full: {e}"))),
        };
        let full = LinearGuard::new(full, |index: CrateImpls<'_>| index.drop_with(alloc));
        let mut dirty_rows = ScratchVec::new_in(alloc);
        for &row in after.iter() {
            let h = BucketKey::of(&row).hash();
            if dirty.binary_search(&h).is_ok() {
                dirty_rows.push(row);
            }
        }
        let mut reused: ScratchVec<'_, ReuseBucket<'_>> = ScratchVec::with_capacity_in(base.buckets.len(), alloc);
        let base_dir = DirectoryView::read(&base.directory).map_err(|e| Broke::Oracle(std::format!("dir: {e}")))?;
        for b in base.buckets.iter() {
            let hit = base_dir.lookup(b.hash).ok_or_else(|| Broke::Oracle(std::string::String::from("missing hit")))?;
            reused.push(ReuseBucket { hash: b.hash, key: b.key, id: b.id, rows: hit.rows, bytes: &b.bytes });
        }

        let inc = match build_impl_index_with_reuse_planted(krate, &dirty_rows, &reused, &dirty, alloc, plant) {
            Ok(index) => index,
            // Keeping the stale source of a moved impl can fail before serialization.
            Err(e @ ImplIndexError::DuplicateImpl { .. }) => {
                return Err(Broke::Oracle(std::format!("impl membership differs from full build: {e}")));
            }
            Err(e) => return Err(Broke::Oracle(std::format!("inc: {e}"))),
        };
        let inc = LinearGuard::new(inc, |index: CrateImpls<'_>| index.drop_with(alloc));

        if inc.directory != full.directory {
            return Err(Broke::Oracle(std::string::String::from("directory differs from full build")));
        }
        if inc.no_impls_of != full.no_impls_of {
            return Err(Broke::Oracle(std::string::String::from("no_impls_of differs from full build")));
        }
        if inc.buckets.len() != full.buckets.len() {
            return Err(Broke::Oracle(std::string::String::from("bucket count differs from full build")));
        }
        for (a, b) in inc.buckets.iter().zip(full.buckets.iter()) {
            if a.id != b.id || a.hash != b.hash || a.key != b.key || a.bytes != b.bytes {
                return Err(Broke::Oracle(std::string::String::from("bucket bytes differ from full build")));
            }
        }
        // Verify NoImplsOfView::bucket_marks exposes every emitted bucket mark in sorted order.
        let no_impls = NoImplsOfView::read(&inc.no_impls_of).map_err(|e| Broke::Oracle(std::format!("no_impls: {e}")))?;
        for b in inc.buckets.iter() {
            if no_impls.bucket_marks().binary_search(&b.hash.mark()).is_err() {
                return Err(Broke::Oracle(std::string::String::from("bucket_marks missing emitted bucket")));
            }
        }
        Ok(())
    }

    #[test]
    fn impl_index_reuse_matches_full_build_bit_for_bit() {
        blaze_sim::control(
            Config::cases(200),
            DeltaPlant::None,
            DeltaPlant::SkipDirtyCheck,
            "differs from full build",
            reuse_matches_full,
        );
    }
}
