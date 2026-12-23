//! The store's interface and the one home of its vocabulary: what the driver, the front end and
//! the code lanes call, what the plain store (crates/blaze-cas) implements, and what the shared
//! cache (crates/blaze-remote) puts on the wire, whatever the physical form underneath.
//!
//! The form it promises (docs/plan/design/bottom.md section 10):
//!
//! - Immutable segments and a generation manifest. A reader maps a generation once per process
//!   and takes no lock; segments are never unmapped while the process runs (an unmap is a TLB
//!   shootdown on every core).
//! - Each process writes its own segment. [`Store::commit`] flips the generation manifest: the
//!   only lock, held for the flip alone.
//! - No sync on the edit path: the store is a cache that can be rebuilt. Integrity is a checksum
//!   per record and the generation flip; a torn tail is dropped and reported by name
//!   ([`StoreError::TornTail`]), never read as empty.
//! - Collection is compaction into new segments then unlinking the old ones, under a byte cap,
//!   at utility QoS, never stopping a build: a reader that mapped an old segment keeps it.
//! - Hot segments are raw for mapping; only compaction compresses cold ones.
//! - A miss may be answered from a shared cache through [`Source`], segment by segment: each
//!   fetched segment's [`Statement`] is checked once by a [`Verifier`], and its bytes' digest
//!   once by the store, before anything reads it: the fetch-on-miss seam.
//! - Every record is filed in a [`Namespace`] ([`Store::put`]), which the driver computes once per
//!   package ([`crate::kind::namespace_of`]): on a machine that is not a trusted writer, always
//!   [`Namespace::LOCAL`], so a fully local private build never names a shared namespace.
//! - Determinism is a protocol requirement: two builders of one key write byte-identical
//!   values (rule 25); [`Put::Other`] is the check locally, and CI's push refuses a key whose
//!   value differs from the one already in the bucket.
//!
//! The segment's geometry ([`HEADER`], [`FOOTER`], [`ENTRY`], [`ALIGN`], [`SEGMENT_MOST`]), the
//! reference to a segment the bucket's objects carry ([`SegmentRef`]) and the statement that
//! vouches for one ([`Statement`]) live here once; the plain store's reader and writer and the
//! remote's objects use these, and declare none of their own (rule 30).

#![blaze::sans_io]

use alloc::string::String;
use core::{alloc::Allocator, fmt, ops::{Deref, Range}};

use blaze_hex::Hex;
use blaze_ids::ContentId;

use crate::{
    exec::RecordRef,
    kind::{Key, Kind, Namespace, Tag, Tier},
};

/// A segment's header: its magic, format, namespace and identity, in bytes.
pub const HEADER: usize = 128;
/// A segment's footer: its index's place and count, and its digest, in bytes.
pub const FOOTER: usize = 48;
/// One entry of a segment's index: key 32, offset u64, length u32, kind and checksum, in bytes.
pub const ENTRY: usize = 48;
/// What every payload and the index start on: the flat format's alignment, so a record read in
/// place is a record [`blaze_format::open`] takes.
pub const ALIGN: u64 = 16;
/// The most a segment can be, in bytes: what a fetch reads into memory at most, refused before
/// a byte is fetched.
pub const SEGMENT_MOST: u64 = 4 << 30;

// SegmentRef::new is const, where TryFrom cannot widen the host layout sizes.
const HEADER_BYTES: u64 = 128;
const FOOTER_BYTES: u64 = 48;
const ENTRY_BYTES: u64 = 48;
const _: () = {
    assert!(blaze_format::ALIGN == 16 && ALIGN == 16);
    assert!(HEADER == 128 && HEADER_BYTES == 128);
    assert!(FOOTER == 48 && FOOTER_BYTES == 48);
    assert!(ENTRY == 48 && ENTRY_BYTES == 48);
    assert!(HEADER_BYTES % ALIGN == 0 && ENTRY_BYTES % ALIGN == 0 && FOOTER_BYTES % ALIGN == 0);
};

/// What a put did.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Put {
    Written,
    /// The same bytes were already filed under the key.
    Same,
    /// Other bytes are filed under the key: two values under one key, a key that misses an
    /// input (rule 21). The caller refuses with the kind and key; nothing is overwritten.
    Other,
}

/// One root: what pruning keeps, with everything the root's record names.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RootRef {
    pub tag: Tag,
    pub key: ContentId,
}

/// A generation of the store: the manifest's number after a flip.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Generation(pub u64);

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Compacted {
    pub kept: u64,
    pub kept_bytes: u64,
    pub freed: u64,
    pub freed_bytes: u64,
}

/// A segment, local or in the shared bucket, by the digest over every byte of it: the name a
/// statement signs, a bucket object is filed under and a fetch is checked against. A pulled
/// segment is mapped like a local one.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct SegmentId(pub ContentId);

/// A segment's length: at least a header and a footer, at most [`SEGMENT_MOST`]. The one bound
/// a statement, a bundle, an outcome and an index entry share. Made only by [`SegmentLen::new`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct SegmentLen(u64);

impl SegmentLen {
    /// The least a segment can be: its header and its footer.
    pub const LEAST: u64 = HEADER_BYTES + FOOTER_BYTES;
    /// The most a segment can be.
    pub const MOST: u64 = SEGMENT_MOST;

    /// The length, or [`WireError::SegmentLen`] when it is outside `LEAST..=MOST`.
    pub const fn new(len: u64) -> Result<SegmentLen, WireError> {
        if len < SegmentLen::LEAST || len > SegmentLen::MOST {
            return Err(WireError::SegmentLen { len });
        }
        Ok(SegmentLen(len))
    }

    pub const fn get(self) -> u64 {
        self.0
    }
}

/// A segment as the bucket's objects and a [`Located`] name it: its id, its length, where its
/// index is and how many records it holds. Made only by [`SegmentRef::new`], which checks the
/// shape once, so a reference a decoder would refuse cannot be encoded (rule 76).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SegmentRef {
    digest: SegmentId,
    len: SegmentLen,
    index_at: u64,
    count: u32,
}

impl SegmentRef {
    /// The bytes of a reference on the wire.
    pub const ROW: usize = 56;

    /// The reference, or why not: a length out of [`SegmentLen`]'s bounds
    /// ([`WireError::SegmentLen`]), or an index that starts inside the header, is not on
    /// [`ALIGN`] or does not end where the footer starts ([`WireError::Index`]).
    pub const fn new(digest: SegmentId, len: u64, index_at: u64, count: u32) -> Result<SegmentRef, WireError> {
        let len = match SegmentLen::new(len) {
            Ok(len) => len,
            Err(why) => return Err(why),
        };
        let [a, b, c, d] = count.to_le_bytes();
        let entries = u64::from_le_bytes([a, b, c, d, 0, 0, 0, 0]) * ENTRY_BYTES;
        let ends = match index_at.checked_add(entries) {
            Some(run) => run.checked_add(FOOTER_BYTES),
            None => None,
        };
        let whole = match ends {
            Some(end) => end == len.get(),
            None => false,
        };
        if index_at < HEADER_BYTES || index_at % ALIGN != 0 || !whole {
            return Err(WireError::Index { len: len.get(), index_at, count });
        }
        Ok(SegmentRef { digest, len, index_at, count })
    }

    pub const fn digest(&self) -> SegmentId {
        self.digest
    }

    pub const fn segment_len(&self) -> SegmentLen {
        self.len
    }

    /// Its length in bytes.
    pub const fn size(&self) -> u64 {
        self.len.get()
    }

    /// Where its index starts, in bytes from the segment's start.
    pub const fn index_at(&self) -> u64 {
        self.index_at
    }

    pub const fn count(&self) -> u32 {
        self.count
    }

    /// Its row: digest 32, length u64, index offset u64, records u32, zero u32.
    pub fn encode(&self) -> [u8; SegmentRef::ROW] {
        let mut row = [0u8; SegmentRef::ROW];
        row[0..32].copy_from_slice(&self.digest.0.0);
        row[32..40].copy_from_slice(&self.len.get().to_le_bytes());
        row[40..48].copy_from_slice(&self.index_at.to_le_bytes());
        row[48..52].copy_from_slice(&self.count.to_le_bytes());
        row
    }

    /// The reference in `row`, exactly [`SegmentRef::ROW`] bytes with its padding zero, checked
    /// as [`SegmentRef::new`] checks.
    pub fn decode(row: &[u8]) -> Result<SegmentRef, WireError> {
        if row.len() != SegmentRef::ROW {
            return Err(WireError::Length { len: row.len(), wanted: SegmentRef::ROW });
        }
        if field_at::<4>(row, 52)? != [0; 4] {
            return Err(WireError::Padding { at: 52 });
        }
        SegmentRef::new(
            SegmentId(ContentId(field_at(row, 0)?)),
            u64::from_le_bytes(field_at(row, 32)?),
            u64::from_le_bytes(field_at(row, 40)?),
            u32::from_le_bytes(field_at(row, 48)?),
        )
    }
}

/// Where a record is: a byte range of a segment. What vouches for it is the segment's
/// [`Statement`] ([`Source::statement`]), checked once per segment, not per record.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Located {
    pub segment: SegmentRef,
    /// Its first byte, from the segment's start.
    pub at: u64,
    pub len: u32,
}

/// A builder's statement about one whole segment: that the segment of this id and length holds
/// `records` records of `namespace`, built by `toolchain` at `tier`. A key names inputs, not the
/// value, so a fetched segment is trusted only through one of these; its signature covers
/// [`Statement::body`]. Encoding and decoding check the layout only: the signature and the
/// signer are the [`Verifier`]'s.
///
/// Layout, [`Statement::LEN`] bytes: `BLRT`, format u32, namespace u64, segment id 32, length
/// u64, toolchain 32, records u32, tier u8 (its [`Tier`] number), zero 3, issued u64, signer 32
/// ([`Statement::BODY`] bytes signed), signature 64.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Statement {
    pub namespace: Namespace,
    pub segment: SegmentId,
    pub len: SegmentLen,
    /// The digest of the toolchain that built every record of the segment.
    pub toolchain: ContentId,
    pub records: u32,
    pub tier: Tier,
    /// When it was signed, in seconds since the Unix epoch: what a signer's validity window is
    /// checked against.
    pub issued: u64,
    /// The signer's public key.
    pub signer: [u8; 32],
    pub signature: [u8; 64],
}

impl Statement {
    /// Its bytes.
    pub const LEN: usize = 200;
    /// The bytes its signature covers: all but the signature.
    pub const BODY: usize = 136;
    /// Its format.
    pub const FORMAT: u32 = 1;
    const MAGIC: [u8; 4] = *b"BLRT";

    /// The signed part.
    pub fn body(&self) -> [u8; Statement::BODY] {
        let mut out = [0u8; Statement::BODY];
        out[0..4].copy_from_slice(&Statement::MAGIC);
        out[4..8].copy_from_slice(&Statement::FORMAT.to_le_bytes());
        out[8..16].copy_from_slice(&self.namespace.0.to_le_bytes());
        out[16..48].copy_from_slice(&self.segment.0.0);
        out[48..56].copy_from_slice(&self.len.get().to_le_bytes());
        out[56..88].copy_from_slice(&self.toolchain.0);
        out[88..92].copy_from_slice(&self.records.to_le_bytes());
        out[92] = self.tier.byte();
        out[96..104].copy_from_slice(&self.issued.to_le_bytes());
        out[104..136].copy_from_slice(&self.signer);
        out
    }

    /// Its bytes: the body, then the signature.
    pub fn encode(&self) -> [u8; Statement::LEN] {
        let mut out = [0u8; Statement::LEN];
        out[..Statement::BODY].copy_from_slice(&self.body());
        out[Statement::BODY..].copy_from_slice(&self.signature);
        out
    }

    /// The statement in `bytes`, exactly [`Statement::LEN`] of them: its magic, format,
    /// padding, tier and length checked; its signature not (the [`Verifier`]'s).
    pub fn decode(bytes: &[u8]) -> Result<Statement, WireError> {
        if bytes.len() != Statement::LEN {
            return Err(WireError::Length { len: bytes.len(), wanted: Statement::LEN });
        }
        let magic = field_at::<4>(bytes, 0)?;
        if magic != Statement::MAGIC {
            return Err(WireError::Magic { found: magic });
        }
        let format = u32::from_le_bytes(field_at(bytes, 4)?);
        if format != Statement::FORMAT {
            return Err(WireError::Format { found: format, wanted: Statement::FORMAT });
        }
        let [tier, a, b, c] = field_at::<4>(bytes, 92)?;
        if let Some(offset) = [a, b, c].iter().position(|&byte| byte != 0) {
            return Err(WireError::Padding { at: 93 + offset });
        }
        let tier = match tier {
            0 => Tier::Top,
            1 => Tier::Fast,
            found => return Err(WireError::Tier { found }),
        };
        Ok(Statement {
            namespace: Namespace(u64::from_le_bytes(field_at(bytes, 8)?)),
            segment: SegmentId(ContentId(field_at(bytes, 16)?)),
            len: SegmentLen::new(u64::from_le_bytes(field_at(bytes, 48)?))?,
            toolchain: ContentId(field_at(bytes, 56)?),
            records: u32::from_le_bytes(field_at(bytes, 88)?),
            tier,
            issued: u64::from_le_bytes(field_at(bytes, 96)?),
            signer: field_at(bytes, 104)?,
            signature: field_at(bytes, Statement::BODY)?,
        })
    }
}

/// Why bytes on the wire (a [`SegmentRef`]'s row, a [`Statement`]) are not one: the layout
/// only, before any trust is weighed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum WireError {
    /// `len` bytes where the form is `wanted`.
    Length { len: usize, wanted: usize },
    /// It does not start with its magic.
    Magic { found: [u8; 4] },
    /// Of format `found`; this blaze reads `wanted`.
    Format { found: u32, wanted: u32 },
    /// The padding byte at `at` is not zero.
    Padding { at: usize },
    /// A tier byte that names no [`Tier`].
    Tier { found: u8 },
    /// A segment length outside [`SegmentLen::LEAST`]`..=`[`SegmentLen::MOST`].
    SegmentLen { len: u64 },
    /// An index that starts inside the header, off [`ALIGN`], or does not end at the footer.
    Index { len: u64, index_at: u64, count: u32 },
}

impl fmt::Display for WireError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            WireError::Length { len, wanted } => write!(f, "{len} bytes where the form is {wanted}"),
            WireError::Magic { found } => write!(f, "it starts with {found:02x?}, not its magic"),
            WireError::Format { found, wanted } => write!(f, "it is of format {found}; this blaze reads {wanted}"),
            WireError::Padding { at } => write!(f, "its padding byte at {at} is not zero"),
            WireError::Tier { found } => write!(f, "its tier byte {found} names no tier"),
            WireError::SegmentLen { len } => write!(
                f,
                "a segment length of {len} bytes, outside {}..={} (a header and a footer, and the most a fetch reads)",
                SegmentLen::LEAST,
                SegmentLen::MOST
            ),
            WireError::Index { len, index_at, count } => write!(
                f,
                "an index of {count} entries at {index_at} in a segment of {len} bytes: it must start past the header, on {ALIGN} bytes, and end where the footer starts"
            ),
        }
    }
}

/// Why a fetched segment is refused, by the [`Verifier`] (its statement) or by the store (its
/// bytes' digest, [`Refused::Digest`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Refused {
    /// The signer is not a builder trusted for the statement's namespace.
    Untrusted { signer: [u8; 32] },
    /// The signer is trusted, but not at the time the statement was issued.
    Expired { signer: [u8; 32], issued: u64 },
    /// The signature does not hold over the statement's body under its signer's key.
    Signature { signer: [u8; 32] },
    /// The statement is of another namespace than the one the verifier verifies for.
    Namespace { found: Namespace, wanted: Namespace },
    /// The statement's toolchain is not the one this machine reads.
    Toolchain { found: ContentId, wanted: ContentId },
    /// The statement is about another segment than the one found.
    Segment { found: SegmentId, wanted: SegmentId },
    /// The statement gives another length than the segment found.
    Length { found: SegmentLen, wanted: SegmentLen },
    /// The fetched bytes' digest is not the segment's id: the store's one check of them.
    Digest { found: ContentId, wanted: SegmentId },
    /// The signer's key was revoked by its namespace's key list.
    Revoked { signer: [u8; 32] },
    /// The signer is known to the namespace, but not in the role that may sign this.
    Role { signer: [u8; 32] },
}

impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Refused::Untrusted { signer } => write!(f, "its signer {} is not a builder trusted for its namespace", Hex(signer)),
            Refused::Expired { signer, issued } => {
                write!(f, "its signer {} was not trusted when it was issued, at {issued}", Hex(signer))
            }
            Refused::Signature { signer } => write!(f, "its signature does not hold under its signer {}", Hex(signer)),
            Refused::Namespace { found, wanted } => {
                write!(f, "it is of namespace {:016x}, and it was asked of {:016x}", found.0, wanted.0)
            }
            Refused::Toolchain { found, wanted } => {
                write!(f, "it was built by toolchain {found:?}, and this machine reads {wanted:?}")
            }
            Refused::Segment { found, wanted } => {
                write!(f, "it is about segment {:?}, and the segment found is {:?}", found.0, wanted.0)
            }
            Refused::Length { found, wanted } => {
                write!(f, "it says {} bytes, and the segment found is {}", found.get(), wanted.get())
            }
            Refused::Digest { found, wanted } => {
                write!(f, "the fetched bytes digest to {found:?}, not the segment's id {:?}", wanted.0)
            }
            Refused::Revoked { signer } => write!(f, "its signer {} was revoked by its namespace's key list", Hex(signer)),
            Refused::Role { signer } => write!(f, "its signer {} is not in the role that may sign it", Hex(signer)),
        }
    }
}

/// A file of the store, as an error names it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StoreFile {
    Head,
    FlipLock,
    CacheTag,
    Directory,
    Log { id: u64 },
    Segment { id: u64 },
}

impl fmt::Display for StoreFile {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            StoreFile::Head => f.write_str("the head"),
            StoreFile::FlipLock => f.write_str("the flip lock"),
            StoreFile::CacheTag => f.write_str("the cache tag file"),
            StoreFile::Directory => f.write_str("the store's directory"),
            StoreFile::Log { id } => write!(f, "log {id}"),
            StoreFile::Segment { id } => write!(f, "segment {id}"),
        }
    }
}

/// Who put the value a key holds when another value meets it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Holder {
    /// A record a committed generation names: an earlier process's, or this one's after its
    /// commit.
    Committed,
    /// This process's own put, not yet committed (its batch, a lane, a segment being laid out).
    ThisProcess,
}

/// Two values under one key (rule 21), the one shape every raise site fills (rule 19): the key,
/// the held record and the refused one, each by kind and length, and where their bytes first
/// differ. What a site cannot know is `None`, never a guess: `len` for a read that asked kind
/// `tag` of a key holding another kind, `differs_at` where only the two index entries are at
/// hand (equal lengths whose checksums differ) or the bytes are equal and the kind is not.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TwoValues {
    pub key: ContentId,
    /// The refused value's kind: a put's, or the kind a read asked for.
    pub tag: Tag,
    /// The refused value's length; `None` for a read.
    pub len: Option<u64>,
    pub held_tag: Tag,
    pub held_len: u64,
    pub held: Holder,
    /// The offset of the first differing byte (the shorter's length when one is a prefix).
    pub differs_at: Option<u64>,
}

impl fmt::Display for TwoValues {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let held = match self.held {
            Holder::Committed => "a committed",
            Holder::ThisProcess => "this process's",
        };
        write!(f, "two values under one key {:?} (rule 21: the key misses an input of its value): {held} record of kind {} and {} bytes", self.key, self.held_tag.0, self.held_len)?;
        match self.len {
            Some(len) => write!(f, ", and a put of kind {} and {len} bytes", self.tag.0)?,
            None => write!(f, ", where a read asked kind {}", self.tag.0)?,
        }
        match (self.differs_at, self.len) {
            (Some(at), _) => write!(f, ", first differing at byte {at}"),
            (None, Some(len)) if len == self.held_len && self.tag == self.held_tag => f.write_str(", their bytes not at hand (their checksums differ)"),
            (None, _) => Ok(()),
        }
    }
}

/// Why a segment's row (or a segment about to be written) is not one a commit writes: one
/// variant a condition, each carrying its values (blaze-cas plain format.rs `Row::new`, the
/// one constructor that checks them, in this order).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RowRefused {
    /// `len` bytes, past the segment cap `most` ([`SEGMENT_MOST`] for the store).
    TooLong { len: u64, most: u64 },
    /// Its index starts at `index_at`, not a multiple of `align`.
    Unaligned { index_at: u64, align: u64 },
    /// `count` entries from `index_at` end at `end` (`None`: past `u64`), not at its footer
    /// before `len`.
    NotItsEnd { index_at: u64, count: u32, end: Option<u64>, len: u64 },
    /// Made in generation `row`, after the manifest's own `manifest`.
    NewerGeneration { row: u64, manifest: u64 },
    /// Touched in generation `row`, after the manifest's own `manifest`.
    NewerTouch { row: u64, manifest: u64 },
    /// Flags `flags` set outside the three a row holds.
    Flags { flags: u32 },
}

impl fmt::Display for RowRefused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RowRefused::TooLong { len, most } => write!(f, "its length {len} is past the segment cap of {most} bytes"),
            RowRefused::Unaligned { index_at, align } => write!(f, "its index at byte {index_at} is not aligned to {align}"),
            RowRefused::NotItsEnd { index_at, count, end: Some(end), len } => {
                write!(f, "its {count} index entries from byte {index_at} end at byte {end}, not at its footer in its {len} bytes")
            }
            RowRefused::NotItsEnd { index_at, count, end: None, len } => {
                write!(f, "its {count} index entries from byte {index_at} end past any length, not at its footer in its {len} bytes")
            }
            RowRefused::NewerGeneration { row, manifest } => write!(f, "it was made in generation {row}, after the manifest's generation {manifest}"),
            RowRefused::NewerTouch { row, manifest } => write!(f, "it was touched in generation {row}, after the manifest's generation {manifest}"),
            RowRefused::Flags { flags } => write!(f, "its flags {flags:#x} are not ones a row holds"),
        }
    }
}

/// What stopped a commit from proving a required record would survive publication.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CarryStop {
    /// No mapping identifies this key. A dropped segment need not have contained it.
    Missing,
    /// The original segment no longer provides the record.
    Unmapped { segment: u64 },
    /// Copying an old pointer would publish it as the newest value.
    Pointer { segment: u64 },
    /// Carry must preserve the original namespace.
    ReadOnly { segment: u64, namespace: Namespace },
    /// The extent location or payload range could not be validated.
    InvalidExtent { segment: u64 },
    /// A record is still missing after all permitted rounds.
    Exhausted { segment: u64 },
}

impl fmt::Display for CarryStop {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Missing => f.write_str("root recheck found no readable copy"),
            Self::Unmapped { segment } => write!(f, "no readable copy in original segment {segment:016x}"),
            Self::Pointer { segment } => write!(f, "cannot republish an old pointer from segment {segment:016x}"),
            Self::ReadOnly { segment, namespace } => write!(f, "segment {segment:016x} belongs to read-only namespace {namespace:?}"),
            Self::InvalidExtent { segment } => write!(f, "invalid extent in segment {segment:016x}"),
            Self::Exhausted { segment } => write!(f, "carry limit reached for segment {segment:016x}"),
        }
    }
}

/// A failure of the store, by name and class: never a formatted string.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum StoreError {
    /// The segment `segment` ends in a record cut short at byte `at`: dropped, and said.
    TornTail { segment: u64, at: u64 },
    /// The record of `tag`, `key` fails its checksum.
    Checksum { tag: Tag, key: ContentId },
    /// An OS call failed: which, on what, and the error number.
    Os { call: &'static str, what: &'static str, errno: i32 },
    /// The remote cache refused or failed: what, with its status.
    Remote { what: &'static str, status: u32 },
    /// A fetched segment refused: by its statement ([`Verifier`]) or its bytes' digest.
    Refused { segment: SegmentId, why: Refused },
    /// A segment's bytes are not a segment's layout: `what` is wrong at byte `at`.
    Layout { segment: SegmentId, what: &'static str, at: u64 },
    /// Bytes on the wire (`what`: a statement, a segment reference) are not of their form.
    Wire { what: &'static str, why: WireError },
    /// A file of the store (`what`: a manifest, a segment, the head) is of format `found`; this
    /// blaze reads `wanted`.
    Format { what: &'static str, found: u32, wanted: u32 },
    /// Generation `generation`'s manifest: `what` is wrong at byte `at`.
    Manifest { generation: u64, what: &'static str, at: u64 },
    /// Generation `generation`'s manifest names `segment` (its row at byte `at`) in a shape no
    /// commit writes (blaze-cas plain format.rs `Row`): on encode the commit is refused and the
    /// store stops; on open the store does not open.
    Row { generation: u64, segment: u64, at: u64, why: RowRefused },
    /// A segment of `namespace` refused before it is written: its shape is not one a row holds
    /// (blaze-cas plain core.rs `copy_live`, `lay_out`).
    Shape { namespace: Namespace, why: RowRefused },
    /// Two values under one key (rule 21: the key misses an input), each side as the raise
    /// site knows it (rule 19).
    TwoValues(TwoValues),
    /// A namespace other than the one asked: a key is never answered from a namespace the
    /// caller did not ask for.
    Namespace { found: Namespace, wanted: Namespace },
    /// A fetch of `segment` returned `len` bytes where its reference names `wanted`.
    Fetched { segment: SegmentId, len: u64, wanted: u64 },
    /// A segment generation `generation` names is gone or cannot be mapped (`what`): removed
    /// outside blaze, or lost in a power cut; its records are dropped, and said. Also a lazy
    /// map asked more than the grace after the open (blaze-cas plain probe.rs, "THE GRACE"):
    /// refused, never retried. A short command cannot reach it; a long-lived holder (the
    /// `blaze run` parent, any helper) maps every segment once its child has started, off the
    /// path to `main`, and re-opens the head whenever it needs a record committed after its open.
    Lost { segment: u64, generation: u64, what: &'static str },
    /// The store's driver ended `what` (a commit, a compaction slice, an open) without the
    /// outcome it owes.
    Unfinished { what: &'static str },
    /// The store waited for `waited_for` past its bound.
    Stalled { waited_for: &'static str },
    /// The record of `tag`, `key` is `len` bytes: more than a segment's entry can say.
    TooLong { tag: Tag, key: ContentId, len: u64 },
    /// A put into `namespace`, which this machine does not write (it is not a trusted writer of
    /// it): private builds stay local.
    NotWritable { namespace: Namespace },
    /// The record of `tag`, `key` was put by this process and is not committed yet: it has no
    /// mapped place, so it is said, never answered as absent.
    Uncommitted { tag: Tag, key: ContentId },
    /// An IO effect of the store failed: `doing` what, on which `file`, and the driver's own
    /// text of the error (blaze-core's IO error carries no number yet; it becomes one when it
    /// does).
    Io { doing: &'static str, file: StoreFile, error: String },
    /// The driver completed effect `op`, index `index`, that the core did not ask for in
    /// `phase`: a driver's bug, said rather than absorbed.
    Unasked { op: u8, index: u32, phase: &'static str },
    /// The head is not a head this blaze made: `what` is wrong at byte `at`.
    Head { what: &'static str, at: u64 },
    /// A segment of this boot is `len` bytes where its row in generation `generation` names
    /// `named`: changed outside blaze.
    Changed { segment: u64, generation: u64, len: u64, named: u64 },
    /// A commit took `took_s` seconds, past the grace of `grace_s` that keeps its files.
    CommitTooSlow { took_s: u64, grace_s: u64 },
    /// One commit's segments alone are `request_bytes`, past the store's cap of `cap_bytes`: no
    /// reclamation could make room for it. (A store over its cap otherwise only owes
    /// reclamation, which the next commands' slices pay; nothing fails or waits for it.)
    OverCap { request_bytes: u64, cap_bytes: u64 },
    /// The store was asked for something while in `phase`, which takes no such ask.
    Busy { phase: &'static str },
    /// The root `key` of generation `generation` names a record no segment holds.
    RootGone { generation: u64, key: ContentId },
    /// Refused before publication. Count attempted rounds, including a failed copy.
    SweptUnder { key: ContentId, rounds: u32, why: CarryStop },
    /// The indexed root `root` of generation `generation` names the index `index`, which no
    /// segment holds (blaze-cas `Plain::root_through`).
    IndexGone { generation: u64, root: ContentId, index: ContentId },
    /// The indexed root `root` names `key`, whose record is filed under `tag`, not as an index.
    NotAnIndex { root: ContentId, key: ContentId, tag: Tag },
    /// An index of `keys` keys (or an indexed root of `keys` indexes), past the most one holds.
    IndexOver { keys: u64, most: u64 },
    /// The root `root` was asked to name `key`, which no one put: not this command's put, not
    /// held, not committed in a namespace read (blaze-cas `Driven::root_names_held`, D200's
    /// set-time guard). A writer's bug, refused when the root is set, on every boot.
    RootNamesUnheld { root: String, key: ContentId },
    /// A bucket object (`object`: its name in the bucket) was refused or failed: `what`, with
    /// the bucket's status (0 when it gave none).
    RemoteObject { what: &'static str, object: String, status: u32 },
    /// A failure only printed, never matched on.
    Other { what: &'static str },
}

impl fmt::Display for StoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            StoreError::TornTail { segment, at } => {
                write!(f, "segment {segment} ends in a torn record at byte {at}; dropped")
            }
            StoreError::Checksum { tag, key } => {
                write!(f, "the record of kind {} key {key:?} fails its checksum", tag.0)
            }
            StoreError::Os { call, what, errno } => write!(f, "{call} on {what} failed: errno {errno}"),
            StoreError::Remote { what, status } => write!(f, "the remote cache: {what} ({status})"),
            StoreError::Refused { segment, why } => write!(f, "segment {:?} refused: {why}", segment.0),
            StoreError::Layout { segment, what, at } => {
                write!(f, "segment {:?} is not a segment: {what} at byte {at}", segment.0)
            }
            StoreError::Wire { what, why } => write!(f, "{what}: {why}"),
            StoreError::Format { what, found, wanted } => {
                write!(f, "{what} is of format {found}, and this blaze reads format {wanted}")
            }
            StoreError::Manifest { generation, what, at } => {
                write!(f, "generation {generation}'s manifest: {what} at byte {at}")
            }
            StoreError::Row { generation, segment, at, why } => {
                write!(f, "generation {generation}'s manifest: segment {segment:016x} (its row at byte {at}) is not one a commit writes: {why}")
            }
            StoreError::Shape { namespace, why } => {
                write!(f, "a segment of namespace {:016x} is refused before it is written: {why}", namespace.0)
            }
            StoreError::TwoValues(two) => write!(f, "{two}"),
            StoreError::Namespace { found, wanted } => write!(
                f,
                "namespace {:016x} where {:016x} was asked: a key is never answered from a namespace the caller did not ask for",
                found.0, wanted.0
            ),
            StoreError::Fetched { segment, len, wanted } => {
                write!(f, "segment {:?}: {len} bytes fetched, {wanted} named", segment.0)
            }
            StoreError::Lost { segment, generation, what } => {
                write!(f, "segment {segment:016x}, named by generation {generation}: {what}; its records are dropped")
            }
            StoreError::Unfinished { what } => write!(f, "the store's driver ended {what} without an outcome"),
            StoreError::Stalled { waited_for } => write!(f, "the store stalled waiting for {waited_for}"),
            StoreError::TooLong { tag, key, len } => {
                write!(f, "the record of kind {} key {key:?} is {len} bytes: too long for a segment", tag.0)
            }
            StoreError::NotWritable { namespace } => {
                write!(f, "namespace {:016x} is not written by this machine", namespace.0)
            }
            StoreError::Uncommitted { tag, key } => {
                write!(f, "the record of kind {} key {key:?} is put but not committed: it has no mapped place yet", tag.0)
            }
            StoreError::Io { doing, file, error } => write!(f, "{doing} {file} failed: {error}"),
            StoreError::Unasked { op, index, phase } => {
                write!(f, "the driver completed effect {op} (index {index}) that the store did not ask for while {phase}")
            }
            StoreError::Head { what, at } => write!(f, "the store's head is not one this blaze made: {what} at byte {at}"),
            StoreError::Changed { segment, generation, len, named } => write!(
                f,
                "segment {segment} is {len} bytes, and generation {generation} names {named}: changed outside blaze"
            ),
            StoreError::CommitTooSlow { took_s, grace_s } => {
                write!(f, "a commit took {took_s} s, past the {grace_s} s that keep its files")
            }
            StoreError::OverCap { request_bytes, cap_bytes } => write!(
                f,
                "one commit of {request_bytes} bytes is larger than the store's cap of {cap_bytes} bytes (plain store settings `cap_mib`): raise the cap"
            ),
            StoreError::Busy { phase } => write!(f, "the store is {phase}, and takes no such ask then"),
            StoreError::RootGone { generation, key } => {
                write!(f, "the root {key:?} of generation {generation} names a record no segment holds")
            }
            StoreError::SweptUnder { key, rounds, why } => write!(
                f,
                "commit refused for record {key:?} (carry rounds attempted: {rounds}): {why}"
            ),
            StoreError::IndexGone { generation, root, index } => {
                write!(f, "the indexed root {root:?} of generation {generation} names the index {index:?}, which no segment holds")
            }
            StoreError::NotAnIndex { root, key, tag } => {
                write!(f, "the indexed root {root:?} names {key:?}, a record of kind {}, not an index", tag.0)
            }
            StoreError::IndexOver { keys, most } => {
                write!(f, "an index of {keys} keys is past the most one holds, {most}: refused, never cut")
            }
            StoreError::RootNamesUnheld { root, key } => {
                write!(f, "the root `{root}` names {key:?}, which was never put (not this command's put, not held, not committed): a writer's bug, refused when the root is set")
            }
            StoreError::RemoteObject { what, object, status } => {
                write!(f, "the remote cache: {what} for `{object}` ({status})")
            }
            StoreError::Other { what } => f.write_str(what),
        }
    }
}

/// What the store's proof that a segment's bytes were checked must be (blaze-cas's
/// `Verified<Segment>` meets it). Bytes are verified once, not on every read (decision 18):
///
/// - Made only by the store's one check of a segment: a segment this process wrote is trusted
///   as written; a segment of an earlier boot is checked in full once (its digest over every
///   byte, its layout) and the result recorded in the generation manifest; a fetched segment's
///   statement ([`Verifier`]) and digest are checked once at fetch and recorded.
/// - Branded with what it is valid for: the generation it was checked in, and the segment.
/// - At most one word beyond the segment's id; no pointer, no count.
///
/// A read of a record in a proved segment checks nothing: its checksum and layout were covered
/// by the segment's check.
pub trait SegmentProof: Copy {
    fn segment(&self) -> SegmentId;
    fn generation(&self) -> Generation;
}

/// The proof of a store that holds its bytes only in this process (a simulation's): everything
/// in it was written by this process, so it is trusted as written. Not for a store on disk.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct InProcess;

impl SegmentProof for InProcess {
    fn segment(&self) -> SegmentId {
        SegmentId(ContentId([0; 32]))
    }

    fn generation(&self) -> Generation {
        Generation(0)
    }
}

/// A record as read: its bytes and the proof of the segment they are in.
#[derive(Clone, Copy, Debug)]
pub struct Read<V, H> {
    pub bytes: H,
    pub from: V,
}

/// The store, as one process sees it: the generation it mapped at start, plus its own segment.
///
/// The invariants:
/// - A key's bytes never change: [`Store::put`] of other bytes under a filed key is
///   [`Put::Other`], and nothing is overwritten. A put of bytes the store holds writes nothing.
/// - What [`Store::read`] and [`Store::map`] return is 16-aligned, in a segment whose proof is
///   returned with it, and stays valid for the borrow: a mapped segment is not unmapped while
///   the process runs. Neither checks anything per record.
/// - A record put by this process is readable by it at once, and by other processes after
///   [`Store::commit`].
/// - A record is filed in the namespace its put names, and only there.
pub trait Store {
    /// A small record read into the asking task's frame.
    type Held<A: Allocator>: Deref<Target = [u8]>;
    /// The proof that a segment's bytes were checked once.
    type Verified: SegmentProof;

    /// The record of kind `K` under `key`, read by `pread` into `frame`; `None` when no
    /// generation holds it and the remote has none.
    fn read<K: Kind, A: Allocator>(
        &self,
        key: &Key<K>,
        frame: A,
    ) -> Result<Option<Read<Self::Verified, Self::Held<A>>>, StoreError>;

    /// The record of kind `K` under `key`, in place in its mapped segment: for
    /// [`Layout::Plain`](crate::kind::Layout::Plain) kinds.
    fn map<K: Kind>(&self, key: &Key<K>) -> Result<Option<Read<Self::Verified, &[u8]>>, StoreError>;

    /// Files `bytes` under `key` in `namespace`, in this process's segment for that namespace.
    /// No sync. The driver computes `namespace` once per package
    /// ([`crate::kind::namespace_of`]); a store never derives one.
    fn put<K: Kind>(&self, key: &Key<K>, namespace: Namespace, bytes: &[u8]) -> Result<Put, StoreError>;

    /// Publishes this process's segment: the generation flip.
    fn commit(&self) -> Result<Generation, StoreError>;

    /// Compacts into new segments what `roots` reach, under `cap` bytes, and unlinks the rest;
    /// run beside builds, never blocking a reader.
    fn compact(&self, roots: &[RootRef], cap: u64) -> Result<Compacted, StoreError>;
}

/// The fetch-on-miss seam: a shared cache (CI writes everything it builds; anyone reads; std's
/// and blaze-std's records ship as bundles). No upload here; no credentials assumed. Object
/// safe, so the plain store's driver holds a `&mut dyn Source`.
pub trait Source {
    /// Where each of `keys` is in `namespace`, in one round trip per index shard: `found[i]`
    /// for `keys[i]`, `None` where the source holds none (`found` is `keys.len()` long; a
    /// negative answer is cached by the caller). Every answer is of `namespace`: a source never
    /// answers from another.
    fn find(&mut self, namespace: Namespace, keys: &[RecordRef], found: &mut [Option<Located>]) -> Result<(), StoreError>;

    /// The bytes `range` of `segment` into `out`, exactly `range.end - range.start` of them;
    /// unchecked (the store checks a whole fetched segment's digest once).
    fn fetch_into(&mut self, segment: &SegmentRef, range: Range<u64>, out: &mut [u8]) -> Result<(), StoreError>;

    /// The statement that vouches for `segment`, decoded ([`Statement::decode`]) and not yet
    /// verified.
    fn statement(&mut self, segment: &SegmentRef) -> Result<Statement, StoreError>;
}

/// Checks a fetched segment's statement once, before a byte of the segment is read, mapped or
/// filed; the store records the result, with its own digest check, as its [`SegmentProof`].
///
/// The invariant, and the split of it: nothing fetched is read, mapped or filed unless
/// - `verify` accepted its statement: the signer is a builder trusted for the statement's
///   namespace at the time it was issued, the signature holds over [`Statement::body`], the
///   statement's segment id and length are `segment`'s, its namespace is the one this verifier
///   verifies for (an implementation is bound to one namespace) and its toolchain the one this
///   machine reads; and
/// - the digest over every fetched byte is `segment`'s id: the store's one check of the bytes,
///   refused as [`Refused::Digest`]. A verifier never sees the bytes, and the store never weighs
///   a signer.
///
/// Neither check is repeated for a segment once recorded (decision 18).
pub trait Verifier {
    fn verify(&self, statement: &Statement, segment: &SegmentRef) -> Result<(), Refused>;
}

/// No shared cache: every find finds nothing, so nothing is ever fetched from it.
#[derive(Clone, Copy, Debug, Default)]
pub struct NoSource;

impl Source for NoSource {
    fn find(&mut self, _namespace: Namespace, _keys: &[RecordRef], found: &mut [Option<Located>]) -> Result<(), StoreError> {
        found.fill(None);
        Ok(())
    }

    fn fetch_into(&mut self, _segment: &SegmentRef, _range: Range<u64>, _out: &mut [u8]) -> Result<(), StoreError> {
        Err(StoreError::Other { what: "a fetch from no shared cache, whose find found nothing" })
    }

    fn statement(&mut self, _segment: &SegmentRef) -> Result<Statement, StoreError> {
        Err(StoreError::Other { what: "a statement from no shared cache, whose find found nothing" })
    }
}

fn field_at<const N: usize>(bytes: &[u8], at: usize) -> Result<[u8; N], WireError> {
    bytes.get(at..).and_then(|tail| tail.first_chunk::<N>()).copied()
        .ok_or(WireError::Length { len: bytes.len(), wanted: at.saturating_add(N) })
}
