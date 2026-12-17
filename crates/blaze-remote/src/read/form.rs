//! The objects an origin holds for the read path (remote-read.md, "Objects"), their encoders and
//! their decoders. Every decoder checks its object's length against a limit before it reads a
//! field, and a digest or a signature before it trusts one. Nothing here does IO.
//!
//! Little-endian. Names are built only from a digest's hex ([`Object::name`]): no byte read from
//! an origin ever becomes part of a name, so no name can leave its namespace.
//!
//! - `head`, [`HEAD_LEN`] bytes: `BLRH`, format u32, namespace u64, generation u64, the
//!   manifest's digest (32) and length u64, the signer's public key (32), then the signature
//!   (64) over bytes `0..96` under [`HEAD_DOMAIN`].
//! - `manifest-<digest>`: `BLRM`, format u32, namespace u64, rows u32, zero u32, generation
//!   u64, then rows of [`ROW`] bytes, sorted by segment digest, each segment once: segment
//!   digest 32, segment length u64, index offset u64, records u32, pages u32, entries a page
//!   u32, zero u32, summary digest 32, summary length u64, wire length u64. Its digest is the
//!   head's.
//! - `seg-<digest>`: the plain store's segment, byte for byte (blaze-cas `seal_segment`): the
//!   payloads are read from it by range, in place.
//! - `segz-<digest>`: the `BZS1` OpenZL-style structured columnar wire encoding of
//!   `seg-<digest>` ([`crate::wire_segment`]): fetched whole in one GET by fresh homes taking a
//!   published set.
//! - `sum-<segment digest>`: `BLRF`, format u32, segment digest 32, records u32, pages u32,
//!   entries a page u32, filter length u32, zero u64; the segment's [`Fuse8`] over its keys'
//!   first eight bytes; zeros to 8; then per index page its first key (32) and its digest (32).
//!   Its digest is the manifest row's.
//! - `idx-<segment digest>`: the segment's index entries, each the store's own 48 bytes
//!   (blaze-cas `Entry`) and the value's digest (32, [`crate::segment::value_digest`]), in key
//!   order, read a page at a time. A page's digest is in the summary.
//! - `prefix`: the head's bytes, then the manifest's, then each row's summary in the manifest's
//!   row order (published.md): nothing of its own, so each part passes its own check above, and
//!   its length is the sum the head and the rows say ([`decode_prefix`]).

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::fmt;

use blaze_cas::plain::{Entry, Namespace};
use blaze_ids::ContentId;
use blaze_ids::fuse::Fuse8;
use blaze_hex::Hex;
use blaze_keyed::store::{ENTRY, FOOTER, HEADER, SEGMENT_MOST};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, TextHead, Vec, cap, replace_linear};

use crate::trust::{Ledger, PublicKey};
use crate::wire::{id_at, key_at, sig_at, u32_at, u64_at};
use crate::wire_segment::{WIRE_MIN_LEN, WIRE_MOST};

/// The read path's own objects' format.
/// Format 1 had 104-byte manifest rows without `wire_len`; format 2 adds `wire_len: u64` (112
/// bytes) naming the `BZS1` `segz-<digest>` object length for single-GET whole-set downloads.
pub const FORMAT: u32 = 2;
pub const HEAD_LEN: usize = 160;
/// The bytes of a head its signature covers.
pub const HEAD_SIGNED: usize = 96;
pub const HEAD_DOMAIN: &str = "blaze-remote origin head 1";
pub const MANIFEST_DOMAIN: &str = "blaze-remote origin manifest 1";
pub const SUMMARY_DOMAIN: &str = "blaze-remote origin summary 1";
pub const PAGE_DOMAIN: &str = "blaze-remote origin index page 1";
const HEAD_MAGIC: [u8; 4] = *b"BLRH";
const MANIFEST_MAGIC: [u8; 4] = *b"BLRM";
const SUMMARY_MAGIC: [u8; 4] = *b"BLRF";
pub const MANIFEST_HEADER: usize = 32;
pub const ROW: usize = 112;
/// Segments one manifest names at most: a manifest is then at most 416 KiB.
pub const ROWS_MOST: u32 = 4096;
pub const MANIFEST_MOST: u64 = crate::wide(MANIFEST_HEADER + ROW * crate::index(ROWS_MOST));
pub const SUMMARY_HEADER: usize = 64;
/// A page's first key and digest in a summary.
pub const FENCE: usize = 64;
/// A summary's bytes at most: a segment of about 4 million records.
pub const SUMMARY_MOST: u64 = 8 << 20;
/// One entry of an `idx-` object: the store's entry and the value's digest.
pub const REMOTE_ENTRY: usize = ENTRY + 32;
/// Entries an index page holds at most, so a page is at most 64 KiB: one ranged read.
pub const PAGE_ENTRIES_MOST: u32 = {
    // The quotient is bounded by 64 KiB, so the upper four bytes are zero.
    let [a, b, c, d, ..] = ((64 << 10) / REMOTE_ENTRY).to_le_bytes();
    u32::from_le_bytes([a, b, c, d])
};
/// Records a segment holds at most, as a manifest row may say.
pub const COUNT_MOST: u32 = 1 << 26;
/// A prefix's bytes at most, whatever a reader's `Limits::prefix_most` says: the head, a
/// manifest and the summaries of a published set of some millions of records.
pub const PREFIX_MOST: u64 = 16 << 20;
/// Hash domain for a `BZPK` v1 pack index object's digest (`pack-<hex64>`).
pub const PACK_INDEX_DOMAIN: &str = "blaze-remote pack index 1";
/// Maximum byte length of one `BZPK` v1 pack index object (4 MiB).
pub const PACK_INDEX_MOST: u64 = 4 << 20;
/// Maximum unique segments referenced by one `BZPK` v1 pack index.
pub const PACK_SEGMENTS_MOST: u32 = ROWS_MOST;
/// Maximum records listed in one `BZPK` v1 pack index.
pub const PACK_RECORDS_MOST: u32 = 1 << 20;

/// An object of an origin, by what it is. Its name is spelt from a digest's hex alone.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Object {
    Head,
    /// The head, the manifest and every summary in one object (published.md, "The origin's
    /// layout"): what a fresh reader asks first, in one read.
    Prefix,
    Manifest(ContentId),
    Segment(ContentId),
    /// `BZS1` columnar wire encoding of [`Object::Segment`]: fetched whole in one GET.
    SegmentWire(ContentId),
    Summary(ContentId),
    Index(ContentId),
    /// `BZPK` v1 segment-packed closure index (`pack-<hex64>`): immutable, content-addressed.
    PackIndex(ContentId),
}

/// An object's name: `head`, or a prefix and 64 lowercase hex digits. At most 73 bytes, every one
/// of `[a-z0-9-]`, so it never holds a `/`, a `.` or anything else a path could be made of.
#[derive(Clone, Copy)]
pub struct Name(TextHead<{ "manifest-".len() + 64 }>);

impl Name {
    pub fn as_str(&self) -> &str {
        self.0.kept()
    }
}

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl Object {
    pub fn name(&self) -> Name {
        let (prefix, digest) = match self {
            Object::Head => return Name(TextHead::of("head")),
            Object::Prefix => return Name(TextHead::of("prefix")),
            Object::Manifest(id) => ("manifest-", id),
            Object::Segment(id) => ("seg-", id),
            Object::SegmentWire(id) => ("segz-", id),
            Object::Summary(id) => ("sum-", id),
            Object::Index(id) => ("idx-", id),
            Object::PackIndex(id) => ("pack-", id),
        };
        Name(TextHead::shown(&format_args!("{prefix}{}", Hex(&digest.0))))
    }
}

impl fmt::Display for Object {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // A digest's first 12 hex digits name it in a message, as the store's reports do.
        let name = self.name();
        let text = name.as_str();
        f.write_str(text.get(..match self {
            Object::Head => 4,
            Object::Prefix => 6,
            Object::Manifest(_) => 9 + 12,
            Object::SegmentWire(_) | Object::PackIndex(_) => 5 + 12,
            Object::Segment(_) | Object::Summary(_) | Object::Index(_) => 4 + 12,
        }).unwrap_or(text))
    }
}

/// Why a fetched object was refused: each names the object (rule 19).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Refused {
    Allocation(AllocFailure),
    /// Its bytes are not the ones its digest (from the object that names it) says.
    Digest { object: Object },
    /// Not of this form: what is wrong, and at which byte.
    Malformed { object: Object, what: &'static str, at: u64 },
    /// Of another format.
    Format { object: Object, found: u32, wanted: u32 },
    /// A length it says is past what this reader takes, refused before anything is allocated.
    TooLarge { object: Object, what: &'static str, len: u64, most: u64 },
    /// Of another namespace than the one asked.
    Namespace { found: Namespace, wanted: Namespace },
    /// The head's signature does not stand.
    Signature { signer: PublicKey, why: SignatureWhy },
}

impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Refused::Allocation(error) => write!(f, "reading remote metadata: {error}"),
            Refused::Digest { object } => write!(f, "{object}: its bytes are not the ones its digest names (torn, cut or forged)"),
            Refused::Malformed { object, what, at } => write!(f, "{object} at byte {at}: {what}"),
            Refused::Format { object, found, wanted } => write!(f, "{object}: format {found}, this blaze reads {wanted}"),
            Refused::TooLarge { object, what, len, most } => write!(f, "{object}: {what} is {len}, past the {most} this reader takes"),
            Refused::Namespace { found, wanted } => write!(f, "head: of namespace {:#x}, {:#x} was asked", found.0, wanted.0),
            Refused::Signature { signer, why } => {
                write!(f, "head: signed by {}: {why}", Hex(signer.0.get(..6).unwrap_or(&signer.0)))
            }
        }
    }
}

/// Why a signature does not stand.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SignatureWhy {
    /// The signer is not a key this reader was given for the namespace.
    UnknownSigner,
    /// The signature is not the signer's over the head: blaze-ed25519's reason.
    Invalid(blaze_ed25519::Refused),
    /// The signature stands, but the head's generation is below one this reader has taken for
    /// its set (a rollback to an older published set: blaze-remote published/set.rs).
    Stale { generation: u64, seen: u64 },
}

impl fmt::Display for SignatureWhy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SignatureWhy::UnknownSigner => f.write_str("a key this blaze was not given for the namespace"),
            SignatureWhy::Invalid(why) => write!(f, "the signature is not its signer's over the head: {why}"),
            SignatureWhy::Stale { generation, seen } => {
                write!(f, "its generation {generation} is below the {seen} this home has taken for the set: an older set served again (a rollback), not read")
            }
        }
    }
}

/// The check of a head's signature: the one seam where a signature primitive plugs in
/// (remote-read.md, "The gap"). `Ok` only when `signer` is a key given for `namespace` and
/// `signature` is its signature over `domain || 0 || message`.
pub trait HeadCheck {
    fn check(&self, namespace: Namespace, signer: &PublicKey, domain: &'static str, message: &[u8], signature: &[u8; 64]) -> Result<(), SignatureWhy>;
}

/// Ed25519 over the keys given for one namespace, by blaze-ed25519 (remote-read.md, "Ed25519,
/// written here"): RFC 8032's strict check, no third-party code, in every shape of this crate.
/// Each check is counted in `ledger`, the reader's (`'l` is its allocator, apart from the
/// borrow `'k`: a `Ledger` is invariant in it).
pub struct Ed25519Keys<'k, 'l> {
    pub namespace: Namespace,
    pub keys: &'k [PublicKey],
    pub ledger: &'k Ledger<'l>,
}

impl HeadCheck for Ed25519Keys<'_, '_> {
    fn check(&self, namespace: Namespace, signer: &PublicKey, domain: &'static str, message: &[u8], signature: &[u8; 64]) -> Result<(), SignatureWhy> {
        if namespace != self.namespace || !self.keys.contains(signer) {
            return Err(SignatureWhy::UnknownSigner);
        }
        if let Err(why) = crate::trust::verify_sig(signer, domain, message, signature, self.ledger) {
            return Err(SignatureWhy::Invalid(why));
        }
        Ok(())
    }
}

/// A namespace's head: which manifest is current.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Head {
    pub namespace: Namespace,
    pub generation: u64,
    pub manifest: ContentId,
    pub manifest_len: u64,
    pub signer: PublicKey,
}

impl Head {
    /// Its bytes, signed by `sign` (given `domain` and the signed bytes).
    pub fn encode(&self, sign: impl FnOnce(&'static str, &[u8]) -> [u8; 64]) -> [u8; HEAD_LEN] {
        let mut body = [0u8; HEAD_SIGNED];
        let fields = HEAD_MAGIC.into_iter()
            .chain(FORMAT.to_le_bytes())
            .chain(self.namespace.0.to_le_bytes())
            .chain(self.generation.to_le_bytes())
            .chain(self.manifest.0)
            .chain(self.manifest_len.to_le_bytes())
            .chain(self.signer.0);
        for (dst, byte) in body.iter_mut().zip(fields) {
            *dst = byte;
        }
        let signature = sign(HEAD_DOMAIN, &body);
        let mut out = [0u8; HEAD_LEN];
        for (dst, byte) in out.iter_mut().zip(body.into_iter().chain(signature)) {
            *dst = byte;
        }
        out
    }

    /// The head `bytes` are, its signature checked by `check` before any field is believed.
    pub fn decode(bytes: &[u8], namespace: Namespace, check: &dyn HeadCheck) -> Result<Head, Refused> {
        let object = Object::Head;
        if bytes.len() != HEAD_LEN {
            return Err(Refused::Malformed { object, what: "a head is 160 bytes", at: crate::wide(bytes.len()) });
        }
        if !bytes.starts_with(&HEAD_MAGIC) {
            return Err(Refused::Malformed { object, what: "does not start with `BLRH`", at: 0 });
        }
        let short = Refused::Malformed { object, what: "short head", at: crate::wide(bytes.len()) };
        let found = u32_at(bytes, 4).ok_or(short)?;
        if found != FORMAT {
            return Err(Refused::Format { object, found, wanted: FORMAT });
        }
        let found = Namespace(u64_at(bytes, 8).ok_or(short)?);
        if found == Namespace::LOCAL {
            return Err(Refused::Malformed { object, what: "a local namespace has no remote head", at: 8 });
        }
        if found != namespace {
            return Err(Refused::Namespace { found, wanted: namespace });
        }
        let signer = PublicKey(key_at(bytes, 64).ok_or(short)?);
        if !crate::planted(crate::Plant::HeadUnsigned) {
            let body = bytes.get(..HEAD_SIGNED).ok_or(Refused::Malformed { object, what: "short signed head", at: crate::wide(bytes.len()) })?;
            check.check(namespace, &signer, HEAD_DOMAIN, body, &sig_at(bytes, 96).ok_or(short)?).map_err(|why| Refused::Signature { signer, why })?;
        }
        let manifest_len = u64_at(bytes, 56).ok_or(short)?;
        if !(crate::wide(MANIFEST_HEADER)..=MANIFEST_MOST).contains(&manifest_len) {
            return Err(Refused::TooLarge { object, what: "the manifest's length", len: manifest_len, most: MANIFEST_MOST });
        }
        Ok(Head { namespace, generation: u64_at(bytes, 16).ok_or(short)?, manifest: id_at(bytes, 24).ok_or(short)?, manifest_len, signer })
    }
}

/// One segment as a manifest names it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Row {
    pub segment: ContentId,
    pub len: u64,
    pub index_at: u64,
    pub count: u32,
    pub pages: u32,
    pub page_entries: u32,
    pub summary: ContentId,
    pub summary_len: u64,
    /// Byte length of the `BZS1` wire object (`segz-<segment>`).
    pub wire_len: u64,
}

impl Row {
    /// The entries of page `page`.
    pub fn page_len(&self, page: u32) -> u32 {
        self.count.saturating_sub(page.saturating_mul(self.page_entries)).min(self.page_entries)
    }

    fn encode_into(&self, emit: &mut impl FnMut(&[u8]) -> Result<(), AllocFailure>) -> Result<(), AllocFailure> {
        emit(&self.segment.0)?;
        emit(&self.len.to_le_bytes())?;
        emit(&self.index_at.to_le_bytes())?;
        emit(&self.count.to_le_bytes())?;
        emit(&self.pages.to_le_bytes())?;
        emit(&self.page_entries.to_le_bytes())?;
        emit(&0u32.to_le_bytes())?;
        emit(&self.summary.0)?;
        emit(&self.summary_len.to_le_bytes())?;
        emit(&self.wire_len.to_le_bytes())
    }

    /// The row at `bytes[..ROW]`, every field held to what a sealed segment can be.
    fn decode(object: Object, bytes: &[u8], at: u64) -> Result<Row, Refused> {
        let bad = |what| Refused::Malformed { object, what, at };
        let short = bad("short manifest row");
        let row = Row {
            segment: id_at(bytes, 0).ok_or(short)?,
            len: u64_at(bytes, 32).ok_or(short)?,
            index_at: u64_at(bytes, 40).ok_or(short)?,
            count: u32_at(bytes, 48).ok_or(short)?,
            pages: u32_at(bytes, 52).ok_or(short)?,
            page_entries: u32_at(bytes, 56).ok_or(short)?,
            summary: id_at(bytes, 64).ok_or(short)?,
            summary_len: u64_at(bytes, 96).ok_or(short)?,
            wire_len: u64_at(bytes, 104).ok_or(short)?,
        };
        if u32_at(bytes, 60).ok_or(short)? != 0 {
            return Err(bad("a row's reserved word is not zero"));
        }
        if row.len > SEGMENT_MOST || row.len < crate::wide(HEADER + FOOTER) {
            return Err(Refused::TooLarge { object, what: "a segment's length", len: row.len, most: SEGMENT_MOST });
        }
        if row.wire_len > WIRE_MOST || row.wire_len < WIRE_MIN_LEN {
            return Err(Refused::TooLarge { object, what: "a wire segment's length", len: row.wire_len, most: WIRE_MOST });
        }
        if row.count > COUNT_MOST {
            return Err(Refused::TooLarge { object, what: "a segment's records", len: u64::from(row.count), most: u64::from(COUNT_MOST) });
        }
        let end = row.index_at.checked_add(u64::from(row.count) * crate::wide(ENTRY)).and_then(|end| end.checked_add(crate::wide(FOOTER)));
        if row.index_at < crate::wide(HEADER) || row.index_at % blaze_keyed::store::ALIGN != 0 || end != Some(row.len) {
            return Err(bad("a row's index does not lie after the header and end at the footer"));
        }
        if !(1..=PAGE_ENTRIES_MOST).contains(&row.page_entries) {
            return Err(Refused::TooLarge { object, what: "a page's entries", len: u64::from(row.page_entries), most: u64::from(PAGE_ENTRIES_MOST) });
        }
        if row.pages != pages_for(row.count, row.page_entries) {
            return Err(bad("a row's pages are not its records over its entries a page"));
        }
        let least = crate::wide(SUMMARY_HEADER) + crate::wide(FENCE) * u64::from(row.pages);
        if row.summary_len > SUMMARY_MOST || row.summary_len < least {
            return Err(Refused::TooLarge { object, what: "a summary's length", len: row.summary_len, most: SUMMARY_MOST });
        }
        Ok(row)
    }
}

/// Encoding rejected the supplied dimensions or could not grow a buffer.
#[derive(Debug)]
pub enum EncodeError {
    Invalid(&'static str),
    Allocation(AllocFailure),
}

impl From<AllocFailure> for EncodeError {
    fn from(error: AllocFailure) -> Self {
        Self::Allocation(error)
    }
}

/// Append a manifest's bytes to an empty sink: `rows` sorted by segment, each once.
pub fn encode_manifest(namespace: Namespace, generation: u64, rows: &[Row], mut emit: impl FnMut(&[u8]) -> Result<(), AllocFailure>) -> Result<(), EncodeError> {
    let count = match u32::try_from(rows.len()) {
        Ok(count) if count <= ROWS_MOST => count,
        Ok(_) | Err(_) => return Err(EncodeError::Invalid("manifest exceeds the row limit")),
    };
    emit(&MANIFEST_MAGIC)?;
    emit(&FORMAT.to_le_bytes())?;
    emit(&namespace.0.to_le_bytes())?;
    emit(&count.to_le_bytes())?;
    emit(&0u32.to_le_bytes())?;
    emit(&generation.to_le_bytes())?;
    for row in rows {
        row.encode_into(&mut emit)?;
    }
    Ok(())
}

/// The rows of the manifest `head` names, its bytes checked against the head's digest first.
/// Rows are provisional until the complete manifest passes validation.
pub fn decode_manifest(bytes: &[u8], head: &Head, mut emit: impl FnMut(Row) -> Result<(), AllocFailure>) -> Result<(), Refused> {
    let object = Object::Manifest(head.manifest);
    if bytes.len() < MANIFEST_HEADER || crate::wide(bytes.len()) != head.manifest_len || head.manifest_len > MANIFEST_MOST {
        return Err(Refused::Malformed { object, what: "not the length its head says", at: crate::wide(bytes.len()) });
    }
    if ContentId::of(MANIFEST_DOMAIN, bytes) != head.manifest {
        return Err(Refused::Digest { object });
    }
    if !bytes.starts_with(&MANIFEST_MAGIC) {
        return Err(Refused::Malformed { object, what: "does not start with `BLRM`", at: 0 });
    }
    let short = Refused::Malformed { object, what: "short manifest header", at: crate::wide(bytes.len()) };
    let found = u32_at(bytes, 4).ok_or(short)?;
    if found != FORMAT {
        return Err(Refused::Format { object, found, wanted: FORMAT });
    }
    let found = Namespace(u64_at(bytes, 8).ok_or(short)?);
    if found != head.namespace {
        return Err(Refused::Namespace { found, wanted: head.namespace });
    }
    let rows = u32_at(bytes, 16).ok_or(short)?;
    if rows > ROWS_MOST {
        return Err(Refused::TooLarge { object, what: "its rows", len: u64::from(rows), most: u64::from(ROWS_MOST) });
    }
    let rows = crate::index(rows);
    if bytes.len() != MANIFEST_HEADER + ROW * rows || u32_at(bytes, 20).ok_or(short)? != 0 {
        return Err(Refused::Malformed { object, what: "its length is not its rows'", at: 16 });
    }
    if u64_at(bytes, 24).ok_or(short)? != head.generation {
        return Err(Refused::Malformed { object, what: "manifest generation differs from its head", at: 24 });
    }
    let mut previous = None;
    // Even when fetched separately, the retained summaries must fit a published prefix.
    let mut total = crate::wide(HEAD_LEN) + head.manifest_len;
    for i in 0..rows {
        let at = MANIFEST_HEADER + i * ROW;
        let raw = bytes.get(at..at + ROW).ok_or(Refused::Malformed { object, what: "short manifest row", at: crate::wide(at) })?;
        let row = Row::decode(object, raw, crate::wide(at))?;
        total += row.summary_len;
        if total > PREFIX_MOST {
            return Err(Refused::TooLarge { object, what: "the complete prefix", len: total, most: PREFIX_MOST });
        }
        if previous.is_some_and(|last| last >= row.segment) {
            return Err(Refused::Malformed { object, what: "its rows are not sorted by segment, each once", at: crate::wide(at) });
        }
        previous = Some(row.segment);
        emit(row).map_err(Refused::Allocation)?;
    }
    Ok(())
}

/// What the read path keeps of a segment's summary: its filter and its pages' fences.
pub struct Summary<'a> {
    /// `None` for a segment of no records: it holds nothing.
    filter: Option<Fuse8<Alloc<'a>>>,
    /// Per page: its first key, its digest.
    fences: cap::Vec<u8>,
    alloc: Alloc<'a>,
}

impl Drop for Summary<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.fences, cap::Vec::new()).drop_with(self.alloc);
    }
}

/// The first eight bytes of a key, as the filter holds it.
pub fn filter_word(key: &ContentId) -> u64 {
    let [a, b, c, d, e, f, g, h, ..] = key.0;
    u64::from_le_bytes([a, b, c, d, e, f, g, h])
}

pub(super) fn pages_for(records: u32, page_entries: u32) -> u32 {
    records / page_entries + u32::from(records % page_entries != 0)
}

// Widen the wire length before adding the header and rounding to eight bytes.
fn fences_offset(filter_len: u32) -> u64 {
    (crate::wide(SUMMARY_HEADER) + u64::from(filter_len) + 7) & !7
}

/// A summary's bytes for the segment `segment` of `entries` (each its key), cut in pages of
/// `page_entries`, whose page digests are `pages`. Encode the filter directly into the sealed object.
#[cfg(feature = "sign")]
pub fn encode_summary<'a>(
    segment: ContentId,
    keys: &[ContentId],
    page_entries: u32,
    pages: &[ContentId],
    alloc: Alloc<'a>,
) -> Result<super::Sealed<'a>, EncodeError> {
    let page_size = crate::index(page_entries);
    if keys.len() > crate::index(COUNT_MOST) || !(1..=PAGE_ENTRIES_MOST).contains(&page_entries)
        || pages.len() != keys.chunks(page_size).len()
    {
        return Err(EncodeError::Invalid("invalid summary record or page count"));
    }
    let Ok(records) = u32::try_from(keys.len()) else { return Err(EncodeError::Invalid("too many summary records")) };
    let Ok(page_count) = u32::try_from(pages.len()) else { return Err(EncodeError::Invalid("too many summary pages")) };
    let fences = u64::from(page_count) * crate::wide(FENCE);
    if crate::wide(SUMMARY_HEADER) + fences > SUMMARY_MOST {
        return Err(EncodeError::Invalid("summary fences exceed the reader limit"));
    }
    let filter = if keys.is_empty() {
        None
    } else {
        let mut words = LinearGuard::new(cap::Vec::<u64>::new(), |v| v.drop_with(alloc));
        with alloc = alloc { words.try_extend_from_iter(keys.iter().map(filter_word))?; }
        Some(Fuse8::of_in(words.as_slice(), alloc))
    };
    let Ok(filter_len) = u32::try_from(filter.as_ref().map_or(0, |filter| filter.encoded_len())) else {
        return Err(EncodeError::Invalid("summary filter length exceeds u32"));
    };
    let fences_at = fences_offset(filter_len);
    if fences_at + fences > SUMMARY_MOST {
        return Err(EncodeError::Invalid("summary exceeds the reader limit"));
    }
    let Ok(len) = usize::try_from(fences_at + fences) else {
        return Err(EncodeError::Invalid("summary exceeds address space"));
    };
    let Ok(offset) = usize::try_from(fences_at) else {
        return Err(EncodeError::Invalid("summary offset exceeds address space"));
    };
    let mut bytes = Vec::try_with_capacity_in(len, alloc)?;
    bytes.extend_from_slice(&SUMMARY_MAGIC);
    bytes.extend_from_slice(&FORMAT.to_le_bytes());
    bytes.extend_from_slice(&segment.0);
    bytes.extend_from_slice(&records.to_le_bytes());
    bytes.extend_from_slice(&page_count.to_le_bytes());
    bytes.extend_from_slice(&page_entries.to_le_bytes());
    bytes.extend_from_slice(&filter_len.to_le_bytes());
    bytes.extend_from_slice(&0u64.to_le_bytes());
    if let Some(filter) = &filter {
        filter.encode_into(&mut bytes);
    }
    bytes.resize(offset, 0);
    for (first, digest) in keys.iter().step_by(page_size).zip(pages) {
        bytes.extend_from_slice(&first.0);
        bytes.extend_from_slice(&digest.0);
    }
    Ok(super::Sealed { object: Object::Summary(segment), bytes })
}

impl<'a> Summary<'a> {
    /// The summary of `row`'s segment, its bytes checked against the row's digest first.
    pub fn decode(bytes: &[u8], row: &Row, alloc: Alloc<'a>) -> Result<Summary<'a>, Refused> {
        let object = Object::Summary(row.segment);
        let bad = |what, at| Refused::Malformed { object, what, at };
        if bytes.len() < SUMMARY_HEADER || crate::wide(bytes.len()) != row.summary_len || row.summary_len > SUMMARY_MOST {
            return Err(bad("not the length its manifest row says", crate::wide(bytes.len())));
        }
        if ContentId::of(SUMMARY_DOMAIN, bytes) != row.summary {
            return Err(Refused::Digest { object });
        }
        if !bytes.starts_with(&SUMMARY_MAGIC) {
            return Err(bad("does not start with `BLRF`", 0));
        }
        let short = Refused::Malformed { object, what: "short summary header", at: crate::wide(bytes.len()) };
        let found = u32_at(bytes, 4).ok_or(short)?;
        if found != FORMAT {
            return Err(Refused::Format { object, found, wanted: FORMAT });
        }
        if id_at(bytes, 8).ok_or(short)? != row.segment
            || u32_at(bytes, 40).ok_or(short)? != row.count
            || u32_at(bytes, 44).ok_or(short)? != row.pages
            || u32_at(bytes, 48).ok_or(short)? != row.page_entries
        {
            return Err(bad("does not describe the segment its row names", 8));
        }
        let filter_len = u32_at(bytes, 52).ok_or(short)?;
        let fences_at = fences_offset(filter_len);
        if fences_at + crate::wide(FENCE) * u64::from(row.pages) != crate::wide(bytes.len()) {
            return Err(bad("its filter and fences are not its length", 52));
        }
        if !(1..=PAGE_ENTRIES_MOST).contains(&row.page_entries) || row.pages != pages_for(row.count, row.page_entries) {
            return Err(bad("invalid summary page count", 44));
        }
        let Ok(start) = usize::try_from(fences_at) else { return Err(bad("invalid fence offset", 52)) };
        let end = SUMMARY_HEADER.checked_add(crate::index(filter_len)).ok_or_else(|| bad("invalid filter length", 52))?;
        let padding = bytes.get(end..start).ok_or_else(|| bad("invalid padding", 52))?;
        if u64_at(bytes, 56).ok_or(short)? != 0 || padding.iter().any(|&b| b != 0) {
            return Err(bad("nonzero summary padding", 56));
        }
        let filter = match (row.count, filter_len) {
            (0, 0) => None,
            (0, _) | (_, 0) => return Err(bad("a filter for no records, or none for some", 52)),
            (1.., 1..) => Some(Fuse8::decode_in(bytes.get(SUMMARY_HEADER..end).ok_or_else(|| bad("invalid filter length", 52))?, alloc).map_err(|why| bad(why.what(), crate::wide(SUMMARY_HEADER)))?),
        };
        let fences = bytes.get(start..).ok_or_else(|| bad("missing fences", fences_at))?;
        for page in 1..fences.len() / FENCE {
            let short_fence = bad("short fence key", fences_at + crate::wide(page * FENCE));
            if key_at(fences, (page - 1) * FENCE).ok_or(short_fence)? >= key_at(fences, page * FENCE).ok_or(short_fence)? {
                return Err(bad("its pages' first keys are not ascending", fences_at + crate::wide(page * FENCE)));
            }
        }
        let fences = with alloc = alloc { cap::Vec::try_from_slice(fences).map_err(Refused::Allocation)? };
        Ok(Summary { filter, fences, alloc })
    }

    /// The page of the segment that holds `key` if any does: `None` when the filter or the
    /// first page's first key says it is not there (no request needed).
    pub fn page_of(&self, key: &ContentId) -> Option<u32> {
        let filter = self.filter.as_ref()?;
        if !filter.contains(filter_word(key)) {
            return None;
        }
        let Ok(pages) = u32::try_from(self.fences.len() / FENCE) else { return None };
        // The last page whose first key is at most `key`.
        let (mut lo, mut hi) = (0u32, pages);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let Ok(index) = usize::try_from(mid) else { return None };
            if self.fences.get(index * FENCE..index * FENCE + 32)? <= key.0.as_slice() {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        lo.checked_sub(1)
    }

    pub fn page_digest(&self, page: u32) -> Option<ContentId> {
        let Ok(index) = usize::try_from(page) else { return None };
        id_at(&self.fences, index.checked_mul(FENCE)?.checked_add(32)?)
    }

    /// Validate the signed search order once, before caching a page for binary seeks.
    pub(super) fn check_page(&self, row: &Row, page: u32, bytes: &[u8]) -> Result<(), Refused> {
        let object = Object::Index(row.segment);
        if Some(page_digest(bytes)) != self.page_digest(page) {
            return Err(Refused::Digest { object });
        }
        let fence = crate::index(page).checked_mul(FENCE).ok_or(Refused::Digest { object })?;
        let next = self.fences.get(fence + FENCE..fence + FENCE + 32);
        let mut previous: Option<&[u8]> = None;
        for (i, record) in bytes.chunks_exact(REMOTE_ENTRY).enumerate() {
            let key = record.get(..32).ok_or(Refused::Malformed { object, what: "short index key", at: 0 })?;
            if (i == 0 && Some(key) != self.fences.get(fence..fence + 32))
                || previous.is_some_and(|last| last >= key) || next.is_some_and(|end| key >= end)
            {
                let at = (u64::from(page) * u64::from(row.page_entries) + crate::wide(i)) * crate::wide(REMOTE_ENTRY);
                return Err(Refused::Malformed { object, what: "index keys violate page order or fences", at });
            }
            previous = Some(key);
        }
        Ok(())
    }

    /// Whether `key` passes the filter: what a test of the filter asks.
    pub fn may_hold(&self, key: &ContentId) -> bool {
        self.filter.as_ref().is_some_and(|filter| filter.contains(filter_word(key)))
    }
}

/// A page's digest.
pub fn page_digest(bytes: &[u8]) -> ContentId {
    ContentId::of(PAGE_DOMAIN, bytes)
}

/// The record `key` in the checked index page `page` of `row`: its entry and its value's
/// digest, every place it says held inside the segment's payloads. `Ok(None)` when the page
/// does not hold it.
pub fn lookup(page: &[u8], row: &Row, page_no: u32, key: &ContentId) -> Result<Option<(Entry, ContentId)>, Refused> {
    let object = Object::Index(row.segment);
    if !(1..=PAGE_ENTRIES_MOST).contains(&row.page_entries) || page_no >= row.pages
        || row.pages != pages_for(row.count, row.page_entries) || crate::wide(page.len()) != u64::from(row.page_len(page_no)) * crate::wide(REMOTE_ENTRY)
    {
        return Err(Refused::Malformed { object, what: "index page does not fit its manifest row", at: 0 });
    }
    let n = page.len() / REMOTE_ENTRY;
    // One key: the store's seek itself (blaze-cas `find_many` is its batch form, on the global
    // heap), from the page's first row.
    let truncated = core::cell::Cell::new(false);
    let found = blaze_format::rows::Seeker::new().seek(n, &key.0, |i| {
        match page.chunks_exact(REMOTE_ENTRY).nth(i).and_then(|record| record.get(..32)) {
            Some(bytes) => bytes,
            None => {
                truncated.set(true);
                &[]
            }
        }
    });
    if truncated.get() {
        return Err(Refused::Malformed { object, what: "short index key", at: 0 });
    }
    let Ok(i) = found else { return Ok(None) };
    let at = (u64::from(page_no) * u64::from(row.page_entries) + crate::wide(i)) * crate::wide(REMOTE_ENTRY);
    let short = Refused::Malformed { object, what: "short index record", at };
    let bytes = page.get(i * REMOTE_ENTRY..(i + 1) * REMOTE_ENTRY).ok_or(short)?;
    let entry = Entry::decode(bytes.get(..ENTRY).ok_or(short)?).map_err(|what| Refused::Malformed { object, what, at })?;
    if entry.at < crate::wide(HEADER) || entry.at.checked_add(u64::from(entry.len)).map_or(true, |end| end > row.index_at) {
        return Err(Refused::Malformed { object, what: "an entry places its payload outside the segment's payloads", at });
    }
    Ok(Some((entry, id_at(bytes, ENTRY).ok_or(short)?)))
}

/// What a prefix holds, every part checked: the head, the manifest's rows, and each row's
/// summary in the rows' order.
pub struct Prefixed<'a> {
    pub head: Head,
    pub rows: Vec<Row, Alloc<'a>>,
    pub(super) summaries: cap::Vec<Summary<'a>>,
    alloc: Alloc<'a>,
}

impl Drop for Prefixed<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.summaries, cap::Vec::new()).drop_with(self.alloc);
    }
}

/// The prefix `bytes` are, read by a reader that takes at most `most` bytes of one (and never
/// more than [`PREFIX_MOST`]). The head's signature is checked before any other field is
/// believed, the manifest against the head's digest, each summary against its row; the
/// prefix's length must be exactly the sum the head and the rows say, so a cut or a padded one
/// is refused, and a declared length past `most` is refused before a summary is read.
pub fn decode_prefix<'a>(bytes: &[u8], most: u64, namespace: Namespace, check: &dyn HeadCheck, alloc: Alloc<'a>) -> Result<Prefixed<'a>, Refused> {
    let object = Object::Prefix;
    let most = most.min(PREFIX_MOST);
    let got = crate::wide(bytes.len());
    let raw = bytes.get(..HEAD_LEN).ok_or(Refused::Malformed { object, what: "shorter than a head", at: got })?;
    let head = Head::decode(raw, namespace, check)?;
    // `manifest_len` is at most MANIFEST_MOST (`Head::decode`): no overflow.
    let manifest_end = crate::wide(HEAD_LEN) + head.manifest_len;
    if manifest_end > most {
        return Err(Refused::TooLarge { object, what: "its head and manifest", len: manifest_end, most });
    }
    let cut = Refused::Malformed { object, what: "cut inside its manifest", at: got };
    let Ok(mut at) = usize::try_from(manifest_end) else { return Err(cut) };
    let mut rows = Vec::new_in(alloc);
    decode_manifest(bytes.get(HEAD_LEN..at).ok_or(cut)?, &head, |row| rows.try_push(row).map_err(|error| error.why))?;
    // At most ROWS_MOST rows of at most SUMMARY_MOST each (`Row::decode`): no overflow.
    let total = rows.iter().fold(manifest_end, |sum, row| sum + row.summary_len);
    if total > most {
        return Err(Refused::TooLarge { object, what: "its length, as its head and rows say", len: total, most });
    }
    if got != total {
        return Err(Refused::Malformed { object, what: "not the length its head and rows say", at: got });
    }
    let mut summaries = LinearGuard::new(
        with alloc = alloc { cap::Vec::<Summary<'a>>::try_with_capacity(rows.len()).map_err(Refused::Allocation)? },
        |v| v.drop_with(alloc),
    );
    for row in rows.iter() {
        let cut = Refused::Malformed { object, what: "cut inside a summary", at: crate::wide(at) };
        let Ok(len) = usize::try_from(row.summary_len) else { return Err(cut) };
        let end = at.checked_add(len).ok_or(cut)?;
        let summary = Summary::decode(bytes.get(at..end).ok_or(cut)?, row, alloc)?;
        with alloc = alloc { summaries.push(summary); }
        at = end;
    }
    Ok(Prefixed { head, rows, summaries: LinearGuard::dismiss(summaries), alloc })
}
