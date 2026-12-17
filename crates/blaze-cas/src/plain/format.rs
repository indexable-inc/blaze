//! The plain store's bytes on disk (the layout is in the module's docs, [`super`]): its head's
//! two slots, a generation's manifest, a segment's header, index entry and footer, the one
//! segment layout (contiguous [`seal_into`] or streamed [`seal_parts`]), its
//! one check ([`check_segment`]), and the pure work over sorted runs of entries (find, merge).
//! Nothing here does IO.
//!
//! The vocabulary is blaze-keyed's (rule 30): [`Namespace`] and [`Tag`] from `kind`, the
//! segment constants ([`HEADER`], [`FOOTER`], [`ENTRY`], [`ALIGN`]), [`SegmentId`] and
//! [`StoreError`] from `store`, [`RecordRef`] from `exec`.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use std::alloc::Global;

use blaze_format::rows;
use blaze_hash::{BuildKeyHasher, Map, MapOpts};
use blaze_ids::{ContentId, crc32c};
use blaze_int::{Cast, Int};
use blaze_own::{AllocFailure, Erased, cap::Vec as CapVec};
use blaze_keyed::{
    exec::RecordRef,
    kind::{Namespace, Tag},
    store::{ALIGN, ENTRY, FOOTER, HEADER, Holder, RowRefused, SEGMENT_MOST, SegmentId, StoreError, TwoValues},
};

use super::par::Par;
use crate::rans;

/// The format of a plain store's own files: its head slots and its manifests. Formats 1 and 2
/// shared their number with the segments'; format 3 gives each retired row a mark, "lost, not
/// yet reported" ([`LostMark`]), in the u32 that format 2 kept zero; format 4 adds a segment
/// row's flag 4, sealed ([`Segment::sealed`]), which format 3 refused as a row no commit
/// writes; format 5 gives each root an expiry ([`Root::expires_ns`]) and adds the leases a
/// running command holds ([`Lease`], counted in the header's last word, which format 4 kept
/// zero), and a segment row's touch ([`Segment::touched`], a u64 at its end); format 6 extends
/// each lease row from 32 to 48 bytes with the holder's machine boot (`boot: u64`) and OS
/// process id (`pid: u32`, reserved `u32 = 0`) so same-boot GC can immediately reclaim leases
/// of provably dead processes without waiting `LEASE_NS`. Format 6 manifests can use a distinct
/// `BLPC` rANS envelope alongside `BLPM`. Format 7 gives the segment flags a lifetime class.
/// Format 8 adds `BLPD` delta records pointing back to a checkpoint in the same log.
/// A head or a manifest of another format is refused naming both; the store is rebuilt.
pub const FORMAT: u32 = 8;

/// The format of a plain segment, which outlives any one store (a published segment is shared
/// through a bucket): its own number, so a change to the store's own files never changes a
/// segment's bytes or digest. Format 4 puts all variable index geometry in the EOF footer.
/// Another format is refused and uses its own store folder.
pub const SEGMENT_FORMAT: u32 = 4;

/// EVERY FORM A BLAZE MUST AGREE ON TO READ A STORE'S FOLDER (D160), each with the letter its
/// number takes in the folder's name: `f` the store's own files ([`FORMAT`]), `s` its segments
/// ([`SEGMENT_FORMAT`]). A store's folder is named by all of them ([`PlaceName`]): a blaze of
/// another form opens (makes) a folder of its own beside it, and never stops because another
/// blaze wrote a store. A format constant of the store's files added to this file and not here
/// fails the test `every_store_format_names_the_place` (plain/tests.rs), which counts them.
///
/// A record's own form inside a segment (a startup image's, plain/image.rs; a drive record's)
/// is not here: a record is found by its key, and its form is its key's (rule 21).
pub const FORMS: [(u8, u32); 2] = [(b'f', FORMAT), (b's', SEGMENT_FORMAT)];

/// The name of a store's folder of one set of [`FORMS`]: each form's letter and its number in
/// decimal, in order: `f8s4` for this blaze. Why letters and numbers, not a digest of them: the
/// name says to a person (and to the note that lists other folders) which forms a folder holds,
/// a newer one sorts after an older one of the same width, and the forms are few (a digest would
/// hide them for nothing: the name is no key, and nothing is shared by it).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PlaceName {
    bytes: [u8; PlaceName::MOST],
    len: u8,
}

impl PlaceName {
    /// The longest name: each form a letter and at most ten digits.
    const MOST: usize = FORMS.len() * 11;

    /// This blaze's folder: [`FORMS`] as they are.
    pub const THIS: PlaceName = PlaceName::of(FORMS);

    /// The name of the folder of `forms`.
    pub const fn of(forms: [(u8, u32); FORMS.len()]) -> PlaceName {
        let mut bytes = [0u8; PlaceName::MOST];
        let mut len = 0u8;
        let mut remaining: &[(u8, u32)] = &forms;
        let mut output: &mut [u8] = &mut bytes;
        'forms: while let Some((&(letter, n), rest)) = remaining.split_first() {
            remaining = rest;
            // Each form has a letter and at most ten decimal digits.
            let mut divisor = 1;
            while n / divisor >= 10 {
                divisor *= 10;
            }
            if let Some((first, tail)) = output.split_first_mut() {
                *first = letter;
                len += 1;
                output = tail;
            } else {
                break;
            }
            while divisor != 0 {
                let Some((digit, tail)) = output.split_first_mut() else { break 'forms };
                *digit = b'0' + Cast::<u32, u8>::narrow_or_stop((n / divisor) % 10);
                output = tail;
                len += 1;
                divisor /= 10;
            }
        }
        PlaceName { bytes, len }
    }

    /// The name, in a const too (blaze-cli joins it to the store's root at compile time).
    /// Non-UTF-8 form letters yield a sentinel rejected by `parse`.
    pub const fn as_str(&self) -> &str {
        let Ok(name) = core::str::from_utf8(self.bytes.split_at(Cast::<u8, usize>::widen(self.len)).0) else { return "invalid" };
        name
    }

    /// The forms a folder named `leaf` holds, when it is a store's folder name: each of
    /// [`FORMS`]' letters in order, each followed by a decimal number with no leading zero.
    /// Anything else is no store's folder (`None`), and nothing reads, notes or removes it.
    pub fn parse(leaf: &str) -> Option<[(u8, u32); FORMS.len()]> {
        let mut out = FORMS;
        let mut rest = leaf.as_bytes();
        for slot in out.iter_mut() {
            let (&letter, after) = rest.split_first()?;
            if letter != slot.0 {
                return None;
            }
            let digits = after.iter().take_while(|it| it.is_ascii_digit()).count();
            if digits == 0 || digits > 10 || (digits > 1 && after.starts_with(b"0")) {
                return None;
            }
            // A number past u32 is no store's folder: checked in u32 as it is read, no Result.
            slot.1 = after.get(..digits)?.iter().try_fold(0u32, |n, d| n.checked_mul(10)?.checked_add(u32::from(d - b'0')))?;
            rest = after.get(digits..)?;
        }
        rest.is_empty().then_some(out)
    }
}
/// What a head slot starts with.
pub(crate) const HEAD_MAGIC: [u8; 4] = *b"BLPH";

/// What a manifest starts with.
pub(crate) const MANIFEST_MAGIC: [u8; 4] = *b"BLPM";
const COMPRESSED_MANIFEST_MAGIC: [u8; 4] = *b"BLPC";
const MANIFEST_PREFIX: usize = 16;
const MANIFEST_COMPRESSED_HEADER: usize = MANIFEST_PREFIX + 4;
const MANIFEST_COMPRESS_MIN: usize = 4096;
const MANIFEST_COMPRESS_MAX: usize = 1 << 20;

/// One head slot's bytes.
pub(crate) const SLOT: usize = 64;

/// Where each of the two slots lies in the head file: a page apart, so the write of one never
/// shares a sector or a page with the other.
pub(crate) const SLOT_AT: [u64; 2] = [0, 4096];

/// The head file's length.
pub const HEAD_LEN: usize = 4096 + SLOT;

/// The longest offset a place holds: 2^40 units of [`ALIGN`] (16 TiB a segment).
pub(crate) const OFFSET_MOST: u64 = (1 << 40) * ALIGN;

/// The manifest's fixed part.
const MANIFEST_HEADER: usize = 40;

/// One segment's row in a manifest.
const SEGMENT_ROW: usize = 88;

/// `at` rounded up to [`ALIGN`], or `u64::MAX` if the aligned end cannot fit.
pub const fn aligned(at: u64) -> u64 {
    crate::ceil_ratio_u64(at, ALIGN).saturating_mul(ALIGN)
}

/// The CRC-32C an entry holds: of its key, its tag (u16, little-endian) and its payload, so an
/// entry that points at another record's bytes, or names another kind, fails it. Computed at a
/// put and compared only by a scrub (decision 18: a read checks nothing).
pub fn record_crc(key: &ContentId, tag: Tag, payload: &[u8]) -> u32 {
    let crc = crc32c::extend(crc32c::crc32c(&key.0), &tag.0.to_le_bytes());
    crc32c::extend(crc, payload)
}

// Assemble fixed-width fields, leaving any reserved suffix zeroed.
fn wire<const N: usize>(fields: &[&[u8]]) -> [u8; N] {
    let mut bytes = [0; N];
    let mut rest = bytes.as_mut_slice();
    for field in fields {
        let (dst, tail) = rest.split_at_mut(field.len());
        dst.copy_from_slice(field);
        rest = tail;
    }
    bytes
}

// All callers have validated the containing row's length before reading fields.
fn field<const N: usize>(bytes: &[u8], at: usize) -> [u8; N] {
    let mut value = [0; N];
    value.copy_from_slice(bytes.split_at(at).1.split_at(N).0);
    value
}

fn u32_at(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(field(bytes, at))
}

fn u64_at(bytes: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(field(bytes, at))
}

fn id_at(bytes: &[u8], at: usize) -> ContentId {
    ContentId(field(bytes, at))
}

/// The first eight bytes of a hash of `parts`, little-endian: a segment's or a log's id.
pub(crate) fn id_of(domain: &'static str, parts: &[&[u8]]) -> u64 {
    let mut hasher = blaze_ids::Hasher::new(domain);
    for part in parts {
        hasher.update(part);
    }
    let id: ContentId = hasher.finish();
    segment_id(&id)
}

/// One committed generation, as a head slot names it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Slot {
    pub generation: u64,
    /// The manifest log's id (`manifests-<id>`), which holds the manifest.
    pub log: u64,
    pub manifest_at: u64,
    pub manifest_len: u32,
    pub manifest_crc: u32,
}

/// What one slot's bytes are.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum SlotRead {
    /// Never written: all zeros.
    Blank,
    /// A failed checksum or impossible record range.
    Torn,
    /// Not this layout's: another store's file.
    Foreign,
    /// This layout's, whole, of another format.
    Format { found: u32 },
    Slot(Slot),
}

// A write may stop partway through the magic and leave a zero-filled suffix.
fn magic_is_foreign(prefix: &[u8]) -> bool {
    let mut matching = prefix.iter().zip(HEAD_MAGIC.iter());
    let Some((byte, _)) = matching.find(|(a, b)| a != b) else { return false };
    *byte != 0 || matching.any(|(byte, _)| *byte != 0)
}

impl Slot {
    /// Bytes 0..4 magic `BLPH`, 4..8 format, 8..16 generation, 16..24 manifest log id, 24..32
    /// manifest offset, 32..36 manifest length, 36..40 manifest CRC-32C, 40..60 zero, 60..64
    /// CRC-32C of bytes 0..60. Little-endian.
    pub(crate) fn encode(&self) -> [u8; SLOT] {
        self.encode_as(FORMAT)
    }

    /// The slot as a store of `format` wrote it: for the test of the previous layout.
    pub(crate) fn encode_as(&self, format: u32) -> [u8; SLOT] {
        let mut out = wire::<SLOT>(&[
            &HEAD_MAGIC, &format.to_le_bytes(), &self.generation.to_le_bytes(), &self.log.to_le_bytes(),
            &self.manifest_at.to_le_bytes(), &self.manifest_len.to_le_bytes(), &self.manifest_crc.to_le_bytes(),
        ]);
        let (body, checksum) = out.split_at_mut(SLOT - 4);
        checksum.copy_from_slice(&crc32c::crc32c(body).to_le_bytes());
        out
    }

    pub(crate) fn decode(bytes: &[u8]) -> SlotRead {
        if magic_is_foreign(bytes) {
            return SlotRead::Foreign;
        }
        let Some(bytes) = bytes.get(..SLOT) else { return SlotRead::Torn };
        if bytes.iter().all(|it| *it == 0) {
            return SlotRead::Blank;
        }
        if !bytes.starts_with(&HEAD_MAGIC) || crc32c::crc32c(bytes.split_at(60).0) != u32_at(bytes, 60) {
            return SlotRead::Torn;
        }
        let found = u32_at(bytes, 4);
        if found != FORMAT {
            return SlotRead::Format { found };
        }
        if bytes.get(40..60) != Some([0; 20].as_slice()) {
            return SlotRead::Torn;
        }
        let slot = Slot {
            generation: u64_at(bytes, 8),
            log: u64_at(bytes, 16),
            manifest_at: u64_at(bytes, 24),
            manifest_len: u32_at(bytes, 32),
            manifest_crc: u32_at(bytes, 36),
        };
        if slot.valid_range() { SlotRead::Slot(slot) } else { SlotRead::Torn }
    }

    fn valid_range(self) -> bool {
        self.generation != 0 && self.manifest_at % ALIGN == 0 && self.manifest_len != 0
            && self.manifest_at.checked_add(u64::from(self.manifest_len))
                .is_some_and(|end| end <= u64::MAX - (ALIGN - 1))
    }

    /// Where the next manifest of its log goes.
    pub(crate) fn log_end(&self) -> u64 {
        aligned(self.manifest_at + u64::from(self.manifest_len))
    }
}

/// What a head file says.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) enum HeadRead {
    /// No whole slot: nothing committed here survives (never committed, or the first flip's
    /// slot torn by a power cut). What the directory holds is read from the files' own
    /// footers and reported.
    Fresh {
        /// The slot that was torn, if one was: a trace of a flip a power cut cut short.
        torn: Option<usize>,
    },
    /// The newest whole slot, and the other one when it is whole too: the generation to fall
    /// back to when the newest's manifest did not survive a power cut. `torn`: the other slot
    /// was torn, so a newer flip was cut short and what it named is read from the footers.
    Committed(Slot, Option<Slot>, Option<usize>),
    /// A whole slot of another format: a store of the previous layout (rule 26), refused by
    /// the format it is and the one this blaze reads, never read as empty.
    Version { slot: usize, found: u32 },
    /// Not a head this blaze reads: [`StoreError::Head`], what is wrong and at which byte.
    Refused(StoreError),
}

/// A head longer than any plain head ([`HEAD_LEN`]): another store's file (the
/// content-addressed store keeps a `head` of its own); the plain store needs a directory of its
/// own. `at` is the file's length.
pub(crate) const HEAD_TOO_LONG: &str = "longer than any plain store's head: another store's file; give the plain store a directory of its own";
/// Where a slot begins, another magic than a plain slot's: another store's file. `at` is the
/// slot's offset.
pub(crate) const HEAD_FOREIGN: &str = "another magic than a plain slot's where a slot begins: another store's file; give the plain store a directory of its own";
/// A whole slot holding a generation of the other slot's parity. `at` is the slot's offset.
pub(crate) const HEAD_PARITY: &str = "a slot holding a generation that belongs in the other slot";
/// Shorter than this process made it and synced it: cut outside blaze. `at` is its length.
pub(crate) const HEAD_CUT: &str = "shorter than this process made it and synced it: cut outside blaze";
/// What [`StoreError::Format`] says of a head slot of another format.
pub(crate) const HEAD_SLOT: &str = "a plain store's head slot";

/// What `bytes[at..at + SLOT]` holds when the head is `bytes`, which may end before it: a slot
/// only partly there is torn, unless what is there cannot begin a plain slot.
fn slot_in(bytes: &[u8], at: usize) -> SlotRead {
    if let Some(slot) = bytes.get(at..).and_then(|tail| tail.get(..SLOT)) {
        return Slot::decode(slot);
    }
    if bytes.is_empty() {
        // No head at all: nothing was ever made here, no trace of a flip.
        return SlotRead::Blank;
    }
    // A head the store made is never short (made at its full length and synced before the
    // first flip); one cut short is a trace that what it held may be gone.
    if bytes.get(at..).is_some_and(magic_is_foreign) {
        return SlotRead::Foreign;
    }
    SlotRead::Torn
}

/// The newest whole slot of `bytes`, the head file as read (empty when it is not there). A
/// head shorter than [`HEAD_LEN`] is read as far as it goes: its missing slots are torn. It is
/// another store's file only when its bytes say so (another magic where a slot begins), never
/// for its length alone, except a file longer than any plain head.
pub(crate) fn read_head(bytes: &[u8]) -> HeadRead {
    if bytes.len() > HEAD_LEN {
        return HeadRead::Refused(StoreError::Head { what: HEAD_TOO_LONG, at: bytes.len().widen_to::<u64>() });
    }
    let offsets = SLOT_AT.map(|at| at.saturate::<usize>());
    let mut whole: [Option<Slot>; 2] = [None, None];
    let mut torn = None;
    for (at, (dst, offset)) in whole.iter_mut().zip(offsets).enumerate() {
        match slot_in(bytes, offset) {
            SlotRead::Blank => {}
            SlotRead::Torn => torn = Some(at),
            SlotRead::Foreign => {
                return HeadRead::Refused(StoreError::Head { what: HEAD_FOREIGN, at: offset.widen_to::<u64>() });
            }
            SlotRead::Format { found } => return HeadRead::Version { slot: at, found },
            SlotRead::Slot(slot) => {
                if slot.generation % 2 != at.widen_to::<u64>() {
                    return HeadRead::Refused(StoreError::Head { what: HEAD_PARITY, at: offset.widen_to::<u64>() });
                }
                *dst = Some(slot);
            }
        }
    }
    let [a, b] = whole;
    let order = match (a, b) {
        (Some(a), Some(b)) if b.generation > a.generation => Some((b, Some(a))),
        (Some(a), b) => Some((a, b)),
        (None, Some(b)) => Some((b, None)),
        (None, None) => None,
    };
    match order {
        Some((newest, older)) => HeadRead::Committed(newest, older, torn),
        // The head is made at its full length, zeros, and synced at the store's first open,
        // before anything is written; a flip writes only the slot the newest does not hold,
        // in place, inside one sector. So a tear destroys at most the slot being written:
        // none whole means the first flip's slot (or the first two's) did not survive.
        None => HeadRead::Fresh { torn },
    }
}

/// What a segment's header starts with.
pub(crate) const SEGMENT_MAGIC: [u8; 4] = *b"BLPS";

/// A segment's lifetime class. New segments and compaction outputs belong to exactly one.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Default)]
#[repr(u8)]
pub enum Temperature {
    /// Long-lived toolchain and dependency records.
    Cold = 0,
    /// Workspace records.
    #[default]
    Warm = 1,
    /// Ephemeral edits.
    Hot = 2,
}

impl Temperature {
    pub(crate) fn for_namespace(namespace: Namespace) -> Self {
        if namespace == Namespace::LOCAL {
            Self::Warm
        } else {
            Self::Cold
        }
    }

    /// Decode the lifetime class stored in a manifest or wire header.
    pub fn from_code(code: u32) -> Option<Self> {
        match code {
            0 => Some(Self::Cold),
            1 => Some(Self::Warm),
            2 => Some(Self::Hot),
            _ => None,
        }
    }

    fn footer_magic(self) -> [u8; 4] {
        match self {
            Self::Cold => *b"BLE0",
            Self::Warm => *b"BLE1",
            Self::Hot => *b"BLE2",
        }
    }
}

/// The BLAKE3 domain of a segment's digest: its name in a bucket, what a signed statement binds.
pub const SEGMENT_DIGEST: &str = "blaze plain store segment 1";

/// What a segment's header and footer say, read and checked ([`check_segment`]), or read by
/// range and not yet checked ([`describe`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Described {
    pub namespace: Namespace,
    pub count: u32,
    pub index_at: u64,
    pub digest: ContentId,
}

/// The digest a segment's footer holds: of `bytes[..len - 32]`.
#[cfg(test)]
fn segment_digest(bytes: &[u8]) -> ContentId {
    ContentId::of(SEGMENT_DIGEST, &bytes[..bytes.len() - 32])
}

/// Static prefix, known before the producer sees its first key. Records start at [`HEADER`].
pub fn header(namespace: Namespace) -> [u8; HEADER] {
    wire(&[&SEGMENT_MAGIC, &SEGMENT_FORMAT.to_le_bytes(), &namespace.0.to_le_bytes()])
}

/// The footer's first 16 bytes (0..4 magic and temperature, 4..8 entries,
/// 8..16 the index's offset). The
/// digest of every byte before it follows at 16..48.
pub fn footer_head(temperature: Temperature, count: u32, index_at: u64) -> [u8; 16] {
    wire(&[&temperature.footer_magic(), &count.to_le_bytes(), &index_at.to_le_bytes()])
}

/// Append the digest to the prefix previously included in the hash.
pub fn footer(head: [u8; 16], digest: ContentId) -> [u8; FOOTER] {
    wire(&[&head, &digest.0])
}

/// The metadata shared by contiguous and streamed segment writes.
pub(crate) struct Sealed {
    pub header: [u8; HEADER],
    /// The footer, its digest included.
    pub footer: [u8; FOOTER],
    pub described: Described,
    pub temperature: Temperature,
    /// The file's length.
    pub len: u64,
}

/// Assemble directly into the destination. The digest covers the exact prefix being written.
pub(crate) fn seal_into<A: core::alloc::Allocator>(
    namespace: Namespace,
    temperature: Temperature,
    index_at: u64,
    count: u32,
    out: &mut Vec<u8, A>,
    body: impl FnOnce(&mut Vec<u8, A>),
    hash: impl FnOnce(&[u8]) -> ContentId,
) -> Sealed {
    let len = index_at + u64::from(count) * ENTRY.widen_to::<u64>() + FOOTER.widen_to::<u64>();
    let header = header(namespace);
    let head = footer_head(temperature, count, index_at);
    out.clear();
    // fits: callers materialize a contiguous segment in the address space.
    out.reserve(len.narrow_or_stop::<usize>());
    out.extend_from_slice(&header);
    body(out);
    out.extend_from_slice(&head);
    debug_assert_eq!(out.len().widen_to::<u64>() + 32, len);
    let digest = hash(out.as_slice());
    out.extend_from_slice(&digest.0);
    Sealed { header, footer: footer(head, digest), described: Described { namespace, count, index_at, digest }, temperature, len }
}

/// The payload is either a borrowed producer buffer or a slice of the final
/// mapping. Both paths hash exactly the same three spans, without concatenation.
pub(super) fn seal_one(
    namespace: Namespace, key: ContentId, tag: Tag, head: &mut [u8], payload: &[u8], tail: &mut [u8],
) -> Option<Described> {
    let at = HEADER.widen_to::<u64>();
    let end = head.len().checked_add(payload.len())?;
    let Ok(len) = u32::try_from(end.checked_sub(HEADER)?) else { return None };
    let index_at = aligned(at + u64::from(len));
    let total = index_at + (ENTRY + FOOTER).widen_to::<u64>();
    if total > SEGMENT_MOST || end.checked_add(tail.len())?.widen_to::<u64>() != total {
        return None;
    }
    let index = tail.len() - ENTRY - FOOTER;
    let crc = crc32c::extend(record_crc(&key, tag, head.get(HEADER..)?), payload);
    let entry = Entry { key, tag, at, len, crc };
    head.get_mut(..HEADER)?.copy_from_slice(&header(namespace));
    tail.get_mut(..index)?.fill(0);
    let foot = index + ENTRY;
    tail.get_mut(index..foot)?.copy_from_slice(&entry.encode_array());
    tail.get_mut(foot..foot + 16)?.copy_from_slice(&footer_head(Temperature::for_namespace(namespace), 1, index_at));
    let (suffix, digest_bytes) = tail.split_at_mut(foot + 16);
    let mut hash = blaze_ids::Hasher::new(SEGMENT_DIGEST);
    hash.update(head).update(payload).update(suffix);
    let digest = hash.finish();
    digest_bytes.copy_from_slice(&digest.0);
    Some(Described { namespace, count: 1, index_at, digest })
}

/// Hash the contiguous prefix directly, including when it spans multiple parallel stripes.
pub(crate) fn hash_prefix_par<P: Par, A: core::alloc::Allocator + Copy>(bytes: &[u8], par: &P, alloc: A) -> ContentId {
    let len = bytes.len().widen_to::<u64>();
    if !parallel_hash(len, par) {
        return ContentId::of(SEGMENT_DIGEST, bytes);
    }
    hash_segment_stripes(len, par, alloc, |key, start_chunk, lo, hi| {
        let mut hasher = blaze_ids::b3::SubtreeHasher::new_from_context_key(key, start_chunk);
        // fits: both stripe bounds are within the prefix.
        let prefix = bytes.split_at(hi.narrow_or_stop::<usize>()).0;
        hasher.update(prefix.split_at(lo.narrow_or_stop::<usize>()).1);
        hasher.finalize_non_root()
    })
}

trait HashInput {
    fn feed(&mut self, bytes: &[u8]);
}

impl HashInput for blaze_ids::Hasher {
    fn feed(&mut self, bytes: &[u8]) {
        self.update(bytes);
    }
}

impl HashInput for blaze_ids::b3::SubtreeHasher {
    fn feed(&mut self, bytes: &[u8]) {
        self.update(bytes);
    }
}

/// Batch small slices for BLAKE3's eight-lane compressor and pass whole batches through directly.
struct BufferedHasher<H> {
    hasher: H,
    buf: [u8; 8 * blaze_ids::b3::CHUNK_LEN],
    fill: usize,
}

impl<H: HashInput> BufferedHasher<H> {
    fn new(hasher: H) -> Self {
        Self { hasher, buf: [0; 8 * blaze_ids::b3::CHUNK_LEN], fill: 0 }
    }

    #[inline]
    fn update(&mut self, mut bytes: &[u8]) {
        if self.fill > 0 {
            let take = bytes.len().min(self.buf.len() - self.fill);
            let (first, rest) = bytes.split_at(take);
            self.buf.split_at_mut(self.fill).1.split_at_mut(take).0.copy_from_slice(first);
            self.fill += take;
            if self.fill < self.buf.len() {
                return;
            }
            self.hasher.feed(&self.buf);
            self.fill = 0;
            bytes = rest;
        }
        let bulk = bytes.len() - bytes.len() % self.buf.len();
        if bulk > 0 {
            let (full, rest) = bytes.split_at(bulk);
            self.hasher.feed(full);
            bytes = rest;
        }
        self.buf.split_at_mut(bytes.len()).0.copy_from_slice(bytes);
        self.fill = bytes.len();
    }

    fn into_inner(mut self) -> H {
        if self.fill > 0 {
            self.hasher.feed(self.buf.split_at(self.fill).0);
        }
        self.hasher
    }
}

pub(crate) fn seal_parts<'p>(namespace: Namespace, temperature: Temperature, run: &[u8], index_at: u64, payloads: impl IntoIterator<Item = &'p [u8]>) -> Sealed {
    let count = (run.len() / ENTRY).saturate::<u32>();
    let header = header(namespace);
    let foot = footer_head(temperature, count, index_at);
    let mut hasher = BufferedHasher::new(blaze_ids::Hasher::new(SEGMENT_DIGEST));
    hasher.update(&header);
    let mut at = HEADER.widen_to::<u64>();
    for bytes in payloads {
        hasher.update(bytes);
        at += bytes.len().widen_to::<u64>();
    }
    debug_assert_eq!(at, index_at, "the index follows the payloads");
    hasher.update(run);
    hasher.update(&foot);
    let digest = hasher.into_inner().finish();
    let footer = footer(foot, digest);
    let len = index_at + run.len().widen_to::<u64>() + FOOTER.widen_to::<u64>();
    Sealed { header, footer, described: Described { namespace, count, index_at, digest }, temperature, len }
}

/// Zero-allocation twin of [`seal_parts`] for streamed commits: hashes the segment header,
/// each `(payload, zero_pad_len)` in place, each sorted [`Entry`] through a stack `[u8; ENTRY]`,
/// and the footer head, producing the exact same [`Sealed`] digest and header/footer without
/// materializing either payload pieces or the encoded index run upfront.
pub(crate) fn seal_entries<'p>(
    namespace: Namespace,
    temperature: Temperature,
    entries: &[Entry],
    index_at: u64,
    payloads: impl IntoIterator<Item = (&'p [u8], u8)>,
) -> Sealed {
    let count = entries.len().saturate::<u32>();
    let header = header(namespace);
    let foot = footer_head(temperature, count, index_at);
    let mut hasher = BufferedHasher::new(blaze_ids::Hasher::new(SEGMENT_DIGEST));
    hasher.update(&header);
    let mut at = HEADER.widen_to::<u64>();
    for (bytes, pad_len) in payloads {
        hasher.update(bytes);
        let pad = usize::from(pad_len);
        if pad > 0 {
            hasher.update(ZEROS.split_at(pad).0);
        }
        at = at.saturating_add(bytes.len().widen_to::<u64>()).saturating_add(u64::from(pad_len));
    }
    debug_assert_eq!(at, index_at, "the index follows the payloads");
    for entry in entries {
        hasher.update(&entry.encode_array());
    }
    hasher.update(&foot);
    let digest = hasher.into_inner().finish();
    let footer = footer(foot, digest);
    let entry_bytes = u64::from(count).saturating_mul(ENTRY.widen_to::<u64>());
    let len = index_at.saturating_add(entry_bytes).saturating_add(FOOTER.widen_to::<u64>());
    Sealed { header, footer, described: Described { namespace, count, index_at, digest }, temperature, len }
}

/// Minimum hashed segment byte length (`128 KiB`) before parallel BLAKE3 Merkle striping engages.
const PAR_HASH_THRESHOLD: u64 = 128 << 10;

fn parallel_hash(len: u64, par: &impl Par) -> bool {
    par.workers() > 1 && len >= PAR_HASH_THRESHOLD
}

/// Minimum BLAKE3 stripe width in chunks (`64 KiB`) so each worker saturates wide SIMD trees.
const MIN_STRIPE_CHUNKS: u64 = 64;

/// Maximum BLAKE3 stripe width in chunks (`4 MiB`) to keep load balanced across 128 cores.
const MAX_STRIPE_CHUNKS: u64 = 4096;

/// Chooses a power-of-two stripe width in BLAKE3 chunks (`>= 64 KiB`, `<= 4 MiB`) guaranteed to
/// split `digest_len` (`>= PAR_HASH_THRESHOLD`) into at least two subtrees for `finalize_subtrees`.
fn choose_stripe_chunks(digest_len: u64, workers: usize) -> u64 {
    let chunk_u64 = blaze_ids::b3::CHUNK_LEN.widen_to::<u64>();
    let total_chunks = crate::ceil_ratio_u64(digest_len, chunk_u64);
    let target_stripes = workers.saturating_mul(4).max(2).widen_to::<u64>();
    let raw = total_chunks / target_stripes;
    let mut stripe = if raw <= MIN_STRIPE_CHUNKS {
        MIN_STRIPE_CHUNKS
    } else {
        raw.next_power_of_two().min(MAX_STRIPE_CHUNKS)
    };
    while stripe > MIN_STRIPE_CHUNKS && stripe.saturating_mul(chunk_u64) >= digest_len {
        stripe /= 2;
    }
    stripe
}

/// Hashes the encoded pieces in place, seeking to the first piece in each stripe by offset.
/// The pieces are contiguous and already include alignment padding, as in [`seal_parts`].
pub(crate) fn seal_parts_par<'p, P: Par, A: core::alloc::Allocator + Copy>(
    namespace: Namespace,
    temperature: Temperature,
    run: &[u8],
    index_at: u64,
    pieces: &'p [(u64, Vec<u8>)],
    par: &P,
    alloc: A,
) -> Sealed {
    let foot_at = index_at + run.len().widen_to::<u64>();
    let digest_len = foot_at + 16;
    if !parallel_hash(digest_len, par) {
        return seal_parts(namespace, temperature, run, index_at, pieces.iter().map(|(_, bytes)| bytes.as_slice()));
    }

    let count = (run.len() / ENTRY).saturate::<u32>();
    let header = header(namespace);
    let foot = footer_head(temperature, count, index_at);
    let digest = hash_segment_stripes(digest_len, par, alloc, |key, start_chunk, lo, hi| {
        let mut hasher = BufferedHasher::new(blaze_ids::b3::SubtreeHasher::new_from_context_key(key, start_chunk));
        let mut feed = |at: u64, bytes: &[u8]| {
            let from = lo.max(at);
            let to = hi.min(at + bytes.len().widen_to::<u64>());
            if from < to {
                // fits: both offsets are within this byte slice.
                let start = (from - at).narrow_or_stop::<usize>();
                let end = (to - at).narrow_or_stop::<usize>();
                hasher.update(bytes.split_at(end).0.split_at(start).1);
            }
        };
        feed(0, &header);
        if lo < index_at && hi > HEADER.widen_to::<u64>() {
            let first = pieces.partition_point(|(at, _)| *at <= lo).saturating_sub(1);
            for (at, bytes) in pieces.iter().skip(first).take_while(|(at, _)| *at < hi) {
                feed(*at, bytes);
            }
        }
        feed(index_at, run);
        feed(foot_at, &foot);
        hasher.into_inner().finalize_non_root()
    });
    let footer = footer(foot, digest);
    let len = foot_at + FOOTER.widen_to::<u64>();
    Sealed { header, footer, described: Described { namespace, count, index_at, digest }, temperature, len }
}

/// Computes ordered chaining values for aligned stripes and folds them into the segment digest.
fn hash_segment_stripes<P: Par, A: core::alloc::Allocator + Copy>(
    digest_len: u64,
    par: &P,
    alloc: A,
    hash: impl Fn(&blaze_ids::b3::ContextKey, u64, u64, u64) -> [u32; 8] + Sync,
) -> ContentId {
    let chunk_u64 = blaze_ids::b3::CHUNK_LEN.widen_to::<u64>();
    let stripe_chunks = choose_stripe_chunks(digest_len, par.workers());
    let stripe_bytes = stripe_chunks * chunk_u64;
    // fits: one stripe per 64 KiB or more of the segment's bytes.
    let stripe_count = crate::ceil_ratio_u64(digest_len, stripe_bytes).narrow_or_stop::<usize>();
    let key = blaze_ids::b3::context_key(SEGMENT_DIGEST);
    let cvs = par.map_range(stripe_count, 1, alloc, |stripe, _hi| {
        let stripe = stripe.widen_to::<u64>();
        let lo = stripe * stripe_bytes;
        let hi = lo.saturating_add(stripe_bytes).min(digest_len);
        hash(&key, stripe * stripe_chunks, lo, hi)
    });
    let (full, tail) = if digest_len % stripe_bytes == 0 {
        (cvs.as_slice(), None)
    } else {
        match cvs.as_slice().split_last() {
            Some((&tail, full)) => (full, Some(tail)),
            None => ([].as_slice(), None),
        }
    };
    ContentId(blaze_ids::b3::finalize_subtrees_from_context_key(&key, stripe_chunks, full, tail))
}

/// Parallel twin of [`seal_entries`] using [`Par`] and aligned BLAKE3 Merkle subtrees.
///
/// Below `128 KiB` or when `par.workers() <= 1`, delegates directly to serial [`seal_entries`]
/// with zero overhead. Above `128 KiB`, seeks each power-of-two stripe `[lo..hi)` into
/// `[header | sorted (payload, pad) | entries | footer_head]` in `O(log N)` via
/// `entries.partition_point`, hashes all stripes in parallel through `par.map_range`, and folds
/// the subtree chaining values into the exact bit-for-bit same [`Sealed`] digest (Rule 25).
pub(crate) fn seal_entries_par<'p, P: Par, A: core::alloc::Allocator + Copy>(
    namespace: Namespace,
    temperature: Temperature,
    entries: &[Entry],
    index_at: u64,
    payload_at: impl Fn(usize) -> (&'p [u8], u8) + Sync,
    par: &P,
    alloc: A,
) -> Sealed {
    let header_u64 = HEADER.widen_to::<u64>();
    let entry_u64 = ENTRY.widen_to::<u64>();
    let footer_u64 = FOOTER.widen_to::<u64>();
    let count = entries.len().saturate::<u32>();
    let entry_bytes = u64::from(count).saturating_mul(entry_u64);
    let foot_at = index_at.saturating_add(entry_bytes);
    let digest_len = foot_at.saturating_add(16);

    if !parallel_hash(digest_len, par) || entries.first().is_some_and(|e| e.at != header_u64) {
        return seal_entries(namespace, temperature, entries, index_at, (0..entries.len()).map(&payload_at));
    }

    let header = header(namespace);
    let foot = footer_head(temperature, count, index_at);
    let digest = hash_segment_stripes(digest_len, par, alloc, |key, start_chunk, lo, hi| {
        let mut hasher = BufferedHasher::new(blaze_ids::b3::SubtreeHasher::new_from_context_key(key, start_chunk));
        let mut pos = lo;

        // 1. Header [0 .. HEADER)
        if pos < header_u64 {
            // fits: both are at most HEADER (128).
            let seg_lo = pos.narrow_or_stop::<usize>();
            let seg_hi = hi.min(header_u64).narrow_or_stop::<usize>();
            if let Some(slice) = header.get(seg_lo..seg_hi) {
                hasher.update(slice);
                pos = pos.saturating_add(slice.len().widen_to::<u64>());
            }
        }

        // 2. Payloads + alignment padding [HEADER .. index_at)
        if pos < hi && pos < index_at {
            let pay_hi = hi.min(index_at);
            let mut idx = entries.partition_point(|e| e.at <= pos).saturating_sub(1);
            while pos < pay_hi {
                let Some(entry) = entries.get(idx) else {
                    break;
                };
                let (bytes, pad_len) = payload_at(idx);
                let entry_start = entry.at;
                let data_end = entry_start.saturating_add(bytes.len().widen_to::<u64>());
                let pad_end = data_end.saturating_add(u64::from(pad_len));
                if pos < data_end {
                    // fits: both are at most `data_end - entry_start`, the usize `bytes.len()`.
                    let slice_lo = pos.saturating_sub(entry_start).narrow_or_stop::<usize>();
                    let slice_hi = pay_hi.min(data_end).saturating_sub(entry_start).narrow_or_stop::<usize>();
                    if let Some(slice) = bytes.get(slice_lo..slice_hi) {
                        hasher.update(slice);
                        pos = pos.saturating_add(slice.len().widen_to::<u64>());
                    }
                }
                if pos < pay_hi && pos < pad_end {
                    // fits: `pos` is past the payload here, so this is at most the entry's u8 pad.
                    let pad_take = pay_hi.min(pad_end).saturating_sub(pos).narrow_or_stop::<usize>();
                    if let Some(z) = ZEROS.get(..pad_take) {
                        hasher.update(z);
                        pos = pos.saturating_add(z.len().widen_to::<u64>());
                    }
                }
                idx = idx.saturating_add(1);
            }
        }

        // 3. Sorted index entries [index_at .. foot_at)
        if pos < hi && pos < foot_at {
            let idx_hi = hi.min(foot_at);
            let rel = pos.saturating_sub(index_at);
            // fits: `rel` is below `count * ENTRY`, so the index is below the u32 `count`.
            let mut entry_idx = (rel / entry_u64).narrow_or_stop::<usize>();
            let mut in_entry = (rel % entry_u64).truncate_to::<usize>();
            while pos < idx_hi {
                let Some(entry) = entries.get(entry_idx) else {
                    break;
                };
                let encoded = entry.encode_array();
                // fits: within one stripe, at most MAX_STRIPE_CHUNKS * CHUNK_LEN (4 MiB).
                let take = idx_hi.saturating_sub(pos).narrow_or_stop::<usize>().min(ENTRY.saturating_sub(in_entry));
                if let Some(slice) = encoded.get(in_entry..in_entry.saturating_add(take)) {
                    hasher.update(slice);
                    pos = pos.saturating_add(slice.len().widen_to::<u64>());
                }
                in_entry = 0;
                entry_idx = entry_idx.saturating_add(1);
            }
        }

        // 4. Footer head [foot_at .. digest_len)
        if pos < hi && pos < digest_len {
            // fits: both are at most the footer head's 16 bytes.
            let foot_lo = pos.saturating_sub(foot_at).narrow_or_stop::<usize>();
            let foot_hi = hi.min(digest_len).saturating_sub(foot_at).narrow_or_stop::<usize>();
            if let Some(slice) = foot.get(foot_lo..foot_hi) {
                hasher.update(slice);
            }
        }

        hasher.into_inner().finalize_non_root()
    });

    let footer = footer(foot, digest);
    let len = foot_at.saturating_add(footer_u64);
    Sealed { header, footer, described: Described { namespace, count, index_at, digest }, temperature, len }
}

/// A whole segment of `namespace` holding `records` (each its key and tag, and its payload):
/// the payloads and the index in key order, the first given of a duplicate key kept (the rest
/// dropped unread: one key names one value, rule 21, which the store's put and a push's
/// comparison enforce), laid out into `out` (cleared first) by the store's one writer
/// ([`seal_into`]). What it wrote, described. A commit of the same records, put in any order
/// on any workers, writes the same bytes.
///
/// A segment of zero records is valid: header, no payloads, an empty index at [`HEADER`], the
/// footer (176 bytes); [`check_segment`] accepts it and reads no record from it.
///
/// Its working lists (the order and entries) are in `out`'s allocator.
pub fn seal_segment<A: core::alloc::Allocator + Clone>(namespace: Namespace, records: &[(RecordRef, &[u8])], out: &mut Vec<u8, A>) -> Result<Described, StoreError> {
    let owner = Erased::new(out.allocator().clone());
    let alloc = owner.handle();
    with (alloc = alloc) {
        let mut order = CapVec::with_capacity(records.len());
        order.extend_from_iter(records.iter());
        // Stable: of two records of one key the first given stays first, and is the one kept.
        order.sort_by_key(|row| row.0.key);
        let mut previous = None;
        order.retain_mut(|row| previous.replace(row.0.key) != Some(row.0.key));
        // The payloads lie in key order, as a commit lays them: the bytes are the records', not
        // the order they came in (rule 25).
        let laid = order;
        // Include every index entry before sizing the payloads. Refuse an impossible
        // layout before hashing any payload, reserving the segment or clearing out.
        let too_large = |len| StoreError::Shape { namespace, why: RowRefused::TooLong { len, most: SEGMENT_MOST } };
        let Ok(count) = u32::try_from(laid.len()) else {
            return Err(too_large(laid.len().widen_to::<u64>().saturating_mul(ENTRY.widen_to::<u64>())));
        };
        let tail = u64::from(count) * ENTRY.widen_to::<u64>() + FOOTER.widen_to::<u64>();
        let mut at = HEADER.widen_to::<u64>();
        for &&(record, payload) in laid.iter() {
            let Ok(len) = payload.len().narrow::<u32>() else {
                return Err(StoreError::TooLong { tag: record.tag, key: record.key, len: payload.len().widen_to::<u64>() });
            };
            let end = at.checked_add(u64::from(len)).ok_or_else(|| too_large(u64::MAX))?;
            at = crate::ceil_ratio_u64(end, ALIGN).checked_mul(ALIGN).ok_or_else(|| too_large(u64::MAX))?;
            let total = at.checked_add(tail).ok_or_else(|| too_large(u64::MAX))?;
            if total > SEGMENT_MOST {
                return Err(too_large(total));
            }
        }
        let index_at = at;
        let total_len = index_at.checked_add(tail).ok_or_else(|| too_large(u64::MAX))?;
        shape(total_len, index_at, count, SEGMENT_MOST).map_err(|why| StoreError::Shape { namespace, why })?;
        if isize::try_from(total_len).is_err() {
            return Err(too_large(total_len));
        }
        let mut entries = CapVec::with_capacity(laid.len());
        let sealed = seal_into(
            namespace,
            Temperature::for_namespace(namespace),
            index_at,
            count,
            out,
            |bytes| {
                for &&(record, payload) in laid.iter() {
                    with (alloc = alloc) {
                        entries.push(Entry {
                            key: record.key, tag: record.tag, at: bytes.len().widen_to::<u64>(),
                            len: payload.len().narrow_or_stop::<u32>(), crc: record_crc(&record.key, record.tag, payload),
                        });
                    }
                    bytes.extend_from_slice(payload);
                    // fits: the aligned end lies within the reserved segment.
                    bytes.resize(aligned(bytes.len().widen_to::<u64>()).narrow_or_stop::<usize>(), 0);
                }
                debug_assert_eq!(bytes.len().widen_to::<u64>(), index_at);
                debug_assert!(entries.windows(2).all(|w| matches!(w, [a, b] if a.key < b.key)));
                for entry in entries.iter() {
                    entry.encode_into(bytes);
                }
            },
            |bytes| ContentId::of(SEGMENT_DIGEST, bytes),
        );
        Ok(sealed.described)
    }
}

// Every u8 padding length passed to the streaming hasher fits this block.
const ZEROS: [u8; Cast::<u8, usize>::widen(u8::MAX)] = [0; Cast::<u8, usize>::widen(u8::MAX)];

/// The entries a footer says its segment holds, or `None` when the bytes are not a footer.
pub(crate) fn footer_count(bytes: &[u8]) -> Option<u32> {
    footer_temperature(bytes).map(|_| u32_at(bytes, 4))
}

/// Decode the lifetime class of an exact-size segment footer, without verifying its digest.
pub fn footer_temperature(bytes: &[u8]) -> Option<Temperature> {
    if bytes.len() != FOOTER || !bytes.starts_with(b"BLE") {
        return None;
    }
    Temperature::from_code(u32::from(bytes.get(3)?.checked_sub(b'0')?))
}

/// Temperature encoded by the footer of an already checked segment.
pub(crate) fn temperature(bytes: &[u8]) -> Option<Temperature> {
    footer_temperature(bytes.get(bytes.len().checked_sub(FOOTER)?..)?)
}

/// Checks a whole segment's bytes before anything maps or reads them: its length is what the
/// footer says, its digest is the footer's, and every entry is sorted
/// (each key once) and inside the payloads. A fetched segment passes this before it is
/// written; a segment of an earlier boot before it is read. The segment it names is the
/// footer's digest (what the bytes claim to be); a segment of another format is
/// [`StoreError::Format`], naming the format it is and the one read (rule 26: never read as
/// empty).
pub fn check_segment(bytes: &[u8]) -> Result<Described, StoreError> {
    check_segment_par(bytes, &super::par::Serial, Global)
}

/// Parallel twin of [`check_segment`] using [`Par`] for BLAKE3 Merkle digest verification and
/// index-entry validation.
///
/// Below `128 KiB` or when `par.workers() <= 1`, both passes run serially.
/// Produces the exact same `Ok(Described)` or first `Err(StoreError)` as [`check_segment`]
/// regardless of worker chunk execution order (Rule 25).
pub fn check_segment_par<P: Par, A: core::alloc::Allocator + Copy>(
    bytes: &[u8],
    par: &P,
    alloc: A,
) -> Result<Described, StoreError> {
    let len = bytes.len();
    let claimed = SegmentId(if len >= FOOTER { id_at(bytes, len - 32) } else { ContentId([0; 32]) });
    let layout = |what: &'static str, at: u64| StoreError::Layout { segment: claimed, what, at };
    let len_u64 = len.widen_to::<u64>();
    if len < HEADER + FOOTER || len_u64 > SEGMENT_MOST {
        return Err(layout("a segment's length is outside HEADER + FOOTER ..= 4 GiB", len_u64));
    }
    if !bytes.starts_with(&SEGMENT_MAGIC) {
        return Err(layout("its header does not start with `BLPS`: not a plain segment", 0));
    }
    if u32_at(bytes, 4) != SEGMENT_FORMAT {
        return Err(StoreError::Format { what: "a plain store's segment", found: u32_at(bytes, 4), wanted: SEGMENT_FORMAT });
    }
    let (body, foot) = bytes.split_at(len - FOOTER);
    let count = footer_count(foot).ok_or_else(|| layout("its EOF footer is missing or torn", (len - FOOTER).widen_to::<u64>()))?;
    let index_at = u64_at(foot, 8);
    let header_len = HEADER.widen_to::<u64>();
    let end = index_at.checked_add(u64::from(count) * ENTRY.widen_to::<u64>()).and_then(|it| it.checked_add(FOOTER.widen_to::<u64>()));
    if index_at < header_len || index_at % ALIGN != 0 || end != Some(len_u64) {
        return Err(layout("its index does not start aligned after the header and end at the footer", index_at));
    }
    let prefix = bytes.split_at(len - 32).0;
    if hash_prefix_par(prefix, par, alloc) != claimed.0 {
        return Err(layout("its bytes are not the ones its digest names: torn, cut short or forged", 0));
    }

    // fits: index_at + count * ENTRY + FOOTER was checked equal to len, a usize.
    let run = body.get(index_at.narrow_or_stop::<usize>()..).ok_or_else(|| layout("missing segment index", index_at))?;
    check_index(run, index_at, claimed, par, alloc)?;
    Ok(Described { namespace: Namespace(u64_at(bytes, 8)), count, index_at, digest: claimed.0 })
}

/// Both whole-file checks and manifest-backed mappings must prove that the
/// exact index run is searchable and its payload spans are disjoint.
pub(super) fn check_index<P: Par, A: core::alloc::Allocator + Copy>(
    run: &[u8],
    index_at: u64,
    claimed: SegmentId,
    par: &P,
    alloc: A,
) -> Result<(), StoreError> {
    let layout = |what: &'static str, at: u64| StoreError::Layout { segment: claimed, what, at };
    let header_len = HEADER.widen_to::<u64>();
    if index_at < header_len || index_at > SEGMENT_MOST || index_at % ALIGN != 0 || run.len() % ENTRY != 0 {
        return Err(layout("invalid segment index geometry", index_at));
    }
    let count_usize = run.len() / ENTRY;
    let check_entry_range = |lo: usize, hi: usize| -> Result<bool, StoreError> {
        let mut ordered = true;
        for i in lo..hi {
            let offset = i * ENTRY;
            let at = index_at + offset.widen_to::<u64>();
            let row = run.get(offset..offset + ENTRY).ok_or_else(|| layout("missing index entry", at))?;
            let entry = Entry::decode(row).map_err(|what| layout(what, at))?;
            if entry.at < header_len || entry.at % ALIGN != 0 || entry.at.saturating_add(u64::from(entry.len)) > index_at {
                return Err(layout("an entry places its payload outside the payloads", at));
            }
            if i > 0 {
                let previous = run.get(offset - ENTRY..offset).ok_or_else(|| layout("missing prior index entry", at))?;
                let prior = Entry::read(previous);
                if prior.key >= entry.key {
                    return Err(layout("an entry is not after the one before it: the index is not sorted, each key once", at));
                }
                // Include the boundary between parallel stripes. The 40-bit
                // place in units of ALIGN plus a u32 length fits in u64.
                ordered &= prior.at + u64::from(prior.len) <= entry.at;
            }
        }
        Ok(ordered)
    };

    let mut ordered = true;
    let digest_len = index_at + run.len().widen_to::<u64>() + 16;
    if count_usize >= 1024 && parallel_hash(digest_len, par) {
        // map_range returns ranges in index order, even when workers finish out of order.
        for result in par.map_range(count_usize, 1024, alloc, check_entry_range) {
            ordered &= result?;
        }
    } else {
        ordered = check_entry_range(0, count_usize)?;
    }
    if !ordered {
        // A carry can sort just its index, leaving payloads in batch order.
        // Prove disjointness by marking each occupied alignment unit once.
        // Stop at the first repeat so even forged lengths cost O(file size).
        let units = (index_at - header_len) / ALIGN;
        let words = crate::ceil_ratio_u64(units, 64).narrow_or_stop::<usize>();
        let owner = Erased::new(alloc);
        with (alloc = owner.handle()) {
            let mut occupied = CapVec::new();
            occupied.try_reserve_exact(words).map_err(|failure| StoreError::Other {
                what: match failure {
                    AllocFailure::CapacityOverflow { .. } => "segment payload overlap bitmap capacity overflow",
                    AllocFailure::Refused { .. } => "could not allocate the segment payload overlap bitmap",
                },
            })?;
            occupied.resize(words, 0u64);
            for (i, row) in run.chunks_exact(ENTRY).enumerate() {
                let entry = Entry::read(row);
                let first = (entry.at - header_len) / ALIGN;
                for unit in first..first + crate::ceil_ratio_u64(u64::from(entry.len), ALIGN) {
                    let word = occupied.get_mut((unit / 64).narrow_or_stop::<usize>())
                        .ok_or_else(|| layout("payload exceeds overlap bitmap", entry.at))?;
                    let bit = 1u64 << (unit % 64);
                    if *word & bit != 0 {
                        return Err(layout("payloads overlap", index_at + (i * ENTRY).widen_to::<u64>()));
                    }
                    *word |= bit;
                }
            }
        }
    }

    Ok(())
}

/// What a segment's header and footer say, read by range without its middle (a remote
/// segment's description before anything else of it is fetched); `None` when they are not a
/// plain segment's of this format or disagree. Untrusted until [`check_segment`] passes on the
/// whole.
pub fn describe(head: &[u8], foot: &[u8], len: u64) -> Option<Described> {
    if head.len() != HEADER || !head.starts_with(&SEGMENT_MAGIC) || u32_at(head, 4) != SEGMENT_FORMAT {
        return None;
    }
    let count = footer_count(foot)?;
    let index_at = u64_at(foot, 8);
    let end = index_at.checked_add(u64::from(count) * ENTRY.widen_to::<u64>())?.checked_add(FOOTER.widen_to::<u64>())?;
    (index_at >= HEADER.widen_to::<u64>() && index_at % ALIGN == 0 && end == len && len <= SEGMENT_MOST).then(|| Described {
        namespace: Namespace(u64_at(head, 8)),
        count,
        index_at,
        digest: id_at(foot, 16),
    })
}

/// A segment as a manifest names it: what it is (its digest, length, index, namespace), and
/// what this machine knows of it (the generation that added it, the boot it was checked in,
/// whether it is here, whether it is published).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Segment {
    /// The digest's first eight bytes: its file's name here (`seg-<id:016x>`).
    pub id: u64,
    pub digest: ContentId,
    pub len: u64,
    pub index_at: u64,
    pub count: u32,
    pub namespace: Namespace,
    pub temperature: Temperature,
    /// The generation that added it: compaction prunes only what is older than a window.
    pub generation: u64,
    /// The machine boot it was written in or last checked whole in ([`super::core`]): a
    /// segment of another boot is checked once before it is read, as a power cut may have lost
    /// what the kernel had not written back.
    pub boot: u64,
    /// Its file is here; else it is named for a source to fetch on a read.
    pub local: bool,
    /// It is in a shared bucket (pulled, or pushed): compaction never rewrites it, it only
    /// lets go of this machine's copy.
    pub published: bool,
    /// Its bytes are on the media, in order before the flip that set this (store-next.md, the
    /// exit tail): a barrier covered its file and completed before that flip was asked, or an
    /// open of a later boot read it whole from the disk. An open of a new boot proves it by
    /// this row without hashing payloads ([`super::verified::Verified::from_row`]); one not sealed, the
    /// tail of the boot before, is checked whole as before.
    pub sealed: bool,
    /// The newest generation whose commit set a root naming a record of it that the commit
    /// did not write (a record reused by key): a cleanup slice planned before that generation
    /// may have judged the record dead, so it does not replace this segment ([`super::core`],
    /// the reach sweep). Zero: never.
    pub touched: u64,
}

/// Canonical 64-bit local segment identifier derived from the first 8 LE bytes of its BLAKE3 digest.
pub(crate) fn segment_id(digest: &ContentId) -> u64 {
    u64_at(&digest.0, 0)
}

impl Segment {
    /// The segment `described` says, of `len` bytes, as a manifest row holds it before it is
    /// named (generation, boot: zero; here, not published).
    pub fn of(described: &Described, len: u64) -> Segment {
        Segment {
            id: segment_id(&described.digest),
            digest: described.digest,
            len,
            index_at: described.index_at,
            count: described.count,
            namespace: described.namespace,
            temperature: Temperature::Warm,
            generation: 0,
            boot: 0,
            local: true,
            published: false,
            sealed: false,
            touched: 0,
        }
    }

    pub(crate) fn file_len(&self) -> u64 {
        self.len
    }

    /// Its sorted run of entries, or an empty slice if the run does not fit the file.
    pub fn run<'a>(&self, file: &'a [u8]) -> &'a [u8] {
        let Ok(start) = self.index_at.narrow::<usize>() else { return &[] };
        let Some(len) = self.count.widen_to::<usize>().checked_mul(ENTRY) else { return &[] };
        file.get(start..).and_then(|tail| tail.get(..len)).unwrap_or_default()
    }
}

/// THE SHAPE A SEGMENT MAY HAVE, the one home of it (rules 74, 76): a file of `len` bytes
/// whose index of `count` entries starts at `index_at` is at most `most` bytes (the store's
/// segment cap, [`SEGMENT_MOST`] outside a simulation), its index starts after the header at a multiple of
/// [`ALIGN`], and the index and the footer end at its length. What a commit's layout and a
/// merge's copy ask before a byte of the segment is written, and what [`Row::new`] asks of a
/// row before it is written into a manifest or read out of one.
pub(crate) fn shape(len: u64, index_at: u64, count: u32, most: u64) -> Result<(), RowRefused> {
    if len > most {
        return Err(RowRefused::TooLong { len, most });
    }
    let end = index_at.checked_add(u64::from(count) * ENTRY.widen_to::<u64>() + FOOTER.widen_to::<u64>());
    if index_at < HEADER.widen_to::<u64>() {
        return Err(RowRefused::NotItsEnd { index_at, count, end, len });
    }
    if index_at % ALIGN != 0 {
        return Err(RowRefused::Unaligned { index_at, align: ALIGN });
    }
    if end != Some(len) {
        return Err(RowRefused::NotItsEnd { index_at, count, end, len });
    }
    Ok(())
}

/// A segment row's fields as a manifest's bytes hold them: its flags as their word (1 here,
/// 2 published, 4 sealed), so a word no commit writes can be named.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct RowFields {
    pub digest: ContentId,
    pub len: u64,
    pub index_at: u64,
    pub count: u32,
    pub flags: u32,
    pub namespace: Namespace,
    pub generation: u64,
    pub boot: u64,
    pub touched: u64,
}

impl RowFields {
    /// `seg`'s fields, its flags as their word.
    pub(crate) fn of(seg: &Segment) -> RowFields {
        let temperature: u32 = match seg.temperature {
            Temperature::Cold => 0,
            Temperature::Warm => 1,
            Temperature::Hot => 2,
        };
        RowFields {
            digest: seg.digest,
            len: seg.len,
            index_at: seg.index_at,
            count: seg.count,
            flags: u32::from(seg.local) | u32::from(seg.published) << 1 | u32::from(seg.sealed) << 2 | temperature << 8,
            namespace: seg.namespace,
            generation: seg.generation,
            boot: seg.boot,
            touched: seg.touched,
        }
    }

    /// The fields of the row at `bytes[at..at + SEGMENT_ROW]`.
    fn read(bytes: &[u8], at: usize) -> RowFields {
        RowFields {
            digest: id_at(bytes, at),
            len: u64_at(bytes, at + 32),
            index_at: u64_at(bytes, at + 40),
            count: u32_at(bytes, at + 48),
            flags: u32_at(bytes, at + 52),
            namespace: Namespace(u64_at(bytes, at + 56)),
            generation: u64_at(bytes, at + 64),
            boot: u64_at(bytes, at + 72),
            touched: u64_at(bytes, at + 80),
        }
    }
}

/// A ROW A COMMIT WRITES: the one definition of it (rules 74, 76). Its only constructor,
/// [`Row::new`], checks it, and a manifest's bytes hold only rows of this type: the commit
/// encodes through it ([`Manifest::encode`]) and the open decodes through it
/// ([`Manifest::decode`]), so a manifest its own open would refuse is never written; the flip
/// that would write one is refused, naming the segment and what is wrong with its row.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Row(RowFields, Temperature);

impl Row {
    /// `fields` as a row of a manifest of generation `manifest`, in a store whose segments are
    /// at most `most` bytes: its [`shape`], a generation and a touch no newer than the
    /// manifest's, well-formed status and temperature bits. Else why not, with the values.
    pub(crate) fn new(fields: RowFields, manifest: u64, most: u64) -> Result<Row, RowRefused> {
        shape(fields.len, fields.index_at, fields.count, most)?;
        if fields.generation > manifest {
            return Err(RowRefused::NewerGeneration { row: fields.generation, manifest });
        }
        if fields.touched > manifest {
            return Err(RowRefused::NewerTouch { row: fields.touched, manifest });
        }
        let Some(temperature) = Temperature::from_code(fields.flags >> 8) else {
            return Err(RowRefused::Flags { flags: fields.flags });
        };
        if fields.flags & 0xF8 != 0 {
            return Err(RowRefused::Flags { flags: fields.flags });
        }
        Ok(Row(fields, temperature))
    }

    /// The segment the row names.
    pub(crate) fn segment(&self) -> Segment {
        let it = self.0;
        Segment {
            id: segment_id(&it.digest),
            digest: it.digest,
            len: it.len,
            index_at: it.index_at,
            count: it.count,
            local: it.flags & 1 != 0,
            published: it.flags & 2 != 0,
            sealed: it.flags & 4 != 0,
            namespace: it.namespace,
            temperature: self.1,
            generation: it.generation,
            boot: it.boot,
            touched: it.touched,
        }
    }

    /// Its [`SEGMENT_ROW`] bytes, the one writer of a row (assembled on stack for one bulk copy).
    fn encode_into<A: core::alloc::Allocator>(&self, out: &mut Vec<u8, A>) {
        let it = self.0;
        let buf = wire::<SEGMENT_ROW>(&[
            &it.digest.0, &it.len.to_le_bytes(), &it.index_at.to_le_bytes(), &it.count.to_le_bytes(),
            &it.flags.to_le_bytes(), &it.namespace.0.to_le_bytes(), &it.generation.to_le_bytes(),
            &it.boot.to_le_bytes(), &it.touched.to_le_bytes(),
        ]);
        out.extend_from_slice(&buf);
    }
}

/// The position of `key` in a sorted run of `count` entries that is read by range (a remote
/// shard, by ranged GET): `read(at, len)` returns those bytes of the run. Interpolation picks a
/// window of [`PROBE_WINDOW`] entries around where the key should be; the key is found or
/// shown absent inside it, else the window's ends narrow the search and the next read is a
/// bisection window. For a shard of a million uniform keys the first window holds the key's
/// place with high likelihood (the guess is off by about `sqrt(n)` = 1000 entries, the window
/// is 1365): one ranged read, two at the tail, at most `2 + log2(n / window)` = 12.
pub(crate) fn find_ranged(
    segment: SegmentId,
    count: u32,
    key: &ContentId,
    mut read: impl FnMut(u64, &mut [u8]) -> Result<(), StoreError>,
) -> Result<Option<(u32, Entry)>, StoreError> {
    let want = rows::prefix(&key.0);
    let bad_range = || StoreError::Layout { segment, what: "invalid index probe range", at: 0 };
    let (mut lo, mut hi) = (0u64, u64::from(count));
    let (mut lower, mut upper): (Option<ContentId>, Option<ContentId>) = (None, None);
    let mut reads = 0;
    let max_window = PROBE_WINDOW.min(u64::from(count)).narrow_or_stop::<usize>();
    let owner = Erased::new(Global);
    with (alloc = owner.handle()) {
        let mut bytes = CapVec::with_capacity(max_window * ENTRY);
        bytes.resize(max_window * ENTRY, 0);
        while lo < hi {
            let span = hi - lo;
            let window = PROBE_WINDOW.min(span);
            let guess = if reads < 2 {
                let lo_prefix = lower.map_or(0, |id| rows::prefix(&id.0));
                let hi_prefix = upper.map_or(u64::MAX, |id| rows::prefix(&id.0));
                let prefix_span = (hi_prefix - lo_prefix).max(1);
                // The remaining row count is bounded by the segment's u32 count.
                lo + rows::interpolated_offset(want.saturating_sub(lo_prefix), prefix_span, span.saturate::<u32>())
            } else {
                lo + span / 2
            };
            let start = guess.saturating_sub(window / 2).max(lo).min(hi - window);
            reads += 1;
            let need = (window * ENTRY.widen_to::<u64>()).narrow_or_stop::<usize>();
            let slice = bytes.get_mut(..need).ok_or_else(bad_range)?;
            read(start * ENTRY.widen_to::<u64>(), slice)?;
            // Unlike a mapped run, this window has no whole-segment proof. Even
            // a miss relies on strict ordering, including across earlier probes.
            let mut previous = lower;
            for (i, row) in slice.chunks_exact(ENTRY).enumerate() {
                let current = id_at(row, 0);
                if previous.is_some_and(|id| id >= current) || upper.is_some_and(|id| id <= current) {
                    return Err(StoreError::Layout {
                        segment, what: "ranged index keys are not strictly increasing",
                        at: (start + i.widen_to::<u64>()) * ENTRY.widen_to::<u64>(),
                    });
                }
                previous = Some(current);
            }
            let first = id_at(slice, 0);
            let last = id_at(slice, need - ENTRY);
            if *key < first {
                hi = start;
                upper = Some(first);
                continue;
            }
            if *key > last {
                lo = start + window;
                lower = Some(last);
                continue;
            }
            return match find(slice, key) {
                Some(i) => {
                    let entry = Entry::decode(slice.get(i * ENTRY..(i + 1) * ENTRY).ok_or_else(bad_range)?)
                        .map_err(|what| StoreError::Layout { segment, what, at: (start + i.widen_to::<u64>()) * ENTRY.widen_to::<u64>() })?;
                    let Ok(position) = u32::try_from(start + i.widen_to::<u64>()) else {
                        return Err(bad_range());
                    };
                    Ok(Some((position, entry)))
                }
                None => Ok(None),
            };
        }
        Ok(None)
    }
}

/// Entries one ranged read of a remote index takes: 64 KiB.
pub(crate) const PROBE_WINDOW: u64 = (64 << 10) / Cast::<usize, u64>::widen(ENTRY);

/// A file no generation names any more, kept until no process can still be about to open it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Retired {
    pub id: u64,
    /// A manifest log, else a segment.
    pub log: bool,
    /// The wall clock when it was retired; it is unlinked a grace period later, and never while
    /// it is marked lost.
    pub since_ns: u64,
    /// A segment retired because an open found it lost, its loss not yet reported: set in the
    /// manifest that retires it, so the retirement and the report are one durable fact; every
    /// open that reads it reports it, whoever wrote it, and only a flip made after a report of
    /// it was handed to its caller clears it ([`super::core::Plain::handed`]).
    pub lost: Option<LostMark>,
}

/// Why an open found a segment lost, as a retired row keeps it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum LostKind {
    /// Named by no whole generation: the one that did was lost in a power cut.
    Orphan = 1,
    /// Named by a generation of an earlier boot and not whole at its end: a power cut before
    /// the kernel wrote it back.
    NotWhole = 2,
    /// Named by a generation of an earlier boot and gone: its directory entry was not written
    /// back before a power cut.
    Gone = 3,
}

/// "Lost, not yet reported": why, and how many records it held when that could be read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct LostMark {
    pub kind: LostKind,
    pub records: Option<u32>,
}

impl LostMark {
    /// The most records a mark can name; a segment holds fewer (4 GiB over [`ENTRY`] bytes).
    const RECORDS_MOST: u32 = (1 << 30) - 2;

    /// Bits 0..2 the kind (0: no mark), bits 2..32 the records plus one (0: not known).
    pub(crate) fn encode(mark: Option<LostMark>) -> u32 {
        match mark {
            None => 0,
            Some(mark) => {
                let records = mark.records.filter(|it| *it <= LostMark::RECORDS_MOST).map_or(0, |it| it + 1);
                let code: u32 = match mark.kind {
                    LostKind::Orphan => 1,
                    LostKind::NotWhole => 2,
                    LostKind::Gone => 3,
                };
                code | records << 2
            }
        }
    }

    pub(crate) fn decode(word: u32) -> Result<Option<LostMark>, &'static str> {
        let kind = match word & 3 {
            0 if word == 0 => return Ok(None),
            0 => return Err("a retired row's mark names records and no kind"),
            1 => LostKind::Orphan,
            2 => LostKind::NotWhole,
            _ => LostKind::Gone,
        };
        let records = (word >> 2).checked_sub(1);
        Ok(Some(LostMark { kind, records }))
    }

    /// What a report of it says, as the open that found it said it.
    pub(crate) fn why(&self) -> String {
        match self.kind {
            LostKind::Orphan => "no whole generation names it: the generation that did was lost in a power cut, and its records with it".to_owned(),
            LostKind::NotWhole => "it was written in an earlier boot and did not survive its end whole: a power cut before the kernel wrote it back; its records are dropped".to_owned(),
            LostKind::Gone => "a generation named it, written in an earlier boot, and it is gone: a power cut before the kernel wrote its directory entry back; its records are dropped".to_owned(),
        }
    }
}

/// A named root: the store's own record (tag [`blaze_keyed::kind::ReservedTag::Root`]) listing the keys compaction
/// keeps for it, until `expires_ns` on the wall clock the flips pass in ([`NEVER`]: kept until
/// it is unset). A root past its expiry keeps nothing, and the next flip drops it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Root {
    pub name: String,
    pub key: ContentId,
    pub generation: u64,
    pub expires_ns: u64,
    pub fifo: RootFifo,
}

impl Root {
    pub(crate) fn live_at(&self, now_ns: u64) -> bool {
        unexpired(self.expires_ns, now_ns)
    }
}

/// Two access bits and one queue bit. The manifest's root row order is FIFO order
/// within each resident queue.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub(crate) struct RootFifo(u8);

impl RootFifo {
    const MAIN: u8 = 4;

    pub(crate) const fn main(hits: u8) -> Self {
        Self(Self::MAIN | hits)
    }

    pub(crate) const fn in_main(self) -> bool {
        self.0 & Self::MAIN != 0
    }

    pub(crate) const fn hits(self) -> u8 {
        self.0 & 3
    }

    pub(crate) const fn bits(self) -> u8 {
        self.0
    }

    pub(crate) fn hit(&mut self) {
        self.0 = (self.0 & Self::MAIN) | (self.hits() + 1).min(3);
    }
}

/// No expiry: a root set with no life ([`super::core::Plain::root`]) or a lease never let go.
pub(crate) const NEVER: u64 = u64::MAX;

/// Reserve the sentinel even when a finite lifetime overflows the clock.
pub(crate) fn expires_at(now_ns: u64, life_ns: u64) -> u64 {
    if life_ns == NEVER { NEVER } else { now_ns.saturating_add(life_ns).min(NEVER - 1) }
}

pub(crate) const fn unexpired(expires_ns: u64, now_ns: u64) -> bool {
    expires_ns == NEVER || now_ns < expires_ns
}

/// What a running command holds while its records are not yet named by a root: every segment
/// of generation `since` or newer is kept whole, and no file retired after `opened_ns` (less
/// the grace) is unlinked, until `expires_ns` (or until same-boot GC proves `pid` dead). Set by
/// the holder's commits, let go by its last; a process that dies holding one is reclaimed on the
/// same boot by PID liveness check, or otherwise let go of by the clock.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Lease {
    /// The holder's [`super::core::PlainConfig::nonce`].
    pub holder: u64,
    /// The generation the holder opened on, plus one: the first its commits can name.
    pub since: u64,
    /// The wall clock at the holder's open.
    pub opened_ns: u64,
    pub expires_ns: u64,
    /// The machine boot the holder opened in (`PlainConfig::boot`); `0` when unknown.
    pub boot: u64,
    /// The holder's OS process id (`Plain::pid`), or `0` when unknown/unprobed.
    pub pid: u32,
}

/// What one generation holds: its segments (oldest first), its roots, its leases, its retired
/// files.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub(crate) struct Manifest {
    pub generation: u64,
    pub segments: Vec<Segment>,
    segment_hash: crate::lthash::LtHash,
    pub roots: Vec<Root>,
    /// Oldest first. A ghost stores only the digest of a probationary root's name.
    pub root_ghosts: Vec<ContentId>,
    pub leases: Vec<Lease>,
    pub retired: Vec<Retired>,
}

/// One lease row: holder u64, since u64, opened ns u64, expires ns u64, boot u64, pid u32, zero u32.
const LEASE_ROW: usize = 48;

impl Manifest {
    pub(crate) fn segment_set_checksum(&self) -> [u8; 32] {
        self.segment_hash.checksum()
    }

    pub(crate) fn copy_segments_from(&mut self, src: &Self) {
        self.segments.clone_from(&src.segments);
        self.segment_hash.clone_from(&src.segment_hash);
    }

    pub(crate) fn replace_segment(&mut self, at: usize, segment: Segment) {
        let Some(old) = self.segments.get_mut(at) else { return };
        if old.digest != segment.digest {
            self.segment_hash.remove(&old.digest.0);
            self.segment_hash.add(&segment.digest.0);
        }
        *old = segment;
    }

    pub(crate) fn push_segment(&mut self, segment: Segment) {
        self.segment_hash.add(&segment.digest.0);
        self.segments.push(segment);
    }

    pub(crate) fn insert_segment(&mut self, at: usize, segment: Segment) {
        self.segment_hash.add(&segment.digest.0);
        self.segments.insert(at, segment);
    }

    pub(crate) fn retain_segments(&mut self, mut keep: impl FnMut(&Segment) -> bool) {
        let hash = &mut self.segment_hash;
        self.segments.retain(|segment| {
            let kept = keep(segment);
            if !kept {
                hash.remove(&segment.digest.0);
            }
            kept
        });
    }

    /// Bytes 0..4 magic `BLPM`, 4..8 format, 8..16 generation, 16..20 segments `s`, 20..24
    /// retired `r`, 24..28 roots `t`, 28..32 leases `l`, 32..36 ghosts `g`, 36..40
    /// reserved; then `s` x 88 (digest 32, length u64,
    /// index offset u64, entries u32, flags u32 (1 here, 2 published, 4 sealed, temperature at bit 8), namespace u64,
    /// generation u64, boot u64, touched u64), `r` x 24 (id u64, 1 for a log u32, the mark u32
    /// ([`LostMark::encode`]: zero for none, never set on a log), since ns u64), `l` x 48
    /// ([`Lease`]: holder, since, opened ns, expires ns, boot each u64; pid u32; zero u32), and
    /// `g` x 32 ghost name digests followed by
    /// `t` roots, each 32 key, 8 generation, 8 expiry ns, 2 name length, 1 FIFO state, the name's UTF-8, zeros
    /// to a multiple of 8. Little-endian. The compressed form replaces the magic with `BLPC`
    /// and keeps format and generation in place, followed by the uncompressed total length
    /// (u32) and the rANS stream for the bytes after generation. The head CRC covers either
    /// representation as stored.
    ///
    /// Each segment row is written through [`Row::new`], the check [`Manifest::decode`] reads
    /// it through, in a store whose segments are at most `most` bytes: a row the open would
    /// refuse is [`StoreError::Row`] here, naming the segment, its row's byte and why, and no
    /// byte of the manifest is handed on.
    #[blaze::max_complexity(O(N))]
    pub(crate) fn encode(&self, most: u64) -> Result<Vec<u8>, StoreError> {
        let mut out = Vec::with_capacity_in(self.uncompressed_len()?, Global);
        self.encode_into(most, &mut out)?;
        Ok(out)
    }

    fn uncompressed_len(&self) -> Result<usize, StoreError> {
        let roots_bytes: usize = self
            .roots
            .iter()
            .map(|root| crate::round_up(51usize.saturating_add(root.name.len()), 8))
            .fold(0usize, usize::saturating_add);
        let exact_cap = MANIFEST_HEADER
            .saturating_add(SEGMENT_ROW.saturating_mul(self.segments.len()))
            .saturating_add(24usize.saturating_mul(self.retired.len()))
            .saturating_add(LEASE_ROW.saturating_mul(self.leases.len()))
            .saturating_add(32usize.saturating_mul(self.root_ghosts.len()))
            .saturating_add(roots_bytes);
        if u32::try_from(exact_cap).is_err() || isize::try_from(exact_cap).is_err() {
            return Err(StoreError::Manifest { generation: self.generation, what: "manifest exceeds slot length", at: 0 });
        }
        Ok(exact_cap)
    }

    /// All offsets, padding and compression are relative to this checkpoint, even inside a delta.
    fn encode_into(&self, most: u64, out: &mut Vec<u8>) -> Result<(), StoreError> {
        let start = out.len();
        let count = |len: usize, at: u64| match u32::try_from(len) {
            Ok(count) => Ok(count.to_le_bytes()),
            Err(_) => Err(StoreError::Manifest {
                generation: self.generation, what: "manifest row count exceeds u32", at,
            }),
        };
        let hdr = wire::<MANIFEST_HEADER>(&[
            &MANIFEST_MAGIC, &FORMAT.to_le_bytes(), &self.generation.to_le_bytes(),
            &count(self.segments.len(), 16)?, &count(self.retired.len(), 20)?, &count(self.roots.len(), 24)?,
            &count(self.leases.len(), 28)?, &count(self.root_ghosts.len(), 32)?,
        ]);
        out.extend_from_slice(&hdr);
        for (i, it) in self.segments.iter().enumerate() {
            let at = (MANIFEST_HEADER + SEGMENT_ROW * i).widen_to::<u64>();
            let row = Row::new(RowFields::of(it), self.generation, most).map_err(|why| StoreError::Row { generation: self.generation, segment: it.id, at, why })?;
            row.encode_into(out);
        }
        for it in &self.retired {
            let row = wire::<24>(&[
                &it.id.to_le_bytes(), &u32::from(it.log).to_le_bytes(),
                &LostMark::encode(it.lost).to_le_bytes(), &it.since_ns.to_le_bytes(),
            ]);
            out.extend_from_slice(&row);
        }
        for it in &self.leases {
            let row = wire::<LEASE_ROW>(&[
                &it.holder.to_le_bytes(), &it.since.to_le_bytes(), &it.opened_ns.to_le_bytes(),
                &it.expires_ns.to_le_bytes(), &it.boot.to_le_bytes(), &it.pid.to_le_bytes(),
            ]);
            out.extend_from_slice(&row);
        }
        for ghost in &self.root_ghosts {
            out.extend_from_slice(&ghost.0);
        }
        for root in &self.roots {
            let Ok(len) = u16::try_from(root.name.len()) else {
                return Err(StoreError::Manifest {
                    generation: self.generation, what: "a root name exceeds its u16 length", at: (out.len() - start).widen_to::<u64>() + 48,
                });
            };
            let head = wire::<51>(&[
                &root.key.0, &root.generation.to_le_bytes(), &root.expires_ns.to_le_bytes(),
                &len.to_le_bytes(), &[root.fifo.0],
            ]);
            out.extend_from_slice(&head);
            out.extend_from_slice(root.name.as_bytes());
            let pad = (8 - ((out.len() - start) & 7)) & 7;
            if pad > 0 {
                out.extend_from_slice(ZEROS.split_at(pad).0);
            }
        }
        let len = out.len() - start;
        if (MANIFEST_COMPRESS_MIN..=MANIFEST_COMPRESS_MAX).contains(&len) {
            let owner = Erased::new(Global);
            with (alloc = owner.handle()) {
                let compressed = match rans::encode(out.split_at(start + MANIFEST_PREFIX).1) {
                    Ok(bytes) => bytes,
                    Err(error) => return Err(StoreError::Manifest {
                        generation: self.generation, what: rans_why(error), at: MANIFEST_PREFIX.widen_to::<u64>(),
                    }),
                };
                if MANIFEST_COMPRESSED_HEADER + compressed.len() < len {
                    out.truncate(start + MANIFEST_PREFIX);
                    out.split_at_mut(start).1.split_at_mut(4).0.copy_from_slice(&COMPRESSED_MANIFEST_MAGIC);
                    out.extend_from_slice(&len.narrow_or_stop::<u32>().to_le_bytes());
                    out.extend_from_slice(&compressed);
                }
            }
        }
        Ok(())
    }

    /// A checkpoint is the base case of delta validation. Its own log must
    /// never reach the unlink queue, including when replaying a later tip.
    pub(crate) fn decode_checkpoint(bytes: &[u8], slot: Slot, most: u64) -> Result<Manifest, StoreError> {
        let manifest = Self::decode(bytes, most)?;
        if let Some(i) = manifest.retired.iter().position(|r| r.log && r.id == slot.log) {
            return Err(StoreError::Manifest {
                generation: manifest.generation, what: "the active manifest log is listed as retired",
                at: (MANIFEST_HEADER + SEGMENT_ROW * manifest.segments.len() + 24 * i).widen_to::<u64>(),
            });
        }
        Ok(manifest)
    }

    /// The manifest `bytes` hold, or why not: [`StoreError::Format`] for one of another format
    /// (format 2's, before retired rows were marked, is refused so, rule 26), a segment row
    /// [`Row::new`] refuses (segments at most `most` bytes) [`StoreError::Row`] naming the
    /// segment, the row's byte and why with its values, else [`StoreError::Manifest`] naming
    /// what is wrong and the byte it is at.
    pub(crate) fn decode(bytes: &[u8], most: u64) -> Result<Manifest, StoreError> {
        let manifest = Self::decode_rows(bytes, most)?;
        // A checkpoint inserts every row into an empty base. Delta additions
        // undergo the same uniqueness checks against survivors in validate_delta.
        let empty = Edits::<()>::new();
        let duplicate = |what, at: usize| StoreError::Manifest {
            generation: manifest.generation, what, at: at.widen_to::<u64>(),
        };
        if !empty.unique(&[], &manifest.segments, |s| s.id) {
            return Err(duplicate("duplicate segment identifier", 16));
        }
        if !empty.unique(&[], &manifest.retired, |r| (r.id, r.log)) {
            return Err(duplicate("duplicate retired file", 20));
        }
        if !empty.unique(&[], &manifest.roots, |r| r.name.as_str()) {
            return Err(duplicate("duplicate root name", 24));
        }
        Ok(manifest)
    }

    fn decode_rows(bytes: &[u8], most: u64) -> Result<Manifest, StoreError> {
        let generation = if bytes.len() >= MANIFEST_PREFIX { u64_at(bytes, 8) } else { 0 };
        let bad = |what: &'static str, at: usize| StoreError::Manifest { generation, what, at: at.widen_to::<u64>() };
        let short = || bad("it is cut short", bytes.len());
        if bytes.len() < MANIFEST_PREFIX {
            return Err(short());
        }
        let compressed = bytes.starts_with(&COMPRESSED_MANIFEST_MAGIC);
        if !compressed && !bytes.starts_with(&MANIFEST_MAGIC) {
            return Err(bad("it does not start with `BLPM` or `BLPC`: not a plain manifest", 0));
        }
        if u32_at(bytes, 4) != FORMAT {
            return Err(StoreError::Format { what: "a plain store's manifest", found: u32_at(bytes, 4), wanted: FORMAT });
        }
        let owner = Erased::new(Global);
        with (alloc = owner.handle()) {
            let mut decoded = CapVec::new();
            let bytes = if compressed {
                if bytes.len() < MANIFEST_COMPRESSED_HEADER {
                    return Err(short());
                }
                let len = u32_at(bytes, MANIFEST_PREFIX).widen_to::<usize>();
                if !(MANIFEST_COMPRESS_MIN..=MANIFEST_COMPRESS_MAX).contains(&len) || len <= bytes.len() {
                    return Err(bad("the decoded manifest length is outside the compressed format's bounds", MANIFEST_PREFIX));
                }
                decoded.try_reserve_exact(len).map_err(|failure| match failure {
                    AllocFailure::CapacityOverflow { .. } => bad("decoded manifest buffer capacity overflow", MANIFEST_PREFIX),
                    AllocFailure::Refused { .. } => bad("could not allocate the decoded manifest buffer", MANIFEST_PREFIX),
                })?;
                decoded.extend_from_slice(bytes.get(..MANIFEST_PREFIX).ok_or_else(short)?);
                decoded.resize(len, 0);
                rans::decode(bytes.get(MANIFEST_COMPRESSED_HEADER..).ok_or_else(short)?, decoded.get_mut(MANIFEST_PREFIX..).ok_or_else(short)?)
                    .map_err(|error| bad(rans_why(error), MANIFEST_COMPRESSED_HEADER))?;
                decoded.as_slice()
            } else {
                bytes
            };
            if bytes.len() < MANIFEST_HEADER {
                return Err(short());
            }
            let [s, r, t, l, g] = [16, 20, 24, 28, 32].map(|at| u32_at(bytes, at).widen_to::<usize>());
            if u32_at(bytes, 36) != 0 {
                return Err(bad("the manifest has non-zero reserved bits", 36));
            }
            let rows = MANIFEST_HEADER.saturating_add(SEGMENT_ROW.saturating_mul(s)).saturating_add(24usize.saturating_mul(r));
            let ghost_at = rows.saturating_add(LEASE_ROW.saturating_mul(l));
            let fixed = ghost_at.saturating_add(32usize.saturating_mul(g));
            // Even a root with an empty name occupies 56 bytes with padding.
            if bytes.len() < fixed || t > (bytes.len() - fixed) / 56 {
                return Err(short());
            }
            let mut manifest = Manifest { generation, segments: Vec::with_capacity_in(s, Global), ..Manifest::default() };
            let mut local: Map<u64, (), BuildKeyHasher, Global> = Map::new(MapOpts {
                hasher: BuildKeyHasher::default(),
                alloc: Global,
                capacity: (r > 0).then_some(s),
            });
            for i in 0..s {
                let at = MANIFEST_HEADER + SEGMENT_ROW * i;
                let fields = RowFields::read(bytes, at);
                let segment = segment_id(&fields.digest);
                let row = Row::new(fields, generation, most).map_err(|why| StoreError::Row { generation, segment, at: at.widen_to::<u64>(), why })?;
                let seg = row.segment();
                if r > 0 && seg.local {
                    local.insert(seg.id, ());
                }
                manifest.push_segment(seg);
            }
            let mut retired = Vec::with_capacity_in(r, Global);
            for i in 0..r {
                let at = MANIFEST_HEADER + SEGMENT_ROW * s + 24 * i;
                let log = match u32_at(bytes, at + 8) {
                    0 => false,
                    1 => true,
                    _ => return Err(bad("a retired row is neither a segment (0) nor a log (1)", at + 8)),
                };
                let lost = LostMark::decode(u32_at(bytes, at + 12)).map_err(|what| bad(what, at + 12))?;
                if log && lost.is_some() {
                    return Err(bad("a retired log is marked lost: only a segment is", at + 12));
                }
                let id = u64_at(bytes, at);
                if !log && local.contains_key(&id) {
                    return Err(bad("a live local segment is also listed as retired", at));
                }
                retired.push(Retired { id, log, since_ns: u64_at(bytes, at + 16), lost });
            }
            let mut leases = Vec::with_capacity_in(l, Global);
            let mut lease_holders: Map<u64, (), BuildKeyHasher, Global> = Map::new(MapOpts {
                hasher: BuildKeyHasher::default(),
                alloc: Global,
                capacity: if l > 1 { Some(l) } else { None },
            });
            for i in 0..l {
                let at = rows + LEASE_ROW * i;
                if u32_at(bytes, at + 44) != 0 {
                    return Err(bad("a lease row has non-zero reserved bits", at + 44));
                }
                let it = Lease {
                    holder: u64_at(bytes, at),
                    since: u64_at(bytes, at + 8),
                    opened_ns: u64_at(bytes, at + 16),
                    expires_ns: u64_at(bytes, at + 24),
                    boot: u64_at(bytes, at + 32),
                    pid: u32_at(bytes, at + 40),
                };
                if it.since > generation || (l > 1 && lease_holders.insert(it.holder, ()).is_some()) {
                    return Err(bad("a lease row is not one a flip writes (its generation newer than the manifest's, or a second lease of one holder)", at));
                }
                leases.push(it);
            }
            let mut roots = Vec::with_capacity_in(t, Global);
            let mut at = fixed;
            for _ in 0..t {
                if bytes.len() < at + 51 {
                    return Err(short());
                }
                let key = id_at(bytes, at);
                let generation = u64_at(bytes, at + 32);
                if generation > manifest.generation {
                    return Err(bad("a root is newer than its manifest", at + 32));
                }
                let expires_ns = u64_at(bytes, at + 40);
                let len = usize::from(u16::from_le_bytes(field(bytes, at + 48)));
                let fifo = RootFifo(*bytes.get(at + 50).ok_or_else(short)?);
                if fifo.0 > 7 {
                    return Err(bad("a root's FIFO state has non-zero reserved bits", at + 50));
                }
                let Some(name) = bytes.get(at + 51..at + 51 + len) else { return Err(short()) };
                let name = core::str::from_utf8(name).map_err(|error| bad("a root's name is not UTF-8", at + 51 + error.valid_up_to()))?.to_owned();
                roots.push(Root { name, key, generation, expires_ns, fifo });
                let end = at + 51 + len;
                at = crate::round_up(end, 8);
                let Some(padding) = bytes.get(end..at) else { return Err(short()) };
                if padding.iter().any(|&byte| byte != 0) {
                    return Err(bad("a root has non-zero padding", end));
                }
            }
            if at != bytes.len() {
                return Err(bad("its fields end before its last byte", at));
            }
            manifest.roots = roots;
            manifest.root_ghosts = (0..g).map(|i| id_at(bytes, ghost_at + i * 32)).collect();
            manifest.leases = leases;
            manifest.retired = retired;
            Ok(manifest)
        }
    }

    /// The bytes its segments hold.
    pub(crate) fn bytes(&self) -> u64 {
        self.segments.iter().map(Segment::file_len).sum()
    }
}

/// Every link is local to a single log. A checkpoint has depth zero.
pub(crate) const DELTA_CHAIN_MAX: u16 = 64;
pub(crate) const DELTA_MAGIC: [u8; 4] = *b"BLPD";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Chain {
    pub checkpoint: Slot,
    pub chain_len: u16,
}

/// Positions preserve FIFO and segment precedence. A removal names the old row
/// (including its index, since ghosts may repeat). Insertions name final indices.
/// An update is a removal and insertion, which can also move the row.
pub(crate) struct Edits<K> {
    pub removed: Vec<(usize, K)>,
    pub inserted: Vec<usize>,
}

fn take<const N: usize>(input: &mut &[u8]) -> Option<[u8; N]> {
    let (head, tail) = crate::split_prefix::<N>(input)?;
    *input = tail;
    Some(*head)
}

impl<K: Eq> Edits<K> {
    fn new() -> Self {
        Self { removed: Vec::new_in(Global), inserted: Vec::new_in(Global) }
    }

    /// Skip equal rows, even when earlier removals shift their indices. Only
    /// changed rows are cloned. The common append has no sorting or scratch.
    pub(crate) fn between<'a, T: Clone + Eq, Q: Ord>(
        before: &'a [T], after: &'a [T], added: &mut Vec<T>,
        key: impl Fn(&'a T) -> Q, owned: impl Fn(&T) -> K,
    ) -> Self {
        let mut edits = Self::new();
        let prefix = before.iter().zip(after).take_while(|(a, b)| a == b).count();
        let old = before.split_at(prefix).1;
        let new = after.split_at(prefix).1;
        let suffix = old.iter().rev().zip(new.iter().rev()).take_while(|(a, b)| a == b).count();
        let old = old.split_at(old.len() - suffix).0;
        let new = new.split_at(new.len() - suffix).0;
        let owner = Erased::new(Global);
        with (alloc = owner.handle()) {
            let mut order = CapVec::new();
            if !new.is_empty() {
                order.extend_from_iter(old.iter().enumerate().map(|(i, it)| (key(it), i)));
                order.sort_unstable();
            }
            let mut cursor = 0;
            for (i, row) in new.iter().enumerate() {
                let wanted = (key(row), cursor);
                let pos = order.partition_point(|item| item < &wanted);
                if let Some(j) = order.get(pos).map(|pair| pair.1).filter(|&j| old.get(j) == Some(row)) {
                    for (offset, removed) in old.iter().skip(cursor).take(j - cursor).enumerate() {
                        edits.removed.push((prefix + cursor + offset, owned(removed)));
                    }
                    cursor = j + 1;
                } else {
                    edits.inserted.push(prefix + i);
                    added.push(row.clone());
                }
            }
            for (i, row) in old.iter().enumerate().skip(cursor) {
                edits.removed.push((prefix + i, owned(row)));
            }
            edits
        }
    }

    fn valid<T>(&self, base: &[T], added: &[T], matches: impl Fn(&T, &K) -> bool) -> bool {
        self.inserted.len() == added.len()
            && self.removed.windows(2).all(|pair| matches!(pair, [a, b] if a.0 < b.0))
            && self.removed.iter().all(|(i, key)| base.get(*i).is_some_and(|row| matches(row, key)))
            && self.inserted.windows(2).all(|pair| matches!(pair, [a, b] if a < b || *b == APPEND))
            && self.inserted.iter().enumerate().all(|(n, &i)| i == APPEND || i <= base.len() - self.removed.len() + n)
    }

    /// A positional edit may replace a key, but never leave two rows for it.
    /// Ghosts alone can repeat. Check removals before using their indices.
    fn unique<'a, T, Q: Ord>(&self, base: &'a [T], added: &'a [T], key: impl Fn(&'a T) -> Q) -> bool {
        if added.is_empty() {
            return true;
        }
        if let [row] = added {
            let wanted = key(row);
            return base.iter().enumerate().all(|(i, old)| {
                key(old) != wanted || self.removed.binary_search_by_key(&i, |(at, _)| *at).is_ok()
            });
        }
        let owner = Erased::new(Global);
        with (alloc = owner.handle()) {
            let mut keys = CapVec::with_capacity(added.len());
            keys.extend_from_iter(added.iter().map(&key));
            keys.sort_unstable();
            keys.windows(2).all(|pair| matches!(pair, [a, b] if a != b))
                && base.iter().enumerate().all(|(i, old)| {
                    keys.binary_search(&key(old)).is_err() || self.removed.binary_search_by_key(&i, |(at, _)| *at).is_ok()
                })
        }
    }

    fn apply<T>(self, base: &mut Vec<T>, added: Vec<T>) {
        if self.removed.len() == added.len()
            && self.removed.iter().zip(&self.inserted).all(|((old, _), new)| old == new)
        {
            for (i, row) in self.inserted.into_iter().zip(added) {
                if let Some(dst) = base.get_mut(i) {
                    *dst = row;
                }
            }
        } else if self.inserted.first().map_or(true, |&i| i >= base.len() - self.removed.len()) {
            // Retiring rows, dropping expired roots, and renewing a lease all
            // keep the order of survivors and append any new rows at the end.
            if !self.removed.is_empty() {
                let mut removed = self.removed.into_iter().peekable();
                let mut index = 0;
                base.retain(|_| {
                    let keep = removed.next_if(|(i, _)| *i == index).is_none();
                    index += 1;
                    keep
                });
            }
            base.extend(added);
        } else {
            let mut merged = Vec::with_capacity_in(base.len() - self.removed.len() + added.len(), Global);
            let mut removed = self.removed.into_iter().peekable();
            let mut inserted = self.inserted.into_iter().zip(added).peekable();
            for (i, row) in base.drain(..).enumerate() {
                if removed.next_if(|(index, _)| *index == i).is_some() {
                    continue;
                }
                while let Some((_, add)) = inserted.next_if(|(index, _)| *index == merged.len()) {
                    merged.push(add);
                }
                merged.push(row);
            }
            merged.extend(inserted.map(|(_, row)| row));
            *base = merged;
        }
    }

    fn encoded_len(&self, key_len: impl Fn(&K) -> usize) -> usize {
        self.removed.iter().fold(4usize.saturating_add(4usize.saturating_mul(self.inserted.len())),
            |len, (_, key)| len.saturating_add(4).saturating_add(key_len(key)))
    }

    fn encode(&self, out: &mut Vec<u8>, put: impl Fn(&mut Vec<u8>, &K)) {
        out.extend_from_slice(&self.removed.len().narrow_or_stop::<u32>().to_le_bytes());
        for (i, key) in &self.removed {
            out.extend_from_slice(&i.narrow_or_stop::<u32>().to_le_bytes());
            put(out, key);
        }
        for i in &self.inserted {
            out.extend_from_slice(&i.narrow_or_stop::<u32>().to_le_bytes());
        }
    }

    fn decode(bytes: &mut &[u8], count: usize, mut get: impl FnMut(&mut &[u8]) -> Option<K>) -> Option<Self> {
        let mut edits = Self::new();
        for _ in 0..u32::from_le_bytes(take(bytes)?) {
            let index = u32::from_le_bytes(take(bytes)?).widen_to::<usize>();
            edits.removed.push((index, get(bytes)?));
        }
        for _ in 0..count {
            edits.inserted.push(u32::from_le_bytes(take(bytes)?).widen_to::<usize>());
        }
        Some(edits)
    }
}

pub(crate) const APPEND: usize = Cast::<u32, usize>::widen(u32::MAX);
const DELTA_HEADER: usize = 60;

/// The set rows use exactly the checkpoint row codec (including Row::new).
/// Unchanged rows participate in key checks but never compression or serialization.
pub(crate) struct ManifestDelta {
    pub prev: Slot,
    pub chain: Chain,
    pub added: Manifest,
    pub segments: Edits<u64>,
    pub roots: Edits<String>,
    pub leases: Edits<u64>,
    pub retired: Edits<(u64, bool)>,
    pub ghosts: Edits<ContentId>,
}

impl ManifestDelta {
    /// Removal indices address the intact base, before any row shifts.
    fn update_segment_hash(&self, base: &[Segment], hash: &mut crate::lthash::LtHash) {
        for &(at, _) in &self.segments.removed {
            if let Some(segment) = base.get(at) {
                hash.remove(&segment.digest.0);
            }
        }
        for row in &self.added.segments {
            hash.add(&row.digest.0);
        }
    }

    pub(crate) fn new(prev: Slot, chain: Chain) -> Self {
        Self {
            prev,
            chain: Chain { checkpoint: chain.checkpoint, chain_len: chain.chain_len + 1 },
            added: Manifest { generation: prev.generation + 1, ..Manifest::default() },
            segments: Edits::new(),
            roots: Edits::new(),
            leases: Edits::new(),
            retired: Edits::new(),
            ghosts: Edits::new(),
        }
    }

    pub(crate) fn push_segment(&mut self, seg: Segment) {
        self.segments.inserted.push(APPEND);
        self.added.push_segment(seg);
    }

    pub(crate) fn between(base: &Manifest, next: &Manifest, prev: Slot, chain: Chain) -> Self {
        let mut d = Self::new(prev, chain);
        d.segments = Edits::between(&base.segments, &next.segments, &mut d.added.segments, |s| s.id, |s| s.id);
        d.roots = Edits::between(&base.roots, &next.roots, &mut d.added.roots, |r| r.name.as_str(), |r| r.name.clone());
        d.leases = Edits::between(&base.leases, &next.leases, &mut d.added.leases, |l| l.holder, |l| l.holder);
        d.retired = Edits::between(&base.retired, &next.retired, &mut d.added.retired, |r| (r.id, r.log), |r| (r.id, r.log));
        d.ghosts = Edits::between(&base.root_ghosts, &next.root_ghosts, &mut d.added.root_ghosts, |g| *g, |g| *g);
        d
    }

    /// BLPD, generation, base generation, checkpoint and previous (offset,
    /// length, CRC), depth, reserved u16, length of the dirty row block.
    /// After the block, each table has a u32 removal count, indexed removal
    /// keys, then one u32 destination per added row. All integers little-endian.
    pub(crate) fn encode(&self, most: u64) -> Result<Vec<u8>, StoreError> {
        let capacity = DELTA_HEADER.saturating_add(self.added.uncompressed_len()?)
            .saturating_add(self.segments.encoded_len(|_| 8))
            .saturating_add(self.roots.encoded_len(|name| 2 + name.len()))
            .saturating_add(self.leases.encoded_len(|_| 8))
            .saturating_add(self.retired.encoded_len(|_| 9))
            .saturating_add(self.ghosts.encoded_len(|_| 32));
        if u32::try_from(capacity).is_err() || isize::try_from(capacity).is_err() {
            return Err(StoreError::Manifest { generation: self.added.generation, what: "delta exceeds slot length", at: 0 });
        }
        let mut bytes = Vec::with_capacity_in(capacity, Global);
        bytes.extend_from_slice(&DELTA_MAGIC);
        bytes.extend_from_slice(&self.added.generation.to_le_bytes());
        bytes.extend_from_slice(&self.prev.generation.to_le_bytes());
        for slot in [self.chain.checkpoint, self.prev] {
            bytes.extend_from_slice(&slot.manifest_at.to_le_bytes());
            bytes.extend_from_slice(&slot.manifest_len.to_le_bytes());
            bytes.extend_from_slice(&slot.manifest_crc.to_le_bytes());
        }
        bytes.extend_from_slice(&self.chain.chain_len.to_le_bytes());
        bytes.extend_from_slice(&[0, 0]);
        let len_at = bytes.len();
        bytes.extend_from_slice(&[0; 4]);
        debug_assert_eq!(bytes.len(), DELTA_HEADER);
        self.added.encode_into(most, &mut bytes)?;
        let rows_len = (bytes.len() - DELTA_HEADER).narrow_or_stop::<u32>();
        bytes.get_mut(len_at..DELTA_HEADER).ok_or(StoreError::Manifest {
            generation: self.added.generation, what: "missing delta length field", at: len_at.widen_to::<u64>(),
        })?.copy_from_slice(&rows_len.to_le_bytes());
        let number = |out: &mut Vec<u8>, id: &u64| out.extend_from_slice(&id.to_le_bytes());
        self.segments.encode(&mut bytes, number);
        self.roots.encode(&mut bytes, |out, name| {
            out.extend_from_slice(&name.len().narrow_or_stop::<u16>().to_le_bytes());
            out.extend_from_slice(name.as_bytes());
        });
        self.leases.encode(&mut bytes, number);
        self.retired.encode(&mut bytes, |out, (id, log)| {
            number(out, id);
            out.push(u8::from(*log));
        });
        self.ghosts.encode(&mut bytes, |out, digest| out.extend_from_slice(&digest.0));
        Ok(bytes)
    }

    pub(crate) fn decode(bytes: &[u8], slot: Slot, most: u64) -> Result<Self, StoreError> {
        let generation = slot.generation;
        let bad = StoreError::Manifest { generation, what: "invalid delta manifest header or link", at: 0 };
        if bytes.len() < DELTA_HEADER || bytes.len() != slot.manifest_len.widen_to::<usize>()
            || !bytes.starts_with(&DELTA_MAGIC) || u64_at(bytes, 4) != generation
            || u64_at(bytes, 12).checked_add(1) != Some(generation)
            || bytes.get(54..56) != Some([0, 0].as_slice())
        {
            return Err(bad);
        }
        let chain_len = u16::from_le_bytes(field(bytes, 52));
        if !(1..=DELTA_CHAIN_MAX).contains(&chain_len) || generation <= u64::from(chain_len) {
            return Err(bad);
        }
        let link = |at: usize, generation| Slot {
            generation, log: slot.log, manifest_at: u64_at(bytes, at),
            manifest_len: u32_at(bytes, at + 8), manifest_crc: u32_at(bytes, at + 12),
        };
        let checkpoint = link(20, generation - u64::from(chain_len));
        let prev = link(36, generation - 1);
        if !slot.valid_range() || !prev.valid_range() || !checkpoint.valid_range() || prev.log_end() != slot.manifest_at
            || (chain_len == 1 && prev != checkpoint)
            || (chain_len == 2 && checkpoint.log_end() != prev.manifest_at)
            || (chain_len > 2 && checkpoint.log_end() >= prev.manifest_at)
        {
            return Err(bad);
        }
        let body = bytes.split_at(DELTA_HEADER).1;
        let len = u32_at(bytes, 56).widen_to::<usize>();
        let Some(rows) = body.get(..len) else { return Err(bad) };
        let mut rest = body.split_at(len).1;
        let added = Manifest::decode_rows(rows, most)?;
        if added.generation != generation {
            return Err(bad);
        }
        let read = || StoreError::Manifest { generation, what: "invalid delta manifest edits", at: (DELTA_HEADER + rows.len()).widen_to::<u64>() };
        let number = |input: &mut &[u8]| Some(u64::from_le_bytes(take(input)?));
        let segments = Edits::decode(&mut rest, added.segments.len(), number).ok_or_else(read)?;
        let mut invalid_name = None;
        let roots = Edits::decode(&mut rest, added.roots.len(), |input| {
            let len = usize::from(u16::from_le_bytes(take(input)?));
            let (name, tail) = (input.get(..len)?, input.get(len..)?);
            let name = match core::str::from_utf8(name) {
                Ok(name) => name.to_owned(),
                Err(error) => {
                    let at = bytes.len() - input.len() + error.valid_up_to();
                    invalid_name = Some(StoreError::Manifest {
                        generation, what: "a removed root's name is not UTF-8", at: at.widen_to::<u64>(),
                    });
                    return None;
                }
            };
            *input = tail;
            Some(name)
        }).ok_or_else(|| invalid_name.unwrap_or_else(read))?;
        let leases = Edits::decode(&mut rest, added.leases.len(), number).ok_or_else(read)?;
        let retired = Edits::decode(&mut rest, added.retired.len(), |input| {
            let id = number(input)?;
            let [flag] = take::<1>(input)?;
            let log = match flag {
                0 => false,
                1 => true,
                _ => return None,
            };
            Some((id, log))
        }).ok_or_else(read)?;
        let ghosts = Edits::decode(&mut rest, added.root_ghosts.len(), |input| {
            Some(ContentId(take(input)?))
        }).ok_or_else(read)?;
        if !rest.is_empty() {
            return Err(read());
        }
        Ok(Self { prev, chain: Chain { checkpoint, chain_len }, added, segments, roots, leases, retired, ghosts })
    }
}

impl Manifest {
    /// A remote-only published row may still have a retired local file.
    /// Re-adopting it must cancel that retirement before the next scan.
    fn local_files_disjoint(&self, delta: &ManifestDelta) -> bool {
        let owner = Erased::new(Global);
        with (alloc = owner.handle()) {
            let mut local = CapVec::new();
            let mut retiring = CapVec::new();
            local.extend_from_iter(delta.added.segments.iter().filter(|s| s.local).map(|s| s.id));
            retiring.extend_from_iter(delta.added.retired.iter().filter(|r| !r.log).map(|r| r.id));
            local.sort_unstable();
            retiring.sort_unstable();
            (local.is_empty() || self.retired.iter().enumerate().all(|(i, r)| {
                r.log || local.binary_search(&r.id).is_err()
                    || delta.retired.removed.binary_search_by_key(&i, |(at, _)| *at).is_ok()
            })) && (retiring.is_empty() || (
                local.iter().all(|id| retiring.binary_search(id).is_err())
                && self.segments.iter().enumerate().all(|(i, s)| {
                    !s.local || retiring.binary_search(&s.id).is_err()
                        || delta.segments.removed.binary_search_by_key(&i, |(at, _)| *at).is_ok()
                })
            ))
        }
    }

    /// Preflight all removals and positions before changing the live manifest.
    /// Decoded rows have also passed the store-specific cap in Manifest::decode.
    pub(crate) fn validate_delta(&self, delta: &ManifestDelta) -> Result<(), StoreError> {
        let ManifestDelta { prev, chain, added, segments, roots, leases, retired, ghosts } = delta;
        let generation = added.generation;
        if self.generation != prev.generation || self.generation.checked_add(1) != Some(generation)
            || !(1..=DELTA_CHAIN_MAX).contains(&chain.chain_len)
            || chain.checkpoint.generation.checked_add(u64::from(chain.chain_len)) != Some(generation)
            || chain.checkpoint.log != prev.log || (chain.chain_len == 1 && chain.checkpoint != *prev)
            || !segments.valid(&self.segments, &added.segments, |row, id| row.id == *id)
            || !roots.valid(&self.roots, &added.roots, |row, name| row.name == *name)
            || !leases.valid(&self.leases, &added.leases, |row, holder| row.holder == *holder)
            || !retired.valid(&self.retired, &added.retired, |row, key| (row.id, row.log) == *key)
            || !ghosts.valid(&self.root_ghosts, &added.root_ghosts, |row, key| row == key)
            || !segments.unique(&self.segments, &added.segments, |s| s.id)
            || !roots.unique(&self.roots, &added.roots, |r| r.name.as_str())
            || !leases.unique(&self.leases, &added.leases, |l| l.holder)
            || !retired.unique(&self.retired, &added.retired, |r| (r.id, r.log))
            || added.leases.iter().any(|l| l.since > generation)
            || added.retired.iter().any(|r| r.log && (r.lost.is_some() || r.id == prev.log))
            || !self.local_files_disjoint(delta)
            || added.roots.iter().any(|r| r.generation > generation || r.name.len() > usize::from(u16::MAX) || r.fifo.bits() > 7)
        {
            return Err(StoreError::Manifest { generation, what: "delta edits do not match their base", at: 0 });
        }
        for (i, seg) in added.segments.iter().enumerate() {
            let row = Row::new(RowFields::of(seg), generation, SEGMENT_MOST)
                .map_err(|why| StoreError::Row { generation, segment: seg.id, at: (i * SEGMENT_ROW).widen_to::<u64>(), why })?;
            if row.segment().id != seg.id {
                return Err(StoreError::Manifest { generation, what: "segment id differs from its digest", at: 0 });
            }
        }
        Ok(())
    }

    /// Bind a directory to the pending, validated delta without cloning its base.
    pub(crate) fn delta_segment_checksum(&self, delta: &ManifestDelta) -> [u8; 32] {
        let mut hash = self.segment_hash.clone();
        delta.update_segment_hash(&self.segments, &mut hash);
        hash.checksum()
    }

    pub(crate) fn apply_delta(&mut self, delta: ManifestDelta) -> Result<(), StoreError> {
        self.validate_delta(&delta)?;
        delta.update_segment_hash(&self.segments, &mut self.segment_hash);
        let ManifestDelta { added, segments, roots, leases, retired, ghosts, .. } = delta;
        segments.apply(&mut self.segments, added.segments);
        roots.apply(&mut self.roots, added.roots);
        leases.apply(&mut self.leases, added.leases);
        retired.apply(&mut self.retired, added.retired);
        ghosts.apply(&mut self.root_ghosts, added.root_ghosts);
        self.generation = added.generation;
        Ok(())
    }
}

fn rans_why(error: rans::Error) -> &'static str {
    match error {
        rans::Error::Allocation(AllocFailure::CapacityOverflow { .. }) => "manifest compression buffer capacity overflow",
        rans::Error::Allocation(AllocFailure::Refused { .. }) => "could not allocate the manifest compression buffer",
        rans::Error::Narrow(_) => "manifest rANS number exceeds its wire width",
        rans::Error::Model => "the manifest's rANS frequency table is invalid",
        rans::Error::State => "the manifest's rANS state is invalid",
        rans::Error::Length => "the manifest's rANS stream has the wrong length",
    }
}

/// One index entry, [`ENTRY`] bytes: the key (0..32), the place (32..40, a u64: the payload's
/// offset in units of [`ALIGN`] in bits 0..40, the [`Tag`] in bits 40..56, zero in 56..64; so
/// the tag is the u16 little-endian at bytes 37..39), the payload's length (40..44) and its
/// CRC-32C ([`record_crc`], 44..48).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Entry {
    pub key: ContentId,
    pub tag: Tag,
    /// Of its segment; a multiple of [`ALIGN`].
    pub at: u64,
    pub len: u32,
    pub crc: u32,
}

impl Entry {
    /// An unrepresentable offset sets the reserved bits so decoding rejects the entry.
    pub fn encode_array(&self) -> [u8; ENTRY] {
        let place = if self.at % ALIGN == 0 && self.at < OFFSET_MOST {
            (self.at / ALIGN) | (u64::from(self.tag.0) << 40)
        } else {
            u64::MAX
        };
        wire(&[&self.key.0, &place.to_le_bytes(), &self.len.to_le_bytes(), &self.crc.to_le_bytes()])
    }

    pub fn encode_into<A: core::alloc::Allocator>(&self, out: &mut Vec<u8, A>) {
        out.extend_from_slice(&self.encode_array());
    }

    /// The entry at `bytes[..ENTRY]`, its reserved bits checked (bits 56..64 of its place): what
    /// [`check_segment`] and a ranged probe of an unchecked index use. Why not, naming the rule.
    pub fn decode(bytes: &[u8]) -> Result<Entry, &'static str> {
        if bytes.len() < ENTRY {
            return Err("an entry is shorter than 48 bytes");
        }
        let place = u64_at(bytes, 32);
        if place >> 56 != 0 {
            return Err("an entry's place has bits 56..64 set, which no entry of format 2 or 3 sets");
        }
        Ok(Entry::read(bytes))
    }

    /// The entry at `bytes[..ENTRY]` of a proved segment: nothing checked (its segment's one
    /// check covered it, decision 18).
    pub(crate) fn read(bytes: &[u8]) -> Entry {
        let place = u64_at(bytes, 32);
        Entry {
            key: id_at(bytes, 0),
            tag: Tag(u16::from_le_bytes(field(bytes, 37))),
            at: (place & ((1 << 40) - 1)) * ALIGN,
            len: u32_at(bytes, 40),
            crc: u32_at(bytes, 44),
        }
    }

    /// Whether `other` is the same record: what two entries of one key must be.
    pub(crate) fn same_record(&self, other: &Entry) -> bool {
        self.tag == other.tag && self.len == other.len && self.crc == other.crc
    }
}

pub(crate) fn key_at(run: &[u8], i: usize) -> ContentId {
    id_at(run, i * ENTRY)
}

/// The position of `key` in `run`, entries sorted by key: `blaze_format::rows`' lookup, the one
/// home for rows sorted by a digest. Keys are hashes, spread evenly, so it interpolates on their
/// first eight bytes, each guess between the least and most prefix its probes have bounded the
/// range by, then bisects: the probes land on the first guess's page and the key's, where
/// bisection alone takes some twenty over a run of millions, and a run whose keys are not even
/// still costs at most `rows::most_probes(n)`, a binary search's plus `rows::INTERPOLATIONS`.
///
/// No entry is read but the probes (store-next.md): the first guess interpolates over the whole
/// key space (`0`, `u64::MAX`), so a lookup in a cold run reads the pages its probes land on and
/// not the run's first and last (two pages a segment, before).
pub(crate) fn find(run: &[u8], key: &ContentId) -> Option<usize> {
    let Ok(at) = rows::find_row(run, ENTRY, 0, &key.0) else { return None };
    Some(at)
}

/// [`find`] over `n` entries whose `i`th key `key_of` reads: the entries a lookup touches are
/// the `i` it asks for, which a test counts as pages.
#[cfg(test)]
pub(crate) fn find_by<'a>(n: usize, key: &ContentId, key_of: impl FnMut(usize) -> &'a [u8]) -> Option<usize> {
    // `Err` is where the key would go (a binary search's insertion point), not an error.
    let Ok(at) = rows::seek_from(0, n, 0, &key.0, key_of) else { return None };
    Some(at)
}

/// The positions of `keys` in a run of `n` entries whose `i`th key `key_of` reads, in the
/// order `keys` were given: what [`find`] answers for each, found in one pass. The keys are
/// sorted as the run is, and each is sought from where the one before it ended, never before:
/// the run's pages are touched in ascending order, a page the keys share probed once for all of
/// them, where one lookup a key starts each from the whole run (store-next.md, "Batches").
/// Public for the shared cache's reader (blaze-remote's `read`), which seeks a fetched index
/// page of another stride with it (remote-read.md): one interpolation, one home. The order its
/// keys are sought in and its answers are in `alloc`, the caller's.
pub fn find_many<'a, A: core::alloc::Allocator + Clone>(n: usize, keys: &[ContentId], mut key_of: impl FnMut(usize) -> &'a [u8], alloc: A) -> Vec<Option<usize>, A> {
    let mut found: Vec<Option<usize>, A> = Vec::with_capacity_in(keys.len(), alloc.clone());
    found.resize(keys.len(), None);
    let owner = Erased::new(alloc);
    with (alloc = owner.handle()) {
        let mut order = CapVec::with_capacity(keys.len());
        order.extend_from_iter(keys.iter().zip(found.iter_mut()));
        order.sort_unstable_by(|a, b| a.0.cmp(b.0));
        // Each key sought from where the one before it ended: every entry before has a key below.
        let mut seeker = rows::Seeker::new();
        let mut last: Option<(&ContentId, Option<usize>)> = None;
        for (key, dst) in order.iter_mut() {
            let key = *key;
            if let Some((_, answer)) = last.filter(|(before, _)| *before == key) {
                **dst = answer;
                continue;
            }
            // `Err` is where the key would go (a binary search's insertion point), not an error.
            let answer = if let Ok(at) = seeker.seek(n, &key.0, &mut key_of) { Some(at) } else { None };
            **dst = answer;
            last = Some((key, answer));
        }
    }
    found
}

/// `entries` as one sorted run, each key once. Two entries of one key that are not one record
/// (two values under one key, rule 21) stop it with [`StoreError::TwoValues`], naming the key
/// and the later record's tag. The run is the process heap: it is moved whole into the
/// segment's write (blaze-core's effect owns it); `entries` may be in any allocator.
pub(crate) fn sorted_run(entries: &mut [Entry]) -> Result<Vec<u8>, StoreError> {
    entries.sort_unstable_by(|a, b| a.key.cmp(&b.key));
    let mut out = Vec::with_capacity_in(entries.len() * ENTRY, Global);
    let mut last: Option<Entry> = None;
    for &entry in entries.iter() {
        match last {
            Some(kept) if kept.key == entry.key => {
                if !kept.same_record(&entry) {
                    // Only the two index entries are at hand: lengths and kinds, no bytes. Both
                    // are committed records (compaction's input; a commit's layout refused
                    // its own two values before it runs this).
                    return Err(StoreError::TwoValues(TwoValues {
                        key: entry.key,
                        tag: entry.tag,
                        len: Some(u64::from(entry.len)),
                        held_tag: kept.tag,
                        held_len: u64::from(kept.len),
                        held: Holder::Committed,
                        differs_at: None,
                    }));
                }
            }
            None | Some(_) => {
                entry.encode_into(&mut out);
                last = Some(entry);
            }
        }
    }
    Ok(out)
}

#[cfg(test)]
mod par_tests {
    use super::{
        ALIGN, APPEND, COMPRESSED_MANIFEST_MAGIC, CapVec, Chain, ContentId, DELTA_CHAIN_MAX,
        DELTA_HEADER, ENTRY, Entry, Erased, FOOTER, FORMAT, Global, HEADER, HEAD_LEN, Int, Lease,
        LostKind, LostMark, MANIFEST_COMPRESSED_HEADER, MANIFEST_COMPRESS_MIN, MANIFEST_HEADER,
        MANIFEST_PREFIX, Manifest, ManifestDelta, NEVER, Namespace, PAR_HASH_THRESHOLD, PROBE_WINDOW,
        Par, PlaceName, RecordRef, Retired, Root, RootFifo, Row, RowFields, RowRefused, SEGMENT_FORMAT,
        SEGMENT_MOST, SEGMENT_ROW, SLOT, SLOT_AT, Sealed, Segment, SegmentId, Slot, SlotRead,
        StoreError, Tag, Temperature, ZEROS, aligned, check_segment, check_segment_par, crc32c,
        find_ranged, hash_prefix_par, record_crc, seal_entries, seal_entries_par, seal_into,
        seal_parts, seal_parts_par, seal_segment, segment_digest, shape, slot_in, u32_at,
    };
    use crate::{must_err, must_ok, must_some};
    use crate::plain::{par::{Serial, ShuffledPar}, test_root};

    fn delta_slot(generation: u64, manifest_at: u64, bytes: &[u8]) -> Slot {
        Slot {
            generation, log: 17, manifest_at,
            manifest_len: bytes.len().narrow_or_stop::<u32>(),
            manifest_crc: crc32c::crc32c(bytes),
        }
    }

    fn delta_segment(seed: u8) -> Segment {
        let fields = RowFields {
            digest: ContentId([seed; 32]), len: (HEADER + FOOTER).widen_to::<u64>(),
            index_at: HEADER.widen_to::<u64>(), count: 0, flags: 1, namespace: Namespace::LOCAL,
            generation: 1, boot: 2, touched: 0,
        };
        must_ok(Row::new(fields, 1, SEGMENT_MOST), "segment row").segment()
    }

    #[test]
    fn partial_magic_is_torn_even_in_a_short_head() {
        for (prefix, expected) in [
            (&b"BL\0\0"[..], SlotRead::Torn),
            (&b"BL\0"[..], SlotRead::Torn),
            (&b"BLX"[..], SlotRead::Foreign),
            (&b"BL\0H"[..], SlotRead::Foreign),
        ] {
            assert_eq!(slot_in(prefix, 0), expected);
            assert_eq!(Slot::decode(prefix), expected);
            let mut padded = [0; SLOT];
            padded[..prefix.len()].copy_from_slice(prefix);
            assert_eq!(Slot::decode(&padded), expected);
        }
    }

    #[test]
    fn segment_cap_includes_index_and_footer_before_writing() {
        let owner = Erased::new(Global);
        with (alloc = owner.handle()) {
            let mut payload = CapVec::with_capacity(1 << 20);
            payload.resize(1 << 20, 0u8);
            let mut records = CapVec::with_capacity(4096);
            records.extend_from_iter((0u32..4096).map(|i| {
                // Distinct keys survive deduplication while sharing one payload.
                let mut key = [0; 32];
                key[..4].copy_from_slice(&i.to_le_bytes());
                (RecordRef { key: ContentId(key), tag: Tag(1) }, payload.as_slice())
            }));
            let mut out = vec![17u8];
            assert!(matches!(
                seal_segment(Namespace::LOCAL, &records, &mut out),
                Err(StoreError::Shape { why: RowRefused::TooLong { len, most: SEGMENT_MOST }, .. })
                    if len == SEGMENT_MOST + (HEADER + 4096 * ENTRY + FOOTER).widen_to::<u64>()
            ));
            assert_eq!(out.as_slice(), &[17]);
        }
    }

    #[test]
    fn index_cannot_overlap_the_header_even_if_the_end_matches() {
        let len = (ENTRY + FOOTER).widen_to::<u64>();
        assert_eq!(
            shape(len, 0, 1, SEGMENT_MOST),
            Err(RowRefused::NotItsEnd { index_at: 0, count: 1, end: Some(len), len })
        );
    }

    #[test]
    fn ranged_index_rejects_hidden_and_duplicate_keys() {
        let segment = SegmentId(ContentId([9; 32]));
        let key = ContentId([1; 32]);
        for first in [key, ContentId([2; 32])] {
            let run = [first, key].map(|id| {
                Entry { key: id, tag: Tag(1), at: HEADER.widen_to::<u64>(), len: 0, crc: 0 }.encode_array()
            });
            let result = find_ranged(segment, 2, &key, |at, out| {
                assert_eq!(at, 0);
                out.copy_from_slice(blaze_own::pod::as_bytes_slice(&run));
                Ok(())
            });
            assert!(matches!(result, Err(StoreError::Layout { at, .. }) if at == ENTRY.widen_to::<u64>()));
        }
    }

    #[test]
    fn ranged_index_rejects_duplicate_across_probe_windows() {
        let segment = SegmentId(ContentId([9; 32]));
        let count = must_ok(u32::try_from(PROBE_WINDOW + 1), "test value fits");
        // All prefixes are zero so the first probe starts at zero. Its
        // final key repeats in the one remaining row.
        let mut target = [0; 32];
        target[30..].copy_from_slice(&u16::MAX.to_be_bytes());
        let result = find_ranged(segment, count, &ContentId(target), |at, out| {
            for (i, row) in out.chunks_exact_mut(ENTRY).enumerate() {
                let ordinal = (at / ENTRY.widen_to::<u64>() + i.widen_to::<u64>()).min(PROBE_WINDOW - 1);
                let mut id = [0; 32];
                id[30..].copy_from_slice(&must_ok(u16::try_from(ordinal), "test value fits").to_be_bytes());
                let entry = Entry { key: ContentId(id), tag: Tag(1), at: HEADER.widen_to::<u64>(), len: 0, crc: 0 };
                row.copy_from_slice(&entry.encode_array());
            }
            Ok(())
        });
        assert!(matches!(result, Err(StoreError::Layout { at, .. }) if at == PROBE_WINDOW * ENTRY.widen_to::<u64>()));
    }

    #[test]
    fn truncated_entries_are_refused_before_reading_any_fields() {
        let bytes = [0; ENTRY];
        for len in 0..ENTRY {
            assert_eq!(Entry::decode(&bytes[..len]), Err("an entry is shorter than 48 bytes"));
        }
    }

    #[test]
    fn digest_cannot_certify_overlapping_payloads() {
        let root = test_root();
        let owner = Erased::new(&root);
        let alloc = owner.handle();
        with_test_segment(&[16, 16], 1, alloc, |entries, payloads, pads, index_at| {
            // A carry can put the second key first in the payload area.
            let mut rows = [entries[0], entries[1]];
            let payloads = [payloads[1], payloads[0]];
            let read = |rows: &[Entry]| {
                let sealed = seal_entries(
                    Namespace::LOCAL, Temperature::Warm, rows, index_at,
                    payloads.iter().copied().zip(pads.iter().copied()),
                );
                with (alloc = alloc) {
                    let mut bytes = CapVec::with_capacity(must_ok(usize::try_from(sealed.len), "test value fits"));
                    materialize_segment(&sealed, rows, &payloads, pads, &mut bytes);
                    check_segment(bytes.as_slice())
                }
            };
            rows[0].at = entries[1].at;
            rows[1].at = entries[0].at;
            assert!(read(&rows).is_ok());
            rows[0].at = entries[0].at;
            assert!(matches!(read(&rows), Err(StoreError::Layout {
                what: "payloads overlap", ..
            })));
        });
    }

    #[test]
    fn checkpoint_rejects_ambiguous_rows_and_its_own_retirement() {
        let mut m = Manifest { generation: 1, ..Manifest::default() };
        let read = |manifest: &Manifest| {
            let bytes = must_ok(manifest.encode(SEGMENT_MOST), "encode manifest record");
            Manifest::decode_checkpoint(&bytes, delta_slot(1, 0, &bytes), SEGMENT_MOST)
        };
        m.retired.push(Retired { id: 17, log: true, since_ns: 1, lost: None });
        assert!(read(&m).is_err());
        m.retired[0].log = false;
        assert_eq!(must_ok(read(&m), "decode manifest record"), m);
        m.retired.push(m.retired[0]);
        assert!(read(&m).is_err());
        m.retired.clear();
        m.roots.push(Root {
            name: "root".to_owned(), key: ContentId([1; 32]),
            generation: 2, expires_ns: NEVER, fifo: RootFifo::default(),
        });
        assert!(read(&m).is_err());
        m.roots[0].generation = 1;
        let mut bytes = must_ok(m.encode(SEGMENT_MOST), "encode manifest record");
        let mut head = delta_slot(1, 0, &bytes).encode();
        head[40] = 1;
        let crc = crc32c::crc32c(&head[..60]);
        head[60..64].copy_from_slice(&crc.to_le_bytes());
        assert_eq!(Slot::decode(&head), SlotRead::Torn);
        // The four-byte name leaves one byte of canonical zero padding.
        *must_some(bytes.last_mut(), "last record byte") = 1;
        assert!(Manifest::decode(&bytes, SEGMENT_MOST).is_err());
        m.roots.push(m.roots[0].clone());
        assert!(read(&m).is_err());
        m.roots.clear();
        m.push_segment(delta_segment(1));
        m.push_segment(delta_segment(1));
        assert!(read(&m).is_err());
    }

    #[test]
    fn checkpoint_cannot_retire_a_live_local_file() {
        let seg = delta_segment(7);
        let mut manifest = Manifest { generation: 1, ..Manifest::default() };
        manifest.push_segment(seg);
        manifest.retired.push(Retired { id: seg.id, log: false, since_ns: 1, lost: None });
        let decode = |m: &Manifest| Manifest::decode(&must_ok(m.encode(SEGMENT_MOST), "encode manifest record"), SEGMENT_MOST);
        assert!(matches!(
            decode(&manifest),
            Err(StoreError::Manifest { what: "a live local segment is also listed as retired", at, .. })
                if at == (MANIFEST_HEADER + SEGMENT_ROW).widen_to::<u64>()
        ));
        manifest.retired[0].log = true;
        assert_eq!(must_ok(decode(&manifest), "decode manifest record"), manifest);
        manifest.retired[0].log = false;
        manifest.segments[0].local = false;
        manifest.segments[0].published = true;
        assert_eq!(must_ok(decode(&manifest), "decode manifest record"), manifest);
    }

    #[test]
    fn inspection_replays_deltas_and_recovers_the_previous_generation() {
        use crate::plain::{ManifestReader, inspect_head};

        struct Log(Vec<u8>);
        impl ManifestReader for Log {
            fn read(&mut self, log: u64, at: u64, len: usize) -> Option<&[u8]> {
                assert_eq!(log, 17);
                let tail = self.0.get(at.narrow_or_stop::<usize>()..).unwrap_or_default();
                Some(&tail[..tail.len().min(len)])
            }
        }

        let mut base = Manifest { generation: 1, ..Manifest::default() };
        base.push_segment(delta_segment(1));
        // A compressed checkpoint, then a full chain of small raw row blocks.
        base.retired.extend((100..356).map(|id| Retired { id, log: true, since_ns: 1, lost: None }));
        let mut log = Log(must_ok(base.encode(SEGMENT_MOST), "encode manifest record"));
        assert!(log.0.starts_with(&COMPRESSED_MANIFEST_MAGIC));
        let checkpoint = delta_slot(1, 0, &log.0);
        let mut prev = checkpoint;
        let mut chain = Chain { checkpoint, chain_len: 0 };
        let mut head = [0; HEAD_LEN];
        head[SLOT_AT[1].narrow_or_stop::<usize>()..].copy_from_slice(&checkpoint.encode());
        let first = must_some(inspect_head(&head, &mut log), "inspect head");
        assert!(!first.recovered);
        assert_eq!(must_some(first.committed, "committed generation").generation, 1);
        let last = must_ok(u8::try_from(DELTA_CHAIN_MAX + 1), "test value fits");
        for seed in 2..=last {
            let mut next = base.clone();
            next.generation += 1;
            next.push_segment(delta_segment(seed));
            if seed == 3 {
                next.retain_segments(|s| s.id != delta_segment(1).id);
                next.retired.push(Retired { id: delta_segment(1).id, log: false, since_ns: 1, lost: None });
            }
            let delta = ManifestDelta::between(&base, &next, prev, chain);
            let bytes = must_ok(delta.encode(SEGMENT_MOST), "encode manifest record");
            prev = delta_slot(next.generation, prev.log_end(), &bytes);
            chain = delta.chain;
            log.0.resize(prev.manifest_at.narrow_or_stop::<usize>(), 0);
            log.0.extend_from_slice(&bytes);
            let at = SLOT_AT[(prev.generation % 2).narrow_or_stop::<usize>()].narrow_or_stop::<usize>();
            head[at..at + SLOT].copy_from_slice(&prev.encode());
            base = next;
            let whole = must_some(inspect_head(&head, &mut log), "inspect head");
            assert!(!whole.recovered);
            let summary = must_some(whole.committed, "committed generation");
            assert_eq!((summary.generation, summary.log), (base.generation, 17));
            assert!(summary.active_segments().eq(base.segments.iter().map(|s| s.id)));
            assert!(summary.retired_segments().eq(base.retired.iter().filter(|r| !r.log).map(|r| r.id)));
        }

        let mut torn = head;
        let tip = SLOT_AT[(prev.generation % 2).narrow_or_stop::<usize>()].narrow_or_stop::<usize>();
        torn[tip + SLOT - 1] ^= 1;
        let older = must_some(inspect_head(&torn, &mut log), "inspect head");
        assert!(older.recovered);
        assert_eq!(must_some(older.committed, "committed generation").generation, prev.generation - 1);
        let end = must_some(log.0.pop(), "last record byte");
        let older = must_some(inspect_head(&head, &mut log), "inspect head");
        assert!(older.recovered);
        assert_eq!(must_some(older.committed, "committed generation").generation, prev.generation - 1);
        log.0.push(end);
        log.0[prev.manifest_at.narrow_or_stop::<usize>()] ^= 1;
        let older = must_some(inspect_head(&head, &mut log), "inspect head");
        assert!(older.recovered);
        assert_eq!(must_some(older.committed, "committed generation").generation, prev.generation - 1);
        log.0[prev.manifest_at.narrow_or_stop::<usize>()] ^= 1;
        log.0[0] ^= 1;
        assert!(inspect_head(&head, &mut log).is_none(), "both tips depend on the damaged checkpoint");
    }

    #[test]
    fn delta_preserves_order_hash_and_repeated_ghosts() {
        let mut base = Manifest { generation: 4, ..Manifest::default() };
        for i in 1..=4 {
            base.push_segment(delta_segment(i));
            base.roots.push(Root {
                name: format!("name-{i}"), key: ContentId([i; 32]),
                generation: 3, expires_ns: NEVER, fifo: RootFifo::default(),
            });
            base.leases.push(Lease {
                holder: u64::from(i), since: 1, opened_ns: 2, expires_ns: NEVER, boot: 2, pid: 0,
            });
            base.retired.push(Retired { id: u64::from(i), log: i == 2, since_ns: 3, lost: None });
            base.root_ghosts.push(ContentId([i % 2; 32]));
        }
        let prev = delta_slot(4, ALIGN, &must_ok(base.encode(SEGMENT_MOST), "encode manifest record"));
        let chain = Chain { checkpoint: prev, chain_len: 0 };
        let mut next = base.clone();
        next.generation += 1;
        next.retain_segments(|s| *s != delta_segment(1));
        next.segments[1].touched = 5;
        next.push_segment(delta_segment(5));
        next.roots.remove(1);
        next.roots[0].fifo.hit();
        next.roots.rotate_left(1);
        next.leases[3].pid = 8;
        next.leases.remove(0);
        next.retired.remove(1);
        next.retired[0].lost = Some(LostMark { kind: LostKind::Gone, records: Some(9) });
        next.root_ghosts.remove(0);
        next.root_ghosts.push(ContentId([5; 32]));
        let delta = ManifestDelta::between(&base, &next, prev, chain);
        assert_eq!(base.delta_segment_checksum(&delta), next.segment_set_checksum());
        assert_eq!(delta.added.segments.len(), 2);
        assert_eq!(delta.added.roots.len(), 1);
        let bytes = must_ok(delta.encode(SEGMENT_MOST), "encode manifest record");
        let slot = delta_slot(5, prev.log_end(), &bytes);
        let read = || must_ok(ManifestDelta::decode(&bytes, slot, SEGMENT_MOST), "decode manifest record");
        assert_eq!(read().prev, prev);
        assert_eq!(read().chain, Chain { checkpoint: prev, chain_len: 1 });
        let mut live = base.clone();
        let mut bad = read();
        bad.ghosts.inserted[0] = 100;
        assert!(live.apply_delta(bad).is_err());
        assert_eq!(live, base);
        must_ok(live.apply_delta(read()), "apply delta");
        assert_eq!(live, next);
        assert_eq!(live.segment_set_checksum(), next.segment_set_checksum());
        assert!(live.apply_delta(read()).is_err());
        assert_eq!(live, next);
    }

    #[test]
    fn checkpoint_and_delta_refuse_truncated_root_names() {
        let prev = delta_slot(1, 0, &[0; MANIFEST_HEADER]);
        let mut delta = ManifestDelta::new(prev, Chain { checkpoint: prev, chain_len: 0 });
        delta.roots.inserted.push(APPEND);
        delta.added.roots.push(Root {
            name: "a".repeat(usize::from(u16::MAX) + 1), key: ContentId([1; 32]),
            generation: 2, expires_ns: NEVER, fifo: RootFifo::default(),
        });
        assert!(delta.added.encode(SEGMENT_MOST).is_err());
        assert!(delta.encode(SEGMENT_MOST).is_err());
    }

    #[test]
    fn delta_cannot_duplicate_a_surviving_key_or_insert_one_twice() {
        let mut base = Manifest { generation: 1, ..Manifest::default() };
        base.push_segment(delta_segment(1));
        base.roots.push(Root {
            name: "root".to_owned(), key: ContentId([1; 32]),
            generation: 1, expires_ns: NEVER, fifo: RootFifo::default(),
        });
        let prev = delta_slot(1, 0, &must_ok(base.encode(SEGMENT_MOST), "encode manifest record"));
        let new = || ManifestDelta::new(prev, Chain { checkpoint: prev, chain_len: 0 });
        let mut segment = new();
        segment.push_segment(delta_segment(1));
        let mut repeated = new();
        repeated.push_segment(delta_segment(2));
        repeated.push_segment(delta_segment(2));
        let mut root = new();
        root.roots.inserted.push(APPEND);
        root.added.roots.push(Root { key: ContentId([2; 32]), ..base.roots[0].clone() });
        let mut live = base.clone();
        let mut active_log = new();
        active_log.retired.inserted.push(APPEND);
        active_log.added.retired.push(Retired { id: prev.log, log: true, since_ns: 0, lost: None });
        let mut active_segment = new();
        active_segment.retired.inserted.push(APPEND);
        active_segment.added.retired.push(Retired { id: base.segments[0].id, log: false, since_ns: 0, lost: None });
        for delta in [segment, repeated, root, active_log, active_segment] {
            let bytes = must_ok(delta.encode(SEGMENT_MOST), "encode manifest record");
            let slot = delta_slot(2, prev.log_end(), &bytes);
            let decoded = must_ok(ManifestDelta::decode(&bytes, slot, SEGMENT_MOST), "decode manifest record");
            assert!(live.apply_delta(decoded).is_err());
            assert_eq!(live, base);
        }
    }

    #[test]
    fn delta_embeds_the_checkpoint_codec_and_reports_invalid_root_bytes() {
        let prev = delta_slot(1, 0, &[0; MANIFEST_HEADER]);
        let mut delta = ManifestDelta::new(prev, Chain { checkpoint: prev, chain_len: 0 });
        delta.roots.removed.push((0, "removed-root".to_owned()));
        delta.roots.inserted.push(APPEND);
        delta.added.roots.push(Root {
            name: "a".repeat(MANIFEST_COMPRESS_MIN), key: ContentId([1; 32]),
            generation: 2, expires_ns: NEVER, fifo: RootFifo::default(),
        });
        let checkpoint = must_ok(delta.added.encode(SEGMENT_MOST), "encode manifest record");
        assert!(checkpoint.starts_with(&COMPRESSED_MANIFEST_MAGIC));
        let mut bytes = must_ok(delta.encode(SEGMENT_MOST), "encode manifest record");
        let edits = DELTA_HEADER + checkpoint.len();
        assert_eq!(&bytes[DELTA_HEADER..edits], checkpoint.as_slice());
        let decode = |record: &[u8]| ManifestDelta::decode(record, delta_slot(2, prev.log_end(), record), SEGMENT_MOST);
        assert_eq!(must_ok(decode(&bytes), "decode manifest record").added, delta.added);
        // Segment and root removal counts, root index and name length, then UTF-8.
        let invalid = edits + 4 + 4 + 4 + 2 + 1;
        bytes[invalid] = 0xff;
        assert!(matches!(decode(&bytes), Err(StoreError::Manifest { at, .. }) if at == invalid.widen_to::<u64>()));
    }

    #[test]
    fn delta_rejects_invalid_rows_links_and_truncation() {
        let prev = delta_slot(1, 0, &[0; MANIFEST_HEADER]);
        let mut delta = ManifestDelta::new(prev, Chain { checkpoint: prev, chain_len: 0 });
        delta.push_segment(delta_segment(1));
        let bytes = must_ok(delta.encode(SEGMENT_MOST), "encode manifest record");
        let decode = |record: &[u8]| ManifestDelta::decode(record, delta_slot(2, prev.log_end(), record), SEGMENT_MOST);
        assert!(decode(&bytes).is_ok());
        for end in 0..bytes.len() {
            assert!(decode(&bytes[..end]).is_err());
        }
        for at in [0, 4, 12, 20, 28, 32, 36, 44, 48, 52, 54, 56] {
            let mut corrupt = bytes.clone();
            corrupt[at] ^= 0xff;
            assert!(decode(&corrupt).is_err(), "accepted corrupted link at {at}");
        }
        let tip = delta_slot(2, prev.log_end(), &bytes);
        let next = ManifestDelta::new(tip, delta.chain);
        let mut record = must_ok(next.encode(SEGMENT_MOST), "encode manifest record");
        // Keep the child adjacent to its parent but leave a hole after the checkpoint.
        record[36..44].copy_from_slice(&(tip.manifest_at + ALIGN).to_le_bytes());
        let slot = delta_slot(3, tip.log_end() + ALIGN, &record);
        assert!(ManifestDelta::decode(&record, slot, SEGMENT_MOST).is_err());
        delta.added.segments[0].touched = 3;
        assert!(matches!(delta.encode(SEGMENT_MOST), Err(StoreError::Row { .. })));
    }

    #[test]
    fn wire_magic_requires_format_bump() {
        // Prevent-by-construction guard (Rule 54): incompatible wire magics must bump FORMAT / SEGMENT_FORMAT
        // so an upgraded binary never writes new magic into an older store folder (`f6s3`).
        const MIN_FORMAT_FOR_BLPC_AND_TEMPERATURE: u32 = 7;
        const MIN_FORMAT_FOR_BLPD: u32 = 8;
        const MIN_SEGMENT_FORMAT_FOR_EOF_FOOTER: u32 = 4;
        const _: () = assert!(FORMAT >= MIN_FORMAT_FOR_BLPC_AND_TEMPERATURE);
        const _: () = assert!(FORMAT >= MIN_FORMAT_FOR_BLPD);
        const _: () = assert!(SEGMENT_FORMAT >= MIN_SEGMENT_FORMAT_FOR_EOF_FOOTER);

        assert_eq!(PlaceName::THIS.as_str(), "f8s4");

        // Decoding a BLPC manifest stamped with an older pre-7 format must be rejected.
        let mut manifest = Manifest::default();
        manifest.generation = 1;
        manifest.retired.extend((0..256).map(|id| Retired { id, log: false, lost: None, since_ns: 1 }));
        let mut blpc = must_ok(manifest.encode(SEGMENT_MOST), "encode manifest record");
        assert_eq!(&blpc[..4], &COMPRESSED_MANIFEST_MAGIC);
        blpc[4..8].copy_from_slice(&(MIN_FORMAT_FOR_BLPC_AND_TEMPERATURE - 1).to_le_bytes());
        assert!(matches!(Manifest::decode(&blpc, SEGMENT_MOST), Err(StoreError::Format { found: 6, wanted: FORMAT, .. })));

        // Every temperature EOF footer magic (`BLE0`/`BLE1`/`BLE2`) must require SEGMENT_FORMAT >= 4.
        for (temp, expected_magic) in [
            (Temperature::Cold, *b"BLE0"),
            (Temperature::Warm, *b"BLE1"),
            (Temperature::Hot, *b"BLE2"),
        ] {
            let sealed = seal_entries(Namespace::LOCAL, temp, &[], HEADER.widen_to::<u64>(), core::iter::empty::<(&[u8], u8)>());
            assert_eq!(&sealed.footer[..4], &expected_magic);
            assert_eq!(u32_at(&sealed.header, 4), SEGMENT_FORMAT);
            assert_eq!(u32_at(&sealed.footer, 4), 0);
            let mut stale = [0; HEADER + FOOTER];
            stale[..HEADER].copy_from_slice(&sealed.header);
            stale[HEADER..].copy_from_slice(&sealed.footer);
            let old = MIN_SEGMENT_FORMAT_FOR_EOF_FOOTER - 1;
            stale[4..8].copy_from_slice(&old.to_le_bytes());
            assert_eq!(
                check_segment(&stale),
                Err(StoreError::Format { what: "a plain store's segment", found: old, wanted: SEGMENT_FORMAT }),
            );
        }
    }

    #[test]
    fn refuses_previous_segment_layout() {
        // Format 3 placed the index offset in both the header and the BLPE footer.
        // This is a whole segment with no entries, as the format 3 writer emitted it.
        let mut bytes = [0; HEADER + FOOTER];
        bytes[..4].copy_from_slice(b"BLPS");
        bytes[4..8].copy_from_slice(&3u32.to_le_bytes());
        bytes[8..16].copy_from_slice(&Namespace::LOCAL.0.to_le_bytes());
        bytes[24..32].copy_from_slice(&(HEADER.widen_to::<u64>()).to_le_bytes());
        bytes[HEADER..HEADER + 4].copy_from_slice(b"BLPE");
        bytes[HEADER + 8..HEADER + 16].copy_from_slice(&(HEADER.widen_to::<u64>()).to_le_bytes());
        let digest = segment_digest(&bytes);
        bytes[HEADER + 16..].copy_from_slice(&digest.0);
        assert_eq!(
            check_segment(&bytes),
            Err(StoreError::Format { what: "a plain store's segment", found: 3, wanted: SEGMENT_FORMAT }),
        );
    }

    #[test]
    fn rans_manifest_codec_writes_and_reads_a_compressed_record() {
        let mut manifest = Manifest::default();
        manifest.generation = 17;
        manifest.retired.extend((0..256).map(|id| Retired { id, log: false, lost: None, since_ns: 17 }));
        let bytes = must_ok(manifest.encode(SEGMENT_MOST), "encode manifest record");
        assert_eq!(&bytes[..4], &COMPRESSED_MANIFEST_MAGIC);
        assert_eq!(u32_at(&bytes, 4), FORMAT);
        assert_eq!(PlaceName::THIS.as_str(), "f8s4");
        assert!(bytes.len() * 2 < MANIFEST_HEADER + 256 * 24);
        assert_eq!(must_ok(Manifest::decode(&bytes, SEGMENT_MOST), "decode manifest record"), manifest);
        let mut malformed = bytes;
        let last = malformed.len() - 1;
        assert!(matches!(Manifest::decode(&malformed[..last], SEGMENT_MOST), Err(StoreError::Manifest { .. })));
        malformed[MANIFEST_PREFIX..MANIFEST_COMPRESSED_HEADER].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(matches!(Manifest::decode(&malformed, SEGMENT_MOST), Err(StoreError::Manifest { .. })));
    }

    /// Keep one contiguous payload buffer alive while both sealers borrow its sorted rows.
    fn with_test_segment(
        record_lens: &[usize],
        seed: u64,
        alloc: blaze_own::Alloc<'_>,
        inspect: impl FnOnce(&[Entry], &[&[u8]], &[u8], u64),
    ) {
        with (alloc = alloc) {
            let mut items = CapVec::with_capacity(record_lens.len());
            let mut bytes = CapVec::with_capacity(record_lens.iter().sum());
            for (i, &len) in record_lens.iter().enumerate() {
                let mut key_in = [0u8; 16];
                key_in[..8].copy_from_slice(&seed.to_le_bytes());
                key_in[8..].copy_from_slice(&i.widen_to::<u64>().to_le_bytes());
                let key = ContentId::of("format par test key", &key_in);
                let start = bytes.len();
                let mut state = seed.wrapping_add(i.widen_to::<u64>().wrapping_mul(0x9e37_79b9_7f4a_7c15));
                for j in 0..len {
                    state = state.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
                    bytes.push(state.to_be_bytes()[0] ^ j.to_le_bytes()[0]);
                }
                items.push((key, Tag(must_ok(u16::try_from(i % 7 + 1), "test value fits")), start..bytes.len()));
            }
            items.sort_unstable_by_key(|row| row.0);
            let mut entries = CapVec::with_capacity(items.len());
            let mut payloads = CapVec::with_capacity(items.len());
            let mut pads = CapVec::with_capacity(items.len());
            let mut at = HEADER.widen_to::<u64>();
            for (key, tag, range) in items.iter() {
                let payload = &bytes[range.clone()];
                let len = must_ok(u32::try_from(payload.len()), "len fits");
                let end = at + u64::from(len);
                let padded = aligned(end);
                let crc = record_crc(key, *tag, payload);
                entries.push(Entry { key: *key, tag: *tag, at, len, crc });
                payloads.push(payload);
                pads.push(must_ok(u8::try_from(padded - end), "pad fits"));
                at = padded;
            }
            inspect(&entries, &payloads, &pads, at);
        }
    }

    fn materialize_segment(
        sealed: &Sealed,
        entries: &[Entry],
        payloads: &[&[u8]],
        pads: &[u8],
        bytes: &mut CapVec<u8>,
    ) using alloc: blaze_own::Alloc<'_> {
        bytes.extend_from_slice(&sealed.header);
        for (payload, &pad) in payloads.iter().zip(pads.iter()) {
            bytes.extend_from_slice(payload);
            bytes.extend_from_slice(&ZEROS[..usize::from(pad)]);
        }
        for entry in entries {
            bytes.extend_from_slice(&entry.encode_array());
        }
        bytes.extend_from_slice(&sealed.footer);
        assert_eq!(bytes.len().widen_to::<u64>(), sealed.len);
    }

    #[test]
    fn seal_parts_par_matches_serial_bit_for_bit() {
        let root = test_root();
        let par = ShuffledPar::from_seed(8, 0x1a1d);
        assert!(par.workers() > 1);
        // Two complete 64 KiB stripes, with the 13-byte payload rounded up to 16 bytes.
        let exact = [13, (128 << 10) - HEADER - 2 * ENTRY - 16 - 16];
        let index_spanning_stripes = [4; 2200];
        let cases: [&[usize]; 5] = [
            &[],
            &[0, 13, 333],
            &exact,
            &[70_001, 10_231, 0, 100_000, 160_033],
            &index_spanning_stripes,
        ];
        for (case, lens) in cases.into_iter().enumerate() {
            let owner = Erased::new(&root);
            let alloc = owner.handle();
            with_test_segment(lens, case.widen_to::<u64>(), alloc, |entries, payloads, pads, index_at| {
                with (alloc = alloc) {
                    let mut pieces = CapVec::with_capacity(entries.len());
                    let mut run = CapVec::with_capacity(entries.len() * ENTRY);
                    for ((entry, payload), &pad) in entries.iter().zip(payloads.iter()).zip(pads.iter()) {
                        let len = payload.len() + usize::from(pad);
                        let mut piece = Vec::with_capacity_in(len, Global);
                        piece.extend_from_slice(payload);
                        piece.resize(len, 0);
                        pieces.push((entry.at, piece));
                        run.extend_from_slice(&entry.encode_array());
                    }
                    let digest_len = index_at + run.len().widen_to::<u64>() + 16;
                    assert_eq!(digest_len >= PAR_HASH_THRESHOLD, case >= 2);
                    if case == 2 {
                        assert_eq!(digest_len, PAR_HASH_THRESHOLD);
                    }
                    let want = seal_parts(Namespace::LOCAL, Temperature::Warm, &run, index_at, pieces.iter().map(|(_, bytes)| bytes.as_slice()));
                    let got = seal_parts_par(Namespace::LOCAL, Temperature::Warm, &run, index_at, pieces.as_slice(), &par, &root);
                    assert_eq!(got.header, want.header, "case {case}");
                    assert_eq!(got.footer, want.footer, "case {case}");
                    assert_eq!(got.described, want.described, "case {case}");
                    assert_eq!(got.temperature, want.temperature, "case {case}");
                    assert_eq!(got.len, want.len, "case {case}");
                }
            });
        }
    }

    #[test]
    fn seal_entries_par_and_check_segment_par_match_serial_bit_for_bit() {
        let root = test_root();
        let ns = Namespace::LOCAL;

        // 1. Small segment (< 128 KiB): delegates to serial path.
        let small_lens = [0usize, 1, 15, 16, 17, 100, 4096];
        // 2. Medium segment (~210 KiB with odd lengths, padding, zero-len records, and multi-stripe crossing).
        let med_lens: [usize; 200] = core::array::from_fn(|i| [0, 1, 15, 16, 17, 333, 4_099][i % 7]);
        // 3. Multi-MB segment with enough entries to exercise parallel verification.
        let big_lens: [usize; 1600] = core::array::from_fn(|i| {
            if i == 300 { 600_000 } else if i % 11 == 0 { 0 } else { (i * 97) % 2_503 }
        });

        let owner = Erased::new(&root);
        let alloc = owner.handle();
        for (case_idx, lens) in [small_lens.as_slice(), med_lens.as_slice(), big_lens.as_slice()].iter().enumerate() {
            with_test_segment(lens, 100 + case_idx.widen_to::<u64>(), alloc, |entries, slice_refs, pad_refs, index_at| {
                let want = seal_entries(
                    ns,
                    Temperature::Hot,
                    entries,
                    index_at,
                    (0..entries.len()).map(|i| (slice_refs[i], pad_refs[i])),
                );
                let got_serial = seal_entries_par(
                    ns,
                    Temperature::Hot,
                    entries,
                    index_at,
                    |i| (slice_refs[i], pad_refs[i]),
                    &Serial,
                    &root,
                );
                let par = ShuffledPar::from_seed(32, 0xdead_beef + case_idx.widen_to::<u64>());
                let got_par = seal_entries_par(
                    ns,
                    Temperature::Hot,
                    entries,
                    index_at,
                    |i| (slice_refs[i], pad_refs[i]),
                    &par,
                    &root,
                );

                assert_eq!(got_serial.header, want.header, "case {case_idx} serial header");
                assert_eq!(got_serial.footer, want.footer, "case {case_idx} serial footer");
                assert_eq!(got_serial.described, want.described, "case {case_idx} serial described");
                assert_eq!(got_serial.len, want.len, "case {case_idx} serial len");

                assert_eq!(got_par.header, want.header, "case {case_idx} par header");
                assert_eq!(got_par.footer, want.footer, "case {case_idx} par footer");
                assert_eq!(got_par.described, want.described, "case {case_idx} par described");
                assert_eq!(got_par.len, want.len, "case {case_idx} par len");

                let total = must_ok(usize::try_from(got_par.len), "segment len fits");
                with (alloc = alloc) {
                    let mut seg_bytes = CapVec::with_capacity(total);
                    materialize_segment(&got_par, entries, slice_refs, pad_refs, &mut seg_bytes);
                    let mut contiguous = Vec::new_in(&root);
                    let whole = seal_into(
                        ns,
                        Temperature::Hot,
                        index_at,
                        want.described.count,
                        &mut contiguous,
                        |out| out.extend_from_slice(&seg_bytes[HEADER..seg_bytes.len() - FOOTER]),
                        |prefix| hash_prefix_par(prefix, &par, &root),
                    );
                    assert_eq!(whole.described, want.described, "case {case_idx} contiguous digest");
                    assert_eq!(contiguous.as_slice(), seg_bytes.as_slice(), "case {case_idx} contiguous layout");

                    let checked_serial = must_ok(check_segment(seg_bytes.as_slice()), "serial check passes");
                    let checked_par = must_ok(check_segment_par(seg_bytes.as_slice(), &par, &root), "par check passes");
                    assert_eq!(checked_par, checked_serial, "case {case_idx} check_segment_par matches serial");
                    assert_eq!(checked_par, want.described, "case {case_idx} described matches sealed");

                    // Negative control: flip one bit in the middle and verify both serial and parallel reject identically.
                    let mid = seg_bytes.len() / 2;
                    seg_bytes[mid] ^= 0x80;
                    let err_serial = must_err(check_segment(seg_bytes.as_slice()), "serial rejects corrupted byte");
                    let err_par = must_err(check_segment_par(seg_bytes.as_slice(), &par, &root), "par rejects corrupted byte");
                    assert_eq!(err_par, err_serial, "case {case_idx} error matches serial");
                }
            });
        }
    }
}
