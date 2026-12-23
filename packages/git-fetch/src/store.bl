//! A repository's object store read from its files, one object at a time: the pieces shared by
//! the fetched pack ([`crate::Index`]) and a checkout's `.git/objects` (blaze-build-script's
//! `git` answers, decision D54). Sans-IO: the caller reads the files (a loose object whole, a
//! pack index whole, a pack by ranges) and hands the bytes here.
//!
//! Formats, from git's documentation (`gitformat-pack`, `gitrepository-layout`):
//! - a loose object `objects/ab/cdef..` is the zlib of `<kind> <decimal size>\0<body>`;
//! - a pack index, version 2: `\377tOc`, the version (2), a fan-out of 256 big-endian counts
//!   (entry `b` counts the ids whose first byte is at most `b`), the sorted 20-byte ids, a CRC-32
//!   per id, a 4-byte offset per id (the high bit set: an index into the next table), the 8-byte
//!   offsets, then the pack's and the index's SHA-1s;
//! - a pack entry: a header of type (bits 4-6 of the first byte) and inflated size (a
//!   little-endian varint, 4 bits then 7 per byte), then for an `OFS_DELTA` (6) the distance back
//!   to its base (git's offset encoding, [`crate::pack`]), for a `REF_DELTA` (7) the base's id,
//!   then the zlib of the body or the delta.
//!
//! Every length is checked before it is used; a malformed file is a [`StoreWhy`] with the
//! offset, which the caller pairs with the file it read.

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_deflate::ZlibDecoder;
use blaze_own::{Alloc, BTreeSet, DropWith, Erased, Int, LinearGuard, Vec, blaze_int::idx, cap, replace_linear};

use crate::{
    oid::{Kind, Oid, oid_of},
    pack::{self, PackWhy},
};

/// Why an object-store file was refused, at which byte.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StoreWhy {
    /// The pack index is shorter than its header, fan-out and tables say.
    IdxShort,
    IdxMagic,
    IdxVersion { version: u32 },
    /// A fan-out count smaller than the one before it.
    IdxFanout { byte: u8 },
    IdxOver { count: u32, most: u32 },
    /// An offset naming an 8-byte entry past the table, or past the pack's end.
    IdxOffset { entry: u32 },
    /// A pack entry: its header, type, inflate, size or delta.
    Entry(PackWhy),
    /// A loose object's `<kind> <size>\0` header is not what git writes.
    LooseHeader,
    Loose(blaze_deflate::Error),
    /// The bytes do not hash to the id they were found under.
    Id { want: Oid },
}

/// A version 1 or version 2 pack index, borrowed.
#[derive(Clone, Copy)]
pub struct Idx<'i> {
    bytes: &'i [u8],
    count: u32,
    large: usize,
    version: u8,
}

const FANOUT: usize = 8;
const IDS: usize = FANOUT + 256 * 4;
const V1_IDS: usize = 256 * 4;

fn be32(bytes: &[u8], at: usize) -> u32 {
    u32::from_be_bytes([bytes[at], bytes[at + 1], bytes[at + 2], bytes[at + 3]])
}

impl<'i> Idx<'i> {
    /// `bytes` read as a version 1 or version 2 pack index of at most `most` objects.
    pub fn parse(bytes: &'i [u8], most: u32) -> Result<Idx<'i>, (u64, StoreWhy)> {
        if bytes.len() >= 8 && bytes.get(..4) == Some(&[0xff, b't', b'O', b'c']) {
            if bytes.len() < IDS + 40 {
                return Err((0, StoreWhy::IdxShort));
            }
            let version = be32(bytes, 4);
            if version != 2 {
                return Err((4, StoreWhy::IdxVersion { version }));
            }
            let mut last = 0;
            for byte in 0..=u8::MAX {
                let at = FANOUT + usize::from(byte) * 4;
                let count = be32(bytes, at);
                if count < last {
                    return Err((at.widen_to::<u64>(), StoreWhy::IdxFanout { byte }));
                }
                last = count;
            }
            if last > most {
                return Err(((IDS - 4).widen_to::<u64>(), StoreWhy::IdxOver { count: last, most }));
            }
            // Each row requires a 20-byte id, 4-byte CRC and 4-byte offset.
            let rows = idx(last).checked_mul(28).ok_or((0, StoreWhy::IdxShort))?;
            let extra = (bytes.len() - IDS - 40).checked_sub(rows).ok_or((0, StoreWhy::IdxShort))?;
            if extra % 8 != 0 {
                return Err((0, StoreWhy::IdxShort));
            }
            return Ok(Idx { bytes, count: last, large: extra / 8, version: 2 });
        }
        // Version 1 pack index: no 8-byte signature, starts directly with the 256-entry fanout,
        // followed by `count` 24-byte (u32 offset, 20-byte SHA-1) entries and 40-byte trailer.
        if bytes.len() < V1_IDS + 40 {
            return Err((0, StoreWhy::IdxShort));
        }
        let mut last = 0;
        for byte in 0..=u8::MAX {
            let count = be32(bytes, usize::from(byte) * 4);
            if count < last {
                return Err((u64::from(byte) * 4, StoreWhy::IdxFanout { byte }));
            }
            last = count;
        }
        if last > most {
            return Err(((V1_IDS - 4).widen_to::<u64>(), StoreWhy::IdxOver { count: last, most }));
        }
        let expected = V1_IDS.widen_to::<u64>() + u64::from(last) * 24 + 40;
        if bytes.len().widen_to::<u64>() != expected {
            return Err((0, StoreWhy::IdxMagic));
        }
        Ok(Idx { bytes, count: last, large: 0, version: 1 })
    }

    pub fn len(&self) -> u32 {
        self.count
    }

    pub fn is_empty(&self) -> bool {
        self.count == 0
    }

    /// Verifies the trailing 20-byte SHA-1 checksum over all preceding bytes of this index.
    pub fn verify_checksum(&self) -> Result<(), (u64, StoreWhy)> {
        let Some(body_len) = self.bytes.len().checked_sub(20) else {
            return Err((0, StoreWhy::IdxShort));
        };
        let (Some(body), Some(trailer)) = (self.bytes.get(..body_len), self.bytes.get(body_len..)) else {
            return Err((0, StoreWhy::IdxShort));
        };
        let Ok(want) = <[u8; 20]>::try_from(trailer) else {
            return Err((0, StoreWhy::IdxShort));
        };
        if blaze_sha1::digest(body) != want {
            return Err((body_len.widen_to::<u64>(), StoreWhy::Id { want: Oid(want) }));
        }
        Ok(())
    }

    /// Verifies that every OID lies in the fanout bucket matching its first byte and that the OID
    /// table is strictly ascending (no unsorted or duplicate entries), guaranteeing binary search
    /// in [`Idx::search`] is sound.
    pub fn verify_ordering(&self) -> Result<(), (u64, StoreWhy)> {
        let fanout = if self.version == 1 { 0 } else { FANOUT };
        for byte in 0..256usize {
            let low = if byte == 0 { 0 } else { be32(self.bytes, fanout + (byte - 1) * 4) };
            let high = be32(self.bytes, fanout + byte * 4);
            let expected = u8::try_from(byte).unwrap_or(u8::MAX);
            let mut prev: Option<&[u8]> = None;
            for at in low..high {
                let id = self.id(at);
                if id.first() != Some(&expected) {
                    let off = (fanout + byte * 4).widen_to::<u64>();
                    return Err((off, StoreWhy::IdxFanout { byte: expected }));
                }
                if prev.is_some_and(|last| id <= last) {
                    let off = (fanout + byte * 4).widen_to::<u64>();
                    return Err((off, StoreWhy::IdxFanout { byte: expected }));
                }
                prev = Some(id);
            }
        }
        Ok(())
    }

    /// The `at`-th id in sorted order, or an empty slice outside the table.
    pub fn id(&self, at: u32) -> &'i [u8] {
        if at >= self.count {
            return &[];
        }
        if self.version == 1 {
            let start = V1_IDS + idx(at) * 24 + 4;
            return self.bytes.get(start..start + 20).unwrap_or(&[]);
        }
        let start = IDS + idx(at) * 20;
        &self.bytes[start..start + 20]
    }

    /// Where `oid` sits among the sorted ids: `Ok` found, `Err` where it would go.
    pub fn search(&self, oid: &Oid) -> Result<u32, u32> {
        let fanout = if self.version == 1 { 0 } else { FANOUT };
        let first = usize::from(oid.0[0]);
        let mut low = if first == 0 { 0 } else { be32(self.bytes, fanout + (first - 1) * 4) };
        let mut high = be32(self.bytes, fanout + first * 4);
        while low < high {
            let mid = low + (high - low) / 2;
            match self.id(mid).cmp(&oid.0[..]) {
                core::cmp::Ordering::Less => low = mid + 1,
                core::cmp::Ordering::Greater => high = mid,
                core::cmp::Ordering::Equal => return Ok(mid),
            }
        }
        Err(low)
    }

    /// The pack offset of the `at`-th id, checked to lie before `pack_end` (the trailer's start).
    pub fn offset(&self, at: u32, pack_end: u64) -> Result<u64, (u64, StoreWhy)> {
        if at >= self.count {
            return Err((0, StoreWhy::IdxOffset { entry: at }));
        }
        if self.version == 1 {
            let off_at = V1_IDS + idx(at) * 24;
            let offset = u64::from(be32(self.bytes, off_at));
            if offset < 12 || offset >= pack_end {
                return Err((off_at.widen_to::<u64>(), StoreWhy::IdxOffset { entry: at }));
            }
            return Ok(offset);
        }
        let small_at = IDS + idx(self.count) * 24 + idx(at) * 4;
        let small = be32(self.bytes, small_at);
        let offset = if small & 0x8000_0000 == 0 {
            u64::from(small)
        } else {
            let entry = idx(small & 0x7fff_ffff);
            if entry >= self.large {
                return Err((small_at.widen_to::<u64>(), StoreWhy::IdxOffset { entry: at }));
            }
            let big_at = IDS + idx(self.count) * 28 + entry * 8;
            let bytes = self.bytes.get(big_at..).and_then(|rest| rest.first_chunk::<8>())
                .ok_or((big_at.widen_to::<u64>(), StoreWhy::IdxShort))?;
            u64::from_be_bytes(*bytes)
        };
        if offset < 12 || offset >= pack_end {
            return Err((small_at.widen_to::<u64>(), StoreWhy::IdxOffset { entry: at }));
        }
        Ok(offset)
    }

    /// Where the entry at `offset` ends: the next entry's start, else `pack_end`. One pass over
    /// the offsets (the reverse index would make it a lookup).
    pub fn entry_end(&self, offset: u64, pack_end: u64) -> Result<u64, (u64, StoreWhy)> {
        let mut end = pack_end;
        let mut row = None;
        for at in 0..self.count {
            let other = self.offset(at, pack_end)?;
            if other == offset {
                if row.replace(at).is_some() {
                    return Err((offset, StoreWhy::IdxOffset { entry: at }));
                }
            } else if other > offset && other < end {
                end = other;
            }
        }
        row.map(|_| end).ok_or((offset, StoreWhy::Entry(PackWhy::Header)))
    }

    /// The most leading hex digits `oid` shares with any other id here.
    pub fn shared_hex(&self, oid: &Oid) -> usize {
        let at = match self.search(oid) {
            Ok(at) => [at.checked_sub(1), at.checked_add(1).filter(|next| *next < self.count)],
            Err(at) => [at.checked_sub(1), Some(at).filter(|next| *next < self.count)],
        };
        at.into_iter().flatten().map(|other| shared_hex(self.id(other), &oid.0)).max().unwrap_or(0)
    }
}

/// The leading hex digits two ids share.
pub fn shared_hex(a: &[u8], b: &[u8]) -> usize {
    for (at, (x, y)) in a.iter().zip(b).enumerate() {
        if x != y {
            return at * 2 + usize::from(x >> 4 == y >> 4);
        }
    }
    a.len().min(b.len()) * 2
}

/// A pack entry's base, when it is a delta.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Base {
    Whole(Kind),
    /// The base starts this many bytes before the entry.
    Ofs { back: u64 },
    Ref { base: Oid },
}

/// A pack entry's header: its base and its inflated size, and where its zlib starts.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct EntryHead {
    pub base: Base,
    pub size: u64,
    pub data: usize,
}

/// The header of the entry at the start of `window` (the pack from the entry's offset on).
pub fn entry_head(window: &[u8]) -> Result<EntryHead, StoreWhy> {
    let mut pos = 0;
    let (number, size) = pack::entry_header(window, &mut pos).ok_or(StoreWhy::Entry(PackWhy::Header))?;
    let base = match number {
        6 => Base::Ofs { back: pack::ofs_back(window, &mut pos).ok_or(StoreWhy::Entry(PackWhy::Header))? },
        7 => {
            let id = window.get(pos..).and_then(|rest| rest.first_chunk::<20>())
                .ok_or(StoreWhy::Entry(PackWhy::Header))?;
            pos += 20;
            Base::Ref { base: Oid(*id) }
        }
        number => Base::Whole(Kind::of_pack(number).ok_or(StoreWhy::Entry(PackWhy::Type { number }))?),
    };
    Ok(EntryHead { base, size, data: pos })
}

/// The entry's body (or delta) inflated into `out`, refused past `most` bytes.
pub fn inflate_entry<B: Allocator>(window: &[u8], head: &EntryHead, most: u64, out: &mut Vec<u8, B>) -> Result<(), StoreWhy> {
    let input = entry_input(window, head, most)?;
    out.clear();
    let size = pack::inflated_len(input, head.size).map_err(StoreWhy::Entry)?;
    out.try_reserve(size).map_err(|e| StoreWhy::Entry(PackWhy::Alloc(e)))?;
    out.resize(size, 0);
    let result = pack::inflate_into(input, out.as_mut_slice())
        .map_err(StoreWhy::Entry)
        .and_then(|used| check_consumed(input, used));
    if result.is_err() {
        out.clear();
    }
    result
}

fn entry_input<'a>(window: &'a [u8], head: &EntryHead, most: u64) -> Result<&'a [u8], StoreWhy> {
    if head.size > most {
        return Err(StoreWhy::Entry(PackWhy::ObjectOver { size: head.size, most }));
    }
    window.get(head.data..).ok_or(StoreWhy::Entry(PackWhy::Header))
}

fn check_consumed(input: &[u8], used: usize) -> Result<(), StoreWhy> {
    if used != input.len() {
        return Err(StoreWhy::Entry(PackWhy::Size {
            declared: input.len().widen_to::<u64>(),
            got: used.widen_to::<u64>(),
        }));
    }
    Ok(())
}

/// `delta` applied to `base` into `out`, the result refused past `most` bytes.
pub fn apply_delta<B: Allocator>(base: &[u8], delta: &[u8], most: u64, out: &mut Vec<u8, B>) -> Result<(), StoreWhy> {
    out.clear();
    let result = pack::apply(base, delta, most, blaze_own::planted::NoPlant, |chunk| out.try_extend_from_slice(chunk));
    if result.is_err() {
        out.clear();
    }
    result.map_err(StoreWhy::Entry)
}

/// A loose object's file inflated into `out` (header and body), refused past `most` bytes:
/// returns its kind and where its body starts. The bytes are checked to hash to `want`.
pub fn loose<A: Allocator + Clone>(file: &[u8], want: &Oid, most: u64, alloc: A, out: &mut Vec<u8, A>) -> Result<(Kind, usize), (u64, StoreWhy)> {
    out.clear();
    let limits = blaze_deflate::Limits { most_out: most.saturating_add(32), most_ratio: blaze_deflate::MAX_RATIO, most_header: 0 };
    let mut zlib = ZlibDecoder::new_in(limits, alloc);
    let fed = zlib.feed(file, out).map_err(|why| (zlib.stream_len(), StoreWhy::Loose(why)))?;
    let file_len = file.len().widen_to::<u64>();
    if !fed.done {
        zlib.finish().map_err(|why| (file_len, StoreWhy::Loose(why)))?;
    }
    if zlib.stream_len() != file_len {
        out.clear();
        return Err((zlib.stream_len(), StoreWhy::Entry(PackWhy::Size {
            declared: file_len,
            got: zlib.stream_len(),
        })));
    }
    let bad = (0, StoreWhy::LooseHeader);
    let nul = out.iter().take(32).position(|b| *b == 0).ok_or(bad)?;
    let header = core::str::from_utf8(&out[..nul])
        .map_err(|e| (e.valid_up_to().widen_to::<u64>(), StoreWhy::LooseHeader))?;
    let (name, size) = header.split_once(' ').ok_or(bad)?;
    let kind = [Kind::Commit, Kind::Tree, Kind::Blob, Kind::Tag].into_iter().find(|kind| kind.name() == name).ok_or(bad)?;
    if size.is_empty() || (size.len() > 1 && size.starts_with('0')) {
        return Err(bad);
    }
    let size = size.bytes().enumerate().try_fold(0u64, |n, (at, digit)| {
        let invalid = ((name.len() + 1 + at).widen_to::<u64>(), StoreWhy::LooseHeader);
        if !digit.is_ascii_digit() {
            return Err(invalid);
        }
        n.checked_mul(10).and_then(|n| n.checked_add(u64::from(digit - b'0')))
            .ok_or(invalid)
    })?;
    if size > most {
        return Err((0, StoreWhy::Entry(PackWhy::ObjectOver { size, most })));
    }
    let got = (out.len() - nul - 1).widen_to::<u64>();
    if size != got {
        return Err((0, StoreWhy::Entry(PackWhy::Size { declared: size, got })));
    }
    if blaze_sha1::digest(out) != want.0 {
        return Err((0, StoreWhy::Id { want: *want }));
    }
    Ok((kind, nul + 1))
}

/// A commit's fields that `log` and `describe` read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Commit<'c> {
    pub tree: Oid,
    /// The `parent` lines, in order, each 40 hex digits and a newline.
    parents: &'c [u8],
    /// Author timestamp in seconds since the epoch, and zone as git writes it (`+0130` is 130).
    pub authored: i64,
    pub author_zone: i32,
    /// Committer timestamp in seconds since the epoch, and zone as git writes it (`+0130` is 130).
    pub committed: i64,
    pub zone: i32,
}

/// Why a commit object was refused.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CommitWhy {
    /// A header line before `committer` is not `tree`, `parent` or `author` as git writes it.
    Header,
    /// An `author` line whose date is not `<seconds> <+|-HHMM>`.
    Author,
    /// No `committer` line, or one whose date is not `<seconds> <+|-HHMM>`.
    Committer,
}

/// Parses `<prefix><name> <email> <seconds> <+|-HHMM>` and returns `(seconds, zone)`.
fn parse_identity_date(line: &[u8], prefix: &[u8]) -> Option<(i64, i32)> {
    let line = line.strip_prefix(prefix)?;
    let close = line.iter().rposition(|b| *b == b'>')?;
    let date = core::str::from_utf8(&line[close + 1..]).ok()?;
    let (seconds, zone) = date.trim_start_matches(' ').split_once(' ')?;
    if seconds.is_empty() || seconds.len() > 18 || !seconds.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let zone_bytes = zone.as_bytes();
    if zone_bytes.len() != 5 || !matches!(zone_bytes[0], b'+' | b'-') || !zone_bytes[1..].iter().all(u8::is_ascii_digit) {
        return None;
    }
    let magnitude: i32 = zone[1..].parse().ok()?;
    let timestamp: i64 = seconds.parse().ok()?;
    let signed_zone = if zone_bytes[0] == b'-' { -magnitude } else { magnitude };
    Some((timestamp, signed_zone))
}

impl<'c> Commit<'c> {
    /// A commit object's body read (git's header order: `tree`, `parent`*, `author`,
    /// `committer`; whatever follows is not read).
    pub fn parse(body: &'c [u8]) -> Result<Commit<'c>, (u64, CommitWhy)> {
        let line_at = |at: usize| -> Option<(&'c [u8], usize)> {
            let rest = body.get(at..)?;
            let end = rest.iter().position(|b| *b == b'\n')?;
            Some((&rest[..end], at + end + 1))
        };
        let header = |at: usize| (at.widen_to::<u64>(), CommitWhy::Header);
        let (line, mut at) = line_at(0).ok_or(header(0))?;
        let tree = line.strip_prefix(b"tree ").and_then(Oid::parse_hex).ok_or(header(0))?;
        let parents_from = at;
        loop {
            let (line, next) = line_at(at).ok_or(header(at))?;
            if !line.starts_with(b"parent ") {
                break;
            }
            Oid::parse_hex(&line[7..]).ok_or(header(at))?;
            at = next;
        }
        let parents = &body[parents_from..at];
        let (line, next) = line_at(at).ok_or(header(at))?;
        if !line.starts_with(b"author ") {
            return Err(header(at));
        }
        let (authored, author_zone) = parse_identity_date(line, b"author ").ok_or((at.widen_to::<u64>(), CommitWhy::Author))?;
        let committer_at = next;
        let bad = (committer_at.widen_to::<u64>(), CommitWhy::Committer);
        let (line, _) = line_at(committer_at).ok_or(bad)?;
        let (committed, zone) = parse_identity_date(line, b"committer ").ok_or(bad)?;
        Ok(Commit { tree, parents, authored, author_zone, committed, zone })
    }

    /// The parents, in order.
    pub fn parents(&self) -> impl Iterator<Item = Oid> + 'c {
        self.parents.chunks_exact(48).map(|line| Oid::parse_hex(&line[7..47]).expect("checked by parse"))
    }
}

/// Read-only sans-IO access to one git repository's `objects/` store: loose objects and ranged
/// reads into indexed packfiles.
pub trait ObjectSource<A: Allocator> {
    /// Reads loose object `objects/<hex[0..2]>/<hex[2..40]>` into `out` (cleared first).
    /// Returns `Ok(true)` if present, `Ok(false)` if absent.
    fn read_loose(&mut self, oid: &Oid, out: &mut Vec<u8, A>) -> Result<bool, StoreWhy>;

    /// Reads `len` bytes at `offset` from pack `pack_idx` into `out` (cleared first).
    /// Returns `Ok(true)` if all `len` bytes were read, `Ok(false)` if short or absent.
    fn read_pack_range(&mut self, pack_idx: usize, offset: u64, len: u64, out: &mut Vec<u8, A>) -> Result<bool, StoreWhy>;
}

struct PackTable<'i> {
    idx: Idx<'i>,
    pack_end: u64,
    /// Sorted (offset, index row) pairs, built lazily so locating both end and expected ID
    /// is O(log n) rather than an O(n) scan per object.
    sorted_offsets: Option<cap::Vec<(u64, u32)>>,
}

impl<'a> DropWith<Alloc<'a>> for PackTable<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.sorted_offsets.drop_with(alloc);
    }
}

impl PackTable<'_> {
    fn locate(&mut self, offset: u64, storage: Alloc<'_>) -> Result<(u64, Oid), (u64, StoreWhy)> {
        if self.sorted_offsets.is_none() {
            let count = idx(self.idx.len());
            let mut offsets = crate::scratch::<(u64, u32)>(storage);
            with alloc = storage {
                offsets.try_reserve(count).map_err(|e| (0, StoreWhy::Entry(PackWhy::Alloc(e))))?;
                for at in 0..self.idx.len() {
                    offsets.push((self.idx.offset(at, self.pack_end)?, at));
                }
            }
            offsets.as_mut_slice().sort_unstable();
            for pair in offsets.as_slice().windows(2) {
                if pair[0].0 == pair[1].0 {
                    return Err((pair[1].0, StoreWhy::IdxOffset { entry: pair[1].1 }));
                }
            }
            replace_linear(&mut self.sorted_offsets, Some(LinearGuard::dismiss(offsets))).drop_with(storage);
        }
        let offsets = self.sorted_offsets.as_ref().ok_or((offset, StoreWhy::IdxShort))?.as_slice();
        let Ok(pos) = offsets.binary_search_by_key(&offset, |row| row.0) else {
            return Err((offset, StoreWhy::Entry(PackWhy::Header)));
        };
        let row = offsets[pos].1;
        let id = self.idx.id(row).first_chunk::<20>().ok_or((offset, StoreWhy::IdxShort))?;
        let end = offsets.get(pos + 1).map_or(self.pack_end, |next| next.0);
        Ok((end, Oid(*id)))
    }
}

/// On-demand object reader over a repository's loose objects and all indexed packfiles.
///
/// Only touches `.idx` tables (O(log n) lookup across packs) and ranged slices of reachable objects —
/// never scans or inflates unreachable history. Resolves both `OFS_DELTA` (within one pack) and
/// `REF_DELTA` (across any pack or loose object) iteratively within [`crate::PackLimits`], and
/// verifies every resolved object's SHA-1 against its requested [`Oid`].
pub struct ObjectDb<'i, A: Allocator> {
    packs: cap::Vec<PackTable<'i>>,
    /// Sorted coordinates into borrowed id tables, omitted for a single pack.
    locations: cap::Vec<(usize, u32)>,
    limits: crate::PackLimits,
    resolved_objects: u32,
    resolved_bytes: u64,
    /// Distinct object IDs already charged against `PackLimits::{most_objects, most_total}` so
    /// multiple tree paths referencing the same blob OID are charged only once (matching the
    /// network pack path), while distinct objects and their delta intermediates remain charged.
    charged_oids: BTreeSet<Oid, A>,
    alloc: A,
}

impl<A: Allocator> Drop for ObjectDb<'_, A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        let storage = Erased::new(&self.alloc);
        let handle = storage.handle();
        replace_linear(&mut self.locations, cap::Vec::new()).drop_with(handle);
        replace_linear(&mut self.packs, cap::Vec::new()).drop_with_each(handle, handle);
    }
}

impl<'i, A: Allocator + Copy> ObjectDb<'i, A> {
    /// Creates an object DB over `packs` (each `(raw .idx bytes, .pack byte length)`).
    /// `most_objects` bounds the total index rows, including duplicate IDs across packs.
    /// Reads independently charge each distinct resolved ID once.
    pub fn new(
        packs: &[(&'i [u8], u64)],
        limits: crate::PackLimits,
        alloc: A,
    ) -> Result<ObjectDb<'i, A>, (u64, StoreWhy)> {
        let storage = Erased::new(alloc);
        let mut parsed = crate::scratch::<PackTable<'i>>(storage.handle());
        with alloc = storage.handle() { parsed.try_reserve(packs.len()) }
            .map_err(|e| (0, StoreWhy::Entry(PackWhy::Alloc(e))))?;
        let mut remaining = limits.most_objects;
        for &(idx_bytes, pack_len) in packs {
            if pack_len < 32 {
                return Err((0, StoreWhy::Entry(PackWhy::Short)));
            }
            // Both index versions reject counts above the remaining budget at the fan-out.
            let idx = Idx::parse(idx_bytes, remaining)?;
            remaining -= idx.len();
            idx.verify_checksum()?;
            idx.verify_ordering()?;
            // No nested offsets are allocated until locate runs on a completed database.
            with alloc = storage.handle() {
                parsed.push(PackTable { idx, pack_end: pack_len - 20, sorted_offsets: None });
            }
        }
        let mut locations = crate::scratch::<(usize, u32)>(storage.handle());
        if parsed.len() > 1 {
            let count = idx(limits.most_objects - remaining);
            let tables = parsed.as_slice();
            with alloc = storage.handle() {
                locations.try_reserve(count).map_err(|e| (0, StoreWhy::Entry(PackWhy::Alloc(e))))?;
                for (pack, table) in tables.iter().enumerate() {
                    for row in 0..table.idx.len() {
                        locations.push((pack, row));
                    }
                }
            }
            // Pack order breaks ties just like a sequential search.
            locations.as_mut_slice().sort_unstable_by_key(|&(pack, row)| (tables[pack].idx.id(row), pack));
        }
        Ok(ObjectDb {
            packs: LinearGuard::dismiss(parsed),
            locations: LinearGuard::dismiss(locations),
            limits,
            resolved_objects: 0,
            resolved_bytes: 0,
            charged_oids: BTreeSet::new_in(alloc),
            alloc,
        })
    }

    fn charge_once(&mut self, oid: Oid, bytes: u64) -> Result<(), (u64, StoreWhy)> {
        if self.charged_oids.contains(&oid) {
            return Ok(());
        }
        let count = self.resolved_objects.saturating_add(1);
        if self.resolved_objects >= self.limits.most_objects {
            return Err((0, StoreWhy::Entry(PackWhy::ObjectsOver { count, most: self.limits.most_objects })));
        }
        let total = self.resolved_bytes.checked_add(bytes)
            .ok_or((0, StoreWhy::Entry(PackWhy::TotalOver { most: self.limits.most_total })))?;
        if total > self.limits.most_total {
            return Err((0, StoreWhy::Entry(PackWhy::TotalOver { most: self.limits.most_total })));
        }
        self.charged_oids.try_insert(oid).map_err(|r| (0, StoreWhy::Entry(PackWhy::Alloc(r.why))))?;
        self.resolved_objects = count;
        self.resolved_bytes = total;
        Ok(())
    }

    /// Reads object `oid` into `out` (cleared first), checking loose objects first and then all
    /// indexed packs. Verifies that the resolved bytes hash to `oid`, and charges each distinct
    /// object (including delta bases and intermediates) once against `PackLimits`. Returns
    /// `Ok(None)` when no loose object or pack index holds `oid` (reading zero packfile bytes).
    pub fn read_object<S: ObjectSource<A>>(
        &mut self,
        oid: &Oid,
        source: &mut S,
        out: &mut Vec<u8, A>,
    ) -> Result<Option<Kind>, (u64, StoreWhy)> {
        out.clear();
        let mut raw = Vec::new_in(self.alloc);
        if source.read_loose(oid, &mut raw).map_err(|why| (0, why))? {
            let mut whole = Vec::new_in(self.alloc);
            let (kind, body) = loose(&raw, oid, self.limits.most_object, self.alloc, &mut whole)?;
            let slice = whole.get(body..).ok_or((0, StoreWhy::LooseHeader))?;
            self.charge_once(*oid, slice.len().widen_to::<u64>())?;
            out.try_extend_from_slice(slice).map_err(|e| (0, StoreWhy::Entry(PackWhy::Alloc(e))))?;
            return Ok(Some(kind));
        }
        let Some((pack_idx, found)) = self.find_in_packs(oid) else {
            return Ok(None);
        };
        match self.read_packed(pack_idx, found, oid, source, out) {
            Ok(kind) => Ok(Some(kind)),
            Err(err) => {
                out.clear();
                Err(err)
            }
        }
    }

    fn find_in_packs(&self, oid: &Oid) -> Option<(usize, u32)> {
        let packs = self.packs.as_slice();
        let locations = self.locations.as_slice();
        if packs.len() == 1 {
            return match packs[0].idx.search(oid) {
                Ok(row) => Some((0, row)),
                Err(_) => None,
            };
        }
        let at = locations.partition_point(|&(pack, row)| packs[pack].idx.id(row) < &oid.0[..]);
        let &(pack, row) = locations.get(at)?;
        (packs[pack].idx.id(row) == &oid.0[..]).then_some((pack, row))
    }

    fn read_packed<S: ObjectSource<A>>(
        &mut self,
        start_pack: usize,
        found: u32,
        oid: &Oid,
        source: &mut S,
        out: &mut Vec<u8, A>,
    ) -> Result<Kind, (u64, StoreWhy)> {
        let mut cur_pack = start_pack;
        let mut cur_at = {
            let table = self.packs.as_slice().get(cur_pack).ok_or((0, StoreWhy::IdxShort))?;
            table.idx.offset(found, table.pack_end)?
        };
        let mut window = Vec::new_in(self.alloc);
        let storage = Erased::new(self.alloc);
        let mut chain = crate::scratch::<(usize, u64, EntryHead)>(storage.handle());
        let max_window = self.limits.most_object.saturating_mul(2).saturating_add(64);
        let mut seen = BTreeSet::new_in(self.alloc);

        let kind = loop {
            let fresh = seen.try_insert((cur_pack, cur_at)).map_err(|r| (cur_at, StoreWhy::Entry(PackWhy::Alloc(r.why))))?;
            if !fresh {
                return Err((cur_at, StoreWhy::Entry(PackWhy::DepthOver { most: self.limits.most_depth })));
            }
            let (head, want) = self.read_entry_window(cur_pack, cur_at, max_window, source, &mut window)?;
            if chain.is_empty() && want != *oid {
                return Err((cur_at, StoreWhy::Id { want: *oid }));
            }
            match head.base {
                Base::Whole(kind) => {
                    inflate_entry(&window, &head, self.limits.most_object, out).map_err(|why| (cur_at, why))?;
                    self.verify_and_charge(cur_at, want, kind, out)?;
                    break kind;
                }
                Base::Ofs { back } => {
                    if back == 0 {
                        return Err((cur_at, StoreWhy::Entry(PackWhy::BaseOffset { back })));
                    }
                    if chain.len() >= usize::from(self.limits.most_depth) {
                        return Err((cur_at, StoreWhy::Entry(PackWhy::DepthOver { most: self.limits.most_depth })));
                    }
                    with alloc = storage.handle() { chain.try_push((cur_pack, cur_at, head)) }
                        .map_err(|r| (cur_at, StoreWhy::Entry(PackWhy::Alloc(r.why))))?;
                    cur_at = match cur_at.checked_sub(back) {
                        Some(base) if base >= 12 => base,
                        Some(_) | None => return Err((cur_at, StoreWhy::Entry(PackWhy::BaseOffset { back }))),
                    };
                }
                Base::Ref { base } => {
                    if chain.len() >= usize::from(self.limits.most_depth) {
                        return Err((cur_at, StoreWhy::Entry(PackWhy::DepthOver { most: self.limits.most_depth })));
                    }
                    with alloc = storage.handle() { chain.try_push((cur_pack, cur_at, head)) }
                        .map_err(|r| (cur_at, StoreWhy::Entry(PackWhy::Alloc(r.why))))?;
                    // Cross-pack or loose base lookup across the entire object DB.
                    let mut loose_raw = Vec::new_in(self.alloc);
                    if source.read_loose(&base, &mut loose_raw).map_err(|why| (cur_at, why))? {
                        let mut whole = Vec::new_in(self.alloc);
                        let (kind, body) = loose(&loose_raw, &base, self.limits.most_object, self.alloc, &mut whole)?;
                        let slice = whole.get(body..).ok_or((cur_at, StoreWhy::LooseHeader))?;
                        out.clear();
                        out.try_extend_from_slice(slice).map_err(|e| (cur_at, StoreWhy::Entry(PackWhy::Alloc(e))))?;
                        self.charge_once(base, out.len().widen_to::<u64>())?;
                        break kind;
                    }
                    let Some((base_pack, base_idx)) = self.find_in_packs(&base) else {
                        return Err((cur_at, StoreWhy::Entry(PackWhy::MissingBase { base })));
                    };
                    let base_at = {
                        let table = self.packs.as_slice().get(base_pack).ok_or((cur_at, StoreWhy::IdxShort))?;
                        table.idx.offset(base_idx, table.pack_end)?
                    };
                    cur_pack = base_pack;
                    cur_at = base_at;
                }
            }
        };

        let mut delta = crate::scratch::<u8>(storage.handle());
        // This buffer trades ownership with the caller's output after each delta.
        let mut next = Vec::new_in(self.alloc);
        while let Some((delta_pack, delta_at, expected_head)) = chain.pop() {
            let (head, want) = self.read_entry_window(delta_pack, delta_at, max_window, source, &mut window)?;
            if head != expected_head {
                return Err((delta_at, StoreWhy::Entry(PackWhy::Header)));
            }
            let input = entry_input(&window, &head, self.limits.most_object).map_err(|why| (delta_at, why))?;
            let used = with alloc = storage.handle() { pack::inflate(input, 0, head.size, &mut delta) }
                .map_err(|why| (delta_at, StoreWhy::Entry(why)))?;
            check_consumed(input, used).map_err(|why| (delta_at, why))?;
            apply_delta(out, &delta, self.limits.most_object, &mut next).map_err(|why| (delta_at, why))?;
            core::mem::swap(out, &mut next);
            self.verify_and_charge(delta_at, want, kind, out)?;
        }
        Ok(kind)
    }

    fn verify_and_charge(&mut self, at: u64, want: Oid, kind: Kind, bytes: &[u8]) -> Result<(), (u64, StoreWhy)> {
        if oid_of(kind, bytes) != want {
            return Err((at, StoreWhy::Id { want }));
        }
        self.charge_once(want, bytes.len().widen_to::<u64>())
    }

    fn read_entry_window<S: ObjectSource<A>>(
        &mut self,
        pack_idx: usize,
        at: u64,
        max_window: u64,
        source: &mut S,
        window: &mut Vec<u8, A>,
    ) -> Result<(EntryHead, Oid), (u64, StoreWhy)> {
        let storage = Erased::new(self.alloc);
        let (end, want) = {
            let table = self.packs.get_mut_at(pack_idx).ok_or((at, StoreWhy::IdxShort))?;
            table.locate(at, storage.handle())?
        };
        let len = end.saturating_sub(at);
        if len == 0 || len > max_window {
            return Err((at, StoreWhy::Entry(PackWhy::ObjectOver { size: len, most: max_window })));
        }
        window.clear();
        if !source.read_pack_range(pack_idx, at, len, window).map_err(|why| (at, why))? {
            return Err((at, StoreWhy::Entry(PackWhy::Header)));
        }
        let got = window.len().widen_to::<u64>();
        if got != len {
            return Err((at, StoreWhy::Entry(PackWhy::Size { declared: len, got })));
        }
        Ok((entry_head(window).map_err(|why| (at, why))?, want))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn index_budget_counts_duplicate_rows_across_packs() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut bytes = [0u8; V1_IDS + 24 + 40];
        bytes[V1_IDS - 4..V1_IDS].copy_from_slice(&1u32.to_be_bytes());
        bytes[V1_IDS..V1_IDS + 4].copy_from_slice(&12u32.to_be_bytes());
        bytes[V1_IDS + 4..V1_IDS + 24].fill(0xff);
        let end = bytes.len() - 20;
        let checksum = blaze_sha1::digest(&bytes[..end]);
        bytes[end..].copy_from_slice(&checksum);
        let packs = [(&bytes[..], 48u64); 2];
        let mut limits = crate::PackLimits::SHIPPED;
        limits.most_objects = 2;
        let db = ObjectDb::new(&packs, limits, alloc).expect("exact index budget");
        assert_eq!(db.find_in_packs(&Oid([0xff; 20])), Some((0, 0)));
        limits.most_objects = 1;
        assert!(matches!(
            ObjectDb::new(&packs, limits, alloc),
            Err((_, StoreWhy::IdxOver { count: 1, most: 0 }))
        ));
    }

    #[test]
    fn index_coordinates_and_reverse_lookup() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut bytes = [0u8; V1_IDS + 48 + 40];
        bytes[V1_IDS - 4..V1_IDS].copy_from_slice(&2u32.to_be_bytes());
        bytes[V1_IDS..V1_IDS + 4].copy_from_slice(&32u32.to_be_bytes());
        bytes[V1_IDS + 24..V1_IDS + 28].copy_from_slice(&12u32.to_be_bytes());
        bytes[V1_IDS + 28..V1_IDS + 48].fill(7);
        let idx = Idx::parse(&bytes, 2).expect("v1");
        assert!(idx.id(u32::MAX).is_empty());
        assert!(idx.offset(2, 48).is_err());
        assert_eq!(idx.entry_end(12, 48), Ok(32));
        assert!(idx.entry_end(13, 48).is_err());
        let mut table = PackTable { idx, pack_end: 48, sorted_offsets: None };
        assert_eq!(table.locate(12, alloc), Ok((32, Oid([7; 20]))));
        assert!(table.locate(13, alloc).is_err());
        table.drop_with(alloc);
        bytes[V1_IDS..V1_IDS + 4].copy_from_slice(&12u32.to_be_bytes());
        let idx = Idx::parse(&bytes, 2).expect("v1");
        let mut duplicate = PackTable { idx, pack_end: 48, sorted_offsets: None };
        assert!(duplicate.locate(12, alloc).is_err());
        duplicate.drop_with(alloc);
        assert!(idx.entry_end(12, 48).is_err());
    }

    #[test]
    fn verify_before_charging_and_reject_trailing_stream_bytes() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut db = ObjectDb::new(&[], crate::PackLimits::SHIPPED, alloc).expect("empty database");
        let want = oid_of(Kind::Blob, b"abc");
        assert_eq!(db.verify_and_charge(12, want, Kind::Blob, b"abd"), Err((12, StoreWhy::Id { want })));
        assert_eq!(db.resolved_objects, 0);
        db.resolved_bytes = u64::MAX;
        assert!(db.verify_and_charge(12, want, Kind::Blob, b"abc").is_err());
        assert_eq!(db.resolved_objects, 0);

        let mut bytes = Vec::new_in(alloc);
        let mut out = Vec::new_in(alloc);
        blaze_deflate::zlib(b"abc", blaze_deflate::Level::Fast, alloc, &mut bytes).expect("zlib");
        let head = EntryHead { base: Base::Whole(Kind::Blob), size: 3, data: 0 };
        inflate_entry(&bytes, &head, 3, &mut out).expect("one stream");
        bytes.push(0);
        assert!(inflate_entry(&bytes, &head, 3, &mut out).is_err());
        assert!(out.is_empty());
    }
}
