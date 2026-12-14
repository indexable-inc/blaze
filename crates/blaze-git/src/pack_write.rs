//! Sans-IO Git PACK v2 writer (with `OFS_DELTA` compression), `.idx` v2 generator, and
//! thin-pack-capable unpacker into any [`ObjectStore`].
//!
//! 100% wire-compatible with `git index-pack`, `git unpack-objects`, `git-upload-pack`, and
//! `git-receive-pack`, using `blaze-deflate` (zlib + CRC-32) and `blaze-sha1` with
//! zero `std` and zero third-party crates.

#![blaze::sans_io]

use blaze_deflate::{Crc32, Level as DeflateLevel, ZlibEncoder};
use blaze_git_fetch::{
    Kind as ObjectKind, Oid, PackLimits, oid_of,
    store::{self, Base},
};
use blaze_hash::BuildKeyHasher;
use blaze_hash::cap::Map;
use blaze_own::cap::Vec as CapVec;
use blaze_sha1::Sha1;
use blaze_own::{
    AVec, Alloc, Vec,
    planted::{NoPlant, Planted},
};

use crate::{
    ErrorKind, GitError, GitFile,
    guarded::{Guarded, Scratch, guard},
    merkle::{
        B3CommitInput, B3Id, B3TagInput, B3TreeBuildEntry, DualAsGitStore, DualObjectStore,
        blob_dual_id, encode_b3_tree_into_planted, gitlink_b3,
    },
    objects::TreeIter,
    plant::GitEnginePlant,
    storage::{ObjectStore, parse_tag},
};

/// Options controlling [`write_pack_from_store`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PackWriteOpts {
    /// Emit `OFS_DELTA` entries when a smaller delta exists against a recent same-kind base.
    pub use_ofs_delta: bool,
    /// Zlib compression effort (`Level::Fast` for low latency on macOS/LAN).
    pub deflate_level: DeflateLevel,
    /// Maximum objects allowed in one pack.
    pub most_objects: u32,
}

struct LastBase<'a> {
    offset: u64,
    bytes: Guarded<'a, CapVec<u8>>,
}

struct RawEntry<'a> {
    offset: u64,
    base: Base,
    inflated: Guarded<'a, CapVec<u8>>,
    resolved: Option<(ObjectKind, Oid)>,
}

struct RawDualEntry<'a> {
    offset: u64,
    base: Base,
    inflated: Guarded<'a, CapVec<u8>>,
    resolved: Option<(ObjectKind, Oid)>,
}

struct PendingObj<'a> {
    oid: Oid,
    kind: ObjectKind,
    body: Guarded<'a, CapVec<u8>>,
    closed: bool,
}

impl PackWriteOpts {
    pub const FAST: PackWriteOpts = PackWriteOpts {
        use_ofs_delta: true,
        deflate_level: DeflateLevel::Fast,
        most_objects: 2_000_000,
    };
}

/// Metadata for one entry written into a PACK v2 stream (used to generate `.idx` v2).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WrittenPackEntry {
    pub oid: Oid,
    pub offset: u64,
    pub crc32: u32,
}

fn kind_to_pack_num(kind: ObjectKind) -> u8 {
    match kind {
        ObjectKind::Commit => 1,
        ObjectKind::Tree => 2,
        ObjectKind::Blob => 3,
        ObjectKind::Tag => 4,
    }
}

/// Encodes Git's variable-length pack entry header: type (3 bits) + uncompressed size.
fn pack_entry_header(type_num: u8, mut size: u64, out: &mut [u8; 10]) -> &[u8] {
    let mut byte = ((type_num & 0x07) << 4) | ((size & 0x0f) as u8);
    size >>= 4;
    let mut len = 0;
    while size > 0 {
        out[len] = byte | 0x80;
        len += 1;
        byte = (size & 0x7f) as u8;
        size >>= 7;
    }
    out[len] = byte;
    &out[..=len]
}

/// Encodes Git's `OFS_DELTA` negative offset encoding (`((back + 1) << 7) | low` in reverse).
fn ofs_back(mut back: u64, buf: &mut [u8; 10]) -> &[u8] {
    let mut pos = buf.len() - 1;
    buf[pos] = (back & 0x7f) as u8;
    back >>= 7;
    while back > 0 {
        back -= 1;
        pos -= 1;
        buf[pos] = 0x80 | ((back & 0x7f) as u8);
        back >>= 7;
    }
    &buf[pos..]
}


/// Encodes a standard Git binary delta transforming `base` into `target`.
///
/// Uses a fast 16-byte block hash index over `base` so encoding runs in O(|base| + |target|)
/// time with zero recursion. Returns `None` if the resulting delta is not smaller than `target`.
pub fn encode_delta(
    base: &[u8],
    target: &[u8],
    out: &mut CapVec<u8>,
) -> bool using alloc: Alloc<'_> {
    const BLOCK: usize = 16;
    if base.len() < BLOCK || target.len() < BLOCK || base.len() > (16 << 20) || target.len() > (16 << 20)
    {
        return false;
    }
    out.clear();
    // The delta's base and target sizes: unsigned LEB128 (the entry header and `OFS_DELTA`
    // above are git's own forms).
    let (base_size, base_size_len) = blaze_leb128::encode_u64(base.len() as u64);
    let (target_size, target_size_len) = blaze_leb128::encode_u64(target.len() as u64);
    out.extend_from_slice(&base_size[..base_size_len]);
    out.extend_from_slice(&target_size[..target_size_len]);

    // Index non-overlapping 16-byte chunks of `base` by a fast 64-bit fingerprint.
    let mut index = guard(Map::with_capacity((base.len() / BLOCK).min(65_536)), alloc);
    let mut bpos = 0usize;
    while bpos + BLOCK <= base.len() {
        let h = hash16(&base[bpos..bpos + BLOCK]);
        if !index.0.contains_key(&h) {
            index.0.insert(h, bpos as u32);
        }
        bpos += BLOCK;
    }

    let mut pending_lit_start = 0usize;
    let mut pending_lit_len = 0usize;
    let mut tpos = 0usize;

    while tpos < target.len() {
        if out.len() + pending_lit_len >= target.len() {
            return false;
        }
        if tpos + BLOCK <= target.len() {
            let h = hash16(&target[tpos..tpos + BLOCK]);
            if let Some(&b_off_u32) = index.0.get(&h) {
                let mut b_off = b_off_u32 as usize;
                if &base[b_off..b_off + BLOCK] == &target[tpos..tpos + BLOCK] {
                    // Extend match backwards into pending literals!
                    let mut back = 0usize;
                    while back < pending_lit_len
                        && b_off > 0
                        && base[b_off - 1] == target[tpos - 1]
                    {
                        b_off -= 1;
                        tpos -= 1;
                        back += 1;
                    }
                    pending_lit_len -= back;
                    flush_insert(target, pending_lit_start, pending_lit_len, out);
                    pending_lit_len = 0;

                    // Extend match forwards up to 0x10000 bytes (single copy instruction).
                    let mut mlen = BLOCK + back;
                    while mlen < 0x10000
                        && b_off + mlen < base.len()
                        && tpos + mlen < target.len()
                        && base[b_off + mlen] == target[tpos + mlen]
                    {
                        mlen += 1;
                    }
                    emit_copy(b_off as u32, mlen as u32, out);
                    tpos += mlen;
                    pending_lit_start = tpos;
                    continue;
                }
            }
        }
        if pending_lit_len == 0 {
            pending_lit_start = tpos;
        }
        pending_lit_len += 1;
        tpos += 1;
    }
    flush_insert(target, pending_lit_start, pending_lit_len, out);
    out.len() + 8 < target.len()
}

#[inline]
fn hash16(b: &[u8]) -> u64 {
    let lo = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
    let hi = u64::from_le_bytes([b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]]);
    lo.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ hi.rotate_left(29).wrapping_mul(0xBF58_476D_1CE4_E5B9)
}

fn flush_insert(target: &[u8], mut start: usize, mut len: usize, out: &mut CapVec<u8>)
using alloc: Alloc<'_> {
    while len > 0 {
        let take = len.min(127);
        out.push(take as u8);
        out.extend_from_slice(&target[start..start + take]);
        start += take;
        len -= take;
    }
}

fn emit_copy(offset: u32, size: u32, out: &mut CapVec<u8>) using alloc: Alloc<'_> {
    let mut cmd: u8 = 0x80;
    let mut extra = [0u8; 7];
    let mut elen = 0usize;

    if offset & 0x0000_00ff != 0 {
        cmd |= 0x01;
        extra[elen] = (offset & 0xff) as u8;
        elen += 1;
    }
    if offset & 0x0000_ff00 != 0 {
        cmd |= 0x02;
        extra[elen] = ((offset >> 8) & 0xff) as u8;
        elen += 1;
    }
    if offset & 0x00ff_0000 != 0 {
        cmd |= 0x04;
        extra[elen] = ((offset >> 16) & 0xff) as u8;
        elen += 1;
    }
    if offset & 0xff00_0000 != 0 {
        cmd |= 0x08;
        extra[elen] = ((offset >> 24) & 0xff) as u8;
        elen += 1;
    }

    let enc_size = if size == 0x10000 { 0 } else { size };
    if enc_size & 0x0000_00ff != 0 {
        cmd |= 0x10;
        extra[elen] = (enc_size & 0xff) as u8;
        elen += 1;
    }
    if enc_size & 0x0000_ff00 != 0 {
        cmd |= 0x20;
        extra[elen] = ((enc_size >> 8) & 0xff) as u8;
        elen += 1;
    }
    if enc_size & 0x00ff_0000 != 0 {
        cmd |= 0x40;
        extra[elen] = ((enc_size >> 16) & 0xff) as u8;
        elen += 1;
    }

    out.push(cmd);
    out.extend_from_slice(&extra[..elen]);
}

/// One chunk of encoded PACK v2 entries produced independently on a worker thread (offsets are
/// chunk-relative and rebased by [`assemble_pack_from_chunks`]).
pub struct EncodedPackChunk<'a> {
    pub bytes: AVec<'a, u8>,
    pub entries: AVec<'a, WrittenPackEntry>,
}

/// Encodes an ordered slice of unique `oids` into a self-contained PACK v2 chunk (with intra-
/// chunk `OFS_DELTA` and `blaze-deflate` zlib compression) so a multi-core driver can encode
/// disjoint OID slices concurrently across all cores over a read-only mmap store and stitch them
/// deterministically via [`assemble_pack_from_chunks`].
pub fn encode_pack_chunk<'a, S: ObjectStore<'a> + ?Sized>(
    store: &S,
    oids: &[Oid],
    opts: PackWriteOpts,
    alloc: Alloc<'a>,
) -> Result<EncodedPackChunk<'a>, GitError> {
    let mut out = Vec::new_in(alloc);
    let mut entries: AVec<'a, WrittenPackEntry> = Vec::with_capacity_in(oids.len(), alloc);
    let mut body = with alloc = alloc { Scratch::new() };
    let mut delta_buf = with alloc = alloc { Scratch::new() };

    let mut last_blob: Option<LastBase<'a>> = None;
    let mut last_tree: Option<LastBase<'a>> = None;
    let mut header = [0; 10];

    for &oid in oids {
        let Some(kind) = (with alloc = alloc { store.read_object_into(&oid, &mut body) })? else {
            return Err(GitError {
                file: GitFile::PackWrite,
                at: out.len() as u64,
                kind: ErrorKind::ObjectMissing(oid),
            });
        };
        let entry_start = out.len();

        let mut wrote_delta = false;
        if opts.use_ofs_delta && body.len() >= 64 {
            let cand = match kind {
                ObjectKind::Blob => last_blob.as_ref(),
                ObjectKind::Tree => last_tree.as_ref(),
                _ => None,
            };
            if let Some(base) = cand
                && (with alloc = alloc { encode_delta(&base.bytes.0, &body, &mut delta_buf) })
            {
                // Chunk-relative backward distance equals final pack backward distance!
                let back = (entry_start as u64) - base.offset;
                out.extend_from_slice(pack_entry_header(6, delta_buf.len() as u64, &mut header));
                out.extend_from_slice(ofs_back(back, &mut header));
                zlib_append(&delta_buf, opts.deflate_level, alloc, &mut out)?;
                wrote_delta = true;
            }
        }

        if !wrote_delta {
            out.extend_from_slice(pack_entry_header(kind_to_pack_num(kind), body.len() as u64, &mut header));
            zlib_append(&body, opts.deflate_level, alloc, &mut out)?;
            if opts.use_ofs_delta && body.len() <= (4 << 20) {
                let slot = match kind {
                    ObjectKind::Blob => Some(&mut last_blob),
                    ObjectKind::Tree => Some(&mut last_tree),
                    _ => None,
                };
                if let Some(slot) = slot {
                    let saved = with alloc = alloc { guard(CapVec::from_slice(&body), alloc) };
                    *slot = Some(LastBase { offset: entry_start as u64, bytes: saved });
                }
            }
        }

        let mut crc = Crc32::new();
        crc.update(&out[entry_start..]);
        entries.push(WrittenPackEntry { oid, offset: entry_start as u64, crc32: crc.finish() });
    }

    Ok(EncodedPackChunk { bytes: out, entries })
}

/// Assembles pre-encoded [`EncodedPackChunk`]s (produced in parallel across worker threads) into
/// one valid Git PACK v2 stream with trailing SHA-1 checksum and rebased `.idx` entry offsets.
pub fn assemble_pack_from_chunks<'a>(
    chunks: &[(&[u8], &[WrittenPackEntry])],
    most_objects: u32,
    alloc: Alloc<'a>,
    out: &mut AVec<'a, u8>,
) -> Result<AVec<'a, WrittenPackEntry>, GitError> {
    out.clear();
    let total_entries: usize = chunks.iter().map(|(_, e)| e.len()).sum();
    let count = u32::try_from(total_entries).map_err(|_| GitError {
        file: GitFile::PackWrite,
        at: 0,
        kind: ErrorKind::BudgetExceeded,
    })?;
    if count > most_objects {
        return Err(GitError {
            file: GitFile::PackWrite,
            at: 0,
            kind: ErrorKind::TooManyEntries { count, most: most_objects },
        });
    }
    let total_bytes: usize = 12 + chunks.iter().map(|(b, _)| b.len()).sum::<usize>() + 20;
    out.reserve(total_bytes);

    out.extend_from_slice(b"PACK");
    out.extend_from_slice(&2u32.to_be_bytes());
    out.extend_from_slice(&count.to_be_bytes());

    let mut entries = Vec::with_capacity_in(total_entries, alloc);
    for &(chunk_bytes, chunk_entries) in chunks {
        let base_off = out.len() as u64;
        out.extend_from_slice(chunk_bytes);
        for e in chunk_entries {
            entries.push(WrittenPackEntry {
                oid: e.oid,
                offset: base_off + e.offset,
                crc32: e.crc32,
            });
        }
    }
    let trailer = blaze_sha1::digest(out);
    out.extend_from_slice(&trailer);
    Ok(entries)
}

/// Writes a valid Git PACK v2 stream containing `oids` read from `store` into `out` (cleared
/// first), returning the per-entry `(oid, offset, crc32)` table for optional `.idx` v2 generation.
pub fn write_pack_from_store<'a, S: ObjectStore<'a> + ?Sized>(
    store: &S,
    oids: &[Oid],
    opts: PackWriteOpts,
    alloc: Alloc<'a>,
    out: &mut AVec<'a, u8>,
) -> Result<AVec<'a, WrittenPackEntry>, GitError> {
    write_pack_from_store_planted(store, oids, opts, alloc, out, NoPlant)
}

pub fn write_pack_from_store_planted<'a, S: ObjectStore<'a> + ?Sized, P: Planted<GitEnginePlant>>(
    store: &S,
    oids: &[Oid],
    opts: PackWriteOpts,
    alloc: Alloc<'a>,
    out: &mut AVec<'a, u8>,
    plant: P,
) -> Result<AVec<'a, WrittenPackEntry>, GitError> {
    out.clear();
    // Deduplicate OIDs preserving order.
    let mut seen = with alloc = alloc {
        guard(Map::with_capacity_and_hasher(oids.len(), BuildKeyHasher::default()), alloc)
    };
    let mut uniq = with alloc = alloc { Scratch::with_capacity(oids.len()) };
    for &oid in oids {
        if !seen.0.contains_key(&oid) {
            with alloc = alloc { seen.0.insert(oid, ()); }
            with alloc = alloc { uniq.push(oid); }
        }
    }
    let count = u32::try_from(uniq.len()).map_err(|_| GitError {
        file: GitFile::PackWrite,
        at: 0,
        kind: ErrorKind::BudgetExceeded,
    })?;
    if count > opts.most_objects {
        return Err(GitError {
            file: GitFile::PackWrite,
            at: 0,
            kind: ErrorKind::TooManyEntries { count, most: opts.most_objects },
        });
    }

    out.extend_from_slice(b"PACK");
    out.extend_from_slice(&2u32.to_be_bytes());
    out.extend_from_slice(&count.to_be_bytes());

    let mut entries: AVec<'a, WrittenPackEntry> = Vec::with_capacity_in(uniq.len(), alloc);
    let mut body = with alloc = alloc { Scratch::new() };
    let mut delta_buf = with alloc = alloc { Scratch::new() };

    // Keep the most recent whole object per kind as a quick OFS_DELTA candidate.
    let mut last_blob: Option<LastBase<'a>> = None;
    let mut last_tree: Option<LastBase<'a>> = None;
    let mut header = [0; 10];

    for &oid in uniq.iter() {
        let Some(kind) = (with alloc = alloc { store.read_object_into(&oid, &mut body) })? else {
            return Err(GitError {
                file: GitFile::PackWrite,
                at: out.len() as u64,
                kind: ErrorKind::ObjectMissing(oid),
            });
        };
        let entry_start = out.len();

        let mut wrote_delta = false;
        if opts.use_ofs_delta && body.len() >= 64 {
            let cand = match kind {
                ObjectKind::Blob => last_blob.as_ref(),
                ObjectKind::Tree => last_tree.as_ref(),
                _ => None,
            };
            if let Some(base) = cand
                && (with alloc = alloc { encode_delta(&base.bytes.0, &body, &mut delta_buf) })
            {
                let back = (entry_start as u64) - base.offset;
                out.extend_from_slice(pack_entry_header(6, delta_buf.len() as u64, &mut header));
                out.extend_from_slice(ofs_back(back, &mut header));
                zlib_append(&delta_buf, opts.deflate_level, alloc, out)?;
                wrote_delta = true;
            }
        }

        if !wrote_delta {
            out.extend_from_slice(pack_entry_header(kind_to_pack_num(kind), body.len() as u64, &mut header));
            zlib_append(&body, opts.deflate_level, alloc, out)?;
            if opts.use_ofs_delta && body.len() <= (4 << 20) {
                let slot = match kind {
                    ObjectKind::Blob => Some(&mut last_blob),
                    ObjectKind::Tree => Some(&mut last_tree),
                    _ => None,
                };
                if let Some(slot) = slot {
                    let saved = with alloc = alloc { guard(CapVec::from_slice(&body), alloc) };
                    *slot = Some(LastBase { offset: entry_start as u64, bytes: saved });
                }
            }
        }

        let mut crc = Crc32::new();
        crc.update(&out[entry_start..]);
        entries.push(WrittenPackEntry { oid, offset: entry_start as u64, crc32: crc.finish() });
    }

    let mut trailer = blaze_sha1::digest(out);
    if plant.has(GitEnginePlant::CorruptPackTrailer) {
        trailer[0] ^= 0xff;
    }
    out.extend_from_slice(&trailer);
    Ok(entries)
}

fn zlib_append<'a>(
    input: &[u8],
    level: DeflateLevel,
    alloc: Alloc<'a>,
    out: &mut AVec<'a, u8>,
) -> Result<(), GitError> {
    let mut enc = ZlibEncoder::new_in(level, alloc);
    enc.write(input, out).map_err(|_| GitError {
        file: GitFile::PackWrite,
        at: out.len() as u64,
        kind: ErrorKind::Compression,
    })?;
    enc.finish(out).map_err(|_| GitError {
        file: GitFile::PackWrite,
        at: out.len() as u64,
        kind: ErrorKind::Compression,
    })
}

/// Encodes one Git loose object (`"<kind> <len>\0<body>"`, zlib-compressed) into `out` and
/// returns its exact SHA-1 [`Oid`].
pub fn encode_loose_object<'a>(
    kind: ObjectKind,
    body: &[u8],
    alloc: Alloc<'a>,
    out: &mut AVec<'a, u8>,
) -> Result<Oid, GitError> {
    let kind_str = match kind {
        ObjectKind::Commit => b"commit".as_slice(),
        ObjectKind::Tree => b"tree".as_slice(),
        ObjectKind::Blob => b"blob".as_slice(),
        ObjectKind::Tag => b"tag".as_slice(),
    };
    let mut len_buf = [0u8; 24];
    let len_slice = format_usize_dec(body.len(), &mut len_buf);
    let raw = with alloc = alloc {
        let mut raw = Scratch::with_capacity(kind_str.len() + 1 + len_slice.len() + 1 + body.len());
        raw.extend_from_slice(kind_str);
        raw.push(b' ');
        raw.extend_from_slice(len_slice);
        raw.push(0);
        raw.extend_from_slice(body);
        raw
    };
    let oid = Oid(blaze_sha1::digest(&raw));
    out.clear();
    zlib_append(&raw, DeflateLevel::Fast, alloc, out)?;
    Ok(oid)
}

fn format_usize_dec(mut n: usize, buf: &mut [u8; 24]) -> &[u8] {
    let mut i = buf.len();
    if n == 0 {
        i -= 1;
        buf[i] = b'0';
        return &buf[i..];
    }
    while n > 0 {
        i -= 1;
        buf[i] = b'0' + (n % 10) as u8;
        n /= 10;
    }
    &buf[i..]
}

/// Generates a standard Git `.idx` version 2 pack index for `pack_bytes` and `entries`
/// (produced by [`write_pack_from_store`]).
pub fn write_pack_index_v2<'a>(
    pack_bytes: &[u8],
    entries: &[WrittenPackEntry],
    alloc: Alloc<'a>,
    out: &mut AVec<'a, u8>,
) -> Result<(), GitError> {
    if pack_bytes.len() < 32 {
        return Err(GitError { file: GitFile::PackWrite, at: 0, kind: ErrorKind::Malformed });
    }
    let pack_sha = &pack_bytes[pack_bytes.len() - 20..];

    let mut sorted = with alloc = alloc {
        let mut sorted = Scratch::with_capacity(entries.len());
        sorted.extend_from_iter(entries.iter().enumerate());
        sorted
    };
    sorted.sort_unstable_by_key(|&(index, entry)| (entry.oid, index));

    out.clear();
    out.extend_from_slice(&[0xff, b't', b'O', b'c']);
    out.extend_from_slice(&2u32.to_be_bytes());

    // 256-entry fanout.
    let mut running = 0u32;
    let mut idx = 0usize;
    for byte in 0..256usize {
        while idx < sorted.len() && usize::from(sorted[idx].1.oid.0[0]) <= byte {
            running += 1;
            idx += 1;
        }
        out.extend_from_slice(&running.to_be_bytes());
    }
    // Sorted OIDs.
    for &(_, e) in sorted.iter() {
        out.extend_from_slice(&e.oid.0);
    }
    // CRC-32 per entry.
    for &(_, e) in sorted.iter() {
        out.extend_from_slice(&e.crc32.to_be_bytes());
    }
    // 4-byte offsets + optional 8-byte large offsets.
    let mut large_offsets = with alloc = alloc { Scratch::new() };
    for &(_, e) in sorted.iter() {
        if e.offset < 0x8000_0000 {
            out.extend_from_slice(&(e.offset as u32).to_be_bytes());
        } else {
            let lidx = large_offsets.len() as u32;
            with alloc = alloc { large_offsets.push(e.offset); }
            out.extend_from_slice(&(0x8000_0000 | lidx).to_be_bytes());
        }
    }
    for loff in large_offsets.iter() {
        out.extend_from_slice(&loff.to_be_bytes());
    }
    out.extend_from_slice(pack_sha);
    let idx_sha = blaze_sha1::digest(out);
    out.extend_from_slice(&idx_sha);
    Ok(())
}

/// Statistics returned by [`unpack_pack_into_store`].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct UnpackStats {
    pub objects_unpacked: u32,
    pub deltas_resolved: u32,
    pub thin_bases_used: u32,
}

/// Unpacks a Git PACK v2/v3 stream directly into any [`ObjectStore`], supporting BOTH self-
/// contained packs AND thin packs (whose `REF_DELTA` bases already exist in `store`).
///
/// Verifies the trailing PACK SHA-1 checksum and computes/verifies every unpacked object's SHA-1.
pub fn unpack_pack_into_store<'a, S: ObjectStore<'a> + ?Sized>(
    pack: &[u8],
    store: &mut S,
    limits: PackLimits,
    alloc: Alloc<'a>,
) -> Result<UnpackStats, GitError> {
    unpack_pack_into_store_planted(pack, store, limits, alloc, NoPlant)
}

pub fn unpack_pack_into_store_planted<'a, S: ObjectStore<'a> + ?Sized, P: Planted<GitEnginePlant>>(
    pack: &[u8],
    store: &mut S,
    limits: PackLimits,
    alloc: Alloc<'a>,
    plant: P,
) -> Result<UnpackStats, GitError> {
    if pack.len() < 32 || &pack[0..4] != b"PACK" {
        return Err(GitError { file: GitFile::PackWrite, at: 0, kind: ErrorKind::Malformed });
    }
    let version = u32::from_be_bytes([pack[4], pack[5], pack[6], pack[7]]);
    if version != 2 && version != 3 {
        return Err(GitError {
            file: GitFile::PackWrite,
            at: 4,
            kind: ErrorKind::UnsupportedVersion(version),
        });
    }
    let count = u32::from_be_bytes([pack[8], pack[9], pack[10], pack[11]]);
    if count > limits.most_objects {
        return Err(GitError {
            file: GitFile::PackWrite,
            at: 8,
            kind: ErrorKind::TooManyEntries { count, most: limits.most_objects },
        });
    }

    // Verify trailing 20-byte SHA-1 checksum over pack[..len-20].
    let body_end = pack.len() - 20;
    let mut h = Sha1::new();
    h.update(&pack[..body_end]);
    if h.finish() != pack[body_end..] {
        return Err(GitError {
            file: GitFile::PackWrite,
            at: body_end as u64,
            kind: ErrorKind::ChecksumMismatch,
        });
    }

    let mut entries = with alloc = alloc { Scratch::with_capacity(count as usize) };
    let mut by_offset = with alloc = alloc {
        guard(Map::with_capacity(count as usize), alloc)
    };

    let mut pos = 12usize;
    let mut total_bytes = 0u64;
    let mut stats = UnpackStats::default();
    let mut inflated = Vec::new_in(alloc);

    for i in 0..count as usize {
        if pos >= body_end {
            return Err(GitError {
                file: GitFile::PackWrite,
                at: pos as u64,
                kind: ErrorKind::Malformed,
            });
        }
        let entry_offset = pos as u64;
        let window = &pack[pos..body_end];
        let head = store::entry_head(window).map_err(|why| GitError {
            file: GitFile::PackWrite,
            at: entry_offset,
            kind: ErrorKind::ObjectStore(why),
        })?;
        if head.size > limits.most_object {
            return Err(GitError {
                file: GitFile::PackWrite,
                at: entry_offset,
                kind: ErrorKind::BudgetExceeded,
            });
        }
        inflated.clear();
        let zlimits = blaze_deflate::Limits {
            most_out: head.size,
            most_ratio: blaze_deflate::MAX_RATIO,
            most_header: 0,
        };
        let consumed =
            blaze_deflate::unzlib_prefix(&window[head.data..], zlimits, alloc, &mut inflated)
                .map_err(|_| GitError {
                    file: GitFile::PackWrite,
                    at: entry_offset + head.data as u64,
                    kind: ErrorKind::Compression,
                })?;
        if inflated.len() as u64 != head.size {
            return Err(GitError {
                file: GitFile::PackWrite,
                at: entry_offset,
                kind: ErrorKind::Malformed,
            });
        }
        pos += head.data + consumed;

        let resolved = match head.base {
            Base::Whole(kind) => {
                total_bytes = total_bytes.saturating_add(inflated.len() as u64);
                if total_bytes > limits.most_total {
                    return Err(GitError {
                        file: GitFile::PackWrite,
                        at: entry_offset,
                        kind: ErrorKind::BudgetExceeded,
                    });
                }
                let oid = store.write_object(kind, &inflated)?;
                if !plant.has(GitEnginePlant::SkipPackOidVerify) && oid_of(kind, &inflated) != oid {
                    return Err(GitError {
                        file: GitFile::PackWrite,
                        at: entry_offset,
                        kind: ErrorKind::ChecksumMismatch,
                    });
                }
                stats.objects_unpacked += 1;
                Some((kind, oid))
            }
            Base::Ofs { .. } | Base::Ref { .. } => None,
        };
        with alloc = alloc {
            let delta = if resolved.is_none() {
                guard(CapVec::from_slice(&inflated), alloc)
            } else {
                guard(CapVec::new(), alloc)
            };
            by_offset.0.insert(entry_offset, i);
            entries.push(RawEntry { offset: entry_offset, base: head.base, inflated: delta, resolved });
        }
    }
    drop(inflated);

    if pos != body_end {
        return Err(GitError {
            file: GitFile::PackWrite,
            at: pos as u64,
            kind: ErrorKind::Malformed,
        });
    }

    // Resolve all OFS_DELTA and REF_DELTA entries iteratively in rounds (bounded by most_depth).
    let mut base_buf = with alloc = alloc { Scratch::new() };
    let mut result_buf = Vec::new_in(alloc);
    let mut unresolved = entries.iter().filter(|e| e.resolved.is_none()).count();
    let mut round = 0u16;

    while unresolved > 0 {
        round += 1;
        if round > limits.most_depth {
            return Err(GitError {
                file: GitFile::PackWrite,
                at: 0,
                kind: ErrorKind::DepthExceeded { most: limits.most_depth },
            });
        }
        let mut progressed = 0usize;
        for i in 0..entries.len() {
            if entries[i].resolved.is_some() {
                continue;
            }
            let base_oid_opt: Option<(Oid, bool)> = match entries[i].base {
                Base::Whole(_) => continue,
                Base::Ofs { back } => {
                    let Some(target_off) = entries[i].offset.checked_sub(back) else {
                        return Err(GitError {
                            file: GitFile::PackWrite,
                            at: entries[i].offset,
                            kind: ErrorKind::Malformed,
                        });
                    };
                    let Some(&base_idx) = by_offset.0.get(&target_off) else {
                        return Err(GitError {
                            file: GitFile::PackWrite,
                            at: entries[i].offset,
                            kind: ErrorKind::Malformed,
                        });
                    };
                    entries[base_idx].resolved.map(|(_, oid)| (oid, false))
                }
                Base::Ref { base } => {
                    if store.has_object(&base) {
                        Some((base, true))
                    } else {
                        None
                    }
                }
            };

            let Some((base_oid, is_thin_ref)) = base_oid_opt else {
                continue;
            };
            let Some(kind) = (with alloc = alloc {
                store.read_object_into(&base_oid, &mut base_buf)
            })? else {
                return Err(GitError {
                    file: GitFile::PackWrite,
                    at: entries[i].offset,
                    kind: ErrorKind::ObjectMissing(base_oid),
                });
            };
            store::apply_delta(&base_buf, &entries[i].inflated.0, limits.most_object, &mut result_buf)
                .map_err(|why| GitError {
                    file: GitFile::PackWrite,
                    at: entries[i].offset,
                    kind: ErrorKind::ObjectStore(why),
                })?;
            total_bytes = total_bytes.saturating_add(result_buf.len() as u64);
            if total_bytes > limits.most_total {
                return Err(GitError {
                    file: GitFile::PackWrite,
                    at: entries[i].offset,
                    kind: ErrorKind::BudgetExceeded,
                });
            }
            let oid = store.write_object(kind, &result_buf)?;
            entries[i].inflated.0.clear();
            entries[i].resolved = Some((kind, oid));
            stats.objects_unpacked += 1;
            stats.deltas_resolved += 1;
            if is_thin_ref {
                stats.thin_bases_used += 1;
            }
            unresolved -= 1;
            progressed += 1;
        }
        if progressed == 0 {
            return Err(GitError {
                file: GitFile::PackWrite,
                at: 0,
                kind: ErrorKind::Malformed,
            });
        }
    }

    Ok(stats)
}

/// Statistics returned by [`unpack_pack_into_dual_store`].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct DualUnpackStats {
    pub objects_unpacked: u32,
    pub blobs_unpacked: u32,
    pub trees_unpacked: u32,
    pub commits_unpacked: u32,
    pub tags_unpacked: u32,
    pub deltas_resolved: u32,
    pub thin_bases_used: u32,
}

/// 2-pass streaming Git PACK v2/v3 ingest directly into any [`DualObjectStore`]:
/// - **Pass 1**: verifies pack SHA-1 trailer, inflates/resolves every object & delta, and
///   immediately dual-hashes (`file_b3` + SHA-1) and persists blobs while bytes are hot in L1.
/// - **Pass 2**: topologically closes trees (translating Git `TreeIter` entries into canonical
///   `B3Tree`s with exact `(child_b3, child_sha1)`), commits (preserving extra headers verbatim),
///   and annotated tags.
pub fn unpack_pack_into_dual_store<'a, S: DualObjectStore<'a> + ?Sized>(
    pack: &[u8],
    store: &mut S,
    limits: PackLimits,
    alloc: Alloc<'a>,
) -> Result<DualUnpackStats, GitError> {
    unpack_pack_into_dual_store_planted(pack, store, limits, alloc, NoPlant)
}

pub fn unpack_pack_into_dual_store_planted<'a, S: DualObjectStore<'a> + ?Sized, P: Planted<GitEnginePlant>>(
    pack: &[u8],
    store: &mut S,
    limits: PackLimits,
    alloc: Alloc<'a>,
    plant: P,
) -> Result<DualUnpackStats, GitError> {
    if pack.len() < 32 || &pack[0..4] != b"PACK" {
        return Err(GitError { file: GitFile::PackWrite, at: 0, kind: ErrorKind::Malformed });
    }
    let version = u32::from_be_bytes([pack[4], pack[5], pack[6], pack[7]]);
    if version != 2 && version != 3 {
        return Err(GitError {
            file: GitFile::PackWrite,
            at: 4,
            kind: ErrorKind::UnsupportedVersion(version),
        });
    }
    let count = u32::from_be_bytes([pack[8], pack[9], pack[10], pack[11]]);
    if count > limits.most_objects {
        return Err(GitError {
            file: GitFile::PackWrite,
            at: 8,
            kind: ErrorKind::TooManyEntries { count, most: limits.most_objects },
        });
    }

    let body_end = pack.len() - 20;
    let mut h = Sha1::new();
    h.update(&pack[..body_end]);
    if h.finish() != pack[body_end..] {
        return Err(GitError {
            file: GitFile::PackWrite,
            at: body_end as u64,
            kind: ErrorKind::ChecksumMismatch,
        });
    }

    let mut entries = with alloc = alloc { Scratch::with_capacity(count as usize) };
    let mut by_offset = with alloc = alloc {
        guard(Map::with_capacity(count as usize), alloc)
    };
    let mut pending_non_blobs = with alloc = alloc { Scratch::new() };
    let mut pending_by_oid = with alloc = alloc {
        guard(Map::<Oid, usize, _>::with_hasher(BuildKeyHasher::default()), alloc)
    };

    // Local cache of `(b3, subtree_files, subtree_bytes)` for blobs and already-closed trees.
    let mut child_meta = with alloc = alloc {
        let map = Map::<Oid, (B3Id, u32, u64), _>::with_capacity_and_hasher(
            count as usize,
            BuildKeyHasher::default(),
        );
        guard(map, alloc)
    };

    let mut pos = 12usize;
    let mut total_bytes = 0u64;
    let mut stats = DualUnpackStats::default();
    let mut inflated = Vec::new_in(alloc);

    // Pass 1a: inflate all entries; dual-hash & store whole blobs immediately!
    for i in 0..count as usize {
        if pos >= body_end {
            return Err(GitError {
                file: GitFile::PackWrite,
                at: pos as u64,
                kind: ErrorKind::Malformed,
            });
        }
        let entry_offset = pos as u64;
        let window = &pack[pos..body_end];
        let head = store::entry_head(window).map_err(|why| GitError {
            file: GitFile::PackWrite,
            at: entry_offset,
            kind: ErrorKind::ObjectStore(why),
        })?;
        if head.size > limits.most_object {
            return Err(GitError {
                file: GitFile::PackWrite,
                at: entry_offset,
                kind: ErrorKind::BudgetExceeded,
            });
        }
        inflated.clear();
        let zlimits = blaze_deflate::Limits {
            most_out: head.size,
            most_ratio: blaze_deflate::MAX_RATIO,
            most_header: 0,
        };
        let consumed =
            blaze_deflate::unzlib_prefix(&window[head.data..], zlimits, alloc, &mut inflated)
                .map_err(|_| GitError {
                    file: GitFile::PackWrite,
                    at: entry_offset + head.data as u64,
                    kind: ErrorKind::Compression,
                })?;
        if inflated.len() as u64 != head.size {
            return Err(GitError {
                file: GitFile::PackWrite,
                at: entry_offset,
                kind: ErrorKind::Malformed,
            });
        }
        pos += head.data + consumed;

        let resolved = match head.base {
            Base::Whole(kind) => {
                total_bytes = total_bytes.saturating_add(inflated.len() as u64);
                if total_bytes > limits.most_total {
                    return Err(GitError {
                        file: GitFile::PackWrite,
                        at: entry_offset,
                        kind: ErrorKind::BudgetExceeded,
                    });
                }
                let oid = oid_of(kind, &inflated);
                stats.objects_unpacked += 1;
                if kind == ObjectKind::Blob {
                    let dual = blob_dual_id(&inflated);
                    if !plant.has(GitEnginePlant::SkipPackOidVerify) && dual.sha1 != oid {
                        return Err(GitError {
                            file: GitFile::PackWrite,
                            at: entry_offset,
                            kind: ErrorKind::ChecksumMismatch,
                        });
                    }
                    let blen = inflated.len() as u64;
                    store.write_raw_dual(dual, ObjectKind::Blob, &inflated)?;
                    with alloc = alloc { child_meta.0.insert(oid, (dual.b3, 1, blen)); }
                    stats.blobs_unpacked += 1;
                } else if !pending_by_oid.0.contains_key(&oid) {
                    let p_idx = pending_non_blobs.len();
                    with alloc = alloc {
                        let body = guard(CapVec::from_slice(&inflated), alloc);
                        pending_non_blobs.push(PendingObj { oid, kind, body, closed: false });
                        pending_by_oid.0.insert(oid, p_idx);
                    }
                }
                Some((kind, oid))
            }
            Base::Ofs { .. } | Base::Ref { .. } => None,
        };
        with alloc = alloc {
            let delta = if resolved.is_none() {
                guard(CapVec::from_slice(&inflated), alloc)
            } else {
                guard(CapVec::new(), alloc)
            };
            by_offset.0.insert(entry_offset, i);
            entries.push(RawDualEntry { offset: entry_offset, base: head.base, inflated: delta, resolved });
        }
    }
    drop(inflated);

    if pos != body_end {
        return Err(GitError {
            file: GitFile::PackWrite,
            at: pos as u64,
            kind: ErrorKind::Malformed,
        });
    }

    // Pass 1b: resolve all OFS_DELTA and REF_DELTA entries iteratively.
    let mut base_buf = Vec::new_in(alloc);
    let mut result_buf = Vec::new_in(alloc);
    let mut unresolved = entries.iter().filter(|e| e.resolved.is_none()).count();
    let mut round = 0u16;

    while unresolved > 0 {
        round += 1;
        if round > limits.most_depth {
            return Err(GitError {
                file: GitFile::PackWrite,
                at: 0,
                kind: ErrorKind::DepthExceeded { most: limits.most_depth },
            });
        }
        let mut progressed = 0usize;
        for i in 0..entries.len() {
            if entries[i].resolved.is_some() {
                continue;
            }
            let base_info: Option<(Oid, bool)> = match entries[i].base {
                Base::Whole(_) => continue,
                Base::Ofs { back } => {
                    let Some(target_off) = entries[i].offset.checked_sub(back) else {
                        return Err(GitError {
                            file: GitFile::PackWrite,
                            at: entries[i].offset,
                            kind: ErrorKind::Malformed,
                        });
                    };
                    let Some(&base_idx) = by_offset.0.get(&target_off) else {
                        return Err(GitError {
                            file: GitFile::PackWrite,
                            at: entries[i].offset,
                            kind: ErrorKind::Malformed,
                        });
                    };
                    entries[base_idx].resolved.map(|(_, oid)| (oid, false))
                }
                Base::Ref { base } => {
                    if pending_by_oid.0.contains_key(&base) || store.has_sha1(&base) {
                        Some((base, !pending_by_oid.0.contains_key(&base)))
                    } else {
                        None
                    }
                }
            };
            let Some((base_oid, is_thin_ref)) = base_info else {
                continue;
            };

            let kind = if let Some(&p_idx) = pending_by_oid.0.get(&base_oid) {
                base_buf.clear();
                base_buf.extend_from_slice(&pending_non_blobs[p_idx].body.0);
                pending_non_blobs[p_idx].kind
            } else if let Some(base_b3) = store.sha1_to_b3(&base_oid) {
                let Some(k) = store.read_git_body_by_b3(&base_b3, alloc, &mut base_buf)? else {
                    return Err(GitError {
                        file: GitFile::PackWrite,
                        at: entries[i].offset,
                        kind: ErrorKind::ObjectMissing(base_oid),
                    });
                };
                k
            } else {
                return Err(GitError {
                    file: GitFile::PackWrite,
                    at: entries[i].offset,
                    kind: ErrorKind::ObjectMissing(base_oid),
                });
            };

            store::apply_delta(&base_buf, &entries[i].inflated.0, limits.most_object, &mut result_buf)
                .map_err(|why| GitError {
                    file: GitFile::PackWrite,
                    at: entries[i].offset,
                    kind: ErrorKind::ObjectStore(why),
                })?;
            total_bytes = total_bytes.saturating_add(result_buf.len() as u64);
            if total_bytes > limits.most_total {
                return Err(GitError {
                    file: GitFile::PackWrite,
                    at: entries[i].offset,
                    kind: ErrorKind::BudgetExceeded,
                });
            }
            let oid = oid_of(kind, &result_buf);
            if kind == ObjectKind::Blob {
                let dual = blob_dual_id(&result_buf);
                let blen = result_buf.len() as u64;
                store.write_raw_dual(dual, ObjectKind::Blob, &result_buf)?;
                with alloc = alloc { child_meta.0.insert(oid, (dual.b3, 1, blen)); }
                stats.blobs_unpacked += 1;
            } else if !pending_by_oid.0.contains_key(&oid) {
                let p_idx = pending_non_blobs.len();
                with alloc = alloc {
                    let body = guard(CapVec::from_slice(&result_buf), alloc);
                    pending_non_blobs.push(PendingObj { oid, kind, body, closed: false });
                    pending_by_oid.0.insert(oid, p_idx);
                }
            }
            entries[i].inflated.0.clear();
            entries[i].resolved = Some((kind, oid));
            stats.objects_unpacked += 1;
            stats.deltas_resolved += 1;
            if is_thin_ref {
                stats.thin_bases_used += 1;
            }
            unresolved -= 1;
            progressed += 1;
        }
        if progressed == 0 {
            return Err(GitError {
                file: GitFile::PackWrite,
                at: 0,
                kind: ErrorKind::Malformed,
            });
        }
    }

    // Pass 2a: Bottom-up topological closure of Trees (raw Git tree -> canonical B3Tree).
    let mut tree_pending = pending_non_blobs
        .iter()
        .filter(|o| o.kind == ObjectKind::Tree && !o.closed)
        .count();
    let mut tree_round = 0u16;
    let (mut b3_tree_buf, mut store_scratch) = with alloc = alloc {
        (Scratch::new(), Scratch::new())
    };

    while tree_pending > 0 {
        tree_round += 1;
        if tree_round > limits.most_depth {
            return Err(GitError {
                file: GitFile::PackWrite,
                at: 0,
                kind: ErrorKind::DepthExceeded { most: limits.most_depth },
            });
        }
        let mut progressed = 0usize;
        for obj in pending_non_blobs.iter_mut() {
            if obj.kind != ObjectKind::Tree || obj.closed {
                continue;
            }
            // Check if all children are resolved.
            let mut iter = TreeIter::new(obj.oid, &obj.body.0);
            let mut build = with alloc = alloc { Scratch::new() };
            let mut ready = true;
            while let Some(e) = iter.next_entry()? {
                if e.mode == 0o160000 {
                    with alloc = alloc {
                        build.push(B3TreeBuildEntry {
                            mode: e.mode,
                            name: e.name,
                            child_b3: gitlink_b3(e.oid),
                            child_sha1: e.oid,
                            subtree_files: 1,
                            subtree_bytes: 0,
                        });
                    }
                    continue;
                }
                if let Some(&(cb3, cfiles, cbytes)) = child_meta.0.get(&e.oid) {
                    with alloc = alloc {
                        build.push(B3TreeBuildEntry {
                            mode: e.mode,
                            name: e.name,
                            child_b3: cb3,
                            child_sha1: e.oid,
                            subtree_files: cfiles,
                            subtree_bytes: cbytes,
                        });
                    }
                } else if let Some(cb3) = store.sha1_to_b3(&e.oid) {
                    let (cfiles, cbytes) = if e.is_dir() {
                        let Some(view) = (with alloc = alloc {
                            store.read_tree_b3_into(&cb3, &mut store_scratch)
                        })? else {
                            return Err(GitError {
                                file: GitFile::TreeObject(obj.oid),
                                at: 0,
                                kind: ErrorKind::ObjectMissing(e.oid),
                            });
                        };
                        (view.subtree_files(), view.subtree_bytes())
                    } else {
                        let blen = store.blob_len_b3(&cb3).unwrap_or(0);
                        (1, blen)
                    };
                    with alloc = alloc {
                        child_meta.0.insert(e.oid, (cb3, cfiles, cbytes));
                        build.push(B3TreeBuildEntry {
                            mode: e.mode,
                            name: e.name,
                            child_b3: cb3,
                            child_sha1: e.oid,
                            subtree_files: cfiles,
                            subtree_bytes: cbytes,
                        });
                    }
                } else {
                    ready = false;
                    break;
                }
            }
            if !ready {
                continue;
            }
            let dual = (with alloc = alloc {
                encode_b3_tree_into_planted(&build, &mut b3_tree_buf, plant)
            })?;
            if !plant.has(GitEnginePlant::WrongTreeSortOrder) && dual.sha1 != obj.oid {
                return Err(GitError {
                    file: GitFile::TreeObject(obj.oid),
                    at: 0,
                    kind: ErrorKind::ChecksumMismatch,
                });
            }
            let mut sum_files = 0u32;
            let mut sum_bytes = 0u64;
            for b in build.iter() {
                sum_files = sum_files.saturating_add(b.subtree_files);
                sum_bytes = sum_bytes.saturating_add(b.subtree_bytes);
            }
            drop(build);
            store.write_raw_dual(dual, ObjectKind::Tree, &b3_tree_buf)?;
            with alloc = alloc { child_meta.0.insert(obj.oid, (dual.b3, sum_files, sum_bytes)); }
            obj.closed = true;
            obj.body.0.clear();
            stats.trees_unpacked += 1;
            tree_pending -= 1;
            progressed += 1;
        }
        if progressed == 0 {
            return Err(GitError {
                file: GitFile::PackWrite,
                at: 0,
                kind: ErrorKind::Malformed,
            });
        }
    }

    // Pass 2b: Topological closure of Commits (parent commits before children).
    let mut commit_pending = pending_non_blobs
        .iter()
        .filter(|o| o.kind == ObjectKind::Commit && !o.closed)
        .count();
    let max_commit_rounds = (commit_pending as u32).saturating_add(1);
    let mut commit_round = 0u32;
    let mut parent_b3s = with alloc = alloc { Scratch::new() };

    while commit_pending > 0 {
        commit_round += 1;
        if commit_round > max_commit_rounds {
            return Err(GitError {
                file: GitFile::PackWrite,
                at: 0,
                kind: ErrorKind::BudgetExceeded,
            });
        }
        let mut progressed = 0usize;
        for obj in pending_non_blobs.iter_mut() {
            if obj.kind != ObjectKind::Commit || obj.closed {
                continue;
            }
            let parsed = store::Commit::parse(&obj.body.0).map_err(|(at, why)| GitError {
                file: GitFile::CommitObject(obj.oid),
                at,
                kind: ErrorKind::CommitParse(why),
            })?;
            let Some(tree_b3) = store.sha1_to_b3(&parsed.tree) else {
                return Err(GitError {
                    file: GitFile::CommitObject(obj.oid),
                    at: 0,
                    kind: ErrorKind::ObjectMissing(parsed.tree),
                });
            };
            parent_b3s.clear();
            let mut parents_ready = true;
            for p_oid in parsed.parents() {
                if let Some(pb3) = store.sha1_to_b3(&p_oid) {
                    with alloc = alloc { parent_b3s.push(pb3); }
                } else if pending_by_oid.0.contains_key(&p_oid) {
                    parents_ready = false;
                    break;
                } else {
                    return Err(GitError {
                        file: GitFile::CommitObject(obj.oid),
                        at: 0,
                        kind: ErrorKind::ObjectMissing(p_oid),
                    });
                }
            }
            if !parents_ready {
                continue;
            }
            let input = B3CommitInput {
                tree_b3,
                parent_b3s: &parent_b3s,
                raw_git_commit: &obj.body.0,
            };
            let dual = store.write_commit_planted(&input, alloc, plant)?;
            if !plant.has(GitEnginePlant::DropCommitExtraHeaders) && dual.sha1 != obj.oid {
                return Err(GitError {
                    file: GitFile::CommitObject(obj.oid),
                    at: 0,
                    kind: ErrorKind::ChecksumMismatch,
                });
            }
            obj.closed = true;
            obj.body.0.clear();
            stats.commits_unpacked += 1;
            commit_pending -= 1;
            progressed += 1;
        }
        if progressed == 0 {
            return Err(GitError {
                file: GitFile::PackWrite,
                at: 0,
                kind: ErrorKind::Malformed,
            });
        }
    }

    // Pass 2c: Annotated Tags (bounded tag-of-tag closure up to 16 hops).
    let mut tag_pending = pending_non_blobs
        .iter()
        .filter(|o| o.kind == ObjectKind::Tag && !o.closed)
        .count();
    let mut tag_round = 0u8;
    while tag_pending > 0 {
        tag_round += 1;
        if tag_round > 16 {
            return Err(GitError {
                file: GitFile::PackWrite,
                at: 0,
                kind: ErrorKind::RefCycle,
            });
        }
        let mut progressed = 0usize;
        for obj in pending_non_blobs.iter_mut() {
            if obj.kind != ObjectKind::Tag || obj.closed {
                continue;
            }
            let tag = parse_tag(obj.oid, &obj.body.0)?;
            let Some(target_b3) = store.sha1_to_b3(&tag.object) else {
                if pending_by_oid.0.contains_key(&tag.object) {
                    continue;
                }
                return Err(GitError {
                    file: GitFile::TagObject(obj.oid),
                    at: 0,
                    kind: ErrorKind::ObjectMissing(tag.object),
                });
            };
            let dual = store.write_tag(&B3TagInput { target_b3, raw_git_tag: &obj.body.0 }, alloc)?;
            if dual.sha1 != obj.oid {
                return Err(GitError {
                    file: GitFile::TagObject(obj.oid),
                    at: 0,
                    kind: ErrorKind::ChecksumMismatch,
                });
            }
            obj.closed = true;
            obj.body.0.clear();
            stats.tags_unpacked += 1;
            tag_pending -= 1;
            progressed += 1;
        }
        if progressed == 0 {
            return Err(GitError {
                file: GitFile::PackWrite,
                at: 0,
                kind: ErrorKind::Malformed,
            });
        }
    }

    Ok(stats)
}

/// Zero-rehash Git PACK v2 exporter directly from any [`DualObjectStore`].
///
/// Reads raw blob payloads directly, reconstructs Git trees on the fly from `B3TreeView`, and
/// emits verbatim Git commits/tags using already-stored SHA-1 OIDs.
pub fn export_pack_from_dual_store<'a, S: DualObjectStore<'a> + ?Sized>(
    store: &S,
    oids: &[Oid],
    opts: PackWriteOpts,
    alloc: Alloc<'a>,
    out: &mut AVec<'a, u8>,
) -> Result<AVec<'a, WrittenPackEntry>, GitError> {
    let git_view = DualAsGitStore::new(store, alloc);
    write_pack_from_store(&git_view, oids, opts, alloc, out)
}
