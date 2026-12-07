//! Persistent per-segment cache-line blocked Bloom filter sidecar (`bloom`).
//!
//! # Soundness contract
//!
//! A Bloom filter is a pure acceleration structure over content-addressed segments:
//! - It NEVER produces false negatives: if a key is in segment `seg`, any valid filter bound to
//!   `seg.digest` returns `true` from `may_contain`.
//! - Every on-disk record is bound to the segment's full 32-byte BLAKE3 `ContentId` digest and
//!   protected by a CRC-32C covering its header and body.
//! - Each mapped record's CRC is verified lazily once before its first negative answer is trusted.
//!   A missing, truncated, wrong-version, wrong-magic, or CRC-failing record is ignored (treated
//!   as `may_contain == true`), so the reader falls back to probing the segment normally.
//! - Because segments are immutable by digest, a verified record for `seg.digest` stays valid
//!   across generations and processes.
//!
//! # Layout (append-only framed records, 16-byte aligned)
//!
//! ```text
//! Header (48 bytes):
//!   0..4    MAGIC ("BLPB")
//!   4..8    VERSION (1u32 LE)
//!   8..40   segment digest ([u8; 32])
//!   40..44  blocks (u32 LE; number of 64-byte blocks, 0 for an empty segment)
//!   44..48  crc (u32 LE; CRC-32C of header[0..44] extended with body[0..blocks * 64])
//! Body (blocks * 64 bytes):
//!   blocks x 64-byte (512-bit) cache-line filter blocks (8 x u64 LE words)
//! ```

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::sync::atomic::{AtomicU8, Ordering};

use blaze_core::Mapping;
use blaze_hash::{BuildKeyHasher, Map, MapOpts};
use blaze_ids::{ContentId, crc32c};
use blaze_int::{Int, Narrowed};
use blaze_keyed::store::ENTRY;
use blaze_mem::{Kept, Tag as MemTag};
use blaze_own::{Arc, Share, Vec};

use crate::elias_fano::EliasFano;

use super::format::{Root, Segment};
use super::par::Par;

/// Shared store-tagged allocator for owned in-memory Bloom buffers (`Send + Sync`, zero `Global`).
pub(crate) const BLOOM_ALLOC: Kept = Kept(MemTag::Store);

/// Fixed 32-byte domain mask separating per-root reach Bloom filter digests from segment digests
/// inside the same `bloom` sidecar file (`BLPB` v1). Since `root.key` is already a 256-bit BLAKE3
/// digest, XORing with a fixed domain mask is bijective and ~0.5 ns instead of re-hashing per root.
const ROOT_BLOOM_MASK: [u8; 32] = [
    0x73, 0x1e, 0x9b, 0x44, 0xc2, 0x58, 0x0f, 0xa1,
    0x36, 0xd7, 0x89, 0x20, 0xe5, 0x4c, 0x6b, 0x13,
    0x90, 0x2a, 0xf4, 0x67, 0x1d, 0x83, 0xbe, 0x51,
    0x49, 0xc8, 0x06, 0x7e, 0xa5, 0x32, 0xdf, 0x8c,
];

/// Target bits per key for per-indexed-root reach Bloom filters: 16 bits/key with 7 probes yields
/// ~0.07% false-positive rate (~2 bytes/key), skipping >99.9% of untouched reach shards in O(1).
pub(crate) const ROOT_BITS_PER_KEY: u64 = 16;

/// Derives the content-addressed `bloom` sidecar digest for an immutable indexed root's key.
#[inline]
pub(crate) fn root_bloom_digest(root_key: &ContentId) -> ContentId {
    let mut out = root_key.0;
    for (dst, &mask) in out.iter_mut().zip(ROOT_BLOOM_MASK.iter()) {
        *dst ^= mask;
    }
    ContentId(out)
}

/// Magic bytes at the start of every Bloom record in the `bloom` sidecar.
pub(crate) const MAGIC: [u8; 4] = *b"BLPB";

/// Format version of a Bloom record.
pub(crate) const VERSION: u32 = 1;

/// Fixed record header size in bytes (16-byte aligned).
pub(crate) const RECORD_HEADER: usize = 48;
const RECORD_HEADER_U64: u64 = 48;
const RECORD_ALIGN: u64 = 16;

/// Size of one cache-line Bloom block in bytes (512 bits = 8 x u64).
pub(crate) const BLOCK_BYTES: usize = 64;
const BLOCK_BYTES_U64: u64 = 64;

/// Target bits per key: 12 bits/key with 7 probes in a 512-bit block yields ~0.48% false-positive
/// rate (~1.5 bytes/key), skipping >99.5% of segments on negative or deep lookups.
const BITS_PER_KEY: u64 = 12;

/// Number of bits probed per key within its selected 512-bit block (7 x 9 bits = 63 bits from one u64).
const PROBES: usize = 7;

/// Maximum blocks in one segment's Bloom filter (~128 MiB cap; covers >89 million entries in one
/// segment, well above the 4 GiB / 48-byte segment entry cap of ~89.4M).
const BLOCKS_MOST: u32 = 2_200_000;

/// Verification state of a mapped Bloom record.
const STATE_UNVERIFIED: u8 = 0;
const STATE_VALID: u8 = 1;
const STATE_CORRUPT: u8 = 2;

/// Bijective 64-bit mixer so even sequential synthetic keys in tests get full avalanche.
#[inline]
fn mix64(mut x: u64) -> u64 {
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

/// Derives two independent 64-bit hashes `(block_hash, bits_hash)` from a 32-byte key.
#[inline]
fn key_hashes(key: &[u8; 32]) -> (u64, u64) {
    let [
        b0, b1, b2, b3, b4, b5, b6, b7,
        b8, b9, b10, b11, b12, b13, b14, b15,
        b16, b17, b18, b19, b20, b21, b22, b23,
        b24, b25, b26, b27, b28, b29, b30, b31,
    ] = *key;
    let w0 = u64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7]);
    let w1 = u64::from_le_bytes([b8, b9, b10, b11, b12, b13, b14, b15]);
    let w2 = u64::from_le_bytes([b16, b17, b18, b19, b20, b21, b22, b23]);
    let w3 = u64::from_le_bytes([b24, b25, b26, b27, b28, b29, b30, b31]);
    let a = mix64(w0 ^ w2.rotate_left(17));
    let b = mix64(w1 ^ w3.rotate_left(29) ^ 0x9e37_79b9_7f4a_7c15);
    (a, b)
}

/// Lemire fast range reduction: maps uniform `hash` into `0..blocks`.
#[inline]
fn block_index(hash: u64, blocks: u32) -> usize {
    let prod = u128::from(hash) * u128::from(blocks);
    // fits: `hash * blocks >> 64` is below `blocks`, a u32.
    (prod >> 64).narrow_or_stop::<usize>()
}

/// Number of 64-byte blocks sized for `count` keys at `bits_per_key`.
pub(crate) fn blocks_for_bits(count: u32, bits_per_key: u64) -> u32 {
    if count == 0 {
        return 0;
    }
    let blocks = u64::from(count).saturating_mul(bits_per_key).div_ceil(512).max(1);
    blocks.saturate::<u32>().min(BLOCKS_MOST)
}

/// Number of 64-byte blocks sized for `count` keys.
pub(crate) fn blocks_for(count: u32) -> u32 {
    blocks_for_bits(count, BITS_PER_KEY)
}

/// Probes `key` against a raw filter body of `blocks * BLOCK_BYTES` bytes.
#[inline]
pub(crate) fn probe_bytes(body: &[u8], blocks: u32, key: &[u8; 32]) -> bool {
    if blocks == 0 {
        return false;
    }
    let (a, b) = key_hashes(key);
    let base = block_index(a, blocks).saturating_mul(BLOCK_BYTES);
    let Some(block) = body.get(base..base.saturating_add(BLOCK_BYTES)) else {
        return true;
    };
    let mut shift = 0u32;
    for _ in 0..PROBES {
        let bit = ((b >> shift) & 511).truncate_to::<usize>();
        let Some(&byte) = block.get(bit >> 3) else {
            return true;
        };
        let mask = 1u8 << (bit & 7);
        if byte & mask == 0 {
            return false;
        }
        shift += 9;
    }
    true
}

/// Minimum key count before parallel block-partitioned Bloom construction engages.
const PAR_BLOOM_MIN_KEYS: usize = 4096;

/// Pre-hashed `(bits_hash, block_index)` record produced during Stage 1 of [`BloomBuilder::build_par`].
#[derive(Clone, Copy)]
struct HashedKey {
    bits: u64,
    block: u32,
}

/// Per-input-stripe bucketed [`HashedKey`] table partitioned by 128B-aligned Bloom block range.
/// Backed by [`BLOOM_ALLOC`] (`Send + Sync`) so workers never touch a non-`Sync` caller frame.
struct StripeBuckets {
    items: Vec<HashedKey, Kept>,
    starts: Vec<u32, Kept>,
}

/// Builder for a single segment's blocked Bloom filter.
pub(crate) struct BloomBuilder {
    blocks: u32,
    body: Vec<u8, Kept>,
}

impl BloomBuilder {
    /// Allocates a zeroed filter sized for `count` keys.
    pub(crate) fn new(count: u32) -> BloomBuilder {
        BloomBuilder::with_bits_per_key(count, BITS_PER_KEY)
    }

    /// Allocates a zeroed filter sized for `count` keys at `bits_per_key`.
    pub(crate) fn with_bits_per_key(count: u32, bits_per_key: u64) -> BloomBuilder {
        let blocks = blocks_for_bits(count, bits_per_key);
        let byte_len = blocks.widen_to::<usize>().saturating_mul(BLOCK_BYTES);
        let mut body = Vec::with_capacity_in(byte_len, BLOOM_ALLOC);
        body.resize(byte_len, 0);
        BloomBuilder { blocks, body }
    }

    /// Inserts one 32-byte key into the filter.
    #[inline]
    pub(crate) fn insert(&mut self, key: &[u8; 32]) {
        if self.blocks == 0 {
            return;
        }
        let (a, b) = key_hashes(key);
        let base = block_index(a, self.blocks).saturating_mul(BLOCK_BYTES);
        let Some(block) = self.body.get_mut(base..base.saturating_add(BLOCK_BYTES)) else {
            return;
        };
        let mut shift = 0u32;
        for _ in 0..PROBES {
            let bit = ((b >> shift) & 511).truncate_to::<usize>();
            if let Some(slot) = block.get_mut(bit >> 3) {
                *slot |= 1u8 << (bit & 7);
            }
            shift += 9;
        }
    }

    /// Builds a complete framed record directly from a segment's sorted `run` of `ENTRY`-byte rows.
    pub(crate) fn from_run(run: &[u8], digest: &ContentId) -> Vec<u8, Kept> {
        let count = (run.len() / ENTRY).saturate::<u32>();
        let mut builder = BloomBuilder::new(count);
        let mut at = 0usize;
        while let Some(chunk) = run.get(at..at.saturating_add(32)) {
            if let Some(key) = chunk.first_chunk::<32>() {
                builder.insert(key);
            }
            at = at.saturating_add(ENTRY);
        }
        builder.finish(digest)
    }

    /// Parallel zero-contention twin of serial [`BloomBuilder`] over a slice of 32-byte keys.
    ///
    /// Below `4096` keys or when `par.workers() <= 1`, delegates directly to serial
    /// [`BloomBuilder`]. Above `4096` keys, partitions the Bloom body into 128B-aligned disjoint
    /// block ranges (at least `2 × 64B` blocks per partition — zero atomics and zero cache-line
    /// bouncing across 128 cores), hashes and buckets keys in parallel via `par.map_range`, and
    /// sets bits per partition via `par.for_each_mut_chunks`, producing 100% byte-identical Bloom
    /// bytes and CRC-32C to serial [`BloomBuilder`] (Rule 25).
    #[cfg(test)]
    pub(crate) fn build_par<P: Par, A: core::alloc::Allocator + Copy>(
        keys: &[[u8; 32]],
        digest: &ContentId,
        par: &P,
        alloc: A,
    ) -> Vec<u8, Kept> {
        BloomBuilder::build_par_from(
            keys.len(),
            |i| keys.get(i).copied().unwrap_or([0u8; 32]),
            BITS_PER_KEY,
            digest,
            par,
            alloc,
        )
    }

    /// Parallel zero-contention Bloom builder with caller-chosen `bits_per_key` and random-access
    /// `key_at` lookup (avoids copying keys out of `&[Entry]` during segment commits).
    pub(crate) fn build_par_from<P: Par, A: core::alloc::Allocator + Copy>(
        count: usize,
        key_at: impl Fn(usize) -> [u8; 32] + Sync,
        bits_per_key: u64,
        digest: &ContentId,
        par: &P,
        alloc: A,
    ) -> Vec<u8, Kept> {
        let count_u32 = count.saturate::<u32>();
        let blocks = blocks_for_bits(count_u32, bits_per_key);
        let blocks_usize = blocks.widen_to::<usize>();
        if count < PAR_BLOOM_MIN_KEYS || par.workers() <= 1 || blocks_usize < 4 {
            let mut builder = BloomBuilder::with_bits_per_key(count_u32, bits_per_key);
            for i in 0..count {
                let key = key_at(i);
                builder.insert(&key);
            }
            return builder.finish(digest);
        }

        // Partition blocks into 128B-aligned disjoint ranges (even block count >= 2 per partition).
        let target_parts = par.workers().saturating_mul(2).clamp(2, 256);
        let part_blocks = blocks_usize.div_ceil(target_parts).max(2).next_multiple_of(2);
        let part_bytes = part_blocks.saturating_mul(BLOCK_BYTES);
        let num_parts = blocks_usize.div_ceil(part_blocks);
        if num_parts <= 1 {
            let mut builder = BloomBuilder::with_bits_per_key(count_u32, bits_per_key);
            for i in 0..count {
                let key = key_at(i);
                builder.insert(&key);
            }
            return builder.finish(digest);
        }

        // Stage 1: hash keys and radix-bucket into `num_parts` block partitions in parallel.
        let key_grain = count.div_ceil(par.workers().saturating_mul(2)).max(1024);
        let stripes = par.map_range(count, key_grain, alloc, |lo, hi| {
            let n = hi.saturating_sub(lo);
            let mut tmp: Vec<HashedKey, Kept> = Vec::with_capacity_in(n, BLOOM_ALLOC);
            let mut counts: Vec<u32, Kept> = Vec::with_capacity_in(num_parts, BLOOM_ALLOC);
            counts.resize(num_parts, 0);
            for i in lo..hi {
                let key = key_at(i);
                let (a, b) = key_hashes(&key);
                let blk = block_index(a, blocks);
                let part = blk / part_blocks;
                if let Some(c) = counts.get_mut(part) {
                    *c = c.saturating_add(1);
                }
                // fits: `block_index` is below `blocks`, a u32.
                tmp.push(HashedKey { bits: b, block: blk.narrow_or_stop::<u32>() });
            }
            let mut starts: Vec<u32, Kept> = Vec::with_capacity_in(num_parts.saturating_add(1), BLOOM_ALLOC);
            let mut cursor: Vec<u32, Kept> = Vec::with_capacity_in(num_parts, BLOOM_ALLOC);
            let mut acc = 0u32;
            for &c in counts.iter() {
                starts.push(acc);
                cursor.push(acc);
                acc = acc.saturating_add(c);
            }
            starts.push(acc);

            let mut items: Vec<HashedKey, Kept> = Vec::with_capacity_in(n, BLOOM_ALLOC);
            items.resize(n, HashedKey { bits: 0, block: 0 });
            for hk in tmp.into_iter() {
                let part = hk.block.widen_to::<usize>() / part_blocks;
                if let Some(pos_ref) = cursor.get_mut(part) {
                    let pos = (*pos_ref).widen_to::<usize>();
                    *pos_ref = pos_ref.saturating_add(1);
                    if let Some(slot) = items.get_mut(pos) {
                        *slot = hk;
                    }
                }
            }
            StripeBuckets { items, starts }
        });

        // Stage 2: set bits independently per 128B-aligned block partition (zero atomics).
        let byte_len = blocks_usize.saturating_mul(BLOCK_BYTES);
        let mut body = Vec::with_capacity_in(byte_len, BLOOM_ALLOC);
        body.resize(byte_len, 0);
        let stripes_ref = stripes.as_slice();
        par.for_each_mut_chunks(body.as_mut_slice(), part_bytes, |byte_start, part_slice| {
            let part_idx = byte_start / part_bytes;
            let block_lo = part_idx.saturating_mul(part_blocks);
            for stripe in stripes_ref.iter() {
                let lo = stripe.starts.get(part_idx).copied().map_or(0, |v| v.widen_to::<usize>());
                let hi = stripe.starts.get(part_idx.saturating_add(1)).copied().map_or(0, |v| v.widen_to::<usize>());
                if let Some(items) = stripe.items.get(lo..hi) {
                    for hk in items.iter() {
                        let local_blk = hk.block.widen_to::<usize>().saturating_sub(block_lo);
                        let base = local_blk.saturating_mul(BLOCK_BYTES);
                        let Some(block) = part_slice.get_mut(base..base.saturating_add(BLOCK_BYTES)) else {
                            continue;
                        };
                        let mut shift = 0u32;
                        for _ in 0..PROBES {
                            let bit = ((hk.bits >> shift) & 511).truncate_to::<usize>();
                            if let Some(slot) = block.get_mut(bit >> 3) {
                                *slot |= 1u8 << (bit & 7);
                            }
                            shift = shift.saturating_add(9);
                        }
                    }
                }
            }
        });

        BloomBuilder { blocks, body }.finish(digest)
    }

    /// Encodes this filter as one framed record (`RECORD_HEADER + body`).
    pub(crate) fn finish(self, digest: &ContentId) -> Vec<u8, Kept> {
        let mut out = Vec::with_capacity_in(RECORD_HEADER.saturating_add(self.body.len()), BLOOM_ALLOC);
        self.finish_into(digest, &mut out);
        out
    }

    /// Appends this filter as one framed record into `out`.
    pub(crate) fn finish_into(&self, digest: &ContentId, out: &mut Vec<u8, Kept>) {
        let mut head = [0u8; RECORD_HEADER];
        if let Some(slot) = head.get_mut(0..4) {
            slot.copy_from_slice(&MAGIC);
        }
        if let Some(slot) = head.get_mut(4..8) {
            slot.copy_from_slice(&VERSION.to_le_bytes());
        }
        if let Some(slot) = head.get_mut(8..40) {
            slot.copy_from_slice(&digest.0);
        }
        if let Some(slot) = head.get_mut(40..44) {
            slot.copy_from_slice(&self.blocks.to_le_bytes());
        }
        let prefix = head.get(0..44).unwrap_or(&[]);
        let crc = crc32c::extend(crc32c::crc32c(prefix), &self.body);
        if let Some(slot) = head.get_mut(44..48) {
            slot.copy_from_slice(&crc.to_le_bytes());
        }
        out.extend_from_slice(&head);
        out.extend_from_slice(&self.body);
    }
}

/// Computes the expected CRC-32C for a framed record at `record[..RECORD_HEADER + body_len]`.
#[inline]
fn record_crc_valid(record: &[u8], expected: u32) -> bool {
    let Some(prefix) = record.get(0..44) else {
        return false;
    };
    let Some(body) = record.get(RECORD_HEADER..) else {
        return false;
    };
    crc32c::extend(crc32c::crc32c(prefix), body) == expected
}

/// Parsed record header from a mapped `bloom` file.
#[derive(Clone, Copy)]
struct ParsedHeader {
    digest: ContentId,
    blocks: u32,
    crc: u32,
    record_len: usize,
}

fn parse_header(bytes: &[u8], at: usize) -> Option<ParsedHeader> {
    let head = bytes.get(at..at.checked_add(RECORD_HEADER)?)?;
    if head.get(0..4)? != MAGIC {
        return None;
    }
    let version = u32::from_le_bytes(*head.get(4..8)?.first_chunk::<4>()?);
    if version != VERSION {
        return None;
    }
    let blocks = u32::from_le_bytes(*head.get(40..44)?.first_chunk::<4>()?);
    if blocks > BLOCKS_MOST {
        return None;
    }
    let body_len = blocks.widen_to::<usize>().checked_mul(BLOCK_BYTES)?;
    let record_len = RECORD_HEADER.checked_add(body_len)?;
    if at.checked_add(record_len)? > bytes.len() {
        return None;
    }
    let digest = *head.get(8..40)?.first_chunk::<32>()?;
    let crc = u32::from_le_bytes(*head.get(44..48)?.first_chunk::<4>()?);
    Some(ParsedHeader { digest: ContentId(digest), blocks, crc, record_len })
}

#[inline]
fn segment_id_of(digest: &ContentId) -> u64 {
    let [b0, b1, b2, b3, b4, b5, b6, b7, ..] = digest.0;
    u64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7])
}

/// One segment's filter entry inside [`BloomIndex`].
enum BloomSlot {
    /// Located by the same ordinal as its verification state in the sorted offset table.
    Mapped {
        digest: ContentId,
        blocks: u32,
        crc: u32,
        state_idx: u32,
    },
    /// Built in memory during this process (after a commit or merge), already valid.
    Owned {
        digest: ContentId,
        blocks: u32,
        /// Complete framed record (`RECORD_HEADER + body`), shared zero-copy with [`BloomRef`].
        record: Arc<Vec<u8, Kept>, Kept>,
    },
}

/// Shared mapped `bloom` sidecar and per-slot atomic verification states carried once by a
/// `Snapshot` so taking a snapshot does not clone a `Mapping` per segment or eagerly CRC-hash
/// filters for segments that are never probed.
pub(crate) struct BloomMapped {
    map: Mapping,
    slots: Arc<MappedSlots, Kept>,
}

struct MappedSlots {
    offsets: EliasFano<Kept>,
    states: Vec<AtomicU8, Kept>,
}

impl MappedSlots {
    fn record<'a>(&self, bytes: &'a [u8], index: u32, blocks: u32) -> Option<(&'a [u8], &AtomicU8)> {
        let index = index.widen_to::<usize>();
        let offset = self.offsets.as_view().select(index)?.checked_mul(RECORD_ALIGN)?;
        let offset = match offset.narrow::<usize>() {
            Ok(offset) => offset,
            Err(Narrowed { .. }) => return None,
        };
        let body = blocks.widen_to::<usize>().checked_mul(BLOCK_BYTES)?;
        let end = offset.checked_add(RECORD_HEADER)?.checked_add(body)?;
        Some((bytes.get(offset..end)?, self.states.get(index)?))
    }
}

/// Read-only, `Send + Sync`, zero-copy handle to a single segment Bloom filter, carried
/// inside `Snapshot`'s listed segments so worker threads skip non-matching segments in ~2 ns
/// while verifying each mapped record's CRC lazily once on first probe.
pub(crate) enum BloomRef {
    Mapped {
        blocks: u32,
        crc: u32,
        state_idx: u32,
        trust_corrupt: bool,
    },
    Owned {
        record: Arc<Vec<u8, Kept>, Kept>,
        blocks: u32,
    },
}

impl BloomRef {
    /// Returns `false` only if `key` is guaranteed absent from this segment.
    #[inline]
    pub(crate) fn may_contain(&self, shared: Option<&BloomMapped>, key: &[u8; 32]) -> bool {
        match self {
            BloomRef::Mapped { blocks, crc, state_idx, trust_corrupt } => {
                let Some(shared) = shared else {
                    return true;
                };
                let Some((record, slot_state)) = shared.slots.record(shared.map.bytes(), *state_idx, *blocks) else {
                    return true;
                };
                let state = slot_state.load(Ordering::Relaxed);
                if state != STATE_VALID {
                    if state == STATE_CORRUPT {
                        return true;
                    }
                    if !*trust_corrupt {
                        if record_crc_valid(record, *crc) {
                            slot_state.store(STATE_VALID, Ordering::Relaxed);
                        } else {
                            slot_state.store(STATE_CORRUPT, Ordering::Relaxed);
                            return true;
                        }
                    }
                }
                let Some(body) = record.get(RECORD_HEADER..) else {
                    return true;
                };
                probe_bytes(body, *blocks, key)
            }
            BloomRef::Owned { record, blocks } => {
                let Some(body) = record.get(RECORD_HEADER..) else {
                    return true;
                };
                probe_bytes(body, *blocks, key)
            }
        }
    }
}

/// Per-store index of Bloom filters for segments in the manifest.
pub(crate) struct BloomIndex {
    mapping: Option<Mapping>,
    /// Shared per-slot atomic verification states for mapped records (1 allocation per open).
    slots: Option<Arc<MappedSlots, Kept>>,
    /// Keyed by segment `id` (`u64::from_le_bytes(digest[0..8])`).
    entries: Map<u64, BloomSlot, BuildKeyHasher, Kept>,
    /// Total file size of the mapped `bloom` file when loaded (for dead-byte compaction heuristic).
    mapped_bytes: u64,
}

impl BloomIndex {
    pub(crate) fn new() -> BloomIndex {
        BloomIndex {
            mapping: None,
            slots: None,
            entries: Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: BLOOM_ALLOC, capacity: None }),
            mapped_bytes: 0,
        }
    }

    /// Attaches a mapped `bloom` file read at open time. Indexing happens in [`Self::index_manifest`].
    pub(crate) fn set_mapping(&mut self, map: Mapping) {
        self.mapped_bytes = map.bytes().len().widen_to::<u64>();
        self.mapping = Some(map);
        self.slots = None;
    }

    /// How many mapped records are marked [`STATE_CORRUPT`] (their CRC failed at a first probe,
    /// by any reader): a read of the states alone, so the once-only mark each probe sets stays
    /// as it is and nothing here is a second write.
    pub(crate) fn corrupt(&self) -> u32 {
        let Some(slots) = self.slots.as_ref() else { return 0 };
        let marked = slots.states.iter().filter(|state| state.load(Ordering::Relaxed) == STATE_CORRUPT).count();
        marked.saturate::<u32>()
    }

    /// Returns a shared handle to the mapped `bloom` file and verification states for `Snapshot`.
    pub(crate) fn shared_mapped(&self) -> Option<BloomMapped> {
        Some(BloomMapped { map: self.mapping.as_ref()?.share(), slots: self.slots.as_ref()?.share() })
    }

    /// Walks framed headers in the mapped `bloom` file in O(records + segments + roots) (touching
    /// only 48 bytes per record, zero body CRC checks) and indexes records whose `digest` matches
    /// a segment in `segments` or a root reach filter in `roots`. Any trailing torn/foreign bytes
    /// stop the walk cleanly without failing open.
    pub(crate) fn index_manifest(&mut self, segments: &[Segment], roots: &[Root]) {
        let Some(map) = self.mapping.as_ref() else {
            return;
        };
        // Mapped ordinals belong to this particular scan. Owned filters have no ordinal.
        self.entries.retain(|_, slot| matches!(slot, BloomSlot::Owned { .. }));
        let bytes = map.bytes();
        let expected = segments.len().saturating_add(roots.len());
        if expected > 0 {
            if self.entries.is_empty() {
                self.entries = Map::new(MapOpts {
                    hasher: BuildKeyHasher::default(),
                    alloc: BLOOM_ALLOC,
                    capacity: Some(expected),
                });
            } else {
                self.entries.reserve(expected);
            }
        }
        let by_seg_id: Option<Map<u64, usize, BuildKeyHasher, Kept>> = if segments.len() > 16 {
            let mut m = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: BLOOM_ALLOC, capacity: Some(segments.len()) });
            for (i, seg) in segments.iter().enumerate() {
                m.insert(seg.id, i);
            }
            Some(m)
        } else {
            None
        };
        let root_digests: Option<Map<u64, ContentId, BuildKeyHasher, Kept>> = if !roots.is_empty() {
            let mut m = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: BLOOM_ALLOC, capacity: Some(roots.len()) });
            for root in roots {
                let d = root_bloom_digest(&root.key);
                m.insert(segment_id_of(&d), d);
            }
            Some(m)
        } else {
            None
        };
        let mut states = Vec::with_capacity_in(segments.len().saturating_add(roots.len()), BLOOM_ALLOC);
        let mut offsets = Vec::with_capacity_in(expected, BLOOM_ALLOC);
        let mut at = 0usize;
        while at < bytes.len() {
            let Some(hdr) = parse_header(bytes, at) else {
                break;
            };
            let id = segment_id_of(&hdr.digest);
            let seg_matched = if let Some(ref map_ids) = by_seg_id {
                match map_ids.get(&id) {
                    Some(&idx) => {
                        segments.get(idx).is_some_and(|seg| seg.digest == hdr.digest)
                            || segments.iter().any(|seg| seg.id == id && seg.digest == hdr.digest)
                    }
                    None => false,
                }
            } else {
                segments.iter().any(|seg| seg.id == id && seg.digest == hdr.digest)
            };
            let root_matched = !seg_matched
                && root_digests.as_ref().is_some_and(|m| m.get(&id).is_some_and(|d| *d == hdr.digest));
            if seg_matched || root_matched {
                let state_idx = states.len().saturate::<u32>();
                if state_idx != u32::MAX {
                    states.push(AtomicU8::new(STATE_UNVERIFIED));
                    offsets.push(at.widen_to::<u64>() / RECORD_ALIGN);
                    self.entries.insert(
                        id,
                        BloomSlot::Mapped {
                            digest: hdr.digest,
                            blocks: hdr.blocks,
                            crc: hdr.crc,
                            state_idx,
                        },
                    );
                }
            }
            at = at.saturating_add(hdr.record_len);
        }
        drop(by_seg_id);
        drop(root_digests);
        let offsets = EliasFano::encode(&offsets, BLOOM_ALLOC).expect("mapped Bloom record offsets are sorted and fit");
        self.slots = Some(Arc::new_in(MappedSlots { offsets, states }, BLOOM_ALLOC));
    }

    /// Inserts a newly built framed record (from a commit, merge, or root bloom in this process)
    /// into memory.
    pub(crate) fn insert_owned(&mut self, record_bytes: Vec<u8, Kept>) {
        let Some(hdr) = parse_header(&record_bytes, 0) else {
            return;
        };
        let id = segment_id_of(&hdr.digest);
        let record = Arc::new_in(record_bytes, BLOOM_ALLOC);
        self.entries.insert(id, BloomSlot::Owned { digest: hdr.digest, blocks: hdr.blocks, record });
    }

    /// Prunes entries whose segment or root is no longer present in `segments`/`roots`, preventing
    /// long-lived processes from retaining owned Bloom buffers for retired entries.
    pub(crate) fn prune(&mut self, segments: &[Segment], roots: &[Root]) {
        let root_digests: Option<Map<u64, ContentId, BuildKeyHasher, Kept>> = if !roots.is_empty() {
            let mut m = Map::new(MapOpts { hasher: BuildKeyHasher::default(), alloc: BLOOM_ALLOC, capacity: Some(roots.len()) });
            for root in roots {
                let d = root_bloom_digest(&root.key);
                m.insert(segment_id_of(&d), d);
            }
            Some(m)
        } else {
            None
        };
        self.entries.retain(|&id, slot| {
            let digest = match slot {
                BloomSlot::Mapped { digest, .. } | BloomSlot::Owned { digest, .. } => *digest,
            };
            segments.iter().any(|seg| seg.id == id && seg.digest == digest)
                || root_digests.as_ref().is_some_and(|m| m.get(&id).is_some_and(|d| *d == digest))
        });
    }

    /// Updates tracked sidecar byte length after a successful Bloom write (`replaced = true` for
    /// full compaction/backfill rewrite, `false` for append).
    pub(crate) fn note_written(&mut self, replaced: bool, len: u64) {
        if replaced {
            self.mapped_bytes = len;
        } else {
            self.mapped_bytes = self.mapped_bytes.saturating_add(len);
        }
    }

    /// Returns `false` ONLY when a verified filter for `seg.digest` proves `key` is absent.
    /// Returns `true` if no filter exists, the digest mismatches, or the record fails CRC.
    /// When `trust_corrupt` is true (planted DST bug control only), skips the CRC check.
    #[inline]
    pub(crate) fn may_contain(&self, seg: &Segment, key: &[u8; 32], trust_corrupt: bool) -> bool {
        let Some(slot) = self.entries.get(&seg.id) else {
            return true;
        };
        match slot {
            BloomSlot::Mapped { digest, blocks, crc, state_idx } => {
                if *digest != seg.digest {
                    return true;
                }
                let Some(map) = self.mapping.as_ref() else {
                    return true;
                };
                let Some((record, slot_state)) = self.slots.as_ref().and_then(|slots| slots.record(map.bytes(), *state_idx, *blocks)) else {
                    return true;
                };
                let state = slot_state.load(Ordering::Relaxed);
                if state != STATE_VALID {
                    if state == STATE_CORRUPT {
                        return true;
                    }
                    if !trust_corrupt {
                        if record_crc_valid(record, *crc) {
                            slot_state.store(STATE_VALID, Ordering::Relaxed);
                        } else {
                            slot_state.store(STATE_CORRUPT, Ordering::Relaxed);
                            return true;
                        }
                    }
                }
                let Some(body) = record.get(RECORD_HEADER..) else {
                    return true;
                };
                probe_bytes(body, *blocks, key)
            }
            BloomSlot::Owned { digest, blocks, record } => {
                if *digest != seg.digest {
                    return true;
                }
                let Some(body) = record.get(RECORD_HEADER..) else {
                    return true;
                };
                probe_bytes(body, *blocks, key)
            }
        }
    }

    /// Produces a lightweight `Send + Sync` [`BloomRef`] for `seg` to attach to a `Snapshot`.
    /// Defers mapped-record CRC verification lazily to the first probe of `seg` (zero page faults
    /// and zero CRC hashing during `Snapshot::of`); returns `None` if absent or already known corrupt.
    pub(crate) fn snapshot_ref(&self, seg: &Segment, trust_corrupt: bool) -> Option<BloomRef> {
        let slot = self.entries.get(&seg.id)?;
        match slot {
            BloomSlot::Mapped { digest, blocks, crc, state_idx } => {
                if *digest != seg.digest {
                    return None;
                }
                let slot_state = self.slots.as_ref()?.states.get((*state_idx).widen_to::<usize>())?;
                if !trust_corrupt && slot_state.load(Ordering::Relaxed) == STATE_CORRUPT {
                    return None;
                }
                Some(BloomRef::Mapped { blocks: *blocks, crc: *crc, state_idx: *state_idx, trust_corrupt })
            }
            BloomSlot::Owned { digest, blocks, record } => {
                if *digest != seg.digest {
                    return None;
                }
                Some(BloomRef::Owned { record: record.share(), blocks: *blocks })
            }
        }
    }

    /// Returns `Some(false)` ONLY when a verified filter for `digest` proves NONE of `keys` is
    /// present; `Some(true)` when at least one key may be present; `None` when no valid filter
    /// exists for `digest` (absent, digest mismatch, or corrupt CRC).
    pub(crate) fn may_contain_any_digest<'k>(
        &self,
        want: &ContentId,
        mut keys: impl Iterator<Item = &'k [u8; 32]>,
        trust_corrupt: bool,
    ) -> Option<bool> {
        let id = segment_id_of(want);
        let slot = self.entries.get(&id)?;
        let (body, blocks) = match slot {
            BloomSlot::Mapped { digest, blocks, crc, state_idx } => {
                if digest != want {
                    return None;
                }
                let map = self.mapping.as_ref()?;
                let (record, slot_state) = self.slots.as_ref()?.record(map.bytes(), *state_idx, *blocks)?;
                let state = slot_state.load(Ordering::Relaxed);
                if state != STATE_VALID {
                    if state == STATE_CORRUPT {
                        return None;
                    }
                    if !trust_corrupt {
                        if record_crc_valid(record, *crc) {
                            slot_state.store(STATE_VALID, Ordering::Relaxed);
                        } else {
                            slot_state.store(STATE_CORRUPT, Ordering::Relaxed);
                            return None;
                        }
                    }
                }
                (record.get(RECORD_HEADER..)?, *blocks)
            }
            BloomSlot::Owned { digest, blocks, record } => {
                if digest != want {
                    return None;
                }
                (record.get(RECORD_HEADER..)?, *blocks)
            }
        };
        Some(keys.any(|k| probe_bytes(body, blocks, k)))
    }

    /// Returns the raw verified framed record bytes for arbitrary `want` digest (e.g., a root reach
    /// bloom) if already present and valid.
    pub(crate) fn raw_record_digest(&self, want: &ContentId) -> Option<&[u8]> {
        let id = segment_id_of(want);
        let slot = self.entries.get(&id)?;
        match slot {
            BloomSlot::Mapped { digest, blocks, crc, state_idx } => {
                if digest != want {
                    return None;
                }
                let map = self.mapping.as_ref()?;
                let (record, slot_state) = self.slots.as_ref()?.record(map.bytes(), *state_idx, *blocks)?;
                let state = slot_state.load(Ordering::Relaxed);
                if state != STATE_VALID {
                    if state == STATE_CORRUPT {
                        return None;
                    }
                    if record_crc_valid(record, *crc) {
                        slot_state.store(STATE_VALID, Ordering::Relaxed);
                    } else {
                        slot_state.store(STATE_CORRUPT, Ordering::Relaxed);
                        return None;
                    }
                }
                Some(record)
            }
            BloomSlot::Owned { digest, record, .. } => {
                if digest != want {
                    return None;
                }
                Some(record.as_slice())
            }
        }
    }

    /// Returns the raw verified framed record bytes for `seg` if already present and valid.
    pub(crate) fn raw_record(&self, seg: &Segment) -> Option<&[u8]> {
        self.raw_record_digest(&seg.digest)
    }

    /// Whether `seg` already has a known (non-corrupt) Bloom entry matching `seg.digest`.
    pub(crate) fn has(&self, seg: &Segment) -> bool {
        self.has_digest(&seg.digest)
    }

    /// Whether `want` already has a known (non-corrupt) Bloom entry.
    pub(crate) fn has_digest(&self, want: &ContentId) -> bool {
        let id = segment_id_of(want);
        let Some(slot) = self.entries.get(&id) else {
            return false;
        };
        match slot {
            BloomSlot::Mapped { digest, state_idx, .. } => {
                digest == want
                    && self
                        .slots
                        .as_ref()
                        .and_then(|slots| slots.states.get((*state_idx).widen_to::<usize>()))
                        .is_some_and(|st| st.load(Ordering::Relaxed) != STATE_CORRUPT)
            }
            BloomSlot::Owned { digest, .. } => digest == want,
        }
    }

    /// Total live byte size of Bloom records for `segments` and `root_keys` currently indexed.
    pub(crate) fn live_bytes_for_keys(&self, segments: &[Segment], root_keys: &[ContentId]) -> u64 {
        let mut live = 0u64;
        for seg in segments.iter().filter(|it| it.local) {
            if let Some(slot) = self.entries.get(&seg.id) {
                let blocks = match slot {
                    BloomSlot::Mapped { digest, blocks, .. } if *digest == seg.digest => *blocks,
                    BloomSlot::Owned { digest, blocks, .. } if *digest == seg.digest => *blocks,
                    _ => continue,
                };
                live = live.saturating_add(RECORD_HEADER_U64.saturating_add(u64::from(blocks).saturating_mul(BLOCK_BYTES_U64)));
            }
        }
        for root_key in root_keys {
            let want = root_bloom_digest(root_key);
            if let Some(slot) = self.entries.get(&segment_id_of(&want)) {
                let blocks = match slot {
                    BloomSlot::Mapped { digest, blocks, .. } if *digest == want => *blocks,
                    BloomSlot::Owned { digest, blocks, .. } if *digest == want => *blocks,
                    _ => continue,
                };
                live = live.saturating_add(RECORD_HEADER_U64.saturating_add(u64::from(blocks).saturating_mul(BLOCK_BYTES_U64)));
            }
        }
        live
    }

    /// Whether the on-disk `bloom` file has accumulated enough dead bytes from retired segments
    /// and roots (more than 2x live + 64 KiB) to warrant rewriting compactly during GC/compaction,
    /// accounting for `pending_bytes` of newly built records not yet inserted into `self.entries`.
    pub(crate) fn needs_compact_for(&self, segments: &[Segment], root_keys: &[ContentId], pending_bytes: u64) -> bool {
        let live = self.live_bytes_for_keys(segments, root_keys).saturating_add(pending_bytes);
        self.mapped_bytes > live.saturating_mul(2).saturating_add(64 << 10)
    }

    /// Higher threshold for foreground commits (4x live + 1 MiB) so normal foreground commits
    /// perform tiny O(1) appends and leave routine `bloom` sidecar compaction to background GC,
    /// accounting for `pending_bytes` of newly built records not yet inserted into `self.entries`.
    pub(crate) fn needs_urgent_compact_for(&self, segments: &[Segment], root_keys: &[ContentId], pending_bytes: u64) -> bool {
        let live = self.live_bytes_for_keys(segments, root_keys).saturating_add(pending_bytes);
        self.mapped_bytes > live.saturating_mul(4).saturating_add(1 << 20)
    }

    /// Whether the on-disk `bloom` file needs compaction (test convenience wrapper).
    #[cfg(test)]
    pub(crate) fn needs_compact(&self, segments: &[Segment], roots: &[Root]) -> bool {
        let mut keys = Vec::with_capacity_in(roots.len(), BLOOM_ALLOC);
        for root in roots {
            keys.push(root.key);
        }
        self.needs_compact_for(segments, &keys, 0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn elias_fano_mapped_bloom_index_locates_sparse_records() {
        let mut bytes = Vec::new_in(BLOOM_ALLOC);
        let mut roots = Vec::new_in(BLOOM_ALLOC);
        let mut records = Vec::new_in(BLOOM_ALLOC);
        for i in 0..512u32 {
            let key = ContentId::of("bloom offset test", &i.to_le_bytes());
            let digest = root_bloom_digest(&key);
            let mut builder = BloomBuilder::new(1);
            builder.insert(&key.0);
            let record = builder.finish(&digest);
            let at = bytes.len();
            bytes.extend_from_slice(&record);
            if i % 2 == 0 {
                roots.push(Root { name: String::new(), key, generation: 1, expires_ns: u64::MAX, fifo: Default::default() });
                records.push((digest, at..bytes.len()));
            }
        }
        let mut index = BloomIndex::new();
        index.set_mapping(Mapping::copy(&bytes));
        index.index_manifest(&[], &roots);
        let slots = index.slots.as_ref().unwrap();
        assert!(slots.offsets.as_bytes().len() * 8 <= records.len() * 2);
        for (digest, range) in &records {
            assert_eq!(index.raw_record_digest(digest), Some(&bytes[range.clone()]));
        }

        // The second scan renumbers every ordinal, including verification states.
        index.index_manifest(&[], &roots[1..]);
        assert!(index.raw_record_digest(&records[0].0).is_none());
        for (digest, range) in &records[1..] {
            assert_eq!(index.raw_record_digest(digest), Some(&bytes[range.clone()]));
        }
    }

    #[test]
    fn previous_bloom_version_is_ignored() {
        let digest = ContentId::of("bloom version test", b"seg");
        let mut record = BloomBuilder::new(4).finish(&digest);
        // Overwrite VERSION (bytes 4..8) with version 0 (a previous layout).
        record[4..8].copy_from_slice(&0u32.to_le_bytes());
        assert!(parse_header(&record, 0).is_none(), "a previous bloom version must be ignored");
        // Overwrite with version 2 (a future layout).
        record[4..8].copy_from_slice(&2u32.to_le_bytes());
        assert!(parse_header(&record, 0).is_none(), "a future bloom version must be ignored");
    }

    #[test]
    fn zero_false_negatives_and_low_false_positives() {
        let count = 10_000u32;
        let mut builder = BloomBuilder::new(count);
        for i in 0..count {
            let key = ContentId::of("bloom present", &i.to_le_bytes());
            builder.insert(&key.0);
        }
        let digest = ContentId::of("bloom seg", b"10k");
        let record = builder.finish(&digest);
        let hdr = parse_header(&record, 0).expect("valid record");
        assert!(record_crc_valid(&record, hdr.crc));
        let body = &record[RECORD_HEADER..];
        for i in 0..count {
            let key = ContentId::of("bloom present", &i.to_le_bytes());
            assert!(probe_bytes(body, hdr.blocks, &key.0), "false negative on key {i}");
        }
        let mut fp = 0u32;
        let probes = 20_000u32;
        for i in 0..probes {
            let key = ContentId::of("bloom absent", &i.to_le_bytes());
            if probe_bytes(body, hdr.blocks, &key.0) {
                fp += 1;
            }
        }
        // Expected ~0.5% (~100 of 20,000); allow generous margin < 1.5% (300).
        assert!(fp < 300, "false positive rate too high: {fp} / {probes}");
    }

    #[test]
    fn empty_segment_rejects_everything() {
        let digest = ContentId::of("bloom empty", b"0");
        let record = BloomBuilder::new(0).finish(&digest);
        let hdr = parse_header(&record, 0).expect("valid empty record");
        assert_eq!(hdr.blocks, 0);
        assert!(record_crc_valid(&record, hdr.crc));
        let key = ContentId::of("any", b"k");
        assert!(!probe_bytes(&record[RECORD_HEADER..], hdr.blocks, &key.0));
    }

    #[test]
    fn note_written_tracks_growth_and_prune_drops_retired_segments() {
        let mut idx = BloomIndex::new();
        let d1 = ContentId::of("seg", b"1");
        let d2 = ContentId::of("seg", b"2");
        let mut b1 = BloomBuilder::new(2);
        b1.insert(&ContentId::of("k", b"1").0);
        let r1 = b1.finish(&d1);
        let mut b2 = BloomBuilder::new(2);
        b2.insert(&ContentId::of("k", b"2").0);
        let r2 = b2.finish(&d2);
        let r1_len = u64::try_from(r1.len()).unwrap();
        let r2_len = u64::try_from(r2.len()).unwrap();
        idx.insert_owned(r1);
        idx.insert_owned(r2);
        idx.note_written(false, r1_len);
        idx.note_written(false, r2_len);
        assert_eq!(idx.mapped_bytes, r1_len + r2_len);

        let live_seg = Segment {
            id: segment_id_of(&d1),
            digest: d1,
            len: 0,
            index_at: 0,
            count: 1,
            namespace: crate::plain::Namespace::LOCAL,
            temperature: crate::plain::Temperature::Warm,
            generation: 1,
            boot: 1,
            local: true,
            published: false,
            sealed: true,
            touched: 0,
        };
        idx.prune(core::slice::from_ref(&live_seg), &[]);
        assert_eq!(idx.entries.len(), 1);
        assert!(idx.entries.contains_key(&live_seg.id));
        idx.note_written(true, r1_len);
        assert_eq!(idx.mapped_bytes, r1_len);
        assert!(!idx.needs_compact(core::slice::from_ref(&live_seg), &[]));
    }

    #[test]
    fn build_par_matches_serial_bytes_and_crc_across_sizes_and_shuffled_order() {
        use crate::plain::{par::{Serial, ShuffledPar}, test_root};

        let root = test_root();
        for &(count, workers, seed) in &[
            (0usize, 16usize, 1u64),
            (17, 16, 2),
            (4095, 16, 3),
            (4096, 16, 4),
            (5003, 32, 5),
            (25_000, 128, 6),
        ] {
            let mut keys: Vec<[u8; 32], _> = Vec::with_capacity_in(count, &root);
            for i in 0..count {
                let mut buf = [0u8; 16];
                buf[..8].copy_from_slice(&seed.to_le_bytes());
                buf[8..].copy_from_slice(&(i as u64).to_le_bytes());
                keys.push(ContentId::of("bloom par key", &buf).0);
            }
            let digest = ContentId::of("bloom par seg", &seed.to_le_bytes());

            let mut serial_builder = BloomBuilder::new(u32::try_from(count).expect("count fits"));
            for key in keys.iter() {
                serial_builder.insert(key);
            }
            let want = serial_builder.finish(&digest);

            let got_serial = BloomBuilder::build_par(keys.as_slice(), &digest, &Serial, &root);
            let par = ShuffledPar::from_seed(workers, seed.wrapping_mul(0x517c_c1b7_2722_0a95));
            let got_par = BloomBuilder::build_par(keys.as_slice(), &digest, &par, &root);

            assert_eq!(got_serial.as_slice(), want.as_slice(), "Serial mismatch for count={count}");
            assert_eq!(got_par.as_slice(), want.as_slice(), "ShuffledPar mismatch for count={count}");

            let hdr = parse_header(got_par.as_slice(), 0).expect("valid parallel bloom header");
            assert!(record_crc_valid(got_par.as_slice(), hdr.crc), "parallel bloom CRC valid for count={count}");
            let body = &got_par.as_slice()[RECORD_HEADER..];
            for key in keys.iter() {
                assert!(probe_bytes(body, hdr.blocks, key), "zero false negatives for count={count}");
            }
        }
    }
}
