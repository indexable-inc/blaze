//! Cache-line split-block / double-hashed BLAKE3 Bloom filter for 1-RTT P2P delta sync.
//!
//! A [`RecordBloom`] summarizes a peer's available `CodeRecord` digests in `1024..=4096` bytes
//! (`1..=4` UDP packets under the 1200-byte MTU). Each lookup hashes `domain || seed || digest` with a
//! single 48-byte BLAKE3 compression to select one 64-byte (512-bit) cache-line block
//! and probes `k` distinct bit positions inside that single block using Kirsch-Mitzenmacher
//! double hashing (`h1 + i * h2 mod 512`, odd `h2`).

#![blaze::sans_io]

use core::fmt;

/// Size of one cache-line Bloom block in bytes (512 bits = 1 L1 cache line).
pub const BLOOM_BLOCK_BYTES: usize = 64;

/// Maximum bytes per `RecordHaveBloom` UDP fragment (keeps full UDP packet under 1200 B).
pub const BLOOM_FRAGMENT_MAX_BYTES: usize = 1024;

/// Maximum number of UDP fragments carrying one Bloom filter (`1..=4`).
pub const MAX_BLOOM_FRAGMENTS: u8 = 4;

/// Minimum supported Bloom filter size in bytes (1 UDP packet = 8,192 bits).
pub const BLOOM_MIN_BYTES: usize = BLOOM_FRAGMENT_MAX_BYTES;

/// Maximum supported Bloom filter size in bytes (4 UDP packets = 32,768 bits).
pub const BLOOM_MAX_BYTES: usize = BLOOM_FRAGMENT_MAX_BYTES * 4;

/// Default number of bit probes per digest within its selected 512-bit block.
pub const BLOOM_DEFAULT_HASH_K: u8 = 7;

/// Minimum allowed probe count `k`.
pub const BLOOM_MIN_HASH_K: u8 = 1;

/// Maximum allowed probe count `k`.
pub const BLOOM_MAX_HASH_K: u8 = 16;

/// Domain tag mixed into Bloom probe hashes so filter hashes are domain-separated from content IDs.
const BLOOM_HASH_DOMAIN: [u8; 8] = *b"BZP2PBLM";

/// Typed errors returned by [`RecordBloom`] and [`BloomAssembler`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BloomError {
    /// Byte length must be a multiple of [`BLOOM_FRAGMENT_MAX_BYTES`] in
    /// `[BLOOM_MIN_BYTES, BLOOM_MAX_BYTES]`.
    InvalidByteLen(usize),
    /// Probe count `k` must be in `1..=16`.
    InvalidHashK(u8),
    /// Fragment index/count is out of bounds or inconsistent with `total_bloom_bytes`.
    InvalidFragment { index: u8, count: u8, fragment_len: usize, total_bytes: u16 },
    /// Fragment belonged to a different namespace than the active policy.
    NamespaceMismatch,
    /// Fragment metadata contradicted previously received fragments of the same epoch.
    InconsistentEpochMetadata,
}

impl fmt::Display for BloomError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BloomError::InvalidByteLen(n) => write!(
                f,
                "blaze-p2p::bloom: invalid Bloom byte length {n} (expected 1024, 2048, 3072, or 4096)"
            ),
            BloomError::InvalidHashK(k) => write!(
                f,
                "blaze-p2p::bloom: invalid probe count k={k} (must be {BLOOM_MIN_HASH_K}..={BLOOM_MAX_HASH_K})"
            ),
            BloomError::InvalidFragment { index, count, fragment_len, total_bytes } => write!(
                f,
                "blaze-p2p::bloom: invalid fragment {index}/{count} (len={fragment_len}, total={total_bytes})"
            ),
            BloomError::NamespaceMismatch => {
                f.write_str("blaze-p2p::bloom: Bloom filter namespace hash mismatch")
            }
            BloomError::InconsistentEpochMetadata => {
                f.write_str("blaze-p2p::bloom: inconsistent fragment metadata within the same epoch")
            }
        }
    }
}

impl core::error::Error for BloomError {}

/// Validates that `byte_len` is `1024`, `2048`, `3072`, or `4096` and returns it as `u16`.
fn validate_bloom_len(byte_len: usize) -> Result<u16, BloomError> {
    if !(BLOOM_MIN_BYTES..=BLOOM_MAX_BYTES).contains(&byte_len)
        || byte_len % BLOOM_FRAGMENT_MAX_BYTES != 0
    {
        return Err(BloomError::InvalidByteLen(byte_len));
    }
    u16::try_from(byte_len).map_err(|_| BloomError::InvalidByteLen(byte_len))
}

fn validate_hash_k(hash_k: u8) -> Result<(), BloomError> {
    if !(BLOOM_MIN_HASH_K..=BLOOM_MAX_HASH_K).contains(&hash_k) {
        return Err(BloomError::InvalidHashK(hash_k));
    }
    Ok(())
}

/// Computes `(block_offset_bytes, h1, h2)` for one 32-byte `CodeRecord` digest.
///
/// Uses a single 48-byte BLAKE3 compression (`domain || seed || digest`) to pick a 64-byte block
/// and two 9-bit offsets (`h2` forced odd so `gcd(h2, 512) == 1`).
#[inline]
fn probe_params(seed: u64, digest: &[u8; 32], num_blocks: usize) -> (usize, u16, u16) {
    let mut input = [0u8; 48];
    let bytes = BLOOM_HASH_DOMAIN.into_iter().chain(seed.to_le_bytes()).chain(*digest);
    for (dst, byte) in input.iter_mut().zip(bytes) {
        *dst = byte;
    }
    let [a, b, _, _, _, _, _, _, c, d, e, f, ..] = blaze_blake3::hash(&input);

    let block_sel = usize::from(u16::from_le_bytes([a, b]));
    let block_offset = (block_sel % num_blocks) * BLOOM_BLOCK_BYTES;

    let h1 = u16::from_le_bytes([c, d]) & 511;
    let h2 = (u16::from_le_bytes([e, f]) & 511) | 1;
    (block_offset, h1, h2)
}

/// Fixed-capacity cache-line split-block BLAKE3 Bloom filter (`1024..=4096` bytes).
#[derive(Clone, PartialEq, Eq)]
pub struct RecordBloom {
    bits: [u8; BLOOM_MAX_BYTES],
    byte_len: u16,
    hash_k: u8,
    seed: u64,
    epoch: u64,
    item_count: u32,
    namespace_hash: [u8; 32],
}

impl fmt::Debug for RecordBloom {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RecordBloom")
            .field("byte_len", &self.byte_len)
            .field("hash_k", &self.hash_k)
            .field("epoch", &self.epoch)
            .field("item_count", &self.item_count)
            .finish()
    }
}

impl RecordBloom {
    /// Creates an empty Bloom filter sized to `byte_len` (`1024`, `2048`, `3072`, or `4096`).
    pub fn new(
        byte_len: usize,
        hash_k: u8,
        seed: u64,
        epoch: u64,
        namespace_hash: [u8; 32],
    ) -> Result<Self, BloomError> {
        let len_u16 = validate_bloom_len(byte_len)?;
        validate_hash_k(hash_k)?;
        Ok(Self {
            bits: [0u8; BLOOM_MAX_BYTES],
            byte_len: len_u16,
            hash_k,
            seed,
            epoch,
            item_count: 0,
            namespace_hash,
        })
    }

    /// Reconstructs a Bloom filter from already-assembled bytes.
    pub fn from_bytes(
        bytes: &[u8],
        hash_k: u8,
        seed: u64,
        epoch: u64,
        item_count: u32,
        namespace_hash: [u8; 32],
    ) -> Result<Self, BloomError> {
        let mut bloom = Self::new(bytes.len(), hash_k, seed, epoch, namespace_hash)?;
        bloom.bits.get_mut(..bytes.len())
            .ok_or(BloomError::InvalidByteLen(bytes.len()))?
            .copy_from_slice(bytes);
        bloom.item_count = item_count;
        Ok(bloom)
    }

    /// Inserts a 32-byte `CodeRecord` digest into the Bloom filter.
    pub fn insert(&mut self, digest: &[u8; 32]) {
        let num_blocks = usize::from(self.byte_len) / BLOOM_BLOCK_BYTES;
        let (block_offset, h1, h2) = probe_params(self.seed, digest, num_blocks);
        for probe in 0..self.hash_k {
            let bit = h1.wrapping_add(u16::from(probe).wrapping_mul(h2)) & 511;
            let byte_idx = block_offset + usize::from(bit >> 3);
            let bit_mask = 1u8 << (bit & 7);
            let Some(byte) = self.bits.get_mut(byte_idx) else { return };
            *byte |= bit_mask;
        }
        self.item_count = self.item_count.saturating_add(1);
    }

    /// Tests membership in the advertised filter. Peer inventories are unsigned routing hints,
    /// so neither result proves anything about the peer's actual cache.
    #[must_use]
    pub fn contains(&self, digest: &[u8; 32]) -> bool {
        let num_blocks = usize::from(self.byte_len) / BLOOM_BLOCK_BYTES;
        let (block_offset, h1, h2) = probe_params(self.seed, digest, num_blocks);
        for probe in 0..self.hash_k {
            let bit = h1.wrapping_add(u16::from(probe).wrapping_mul(h2)) & 511;
            let byte_idx = block_offset + usize::from(bit >> 3);
            let bit_mask = 1u8 << (bit & 7);
            let Some(&byte) = self.bits.get(byte_idx) else { return false };
            if (byte & bit_mask) == 0 {
                return false;
            }
        }
        true
    }

    /// Computes the 1-RTT missing-record delta: copies every digest in `wanted` that passes
    /// [`Self::contains`] into `out`, returning the number of matched digests written.
    pub fn filter_present(&self, wanted: &[[u8; 32]], out: &mut [[u8; 32]]) -> usize {
        let mut written = 0usize;
        let present = wanted.iter().filter(|digest| self.contains(digest));
        for (slot, digest) in out.iter_mut().zip(present) {
            *slot = *digest;
            written += 1;
        }
        written
    }

    /// Number of 1024-byte UDP fragments required to transmit this Bloom filter (`1..=4`).
    #[inline]
    #[must_use]
    pub fn fragment_count(&self) -> u8 {
        // Even the largest u16 length spans fewer than 256 complete fragments.
        const _: () = assert!(BLOOM_FRAGMENT_MAX_BYTES >= 256);
        let [count, ..] = (usize::from(self.byte_len) / BLOOM_FRAGMENT_MAX_BYTES).to_le_bytes();
        count
    }

    /// Returns fragment `index` (`0..self.fragment_count()`) for zero-copy wire framing.
    #[must_use]
    pub fn fragment(&self, index: u8) -> Option<&[u8]> {
        if index >= self.fragment_count() {
            return None;
        }
        let start = usize::from(index) * BLOOM_FRAGMENT_MAX_BYTES;
        let end = start + BLOOM_FRAGMENT_MAX_BYTES;
        self.bits.get(start..end)
    }

    /// Active Bloom bitset slice (`1024`, `2048`, `3072`, or `4096` bytes).
    #[inline]
    #[must_use]
    pub fn as_bytes(&self) -> &[u8] {
        self.bits.get(..usize::from(self.byte_len)).unwrap_or_default()
    }

    /// Active Bloom bitset length in bytes.
    #[inline]
    #[must_use]
    pub const fn byte_len(&self) -> u16 {
        self.byte_len
    }

    /// Number of hash probes `k` per digest.
    #[inline]
    #[must_use]
    pub const fn hash_k(&self) -> u8 {
        self.hash_k
    }

    /// Per-epoch Bloom hash seed.
    #[inline]
    #[must_use]
    pub const fn seed(&self) -> u64 {
        self.seed
    }

    /// Monotonic peer inventory epoch.
    #[inline]
    #[must_use]
    pub const fn epoch(&self) -> u64 {
        self.epoch
    }

    /// Peer-declared count of digests inserted into this Bloom filter.
    #[inline]
    #[must_use]
    pub const fn item_count(&self) -> u32 {
        self.item_count
    }

    /// BLAKE3 hash of the namespace this Bloom filter summarizes.
    #[inline]
    #[must_use]
    pub const fn namespace_hash(&self) -> &[u8; 32] {
        &self.namespace_hash
    }
}

/// Zero-allocation out-of-order reassembler for 1–4 `RecordHaveBloom` UDP fragments.
#[derive(Clone, Debug)]
pub struct BloomAssembler {
    bloom: RecordBloom,
    expected_fragments: u8,
    received_mask: u8,
    has_started: bool,
}

impl BloomAssembler {
    /// Creates an empty assembler bound to `expected_namespace_hash`.
    #[must_use]
    pub const fn new(expected_namespace_hash: [u8; 32]) -> Self {
        Self {
            bloom: RecordBloom {
                bits: [0u8; BLOOM_MAX_BYTES],
                byte_len: 1024,
                hash_k: BLOOM_DEFAULT_HASH_K,
                seed: 0,
                epoch: 0,
                item_count: 0,
                namespace_hash: expected_namespace_hash,
            },
            expected_fragments: 0,
            received_mask: 0,
            has_started: false,
        }
    }

    /// Ingests one `RecordHaveBloom` fragment arriving in any order.
    ///
    /// - Fragments from a strictly older epoch are ignored (`Ok(false)`).
    /// - Fragments from a strictly newer epoch reset the assembler and begin collecting the new
    ///   epoch.
    /// - Returns `Ok(true)` once all fragments for the active epoch have arrived.
    pub fn ingest_fragment(
        &mut self,
        epoch: u64,
        fragment_index: u8,
        fragment_count: u8,
        hash_k: u8,
        total_bloom_bytes: u16,
        item_count: u32,
        seed: u64,
        namespace_hash: &[u8; 32],
        fragment_bytes: &[u8],
    ) -> Result<bool, BloomError> {
        if *namespace_hash != self.bloom.namespace_hash {
            return Err(BloomError::NamespaceMismatch);
        }
        let total_usize = usize::from(total_bloom_bytes);
        let _ = validate_bloom_len(total_usize)?;
        validate_hash_k(hash_k)?;

        if fragment_count == 0
            || fragment_count > MAX_BLOOM_FRAGMENTS
            || fragment_index >= fragment_count
            || usize::from(fragment_count) * BLOOM_FRAGMENT_MAX_BYTES != total_usize
            || fragment_bytes.len() != BLOOM_FRAGMENT_MAX_BYTES
        {
            return Err(BloomError::InvalidFragment {
                index: fragment_index,
                count: fragment_count,
                fragment_len: fragment_bytes.len(),
                total_bytes: total_bloom_bytes,
            });
        }

        if self.has_started {
            if epoch < self.bloom.epoch {
                return Ok(false);
            }
            if epoch > self.bloom.epoch {
                self.reset_for_epoch(epoch, fragment_count, hash_k, total_bloom_bytes, item_count, seed);
            } else if self.expected_fragments != fragment_count
                || self.bloom.hash_k != hash_k
                || self.bloom.byte_len != total_bloom_bytes
                || self.bloom.item_count != item_count
                || self.bloom.seed != seed
            {
                return Err(BloomError::InconsistentEpochMetadata);
            }
        } else {
            self.reset_for_epoch(epoch, fragment_count, hash_k, total_bloom_bytes, item_count, seed);
        }

        let start = usize::from(fragment_index) * BLOOM_FRAGMENT_MAX_BYTES;
        let bit = 1u8 << fragment_index;
        let dst = self.bloom.bits.get_mut(start..start + BLOOM_FRAGMENT_MAX_BYTES)
            .ok_or(BloomError::InvalidByteLen(total_usize))?;
        if (self.received_mask & bit) != 0 {
            if *dst != *fragment_bytes {
                return Err(BloomError::InconsistentEpochMetadata);
            }
            return Ok(self.is_complete());
        }
        dst.copy_from_slice(fragment_bytes);
        self.received_mask |= bit;

        Ok(self.is_complete())
    }

    fn reset_for_epoch(
        &mut self,
        epoch: u64,
        fragment_count: u8,
        hash_k: u8,
        total_bloom_bytes: u16,
        item_count: u32,
        seed: u64,
    ) {
        self.bloom.bits.fill(0);
        self.bloom.byte_len = total_bloom_bytes;
        self.bloom.hash_k = hash_k;
        self.bloom.seed = seed;
        self.bloom.epoch = epoch;
        self.bloom.item_count = item_count;
        self.expected_fragments = fragment_count;
        self.received_mask = 0;
        self.has_started = true;
    }

    /// Returns `true` when every fragment of the active epoch has been received.
    #[inline]
    #[must_use]
    pub fn is_complete(&self) -> bool {
        if !self.has_started || self.expected_fragments == 0 {
            return false;
        }
        let full_mask = (1u8 << self.expected_fragments) - 1;
        self.received_mask == full_mask
    }

    /// Borrows the completed [`RecordBloom`] once all fragments have arrived.
    #[inline]
    #[must_use]
    pub fn bloom(&self) -> Option<&RecordBloom> {
        if self.is_complete() { Some(&self.bloom) } else { None }
    }
}
