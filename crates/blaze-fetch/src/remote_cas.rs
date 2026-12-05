//! 2040 Zero-Tarball Streaming Remote CAS + Split-Block Bloom Have-Index (`BLZBLM01`)
//! + 1-RTT Batch Pull (`BLZBAT01`) + Delta-Only GitHub OIDC Push + Pipelined Overlapped
//! Network/CPU Sans-IO Core.
//!
//! Enforces strict `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, zero
//! `core::fmt`, zero `as` casts, and zero stored allocators (`UnmanagedVec` + `BrandedAlloc` +
//! `DropWith`):
//!
//! 1. **Cache-Line-Aligned Split-Block Bloom Have-Index (`BLZBLM01`, ~64 KiB):**
//!    [`BloomHaveIndex`] stores 256-bit (`8 x u32`, 32-byte aligned) split blocks
//!    (`DEFAULT_BLOCKS = 2048` = 64 KiB body, holding 40,000+ keys at <2% FP and 0% FN).
//!    Supports monotone bitwise-OR union (commutative, associative, idempotent join-semilattice
//!    across CI shards), deterministic encoding ([`encode_bloom`]), and Rule-74 verify-once
//!    decoding ([`decode_bloom`] -> [`VerifiedBloomIndex`]) checking `BLZBLM01` magic, version,
//!    block-count bounds, and a constant-time 32-byte BLAKE3 trailer.
//! 2. **Namespace-Isolated 1-RTT Batch Pull + Delta-Only Push ([`RemoteCasPlanner`]):**
//!    - [`RecordNamespace::PublicOss`] routes read-only directly to the global R2 Public Custom
//!      Domain CDN (`https://cdn.pkg.ix.dev/pub/v1/<hex>`, `$0` Worker CPU, `$0` egress) and
//!      NEVER accepts private keys.
//!    - [`RecordNamespace::OrgPrivate`] routes 1-RTT `POST /v1/cas/batch` reads (chunked at
//!      [`MAX_BATCH_KEYS`] = 256) and delta-only pushes to the authenticated R2 Edge Worker
//!      (`https://pkg.ix.dev/orgs/<org_id>/v1/cas/batch`) via keyless GitHub OIDC JWT
//!      (`Authorization: Bearer <oidc-jwt>`).
//!    - [`verify_fetched_record`] is the Rule-74 verify-once trust boundary before any fetched
//!      record may enter `~/.blaze/store`.
//! 3. **Pipelined Overlapped Network + CPU Sans-IO State Machine ([`RemoteCasSync`]):**
//!    Eliminates stop-the-world restore/compile/push waterfalls by overlapping:
//!    - Parallel boot prefetch ([`RemoteCasAction::PrefetchBootIndex`]: `GET .../v1/cas/have-index`
//!      + optional `.blzpgo`) concurrently with checkout/lexing.
//!    - Non-blocking coalescing pull batcher ([`RemoteCasSync::on_key_needed`]): local hits and
//!      guaranteed Bloom misses return immediately (`0 ms` network wait -> [`KeyResolution::LocalHit`]
//!      / [`KeyResolution::CompileLocallyNow`]), while Bloom hits coalesce into CDN GETs and
//!      64-key / 2 ms private batch POSTs while local CPU compiles misses in parallel.
//!    - In-flight background delta push ([`RemoteCasSync::on_record_produced`]): newly produced
//!      records absent from the remote Bloom filter flush in background batches *during* the build
//!      so end-of-job flush is tiny (`<30 ms`).

#![blaze::sans_io]
#![forbid(unsafe_code)]

use core::alloc::Allocator;
use core::cmp::Ordering;

use blaze_own::planted::{NoPlant, Planted, Plants};
use blaze_own::{BrandedAlloc, DropWith, FixedString, Full, LinearGuard, UnmanagedVec};
use blaze_text::{DebugForm, Put, Show, Writes};

// ---------------------------------------------------------------------------
// Wire & Protocol Constants
// ---------------------------------------------------------------------------

/// Eight-byte magic header for the canonical split-block Bloom have-index (`BLZBLM01`).
pub const BLOOM_MAGIC: [u8; 8] = *b"BLZBLM01";

/// Wire format version for `BLZBLM01`.
pub const BLOOM_VERSION: u32 = 1;

/// Fixed 8-byte-aligned header size of `BLZBLM01` (`magic[8] + version[4] + block_count[4]`).
pub const BLOOM_HEADER_BYTES: usize = 16;

/// Number of `u32` lanes per 256-bit split Bloom block.
pub const BLOOM_BLOCK_WORDS: usize = 8;

/// Exact byte size of one 256-bit split Bloom block (`8 * 4 = 32` bytes; two per 64 B cache line).
pub const BLOOM_BLOCK_BYTES: usize = 32;

/// Trailing domain-separated BLAKE3 digest length on `BLZBLM01` and `BLZBAT01` frames.
pub const BLOOM_TRAILER_BYTES: usize = 32;

/// Default block count (`2048 * 32 B = 65,536 B = 64 KiB` body; 40,000+ keys at ~1% FP, 0% FN).
pub const DEFAULT_BLOCKS: usize = 2048;

/// Minimum accepted block count in `BLZBLM01`.
pub const MIN_BLOOM_BLOCKS: usize = 1;

/// Maximum accepted block count in `BLZBLM01` (`65,536 * 32 B = 2 MiB`, rule 18).
pub const MAX_BLOOM_BLOCKS: usize = 65_536;

/// Eight-byte magic header for `POST /v1/cas/batch` request/response frames (`BLZBAT01`).
pub const BATCH_MAGIC: [u8; 8] = *b"BLZBAT01";

/// Wire format version for `BLZBAT01`.
pub const BATCH_VERSION: u32 = 1;

/// Fixed 8-byte-aligned header size of `BLZBAT01` (`magic[8] + version[4] + kind[1] + flags[1] + count[2]`).
pub const BATCH_HEADER_BYTES: usize = 16;

/// Trailing domain-separated BLAKE3 digest length on `BLZBAT01` frames.
pub const BATCH_TRAILER_BYTES: usize = 32;

/// `BLZBAT01` message kind: 1-RTT batch pull request.
pub const BATCH_KIND_PULL_REQ: u8 = 1;

/// `BLZBAT01` message kind: 1-RTT batch pull response.
pub const BATCH_KIND_PULL_RESP: u8 = 2;

/// `BLZBAT01` message kind: delta-only batch push request.
pub const BATCH_KIND_PUSH_REQ: u8 = 3;

/// `BLZBAT01` message kind: delta-only batch push acknowledgement response.
pub const BATCH_KIND_PUSH_RESP: u8 = 4;

/// Maximum keys or records carried in a single 1-RTT `POST /v1/cas/batch` request (rule 18).
pub const MAX_BATCH_KEYS: usize = 256;

/// Default maximum total payload bytes accepted in one `BLZBAT01` batch message (64 MiB, rule 18).
pub const MAX_BATCH_PAYLOAD_BYTES: usize = 64 * 1024 * 1024;

/// Default maximum single fetched record size accepted by [`verify_fetched_record`] (128 MiB).
pub const DEFAULT_MAX_RECORD_BYTES: u64 = 128 * 1024 * 1024;

/// Maximum UTF-8 byte length of an organization slug in [`RecordNamespace::OrgPrivate`].
pub const MAX_ORG_ID_BYTES: usize = 64;

/// Maximum UTF-8 byte length of a formatted remote CAS endpoint URL.
pub const MAX_URL_BYTES: usize = 192;

/// Maximum accepted byte length of a GitHub Actions OIDC JWT token.
pub const MAX_OIDC_JWT_BYTES: usize = 4096;

/// Maximum byte length of a formatted `Authorization: Bearer <oidc-jwt>` header value.
pub const MAX_AUTH_HEADER_BYTES: usize = MAX_OIDC_JWT_BYTES + 32;

/// Read-only R2 Public Custom Domain CDN prefix for [`RecordNamespace::PublicOss`] records.
pub const PUBLIC_CDN_BASE_URL: &str = "https://cdn.pkg.ix.dev/pub/v1/";

/// Read-only R2 Public Custom Domain CDN URL for the public OSS Bloom have-index.
pub const PUBLIC_CDN_HAVE_INDEX_URL: &str = "https://cdn.pkg.ix.dev/pub/v1/cas/have-index";

/// Authenticated R2 Edge Worker base URL for org-private 1-RTT batch reads and delta pushes.
pub const EDGE_WORKER_BASE_URL: &str = "https://pkg.ix.dev";

/// Endpoint path suffix for fetching the 64 KiB `BLZBLM01` Bloom have-index.
pub const HAVE_INDEX_PATH_SUFFIX: &str = "/v1/cas/have-index";

/// Endpoint path suffix for parallel boot prefetch of the latest `.blzpgo` profile.
pub const PGO_PROFILE_PATH_SUFFIX: &str = "/v1/pgo/latest.blzpgo";

/// Default batch-coalescing threshold in [`RemoteCasSync`] (flush once 64 keys accumulate).
pub const DEFAULT_FLUSH_BATCH_THRESHOLD: usize = 64;

/// Default coalescing timer window in milliseconds in [`RemoteCasSync`] (2 ms).
pub const DEFAULT_FLUSH_WINDOW_MS: u64 = 2;

const BLOOM_TRAILER_DOMAIN: &[u8] = b"blaze-remote-cas-bloom-v1\0";
const BATCH_TRAILER_DOMAIN: &[u8] = b"blaze-remote-cas-batch-v1\0";

/// Putze-Sanders-Singler / Parquet odd multiplicative lane salts for 256-bit split-block Bloom.
const SPLIT_BLOCK_SALT: [u32; BLOOM_BLOCK_WORDS] = [
    0x47b6_137b,
    0x4497_4d91,
    0x8824_ad5b,
    0xa2b7_289d,
    0x7054_95c7,
    0x2df1_424b,
    0x9efc_4947,
    0x5c6b_fb31,
];

/// Fixed-capacity ASCII organization slug (`[a-z0-9_-]{1..=64}`).
pub type FixedOrgId = FixedString<MAX_ORG_ID_BYTES>;

// ---------------------------------------------------------------------------
// Planted-Bug Seam (Rule 43 / Rule 53 / D165)
// ---------------------------------------------------------------------------

/// Typed planted-bug controls verified by the 256-seed `blaze-sim` DST oracle.
///
/// Production callers instantiate the [`Planted`] seam with [`NoPlant`], so every check compiles
/// away to `false`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RemoteCasPlant {
    /// Omit the constant-time BLAKE3 content digest check in [`verify_fetched_record_planted`].
    SkipRecordDigestCheck,
    /// Misroute an [`RecordNamespace::OrgPrivate`] hit onto the public CDN (`PublicOss`).
    LeakPrivateKeyToPublicCdn,
    /// Bypass [`VerifiedBloomIndex::might_have`] filtering during delta push planning/enqueueing.
    SkipBloomDeltaFilter,
    /// Skip constant-time 32-byte BLAKE3 trailer verification in [`decode_bloom_planted`].
    SkipBloomTrailerVerify,
}

impl Plants for RemoteCasPlant {}

impl Show for RemoteCasPlant {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            RemoteCasPlant::SkipRecordDigestCheck => out.str("SkipRecordDigestCheck"),
            RemoteCasPlant::LeakPrivateKeyToPublicCdn => out.str("LeakPrivateKeyToPublicCdn"),
            RemoteCasPlant::SkipBloomDeltaFilter => out.str("SkipBloomDeltaFilter"),
            RemoteCasPlant::SkipBloomTrailerVerify => out.str("SkipBloomTrailerVerify"),
        };
    }
}

impl DebugForm for RemoteCasPlant {
    fn debug<P: Put + ?Sized>(&self, out: &mut P) {
        self.show(out);
    }
}

// ---------------------------------------------------------------------------
// Typed Errors (zero `core::fmt`, `blaze_text::Show` + `DebugForm`)
// ---------------------------------------------------------------------------

/// Typed error returned by the remote CAS Bloom index, batch codecs, planner, verifier, and sync
/// state machine.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RemoteCasError {
    /// Explicit allocator refused a fallible reservation or push.
    AllocFailure,
    /// `BLZBLM01` or `BLZBAT01` frame ended before its fixed header or declared body/trailer.
    TruncatedFrame { actual: usize, expected_min: usize },
    /// Frame magic did not match `BLZBLM01` or `BLZBAT01`.
    BadMagic,
    /// Frame version was unsupported.
    UnsupportedVersion { found: u32, expected: u32 },
    /// `BLZBLM01` block count was 0 or exceeded [`MAX_BLOOM_BLOCKS`].
    InvalidBlockCount { blocks: usize, max: usize },
    /// Two Bloom filters with different block counts cannot be merged in the same lattice.
    BloomBlockCountMismatch { left: usize, right: usize },
    /// Frame total byte length did not match its header-declared size + 32-byte BLAKE3 trailer.
    FrameLengthMismatch { declared: usize, actual: usize },
    /// Constant-time 32-byte BLAKE3 trailer check failed on a `BLZBLM01` Bloom have-index.
    BloomTrailerMismatch,
    /// Constant-time 32-byte BLAKE3 trailer check failed on a `BLZBAT01` batch message.
    BatchTrailerMismatch,
    /// `BLZBAT01` message kind byte did not match the expected request/response kind.
    UnexpectedBatchKind { found: u8, expected: u8 },
    /// `BLZBAT01` reserved flags/bytes were non-zero.
    NonZeroReservedField,
    /// `BLZBAT01` batch count was invalid (0 where non-empty required, or `> MAX_BATCH_KEYS`).
    InvalidBatchCount { count: usize, max: usize },
    /// `BLZBAT01` item status byte was invalid (expected `0 = Missing` or `1 = Found`).
    InvalidItemStatus { status: u8 },
    /// `BLZBAT01` `signature_verified` flag byte was not `0` or `1`.
    InvalidSignatureFlag { flag: u8 },
    /// `BLZBAT01` `Missing` item carried a non-zero payload length.
    MissingItemHasPayload { payload_len: u32 },
    /// Total payload bytes in a `BLZBAT01` frame exceeded the configured cap.
    BatchPayloadTooLarge { actual: usize, max: usize },
    /// Organization slug was empty, too long, or contained characters outside `[a-z0-9_-]`.
    InvalidOrgId,
    /// GitHub OIDC JWT was empty, exceeded [`MAX_OIDC_JWT_BYTES`], or failed `h.p.s` syntax check.
    InvalidOidcJwt,
    /// Formatted URL or header overflowed its fixed stack buffer.
    FormattedTextOverflow,
    /// Fetched record payload exceeded the caller-specified byte cap.
    PayloadTooLarge { actual: u64, max: u64 },
    /// Fetched `PublicOss` record lacked a verified publisher signature.
    UnsignedPublicRecord { key: [u8; 32] },
    /// Fetched record's BLAKE3 content digest did not match the requested key.
    RecordDigestMismatch { expected: [u8; 32], actual: [u8; 32] },
    /// Caller attempted to push to a namespace not authorized by [`PushAuth`].
    UnauthorizedPush { namespace: RecordNamespace },
    /// Arithmetic overflow while computing wire sizes or byte totals.
    LengthOverflow,
}

impl Show for RemoteCasError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            RemoteCasError::AllocFailure => {
                out.str("remote CAS allocator refused allocation");
            }
            RemoteCasError::TruncatedFrame { actual, expected_min } => {
                out.str("remote CAS frame truncated: ")
                    .int(actual)
                    .str(" bytes < minimum ")
                    .int(expected_min)
                    .str(" bytes");
            }
            RemoteCasError::BadMagic => {
                out.str("remote CAS frame magic mismatch");
            }
            RemoteCasError::UnsupportedVersion { found, expected } => {
                out.str("remote CAS unsupported wire version ")
                    .int(found)
                    .str(" (expected ")
                    .int(expected)
                    .str(")");
            }
            RemoteCasError::InvalidBlockCount { blocks, max } => {
                out.str("remote CAS Bloom block count ")
                    .int(blocks)
                    .str(" outside 1..=")
                    .int(max);
            }
            RemoteCasError::BloomBlockCountMismatch { left, right } => {
                out.str("remote CAS Bloom union block count mismatch: ")
                    .int(left)
                    .str(" vs ")
                    .int(right);
            }
            RemoteCasError::FrameLengthMismatch { declared, actual } => {
                out.str("remote CAS frame length mismatch: expected ")
                    .int(declared)
                    .str(" bytes, got ")
                    .int(actual);
            }
            RemoteCasError::BloomTrailerMismatch => {
                out.str("remote CAS BLZBLM01 BLAKE3 trailer mismatch (corrupted or tampered have-index)");
            }
            RemoteCasError::BatchTrailerMismatch => {
                out.str("remote CAS BLZBAT01 BLAKE3 trailer mismatch (corrupted or tampered batch)");
            }
            RemoteCasError::UnexpectedBatchKind { found, expected } => {
                out.str("remote CAS BLZBAT01 kind mismatch: found ")
                    .int(found)
                    .str(", expected ")
                    .int(expected);
            }
            RemoteCasError::NonZeroReservedField => {
                out.str("remote CAS BLZBAT01 reserved field must be zero");
            }
            RemoteCasError::InvalidBatchCount { count, max } => {
                out.str("remote CAS BLZBAT01 item count ")
                    .int(count)
                    .str(" exceeds allowed bound ")
                    .int(max);
            }
            RemoteCasError::InvalidItemStatus { status } => {
                out.str("remote CAS BLZBAT01 invalid item status ").int(status);
            }
            RemoteCasError::InvalidSignatureFlag { flag } => {
                out.str("remote CAS BLZBAT01 invalid signature flag ").int(flag);
            }
            RemoteCasError::MissingItemHasPayload { payload_len } => {
                out.str("remote CAS BLZBAT01 missing item carried non-zero payload length ")
                    .int(payload_len);
            }
            RemoteCasError::BatchPayloadTooLarge { actual, max } => {
                out.str("remote CAS BLZBAT01 payload ")
                    .int(actual)
                    .str(" bytes exceeds cap ")
                    .int(max);
            }
            RemoteCasError::InvalidOrgId => {
                out.str("remote CAS invalid org_id slug (expected ASCII `[a-z0-9_-]{1..=64}`)");
            }
            RemoteCasError::InvalidOidcJwt => {
                out.str("remote CAS invalid GitHub OIDC JWT (expected bounded 3-part base64url token)");
            }
            RemoteCasError::FormattedTextOverflow => {
                out.str("remote CAS formatted URL or header overflowed fixed buffer");
            }
            RemoteCasError::PayloadTooLarge { actual, max } => {
                out.str("remote CAS fetched record size ")
                    .int(actual)
                    .str(" bytes exceeds cap ")
                    .int(max);
            }
            RemoteCasError::UnsignedPublicRecord { key } => {
                let hex = hex32(&key);
                out.str("remote CAS refused unsigned PublicOss record ")
                    .str(hex.as_str());
            }
            RemoteCasError::RecordDigestMismatch { expected, actual } => {
                let exp_hex = hex32(&expected);
                let act_hex = hex32(&actual);
                out.str("remote CAS record BLAKE3 digest mismatch: expected ")
                    .str(exp_hex.as_str())
                    .str(", actual ")
                    .str(act_hex.as_str());
            }
            RemoteCasError::UnauthorizedPush { namespace } => {
                out.str("remote CAS push refused for unauthorized namespace ")
                    .show(&namespace);
            }
            RemoteCasError::LengthOverflow => {
                out.str("remote CAS integer length overflow");
            }
        }
    }
}

impl DebugForm for RemoteCasError {
    fn debug<P: Put + ?Sized>(&self, out: &mut P) {
        self.show(out);
    }
}

// ---------------------------------------------------------------------------
// 1. Cache-Line-Aligned Split-Block Bloom Have-Index (`BLZBLM01`)
// ---------------------------------------------------------------------------

/// One 256-bit (`8 x u32`) 32-byte-aligned split Bloom block.
///
/// Two consecutive [`BloomBlock`]s occupy exactly one 64-byte CPU cache line, so every
/// `insert` and `might_have` probe touches a single cache line with 8 parallel bit lanes.
#[repr(C, align(32))]
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct BloomBlock(pub [u32; BLOOM_BLOCK_WORDS]);

impl BloomBlock {
    /// All-zero empty 256-bit block.
    pub const ZERO: BloomBlock = BloomBlock([0u32; BLOOM_BLOCK_WORDS]);

    /// Bitwise OR of two 256-bit blocks (join-semilattice operation).
    #[inline]
    pub const fn union(self, other: BloomBlock) -> BloomBlock {
        BloomBlock([
            self.0[0] | other.0[0],
            self.0[1] | other.0[1],
            self.0[2] | other.0[2],
            self.0[3] | other.0[3],
            self.0[4] | other.0[4],
            self.0[5] | other.0[5],
            self.0[6] | other.0[6],
            self.0[7] | other.0[7],
        ])
    }

    /// Number of set bits across all 8 lanes (`0..=256`).
    #[inline]
    pub const fn count_ones(self) -> u32 {
        self.0[0].count_ones()
            + self.0[1].count_ones()
            + self.0[2].count_ones()
            + self.0[3].count_ones()
            + self.0[4].count_ones()
            + self.0[5].count_ones()
            + self.0[6].count_ones()
            + self.0[7].count_ones()
    }
}

/// Cache-line-aligned split-block Bloom have-index with **zero stored allocators**
/// (`UnmanagedVec<'id, BloomBlock>` + `#[blaze::linear]` + [`DropWith`]).
///
/// Forms a pure join-semilattice `(BloomHaveIndex, |)`: union is commutative, associative,
/// idempotent, and monotone, producing byte-identical `BLZBLM01` encodings regardless of CI
/// shard merge order.
#[blaze::linear]
pub struct BloomHaveIndex<'id> {
    blocks: UnmanagedVec<'id, BloomBlock>,
}

impl<'id> BloomHaveIndex<'id> {
    /// Allocates an empty [`BloomHaveIndex`] with `block_count` 256-bit split blocks
    /// (`1..=MAX_BLOOM_BLOCKS`).
    pub fn try_new<A: Allocator>(
        block_count: usize,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<BloomHaveIndex<'id>, RemoteCasError> {
        validate_block_count(block_count)?;
        let blocks = UnmanagedVec::try_from_elem_in(alloc, BloomBlock::ZERO, block_count)
            .map_err(|_| RemoteCasError::AllocFailure)?;
        Ok(BloomHaveIndex { blocks })
    }

    /// Allocates an empty 64 KiB [`BloomHaveIndex`] (`DEFAULT_BLOCKS = 2048` blocks).
    pub fn try_default_64k<A: Allocator>(
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<BloomHaveIndex<'id>, RemoteCasError> {
        BloomHaveIndex::try_new(DEFAULT_BLOCKS, alloc)
    }

    /// Materializes a mutable [`BloomHaveIndex`] from a Rule-74 [`VerifiedBloomIndex`].
    pub fn try_from_verified<A: Allocator>(
        verified: &VerifiedBloomIndex<'_>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<BloomHaveIndex<'id>, RemoteCasError> {
        let mut out = LinearGuard::new(
            BloomHaveIndex::try_new(verified.block_count(), alloc)?,
            move |b: BloomHaveIndex<'id>| b.free(alloc),
        );
        out.merge_verified(verified)?;
        Ok(LinearGuard::dismiss(out))
    }

    /// Frees the backing block vector in `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let BloomHaveIndex { blocks } = self;
        blocks.free(alloc);
    }

    /// Number of 256-bit split blocks (`DEFAULT_BLOCKS = 2048` = 64 KiB).
    #[inline]
    pub fn block_count(&self) -> usize {
        self.blocks.len()
    }

    /// Raw body byte size (`block_count() * 32`).
    #[inline]
    pub fn body_bytes(&self) -> usize {
        self.blocks.len().saturating_mul(BLOOM_BLOCK_BYTES)
    }

    /// Exact canonical `BLZBLM01` wire length (`16 + block_count() * 32 + 32`).
    #[inline]
    pub fn wire_bytes(&self) -> usize {
        BLOOM_HEADER_BYTES
            .saturating_add(self.body_bytes())
            .saturating_add(BLOOM_TRAILER_BYTES)
    }

    /// Inserts a 32-byte content-addressed BLAKE3 key into its split block (setting 1 bit in
    /// each of the 8 `u32` lanes). Guarantees **0% false negatives**.
    #[inline]
    pub fn insert(&mut self, key: &[u8; 32]) {
        let count = self.blocks.len();
        if count == 0 {
            return;
        }
        let (block_idx, masks) = split_block_probe(key, count);
        if let Some(block) = self.blocks.as_mut_slice().get_mut(block_idx) {
            let mut lane = 0usize;
            while lane < BLOOM_BLOCK_WORDS {
                block.0[lane] |= masks[lane];
                lane += 1;
            }
        }
    }

    /// Returns `true` if `key` may be present, or `false` if `key` is **guaranteed absent**.
    #[inline]
    pub fn might_have(&self, key: &[u8; 32]) -> bool {
        let count = self.blocks.len();
        if count == 0 {
            return false;
        }
        let (block_idx, masks) = split_block_probe(key, count);
        let Some(block) = self.blocks.as_slice().get(block_idx) else {
            return false;
        };
        let mut lane = 0usize;
        while lane < BLOOM_BLOCK_WORDS {
            if (block.0[lane] & masks[lane]) != masks[lane] {
                return false;
            }
            lane += 1;
        }
        true
    }

    /// Returns a new [`BloomHaveIndex`] equal to the monotone bitwise-OR union `self | other`.
    ///
    /// Commutative (`A | B == B | A`), associative (`(A | B) | C == A | (B | C)`), idempotent
    /// (`A | A == A`), and monotone across CI shards.
    pub fn union_in<A: Allocator>(
        &self,
        other: &BloomHaveIndex<'_>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<BloomHaveIndex<'id>, RemoteCasError> {
        let count = self.blocks.len();
        if count != other.blocks.len() {
            return Err(RemoteCasError::BloomBlockCountMismatch {
                left: count,
                right: other.blocks.len(),
            });
        }
        let mut out = LinearGuard::new(
            UnmanagedVec::try_with_capacity_in(alloc, count)
                .map_err(|_| RemoteCasError::AllocFailure)?,
            move |v: UnmanagedVec<'id, BloomBlock>| v.free(alloc),
        );
        let left = self.blocks.as_slice();
        let right = other.blocks.as_slice();
        let mut i = 0usize;
        while i < count {
            let merged = left[i].union(right[i]);
            out.try_push(alloc, merged)
                .map_err(|_| RemoteCasError::AllocFailure)?;
            i += 1;
        }
        Ok(BloomHaveIndex { blocks: LinearGuard::dismiss(out) })
    }

    /// In-place monotone bitwise-OR merge (`self |= other`).
    pub fn merge_from(&mut self, other: &BloomHaveIndex<'_>) -> Result<(), RemoteCasError> {
        let count = self.blocks.len();
        if count != other.blocks.len() {
            return Err(RemoteCasError::BloomBlockCountMismatch {
                left: count,
                right: other.blocks.len(),
            });
        }
        let dst = self.blocks.as_mut_slice();
        let src = other.blocks.as_slice();
        let mut i = 0usize;
        while i < count {
            dst[i] = dst[i].union(src[i]);
            i += 1;
        }
        Ok(())
    }

    /// In-place monotone bitwise-OR merge from a verified wire [`VerifiedBloomIndex`].
    pub fn merge_verified(&mut self, other: &VerifiedBloomIndex<'_>) -> Result<(), RemoteCasError> {
        let count = self.blocks.len();
        if count != other.block_count() {
            return Err(RemoteCasError::BloomBlockCountMismatch {
                left: count,
                right: other.block_count(),
            });
        }
        let dst = self.blocks.as_mut_slice();
        let mut i = 0usize;
        while i < count {
            if let Some(wire_block) = other.read_block(i) {
                dst[i] = dst[i].union(wire_block);
            }
            i += 1;
        }
        Ok(())
    }

    /// Compares two Bloom bitsets for exact equality across all blocks.
    #[inline]
    pub fn blocks_eq(&self, other: &BloomHaveIndex<'_>) -> bool {
        self.blocks.as_slice() == other.blocks.as_slice()
    }

    /// Total set bits across all 256-bit blocks.
    pub fn set_bits(&self) -> u64 {
        let mut total = 0u64;
        for block in self.blocks.as_slice() {
            total = total.saturating_add(u64::from(block.count_ones()));
        }
        total
    }

    /// Read-only slice of 32-byte-aligned blocks.
    #[inline]
    pub fn blocks(&self) -> &[BloomBlock] {
        self.blocks.as_slice()
    }
}

/// Zero-allocation membership probe over a contiguous slice of 256-bit split [`BloomBlock`]s
/// (reused by CSR multi-peer Bloom tables in `p2p_swarm.rs`, Rule 30).
///
/// Returns `false` only when `key` is **guaranteed absent** (0% false negatives).
#[inline]
pub fn bloom_blocks_might_have(blocks: &[BloomBlock], key: &[u8; 32]) -> bool {
    let count = blocks.len();
    if count == 0 {
        return false;
    }
    let (block_idx, masks) = split_block_probe(key, count);
    let Some(block) = blocks.get(block_idx) else {
        return false;
    };
    let mut lane = 0usize;
    while lane < BLOOM_BLOCK_WORDS {
        if (block.0[lane] & masks[lane]) != masks[lane] {
            return false;
        }
        lane += 1;
    }
    true
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for BloomHaveIndex<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Rule-74 verify-once zero-copy proof handle over a validated `BLZBLM01` Bloom have-index.
///
/// Can ONLY be constructed by [`decode_bloom`] (or [`decode_bloom_planted`]), which validates
/// `BLZBLM01` magic, version, block-count bounds, exact byte length, and the constant-time
/// 32-byte BLAKE3 trailer once on ingress.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct VerifiedBloomIndex<'a> {
    body: &'a [u8],
    block_count: usize,
    trailer: [u8; 32],
}

impl<'a> VerifiedBloomIndex<'a> {
    /// Number of 256-bit split blocks in this verified have-index.
    #[inline]
    pub const fn block_count(&self) -> usize {
        self.block_count
    }

    /// Exact verified `BLZBLM01` wire length in bytes.
    #[inline]
    pub const fn wire_len(&self) -> usize {
        BLOOM_HEADER_BYTES + self.body.len() + BLOOM_TRAILER_BYTES
    }

    /// Verified 32-byte BLAKE3 trailer digest covering header + body.
    #[inline]
    pub const fn trailer(&self) -> &[u8; 32] {
        &self.trailer
    }

    /// Zero-copy, zero-allocation membership test against the verified `BLZBLM01` wire bytes.
    ///
    /// Returns `false` only when `key` is **guaranteed absent** (0% false negatives).
    #[inline]
    pub fn might_have(&self, key: &[u8; 32]) -> bool {
        if self.block_count == 0 {
            return false;
        }
        let (block_idx, masks) = split_block_probe(key, self.block_count);
        let Some(block) = self.read_block(block_idx) else {
            return false;
        };
        let mut lane = 0usize;
        while lane < BLOOM_BLOCK_WORDS {
            if (block.0[lane] & masks[lane]) != masks[lane] {
                return false;
            }
            lane += 1;
        }
        true
    }

    #[inline]
    fn read_block(&self, block_idx: usize) -> Option<BloomBlock> {
        let start = block_idx.checked_mul(BLOOM_BLOCK_BYTES)?;
        let end = start.checked_add(BLOOM_BLOCK_BYTES)?;
        let raw = self.body.get(start..end)?;
        let mut words = [0u32; BLOOM_BLOCK_WORDS];
        let mut lane = 0usize;
        while lane < BLOOM_BLOCK_WORDS {
            let off = lane.checked_mul(4)?;
            let word_bytes: [u8; 4] = raw.get(off..off.checked_add(4)?)?.try_into().ok()?;
            words[lane] = u32::from_le_bytes(word_bytes);
            lane += 1;
        }
        Some(BloomBlock(words))
    }
}

/// Encodes `index` into the canonical `BLZBLM01` wire representation (`16 + blocks*32 + 32` bytes)
/// using caller-provided `alloc` (zero stored allocators).
pub fn encode_bloom<'id, A: Allocator>(
    index: &BloomHaveIndex<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedVec<'id, u8>, RemoteCasError> {
    let block_count = index.block_count();
    validate_block_count(block_count)?;
    let block_count_u32 = u32::try_from(block_count).map_err(|_| RemoteCasError::LengthOverflow)?;
    let body_len = block_count
        .checked_mul(BLOOM_BLOCK_BYTES)
        .ok_or(RemoteCasError::LengthOverflow)?;
    let total_len = BLOOM_HEADER_BYTES
        .checked_add(body_len)
        .and_then(|n| n.checked_add(BLOOM_TRAILER_BYTES))
        .ok_or(RemoteCasError::LengthOverflow)?;

    let mut out = LinearGuard::new(
        UnmanagedVec::try_with_capacity_in(alloc, total_len)
            .map_err(|_| RemoteCasError::AllocFailure)?,
        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
    );

    let mut hasher = blaze_ids::b3::Hasher::new();
    hasher.update(BLOOM_TRAILER_DOMAIN);

    push_and_hash(&mut out, &mut hasher, &BLOOM_MAGIC, alloc)?;
    push_and_hash(&mut out, &mut hasher, &BLOOM_VERSION.to_le_bytes(), alloc)?;
    push_and_hash(&mut out, &mut hasher, &block_count_u32.to_le_bytes(), alloc)?;

    for block in index.blocks() {
        let mut lane = 0usize;
        while lane < BLOOM_BLOCK_WORDS {
            push_and_hash(&mut out, &mut hasher, &block.0[lane].to_le_bytes(), alloc)?;
            lane += 1;
        }
    }

    let trailer = hasher.finalize();
    out.try_extend_from_slice(alloc, &trailer)
        .map_err(|_| RemoteCasError::AllocFailure)?;

    Ok(LinearGuard::dismiss(out))
}

/// Rule-74 verify-once decoder for `BLZBLM01`: checks magic, version, block-count bounds, exact
/// length, and constant-time 32-byte BLAKE3 trailer before returning [`VerifiedBloomIndex`].
pub fn decode_bloom<'a>(bytes: &'a [u8]) -> Result<VerifiedBloomIndex<'a>, RemoteCasError> {
    decode_bloom_planted(bytes, NoPlant)
}

/// [`decode_bloom`] with a typed [`Planted`] seam for DST negative controls.
pub fn decode_bloom_planted<'a>(
    bytes: &'a [u8],
    plant: impl Planted<RemoteCasPlant>,
) -> Result<VerifiedBloomIndex<'a>, RemoteCasError> {
    let min_len = BLOOM_HEADER_BYTES + BLOOM_TRAILER_BYTES;
    if bytes.len() < min_len {
        return Err(RemoteCasError::TruncatedFrame {
            actual: bytes.len(),
            expected_min: min_len,
        });
    }
    let magic = bytes.get(0..8).ok_or(RemoteCasError::BadMagic)?;
    if magic != BLOOM_MAGIC {
        return Err(RemoteCasError::BadMagic);
    }
    let version = read_u32_le(bytes, 8)?;
    if version != BLOOM_VERSION {
        return Err(RemoteCasError::UnsupportedVersion {
            found: version,
            expected: BLOOM_VERSION,
        });
    }
    let block_count_u32 = read_u32_le(bytes, 12)?;
    let block_count = usize::try_from(block_count_u32).map_err(|_| RemoteCasError::LengthOverflow)?;
    validate_block_count(block_count)?;

    let body_len = block_count
        .checked_mul(BLOOM_BLOCK_BYTES)
        .ok_or(RemoteCasError::LengthOverflow)?;
    let declared_total = BLOOM_HEADER_BYTES
        .checked_add(body_len)
        .and_then(|n| n.checked_add(BLOOM_TRAILER_BYTES))
        .ok_or(RemoteCasError::LengthOverflow)?;
    if bytes.len() != declared_total {
        return Err(RemoteCasError::FrameLengthMismatch {
            declared: declared_total,
            actual: bytes.len(),
        });
    }

    let trailer_offset = BLOOM_HEADER_BYTES
        .checked_add(body_len)
        .ok_or(RemoteCasError::LengthOverflow)?;
    let signed_prefix = bytes.get(0..trailer_offset).ok_or(RemoteCasError::LengthOverflow)?;
    let body = bytes
        .get(BLOOM_HEADER_BYTES..trailer_offset)
        .ok_or(RemoteCasError::LengthOverflow)?;
    let wire_trailer = read_array_32(bytes, trailer_offset)?;

    if !plant.has(RemoteCasPlant::SkipBloomTrailerVerify) {
        let mut hasher = blaze_ids::b3::Hasher::new();
        hasher.update(BLOOM_TRAILER_DOMAIN);
        hasher.update(signed_prefix);
        let expected_trailer = hasher.finalize();
        if !ct_eq_32(&expected_trailer, &wire_trailer) {
            return Err(RemoteCasError::BloomTrailerMismatch);
        }
    }

    Ok(VerifiedBloomIndex { body, block_count, trailer: wire_trailer })
}

// ---------------------------------------------------------------------------
// 2. Namespace Isolation, OIDC Auth, URL Builders & Verify-Once Records
// ---------------------------------------------------------------------------

/// Strict namespace isolation boundary for every content-addressed remote CAS record.
///
/// - [`RecordNamespace::PublicOss`]: read-only R2 Public Custom Domain CDN
///   (`https://cdn.pkg.ix.dev/pub/v1/<hex>`, `$0` Worker CPU, `$0` egress). Globally deduplicates
///   `std`, `serde`, `tokio`, `syn`, etc. across all repos. NEVER accepts private repo keys.
/// - [`RecordNamespace::OrgPrivate`]: authenticated R2 Edge Worker
///   (`https://pkg.ix.dev/orgs/<org_id>/v1/cas/batch`) via keyless GitHub OIDC JWT.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RecordNamespace {
    PublicOss,
    OrgPrivate { org_id: FixedOrgId },
}

impl RecordNamespace {
    /// Constructs a validated [`RecordNamespace::OrgPrivate`] from an ASCII org slug
    /// (`[a-z0-9_-]{1..=64}`).
    pub fn org_private(org_id: &str) -> Result<RecordNamespace, RemoteCasError> {
        let fixed = validate_org_id(org_id)?;
        Ok(RecordNamespace::OrgPrivate { org_id: fixed })
    }

    /// Validates this namespace (ensuring any `OrgPrivate` slug is well-formed).
    pub fn validate(&self) -> Result<(), RemoteCasError> {
        match *self {
            RecordNamespace::PublicOss => Ok(()),
            RecordNamespace::OrgPrivate { ref org_id } => {
                let _ = validate_org_id(org_id.as_str())?;
                Ok(())
            }
        }
    }

    /// Deterministic total ordering for canonical request batching (Rule 25).
    pub fn cmp_canonical(&self, other: &RecordNamespace) -> Ordering {
        match (self, other) {
            (RecordNamespace::PublicOss, RecordNamespace::PublicOss) => Ordering::Equal,
            (RecordNamespace::PublicOss, RecordNamespace::OrgPrivate { .. }) => Ordering::Less,
            (RecordNamespace::OrgPrivate { .. }, RecordNamespace::PublicOss) => Ordering::Greater,
            (
                RecordNamespace::OrgPrivate { org_id: a },
                RecordNamespace::OrgPrivate { org_id: b },
            ) => a.as_str().cmp(b.as_str()),
        }
    }
}

impl Show for RecordNamespace {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            RecordNamespace::PublicOss => {
                out.str("PublicOss");
            }
            RecordNamespace::OrgPrivate { ref org_id } => {
                out.str("OrgPrivate(").str(org_id.as_str()).str(")");
            }
        }
    }
}

impl DebugForm for RecordNamespace {
    fn debug<P: Put + ?Sized>(&self, out: &mut P) {
        self.show(out);
    }
}

/// Content-addressed BLAKE3 key tagged with its strict [`RecordNamespace`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct NamespacedKey {
    pub key: [u8; 32],
    pub namespace: RecordNamespace,
}

/// Locally produced record candidate considered for delta-only remote push.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ProducedRecord {
    pub key: [u8; 32],
    pub namespace: RecordNamespace,
    pub byte_len: u64,
}

/// Keyless authentication & write-authorization level for remote CAS pushes.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PushAuth<'a> {
    /// Unauthenticated / read-only context: cannot push to any namespace.
    ReadOnly,
    /// Keyless GitHub Actions OIDC JWT for one organization (`Authorization: Bearer <oidc-jwt>`).
    ///
    /// Authorized ONLY to push [`RecordNamespace::OrgPrivate`] matching `org_id`.
    /// NEVER permitted to push [`RecordNamespace::PublicOss`] (prevents untrusted PRs from
    /// poisoning global OSS cache records).
    GitHubOidcOrg { org_id: FixedOrgId, oidc_jwt: &'a str },
    /// Trusted CI/release builder authorized to push signed [`RecordNamespace::PublicOss`] records
    /// and (if `org_id` is `Some`) matching [`RecordNamespace::OrgPrivate`] records.
    TrustedBuilder { org_id: Option<FixedOrgId>, oidc_jwt: &'a str },
}

impl<'a> PushAuth<'a> {
    /// Validates `org_id` and OIDC JWT structure without allocating.
    pub fn validate(&self) -> Result<(), RemoteCasError> {
        match *self {
            PushAuth::ReadOnly => Ok(()),
            PushAuth::GitHubOidcOrg { ref org_id, oidc_jwt } => {
                let _ = validate_org_id(org_id.as_str())?;
                validate_oidc_jwt(oidc_jwt)?;
                Ok(())
            }
            PushAuth::TrustedBuilder { ref org_id, oidc_jwt } => {
                if let Some(id) = org_id {
                    let _ = validate_org_id(id.as_str())?;
                }
                validate_oidc_jwt(oidc_jwt)?;
                Ok(())
            }
        }
    }

    /// Returns `true` if `self` is authorized to push records into `namespace`.
    pub fn can_push_namespace(&self, namespace: RecordNamespace) -> bool {
        match (*self, namespace) {
            (PushAuth::ReadOnly, _) => false,
            (PushAuth::GitHubOidcOrg { .. }, RecordNamespace::PublicOss) => false,
            (
                PushAuth::GitHubOidcOrg { org_id: auth_org, .. },
                RecordNamespace::OrgPrivate { org_id },
            ) => auth_org == org_id,
            (PushAuth::TrustedBuilder { .. }, RecordNamespace::PublicOss) => true,
            (
                PushAuth::TrustedBuilder { org_id: Some(auth_org), .. },
                RecordNamespace::OrgPrivate { org_id },
            ) => auth_org == org_id,
            (PushAuth::TrustedBuilder { org_id: None, .. }, RecordNamespace::OrgPrivate { .. }) => {
                false
            }
        }
    }

    /// Formats `Authorization: Bearer <oidc-jwt>` using `blaze_text::Put` (zero `core::fmt`).
    pub fn authorization_header(&self) -> Result<Option<FixedString<MAX_AUTH_HEADER_BYTES>>, RemoteCasError> {
        match *self {
            PushAuth::ReadOnly => Ok(None),
            PushAuth::GitHubOidcOrg { oidc_jwt, .. } | PushAuth::TrustedBuilder { oidc_jwt, .. } => {
                self.validate()?;
                let header = format_oidc_authorization_header(oidc_jwt)?;
                Ok(Some(header))
            }
        }
    }
}

/// Checks single-namespace push authorization, returning [`RemoteCasError::UnauthorizedPush`] on
/// denial.
pub fn authorize_push(namespace: RecordNamespace, auth: PushAuth<'_>) -> Result<(), RemoteCasError> {
    namespace.validate()?;
    auth.validate()?;
    if !auth.can_push_namespace(namespace) {
        return Err(RemoteCasError::UnauthorizedPush { namespace });
    }
    Ok(())
}

/// Formats the read-only R2 Public Custom Domain CDN URL for a `PublicOss` key:
/// `https://cdn.pkg.ix.dev/pub/v1/<64-lowercase-hex>`.
pub fn public_cdn_record_url(key: &[u8; 32]) -> FixedString<MAX_URL_BYTES> {
    let hex = hex32(key);
    let mut url = FixedString::<MAX_URL_BYTES>::new();
    url.str(PUBLIC_CDN_BASE_URL).str(hex.as_str());
    url
}

/// Formats the authenticated 1-RTT batch endpoint URL for an organization:
/// `https://pkg.ix.dev/orgs/<org_id>/v1/cas/batch`.
pub fn org_private_batch_url(org_id: &str) -> Result<FixedString<MAX_URL_BYTES>, RemoteCasError> {
    let clean = validate_org_id(org_id)?;
    let mut url = FixedString::<MAX_URL_BYTES>::new();
    url.str(EDGE_WORKER_BASE_URL)
        .str("/orgs/")
        .str(clean.as_str())
        .str("/v1/cas/batch");
    if url.is_refused() {
        return Err(RemoteCasError::FormattedTextOverflow);
    }
    Ok(url)
}

/// Formats the org-private Bloom have-index prefetch URL:
/// `https://pkg.ix.dev/orgs/<org_id>/v1/cas/have-index`.
pub fn org_private_have_index_url(org_id: &str) -> Result<FixedString<MAX_URL_BYTES>, RemoteCasError> {
    let clean = validate_org_id(org_id)?;
    let mut url = FixedString::<MAX_URL_BYTES>::new();
    url.str(EDGE_WORKER_BASE_URL)
        .str("/orgs/")
        .str(clean.as_str())
        .str(HAVE_INDEX_PATH_SUFFIX);
    if url.is_refused() {
        return Err(RemoteCasError::FormattedTextOverflow);
    }
    Ok(url)
}

/// Formats the org-private `.blzpgo` boot prefetch URL:
/// `https://pkg.ix.dev/orgs/<org_id>/v1/pgo/latest.blzpgo`.
pub fn org_private_pgo_url(org_id: &str) -> Result<FixedString<MAX_URL_BYTES>, RemoteCasError> {
    let clean = validate_org_id(org_id)?;
    let mut url = FixedString::<MAX_URL_BYTES>::new();
    url.str(EDGE_WORKER_BASE_URL)
        .str("/orgs/")
        .str(clean.as_str())
        .str(PGO_PROFILE_PATH_SUFFIX);
    if url.is_refused() {
        return Err(RemoteCasError::FormattedTextOverflow);
    }
    Ok(url)
}

/// Formats the trusted-builder public OSS batch push URL:
/// `https://pkg.ix.dev/pub/v1/cas/batch`.
pub fn public_trusted_push_batch_url() -> FixedString<MAX_URL_BYTES> {
    let mut url = FixedString::<MAX_URL_BYTES>::new();
    url.str(EDGE_WORKER_BASE_URL).str("/pub/v1/cas/batch");
    url
}

/// Formats `Authorization: Bearer <oidc-jwt>` after validating JWT syntax (zero `core::fmt`).
pub fn format_oidc_authorization_header(
    oidc_jwt: &str,
) -> Result<FixedString<MAX_AUTH_HEADER_BYTES>, RemoteCasError> {
    validate_oidc_jwt(oidc_jwt)?;
    let mut out = FixedString::<MAX_AUTH_HEADER_BYTES>::new();
    out.str("Authorization: Bearer ").str(oidc_jwt);
    if out.is_refused() {
        return Err(RemoteCasError::FormattedTextOverflow);
    }
    Ok(out)
}

/// Rule-74 verify-once proof handle over a remote record verified for `~/.blaze/store` ingress.
///
/// Can ONLY be constructed by [`verify_fetched_record`] (or [`verify_fetched_record_planted`])
/// after checking the byte size cap, `PublicOss` publisher signature requirement, and
/// constant-time BLAKE3 content digest equality.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct VerifiedRemoteRecord<'a> {
    key: [u8; 32],
    namespace: RecordNamespace,
    payload: &'a [u8],
    signature_verified: bool,
}

impl<'a> VerifiedRemoteRecord<'a> {
    #[inline]
    pub const fn key(&self) -> &[u8; 32] {
        &self.key
    }

    #[inline]
    pub const fn namespace(&self) -> RecordNamespace {
        self.namespace
    }

    #[inline]
    pub const fn payload(&self) -> &'a [u8] {
        self.payload
    }

    #[inline]
    pub const fn signature_verified(&self) -> bool {
        self.signature_verified
    }
}

/// Rule-74 verify-once trust boundary for every remote record before entering `~/.blaze/store`.
///
/// Checks in strict order:
/// 1. `expected_ns` validity (`OrgPrivate` slug validation).
/// 2. `payload_bytes.len() <= max_bytes`.
/// 3. For [`RecordNamespace::PublicOss`], `signature_ok` MUST be `true`.
/// 4. Constant-time BLAKE3 content digest `BLAKE3(payload_bytes) == expected_key`.
pub fn verify_fetched_record<'a>(
    expected_key: &[u8; 32],
    expected_ns: RecordNamespace,
    max_bytes: u64,
    payload_bytes: &'a [u8],
    signature_ok: bool,
) -> Result<VerifiedRemoteRecord<'a>, RemoteCasError> {
    verify_fetched_record_planted(
        expected_key,
        expected_ns,
        max_bytes,
        payload_bytes,
        signature_ok,
        NoPlant,
    )
}

/// [`verify_fetched_record`] with a typed [`Planted`] seam for DST negative controls.
pub fn verify_fetched_record_planted<'a>(
    expected_key: &[u8; 32],
    expected_ns: RecordNamespace,
    max_bytes: u64,
    payload_bytes: &'a [u8],
    signature_ok: bool,
    plant: impl Planted<RemoteCasPlant>,
) -> Result<VerifiedRemoteRecord<'a>, RemoteCasError> {
    expected_ns.validate()?;

    let actual_len = u64::try_from(payload_bytes.len()).map_err(|_| RemoteCasError::LengthOverflow)?;
    if actual_len > max_bytes {
        return Err(RemoteCasError::PayloadTooLarge { actual: actual_len, max: max_bytes });
    }

    if matches!(expected_ns, RecordNamespace::PublicOss) && !signature_ok {
        return Err(RemoteCasError::UnsignedPublicRecord { key: *expected_key });
    }

    if !plant.has(RemoteCasPlant::SkipRecordDigestCheck) {
        let actual_digest = blaze_ids::b3::hash(payload_bytes);
        if !ct_eq_32(&actual_digest, expected_key) {
            return Err(RemoteCasError::RecordDigestMismatch {
                expected: *expected_key,
                actual: actual_digest,
            });
        }
    }

    Ok(VerifiedRemoteRecord {
        key: *expected_key,
        namespace: expected_ns,
        payload: payload_bytes,
        signature_verified: signature_ok,
    })
}

// ---------------------------------------------------------------------------
// Pull & Delta-Push Plans (zero stored allocators, flat CSR storage)
// ---------------------------------------------------------------------------

/// One read-only public CDN fetch (`GET https://cdn.pkg.ix.dev/pub/v1/<hex>`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PublicCdnFetch {
    pub key: [u8; 32],
    pub url: FixedString<MAX_URL_BYTES>,
}

/// One chunked 1-RTT private `POST /v1/cas/batch` pull slice (`1..=MAX_BATCH_KEYS`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PrivateBatchFetch {
    pub org_id: FixedOrgId,
    pub endpoint_url: FixedString<MAX_URL_BYTES>,
    key_offset: u32,
    key_len: u16,
}

impl PrivateBatchFetch {
    /// Number of keys in this 1-RTT batch request (`1..=256`).
    #[inline]
    pub fn key_count(&self) -> usize {
        usize::from(self.key_len)
    }
}

/// Result of [`RemoteCasPlanner::plan_pull`] (flat CSR buffers, zero stored allocators).
#[blaze::linear]
pub struct PullPlan<'id> {
    public_cdn_fetches: UnmanagedVec<'id, PublicCdnFetch>,
    private_batches: UnmanagedVec<'id, PrivateBatchFetch>,
    private_batch_keys: UnmanagedVec<'id, [u8; 32]>,
    skipped_local_count: usize,
    skipped_bloom_miss_count: usize,
    skipped_duplicate_count: usize,
}

impl<'id> PullPlan<'id> {
    /// Frees all backing vectors in `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let PullPlan {
            public_cdn_fetches,
            private_batches,
            private_batch_keys,
            ..
        } = self;
        let _g1 = LinearGuard::new(private_batch_keys, move |v| v.free(alloc));
        let _g2 = LinearGuard::new(private_batches, move |v| v.free(alloc));
        public_cdn_fetches.free(alloc);
    }

    #[inline]
    pub fn public_cdn_fetches(&self) -> &[PublicCdnFetch] {
        self.public_cdn_fetches.as_slice()
    }

    #[inline]
    pub fn private_batches(&self) -> &[PrivateBatchFetch] {
        self.private_batches.as_slice()
    }

    /// Returns the exact slice of `1..=MAX_BATCH_KEYS` keys carried by `batch`.
    #[inline]
    pub fn batch_keys(&self, batch: &PrivateBatchFetch) -> &[[u8; 32]] {
        let start = usize::try_from(batch.key_offset).unwrap_or(0);
        let len = usize::from(batch.key_len);
        let end = start.saturating_add(len);
        self.private_batch_keys.as_slice().get(start..end).unwrap_or(&[])
    }

    /// Total number of org-private keys across all 1-RTT batch fetches.
    #[inline]
    pub fn private_key_count(&self) -> usize {
        self.private_batch_keys.len()
    }

    #[inline]
    pub const fn skipped_local_count(&self) -> usize {
        self.skipped_local_count
    }

    #[inline]
    pub const fn skipped_bloom_miss_count(&self) -> usize {
        self.skipped_bloom_miss_count
    }

    #[inline]
    pub const fn skipped_duplicate_count(&self) -> usize {
        self.skipped_duplicate_count
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for PullPlan<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// One chunked delta-only `POST /v1/cas/batch` push slice (`1..=MAX_BATCH_KEYS`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct DeltaPushBatch {
    pub namespace: RecordNamespace,
    pub endpoint_url: FixedString<MAX_URL_BYTES>,
    pub total_bytes: u64,
    record_offset: u32,
    record_len: u16,
}

impl DeltaPushBatch {
    /// Number of delta records in this batch (`1..=256`).
    #[inline]
    pub fn record_count(&self) -> usize {
        usize::from(self.record_len)
    }
}

/// Result of [`RemoteCasPlanner::plan_delta_push`] (flat CSR buffers, zero stored allocators).
#[blaze::linear]
pub struct DeltaPushPlan<'id> {
    batches: UnmanagedVec<'id, DeltaPushBatch>,
    records: UnmanagedVec<'id, ProducedRecord>,
    delta_bytes: u64,
    total_candidate_bytes: u64,
    skipped_already_cached_count: usize,
    skipped_already_cached_bytes: u64,
    blocked_public_count: usize,
    blocked_cross_org_count: usize,
    skipped_duplicate_count: usize,
}

impl<'id> DeltaPushPlan<'id> {
    /// Frees all backing vectors in `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let DeltaPushPlan { batches, records, .. } = self;
        let _g = LinearGuard::new(records, move |v| v.free(alloc));
        batches.free(alloc);
    }

    #[inline]
    pub fn batches(&self) -> &[DeltaPushBatch] {
        self.batches.as_slice()
    }

    #[inline]
    pub fn all_records(&self) -> &[ProducedRecord] {
        self.records.as_slice()
    }

    /// Returns the exact slice of `1..=MAX_BATCH_KEYS` records carried by `batch`.
    #[inline]
    pub fn batch_records(&self, batch: &DeltaPushBatch) -> &[ProducedRecord] {
        let start = usize::try_from(batch.record_offset).unwrap_or(0);
        let len = usize::from(batch.record_len);
        let end = start.saturating_add(len);
        self.records.as_slice().get(start..end).unwrap_or(&[])
    }

    #[inline]
    pub const fn delta_bytes(&self) -> u64 {
        self.delta_bytes
    }

    #[inline]
    pub const fn total_candidate_bytes(&self) -> u64 {
        self.total_candidate_bytes
    }

    #[inline]
    pub const fn skipped_already_cached_count(&self) -> usize {
        self.skipped_already_cached_count
    }

    #[inline]
    pub const fn skipped_already_cached_bytes(&self) -> u64 {
        self.skipped_already_cached_bytes
    }

    #[inline]
    pub const fn blocked_public_count(&self) -> usize {
        self.blocked_public_count
    }

    #[inline]
    pub const fn blocked_cross_org_count(&self) -> usize {
        self.blocked_cross_org_count
    }

    #[inline]
    pub const fn skipped_duplicate_count(&self) -> usize {
        self.skipped_duplicate_count
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for DeltaPushPlan<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Pure namespace-isolated 1-RTT pull and delta-only push planner.
pub struct RemoteCasPlanner;

impl RemoteCasPlanner {
    /// Plans a zero-tarball pull against `bloom_index`:
    /// - Skips keys already present in `local_present`.
    /// - Filters remaining keys through [`VerifiedBloomIndex::might_have`] (zero HTTP calls on
    ///   guaranteed misses!).
    /// - Splits hits cleanly into `PublicOss` CDN GETs (`https://cdn.pkg.ix.dev/pub/v1/<hex>`)
    ///   and `OrgPrivate` 1-RTT batch POSTs chunked into `<= MAX_BATCH_KEYS (256)` keys per batch.
    pub fn plan_pull<'id, A: Allocator>(
        needed_keys: &[NamespacedKey],
        local_present: &[[u8; 32]],
        bloom_index: &VerifiedBloomIndex<'_>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<PullPlan<'id>, RemoteCasError> {
        RemoteCasPlanner::plan_pull_planted(needed_keys, local_present, bloom_index, alloc, NoPlant)
    }

    /// [`RemoteCasPlanner::plan_pull`] with a typed [`Planted`] seam for DST negative controls.
    pub fn plan_pull_planted<'id, A: Allocator>(
        needed_keys: &[NamespacedKey],
        local_present: &[[u8; 32]],
        bloom_index: &VerifiedBloomIndex<'_>,
        alloc: &BrandedAlloc<'id, A>,
        plant: impl Planted<RemoteCasPlant>,
    ) -> Result<PullPlan<'id>, RemoteCasError> {
        // Sort a scratch copy of `local_present` for O(log M) lookup without requiring caller sort.
        let mut sorted_local = LinearGuard::new(
            UnmanagedVec::try_from_slice_in(alloc, local_present)
                .map_err(|_| RemoteCasError::AllocFailure)?,
            move |v: UnmanagedVec<'id, [u8; 32]>| v.free(alloc),
        );
        sorted_local.as_mut_slice().sort_unstable();

        // Filter local hits and guaranteed Bloom misses in a single O(N log M) pass so we only
        // allocate and sort the surviving remote hits!
        let mut remote_hits = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, NamespacedKey>| v.free(alloc),
        );
        let mut skipped_local_count = 0usize;
        let mut skipped_bloom_miss_count = 0usize;

        for item in needed_keys {
            item.namespace.validate()?;
            if sorted_local.as_slice().binary_search(&item.key).is_ok() {
                skipped_local_count = skipped_local_count.saturating_add(1);
                continue;
            }
            if !bloom_index.might_have(&item.key) {
                skipped_bloom_miss_count = skipped_bloom_miss_count.saturating_add(1);
                continue;
            }
            remote_hits
                .try_push(alloc, *item)
                .map_err(|_| RemoteCasError::AllocFailure)?;
        }

        // Canonically sort & deduplicate only the surviving remote hits (Rule 25).
        remote_hits.as_mut_slice().sort_unstable_by(|a, b| {
            a.namespace
                .cmp_canonical(&b.namespace)
                .then_with(|| a.key.cmp(&b.key))
        });

        let mut public_cdn_fetches = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, PublicCdnFetch>| v.free(alloc),
        );
        let mut private_batches = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, PrivateBatchFetch>| v.free(alloc),
        );
        let mut private_batch_keys = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, [u8; 32]>| v.free(alloc),
        );

        let mut skipped_duplicate_count = 0usize;

        let mut prev_seen: Option<NamespacedKey> = None;
        let mut open_org: Option<(FixedOrgId, FixedString<MAX_URL_BYTES>, u32, u16)> = None;

        for item in remote_hits.as_slice() {
            if prev_seen == Some(*item) {
                skipped_duplicate_count = skipped_duplicate_count.saturating_add(1);
                continue;
            }
            prev_seen = Some(*item);

            match item.namespace {
                RecordNamespace::PublicOss => {
                    public_cdn_fetches
                        .try_push(
                            alloc,
                            PublicCdnFetch {
                                key: item.key,
                                url: public_cdn_record_url(&item.key),
                            },
                        )
                        .map_err(|_| RemoteCasError::AllocFailure)?;
                }
                RecordNamespace::OrgPrivate { org_id } => {
                    if plant.has(RemoteCasPlant::LeakPrivateKeyToPublicCdn) {
                        public_cdn_fetches
                            .try_push(
                                alloc,
                                PublicCdnFetch {
                                    key: item.key,
                                    url: public_cdn_record_url(&item.key),
                                },
                            )
                            .map_err(|_| RemoteCasError::AllocFailure)?;
                        continue;
                    }

                    let need_new_chunk = match open_org {
                        Some((cur_org, _, _, cur_len)) => {
                            cur_org != org_id || usize::from(cur_len) >= MAX_BATCH_KEYS
                        }
                        None => true,
                    };

                    if need_new_chunk {
                        if let Some((cur_org, cur_url, cur_off, cur_len)) = open_org.take() {
                            private_batches
                                .try_push(
                                    alloc,
                                    PrivateBatchFetch {
                                        org_id: cur_org,
                                        endpoint_url: cur_url,
                                        key_offset: cur_off,
                                        key_len: cur_len,
                                    },
                                )
                                .map_err(|_| RemoteCasError::AllocFailure)?;
                        }
                        let offset = u32::try_from(private_batch_keys.len())
                            .map_err(|_| RemoteCasError::LengthOverflow)?;
                        let endpoint_url = org_private_batch_url(org_id.as_str())?;
                        open_org = Some((org_id, endpoint_url, offset, 0));
                    }

                    private_batch_keys
                        .try_push(alloc, item.key)
                        .map_err(|_| RemoteCasError::AllocFailure)?;
                    if let Some((_, _, _, ref mut cur_len)) = open_org {
                        *cur_len = cur_len
                            .checked_add(1)
                            .ok_or(RemoteCasError::LengthOverflow)?;
                    }
                }
            }
        }

        if let Some((cur_org, cur_url, cur_off, cur_len)) = open_org.take() {
            private_batches
                .try_push(
                    alloc,
                    PrivateBatchFetch {
                        org_id: cur_org,
                        endpoint_url: cur_url,
                        key_offset: cur_off,
                        key_len: cur_len,
                    },
                )
                .map_err(|_| RemoteCasError::AllocFailure)?;
        }

        Ok(PullPlan {
            public_cdn_fetches: LinearGuard::dismiss(public_cdn_fetches),
            private_batches: LinearGuard::dismiss(private_batches),
            private_batch_keys: LinearGuard::dismiss(private_batch_keys),
            skipped_local_count,
            skipped_bloom_miss_count,
            skipped_duplicate_count,
        })
    }

    /// Plans a delta-only remote CAS push against `bloom_index` under `auth`:
    /// - Blocks unauthorized namespaces (`PublicOss` allowed ONLY for [`PushAuth::TrustedBuilder`],
    ///   `OrgPrivate` allowed ONLY for matching `org_id`).
    /// - Filters out every key already present in [`VerifiedBloomIndex::might_have`] so ONLY the
    ///   true delta (e.g. 5–20 newly compiled records) is uploaded instead of a multi-GB tarball.
    /// - Chunks accepted delta records into `<= MAX_BATCH_KEYS (256)` batches per namespace.
    pub fn plan_delta_push<'id, A: Allocator>(
        produced_keys: &[ProducedRecord],
        bloom_index: &VerifiedBloomIndex<'_>,
        auth: PushAuth<'_>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<DeltaPushPlan<'id>, RemoteCasError> {
        RemoteCasPlanner::plan_delta_push_planted(
            produced_keys,
            bloom_index,
            auth,
            alloc,
            NoPlant,
        )
    }

    /// [`RemoteCasPlanner::plan_delta_push`] with a typed [`Planted`] seam for DST negative controls.
    pub fn plan_delta_push_planted<'id, A: Allocator>(
        produced_keys: &[ProducedRecord],
        bloom_index: &VerifiedBloomIndex<'_>,
        auth: PushAuth<'_>,
        alloc: &BrandedAlloc<'id, A>,
        plant: impl Planted<RemoteCasPlant>,
    ) -> Result<DeltaPushPlan<'id>, RemoteCasError> {
        auth.validate()?;

        // Filter unauthorized namespaces and already-cached Bloom keys in O(N) BEFORE sorting,
        // so a 10,000-record workspace with a 12-record PR edit only sorts 12 delta records!
        let mut delta_candidates = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, ProducedRecord>| v.free(alloc),
        );
        let mut total_candidate_bytes = 0u64;
        let mut skipped_already_cached_count = 0usize;
        let mut skipped_already_cached_bytes = 0u64;
        let mut blocked_public_count = 0usize;
        let mut blocked_cross_org_count = 0usize;

        let skip_bloom = plant.has(RemoteCasPlant::SkipBloomDeltaFilter);
        for rec in produced_keys {
            rec.namespace.validate()?;
            total_candidate_bytes = total_candidate_bytes.saturating_add(rec.byte_len);

            if !auth.can_push_namespace(rec.namespace) {
                match rec.namespace {
                    RecordNamespace::PublicOss => {
                        blocked_public_count = blocked_public_count.saturating_add(1);
                    }
                    RecordNamespace::OrgPrivate { .. } => {
                        blocked_cross_org_count = blocked_cross_org_count.saturating_add(1);
                    }
                }
                continue;
            }

            if !skip_bloom && bloom_index.might_have(&rec.key) {
                skipped_already_cached_count = skipped_already_cached_count.saturating_add(1);
                skipped_already_cached_bytes =
                    skipped_already_cached_bytes.saturating_add(rec.byte_len);
                continue;
            }

            delta_candidates
                .try_push(alloc, *rec)
                .map_err(|_| RemoteCasError::AllocFailure)?;
        }

        delta_candidates.as_mut_slice().sort_unstable_by(|a, b| {
            a.namespace
                .cmp_canonical(&b.namespace)
                .then_with(|| a.key.cmp(&b.key))
        });

        let mut batches = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, DeltaPushBatch>| v.free(alloc),
        );
        let mut records = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, ProducedRecord>| v.free(alloc),
        );

        let mut delta_bytes = 0u64;
        let mut skipped_duplicate_count = 0usize;

        let mut prev_seen: Option<(RecordNamespace, [u8; 32])> = None;
        let mut open_batch: Option<(RecordNamespace, FixedString<MAX_URL_BYTES>, u64, u32, u16)> =
            None;

        for rec in delta_candidates.as_slice() {
            let ident = (rec.namespace, rec.key);
            if prev_seen == Some(ident) {
                skipped_duplicate_count = skipped_duplicate_count.saturating_add(1);
                continue;
            }
            prev_seen = Some(ident);

            let need_new_batch = match open_batch {
                Some((cur_ns, _, _, _, cur_len)) => {
                    cur_ns != rec.namespace || usize::from(cur_len) >= MAX_BATCH_KEYS
                }
                None => true,
            };

            if need_new_batch {
                if let Some((cur_ns, cur_url, cur_bytes, cur_off, cur_len)) = open_batch.take() {
                    batches
                        .try_push(
                            alloc,
                            DeltaPushBatch {
                                namespace: cur_ns,
                                endpoint_url: cur_url,
                                total_bytes: cur_bytes,
                                record_offset: cur_off,
                                record_len: cur_len,
                            },
                        )
                        .map_err(|_| RemoteCasError::AllocFailure)?;
                }
                let offset = u32::try_from(records.len())
                    .map_err(|_| RemoteCasError::LengthOverflow)?;
                let url = namespace_push_batch_url(rec.namespace)?;
                open_batch = Some((rec.namespace, url, 0, offset, 0));
            }

            records
                .try_push(alloc, *rec)
                .map_err(|_| RemoteCasError::AllocFailure)?;
            delta_bytes = delta_bytes.saturating_add(rec.byte_len);
            if let Some((_, _, ref mut cur_bytes, _, ref mut cur_len)) = open_batch {
                *cur_bytes = cur_bytes.saturating_add(rec.byte_len);
                *cur_len = cur_len
                    .checked_add(1)
                    .ok_or(RemoteCasError::LengthOverflow)?;
            }
        }

        if let Some((cur_ns, cur_url, cur_bytes, cur_off, cur_len)) = open_batch.take() {
            batches
                .try_push(
                    alloc,
                    DeltaPushBatch {
                        namespace: cur_ns,
                        endpoint_url: cur_url,
                        total_bytes: cur_bytes,
                        record_offset: cur_off,
                        record_len: cur_len,
                    },
                )
                .map_err(|_| RemoteCasError::AllocFailure)?;
        }

        Ok(DeltaPushPlan {
            batches: LinearGuard::dismiss(batches),
            records: LinearGuard::dismiss(records),
            delta_bytes,
            total_candidate_bytes,
            skipped_already_cached_count,
            skipped_already_cached_bytes,
            blocked_public_count,
            blocked_cross_org_count,
            skipped_duplicate_count,
        })
    }
}

// ---------------------------------------------------------------------------
// 3. `BLZBAT01` Deterministic Bounded Wire Codecs (`POST /v1/cas/batch`)
// ---------------------------------------------------------------------------

/// Verified zero-copy view over a `BLZBAT01` 1-RTT pull batch request (`1..=MAX_BATCH_KEYS`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct VerifiedPullBatchReq<'a> {
    keys_bytes: &'a [u8],
    count: usize,
    trailer: [u8; 32],
}

impl<'a> VerifiedPullBatchReq<'a> {
    #[inline]
    pub const fn len(&self) -> usize {
        self.count
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.count == 0
    }

    #[inline]
    pub const fn trailer(&self) -> &[u8; 32] {
        &self.trailer
    }

    /// Returns the `index`-th requested 32-byte key.
    #[inline]
    pub fn key(&self, index: usize) -> Option<[u8; 32]> {
        if index >= self.count {
            return None;
        }
        let start = index.checked_mul(32)?;
        read_array_32(self.keys_bytes, start).ok()
    }
}

/// Encodes a `BLZBAT01` 1-RTT pull batch request (`1..=MAX_BATCH_KEYS` keys + BLAKE3 trailer).
pub fn encode_pull_batch_req<'id, A: Allocator>(
    keys: &[[u8; 32]],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedVec<'id, u8>, RemoteCasError> {
    if keys.is_empty() || keys.len() > MAX_BATCH_KEYS {
        return Err(RemoteCasError::InvalidBatchCount {
            count: keys.len(),
            max: MAX_BATCH_KEYS,
        });
    }
    let count_u16 = u16::try_from(keys.len()).map_err(|_| RemoteCasError::LengthOverflow)?;
    let body_len = keys
        .len()
        .checked_mul(32)
        .ok_or(RemoteCasError::LengthOverflow)?;
    let total_len = BATCH_HEADER_BYTES
        .checked_add(body_len)
        .and_then(|n| n.checked_add(BATCH_TRAILER_BYTES))
        .ok_or(RemoteCasError::LengthOverflow)?;

    let mut out = LinearGuard::new(
        UnmanagedVec::try_with_capacity_in(alloc, total_len)
            .map_err(|_| RemoteCasError::AllocFailure)?,
        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
    );
    let mut hasher = blaze_ids::b3::Hasher::new();
    hasher.update(BATCH_TRAILER_DOMAIN);

    write_batch_header(&mut out, &mut hasher, BATCH_KIND_PULL_REQ, count_u16, alloc)?;
    for key in keys {
        push_and_hash(&mut out, &mut hasher, key, alloc)?;
    }
    let trailer = hasher.finalize();
    out.try_extend_from_slice(alloc, &trailer)
        .map_err(|_| RemoteCasError::AllocFailure)?;
    Ok(LinearGuard::dismiss(out))
}

/// Decodes and verifies a `BLZBAT01` 1-RTT pull batch request (zero-copy).
pub fn decode_pull_batch_req<'a>(bytes: &'a [u8]) -> Result<VerifiedPullBatchReq<'a>, RemoteCasError> {
    let (count, body, trailer) = parse_batch_envelope(bytes, BATCH_KIND_PULL_REQ)?;
    if count == 0 || count > MAX_BATCH_KEYS {
        return Err(RemoteCasError::InvalidBatchCount { count, max: MAX_BATCH_KEYS });
    }
    let expected_body = count.checked_mul(32).ok_or(RemoteCasError::LengthOverflow)?;
    if body.len() != expected_body {
        return Err(RemoteCasError::FrameLengthMismatch {
            declared: BATCH_HEADER_BYTES + expected_body + BATCH_TRAILER_BYTES,
            actual: bytes.len(),
        });
    }
    Ok(VerifiedPullBatchReq { keys_bytes: body, count, trailer })
}

/// Per-key lookup status inside a `BLZBAT01` pull batch response.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum BatchItemStatus {
    Missing,
    Found,
}

/// One borrowed response entry in a `BLZBAT01` pull batch response.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct BatchRespItem<'a> {
    pub key: [u8; 32],
    pub status: BatchItemStatus,
    pub signature_verified: bool,
    pub payload: &'a [u8],
}

/// Decoded zero-copy `BLZBAT01` pull batch response (zero stored allocators).
#[blaze::linear]
pub struct DecodedPullBatchResp<'a, 'id> {
    items: UnmanagedVec<'id, BatchRespItem<'a>>,
    trailer: [u8; 32],
}

impl<'a, 'id> DecodedPullBatchResp<'a, 'id> {
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let DecodedPullBatchResp { items, .. } = self;
        items.free(alloc);
    }

    #[inline]
    pub fn items(&self) -> &[BatchRespItem<'a>] {
        self.items.as_slice()
    }

    #[inline]
    pub const fn trailer(&self) -> &[u8; 32] {
        &self.trailer
    }
}

impl<'b, 'a, 'id, A: Allocator> DropWith<&'b BrandedAlloc<'id, A>> for DecodedPullBatchResp<'a, 'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'b BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Encodes a `BLZBAT01` 1-RTT pull batch response (`0..=MAX_BATCH_KEYS` items + BLAKE3 trailer).
pub fn encode_pull_batch_resp<'id, A: Allocator>(
    items: &[BatchRespItem<'_>],
    max_payload_bytes: usize,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedVec<'id, u8>, RemoteCasError> {
    if items.len() > MAX_BATCH_KEYS {
        return Err(RemoteCasError::InvalidBatchCount {
            count: items.len(),
            max: MAX_BATCH_KEYS,
        });
    }
    let count_u16 = u16::try_from(items.len()).map_err(|_| RemoteCasError::LengthOverflow)?;

    let mut total_payload = 0usize;
    for item in items {
        if item.status == BatchItemStatus::Missing && !item.payload.is_empty() {
            let len_u32 = u32::try_from(item.payload.len()).unwrap_or(u32::MAX);
            return Err(RemoteCasError::MissingItemHasPayload { payload_len: len_u32 });
        }
        total_payload = total_payload
            .checked_add(item.payload.len())
            .ok_or(RemoteCasError::LengthOverflow)?;
        if total_payload > max_payload_bytes {
            return Err(RemoteCasError::BatchPayloadTooLarge {
                actual: total_payload,
                max: max_payload_bytes,
            });
        }
    }

    // Per-item header = 32 (key) + 1 (status) + 1 (sig_ok) + 2 (reserved) + 4 (payload_len) = 40 B.
    let item_headers = items
        .len()
        .checked_mul(40)
        .ok_or(RemoteCasError::LengthOverflow)?;
    let total_len = BATCH_HEADER_BYTES
        .checked_add(item_headers)
        .and_then(|n| n.checked_add(total_payload))
        .and_then(|n| n.checked_add(BATCH_TRAILER_BYTES))
        .ok_or(RemoteCasError::LengthOverflow)?;

    let mut out = LinearGuard::new(
        UnmanagedVec::try_with_capacity_in(alloc, total_len)
            .map_err(|_| RemoteCasError::AllocFailure)?,
        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
    );
    let mut hasher = blaze_ids::b3::Hasher::new();
    hasher.update(BATCH_TRAILER_DOMAIN);

    write_batch_header(&mut out, &mut hasher, BATCH_KIND_PULL_RESP, count_u16, alloc)?;
    for item in items {
        let status_byte = match item.status {
            BatchItemStatus::Missing => 0u8,
            BatchItemStatus::Found => 1u8,
        };
        let sig_byte = if item.signature_verified { 1u8 } else { 0u8 };
        let payload_len =
            u32::try_from(item.payload.len()).map_err(|_| RemoteCasError::LengthOverflow)?;
        push_and_hash(&mut out, &mut hasher, &item.key, alloc)?;
        push_and_hash(&mut out, &mut hasher, &[status_byte, sig_byte, 0, 0], alloc)?;
        push_and_hash(&mut out, &mut hasher, &payload_len.to_le_bytes(), alloc)?;
        push_and_hash(&mut out, &mut hasher, item.payload, alloc)?;
    }

    let trailer = hasher.finalize();
    out.try_extend_from_slice(alloc, &trailer)
        .map_err(|_| RemoteCasError::AllocFailure)?;
    Ok(LinearGuard::dismiss(out))
}

/// Decodes and verifies a `BLZBAT01` 1-RTT pull batch response (zero-copy payload slices).
pub fn decode_pull_batch_resp<'a, 'id, A: Allocator>(
    bytes: &'a [u8],
    max_payload_bytes: usize,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<DecodedPullBatchResp<'a, 'id>, RemoteCasError> {
    let (count, body, trailer) = parse_batch_envelope(bytes, BATCH_KIND_PULL_RESP)?;
    if count > MAX_BATCH_KEYS {
        return Err(RemoteCasError::InvalidBatchCount { count, max: MAX_BATCH_KEYS });
    }

    let mut items = LinearGuard::new(
        UnmanagedVec::try_with_capacity_in(alloc, count)
            .map_err(|_| RemoteCasError::AllocFailure)?,
        move |v: UnmanagedVec<'id, BatchRespItem<'a>>| v.free(alloc),
    );

    let mut cursor = 0usize;
    let mut total_payload = 0usize;
    let mut i = 0usize;
    while i < count {
        let head_end = cursor.checked_add(40).ok_or(RemoteCasError::LengthOverflow)?;
        if head_end > body.len() {
            return Err(RemoteCasError::TruncatedFrame {
                actual: bytes.len(),
                expected_min: BATCH_HEADER_BYTES + head_end + BATCH_TRAILER_BYTES,
            });
        }
        let key = read_array_32(body, cursor)?;
        let status_byte = body[cursor + 32];
        let sig_byte = body[cursor + 33];
        let r0 = body[cursor + 34];
        let r1 = body[cursor + 35];
        if r0 != 0 || r1 != 0 {
            return Err(RemoteCasError::NonZeroReservedField);
        }
        let status = match status_byte {
            0 => BatchItemStatus::Missing,
            1 => BatchItemStatus::Found,
            other => return Err(RemoteCasError::InvalidItemStatus { status: other }),
        };
        let signature_verified = match sig_byte {
            0 => false,
            1 => true,
            other => return Err(RemoteCasError::InvalidSignatureFlag { flag: other }),
        };
        let payload_len_u32 = read_u32_le(body, cursor + 36)?;
        if status == BatchItemStatus::Missing && payload_len_u32 != 0 {
            return Err(RemoteCasError::MissingItemHasPayload {
                payload_len: payload_len_u32,
            });
        }
        let payload_len =
            usize::try_from(payload_len_u32).map_err(|_| RemoteCasError::LengthOverflow)?;
        total_payload = total_payload
            .checked_add(payload_len)
            .ok_or(RemoteCasError::LengthOverflow)?;
        if total_payload > max_payload_bytes {
            return Err(RemoteCasError::BatchPayloadTooLarge {
                actual: total_payload,
                max: max_payload_bytes,
            });
        }
        let payload_end = head_end
            .checked_add(payload_len)
            .ok_or(RemoteCasError::LengthOverflow)?;
        let payload = body.get(head_end..payload_end).ok_or(RemoteCasError::TruncatedFrame {
            actual: bytes.len(),
            expected_min: BATCH_HEADER_BYTES + payload_end + BATCH_TRAILER_BYTES,
        })?;
        items
            .try_push(
                alloc,
                BatchRespItem { key, status, signature_verified, payload },
            )
            .map_err(|_| RemoteCasError::AllocFailure)?;
        cursor = payload_end;
        i += 1;
    }

    if cursor != body.len() {
        return Err(RemoteCasError::FrameLengthMismatch {
            declared: BATCH_HEADER_BYTES + cursor + BATCH_TRAILER_BYTES,
            actual: bytes.len(),
        });
    }

    Ok(DecodedPullBatchResp { items: LinearGuard::dismiss(items), trailer })
}

/// One record item inside a `BLZBAT01` delta-only push batch request.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct BatchPushItem<'a> {
    pub key: [u8; 32],
    pub payload: &'a [u8],
}

/// Decoded zero-copy `BLZBAT01` delta push batch request (zero stored allocators).
#[blaze::linear]
pub struct DecodedPushBatchReq<'a, 'id> {
    items: UnmanagedVec<'id, BatchPushItem<'a>>,
    trailer: [u8; 32],
}

impl<'a, 'id> DecodedPushBatchReq<'a, 'id> {
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let DecodedPushBatchReq { items, .. } = self;
        items.free(alloc);
    }

    #[inline]
    pub fn items(&self) -> &[BatchPushItem<'a>] {
        self.items.as_slice()
    }

    #[inline]
    pub const fn trailer(&self) -> &[u8; 32] {
        &self.trailer
    }
}

impl<'b, 'a, 'id, A: Allocator> DropWith<&'b BrandedAlloc<'id, A>> for DecodedPushBatchReq<'a, 'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'b BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Encodes a `BLZBAT01` delta-only push batch request (`1..=MAX_BATCH_KEYS` items).
pub fn encode_push_batch_req<'id, A: Allocator>(
    items: &[BatchPushItem<'_>],
    max_payload_bytes: usize,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedVec<'id, u8>, RemoteCasError> {
    if items.is_empty() || items.len() > MAX_BATCH_KEYS {
        return Err(RemoteCasError::InvalidBatchCount {
            count: items.len(),
            max: MAX_BATCH_KEYS,
        });
    }
    let count_u16 = u16::try_from(items.len()).map_err(|_| RemoteCasError::LengthOverflow)?;
    let mut total_payload = 0usize;
    for item in items {
        total_payload = total_payload
            .checked_add(item.payload.len())
            .ok_or(RemoteCasError::LengthOverflow)?;
        if total_payload > max_payload_bytes {
            return Err(RemoteCasError::BatchPayloadTooLarge {
                actual: total_payload,
                max: max_payload_bytes,
            });
        }
    }

    // Per-item header = 32 (key) + 4 (payload_len) + 4 (reserved) = 40 B.
    let item_headers = items
        .len()
        .checked_mul(40)
        .ok_or(RemoteCasError::LengthOverflow)?;
    let total_len = BATCH_HEADER_BYTES
        .checked_add(item_headers)
        .and_then(|n| n.checked_add(total_payload))
        .and_then(|n| n.checked_add(BATCH_TRAILER_BYTES))
        .ok_or(RemoteCasError::LengthOverflow)?;

    let mut out = LinearGuard::new(
        UnmanagedVec::try_with_capacity_in(alloc, total_len)
            .map_err(|_| RemoteCasError::AllocFailure)?,
        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
    );
    let mut hasher = blaze_ids::b3::Hasher::new();
    hasher.update(BATCH_TRAILER_DOMAIN);

    write_batch_header(&mut out, &mut hasher, BATCH_KIND_PUSH_REQ, count_u16, alloc)?;
    for item in items {
        let payload_len =
            u32::try_from(item.payload.len()).map_err(|_| RemoteCasError::LengthOverflow)?;
        push_and_hash(&mut out, &mut hasher, &item.key, alloc)?;
        push_and_hash(&mut out, &mut hasher, &payload_len.to_le_bytes(), alloc)?;
        push_and_hash(&mut out, &mut hasher, &0u32.to_le_bytes(), alloc)?;
        push_and_hash(&mut out, &mut hasher, item.payload, alloc)?;
    }

    let trailer = hasher.finalize();
    out.try_extend_from_slice(alloc, &trailer)
        .map_err(|_| RemoteCasError::AllocFailure)?;
    Ok(LinearGuard::dismiss(out))
}

/// Decodes and verifies a `BLZBAT01` delta-only push batch request (zero-copy payload slices).
pub fn decode_push_batch_req<'a, 'id, A: Allocator>(
    bytes: &'a [u8],
    max_payload_bytes: usize,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<DecodedPushBatchReq<'a, 'id>, RemoteCasError> {
    let (count, body, trailer) = parse_batch_envelope(bytes, BATCH_KIND_PUSH_REQ)?;
    if count == 0 || count > MAX_BATCH_KEYS {
        return Err(RemoteCasError::InvalidBatchCount { count, max: MAX_BATCH_KEYS });
    }

    let mut items = LinearGuard::new(
        UnmanagedVec::try_with_capacity_in(alloc, count)
            .map_err(|_| RemoteCasError::AllocFailure)?,
        move |v: UnmanagedVec<'id, BatchPushItem<'a>>| v.free(alloc),
    );

    let mut cursor = 0usize;
    let mut total_payload = 0usize;
    let mut i = 0usize;
    while i < count {
        let head_end = cursor.checked_add(40).ok_or(RemoteCasError::LengthOverflow)?;
        if head_end > body.len() {
            return Err(RemoteCasError::TruncatedFrame {
                actual: bytes.len(),
                expected_min: BATCH_HEADER_BYTES + head_end + BATCH_TRAILER_BYTES,
            });
        }
        let key = read_array_32(body, cursor)?;
        let payload_len_u32 = read_u32_le(body, cursor + 32)?;
        let reserved = read_u32_le(body, cursor + 36)?;
        if reserved != 0 {
            return Err(RemoteCasError::NonZeroReservedField);
        }
        let payload_len =
            usize::try_from(payload_len_u32).map_err(|_| RemoteCasError::LengthOverflow)?;
        total_payload = total_payload
            .checked_add(payload_len)
            .ok_or(RemoteCasError::LengthOverflow)?;
        if total_payload > max_payload_bytes {
            return Err(RemoteCasError::BatchPayloadTooLarge {
                actual: total_payload,
                max: max_payload_bytes,
            });
        }
        let payload_end = head_end
            .checked_add(payload_len)
            .ok_or(RemoteCasError::LengthOverflow)?;
        let payload = body.get(head_end..payload_end).ok_or(RemoteCasError::TruncatedFrame {
            actual: bytes.len(),
            expected_min: BATCH_HEADER_BYTES + payload_end + BATCH_TRAILER_BYTES,
        })?;
        items
            .try_push(alloc, BatchPushItem { key, payload })
            .map_err(|_| RemoteCasError::AllocFailure)?;
        cursor = payload_end;
        i += 1;
    }

    if cursor != body.len() {
        return Err(RemoteCasError::FrameLengthMismatch {
            declared: BATCH_HEADER_BYTES + cursor + BATCH_TRAILER_BYTES,
            actual: bytes.len(),
        });
    }

    Ok(DecodedPushBatchReq { items: LinearGuard::dismiss(items), trailer })
}

/// Fixed 64-byte `BLZBAT01` delta push acknowledgement response.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PushBatchAck {
    pub accepted_count: u32,
    pub deduplicated_count: u32,
    pub rejected_count: u32,
}

/// Exact wire byte length of an encoded [`PushBatchAck`] (`16 + 16 + 32 = 64` bytes).
pub const PUSH_BATCH_RESP_BYTES: usize = BATCH_HEADER_BYTES + 16 + BATCH_TRAILER_BYTES;

/// Encodes a fixed 64-byte `BLZBAT01` push acknowledgement frame (zero heap allocation).
pub fn encode_push_batch_resp(ack: PushBatchAck) -> [u8; PUSH_BATCH_RESP_BYTES] {
    let mut out = [0u8; PUSH_BATCH_RESP_BYTES];
    out[0..8].copy_from_slice(&BATCH_MAGIC);
    out[8..12].copy_from_slice(&BATCH_VERSION.to_le_bytes());
    out[12] = BATCH_KIND_PUSH_RESP;
    out[13] = 0;
    out[14..16].copy_from_slice(&0u16.to_le_bytes());
    out[16..20].copy_from_slice(&ack.accepted_count.to_le_bytes());
    out[20..24].copy_from_slice(&ack.deduplicated_count.to_le_bytes());
    out[24..28].copy_from_slice(&ack.rejected_count.to_le_bytes());
    out[28..32].copy_from_slice(&0u32.to_le_bytes());

    let mut hasher = blaze_ids::b3::Hasher::new();
    hasher.update(BATCH_TRAILER_DOMAIN);
    hasher.update(&out[0..32]);
    let trailer = hasher.finalize();
    out[32..64].copy_from_slice(&trailer);
    out
}

/// Decodes and verifies a fixed 64-byte `BLZBAT01` push acknowledgement frame.
pub fn decode_push_batch_resp(bytes: &[u8]) -> Result<PushBatchAck, RemoteCasError> {
    let (count, body, _trailer) = parse_batch_envelope(bytes, BATCH_KIND_PUSH_RESP)?;
    if count != 0 {
        return Err(RemoteCasError::InvalidBatchCount { count, max: 0 });
    }
    if body.len() != 16 {
        return Err(RemoteCasError::FrameLengthMismatch {
            declared: PUSH_BATCH_RESP_BYTES,
            actual: bytes.len(),
        });
    }
    let accepted_count = read_u32_le(body, 0)?;
    let deduplicated_count = read_u32_le(body, 4)?;
    let rejected_count = read_u32_le(body, 8)?;
    let reserved = read_u32_le(body, 12)?;
    if reserved != 0 {
        return Err(RemoteCasError::NonZeroReservedField);
    }
    Ok(PushBatchAck { accepted_count, deduplicated_count, rejected_count })
}

// ---------------------------------------------------------------------------
// 4. Pipelined, Overlapped Network + CPU Sans-IO State Machine (`RemoteCasSync`)
// ---------------------------------------------------------------------------

/// Configuration for [`RemoteCasSync`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct RemoteCasSyncConfig {
    /// Optional organization slug for private batch reads/pushes and org have-index prefetch.
    pub org_id: Option<FixedOrgId>,
    /// Coalesce private pulls/pushes and flush immediately once this many items accumulate
    /// (default [`DEFAULT_FLUSH_BATCH_THRESHOLD`] = 64, bounded by `1..=MAX_BATCH_KEYS`).
    pub flush_batch_threshold: usize,
    /// Coalescing timer flush window in milliseconds (default [`DEFAULT_FLUSH_WINDOW_MS`] = 2 ms).
    pub flush_window_ms: u64,
    /// Whether to prefetch `.blzpgo` alongside the Bloom have-index at boot.
    pub prefetch_pgo: bool,
    /// Maximum single fetched record payload size allowed into `~/.blaze/store`.
    pub max_record_bytes: u64,
}

impl RemoteCasSyncConfig {
    /// Creates a default config for an optional organization slug.
    pub fn try_new(org_id: Option<&str>) -> Result<RemoteCasSyncConfig, RemoteCasError> {
        let fixed_org = match org_id {
            Some(slug) => Some(validate_org_id(slug)?),
            None => None,
        };
        Ok(RemoteCasSyncConfig {
            org_id: fixed_org,
            flush_batch_threshold: DEFAULT_FLUSH_BATCH_THRESHOLD,
            flush_window_ms: DEFAULT_FLUSH_WINDOW_MS,
            prefetch_pgo: true,
            max_record_bytes: DEFAULT_MAX_RECORD_BYTES,
        })
    }

    #[inline]
    fn clamped_threshold(&self) -> usize {
        if self.flush_batch_threshold == 0 {
            1
        } else if self.flush_batch_threshold > MAX_BATCH_KEYS {
            MAX_BATCH_KEYS
        } else {
            self.flush_batch_threshold
        }
    }

    #[inline]
    fn clamped_window_ms(&self) -> u64 {
        if self.flush_window_ms == 0 { 1 } else { self.flush_window_ms }
    }
}

/// Immediate non-blocking resolution returned by [`RemoteCasSync::on_key_needed`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum KeyResolution {
    /// Already present in `~/.blaze/store` (`0 ms` network wait, zero compile work).
    LocalHit,
    /// Guaranteed miss in [`VerifiedBloomIndex`] (`!bloom.might_have(key)`): start compiling
    /// locally IMMEDIATELY with `0 ms` network wait!
    CompileLocallyNow,
    /// Hit in [`VerifiedBloomIndex`] (or Bloom boot prefetch still in flight): queued into the
    /// coalescing remote pull batcher while local CPU compiles misses in parallel.
    QueuedRemoteFetch,
}

impl Show for KeyResolution {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            KeyResolution::LocalHit => out.str("LocalHit"),
            KeyResolution::CompileLocallyNow => out.str("CompileLocallyNow"),
            KeyResolution::QueuedRemoteFetch => out.str("QueuedRemoteFetch"),
        };
    }
}

impl DebugForm for KeyResolution {
    fn debug<P: Put + ?Sized>(&self, out: &mut P) {
        self.show(out);
    }
}

/// Outcome returned by [`RemoteCasSync::on_record_produced`] for in-flight background delta push.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PushEnqueueOutcome {
    /// Already present in the remote Bloom index or already queued this session (0 bytes uploaded).
    SkippedAlreadyCached,
    /// Blocked by [`PushAuth`] (e.g. untrusted PR attempting to push `PublicOss` or cross-org).
    BlockedByAuth,
    /// True delta record queued for in-flight background `POST /v1/cas/batch` during the build.
    QueuedBackgroundPush,
}

impl Show for PushEnqueueOutcome {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            PushEnqueueOutcome::SkippedAlreadyCached => out.str("SkippedAlreadyCached"),
            PushEnqueueOutcome::BlockedByAuth => out.str("BlockedByAuth"),
            PushEnqueueOutcome::QueuedBackgroundPush => out.str("QueuedBackgroundPush"),
        };
    }
}

impl DebugForm for PushEnqueueOutcome {
    fn debug<P: Put + ?Sized>(&self, out: &mut P) {
        self.show(out);
    }
}

/// Sans-IO network action emitted by [`RemoteCasSync`] for the thin driver to execute in parallel
/// with local CPU compilation.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RemoteCasAction {
    /// Parallel boot prefetch started concurrently with checkout/lexing: fetches the 64 KiB
    /// `BLZBLM01` have-index (`GET .../v1/cas/have-index`) and optional `.blzpgo` profile.
    PrefetchBootIndex {
        bloom_url: FixedString<MAX_URL_BYTES>,
        pgo_url: Option<FixedString<MAX_URL_BYTES>>,
        requires_oidc: bool,
    },
    /// Zero-Worker-CPU read-only CDN fetch (`GET https://cdn.pkg.ix.dev/pub/v1/<hex>`).
    FetchPublicCdn {
        key: [u8; 32],
        url: FixedString<MAX_URL_BYTES>,
    },
    /// Coalesced 1-RTT private `POST /v1/cas/batch` pull (`1..=256` keys; inspect exact keys via
    /// [`RemoteCasSync::pull_batch_keys`]).
    FetchPrivateBatch {
        batch_id: u32,
        org_id: FixedOrgId,
        endpoint_url: FixedString<MAX_URL_BYTES>,
        key_count: u16,
        requires_oidc: bool,
    },
    /// In-flight background delta-only `POST /v1/cas/batch` push (`1..=256` records; inspect exact
    /// records via [`RemoteCasSync::push_batch_records`]).
    PushDeltaBatch {
        batch_id: u32,
        namespace: RecordNamespace,
        endpoint_url: FixedString<MAX_URL_BYTES>,
        record_count: u16,
        total_bytes: u64,
        requires_oidc: bool,
    },
}

/// Live accounting counters for [`RemoteCasSync`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct RemoteCasStats {
    pub boot_prefetch_emitted: bool,
    pub bloom_loaded: bool,
    pub pgo_loaded: bool,
    pub bloom_bytes_fetched: u64,
    pub pgo_bytes_fetched: u64,
    pub local_hits_skipped: u64,
    pub bloom_misses_compile_now: u64,
    pub queued_remote_fetches: u64,
    pub public_cdn_fetches_emitted: u64,
    pub private_batch_fetches_emitted: u64,
    pub remote_false_positive_misses: u64,
    pub verified_remote_records: u64,
    pub pulled_bytes: u64,
    pub background_push_batches_during_build: u64,
    pub final_flush_push_batches: u64,
    pub delta_pushed_records: u64,
    pub delta_pushed_bytes: u64,
    pub already_cached_push_skipped: u64,
    pub already_cached_push_bytes_saved: u64,
    pub blocked_push_count: u64,
}

impl RemoteCasStats {
    pub const ZERO: RemoteCasStats = RemoteCasStats {
        boot_prefetch_emitted: false,
        bloom_loaded: false,
        pgo_loaded: false,
        bloom_bytes_fetched: 0,
        pgo_bytes_fetched: 0,
        local_hits_skipped: 0,
        bloom_misses_compile_now: 0,
        queued_remote_fetches: 0,
        public_cdn_fetches_emitted: 0,
        private_batch_fetches_emitted: 0,
        remote_false_positive_misses: 0,
        verified_remote_records: 0,
        pulled_bytes: 0,
        background_push_batches_during_build: 0,
        final_flush_push_batches: 0,
        delta_pushed_records: 0,
        delta_pushed_bytes: 0,
        already_cached_push_skipped: 0,
        already_cached_push_bytes_saved: 0,
        blocked_push_count: 0,
    };

    /// Total wire bytes transferred over the network (Bloom + PGO + pulled records + delta push).
    #[inline]
    pub const fn total_network_bytes(&self) -> u64 {
        self.bloom_bytes_fetched
            .saturating_add(self.pgo_bytes_fetched)
            .saturating_add(self.pulled_bytes)
            .saturating_add(self.delta_pushed_bytes)
    }
}

impl Show for RemoteCasStats {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("remote_cas(bloom_bytes=")
            .int(self.bloom_bytes_fetched)
            .str(", local_hits=")
            .int(self.local_hits_skipped)
            .str(", compile_now=")
            .int(self.bloom_misses_compile_now)
            .str(", cdn_fetches=")
            .int(self.public_cdn_fetches_emitted)
            .str(", priv_batches=")
            .int(self.private_batch_fetches_emitted)
            .str(", pulled_bytes=")
            .int(self.pulled_bytes)
            .str(", bg_push_batches=")
            .int(self.background_push_batches_during_build)
            .str(", final_push_batches=")
            .int(self.final_flush_push_batches)
            .str(", delta_push_bytes=")
            .int(self.delta_pushed_bytes)
            .str(", saved_push_bytes=")
            .int(self.already_cached_push_bytes_saved)
            .str(")");
    }
}

impl DebugForm for RemoteCasStats {
    fn debug<P: Put + ?Sized>(&self, out: &mut P) {
        self.show(out);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct BatchSpan {
    offset: u32,
    len: u16,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BootBloomState {
    Prefetching,
    Ready,
}

/// Pipelined, overlapped network + CPU sans-IO state machine for zero-tarball Remote CAS.
///
/// Stores **zero allocators** (`UnmanagedVec` + `#[blaze::linear]` + [`DropWith`]) and overlaps:
/// 1. Parallel boot prefetch (`GET .../v1/cas/have-index` + optional `.blzpgo`) with checkout/lexing.
/// 2. Non-blocking coalescing pull batching (`on_key_needed`: `0 ms` wait on local hits and
///    guaranteed Bloom misses; 64-key / 2 ms coalesced private batches for remote hits).
/// 3. In-flight background delta pushes (`on_record_produced`: streams delta batches during the
///    build so end-of-job flush is `<30 ms`).
#[blaze::linear]
pub struct RemoteCasSync<'id> {
    config: RemoteCasSyncConfig,
    boot_state: BootBloomState,
    build_finished: bool,
    bloom: BloomHaveIndex<'id>,
    awaiting_bloom: UnmanagedVec<'id, NamespacedKey>,
    promoted_compile_now: UnmanagedVec<'id, NamespacedKey>,
    pending_private_org: Option<FixedOrgId>,
    pending_private_opened_ms: u64,
    pending_private_pulls: UnmanagedVec<'id, [u8; 32]>,
    pending_push_ns: Option<RecordNamespace>,
    pending_push_opened_ms: u64,
    pending_push_records: UnmanagedVec<'id, ProducedRecord>,
    dispatched_pull_keys: UnmanagedVec<'id, [u8; 32]>,
    dispatched_pull_spans: UnmanagedVec<'id, BatchSpan>,
    dispatched_push_records: UnmanagedVec<'id, ProducedRecord>,
    dispatched_push_spans: UnmanagedVec<'id, BatchSpan>,
    pending_actions: UnmanagedVec<'id, RemoteCasAction>,
    stats: RemoteCasStats,
}

impl<'id> RemoteCasSync<'id> {
    /// Starts a new pipelined [`RemoteCasSync`] and immediately enqueues
    /// [`RemoteCasAction::PrefetchBootIndex`] so the 64 KiB Bloom have-index + optional `.blzpgo`
    /// fetch runs in parallel with checkout and lexing.
    pub fn start<A: Allocator>(
        config: RemoteCasSyncConfig,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<RemoteCasSync<'id>, RemoteCasError> {
        if let Some(ref org_id) = config.org_id {
            let _ = validate_org_id(org_id.as_str())?;
        }

        let bloom = LinearGuard::new(
            BloomHaveIndex::try_default_64k(alloc)?,
            move |b: BloomHaveIndex<'id>| b.free(alloc),
        );
        let mut pending_actions = LinearGuard::new(
            UnmanagedVec::try_with_capacity_in(alloc, 4)
                .map_err(|_| RemoteCasError::AllocFailure)?,
            move |v: UnmanagedVec<'id, RemoteCasAction>| v.free(alloc),
        );

        let (bloom_url, pgo_url, requires_oidc) = match config.org_id {
            Some(ref org_id) => {
                let b_url = org_private_have_index_url(org_id.as_str())?;
                let p_url = if config.prefetch_pgo {
                    Some(org_private_pgo_url(org_id.as_str())?)
                } else {
                    None
                };
                (b_url, p_url, true)
            }
            None => {
                let mut b_url = FixedString::<MAX_URL_BYTES>::new();
                b_url.str(PUBLIC_CDN_HAVE_INDEX_URL);
                (b_url, None, false)
            }
        };

        pending_actions
            .try_push(
                alloc,
                RemoteCasAction::PrefetchBootIndex { bloom_url, pgo_url, requires_oidc },
            )
            .map_err(|_| RemoteCasError::AllocFailure)?;

        let mut stats = RemoteCasStats::ZERO;
        stats.boot_prefetch_emitted = true;

        Ok(RemoteCasSync {
            config,
            boot_state: BootBloomState::Prefetching,
            build_finished: false,
            bloom: LinearGuard::dismiss(bloom),
            awaiting_bloom: UnmanagedVec::new(),
            promoted_compile_now: UnmanagedVec::new(),
            pending_private_org: None,
            pending_private_opened_ms: 0,
            pending_private_pulls: UnmanagedVec::new(),
            pending_push_ns: None,
            pending_push_opened_ms: 0,
            pending_push_records: UnmanagedVec::new(),
            dispatched_pull_keys: UnmanagedVec::new(),
            dispatched_pull_spans: UnmanagedVec::new(),
            dispatched_push_records: UnmanagedVec::new(),
            dispatched_push_spans: UnmanagedVec::new(),
            pending_actions: LinearGuard::dismiss(pending_actions),
            stats,
        })
    }

    /// Frees every backing buffer in `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let RemoteCasSync {
            bloom,
            awaiting_bloom,
            promoted_compile_now,
            pending_private_pulls,
            pending_push_records,
            dispatched_pull_keys,
            dispatched_pull_spans,
            dispatched_push_records,
            dispatched_push_spans,
            pending_actions,
            ..
        } = self;
        let _g1 = LinearGuard::new(pending_actions, move |v| v.free(alloc));
        let _g2 = LinearGuard::new(dispatched_push_spans, move |v| v.free(alloc));
        let _g3 = LinearGuard::new(dispatched_push_records, move |v| v.free(alloc));
        let _g4 = LinearGuard::new(dispatched_pull_spans, move |v| v.free(alloc));
        let _g5 = LinearGuard::new(dispatched_pull_keys, move |v| v.free(alloc));
        let _g6 = LinearGuard::new(pending_push_records, move |v| v.free(alloc));
        let _g7 = LinearGuard::new(pending_private_pulls, move |v| v.free(alloc));
        let _g8 = LinearGuard::new(promoted_compile_now, move |v| v.free(alloc));
        let _g9 = LinearGuard::new(awaiting_bloom, move |v| v.free(alloc));
        bloom.free(alloc);
    }

    /// Delivers the fetched `BLZBLM01` boot have-index bytes, verifies them once (Rule 74), and
    /// immediately resolves any keys that arrived during parallel boot lexing.
    pub fn on_boot_bloom_received<A: Allocator>(
        &mut self,
        raw_bloom_bytes: &[u8],
        now_ms: u64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), RemoteCasError> {
        self.on_boot_bloom_received_planted(raw_bloom_bytes, now_ms, alloc, NoPlant)
    }

    /// [`RemoteCasSync::on_boot_bloom_received`] with a typed [`Planted`] seam.
    pub fn on_boot_bloom_received_planted<A: Allocator>(
        &mut self,
        raw_bloom_bytes: &[u8],
        now_ms: u64,
        alloc: &BrandedAlloc<'id, A>,
        plant: impl Planted<RemoteCasPlant>,
    ) -> Result<(), RemoteCasError> {
        let verified = decode_bloom_planted(raw_bloom_bytes, plant)?;
        let fresh = BloomHaveIndex::try_from_verified(&verified, alloc)?;
        let old = blaze_own::replace_linear(&mut self.bloom, fresh);
        old.free(alloc);

        self.boot_state = BootBloomState::Ready;
        self.stats.bloom_loaded = true;
        self.stats.bloom_bytes_fetched = self
            .stats
            .bloom_bytes_fetched
            .saturating_add(u64::try_from(raw_bloom_bytes.len()).unwrap_or(u64::MAX));

        self.drain_awaiting_bloom(now_ms, alloc, plant)
    }

    /// Handles a clean 404 on the boot have-index (brand-new cold org): marks the Bloom index
    /// ready (empty) and immediately promotes every queued key to [`KeyResolution::CompileLocallyNow`].
    pub fn on_boot_bloom_absent<A: Allocator>(
        &mut self,
        now_ms: u64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), RemoteCasError> {
        self.boot_state = BootBloomState::Ready;
        self.stats.bloom_loaded = true;
        self.drain_awaiting_bloom(now_ms, alloc, NoPlant)
    }

    /// Records completion of the parallel boot `.blzpgo` prefetch.
    #[inline]
    pub fn on_boot_pgo_received(&mut self, pgo_byte_len: u64) {
        self.stats.pgo_loaded = true;
        self.stats.pgo_bytes_fetched = self.stats.pgo_bytes_fetched.saturating_add(pgo_byte_len);
    }

    /// Non-blocking incremental key lookup called as each front-end task computes its key.
    ///
    /// - Returns [`KeyResolution::LocalHit`] immediately if `is_local_hit` is `true`.
    /// - Returns [`KeyResolution::CompileLocallyNow`] (`0 ms` network wait!) if the remote Bloom
    ///   index guarantees the key is absent.
    /// - Returns [`KeyResolution::QueuedRemoteFetch`] if present in Bloom (coalescing into CDN
    ///   GETs and 64-key / 2 ms private batch POSTs) or while the boot Bloom prefetch is in flight.
    pub fn on_key_needed<A: Allocator>(
        &mut self,
        key: [u8; 32],
        ns: RecordNamespace,
        is_local_hit: bool,
        now_ms: u64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<KeyResolution, RemoteCasError> {
        self.on_key_needed_planted(key, ns, is_local_hit, now_ms, alloc, NoPlant)
    }

    /// [`RemoteCasSync::on_key_needed`] with a typed [`Planted`] seam.
    pub fn on_key_needed_planted<A: Allocator>(
        &mut self,
        key: [u8; 32],
        ns: RecordNamespace,
        is_local_hit: bool,
        now_ms: u64,
        alloc: &BrandedAlloc<'id, A>,
        plant: impl Planted<RemoteCasPlant>,
    ) -> Result<KeyResolution, RemoteCasError> {
        ns.validate()?;
        if is_local_hit {
            self.stats.local_hits_skipped = self.stats.local_hits_skipped.saturating_add(1);
            return Ok(KeyResolution::LocalHit);
        }
        if self.boot_state == BootBloomState::Prefetching {
            self.awaiting_bloom
                .try_push(alloc, NamespacedKey { key, namespace: ns })
                .map_err(|_| RemoteCasError::AllocFailure)?;
            self.stats.queued_remote_fetches = self.stats.queued_remote_fetches.saturating_add(1);
            return Ok(KeyResolution::QueuedRemoteFetch);
        }
        if !self.bloom.might_have(&key) {
            self.stats.bloom_misses_compile_now =
                self.stats.bloom_misses_compile_now.saturating_add(1);
            return Ok(KeyResolution::CompileLocallyNow);
        }
        self.enqueue_bloom_hit(key, ns, now_ms, alloc, plant)?;
        self.stats.queued_remote_fetches = self.stats.queued_remote_fetches.saturating_add(1);
        Ok(KeyResolution::QueuedRemoteFetch)
    }

    /// Periodic virtual-clock tick: flushes any buffered private pull or background delta push
    /// batch whose age has reached `flush_window_ms` (default 2 ms).
    pub fn on_tick<A: Allocator>(
        &mut self,
        now_ms: u64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), RemoteCasError> {
        let window = self.config.clamped_window_ms();
        if !self.pending_private_pulls.is_empty()
            && now_ms.saturating_sub(self.pending_private_opened_ms) >= window
        {
            self.flush_private_pulls(alloc)?;
        }
        if !self.pending_push_records.is_empty()
            && now_ms.saturating_sub(self.pending_push_opened_ms) >= window
        {
            self.flush_delta_pushes(alloc, false)?;
        }
        Ok(())
    }

    /// Verifies an incoming remote record payload once (Rule 74) before it may enter
    /// `~/.blaze/store` and updates pulled byte accounting.
    pub fn on_remote_record_received<'a>(
        &mut self,
        expected_key: &[u8; 32],
        expected_ns: RecordNamespace,
        payload_bytes: &'a [u8],
        signature_ok: bool,
    ) -> Result<VerifiedRemoteRecord<'a>, RemoteCasError> {
        self.on_remote_record_received_planted(
            expected_key,
            expected_ns,
            payload_bytes,
            signature_ok,
            NoPlant,
        )
    }

    /// [`RemoteCasSync::on_remote_record_received`] with a typed [`Planted`] seam.
    pub fn on_remote_record_received_planted<'a>(
        &mut self,
        expected_key: &[u8; 32],
        expected_ns: RecordNamespace,
        payload_bytes: &'a [u8],
        signature_ok: bool,
        plant: impl Planted<RemoteCasPlant>,
    ) -> Result<VerifiedRemoteRecord<'a>, RemoteCasError> {
        let verified = verify_fetched_record_planted(
            expected_key,
            expected_ns,
            self.config.max_record_bytes,
            payload_bytes,
            signature_ok,
            plant,
        )?;
        self.stats.verified_remote_records = self.stats.verified_remote_records.saturating_add(1);
        self.stats.pulled_bytes = self
            .stats
            .pulled_bytes
            .saturating_add(u64::try_from(payload_bytes.len()).unwrap_or(u64::MAX));
        Ok(verified)
    }

    /// Handles a Bloom false-positive remote 404 / `BatchItemStatus::Missing`: immediately hands
    /// back [`KeyResolution::CompileLocallyNow`] so the waiting task compiles locally.
    #[inline]
    pub fn on_remote_miss(&mut self) -> KeyResolution {
        self.stats.remote_false_positive_misses =
            self.stats.remote_false_positive_misses.saturating_add(1);
        KeyResolution::CompileLocallyNow
    }

    /// Called immediately as each local compile task finishes producing a record *during* the
    /// build. Checks `!bloom.might_have(key)` and authorization, and enqueues true delta records
    /// into background [`RemoteCasAction::PushDeltaBatch`] uploads while compilation continues!
    pub fn on_record_produced<A: Allocator>(
        &mut self,
        record: ProducedRecord,
        auth: PushAuth<'_>,
        now_ms: u64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<PushEnqueueOutcome, RemoteCasError> {
        self.on_record_produced_planted(record, auth, now_ms, alloc, NoPlant)
    }

    /// [`RemoteCasSync::on_record_produced`] with a typed [`Planted`] seam.
    pub fn on_record_produced_planted<A: Allocator>(
        &mut self,
        record: ProducedRecord,
        auth: PushAuth<'_>,
        now_ms: u64,
        alloc: &BrandedAlloc<'id, A>,
        plant: impl Planted<RemoteCasPlant>,
    ) -> Result<PushEnqueueOutcome, RemoteCasError> {
        record.namespace.validate()?;
        auth.validate()?;

        if !auth.can_push_namespace(record.namespace) {
            self.stats.blocked_push_count = self.stats.blocked_push_count.saturating_add(1);
            return Ok(PushEnqueueOutcome::BlockedByAuth);
        }

        if !plant.has(RemoteCasPlant::SkipBloomDeltaFilter) && self.bloom.might_have(&record.key) {
            self.stats.already_cached_push_skipped =
                self.stats.already_cached_push_skipped.saturating_add(1);
            self.stats.already_cached_push_bytes_saved = self
                .stats
                .already_cached_push_bytes_saved
                .saturating_add(record.byte_len);
            return Ok(PushEnqueueOutcome::SkippedAlreadyCached);
        }

        // Mark key present in our local Bloom mirror so duplicate local outputs are never re-pushed.
        self.bloom.insert(&record.key);

        if let Some(cur_ns) = self.pending_push_ns {
            if cur_ns != record.namespace {
                self.flush_delta_pushes(alloc, false)?;
            }
        }
        if self.pending_push_records.is_empty() {
            self.pending_push_ns = Some(record.namespace);
            self.pending_push_opened_ms = now_ms;
        }

        self.pending_push_records
            .try_push(alloc, record)
            .map_err(|_| RemoteCasError::AllocFailure)?;

        if self.pending_push_records.len() >= self.config.clamped_threshold() {
            self.flush_delta_pushes(alloc, false)?;
        }

        Ok(PushEnqueueOutcome::QueuedBackgroundPush)
    }

    /// Flushes any tiny remaining tail buffers at build completion (`<30 ms` end-of-job flush).
    pub fn finish_build<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), RemoteCasError> {
        self.build_finished = true;
        if !self.pending_private_pulls.is_empty() {
            self.flush_private_pulls(alloc)?;
        }
        if !self.pending_push_records.is_empty() {
            self.flush_delta_pushes(alloc, true)?;
        }
        Ok(())
    }

    /// Returns and clears all queued [`RemoteCasAction`]s for the driver to execute concurrently.
    pub fn drain_actions<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<UnmanagedVec<'id, RemoteCasAction>, RemoteCasError> {
        let taken = blaze_own::replace_linear(&mut self.pending_actions, UnmanagedVec::new());
        let _ = alloc;
        Ok(taken)
    }

    /// Returns and clears keys that arrived during parallel boot prefetch and were immediately
    /// promoted to [`KeyResolution::CompileLocallyNow`] once the Bloom have-index arrived.
    pub fn drain_compile_now(&mut self) -> UnmanagedVec<'id, NamespacedKey> {
        blaze_own::replace_linear(&mut self.promoted_compile_now, UnmanagedVec::new())
    }

    /// Inspects the exact `1..=MAX_BATCH_KEYS` keys belonging to a [`RemoteCasAction::FetchPrivateBatch`].
    pub fn pull_batch_keys(&self, batch_id: u32) -> Option<&[[u8; 32]]> {
        let idx = usize::try_from(batch_id).ok()?;
        let span = self.dispatched_pull_spans.as_slice().get(idx)?;
        let start = usize::try_from(span.offset).ok()?;
        let end = start.checked_add(usize::from(span.len))?;
        self.dispatched_pull_keys.as_slice().get(start..end)
    }

    /// Inspects the exact `1..=MAX_BATCH_KEYS` records belonging to a [`RemoteCasAction::PushDeltaBatch`].
    pub fn push_batch_records(&self, batch_id: u32) -> Option<&[ProducedRecord]> {
        let idx = usize::try_from(batch_id).ok()?;
        let span = self.dispatched_push_spans.as_slice().get(idx)?;
        let start = usize::try_from(span.offset).ok()?;
        let end = start.checked_add(usize::from(span.len))?;
        self.dispatched_push_records.as_slice().get(start..end)
    }

    /// Current live sync statistics.
    #[inline]
    pub const fn stats(&self) -> RemoteCasStats {
        self.stats
    }

    /// Read-only view of the live in-memory Bloom index (remote have-index unioned with pushed keys).
    #[inline]
    pub fn bloom(&self) -> &BloomHaveIndex<'id> {
        &self.bloom
    }

    fn drain_awaiting_bloom<A: Allocator>(
        &mut self,
        now_ms: u64,
        alloc: &BrandedAlloc<'id, A>,
        plant: impl Planted<RemoteCasPlant>,
    ) -> Result<(), RemoteCasError> {
        let queued = blaze_own::replace_linear(&mut self.awaiting_bloom, UnmanagedVec::new());
        let queued_guard = LinearGuard::new(queued, move |v| v.free(alloc));
        for item in queued_guard.as_slice() {
            if !self.bloom.might_have(&item.key) {
                self.stats.bloom_misses_compile_now =
                    self.stats.bloom_misses_compile_now.saturating_add(1);
                self.promoted_compile_now
                    .try_push(alloc, *item)
                    .map_err(|_| RemoteCasError::AllocFailure)?;
            } else {
                self.enqueue_bloom_hit(item.key, item.namespace, now_ms, alloc, plant)?;
            }
        }
        Ok(())
    }

    fn enqueue_bloom_hit<A: Allocator>(
        &mut self,
        key: [u8; 32],
        ns: RecordNamespace,
        now_ms: u64,
        alloc: &BrandedAlloc<'id, A>,
        plant: impl Planted<RemoteCasPlant>,
    ) -> Result<(), RemoteCasError> {
        match ns {
            RecordNamespace::PublicOss => {
                self.pending_actions
                    .try_push(
                        alloc,
                        RemoteCasAction::FetchPublicCdn {
                            key,
                            url: public_cdn_record_url(&key),
                        },
                    )
                    .map_err(|_| RemoteCasError::AllocFailure)?;
                self.stats.public_cdn_fetches_emitted =
                    self.stats.public_cdn_fetches_emitted.saturating_add(1);
                Ok(())
            }
            RecordNamespace::OrgPrivate { org_id } => {
                if plant.has(RemoteCasPlant::LeakPrivateKeyToPublicCdn) {
                    self.pending_actions
                        .try_push(
                            alloc,
                            RemoteCasAction::FetchPublicCdn {
                                key,
                                url: public_cdn_record_url(&key),
                            },
                        )
                        .map_err(|_| RemoteCasError::AllocFailure)?;
                    self.stats.public_cdn_fetches_emitted =
                        self.stats.public_cdn_fetches_emitted.saturating_add(1);
                    return Ok(());
                }
                if let Some(cur_org) = self.pending_private_org {
                    if cur_org != org_id {
                        self.flush_private_pulls(alloc)?;
                    }
                }
                if self.pending_private_pulls.is_empty() {
                    self.pending_private_org = Some(org_id);
                    self.pending_private_opened_ms = now_ms;
                }
                self.pending_private_pulls
                    .try_push(alloc, key)
                    .map_err(|_| RemoteCasError::AllocFailure)?;
                if self.pending_private_pulls.len() >= self.config.clamped_threshold() {
                    self.flush_private_pulls(alloc)?;
                }
                Ok(())
            }
        }
    }

    fn flush_private_pulls<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), RemoteCasError> {
        let Some(org_id) = self.pending_private_org.take() else {
            return Ok(());
        };
        let keys = blaze_own::replace_linear(&mut self.pending_private_pulls, UnmanagedVec::new());
        let keys_guard = LinearGuard::new(keys, move |v| v.free(alloc));
        if keys_guard.is_empty() {
            return Ok(());
        }
        let endpoint_url = org_private_batch_url(org_id.as_str())?;
        let mut cursor = 0usize;
        while cursor < keys_guard.len() {
            let chunk_end = cursor.saturating_add(MAX_BATCH_KEYS).min(keys_guard.len());
            let chunk = &keys_guard.as_slice()[cursor..chunk_end];
            let offset = u32::try_from(self.dispatched_pull_keys.len())
                .map_err(|_| RemoteCasError::LengthOverflow)?;
            let len_u16 =
                u16::try_from(chunk.len()).map_err(|_| RemoteCasError::LengthOverflow)?;
            self.dispatched_pull_keys
                .try_extend_from_slice(alloc, chunk)
                .map_err(|_| RemoteCasError::AllocFailure)?;
            let batch_id = u32::try_from(self.dispatched_pull_spans.len())
                .map_err(|_| RemoteCasError::LengthOverflow)?;
            self.dispatched_pull_spans
                .try_push(alloc, BatchSpan { offset, len: len_u16 })
                .map_err(|_| RemoteCasError::AllocFailure)?;
            self.pending_actions
                .try_push(
                    alloc,
                    RemoteCasAction::FetchPrivateBatch {
                        batch_id,
                        org_id,
                        endpoint_url,
                        key_count: len_u16,
                        requires_oidc: true,
                    },
                )
                .map_err(|_| RemoteCasError::AllocFailure)?;
            self.stats.private_batch_fetches_emitted =
                self.stats.private_batch_fetches_emitted.saturating_add(1);
            cursor = chunk_end;
        }
        Ok(())
    }

    fn flush_delta_pushes<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        is_final_flush: bool,
    ) -> Result<(), RemoteCasError> {
        let Some(namespace) = self.pending_push_ns.take() else {
            return Ok(());
        };
        let recs = blaze_own::replace_linear(&mut self.pending_push_records, UnmanagedVec::new());
        let recs_guard = LinearGuard::new(recs, move |v| v.free(alloc));
        if recs_guard.is_empty() {
            return Ok(());
        }
        let endpoint_url = namespace_push_batch_url(namespace)?;
        let mut cursor = 0usize;
        while cursor < recs_guard.len() {
            let chunk_end = cursor.saturating_add(MAX_BATCH_KEYS).min(recs_guard.len());
            let chunk = &recs_guard.as_slice()[cursor..chunk_end];
            let mut chunk_bytes = 0u64;
            for rec in chunk {
                chunk_bytes = chunk_bytes.saturating_add(rec.byte_len);
            }
            let offset = u32::try_from(self.dispatched_push_records.len())
                .map_err(|_| RemoteCasError::LengthOverflow)?;
            let len_u16 =
                u16::try_from(chunk.len()).map_err(|_| RemoteCasError::LengthOverflow)?;
            self.dispatched_push_records
                .try_extend_from_slice(alloc, chunk)
                .map_err(|_| RemoteCasError::AllocFailure)?;
            let batch_id = u32::try_from(self.dispatched_push_spans.len())
                .map_err(|_| RemoteCasError::LengthOverflow)?;
            self.dispatched_push_spans
                .try_push(alloc, BatchSpan { offset, len: len_u16 })
                .map_err(|_| RemoteCasError::AllocFailure)?;
            self.pending_actions
                .try_push(
                    alloc,
                    RemoteCasAction::PushDeltaBatch {
                        batch_id,
                        namespace,
                        endpoint_url,
                        record_count: len_u16,
                        total_bytes: chunk_bytes,
                        requires_oidc: true,
                    },
                )
                .map_err(|_| RemoteCasError::AllocFailure)?;

            if is_final_flush || self.build_finished {
                self.stats.final_flush_push_batches =
                    self.stats.final_flush_push_batches.saturating_add(1);
            } else {
                self.stats.background_push_batches_during_build = self
                    .stats
                    .background_push_batches_during_build
                    .saturating_add(1);
            }
            self.stats.delta_pushed_records = self
                .stats
                .delta_pushed_records
                .saturating_add(u64::from(len_u16));
            self.stats.delta_pushed_bytes =
                self.stats.delta_pushed_bytes.saturating_add(chunk_bytes);
            cursor = chunk_end;
        }
        Ok(())
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for RemoteCasSync<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

// ---------------------------------------------------------------------------
// Internal Pure Helpers (zero `unsafe`, zero `as`, zero `core::fmt`)
// ---------------------------------------------------------------------------

#[inline]
fn validate_block_count(blocks: usize) -> Result<(), RemoteCasError> {
    if blocks < MIN_BLOOM_BLOCKS || blocks > MAX_BLOOM_BLOCKS {
        return Err(RemoteCasError::InvalidBlockCount {
            blocks,
            max: MAX_BLOOM_BLOCKS,
        });
    }
    Ok(())
}

/// SplitMix64 avalanche mixer so even non-cryptographic synthetic keys achieve uniform block and
/// lane distribution across all 256-bit split blocks.
#[inline]
const fn mix64(mut x: u64) -> u64 {
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

/// Computes `(block_idx, [lane_bit_mask; 8])` for a 32-byte key in a `block_count`-block filter.
#[inline]
fn split_block_probe(key: &[u8; 32], block_count: usize) -> (usize, [u32; BLOOM_BLOCK_WORDS]) {
    let w0 = u64::from_le_bytes([
        key[0], key[1], key[2], key[3], key[4], key[5], key[6], key[7],
    ]);
    let w1 = u64::from_le_bytes([
        key[8], key[9], key[10], key[11], key[12], key[13], key[14], key[15],
    ]);
    let w2 = u64::from_le_bytes([
        key[16], key[17], key[18], key[19], key[20], key[21], key[22], key[23],
    ]);
    let w3 = u64::from_le_bytes([
        key[24], key[25], key[26], key[27], key[28], key[29], key[30], key[31],
    ]);

    let a = mix64(w0 ^ 0x9e37_79b9_7f4a_7c15);
    let b = mix64(w1 ^ 0xbf58_476d_1ce4_e5b9);
    let c = mix64(w2 ^ 0x94d0_49bb_1331_11eb);
    let d = mix64(w3 ^ 0x517c_c1b7_2722_0a95);

    let h_lanes = mix64(a ^ b.rotate_left(17) ^ c.rotate_left(37) ^ d.rotate_left(53));
    let h_block = mix64(c ^ d.rotate_left(19) ^ a.rotate_left(41) ^ b.rotate_left(59));

    let count_u64 = u64::try_from(block_count).unwrap_or(1);
    let block_u64 = ((h_block >> 32).wrapping_mul(count_u64)) >> 32;
    let block_idx = usize::try_from(block_u64).unwrap_or(0);

    let [b0, b1, b2, b3, b4, b5, b6, b7] = h_lanes.to_le_bytes();
    let h_lo = u32::from_le_bytes([b0, b1, b2, b3]);
    let h_hi = u32::from_le_bytes([b4, b5, b6, b7]);

    let masks = [
        1u32 << (h_lo.wrapping_mul(SPLIT_BLOCK_SALT[0]) >> 27),
        1u32 << (h_lo.wrapping_mul(SPLIT_BLOCK_SALT[1]) >> 27),
        1u32 << (h_lo.wrapping_mul(SPLIT_BLOCK_SALT[2]) >> 27),
        1u32 << (h_lo.wrapping_mul(SPLIT_BLOCK_SALT[3]) >> 27),
        1u32 << (h_hi.wrapping_mul(SPLIT_BLOCK_SALT[4]) >> 27),
        1u32 << (h_hi.wrapping_mul(SPLIT_BLOCK_SALT[5]) >> 27),
        1u32 << (h_hi.wrapping_mul(SPLIT_BLOCK_SALT[6]) >> 27),
        1u32 << (h_hi.wrapping_mul(SPLIT_BLOCK_SALT[7]) >> 27),
    ];

    (block_idx, masks)
}

fn validate_org_id(org_id: &str) -> Result<FixedOrgId, RemoteCasError> {
    if org_id.is_empty() || org_id.len() > MAX_ORG_ID_BYTES {
        return Err(RemoteCasError::InvalidOrgId);
    }
    if !org_id
        .bytes()
        .all(|b| matches!(b, b'a'..=b'z' | b'0'..=b'9' | b'-' | b'_'))
    {
        return Err(RemoteCasError::InvalidOrgId);
    }
    let mut fixed = FixedOrgId::new();
    match fixed.try_push_str(org_id) {
        Ok(()) => Ok(fixed),
        Err(Full { .. }) => Err(RemoteCasError::InvalidOrgId),
    }
}

fn validate_oidc_jwt(jwt: &str) -> Result<(), RemoteCasError> {
    if jwt.is_empty() || jwt.len() > MAX_OIDC_JWT_BYTES {
        return Err(RemoteCasError::InvalidOidcJwt);
    }
    let mut parts = jwt.split('.');
    let (Some(p0), Some(p1), Some(p2), None) =
        (parts.next(), parts.next(), parts.next(), parts.next())
    else {
        return Err(RemoteCasError::InvalidOidcJwt);
    };
    if p0.is_empty() || p1.is_empty() || p2.is_empty() {
        return Err(RemoteCasError::InvalidOidcJwt);
    }
    let valid_b64url = |s: &str| {
        s.bytes().all(|b| {
            matches!(b, b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'-' | b'_')
        })
    };
    if !valid_b64url(p0) || !valid_b64url(p1) || !valid_b64url(p2) {
        return Err(RemoteCasError::InvalidOidcJwt);
    }
    Ok(())
}

fn namespace_push_batch_url(ns: RecordNamespace) -> Result<FixedString<MAX_URL_BYTES>, RemoteCasError> {
    match ns {
        RecordNamespace::PublicOss => Ok(public_trusted_push_batch_url()),
        RecordNamespace::OrgPrivate { ref org_id } => org_private_batch_url(org_id.as_str()),
    }
}

fn push_and_hash<'id, A: Allocator>(
    out: &mut UnmanagedVec<'id, u8>,
    hasher: &mut blaze_ids::b3::Hasher,
    bytes: &[u8],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), RemoteCasError> {
    hasher.update(bytes);
    out.try_extend_from_slice(alloc, bytes)
        .map_err(|_| RemoteCasError::AllocFailure)
}

fn write_batch_header<'id, A: Allocator>(
    out: &mut UnmanagedVec<'id, u8>,
    hasher: &mut blaze_ids::b3::Hasher,
    kind: u8,
    count: u16,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), RemoteCasError> {
    push_and_hash(out, hasher, &BATCH_MAGIC, alloc)?;
    push_and_hash(out, hasher, &BATCH_VERSION.to_le_bytes(), alloc)?;
    push_and_hash(out, hasher, &[kind, 0u8], alloc)?;
    push_and_hash(out, hasher, &count.to_le_bytes(), alloc)
}

fn parse_batch_envelope<'a>(
    bytes: &'a [u8],
    expected_kind: u8,
) -> Result<(usize, &'a [u8], [u8; 32]), RemoteCasError> {
    let min_len = BATCH_HEADER_BYTES + BATCH_TRAILER_BYTES;
    if bytes.len() < min_len {
        return Err(RemoteCasError::TruncatedFrame {
            actual: bytes.len(),
            expected_min: min_len,
        });
    }
    let magic = bytes.get(0..8).ok_or(RemoteCasError::BadMagic)?;
    if magic != BATCH_MAGIC {
        return Err(RemoteCasError::BadMagic);
    }
    let version = read_u32_le(bytes, 8)?;
    if version != BATCH_VERSION {
        return Err(RemoteCasError::UnsupportedVersion {
            found: version,
            expected: BATCH_VERSION,
        });
    }
    let kind = bytes[12];
    if kind != expected_kind {
        return Err(RemoteCasError::UnexpectedBatchKind {
            found: kind,
            expected: expected_kind,
        });
    }
    let flags = bytes[13];
    if flags != 0 {
        return Err(RemoteCasError::NonZeroReservedField);
    }
    let count = usize::from(read_u16_le(bytes, 14)?);

    let trailer_offset = bytes
        .len()
        .checked_sub(BATCH_TRAILER_BYTES)
        .ok_or(RemoteCasError::LengthOverflow)?;
    let signed_prefix = bytes.get(0..trailer_offset).ok_or(RemoteCasError::LengthOverflow)?;
    let body = bytes
        .get(BATCH_HEADER_BYTES..trailer_offset)
        .ok_or(RemoteCasError::LengthOverflow)?;
    let wire_trailer = read_array_32(bytes, trailer_offset)?;

    let mut hasher = blaze_ids::b3::Hasher::new();
    hasher.update(BATCH_TRAILER_DOMAIN);
    hasher.update(signed_prefix);
    let expected_trailer = hasher.finalize();
    if !ct_eq_32(&expected_trailer, &wire_trailer) {
        return Err(RemoteCasError::BatchTrailerMismatch);
    }

    Ok((count, body, wire_trailer))
}

#[inline]
fn read_u16_le(bytes: &[u8], offset: usize) -> Result<u16, RemoteCasError> {
    let end = offset.checked_add(2).ok_or(RemoteCasError::LengthOverflow)?;
    let slice = bytes.get(offset..end).ok_or(RemoteCasError::TruncatedFrame {
        actual: bytes.len(),
        expected_min: end,
    })?;
    let arr: [u8; 2] = slice.try_into().map_err(|_| RemoteCasError::LengthOverflow)?;
    Ok(u16::from_le_bytes(arr))
}

#[inline]
fn read_u32_le(bytes: &[u8], offset: usize) -> Result<u32, RemoteCasError> {
    let end = offset.checked_add(4).ok_or(RemoteCasError::LengthOverflow)?;
    let slice = bytes.get(offset..end).ok_or(RemoteCasError::TruncatedFrame {
        actual: bytes.len(),
        expected_min: end,
    })?;
    let arr: [u8; 4] = slice.try_into().map_err(|_| RemoteCasError::LengthOverflow)?;
    Ok(u32::from_le_bytes(arr))
}

#[inline]
fn read_array_32(bytes: &[u8], offset: usize) -> Result<[u8; 32], RemoteCasError> {
    let end = offset.checked_add(32).ok_or(RemoteCasError::LengthOverflow)?;
    let slice = bytes.get(offset..end).ok_or(RemoteCasError::TruncatedFrame {
        actual: bytes.len(),
        expected_min: end,
    })?;
    let arr: [u8; 32] = slice.try_into().map_err(|_| RemoteCasError::LengthOverflow)?;
    Ok(arr)
}

/// Constant-time equality over 32-byte cryptographic digests.
#[inline]
fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    let mut i = 0usize;
    while i < 32 {
        diff |= a[i] ^ b[i];
        i += 1;
    }
    diff == 0
}

fn hex32(bytes: &[u8; 32]) -> FixedString<64> {
    let mut buf = [0u8; 64];
    let mut out = FixedString::<64>::new();
    if let Ok(text) = blaze_hex::encode_into(bytes, &mut buf) {
        match out.try_push_str(text) {
            Ok(()) | Err(Full { .. }) => {}
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Unit Tests + 256-Seed `blaze-sim` DST + 4 Planted-Bug Controls
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use blaze_own::planted::Plant;
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_own::{BrandedAlloc, DropWith, LinearGuard, UnmanagedVec, with_brand};
    use blaze_sim::{Broke, Config, Tape};

    use super::*;

    const SAMPLE_JWT: &str = "eyJhbGciOiJSUzI1NiJ9.eyJzdWIiOiJyZXBvOmFjbWUvYmxhemUifQ.c2lnbmF0dXJl";

    fn oracle(msg: &str) -> Broke {
        Broke::Oracle(msg.into())
    }

    fn must_ok<#[blaze::linear] T, E>(res: Result<T, E>, msg: &str) -> T {
        match res {
            Ok(v) => v,
            Err(_) => panic!("{msg}"),
        }
    }

    fn must_err<#[blaze::linear] T, E>(res: Result<T, E>, msg: &str) -> E {
        match res {
            Ok(_) => panic!("{msg}"),
            Err(e) => e,
        }
    }

    /// Fast deterministic synthetic 32-byte key from `(seed, index)` for large workspace tests.
    fn synth_key(seed: u64, index: u64) -> [u8; 32] {
        let mut out = [0u8; 32];
        let mut s = mix64(seed ^ index.wrapping_mul(0x9e37_79b9_7f4a_7c15));
        let mut i = 0usize;
        while i < 4 {
            s = mix64(s.wrapping_add(0xbf58_476d_1ce4_e5b9));
            let off = i * 8;
            out[off..off + 8].copy_from_slice(&s.to_le_bytes());
            i += 1;
        }
        out
    }

    #[test]
    fn remote_cas_bloom_0_fn_under_2pct_fp_codec_and_union_lattice() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let mut bloom = must_ok(BloomHaveIndex::try_default_64k(&alloc), "alloc 64k bloom");
            assert!(bloom.block_count() == DEFAULT_BLOCKS);
            assert!(bloom.body_bytes() == 65_536);
            assert!(bloom.wire_bytes() == 65_584);

            // Insert 40,000 keys into the 64 KiB split-block Bloom filter.
            let inserted_n = 40_000u64;
            let mut i = 0u64;
            while i < inserted_n {
                let k = synth_key(0x1111_2222_3333_4444, i);
                bloom.insert(&k);
                i += 1;
            }

            // Verify 0% false negatives in-memory AND after `BLZBLM01` encode -> decode.
            let wire = must_ok(encode_bloom(&bloom, &alloc), "encode bloom");
            assert!(wire.len() == 65_584);
            let verified = must_ok(decode_bloom(wire.as_slice()), "decode bloom");
            assert!(verified.block_count() == DEFAULT_BLOCKS);
            assert!(verified.wire_len() == 65_584);

            let mut fn_count = 0u64;
            let mut j = 0u64;
            while j < inserted_n {
                let k = synth_key(0x1111_2222_3333_4444, j);
                if !bloom.might_have(&k) || !verified.might_have(&k) {
                    fn_count += 1;
                }
                j += 1;
            }
            assert!(fn_count == 0);

            // Measure false-positive rate over 20,000 disjoint keys (<2% required).
            let probe_n = 20_000u64;
            let mut fp_count = 0u64;
            let mut p = 0u64;
            while p < probe_n {
                let k = synth_key(0x9999_aaaa_bbbb_cccc, p);
                let in_mem = bloom.might_have(&k);
                let on_wire = verified.might_have(&k);
                assert!(in_mem == on_wire);
                if on_wire {
                    fp_count += 1;
                }
                p += 1;
            }
            // < 2% of 20,000 => < 400 false positives (empirically ~0.4% = ~80).
            assert!(fp_count * 50 < probe_n);

            // Tampering 1 bit in body or trailer MUST fail with BloomTrailerMismatch.
            let mut tampered = must_ok(
                UnmanagedVec::try_from_slice_in(&alloc, wire.as_slice()),
                "clone wire",
            );
            tampered.as_mut_slice()[BLOOM_HEADER_BYTES + 123] ^= 0x04;
            assert!(
                must_err(decode_bloom(tampered.as_slice()), "tampered body must fail")
                    == RemoteCasError::BloomTrailerMismatch
            );
            tampered.as_mut_slice()[BLOOM_HEADER_BYTES + 123] ^= 0x04;
            let last = tampered.len() - 1;
            tampered.as_mut_slice()[last] ^= 0x80;
            assert!(
                must_err(decode_bloom(tampered.as_slice()), "tampered trailer must fail")
                    == RemoteCasError::BloomTrailerMismatch
            );
            tampered.free(&alloc);
            wire.free(&alloc);
            bloom.free(&alloc);

            // Monotone join-semilattice laws across 3 CI shards: A, B, C.
            let mut a = must_ok(BloomHaveIndex::try_new(256, &alloc), "shard A");
            let mut b = must_ok(BloomHaveIndex::try_new(256, &alloc), "shard B");
            let mut c = must_ok(BloomHaveIndex::try_new(256, &alloc), "shard C");
            let mut k_idx = 0u64;
            while k_idx < 300 {
                a.insert(&synth_key(1, k_idx));
                b.insert(&synth_key(2, k_idx));
                c.insert(&synth_key(3, k_idx));
                k_idx += 1;
            }

            let ab = must_ok(a.union_in(&b, &alloc), "A | B");
            let ba = must_ok(b.union_in(&a, &alloc), "B | A");
            assert!(ab.blocks_eq(&ba));
            let wire_ab = must_ok(encode_bloom(&ab, &alloc), "encode AB");
            let wire_ba = must_ok(encode_bloom(&ba, &alloc), "encode BA");
            assert!(wire_ab.as_slice() == wire_ba.as_slice());

            let aa = must_ok(a.union_in(&a, &alloc), "A | A");
            assert!(aa.blocks_eq(&a));

            let ab_c = must_ok(ab.union_in(&c, &alloc), "(A | B) | C");
            let bc = must_ok(b.union_in(&c, &alloc), "B | C");
            let a_bc = must_ok(a.union_in(&bc, &alloc), "A | (B | C)");
            assert!(ab_c.blocks_eq(&a_bc));

            // Monotonicity: every key from A, B, C is present in (A | B | C).
            let mut check_idx = 0u64;
            while check_idx < 300 {
                assert!(ab_c.might_have(&synth_key(1, check_idx)));
                assert!(ab_c.might_have(&synth_key(2, check_idx)));
                assert!(ab_c.might_have(&synth_key(3, check_idx)));
                check_idx += 1;
            }

            // Mismatched block counts fail loudly.
            let other_size = must_ok(BloomHaveIndex::try_new(64, &alloc), "64 blocks");
            let mismatch = must_err(a.union_in(&other_size, &alloc), "size mismatch");
            assert!(
                mismatch == RemoteCasError::BloomBlockCountMismatch { left: 256, right: 64 }
            );

            other_size.free(&alloc);
            a_bc.free(&alloc);
            bc.free(&alloc);
            ab_c.free(&alloc);
            aa.free(&alloc);
            wire_ba.free(&alloc);
            wire_ab.free(&alloc);
            ba.free(&alloc);
            ab.free(&alloc);
            c.free(&alloc);
            b.free(&alloc);
            a.free(&alloc);
        });
        counting.assert_empty();
    }

    #[test]
    fn remote_cas_plan_pull_routing_chunking_and_local_miss_skip() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let acme = must_ok(RecordNamespace::org_private("acme-eng"), "acme org");

            let mut bloom = must_ok(BloomHaveIndex::try_default_64k(&alloc), "bloom");
            let mut needed = UnmanagedVec::new();
            let mut local_present = UnmanagedVec::new();

            // 5 public OSS keys cached remotely (1 also present locally -> skipped).
            let mut i = 0u64;
            while i < 5 {
                let k = synth_key(10, i);
                bloom.insert(&k);
                must_ok(
                    needed.try_push(
                        &alloc,
                        NamespacedKey { key: k, namespace: RecordNamespace::PublicOss },
                    ),
                    "push pub needed",
                );
                if i == 0 {
                    must_ok(local_present.try_push(&alloc, k), "push local");
                }
                i += 1;
            }

            // 300 org-private keys cached remotely -> must chunk into 2 batches (256 + 44).
            let mut p = 0u64;
            while p < 300 {
                let k = synth_key(20, p);
                bloom.insert(&k);
                must_ok(
                    needed.try_push(&alloc, NamespacedKey { key: k, namespace: acme }),
                    "push priv needed",
                );
                p += 1;
            }

            // 50 guaranteed misses NOT in Bloom -> skipped with zero HTTP calls.
            let mut m = 0u64;
            while m < 50 {
                let k = synth_key(30, m);
                must_ok(
                    needed.try_push(&alloc, NamespacedKey { key: k, namespace: acme }),
                    "push miss needed",
                );
                m += 1;
            }

            let wire = must_ok(encode_bloom(&bloom, &alloc), "encode bloom");
            let verified = must_ok(decode_bloom(wire.as_slice()), "decode bloom");
            let plan = must_ok(
                RemoteCasPlanner::plan_pull(
                    needed.as_slice(),
                    local_present.as_slice(),
                    &verified,
                    &alloc,
                ),
                "plan pull",
            );

            assert!(plan.skipped_local_count() == 1);
            assert!(plan.skipped_bloom_miss_count() == 50);
            assert!(plan.public_cdn_fetches().len() == 4);
            for fetch in plan.public_cdn_fetches() {
                assert!(fetch.url.as_str().starts_with(PUBLIC_CDN_BASE_URL));
                assert!(fetch.url.as_str().len() == PUBLIC_CDN_BASE_URL.len() + 64);
            }

            assert!(plan.private_batches().len() == 2);
            assert!(plan.private_batches()[0].key_count() == MAX_BATCH_KEYS);
            assert!(plan.private_batches()[1].key_count() == 44);
            assert!(plan.batch_keys(&plan.private_batches()[0]).len() == MAX_BATCH_KEYS);
            assert!(plan.batch_keys(&plan.private_batches()[1]).len() == 44);
            assert!(
                plan.private_batches()[0].endpoint_url.as_str()
                    == "https://pkg.ix.dev/orgs/acme-eng/v1/cas/batch"
            );

            plan.free(&alloc);
            wire.free(&alloc);
            local_present.free(&alloc);
            needed.free(&alloc);
            bloom.free(&alloc);
        });
        counting.assert_empty();
    }

    #[test]
    fn remote_cas_plan_delta_push_skips_cached_and_blocks_untrusted_public() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let acme_id = must_ok(validate_org_id("acme"), "acme slug");
            let acme_ns = RecordNamespace::OrgPrivate { org_id: acme_id };
            let other_ns = must_ok(RecordNamespace::org_private("other-org"), "other slug");

            let mut bloom = must_ok(BloomHaveIndex::try_default_64k(&alloc), "bloom");
            let mut produced = UnmanagedVec::new();

            // 100 already-cached org-private keys -> skipped by Bloom delta filter.
            let mut i = 0u64;
            while i < 100 {
                let k = synth_key(100, i);
                bloom.insert(&k);
                must_ok(
                    produced.try_push(
                        &alloc,
                        ProducedRecord { key: k, namespace: acme_ns, byte_len: 16_384 },
                    ),
                    "push cached",
                );
                i += 1;
            }

            // 12 brand-new org-private keys -> true delta (~96 KiB).
            let mut d = 0u64;
            while d < 12 {
                let k = synth_key(200, d);
                must_ok(
                    produced.try_push(
                        &alloc,
                        ProducedRecord { key: k, namespace: acme_ns, byte_len: 8_192 },
                    ),
                    "push delta",
                );
                d += 1;
            }

            // 5 brand-new PublicOss keys + 3 cross-org keys -> blocked for untrusted PR OIDC!
            let mut u = 0u64;
            while u < 5 {
                must_ok(
                    produced.try_push(
                        &alloc,
                        ProducedRecord {
                            key: synth_key(300, u),
                            namespace: RecordNamespace::PublicOss,
                            byte_len: 4_096,
                        },
                    ),
                    "push pub",
                );
                u += 1;
            }
            let mut x = 0u64;
            while x < 3 {
                must_ok(
                    produced.try_push(
                        &alloc,
                        ProducedRecord {
                            key: synth_key(400, x),
                            namespace: other_ns,
                            byte_len: 4_096,
                        },
                    ),
                    "push other org",
                );
                x += 1;
            }

            let wire = must_ok(encode_bloom(&bloom, &alloc), "encode bloom");
            let verified = must_ok(decode_bloom(wire.as_slice()), "decode bloom");

            let pr_auth = PushAuth::GitHubOidcOrg { org_id: acme_id, oidc_jwt: SAMPLE_JWT };
            let hdr = must_ok(pr_auth.authorization_header(), "oidc header");
            assert!(hdr.is_some());
            if let Some(h) = hdr {
                assert!(h.as_str().starts_with("Authorization: Bearer "));
            }

            let pr_plan = must_ok(
                RemoteCasPlanner::plan_delta_push(produced.as_slice(), &verified, pr_auth, &alloc),
                "pr delta push",
            );
            assert!(pr_plan.all_records().len() == 12);
            assert!(pr_plan.delta_bytes() == 12 * 8_192);
            assert!(pr_plan.skipped_already_cached_count() == 100);
            assert!(pr_plan.blocked_public_count() == 5);
            assert!(pr_plan.blocked_cross_org_count() == 3);
            for rec in pr_plan.all_records() {
                assert!(rec.namespace == acme_ns);
            }

            // TrustedBuilder IS permitted to push PublicOss + matching org.
            let trusted_auth = PushAuth::TrustedBuilder {
                org_id: Some(acme_id),
                oidc_jwt: SAMPLE_JWT,
            };
            let trusted_plan = must_ok(
                RemoteCasPlanner::plan_delta_push(
                    produced.as_slice(),
                    &verified,
                    trusted_auth,
                    &alloc,
                ),
                "trusted delta push",
            );
            assert!(trusted_plan.all_records().len() == 17);
            assert!(trusted_plan.blocked_public_count() == 0);
            assert!(trusted_plan.blocked_cross_org_count() == 3);

            // Explicit single-record auth check refuses untrusted PublicOss write.
            assert!(
                must_err(authorize_push(RecordNamespace::PublicOss, pr_auth), "block pub")
                    == RemoteCasError::UnauthorizedPush { namespace: RecordNamespace::PublicOss }
            );

            trusted_plan.free(&alloc);
            pr_plan.free(&alloc);
            wire.free(&alloc);
            produced.free(&alloc);
            bloom.free(&alloc);
        });
        counting.assert_empty();
    }

    #[test]
    fn remote_cas_blzbat01_batch_wire_codecs_round_trip_and_tamper() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let k0 = blaze_ids::b3::hash(b"record-zero");
            let k1 = blaze_ids::b3::hash(b"record-one");
            let k2 = blaze_ids::b3::hash(b"record-missing");

            // 1. Pull request codec round-trip + tamper refusal.
            let req_wire = must_ok(encode_pull_batch_req(&[k0, k1, k2], &alloc), "enc pull req");
            let req_dec = must_ok(decode_pull_batch_req(req_wire.as_slice()), "dec pull req");
            assert!(req_dec.len() == 3);
            assert!(req_dec.key(0) == Some(k0));
            assert!(req_dec.key(1) == Some(k1));
            assert!(req_dec.key(2) == Some(k2));

            let mut bad_req = must_ok(
                UnmanagedVec::try_from_slice_in(&alloc, req_wire.as_slice()),
                "clone pull req",
            );
            bad_req.as_mut_slice()[BATCH_HEADER_BYTES] ^= 0x01;
            assert!(
                must_err(decode_pull_batch_req(bad_req.as_slice()), "tampered pull req")
                    == RemoteCasError::BatchTrailerMismatch
            );

            // 2. Pull response codec round-trip.
            let resp_items = [
                BatchRespItem {
                    key: k0,
                    status: BatchItemStatus::Found,
                    signature_verified: true,
                    payload: b"record-zero",
                },
                BatchRespItem {
                    key: k1,
                    status: BatchItemStatus::Found,
                    signature_verified: false,
                    payload: b"record-one",
                },
                BatchRespItem {
                    key: k2,
                    status: BatchItemStatus::Missing,
                    signature_verified: false,
                    payload: b"",
                },
            ];
            let resp_wire = must_ok(
                encode_pull_batch_resp(&resp_items, MAX_BATCH_PAYLOAD_BYTES, &alloc),
                "enc pull resp",
            );
            let resp_dec = must_ok(
                decode_pull_batch_resp(resp_wire.as_slice(), MAX_BATCH_PAYLOAD_BYTES, &alloc),
                "dec pull resp",
            );
            assert!(resp_dec.items().len() == 3);
            assert!(resp_dec.items()[0] == resp_items[0]);
            assert!(resp_dec.items()[1] == resp_items[1]);
            assert!(resp_dec.items()[2] == resp_items[2]);

            // 3. Push request codec round-trip.
            let push_items = [
                BatchPushItem { key: k0, payload: b"record-zero" },
                BatchPushItem { key: k1, payload: b"record-one" },
            ];
            let push_wire = must_ok(
                encode_push_batch_req(&push_items, MAX_BATCH_PAYLOAD_BYTES, &alloc),
                "enc push req",
            );
            let push_dec = must_ok(
                decode_push_batch_req(push_wire.as_slice(), MAX_BATCH_PAYLOAD_BYTES, &alloc),
                "dec push req",
            );
            assert!(push_dec.items().len() == 2);
            assert!(push_dec.items()[0] == push_items[0]);
            assert!(push_dec.items()[1] == push_items[1]);

            // 4. Push ack codec round-trip + tamper refusal.
            let ack = PushBatchAck {
                accepted_count: 11,
                deduplicated_count: 1,
                rejected_count: 0,
            };
            let mut ack_wire = encode_push_batch_resp(ack);
            let ack_dec = must_ok(decode_push_batch_resp(&ack_wire), "dec push ack");
            assert!(ack_dec == ack);
            ack_wire[20] ^= 0x02;
            assert!(
                must_err(decode_push_batch_resp(&ack_wire), "tampered ack")
                    == RemoteCasError::BatchTrailerMismatch
            );

            push_dec.free(&alloc);
            push_wire.free(&alloc);
            resp_dec.free(&alloc);
            resp_wire.free(&alloc);
            bad_req.free(&alloc);
            req_wire.free(&alloc);
        });
        counting.assert_empty();
    }

    #[test]
    fn remote_cas_verify_fetched_record_trust_boundary() {
        let payload = b"verified-blaze-cas-record-bytes";
        let key = blaze_ids::b3::hash(payload);
        let acme = must_ok(RecordNamespace::org_private("acme"), "acme");

        // Valid signed PublicOss record passes.
        let v_pub = must_ok(
            verify_fetched_record(&key, RecordNamespace::PublicOss, 1024, payload, true),
            "valid signed pub",
        );
        assert!(v_pub.key() == &key);
        assert!(v_pub.payload() == payload);
        assert!(v_pub.signature_verified());

        // Valid OrgPrivate record passes without public publisher signature.
        let v_priv = must_ok(
            verify_fetched_record(&key, acme, 1024, payload, false),
            "valid priv",
        );
        assert!(v_priv.namespace() == acme);

        // Unsigned PublicOss record MUST be refused.
        assert!(
            must_err(
                verify_fetched_record(&key, RecordNamespace::PublicOss, 1024, payload, false),
                "unsigned pub refused",
            ) == RemoteCasError::UnsignedPublicRecord { key }
        );

        // Oversized payload MUST be refused before hashing.
        assert!(
            must_err(
                verify_fetched_record(&key, acme, 8, payload, true),
                "oversized refused",
            ) == RemoteCasError::PayloadTooLarge {
                actual: u64::try_from(payload.len()).unwrap_or(0),
                max: 8,
            }
        );

        // 1-bit tampered payload MUST be refused.
        let mut tampered = *payload;
        tampered[3] ^= 0x01;
        let bad_actual = blaze_ids::b3::hash(&tampered);
        assert!(
            must_err(
                verify_fetched_record(&key, RecordNamespace::PublicOss, 1024, &tampered, true),
                "tampered refused",
            ) == RemoteCasError::RecordDigestMismatch {
                expected: key,
                actual: bad_actual,
            }
        );
    }

    #[test]
    fn remote_cas_pipelined_sync_overlaps_boot_pull_compile_and_background_push() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let cfg = must_ok(RemoteCasSyncConfig::try_new(Some("acme")), "cfg");
            let acme_id = must_ok(validate_org_id("acme"), "acme id");
            let acme_ns = RecordNamespace::OrgPrivate { org_id: acme_id };
            let pr_auth = PushAuth::GitHubOidcOrg { org_id: acme_id, oidc_jwt: SAMPLE_JWT };

            // Build remote 64 KiB Bloom containing 70 cached private keys + 2 public keys.
            let mut remote_bloom = must_ok(BloomHaveIndex::try_default_64k(&alloc), "remote bloom");
            let mut i = 0u64;
            while i < 70 {
                remote_bloom.insert(&synth_key(500, i));
                i += 1;
            }
            let pub_hit = synth_key(501, 0);
            let pub_miss = synth_key(502, 0);
            remote_bloom.insert(&pub_hit);
            let bloom_wire = must_ok(encode_bloom(&remote_bloom, &alloc), "enc remote bloom");

            // 1. Start sync -> immediately emits PrefetchBootIndex (Bloom + .blzpgo).
            let mut sync = must_ok(RemoteCasSync::start(cfg, &alloc), "start sync");
            let boot_actions = must_ok(sync.drain_actions(&alloc), "boot actions");
            assert!(boot_actions.len() == 1);
            match boot_actions.as_slice()[0] {
                RemoteCasAction::PrefetchBootIndex { ref bloom_url, ref pgo_url, requires_oidc } => {
                    assert!(
                        bloom_url.as_str() == "https://pkg.ix.dev/orgs/acme/v1/cas/have-index"
                    );
                    assert!(pgo_url.is_some());
                    assert!(requires_oidc);
                }
                _ => panic!("expected PrefetchBootIndex first"),
            }
            boot_actions.free(&alloc);

            // Key arriving during parallel boot lexing queues until Bloom arrives.
            let early_miss = synth_key(599, 0);
            assert!(
                must_ok(
                    sync.on_key_needed(early_miss, acme_ns, false, 1, &alloc),
                    "early key",
                ) == KeyResolution::QueuedRemoteFetch
            );

            // Bloom + PGO arrive concurrently at t = 4 ms -> early_miss promotes to CompileLocallyNow!
            must_ok(
                sync.on_boot_bloom_received(bloom_wire.as_slice(), 4, &alloc),
                "boot bloom received",
            );
            sync.on_boot_pgo_received(4096);
            let promoted = sync.drain_compile_now();
            assert!(promoted.len() == 1);
            assert!(promoted.as_slice()[0].key == early_miss);
            promoted.free(&alloc);

            // 2. Non-blocking coalescing pull batcher:
            //    - Local hit -> LocalHit (0 ms).
            assert!(
                must_ok(
                    sync.on_key_needed(synth_key(500, 0), acme_ns, true, 5, &alloc),
                    "local hit",
                ) == KeyResolution::LocalHit
            );
            //    - Guaranteed Bloom miss -> CompileLocallyNow (0 ms network wait!).
            assert!(
                must_ok(
                    sync.on_key_needed(pub_miss, RecordNamespace::PublicOss, false, 5, &alloc),
                    "pub miss",
                ) == KeyResolution::CompileLocallyNow
            );
            //    - PublicOss Bloom hit -> immediate CDN fetch.
            assert!(
                must_ok(
                    sync.on_key_needed(pub_hit, RecordNamespace::PublicOss, false, 5, &alloc),
                    "pub hit",
                ) == KeyResolution::QueuedRemoteFetch
            );
            //    - 69 private Bloom hits -> 64-key threshold flushes batch 0 immediately, leaving 5.
            let mut k = 1u64;
            while k < 70 {
                assert!(
                    must_ok(
                        sync.on_key_needed(synth_key(500, k), acme_ns, false, 6, &alloc),
                        "priv hit",
                    ) == KeyResolution::QueuedRemoteFetch
                );
                k += 1;
            }
            let mid_actions = must_ok(sync.drain_actions(&alloc), "mid actions");
            assert!(mid_actions.len() == 2); // 1 PublicCdn + 1 64-key FetchPrivateBatch!
            match mid_actions.as_slice()[1] {
                RemoteCasAction::FetchPrivateBatch { batch_id, key_count, .. } => {
                    assert!(key_count == 64);
                    assert!(sync.pull_batch_keys(batch_id).map(|s| s.len()) == Some(64));
                }
                _ => panic!("expected coalesced 64-key private batch"),
            }
            mid_actions.free(&alloc);

            // 2 ms timer tick flushes the remaining 5 private keys.
            must_ok(sync.on_tick(8, &alloc), "2ms tick flush");
            let tick_actions = must_ok(sync.drain_actions(&alloc), "tick actions");
            assert!(tick_actions.len() == 1);
            match tick_actions.as_slice()[0] {
                RemoteCasAction::FetchPrivateBatch { key_count, .. } => {
                    assert!(key_count == 5);
                }
                _ => panic!("expected 2ms timer flushed private batch"),
            }
            tick_actions.free(&alloc);

            // 3. In-flight background delta push DURING build:
            //    - Already-cached key skipped immediately.
            assert!(
                must_ok(
                    sync.on_record_produced(
                        ProducedRecord {
                            key: synth_key(500, 1),
                            namespace: acme_ns,
                            byte_len: 16_384,
                        },
                        pr_auth,
                        10,
                        &alloc,
                    ),
                    "cached prod",
                ) == PushEnqueueOutcome::SkippedAlreadyCached
            );
            //    - Untrusted PR PublicOss write blocked immediately.
            assert!(
                must_ok(
                    sync.on_record_produced(
                        ProducedRecord {
                            key: pub_miss,
                            namespace: RecordNamespace::PublicOss,
                            byte_len: 4_096,
                        },
                        pr_auth,
                        10,
                        &alloc,
                    ),
                    "blocked pub prod",
                ) == PushEnqueueOutcome::BlockedByAuth
            );
            //    - 66 newly compiled delta records -> 64 flush IN-FLIGHT during build, 2 wait for tail!
            let mut n = 0u64;
            while n < 66 {
                assert!(
                    must_ok(
                        sync.on_record_produced(
                            ProducedRecord {
                                key: synth_key(700, n),
                                namespace: acme_ns,
                                byte_len: 4_096,
                            },
                            pr_auth,
                            11,
                            &alloc,
                        ),
                        "delta prod",
                    ) == PushEnqueueOutcome::QueuedBackgroundPush
                );
                n += 1;
            }
            let bg_actions = must_ok(sync.drain_actions(&alloc), "bg push actions");
            assert!(bg_actions.len() == 1);
            match bg_actions.as_slice()[0] {
                RemoteCasAction::PushDeltaBatch { batch_id, record_count, .. } => {
                    assert!(record_count == 64);
                    assert!(sync.push_batch_records(batch_id).map(|s| s.len()) == Some(64));
                }
                _ => panic!("expected in-flight background PushDeltaBatch"),
            }
            bg_actions.free(&alloc);

            // End-of-job flush only sends the remaining 2 tail records!
            must_ok(sync.finish_build(&alloc), "finish build");
            let end_actions = must_ok(sync.drain_actions(&alloc), "end actions");
            assert!(end_actions.len() == 1);
            match end_actions.as_slice()[0] {
                RemoteCasAction::PushDeltaBatch { record_count, .. } => {
                    assert!(record_count == 2);
                }
                _ => panic!("expected final tail PushDeltaBatch"),
            }
            end_actions.free(&alloc);

            let stats = sync.stats();
            assert!(stats.background_push_batches_during_build == 1);
            assert!(stats.final_flush_push_batches == 1);
            assert!(stats.delta_pushed_records == 66);
            assert!(stats.already_cached_push_skipped == 1);
            assert!(stats.blocked_push_count == 1);

            // Verify zero-`core::fmt` Show formatting on stats.
            let mut formatted = FixedString::<512>::new();
            stats.show(&mut formatted);
            assert!(!formatted.is_refused());
            assert!(formatted.as_str().contains("bg_push_batches=1"));

            sync.free(&alloc);
            bloom_wire.free(&alloc);
            remote_bloom.free(&alloc);
        });
        counting.assert_empty();
    }

    // -----------------------------------------------------------------------
    // 256-Seed `blaze-sim` DST + 4 Planted-Bug Controls
    // -----------------------------------------------------------------------

    fn remote_cas_dst_case(tape: &Tape, plant: Option<RemoteCasPlant>) -> Result<(), Broke> {
        let counting = Counting::new(TestHeap);
        let outcome = with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            run_dst_body(tape, plant, &alloc)
        });
        counting.assert_empty();
        outcome
    }

    fn run_dst_body<'id, A: Allocator>(
        tape: &Tape,
        plant: Option<RemoteCasPlant>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), Broke> {
        let workspace_seed = tape.next_u64("workspace_seed");
        let edited_count =
            usize::try_from(tape.int_in(5..=20, "edited_keys")).unwrap_or(10);
        let pub_pull_hits =
            usize::try_from(tape.int_in(4..=16, "pub_pull_hits")).unwrap_or(8);
        let priv_pull_hits =
            usize::try_from(tape.int_in(10..=80, "priv_pull_hits")).unwrap_or(32);
        let tamper_fetched = tape.coin("tamper_fetched_record");
        let tamper_bloom = tape.coin("tamper_bloom_wire");
        let avg_record_bytes =
            u64::try_from(tape.int_in(16_384..=65_536, "avg_record_bytes")).unwrap_or(32_768);

        if tamper_fetched {
            tape.reached("tamper_fetched_record");
        }
        if tamper_bloom {
            tape.reached("tamper_bloom_wire");
        }

        let acme_id = validate_org_id("acme-ci").map_err(|_| oracle("valid org id failed"))?;
        let acme_ns = RecordNamespace::OrgPrivate { org_id: acme_id };
        let other_ns =
            RecordNamespace::org_private("other-co").map_err(|_| oracle("valid other org"))?;
        let pr_auth = PushAuth::GitHubOidcOrg { org_id: acme_id, oidc_jwt: SAMPLE_JWT };

        // 1. Construct a 10,000-record workspace (2,000 PublicOss + 8,000 OrgPrivate) on remote CAS.
        const WORKSPACE_RECORDS: usize = 10_000;
        const PUBLIC_RECORDS: usize = 2_000;

        let mut shard_a = LinearGuard::new(
            BloomHaveIndex::try_default_64k(alloc).map_err(|_| oracle("alloc shard A"))?,
            move |b| b.free(alloc),
        );
        let mut shard_b = LinearGuard::new(
            BloomHaveIndex::try_default_64k(alloc).map_err(|_| oracle("alloc shard B"))?,
            move |b| b.free(alloc),
        );
        let mut shard_c = LinearGuard::new(
            BloomHaveIndex::try_default_64k(alloc).map_err(|_| oracle("alloc shard C"))?,
            move |b| b.free(alloc),
        );

        let mut workspace_keys = LinearGuard::new(
            UnmanagedVec::try_with_capacity_in(alloc, WORKSPACE_RECORDS)
                .map_err(|_| oracle("alloc workspace keys"))?,
            move |v: UnmanagedVec<'id, [u8; 32]>| v.free(alloc),
        );

        let mut idx = 0usize;
        while idx < WORKSPACE_RECORDS {
            let key = synth_key(workspace_seed, u64::try_from(idx).unwrap_or(0));
            workspace_keys
                .try_push(alloc, key)
                .map_err(|_| oracle("push workspace key"))?;
            match idx % 3 {
                0 => shard_a.insert(&key),
                1 => shard_b.insert(&key),
                _ => shard_c.insert(&key),
            }
            idx += 1;
        }

        // Verify monotone Bloom join-semilattice laws: commutativity, associativity, idempotence.
        let ab = LinearGuard::new(
            shard_a
                .union_in(&shard_b, alloc)
                .map_err(|_| oracle("A | B failed"))?,
            move |b| b.free(alloc),
        );
        let ba = LinearGuard::new(
            shard_b
                .union_in(&shard_a, alloc)
                .map_err(|_| oracle("B | A failed"))?,
            move |b| b.free(alloc),
        );
        if !ab.blocks_eq(&ba) {
            return Err(oracle("Bloom union failed commutativity"));
        }
        let aa = LinearGuard::new(
            shard_a
                .union_in(&shard_a, alloc)
                .map_err(|_| oracle("A | A failed"))?,
            move |b| b.free(alloc),
        );
        if !aa.blocks_eq(&shard_a) {
            return Err(oracle("Bloom union failed idempotence"));
        }
        let remote_bloom = LinearGuard::new(
            ab.union_in(&shard_c, alloc)
                .map_err(|_| oracle("(A | B) | C failed"))?,
            move |b| b.free(alloc),
        );
        let bc = LinearGuard::new(
            shard_b
                .union_in(&shard_c, alloc)
                .map_err(|_| oracle("B | C failed"))?,
            move |b| b.free(alloc),
        );
        let a_bc = LinearGuard::new(
            shard_a
                .union_in(&bc, alloc)
                .map_err(|_| oracle("A | (B | C) failed"))?,
            move |b| b.free(alloc),
        );
        if !remote_bloom.blocks_eq(&a_bc) {
            return Err(oracle("Bloom union failed associativity"));
        }

        let bloom_wire = LinearGuard::new(
            encode_bloom(&remote_bloom, alloc).map_err(|_| oracle("encode remote bloom"))?,
            move |v| v.free(alloc),
        );

        // 2. Test Bloom wire integrity + SkipBloomTrailerVerify control.
        if tamper_bloom {
            let mut bad_wire = LinearGuard::new(
                UnmanagedVec::try_from_slice_in(alloc, bloom_wire.as_slice())
                    .map_err(|_| oracle("clone bad bloom"))?,
                move |v| v.free(alloc),
            );
            let flip_off = BLOOM_HEADER_BYTES
                + usize::try_from(tape.below(65_536, "bloom_flip_off")).unwrap_or(0);
            bad_wire.as_mut_slice()[flip_off] ^= 0x01;
            let dec = match plant {
                Some(p) => decode_bloom_planted(bad_wire.as_slice(), Plant(p)),
                None => decode_bloom(bad_wire.as_slice()),
            };
            if dec.is_ok() {
                return Err(oracle("tampered Bloom have-index accepted without trailer check"));
            }
        }

        let verified_bloom = match plant {
            Some(p) => decode_bloom_planted(bloom_wire.as_slice(), Plant(p)),
            None => decode_bloom(bloom_wire.as_slice()),
        }
        .map_err(|_| oracle("valid BLZBLM01 rejected"))?;

        // 3. Prove 0% false negatives across all 10,000 workspace keys!
        for key in workspace_keys.as_slice() {
            if !verified_bloom.might_have(key) {
                return Err(oracle("Bloom false negative on cached workspace key"));
            }
        }

        // 4. Simulate 1-crate PR edit (5..=20 new keys) through BOTH RemoteCasPlanner and
        //    the pipelined overlapped RemoteCasSync state machine!
        let mut edited_keys = LinearGuard::new(
            UnmanagedVec::try_with_capacity_in(alloc, edited_count)
                .map_err(|_| oracle("alloc edited keys"))?,
            move |v: UnmanagedVec<'id, [u8; 32]>| v.free(alloc),
        );
        let mut e = 0usize;
        while e < edited_count {
            let new_key = synth_key(
                workspace_seed ^ 0xdead_beef_cafe_babe,
                u64::try_from(e).unwrap_or(0),
            );
            edited_keys
                .try_push(alloc, new_key)
                .map_err(|_| oracle("push edited key"))?;
            e += 1;
        }

        // Build needed_keys for the PR crate's closure:
        // - `pub_pull_hits` cached PublicOss keys (not local -> CDN fetch)
        // - `priv_pull_hits` cached OrgPrivate keys (not local -> 1-RTT batch fetch)
        // - `edited_count` brand-new keys (not local, not in Bloom -> 0 ms CompileLocallyNow!)
        // - plus 200 local hits (already in local store -> skipped!)
        let mut needed = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, NamespacedKey>| v.free(alloc),
        );
        let mut local_present = LinearGuard::new(
            UnmanagedVec::new(),
            move |v: UnmanagedVec<'id, [u8; 32]>| v.free(alloc),
        );

        let mut li = 0usize;
        while li < 200 {
            let k = workspace_keys.as_slice()[PUBLIC_RECORDS + 500 + li];
            local_present
                .try_push(alloc, k)
                .map_err(|_| oracle("push local"))?;
            needed
                .try_push(alloc, NamespacedKey { key: k, namespace: acme_ns })
                .map_err(|_| oracle("push local needed"))?;
            li += 1;
        }
        let mut pi = 0usize;
        while pi < pub_pull_hits {
            let k = workspace_keys.as_slice()[pi];
            needed
                .try_push(
                    alloc,
                    NamespacedKey { key: k, namespace: RecordNamespace::PublicOss },
                )
                .map_err(|_| oracle("push pub pull"))?;
            pi += 1;
        }
        let mut qi = 0usize;
        while qi < priv_pull_hits {
            let k = workspace_keys.as_slice()[PUBLIC_RECORDS + qi];
            needed
                .try_push(alloc, NamespacedKey { key: k, namespace: acme_ns })
                .map_err(|_| oracle("push priv pull"))?;
            qi += 1;
        }
        for k in edited_keys.as_slice() {
            needed
                .try_push(alloc, NamespacedKey { key: *k, namespace: acme_ns })
                .map_err(|_| oracle("push edited needed"))?;
        }

        // 4a. Verify RemoteCasPlanner::plan_pull namespace isolation & LeakPrivateKeyToPublicCdn.
        let pull_plan = LinearGuard::new(
            match plant {
                Some(p) => RemoteCasPlanner::plan_pull_planted(
                    needed.as_slice(),
                    local_present.as_slice(),
                    &verified_bloom,
                    alloc,
                    Plant(p),
                ),
                None => RemoteCasPlanner::plan_pull(
                    needed.as_slice(),
                    local_present.as_slice(),
                    &verified_bloom,
                    alloc,
                ),
            }
            .map_err(|_| oracle("plan_pull failed"))?,
            move |p| p.free(alloc),
        );

        for cdn_fetch in pull_plan.public_cdn_fetches() {
            // Every CDN key MUST belong to the requested PublicOss slice, NEVER OrgPrivate!
            let is_public_key = workspace_keys.as_slice()[..pub_pull_hits]
                .iter()
                .any(|k| k == &cdn_fetch.key);
            if !is_public_key {
                return Err(oracle("private OrgPrivate key leaked onto public CDN"));
            }
            if !cdn_fetch.url.as_str().starts_with(PUBLIC_CDN_BASE_URL) {
                return Err(oracle("PublicOss fetch did not route to public CDN"));
            }
        }
        if pull_plan.private_key_count() != priv_pull_hits {
            return Err(oracle("private batch pull missed cached OrgPrivate hits"));
        }

        // 4b. Verify RemoteCasPlanner::plan_delta_push skips all 9,980..9,995 cached records,
        //     blocks PublicOss / cross-org writes, and transfers >98% fewer bytes than tarball!
        let mut produced = LinearGuard::new(
            UnmanagedVec::try_with_capacity_in(alloc, WORKSPACE_RECORDS + edited_count + 2)
                .map_err(|_| oracle("alloc produced"))?,
            move |v: UnmanagedVec<'id, ProducedRecord>| v.free(alloc),
        );
        let mut wi = 0usize;
        while wi < WORKSPACE_RECORDS {
            let ns = if wi < PUBLIC_RECORDS {
                RecordNamespace::PublicOss
            } else {
                acme_ns
            };
            produced
                .try_push(
                    alloc,
                    ProducedRecord {
                        key: workspace_keys.as_slice()[wi],
                        namespace: ns,
                        byte_len: avg_record_bytes,
                    },
                )
                .map_err(|_| oracle("push workspace produced"))?;
            wi += 1;
        }
        for k in edited_keys.as_slice() {
            produced
                .try_push(
                    alloc,
                    ProducedRecord { key: *k, namespace: acme_ns, byte_len: avg_record_bytes },
                )
                .map_err(|_| oracle("push edited produced"))?;
        }
        // Also attempt 1 untrusted PublicOss write and 1 cross-org write!
        let stray_pub = synth_key(workspace_seed ^ 0x1234, 99);
        let stray_other = synth_key(workspace_seed ^ 0x5678, 99);
        produced
            .try_push(
                alloc,
                ProducedRecord {
                    key: stray_pub,
                    namespace: RecordNamespace::PublicOss,
                    byte_len: avg_record_bytes,
                },
            )
            .map_err(|_| oracle("push stray pub"))?;
        produced
            .try_push(
                alloc,
                ProducedRecord {
                    key: stray_other,
                    namespace: other_ns,
                    byte_len: avg_record_bytes,
                },
            )
            .map_err(|_| oracle("push stray other"))?;

        let push_plan = LinearGuard::new(
            match plant {
                Some(p) => RemoteCasPlanner::plan_delta_push_planted(
                    produced.as_slice(),
                    &verified_bloom,
                    pr_auth,
                    alloc,
                    Plant(p),
                ),
                None => RemoteCasPlanner::plan_delta_push(
                    produced.as_slice(),
                    &verified_bloom,
                    pr_auth,
                    alloc,
                ),
            }
            .map_err(|_| oracle("plan_delta_push failed"))?,
            move |p| p.free(alloc),
        );

        // Strict private/public namespace isolation on push:
        for rec in push_plan.all_records() {
            if rec.namespace != acme_ns {
                return Err(oracle("untrusted PR pushed record outside its own OrgPrivate namespace"));
            }
        }
        if push_plan.blocked_public_count() < PUBLIC_RECORDS + 1 {
            return Err(oracle("untrusted PR failed to block PublicOss writes"));
        }
        if push_plan.blocked_cross_org_count() != 1 {
            return Err(oracle("untrusted PR failed to block cross-org write"));
        }

        // Check that NO already-cached OrgPrivate record is re-pushed (catches SkipBloomDeltaFilter!).
        if push_plan.all_records().len() > edited_count {
            return Err(oracle("already-cached records were re-uploaded without Bloom delta filter"));
        }

        // 5. Verify Rule-74 fetched record trust boundary + SkipRecordDigestCheck control.
        let mut sample_payload = [0u8; 48];
        let mut bi = 0usize;
        while bi < 48 {
            sample_payload[bi] = u8::try_from((workspace_seed.wrapping_add(u64::try_from(bi).unwrap_or(0))) & 0xff).unwrap_or(0);
            bi += 1;
        }
        let sample_key = blaze_ids::b3::hash(&sample_payload);
        // Unsigned PublicOss MUST always fail.
        if verify_fetched_record(
            &sample_key,
            RecordNamespace::PublicOss,
            1024,
            &sample_payload,
            false,
        )
        .is_ok()
        {
            return Err(oracle("unsigned PublicOss record was accepted"));
        }
        if tamper_fetched {
            let mut corrupted = sample_payload;
            corrupted[0] ^= 0x80;
            let res = match plant {
                Some(p) => verify_fetched_record_planted(
                    &sample_key,
                    acme_ns,
                    1024,
                    &corrupted,
                    true,
                    Plant(p),
                ),
                None => verify_fetched_record(&sample_key, acme_ns, 1024, &corrupted, true),
            };
            if res.is_ok() {
                return Err(oracle("tampered fetched record accepted without digest check"));
            }
        }

        // 6. Drive the pipelined, overlapped RemoteCasSync state machine end-to-end and verify:
        //    - parallel boot prefetch (`PrefetchBootIndex`)
        //    - overlapped pull + immediate local compile + in-flight background push
        //    - >98% fewer bytes transferred than full-store tarball restore + save!
        let mut sync_cfg =
            RemoteCasSyncConfig::try_new(Some("acme-ci")).map_err(|_| oracle("sync cfg"))?;
        sync_cfg.flush_batch_threshold = 4; // exercise in-flight background push batches during 5..20 key PRs!
        let mut sync = LinearGuard::new(
            RemoteCasSync::start(sync_cfg, alloc).map_err(|_| oracle("start sync"))?,
            move |s| s.free(alloc),
        );

        let boot_acts = LinearGuard::new(
            sync.drain_actions(alloc).map_err(|_| oracle("drain boot"))?,
            move |v| v.free(alloc),
        );
        if boot_acts.len() != 1
            || !matches!(
                boot_acts.as_slice()[0],
                RemoteCasAction::PrefetchBootIndex { requires_oidc: true, .. }
            )
        {
            return Err(oracle("RemoteCasSync failed to emit PrefetchBootIndex at boot"));
        }

        // Receive verified boot Bloom index + PGO.
        match plant {
            Some(p) => sync.on_boot_bloom_received_planted(bloom_wire.as_slice(), 3, alloc, Plant(p)),
            None => sync.on_boot_bloom_received(bloom_wire.as_slice(), 3, alloc),
        }
        .map_err(|_| oracle("sync boot bloom"))?;
        sync.on_boot_pgo_received(8192);

        // Interleave key lookups, local compilations, and background delta pushes!
        let mut step = 0usize;
        let max_steps = pub_pull_hits.max(priv_pull_hits).max(edited_count);
        while step < max_steps {
            let now_ms = 4u64.saturating_add(u64::try_from(step).unwrap_or(0));
            if step < pub_pull_hits {
                let k = workspace_keys.as_slice()[step];
                let res = match plant {
                    Some(p) => sync.on_key_needed_planted(
                        k,
                        RecordNamespace::PublicOss,
                        false,
                        now_ms,
                        alloc,
                        Plant(p),
                    ),
                    None => sync.on_key_needed(k, RecordNamespace::PublicOss, false, now_ms, alloc),
                }
                .map_err(|_| oracle("pub on_key_needed"))?;
                if res != KeyResolution::QueuedRemoteFetch {
                    return Err(oracle("cached PublicOss key did not queue remote CDN fetch"));
                }
            }
            if step < priv_pull_hits {
                let k = workspace_keys.as_slice()[PUBLIC_RECORDS + step];
                let res = match plant {
                    Some(p) => sync.on_key_needed_planted(k, acme_ns, false, now_ms, alloc, Plant(p)),
                    None => sync.on_key_needed(k, acme_ns, false, now_ms, alloc),
                }
                .map_err(|_| oracle("priv on_key_needed"))?;
                if res != KeyResolution::QueuedRemoteFetch {
                    return Err(oracle("cached OrgPrivate key did not queue remote batch fetch"));
                }
            }
            if step < edited_count {
                let new_k = edited_keys.as_slice()[step];
                let res = sync
                    .on_key_needed(new_k, acme_ns, false, now_ms, alloc)
                    .map_err(|_| oracle("edited on_key_needed"))?;
                // 0 ms wait: guaranteed miss compiles locally immediately while remote batches run!
                if res != KeyResolution::CompileLocallyNow {
                    // Only possible on astronomically rare (~1e-7) Bloom FP at 10k keys.
                    let _ = sync.on_remote_miss();
                }
                // Local compile finishes -> immediately enqueue background delta push DURING build!
                let push_res = match plant {
                    Some(p) => sync.on_record_produced_planted(
                        ProducedRecord { key: new_k, namespace: acme_ns, byte_len: avg_record_bytes },
                        pr_auth,
                        now_ms,
                        alloc,
                        Plant(p),
                    ),
                    None => sync.on_record_produced(
                        ProducedRecord { key: new_k, namespace: acme_ns, byte_len: avg_record_bytes },
                        pr_auth,
                        now_ms,
                        alloc,
                    ),
                }
                .map_err(|_| oracle("on_record_produced"))?;
                if push_res == PushEnqueueOutcome::BlockedByAuth {
                    return Err(oracle("authorized OrgPrivate delta push was blocked"));
                }
            }
            step += 1;
        }

        // Verify in-flight actions emitted BEFORE finish_build prove overlapped pull+compile+push!
        let inflight_actions = LinearGuard::new(
            sync.drain_actions(alloc).map_err(|_| oracle("drain inflight"))?,
            move |v| v.free(alloc),
        );
        let mut saw_cdn = false;
        let mut saw_priv_batch = false;
        let mut saw_bg_push = false;
        for act in inflight_actions.as_slice() {
            match *act {
                RemoteCasAction::FetchPublicCdn { key, .. } => {
                    saw_cdn = true;
                    let is_pub = workspace_keys.as_slice()[..pub_pull_hits]
                        .iter()
                        .any(|k| k == &key);
                    if !is_pub {
                        return Err(oracle("private OrgPrivate key leaked onto public CDN"));
                    }
                }
                RemoteCasAction::FetchPrivateBatch { .. } => {
                    saw_priv_batch = true;
                }
                RemoteCasAction::PushDeltaBatch { .. } => {
                    saw_bg_push = true;
                }
                RemoteCasAction::PrefetchBootIndex { .. } => {}
            }
        }
        if !saw_cdn || !saw_priv_batch || !saw_bg_push {
            return Err(oracle("pipelined sync failed to overlap CDN, private batch, and background push"));
        }
        tape.reached("overlapped_pull_compile_push");

        sync.finish_build(alloc).map_err(|_| oracle("finish_build"))?;
        let tail_actions = LinearGuard::new(
            sync.drain_actions(alloc).map_err(|_| oracle("drain tail"))?,
            move |v| v.free(alloc),
        );
        let _ = tail_actions.len();

        // Compare total Remote CAS bytes vs full-store tarball restore + save (>98% reduction!).
        let full_store_bytes = u64::try_from(WORKSPACE_RECORDS)
            .unwrap_or(10_000)
            .saturating_mul(avg_record_bytes);
        let full_tarball_restore_and_save = full_store_bytes.saturating_mul(2);

        let pulled_bytes_est = u64::try_from(pub_pull_hits + priv_pull_hits)
            .unwrap_or(0)
            .saturating_mul(avg_record_bytes);
        let cas_total_bytes = sync
            .stats()
            .bloom_bytes_fetched
            .saturating_add(sync.stats().pgo_bytes_fetched)
            .saturating_add(pulled_bytes_est)
            .saturating_add(push_plan.delta_bytes());

        // Strictly >98% fewer bytes transferred than full-store tarball restore/save (<2% of tarball).
        if cas_total_bytes.saturating_mul(50) >= full_tarball_restore_and_save {
            return Err(oracle("streaming CAS did not achieve >98% byte reduction vs full tarball"));
        }
        if push_plan.delta_bytes().saturating_mul(50) >= full_store_bytes {
            return Err(oracle("delta push did not achieve >98% byte reduction vs full-store save"));
        }

        Ok(())
    }

    fn plant_from_tag(tag: &str) -> Option<RemoteCasPlant> {
        match tag {
            "none" => None,
            "skip-record-digest" => Some(RemoteCasPlant::SkipRecordDigestCheck),
            "leak-private-to-cdn" => Some(RemoteCasPlant::LeakPrivateKeyToPublicCdn),
            "skip-bloom-delta" => Some(RemoteCasPlant::SkipBloomDeltaFilter),
            "skip-bloom-trailer" => Some(RemoteCasPlant::SkipBloomTrailerVerify),
            _ => panic!("unknown RemoteCasPlant tag"),
        }
    }

    fn dst_tagged(tape: &Tape, tag: &'static str) -> Result<(), Broke> {
        remote_cas_dst_case(tape, plant_from_tag(tag))
    }

    /// The invariant: across 256 deterministic seeds of a 10,000-record workspace with 5..=20-key
    /// PR edits, the streaming Remote CAS core guarantees 0% Bloom false negatives, monotone
    /// join-semilattice union laws, strict PublicOss/OrgPrivate isolation, overlapped boot+pull+
    /// compile+background-push execution, >98% fewer bytes transferred than full-store tarballs,
    /// and zero leaked allocations.
    #[test]
    fn remote_cas_256_seed_workspace_streaming_and_pipelined_dst() {
        let cfg = Config::cases(256).must_reach(&[
            "tamper_fetched_record",
            "tamper_bloom_wire",
            "overlapped_pull_compile_push",
        ]);
        blaze_sim::check(cfg, |tape| remote_cas_dst_case(tape, None));
    }

    #[test]
    fn remote_cas_the_oracle_catches_skip_record_digest_check() {
        blaze_sim::control(
            Config::cases(256),
            "none",
            "skip-record-digest",
            "tampered fetched record accepted without digest check",
            dst_tagged,
        );
    }

    #[test]
    fn remote_cas_the_oracle_catches_leak_private_key_to_public_cdn() {
        blaze_sim::control(
            Config::cases(256),
            "none",
            "leak-private-to-cdn",
            "private OrgPrivate key leaked onto public CDN",
            dst_tagged,
        );
    }

    #[test]
    fn remote_cas_the_oracle_catches_skip_bloom_delta_filter() {
        blaze_sim::control(
            Config::cases(256),
            "none",
            "skip-bloom-delta",
            "already-cached records were re-uploaded without Bloom delta filter",
            dst_tagged,
        );
    }

    #[test]
    fn remote_cas_the_oracle_catches_skip_bloom_trailer_verify() {
        blaze_sim::control(
            Config::cases(256),
            "none",
            "skip-bloom-trailer",
            "tampered Bloom have-index accepted without trailer check",
            dst_tagged,
        );
    }
}
