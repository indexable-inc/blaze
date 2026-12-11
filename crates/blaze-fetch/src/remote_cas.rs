//! Sans-IO remote CAS adapter, namespace authorization, and BLZBAT01 batch codecs.
//!
//! Remote CAS uses Ribbon boot indexes and rateless IBLT reconciliation. The split-block
//! Bloom filter below serves peer swarm availability.

#![blaze::sans_io]
#![forbid(unsafe_code)]

use core::alloc::Allocator;
use core::cmp::Ordering;

use blaze_own::planted::{NoPlant, Planted, Plants};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, BrandedAlloc, DropWith, FixedString, Full, LinearGuard, UnmanagedVec};

use crate::delta_sync::{DEFAULT_INITIAL_IBLT_SYMBOLS, DeltaSyncAction, DeltaSyncConfig, DeltaSyncMachine};

pub use crate::delta_sync::{
    BZWC01_HEADER_BYTES, BZWC01_MAGIC, CrossWorktreeSync, DeltaKeyResolution, DeltaSyncError,
    DeltaSyncLimits, DeltaSyncStats, FunctionCodeRecordRef, FunctionDeltaUpgradePlan, IbltMessage,
    LocalStoreIndex, PeelOutcome, RatelessSketch, ReconcileStep, RecordTrust,
    RemoteReleaseManifest, RibbonFilter, VerifiedCasRecord, VerifiedRibbonFilter, WorktreeSyncHit,
    WorktreeSyncKind, WorktreeSyncPlan, decode_iblt_message, decode_ribbon, encode_iblt_message,
    plan_function_delta_upgrade,
};
pub use crate::p2p_swarm::{
    RaceAction, RaceDelivery, RaceError, RaceFetchSpec, RaceStartStatus, RaceStats,
    RaceTargetKind, RaceTransport, ReqId, SourceId, SpeculativeRaceCoordinator,
};
use blaze_text::{DebugForm, Put, Show, Writes};

// ---------------------------------------------------------------------------
// Wire & Protocol Constants
// ---------------------------------------------------------------------------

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

/// Authenticated R2 Edge Worker base URL for org-private 1-RTT batch reads and delta pushes.
pub const EDGE_WORKER_BASE_URL: &str = "https://pkg.ix.dev";

pub const RIBBON_PATH_SUFFIX: &str = "/v1/cas/ribbon";
pub const RECONCILE_PATH_SUFFIX: &str = "/v1/cas/reconcile";
pub const PUBLIC_RIBBON_URL: &str = "https://pkg.ix.dev/v1/cas/ribbon";
pub const PUBLIC_BATCH_URL: &str = "https://pkg.ix.dev/v1/cas/batch";
pub const PUBLIC_RECONCILE_URL: &str = "https://pkg.ix.dev/v1/cas/reconcile";

/// Endpoint path suffix for parallel boot prefetch of the latest `.blzpgo` profile.
pub const PGO_PROFILE_PATH_SUFFIX: &str = "/v1/pgo/latest.blzpgo";

/// Default batch-coalescing threshold in [`RemoteCasSync`] (flush once 64 keys accumulate).
pub const DEFAULT_FLUSH_BATCH_THRESHOLD: usize = 64;

/// Default coalescing timer window in milliseconds in [`RemoteCasSync`] (2 ms).
pub const DEFAULT_FLUSH_WINDOW_MS: u64 = 2;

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
/// Planted digest-check fault for the legacy record verifier.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RemoteCasPlant {
    /// Omit the constant-time BLAKE3 content digest check in [`verify_fetched_record_planted`].
    SkipRecordDigestCheck,
}

impl Plants for RemoteCasPlant {}

impl Show for RemoteCasPlant {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            RemoteCasPlant::SkipRecordDigestCheck => out.str("SkipRecordDigestCheck"),
        };
    }
}

impl DebugForm for RemoteCasPlant {
    fn debug_form(&self, out: &mut dyn Put) {
        self.show(out);
    }
}

// ---------------------------------------------------------------------------
// Typed Errors (`blaze_text::Show` + `DebugForm`)
// ---------------------------------------------------------------------------

/// Error from remote CAS wire codecs, verification or synchronization.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RemoteCasError {
    /// Explicit allocator refused a fallible reservation or push.
    AllocFailure,
    /// `BLZBAT01` frame ended before its fixed header or declared body/trailer.
    TruncatedFrame { actual: usize, expected_min: usize },
    /// Frame magic did not match `BLZBAT01`.
    BadMagic,
    /// Frame version was unsupported.
    UnsupportedVersion { found: u32, expected: u32 },
    /// Bloom block count was 0 or exceeded [`MAX_BLOOM_BLOCKS`].
    InvalidBlockCount { blocks: usize, max: usize },
    /// Two Bloom filters with different block counts cannot be merged in the same lattice.
    BloomBlockCountMismatch { left: usize, right: usize },
    /// Frame total byte length did not match its header-declared size + 32-byte BLAKE3 trailer.
    FrameLengthMismatch { declared: usize, actual: usize },
    /// Error from Ribbon, IBLT, or the delta sync state machine.
    DeltaSync(DeltaSyncError),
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
            RemoteCasError::DeltaSync(error) => error.show(out),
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
    fn debug_form(&self, out: &mut dyn Put) {
        self.show(out);
    }
}

impl From<DeltaSyncError> for RemoteCasError {
    fn from(error: DeltaSyncError) -> Self {
        match error {
            DeltaSyncError::Allocation => Self::AllocFailure,
            DeltaSyncError::InvalidOidcJwt => Self::InvalidOidcJwt,
            DeltaSyncError::FormattedTextOverflow => Self::FormattedTextOverflow,
            error => Self::DeltaSync(error),
        }
    }
}

// ---------------------------------------------------------------------------
// 1. Cache-Line-Aligned Split-Block Bloom Peer Availability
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

// ---------------------------------------------------------------------------
// 2. Namespace Isolation, OIDC Auth, URL Builders & Verify-Once Records
// ---------------------------------------------------------------------------

/// A public OSS or organization-private CAS namespace.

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
    fn debug_form(&self, out: &mut dyn Put) {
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
    /// An already formatted bearer header scoped to a single organization.
    OrgBearer { org_id: FixedOrgId, header: &'a str },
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
            PushAuth::OrgBearer { org_id, header } => {
                let _ = validate_org_id(org_id.as_str())?;
                let Some(token) = header.strip_prefix("Authorization: Bearer ") else {
                    return Err(RemoteCasError::InvalidOidcJwt);
                };
                if token.is_empty() || token.len() > MAX_OIDC_JWT_BYTES
                    || token.chars().any(|ch| ch.is_control() || ch.is_whitespace())
                {
                    return Err(RemoteCasError::InvalidOidcJwt);
                }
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
            (PushAuth::GitHubOidcOrg { .. } | PushAuth::OrgBearer { .. }, RecordNamespace::PublicOss) => false,
            (
                PushAuth::GitHubOidcOrg { org_id: auth_org, .. } | PushAuth::OrgBearer { org_id: auth_org, .. },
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

    /// Formats `Authorization: Bearer <oidc-jwt>` using `blaze_text::Put`.
    pub fn authorization_header(&self) -> Result<Option<FixedString<MAX_AUTH_HEADER_BYTES>>, RemoteCasError> {
        match *self {
            PushAuth::ReadOnly => Ok(None),
            PushAuth::OrgBearer { header, .. } => {
                self.validate()?;
                let mut out = FixedString::new();
                out.try_push_str(header).map_err(|_| RemoteCasError::FormattedTextOverflow)?;
                Ok(Some(out))
            }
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

/// Canonical public pull-batch URL.
pub fn public_batch_url() -> FixedString<MAX_URL_BYTES> {
    fixed_url(PUBLIC_BATCH_URL)
}

pub(crate) fn fixed_url(value: &str) -> FixedString<MAX_URL_BYTES> {
    let mut url = FixedString::new();
    url.str(value);
    url
}

pub fn org_private_batch_url(org_id: &str) -> Result<FixedString<MAX_URL_BYTES>, RemoteCasError> {
    org_endpoint_url(org_id, "/v1/cas/batch")
}

pub fn org_private_ribbon_url(org_id: &str) -> Result<FixedString<MAX_URL_BYTES>, RemoteCasError> {
    org_endpoint_url(org_id, RIBBON_PATH_SUFFIX)
}

pub fn org_private_reconcile_url(org_id: &str) -> Result<FixedString<MAX_URL_BYTES>, RemoteCasError> {
    org_endpoint_url(org_id, RECONCILE_PATH_SUFFIX)
}

fn org_endpoint_url(org_id: &str, path: &str) -> Result<FixedString<MAX_URL_BYTES>, RemoteCasError> {
    let clean = validate_org_id(org_id)?;
    let mut url = FixedString::new();
    url.str(EDGE_WORKER_BASE_URL).str("/orgs/").str(clean.as_str()).str(path);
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

/// Formats `Authorization: Bearer <oidc-jwt>` after validating JWT syntax.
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
impl<'a> From<VerifiedCasRecord<'a>> for VerifiedRemoteRecord<'a> {
    fn from(record: VerifiedCasRecord<'a>) -> Self {
        Self {
            key: *record.key(),
            namespace: record.namespace(),
            payload: record.payload(),
            signature_verified: record.signature_verified(),
        }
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
    /// Optional organization slug for private batch reads/pushes and org Ribbon prefetch.
    pub org_id: Option<FixedOrgId>,
    /// Coalesce pulls and pushes and flush immediately once this many items accumulate
    /// (default [`DEFAULT_FLUSH_BATCH_THRESHOLD`] = 64, bounded by `1..=MAX_BATCH_KEYS`).
    pub flush_batch_threshold: usize,
    /// Coalescing timer flush window in milliseconds (default [`DEFAULT_FLUSH_WINDOW_MS`] = 2 ms).
    pub flush_window_ms: u64,
    /// Whether to prefetch `.blzpgo` alongside the Ribbon index at boot.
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

}

/// Outcome returned by [`RemoteCasSync::on_record_produced`] for in-flight background delta push.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PushEnqueueOutcome {
    /// Already present in the remote Ribbon index or already queued this session (0 bytes uploaded).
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
    fn debug_form(&self, out: &mut dyn Put) {
        self.show(out);
    }
}

/// Network work emitted by the remote CAS state machine.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RemoteCasAction {
    PrefetchBootIndex {
        ribbon_url: FixedString<MAX_URL_BYTES>,
        pgo_url: Option<FixedString<MAX_URL_BYTES>>,
        requires_oidc: bool,
    },
    PostIbltReconcile {
        reconcile_url: FixedString<MAX_URL_BYTES>,
        frame_id: u32,
        symbol_count: u32,
        requires_oidc: bool,
    },
    FetchBatch {
        batch_id: u32,
        namespace: RecordNamespace,
        endpoint_url: FixedString<MAX_URL_BYTES>,
        key_count: u16,
        requires_oidc: bool,
    },
    PushDeltaBatch {
        batch_id: u32,
        namespace: RecordNamespace,
        endpoint_url: FixedString<MAX_URL_BYTES>,
        record_count: u16,
        total_bytes: u64,
        requires_oidc: bool,
    },
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct RemoteCasStats {
    pub sync_rtt_count: u64,
    pub sync_iblt_decoded_deltas: u64,
    pub sync_ribbon_filtered_hits: u64,
    pub sync_ribbon_filtered_misses: u64,
    pub sync_verified_records: u64,
    pub sync_rejected_untrusted: u64,
    pub sync_singleflight_coalesced: u64,
    pub sync_batch_frames_sent: u64,
    pub sync_local_worktree_hits: u64,
    pub pulled_bytes: u64,
    pub delta_pushed_bytes: u64,
    pub boot_prefetch_emitted: bool,
    pub ribbon_loaded: bool,
    pub pgo_loaded: bool,
    pub ribbon_bytes_fetched: u64,
    pub pgo_bytes_fetched: u64,
    pub already_cached_push_skipped: u64,
    pub already_cached_push_bytes_saved: u64,
}

impl RemoteCasStats {
    pub const fn total_network_bytes(&self) -> u64 {
        self.ribbon_bytes_fetched
            .saturating_add(self.pgo_bytes_fetched)
            .saturating_add(self.pulled_bytes)
            .saturating_add(self.delta_pushed_bytes)
    }
}

impl Show for RemoteCasStats {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("remote CAS: ")
            .int(self.sync_rtt_count)
            .str(" RTTs, ")
            .int(self.sync_verified_records)
            .str(" verified records, ")
            .int(self.total_network_bytes())
            .str(" bytes");
    }
}

impl DebugForm for RemoteCasStats {
    fn debug_form(&self, out: &mut dyn Put) {
        self.show(out);
    }
}

/// Remote CAS protocol adapter. DeltaSyncMachine owns all reconciliation and batch state.
#[blaze::linear]
pub struct RemoteCasSync {
    delta: DeltaSyncMachine,
    pgo_url: Option<FixedString<MAX_URL_BYTES>>,
    ribbon_bytes: Option<u64>,
    pgo_bytes: Option<u64>,
    already_cached_push_skipped: u64,
    already_cached_push_bytes_saved: u64,
}

impl RemoteCasSync {
    pub fn start(config: RemoteCasSyncConfig) -> Result<Self, RemoteCasError> using alloc: Alloc<'_> {
        let pgo_url = match config.org_id {
            Some(org_id) if config.prefetch_pgo => Some(org_private_pgo_url(org_id.as_str())?),
            _ => None,
        };
        let delta = DeltaSyncMachine::start(DeltaSyncConfig {
            org_id: config.org_id,
            limits: DeltaSyncLimits { max_record_bytes: config.max_record_bytes, ..DeltaSyncLimits::SHIPPED },
            flush_batch_threshold: config.flush_batch_threshold,
            flush_window_ms: config.flush_window_ms.max(1),
            initial_iblt_symbols: DEFAULT_INITIAL_IBLT_SYMBOLS,
            require_signed_public: true,
        })?;
        Ok(Self {
            delta, pgo_url, ribbon_bytes: None, pgo_bytes: None,
            already_cached_push_skipped: 0, already_cached_push_bytes_saved: 0,
        })
    }

    pub fn on_boot_ribbon_received(&mut self, raw_ribbon_bytes: &[u8]) -> Result<(), RemoteCasError>
    using alloc: Alloc<'_> {
        let len = u64::try_from(raw_ribbon_bytes.len()).map_err(|_| RemoteCasError::LengthOverflow)?;
        self.delta.on_ribbon_received(raw_ribbon_bytes)?;
        self.ribbon_bytes = Some(len);
        Ok(())
    }

    pub fn on_boot_ribbon_absent(&mut self) -> Result<(), RemoteCasError> using alloc: Alloc<'_> {
        self.delta.on_ribbon_absent().map_err(RemoteCasError::from)
    }

    pub fn on_boot_pgo_received(&mut self, pgo_byte_len: u64) {
        self.pgo_bytes = Some(pgo_byte_len);
    }

    pub fn begin_iblt_reconcile(
        &mut self, local_keys: &[[u8; 32]], seed: u32, initial_symbols: u32,
    ) -> Result<u32, RemoteCasError> using alloc: Alloc<'_> {
        self.delta.begin_iblt_reconcile(local_keys, seed, initial_symbols).map_err(RemoteCasError::from)
    }

    pub fn reconcile_req_bytes(&self, frame_id: u32) -> Option<&[u8]> {
        self.delta.reconcile_req_bytes(frame_id)
    }

    pub fn take_reconcile_action(&mut self, frame_id: u32) -> bool {
        self.delta.take_reconcile_action(frame_id)
    }

    pub fn on_iblt_reconcile_response(
        &mut self, resp_wire: &[u8], local_keys: &[[u8; 32]], ns: RecordNamespace, now_ms: u64,
    ) -> Result<ReconcileStep, RemoteCasError> using alloc: Alloc<'_> {
        self.delta.on_iblt_reconcile_response(resp_wire, local_keys, ns, now_ms).map_err(RemoteCasError::from)
    }

    /// Plans a function-granular `BZWC01` `CodeRecord` delta upgrade via rateless IBLT (+ optional
    /// split-block Bloom fast-reject), queues ONLY the missing changed function keys for fetch in
    /// this session, and strictly enforces `PublicOss` vs `OrgPrivate` tenant isolation.
    pub fn plan_function_delta_upgrade(
        &mut self,
        local_store_index: LocalStoreIndex<'_>,
        remote_manifest: RemoteReleaseManifest<'_>,
        now_ms: u64,
    ) -> Result<FunctionDeltaUpgradePlan, RemoteCasError> using alloc: Alloc<'_> {
        let plan = LinearGuard::new(
            plan_function_delta_upgrade(
                local_store_index,
                remote_manifest,
                DeltaSyncLimits::SHIPPED,
            )?,
            move |p: FunctionDeltaUpgradePlan| p.drop_with(alloc),
        );
        let mut keys = LinearGuard::new(
            Vec::try_with_capacity(plan.missing_functions().len())
                .map_err(|_| RemoteCasError::AllocFailure)?,
            move |v: Vec<[u8; 32]>| v.drop_with(alloc),
        );
        for missing in plan.missing_functions() {
            keys.try_push(missing.key)
                .map_err(|_| RemoteCasError::AllocFailure)?;
        }
        self.delta
            .queue_confirmed_missing_keys(remote_manifest.namespace, keys.as_slice(), now_ms)?;
        Ok(LinearGuard::dismiss(plan))
    }

    /// Launches 0-RTT speculative LAN (`IXTP01`) vs Cloudflare R2 (`BZWC01`/HTTP/3) races for
    /// every missing function `CodeRecord` in `plan`.
    pub fn race_missing_code_records(
        plan: &FunctionDeltaUpgradePlan,
        coordinator: &mut SpeculativeRaceCoordinator,
        now_us: u64,
    ) -> Result<usize, RaceError> using alloc: Alloc<'_> {
        let mut dispatched = 0usize;
        for missing in plan.missing_functions() {
            let byte_len =
                u32::try_from(missing.wire_bytes).map_err(|_| RaceError::AllocFailure)?;
            let status = coordinator.race_fetch(RaceFetchSpec {
                digest: missing.key,
                kind: RaceTargetKind::CodeRecord { namespace: missing.namespace },
                byte_offset: 0,
                byte_len,
                now_us,
            })?;
            if matches!(status, RaceStartStatus::Dispatched { .. }) {
                dispatched = dispatched.saturating_add(1);
            }
        }
        Ok(dispatched)
    }

    pub fn on_key_needed(
        &mut self, key: [u8; 32], ns: RecordNamespace, is_local_hit: bool, now_ms: u64,
    ) -> Result<DeltaKeyResolution, RemoteCasError> using alloc: Alloc<'_> {
        self.delta.on_key_needed(NamespacedKey { key, namespace: ns }, is_local_hit, now_ms)
            .map_err(RemoteCasError::from)
    }

    pub fn on_tick(&mut self, now_ms: u64) -> Result<(), RemoteCasError> using alloc: Alloc<'_> {
        self.delta.on_tick(now_ms).map_err(RemoteCasError::from)
    }

    pub fn on_remote_record_received<'a>(
        &mut self, key: &[u8; 32], ns: RecordNamespace, payload: &'a [u8],
        trust: RecordTrust, trusted_pubkeys: &[[u8; 32]],
    ) -> Result<VerifiedCasRecord<'a>, RemoteCasError> {
        self.delta.verify_fetched_item(ns, key, payload, trust, trusted_pubkeys).map_err(RemoteCasError::from)
    }

    pub fn on_remote_miss(&mut self, key: [u8; 32], ns: RecordNamespace) {
        self.delta.on_remote_miss(NamespacedKey { key, namespace: ns });
    }

    pub fn record_batch_rtt(&mut self) {
        self.delta.record_batch_rtt();
    }

    pub fn on_record_produced(
        &mut self, record: ProducedRecord, auth: PushAuth<'_>, now_ms: u64,
    ) -> Result<PushEnqueueOutcome, RemoteCasError> using alloc: Alloc<'_> {
        let outcome = self.delta.on_record_produced(record, auth, now_ms)?;
        if outcome == PushEnqueueOutcome::SkippedAlreadyCached {
            self.already_cached_push_skipped = self.already_cached_push_skipped.saturating_add(1);
            self.already_cached_push_bytes_saved =
                self.already_cached_push_bytes_saved.saturating_add(record.byte_len);
        }
        Ok(outcome)
    }

    pub fn finish_build(&mut self) -> Result<(), RemoteCasError> using alloc: Alloc<'_> {
        self.delta.finish_build().map_err(RemoteCasError::from)
    }

    pub fn drain_actions(&mut self) -> Result<Vec<RemoteCasAction>, RemoteCasError> using alloc: Alloc<'_> {
        let pending = self.delta.pending_actions();
        let mut actions = LinearGuard::new(
            Vec::try_with_capacity(pending.len()).map_err(|_| RemoteCasError::AllocFailure)?,
            move |v: Vec<RemoteCasAction>| v.drop_with(alloc),
        );
        for &action in pending {
            let action = match action {
                DeltaSyncAction::PrefetchRibbon { url, requires_oidc } =>
                    RemoteCasAction::PrefetchBootIndex { ribbon_url: url, pgo_url: self.pgo_url, requires_oidc },
                DeltaSyncAction::PostIbltReconcile { url, frame_id, symbol_count, requires_oidc } =>
                    RemoteCasAction::PostIbltReconcile { reconcile_url: url, frame_id, symbol_count, requires_oidc },
                DeltaSyncAction::FetchBatch { batch_id, namespace, endpoint_url, key_count, requires_oidc } =>
                    RemoteCasAction::FetchBatch { batch_id, namespace, endpoint_url, key_count, requires_oidc },
                DeltaSyncAction::PushDeltaBatch { batch_id, namespace, endpoint_url, record_count, total_bytes, requires_oidc } =>
                    RemoteCasAction::PushDeltaBatch { batch_id, namespace, endpoint_url, record_count, total_bytes, requires_oidc },
            };
            actions.try_push(action).map_err(|_| RemoteCasError::AllocFailure)?;
        }
        self.delta.drain_actions().drop_with(alloc);
        Ok(LinearGuard::dismiss(actions))
    }

    pub fn drain_compile_now(&mut self) -> Vec<NamespacedKey> {
        self.delta.drain_compile_now()
    }

    pub fn pull_batch_keys(&self, batch_id: u32) -> Option<&[[u8; 32]]> {
        self.delta.pull_batch_keys(batch_id)
    }

    pub fn push_batch_records(&self, batch_id: u32) -> Option<&[ProducedRecord]> {
        self.delta.push_batch_records(batch_id)
    }

    pub fn last_iblt_client_only(&self) -> &[[u8; 32]] {
        self.delta.last_iblt_client_only()
    }

    pub fn stats(&self) -> RemoteCasStats {
        let stats = self.delta.stats();
        RemoteCasStats {
            sync_rtt_count: stats.sync_rtt_count,
            sync_iblt_decoded_deltas: stats.sync_iblt_decoded_deltas,
            sync_ribbon_filtered_hits: stats.sync_ribbon_filtered_hits,
            sync_ribbon_filtered_misses: stats.sync_ribbon_filtered_misses,
            sync_verified_records: stats.sync_verified_records,
            sync_rejected_untrusted: stats.sync_rejected_untrusted,
            sync_singleflight_coalesced: stats.sync_singleflight_coalesced,
            sync_batch_frames_sent: stats.sync_batch_frames_sent,
            sync_local_worktree_hits: stats.sync_local_worktree_hits,
            pulled_bytes: stats.sync_bytes_pulled,
            delta_pushed_bytes: stats.sync_bytes_pushed,
            boot_prefetch_emitted: true,
            ribbon_loaded: self.ribbon_bytes.is_some(),
            pgo_loaded: self.pgo_bytes.is_some(),
            ribbon_bytes_fetched: self.ribbon_bytes.unwrap_or(0),
            pgo_bytes_fetched: self.pgo_bytes.unwrap_or(0),
            already_cached_push_skipped: self.already_cached_push_skipped,
            already_cached_push_bytes_saved: self.already_cached_push_bytes_saved,
        }
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for RemoteCasSync {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { delta, .. } = self;
        delta.drop_with(alloc);
    }
}

// ---------------------------------------------------------------------------
// Internal Pure Helpers (zero `unsafe`, zero `as`)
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
    use blaze_own::Erased;
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_own::with_brand;

    use super::*;

    fn must_ok<#[blaze::linear] T, E>(res: Result<T, E>, msg: &str) -> T {
        match res {
            Ok(value) => value,
            Err(_) => panic!("{msg}"),
        }
    }

    fn must_err<#[blaze::linear] T, E>(res: Result<T, E>, msg: &str) -> E {
        match res {
            Ok(_) => panic!("{msg}"),
            Err(error) => error,
        }
    }

    #[test]
    fn swarm_bloom_membership_and_union() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let alloc = BrandedAlloc::new(&counting, brand);
            let mut left = must_ok(BloomHaveIndex::try_default_64k(&alloc), "left Bloom index");
            let mut right = must_ok(BloomHaveIndex::try_default_64k(&alloc), "right Bloom index");
            assert!(left.body_bytes() == 65_536);
            for index in 0..1024u32 {
                let key = blaze_ids::b3::hash(&index.to_le_bytes());
                if index % 2 == 0 {
                    left.insert(&key);
                } else {
                    right.insert(&key);
                }
            }
            let union = must_ok(left.union_in(&right, &alloc), "Bloom union");
            must_ok(left.merge_from(&right), "in-place Bloom union");
            assert!(left.blocks_eq(&union));
            for index in 0..1024u32 {
                let key = blaze_ids::b3::hash(&index.to_le_bytes());
                assert!(left.might_have(&key));
                assert!(bloom_blocks_might_have(union.blocks(), &key));
            }
            union.free(&alloc);
            right.free(&alloc);
            left.free(&alloc);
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
    fn ribbon_batch_singleflight_across_namespaces() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let ns = must_ok(RecordNamespace::org_private("acme"), "private namespace");
            let config = must_ok(RemoteCasSyncConfig::try_new(Some("acme")), "sync config");
            let mut sync = must_ok(RemoteCasSync::start(config), "sync start");
            let actions = must_ok(sync.drain_actions(), "boot action");
            let [RemoteCasAction::PrefetchBootIndex { ribbon_url, pgo_url, requires_oidc }] = actions.as_slice()
                else { panic!("expected Ribbon prefetch") };
            assert!(ribbon_url.as_str() == "https://pkg.ix.dev/orgs/acme/v1/cas/ribbon");
            assert!(pgo_url.is_some() && *requires_oidc);
            actions.drop_with(alloc);

            let payload = b"private CAS record";
            let key = blaze_ids::b3::hash(payload);
            let other = blaze_ids::b3::hash(b"second private record");
            let public = blaze_ids::b3::hash(b"public CAS record");
            let ribbon = must_ok(RibbonFilter::from_keys(&[key, other]), "build Ribbon");
            let wire = must_ok(ribbon.encode(), "encode Ribbon");
            assert!(wire.as_slice().starts_with(b"BLZRIB01"));
            assert!(must_ok(sync.on_key_needed(key, ns, false, 0), "boot pull") == DeltaKeyResolution::QueuedRemoteFetch);
            assert!(must_ok(sync.on_key_needed(key, ns, false, 0), "coalesced pull") == DeltaKeyResolution::CoalescedInFlight);
            must_ok(sync.on_boot_ribbon_received(wire.as_slice()), "load Ribbon");
            must_ok(sync.on_key_needed(other, ns, false, 0), "second private pull");
            must_ok(sync.on_key_needed(public, RecordNamespace::PublicOss, false, 0), "public pull");
            must_ok(sync.on_tick(config.flush_window_ms), "flush batches");
            let actions = must_ok(sync.drain_actions(), "batch actions");
            assert!(actions.len() == 2);
            for action in actions.as_slice() {
                let RemoteCasAction::FetchBatch { batch_id, namespace, endpoint_url, key_count, requires_oidc } = action
                    else { panic!("expected batch fetch") };
                let keys = sync.pull_batch_keys(*batch_id).expect("posted keys");
                assert!(keys.len() == usize::from(*key_count));
                if *namespace == ns {
                    assert!(keys.len() == 2 && keys.contains(&key) && keys.contains(&other));
                    assert!(*requires_oidc && endpoint_url.as_str() == "https://pkg.ix.dev/orgs/acme/v1/cas/batch");
                } else {
                    assert!(keys == &[public]);
                    assert!(!*requires_oidc && endpoint_url.as_str() == PUBLIC_BATCH_URL);
                }
                sync.record_batch_rtt();
            }
            actions.drop_with(alloc);

            let org_id = config.org_id.expect("org configured");
            let verified = must_ok(sync.on_remote_record_received(
                &key, ns, payload, RecordTrust::OrgAuthenticatedBatch { org_id }, &[],
            ), "authenticated record");
            assert!(verified.payload() == payload);
            assert!(must_err(sync.on_remote_record_received(
                &public, RecordNamespace::PublicOss, b"public CAS record", RecordTrust::Unsigned, &[],
            ), "unsigned public refused") == RemoteCasError::DeltaSync(DeltaSyncError::UntrustedRecord));
            sync.on_remote_miss(other, ns);
            let stats = sync.stats();
            assert!(stats.ribbon_loaded && stats.sync_rtt_count == 2);
            assert!(stats.sync_batch_frames_sent == 2 && stats.sync_singleflight_coalesced == 1);
            assert!(stats.sync_verified_records == 1 && stats.sync_rejected_untrusted == 1);
            wire.drop_with(alloc);
            ribbon.free();
            sync.free();
        }
        counting.assert_empty();
    }

    #[test]
    fn iblt_reconcile_emits_canonical_request_and_batches_peeled_delta() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let mut sync = must_ok(RemoteCasSync::start(
                must_ok(RemoteCasSyncConfig::try_new(None), "public config"),
            ), "sync start");
            let local = [[1; 32]];
            let server_only = [2; 32];
            let seed = 7;
            let symbols = 64;
            let frame_id = must_ok(sync.begin_iblt_reconcile(&local, seed, symbols), "begin reconcile");
            let actions = must_ok(sync.drain_actions(), "reconcile actions");
            assert!(matches!(actions.as_slice(), [
                RemoteCasAction::PrefetchBootIndex { .. },
                RemoteCasAction::PostIbltReconcile { reconcile_url, frame_id: posted_id, symbol_count, requires_oidc: false },
            ] if reconcile_url.as_str() == PUBLIC_RECONCILE_URL && *posted_id == frame_id && *symbol_count == symbols));
            actions.drop_with(alloc);
            let req_wire = sync.reconcile_req_bytes(frame_id).expect("IBLT request");
            assert!(req_wire.starts_with(b"BLZIBL01"));
            let request = must_ok(decode_iblt_message(req_wire, DeltaSyncLimits::SHIPPED), "decode request");
            let IbltMessage::ReconcileReq(client) = &request else { panic!("expected reconcile request") };
            let server = must_ok(RatelessSketch::from_keys(&[local[0], server_only], 0, symbols, seed), "server sketch");
            let difference = must_ok(server.subtract(client), "subtract sketches");
            let response = IbltMessage::ReconcileResp { seed, outcome: must_ok(difference.peel(), "peel delta") };
            let wire = must_ok(encode_iblt_message(&response), "encode reconcile response");
            let step = must_ok(sync.on_iblt_reconcile_response(wire.as_slice(), &local, RecordNamespace::PublicOss, 0), "apply delta");
            assert!(step == (ReconcileStep::Complete { missing_on_local: 1, missing_on_remote: 0 }));
            let actions = must_ok(sync.drain_actions(), "peeled batch");
            let [RemoteCasAction::FetchBatch { batch_id, .. }] = actions.as_slice() else { panic!("expected one batch") };
            assert!(sync.pull_batch_keys(*batch_id) == Some(&[server_only][..]));
            assert!(sync.stats().sync_iblt_decoded_deltas == 1 && sync.stats().sync_rtt_count == 1);

            actions.drop_with(alloc);
            wire.drop_with(alloc);
            response.free();
            difference.free();
            server.free();
            request.free();
            sync.free();
        }
        counting.assert_empty();
    }

    #[test]
    fn remote_cas_function_delta_upgrade_wired_with_bloom_and_speculative_race() {
        let counting = Counting::new(TestHeap);
        with_brand(|brand| {
            let brand_alloc = BrandedAlloc::new(&counting, brand);
            let mut bloom = must_ok(BloomHaveIndex::try_default_64k(&brand_alloc), "bloom");

            let erased = Erased::new(&counting);
            with alloc = erased.handle() {
                let ns = must_ok(RecordNamespace::org_private("acme"), "acme ns");
                let RecordNamespace::OrgPrivate { org_id } = ns else { panic!("expected org") };
                let config = must_ok(RemoteCasSyncConfig::try_new(Some("acme")), "config");
                let mut sync = must_ok(RemoteCasSync::start(config), "sync start");
                must_ok(sync.drain_actions(), "drain boot").drop_with(alloc);
                must_ok(sync.on_boot_ribbon_absent(), "ribbon absent");

                // 500 functions (~5 MB segment); only function #42 is edited (~4 KB BZWC01 payload).
                const FN_COUNT: u32 = 500;
                const CHANGED_FN: u32 = 42;
                const CHANGED_LEN: usize = 4_096;

                let mut local_keys = must_ok(
                    Vec::try_with_capacity(usize::try_from(FN_COUNT).unwrap_or(500)),
                    "local_keys",
                );
                let mut manifest_fns = must_ok(
                    Vec::try_with_capacity(usize::try_from(FN_COUNT).unwrap_or(500)),
                    "manifest_fns",
                );
                for fn_id in 0..FN_COUNT {
                    let key = blaze_ids::b3::hash(&fn_id.to_le_bytes());
                    bloom.insert(&key);
                    must_ok(local_keys.try_push(key), "push local key");
                    if fn_id != CHANGED_FN {
                        must_ok(
                            manifest_fns.try_push(FunctionCodeRecordRef {
                                fn_id,
                                key,
                                wire_bytes: 10_000,
                                namespace: ns,
                            }),
                            "push unchanged fn",
                        );
                    }
                }

                // Construct the single canonical 4 KB BZWC01 CodeRecord for edited function #42.
                let mut bzwc01_payload = must_ok(Vec::try_with_capacity(CHANGED_LEN), "payload");
                for _ in 0..CHANGED_LEN {
                    must_ok(bzwc01_payload.try_push(0u8), "push zero");
                }
                {
                    let slice = bzwc01_payload.as_mut_slice();
                    slice[..6].copy_from_slice(&BZWC01_MAGIC);
                    slice[6..8].copy_from_slice(&1u16.to_le_bytes());
                    slice[8] = 3; // PayloadKind::Aarch64Code
                    slice[9] = 0; // Method::Raw
                    let body_len =
                        u64::try_from(CHANGED_LEN - BZWC01_HEADER_BYTES).expect("body len");
                    slice[16..24].copy_from_slice(&body_len.to_le_bytes());
                    for (i, b) in slice[BZWC01_HEADER_BYTES..].iter_mut().enumerate() {
                        *b = u8::try_from((i * 13 + 7) & 0xff).unwrap_or(0);
                    }
                    let inner = crate::delta_sync::bzwc01_payload_digest(
                        3,
                        &slice[BZWC01_HEADER_BYTES..],
                    );
                    slice[24..56].copy_from_slice(&inner);
                }
                let changed_key = blaze_ids::b3::hash(bzwc01_payload.as_slice());
                must_ok(
                    manifest_fns.try_push(FunctionCodeRecordRef {
                        fn_id: CHANGED_FN,
                        key: changed_key,
                        wire_bytes: u64::try_from(CHANGED_LEN).unwrap_or(0),
                        namespace: ns,
                    }),
                    "push changed fn",
                );

                // Plan upgrade via Bloom + rateless IBLT wired through RemoteCasSync!
                let plan = must_ok(
                    sync.plan_function_delta_upgrade(
                        LocalStoreIndex {
                            namespace: ns,
                            local_keys: local_keys.as_slice(),
                            bloom_blocks: Some(bloom.blocks()),
                        },
                        RemoteReleaseManifest {
                            namespace: ns,
                            functions: manifest_fns.as_slice(),
                            iblt_seed: 9,
                            require_signed_public: true,
                        },
                        0,
                    ),
                    "plan upgrade",
                );
                assert!(plan.reused_functions() == 499);
                assert!(plan.missing_functions().len() == 1);
                assert!(plan.missing_functions()[0].fn_id == CHANGED_FN);
                assert!(plan.delta_bytes() * 100 < plan.full_segment_bytes());

                // Flush RemoteCasSync: ONLY the single changed CodeRecord key is queued for fetch.
                must_ok(sync.on_tick(config.flush_window_ms), "flush tick");
                let cas_actions = must_ok(sync.drain_actions(), "cas actions");
                assert!(cas_actions.len() == 1);
                let [RemoteCasAction::FetchBatch { batch_id, key_count, namespace, .. }] =
                    cas_actions.as_slice()
                else {
                    panic!("expected single FetchBatch for 1 changed function");
                };
                assert!(*key_count == 1 && *namespace == ns);
                assert!(sync.pull_batch_keys(*batch_id) == Some(&[changed_key][..]));
                cas_actions.drop_with(alloc);

                // Race that single missing CodeRecord across LAN IXTP01 vs Cloudflare R2 HTTP/3!
                let mut coord = SpeculativeRaceCoordinator::new(DeltaSyncLimits::SHIPPED);
                must_ok(
                    coord.register_source(
                        SourceId(1),
                        RaceTransport::LanIxtp01UdpFec,
                        crate::p2p_swarm::PeerStats::default_lan_peer(),
                    ),
                    "reg lan",
                );
                must_ok(
                    coord.register_source(
                        SourceId(2),
                        RaceTransport::CloudflareR2Http3,
                        crate::p2p_swarm::PeerStats::default_origin_cdn(),
                    ),
                    "reg r2",
                );
                let raced = must_ok(
                    RemoteCasSync::race_missing_code_records(&plan, &mut coord, 0),
                    "race missing",
                );
                assert!(raced == 1);
                let race_acts = coord.drain_actions();
                assert!(race_acts.len() == 2);
                let mut lan_req = None;
                let mut r2_req = None;
                for act in race_acts.as_slice() {
                    if let RaceAction::DispatchFetch { source_id, req_id, .. } = *act {
                        if source_id == SourceId(1) {
                            lan_req = Some(req_id);
                        } else if source_id == SourceId(2) {
                            r2_req = Some(req_id);
                        }
                    }
                }
                let lan_req = lan_req.expect("lan leg");
                let r2_req = r2_req.expect("r2 leg");
                race_acts.drop_with(alloc);

                // LAN IXTP01 wins in 300 us -> immediately cancels R2 leg via CancelInFlight!
                let won = must_ok(
                    coord.on_payload_received(RaceDelivery {
                        source_id: SourceId(1),
                        req_id: lan_req,
                        payload: bzwc01_payload.as_slice(),
                        trust: RecordTrust::OrgAuthenticatedBatch { org_id },
                        trusted_pubkeys: &[],
                        require_signed_public: true,
                        now_us: 300,
                    }),
                    "lan win",
                );
                assert!(won);
                let win_acts = coord.drain_actions();
                assert!(win_acts.as_slice().iter().any(|a| matches!(
                    a,
                    RaceAction::CancelInFlight { source_id, req_id }
                        if *source_id == SourceId(2) && *req_id == r2_req
                )));
                assert!(coord.stats().verified_bytes_wasted_after_win == 0);
                win_acts.drop_with(alloc);

                // Plan verify_delta_payload accepts the verified BZWC01 payload and fails closed on 1-bit tamper.
                let verified = must_ok(
                    plan.verify_delta_payload(
                        &changed_key,
                        bzwc01_payload.as_slice(),
                        RecordTrust::OrgAuthenticatedBatch { org_id },
                        &[],
                    ),
                    "verify delta",
                );
                assert!(verified.payload().len() == CHANGED_LEN);
                bzwc01_payload.as_mut_slice()[100] ^= 0x01;
                assert!(matches!(
                    must_err(
                        plan.verify_delta_payload(
                            &changed_key,
                            bzwc01_payload.as_slice(),
                            RecordTrust::OrgAuthenticatedBatch { org_id },
                            &[],
                        ),
                        "1-bit tamper must fail closed",
                    ),
                    DeltaSyncError::InvalidDigest | DeltaSyncError::RecordDigestMismatch
                ));

                coord.free();
                plan.free();
                bzwc01_payload.drop_with(alloc);
                manifest_fns.drop_with(alloc);
                local_keys.drop_with(alloc);
                sync.free();
            }
            bloom.free(&brand_alloc);
        });
        counting.assert_empty();
    }
}
