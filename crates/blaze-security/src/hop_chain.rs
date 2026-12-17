//! Merkle-Chained Bootstrap Hop Attestation Verifier (`BZHC01`).
//!
//! Verifies Blaze's cryptographic bootstrap provenance chain from the frozen 3-way
//! Diverse Double-Compiled (Fil-C / Clang / GCC) `mblaze` genesis root (`hop_index == 0`)
//! through every deterministic stepping-stone seed (`seed_k.wasm`) and Stage 2 == Stage 3
//! native `blaze` fixpoint (`hop_index == k`):
//!
//! - **Canonical wire format (`BZHC01`)**: exact bit-for-bit match with the zero-dependency
//!   ISO C99 verifier in `tools/mblaze/src/hop_chain.{h,c}`.
//! - **Fixed 200-byte hop body**:
//!   - `0..4`: `hop_index: u32` (little-endian)
//!   - `4..8`: `reserved: [u8; 4]` (all-zero; 8-byte alignment for 32-byte hashes)
//!   - `8..40`: `prev_hop_hash: [u8; 32]` (`[0; 32]` for genesis; `hop_digest(prev)` for `k >= 1`)
//!   - `40..72`: `compiler_hash: [u8; 32]` (genesis `mblaze` manifest digest; `prev.output_seed_hash` for `k >= 1`)
//!   - `72..104`: `source_tree_hash: [u8; 32]` (exact Blaze source tree BLAKE3)
//!   - `104..136`: `output_seed_hash: [u8; 32]` (exact deterministic `seed_k.wasm` BLAKE3)
//!   - `136..168`: `stage2_eq_3_hash: [u8; 32]` (Stage 2 == Stage 3 native `blaze` fixpoint BLAKE3)
//!   - `168..200`: `version_tag: [u8; 32]` (canonical zero-padded UTF-8 release/hop label)
//! - **Domain-separated BLAKE3 hop digest**:
//!   `BLAKE3("blaze-bootstrap-hop-v1\0" || canonical_hop_body_bytes)`.
//! - **M-of-N Ed25519 quorum + RFC 6962 Transparency Log integration**:
//!   - [`verify_hop_chain`] audits the entire chain from pinned `expected_genesis_mblaze` to tip.
//!   - [`verify_latest_hop_with_tlog`] gives end users fast 1-hop verification directly against
//!     [`crate::tlog`] (`SignedTreeHead` + `InclusionProof`).

#![blaze::sans_io]

use core::fmt;

use bstd::brand::LinearGuard;
use bstd::cap::{Alloc, DropWith, Vec};

use crate::signing::{Ed25519SigningKey, ct_eq_32, ct_is_zero_32};
use crate::tlog::{
    self, InclusionProof, SignedTreeHead, SignerSignature, ThresholdError, ThresholdPolicy,
    ThresholdProof, TlogError, verify_release_in_log, verify_threshold_parts,
};

/// Magic prefix for canonical Blaze bootstrap hop chains (`BZHC01`).
pub const HOP_CHAIN_MAGIC: [u8; 6] = *b"BZHC01";
/// Current canonical `BZHC01` wire format version.
pub const HOP_CHAIN_WIRE_VERSION: u8 = 1;
/// Fixed length of the `BZHC01` container header (`magic[6] || version[1] || flags[1] || hop_count[4]`).
pub const HOP_CHAIN_HEADER_LEN: usize = 12;
/// Exact fixed size in bytes of a canonical [`BootstrapHop`] body.
pub const HOP_BODY_LEN: usize = 200;
/// Length of the per-hop signature count header (`sig_count[1] || reserved[3]`).
pub const HOP_SIG_HEADER_LEN: usize = 4;
/// Length of one serialized [`SignerSignature`] (`signer_pubkey[32] || signature[64]`).
pub const HOP_SIG_ENTRY_LEN: usize = 96;
/// Hard upper bound on hops in one serialized or verified bootstrap chain.
pub const MAX_HOP_CHAIN_LEN: usize = 4096;
/// Hard upper bound on Ed25519 signatures attached to a single hop.
pub const MAX_HOP_SIGNATURES: usize = 64;
/// Hard upper bound on serialized `BZHC01` payload bytes (16 MiB).
pub const MAX_HOP_CHAIN_BYTES: usize = 16 * 1024 * 1024;
/// Domain separator for the canonical BLAKE3 hop digest (`BLAKE3(domain || body_200)`).
pub const HOP_DIGEST_DOMAIN: &[u8] = b"blaze-bootstrap-hop-v1\0";
/// Domain separator for M-of-N Ed25519 threshold signatures over a [`BootstrapHop`] body.
pub const HOP_SIGN_DOMAIN: &[u8] = b"blaze-bootstrap-hop-sig-v1\0";

/// One deterministic bootstrap hop linking a prior compiler seed to the next Blaze build fixpoint.
#[derive(Clone, Copy, Eq, Debug)]
pub struct BootstrapHop {
    /// `0` = genesis frozen `mblaze` DDC root; `k >= 1` = stepping-stone hop `k`.
    pub hop_index: u32,
    /// `[0; 32]` for `hop_index == 0`; `hop_digest(hop_{k-1})` for `k >= 1`.
    pub prev_hop_hash: [u8; 32],
    /// For `k == 0`: 3-way Fil-C/Clang/GCC `mblaze` manifest digest;
    /// for `k >= 1`: MUST equal `hop_{k-1}.output_seed_hash`.
    pub compiler_hash: [u8; 32],
    /// Exact Blaze source tree BLAKE3 digest.
    pub source_tree_hash: [u8; 32],
    /// Exact deterministic `seed_k.wasm` BLAKE3 digest.
    pub output_seed_hash: [u8; 32],
    /// Stage 2 == Stage 3 native `blaze` fixpoint BLAKE3 digest.
    pub stage2_eq_3_hash: [u8; 32],
    /// Canonical zero-padded UTF-8 release/hop label (e.g. `"0.20261210.1"`).
    pub version_tag: [u8; 32],
}

impl PartialEq for BootstrapHop {
    fn eq(&self, other: &Self) -> bool {
        (self.hop_index == other.hop_index)
            & ct_eq_32(&self.prev_hop_hash, &other.prev_hop_hash)
            & ct_eq_32(&self.compiler_hash, &other.compiler_hash)
            & ct_eq_32(&self.source_tree_hash, &other.source_tree_hash)
            & ct_eq_32(&self.output_seed_hash, &other.output_seed_hash)
            & ct_eq_32(&self.stage2_eq_3_hash, &other.stage2_eq_3_hash)
            & ct_eq_32(&self.version_tag, &other.version_tag)
    }
}

impl BootstrapHop {
    /// Encodes a UTF-8 label (at most 32 bytes, containing no NUL bytes) into a canonical
    /// zero-padded `version_tag`.
    pub fn version_tag_from_str(label: &str) -> Result<[u8; 32], HopChainCodecError> {
        let bytes = label.as_bytes();
        if bytes.len() > 32 || bytes.contains(&0) {
            return Err(HopChainCodecError::InvalidVersionTag);
        }
        let mut out = [0u8; 32];
        out.get_mut(..bytes.len())
            .ok_or(HopChainCodecError::InvalidVersionTag)?
            .copy_from_slice(bytes);
        Ok(out)
    }

    /// Validates that `tag` uses canonical trailing zero padding (no non-zero byte after the
    /// first `0x00`) and that the non-zero prefix is valid UTF-8.
    pub fn validate_version_tag(tag: &[u8; 32]) -> Result<&str, HopChainCodecError> {
        let len = tag.iter().position(|&b| b == 0).unwrap_or(tag.len());
        if len > tag.len() {
            return Err(HopChainCodecError::InvalidVersionTag);
        }
        let (label, padding) = tag.split_at(len);
        if padding.iter().any(|&b| b != 0) {
            return Err(HopChainCodecError::InvalidVersionTag);
        }
        core::str::from_utf8(label).map_err(HopChainCodecError::VersionTagUtf8)
    }

    /// Returns the validated UTF-8 version label with trailing NUL padding stripped.
    pub fn version_str(&self) -> Result<&str, HopChainCodecError> {
        Self::validate_version_tag(&self.version_tag)
    }

    /// Serializes this hop into its exact fixed-size 200-byte canonical body.
    #[must_use]
    pub fn canonical_body(&self) -> [u8; HOP_BODY_LEN] {
        let mut out = [0u8; HOP_BODY_LEN];
        // The index and reserved zeros occupy the first eight bytes.
        let header = u64::from(self.hop_index).to_le_bytes();
        let fields = [
            &self.prev_hop_hash,
            &self.compiler_hash,
            &self.source_tree_hash,
            &self.output_seed_hash,
            &self.stage2_eq_3_hash,
            &self.version_tag,
        ];
        let bytes = header.iter().chain(fields.iter().flat_map(|field| field.iter()));
        for (slot, &byte) in out.iter_mut().zip(bytes) {
            *slot = byte;
        }
        out
    }

    /// Decodes a canonical 200-byte hop body, rejecting non-zero reserved bytes or non-canonical
    /// `version_tag` encoding.
    pub fn decode_body(bytes: &[u8; HOP_BODY_LEN]) -> Result<Self, HopChainCodecError> {
        let mut cursor = crate::Cursor::new(bytes, HopChainCodecError::Truncated);
        let hop_index = cursor.take_u32()?;
        if cursor.take_u32()? != 0 {
            return Err(HopChainCodecError::NonZeroReserved);
        }
        let prev_hop_hash = cursor.take_exact::<32>()?;
        let compiler_hash = cursor.take_exact::<32>()?;
        let source_tree_hash = cursor.take_exact::<32>()?;
        let output_seed_hash = cursor.take_exact::<32>()?;
        let stage2_eq_3_hash = cursor.take_exact::<32>()?;
        let version_tag = cursor.take_exact::<32>()?;
        let _label = Self::validate_version_tag(&version_tag)?;

        Ok(Self {
            hop_index,
            prev_hop_hash,
            compiler_hash,
            source_tree_hash,
            output_seed_hash,
            stage2_eq_3_hash,
            version_tag,
        })
    }

    /// Computes the domain-separated BLAKE3 hop digest:
    /// `BLAKE3("blaze-bootstrap-hop-v1\0" || canonical_body)`.
    #[must_use]
    pub fn hop_digest(&self) -> [u8; 32] {
        let body = self.canonical_body();
        let mut hasher = blaze_blake3::Hasher::new();
        hasher.update(HOP_DIGEST_DOMAIN);
        hasher.update(&body);
        hasher.finalize()
    }

    /// Computes the RFC 6962 transparency-log Merkle leaf hash for this hop:
    /// `tlog::hash_leaf(&self.hop_digest())`.
    #[must_use]
    pub fn tlog_leaf_hash(&self) -> [u8; 32] {
        let digest = self.hop_digest();
        tlog::hash_leaf(&digest)
    }
}

/// A [`BootstrapHop`] paired with its M-of-N Ed25519 release-quorum signatures.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct SignedBootstrapHop {
    pub hop: BootstrapHop,
    pub signatures: Vec<SignerSignature>,
}

impl fmt::Debug for SignedBootstrapHop {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SignedBootstrapHop")
            .field("hop", &self.hop)
            .field("signature_count", &self.signatures.len())
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for SignedBootstrapHop {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { hop: _, signatures } = self;
        signatures.drop_with(alloc);
    }
}

/// Ordered Merkle-chained sequence of signed bootstrap hops from genesis (`0`) to latest tip.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct BootstrapChain {
    pub hops: Vec<SignedBootstrapHop>,
}

impl fmt::Debug for BootstrapChain {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BootstrapChain")
            .field("hop_count", &self.hops.len())
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for BootstrapChain {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { hops } = self;
        hops.drop_with_alloc_elems(alloc);
    }
}

impl BootstrapChain {
    /// Verifies the full Merkle bootstrap chain against `expected_genesis_mblaze` and `policy`.
    pub fn verify(
        &self,
        expected_genesis_mblaze: [u8; 32],
        policy: &ThresholdPolicy,
    ) -> Result<[u8; 32], HopChainError> {
        verify_hop_chain(self.hops.as_slice(), expected_genesis_mblaze, policy)
    }

    /// Encodes this bootstrap chain into canonical `BZHC01` wire bytes.
    pub fn encode(&self) -> Result<Vec<u8>, HopChainCodecError>
    using alloc: Alloc<'_>
    {
        encode_hop_chain(self.hops.as_slice())
    }

    /// Decodes a canonical `BZHC01` wire buffer into a [`BootstrapChain`].
    pub fn decode(bytes: &[u8]) -> Result<Self, HopChainCodecError>
    using alloc: Alloc<'_>
    {
        decode_hop_chain(bytes)
    }
}

/// Exact typed failure from Merkle bootstrap hop-chain verification.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HopChainError {
    /// Chain contained zero hops.
    EmptyChain,
    /// Chain exceeded [`MAX_HOP_CHAIN_LEN`].
    ChainTooLong { len: usize, max: usize },
    /// Hop `version_tag` contained invalid UTF-8 or non-canonical zero padding.
    InvalidVersionTag { hop_index: u32, cause: HopChainCodecError },
    /// Genesis hop (`hops[0]`) did not have `hop_index == 0`.
    InvalidGenesisIndex { actual: u32 },
    /// Genesis hop (`hop_index == 0`) did not have all-zero `prev_hop_hash`.
    NonZeroGenesisPrevHash { actual: [u8; 32] },
    /// Non-genesis hop (`hop_index > 0`) carried an all-zero `prev_hop_hash`.
    ZeroNonGenesisPrevHash { hop_index: u32 },
    /// Genesis hop's `compiler_hash` did not match the pinned `expected_genesis_mblaze` digest.
    GenesisCompilerMismatch { expected: [u8; 32], actual: [u8; 32] },
    /// Hop index did not increment consecutively by 1 (`actual != expected`).
    NonConsecutiveHopIndex { expected: u32, actual: u32 },
    /// Hop's `prev_hop_hash` did not equal `hop_digest(prev)`.
    BrokenPrevHopHash { hop_index: u32, expected: [u8; 32], actual: [u8; 32] },
    /// Hop's `compiler_hash` did not equal `prev.output_seed_hash`.
    BrokenCompilerLink { hop_index: u32, expected: [u8; 32], actual: [u8; 32] },
    /// Hop carried more than [`MAX_HOP_SIGNATURES`] signatures.
    TooManySignatures { hop_index: u32, count: usize, max: usize },
    /// Hop is not the latest tip of the supplied transparency log (`hop_index + 1 != tree_size`).
    NotLatestHop { hop_index: u32, tree_size: u64 },
    /// M-of-N Ed25519 threshold verification failed for `hop_index`.
    ThresholdFailed { hop_index: u32, error: ThresholdError },
    /// RFC 6962 Merkle transparency-log verification failed.
    TlogFailed(TlogError),
}

impl fmt::Display for HopChainError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            HopChainError::EmptyChain => f.write_str("bootstrap hop chain must not be empty"),
            HopChainError::ChainTooLong { len, max } => {
                write!(f, "bootstrap hop chain length {len} exceeds maximum {max}")
            }
            HopChainError::InvalidVersionTag { hop_index, cause } => {
                write!(f, "hop {hop_index}: {cause}")
            }
            HopChainError::InvalidGenesisIndex { actual } => {
                write!(f, "genesis bootstrap hop must have hop_index 0, got {actual}")
            }
            HopChainError::NonZeroGenesisPrevHash { .. } => {
                f.write_str("genesis bootstrap hop must have all-zero prev_hop_hash")
            }
            HopChainError::ZeroNonGenesisPrevHash { hop_index } => {
                write!(f, "non-genesis bootstrap hop {hop_index} must not have zero prev_hop_hash")
            }
            HopChainError::GenesisCompilerMismatch { .. } => {
                f.write_str("genesis bootstrap hop compiler_hash does not match pinned mblaze root")
            }
            HopChainError::NonConsecutiveHopIndex { expected, actual } => {
                write!(f, "non-consecutive bootstrap hop_index: expected {expected}, got {actual}")
            }
            HopChainError::BrokenPrevHopHash { hop_index, .. } => {
                write!(f, "hop {hop_index} prev_hop_hash does not match previous hop digest")
            }
            HopChainError::BrokenCompilerLink { hop_index, .. } => {
                write!(f, "hop {hop_index} compiler_hash does not match previous output_seed_hash")
            }
            HopChainError::TooManySignatures { hop_index, count, max } => {
                write!(f, "hop {hop_index} has {count} signatures, exceeding maximum {max}")
            }
            HopChainError::NotLatestHop { hop_index, tree_size } => write!(
                f,
                "hop {hop_index} is not the latest transparency log tip (tree_size={tree_size})"
            ),
            HopChainError::ThresholdFailed { hop_index, error } => {
                write!(f, "hop {hop_index} failed M-of-N threshold verification: {error}")
            }
            HopChainError::TlogFailed(error) => {
                write!(f, "bootstrap hop transparency log verification failed: {error}")
            }
        }
    }
}

impl core::error::Error for HopChainError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::InvalidVersionTag { cause, .. } => Some(cause),
            Self::EmptyChain | Self::ChainTooLong { .. } | Self::InvalidGenesisIndex { .. }
            | Self::NonZeroGenesisPrevHash { .. } | Self::ZeroNonGenesisPrevHash { .. }
            | Self::GenesisCompilerMismatch { .. } | Self::NonConsecutiveHopIndex { .. }
            | Self::BrokenPrevHopHash { .. } | Self::BrokenCompilerLink { .. }
            | Self::TooManySignatures { .. } | Self::NotLatestHop { .. }
            | Self::ThresholdFailed { .. } | Self::TlogFailed(..) => None,
        }
    }
}

/// Exact typed failure from canonical `BZHC01` hop-chain encoding or decoding.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HopChainCodecError {
    /// Chain contained zero hops.
    EmptyChain,
    /// Hop count exceeded [`MAX_HOP_CHAIN_LEN`].
    TooManyHops { count: usize, max: usize },
    /// One hop carried more than [`MAX_HOP_SIGNATURES`] signatures.
    TooManySignatures { hop_index: u32, count: usize, max: usize },
    /// Serialized `BZHC01` payload exceeded [`MAX_HOP_CHAIN_BYTES`].
    PayloadTooLarge { len: usize, max: usize },
    /// Header did not start with [`HOP_CHAIN_MAGIC`] (`BZHC01`).
    InvalidMagic,
    /// Wire version byte was not [`HOP_CHAIN_WIRE_VERSION`].
    UnsupportedVersion { version: u8 },
    /// Reserved header, hop-body, or signature-framing bytes were non-zero.
    NonZeroReserved,
    /// Buffer ended before the expected record completed.
    Truncated,
    /// Extra unconsumed bytes remained after the final hop record.
    TrailingBytes { remaining: usize },
    /// The label was too long, contained NUL, or had noncanonical padding.
    InvalidVersionTag,
    /// The unpadded version label was not UTF-8.
    VersionTagUtf8(core::str::Utf8Error),
    /// The hop count did not fit the wire header.
    HopCountOverflow { count: usize, cause: core::num::TryFromIntError },
    /// A signature count did not fit the per-hop header.
    SignatureCountOverflow { hop_index: u32, count: usize, cause: core::num::TryFromIntError },
}

impl fmt::Display for HopChainCodecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            HopChainCodecError::EmptyChain => {
                f.write_str("BZHC01 hop chain must contain at least one hop")
            }
            HopChainCodecError::TooManyHops { count, max } => {
                write!(f, "BZHC01 hop count {count} exceeds maximum {max}")
            }
            HopChainCodecError::TooManySignatures { hop_index, count, max } => write!(
                f,
                "BZHC01 hop {hop_index} has {count} signatures, exceeding maximum {max}"
            ),
            HopChainCodecError::PayloadTooLarge { len, max } => {
                write!(f, "BZHC01 payload too large ({len} > {max} bytes)")
            }
            HopChainCodecError::InvalidMagic => f.write_str("invalid BZHC01 magic header"),
            HopChainCodecError::UnsupportedVersion { version } => {
                write!(f, "unsupported BZHC01 wire version {version}")
            }
            HopChainCodecError::NonZeroReserved => {
                f.write_str("non-zero reserved bytes in BZHC01 record")
            }
            HopChainCodecError::Truncated => f.write_str("truncated BZHC01 hop chain"),
            HopChainCodecError::TrailingBytes { remaining } => {
                write!(f, "{remaining} trailing bytes after BZHC01 hop chain")
            }
            HopChainCodecError::InvalidVersionTag => {
                f.write_str("invalid version_tag length or zero padding")
            }
            Self::VersionTagUtf8(cause) => write!(f, "invalid version_tag UTF-8: {cause}"),
            Self::HopCountOverflow { count, cause } => {
                write!(f, "BZHC01 hop count {count} does not fit u32: {cause}")
            }
            Self::SignatureCountOverflow { hop_index, count, cause } => write!(
                f, "BZHC01 hop {hop_index} signature count {count} does not fit u8: {cause}"
            ),
        }
    }
}

impl core::error::Error for HopChainCodecError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::VersionTagUtf8(cause) => Some(cause),
            Self::HopCountOverflow { cause, .. }
            | Self::SignatureCountOverflow { cause, .. } => Some(cause),
            Self::EmptyChain | Self::TooManyHops { .. } | Self::TooManySignatures { .. }
            | Self::PayloadTooLarge { .. } | Self::InvalidMagic | Self::UnsupportedVersion { .. }
            | Self::NonZeroReserved | Self::Truncated | Self::TrailingBytes { .. }
            | Self::InvalidVersionTag => None,
        }
    }
}

/// Signs `hop` with every key in `signing_keys` over `HOP_SIGN_DOMAIN || canonical_body`.
#[must_use]
pub fn sign_bootstrap_hop(
    hop: BootstrapHop,
    signing_keys: &[&Ed25519SigningKey],
) -> SignedBootstrapHop
using alloc: Alloc<'_>
{
    let cap = alloc;
    let body = hop.canonical_body();
    let mut signatures = LinearGuard::new(Vec::<SignerSignature>::new(), |v| v.drop_with(cap));
    for key in signing_keys {
        signatures.push(SignerSignature {
            signer_pubkey: *key.public_key(),
            signature: key.sign_parts(&[HOP_SIGN_DOMAIN, &body]),
        });
    }
    SignedBootstrapHop { hop, signatures: LinearGuard::dismiss(signatures) }
}

/// Verifies a single [`SignedBootstrapHop`]'s canonical `version_tag` and M-of-N Ed25519 quorum
/// against `policy` via [`crate::tlog::verify_threshold_parts`].
pub fn verify_signed_hop(
    signed: &SignedBootstrapHop,
    policy: &ThresholdPolicy,
) -> Result<ThresholdProof, HopChainError> {
    if let Err(cause) = signed.hop.version_str() {
        return Err(HopChainError::InvalidVersionTag { hop_index: signed.hop.hop_index, cause });
    }
    if signed.signatures.len() > MAX_HOP_SIGNATURES {
        return Err(HopChainError::TooManySignatures {
            hop_index: signed.hop.hop_index,
            count: signed.signatures.len(),
            max: MAX_HOP_SIGNATURES,
        });
    }
    let body = signed.hop.canonical_body();
    verify_threshold_parts(policy, &[HOP_SIGN_DOMAIN, &body], signed.signatures.as_slice())
        .map_err(|error| HopChainError::ThresholdFailed { hop_index: signed.hop.hop_index, error })
}

/// Verifies a full Merkle-chained sequence of signed bootstrap hops from genesis (`hop_index == 0`)
/// to tip:
///
/// - Rejects empty chains or chains longer than [`MAX_HOP_CHAIN_LEN`].
/// - Enforces genesis invariants (`hop_index == 0`, `prev_hop_hash == [0; 32]`,
///   `compiler_hash == expected_genesis_mblaze`).
/// - Enforces consecutive `hop_index == i`, cryptographic Merkle linkage
///   `prev_hop_hash == hop_digest(prev)`, compiler-seed linkage
///   `compiler_hash == prev.output_seed_hash`, canonical `version_tag`, and M-of-N Ed25519
///   quorum verification on every hop.
///
/// Returns the verified BLAKE3 hop digest of the chain tip (`hops.last()`).
pub fn verify_hop_chain(
    hops: &[SignedBootstrapHop],
    expected_genesis_mblaze: [u8; 32],
    policy: &ThresholdPolicy,
) -> Result<[u8; 32], HopChainError> {
    if hops.is_empty() {
        return Err(HopChainError::EmptyChain);
    }
    if hops.len() > MAX_HOP_CHAIN_LEN {
        return Err(HopChainError::ChainTooLong { len: hops.len(), max: MAX_HOP_CHAIN_LEN });
    }

    let mut prev_digest = [0u8; 32];
    let mut prev_output_seed = [0u8; 32];

    // The chain length check above bounds every index to less than 4096.
    for (expected_index, signed) in (0u32..).zip(hops) {
        let hop = &signed.hop;

        if let Err(cause) = hop.version_str() {
            return Err(HopChainError::InvalidVersionTag { hop_index: hop.hop_index, cause });
        }

        if expected_index == 0 {
            if hop.hop_index != 0 {
                return Err(HopChainError::InvalidGenesisIndex { actual: hop.hop_index });
            }
            if !ct_is_zero_32(&hop.prev_hop_hash) {
                return Err(HopChainError::NonZeroGenesisPrevHash { actual: hop.prev_hop_hash });
            }
            if !ct_eq_32(&hop.compiler_hash, &expected_genesis_mblaze) {
                return Err(HopChainError::GenesisCompilerMismatch {
                    expected: expected_genesis_mblaze,
                    actual: hop.compiler_hash,
                });
            }
        } else {
            if hop.hop_index != expected_index {
                return Err(HopChainError::NonConsecutiveHopIndex {
                    expected: expected_index,
                    actual: hop.hop_index,
                });
            }
            if ct_is_zero_32(&hop.prev_hop_hash) {
                return Err(HopChainError::ZeroNonGenesisPrevHash { hop_index: expected_index });
            }
            if !ct_eq_32(&hop.prev_hop_hash, &prev_digest) {
                return Err(HopChainError::BrokenPrevHopHash {
                    hop_index: expected_index,
                    expected: prev_digest,
                    actual: hop.prev_hop_hash,
                });
            }
            if !ct_eq_32(&hop.compiler_hash, &prev_output_seed) {
                return Err(HopChainError::BrokenCompilerLink {
                    hop_index: expected_index,
                    expected: prev_output_seed,
                    actual: hop.compiler_hash,
                });
            }
        }

        let _quorum_proof = verify_signed_hop(signed, policy)?;
        prev_digest = hop.hop_digest();
        prev_output_seed = hop.output_seed_hash;
    }

    Ok(prev_digest)
}

/// Fast 1-hop user verification directly against the RFC 6962 BLAKE3 Merkle transparency log
/// ([`crate::tlog`]):
///
/// 1. Validates `latest.hop`'s canonical `version_tag` and genesis vs non-genesis `prev_hop_hash`.
/// 2. Enforces that `latest.hop` is the latest tip of `sth`
///    (`u64::from(latest.hop.hop_index) + 1 == sth.tree_size`), rejecting historical hop rollbacks.
/// 3. Verifies the M-of-N Ed25519 threshold quorum signatures on `latest`.
/// 4. Verifies the M-of-N Ed25519 threshold quorum signatures on `sth` AND the RFC 6962 Merkle
///    inclusion proof committing `latest.hop.tlog_leaf_hash()` at leaf index
///    `u64::from(latest.hop.hop_index)` inside `sth.root_hash`.
///
/// Callers holding a previously verified checkpoint should also verify append-only consistency via
/// [`crate::tlog::verify_consistency`] to prevent STH replay or split-view attacks.
///
/// Returns `latest.hop.hop_digest()` upon full verification.
pub fn verify_latest_hop_with_tlog(
    latest: &SignedBootstrapHop,
    policy: &ThresholdPolicy,
    sth: &SignedTreeHead,
    inclusion: &InclusionProof,
) -> Result<[u8; 32], HopChainError> {
    if let Err(cause) = latest.hop.version_str() {
        return Err(HopChainError::InvalidVersionTag { hop_index: latest.hop.hop_index, cause });
    }
    if latest.hop.hop_index == 0 {
        if !ct_is_zero_32(&latest.hop.prev_hop_hash) {
            return Err(HopChainError::NonZeroGenesisPrevHash {
                actual: latest.hop.prev_hop_hash,
            });
        }
    } else if ct_is_zero_32(&latest.hop.prev_hop_hash) {
        return Err(HopChainError::ZeroNonGenesisPrevHash { hop_index: latest.hop.hop_index });
    }
    let expected_tree_size = u64::from(latest.hop.hop_index) + 1;
    if sth.tree_size != expected_tree_size {
        return Err(HopChainError::NotLatestHop {
            hop_index: latest.hop.hop_index,
            tree_size: sth.tree_size,
        });
    }

    let _hop_proof = verify_signed_hop(latest, policy)?;
    let digest = latest.hop.hop_digest();
    let leaf_hash = tlog::hash_leaf(&digest);
    let _tlog_proof = verify_release_in_log(
        policy,
        sth,
        &leaf_hash,
        u64::from(latest.hop.hop_index),
        inclusion,
    )
    .map_err(HopChainError::TlogFailed)?;

    Ok(digest)
}

/// Encodes `hops` into canonical `BZHC01` wire bytes matching `tools/mblaze/src/hop_chain.c`
/// bit-for-bit.
pub fn encode_hop_chain(hops: &[SignedBootstrapHop]) -> Result<Vec<u8>, HopChainCodecError>
using alloc: Alloc<'_>
{
    let cap = alloc;
    if hops.is_empty() {
        return Err(HopChainCodecError::EmptyChain);
    }
    if hops.len() > MAX_HOP_CHAIN_LEN {
        return Err(HopChainCodecError::TooManyHops { count: hops.len(), max: MAX_HOP_CHAIN_LEN });
    }

    // Validate every hop and compute exact serialized length before allocating output.
    let mut total_bytes = HOP_CHAIN_HEADER_LEN;
    for signed in hops {
        let _label = BootstrapHop::validate_version_tag(&signed.hop.version_tag)?;
        let sig_count = signed.signatures.len();
        if sig_count > MAX_HOP_SIGNATURES {
            return Err(HopChainCodecError::TooManySignatures {
                hop_index: signed.hop.hop_index,
                count: sig_count,
                max: MAX_HOP_SIGNATURES,
            });
        }
        let hop_bytes = sig_count
            .checked_mul(HOP_SIG_ENTRY_LEN)
            .and_then(|n| n.checked_add(HOP_BODY_LEN + HOP_SIG_HEADER_LEN))
            .and_then(|n| total_bytes.checked_add(n));
        match hop_bytes {
            Some(next_total) if next_total <= MAX_HOP_CHAIN_BYTES => {
                total_bytes = next_total;
            }
            Some(next_total) => {
                return Err(HopChainCodecError::PayloadTooLarge {
                    len: next_total,
                    max: MAX_HOP_CHAIN_BYTES,
                });
            }
            None => {
                return Err(HopChainCodecError::PayloadTooLarge {
                    len: usize::MAX,
                    max: MAX_HOP_CHAIN_BYTES,
                });
            }
        }
    }

    let mut out = LinearGuard::new(Vec::<u8>::with_capacity(total_bytes), |v| v.drop_with(cap));
    out.extend_from_slice(&HOP_CHAIN_MAGIC);
    out.push(HOP_CHAIN_WIRE_VERSION);
    out.push(0u8); // reserved flags
    let count_u32 = u32::try_from(hops.len()).map_err(|cause| HopChainCodecError::HopCountOverflow {
        count: hops.len(),
        cause,
    })?;
    out.extend_from_slice(&count_u32.to_le_bytes());

    for signed in hops {
        let body = signed.hop.canonical_body();
        out.extend_from_slice(&body);
        let sig_count_u8 = u8::try_from(signed.signatures.len()).map_err(|cause| {
            HopChainCodecError::SignatureCountOverflow {
                hop_index: signed.hop.hop_index,
                count: signed.signatures.len(),
                cause,
            }
        })?;
        out.push(sig_count_u8);
        out.extend_from_slice(&[0u8; 3]);
        for sig in signed.signatures.as_slice() {
            out.extend_from_slice(&sig.signer_pubkey);
            out.extend_from_slice(&sig.signature);
        }
    }

    Ok(LinearGuard::dismiss(out))
}

/// Decodes and strictly validates a canonical `BZHC01` wire buffer into a [`BootstrapChain`].
///
/// Rejects oversized inputs, invalid magic/version, non-zero reserved bytes, empty or oversized
/// chains, excessive per-hop signature counts, invalid `version_tag` UTF-8 or padding, truncated
/// payloads, and trailing bytes.
pub fn decode_hop_chain(bytes: &[u8]) -> Result<BootstrapChain, HopChainCodecError>
using alloc: Alloc<'_>
{
    let cap = alloc;
    if bytes.len() > MAX_HOP_CHAIN_BYTES {
        return Err(HopChainCodecError::PayloadTooLarge {
            len: bytes.len(),
            max: MAX_HOP_CHAIN_BYTES,
        });
    }

    let mut cur = crate::Cursor::new(bytes, HopChainCodecError::Truncated);
    let magic = cur.take_exact::<6>()?;
    if magic != HOP_CHAIN_MAGIC {
        return Err(HopChainCodecError::InvalidMagic);
    }
    let version = cur.take_u8()?;
    if version != HOP_CHAIN_WIRE_VERSION {
        return Err(HopChainCodecError::UnsupportedVersion { version });
    }
    let flags = cur.take_u8()?;
    if flags != 0 {
        return Err(HopChainCodecError::NonZeroReserved);
    }
    let hop_count = bstd::int::idx(cur.take_u32()?);
    if hop_count == 0 {
        return Err(HopChainCodecError::EmptyChain);
    }
    if hop_count > MAX_HOP_CHAIN_LEN {
        return Err(HopChainCodecError::TooManyHops { count: hop_count, max: MAX_HOP_CHAIN_LEN });
    }

    let hop_count = cur.wire.checked_reserve_count(hop_count, HOP_BODY_LEN + HOP_SIG_HEADER_LEN)
        .ok_or(HopChainCodecError::Truncated)?;

    let mut hops = LinearGuard::new(Vec::<SignedBootstrapHop>::new(), |v| {
        v.drop_with_alloc_elems(cap);
    });

    for _ in 0..hop_count {
        let body = cur.take_exact::<HOP_BODY_LEN>()?;
        let hop = BootstrapHop::decode_body(&body)?;
        let sig_count_u8 = cur.take_u8()?;
        let sig_reserved = cur.take_exact::<3>()?;
        if sig_reserved != [0u8; 3] {
            return Err(HopChainCodecError::NonZeroReserved);
        }
        let sig_count = usize::from(sig_count_u8);
        if sig_count > MAX_HOP_SIGNATURES {
            return Err(HopChainCodecError::TooManySignatures {
                hop_index: hop.hop_index,
                count: sig_count,
                max: MAX_HOP_SIGNATURES,
            });
        }
        let sig_count = cur.wire.checked_reserve_count(sig_count, HOP_SIG_ENTRY_LEN)
            .ok_or(HopChainCodecError::Truncated)?;

        let mut signatures = LinearGuard::new(Vec::<SignerSignature>::new(), |v| v.drop_with(cap));
        for _ in 0..sig_count {
            let signer_pubkey = cur.take_exact::<32>()?;
            let signature = cur.take_exact::<64>()?;
            signatures.push(SignerSignature { signer_pubkey, signature });
        }

        hops.push(SignedBootstrapHop { hop, signatures: LinearGuard::dismiss(signatures) });
    }

    if !cur.wire.is_empty() {
        return Err(HopChainCodecError::TrailingBytes { remaining: cur.wire.remaining() });
    }

    Ok(BootstrapChain { hops: LinearGuard::dismiss(hops) })
}
