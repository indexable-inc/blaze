//! Threshold M-of-N Ed25519 Release Verification & Append-Only Merkle Transparency Log.
//!
//! 1. **Threshold M-of-N Ed25519 verification (`ThresholdPolicy`, `SignerSignature`,
//!    `verify_threshold`, `verify_release_threshold`):** verifies that at least `M` distinct
//!    authorized release keys produced valid strict RFC 8032 Ed25519 signatures (via
//!    [`blaze_ed25519::VerifyingKey`]). Rejects zero or out-of-range thresholds, duplicate
//!    authorized keys, unknown signers, duplicate signer keys, and invalid or malleable signatures.
//! 2. **RFC 6962 / Go-sumdb style append-only BLAKE3 Merkle Transparency Log (`LogEntry`,
//!    `SignedTreeHead`, `InclusionProof`, `ConsistencyProof`, `verify_inclusion`,
//!    `verify_consistency`):**
//!    - Domain-separated leaf hashing (`0x00 || leaf_bytes`) and interior node hashing
//!      (`0x01 || left || right`) prevent second-preimage attacks between leaves and internal nodes.
//!    - `verify_inclusion` proves a release artifact is committed in a signed tree head.
//!    - `verify_consistency` proves a newer tree head is a strict append-only extension of an
//!      earlier tree head, catching split-view / targeted backdoor attacks.

#![blaze::sans_io]

use core::fmt;

use bstd::brand::LinearGuard;
use bstd::cap::{Alloc, DropWith, String, Vec};

use crate::signing::{Ed25519SigningKey, Refused, VerifyingKey, ct_eq_32};

/// Domain separator for Ed25519 release payload threshold signatures.
pub const RELEASE_SIGN_DOMAIN: &[u8] = b"blaze-release-sig-v1\0";
/// Domain separator for Ed25519 Signed Tree Head (STH) checkpoint signatures.
pub const TLOG_STH_SIGN_DOMAIN: &[u8] = b"blaze-tlog-sth-v1\0";
/// Domain separator for canonical `LogEntry` leaf encodings.
pub const TLOG_ENTRY_DOMAIN: &[u8] = b"blaze-tlog-entry-v1\0";
/// RFC 6962 leaf hash domain prefix byte (`0x00`).
pub const TLOG_LEAF_PREFIX: u8 = 0x00;
/// RFC 6962 interior node hash domain prefix byte (`0x01`).
pub const TLOG_NODE_PREFIX: u8 = 0x01;
/// Maximum number of sibling hashes in a valid Merkle inclusion proof (`u64` tree depth).
pub const MAX_MERKLE_PROOF_HASHES: usize = 64;
/// Maximum number of hashes in a valid RFC 6962 Merkle consistency proof (up to 64 siblings plus
/// the starting subtree hash for non-power-of-two `old_size`).
pub const MAX_CONSISTENCY_PROOF_HASHES: usize = 65;

// Lengths are public. For matching lengths, compare every record even after a mismatch.
fn eq_records<T>(a: &[T], b: &[T], equal: impl Fn(&T, &T) -> bool) -> bool {
    (a.len() == b.len())
        & a.iter().zip(b).fold(true, |same, (left, right)| same & equal(left, right))
}

/// One Ed25519 signature paired with its signer's 32-byte public key.
#[derive(Clone, Copy, Eq)]
pub struct SignerSignature {
    pub signer_pubkey: [u8; 32],
    pub signature: [u8; 64],
}

impl PartialEq for SignerSignature {
    fn eq(&self, other: &Self) -> bool {
        ct_eq_32(&self.signer_pubkey, &other.signer_pubkey)
            & bstd::secret::ct_eq_bytes(&self.signature, &other.signature)
    }
}

impl fmt::Debug for SignerSignature {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SignerSignature")
            .field("signer_pubkey", &self.signer_pubkey)
            .finish_non_exhaustive()
    }
}

/// M-of-N Ed25519 threshold signing policy requiring at least `threshold` distinct valid
/// signatures from `authorized_keys`.
#[blaze::linear]
#[derive(Eq)]
pub struct ThresholdPolicy {
    pub threshold: u8,
    pub authorized_keys: Vec<[u8; 32]>,
}

impl PartialEq for ThresholdPolicy {
    fn eq(&self, other: &Self) -> bool {
        (self.threshold == other.threshold)
            & eq_records(self.authorized_keys.as_slice(), other.authorized_keys.as_slice(), ct_eq_32)
    }
}

impl fmt::Debug for ThresholdPolicy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ThresholdPolicy")
            .field("threshold", &self.threshold)
            .field("authorized_key_count", &self.authorized_keys.len())
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for ThresholdPolicy {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { threshold: _, authorized_keys } = self;
        authorized_keys.drop_with(alloc);
    }
}

impl ThresholdPolicy {
    /// Constructs a validated M-of-N threshold policy from `authorized_keys`.
    pub fn new(threshold: u8, authorized_keys: &[[u8; 32]]) -> Result<Self, ThresholdError>
    using alloc: Alloc<'_>
    {
        validate_policy_parts(threshold, authorized_keys)?;
        let cap = alloc;
        let mut keys = LinearGuard::new(Vec::<[u8; 32]>::new(), |v| v.drop_with(cap));
        keys.extend_from_slice(authorized_keys);
        Ok(Self { threshold, authorized_keys: LinearGuard::dismiss(keys) })
    }
}

/// Sealed proof token minted exclusively when a threshold M-of-N Ed25519 signature set passes
/// full strict verification.
#[derive(Clone, Copy, Eq, Debug)]
pub struct ThresholdProof {
    threshold: u8,
    verified_signers: usize,
    message_digest: [u8; 32],
    _sealed: (),
}

impl PartialEq for ThresholdProof {
    fn eq(&self, other: &Self) -> bool {
        (self.threshold == other.threshold)
            & (self.verified_signers == other.verified_signers)
            & ct_eq_32(&self.message_digest, &other.message_digest)
    }
}

impl ThresholdProof {
    /// Configured minimum threshold `M` satisfied by this proof.
    #[inline]
    #[must_use]
    pub const fn threshold(&self) -> u8 {
        self.threshold
    }

    /// Count of distinct authorized signers verified.
    #[inline]
    #[must_use]
    pub const fn verified_signers(&self) -> usize {
        self.verified_signers
    }

    /// BLAKE3 digest over the exact message parts verified by the threshold quorum.
    #[inline]
    #[must_use]
    pub const fn message_digest(&self) -> [u8; 32] {
        self.message_digest
    }
}

/// Exact typed reason a threshold M-of-N Ed25519 check failed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ThresholdError {
    /// Policy requested `threshold == 0` (fail-closed).
    ZeroThreshold,
    /// Policy requested `threshold > authorized_keys.len()`.
    ThresholdExceedsKeyCount { threshold: u8, key_count: usize },
    /// Policy listed the same authorized public key more than once.
    DuplicateAuthorizedKey { pubkey: [u8; 32] },
    /// Presented signature used a public key not in `policy.authorized_keys`.
    UnknownSigner { signer_pubkey: [u8; 32] },
    /// Presented signatures included the same authorized signer more than once.
    DuplicateSigner { signer_pubkey: [u8; 32] },
    /// Presented signature failed strict `blaze-ed25519` key decoding or signature verification.
    InvalidSignature { signer_pubkey: [u8; 32], refused: Refused },
    /// All presented signatures were valid, but fewer than `required` distinct signers signed.
    InsufficientSignatures { required: u8, verified: usize },
}

impl fmt::Display for ThresholdError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ThresholdError::ZeroThreshold => {
                f.write_str("threshold policy must require at least 1 signature")
            }
            ThresholdError::ThresholdExceedsKeyCount { threshold, key_count } => write!(
                f,
                "threshold {threshold} exceeds authorized key count {key_count}"
            ),
            ThresholdError::DuplicateAuthorizedKey { pubkey: [p0, p1, p2, p3, ..] } => write!(
                f,
                "threshold policy contains duplicate authorized key {:02x}{:02x}{:02x}{:02x}..",
                p0, p1, p2, p3
            ),
            ThresholdError::UnknownSigner { signer_pubkey: [p0, p1, p2, p3, ..] } => write!(
                f,
                "signature from unauthorized key {:02x}{:02x}{:02x}{:02x}..",
                p0, p1, p2, p3
            ),
            ThresholdError::DuplicateSigner { signer_pubkey: [p0, p1, p2, p3, ..] } => write!(
                f,
                "duplicate signature from signer {:02x}{:02x}{:02x}{:02x}..",
                p0, p1, p2, p3
            ),
            ThresholdError::InvalidSignature {
                signer_pubkey: [p0, p1, p2, p3, ..],
                refused,
            } => write!(
                f,
                "invalid Ed25519 signature from signer {:02x}{:02x}{:02x}{:02x}..: {refused}",
                p0, p1, p2, p3
            ),
            ThresholdError::InsufficientSignatures { required, verified } => write!(
                f,
                "insufficient valid threshold signatures: verified {verified}, required {required}"
            ),
        }
    }
}

fn validate_policy_parts(threshold: u8, authorized_keys: &[[u8; 32]]) -> Result<(), ThresholdError> {
    if threshold == 0 {
        return Err(ThresholdError::ZeroThreshold);
    }
    let required = usize::from(threshold);
    if required > authorized_keys.len() {
        return Err(ThresholdError::ThresholdExceedsKeyCount {
            threshold,
            key_count: authorized_keys.len(),
        });
    }
    for (i, key) in authorized_keys.iter().enumerate() {
        if authorized_keys.iter().take(i).any(|prev| ct_eq_32(prev, key)) {
            return Err(ThresholdError::DuplicateAuthorizedKey { pubkey: *key });
        }
    }
    Ok(())
}

/// Produces a domain-separated Ed25519 release signature over `RELEASE_SIGN_DOMAIN || payload`.
#[must_use]
pub fn sign_release_payload(payload: &[u8], signing_key: &Ed25519SigningKey) -> SignerSignature {
    SignerSignature {
        signer_pubkey: *signing_key.public_key(),
        signature: signing_key.sign_parts(&[RELEASE_SIGN_DOMAIN, payload]),
    }
}

/// Verifies at least `policy.threshold` distinct valid Ed25519 signatures over `message_parts`.
///
/// Every presented signature is strictly validated (zero allocation):
/// - Unknown keys, duplicate signer keys, invalid curve points, small-order/mixed-order keys,
///   and forged/malleated signatures fail closed immediately.
pub fn verify_threshold_parts(
    policy: &ThresholdPolicy,
    message_parts: &[&[u8]],
    signatures: &[SignerSignature],
) -> Result<ThresholdProof, ThresholdError> {
    let authorized = policy.authorized_keys.as_slice();
    validate_policy_parts(policy.threshold, authorized)?;

    for (idx, sig) in signatures.iter().enumerate() {
        if !authorized.iter().any(|key| ct_eq_32(key, &sig.signer_pubkey)) {
            return Err(ThresholdError::UnknownSigner { signer_pubkey: sig.signer_pubkey });
        }
        if signatures
            .iter()
            .take(idx)
            .any(|prev| ct_eq_32(&prev.signer_pubkey, &sig.signer_pubkey))
        {
            return Err(ThresholdError::DuplicateSigner { signer_pubkey: sig.signer_pubkey });
        }
        let vk = VerifyingKey::decode(&sig.signer_pubkey).map_err(|refused| {
            ThresholdError::InvalidSignature { signer_pubkey: sig.signer_pubkey, refused }
        })?;
        vk.verify_parts(message_parts, &sig.signature).map_err(|refused| {
            ThresholdError::InvalidSignature { signer_pubkey: sig.signer_pubkey, refused }
        })?;
    }

    let verified_count = signatures.len();
    if verified_count < usize::from(policy.threshold) {
        return Err(ThresholdError::InsufficientSignatures {
            required: policy.threshold,
            verified: verified_count,
        });
    }

    let mut hasher = blaze_blake3::Hasher::new();
    for part in message_parts {
        hasher.update(part);
    }
    Ok(ThresholdProof {
        threshold: policy.threshold,
        verified_signers: verified_count,
        message_digest: hasher.finalize(),
        _sealed: (),
    })
}

/// Verifies at least `policy.threshold` distinct valid Ed25519 signatures over raw `message`.
pub fn verify_threshold(
    policy: &ThresholdPolicy,
    message: &[u8],
    signatures: &[SignerSignature],
) -> Result<ThresholdProof, ThresholdError> {
    verify_threshold_parts(policy, &[message], signatures)
}

/// Verifies at least `policy.threshold` distinct valid Ed25519 release signatures over
/// `RELEASE_SIGN_DOMAIN || payload`.
pub fn verify_release_threshold(
    policy: &ThresholdPolicy,
    payload: &[u8],
    signatures: &[SignerSignature],
) -> Result<ThresholdProof, ThresholdError> {
    verify_threshold_parts(policy, &[RELEASE_SIGN_DOMAIN, payload], signatures)
}

// ============================================================================
// RFC 6962 / Go-sumdb Style Append-Only Merkle Transparency Log (BLAKE3)
// ============================================================================

/// One release artifact entry committed into the append-only transparency log.
#[blaze::linear]
#[derive(PartialEq, Eq)]
pub struct LogEntry {
    pub artifact_name: String,
    pub version: String,
    pub target_triple: String,
    pub artifact_digest: [u8; 32],
}

impl fmt::Debug for LogEntry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LogEntry")
            .field("artifact_name", &self.artifact_name.as_str())
            .field("version", &self.version.as_str())
            .field("target_triple", &self.target_triple.as_str())
            .field("artifact_digest", &self.artifact_digest)
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for LogEntry {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { artifact_name, version, target_triple, artifact_digest: _ } = self;
        artifact_name.drop_with(alloc);
        version.drop_with(alloc);
        target_triple.drop_with(alloc);
    }
}

impl LogEntry {
    /// Computes the RFC 6962 domain-separated Merkle leaf hash (`0x00 || canonical_entry`) for
    /// this log entry with zero heap allocation. Entries exceeding the v1 field length
    /// limit use a distinct domain and 64-bit lengths to avoid ambiguous framing.
    #[must_use]
    pub fn leaf_hash(&self) -> [u8; 32] {
        let fields = [
            self.artifact_name.as_bytes(),
            self.version.as_bytes(),
            self.target_triple.as_bytes(),
        ];
        let wide = fields.iter().any(|field| u32::try_from(field.len()).is_err());
        let mut hash = crate::ProofHash { inner: blaze_blake3::Hasher::new(), wide };
        hash.inner.update(&[TLOG_LEAF_PREFIX]);
        if wide {
            hash.inner.update(b"blaze-tlog-entry-wide-v1\0");
        } else {
            hash.inner.update(TLOG_ENTRY_DOMAIN);
        }
        for field in fields {
            hash.field(field);
        }
        hash.inner.update(&self.artifact_digest);
        hash.inner.finalize()
    }
}

/// Signed checkpoint (Signed Tree Head) committing to a transparency log's size and Merkle root.
#[blaze::linear]
#[derive(Eq)]
pub struct SignedTreeHead {
    pub tree_size: u64,
    pub root_hash: [u8; 32],
    pub signatures: Vec<SignerSignature>,
}

impl PartialEq for SignedTreeHead {
    fn eq(&self, other: &Self) -> bool {
        (self.tree_size == other.tree_size)
            & ct_eq_32(&self.root_hash, &other.root_hash)
            & eq_records(self.signatures.as_slice(), other.signatures.as_slice(), PartialEq::eq)
    }
}

impl fmt::Debug for SignedTreeHead {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SignedTreeHead")
            .field("tree_size", &self.tree_size)
            .field("root_hash", &self.root_hash)
            .field("signature_count", &self.signatures.len())
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for SignedTreeHead {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { tree_size: _, root_hash: _, signatures } = self;
        signatures.drop_with(alloc);
    }
}

/// RFC 6962 Merkle audit path proving a leaf is included in a tree root.
#[blaze::linear]
#[derive(Eq)]
pub struct InclusionProof {
    pub hashes: Vec<[u8; 32]>,
}

impl PartialEq for InclusionProof {
    fn eq(&self, other: &Self) -> bool {
        eq_records(self.hashes.as_slice(), other.hashes.as_slice(), ct_eq_32)
    }
}

impl fmt::Debug for InclusionProof {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("InclusionProof").field("hashes", &self.hashes.as_slice()).finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for InclusionProof {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { hashes } = self;
        hashes.drop_with(alloc);
    }
}

/// RFC 6962 Merkle consistency proof proving a newer tree head is an append-only extension of an
/// earlier tree head.
#[blaze::linear]
#[derive(Eq)]
pub struct ConsistencyProof {
    pub hashes: Vec<[u8; 32]>,
}

impl PartialEq for ConsistencyProof {
    fn eq(&self, other: &Self) -> bool {
        eq_records(self.hashes.as_slice(), other.hashes.as_slice(), ct_eq_32)
    }
}

impl fmt::Debug for ConsistencyProof {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ConsistencyProof").field("hashes", &self.hashes.as_slice()).finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for ConsistencyProof {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { hashes } = self;
        hashes.drop_with(alloc);
    }
}

/// Exact typed failure from Merkle transparency log proof generation or verification.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TlogError {
    /// `leaf_idx >= tree_size` or `tree_size == 0`.
    LeafIndexOutOfRange { leaf_idx: u64, tree_size: u64 },
    /// Consistency check saw `old_size > new_size` (log shrank / rolled back).
    TreeShrunk { old_size: u64, new_size: u64 },
    /// Proof exceeded its inclusion or consistency limit, or had the wrong number of hashes.
    InvalidProofLength { len: usize },
    /// Recomputed Merkle root did not match the expected signed root.
    RootMismatch { expected: [u8; 32], computed: [u8; 32] },
    /// Consistency proof failed to reproduce the previously observed `old_root` (split-view!).
    OldRootMismatch { expected: [u8; 32], computed: [u8; 32] },
    /// Consistency proof failed to reproduce `new_root` (split-view or tampered extension!).
    NewRootMismatch { expected: [u8; 32], computed: [u8; 32] },
    /// Threshold signature check on a `SignedTreeHead` failed.
    Threshold(ThresholdError),
}

impl fmt::Display for TlogError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TlogError::LeafIndexOutOfRange { leaf_idx, tree_size } => write!(
                f,
                "transparency log leaf index {leaf_idx} is out of range for tree size {tree_size}"
            ),
            TlogError::TreeShrunk { old_size, new_size } => write!(
                f,
                "transparency log tree shrank from {old_size} to {new_size} (append-only violation)"
            ),
            TlogError::InvalidProofLength { len } => {
                write!(f, "invalid Merkle proof length ({len} hashes)")
            }
            TlogError::RootMismatch { .. } => {
                f.write_str("Merkle inclusion root mismatch")
            }
            TlogError::OldRootMismatch { .. } => {
                f.write_str("Merkle consistency old root mismatch (possible split-view attack)")
            }
            TlogError::NewRootMismatch { .. } => {
                f.write_str("Merkle consistency new root mismatch (possible split-view attack)")
            }
            TlogError::Threshold(err) => write!(f, "signed tree head threshold error: {err}"),
        }
    }
}

/// Computes the canonical RFC 6962 empty-tree Merkle root (`BLAKE3("")`).
#[inline]
#[must_use]
pub fn hash_empty_tree() -> [u8; 32] {
    blaze_blake3::hash(b"")
}

/// Computes the RFC 6962 domain-separated leaf hash (`BLAKE3(0x00 || leaf_bytes)`).
#[must_use]
pub fn hash_leaf(leaf_bytes: &[u8]) -> [u8; 32] {
    let mut hasher = blaze_blake3::Hasher::new();
    hasher.update(&[TLOG_LEAF_PREFIX]);
    hasher.update(leaf_bytes);
    hasher.finalize()
}

/// Computes the RFC 6962 domain-separated interior node hash (`BLAKE3(0x01 || left || right)`).
#[must_use]
pub fn hash_children(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut hasher = blaze_blake3::Hasher::new();
    hasher.update(&[TLOG_NODE_PREFIX]);
    hasher.update(left);
    hasher.update(right);
    hasher.finalize()
}

/// Largest power of two strictly less than `n` (requires `n >= 2`).
#[inline]
const fn largest_power_of_two_less_than(n: usize) -> usize {
    let shift = usize::BITS - 1 - (n - 1).leading_zeros();
    1usize << shift
}

/// Computes the RFC 6962 Merkle Tree Head (MTH) over `leaf_hashes` iteratively with zero heap
/// allocation and zero recursion.
#[must_use]
pub fn compute_merkle_root(leaf_hashes: &[[u8; 32]]) -> [u8; 32] {
    // One peak per set bit of the number of leaves processed. Each occupied
    // slot carries a complete left subtree into the next level. A slice of
    // 32-byte leaves cannot fill all 64 levels on any supported target.
    let mut peaks: [Option<[u8; 32]>; MAX_MERKLE_PROOF_HASHES] = [None; MAX_MERKLE_PROOF_HASHES];
    for &leaf in leaf_hashes {
        let mut node = leaf;
        for peak in &mut peaks {
            match peak.take() {
                Some(left) => node = hash_children(&left, &node),
                None => {
                    *peak = Some(node);
                    break;
                }
            }
        }
    }

    // The smallest peak is the rightmost subtree.
    let mut root = None;
    for left in peaks.iter().flatten() {
        root = Some(match root {
            Some(right) => hash_children(left, &right),
            None => *left,
        });
    }
    root.unwrap_or_else(hash_empty_tree)
}

/// Generates an RFC 6962 Merkle [`InclusionProof`] for `leaf_idx` in `leaf_hashes` iteratively
/// (zero recursion).
pub fn build_inclusion_proof(
    leaf_hashes: &[[u8; 32]],
    leaf_idx: usize,
) -> Result<InclusionProof, TlogError>
using alloc: Alloc<'_>
{
    let n = leaf_hashes.len();
    if n == 0 || leaf_idx >= n {
        return Err(TlogError::LeafIndexOutOfRange {
            leaf_idx: u64::try_from(leaf_idx).unwrap_or(u64::MAX),
            tree_size: u64::try_from(n).unwrap_or(u64::MAX),
        });
    }

    let cap = alloc;
    let mut hashes = LinearGuard::new(Vec::<[u8; 32]>::new(), |v| v.drop_with(cap));
    let mut subtree = leaf_hashes;
    let mut index = leaf_idx;
    while subtree.len() > 1 {
        let k = largest_power_of_two_less_than(subtree.len());
        if k == 0 || k >= subtree.len() {
            return Err(TlogError::InvalidProofLength { len: hashes.len() });
        }
        let (left, right) = subtree.split_at(k);
        if index < k {
            hashes.push(compute_merkle_root(right));
            subtree = left;
        } else {
            hashes.push(compute_merkle_root(left));
            subtree = right;
            index -= k;
        }
    }

    hashes.as_mut_slice().reverse();
    Ok(InclusionProof { hashes: LinearGuard::dismiss(hashes) })
}

/// Generates an RFC 6962 Merkle [`ConsistencyProof`] proving that `leaf_hashes[..old_size]` is an
/// exact append-only prefix of `leaf_hashes` iteratively (zero recursion).
pub fn build_consistency_proof(
    leaf_hashes: &[[u8; 32]],
    old_size: usize,
) -> Result<ConsistencyProof, TlogError>
using alloc: Alloc<'_>
{
    let new_size = leaf_hashes.len();
    if old_size > new_size {
        return Err(TlogError::TreeShrunk {
            old_size: u64::try_from(old_size).unwrap_or(u64::MAX),
            new_size: u64::try_from(new_size).unwrap_or(u64::MAX),
        });
    }
    if old_size == 0 || old_size == new_size {
        return Ok(ConsistencyProof { hashes: Vec::new() });
    }

    let cap = alloc;
    let mut hashes = LinearGuard::new(Vec::<[u8; 32]>::new(), |v| v.drop_with(cap));
    let mut subtree = leaf_hashes;
    let mut m = old_size;
    let mut start_from_old_root = true;

    while m < subtree.len() {
        let k = largest_power_of_two_less_than(subtree.len());
        if k == 0 || k >= subtree.len() {
            return Err(TlogError::InvalidProofLength { len: hashes.len() });
        }
        let (left, right) = subtree.split_at(k);
        if m <= k {
            hashes.push(compute_merkle_root(right));
            subtree = left;
        } else {
            hashes.push(compute_merkle_root(left));
            subtree = right;
            m -= k;
            start_from_old_root = false;
        }
    }

    if !start_from_old_root {
        hashes.push(compute_merkle_root(subtree));
    }

    hashes.as_mut_slice().reverse();
    Ok(ConsistencyProof { hashes: LinearGuard::dismiss(hashes) })
}

/// Verifies an RFC 6962 / RFC 9162 Merkle inclusion proof (zero allocation).
///
/// Proves that `entry_hash` (a domain-separated leaf hash computed by [`LogEntry::leaf_hash`] or
/// [`hash_leaf`]) sits at index `leaf_idx` in the transparency log of size `tree_size` whose
/// Merkle Tree Head is `root`.
pub fn verify_inclusion(
    entry_hash: &[u8; 32],
    leaf_idx: u64,
    tree_size: u64,
    root: &[u8; 32],
    proof: &InclusionProof,
) -> Result<(), TlogError> {
    if tree_size == 0 || leaf_idx >= tree_size {
        return Err(TlogError::LeafIndexOutOfRange { leaf_idx, tree_size });
    }
    let hashes = proof.hashes.as_slice();
    if hashes.len() > MAX_MERKLE_PROOF_HASHES {
        return Err(TlogError::InvalidProofLength { len: hashes.len() });
    }

    let mut fn_idx = leaf_idx;
    let mut sn = tree_size - 1;
    let mut r = *entry_hash;

    for p in hashes {
        if sn == 0 {
            return Err(TlogError::InvalidProofLength { len: hashes.len() });
        }
        if (fn_idx & 1) == 1 || fn_idx == sn {
            r = hash_children(p, &r);
            while (fn_idx & 1) == 0 && fn_idx != 0 {
                fn_idx >>= 1;
                sn >>= 1;
            }
        } else {
            r = hash_children(&r, p);
        }
        fn_idx >>= 1;
        sn >>= 1;
    }

    if sn != 0 {
        return Err(TlogError::InvalidProofLength { len: hashes.len() });
    }
    if !ct_eq_32(&r, root) {
        return Err(TlogError::RootMismatch { expected: *root, computed: r });
    }
    Ok(())
}

/// Verifies an RFC 6962 / RFC 9162 Merkle consistency proof (zero allocation).
///
/// Proves that the log of size `new_size` with root `new_root` is a strict append-only extension
/// of the log of size `old_size` with root `old_root`. Detects tree rollbacks, modified historical
/// entries, and split-view attacks.
pub fn verify_consistency(
    old_size: u64,
    new_size: u64,
    old_root: &[u8; 32],
    new_root: &[u8; 32],
    proof: &ConsistencyProof,
) -> Result<(), TlogError> {
    if old_size > new_size {
        return Err(TlogError::TreeShrunk { old_size, new_size });
    }
    let hashes = proof.hashes.as_slice();
    if hashes.len() > MAX_CONSISTENCY_PROOF_HASHES {
        return Err(TlogError::InvalidProofLength { len: hashes.len() });
    }

    if old_size == 0 {
        let empty = hash_empty_tree();
        if !ct_eq_32(old_root, &empty) {
            return Err(TlogError::OldRootMismatch { expected: empty, computed: *old_root });
        }
        if !hashes.is_empty() {
            return Err(TlogError::InvalidProofLength { len: hashes.len() });
        }
        if new_size == 0 && !ct_eq_32(new_root, &empty) {
            return Err(TlogError::NewRootMismatch { expected: empty, computed: *new_root });
        }
        return Ok(());
    }

    if old_size == new_size {
        if !hashes.is_empty() {
            return Err(TlogError::InvalidProofLength { len: hashes.len() });
        }
        if !ct_eq_32(old_root, new_root) {
            return Err(TlogError::NewRootMismatch { expected: *old_root, computed: *new_root });
        }
        return Ok(());
    }

    let (first, tail) = hashes.split_first().ok_or(TlogError::InvalidProofLength { len: 0 })?;

    let mut fn_idx = old_size - 1;
    let mut sn = new_size - 1;
    while (fn_idx & 1) == 1 {
        fn_idx >>= 1;
        sn >>= 1;
    }

    let (mut fr, mut sr, rest) = if old_size.is_power_of_two() {
        (*old_root, *old_root, hashes)
    } else {
        (*first, *first, tail)
    };

    for c in rest {
        if sn == 0 {
            return Err(TlogError::InvalidProofLength { len: hashes.len() });
        }
        if (fn_idx & 1) == 1 || fn_idx == sn {
            fr = hash_children(c, &fr);
            sr = hash_children(c, &sr);
            while (fn_idx & 1) == 0 && fn_idx != 0 {
                fn_idx >>= 1;
                sn >>= 1;
            }
        } else {
            sr = hash_children(&sr, c);
        }
        fn_idx >>= 1;
        sn >>= 1;
    }

    if sn != 0 {
        return Err(TlogError::InvalidProofLength { len: hashes.len() });
    }
    if !ct_eq_32(&fr, old_root) {
        return Err(TlogError::OldRootMismatch { expected: *old_root, computed: fr });
    }
    if !ct_eq_32(&sr, new_root) {
        return Err(TlogError::NewRootMismatch { expected: *new_root, computed: sr });
    }
    Ok(())
}

/// Signs a transparency log tree head `(tree_size, root_hash)` with every key in `signing_keys`
/// over `TLOG_STH_SIGN_DOMAIN || tree_size.to_le_bytes() || root_hash`.
#[must_use]
pub fn sign_tree_head(
    tree_size: u64,
    root_hash: [u8; 32],
    signing_keys: &[&Ed25519SigningKey],
) -> SignedTreeHead
using alloc: Alloc<'_>
{
    let cap = alloc;
    let size_bytes = tree_size.to_le_bytes();
    let mut signatures = LinearGuard::new(Vec::<SignerSignature>::new(), |v| v.drop_with(cap));
    for key in signing_keys {
        signatures.push(SignerSignature {
            signer_pubkey: *key.public_key(),
            signature: key.sign_parts(&[TLOG_STH_SIGN_DOMAIN, &size_bytes, &root_hash]),
        });
    }
    SignedTreeHead { tree_size, root_hash, signatures: LinearGuard::dismiss(signatures) }
}

/// Verifies that a [`SignedTreeHead`] carries at least `policy.threshold` distinct valid Ed25519
/// signatures from `policy.authorized_keys`, and that a size-0 tree head commits strictly to
/// [`hash_empty_tree`].
pub fn verify_signed_tree_head(
    policy: &ThresholdPolicy,
    sth: &SignedTreeHead,
) -> Result<ThresholdProof, TlogError> {
    if sth.tree_size == 0 {
        let empty = hash_empty_tree();
        if !ct_eq_32(&sth.root_hash, &empty) {
            return Err(TlogError::RootMismatch { expected: empty, computed: sth.root_hash });
        }
    }
    let size_bytes = sth.tree_size.to_le_bytes();
    verify_threshold_parts(
        policy,
        &[TLOG_STH_SIGN_DOMAIN, &size_bytes, &sth.root_hash],
        sth.signatures.as_slice(),
    )
    .map_err(TlogError::Threshold)
}

/// End-to-end release verification against a single checkpoint: verifies both the M-of-N threshold
/// Ed25519 signatures on `sth` AND the RFC 6962 Merkle inclusion proof of `entry_hash` at
/// `leaf_idx`.
///
/// Callers holding a previously verified checkpoint should prefer [`verify_release_in_log_after`]
/// to also prove append-only consistency against split-view attacks.
pub fn verify_release_in_log(
    policy: &ThresholdPolicy,
    sth: &SignedTreeHead,
    entry_hash: &[u8; 32],
    leaf_idx: u64,
    proof: &InclusionProof,
) -> Result<ThresholdProof, TlogError> {
    let threshold_proof = verify_signed_tree_head(policy, sth)?;
    verify_inclusion(entry_hash, leaf_idx, sth.tree_size, &sth.root_hash, proof)?;
    Ok(threshold_proof)
}

/// Full stateful transparency-log release verification:
/// 1. Verifies M-of-N threshold Ed25519 signatures on `new_sth`,
/// 2. Verifies RFC 6962 append-only consistency from the caller's previously trusted
///    `(trusted_old_size, trusted_old_root)` to `new_sth`, and
/// 3. Verifies RFC 6962 Merkle inclusion of `entry_hash` at `leaf_idx` inside `new_sth`.
pub fn verify_release_in_log_after(
    policy: &ThresholdPolicy,
    trusted_old_size: u64,
    trusted_old_root: &[u8; 32],
    new_sth: &SignedTreeHead,
    consistency_proof: &ConsistencyProof,
    entry_hash: &[u8; 32],
    leaf_idx: u64,
    inclusion_proof: &InclusionProof,
) -> Result<ThresholdProof, TlogError> {
    let threshold_proof = verify_signed_tree_head(policy, new_sth)?;
    verify_consistency(
        trusted_old_size,
        new_sth.tree_size,
        trusted_old_root,
        &new_sth.root_hash,
        consistency_proof,
    )?;
    verify_inclusion(entry_hash, leaf_idx, new_sth.tree_size, &new_sth.root_hash, inclusion_proof)?;
    Ok(threshold_proof)
}
