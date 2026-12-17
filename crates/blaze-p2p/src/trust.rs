//! Cryptographic trust boundary for P2P LAN/team artifact exchange.
//!
//! Every fetched `CodeRecord` MUST carry a [`SignedRecordStatement`] verified against an explicit
//! [`TrustedNamespacePolicy`] before a caller can obtain [`VerifiedArtifactBytes`]:
//! 1. Namespace exact match (`statement.namespace == policy.namespace`) — blocks cross-namespace
//!    record smuggling.
//! 2. Requested digest match (`statement.record_digest == expected_digest`) — blocks substituting
//!    a valid statement for a different artifact.
//! 3. Strict byte ceiling (`statement.byte_len <= policy.max_record_bytes`).
//! 4. Publisher authorization (`statement.publisher_key` in `policy`'s pre-validated
//!    `blaze_ed25519::VerifyingKey` allowlist).
//! 5. Strict RFC 8032 cofactorless Ed25519 verification via `blaze-ed25519` over the canonical
//!    domain-separated statement preimage.
//! 6. Exact byte length match (`raw_bytes.len() == statement.byte_len`).
//! 7. Exact `blaze-blake3` content digest match (`blaze_blake3::hash(raw_bytes) == expected_digest`).
//!
//! Unverified, unsigned, over-limit, cross-namespace, forged, or digest-mismatched bytes are
//! refused loudly and never returned.

#![blaze::sans_io]

use core::fmt;

use blaze_ed25519::{Refused, VerifyingKey};

/// Maximum UTF-8 namespace length in bytes.
pub const MAX_NAMESPACE_LEN: usize = 128;

/// Maximum number of authorized publisher Ed25519 keys per namespace policy.
pub const MAX_TRUSTED_PUBLISHERS: usize = 16;

/// Domain separator prefixed to every `SignedRecordStatement` signing preimage.
pub const RECORD_STATEMENT_DOMAIN: &[u8] = b"blaze-p2p-record-stmt-v1\0";

/// Domain separator used to hash a namespace into its 32-byte wire identifier.
const NAMESPACE_HASH_DOMAIN: &[u8] = b"blaze-p2p-ns-v1\0";

/// Maximum encoded length of the canonical Ed25519 signing preimage:
/// `25 (domain) + 2 (ns_len) + 128 (ns) + 32 (digest) + 8 (byte_len) + 32 (pubkey) = 227`.
pub const MAX_STATEMENT_SIGNING_BYTES: usize =
    RECORD_STATEMENT_DOMAIN.len() + 2 + MAX_NAMESPACE_LEN + 32 + 8 + 32;

/// Typed errors returned when constructing trust policies or refusing untrusted artifacts.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TrustError {
    /// Namespace was not a bounded, canonical slash-separated UTF-8 name.
    InvalidNamespace,
    /// Policy `max_record_bytes` must be at least 1 byte.
    ZeroMaxRecordBytes,
    /// Policy publisher list was empty or exceeded [`MAX_TRUSTED_PUBLISHERS`].
    InvalidPublisherSet,
    /// Policy listed the same publisher public key more than once.
    DuplicatePublisherKey,
    /// A policy publisher key failed strict `blaze-ed25519` decoding (small/mixed order or
    /// non-canonical encoding).
    InvalidPublisherKey(Refused),
    /// Statement namespace did not match the policy's namespace.
    NamespaceMismatch,
    /// Statement `record_digest` did not match the requested `CodeRecord` digest.
    StatementDigestMismatch,
    /// Statement declared `byte_len` exceeding the policy's `max_record_bytes` ceiling.
    ExceedsMaxRecordBytes { declared: u64, max: u64 },
    /// Statement publisher key is not in the policy's authorized publisher allowlist.
    UntrustedPublisher,
    /// Statement Ed25519 signature failed strict `blaze-ed25519` verification.
    InvalidSignature(Refused),
    /// Received raw payload length did not equal the signed statement's `byte_len`.
    ByteLenMismatch { declared: u64, actual: usize },
    /// BLAKE3 digest of received payload bytes did not match the requested/signed digest.
    ContentDigestMismatch { expected: [u8; 32], actual: [u8; 32] },
}

impl fmt::Display for TrustError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TrustError::InvalidNamespace => write!(
                f,
                "blaze-p2p::trust: expected a canonical relative UTF-8 namespace of at most {MAX_NAMESPACE_LEN} bytes"
            ),
            TrustError::ZeroMaxRecordBytes => {
                f.write_str("blaze-p2p::trust: policy max_record_bytes must be non-zero")
            }
            TrustError::InvalidPublisherSet => write!(
                f,
                "blaze-p2p::trust: policy must declare 1..={MAX_TRUSTED_PUBLISHERS} publisher keys"
            ),
            TrustError::DuplicatePublisherKey => {
                f.write_str("blaze-p2p::trust: duplicate publisher key in namespace policy")
            }
            TrustError::InvalidPublisherKey(why) => {
                write!(f, "blaze-p2p::trust: invalid policy publisher key: {why}")
            }
            TrustError::NamespaceMismatch => {
                f.write_str("blaze-p2p::trust: cross-namespace record statement refused")
            }
            TrustError::StatementDigestMismatch => {
                f.write_str("blaze-p2p::trust: statement record_digest does not match requested digest")
            }
            TrustError::ExceedsMaxRecordBytes { declared, max } => write!(
                f,
                "blaze-p2p::trust: declared record size {declared} exceeds policy ceiling {max}"
            ),
            TrustError::UntrustedPublisher => {
                f.write_str("blaze-p2p::trust: statement publisher key is not authorized for namespace")
            }
            TrustError::InvalidSignature(why) => {
                write!(f, "blaze-p2p::trust: Ed25519 signature verification failed: {why}")
            }
            TrustError::ByteLenMismatch { declared, actual } => write!(
                f,
                "blaze-p2p::trust: payload length {actual} does not match signed byte_len {declared}"
            ),
            TrustError::ContentDigestMismatch { .. } => {
                f.write_str("blaze-p2p::trust: BLAKE3 content digest mismatch (tampered payload)")
            }
        }
    }
}

impl core::error::Error for TrustError {}

/// Computes the domain-separated 32-byte BLAKE3 identifier of a namespace string.
#[must_use]
pub fn namespace_hash(namespace: &[u8]) -> [u8; 32] {
    let mut hasher = blaze_blake3::Hasher::new();
    hasher.update(NAMESPACE_HASH_DOMAIN);
    hasher.update(namespace);
    hasher.finalize()
}

pub(crate) enum NamespaceError {
    Length(usize),
    Utf8(core::str::Utf8Error),
    NonCanonical,
}

/// Names are signed byte-for-byte. Reject ambiguous components before hashing or signing.
pub(crate) fn namespace_length(namespace: &[u8]) -> Result<u8, NamespaceError> {
    let len = match u8::try_from(namespace.len()) {
        Ok(len) if len != 0 && namespace.len() <= MAX_NAMESPACE_LEN => len,
        Ok(_) | Err(_) => return Err(NamespaceError::Length(namespace.len())),
    };
    let name = core::str::from_utf8(namespace).map_err(NamespaceError::Utf8)?;
    if name.chars().any(|c| c.is_control() || c == '\\' || c == ':')
        || name.split('/').any(|part| {
            part.is_empty() || part == "." || part == ".." || part.trim() != part
        })
    {
        return Err(NamespaceError::NonCanonical);
    }
    Ok(len)
}

fn validate_namespace(namespace: &[u8]) -> Result<u8, TrustError> {
    match namespace_length(namespace) {
        Ok(len) => Ok(len),
        Err(NamespaceError::Length(_) | NamespaceError::Utf8(_) | NamespaceError::NonCanonical) => {
            Err(TrustError::InvalidNamespace)
        }
    }
}

// Both private buffers are immutable copies of validated UTF-8. Keep this display-only
// conversion total and use an invalid name to signal an internal invariant violation.
fn display_namespace(bytes: &[u8]) -> &str {
    match core::str::from_utf8(bytes) {
        Ok(name) => name,
        Err(_) => "invalid: namespace UTF-8",
    }
}

/// Encodes the canonical Ed25519 signing preimage for a `CodeRecord` statement into `out`.
///
/// Format:
/// `RECORD_STATEMENT_DOMAIN || u16_le(ns_len) || namespace || record_digest || u64_le(byte_len) || publisher_key`
pub fn encode_signing_message_parts(
    namespace: &[u8],
    record_digest: &[u8; 32],
    byte_len: u64,
    publisher_key: &[u8; 32],
    out: &mut [u8; MAX_STATEMENT_SIGNING_BYTES],
) -> Result<usize, TrustError> {
    let namespace_len = validate_namespace(namespace)?;
    Ok(write_signing_message(
        namespace, namespace_len, record_digest, byte_len, publisher_key, out,
    ))
}

// Both callers have validated the namespace. Its length is the only variable
// contribution to MAX_STATEMENT_SIGNING_BYTES.
fn write_signing_message(
    namespace: &[u8],
    namespace_len: u8,
    record_digest: &[u8; 32],
    byte_len: u64,
    publisher_key: &[u8; 32],
    out: &mut [u8; MAX_STATEMENT_SIGNING_BYTES],
) -> usize {
    let ns_len = u16::from(namespace_len).to_le_bytes();
    let size = byte_len.to_le_bytes();
    let fields: [&[u8]; 6] = [
        RECORD_STATEMENT_DOMAIN, &ns_len, namespace, record_digest, &size, publisher_key,
    ];
    let mut written = 0;
    for (dst, &byte) in out.iter_mut().zip(fields.into_iter().flatten()) {
        *dst = byte;
        written += 1;
    }
    written
}

/// Signed metadata statement attesting that `publisher_key` published `record_digest` of
/// `byte_len` bytes under `namespace`.
#[derive(Clone, PartialEq, Eq)]
pub struct SignedRecordStatement {
    namespace: [u8; MAX_NAMESPACE_LEN],
    namespace_len: u8,
    pub record_digest: [u8; 32],
    pub byte_len: u64,
    pub publisher_key: [u8; 32],
    pub ed25519_sig: [u8; 64],
}

impl fmt::Debug for SignedRecordStatement {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SignedRecordStatement")
            .field("namespace", &self.namespace_str())
            .field("byte_len", &self.byte_len)
            .field("publisher_key_prefix", &self.publisher_key.get(..4).unwrap_or_default())
            .finish_non_exhaustive()
    }
}

impl SignedRecordStatement {
    /// Constructs a validated [`SignedRecordStatement`] (does not verify the signature).
    pub fn new(
        namespace: &[u8],
        record_digest: [u8; 32],
        byte_len: u64,
        publisher_key: [u8; 32],
        ed25519_sig: [u8; 64],
    ) -> Result<Self, TrustError> {
        let namespace_len = validate_namespace(namespace)?;
        let mut ns_buf = [0u8; MAX_NAMESPACE_LEN];
        ns_buf.get_mut(..namespace.len())
            .ok_or(TrustError::InvalidNamespace)?
            .copy_from_slice(namespace);
        Ok(Self {
            namespace: ns_buf,
            namespace_len,
            record_digest,
            byte_len,
            publisher_key,
            ed25519_sig,
        })
    }

    /// Raw UTF-8 bytes of the statement's namespace.
    #[inline]
    #[must_use]
    pub fn namespace_bytes(&self) -> &[u8] {
        self.namespace.get(..usize::from(self.namespace_len)).unwrap_or_default()
    }

    /// Validated UTF-8 namespace string.
    #[inline]
    #[must_use]
    pub fn namespace_str(&self) -> &str {
        display_namespace(self.namespace_bytes())
    }

    /// Writes the exact canonical bytes signed by `ed25519_sig` into `out` and returns the length.
    #[must_use]
    pub fn encode_signing_message(&self, out: &mut [u8; MAX_STATEMENT_SIGNING_BYTES]) -> usize {
        write_signing_message(
            self.namespace_bytes(),
            self.namespace_len,
            &self.record_digest,
            self.byte_len,
            &self.publisher_key,
            out,
        )
    }
}

/// Explicit namespace trust policy: exact namespace name, pre-decoded authorized `blaze-ed25519`
/// publisher keys, and strict maximum record byte limit.
#[derive(Clone, Debug)]
pub struct TrustedNamespacePolicy {
    namespace: [u8; MAX_NAMESPACE_LEN],
    namespace_len: u8,
    ns_hash: [u8; 32],
    publishers: [Option<VerifyingKey>; MAX_TRUSTED_PUBLISHERS],
    publisher_count: usize,
    max_record_bytes: u64,
}

impl TrustedNamespacePolicy {
    /// Constructs a validated namespace trust policy, decoding every authorized publisher key
    /// once via [`VerifyingKey::decode`].
    pub fn new(
        namespace: &str,
        publisher_keys: &[[u8; 32]],
        max_record_bytes: u64,
    ) -> Result<Self, TrustError> {
        let namespace_len = validate_namespace(namespace.as_bytes())?;
        if max_record_bytes == 0 {
            return Err(TrustError::ZeroMaxRecordBytes);
        }
        let first = publisher_keys.first().ok_or(TrustError::InvalidPublisherSet)?;
        let mut keys = [first; MAX_TRUSTED_PUBLISHERS];
        let sorted = keys.get_mut(..publisher_keys.len()).ok_or(TrustError::InvalidPublisherSet)?;

        let mut ns_buf = [0u8; MAX_NAMESPACE_LEN];
        ns_buf.get_mut(..namespace.len())
            .ok_or(TrustError::InvalidNamespace)?
            .copy_from_slice(namespace.as_bytes());
        let ns_hash = namespace_hash(namespace.as_bytes());

        // Sort compact references once, before decoding the larger verification keys.
        for (slot, key) in sorted.iter_mut().zip(publisher_keys) {
            *slot = key;
        }
        sorted.sort_unstable();
        if sorted.windows(2).any(|pair| matches!(pair, [a, b] if a == b)) {
            return Err(TrustError::DuplicatePublisherKey);
        }
        let mut publishers: [Option<VerifyingKey>; MAX_TRUSTED_PUBLISHERS] =
            [None; MAX_TRUSTED_PUBLISHERS];
        for (slot, &raw_key) in publishers.iter_mut().zip(sorted.iter()) {
            let vk = VerifyingKey::decode(raw_key).map_err(TrustError::InvalidPublisherKey)?;
            *slot = Some(vk);
        }

        Ok(Self {
            namespace: ns_buf,
            namespace_len,
            ns_hash,
            publishers,
            publisher_count: publisher_keys.len(),
            max_record_bytes,
        })
    }

    /// Raw UTF-8 bytes of the policy's namespace.
    #[inline]
    #[must_use]
    pub fn namespace_bytes(&self) -> &[u8] {
        self.namespace.get(..usize::from(self.namespace_len)).unwrap_or_default()
    }

    /// Policy namespace string.
    #[inline]
    #[must_use]
    pub fn namespace_str(&self) -> &str {
        display_namespace(self.namespace_bytes())
    }

    /// Domain-separated 32-byte BLAKE3 hash of the policy's namespace.
    #[inline]
    #[must_use]
    pub const fn namespace_hash(&self) -> &[u8; 32] {
        &self.ns_hash
    }

    /// Strict upper bound on accepted artifact byte length.
    #[inline]
    #[must_use]
    pub const fn max_record_bytes(&self) -> u64 {
        self.max_record_bytes
    }

    /// Number of authorized publisher keys in this policy.
    #[inline]
    #[must_use]
    pub const fn publisher_count(&self) -> usize {
        self.publisher_count
    }

    fn find_publisher(&self, key: &[u8; 32]) -> Option<&VerifyingKey> {
        let publishers = self.publishers.get(..self.publisher_count)?;
        match publishers.binary_search_by(|slot| {
            slot.as_ref().map(VerifyingKey::as_bytes).cmp(&Some(key))
        }) {
            Ok(index) => publishers.get(index)?.as_ref(),
            Err(_) => None,
        }
    }
}

/// Sealed proof token minted exclusively when a [`SignedRecordStatement`] passes namespace,
/// digest, size-limit, publisher-allowlist, and strict `blaze-ed25519` signature verification.
#[derive(Clone, PartialEq, Eq, Debug)]
#[must_use]
pub struct VerifiedStatement {
    namespace: [u8; MAX_NAMESPACE_LEN],
    namespace_len: u8,
    record_digest: [u8; 32],
    byte_len: u64,
    publisher_key: [u8; 32],
}

impl VerifiedStatement {
    /// Verified `CodeRecord` BLAKE3 digest.
    #[inline]
    #[must_use]
    pub const fn record_digest(&self) -> &[u8; 32] {
        &self.record_digest
    }

    /// Verified exact byte length of the artifact.
    #[inline]
    #[must_use]
    pub const fn byte_len(&self) -> u64 {
        self.byte_len
    }

    /// Verified authorized publisher Ed25519 public key.
    #[inline]
    #[must_use]
    pub const fn publisher_key(&self) -> &[u8; 32] {
        &self.publisher_key
    }

    /// Verified namespace bytes.
    #[inline]
    #[must_use]
    pub fn namespace_bytes(&self) -> &[u8] {
        self.namespace.get(..usize::from(self.namespace_len)).unwrap_or_default()
    }
}

/// Sealed proof token wrapping artifact bytes that passed BOTH strict Ed25519 statement
/// verification against a [`TrustedNamespacePolicy`] AND exact `blaze-blake3` content digest
/// verification.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[must_use]
pub struct VerifiedArtifactBytes<'a> {
    bytes: &'a [u8],
    record_digest: [u8; 32],
    publisher_key: [u8; 32],
    namespace: [u8; MAX_NAMESPACE_LEN],
    namespace_len: u8,
}

impl<'a> VerifiedArtifactBytes<'a> {
    /// Verified artifact payload bytes.
    #[inline]
    #[must_use]
    pub const fn bytes(&self) -> &'a [u8] {
        self.bytes
    }

    /// Verified BLAKE3 digest of `self.bytes()`.
    #[inline]
    #[must_use]
    pub const fn digest(&self) -> &[u8; 32] {
        &self.record_digest
    }

    /// Authorized publisher Ed25519 public key that signed this record.
    #[inline]
    #[must_use]
    pub const fn publisher_key(&self) -> &[u8; 32] {
        &self.publisher_key
    }

    /// Verified namespace bytes under which this record was accepted.
    #[inline]
    #[must_use]
    pub fn namespace_bytes(&self) -> &[u8] {
        self.namespace.get(..usize::from(self.namespace_len)).unwrap_or_default()
    }

    /// Copies the already-verified payload bytes into `dst[..len]` and returns a new proof token
    /// bound to the copied slice. Returns `None` without writing any bytes if `dst` is too small.
    #[inline]
    pub(crate) fn copy_into_verified<'b>(
        &self,
        dst: &'b mut [u8],
    ) -> Option<VerifiedArtifactBytes<'b>> {
        let len = self.bytes.len();
        let out_slice: &'b mut [u8] = dst.get_mut(..len)?;
        out_slice.copy_from_slice(self.bytes);
        let ro_slice: &'b [u8] = out_slice;
        Some(VerifiedArtifactBytes {
            bytes: ro_slice,
            record_digest: self.record_digest,
            publisher_key: self.publisher_key,
            namespace: self.namespace,
            namespace_len: self.namespace_len,
        })
    }
}

/// Verifies a [`SignedRecordStatement`] against `policy` and `expected_digest` BEFORE all data
/// slices arrive, enabling immediate rejection and cancellation of untrusted/forged peers.
pub fn verify_statement_only(
    policy: &TrustedNamespacePolicy,
    expected_digest: &[u8; 32],
    statement: &SignedRecordStatement,
) -> Result<VerifiedStatement, TrustError> {
    let namespace = statement.namespace_bytes();
    if namespace.is_empty() || namespace != policy.namespace_bytes() {
        return Err(TrustError::NamespaceMismatch);
    }
    if statement.record_digest != *expected_digest {
        return Err(TrustError::StatementDigestMismatch);
    }
    if statement.byte_len > policy.max_record_bytes() {
        return Err(TrustError::ExceedsMaxRecordBytes {
            declared: statement.byte_len,
            max: policy.max_record_bytes(),
        });
    }
    let Some(vk) = policy.find_publisher(&statement.publisher_key) else {
        return Err(TrustError::UntrustedPublisher);
    };

    let mut msg = [0u8; MAX_STATEMENT_SIGNING_BYTES];
    let msg_len = statement.encode_signing_message(&mut msg);
    let message = msg.get(..msg_len).ok_or(TrustError::InvalidNamespace)?;
    vk.verify(message, &statement.ed25519_sig)
        .map_err(TrustError::InvalidSignature)?;

    Ok(VerifiedStatement {
        namespace: statement.namespace,
        namespace_len: statement.namespace_len,
        record_digest: statement.record_digest,
        byte_len: statement.byte_len,
        publisher_key: statement.publisher_key,
    })
}

/// Completes content-length and BLAKE3 digest verification for bytes paired with an already-
/// verified [`VerifiedStatement`].
pub(crate) fn verify_bytes_against_statement<'a>(
    verified_stmt: &VerifiedStatement,
    raw_bytes: &'a [u8],
) -> Result<VerifiedArtifactBytes<'a>, TrustError> {
    if usize::try_from(verified_stmt.byte_len) != Ok(raw_bytes.len()) {
        return Err(TrustError::ByteLenMismatch {
            declared: verified_stmt.byte_len,
            actual: raw_bytes.len(),
        });
    }

    let actual_digest = blaze_blake3::hash(raw_bytes);
    if actual_digest != verified_stmt.record_digest {
        return Err(TrustError::ContentDigestMismatch {
            expected: verified_stmt.record_digest,
            actual: actual_digest,
        });
    }

    Ok(VerifiedArtifactBytes {
        bytes: raw_bytes,
        record_digest: verified_stmt.record_digest,
        publisher_key: verified_stmt.publisher_key,
        namespace: verified_stmt.namespace,
        namespace_len: verified_stmt.namespace_len,
    })
}

/// Full trust-boundary gate: verifies `statement` against `policy` and `expected_digest`, checks
/// exact byte length, and verifies `blaze_blake3::hash(raw_bytes) == expected_digest` before
/// minting [`VerifiedArtifactBytes`].
pub fn verify_record_bytes<'a>(
    policy: &TrustedNamespacePolicy,
    expected_digest: &[u8; 32],
    statement: &SignedRecordStatement,
    raw_bytes: &'a [u8],
) -> Result<VerifiedArtifactBytes<'a>, TrustError> {
    let verified_stmt = verify_statement_only(policy, expected_digest, statement)?;
    verify_bytes_against_statement(&verified_stmt, raw_bytes)
}
