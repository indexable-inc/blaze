//! 8-byte-aligned, verify-once (Rule 74) immutable on-disk record codecs for `blaze-code-db`.
//!
//! Every record is deterministic, little-endian, 8-byte aligned, zero-padded (with padding bytes
//! verified zero on open), and checked once by a proof-carrying `Verified*<'b>` view:
//!
//! - [`SUPERBLOCK_MAGIC`] (`BZDB01`): fixed 104-byte superblock payload stored inside
//!   [`bstd::block::AlternatingSuperblock`]'s 4 KiB slots (`generation`, `wal_watermark`,
//!   `slab_cursor`, `index_offset`, `refs_offset`, `head_snapshot`).
//! - [`MODULE_MAGIC`] (`BZMD01`): logical Rust module record preserving privacy/coherence/inner
//!   attributes/ordered prelude (`macro_rules!`, `#[macro_use] mod`, `use`) plus `BZMT01`
//!   [`TreeDigest`] for order-independent items and canonical source-order [`ItemKey`]s.
//! - [`SNAPSHOT_MAGIC`] (`BZSN01`): immutable workspace snapshot record (`parents`, `timestamp_ns`,
//!   `manifest_digest`, sorted `crates`, sorted `modules`, sorted `assets`, optional `origin_map`
//!   for `--preserve-untouched` upstream PRs, optional `attestation_digest`).
//! - [`ATTESTATION_MAGIC`] (`BZAT01`): Ed25519 attestation record (`snapshot_digest`,
//!   `prev_attestation`, `signer_pubkey`, `namespace = b"blaze-codedb-v1\0"`, `command_verdict`,
//!   `sandbox_policy`, `tested_nodes`, `signature` signed via [`Ed25519SigningKey`] and verified
//!   via `bstd::crypto::ed25519::verify`).
//! - [`INDEX_MAGIC`] (`BZIX01`): 256-bucket fanout sorted content index persisted in the slab.
//! - [`REFS_MAGIC`] (`BZRF01`): sorted branch/tag ref table persisted in the slab.
//! - [`BLOB_MAGIC`] (`BZBL01`): content-addressed raw asset/source blob persisted in the slab.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;

use blaze_blake3::Hasher;
use blaze_git::ssh_sign::Ed25519SigningKey;
use blaze_id::{ContentId, ItemKey};
use blaze_item_merkle::{MerkleError, NodeDigest, TreeDigest};
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, BrandedAlloc, DropWith, Erased, LinearGuard, UnmanagedVec};
use bstd::block::{BlockError, WalWatermark};
use bstd::crypto::ed25519;

use crate::fst::{FstBuilder, FstError, FstView};
use crate::plant::CodeDbPlant;

/// Magic header for `CodeDb` alternating superblock slots (`BZDB01`).
pub const SUPERBLOCK_MAGIC: [u8; 8] = *b"BZDB01\0\0";
/// Format version of `BZDB01`.
pub const SUPERBLOCK_VERSION: u32 = 1;
/// Exact serialized length in bytes of [`SuperblockPayload`] (`104`, 8-byte aligned, `<= 4032`).
pub const SUPERBLOCK_PAYLOAD_LEN: usize = 104;

/// Magic header for logical Rust module records (`BZMD01`).
pub const MODULE_MAGIC: [u8; 8] = *b"BZMD01\0\0";
/// Format version of `BZMD01`.
pub const MODULE_VERSION: u32 = 1;
/// Fixed 8-byte-aligned header size of `BZMD01` (`136` bytes = `17 * 8`).
pub const MODULE_HEADER_SIZE: usize = 136;

/// Magic header for immutable workspace snapshot records (`BZSN01`).
pub const SNAPSHOT_MAGIC: [u8; 8] = *b"BZSN01\0\0";
/// Format version of `BZSN01`.
pub const SNAPSHOT_VERSION: u32 = 2;
/// Fixed 8-byte-aligned header size of `BZSN01` (`192` bytes = `24 * 8`).
pub const SNAPSHOT_HEADER_SIZE: usize = 192;

/// Magic header for Ed25519 attestation records (`BZAT01`).
pub const ATTESTATION_MAGIC: [u8; 8] = *b"BZAT01\0\0";
/// Format version of `BZAT01`.
pub const ATTESTATION_VERSION: u32 = 1;
/// Exact fixed 16-byte domain namespace verified on every `BZAT01` record.
pub const ATTESTATION_NAMESPACE: [u8; 16] = *b"blaze-codedb-v1\0";
/// Fixed 8-byte-aligned header size of `BZAT01` (`248` bytes = `31 * 8`).
pub const ATTESTATION_HEADER_SIZE: usize = 248;

/// Magic header for persisted 256-bucket content index records (`BZIX01`).
pub const INDEX_MAGIC: [u8; 8] = *b"BZIX01\0\0";
/// Format version of `BZIX01`.
pub const INDEX_VERSION: u32 = 1;
/// Size of one index row (`32` digest + `1` kind + `3` reserved + `4` len + `8` offset = `48` bytes).
pub const INDEX_ROW_SIZE: usize = 48;
/// Fixed header + 256-bucket fanout table of `BZIX01` (`64 + 256 * 4 = 1088` bytes).
pub const INDEX_HEADER_SIZE: usize = 64 + 256 * 4;

/// Magic header for persisted branch/ref table records (`BZRF01`).
pub const REFS_MAGIC: [u8; 8] = *b"BZRF01\0\0";
/// Format version of `BZRF01`.
pub const REFS_VERSION: u32 = 1;
/// Fixed 8-byte-aligned header size of `BZRF01` (`56` bytes).
pub const REFS_HEADER_SIZE: usize = 56;

/// Magic header for content-addressed raw asset blob records (`BZBL01`).
pub const BLOB_MAGIC: [u8; 8] = *b"BZBL01\0\0";
/// Format version of `BZBL01`.
pub const BLOB_VERSION: u32 = 1;
/// Fixed 8-byte-aligned header size of `BZBL01` (`56` bytes).
pub const BLOB_HEADER_SIZE: usize = 56;

/// Sentinel slab offset indicating no persisted index/refs record yet.
pub const NO_OFFSET: u64 = u64::MAX;

const DOMAIN_MODULE_DIGEST: &str = "blaze-code-db v1 module-digest";
const DOMAIN_MODULE_CHECKSUM: &str = "blaze-code-db v1 module-checksum";
const DOMAIN_SNAPSHOT_DIGEST: &str = "blaze-code-db v1 snapshot-digest";
const DOMAIN_SNAPSHOT_CHECKSUM: &str = "blaze-code-db v1 snapshot-checksum";
const DOMAIN_ATTESTATION_DIGEST: &str = "blaze-code-db v1 attestation-digest";
const DOMAIN_ATTESTATION_SIG: &[u8] = b"blaze-codedb-v1\0";
const DOMAIN_INDEX_CHECKSUM: &str = "blaze-code-db v1 index-checksum";
const DOMAIN_REFS_CHECKSUM: &str = "blaze-code-db v1 refs-checksum";
const DOMAIN_BLOB_DIGEST: &str = "blaze-code-db v1 blob-digest";

/// Content-addressed BLAKE3 digest of a `BZSN01` immutable workspace snapshot.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct SnapshotDigest(pub [u8; 32]);

impl SnapshotDigest {
    /// All-zero sentinel digest (empty / no parent / no head snapshot yet).
    pub const EMPTY: SnapshotDigest = SnapshotDigest([0u8; 32]);

    /// Constructs from raw 32-byte digest.
    #[inline]
    pub const fn from_bytes(bytes: [u8; 32]) -> SnapshotDigest {
        SnapshotDigest(bytes)
    }

    /// Raw 32-byte digest.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// Whether this digest is the all-zero empty sentinel.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        let mut i = 0;
        while i < 32 {
            if self.0[i] != 0 {
                return false;
            }
            i += 1;
        }
        true
    }
}

/// Content-addressed BLAKE3 digest of a `BZMD01` logical module record.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct ModuleDigest(pub [u8; 32]);

impl ModuleDigest {
    /// All-zero sentinel digest.
    pub const EMPTY: ModuleDigest = ModuleDigest([0u8; 32]);

    /// Constructs from raw 32-byte digest.
    #[inline]
    pub const fn from_bytes(bytes: [u8; 32]) -> ModuleDigest {
        ModuleDigest(bytes)
    }

    /// Raw 32-byte digest.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// Content-addressed BLAKE3 digest of a `BZAT01` Ed25519 attestation record.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Debug)]
pub struct AttestationDigest(pub [u8; 32]);

impl AttestationDigest {
    /// All-zero sentinel digest (no attestation / root of attestation chain).
    pub const EMPTY: AttestationDigest = AttestationDigest([0u8; 32]);

    /// Constructs from raw 32-byte digest.
    #[inline]
    pub const fn from_bytes(bytes: [u8; 32]) -> AttestationDigest {
        AttestationDigest(bytes)
    }

    /// Raw 32-byte digest.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// Whether this digest is the all-zero empty sentinel.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        let mut i = 0;
        while i < 32 {
            if self.0[i] != 0 {
                return false;
            }
            i += 1;
        }
        true
    }
}

/// Content-addressed record kind tag stored in `BZIX01` and WAL frames.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum RecordKind {
    /// `BZMN01` immutable item node (`NodeDigest`).
    ItemNode = 0,
    /// `BZMT01` canonical module tree (`TreeDigest`).
    ModuleTree = 1,
    /// `BZMD01` logical Rust module record (`ModuleDigest`).
    Module = 2,
    /// `BZSN01` immutable workspace snapshot (`SnapshotDigest`).
    Snapshot = 3,
    /// `BZAT01` Ed25519 attestation record (`AttestationDigest`).
    Attestation = 4,
    /// `BZBL01` raw asset or non-Rust file blob (`ContentId`).
    Blob = 5,
}

impl RecordKind {
    /// Wire tag byte.
    #[inline]
    pub const fn as_u8(self) -> u8 {
        match self {
            RecordKind::ItemNode => 0,
            RecordKind::ModuleTree => 1,
            RecordKind::Module => 2,
            RecordKind::Snapshot => 3,
            RecordKind::Attestation => 4,
            RecordKind::Blob => 5,
        }
    }

    /// Decodes a wire tag byte.
    #[inline]
    pub const fn from_u8(tag: u8) -> Option<RecordKind> {
        match tag {
            0 => Some(RecordKind::ItemNode),
            1 => Some(RecordKind::ModuleTree),
            2 => Some(RecordKind::Module),
            3 => Some(RecordKind::Snapshot),
            4 => Some(RecordKind::Attestation),
            5 => Some(RecordKind::Blob),
            _ => None,
        }
    }
}

/// Verdict recorded inside a `BZAT01` Ed25519 attestation.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum CommandVerdict {
    Pass = 0,
    Fail = 1,
    Partial = 2,
}

impl CommandVerdict {
    #[inline]
    pub const fn as_u8(self) -> u8 {
        match self {
            CommandVerdict::Pass => 0,
            CommandVerdict::Fail => 1,
            CommandVerdict::Partial => 2,
        }
    }

    #[inline]
    pub const fn from_u8(tag: u8) -> Option<CommandVerdict> {
        match tag {
            0 => Some(CommandVerdict::Pass),
            1 => Some(CommandVerdict::Fail),
            2 => Some(CommandVerdict::Partial),
            _ => None,
        }
    }
}

/// Sandbox isolation policy recorded inside a `BZAT01` Ed25519 attestation.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum SandboxPolicy {
    Strict = 0,
    Hermetic = 1,
    HostOptOut = 2,
}

impl SandboxPolicy {
    #[inline]
    pub const fn as_u8(self) -> u8 {
        match self {
            SandboxPolicy::Strict => 0,
            SandboxPolicy::Hermetic => 1,
            SandboxPolicy::HostOptOut => 2,
        }
    }

    #[inline]
    pub const fn from_u8(tag: u8) -> Option<SandboxPolicy> {
        match tag {
            0 => Some(SandboxPolicy::Strict),
            1 => Some(SandboxPolicy::Hermetic),
            2 => Some(SandboxPolicy::HostOptOut),
            _ => None,
        }
    }
}

/// Typed failure returned across `blaze-code-db` codecs, storage, ingest, query, and refactor APIs.
#[derive(Clone, Debug)]
pub enum CodeDbError {
    /// Caller's allocator refused memory.
    AllocFailure,
    /// Underlying `bstd::block` IO, superblock, WAL, or slab failure.
    Block(BlockError),
    /// Underlying `blaze-item-merkle` record/diff/invalidation failure.
    Merkle(MerkleError),
    /// Record slice ended before its header or declared sections completed.
    Truncated,
    /// Record byte length was not a multiple of 8 bytes.
    UnalignedLength { len: usize },
    /// Record magic header did not match the expected tag.
    BadMagic,
    /// Format version is unsupported.
    UnsupportedVersion { found: u32 },
    /// Reserved byte or field was non-zero.
    NonZeroReserved,
    /// Alignment padding between sections was non-zero.
    NonZeroPadding,
    /// Integer or byte-length overflow.
    LengthOverflow,
    /// Declared record length did not match actual slice length.
    LengthMismatch { declared: u64, actual: usize },
    /// UTF-8 path, ref name, or text field was not valid UTF-8.
    InvalidUtf8,
    /// ZIR could not produce a Rust source item directory for ingest.
    SourceOutline { what: &'static str },
    /// Sorted table in a record was not strictly ascending and unique.
    NotStrictlySorted,
    /// Wire enum tag was unrecognized.
    InvalidTag { what: &'static str, tag: u8 },
    /// Content digest mismatch on open.
    DigestMismatch { what: &'static str },
    /// Whole-record integrity checksum mismatch on open.
    ChecksumMismatch { what: &'static str },
    /// Attestation namespace did not equal `b"blaze-codedb-v1\0"`.
    BadAttestationNamespace,
    /// Ed25519 public key or signature verification failed.
    InvalidSignature(ed25519::Refused),
    /// Requested content-addressed record was not found in the database.
    MissingRecord { kind: RecordKind, digest: [u8; 32] },
    /// Requested branch or ref name was not found.
    MissingRef,
    /// Invalid branch, ref, or relative path (empty, leading `/`, or `..` traversal).
    InvalidName { what: &'static str },
    /// Path or symbol transducer construction or verification failed.
    Fst(FstError),
    /// Git PACK encode/decode failure.
    GitPack { what: &'static str },
    /// Refactoring input or codemod rewrite error.
    Refactor { what: &'static str },
    /// Requested item was not found in the target snapshot.
    MissingItem { key: ItemKey },
    /// Peer signer public key is not trusted by the local [`crate::sync::TrustPolicy`].
    UntrustedSigner,
    /// Peer ref sequence number went backwards (replay / rollback rejected).
    StaleRefSequence { last_seq: u64, received_seq: u64 },
    /// Decentralized sync protocol or wire framing error.
    Sync { what: &'static str },
    /// Datalog query engine error (unstratifiable cycle or bounded budget exceeded).
    Datalog { what: &'static str },
    /// Differential source overlay or flush precondition failed.
    Overlay { what: &'static str },
}

impl From<FstError> for CodeDbError {
    fn from(err: FstError) -> Self {
        match err {
            FstError::Allocation => Self::AllocFailure,
            FstError::TooLarge => Self::LengthOverflow,
            _ => Self::Fst(err),
        }
    }
}

impl From<BlockError> for CodeDbError {
    fn from(err: BlockError) -> Self {
        CodeDbError::Block(err)
    }
}

impl From<MerkleError> for CodeDbError {
    fn from(err: MerkleError) -> Self {
        CodeDbError::Merkle(err)
    }
}

impl fmt::Display for CodeDbError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CodeDbError::AllocFailure => f.write_str("blaze-code-db: allocation refused"),
            CodeDbError::Block(e) => write!(f, "blaze-code-db block error: {e}"),
            CodeDbError::Merkle(e) => write!(f, "blaze-code-db merkle error: {e}"),
            CodeDbError::Truncated => f.write_str("blaze-code-db: record truncated"),
            CodeDbError::UnalignedLength { len } => {
                write!(f, "blaze-code-db: record length {len} is not 8-byte aligned")
            }
            CodeDbError::BadMagic => f.write_str("blaze-code-db: record magic mismatch"),
            CodeDbError::UnsupportedVersion { found } => {
                write!(f, "blaze-code-db: unsupported record version {found}")
            }
            CodeDbError::NonZeroReserved => f.write_str("blaze-code-db: non-zero reserved field"),
            CodeDbError::NonZeroPadding => f.write_str("blaze-code-db: non-zero alignment padding"),
            CodeDbError::LengthOverflow => f.write_str("blaze-code-db: length overflow"),
            CodeDbError::LengthMismatch { declared, actual } => {
                write!(f, "blaze-code-db: length mismatch (declared {declared}, actual {actual})")
            }
            CodeDbError::InvalidUtf8 => f.write_str("blaze-code-db: invalid UTF-8 in record"),
            CodeDbError::SourceOutline { what } => write!(f, "blaze-code-db: {what}"),
            CodeDbError::NotStrictlySorted => {
                f.write_str("blaze-code-db: record table is not strictly sorted and unique")
            }
            CodeDbError::InvalidTag { what, tag } => {
                write!(f, "blaze-code-db: invalid {what} tag {tag}")
            }
            CodeDbError::DigestMismatch { what } => {
                write!(f, "blaze-code-db: {what} digest mismatch")
            }
            CodeDbError::ChecksumMismatch { what } => {
                write!(f, "blaze-code-db: {what} checksum mismatch")
            }
            CodeDbError::BadAttestationNamespace => {
                f.write_str("blaze-code-db: BZAT01 namespace must be blaze-codedb-v1")
            }
            CodeDbError::InvalidSignature(e) => {
                write!(f, "blaze-code-db: BZAT01 Ed25519 signature rejected: {e}")
            }
            CodeDbError::MissingRecord { kind, .. } => {
                write!(f, "blaze-code-db: missing {kind:?} record")
            }
            CodeDbError::MissingRef => f.write_str("blaze-code-db: branch/ref not found"),
            CodeDbError::InvalidName { what } => write!(f, "blaze-code-db: invalid {what}"),
            CodeDbError::GitPack { what } => write!(f, "blaze-code-db: git pack error: {what}"),
            CodeDbError::Refactor { what } => write!(f, "blaze-code-db: refactor error: {what}"),
            CodeDbError::MissingItem { key } => {
                write!(f, "blaze-code-db: item {key:x} not found")
            }
            CodeDbError::UntrustedSigner => {
                f.write_str("blaze-code-db: peer signer pubkey not in TrustPolicy")
            }
            CodeDbError::StaleRefSequence { last_seq, received_seq } => {
                write!(
                    f,
                    "blaze-code-db: stale peer ref sequence {received_seq} <= {last_seq}"
                )
            }
            CodeDbError::Sync { what } => write!(f, "blaze-code-db sync error: {what}"),
            CodeDbError::Datalog { what } => write!(f, "blaze-code-db datalog error: {what}"),
            CodeDbError::Overlay { what } => write!(f, "blaze-code-db overlay error: {what}"),
            CodeDbError::Fst(err) => write!(f, "blaze-code-db FST error: {err:?}"),
        }
    }
}

impl core::error::Error for CodeDbError {}

// ---------------------------------------------------------------------------
// Internal zero-panic byte helpers
// ---------------------------------------------------------------------------

#[inline]
pub(crate) fn align_up_8(n: usize) -> Result<usize, CodeDbError> {
    n.checked_next_multiple_of(8).ok_or(CodeDbError::LengthOverflow)
}

#[inline]
pub(crate) fn read_u32_le(bytes: &[u8], off: usize) -> Result<u32, CodeDbError> {
    let slice = bytes.get(off..off + 4).ok_or(CodeDbError::Truncated)?;
    let arr: [u8; 4] = slice.try_into().map_err(|_| CodeDbError::Truncated)?;
    Ok(u32::from_le_bytes(arr))
}

#[inline]
pub(crate) fn read_u64_le(bytes: &[u8], off: usize) -> Result<u64, CodeDbError> {
    let slice = bytes.get(off..off + 8).ok_or(CodeDbError::Truncated)?;
    let arr: [u8; 8] = slice.try_into().map_err(|_| CodeDbError::Truncated)?;
    Ok(u64::from_le_bytes(arr))
}

#[inline]
pub(crate) fn read_array_32(bytes: &[u8], off: usize) -> Result<[u8; 32], CodeDbError> {
    let slice = bytes.get(off..off + 32).ok_or(CodeDbError::Truncated)?;
    slice.try_into().map_err(|_| CodeDbError::Truncated)
}

#[inline]
pub(crate) fn read_array_64(bytes: &[u8], off: usize) -> Result<[u8; 64], CodeDbError> {
    let slice = bytes.get(off..off + 64).ok_or(CodeDbError::Truncated)?;
    slice.try_into().map_err(|_| CodeDbError::Truncated)
}

#[inline]
pub(crate) fn check_zero_bytes(slice: &[u8], err: CodeDbError) -> Result<(), CodeDbError> {
    if slice.iter().all(|&b| b == 0) { Ok(()) } else { Err(err) }
}

#[inline]
pub(crate) fn alloc_vec<'id, T, A: Allocator>(
    alloc: &BrandedAlloc<'id, A>,
    cap: usize,
) -> Result<UnmanagedVec<'id, T>, CodeDbError> {
    UnmanagedVec::try_with_capacity_in(alloc, cap).map_err(|_| CodeDbError::AllocFailure)
}

#[inline]
pub(crate) fn push_cap_bytes(out: &mut CompactVec<u8>, data: &[u8]) -> Result<(), CodeDbError>
using alloc: Alloc<'_> {
    out.try_extend_from_slice(data).map_err(|_| CodeDbError::AllocFailure)
}

#[inline]
fn push_cap_padded_8(out: &mut CompactVec<u8>, data: &[u8]) -> Result<(), CodeDbError>
using alloc: Alloc<'_> {
    push_cap_bytes(out, data)?;
    let pad_len = align_up_8(data.len())? - data.len();
    if let Some(zeros) = [0u8; 8].get(..pad_len) {
        push_cap_bytes(out, zeros)?;
    }
    Ok(())
}

#[inline]
pub(crate) fn push_bytes<'id, A: Allocator>(
    out: &mut UnmanagedVec<'id, u8>,
    data: &[u8],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), CodeDbError> {
    out.try_extend_from_slice(alloc, data).map_err(|_| CodeDbError::AllocFailure)
}

#[inline]
pub(crate) fn push_padded_8<'id, A: Allocator>(
    out: &mut UnmanagedVec<'id, u8>,
    data: &[u8],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), CodeDbError> {
    push_bytes(out, data, alloc)?;
    let padded = align_up_8(data.len())?;
    let pad_len = padded - data.len();
    if pad_len > 0 {
        let zeros = [0u8; 8];
        if let Some(z) = zeros.get(..pad_len) {
            push_bytes(out, z, alloc)?;
        }
    }
    Ok(())
}

/// Validates a normalized relative path (non-empty, no leading `/`, no `\0`, no `.`/`..` segments).
pub fn validate_rel_path(path: &str) -> Result<(), CodeDbError> {
    if path.is_empty() || path.starts_with('/') || path.ends_with('/') || path.contains('\0') {
        return Err(CodeDbError::InvalidName { what: "relative path" });
    }
    for seg in path.split('/') {
        if seg.is_empty() || seg == "." || seg == ".." {
            return Err(CodeDbError::InvalidName { what: "relative path segment" });
        }
    }
    Ok(())
}

/// Validates a branch/ref name (non-empty, ASCII printable, no whitespace, no `..`, no control bytes).
pub fn validate_ref_name(name: &str) -> Result<(), CodeDbError> {
    if name.is_empty()
        || name.starts_with('/')
        || name.ends_with('/')
        || name.contains("..")
        || name.contains('\0')
    {
        return Err(CodeDbError::InvalidName { what: "branch/ref name" });
    }
    for b in name.bytes() {
        if b <= 0x20 || b >= 0x7f {
            return Err(CodeDbError::InvalidName { what: "branch/ref name character" });
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// 1. BZDB01 Superblock Payload (fits inside bstd::block::AlternatingSuperblock)
// ---------------------------------------------------------------------------

/// Fixed 104-byte superblock payload persisted inside [`bstd::block::AlternatingSuperblock`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SuperblockPayload {
    /// Monotonic database commit generation (mirrors `AlternatingSuperblock::generation`).
    pub generation: u64,
    /// Committed ring WAL watermark (`head_seq`, `head_offset`, `valid_bytes`).
    pub wal_watermark: WalWatermark,
    /// Committed append-only slab cursor (8-byte aligned byte offset).
    pub slab_cursor: u64,
    /// Slab offset of the latest persisted `BZIX01` content index (`NO_OFFSET` if none).
    pub index_offset: u64,
    /// Byte length of the persisted `BZIX01` content index (`0` if none).
    pub index_len: u32,
    /// Slab offset of the latest persisted `BZRF01` refs table (`NO_OFFSET` if none).
    pub refs_offset: u64,
    /// Byte length of the persisted `BZRF01` refs table (`0` if none).
    pub refs_len: u32,
    /// Current default head snapshot digest (`SnapshotDigest::EMPTY` if fresh).
    pub head_snapshot: SnapshotDigest,
}

impl SuperblockPayload {
    /// Fresh empty database payload (`generation = 0`, empty WAL/slab/index/refs/head).
    pub const FRESH: SuperblockPayload = SuperblockPayload {
        generation: 0,
        wal_watermark: WalWatermark::FRESH,
        slab_cursor: 0,
        index_offset: NO_OFFSET,
        index_len: 0,
        refs_offset: NO_OFFSET,
        refs_len: 0,
        head_snapshot: SnapshotDigest::EMPTY,
    };

    /// Encodes into an exact 104-byte little-endian array (zero heap allocation).
    pub fn to_bytes(&self) -> [u8; SUPERBLOCK_PAYLOAD_LEN] {
        let mut out = [0u8; SUPERBLOCK_PAYLOAD_LEN];
        out[0..8].copy_from_slice(&self.generation.to_le_bytes());
        out[8..32].copy_from_slice(&self.wal_watermark.to_le_bytes());
        out[32..40].copy_from_slice(&self.slab_cursor.to_le_bytes());
        out[40..48].copy_from_slice(&self.index_offset.to_le_bytes());
        out[48..52].copy_from_slice(&self.index_len.to_le_bytes());
        out[52..56].copy_from_slice(&0u32.to_le_bytes());
        out[56..64].copy_from_slice(&self.refs_offset.to_le_bytes());
        out[64..68].copy_from_slice(&self.refs_len.to_le_bytes());
        out[68..72].copy_from_slice(&0u32.to_le_bytes());
        out[72..104].copy_from_slice(self.head_snapshot.as_bytes());
        out
    }

    /// Decodes and validates a `BZDB01` superblock payload slice.
    pub fn from_bytes(bytes: &[u8]) -> Result<SuperblockPayload, CodeDbError> {
        if bytes.len() != SUPERBLOCK_PAYLOAD_LEN {
            return Err(CodeDbError::LengthMismatch {
                declared: SUPERBLOCK_PAYLOAD_LEN as u64,
                actual: bytes.len(),
            });
        }
        let generation = read_u64_le(bytes, 0)?;
        let wm_slice = bytes.get(8..32).ok_or(CodeDbError::Truncated)?;
        let wm_arr: [u8; WalWatermark::WIRE_LEN] =
            wm_slice.try_into().map_err(|_| CodeDbError::Truncated)?;
        let wal_watermark = WalWatermark::from_le_bytes(&wm_arr);
        let slab_cursor = read_u64_le(bytes, 32)?;
        let index_offset = read_u64_le(bytes, 40)?;
        let index_len = read_u32_le(bytes, 48)?;
        if read_u32_le(bytes, 52)? != 0 {
            return Err(CodeDbError::NonZeroReserved);
        }
        let refs_offset = read_u64_le(bytes, 56)?;
        let refs_len = read_u32_le(bytes, 64)?;
        if read_u32_le(bytes, 68)? != 0 {
            return Err(CodeDbError::NonZeroReserved);
        }
        let head_snapshot = SnapshotDigest(read_array_32(bytes, 72)?);
        Ok(SuperblockPayload {
            generation,
            wal_watermark,
            slab_cursor,
            index_offset,
            index_len,
            refs_offset,
            refs_len,
            head_snapshot,
        })
    }
}

// ---------------------------------------------------------------------------
// 2. BZMD01 Logical Module Record
// ---------------------------------------------------------------------------

/// Input for encoding one canonical `BZMD01` logical Rust module record.
#[derive(Clone, Copy, Debug)]
pub struct ModuleRecordInput<'a> {
    /// Rust edition tag (`0` = 2015, `1` = 2018, `2` = 2021, `3` = 2024).
    pub edition: u8,
    /// Relative module path (e.g. `"crates/foo/src/lib.rs"`).
    pub rel_path: &'a str,
    /// Preserved inner attributes (`#![...]`, `//!`) in exact source order.
    pub inner_attrs: &'a str,
    /// Preserved ordered prelude (`use ...;`, `extern crate ...;`, `macro_rules! ...`,
    /// `#[macro_use] mod ...;`, external `mod ...;`) where order affects Rust macro scoping.
    pub ordered_prelude: &'a str,
    /// Content-addressed `BZMT01` [`TreeDigest`] of all order-independent items in this module.
    pub tree_digest: TreeDigest,
    /// Deterministic source-order [`ItemKey`]s for faithful `CodeDbTree` rendering.
    pub ordered_items: &'a [ItemKey],
}

/// Encodes a canonical, 8-byte-aligned `BZMD01` logical module record.
pub fn encode_module_record<'id, A: Allocator>(
    input: &ModuleRecordInput<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(ModuleDigest, UnmanagedVec<'id, u8>), CodeDbError> {
    validate_rel_path(input.rel_path)?;
    if input.edition > 3 {
        return Err(CodeDbError::InvalidTag { what: "edition", tag: input.edition });
    }

    let path_bytes = input.rel_path.as_bytes();
    let attrs_bytes = input.inner_attrs.as_bytes();
    let prelude_bytes = input.ordered_prelude.as_bytes();

    let path_len = u32::try_from(path_bytes.len()).map_err(|_| CodeDbError::LengthOverflow)?;
    let attrs_len = u32::try_from(attrs_bytes.len()).map_err(|_| CodeDbError::LengthOverflow)?;
    let prelude_len =
        u32::try_from(prelude_bytes.len()).map_err(|_| CodeDbError::LengthOverflow)?;
    let item_count =
        u32::try_from(input.ordered_items.len()).map_err(|_| CodeDbError::LengthOverflow)?;

    let path_padded = align_up_8(path_bytes.len())?;
    let attrs_padded = align_up_8(attrs_bytes.len())?;
    let prelude_padded = align_up_8(prelude_bytes.len())?;
    let items_bytes =
        input.ordered_items.len().checked_mul(32).ok_or(CodeDbError::LengthOverflow)?;

    let total_len = MODULE_HEADER_SIZE
        .checked_add(path_padded)
        .and_then(|n| n.checked_add(attrs_padded))
        .and_then(|n| n.checked_add(prelude_padded))
        .and_then(|n| n.checked_add(items_bytes))
        .ok_or(CodeDbError::LengthOverflow)?;
    let total_len_u64 = u64::try_from(total_len).map_err(|_| CodeDbError::LengthOverflow)?;

    let mut md_hasher = Hasher::new_derive_key(DOMAIN_MODULE_DIGEST);
    md_hasher.update(&MODULE_MAGIC);
    md_hasher.update(&MODULE_VERSION.to_le_bytes());
    md_hasher.update(&[input.edition]);
    md_hasher.update(input.tree_digest.as_bytes());
    md_hasher.update(&path_len.to_le_bytes());
    md_hasher.update(path_bytes);
    md_hasher.update(&attrs_len.to_le_bytes());
    md_hasher.update(attrs_bytes);
    md_hasher.update(&prelude_len.to_le_bytes());
    md_hasher.update(prelude_bytes);
    md_hasher.update(&item_count.to_le_bytes());
    for key in input.ordered_items {
        md_hasher.update(&key.0.0);
    }
    let module_digest = ModuleDigest(md_hasher.finalize());

    let mut out = LinearGuard::new(
        alloc_vec(alloc, total_len)?,
        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
    );
    push_bytes(&mut out, &MODULE_MAGIC, alloc)?;
    push_bytes(&mut out, &MODULE_VERSION.to_le_bytes(), alloc)?;
    push_bytes(&mut out, &[input.edition, 0, 0, 0], alloc)?;
    push_bytes(&mut out, module_digest.as_bytes(), alloc)?;
    push_bytes(&mut out, input.tree_digest.as_bytes(), alloc)?;
    push_bytes(&mut out, &path_len.to_le_bytes(), alloc)?;
    push_bytes(&mut out, &attrs_len.to_le_bytes(), alloc)?;
    push_bytes(&mut out, &prelude_len.to_le_bytes(), alloc)?;
    push_bytes(&mut out, &item_count.to_le_bytes(), alloc)?;
    push_bytes(&mut out, &total_len_u64.to_le_bytes(), alloc)?;
    // Placeholder 32-byte checksum slot at offset 104..136.
    push_bytes(&mut out, &[0u8; 32], alloc)?;
    push_padded_8(&mut out, path_bytes, alloc)?;
    push_padded_8(&mut out, attrs_bytes, alloc)?;
    push_padded_8(&mut out, prelude_bytes, alloc)?;
    for key in input.ordered_items {
        push_bytes(&mut out, &key.0.0, alloc)?;
    }

    let mut csum = Hasher::new_derive_key(DOMAIN_MODULE_CHECKSUM);
    csum.update(out.as_slice().get(0..104).ok_or(CodeDbError::Truncated)?);
    csum.update(out.as_slice().get(MODULE_HEADER_SIZE..).ok_or(CodeDbError::Truncated)?);
    let checksum = csum.finalize();
    if let Some(slot) = out.as_mut_slice().get_mut(104..136) {
        slot.copy_from_slice(&checksum);
    }

    Ok((module_digest, LinearGuard::dismiss(out)))
}

/// Proof-carrying zero-copy view over a verified `BZMD01` module record (Rule 74).
#[derive(Clone, Copy, Debug)]
pub struct VerifiedModuleRecord<'b> {
    bytes: &'b [u8],
    edition: u8,
    module_digest: ModuleDigest,
    tree_digest: TreeDigest,
    rel_path: &'b str,
    inner_attrs: &'b str,
    ordered_prelude: &'b str,
    items_bytes: &'b [u8],
}

impl<'b> VerifiedModuleRecord<'b> {
    /// Verifies `bytes` once as a canonical `BZMD01` module record.
    pub fn open(bytes: &'b [u8]) -> Result<VerifiedModuleRecord<'b>, CodeDbError> {
        if bytes.len() < MODULE_HEADER_SIZE {
            return Err(CodeDbError::Truncated);
        }
        if !bytes.len().is_multiple_of(8) {
            return Err(CodeDbError::UnalignedLength { len: bytes.len() });
        }
        if bytes.get(0..8) != Some(&MODULE_MAGIC) {
            return Err(CodeDbError::BadMagic);
        }
        let version = read_u32_le(bytes, 8)?;
        if version != MODULE_VERSION {
            return Err(CodeDbError::UnsupportedVersion { found: version });
        }
        let edition = *bytes.get(12).ok_or(CodeDbError::Truncated)?;
        if edition > 3 {
            return Err(CodeDbError::InvalidTag { what: "edition", tag: edition });
        }
        check_zero_bytes(
            bytes.get(13..16).ok_or(CodeDbError::Truncated)?,
            CodeDbError::NonZeroReserved,
        )?;
        let module_digest = ModuleDigest(read_array_32(bytes, 16)?);
        let tree_digest = TreeDigest(read_array_32(bytes, 48)?);
        let path_len =
            usize::try_from(read_u32_le(bytes, 80)?).map_err(|_| CodeDbError::LengthOverflow)?;
        let attrs_len =
            usize::try_from(read_u32_le(bytes, 84)?).map_err(|_| CodeDbError::LengthOverflow)?;
        let prelude_len =
            usize::try_from(read_u32_le(bytes, 88)?).map_err(|_| CodeDbError::LengthOverflow)?;
        let item_count =
            usize::try_from(read_u32_le(bytes, 92)?).map_err(|_| CodeDbError::LengthOverflow)?;
        let declared_total = read_u64_le(bytes, 96)?;
        if declared_total != bytes.len() as u64 {
            return Err(CodeDbError::LengthMismatch {
                declared: declared_total,
                actual: bytes.len(),
            });
        }
        let declared_csum = read_array_32(bytes, 104)?;

        let path_start = MODULE_HEADER_SIZE;
        let path_end = path_start.checked_add(path_len).ok_or(CodeDbError::LengthOverflow)?;
        let attrs_start = align_up_8(path_end)?;
        let attrs_end = attrs_start.checked_add(attrs_len).ok_or(CodeDbError::LengthOverflow)?;
        let prelude_start = align_up_8(attrs_end)?;
        let prelude_end =
            prelude_start.checked_add(prelude_len).ok_or(CodeDbError::LengthOverflow)?;
        let items_start = align_up_8(prelude_end)?;
        let items_len = item_count.checked_mul(32).ok_or(CodeDbError::LengthOverflow)?;
        let items_end = items_start.checked_add(items_len).ok_or(CodeDbError::LengthOverflow)?;
        if items_end != bytes.len() {
            return Err(CodeDbError::LengthMismatch {
                declared: items_end as u64,
                actual: bytes.len(),
            });
        }

        let path_slice = bytes.get(path_start..path_end).ok_or(CodeDbError::Truncated)?;
        check_zero_bytes(
            bytes.get(path_end..attrs_start).ok_or(CodeDbError::Truncated)?,
            CodeDbError::NonZeroPadding,
        )?;
        let attrs_slice = bytes.get(attrs_start..attrs_end).ok_or(CodeDbError::Truncated)?;
        check_zero_bytes(
            bytes.get(attrs_end..prelude_start).ok_or(CodeDbError::Truncated)?,
            CodeDbError::NonZeroPadding,
        )?;
        let prelude_slice = bytes.get(prelude_start..prelude_end).ok_or(CodeDbError::Truncated)?;
        check_zero_bytes(
            bytes.get(prelude_end..items_start).ok_or(CodeDbError::Truncated)?,
            CodeDbError::NonZeroPadding,
        )?;
        let items_bytes = bytes.get(items_start..items_end).ok_or(CodeDbError::Truncated)?;

        let rel_path = core::str::from_utf8(path_slice).map_err(|_| CodeDbError::InvalidUtf8)?;
        validate_rel_path(rel_path)?;
        let inner_attrs =
            core::str::from_utf8(attrs_slice).map_err(|_| CodeDbError::InvalidUtf8)?;
        let ordered_prelude =
            core::str::from_utf8(prelude_slice).map_err(|_| CodeDbError::InvalidUtf8)?;

        let mut csum = Hasher::new_derive_key(DOMAIN_MODULE_CHECKSUM);
        csum.update(bytes.get(0..104).ok_or(CodeDbError::Truncated)?);
        csum.update(bytes.get(MODULE_HEADER_SIZE..).ok_or(CodeDbError::Truncated)?);
        if csum.finalize() != declared_csum {
            return Err(CodeDbError::ChecksumMismatch { what: "BZMD01" });
        }

        let mut md_hasher = Hasher::new_derive_key(DOMAIN_MODULE_DIGEST);
        md_hasher.update(&MODULE_MAGIC);
        md_hasher.update(&MODULE_VERSION.to_le_bytes());
        md_hasher.update(&[edition]);
        md_hasher.update(tree_digest.as_bytes());
        md_hasher.update(&(path_len as u32).to_le_bytes());
        md_hasher.update(path_slice);
        md_hasher.update(&(attrs_len as u32).to_le_bytes());
        md_hasher.update(attrs_slice);
        md_hasher.update(&(prelude_len as u32).to_le_bytes());
        md_hasher.update(prelude_slice);
        md_hasher.update(&(item_count as u32).to_le_bytes());
        md_hasher.update(items_bytes);
        if ModuleDigest(md_hasher.finalize()) != module_digest {
            return Err(CodeDbError::DigestMismatch { what: "BZMD01" });
        }

        Ok(VerifiedModuleRecord {
            bytes,
            edition,
            module_digest,
            tree_digest,
            rel_path,
            inner_attrs,
            ordered_prelude,
            items_bytes,
        })
    }

    #[inline]
    pub const fn edition(&self) -> u8 {
        self.edition
    }

    #[inline]
    pub const fn module_digest(&self) -> ModuleDigest {
        self.module_digest
    }

    #[inline]
    pub const fn tree_digest(&self) -> TreeDigest {
        self.tree_digest
    }

    #[inline]
    pub const fn rel_path(&self) -> &'b str {
        self.rel_path
    }

    #[inline]
    pub const fn inner_attrs(&self) -> &'b str {
        self.inner_attrs
    }

    #[inline]
    pub const fn ordered_prelude(&self) -> &'b str {
        self.ordered_prelude
    }

    #[inline]
    pub const fn ordered_item_count(&self) -> usize {
        self.items_bytes.len() / 32
    }

    /// Returns the `idx`-th [`ItemKey`] in canonical source order.
    #[inline]
    pub fn ordered_item(&self, idx: usize) -> Option<ItemKey> {
        let start = idx.checked_mul(32)?;
        let slice = self.items_bytes.get(start..start + 32)?;
        let arr: [u8; 32] = slice.try_into().ok()?;
        Some(ItemKey(ContentId(arr)))
    }

    #[inline]
    pub const fn as_bytes(&self) -> &'b [u8] {
        self.bytes
    }
}

// ---------------------------------------------------------------------------
// 3. BZSN01 Immutable Workspace Snapshot Record
// ---------------------------------------------------------------------------

/// One crate row inside a `BZSN01` snapshot.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SnapshotCrateRow<'a> {
    pub crate_name: &'a str,
    pub root_tree: TreeDigest,
    pub module_count: u32,
}

/// One Rust module row inside a `BZSN01` snapshot.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SnapshotModuleRow<'a> {
    pub rel_path: &'a str,
    pub module_digest: ModuleDigest,
    pub tree_digest: TreeDigest,
}

/// One non-Rust asset row (`Cargo.toml`, `Cargo.lock`, docs, etc.) inside a `BZSN01` snapshot.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SnapshotAssetRow<'a> {
    pub rel_path: &'a str,
    pub content_id: ContentId,
    pub byte_len: u64,
}

/// One `--preserve-untouched` origin row mapping a relative path to its original verbatim bytes digest.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SnapshotOriginRow<'a> {
    pub rel_path: &'a str,
    pub original_bytes_id: ContentId,
}

/// Input for encoding one canonical `BZSN01` immutable workspace snapshot record.
#[derive(Clone, Copy, Debug)]
pub struct SnapshotInput<'a> {
    pub parents: &'a [SnapshotDigest],
    pub timestamp_ns: u64,
    pub manifest_digest: ContentId,
    pub attestation_digest: Option<AttestationDigest>,
    pub crates: &'a [SnapshotCrateRow<'a>],
    pub modules: &'a [SnapshotModuleRow<'a>],
    pub assets: &'a [SnapshotAssetRow<'a>],
    pub origin_map: &'a [SnapshotOriginRow<'a>],
}

/// Encodes one canonical, 8-byte-aligned `BZSN01` immutable workspace snapshot record.
///
/// Sorts every table (`parents`, `crates`, `modules`, `assets`, `origin_map`) deterministically
/// and refuses duplicate keys.
pub fn encode_snapshot_record<'id, A: Allocator>(
    input: &SnapshotInput<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(SnapshotDigest, UnmanagedVec<'id, u8>), CodeDbError> {
    let erased = Erased::new(alloc.alloc());
    let alloc_cap = erased.handle();
    let mut parents = LinearGuard::new(
        with alloc = alloc_cap { CompactVec::try_from_slice(input.parents) }
            .map_err(|_| CodeDbError::AllocFailure)?,
        move |v: CompactVec<SnapshotDigest>| v.drop_with(alloc_cap),
    );
    parents.as_mut_slice().sort_unstable();
    for pair in parents.as_slice().windows(2) {
        if pair[0] == pair[1] {
            return Err(CodeDbError::NotStrictlySorted);
        }
    }

    let mut crates = LinearGuard::new(
        with alloc = alloc_cap { CompactVec::try_with_capacity(input.crates.len()) }
            .map_err(|_| CodeDbError::AllocFailure)?,
        move |v: CompactVec<usize>| v.drop_with(alloc_cap),
    );
    for (i, c) in input.crates.iter().enumerate() {
        if c.crate_name.is_empty() {
            return Err(CodeDbError::InvalidName { what: "crate name" });
        }
        with alloc = alloc_cap { crates.try_push(i) }.map_err(|_| CodeDbError::AllocFailure)?;
    }
    crates.as_mut_slice().sort_unstable_by(|&a, &b| input.crates[a].crate_name.cmp(input.crates[b].crate_name));
    for pair in crates.as_slice().windows(2) {
        if input.crates[pair[0]].crate_name == input.crates[pair[1]].crate_name {
            return Err(CodeDbError::NotStrictlySorted);
        }
    }

    let mut modules = LinearGuard::new(
        with alloc = alloc_cap { CompactVec::try_with_capacity(input.modules.len()) }
            .map_err(|_| CodeDbError::AllocFailure)?,
        move |v: CompactVec<usize>| v.drop_with(alloc_cap),
    );
    for (i, m) in input.modules.iter().enumerate() {
        validate_rel_path(m.rel_path)?;
        with alloc = alloc_cap { modules.try_push(i) }.map_err(|_| CodeDbError::AllocFailure)?;
    }
    modules.as_mut_slice().sort_unstable_by(|&a, &b| input.modules[a].rel_path.cmp(input.modules[b].rel_path));
    for pair in modules.as_slice().windows(2) {
        if input.modules[pair[0]].rel_path == input.modules[pair[1]].rel_path {
            return Err(CodeDbError::NotStrictlySorted);
        }
    }

    let mut assets = LinearGuard::new(
        with alloc = alloc_cap { CompactVec::try_with_capacity(input.assets.len()) }
            .map_err(|_| CodeDbError::AllocFailure)?,
        move |v: CompactVec<usize>| v.drop_with(alloc_cap),
    );
    for (i, a) in input.assets.iter().enumerate() {
        validate_rel_path(a.rel_path)?;
        with alloc = alloc_cap { assets.try_push(i) }.map_err(|_| CodeDbError::AllocFailure)?;
    }
    assets.as_mut_slice().sort_unstable_by(|&a, &b| input.assets[a].rel_path.cmp(input.assets[b].rel_path));
    for pair in assets.as_slice().windows(2) {
        if input.assets[pair[0]].rel_path == input.assets[pair[1]].rel_path {
            return Err(CodeDbError::NotStrictlySorted);
        }
    }

    let mut origins = LinearGuard::new(
        with alloc = alloc_cap { CompactVec::try_with_capacity(input.origin_map.len()) }
            .map_err(|_| CodeDbError::AllocFailure)?,
        move |v: CompactVec<usize>| v.drop_with(alloc_cap),
    );
    for (i, o) in input.origin_map.iter().enumerate() {
        validate_rel_path(o.rel_path)?;
        with alloc = alloc_cap { origins.try_push(i) }.map_err(|_| CodeDbError::AllocFailure)?;
    }
    origins.as_mut_slice().sort_unstable_by(|&a, &b| {
        input.origin_map[a].rel_path.cmp(input.origin_map[b].rel_path)
    });
    for pair in origins.as_slice().windows(2) {
        if input.origin_map[pair[0]].rel_path == input.origin_map[pair[1]].rel_path {
            return Err(CodeDbError::NotStrictlySorted);
        }
    }

    let mut flags: u32 = 0;
    if !origins.is_empty() {
        flags |= 1;
    }
    let att_digest = match input.attestation_digest {
        Some(d) if !d.is_empty() => {
            flags |= 2;
            d
        }
        _ => AttestationDigest::EMPTY,
    };

    // Build payload body first into a scratch buffer so exact total length and digests are one pass.
    let mut body = LinearGuard::new(
        with alloc = alloc_cap { CompactVec::try_with_capacity(256) }
            .map_err(|_| CodeDbError::AllocFailure)?,
        move |v: CompactVec<u8>| v.drop_with(alloc_cap),
    );
    with alloc = alloc_cap {
        let mut module_paths = LinearGuard::new(FstBuilder::new()?, move |v: FstBuilder| v.drop_with(alloc_cap));
        let mut asset_paths = LinearGuard::new(FstBuilder::new()?, move |v: FstBuilder| v.drop_with(alloc_cap));
        let mut origin_paths = LinearGuard::new(FstBuilder::new()?, move |v: FstBuilder| v.drop_with(alloc_cap));
        for p in parents.as_slice() {
            push_cap_bytes(&mut body, p.as_bytes())?;
        }
        for &idx in crates.as_slice() {
            let c = input.crates[idx];
            let name_len =
                u32::try_from(c.crate_name.len()).map_err(|_| CodeDbError::LengthOverflow)?;
            push_cap_bytes(&mut body, &name_len.to_le_bytes())?;
            push_cap_bytes(&mut body, &c.module_count.to_le_bytes())?;
            push_cap_bytes(&mut body, c.root_tree.as_bytes())?;
            push_cap_padded_8(&mut body, c.crate_name.as_bytes())?;
        }
        for &idx in modules.as_slice() {
            let m = input.modules[idx];
            module_paths.push(m.rel_path.as_bytes(), (SNAPSHOT_HEADER_SIZE + body.len()) as u64)?;
            let path_len = u32::try_from(m.rel_path.len()).map_err(|_| CodeDbError::LengthOverflow)?;
            push_cap_bytes(&mut body, &path_len.to_le_bytes())?;
            push_cap_bytes(&mut body, &0u32.to_le_bytes())?;
            push_cap_bytes(&mut body, m.module_digest.as_bytes())?;
            push_cap_bytes(&mut body, m.tree_digest.as_bytes())?;
            push_cap_padded_8(&mut body, m.rel_path.as_bytes())?;
        }
        for &idx in assets.as_slice() {
            let a = input.assets[idx];
            asset_paths.push(a.rel_path.as_bytes(), (SNAPSHOT_HEADER_SIZE + body.len()) as u64)?;
            let path_len = u32::try_from(a.rel_path.len()).map_err(|_| CodeDbError::LengthOverflow)?;
            push_cap_bytes(&mut body, &path_len.to_le_bytes())?;
            push_cap_bytes(&mut body, &0u32.to_le_bytes())?;
            push_cap_bytes(&mut body, &a.byte_len.to_le_bytes())?;
            push_cap_bytes(&mut body, &a.content_id.0)?;
            push_cap_padded_8(&mut body, a.rel_path.as_bytes())?;
        }
        for &idx in origins.as_slice() {
            let o = input.origin_map[idx];
            origin_paths.push(o.rel_path.as_bytes(), (SNAPSHOT_HEADER_SIZE + body.len()) as u64)?;
            let path_len = u32::try_from(o.rel_path.len()).map_err(|_| CodeDbError::LengthOverflow)?;
            push_cap_bytes(&mut body, &path_len.to_le_bytes())?;
            push_cap_bytes(&mut body, &0u32.to_le_bytes())?;
            push_cap_bytes(&mut body, &o.original_bytes_id.0)?;
            push_cap_padded_8(&mut body, o.rel_path.as_bytes())?;
        }
        append_snapshot_index(&mut body, LinearGuard::dismiss(module_paths))?;
        append_snapshot_index(&mut body, LinearGuard::dismiss(asset_paths))?;
        append_snapshot_index(&mut body, LinearGuard::dismiss(origin_paths))?;
    }

    let parent_count = u32::try_from(parents.len()).map_err(|_| CodeDbError::LengthOverflow)?;
    let crate_count = u32::try_from(crates.len()).map_err(|_| CodeDbError::LengthOverflow)?;
    let module_count = u32::try_from(modules.len()).map_err(|_| CodeDbError::LengthOverflow)?;
    let asset_count = u32::try_from(assets.len()).map_err(|_| CodeDbError::LengthOverflow)?;
    let origin_count = u32::try_from(origins.len()).map_err(|_| CodeDbError::LengthOverflow)?;

    let total_len =
        SNAPSHOT_HEADER_SIZE.checked_add(body.len()).ok_or(CodeDbError::LengthOverflow)?;
    let total_len_u64 = u64::try_from(total_len).map_err(|_| CodeDbError::LengthOverflow)?;

    let mut dig = Hasher::new_derive_key(DOMAIN_SNAPSHOT_DIGEST);
    dig.update(&SNAPSHOT_MAGIC);
    dig.update(&SNAPSHOT_VERSION.to_le_bytes());
    dig.update(&flags.to_le_bytes());
    dig.update(&input.timestamp_ns.to_le_bytes());
    dig.update(&input.manifest_digest.0);
    dig.update(att_digest.as_bytes());
    dig.update(&parent_count.to_le_bytes());
    dig.update(&crate_count.to_le_bytes());
    dig.update(&module_count.to_le_bytes());
    dig.update(&asset_count.to_le_bytes());
    dig.update(&origin_count.to_le_bytes());
    dig.update(body.as_slice());
    let snapshot_digest = SnapshotDigest(dig.finalize());

    let mut out = LinearGuard::new(
        alloc_vec(alloc, total_len)?,
        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
    );
    push_bytes(&mut out, &SNAPSHOT_MAGIC, alloc)?; // 0..8
    push_bytes(&mut out, &SNAPSHOT_VERSION.to_le_bytes(), alloc)?; // 8..12
    push_bytes(&mut out, &flags.to_le_bytes(), alloc)?; // 12..16
    push_bytes(&mut out, snapshot_digest.as_bytes(), alloc)?; // 16..48
    push_bytes(&mut out, &input.timestamp_ns.to_le_bytes(), alloc)?; // 48..56
    push_bytes(&mut out, &input.manifest_digest.0, alloc)?; // 56..88
    push_bytes(&mut out, att_digest.as_bytes(), alloc)?; // 88..120
    push_bytes(&mut out, &parent_count.to_le_bytes(), alloc)?; // 120..124
    push_bytes(&mut out, &crate_count.to_le_bytes(), alloc)?; // 124..128
    push_bytes(&mut out, &module_count.to_le_bytes(), alloc)?; // 128..132
    push_bytes(&mut out, &asset_count.to_le_bytes(), alloc)?; // 132..136
    push_bytes(&mut out, &origin_count.to_le_bytes(), alloc)?; // 136..140
    push_bytes(&mut out, &0u32.to_le_bytes(), alloc)?; // 140..144 reserved
    push_bytes(&mut out, &total_len_u64.to_le_bytes(), alloc)?; // 144..152
    push_bytes(&mut out, &0u64.to_le_bytes(), alloc)?; // 152..160 reserved
    push_bytes(&mut out, &[0u8; 32], alloc)?; // 160..192 checksum placeholder
    push_bytes(&mut out, body.as_slice(), alloc)?;

    let mut csum = Hasher::new_derive_key(DOMAIN_SNAPSHOT_CHECKSUM);
    csum.update(out.as_slice().get(0..160).ok_or(CodeDbError::Truncated)?);
    csum.update(out.as_slice().get(SNAPSHOT_HEADER_SIZE..).ok_or(CodeDbError::Truncated)?);
    let checksum = csum.finalize();
    if let Some(slot) = out.as_mut_slice().get_mut(160..192) {
        slot.copy_from_slice(&checksum);
    }

    Ok((snapshot_digest, LinearGuard::dismiss(out)))
}

fn append_snapshot_index(
    body: &mut CompactVec<u8>,
    builder: FstBuilder,
) -> Result<(), CodeDbError> using alloc: Alloc<'_> {
    let index = LinearGuard::new(builder.finish()?, move |v: CompactVec<u8>| v.drop_with(alloc));
    let len = u32::try_from(index.len()).map_err(|_| CodeDbError::LengthOverflow)?;
    push_cap_bytes(body, &len.to_le_bytes())?;
    // Length and reserved word keep the FST payload and next section aligned.
    push_cap_bytes(body, &0u32.to_le_bytes())?;
    push_cap_padded_8(body, index.as_slice())
}

fn open_snapshot_index<'a>(
    bytes: &'a [u8],
    cur: &mut usize,
    mut row: usize,
    row_header: usize,
    count: usize,
) -> Result<FstView<'a>, CodeDbError> {
    let len = read_u32_le(bytes, *cur)? as usize;
    if read_u32_le(bytes, *cur + 4)? != 0 {
        return Err(CodeDbError::NonZeroReserved);
    }
    let start = cur.checked_add(8).ok_or(CodeDbError::LengthOverflow)?;
    let end = start.checked_add(len).ok_or(CodeDbError::LengthOverflow)?;
    let padded_end = align_up_8(end)?;
    let view = FstView::from_bytes(bytes.get(start..end).ok_or(CodeDbError::Truncated)?)?;
    check_zero_bytes(
        bytes.get(end..padded_end).ok_or(CodeDbError::Truncated)?,
        CodeDbError::NonZeroPadding,
    )?;
    if view.len() != count {
        return Err(FstError::Malformed.into());
    }
    // Cross-check every index key and offset against the verified table. This also
    // rules out a valid transducer pointing into a different section or row.
    let mut entries = view.prefix_iter(b"");
    for _ in 0..count {
        let len = read_u32_le(bytes, row)? as usize;
        let path_start = row + row_header;
        let path_end = path_start + len;
        let path = bytes.get(path_start..path_end).ok_or(CodeDbError::Truncated)?;
        if entries.next() != Some((path, row as u64)) {
            return Err(FstError::Malformed.into());
        }
        row = align_up_8(path_end)?;
    }
    if entries.next().is_some() {
        return Err(FstError::Malformed.into());
    }
    *cur = padded_end;
    Ok(view)
}

/// Proof-carrying zero-copy view over a verified `BZSN01` workspace snapshot record (Rule 74).
#[derive(Clone, Copy, Debug)]
pub struct VerifiedSnapshot<'b> {
    bytes: &'b [u8],
    snapshot_digest: SnapshotDigest,
    timestamp_ns: u64,
    manifest_digest: ContentId,
    attestation_digest: Option<AttestationDigest>,
    parent_count: usize,
    crate_count: usize,
    module_count: usize,
    asset_count: usize,
    origin_count: usize,
    crates_offset: usize,
    modules_offset: usize,
    assets_offset: usize,
    origins_offset: usize,
    module_paths: FstView<'b>,
    asset_paths: FstView<'b>,
    origin_paths: FstView<'b>,
}

impl<'b> VerifiedSnapshot<'b> {
    /// Verifies `bytes` once as a canonical `BZSN01` snapshot record.
    pub fn open(bytes: &'b [u8]) -> Result<VerifiedSnapshot<'b>, CodeDbError> {
        if bytes.len() < SNAPSHOT_HEADER_SIZE {
            return Err(CodeDbError::Truncated);
        }
        if !bytes.len().is_multiple_of(8) {
            return Err(CodeDbError::UnalignedLength { len: bytes.len() });
        }
        if bytes.get(0..8) != Some(&SNAPSHOT_MAGIC) {
            return Err(CodeDbError::BadMagic);
        }
        let version = read_u32_le(bytes, 8)?;
        if version != SNAPSHOT_VERSION {
            return Err(CodeDbError::UnsupportedVersion { found: version });
        }
        let flags = read_u32_le(bytes, 12)?;
        if flags & !3 != 0 {
            return Err(CodeDbError::NonZeroReserved);
        }
        let snapshot_digest = SnapshotDigest(read_array_32(bytes, 16)?);
        let timestamp_ns = read_u64_le(bytes, 48)?;
        let manifest_digest = ContentId(read_array_32(bytes, 56)?);
        let att_raw = AttestationDigest(read_array_32(bytes, 88)?);
        let parent_count =
            usize::try_from(read_u32_le(bytes, 120)?).map_err(|_| CodeDbError::LengthOverflow)?;
        let crate_count =
            usize::try_from(read_u32_le(bytes, 124)?).map_err(|_| CodeDbError::LengthOverflow)?;
        let module_count =
            usize::try_from(read_u32_le(bytes, 128)?).map_err(|_| CodeDbError::LengthOverflow)?;
        let asset_count =
            usize::try_from(read_u32_le(bytes, 132)?).map_err(|_| CodeDbError::LengthOverflow)?;
        let origin_count =
            usize::try_from(read_u32_le(bytes, 136)?).map_err(|_| CodeDbError::LengthOverflow)?;
        if read_u32_le(bytes, 140)? != 0 || read_u64_le(bytes, 152)? != 0 {
            return Err(CodeDbError::NonZeroReserved);
        }
        let declared_total = read_u64_le(bytes, 144)?;
        if declared_total != bytes.len() as u64 {
            return Err(CodeDbError::LengthMismatch {
                declared: declared_total,
                actual: bytes.len(),
            });
        }
        let declared_csum = read_array_32(bytes, 160)?;

        // Check checksum first before walking sections.
        let mut csum = Hasher::new_derive_key(DOMAIN_SNAPSHOT_CHECKSUM);
        csum.update(bytes.get(0..160).ok_or(CodeDbError::Truncated)?);
        csum.update(bytes.get(SNAPSHOT_HEADER_SIZE..).ok_or(CodeDbError::Truncated)?);
        if csum.finalize() != declared_csum {
            return Err(CodeDbError::ChecksumMismatch { what: "BZSN01" });
        }

        // Walk every section once to verify exact bounds, UTF-8, zero padding, and strict ordering.
        let mut cur = SNAPSHOT_HEADER_SIZE;
        let mut prev_parent: Option<SnapshotDigest> = None;
        for _ in 0..parent_count {
            let p = SnapshotDigest(read_array_32(bytes, cur)?);
            if let Some(prev) = prev_parent
                && prev >= p
            {
                return Err(CodeDbError::NotStrictlySorted);
            }
            prev_parent = Some(p);
            cur = cur.checked_add(32).ok_or(CodeDbError::LengthOverflow)?;
        }

        let crates_offset = cur;
        let mut prev_crate: Option<&str> = None;
        for _ in 0..crate_count {
            let name_len =
                usize::try_from(read_u32_le(bytes, cur)?).map_err(|_| CodeDbError::LengthOverflow)?;
            let _module_count = read_u32_le(bytes, cur + 4)?;
            let name_start = cur.checked_add(40).ok_or(CodeDbError::LengthOverflow)?;
            let name_end = name_start.checked_add(name_len).ok_or(CodeDbError::LengthOverflow)?;
            let padded_end = align_up_8(name_end)?;
            let name = core::str::from_utf8(
                bytes.get(name_start..name_end).ok_or(CodeDbError::Truncated)?,
            )
            .map_err(|_| CodeDbError::InvalidUtf8)?;
            if name.is_empty() {
                return Err(CodeDbError::InvalidName { what: "crate name" });
            }
            check_zero_bytes(
                bytes.get(name_end..padded_end).ok_or(CodeDbError::Truncated)?,
                CodeDbError::NonZeroPadding,
            )?;
            if let Some(prev) = prev_crate
                && prev >= name
            {
                return Err(CodeDbError::NotStrictlySorted);
            }
            prev_crate = Some(name);
            cur = padded_end;
        }

        let modules_offset = cur;
        let mut prev_mod: Option<&str> = None;
        for _ in 0..module_count {
            let path_len =
                usize::try_from(read_u32_le(bytes, cur)?).map_err(|_| CodeDbError::LengthOverflow)?;
            if read_u32_le(bytes, cur + 4)? != 0 {
                return Err(CodeDbError::NonZeroReserved);
            }
            let path_start = cur.checked_add(72).ok_or(CodeDbError::LengthOverflow)?;
            let path_end = path_start.checked_add(path_len).ok_or(CodeDbError::LengthOverflow)?;
            let padded_end = align_up_8(path_end)?;
            let path = core::str::from_utf8(
                bytes.get(path_start..path_end).ok_or(CodeDbError::Truncated)?,
            )
            .map_err(|_| CodeDbError::InvalidUtf8)?;
            validate_rel_path(path)?;
            check_zero_bytes(
                bytes.get(path_end..padded_end).ok_or(CodeDbError::Truncated)?,
                CodeDbError::NonZeroPadding,
            )?;
            if let Some(prev) = prev_mod
                && prev >= path
            {
                return Err(CodeDbError::NotStrictlySorted);
            }
            prev_mod = Some(path);
            cur = padded_end;
        }

        let assets_offset = cur;
        let mut prev_asset: Option<&str> = None;
        for _ in 0..asset_count {
            let path_len =
                usize::try_from(read_u32_le(bytes, cur)?).map_err(|_| CodeDbError::LengthOverflow)?;
            if read_u32_le(bytes, cur + 4)? != 0 {
                return Err(CodeDbError::NonZeroReserved);
            }
            let path_start = cur.checked_add(48).ok_or(CodeDbError::LengthOverflow)?;
            let path_end = path_start.checked_add(path_len).ok_or(CodeDbError::LengthOverflow)?;
            let padded_end = align_up_8(path_end)?;
            let path = core::str::from_utf8(
                bytes.get(path_start..path_end).ok_or(CodeDbError::Truncated)?,
            )
            .map_err(|_| CodeDbError::InvalidUtf8)?;
            validate_rel_path(path)?;
            check_zero_bytes(
                bytes.get(path_end..padded_end).ok_or(CodeDbError::Truncated)?,
                CodeDbError::NonZeroPadding,
            )?;
            if let Some(prev) = prev_asset
                && prev >= path
            {
                return Err(CodeDbError::NotStrictlySorted);
            }
            prev_asset = Some(path);
            cur = padded_end;
        }

        let origins_offset = cur;
        let mut prev_origin: Option<&str> = None;
        for _ in 0..origin_count {
            let path_len =
                usize::try_from(read_u32_le(bytes, cur)?).map_err(|_| CodeDbError::LengthOverflow)?;
            if read_u32_le(bytes, cur + 4)? != 0 {
                return Err(CodeDbError::NonZeroReserved);
            }
            let path_start = cur.checked_add(40).ok_or(CodeDbError::LengthOverflow)?;
            let path_end = path_start.checked_add(path_len).ok_or(CodeDbError::LengthOverflow)?;
            let padded_end = align_up_8(path_end)?;
            let path = core::str::from_utf8(
                bytes.get(path_start..path_end).ok_or(CodeDbError::Truncated)?,
            )
            .map_err(|_| CodeDbError::InvalidUtf8)?;
            validate_rel_path(path)?;
            check_zero_bytes(
                bytes.get(path_end..padded_end).ok_or(CodeDbError::Truncated)?,
                CodeDbError::NonZeroPadding,
            )?;
            if let Some(prev) = prev_origin
                && prev >= path
            {
                return Err(CodeDbError::NotStrictlySorted);
            }
            prev_origin = Some(path);
            cur = padded_end;
        }

        let module_paths = open_snapshot_index(bytes, &mut cur, modules_offset, 72, module_count)?;
        let asset_paths = open_snapshot_index(bytes, &mut cur, assets_offset, 48, asset_count)?;
        let origin_paths = open_snapshot_index(bytes, &mut cur, origins_offset, 40, origin_count)?;
        if cur != bytes.len() {
            return Err(CodeDbError::LengthMismatch { declared: cur as u64, actual: bytes.len() });
        }

        let mut dig = Hasher::new_derive_key(DOMAIN_SNAPSHOT_DIGEST);
        dig.update(&SNAPSHOT_MAGIC);
        dig.update(&SNAPSHOT_VERSION.to_le_bytes());
        dig.update(&flags.to_le_bytes());
        dig.update(&timestamp_ns.to_le_bytes());
        dig.update(&manifest_digest.0);
        dig.update(att_raw.as_bytes());
        dig.update(&(parent_count as u32).to_le_bytes());
        dig.update(&(crate_count as u32).to_le_bytes());
        dig.update(&(module_count as u32).to_le_bytes());
        dig.update(&(asset_count as u32).to_le_bytes());
        dig.update(&(origin_count as u32).to_le_bytes());
        dig.update(bytes.get(SNAPSHOT_HEADER_SIZE..).ok_or(CodeDbError::Truncated)?);
        if SnapshotDigest(dig.finalize()) != snapshot_digest {
            return Err(CodeDbError::DigestMismatch { what: "BZSN01" });
        }

        let attestation_digest = if flags & 2 != 0 { Some(att_raw) } else { None };
        Ok(VerifiedSnapshot {
            bytes,
            snapshot_digest,
            timestamp_ns,
            manifest_digest,
            attestation_digest,
            parent_count,
            crate_count,
            module_count,
            asset_count,
            origin_count,
            crates_offset,
            modules_offset,
            assets_offset,
            origins_offset,
            module_paths,
            asset_paths,
            origin_paths,
        })
    }

    #[inline]
    pub const fn snapshot_digest(&self) -> SnapshotDigest {
        self.snapshot_digest
    }

    #[inline]
    pub const fn timestamp_ns(&self) -> u64 {
        self.timestamp_ns
    }

    #[inline]
    pub const fn manifest_digest(&self) -> ContentId {
        self.manifest_digest
    }

    #[inline]
    pub const fn attestation_digest(&self) -> Option<AttestationDigest> {
        self.attestation_digest
    }

    #[inline]
    pub const fn parent_count(&self) -> usize {
        self.parent_count
    }

    #[inline]
    pub const fn crate_count(&self) -> usize {
        self.crate_count
    }

    #[inline]
    pub const fn module_count(&self) -> usize {
        self.module_count
    }

    #[inline]
    pub const fn asset_count(&self) -> usize {
        self.asset_count
    }

    #[inline]
    pub const fn origin_count(&self) -> usize {
        self.origin_count
    }

    /// Returns the `idx`-th parent snapshot digest.
    pub fn parent(&self, idx: usize) -> Option<SnapshotDigest> {
        if idx >= self.parent_count {
            return None;
        }
        let off = SNAPSHOT_HEADER_SIZE.checked_add(idx.checked_mul(32)?)?;
        let arr = read_array_32(self.bytes, off).ok()?;
        Some(SnapshotDigest(arr))
    }

    /// Iterates over all crates in sorted order.
    pub fn crates(&self) -> SnapshotCratesIter<'b> {
        SnapshotCratesIter {
            bytes: self.bytes,
            cursor: self.crates_offset,
            remaining: self.crate_count,
        }
    }

    /// Iterates over all Rust modules in sorted relative-path order.
    pub fn modules(&self) -> SnapshotModulesIter<'b> {
        SnapshotModulesIter {
            bytes: self.bytes,
            cursor: self.modules_offset,
            remaining: self.module_count,
        }
    }

    /// Iterates over all non-Rust assets in sorted relative-path order.
    pub fn assets(&self) -> SnapshotAssetsIter<'b> {
        SnapshotAssetsIter {
            bytes: self.bytes,
            cursor: self.assets_offset,
            remaining: self.asset_count,
        }
    }

    /// Iterates over all `--preserve-untouched` origin entries.
    pub fn origin_map(&self) -> SnapshotOriginsIter<'b> {
        SnapshotOriginsIter {
            bytes: self.bytes,
            cursor: self.origins_offset,
            remaining: self.origin_count,
        }
    }

    /// Finds a Rust module by its normalized relative path.
    pub fn module_at_path(&self, path: &str) -> Option<SnapshotModuleRow<'b>> {
        let cursor = usize::try_from(self.module_paths.get(path.as_bytes())?).ok()?;
        SnapshotModulesIter { bytes: self.bytes, cursor, remaining: 1 }.next()
    }

    /// Finds an asset by its normalized relative path.
    pub fn asset_at_path(&self, path: &str) -> Option<SnapshotAssetRow<'b>> {
        let cursor = usize::try_from(self.asset_paths.get(path.as_bytes())?).ok()?;
        SnapshotAssetsIter { bytes: self.bytes, cursor, remaining: 1 }.next()
    }

    /// Finds an origin blob by its normalized relative path.
    pub fn origin_at_path(&self, path: &str) -> Option<SnapshotOriginRow<'b>> {
        let cursor = usize::try_from(self.origin_paths.get(path.as_bytes())?).ok()?;
        SnapshotOriginsIter { bytes: self.bytes, cursor, remaining: 1 }.next()
    }

    /// Iterates over modules whose relative paths begin with `prefix`.
    pub fn modules_with_prefix(&self, prefix: &str) -> impl Iterator<Item = SnapshotModuleRow<'b>> + use<'b> {
        let bytes = self.bytes;
        let mut paths = self.module_paths.prefix_iter(prefix.as_bytes());
        core::iter::from_fn(move || {
            let (_, offset) = paths.next()?;
            let cursor = usize::try_from(offset).ok()?;
            SnapshotModulesIter { bytes, cursor, remaining: 1 }.next()
        })
    }

    #[inline]
    pub const fn as_bytes(&self) -> &'b [u8] {
        self.bytes
    }
}

/// Zero-copy iterator over `BZSN01` crate rows.
#[derive(Clone, Debug)]
pub struct SnapshotCratesIter<'b> {
    bytes: &'b [u8],
    cursor: usize,
    remaining: usize,
}

impl<'b> Iterator for SnapshotCratesIter<'b> {
    type Item = SnapshotCrateRow<'b>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.remaining == 0 {
            return None;
        }
        let name_len = read_u32_le(self.bytes, self.cursor).ok()? as usize;
        let module_count = read_u32_le(self.bytes, self.cursor + 4).ok()?;
        let root_tree = TreeDigest(read_array_32(self.bytes, self.cursor + 8).ok()?);
        let start = self.cursor + 40;
        let end = start + name_len;
        let crate_name = core::str::from_utf8(self.bytes.get(start..end)?).ok()?;
        self.cursor = align_up_8(end).ok()?;
        self.remaining -= 1;
        Some(SnapshotCrateRow { crate_name, root_tree, module_count })
    }
}

/// Zero-copy iterator over `BZSN01` module rows.
#[derive(Clone, Debug)]
pub struct SnapshotModulesIter<'b> {
    bytes: &'b [u8],
    cursor: usize,
    remaining: usize,
}

impl<'b> Iterator for SnapshotModulesIter<'b> {
    type Item = SnapshotModuleRow<'b>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.remaining == 0 {
            return None;
        }
        let path_len = read_u32_le(self.bytes, self.cursor).ok()? as usize;
        let module_digest = ModuleDigest(read_array_32(self.bytes, self.cursor + 8).ok()?);
        let tree_digest = TreeDigest(read_array_32(self.bytes, self.cursor + 40).ok()?);
        let start = self.cursor + 72;
        let end = start + path_len;
        let rel_path = core::str::from_utf8(self.bytes.get(start..end)?).ok()?;
        self.cursor = align_up_8(end).ok()?;
        self.remaining -= 1;
        Some(SnapshotModuleRow { rel_path, module_digest, tree_digest })
    }
}

/// Zero-copy iterator over `BZSN01` asset rows.
#[derive(Clone, Debug)]
pub struct SnapshotAssetsIter<'b> {
    bytes: &'b [u8],
    cursor: usize,
    remaining: usize,
}

impl<'b> Iterator for SnapshotAssetsIter<'b> {
    type Item = SnapshotAssetRow<'b>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.remaining == 0 {
            return None;
        }
        let path_len = read_u32_le(self.bytes, self.cursor).ok()? as usize;
        let byte_len = read_u64_le(self.bytes, self.cursor + 8).ok()?;
        let content_id = ContentId(read_array_32(self.bytes, self.cursor + 16).ok()?);
        let start = self.cursor + 48;
        let end = start + path_len;
        let rel_path = core::str::from_utf8(self.bytes.get(start..end)?).ok()?;
        self.cursor = align_up_8(end).ok()?;
        self.remaining -= 1;
        Some(SnapshotAssetRow { rel_path, content_id, byte_len })
    }
}

/// Zero-copy iterator over `BZSN01` origin-map rows.
#[derive(Clone, Debug)]
pub struct SnapshotOriginsIter<'b> {
    bytes: &'b [u8],
    cursor: usize,
    remaining: usize,
}

impl<'b> Iterator for SnapshotOriginsIter<'b> {
    type Item = SnapshotOriginRow<'b>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.remaining == 0 {
            return None;
        }
        let path_len = read_u32_le(self.bytes, self.cursor).ok()? as usize;
        let original_bytes_id = ContentId(read_array_32(self.bytes, self.cursor + 8).ok()?);
        let start = self.cursor + 40;
        let end = start + path_len;
        let rel_path = core::str::from_utf8(self.bytes.get(start..end)?).ok()?;
        self.cursor = align_up_8(end).ok()?;
        self.remaining -= 1;
        Some(SnapshotOriginRow { rel_path, original_bytes_id })
    }
}

// ---------------------------------------------------------------------------
// 4. BZAT01 Ed25519 Attestation Record
// ---------------------------------------------------------------------------

/// Input for signing and encoding a `BZAT01` Ed25519 attestation record.
#[derive(Clone, Copy, Debug)]
pub struct AttestationInput<'a> {
    pub snapshot_digest: SnapshotDigest,
    pub prev_attestation: AttestationDigest,
    pub verdict: CommandVerdict,
    pub sandbox_policy: SandboxPolicy,
    pub timestamp_ns: u64,
    pub command: &'a str,
    pub tested_nodes: &'a [NodeDigest],
}

fn build_attestation_preimage(
    snapshot_digest: SnapshotDigest,
    prev_attestation: AttestationDigest,
    signer_pubkey: &[u8; 32],
    verdict: CommandVerdict,
    sandbox_policy: SandboxPolicy,
    timestamp_ns: u64,
    command: &[u8],
    sorted_nodes: &[NodeDigest],
) -> Result<CompactVec<u8>, CodeDbError>
using alloc: Alloc<'_> {
    let cap = 16 + 32 + 32 + 32 + 2 + 8 + 4 + command.len() + 4 + sorted_nodes.len() * 32;
    let mut pre = LinearGuard::new(
        CompactVec::try_with_capacity(cap).map_err(|_| CodeDbError::AllocFailure)?,
        move |v: CompactVec<u8>| v.drop_with(alloc),
    );
    push_cap_bytes(&mut pre, DOMAIN_ATTESTATION_SIG)?;
    push_cap_bytes(&mut pre, snapshot_digest.as_bytes())?;
    push_cap_bytes(&mut pre, prev_attestation.as_bytes())?;
    push_cap_bytes(&mut pre, signer_pubkey)?;
    push_cap_bytes(&mut pre, &[verdict.as_u8(), sandbox_policy.as_u8()])?;
    push_cap_bytes(&mut pre, &timestamp_ns.to_le_bytes())?;
    let cmd_len = u32::try_from(command.len()).map_err(|_| CodeDbError::LengthOverflow)?;
    let node_count = u32::try_from(sorted_nodes.len()).map_err(|_| CodeDbError::LengthOverflow)?;
    push_cap_bytes(&mut pre, &cmd_len.to_le_bytes())?;
    push_cap_bytes(&mut pre, command)?;
    push_cap_bytes(&mut pre, &node_count.to_le_bytes())?;
    for n in sorted_nodes {
        push_cap_bytes(&mut pre, n.as_bytes())?;
    }
    Ok(LinearGuard::dismiss(pre))
}

/// Signs with `signing_key` (reusing [`blaze_git::ssh_sign::Ed25519SigningKey`]) and encodes one
/// canonical, 8-byte-aligned `BZAT01` Ed25519 attestation record.
pub fn encode_attestation_record<'id, A: Allocator>(
    input: &AttestationInput<'_>,
    signing_key: &Ed25519SigningKey,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(AttestationDigest, UnmanagedVec<'id, u8>), CodeDbError> {
    let erased = Erased::new(alloc.alloc());
    let alloc_cap = erased.handle();
    let mut nodes = LinearGuard::new(
        with alloc = alloc_cap { CompactVec::try_from_slice(input.tested_nodes) }
            .map_err(|_| CodeDbError::AllocFailure)?,
        move |v: CompactVec<NodeDigest>| v.drop_with(alloc_cap),
    );
    nodes.as_mut_slice().sort_unstable();
    // Deduplicate sorted nodes.
    let mut write = 0usize;
    for read in 0..nodes.len() {
        let cur = nodes[read];
        if write == 0 || nodes[write - 1] != cur {
            nodes[write] = cur;
            write += 1;
        }
    }
    nodes.truncate(write);

    let signer_pubkey = *signing_key.public_key();
    let preimage = LinearGuard::new(
        with alloc = alloc_cap {
            build_attestation_preimage(
                input.snapshot_digest,
                input.prev_attestation,
                &signer_pubkey,
                input.verdict,
                input.sandbox_policy,
                input.timestamp_ns,
                input.command.as_bytes(),
                nodes.as_slice(),
            )
        }?,
        move |v: CompactVec<u8>| v.drop_with(alloc_cap),
    );
    let signature = signing_key.sign(preimage.as_slice());

    let cmd_bytes = input.command.as_bytes();
    let cmd_len = u32::try_from(cmd_bytes.len()).map_err(|_| CodeDbError::LengthOverflow)?;
    let node_count = u32::try_from(nodes.len()).map_err(|_| CodeDbError::LengthOverflow)?;
    let cmd_padded = align_up_8(cmd_bytes.len())?;
    let nodes_bytes = nodes.len().checked_mul(32).ok_or(CodeDbError::LengthOverflow)?;
    let total_len = ATTESTATION_HEADER_SIZE
        .checked_add(cmd_padded)
        .and_then(|n| n.checked_add(nodes_bytes))
        .ok_or(CodeDbError::LengthOverflow)?;
    let total_len_u64 = u64::try_from(total_len).map_err(|_| CodeDbError::LengthOverflow)?;

    let mut dig = Hasher::new_derive_key(DOMAIN_ATTESTATION_DIGEST);
    dig.update(preimage.as_slice());
    dig.update(&signature);
    let att_digest = AttestationDigest(dig.finalize());

    let mut out = LinearGuard::new(
        alloc_vec(alloc, total_len)?,
        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
    );
    push_bytes(&mut out, &ATTESTATION_MAGIC, alloc)?; // 0..8
    push_bytes(&mut out, &ATTESTATION_VERSION.to_le_bytes(), alloc)?; // 8..12
    push_bytes(&mut out, &[input.verdict.as_u8(), input.sandbox_policy.as_u8(), 0, 0], alloc)?; // 12..16
    push_bytes(&mut out, att_digest.as_bytes(), alloc)?; // 16..48
    push_bytes(&mut out, input.snapshot_digest.as_bytes(), alloc)?; // 48..80
    push_bytes(&mut out, input.prev_attestation.as_bytes(), alloc)?; // 80..112
    push_bytes(&mut out, &signer_pubkey, alloc)?; // 112..144
    push_bytes(&mut out, &ATTESTATION_NAMESPACE, alloc)?; // 144..160
    push_bytes(&mut out, &input.timestamp_ns.to_le_bytes(), alloc)?; // 160..168
    push_bytes(&mut out, &node_count.to_le_bytes(), alloc)?; // 168..172
    push_bytes(&mut out, &cmd_len.to_le_bytes(), alloc)?; // 172..176
    push_bytes(&mut out, &total_len_u64.to_le_bytes(), alloc)?; // 176..184
    push_bytes(&mut out, &signature, alloc)?; // 184..248
    push_padded_8(&mut out, cmd_bytes, alloc)?;
    for n in nodes.as_slice() {
        push_bytes(&mut out, n.as_bytes(), alloc)?;
    }

    Ok((att_digest, LinearGuard::dismiss(out)))
}

/// Proof-carrying zero-copy view over a verified `BZAT01` Ed25519 attestation record (Rule 74).
#[derive(Clone, Copy, Debug)]
pub struct VerifiedAttestation<'b> {
    bytes: &'b [u8],
    attestation_digest: AttestationDigest,
    snapshot_digest: SnapshotDigest,
    prev_attestation: AttestationDigest,
    signer_pubkey: [u8; 32],
    verdict: CommandVerdict,
    sandbox_policy: SandboxPolicy,
    timestamp_ns: u64,
    signature: [u8; 64],
    command: &'b str,
    nodes_bytes: &'b [u8],
}

impl<'b> VerifiedAttestation<'b> {
    /// Verifies `bytes` once (magic, alignment, namespace, digest, AND Ed25519 signature via
    /// `bstd::crypto::ed25519::verify`).
    pub fn open<'id, A: Allocator>(
        bytes: &'b [u8],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<VerifiedAttestation<'b>, CodeDbError> {
        Self::open_planted(bytes, alloc, NoPlant)
    }

    /// [`VerifiedAttestation::open`] with a typed [`Planted`] fault seam for DST negative controls.
    pub fn open_planted<'id, A: Allocator>(
        bytes: &'b [u8],
        alloc: &BrandedAlloc<'id, A>,
        plant: impl Planted<CodeDbPlant>,
    ) -> Result<VerifiedAttestation<'b>, CodeDbError> {
        if bytes.len() < ATTESTATION_HEADER_SIZE {
            return Err(CodeDbError::Truncated);
        }
        if !bytes.len().is_multiple_of(8) {
            return Err(CodeDbError::UnalignedLength { len: bytes.len() });
        }
        if bytes.get(0..8) != Some(&ATTESTATION_MAGIC) {
            return Err(CodeDbError::BadMagic);
        }
        let version = read_u32_le(bytes, 8)?;
        if version != ATTESTATION_VERSION {
            return Err(CodeDbError::UnsupportedVersion { found: version });
        }
        let verdict_tag = *bytes.get(12).ok_or(CodeDbError::Truncated)?;
        let policy_tag = *bytes.get(13).ok_or(CodeDbError::Truncated)?;
        let verdict = CommandVerdict::from_u8(verdict_tag)
            .ok_or(CodeDbError::InvalidTag { what: "CommandVerdict", tag: verdict_tag })?;
        let sandbox_policy = SandboxPolicy::from_u8(policy_tag)
            .ok_or(CodeDbError::InvalidTag { what: "SandboxPolicy", tag: policy_tag })?;
        check_zero_bytes(
            bytes.get(14..16).ok_or(CodeDbError::Truncated)?,
            CodeDbError::NonZeroReserved,
        )?;

        let attestation_digest = AttestationDigest(read_array_32(bytes, 16)?);
        let snapshot_digest = SnapshotDigest(read_array_32(bytes, 48)?);
        let prev_attestation = AttestationDigest(read_array_32(bytes, 80)?);
        let signer_pubkey = read_array_32(bytes, 112)?;
        if bytes.get(144..160) != Some(&ATTESTATION_NAMESPACE) {
            return Err(CodeDbError::BadAttestationNamespace);
        }
        let timestamp_ns = read_u64_le(bytes, 160)?;
        let node_count =
            usize::try_from(read_u32_le(bytes, 168)?).map_err(|_| CodeDbError::LengthOverflow)?;
        let cmd_len =
            usize::try_from(read_u32_le(bytes, 172)?).map_err(|_| CodeDbError::LengthOverflow)?;
        let declared_total = read_u64_le(bytes, 176)?;
        if declared_total != bytes.len() as u64 {
            return Err(CodeDbError::LengthMismatch {
                declared: declared_total,
                actual: bytes.len(),
            });
        }
        let signature = read_array_64(bytes, 184)?;

        let cmd_start = ATTESTATION_HEADER_SIZE;
        let cmd_end = cmd_start.checked_add(cmd_len).ok_or(CodeDbError::LengthOverflow)?;
        let nodes_start = align_up_8(cmd_end)?;
        let nodes_len = node_count.checked_mul(32).ok_or(CodeDbError::LengthOverflow)?;
        let nodes_end = nodes_start.checked_add(nodes_len).ok_or(CodeDbError::LengthOverflow)?;
        if nodes_end != bytes.len() {
            return Err(CodeDbError::LengthMismatch {
                declared: nodes_end as u64,
                actual: bytes.len(),
            });
        }

        let cmd_slice = bytes.get(cmd_start..cmd_end).ok_or(CodeDbError::Truncated)?;
        check_zero_bytes(
            bytes.get(cmd_end..nodes_start).ok_or(CodeDbError::Truncated)?,
            CodeDbError::NonZeroPadding,
        )?;
        let command = core::str::from_utf8(cmd_slice).map_err(|_| CodeDbError::InvalidUtf8)?;
        let nodes_bytes = bytes.get(nodes_start..nodes_end).ok_or(CodeDbError::Truncated)?;

        let erased = Erased::new(alloc.alloc());
        let alloc_cap = erased.handle();
        let mut parsed_nodes = LinearGuard::new(
            with alloc = alloc_cap { CompactVec::try_with_capacity(node_count) }
                .map_err(|_| CodeDbError::AllocFailure)?,
            move |v: CompactVec<NodeDigest>| v.drop_with(alloc_cap),
        );
        let mut prev_node: Option<NodeDigest> = None;
        for chunk in nodes_bytes.chunks_exact(32) {
            let arr: [u8; 32] = chunk.try_into().map_err(|_| CodeDbError::Truncated)?;
            let nd = NodeDigest(arr);
            if let Some(prev) = prev_node
                && prev >= nd
            {
                return Err(CodeDbError::NotStrictlySorted);
            }
            prev_node = Some(nd);
            with alloc = alloc_cap { parsed_nodes.try_push(nd) }.map_err(|_| CodeDbError::AllocFailure)?;
        }

        let preimage = LinearGuard::new(
            with alloc = alloc_cap {
                build_attestation_preimage(
                    snapshot_digest,
                    prev_attestation,
                    &signer_pubkey,
                    verdict,
                    sandbox_policy,
                    timestamp_ns,
                    cmd_slice,
                    parsed_nodes.as_slice(),
                )
            }?,
            move |v: CompactVec<u8>| v.drop_with(alloc_cap),
        );

        if !plant.has(CodeDbPlant::SkipAttestationVerify) {
            let mut dig = Hasher::new_derive_key(DOMAIN_ATTESTATION_DIGEST);
            dig.update(preimage.as_slice());
            dig.update(&signature);
            if AttestationDigest(dig.finalize()) != attestation_digest {
                return Err(CodeDbError::DigestMismatch { what: "BZAT01" });
            }
            ed25519::verify(&signer_pubkey, preimage.as_slice(), &signature)
                .map_err(CodeDbError::InvalidSignature)?;
        }

        Ok(VerifiedAttestation {
            bytes,
            attestation_digest,
            snapshot_digest,
            prev_attestation,
            signer_pubkey,
            verdict,
            sandbox_policy,
            timestamp_ns,
            signature,
            command,
            nodes_bytes,
        })
    }

    #[inline]
    pub const fn attestation_digest(&self) -> AttestationDigest {
        self.attestation_digest
    }

    #[inline]
    pub const fn snapshot_digest(&self) -> SnapshotDigest {
        self.snapshot_digest
    }

    #[inline]
    pub const fn prev_attestation(&self) -> AttestationDigest {
        self.prev_attestation
    }

    #[inline]
    pub const fn signer_pubkey(&self) -> &[u8; 32] {
        &self.signer_pubkey
    }

    #[inline]
    pub const fn verdict(&self) -> CommandVerdict {
        self.verdict
    }

    #[inline]
    pub const fn sandbox_policy(&self) -> SandboxPolicy {
        self.sandbox_policy
    }

    #[inline]
    pub const fn timestamp_ns(&self) -> u64 {
        self.timestamp_ns
    }

    #[inline]
    pub const fn signature(&self) -> &[u8; 64] {
        &self.signature
    }

    #[inline]
    pub const fn command(&self) -> &'b str {
        self.command
    }

    #[inline]
    pub const fn tested_node_count(&self) -> usize {
        self.nodes_bytes.len() / 32
    }

    /// Returns the `idx`-th tested [`NodeDigest`].
    pub fn tested_node(&self, idx: usize) -> Option<NodeDigest> {
        let start = idx.checked_mul(32)?;
        let arr: [u8; 32] = self.nodes_bytes.get(start..start + 32)?.try_into().ok()?;
        Some(NodeDigest(arr))
    }

    /// Binary-searches whether `node` is covered by this attestation (`O(log N)`).
    pub fn covers_node(&self, node: NodeDigest) -> bool {
        let mut lo = 0usize;
        let mut hi = self.tested_node_count();
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            match self.tested_node(mid) {
                Some(cur) if cur == node => return true,
                Some(cur) if cur < node => lo = mid + 1,
                _ => hi = mid,
            }
        }
        false
    }

    #[inline]
    pub const fn as_bytes(&self) -> &'b [u8] {
        self.bytes
    }
}

// ---------------------------------------------------------------------------
// 5. BZIX01 Persisted 256-Bucket Content Index Record
// ---------------------------------------------------------------------------

/// One row of the persisted content-addressed slab index (`BZIX01`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct IndexRow {
    pub digest: [u8; 32],
    pub kind: RecordKind,
    pub byte_len: u32,
    pub slab_offset: u64,
}

pub(crate) fn sort_and_dedup_index(rows: &mut CompactVec<IndexRow>) {
    rows.as_mut_slice().sort_unstable_by(|a, b| a.digest.cmp(&b.digest).then(a.kind.cmp(&b.kind)));
    let mut write = 0usize;
    for read in 0..rows.len() {
        let cur = rows[read];
        if write > 0
            && rows[write - 1].digest == cur.digest
            && rows[write - 1].kind == cur.kind
        {
            rows[write - 1] = cur;
        } else {
            rows[write] = cur;
            write += 1;
        }
    }
    rows.truncate(write);
}

/// Encodes a sorted `BZIX01` 256-bucket fanout index record.
pub fn encode_index_record<'id, A: Allocator>(
    rows: &[IndexRow],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedVec<'id, u8>, CodeDbError> {
    let erased = Erased::new(alloc.alloc());
    let alloc_cap = erased.handle();
    let mut sorted = LinearGuard::new(
        with alloc = alloc_cap { CompactVec::try_from_slice(rows) }
            .map_err(|_| CodeDbError::AllocFailure)?,
        move |v: CompactVec<IndexRow>| v.drop_with(alloc_cap),
    );
    sort_and_dedup_index(&mut sorted);

    let count_u32 = u32::try_from(sorted.len()).map_err(|_| CodeDbError::LengthOverflow)?;
    let rows_bytes = sorted.len().checked_mul(INDEX_ROW_SIZE).ok_or(CodeDbError::LengthOverflow)?;
    let total_len = INDEX_HEADER_SIZE.checked_add(rows_bytes).ok_or(CodeDbError::LengthOverflow)?;
    let total_len_u64 = u64::try_from(total_len).map_err(|_| CodeDbError::LengthOverflow)?;

    let mut fanout = [0u32; 256];
    let mut count_so_far: u32 = 0;
    let mut cur_bucket: usize = 0;
    for row in sorted.as_slice() {
        let b = usize::from(row.digest[0]);
        while cur_bucket < b {
            fanout[cur_bucket] = count_so_far;
            cur_bucket += 1;
        }
        count_so_far = count_so_far.saturating_add(1);
    }
    while cur_bucket < 256 {
        fanout[cur_bucket] = count_so_far;
        cur_bucket += 1;
    }

    let mut out = LinearGuard::new(
        alloc_vec(alloc, total_len)?,
        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
    );
    push_bytes(&mut out, &INDEX_MAGIC, alloc)?; // 0..8
    push_bytes(&mut out, &INDEX_VERSION.to_le_bytes(), alloc)?; // 8..12
    push_bytes(&mut out, &count_u32.to_le_bytes(), alloc)?; // 12..16
    push_bytes(&mut out, &total_len_u64.to_le_bytes(), alloc)?; // 16..24
    push_bytes(&mut out, &0u64.to_le_bytes(), alloc)?; // 24..32 reserved
    push_bytes(&mut out, &[0u8; 32], alloc)?; // 32..64 checksum placeholder
    for f in fanout {
        push_bytes(&mut out, &f.to_le_bytes(), alloc)?;
    }
    for row in sorted.as_slice() {
        push_bytes(&mut out, &row.digest, alloc)?;
        push_bytes(&mut out, &[row.kind.as_u8(), 0, 0, 0], alloc)?;
        push_bytes(&mut out, &row.byte_len.to_le_bytes(), alloc)?;
        push_bytes(&mut out, &row.slab_offset.to_le_bytes(), alloc)?;
    }

    let mut csum = Hasher::new_derive_key(DOMAIN_INDEX_CHECKSUM);
    csum.update(out.as_slice().get(0..32).ok_or(CodeDbError::Truncated)?);
    csum.update(out.as_slice().get(64..).ok_or(CodeDbError::Truncated)?);
    let checksum = csum.finalize();
    if let Some(slot) = out.as_mut_slice().get_mut(32..64) {
        slot.copy_from_slice(&checksum);
    }

    Ok(LinearGuard::dismiss(out))
}

/// Proof-carrying zero-copy view over a verified `BZIX01` content index record.
#[derive(Clone, Copy, Debug)]
pub struct VerifiedIndexRecord<'b> {
    bytes: &'b [u8],
    count: usize,
}

impl<'b> VerifiedIndexRecord<'b> {
    pub fn open(bytes: &'b [u8]) -> Result<VerifiedIndexRecord<'b>, CodeDbError> {
        if bytes.len() < INDEX_HEADER_SIZE {
            return Err(CodeDbError::Truncated);
        }
        if !bytes.len().is_multiple_of(8) {
            return Err(CodeDbError::UnalignedLength { len: bytes.len() });
        }
        if bytes.get(0..8) != Some(&INDEX_MAGIC) {
            return Err(CodeDbError::BadMagic);
        }
        let version = read_u32_le(bytes, 8)?;
        if version != INDEX_VERSION {
            return Err(CodeDbError::UnsupportedVersion { found: version });
        }
        let count =
            usize::try_from(read_u32_le(bytes, 12)?).map_err(|_| CodeDbError::LengthOverflow)?;
        let declared_total = read_u64_le(bytes, 16)?;
        if declared_total != bytes.len() as u64 {
            return Err(CodeDbError::LengthMismatch {
                declared: declared_total,
                actual: bytes.len(),
            });
        }
        if read_u64_le(bytes, 24)? != 0 {
            return Err(CodeDbError::NonZeroReserved);
        }
        let expected_len = count
            .checked_mul(INDEX_ROW_SIZE)
            .and_then(|n| n.checked_add(INDEX_HEADER_SIZE))
            .ok_or(CodeDbError::LengthOverflow)?;
        if expected_len != bytes.len() {
            return Err(CodeDbError::LengthMismatch {
                declared: expected_len as u64,
                actual: bytes.len(),
            });
        }
        let declared_csum = read_array_32(bytes, 32)?;
        let mut csum = Hasher::new_derive_key(DOMAIN_INDEX_CHECKSUM);
        csum.update(bytes.get(0..32).ok_or(CodeDbError::Truncated)?);
        csum.update(bytes.get(64..).ok_or(CodeDbError::Truncated)?);
        if csum.finalize() != declared_csum {
            return Err(CodeDbError::ChecksumMismatch { what: "BZIX01" });
        }
        Ok(VerifiedIndexRecord { bytes, count })
    }

    #[inline]
    pub const fn len(&self) -> usize {
        self.count
    }

    pub fn get(&self, idx: usize) -> Result<IndexRow, CodeDbError> {
        if idx >= self.count {
            return Err(CodeDbError::Truncated);
        }
        let off = INDEX_HEADER_SIZE + idx * INDEX_ROW_SIZE;
        let digest = read_array_32(self.bytes, off)?;
        let tag = *self.bytes.get(off + 32).ok_or(CodeDbError::Truncated)?;
        let kind =
            RecordKind::from_u8(tag).ok_or(CodeDbError::InvalidTag { what: "RecordKind", tag })?;
        check_zero_bytes(
            self.bytes.get(off + 33..off + 36).ok_or(CodeDbError::Truncated)?,
            CodeDbError::NonZeroReserved,
        )?;
        let byte_len = read_u32_le(self.bytes, off + 36)?;
        let slab_offset = read_u64_le(self.bytes, off + 40)?;
        Ok(IndexRow { digest, kind, byte_len, slab_offset })
    }
}

// ---------------------------------------------------------------------------
// 6. BZRF01 Persisted Branch/Ref Table Record
// ---------------------------------------------------------------------------

/// One branch/ref row inside `BZRF01`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RefRow<'a> {
    pub name: &'a str,
    pub target: SnapshotDigest,
}

/// Encodes a sorted `BZRF01` refs table record.
pub fn encode_refs_record<'id, A: Allocator>(
    refs: &[RefRow<'_>],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedVec<'id, u8>, CodeDbError> {
    let erased = Erased::new(alloc.alloc());
    let alloc_cap = erased.handle();
    let mut order = LinearGuard::new(
        with alloc = alloc_cap { CompactVec::try_with_capacity(refs.len()) }
            .map_err(|_| CodeDbError::AllocFailure)?,
        move |v: CompactVec<usize>| v.drop_with(alloc_cap),
    );
    for (i, r) in refs.iter().enumerate() {
        validate_ref_name(r.name)?;
        with alloc = alloc_cap { order.try_push(i) }.map_err(|_| CodeDbError::AllocFailure)?;
    }
    order.as_mut_slice().sort_unstable_by(|&a, &b| refs[a].name.cmp(refs[b].name));
    for pair in order.as_slice().windows(2) {
        if refs[pair[0]].name == refs[pair[1]].name {
            return Err(CodeDbError::NotStrictlySorted);
        }
    }

    let mut body = LinearGuard::new(
        with alloc = alloc_cap { CompactVec::try_with_capacity(refs.len() * 48) }
            .map_err(|_| CodeDbError::AllocFailure)?,
        move |v: CompactVec<u8>| v.drop_with(alloc_cap),
    );
    with alloc = alloc_cap {
        for &idx in order.as_slice() {
            let r = refs[idx];
            let name_len = u32::try_from(r.name.len()).map_err(|_| CodeDbError::LengthOverflow)?;
            push_cap_bytes(&mut body, &name_len.to_le_bytes())?;
            push_cap_bytes(&mut body, &0u32.to_le_bytes())?;
            push_cap_bytes(&mut body, r.target.as_bytes())?;
            push_cap_padded_8(&mut body, r.name.as_bytes())?;
        }
    }

    let count = u32::try_from(order.len()).map_err(|_| CodeDbError::LengthOverflow)?;
    let total_len = REFS_HEADER_SIZE.checked_add(body.len()).ok_or(CodeDbError::LengthOverflow)?;
    let total_len_u64 = u64::try_from(total_len).map_err(|_| CodeDbError::LengthOverflow)?;

    let mut out = LinearGuard::new(
        alloc_vec(alloc, total_len)?,
        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
    );
    push_bytes(&mut out, &REFS_MAGIC, alloc)?; // 0..8
    push_bytes(&mut out, &REFS_VERSION.to_le_bytes(), alloc)?; // 8..12
    push_bytes(&mut out, &count.to_le_bytes(), alloc)?; // 12..16
    push_bytes(&mut out, &total_len_u64.to_le_bytes(), alloc)?; // 16..24
    push_bytes(&mut out, &[0u8; 32], alloc)?; // 24..56 checksum placeholder
    push_bytes(&mut out, body.as_slice(), alloc)?;

    let mut csum = Hasher::new_derive_key(DOMAIN_REFS_CHECKSUM);
    csum.update(out.as_slice().get(0..24).ok_or(CodeDbError::Truncated)?);
    csum.update(out.as_slice().get(REFS_HEADER_SIZE..).ok_or(CodeDbError::Truncated)?);
    let checksum = csum.finalize();
    if let Some(slot) = out.as_mut_slice().get_mut(24..56) {
        slot.copy_from_slice(&checksum);
    }

    Ok(LinearGuard::dismiss(out))
}

/// Proof-carrying zero-copy view over a verified `BZRF01` refs table record.
#[derive(Clone, Copy, Debug)]
pub struct VerifiedRefsRecord<'b> {
    bytes: &'b [u8],
    count: usize,
}

impl<'b> VerifiedRefsRecord<'b> {
    pub fn open(bytes: &'b [u8]) -> Result<VerifiedRefsRecord<'b>, CodeDbError> {
        if bytes.len() < REFS_HEADER_SIZE {
            return Err(CodeDbError::Truncated);
        }
        if !bytes.len().is_multiple_of(8) {
            return Err(CodeDbError::UnalignedLength { len: bytes.len() });
        }
        if bytes.get(0..8) != Some(&REFS_MAGIC) {
            return Err(CodeDbError::BadMagic);
        }
        let version = read_u32_le(bytes, 8)?;
        if version != REFS_VERSION {
            return Err(CodeDbError::UnsupportedVersion { found: version });
        }
        let count =
            usize::try_from(read_u32_le(bytes, 12)?).map_err(|_| CodeDbError::LengthOverflow)?;
        let declared_total = read_u64_le(bytes, 16)?;
        if declared_total != bytes.len() as u64 {
            return Err(CodeDbError::LengthMismatch {
                declared: declared_total,
                actual: bytes.len(),
            });
        }
        let declared_csum = read_array_32(bytes, 24)?;
        let mut csum = Hasher::new_derive_key(DOMAIN_REFS_CHECKSUM);
        csum.update(bytes.get(0..24).ok_or(CodeDbError::Truncated)?);
        csum.update(bytes.get(REFS_HEADER_SIZE..).ok_or(CodeDbError::Truncated)?);
        if csum.finalize() != declared_csum {
            return Err(CodeDbError::ChecksumMismatch { what: "BZRF01" });
        }

        let mut cur = REFS_HEADER_SIZE;
        let mut prev: Option<&str> = None;
        for _ in 0..count {
            let name_len =
                usize::try_from(read_u32_le(bytes, cur)?).map_err(|_| CodeDbError::LengthOverflow)?;
            if read_u32_le(bytes, cur + 4)? != 0 {
                return Err(CodeDbError::NonZeroReserved);
            }
            let start = cur.checked_add(40).ok_or(CodeDbError::LengthOverflow)?;
            let end = start.checked_add(name_len).ok_or(CodeDbError::LengthOverflow)?;
            let padded = align_up_8(end)?;
            let name = core::str::from_utf8(bytes.get(start..end).ok_or(CodeDbError::Truncated)?)
                .map_err(|_| CodeDbError::InvalidUtf8)?;
            validate_ref_name(name)?;
            check_zero_bytes(
                bytes.get(end..padded).ok_or(CodeDbError::Truncated)?,
                CodeDbError::NonZeroPadding,
            )?;
            if let Some(p) = prev
                && p >= name
            {
                return Err(CodeDbError::NotStrictlySorted);
            }
            prev = Some(name);
            cur = padded;
        }
        if cur != bytes.len() {
            return Err(CodeDbError::LengthMismatch { declared: cur as u64, actual: bytes.len() });
        }
        Ok(VerifiedRefsRecord { bytes, count })
    }

    pub fn iter(&self) -> RefsIter<'b> {
        RefsIter { bytes: self.bytes, cursor: REFS_HEADER_SIZE, remaining: self.count }
    }
}

/// Zero-copy iterator over `BZRF01` ref rows.
#[derive(Clone, Debug)]
pub struct RefsIter<'b> {
    bytes: &'b [u8],
    cursor: usize,
    remaining: usize,
}

impl<'b> Iterator for RefsIter<'b> {
    type Item = RefRow<'b>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.remaining == 0 {
            return None;
        }
        let name_len = read_u32_le(self.bytes, self.cursor).ok()? as usize;
        let target = SnapshotDigest(read_array_32(self.bytes, self.cursor + 8).ok()?);
        let start = self.cursor + 40;
        let end = start + name_len;
        let name = core::str::from_utf8(self.bytes.get(start..end)?).ok()?;
        self.cursor = align_up_8(end).ok()?;
        self.remaining -= 1;
        Some(RefRow { name, target })
    }
}

// ---------------------------------------------------------------------------
// 7. BZBL01 Raw Asset Blob Record
// ---------------------------------------------------------------------------

/// Computes the domain-separated [`ContentId`] of a raw asset blob.
#[inline]
pub fn blob_content_id(payload: &[u8]) -> ContentId {
    ContentId(blaze_blake3::derive_key(DOMAIN_BLOB_DIGEST, payload))
}

/// Encodes one canonical, 8-byte-aligned `BZBL01` raw asset blob record.
pub fn encode_blob_record<'id, A: Allocator>(
    payload: &[u8],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(ContentId, UnmanagedVec<'id, u8>), CodeDbError> {
    let digest = blob_content_id(payload);
    let len_u32 = u32::try_from(payload.len()).map_err(|_| CodeDbError::LengthOverflow)?;
    let padded = align_up_8(payload.len())?;
    let total_len = BLOB_HEADER_SIZE.checked_add(padded).ok_or(CodeDbError::LengthOverflow)?;
    let total_len_u64 = u64::try_from(total_len).map_err(|_| CodeDbError::LengthOverflow)?;

    let mut out = LinearGuard::new(
        alloc_vec(alloc, total_len)?,
        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
    );
    push_bytes(&mut out, &BLOB_MAGIC, alloc)?; // 0..8
    push_bytes(&mut out, &BLOB_VERSION.to_le_bytes(), alloc)?; // 8..12
    push_bytes(&mut out, &len_u32.to_le_bytes(), alloc)?; // 12..16
    push_bytes(&mut out, &total_len_u64.to_le_bytes(), alloc)?; // 16..24
    push_bytes(&mut out, &digest.0, alloc)?; // 24..56
    push_padded_8(&mut out, payload, alloc)?;

    Ok((digest, LinearGuard::dismiss(out)))
}

/// Proof-carrying zero-copy view over a verified `BZBL01` raw asset blob record.
#[derive(Clone, Copy, Debug)]
pub struct VerifiedBlobRecord<'b> {
    digest: ContentId,
    payload: &'b [u8],
}

impl<'b> VerifiedBlobRecord<'b> {
    pub fn open(bytes: &'b [u8]) -> Result<VerifiedBlobRecord<'b>, CodeDbError> {
        if bytes.len() < BLOB_HEADER_SIZE {
            return Err(CodeDbError::Truncated);
        }
        if !bytes.len().is_multiple_of(8) {
            return Err(CodeDbError::UnalignedLength { len: bytes.len() });
        }
        if bytes.get(0..8) != Some(&BLOB_MAGIC) {
            return Err(CodeDbError::BadMagic);
        }
        let version = read_u32_le(bytes, 8)?;
        if version != BLOB_VERSION {
            return Err(CodeDbError::UnsupportedVersion { found: version });
        }
        let len =
            usize::try_from(read_u32_le(bytes, 12)?).map_err(|_| CodeDbError::LengthOverflow)?;
        let declared_total = read_u64_le(bytes, 16)?;
        if declared_total != bytes.len() as u64 {
            return Err(CodeDbError::LengthMismatch {
                declared: declared_total,
                actual: bytes.len(),
            });
        }
        let digest = ContentId(read_array_32(bytes, 24)?);
        let end = BLOB_HEADER_SIZE.checked_add(len).ok_or(CodeDbError::LengthOverflow)?;
        let padded = align_up_8(end)?;
        if padded != bytes.len() {
            return Err(CodeDbError::LengthMismatch {
                declared: padded as u64,
                actual: bytes.len(),
            });
        }
        let payload = bytes.get(BLOB_HEADER_SIZE..end).ok_or(CodeDbError::Truncated)?;
        check_zero_bytes(
            bytes.get(end..padded).ok_or(CodeDbError::Truncated)?,
            CodeDbError::NonZeroPadding,
        )?;
        if blob_content_id(payload) != digest {
            return Err(CodeDbError::DigestMismatch { what: "BZBL01" });
        }
        Ok(VerifiedBlobRecord { digest, payload })
    }

    #[inline]
    pub const fn digest(&self) -> ContentId {
        self.digest
    }

    #[inline]
    pub const fn payload(&self) -> &'b [u8] {
        self.payload
    }
}
