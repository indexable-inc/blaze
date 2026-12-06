//! Decentralized `O(Δ log N)` Merkle sync state machine, Ed25519 signed per-peer refs, and
//! conflict-free item-level semantic 3-way merge for `blaze-code-db`.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, **zero stored allocators**
//! with capability-threaded allocation and SoA / single-arena
//! record chunks (zero per-record `Vec<u8>` allocations).
//!
//! - [`SyncPeer<'id, P>`]: Transport-agnostic state machine emitting [`SyncStep`] / [`SyncMsg`]
//!   values that travel identically over QUIC, static HTTPS mirrors, SSH, or `SimNet`.
//! - [`SignedPeerRef<'id>`] + [`TrustPolicy<'id>`] + [`VerifiedPeerRef<'a>`]: Ed25519 signed
//!   per-peer refs (`<peer_pubkey_hex>/<branch>`), verified once on receipt (Rule 74) with
//!   monotonic sequence rollback protection.
//! - [`merge_snapshots`]: Item-grained 3-way semantic merge (`base`, `ours`, `theirs`) that
//!   auto-merges disjoint [`ItemKey`] edits in the same module with **0 conflicts**, reporting
//!   typed [`SemanticConflict`] ONLY when both peers modified the exact same item differently.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::fmt;
use core::marker::PhantomData;

use blaze_git::ssh_sign::Ed25519SigningKey;
use blaze_id::{ContentId, ItemKey};
use blaze_item_merkle::{
    ModuleTreeRecord, NodeDigest, TreeDigest, TreeEntry, VerifiedItemNode, VerifiedModuleTree,
};
use blaze_own::cap::{CompactString, CompactVec};
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{
    Alloc, Brand, BrandedAlloc, DropWith, Erased, LinearGuard, UnmanagedString, UnmanagedVec,
    replace_linear,
};
use bstd::block::BlockIoExt;
use bstd::crypto::ed25519;

use crate::format::{
    AttestationDigest, CodeDbError, ModuleDigest, ModuleRecordInput, RecordKind, SnapshotAssetRow,
    SnapshotCrateRow, SnapshotDigest, SnapshotInput, SnapshotModuleRow, VerifiedAttestation,
    VerifiedBlobRecord, VerifiedModuleRecord, VerifiedSnapshot, alloc_vec, encode_module_record,
    encode_snapshot_record, push_bytes, read_array_32, read_u32_le, read_u64_le, validate_ref_name,
};
use crate::ingest::{hex32_chars, push_hex32};
use crate::plant::CodeDbPlant;
use crate::store::{CodeDb, CodeDbTx};

/// Wire magic for Ed25519 signed peer refs (`BZSR01`).
pub const SIGNED_REF_MAGIC: [u8; 8] = *b"BZSR01\0\0";
/// Domain-separation namespace verified on every [`SignedPeerRef`] signature.
pub const SIGNED_REF_NAMESPACE: [u8; 16] = *b"blaze-sync-v1\0\0\0";
/// Wire magic for framed [`SyncMsg`] packets (`BZSM01`).
pub const SYNC_MSG_MAGIC: [u8; 8] = *b"BZSM01\0\0";

/// Explicit resource bounds enforced by [`SyncPeer`] (Rule 18 bounded progress).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SyncLimits {
    /// Maximum outbound sync turns before halting with a bounded error.
    pub max_rounds: u32,
    /// Maximum missing record digests requested in one `WantNodes` message.
    pub max_want_batch: usize,
    /// Maximum records packed into one `RecordChunk` response.
    pub max_chunk_records: usize,
    /// Maximum payload bytes packed into one `RecordChunk` response.
    pub max_chunk_bytes: usize,
}

impl SyncLimits {
    pub const DEFAULT: SyncLimits = SyncLimits {
        max_rounds: 512,
        max_want_batch: 64,
        max_chunk_records: 32,
        max_chunk_bytes: 512 * 1024,
    };
}

// ---------------------------------------------------------------------------
// 1. Ed25519 Signed Per-Peer Refs & TrustPolicy (verify-once, Rule 74)
// ---------------------------------------------------------------------------

/// Local trust policy deciding which peer Ed25519 public keys may publish signed refs.
///
/// Stores **no allocator** (`24` bytes on 64-bit).
#[blaze::linear]
pub struct TrustPolicy<'id> {
    trusted_signers: CompactVec<[u8; 32]>,
    brand: PhantomData<Brand<'id>>,
    require_allowlist: bool,
}

impl fmt::Debug for TrustPolicy<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TrustPolicy")
            .field("trusted_signers", &self.trusted_signers.as_slice())
            .field("require_allowlist", &self.require_allowlist)
            .finish()
    }
}

impl<'id> TrustPolicy<'id> {
    /// Strict default policy: ONLY explicitly added Ed25519 public keys are trusted.
    #[inline]
    pub const fn allowlist() -> TrustPolicy<'id> {
        TrustPolicy {
            trusted_signers: CompactVec::new(),
            brand: PhantomData,
            require_allowlist: true,
        }
    }

    /// Permissive policy for public mirrors: any cryptographically valid Ed25519 signature is
    /// accepted (still rejects all forged/corrupted signatures!).
    #[inline]
    pub const fn any_valid_signature() -> TrustPolicy<'id> {
        TrustPolicy {
            trusted_signers: CompactVec::new(),
            brand: PhantomData,
            require_allowlist: false,
        }
    }

    /// Adds a trusted Ed25519 signer public key to the allowlist.
    pub fn add_signer<A: Allocator>(
        &mut self,
        pubkey: [u8; 32],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), CodeDbError> {
        if self.trusted_signers.as_slice().binary_search(&pubkey).is_ok() {
            return Ok(());
        }
        let erased = Erased::new(alloc.alloc());
        with alloc = erased.handle() { self.trusted_signers.try_push(pubkey) }
            .map_err(|_| CodeDbError::AllocFailure)?;
        self.trusted_signers.sort_unstable();
        Ok(())
    }

    /// Returns `true` if `pubkey` is permitted by this trust policy.
    #[inline]
    pub fn is_trusted(&self, pubkey: &[u8; 32]) -> bool {
        if !self.require_allowlist {
            return true;
        }
        self.trusted_signers.as_slice().binary_search(pubkey).is_ok()
    }

    /// Number of explicitly trusted signer keys.
    #[inline]
    pub fn signer_count(&self) -> usize {
        self.trusted_signers.len()
    }

    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let erased = Erased::new(alloc.alloc());
        self.trusted_signers.drop_with(erased.handle());
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for TrustPolicy<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Ed25519 signed per-peer ref advertisement (`<peer_pubkey_hex>/<branch>`).
///
/// Unverified until checked ONCE by [`verify_peer_ref`] (returning [`VerifiedPeerRef`]).
/// Zero stored allocators.
#[blaze::linear]
#[derive(Debug)]
pub struct SignedPeerRef<'id> {
    pub peer_pubkey: [u8; 32],
    pub branch: UnmanagedString<'id>,
    pub snapshot: SnapshotDigest,
    pub attestation: Option<AttestationDigest>,
    pub seq: u64,
    pub timestamp_ns: u64,
    pub signature: [u8; 64],
}

impl<'id> SignedPeerRef<'id> {
    /// Clones this signed ref inside `alloc`.
    pub fn try_clone_in<A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<SignedPeerRef<'id>, CodeDbError> {
        let branch =
            self.branch.try_clone_in(alloc).map_err(|_| CodeDbError::AllocFailure)?;
        Ok(SignedPeerRef {
            peer_pubkey: self.peer_pubkey,
            branch,
            snapshot: self.snapshot,
            attestation: self.attestation,
            seq: self.seq,
            timestamp_ns: self.timestamp_ns,
            signature: self.signature,
        })
    }

    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.branch.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for SignedPeerRef<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Proof-carrying view over a [`SignedPeerRef`] whose trust policy AND Ed25519 signature were
/// verified once (Rule 74). Only [`verify_peer_ref`] / [`verify_peer_ref_planted`] can construct it.
#[derive(Clone, Copy, Debug)]
pub struct VerifiedPeerRef<'a> {
    peer_pubkey: [u8; 32],
    branch: &'a str,
    snapshot: SnapshotDigest,
    attestation: Option<AttestationDigest>,
    seq: u64,
    timestamp_ns: u64,
}

impl<'a> VerifiedPeerRef<'a> {
    #[inline]
    pub const fn peer_pubkey(&self) -> [u8; 32] {
        self.peer_pubkey
    }

    #[inline]
    pub const fn branch(&self) -> &'a str {
        self.branch
    }

    #[inline]
    pub const fn snapshot(&self) -> SnapshotDigest {
        self.snapshot
    }

    #[inline]
    pub const fn attestation(&self) -> Option<AttestationDigest> {
        self.attestation
    }

    #[inline]
    pub const fn seq(&self) -> u64 {
        self.seq
    }

    #[inline]
    pub const fn timestamp_ns(&self) -> u64 {
        self.timestamp_ns
    }

    /// Formats the canonical per-peer ref name `<peer_pubkey_hex>/<branch>`.
    pub fn canonical_ref_name<'id, A: Allocator>(
        &self,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<UnmanagedString<'id>, CodeDbError> {
        let mut out = LinearGuard::new(
            UnmanagedString::new(),
            move |s: UnmanagedString<'id>| s.free(alloc),
        );
        push_hex32(&mut out, &self.peer_pubkey, alloc)?;
        out.try_push(alloc, '/').map_err(|_| CodeDbError::AllocFailure)?;
        out.try_push_str(alloc, self.branch).map_err(|_| CodeDbError::AllocFailure)?;
        Ok(LinearGuard::dismiss(out))
    }

    fn canonical_name(&self) -> Result<CompactString, CodeDbError> using alloc: Alloc<'_> {
        let mut out =
            LinearGuard::new(CompactString::new(), move |s: CompactString| s.drop_with(alloc));
        for ch in hex32_chars(&self.peer_pubkey).chain(core::iter::once('/')) {
            out.try_push(ch).map_err(|_| CodeDbError::AllocFailure)?;
        }
        out.try_push_str(self.branch).map_err(|_| CodeDbError::AllocFailure)?;
        Ok(LinearGuard::dismiss(out))
    }
}

fn build_signed_ref_preimage(
    peer_pubkey: &[u8; 32],
    branch: &str,
    snapshot: SnapshotDigest,
    attestation: Option<AttestationDigest>,
    seq: u64,
    timestamp_ns: u64,
) -> Result<CompactVec<u8>, CodeDbError> using alloc: Alloc<'_> {
    let blen = u32::try_from(branch.len()).map_err(|_| CodeDbError::LengthOverflow)?;
    let capacity = 144usize.checked_add(branch.len()).ok_or(CodeDbError::LengthOverflow)?;
    let mut buf = LinearGuard::new(
        CompactVec::try_with_capacity(capacity).map_err(|_| CodeDbError::AllocFailure)?,
        move |v: CompactVec<u8>| v.drop_with(alloc),
    );
    buf.try_extend_from_slice(&SIGNED_REF_MAGIC).map_err(|_| CodeDbError::AllocFailure)?;
    buf.try_extend_from_slice(&SIGNED_REF_NAMESPACE).map_err(|_| CodeDbError::AllocFailure)?;
    buf.try_extend_from_slice(peer_pubkey).map_err(|_| CodeDbError::AllocFailure)?;
    buf.try_extend_from_slice(snapshot.as_bytes()).map_err(|_| CodeDbError::AllocFailure)?;
    match attestation {
        Some(a) if !a.is_empty() => {
            buf.try_extend_from_slice(&[1u8]).map_err(|_| CodeDbError::AllocFailure)?;
            buf.try_extend_from_slice(a.as_bytes()).map_err(|_| CodeDbError::AllocFailure)?;
        }
        _ => {
            buf.try_extend_from_slice(&[0u8]).map_err(|_| CodeDbError::AllocFailure)?;
            buf.try_extend_from_slice(&[0u8; 32]).map_err(|_| CodeDbError::AllocFailure)?;
        }
    }
    buf.try_extend_from_slice(&seq.to_le_bytes()).map_err(|_| CodeDbError::AllocFailure)?;
    buf.try_extend_from_slice(&timestamp_ns.to_le_bytes()).map_err(|_| CodeDbError::AllocFailure)?;
    buf.try_extend_from_slice(&blen.to_le_bytes()).map_err(|_| CodeDbError::AllocFailure)?;
    buf.try_extend_from_slice(branch.as_bytes()).map_err(|_| CodeDbError::AllocFailure)?;
    Ok(LinearGuard::dismiss(buf))
}

/// Signs a per-peer ref `(branch -> snapshot)` using `signing_key` (Ed25519).
pub fn sign_peer_ref<'id, A: Allocator>(
    signing_key: &Ed25519SigningKey,
    branch: &str,
    snapshot: SnapshotDigest,
    attestation: Option<AttestationDigest>,
    seq: u64,
    timestamp_ns: u64,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<SignedPeerRef<'id>, CodeDbError> {
    validate_ref_name(branch)?;
    let peer_pubkey = *signing_key.public_key();
    let erased = Erased::new(alloc.alloc());
    let handle = erased.handle();
    let preimage = LinearGuard::new(
        with alloc = handle {
            build_signed_ref_preimage(&peer_pubkey, branch, snapshot, attestation, seq, timestamp_ns)
        }?,
        move |v: CompactVec<u8>| v.drop_with(handle),
    );
    let signature = signing_key.sign(preimage.as_slice());
    let branch_str =
        UnmanagedString::try_from_str_in(alloc, branch).map_err(|_| CodeDbError::AllocFailure)?;
    Ok(SignedPeerRef {
        peer_pubkey,
        branch: branch_str,
        snapshot,
        attestation,
        seq,
        timestamp_ns,
        signature,
    })
}

/// Verifies a [`SignedPeerRef`] ONCE against `trust` and `bstd::crypto::ed25519::verify` (Rule 74).
pub fn verify_peer_ref<'a, 'id, A: Allocator>(
    signed: &'a SignedPeerRef<'id>,
    trust: &TrustPolicy<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<VerifiedPeerRef<'a>, CodeDbError> {
    verify_peer_ref_planted(signed, trust, alloc, NoPlant)
}

/// [`verify_peer_ref`] with a typed [`Planted`] fault seam for DST negative controls.
pub fn verify_peer_ref_planted<'a, 'id, A: Allocator>(
    signed: &'a SignedPeerRef<'id>,
    trust: &TrustPolicy<'id>,
    alloc: &BrandedAlloc<'id, A>,
    plant: impl Planted<CodeDbPlant>,
) -> Result<VerifiedPeerRef<'a>, CodeDbError> {
    validate_ref_name(signed.branch.as_str())?;
    if !trust.is_trusted(&signed.peer_pubkey) {
        return Err(CodeDbError::UntrustedSigner);
    }
    if !plant.has(CodeDbPlant::SkipPeerRefVerify) {
        let erased = Erased::new(alloc.alloc());
        let handle = erased.handle();
        let preimage = LinearGuard::new(
            with alloc = handle {
                build_signed_ref_preimage(
                    &signed.peer_pubkey,
                    signed.branch.as_str(),
                    signed.snapshot,
                    signed.attestation,
                    signed.seq,
                    signed.timestamp_ns,
                )
            }?,
            move |v: CompactVec<u8>| v.drop_with(handle),
        );
        ed25519::verify(&signed.peer_pubkey, preimage.as_slice(), &signed.signature)
            .map_err(CodeDbError::InvalidSignature)?;
    }
    Ok(VerifiedPeerRef {
        peer_pubkey: signed.peer_pubkey,
        branch: signed.branch.as_str(),
        snapshot: signed.snapshot,
        attestation: signed.attestation,
        seq: signed.seq,
        timestamp_ns: signed.timestamp_ns,
    })
}

// ---------------------------------------------------------------------------
// 2. SoA Single-Arena Sync Messages & Wire Framing
// ---------------------------------------------------------------------------

/// Compact header for one content-addressed record inside [`RecordChunkData`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RecordChunkHeader {
    pub kind: RecordKind,
    pub digest: [u8; 32],
    pub offset: u32,
    pub len: u32,
}

/// Single-arena batch of content-addressed records (`32` bytes on 64-bit, zero per-record allocs).
#[blaze::linear]
#[derive(Debug)]
pub struct RecordChunkData<'id> {
    pub headers: UnmanagedVec<'id, RecordChunkHeader>,
    pub payload_arena: UnmanagedVec<'id, u8>,
}

impl<'id> RecordChunkData<'id> {
    #[inline]
    pub const fn new() -> RecordChunkData<'id> {
        RecordChunkData { headers: UnmanagedVec::new(), payload_arena: UnmanagedVec::new() }
    }

    pub fn push_record<A: Allocator>(
        &mut self,
        kind: RecordKind,
        digest: [u8; 32],
        bytes: &[u8],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), CodeDbError> {
        let offset =
            u32::try_from(self.payload_arena.len()).map_err(|_| CodeDbError::LengthOverflow)?;
        let len = u32::try_from(bytes.len()).map_err(|_| CodeDbError::LengthOverflow)?;
        self.payload_arena
            .try_extend_from_slice(alloc, bytes)
            .map_err(|_| CodeDbError::AllocFailure)?;
        self.headers
            .try_push(alloc, RecordChunkHeader { kind, digest, offset, len })
            .map_err(|_| CodeDbError::AllocFailure)?;
        Ok(())
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.headers.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.headers.is_empty()
    }

    pub fn record(&self, idx: usize) -> Option<(RecordKind, [u8; 32], &[u8])> {
        let h = *self.headers.as_slice().get(idx)?;
        let start = h.offset as usize;
        let end = start.checked_add(h.len as usize)?;
        Some((h.kind, h.digest, self.payload_arena.as_slice().get(start..end)?))
    }

    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let RecordChunkData { headers, payload_arena } = self;
        let _g = LinearGuard::new(payload_arena, move |v| v.free(alloc));
        headers.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for RecordChunkData<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Single-arena bundle of `BZAT01` Ed25519 attestations (`32` bytes on 64-bit, zero per-record allocs).
#[blaze::linear]
#[derive(Debug)]
pub struct AttestationBundleData<'id> {
    pub spans: UnmanagedVec<'id, (u32, u32)>,
    pub payload_arena: UnmanagedVec<'id, u8>,
}

impl<'id> AttestationBundleData<'id> {
    #[inline]
    pub const fn new() -> AttestationBundleData<'id> {
        AttestationBundleData { spans: UnmanagedVec::new(), payload_arena: UnmanagedVec::new() }
    }

    pub fn push_attestation<A: Allocator>(
        &mut self,
        raw_bzat01: &[u8],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), CodeDbError> {
        let offset =
            u32::try_from(self.payload_arena.len()).map_err(|_| CodeDbError::LengthOverflow)?;
        let len = u32::try_from(raw_bzat01.len()).map_err(|_| CodeDbError::LengthOverflow)?;
        self.payload_arena
            .try_extend_from_slice(alloc, raw_bzat01)
            .map_err(|_| CodeDbError::AllocFailure)?;
        self.spans.try_push(alloc, (offset, len)).map_err(|_| CodeDbError::AllocFailure)?;
        Ok(())
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.spans.len()
    }

    pub fn attestation(&self, idx: usize) -> Option<&[u8]> {
        let &(off, len) = self.spans.as_slice().get(idx)?;
        let start = off as usize;
        let end = start.checked_add(len as usize)?;
        self.payload_arena.as_slice().get(start..end)
    }

    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let AttestationBundleData { spans, payload_arena } = self;
        let _g = LinearGuard::new(payload_arena, move |v| v.free(alloc));
        spans.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for AttestationBundleData<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Transport-agnostic Merkle sync wire message (QUIC, HTTPS mirrors, SSH, or `SimNet`).
#[blaze::linear]
#[derive(Debug)]
pub enum SyncMsg<'id> {
    /// Advertises a root snapshot + optional attestation on a ref.
    HaveRoot {
        peer_pubkey: [u8; 32],
        ref_name: UnmanagedString<'id>,
        snapshot: SnapshotDigest,
        attestation: Option<AttestationDigest>,
    },
    /// Requests missing content-addressed `(RecordKind, digest)` records (`O(Δ)` delta only).
    WantNodes {
        requests: UnmanagedVec<'id, (RecordKind, [u8; 32])>,
    },
    /// Delivers a batch of raw content-addressed records packed in one arena.
    RecordChunk(RecordChunkData<'id>),
    /// Advertises an Ed25519 signed per-peer ref (`<peer_pubkey_hex>/<branch>`).
    SignedRef(SignedPeerRef<'id>),
    /// Delivers a batch of `BZAT01` Ed25519 attestations packed in one arena.
    AttestationBundle(AttestationBundleData<'id>),
}

impl<'id> SyncMsg<'id> {
    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        match self {
            SyncMsg::HaveRoot { ref_name, .. } => ref_name.free(alloc),
            SyncMsg::WantNodes { requests } => requests.free(alloc),
            SyncMsg::RecordChunk(chunk) => chunk.free(alloc),
            SyncMsg::SignedRef(sref) => sref.free(alloc),
            SyncMsg::AttestationBundle(bundle) => bundle.free(alloc),
        }
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for SyncMsg<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Reason a [`SyncPeer`] rejected an inbound sync message without mutating local state.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SyncRejectReason {
    UntrustedSigner,
    InvalidSignature,
    StaleRefSequence,
    CorruptRecord,
    DigestMismatch,
    InvalidRefName,
}

/// Step output produced by [`SyncPeer::receive`] or [`SyncPeer::poll_outbound`].
#[blaze::linear]
#[derive(Debug)]
pub enum SyncStep<'id> {
    /// Outbound message to transmit over the caller's transport.
    Send(SyncMsg<'id>),
    /// All requested subtrees verified & atomically committed into local `CodeDb`.
    Converged { synced_records: u32, synced_refs: u32 },
    /// No outbound work pending right now.
    Idle,
    /// Inbound message was rejected (forged signature, untrusted key, corrupt bytes, etc.).
    Rejected { reason: SyncRejectReason },
}

impl<'id> SyncStep<'id> {
    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        if let SyncStep::Send(msg) = self {
            msg.free(alloc);
        }
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for SyncStep<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Serializes a [`SyncMsg`] into deterministic framed wire bytes (`BZSM01`).
pub fn encode_sync_msg<'id, A: Allocator>(
    msg: &SyncMsg<'id>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedVec<'id, u8>, CodeDbError> {
    let mut out = LinearGuard::new(
        alloc_vec(alloc, 128)?,
        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
    );
    push_bytes(&mut out, &SYNC_MSG_MAGIC, alloc)?;
    match msg {
        SyncMsg::HaveRoot { peer_pubkey, ref_name, snapshot, attestation } => {
            push_bytes(&mut out, &[0u8], alloc)?;
            push_bytes(&mut out, peer_pubkey, alloc)?;
            push_bytes(&mut out, snapshot.as_bytes(), alloc)?;
            match attestation {
                Some(a) if !a.is_empty() => {
                    push_bytes(&mut out, &[1u8], alloc)?;
                    push_bytes(&mut out, a.as_bytes(), alloc)?;
                }
                _ => {
                    push_bytes(&mut out, &[0u8], alloc)?;
                    push_bytes(&mut out, &[0u8; 32], alloc)?;
                }
            }
            let rlen = u32::try_from(ref_name.len()).map_err(|_| CodeDbError::LengthOverflow)?;
            push_bytes(&mut out, &rlen.to_le_bytes(), alloc)?;
            push_bytes(&mut out, ref_name.as_bytes(), alloc)?;
        }
        SyncMsg::WantNodes { requests } => {
            push_bytes(&mut out, &[1u8], alloc)?;
            let count = u32::try_from(requests.len()).map_err(|_| CodeDbError::LengthOverflow)?;
            push_bytes(&mut out, &count.to_le_bytes(), alloc)?;
            for &(kind, dig) in requests.as_slice() {
                push_bytes(&mut out, &[kind.as_u8()], alloc)?;
                push_bytes(&mut out, &dig, alloc)?;
            }
        }
        SyncMsg::RecordChunk(chunk) => {
            push_bytes(&mut out, &[2u8], alloc)?;
            let count = u32::try_from(chunk.len()).map_err(|_| CodeDbError::LengthOverflow)?;
            push_bytes(&mut out, &count.to_le_bytes(), alloc)?;
            for i in 0..chunk.len() {
                let (kind, dig, bytes) =
                    chunk.record(i).ok_or(CodeDbError::Sync { what: "corrupt chunk header" })?;
                let blen = u32::try_from(bytes.len()).map_err(|_| CodeDbError::LengthOverflow)?;
                push_bytes(&mut out, &[kind.as_u8()], alloc)?;
                push_bytes(&mut out, &dig, alloc)?;
                push_bytes(&mut out, &blen.to_le_bytes(), alloc)?;
                push_bytes(&mut out, bytes, alloc)?;
            }
        }
        SyncMsg::SignedRef(sref) => {
            push_bytes(&mut out, &[3u8], alloc)?;
            push_bytes(&mut out, &sref.peer_pubkey, alloc)?;
            push_bytes(&mut out, sref.snapshot.as_bytes(), alloc)?;
            match sref.attestation {
                Some(a) if !a.is_empty() => {
                    push_bytes(&mut out, &[1u8], alloc)?;
                    push_bytes(&mut out, a.as_bytes(), alloc)?;
                }
                _ => {
                    push_bytes(&mut out, &[0u8], alloc)?;
                    push_bytes(&mut out, &[0u8; 32], alloc)?;
                }
            }
            push_bytes(&mut out, &sref.seq.to_le_bytes(), alloc)?;
            push_bytes(&mut out, &sref.timestamp_ns.to_le_bytes(), alloc)?;
            push_bytes(&mut out, &sref.signature, alloc)?;
            let blen = u32::try_from(sref.branch.len()).map_err(|_| CodeDbError::LengthOverflow)?;
            push_bytes(&mut out, &blen.to_le_bytes(), alloc)?;
            push_bytes(&mut out, sref.branch.as_bytes(), alloc)?;
        }
        SyncMsg::AttestationBundle(bundle) => {
            push_bytes(&mut out, &[4u8], alloc)?;
            let count = u32::try_from(bundle.len()).map_err(|_| CodeDbError::LengthOverflow)?;
            push_bytes(&mut out, &count.to_le_bytes(), alloc)?;
            for i in 0..bundle.len() {
                let bytes = bundle
                    .attestation(i)
                    .ok_or(CodeDbError::Sync { what: "corrupt attestation bundle" })?;
                let blen = u32::try_from(bytes.len()).map_err(|_| CodeDbError::LengthOverflow)?;
                push_bytes(&mut out, &blen.to_le_bytes(), alloc)?;
                push_bytes(&mut out, bytes, alloc)?;
            }
        }
    }
    Ok(LinearGuard::dismiss(out))
}

/// Decodes deterministic framed wire bytes (`BZSM01`) back into a [`SyncMsg`].
pub fn decode_sync_msg<'id, A: Allocator>(
    bytes: &[u8],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<SyncMsg<'id>, CodeDbError> {
    if bytes.len() < 9 || bytes.get(0..8) != Some(&SYNC_MSG_MAGIC) {
        return Err(CodeDbError::BadMagic);
    }
    let tag = bytes[8];
    let mut cur = 9usize;
    match tag {
        0 => {
            let peer_pubkey = read_array_32(bytes, cur)?;
            cur += 32;
            let snapshot = SnapshotDigest(read_array_32(bytes, cur)?);
            cur += 32;
            let has_att = *bytes.get(cur).ok_or(CodeDbError::Truncated)?;
            cur += 1;
            let att_raw = read_array_32(bytes, cur)?;
            cur += 32;
            let attestation = if has_att != 0 { Some(AttestationDigest(att_raw)) } else { None };
            let rlen =
                usize::try_from(read_u32_le(bytes, cur)?).map_err(|_| CodeDbError::LengthOverflow)?;
            cur += 4;
            let rstr = core::str::from_utf8(bytes.get(cur..cur + rlen).ok_or(CodeDbError::Truncated)?)
                .map_err(|_| CodeDbError::InvalidUtf8)?;
            cur += rlen;
            if cur != bytes.len() {
                return Err(CodeDbError::LengthMismatch { declared: cur as u64, actual: bytes.len() });
            }
            let ref_name = UnmanagedString::try_from_str_in(alloc, rstr)
                .map_err(|_| CodeDbError::AllocFailure)?;
            Ok(SyncMsg::HaveRoot { peer_pubkey, ref_name, snapshot, attestation })
        }
        1 => {
            let count =
                usize::try_from(read_u32_le(bytes, cur)?).map_err(|_| CodeDbError::LengthOverflow)?;
            cur += 4;
            let mut requests = LinearGuard::new(
                alloc_vec(alloc, count)?,
                move |v: UnmanagedVec<'id, (RecordKind, [u8; 32])>| v.free(alloc),
            );
            for _ in 0..count {
                let ktag = *bytes.get(cur).ok_or(CodeDbError::Truncated)?;
                cur += 1;
                let kind = RecordKind::from_u8(ktag)
                    .ok_or(CodeDbError::InvalidTag { what: "RecordKind", tag: ktag })?;
                let dig = read_array_32(bytes, cur)?;
                cur += 32;
                requests.try_push(alloc, (kind, dig)).map_err(|_| CodeDbError::AllocFailure)?;
            }
            if cur != bytes.len() {
                return Err(CodeDbError::LengthMismatch { declared: cur as u64, actual: bytes.len() });
            }
            Ok(SyncMsg::WantNodes { requests: LinearGuard::dismiss(requests) })
        }
        2 => {
            let count =
                usize::try_from(read_u32_le(bytes, cur)?).map_err(|_| CodeDbError::LengthOverflow)?;
            cur += 4;
            let mut chunk =
                LinearGuard::new(RecordChunkData::new(), move |c: RecordChunkData<'id>| c.free(alloc));
            for _ in 0..count {
                let ktag = *bytes.get(cur).ok_or(CodeDbError::Truncated)?;
                cur += 1;
                let kind = RecordKind::from_u8(ktag)
                    .ok_or(CodeDbError::InvalidTag { what: "RecordKind", tag: ktag })?;
                let dig = read_array_32(bytes, cur)?;
                cur += 32;
                let blen = usize::try_from(read_u32_le(bytes, cur)?)
                    .map_err(|_| CodeDbError::LengthOverflow)?;
                cur += 4;
                let payload = bytes.get(cur..cur + blen).ok_or(CodeDbError::Truncated)?;
                cur += blen;
                chunk.push_record(kind, dig, payload, alloc)?;
            }
            if cur != bytes.len() {
                return Err(CodeDbError::LengthMismatch { declared: cur as u64, actual: bytes.len() });
            }
            Ok(SyncMsg::RecordChunk(LinearGuard::dismiss(chunk)))
        }
        3 => {
            let peer_pubkey = read_array_32(bytes, cur)?;
            cur += 32;
            let snapshot = SnapshotDigest(read_array_32(bytes, cur)?);
            cur += 32;
            let has_att = *bytes.get(cur).ok_or(CodeDbError::Truncated)?;
            cur += 1;
            let att_raw = read_array_32(bytes, cur)?;
            cur += 32;
            let attestation = if has_att != 0 { Some(AttestationDigest(att_raw)) } else { None };
            let seq = read_u64_le(bytes, cur)?;
            cur += 8;
            let timestamp_ns = read_u64_le(bytes, cur)?;
            cur += 8;
            let sig_slice = bytes.get(cur..cur + 64).ok_or(CodeDbError::Truncated)?;
            let signature: [u8; 64] = sig_slice.try_into().map_err(|_| CodeDbError::Truncated)?;
            cur += 64;
            let blen =
                usize::try_from(read_u32_le(bytes, cur)?).map_err(|_| CodeDbError::LengthOverflow)?;
            cur += 4;
            let bstr = core::str::from_utf8(bytes.get(cur..cur + blen).ok_or(CodeDbError::Truncated)?)
                .map_err(|_| CodeDbError::InvalidUtf8)?;
            cur += blen;
            if cur != bytes.len() {
                return Err(CodeDbError::LengthMismatch { declared: cur as u64, actual: bytes.len() });
            }
            let branch = UnmanagedString::try_from_str_in(alloc, bstr)
                .map_err(|_| CodeDbError::AllocFailure)?;
            Ok(SyncMsg::SignedRef(SignedPeerRef {
                peer_pubkey,
                branch,
                snapshot,
                attestation,
                seq,
                timestamp_ns,
                signature,
            }))
        }
        4 => {
            let count =
                usize::try_from(read_u32_le(bytes, cur)?).map_err(|_| CodeDbError::LengthOverflow)?;
            cur += 4;
            let mut bundle = LinearGuard::new(
                AttestationBundleData::new(),
                move |b: AttestationBundleData<'id>| b.free(alloc),
            );
            for _ in 0..count {
                let blen = usize::try_from(read_u32_le(bytes, cur)?)
                    .map_err(|_| CodeDbError::LengthOverflow)?;
                cur += 4;
                let payload = bytes.get(cur..cur + blen).ok_or(CodeDbError::Truncated)?;
                cur += blen;
                bundle.push_attestation(payload, alloc)?;
            }
            if cur != bytes.len() {
                return Err(CodeDbError::LengthMismatch { declared: cur as u64, actual: bytes.len() });
            }
            Ok(SyncMsg::AttestationBundle(LinearGuard::dismiss(bundle)))
        }
        other => Err(CodeDbError::InvalidTag { what: "SyncMsg", tag: other }),
    }
}

// ---------------------------------------------------------------------------
// 3. Sans-IO O(Δ log N) Decentralized Merkle Sync State Machine (`SyncPeer`)
// ---------------------------------------------------------------------------

#[blaze::linear]
struct PendingPeerRef {
    canonical_name: CompactString,
    snapshot: SnapshotDigest,
}

impl fmt::Debug for PendingPeerRef {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PendingPeerRef")
            .field("canonical_name", &self.canonical_name.as_str())
            .field("snapshot", &self.snapshot)
            .finish()
    }
}

impl<'a> DropWith<Alloc<'a>> for PendingPeerRef {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.canonical_name.drop_with(alloc);
    }
}

/// Pure `#![no_std]` `#![blaze::sans_io]` decentralized Merkle sync peer (`O(Δ log N)` subtree
/// skipping, Ed25519 signed per-peer ref verification, zero stored allocators).
#[blaze::linear]
pub struct SyncPeer<'id, P: Planted<CodeDbPlant> = NoPlant> {
    local_pubkey: [u8; 32],
    trust: TrustPolicy<'id>,
    limits: SyncLimits,
    peer_seqs: CompactVec<([u8; 32], u64)>,
    want_queue: CompactVec<(RecordKind, [u8; 32])>,
    reply_queue: CompactVec<(RecordKind, [u8; 32])>,
    pending_refs: CompactVec<PendingPeerRef>,
    tx: CodeDbTx<'id>,
    rounds: u32,
    synced_records: u32,
    synced_refs: u32,
    dirty: bool,
    plant: P,
}

impl<P: Planted<CodeDbPlant> + fmt::Debug> fmt::Debug for SyncPeer<'_, P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SyncPeer")
            .field("local_pubkey", &self.local_pubkey)
            .field("trust", &self.trust)
            .field("limits", &self.limits)
            .field("peer_seqs", &self.peer_seqs.as_slice())
            .field("want_queue", &self.want_queue.as_slice())
            .field("reply_queue", &self.reply_queue.as_slice())
            .field("pending_refs", &self.pending_refs.as_slice())
            .field("tx", &self.tx)
            .field("rounds", &self.rounds)
            .field("synced_records", &self.synced_records)
            .field("synced_refs", &self.synced_refs)
            .field("dirty", &self.dirty)
            .field("plant", &self.plant)
            .finish()
    }
}

impl<'id> SyncPeer<'id, NoPlant> {
    /// Creates a production [`SyncPeer`] with the given `local_pubkey`, `trust` policy, and bounds.
    #[inline]
    pub const fn new(
        local_pubkey: [u8; 32],
        trust: TrustPolicy<'id>,
        limits: SyncLimits,
    ) -> SyncPeer<'id, NoPlant> {
        SyncPeer::new_planted(local_pubkey, trust, limits, NoPlant)
    }
}

impl<'id, P: Planted<CodeDbPlant>> SyncPeer<'id, P> {
    /// Creates a [`SyncPeer`] with a typed [`Planted`] fault seam for DST negative controls.
    #[inline]
    pub const fn new_planted(
        local_pubkey: [u8; 32],
        trust: TrustPolicy<'id>,
        limits: SyncLimits,
        plant: P,
    ) -> SyncPeer<'id, P> {
        SyncPeer {
            local_pubkey,
            trust,
            limits,
            peer_seqs: CompactVec::new(),
            want_queue: CompactVec::new(),
            reply_queue: CompactVec::new(),
            pending_refs: CompactVec::new(),
            tx: CodeDbTx::begin(SnapshotDigest::EMPTY),
            rounds: 0,
            synced_records: 0,
            synced_refs: 0,
            dirty: false,
            plant,
        }
    }

    #[inline]
    pub const fn local_pubkey(&self) -> [u8; 32] {
        self.local_pubkey
    }

    #[inline]
    pub fn pending_wants(&self) -> usize {
        self.want_queue.len()
    }

    #[inline]
    pub fn pending_replies(&self) -> usize {
        self.reply_queue.len()
    }

    #[inline]
    pub const fn synced_records(&self) -> u32 {
        self.synced_records
    }

    #[inline]
    pub const fn synced_refs(&self) -> u32 {
        self.synced_refs
    }

    /// Builds a `HaveRoot` announcement for a local snapshot.
    pub fn advertise_root<A: Allocator>(
        &self,
        ref_name: &str,
        snapshot: SnapshotDigest,
        attestation: Option<AttestationDigest>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<SyncMsg<'id>, CodeDbError> {
        validate_ref_name(ref_name)?;
        let r = UnmanagedString::try_from_str_in(alloc, ref_name)
            .map_err(|_| CodeDbError::AllocFailure)?;
        Ok(SyncMsg::HaveRoot { peer_pubkey: self.local_pubkey, ref_name: r, snapshot, attestation })
    }

    /// Builds an Ed25519 `SignedRef` announcement (`<peer_pubkey_hex>/<branch>`).
    pub fn advertise_signed_ref<A: Allocator>(
        &self,
        signing_key: &Ed25519SigningKey,
        branch: &str,
        snapshot: SnapshotDigest,
        attestation: Option<AttestationDigest>,
        seq: u64,
        timestamp_ns: u64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<SyncMsg<'id>, CodeDbError> {
        let sref =
            sign_peer_ref(signing_key, branch, snapshot, attestation, seq, timestamp_ns, alloc)?;
        Ok(SyncMsg::SignedRef(sref))
    }

    fn has_locally<B: BlockIoExt, Q: Planted<CodeDbPlant>>(
        &self,
        db: &CodeDb<'id, B, Q>,
        kind: RecordKind,
        digest: &[u8; 32],
    ) -> bool {
        db.has_record(kind, digest) || self.tx.get_staged_record(kind, digest).is_some()
    }

    fn enqueue_want<B: BlockIoExt, Q: Planted<CodeDbPlant>, A: Allocator>(
        &mut self,
        db: &CodeDb<'id, B, Q>,
        kind: RecordKind,
        digest: [u8; 32],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), CodeDbError> {
        let erased = Erased::new(alloc.alloc());
        let handle = erased.handle();
        if self.has_locally(db, kind, &digest) {
            return Ok(());
        }
        let item = (kind, digest);
        if !self.want_queue.as_slice().contains(&item) {
            with alloc = handle { self.want_queue.try_push(item) }
                .map_err(|_| CodeDbError::AllocFailure)?;
        }
        Ok(())
    }

    fn remove_want(&mut self, kind: RecordKind, digest: &[u8; 32]) {
        if let Some(pos) =
            self.want_queue.as_slice().iter().position(|&(k, d)| k == kind && d == *digest)
        {
            let _ = self.want_queue.remove_swap(pos);
        }
    }

    fn check_and_record_seq<A: Allocator>(
        &mut self,
        pubkey: [u8; 32],
        seq: u64,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<bool, CodeDbError> {
        let erased = Erased::new(alloc.alloc());
        let handle = erased.handle();
        for &mut (pk, ref mut last) in self.peer_seqs.as_mut_slice() {
            if pk == pubkey {
                if seq < *last {
                    return Ok(false);
                }
                *last = seq;
                return Ok(true);
            }
        }
        with alloc = handle { self.peer_seqs.try_push((pubkey, seq)) }
            .map_err(|_| CodeDbError::AllocFailure)?;
        Ok(true)
    }

    /// Feeds one inbound [`SyncMsg`] into this peer, verifying all signatures and record digests
    /// ONCE (Rule 74) and enqueueing ONLY missing `O(Δ)` Merkle children.
    pub fn receive<B: BlockIoExt, Q: Planted<CodeDbPlant>, A: Allocator>(
        &mut self,
        db: &mut CodeDb<'id, B, Q>,
        #[blaze::consumes] msg: SyncMsg<'id>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<SyncStep<'id>, CodeDbError> {
        let erased = Erased::new(alloc.alloc());
        let handle = erased.handle();
        let msg = LinearGuard::new(msg, move |m: SyncMsg<'id>| m.free(alloc));
        match &*msg {
            SyncMsg::HaveRoot { snapshot, attestation, .. } => {
                if !snapshot.is_empty() {
                    self.enqueue_want(db, RecordKind::Snapshot, snapshot.0, alloc)?;
                }
                if let Some(att) = attestation
                    && !att.is_empty()
                {
                    self.enqueue_want(db, RecordKind::Attestation, att.0, alloc)?;
                }
                self.poll_outbound(db, alloc)
            }
            SyncMsg::SignedRef(sref) => {
                let verified = match verify_peer_ref_planted(sref, &self.trust, alloc, self.plant) {
                    Ok(v) => v,
                    Err(CodeDbError::UntrustedSigner) => {
                        return Ok(SyncStep::Rejected { reason: SyncRejectReason::UntrustedSigner });
                    }
                    Err(CodeDbError::InvalidSignature(_)) => {
                        return Ok(SyncStep::Rejected {
                            reason: SyncRejectReason::InvalidSignature,
                        });
                    }
                    Err(CodeDbError::InvalidName { .. }) => {
                        return Ok(SyncStep::Rejected { reason: SyncRejectReason::InvalidRefName });
                    }
                    Err(e) => return Err(e),
                };

                if !self.check_and_record_seq(verified.peer_pubkey(), verified.seq(), alloc)? {
                    return Ok(SyncStep::Rejected { reason: SyncRejectReason::StaleRefSequence });
                }

                let canonical_name = with alloc = handle { verified.canonical_name() }?;
                let target = verified.snapshot();
                let mut found_idx = None;
                for i in 0..self.pending_refs.len() {
                    if self.pending_refs[i].canonical_name.as_str() == canonical_name.as_str() {
                        found_idx = Some(i);
                        break;
                    }
                }
                if let Some(i) = found_idx {
                    self.pending_refs[i].snapshot = target;
                    canonical_name.drop_with(handle);
                } else {
                    let entry = PendingPeerRef { canonical_name, snapshot: target };
                    if let Err(r) = (with alloc = handle { self.pending_refs.try_push(entry) }) {
                        r.value.drop_with(handle);
                        return Err(CodeDbError::AllocFailure);
                    }
                }
                self.dirty = true;

                if !target.is_empty() {
                    self.enqueue_want(db, RecordKind::Snapshot, target.0, alloc)?;
                }
                if let Some(att) = verified.attestation()
                    && !att.is_empty()
                {
                    self.enqueue_want(db, RecordKind::Attestation, att.0, alloc)?;
                }
                self.poll_outbound(db, alloc)
            }
            SyncMsg::WantNodes { requests } => {
                for &(kind, dig) in requests.as_slice() {
                    if db.has_record(kind, &dig) && !self.reply_queue.as_slice().contains(&(kind, dig))
                    {
                        with alloc = handle { self.reply_queue.try_push((kind, dig)) }
                            .map_err(|_| CodeDbError::AllocFailure)?;
                    }
                }
                if !self.reply_queue.is_empty() {
                    self.poll_outbound(db, alloc)
                } else {
                    Ok(SyncStep::Idle)
                }
            }
            SyncMsg::RecordChunk(chunk) => {
                for i in 0..chunk.len() {
                    let Some((kind, expected_dig, bytes)) = chunk.record(i) else {
                        return Ok(SyncStep::Rejected { reason: SyncRejectReason::CorruptRecord });
                    };
                    if let Err(reason) =
                        self.ingest_verified_record(db, kind, expected_dig, bytes, alloc)?
                    {
                        return Ok(SyncStep::Rejected { reason });
                    }
                }
                self.poll_outbound(db, alloc)
            }
            SyncMsg::AttestationBundle(bundle) => {
                for i in 0..bundle.len() {
                    let Some(raw) = bundle.attestation(i) else {
                        return Ok(SyncStep::Rejected { reason: SyncRejectReason::CorruptRecord });
                    };
                    let Ok(av) = VerifiedAttestation::open(raw, alloc) else {
                        return Ok(SyncStep::Rejected {
                            reason: SyncRejectReason::InvalidSignature,
                        });
                    };
                    let dig = av.attestation_digest().0;
                    if !self.has_locally(db, RecordKind::Attestation, &dig) {
                        self.tx.put_raw_record(RecordKind::Attestation, dig, raw, alloc)?;
                        self.synced_records = self.synced_records.saturating_add(1);
                        self.dirty = true;
                    }
                    self.remove_want(RecordKind::Attestation, &dig);
                }
                self.poll_outbound(db, alloc)
            }
        }
    }

    fn ingest_verified_record<B: BlockIoExt, Q: Planted<CodeDbPlant>, A: Allocator>(
        &mut self,
        db: &CodeDb<'id, B, Q>,
        kind: RecordKind,
        expected_dig: [u8; 32],
        bytes: &[u8],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<Result<(), SyncRejectReason>, CodeDbError> {
        match kind {
            RecordKind::Snapshot => {
                let Ok(sv) = VerifiedSnapshot::open(bytes) else {
                    return Ok(Err(SyncRejectReason::CorruptRecord));
                };
                if sv.snapshot_digest().0 != expected_dig {
                    return Ok(Err(SyncRejectReason::DigestMismatch));
                }
                if !self.has_locally(db, kind, &expected_dig) {
                    self.tx.put_raw_record(kind, expected_dig, bytes, alloc)?;
                    self.synced_records = self.synced_records.saturating_add(1);
                    self.dirty = true;
                }
                self.remove_want(kind, &expected_dig);

                // O(Δ log N) Merkle walk: queue ONLY children missing locally!
                for m in sv.modules() {
                    self.enqueue_want(db, RecordKind::Module, m.module_digest.0, alloc)?;
                    self.enqueue_want(db, RecordKind::ModuleTree, m.tree_digest.0, alloc)?;
                }
                for a in sv.assets() {
                    self.enqueue_want(db, RecordKind::Blob, a.content_id.0, alloc)?;
                }
                for o in sv.origin_map() {
                    self.enqueue_want(db, RecordKind::Blob, o.original_bytes_id.0, alloc)?;
                }
                if let Some(att) = sv.attestation_digest()
                    && !att.is_empty()
                {
                    self.enqueue_want(db, RecordKind::Attestation, att.0, alloc)?;
                }
            }
            RecordKind::Module => {
                let Ok(mv) = VerifiedModuleRecord::open(bytes) else {
                    return Ok(Err(SyncRejectReason::CorruptRecord));
                };
                if mv.module_digest().0 != expected_dig {
                    return Ok(Err(SyncRejectReason::DigestMismatch));
                }
                if !self.has_locally(db, kind, &expected_dig) {
                    self.tx.put_raw_record(kind, expected_dig, bytes, alloc)?;
                    self.synced_records = self.synced_records.saturating_add(1);
                    self.dirty = true;
                }
                self.remove_want(kind, &expected_dig);
                self.enqueue_want(db, RecordKind::ModuleTree, mv.tree_digest().0, alloc)?;
            }
            RecordKind::ModuleTree => {
                let Ok(tv) = VerifiedModuleTree::open(bytes) else {
                    return Ok(Err(SyncRejectReason::CorruptRecord));
                };
                if tv.root_digest().0 != expected_dig {
                    return Ok(Err(SyncRejectReason::DigestMismatch));
                }
                if !self.has_locally(db, kind, &expected_dig) {
                    self.tx.put_raw_record(kind, expected_dig, bytes, alloc)?;
                    self.synced_records = self.synced_records.saturating_add(1);
                    self.dirty = true;
                }
                self.remove_want(kind, &expected_dig);
                for entry in tv.iter() {
                    self.enqueue_want(db, RecordKind::ItemNode, entry.node_digest.0, alloc)?;
                }
            }
            RecordKind::ItemNode => {
                let Ok(nv) = VerifiedItemNode::open(bytes) else {
                    return Ok(Err(SyncRejectReason::CorruptRecord));
                };
                if nv.node_digest().0 != expected_dig {
                    return Ok(Err(SyncRejectReason::DigestMismatch));
                }
                if !self.has_locally(db, kind, &expected_dig) {
                    self.tx.put_raw_record(kind, expected_dig, bytes, alloc)?;
                    self.synced_records = self.synced_records.saturating_add(1);
                    self.dirty = true;
                }
                self.remove_want(kind, &expected_dig);
            }
            RecordKind::Blob => {
                let Ok(bv) = VerifiedBlobRecord::open(bytes) else {
                    return Ok(Err(SyncRejectReason::CorruptRecord));
                };
                if bv.digest().0 != expected_dig {
                    return Ok(Err(SyncRejectReason::DigestMismatch));
                }
                if !self.has_locally(db, kind, &expected_dig) {
                    self.tx.put_raw_record(kind, expected_dig, bytes, alloc)?;
                    self.synced_records = self.synced_records.saturating_add(1);
                    self.dirty = true;
                }
                self.remove_want(kind, &expected_dig);
            }
            RecordKind::Attestation => {
                let Ok(av) = VerifiedAttestation::open(bytes, alloc) else {
                    return Ok(Err(SyncRejectReason::InvalidSignature));
                };
                if av.attestation_digest().0 != expected_dig {
                    return Ok(Err(SyncRejectReason::DigestMismatch));
                }
                if !self.has_locally(db, kind, &expected_dig) {
                    self.tx.put_raw_record(kind, expected_dig, bytes, alloc)?;
                    self.synced_records = self.synced_records.saturating_add(1);
                    self.dirty = true;
                }
                self.remove_want(kind, &expected_dig);
            }
        }
        Ok(Ok(()))
    }

    /// Produces the next outbound message (serving replies or requesting remaining missing nodes),
    /// or atomically commits verified records & peer refs to `db` once the Merkle closure is
    /// complete.
    pub fn poll_outbound<B: BlockIoExt, Q: Planted<CodeDbPlant>, A: Allocator>(
        &mut self,
        db: &mut CodeDb<'id, B, Q>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<SyncStep<'id>, CodeDbError> {
        let erased = Erased::new(alloc.alloc());
        let handle = erased.handle();
        if self.rounds >= self.limits.max_rounds {
            return Err(CodeDbError::Sync { what: "SyncLimits::max_rounds exceeded" });
        }

        // 1. Serve remote peer's wanted records first in bounded single-arena chunks.
        if !self.reply_queue.is_empty() {
            self.rounds = self.rounds.saturating_add(1);
            let mut chunk = LinearGuard::new(
                RecordChunkData::new(),
                move |c: RecordChunkData<'id>| c.free(alloc),
            );
            while !self.reply_queue.is_empty() && chunk.len() < self.limits.max_chunk_records {
                let Some((kind, dig)) = self.reply_queue.pop() else { break };
                let Ok(raw) = db.read_record(kind, &dig, alloc) else {
                    continue;
                };
                let raw = LinearGuard::new(raw, move |v: UnmanagedVec<'id, u8>| v.free(alloc));
                if !chunk.is_empty()
                    && chunk.payload_arena.len().saturating_add(raw.len())
                        > self.limits.max_chunk_bytes
                {
                    // Push back for next chunk!
                    with alloc = handle { self.reply_queue.try_push((kind, dig)) }
                        .map_err(|_| CodeDbError::AllocFailure)?;
                    break;
                }
                chunk.push_record(kind, dig, raw.as_slice(), alloc)?;
            }
            if !chunk.is_empty() {
                return Ok(SyncStep::Send(SyncMsg::RecordChunk(LinearGuard::dismiss(chunk))));
            }
        }

        // 2. Request missing Merkle nodes (packet-drop safe: stays in `want_queue` until received).
        if !self.want_queue.is_empty() {
            self.rounds = self.rounds.saturating_add(1);
            let batch_len = self.want_queue.len().min(self.limits.max_want_batch);
            let mut requests = LinearGuard::new(
                alloc_vec(alloc, batch_len)?,
                move |v: UnmanagedVec<'id, (RecordKind, [u8; 32])>| v.free(alloc),
            );
            requests
                .try_extend_from_slice(alloc, &self.want_queue.as_slice()[..batch_len])
                .map_err(|_| CodeDbError::AllocFailure)?;
            return Ok(SyncStep::Send(SyncMsg::WantNodes {
                requests: LinearGuard::dismiss(requests),
            }));
        }

        // 3. Closure complete! Atomically commit all verified records + verified per-peer refs.
        if self.dirty {
            for pref in self.pending_refs.as_slice() {
                self.tx.set_ref(pref.canonical_name.as_str(), pref.snapshot, alloc)?;
                self.synced_refs = self.synced_refs.saturating_add(1);
            }
            while let Some(pref) = self.pending_refs.pop() {
                pref.drop_with(handle);
            }
            let fresh_tx = db.begin_tx();
            let ready_tx = replace_linear(&mut self.tx, fresh_tx);
            let _ = db.commit_tx(ready_tx, alloc)?;
            self.dirty = false;
            return Ok(SyncStep::Converged {
                synced_records: self.synced_records,
                synced_refs: self.synced_refs,
            });
        }

        Ok(SyncStep::Idle)
    }

    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let SyncPeer {
            local_pubkey: _,
            trust,
            limits: _,
            peer_seqs,
            want_queue,
            reply_queue,
            pending_refs,
            tx,
            rounds: _,
            synced_records: _,
            synced_refs: _,
            dirty: _,
            plant: _,
        } = self;
        let erased = Erased::new(alloc.alloc());
        let handle = erased.handle();
        let _g1 = LinearGuard::new(tx, move |t| t.abort(alloc));
        let _g2 = LinearGuard::new(pending_refs, move |v| v.drop_with_alloc_elems(handle));
        let _g3 = LinearGuard::new(reply_queue, move |v| v.drop_with(handle));
        let _g4 = LinearGuard::new(want_queue, move |v| v.drop_with(handle));
        let _g5 = LinearGuard::new(peer_seqs, move |v| v.drop_with(handle));
        trust.free(alloc);
    }
}

impl<'a, 'id, P: Planted<CodeDbPlant>, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>>
    for SyncPeer<'id, P>
{
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

// ---------------------------------------------------------------------------
// 4. Conflict-Free Item-Level Semantic 3-Way Merge (`merge_snapshots`)
// ---------------------------------------------------------------------------

/// Typed semantic conflict emitted ONLY when BOTH peers modified the exact same [`ItemKey`]
/// (or non-Rust asset) differently relative to `base`.
#[blaze::linear]
#[derive(Debug)]
pub struct SemanticConflict<'id> {
    pub module_path: UnmanagedString<'id>,
    pub item_key: ItemKey,
    pub base: Option<NodeDigest>,
    pub ours: Option<NodeDigest>,
    pub theirs: Option<NodeDigest>,
}

impl<'id> SemanticConflict<'id> {
    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.module_path.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for SemanticConflict<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Outcome of [`merge_snapshots`].
#[blaze::linear]
#[derive(Debug)]
pub enum MergeOutcome<'id> {
    /// Zero semantic conflicts! Merged snapshot is staged in `tx` (with `parents = [ours, theirs]`).
    Clean {
        merged_snapshot: SnapshotDigest,
        auto_merged_modules: u32,
        auto_merged_items: u32,
    },
    /// At least one item was edited differently by both peers relative to `base`.
    Conflicted {
        conflicts: UnmanagedVec<'id, SemanticConflict<'id>>,
    },
}

impl<'id> MergeOutcome<'id> {
    #[inline]
    pub fn is_clean(&self) -> bool {
        matches!(self, MergeOutcome::Clean { .. })
    }

    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        if let MergeOutcome::Conflicted { conflicts } = self {
            conflicts.free_elements_with(alloc);
        }
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for MergeOutcome<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

struct MergedModRow<'a> {
    rel_path: &'a str,
    module_digest: ModuleDigest,
    tree_digest: TreeDigest,
}

struct MergedAssetRow<'a> {
    rel_path: &'a str,
    content_id: ContentId,
    byte_len: u64,
}

/// Performs a conflict-free item-grained semantic 3-way merge of `ours` and `theirs` relative to
/// common ancestor `base` (`SnapshotDigest::EMPTY` if unrelated roots).
///
/// - Disjoint [`ItemKey`] edits inside the **same `.rs` module** auto-merge cleanly with **0
///   conflicts**!
/// - Returns [`MergeOutcome::Conflicted`] naming the exact `(module_path, item_key, base, ours,
///   theirs)` ONLY when both peers edited the exact same item differently.
/// - On [`MergeOutcome::Clean`], stages the merged `BZMT01`, `BZMD01`, and `BZSN01` records into
///   `tx` and sets `tx.set_head_snapshot(merged_snapshot)`.
pub fn merge_snapshots<'id, B: BlockIoExt, P: Planted<CodeDbPlant>, A: Allocator>(
    db: &mut CodeDb<'id, B, P>,
    base: SnapshotDigest,
    ours: SnapshotDigest,
    theirs: SnapshotDigest,
    tx: &mut CodeDbTx<'id>,
    timestamp_ns: u64,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<MergeOutcome<'id>, CodeDbError> {
    let erased = Erased::new(alloc.alloc());
    let handle = erased.handle();
    // Fast path: identical snapshots or trivial fast-forward.
    if ours == theirs {
        tx.set_head_snapshot(ours);
        return Ok(MergeOutcome::Clean {
            merged_snapshot: ours,
            auto_merged_modules: 0,
            auto_merged_items: 0,
        });
    }
    if ours == base {
        tx.set_head_snapshot(theirs);
        return Ok(MergeOutcome::Clean {
            merged_snapshot: theirs,
            auto_merged_modules: 0,
            auto_merged_items: 0,
        });
    }
    if theirs == base {
        tx.set_head_snapshot(ours);
        return Ok(MergeOutcome::Clean {
            merged_snapshot: ours,
            auto_merged_modules: 0,
            auto_merged_items: 0,
        });
    }

    let base_bytes = if !base.is_empty() {
        Some(LinearGuard::new(
            db.read_record_with_tx(Some(tx), RecordKind::Snapshot, base.as_bytes(), alloc)?,
            move |v: UnmanagedVec<'id, u8>| v.free(alloc),
        ))
    } else {
        None
    };
    let ours_bytes = LinearGuard::new(
        db.read_record_with_tx(Some(tx), RecordKind::Snapshot, ours.as_bytes(), alloc)?,
        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
    );
    let theirs_bytes = LinearGuard::new(
        db.read_record_with_tx(Some(tx), RecordKind::Snapshot, theirs.as_bytes(), alloc)?,
        move |v: UnmanagedVec<'id, u8>| v.free(alloc),
    );

    let bv = match &base_bytes {
        Some(b) => Some(VerifiedSnapshot::open(b.as_slice())?),
        None => None,
    };
    let ov = VerifiedSnapshot::open(ours_bytes.as_slice())?;
    let tv = VerifiedSnapshot::open(theirs_bytes.as_slice())?;

    // Collect each module path once, borrowing it from the verified snapshots.
    let mut mod_paths = LinearGuard::new(
        CompactVec::new(),
        move |v: CompactVec<&str>| v.drop_with(handle),
    );
    if let Some(b) = bv {
        for m in b.modules() {
            with alloc = handle { push_unique_path(&mut mod_paths, m.rel_path) }?;
        }
    }
    for m in ov.modules() {
        with alloc = handle { push_unique_path(&mut mod_paths, m.rel_path) }?;
    }
    for m in tv.modules() {
        with alloc = handle { push_unique_path(&mut mod_paths, m.rel_path) }?;
    }

    let mut conflicts = LinearGuard::new(
        UnmanagedVec::new(),
        move |v: UnmanagedVec<'id, SemanticConflict<'id>>| v.free_elements_with(alloc),
    );
    let mut merged_mods = LinearGuard::new(
        CompactVec::new(),
        move |v: CompactVec<MergedModRow<'_>>| v.drop_with(handle),
    );
    let mut auto_merged_modules = 0u32;
    let mut auto_merged_items = 0u32;

    for &rel_path in mod_paths.as_slice() {
        let bm = bv.and_then(|s| s.modules().find(|m| m.rel_path == rel_path));
        let om = ov.modules().find(|m| m.rel_path == rel_path);
        let tm = tv.modules().find(|m| m.rel_path == rel_path);

        let b_dig = bm.map(|m| m.module_digest);
        let o_dig = om.map(|m| m.module_digest);
        let t_dig = tm.map(|m| m.module_digest);

        if o_dig == t_dig {
            if let Some(m) = om {
                with alloc = handle {
                    push_merged_mod(&mut merged_mods, rel_path, m.module_digest, m.tree_digest)
                }?;
            }
            continue;
        }
        if o_dig == b_dig {
            if let Some(m) = tm {
                with alloc = handle {
                    push_merged_mod(&mut merged_mods, rel_path, m.module_digest, m.tree_digest)
                }?;
            }
            continue;
        }
        if t_dig == b_dig {
            if let Some(m) = om {
                with alloc = handle {
                    push_merged_mod(&mut merged_mods, rel_path, m.module_digest, m.tree_digest)
                }?;
            }
            continue;
        }

        // BOTH sides changed this module! Merge at ItemKey granularity!
        let base_tree_raw = match bm {
            Some(m) => Some(LinearGuard::new(
                db.read_record_with_tx(Some(tx), RecordKind::ModuleTree, m.tree_digest.as_bytes(), alloc)?,
                move |v: UnmanagedVec<'id, u8>| v.free(alloc),
            )),
            None => None,
        };
        let ours_tree_raw = match om {
            Some(m) => Some(LinearGuard::new(
                db.read_record_with_tx(Some(tx), RecordKind::ModuleTree, m.tree_digest.as_bytes(), alloc)?,
                move |v: UnmanagedVec<'id, u8>| v.free(alloc),
            )),
            None => None,
        };
        let theirs_tree_raw = match tm {
            Some(m) => Some(LinearGuard::new(
                db.read_record_with_tx(Some(tx), RecordKind::ModuleTree, m.tree_digest.as_bytes(), alloc)?,
                move |v: UnmanagedVec<'id, u8>| v.free(alloc),
            )),
            None => None,
        };

        let btree = match &base_tree_raw {
            Some(r) => Some(VerifiedModuleTree::open(r.as_slice())?),
            None => None,
        };
        let otree = match &ours_tree_raw {
            Some(r) => Some(VerifiedModuleTree::open(r.as_slice())?),
            None => None,
        };
        let ttree = match &theirs_tree_raw {
            Some(r) => Some(VerifiedModuleTree::open(r.as_slice())?),
            None => None,
        };

        let mut all_keys = LinearGuard::new(
            CompactVec::new(),
            move |v: CompactVec<ItemKey>| v.drop_with(handle),
        );
        if let Some(t) = btree {
            for e in t.iter() {
                with alloc = handle { all_keys.try_push(e.key) }
                    .map_err(|_| CodeDbError::AllocFailure)?;
            }
        }
        if let Some(t) = otree {
            for e in t.iter() {
                with alloc = handle { all_keys.try_push(e.key) }
                    .map_err(|_| CodeDbError::AllocFailure)?;
            }
        }
        if let Some(t) = ttree {
            for e in t.iter() {
                with alloc = handle { all_keys.try_push(e.key) }
                    .map_err(|_| CodeDbError::AllocFailure)?;
            }
        }
        all_keys.sort_unstable();
        dedup_item_keys(&mut all_keys);

        let mut merged_entries = LinearGuard::new(
            with alloc = handle { CompactVec::try_with_capacity(all_keys.len()) }
            .map_err(|_| CodeDbError::AllocFailure)?,
            move |v: CompactVec<TreeEntry>| v.drop_with(handle),
        );
        let mod_conflicts_before = conflicts.len();

        for &key in all_keys.as_slice() {
            let be = btree.and_then(|t| t.lookup(key));
            let oe = otree.and_then(|t| t.lookup(key));
            let te = ttree.and_then(|t| t.lookup(key));

            let bd = be.map(|e| e.node_digest);
            let od = oe.map(|e| e.node_digest);
            let td = te.map(|e| e.node_digest);

            let same_content = |a: Option<TreeEntry>, b: Option<TreeEntry>| -> bool {
                match (a, b) {
                    (None, None) => true,
                    (Some(x), Some(y)) => {
                        x.surface_digest == y.surface_digest && x.body_digest == y.body_digest
                    }
                    _ => false,
                }
            };

            if same_content(oe, te) {
                if let Some(e) = oe {
                    with alloc = handle { merged_entries.try_push(e) }
                        .map_err(|_| CodeDbError::AllocFailure)?;
                }
            } else if same_content(oe, be) {
                if let Some(e) = te {
                    with alloc = handle { merged_entries.try_push(e) }
                        .map_err(|_| CodeDbError::AllocFailure)?;
                }
                auto_merged_items = auto_merged_items.saturating_add(1);
            } else if same_content(te, be) {
                if let Some(e) = oe {
                    with alloc = handle { merged_entries.try_push(e) }
                        .map_err(|_| CodeDbError::AllocFailure)?;
                }
                auto_merged_items = auto_merged_items.saturating_add(1);
            } else {
                let mp = UnmanagedString::try_from_str_in(alloc, rel_path)
                    .map_err(|_| CodeDbError::AllocFailure)?;
                let c = SemanticConflict {
                    module_path: mp,
                    item_key: key,
                    base: bd,
                    ours: od,
                    theirs: td,
                };
                if let Err(r) = conflicts.try_push(alloc, c) {
                    r.value.free(alloc);
                    return Err(CodeDbError::AllocFailure);
                }
            }
        }

        if conflicts.len() > mod_conflicts_before {
            continue;
        }

        // Load module metadata (edition, inner_attrs, ordered_prelude, ordered_items).
        let base_mod_raw = match bm {
            Some(m) => Some(LinearGuard::new(
                db.read_record_with_tx(Some(tx), RecordKind::Module, m.module_digest.as_bytes(), alloc)?,
                move |v: UnmanagedVec<'id, u8>| v.free(alloc),
            )),
            None => None,
        };
        let ours_mod_raw = match om {
            Some(m) => Some(LinearGuard::new(
                db.read_record_with_tx(Some(tx), RecordKind::Module, m.module_digest.as_bytes(), alloc)?,
                move |v: UnmanagedVec<'id, u8>| v.free(alloc),
            )),
            None => None,
        };
        let theirs_mod_raw = match tm {
            Some(m) => Some(LinearGuard::new(
                db.read_record_with_tx(Some(tx), RecordKind::Module, m.module_digest.as_bytes(), alloc)?,
                move |v: UnmanagedVec<'id, u8>| v.free(alloc),
            )),
            None => None,
        };

        let bmv = match &base_mod_raw {
            Some(r) => Some(VerifiedModuleRecord::open(r.as_slice())?),
            None => None,
        };
        let omv = match &ours_mod_raw {
            Some(r) => Some(VerifiedModuleRecord::open(r.as_slice())?),
            None => None,
        };
        let tmv = match &theirs_mod_raw {
            Some(r) => Some(VerifiedModuleRecord::open(r.as_slice())?),
            None => None,
        };

        let edition = omv.or(tmv).or(bmv).map_or(3u8, |m| m.edition());
        let inner_attrs = pick_3way_str(
            bmv.map_or("", |m| m.inner_attrs()),
            omv.map_or("", |m| m.inner_attrs()),
            tmv.map_or("", |m| m.inner_attrs()),
        );
        let ordered_prelude = pick_3way_str(
            bmv.map_or("", |m| m.ordered_prelude()),
            omv.map_or("", |m| m.ordered_prelude()),
            tmv.map_or("", |m| m.ordered_prelude()),
        );

        // Preserve canonical source order: ours order first (filtered to live entries), then any
        // new items added by theirs.
        let mut ordered_items = LinearGuard::new(
            with alloc = handle { CompactVec::try_with_capacity(merged_entries.len()) }
            .map_err(|_| CodeDbError::AllocFailure)?,
            move |v: CompactVec<ItemKey>| v.drop_with(handle),
        );
        if let Some(m) = omv {
            for i in 0..m.ordered_item_count() {
                if let Some(k) = m.ordered_item(i)
                    && merged_entries.as_slice().iter().any(|e| e.key == k)
                    && !ordered_items.as_slice().contains(&k)
                {
                    with alloc = handle { ordered_items.try_push(k) }
                        .map_err(|_| CodeDbError::AllocFailure)?;
                }
            }
        }
        if let Some(m) = tmv {
            for i in 0..m.ordered_item_count() {
                if let Some(k) = m.ordered_item(i)
                    && merged_entries.as_slice().iter().any(|e| e.key == k)
                    && !ordered_items.as_slice().contains(&k)
                {
                    with alloc = handle { ordered_items.try_push(k) }
                        .map_err(|_| CodeDbError::AllocFailure)?;
                }
            }
        }
        for e in merged_entries.as_slice() {
            if !ordered_items.as_slice().contains(&e.key) {
                with alloc = handle { ordered_items.try_push(e.key) }
                    .map_err(|_| CodeDbError::AllocFailure)?;
            }
        }

        let tree_bytes = LinearGuard::new(
            ModuleTreeRecord::encode_in(merged_entries.as_slice(), alloc)?,
            move |v: UnmanagedVec<'id, u8>| v.free(alloc),
        );
        let new_tv = VerifiedModuleTree::open(tree_bytes.as_slice())?;
        let new_tree_digest = new_tv.root_digest();
        tx.put_raw_record(RecordKind::ModuleTree, new_tree_digest.0, tree_bytes.as_slice(), alloc)?;

        let (new_mod_digest, mod_bytes) = encode_module_record(
            &ModuleRecordInput {
                edition,
                rel_path,
                inner_attrs,
                ordered_prelude,
                tree_digest: new_tree_digest,
                ordered_items: ordered_items.as_slice(),
            },
            alloc,
        )?;
        let mod_bytes = LinearGuard::new(mod_bytes, move |v| v.free(alloc));
        tx.put_raw_record(RecordKind::Module, new_mod_digest.0, mod_bytes.as_slice(), alloc)?;

        with alloc = handle {
            push_merged_mod(&mut merged_mods, rel_path, new_mod_digest, new_tree_digest)
        }?;
        auto_merged_modules = auto_merged_modules.saturating_add(1);
    }

    // 3-way merge non-Rust assets.
    let mut asset_paths = LinearGuard::new(
        CompactVec::new(),
        move |v: CompactVec<&str>| v.drop_with(handle),
    );
    if let Some(b) = bv {
        for a in b.assets() {
            with alloc = handle { push_unique_path(&mut asset_paths, a.rel_path) }?;
        }
    }
    for a in ov.assets() {
        with alloc = handle { push_unique_path(&mut asset_paths, a.rel_path) }?;
    }
    for a in tv.assets() {
        with alloc = handle { push_unique_path(&mut asset_paths, a.rel_path) }?;
    }

    let mut merged_assets = LinearGuard::new(
        CompactVec::new(),
        move |v: CompactVec<MergedAssetRow<'_>>| v.drop_with(handle),
    );
    for &rel_path in asset_paths.as_slice() {
        let ba = bv.and_then(|s| s.assets().find(|a| a.rel_path == rel_path));
        let oa = ov.assets().find(|a| a.rel_path == rel_path);
        let ta = tv.assets().find(|a| a.rel_path == rel_path);

        let bc = ba.map(|a| a.content_id);
        let oc = oa.map(|a| a.content_id);
        let tc = ta.map(|a| a.content_id);

        if oc == tc {
            if let Some(a) = oa {
                with alloc = handle {
                    push_merged_asset(&mut merged_assets, rel_path, a.content_id, a.byte_len)
                }?;
            }
        } else if oc == bc {
            if let Some(a) = ta {
                with alloc = handle {
                    push_merged_asset(&mut merged_assets, rel_path, a.content_id, a.byte_len)
                }?;
            }
        } else if tc == bc {
            if let Some(a) = oa {
                with alloc = handle {
                    push_merged_asset(&mut merged_assets, rel_path, a.content_id, a.byte_len)
                }?;
            }
        } else {
            let mp = UnmanagedString::try_from_str_in(alloc, rel_path)
                .map_err(|_| CodeDbError::AllocFailure)?;
            let c = SemanticConflict {
                module_path: mp,
                item_key: ItemKey(ContentId(blaze_blake3::hash(rel_path.as_bytes()))),
                base: bc.map(|x| NodeDigest(x.0)),
                ours: oc.map(|x| NodeDigest(x.0)),
                theirs: tc.map(|x| NodeDigest(x.0)),
            };
            if let Err(r) = conflicts.try_push(alloc, c) {
                r.value.free(alloc);
                return Err(CodeDbError::AllocFailure);
            }
        }
    }

    if !conflicts.is_empty() {
        return Ok(MergeOutcome::Conflicted { conflicts: LinearGuard::dismiss(conflicts) });
    }

    // Build borrowed rows and encode merged BZSN01 snapshot with parents = [ours, theirs].
    let mut mod_rows = LinearGuard::new(
        with alloc = handle { CompactVec::try_with_capacity(merged_mods.len()) }
            .map_err(|_| CodeDbError::AllocFailure)?,
        move |v: CompactVec<SnapshotModuleRow<'_>>| v.drop_with(handle),
    );
    for m in merged_mods.as_slice() {
        with alloc = handle {
            mod_rows.try_push(SnapshotModuleRow {
                rel_path: m.rel_path,
                module_digest: m.module_digest,
                tree_digest: m.tree_digest,
            })
        }
        .map_err(|_| CodeDbError::AllocFailure)?;
    }

    let mut asset_rows = LinearGuard::new(
        with alloc = handle { CompactVec::try_with_capacity(merged_assets.len()) }
            .map_err(|_| CodeDbError::AllocFailure)?,
        move |v: CompactVec<SnapshotAssetRow<'_>>| v.drop_with(handle),
    );
    for a in merged_assets.as_slice() {
        with alloc = handle {
            asset_rows.try_push(SnapshotAssetRow {
                rel_path: a.rel_path,
                content_id: a.content_id,
                byte_len: a.byte_len,
            })
        }
        .map_err(|_| CodeDbError::AllocFailure)?;
    }

    let mut crate_rows = LinearGuard::new(
        CompactVec::new(),
        move |v: CompactVec<SnapshotCrateRow<'_>>| v.drop_with(handle),
    );
    for c in ov.crates() {
        with alloc = handle { crate_rows.try_push(c) }
            .map_err(|_| CodeDbError::AllocFailure)?;
    }
    for c in tv.crates() {
        if !crate_rows.as_slice().iter().any(|x| x.crate_name == c.crate_name) {
            with alloc = handle { crate_rows.try_push(c) }
                .map_err(|_| CodeDbError::AllocFailure)?;
        }
    }

    let parents = [ours, theirs];
    let manifest_digest = asset_rows
        .as_slice()
        .iter()
        .find(|a| a.rel_path == "Cargo.toml")
        .map_or(ov.manifest_digest(), |a| a.content_id);

    let (merged_snapshot, snap_bytes) = encode_snapshot_record(
        &SnapshotInput {
            parents: &parents,
            timestamp_ns,
            manifest_digest,
            attestation_digest: None,
            crates: crate_rows.as_slice(),
            modules: mod_rows.as_slice(),
            assets: asset_rows.as_slice(),
            origin_map: &[],
        },
        alloc,
    )?;
    let snap_bytes = LinearGuard::new(snap_bytes, move |v| v.free(alloc));
    tx.put_raw_record(RecordKind::Snapshot, merged_snapshot.0, snap_bytes.as_slice(), alloc)?;
    tx.set_head_snapshot(merged_snapshot);

    Ok(MergeOutcome::Clean { merged_snapshot, auto_merged_modules, auto_merged_items })
}

fn push_unique_path<'a>(
    paths: &mut CompactVec<&'a str>,
    path: &'a str,
) -> Result<(), CodeDbError> using alloc: Alloc<'_> {
    if !paths.as_slice().contains(&path) {
        paths.try_push(path).map_err(|_| CodeDbError::AllocFailure)?;
    }
    Ok(())
}

fn push_merged_mod<'a>(
    out: &mut CompactVec<MergedModRow<'a>>,
    rel_path: &'a str,
    module_digest: ModuleDigest,
    tree_digest: TreeDigest,
) -> Result<(), CodeDbError> using alloc: Alloc<'_> {
    out.try_push(MergedModRow { rel_path, module_digest, tree_digest })
        .map_err(|_| CodeDbError::AllocFailure)
}

fn push_merged_asset<'a>(
    out: &mut CompactVec<MergedAssetRow<'a>>,
    rel_path: &'a str,
    content_id: ContentId,
    byte_len: u64,
) -> Result<(), CodeDbError> using alloc: Alloc<'_> {
    out.try_push(MergedAssetRow { rel_path, content_id, byte_len })
        .map_err(|_| CodeDbError::AllocFailure)
}

fn dedup_item_keys(keys: &mut CompactVec<ItemKey>) {
    let mut w = 0usize;
    for r in 0..keys.len() {
        let k = keys[r];
        if w == 0 || keys[w - 1] != k {
            keys[w] = k;
            w += 1;
        }
    }
    keys.truncate(w);
}

#[inline]
fn pick_3way_str<'a>(base: &'a str, ours: &'a str, theirs: &'a str) -> &'a str {
    if ours == base {
        theirs
    } else {
        ours
    }
}
