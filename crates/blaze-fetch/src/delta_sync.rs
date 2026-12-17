#![blaze::sans_io]
#![forbid(unsafe_code)]

//! Wire codecs and bounded, sans-IO reconciliation for content-addressed records.

use blaze_own::cap::{BTreeMap, BTreeSet, Vec, VecDeque};
use blaze_own::{Alloc, AllocFailure, DropWith, FixedString, LinearGuard, Refused};
use blaze_text::{Put, Show, Writes};

use crate::remote_cas::{
    BloomBlock, DEFAULT_MAX_RECORD_BYTES, FixedOrgId, MAX_BATCH_KEYS, MAX_BATCH_PAYLOAD_BYTES,
    MAX_URL_BYTES, NamespacedKey, ProducedRecord, PushAuth, PushEnqueueOutcome, RecordNamespace,
    RemoteCasError, PUBLIC_RECONCILE_URL, PUBLIC_RIBBON_URL, authorize_push,
    bloom_blocks_might_have, fixed_url, org_private_batch_url, org_private_reconcile_url,
    org_private_ribbon_url, public_batch_url, public_trusted_push_batch_url,
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum DeltaSyncError {
    Allocation,
    InvalidHeader,
    InvalidKind,
    InvalidStatus,
    InvalidLength,
    InvalidDigest,
    InvalidPadding,
    InvalidFingerprintBits,
    InvalidSlotCount,
    SymbolLimitExceeded,
    SketchMismatch,
    NonCanonicalKeys,
    DigestLimitExceeded,
    InvalidNamespace,
    RecordTooLarge,
    UntrustedRecord,
    RecordDigestMismatch,
    ReconcileBudgetExceeded,
    UnexpectedResponse,
    BatchLimitExceeded,
    BuildFinished,
    InvalidOidcJwt,
    FormattedTextOverflow,
}

impl DeltaSyncError {
    // The public error carries no allocator layout. Keep size overflow
    // distinct from refusal of an otherwise representable allocation.
    fn allocation(error: AllocFailure) -> Self {
        match error {
            AllocFailure::CapacityOverflow { .. } => Self::InvalidLength,
            AllocFailure::Refused { .. } => Self::Allocation,
        }
    }

    fn insertion<T: Copy>(error: Refused<T>) -> Self {
        Self::allocation(error.why)
    }

    // Slice and integer conversion errors have no payload. Select the
    // public reason according to which wire field failed to fit.
    fn field_width(_error: core::array::TryFromSliceError) -> Self {
        Self::InvalidLength
    }

    fn length_overflow(_error: core::num::TryFromIntError) -> Self {
        Self::InvalidLength
    }

    fn slot_overflow(_error: core::num::TryFromIntError) -> Self {
        Self::InvalidSlotCount
    }

    fn batch_limit(_error: core::num::TryFromIntError) -> Self {
        Self::BatchLimitExceeded
    }
}

impl Show for DeltaSyncError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str(match self {
            Self::Allocation => "delta sync allocator refused allocation",
            Self::InvalidHeader => "invalid delta sync frame header",
            Self::InvalidKind => "invalid IBLT message kind",
            Self::InvalidStatus => "invalid IBLT message status",
            Self::InvalidLength => "invalid delta sync frame length",
            Self::InvalidDigest => "delta sync trailer digest mismatch",
            Self::InvalidPadding => "nonzero Ribbon padding bits",
            Self::InvalidFingerprintBits => "Ribbon fingerprint width must be in 1..=16",
            Self::InvalidSlotCount => "invalid Ribbon slot count",
            Self::SymbolLimitExceeded => "IBLT symbol limit exceeded",
            Self::SketchMismatch => "incompatible IBLT sketches",
            Self::NonCanonicalKeys => "IBLT digest list must be strictly ascending",
            Self::DigestLimitExceeded => "IBLT digest count limit exceeded",
            Self::InvalidNamespace => "invalid CAS namespace",
            Self::RecordTooLarge => "CAS record exceeds the configured size limit",
            Self::UntrustedRecord => "CAS record lacks a trusted statement for its namespace",
            Self::RecordDigestMismatch => "CAS record content digest mismatch",
            Self::ReconcileBudgetExceeded => "IBLT reconciliation budget exceeded",
            Self::UnexpectedResponse => "response does not match an in-flight delta sync request",
            Self::BatchLimitExceeded => "delta sync batch limit exceeded",
            Self::BuildFinished => "delta sync build already finished",
            Self::InvalidOidcJwt => "invalid GitHub OIDC JWT",
            Self::FormattedTextOverflow => "CAS endpoint URL exceeded its fixed buffer",
        });
    }
}

impl From<RemoteCasError> for DeltaSyncError {
    fn from(error: RemoteCasError) -> Self {
        match error {
            RemoteCasError::DeltaSync(cause) => cause,
            RemoteCasError::AllocFailure => Self::Allocation,
            RemoteCasError::TruncatedFrame { .. }
            | RemoteCasError::FrameLengthMismatch { .. }
            | RemoteCasError::MissingItemHasPayload { .. }
            | RemoteCasError::LengthOverflow => Self::InvalidLength,
            RemoteCasError::BadMagic | RemoteCasError::UnsupportedVersion { .. } => Self::InvalidHeader,
            RemoteCasError::InvalidBlockCount { .. } => Self::InvalidSlotCount,
            RemoteCasError::BloomBlockCountMismatch { .. } => Self::SketchMismatch,
            RemoteCasError::BatchTrailerMismatch => Self::InvalidDigest,
            RemoteCasError::UnexpectedBatchKind { .. } => Self::InvalidKind,
            RemoteCasError::NonZeroReservedField => Self::InvalidPadding,
            RemoteCasError::InvalidBatchCount { .. }
            | RemoteCasError::BatchPayloadTooLarge { .. } => Self::BatchLimitExceeded,
            RemoteCasError::InvalidItemStatus { .. }
            | RemoteCasError::InvalidSignatureFlag { .. } => Self::InvalidStatus,
            RemoteCasError::InvalidOrgId | RemoteCasError::UnauthorizedPush { .. } => Self::InvalidNamespace,
            RemoteCasError::PayloadTooLarge { .. } => Self::RecordTooLarge,
            RemoteCasError::UnsignedPublicRecord { .. } => Self::UntrustedRecord,
            RemoteCasError::RecordDigestMismatch { .. } => Self::RecordDigestMismatch,
            RemoteCasError::InvalidOidcJwt => Self::InvalidOidcJwt,
            RemoteCasError::FormattedTextOverflow => Self::FormattedTextOverflow,
        }
    }
}

impl blaze_text::DebugForm for DeltaSyncError {
    fn debug_form(&self, out: &mut dyn Put) {
        self.show(out);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum DeltaSyncPlant {
    SkipRecordDigestVerify,
    CorruptIbltPeelXor,
    SkipSignatureVerify,
    SkipRibbonTrailerVerify,
    SkipSingleflightDedup,
}

impl blaze_own::planted::Plants for DeltaSyncPlant {}

/// Production code can only construct the empty control set.
#[derive(Clone, Copy)]
pub struct DeltaSyncPlants(Option<DeltaSyncPlant>);

impl DeltaSyncPlants {
    pub const NONE: Self = Self(None);

    #[cfg(test)]
    pub const fn single(plant: DeltaSyncPlant) -> Self {
        Self(Some(plant))
    }

    fn has(self, plant: DeltaSyncPlant) -> bool {
        self.0 == Some(plant)
    }
}

#[derive(Clone, Copy)]
pub struct DeltaSyncLimits {
    pub max_frame_bytes: usize,
    pub max_digest_count: usize,
    pub max_iblt_symbols: u32,
    pub max_record_bytes: u64,
    pub max_batch_keys: usize,
    pub max_reconcile_rounds: u32,
}

impl DeltaSyncLimits {
    pub const SHIPPED: Self = Self {
        max_frame_bytes: MAX_BATCH_PAYLOAD_BYTES + 64 * 1024,
        max_digest_count: 4096,
        max_iblt_symbols: MAX_IBLT_SYMBOLS,
        max_record_bytes: DEFAULT_MAX_RECORD_BYTES,
        max_batch_keys: MAX_BATCH_KEYS,
        max_reconcile_rounds: 6,
    };
}

fn size(value: u32) -> usize {
    let [a, b, c, d] = value.to_le_bytes();
    usize::from(u16::from_le_bytes([a, b])) | (usize::from(u16::from_le_bytes([c, d])) << 16)
}

fn read_u32(bytes: &[u8], offset: usize) -> Result<u32, DeltaSyncError> {
    let field = bytes.get(offset..).and_then(|tail| tail.get(..4))
        .ok_or(DeltaSyncError::InvalidLength)?;
    Ok(u32::from_le_bytes(field.try_into().map_err(DeltaSyncError::field_width)?))
}

fn key_words(key: &[u8; 32]) -> [u64; 4] {
    let [
        a0, a1, a2, a3, a4, a5, a6, a7,
        b0, b1, b2, b3, b4, b5, b6, b7,
        c0, c1, c2, c3, c4, c5, c6, c7,
        d0, d1, d2, d3, d4, d5, d6, d7,
    ] = *key;
    [
        u64::from_le_bytes([a0, a1, a2, a3, a4, a5, a6, a7]),
        u64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7]),
        u64::from_le_bytes([c0, c1, c2, c3, c4, c5, c6, c7]),
        u64::from_le_bytes([d0, d1, d2, d3, d4, d5, d6, d7]),
    ]
}

fn domain_hash(domain: &[u8], bytes: &[u8]) -> [u8; 32] {
    let mut hasher = blaze_ids::b3::Hasher::new();
    hasher.update(domain);
    hasher.update(bytes);
    hasher.finalize()
}

fn ct_eq(a: &[u8], b: &[u8]) -> bool {
    a.len() == b.len() && a.iter().zip(b).fold(0, |diff, (a, b)| diff | (a ^ b)) == 0
}

pub const STATEMENT_DOMAIN: &[u8] = b"blaze-remote-cas-statement-v1\0";

#[derive(Clone, Copy)]
pub enum RecordTrust {
    Ed25519Signed { public_key: [u8; 32], signature: [u8; 64] },
    /// The transport authenticated this response as coming from the named organization's batch endpoint.
    OrgAuthenticatedBatch { org_id: FixedOrgId },
    Unsigned,
}

/// The public tag includes a NUL so it cannot collide with any valid organization slug.
pub fn statement_signing_parts<'a>(
    namespace: &'a RecordNamespace,
    key: &'a [u8; 32],
    len_le64: &'a [u8; 8],
) -> [&'a [u8]; 4] {
    let ns_tag: &[u8] = match namespace {
        RecordNamespace::PublicOss => b"public\0",
        RecordNamespace::OrgPrivate { org_id } => org_id.as_str().as_bytes(),
    };
    [STATEMENT_DOMAIN, ns_tag, key, len_le64]
}

#[derive(Clone, Copy)]
/// A borrowed payload whose namespace, size, trust and content digest have been checked.
pub struct VerifiedCasRecord<'a> {
    namespace: RecordNamespace,
    key: [u8; 32],
    payload: &'a [u8],
    signature_verified: bool,
}

impl<'a> VerifiedCasRecord<'a> {
    pub const fn namespace(&self) -> RecordNamespace {
        self.namespace
    }

    pub const fn key(&self) -> &[u8; 32] {
        &self.key
    }

    pub const fn payload(&self) -> &'a [u8] {
        self.payload
    }

    pub(crate) const fn signature_verified(&self) -> bool {
        self.signature_verified
    }
}

pub fn verify_record_for_cas<'a>(
    expected_ns: RecordNamespace,
    expected_key: &[u8; 32],
    payload: &'a [u8],
    trust: RecordTrust,
    trusted_pubkeys: &[[u8; 32]],
    require_signed: bool,
    limits: DeltaSyncLimits,
) -> Result<VerifiedCasRecord<'a>, DeltaSyncError> {
    verify_record_for_cas_planted(
        expected_ns, expected_key, payload, trust, trusted_pubkeys, require_signed, limits,
        DeltaSyncPlants::NONE,
    )
}

pub fn verify_record_for_cas_planted<'a>(
    expected_ns: RecordNamespace,
    expected_key: &[u8; 32],
    payload: &'a [u8],
    trust: RecordTrust,
    trusted_pubkeys: &[[u8; 32]],
    require_signed: bool,
    limits: DeltaSyncLimits,
    plant: DeltaSyncPlants,
) -> Result<VerifiedCasRecord<'a>, DeltaSyncError> {
    expected_ns.validate()?;
    let len = u64::try_from(payload.len()).map_err(|_width| DeltaSyncError::RecordTooLarge)?;
    if len > limits.max_record_bytes.min(DEFAULT_MAX_RECORD_BYTES) {
        return Err(DeltaSyncError::RecordTooLarge);
    }

    if !plant.has(DeltaSyncPlant::SkipSignatureVerify) {
        let trusted = match trust {
            RecordTrust::Ed25519Signed { public_key, signature } => {
                trusted_pubkeys.contains(&public_key)
                    && blaze_ed25519::verify_parts(
                        &public_key,
                        &statement_signing_parts(&expected_ns, expected_key, &len.to_le_bytes()),
                        &signature,
                    ).is_ok()
            }
            RecordTrust::OrgAuthenticatedBatch { org_id } => {
                expected_ns == (RecordNamespace::OrgPrivate { org_id })
            }
            RecordTrust::Unsigned => !require_signed && expected_ns != RecordNamespace::PublicOss,
        };
        if !trusted {
            return Err(DeltaSyncError::UntrustedRecord);
        }
    }

    if !plant.has(DeltaSyncPlant::SkipRecordDigestVerify)
        && !ct_eq(&blaze_ids::b3::hash(payload), expected_key)
    {
        return Err(DeltaSyncError::RecordDigestMismatch);
    }
    Ok(VerifiedCasRecord {
        namespace: expected_ns,
        key: *expected_key,
        payload,
        signature_verified: !plant.has(DeltaSyncPlant::SkipSignatureVerify)
            && matches!(trust, RecordTrust::Ed25519Signed { .. }),
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum WorktreeSyncKind {
    DirectCasHit,
    HardlinkOrReflink,
}

#[derive(Clone, Copy)]
pub struct WorktreeSyncHit {
    pub key: [u8; 32],
    pub kind: WorktreeSyncKind,
}

impl WorktreeSyncHit {
    /// Validate the bytes from the peer's open record before linking that record into CAS.
    pub fn verify_for_link<'a>(
        &self,
        namespace: RecordNamespace,
        payload: &'a [u8],
        trust: RecordTrust,
        trusted_pubkeys: &[[u8; 32]],
        require_signed: bool,
        limits: DeltaSyncLimits,
    ) -> Result<VerifiedCasRecord<'a>, DeltaSyncError> {
        verify_record_for_cas(namespace, &self.key, payload, trust, trusted_pubkeys, require_signed, limits)
    }
}

#[blaze::linear]
pub struct WorktreeSyncPlan {
    hits: Vec<WorktreeSyncHit>,
}

impl WorktreeSyncPlan {
    pub fn hits(&self) -> &[WorktreeSyncHit] {
        self.hits.as_slice()
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for WorktreeSyncPlan {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { hits } = self;
        hits.drop_with(alloc);
    }
}

pub struct CrossWorktreeSync;

impl CrossWorktreeSync {
    pub fn reconcile_worktree_stores(
        local_keys: &[[u8; 32]],
        peer_keys: &[[u8; 32]],
        shared_backing_store: &[[u8; 32]],
        seed: u32,
        limits: DeltaSyncLimits,
    ) -> Result<WorktreeSyncPlan, DeltaSyncError> using alloc: Alloc<'_> {
        reconcile_worktree_stores(local_keys, peer_keys, shared_backing_store, seed, limits)
    }
}

/// Compute peer-only keys from the sketch and classify the storage operation for each key.
pub fn reconcile_worktree_stores(
    local_keys: &[[u8; 32]],
    peer_keys: &[[u8; 32]],
    shared_backing_store: &[[u8; 32]],
    seed: u32,
    limits: DeltaSyncLimits,
) -> Result<WorktreeSyncPlan, DeltaSyncError> using alloc: Alloc<'_> {
    let max_symbols = limits.max_iblt_symbols.min(MAX_IBLT_SYMBOLS);
    let mut end = DEFAULT_INITIAL_IBLT_SYMBOLS.min(max_symbols);
    if end == 0 {
        return Err(DeltaSyncError::ReconcileBudgetExceeded);
    }
    let mut diff = LinearGuard::new(
        RatelessSketch::from_keys(&[], 0, 0, seed)?,
        move |v: RatelessSketch| v.drop_with(alloc),
    );
    let mut start = 0;
    for _ in 0..limits.max_reconcile_rounds {
        let local = LinearGuard::new(
            RatelessSketch::from_keys(local_keys, start, end - start, seed)?,
            move |v: RatelessSketch| v.drop_with(alloc),
        );
        let peer = LinearGuard::new(
            RatelessSketch::from_keys(peer_keys, start, end - start, seed)?,
            move |v: RatelessSketch| v.drop_with(alloc),
        );
        let tail = LinearGuard::new(peer.subtract(&local)?, move |v: RatelessSketch| v.drop_with(alloc));
        diff.extend_from(&tail)?;
        let outcome = LinearGuard::new(diff.peel()?, move |v: PeelOutcome| v.drop_with(alloc));
        match &*outcome {
            PeelOutcome::Complete { only_local, only_remote } => {
                if only_local.len() + only_remote.len() > limits.max_digest_count {
                    return Err(DeltaSyncError::DigestLimitExceeded);
                }
                return classify_worktree_hits(only_local.as_slice(), shared_backing_store);
            }
            PeelOutcome::NeedMore { next_symbol_count } => {
                start = end;
                end = (*next_symbol_count).min(max_symbols);
                if end <= start {
                    break;
                }
            }
        }
    }
    Err(DeltaSyncError::ReconcileBudgetExceeded)
}

fn classify_worktree_hits(
    keys: &[[u8; 32]],
    shared: &[[u8; 32]],
) -> Result<WorktreeSyncPlan, DeltaSyncError> using alloc: Alloc<'_> {
    let mut sorted = LinearGuard::new(Vec::new(), move |v: Vec<[u8; 32]>| v.drop_with(alloc));
    let shared = if keys.is_empty() || shared.windows(2).all(|pair| matches!(pair, [a, b] if a <= b)) {
        shared
    } else {
        if core::mem::size_of_val(shared) > MAX_BATCH_PAYLOAD_BYTES {
            return Err(DeltaSyncError::DigestLimitExceeded);
        }
        sorted.try_extend_from_slice(shared).map_err(DeltaSyncError::allocation)?;
        sorted.as_mut_slice().sort_unstable();
        sorted.as_slice()
    };
    let mut hits = LinearGuard::new(
        Vec::try_with_capacity(keys.len()).map_err(DeltaSyncError::allocation)?,
        move |v: Vec<WorktreeSyncHit>| v.drop_with(alloc),
    );
    for &key in keys {
        let kind = if shared.binary_search(&key).is_ok() {
            WorktreeSyncKind::DirectCasHit
        } else {
            WorktreeSyncKind::HardlinkOrReflink
        };
        hits.try_push(WorktreeSyncHit { key, kind }).map_err(DeltaSyncError::insertion)?;
    }
    Ok(WorktreeSyncPlan { hits: LinearGuard::dismiss(hits) })
}

/// Canonical 6-byte magic of Blaze's ONE unified `BZWC01` wire codec (`crates/blaze-format/src/wire_codec.rs`).
pub const BZWC01_MAGIC: [u8; 6] = *b"BZWC01";

/// Fixed 56-byte header size of Blaze's ONE unified `BZWC01` wire codec.
pub const BZWC01_HEADER_BYTES: usize = 56;

/// Canonical domain separation string for `BZWC01` inner payload digests.
const BZWC01_DIGEST_DOMAIN: &str = "blaze-format wire_codec BZWC01 v1";

/// Computes the canonical `BZWC01` inner payload digest (`blaze_format::wire_codec::payload_digest`).
pub(crate) fn bzwc01_payload_digest(payload_kind: u8, raw: &[u8]) -> [u8; 32] {
    let mut hasher = blaze_ids::Hasher::new(BZWC01_DIGEST_DOMAIN);
    let len = u64::try_from(raw.len()).unwrap_or(u64::MAX);
    hasher
        .update(&[payload_kind])
        .update(&len.to_le_bytes())
        .update(raw);
    hasher.finish().0
}

/// Mirrors `blaze_format::wire_codec::inspect_code_frame` until this crate can add
/// `blaze-format.workspace = true`. Nonempty compressed streams require full decoding
/// to check stream termination and the inner payload digest.
pub(crate) fn validate_bzwc01_frame(frame: &[u8]) -> Result<(), DeltaSyncError> {
    if frame.len() < BZWC01_HEADER_BYTES {
        return Err(DeltaSyncError::InvalidHeader);
    }
    if !frame.starts_with(&BZWC01_MAGIC) || !matches!(frame.get(6..8), Some(&[1, 0])) {
        return Err(DeltaSyncError::InvalidHeader);
    }
    let length = frame.get(16..24).ok_or(DeltaSyncError::InvalidLength)?;
    let raw_len = u64::from_le_bytes(length.try_into().map_err(DeltaSyncError::field_width)?);
    if raw_len > DEFAULT_MAX_RECORD_BYTES {
        return Err(DeltaSyncError::RecordTooLarge);
    }
    let Some(&[kind, method, flags, 0, 0, 0, 0, 0]) = frame.get(8..16) else {
        return Err(DeltaSyncError::InvalidHeader);
    };
    // Only Aarch64Code and X86_64Code payloads are valid here.
    if kind != 3 && kind != 4 {
        return Err(DeltaSyncError::InvalidHeader);
    }
    let digest = frame.get(24..BZWC01_HEADER_BYTES).ok_or(DeltaSyncError::InvalidLength)?;
    let body = frame.get(BZWC01_HEADER_BYTES..).ok_or(DeltaSyncError::InvalidLength)?;
    match method {
        // Method::Raw (0): forbids transform flags and binds exact body length + inner BLAKE3 digest.
        0 => {
            if flags != 0 {
                return Err(DeltaSyncError::InvalidHeader);
            }
            let body_len = u64::try_from(body.len()).map_err(DeltaSyncError::length_overflow)?;
            if raw_len != body_len {
                return Err(DeltaSyncError::InvalidLength);
            }
            if !ct_eq(&bzwc01_payload_digest(kind, body), digest) {
                return Err(DeltaSyncError::InvalidDigest);
            }
        }
        // Method::Rans4 (3) / Method::LzRans4 (4): architecture-matching BCJ flags only; non-zero
        // uncompressed_len MUST carry a non-empty compressed body and non-zero inner digest slot.
        // Outer BLAKE3 + Ed25519/OrgAuthenticatedBatch verification in `verify_record_for_cas`
        // covers every compressed byte; full rANS/LZ decoding stays in `blaze-format::wire_codec`
        // (Rule 30: zero duplicate codec).
        3 | 4 => {
            let allowed_flag = if kind == 3 { 0x01 } else { 0x02 };
            if (flags & !allowed_flag) != 0 {
                return Err(DeltaSyncError::InvalidHeader);
            }
            if raw_len == 0 {
                // Only Rans4 accepts empty output, with no stream bytes.
                if method == 4 || !body.is_empty() {
                    return Err(DeltaSyncError::InvalidLength);
                }
                if !ct_eq(&bzwc01_payload_digest(kind, body), digest) {
                    return Err(DeltaSyncError::InvalidDigest);
                }
            } else {
                if body.is_empty() {
                    return Err(DeltaSyncError::InvalidLength);
                }
                if ct_eq(digest, &[0; 32]) {
                    return Err(DeltaSyncError::InvalidDigest);
                }
            }
        }
        1 | 2 | 5..=u8::MAX => return Err(DeltaSyncError::InvalidHeader),
    }
    Ok(())
}

/// One function-granular `CodeRecord` entry inside a release manifest (carried over `BZWC01`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct FunctionCodeRecordRef {
    pub fn_id: u32,
    pub key: [u8; 32],
    pub wire_bytes: u64,
    pub namespace: RecordNamespace,
}

/// Borrowed view of locally cached content-addressed `CodeRecord` keys in `~/.blaze/store`.
#[derive(Clone, Copy)]
pub struct LocalStoreIndex<'a> {
    pub namespace: RecordNamespace,
    pub local_keys: &'a [[u8; 32]],
    pub bloom_blocks: Option<&'a [BloomBlock]>,
}

/// Remote release manifest listing every function's `BZWC01` `CodeRecord` in the target release.
#[derive(Clone, Copy)]
pub struct RemoteReleaseManifest<'a> {
    pub namespace: RecordNamespace,
    pub functions: &'a [FunctionCodeRecordRef],
    pub iblt_seed: u32,
    pub require_signed_public: bool,
}

/// Linear function-granular delta upgrade plan produced by [`plan_function_delta_upgrade`].
///
/// Contains ONLY the changed/missing function `CodeRecord`s peeled by rateless IBLT (with optional
/// split-block Bloom fast-reject) and verifies each delivered `BZWC01` delta payload fail-closed.
#[blaze::linear]
pub struct FunctionDeltaUpgradePlan {
    namespace: RecordNamespace,
    require_signed_public: bool,
    limits: DeltaSyncLimits,
    full_segment_bytes: u64,
    delta_bytes: u64,
    reused_functions: u32,
    reconcile_rounds: u32,
    iblt_symbols_used: u32,
    missing_functions: Vec<FunctionCodeRecordRef>,
}

impl FunctionDeltaUpgradePlan {
    #[inline]
    pub const fn namespace(&self) -> RecordNamespace {
        self.namespace
    }

    #[inline]
    pub const fn full_segment_bytes(&self) -> u64 {
        self.full_segment_bytes
    }

    #[inline]
    pub const fn delta_bytes(&self) -> u64 {
        self.delta_bytes
    }

    #[inline]
    pub const fn reused_functions(&self) -> u32 {
        self.reused_functions
    }

    #[inline]
    pub const fn reconcile_rounds(&self) -> u32 {
        self.reconcile_rounds
    }

    #[inline]
    pub const fn iblt_symbols_used(&self) -> u32 {
        self.iblt_symbols_used
    }

    #[inline]
    pub fn missing_functions(&self) -> &[FunctionCodeRecordRef] {
        self.missing_functions.as_slice()
    }

    /// Rule-74 verify-once fail-closed check for a delivered `BZWC01` function `CodeRecord` delta.
    ///
    /// Enforces canonical `BZWC01` framing, exact byte length, strict `PublicOss` vs `OrgPrivate`
    /// tenant authentication (refusing `RecordTrust::Unsigned` unconditionally), and constant-time
    /// BLAKE3 content digest equality.
    pub fn verify_delta_payload<'a>(
        &self,
        fn_key: &[u8; 32],
        bzwc01_payload: &'a [u8],
        trust: RecordTrust,
        trusted_pubkeys: &[[u8; 32]],
    ) -> Result<VerifiedCasRecord<'a>, DeltaSyncError> {
        let Some(expected) = self
            .missing_functions
            .as_slice()
            .iter()
            .find(|entry| ct_eq(&entry.key, fn_key))
        else {
            return Err(DeltaSyncError::UnexpectedResponse);
        };
        let actual_len =
            u64::try_from(bzwc01_payload.len()).map_err(DeltaSyncError::length_overflow)?;
        if actual_len != expected.wire_bytes {
            return Err(DeltaSyncError::InvalidLength);
        }
        validate_bzwc01_frame(bzwc01_payload)?;
        verify_record_for_cas(
            self.namespace,
            fn_key,
            bzwc01_payload,
            trust,
            trusted_pubkeys,
            // Require explicit trust for both PublicOss (Ed25519) and OrgPrivate (OrgAuthenticatedBatch or Ed25519).
            true,
            self.limits,
        )
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for FunctionDeltaUpgradePlan {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { missing_functions, .. } = self;
        missing_functions.drop_with(alloc);
    }
}

/// Plans a function-granular `CodeRecord` delta upgrade over Blaze's ONE `BZWC01` wire codec
/// using rateless IBLT reconciliation (+ optional split-block Bloom fast-reject) while strictly
/// enforcing `PublicOss` vs `OrgPrivate` tenant isolation.
pub fn plan_function_delta_upgrade(
    local_store_index: LocalStoreIndex<'_>,
    remote_manifest: RemoteReleaseManifest<'_>,
    limits: DeltaSyncLimits,
) -> Result<FunctionDeltaUpgradePlan, DeltaSyncError> using alloc: Alloc<'_> {
    local_store_index.namespace.validate()?;
    remote_manifest.namespace.validate()?;
    if local_store_index.namespace != remote_manifest.namespace {
        return Err(DeltaSyncError::InvalidNamespace);
    }

    if core::mem::size_of_val(remote_manifest.functions) > MAX_BATCH_PAYLOAD_BYTES
        || core::mem::size_of_val(local_store_index.local_keys) > MAX_BATCH_PAYLOAD_BYTES
    {
        return Err(DeltaSyncError::DigestLimitExceeded);
    }
    let min_wire_bytes =
        u64::try_from(BZWC01_HEADER_BYTES).map_err(DeltaSyncError::length_overflow)?;
    let mut full_segment_bytes = 0u64;
    let mut bloom_guaranteed_missing = LinearGuard::new(
        Vec::new(),
        move |v: Vec<[u8; 32]>| v.drop_with(alloc),
    );
    let mut iblt_remote_candidates = LinearGuard::new(
        Vec::try_with_capacity(remote_manifest.functions.len())
            .map_err(DeltaSyncError::allocation)?,
        move |v: Vec<[u8; 32]>| v.drop_with(alloc),
    );

    let mut key_lengths = LinearGuard::new(
        Vec::try_with_capacity(remote_manifest.functions.len())
            .map_err(DeltaSyncError::allocation)?,
        move |v: Vec<([u8; 32], u64)>| v.drop_with(alloc),
    );
    for entry in remote_manifest.functions {
        if entry.namespace != remote_manifest.namespace {
            return Err(DeltaSyncError::InvalidNamespace);
        }
        if entry.wire_bytes < min_wire_bytes {
            return Err(DeltaSyncError::InvalidLength);
        }
        if entry.wire_bytes > limits.max_record_bytes.min(DEFAULT_MAX_RECORD_BYTES) {
            return Err(DeltaSyncError::RecordTooLarge);
        }
        key_lengths
            .try_push((entry.key, entry.wire_bytes))
            .map_err(DeltaSyncError::insertion)?;
        full_segment_bytes = full_segment_bytes
            .checked_add(entry.wire_bytes)
            .ok_or(DeltaSyncError::InvalidLength)?;

        if local_store_index.bloom_blocks.is_some_and(|blocks| !bloom_blocks_might_have(blocks, &entry.key)) {
            bloom_guaranteed_missing
                .try_push(entry.key)
                .map_err(DeltaSyncError::insertion)?;
        } else {
            iblt_remote_candidates
                .try_push(entry.key)
                .map_err(DeltaSyncError::insertion)?;
        }
    }
    // Reject manifests declaring conflicting wire lengths for identical content-addressed keys.
    key_lengths.as_mut_slice().sort_unstable_by(|a, b| a.0.cmp(&b.0));
    for pair in key_lengths.as_slice().windows(2) {
        if matches!(pair, [a, b] if a.0 == b.0 && a.1 != b.1) {
            return Err(DeltaSyncError::InvalidLength);
        }
    }
    drop(key_lengths);

    let mut missing_keys = LinearGuard::new(
        Vec::new(),
        move |v: Vec<[u8; 32]>| v.drop_with(alloc),
    );
    canonicalize(&mut bloom_guaranteed_missing)?;
    if bloom_guaranteed_missing.len() > limits.max_digest_count {
        return Err(DeltaSyncError::DigestLimitExceeded);
    }
    missing_keys
        .try_extend_from_slice(bloom_guaranteed_missing.as_slice())
        .map_err(DeltaSyncError::allocation)?;

    let mut reconcile_rounds = 0u32;
    let mut iblt_symbols_used = 0u32;

    if !iblt_remote_candidates.is_empty() {
        canonicalize(&mut iblt_remote_candidates)?;
        // Scope local store keys through a RibbonFilter of remote candidates (0% FN, ~0.1% FP)
        // so unrelated cached crates in `~/.blaze/store` cannot bloat the IBLT difference set!
        let remote_ribbon = LinearGuard::new(
            RibbonFilter::from_keys(iblt_remote_candidates.as_slice())?,
            move |r: RibbonFilter| r.drop_with(alloc),
        );
        let mut scoped_local = LinearGuard::new(
            Vec::new(),
            move |v: Vec<[u8; 32]>| v.drop_with(alloc),
        );
        for &k in local_store_index.local_keys {
            if remote_ribbon.contains(&k) {
                scoped_local
                    .try_push(k)
                    .map_err(DeltaSyncError::insertion)?;
            }
        }
        canonicalize(&mut scoped_local)?;
        drop(remote_ribbon);

        let max_symbols = limits.max_iblt_symbols.min(MAX_IBLT_SYMBOLS);
        let mut end = DEFAULT_INITIAL_IBLT_SYMBOLS.min(max_symbols);
        if end == 0 || limits.max_reconcile_rounds == 0 {
            return Err(DeltaSyncError::ReconcileBudgetExceeded);
        }
        let mut diff = LinearGuard::new(
            RatelessSketch::from_keys(&[], 0, 0, remote_manifest.iblt_seed)?,
            move |v: RatelessSketch| v.drop_with(alloc),
        );
        let mut start = 0u32;
        let mut peeled = false;
        for round in 1..=limits.max_reconcile_rounds {
            reconcile_rounds = round;
            iblt_symbols_used = end;
            let local = LinearGuard::new(
                RatelessSketch::from_keys(
                    scoped_local.as_slice(),
                    start,
                    end - start,
                    remote_manifest.iblt_seed,
                )?,
                move |v: RatelessSketch| v.drop_with(alloc),
            );
            let remote = LinearGuard::new(
                RatelessSketch::from_keys(
                    iblt_remote_candidates.as_slice(),
                    start,
                    end - start,
                    remote_manifest.iblt_seed,
                )?,
                move |v: RatelessSketch| v.drop_with(alloc),
            );
            let tail = LinearGuard::new(
                remote.subtract(&local)?,
                move |v: RatelessSketch| v.drop_with(alloc),
            );
            diff.extend_from(&tail)?;
            let outcome = LinearGuard::new(diff.peel()?, move |v: PeelOutcome| v.drop_with(alloc));
            match &*outcome {
                PeelOutcome::Complete { only_local: remote_only, only_remote: _ } => {
                    if missing_keys.len().saturating_add(remote_only.len()) > limits.max_digest_count {
                        return Err(DeltaSyncError::DigestLimitExceeded);
                    }
                    missing_keys
                        .try_extend_from_slice(remote_only.as_slice())
                        .map_err(DeltaSyncError::allocation)?;
                    peeled = true;
                    break;
                }
                PeelOutcome::NeedMore { next_symbol_count } => {
                    start = end;
                    end = (*next_symbol_count).min(max_symbols);
                    if end <= start {
                        break;
                    }
                }
            }
        }
        if !peeled {
            return Err(DeltaSyncError::ReconcileBudgetExceeded);
        }
    }

    canonicalize(&mut missing_keys)?;
    if missing_keys.len() > limits.max_digest_count {
        return Err(DeltaSyncError::DigestLimitExceeded);
    }
    let mut missing_functions = LinearGuard::new(
        Vec::try_with_capacity(missing_keys.len()).map_err(DeltaSyncError::allocation)?,
        move |v: Vec<FunctionCodeRecordRef>| v.drop_with(alloc),
    );
    // Canonicalization gives every missing key one stable slot, even for shared records.
    let mut accounted = LinearGuard::new(Vec::new(), move |v: Vec<u8>| v.drop_with(alloc));
    accounted.try_resize(missing_keys.len(), 0).map_err(DeltaSyncError::allocation)?;
    let mut delta_bytes = 0u64;
    let mut reused_functions = 0u32;

    for &entry in remote_manifest.functions {
        if let Ok(slot) = missing_keys.as_slice().binary_search(&entry.key) {
            missing_functions
                .try_push(entry)
                .map_err(DeltaSyncError::insertion)?;
            let counted = accounted.as_mut_slice().get_mut(slot).ok_or(DeltaSyncError::InvalidLength)?;
            if *counted == 0 {
                *counted = 1;
                delta_bytes = delta_bytes
                    .checked_add(entry.wire_bytes)
                    .ok_or(DeltaSyncError::InvalidLength)?;
            }
        } else {
            reused_functions = reused_functions.saturating_add(1);
        }
    }

    Ok(FunctionDeltaUpgradePlan {
        namespace: remote_manifest.namespace,
        require_signed_public: remote_manifest.require_signed_public,
        limits,
        full_segment_bytes,
        delta_bytes,
        reused_functions,
        reconcile_rounds,
        iblt_symbols_used,
        missing_functions: LinearGuard::dismiss(missing_functions),
    })
}

pub const RIBBON_MAGIC: [u8; 8] = *b"BLZRIB01";
pub const RIBBON_VERSION: u32 = 1;
pub const RIBBON_HEADER_BYTES: usize = 24;
pub const RIBBON_TRAILER_BYTES: usize = 32;
pub const RIBBON_BAND_WIDTH: u8 = 64;
pub const RIBBON_DEFAULT_FP_BITS: u8 = 10;
pub const RIBBON_TRAILER_DOMAIN: &[u8] = b"blaze-remote-cas-ribbon-v1\0";
pub const MAX_RIBBON_SLOTS: u32 = 16_777_216;

fn copy_vec<T: Copy>(values: &[T]) -> Result<Vec<T>, DeltaSyncError> using alloc: Alloc<'_> {
    Vec::try_from_slice(values).map_err(DeltaSyncError::allocation)
}

fn filled_vec<T: Copy>(len: usize, value: T) -> Result<Vec<T>, DeltaSyncError> using alloc: Alloc<'_> {
    let mut result = LinearGuard::new(
        Vec::try_with_capacity(len).map_err(DeltaSyncError::allocation)?,
        move |v: Vec<T>| v.drop_with(alloc),
    );
    for _ in 0..len {
        result.try_push(value).map_err(DeltaSyncError::insertion)?;
    }
    Ok(LinearGuard::dismiss(result))
}

fn sorted_keys(keys: &[[u8; 32]]) -> Result<Vec<[u8; 32]>, DeltaSyncError> using alloc: Alloc<'_> {
    if core::mem::size_of_val(keys) > MAX_BATCH_PAYLOAD_BYTES {
        return Err(DeltaSyncError::DigestLimitExceeded);
    }
    let mut keys = LinearGuard::new(copy_vec(keys)?, move |v: Vec<[u8; 32]>| v.drop_with(alloc));
    canonicalize(&mut keys)?;
    Ok(LinearGuard::dismiss(keys))
}

fn canonicalize(keys: &mut Vec<[u8; 32]>) -> Result<(), DeltaSyncError> {
    let slice = keys.as_mut_slice();
    slice.sort_unstable();
    let mut previous = None;
    let mut len = 0;
    for read in 0..slice.len() {
        let key = *slice.get(read).ok_or(DeltaSyncError::InvalidLength)?;
        if previous != Some(key) {
            *slice.get_mut(len).ok_or(DeltaSyncError::InvalidLength)? = key;
            previous = Some(key);
            len += 1;
        }
    }
    keys.truncate(len);
    Ok(())
}

// SplitMix64 avalanche shared by the Bloom and ribbon filters.
#[inline]
const fn mix64(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

#[inline]
fn key_lanes(key: &[u8; 32], seed: u32) -> [u64; 4] {
    let s = u64::from(seed).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    let [w0, w1, w2, w3] = key_words(key);
    let a = mix64(w0 ^ 0x9e37_79b9_7f4a_7c15 ^ s);
    let b = mix64(w1 ^ 0xbf58_476d_1ce4_e5b9 ^ s.rotate_left(17));
    let c = mix64(w2 ^ 0x94d0_49bb_1331_11eb ^ s.rotate_left(33));
    let d = mix64(w3 ^ 0x517c_c1b7_2722_0a95 ^ s.rotate_left(49));
    [a, b, c, d]
}

#[inline]
pub(super) fn filter_hashes(key: &[u8; 32], seed: u32) -> (u64, u64, u64) {
    let [a, b, c, d] = key_lanes(key, seed);
    let h_start = mix64(a ^ b.rotate_left(17) ^ c.rotate_left(37) ^ d.rotate_left(53));
    let h_coeff = mix64(c ^ d.rotate_left(19) ^ a.rotate_left(41) ^ b.rotate_left(59));
    let h_rhs = mix64(b ^ a.rotate_left(23) ^ d.rotate_left(43) ^ c.rotate_left(11));
    (h_start, h_coeff, h_rhs)
}

#[derive(Clone, Copy, Default)]
struct Row {
    coeff: u64,
    rhs: u16,
}

fn ribbon_body_len(num_slots: u32, fp_bits: u8) -> Result<usize, DeltaSyncError> {
    if !(1..=16).contains(&fp_bits) {
        return Err(DeltaSyncError::InvalidFingerprintBits);
    }
    if num_slots != 0 && !(u32::from(RIBBON_BAND_WIDTH)..=MAX_RIBBON_SLOTS).contains(&num_slots) {
        return Err(DeltaSyncError::InvalidSlotCount);
    }
    let bits = num_slots * u32::from(fp_bits);
    Ok(size(bits / 8 + u32::from(bits % 8 != 0)))
}

fn fingerprint_mask(fp_bits: u8) -> u16 {
    u16::MAX >> (16 - fp_bits)
}

fn ribbon_equation(key: &[u8; 32], seed: u32, slots: u32, fp_bits: u8) -> (usize, Row) {
    let (h_start, h_coeff, h_rhs) = filter_hashes(key, seed);
    let starts = u64::from(slots - u32::from(RIBBON_BAND_WIDTH) + 1);
    let [_, _, _, _, a, b, c, d] = ((h_start >> 32) * starts).to_le_bytes();
    let start = size(u32::from_le_bytes([a, b, c, d]));
    let [lo, hi, ..] = h_rhs.to_le_bytes();
    (start, Row { coeff: h_coeff | 1, rhs: u16::from_le_bytes([lo, hi]) & fingerprint_mask(fp_bits) })
}

fn insert(key: &[u8; 32], seed: u32, slots: u32, fp_bits: u8, rows: &mut [Row]) -> bool {
    let (mut slot, mut row) = ribbon_equation(key, seed, slots, fp_bits);
    while row.coeff != 0 {
        let Some(pivot) = rows.get_mut(slot) else { return false };
        if pivot.coeff == 0 {
            *pivot = row;
            return true;
        }
        row.coeff ^= pivot.coeff;
        row.rhs ^= pivot.rhs;
        if row.coeff != 0 {
            let shift = row.coeff.trailing_zeros();
            row.coeff >>= shift;
            slot += size(shift);
        }
    }
    row.rhs == 0
}

fn slot_position(slot: usize, fp_bits: u8) -> (usize, usize) {
    let width = usize::from(fp_bits);
    let intra_group_bits = slot % 8 * width;
    (slot / 8 * width + intra_group_bits / 8, intra_group_bits % 8)
}

fn read_slot(packed: &[u8], slot: usize, fp_bits: u8) -> Option<u16> {
    let (byte, shift) = slot_position(slot, fp_bits);
    let mut field = [0; 4];
    let bits = shift + usize::from(fp_bits);
    let len = bits / 8 + usize::from(bits % 8 != 0);
    field.get_mut(..len)?.copy_from_slice(packed.get(byte..)?.get(..len)?);
    let mask = fingerprint_mask(fp_bits);
    let [lo, hi, ..] = (u32::from_le_bytes(field) >> shift).to_le_bytes();
    Some(u16::from_le_bytes([lo, hi]) & mask)
}

fn solve(rows: &[Row], fp_bits: u8, body_len: usize) -> Result<Vec<u8>, DeltaSyncError> using alloc: Alloc<'_> {
    let mut packed = LinearGuard::new(filled_vec(body_len, 0u8)?, move |v: Vec<u8>| v.drop_with(alloc));
    let mut planes = [0u64; 16];
    for (slot, &Row { coeff, rhs }) in rows.iter().enumerate().rev() {
        let mut value = 0u16;
        for (bit, plane) in planes.iter_mut().take(usize::from(fp_bits)).enumerate() {
            let future = *plane << 1;
            let solved_bit = (u64::from(rhs >> bit) ^ u64::from((future & coeff).count_ones())) & 1;
            *plane = future | solved_bit;
            value |= u16::from(solved_bit != 0) << bit;
        }
        let (byte, shift) = slot_position(slot, fp_bits);
        let field = u32::from(value) << shift;
        let tail = packed.as_mut_slice().get_mut(byte..).ok_or(DeltaSyncError::InvalidLength)?;
        for (dst, src) in tail.iter_mut().zip(field.to_le_bytes()) {
            *dst |= src;
        }
    }
    Ok(LinearGuard::dismiss(packed))
}

fn ribbon_contains(packed: &[u8], slots: u32, seed: u32, fp_bits: u8, key: &[u8; 32]) -> bool {
    if slots == 0 {
        return false;
    }
    let (start, Row { mut coeff, rhs }) = ribbon_equation(key, seed, slots, fp_bits);
    let mut fingerprint = 0;
    while coeff != 0 {
        let Some(value) = read_slot(packed, start + size(coeff.trailing_zeros()), fp_bits) else {
            return false;
        };
        fingerprint ^= value;
        coeff &= coeff - 1;
    }
    fingerprint == rhs
}

#[blaze::linear]
pub struct RibbonFilter {
    num_slots: u32,
    seed: u32,
    fp_bits: u8,
    packed: Vec<u8>,
}

impl RibbonFilter {
    pub fn empty() -> Self {
        Self { num_slots: 0, seed: 0, fp_bits: RIBBON_DEFAULT_FP_BITS, packed: Vec::new() }
    }

    pub fn from_keys(keys: &[[u8; 32]]) -> Result<Self, DeltaSyncError> using alloc: Alloc<'_> {
        Self::build(keys, RIBBON_DEFAULT_FP_BITS)
    }

    pub fn build(keys: &[[u8; 32]], fp_bits: u8) -> Result<Self, DeltaSyncError> using alloc: Alloc<'_> {
        ribbon_body_len(0, fp_bits)?;
        if keys.is_empty() {
            return Ok(Self { num_slots: 0, seed: 0, fp_bits, packed: Vec::new() });
        }
        let keys = LinearGuard::new(sorted_keys(keys)?, move |v: Vec<[u8; 32]>| v.drop_with(alloc));
        let n = u64::from(u32::try_from(keys.len()).map_err(DeltaSyncError::slot_overflow)?);
        let overhead = n / 25 + u64::from(n % 25 != 0);
        let mut num_slots = u32::try_from(n + overhead + u64::from(RIBBON_BAND_WIDTH))
            .map_err(DeltaSyncError::slot_overflow)?;
        loop {
            let body_len = ribbon_body_len(num_slots, fp_bits)?;
            let mut rows = LinearGuard::new(
                filled_vec(size(num_slots), Row::default())?,
                move |v: Vec<Row>| v.drop_with(alloc),
            );
            for seed in 0..32 {
                rows.as_mut_slice().fill(Row::default());
                if keys.as_slice().iter().all(|key| insert(key, seed, num_slots, fp_bits, rows.as_mut_slice())) {
                    return Ok(Self { num_slots, seed, fp_bits, packed: solve(rows.as_slice(), fp_bits, body_len)? });
                }
            }
            num_slots += 16.max(num_slots / 16);
        }
    }

    pub fn from_verified(filter: VerifiedRibbonFilter<'_>) -> Result<Self, DeltaSyncError> using alloc: Alloc<'_> {
        Ok(Self {
            num_slots: filter.num_slots,
            seed: filter.seed,
            fp_bits: filter.fp_bits,
            packed: copy_vec(filter.packed)?,
        })
    }

    pub fn contains(&self, key: &[u8; 32]) -> bool {
        ribbon_contains(self.packed.as_slice(), self.num_slots, self.seed, self.fp_bits, key)
    }

    pub fn encode(&self) -> Result<Vec<u8>, DeltaSyncError> using alloc: Alloc<'_> {
        let mut frame = LinearGuard::new(
            Vec::try_with_capacity(self.wire_len()).map_err(DeltaSyncError::allocation)?,
            move |v: Vec<u8>| v.drop_with(alloc),
        );
        let flags = [self.fp_bits, RIBBON_BAND_WIDTH, 0, 0];
        for part in [
            RIBBON_MAGIC.as_slice(), &RIBBON_VERSION.to_le_bytes(), &self.num_slots.to_le_bytes(),
            &self.seed.to_le_bytes(), &flags, self.packed.as_slice(),
        ] {
            frame.try_extend_from_slice(part).map_err(DeltaSyncError::allocation)?;
        }
        let trailer = domain_hash(RIBBON_TRAILER_DOMAIN, frame.as_slice());
        frame.try_extend_from_slice(&trailer).map_err(DeltaSyncError::allocation)?;
        Ok(LinearGuard::dismiss(frame))
    }

    pub const fn num_slots(&self) -> u32 { self.num_slots }
    pub const fn seed(&self) -> u32 { self.seed }
    pub const fn fp_bits(&self) -> u8 { self.fp_bits }

    pub fn wire_len(&self) -> usize {
        RIBBON_HEADER_BYTES + self.packed.len() + RIBBON_TRAILER_BYTES
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for RibbonFilter {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { packed, .. } = self;
        packed.drop_with(alloc);
    }
}

#[derive(Clone, Copy)]
pub struct VerifiedRibbonFilter<'a> {
    num_slots: u32,
    seed: u32,
    fp_bits: u8,
    packed: &'a [u8],
    trailer: &'a [u8; 32],
}

impl<'a> VerifiedRibbonFilter<'a> {
    pub fn contains(&self, key: &[u8; 32]) -> bool {
        ribbon_contains(self.packed, self.num_slots, self.seed, self.fp_bits, key)
    }

    pub const fn num_slots(&self) -> u32 { self.num_slots }
    pub const fn seed(&self) -> u32 { self.seed }
    pub const fn fp_bits(&self) -> u8 { self.fp_bits }
    pub const fn packed(&self) -> &'a [u8] { self.packed }
    pub const fn trailer(&self) -> &'a [u8; 32] { self.trailer }

    pub fn wire_len(&self) -> usize {
        RIBBON_HEADER_BYTES + self.packed.len() + RIBBON_TRAILER_BYTES
    }
}

pub fn decode_ribbon(frame: &[u8], max_frame_bytes: usize) -> Result<VerifiedRibbonFilter<'_>, DeltaSyncError> {
    decode_ribbon_planted(frame, max_frame_bytes, DeltaSyncPlants::NONE)
}

pub fn decode_ribbon_planted(
    frame: &[u8],
    max_frame_bytes: usize,
    plant: DeltaSyncPlants,
) -> Result<VerifiedRibbonFilter<'_>, DeltaSyncError> {
    if !(RIBBON_HEADER_BYTES + RIBBON_TRAILER_BYTES..=max_frame_bytes).contains(&frame.len()) {
        return Err(DeltaSyncError::InvalidLength);
    }
    if !frame.starts_with(&RIBBON_MAGIC) || read_u32(frame, 8)? != RIBBON_VERSION {
        return Err(DeltaSyncError::InvalidHeader);
    }
    let num_slots = read_u32(frame, 12)?;
    let seed = read_u32(frame, 16)?;
    let Some(&[fp_bits, RIBBON_BAND_WIDTH, 0, 0]) = frame.get(20..24) else {
        return Err(DeltaSyncError::InvalidHeader);
    };
    let end = frame.len() - RIBBON_TRAILER_BYTES;
    let payload = frame.get(..end).ok_or(DeltaSyncError::InvalidLength)?;
    let trailer = frame.get(end..).ok_or(DeltaSyncError::InvalidLength)?;
    let trailer: &[u8; RIBBON_TRAILER_BYTES] =
        trailer.try_into().map_err(DeltaSyncError::field_width)?;
    let packed = payload.get(RIBBON_HEADER_BYTES..).ok_or(DeltaSyncError::InvalidLength)?;
    if packed.len() != ribbon_body_len(num_slots, fp_bits)? {
        return Err(DeltaSyncError::InvalidLength);
    }
    let tail_bits = (num_slots * u32::from(fp_bits)) % 8;
    if tail_bits != 0 && *packed.last().ok_or(DeltaSyncError::InvalidLength)? >> tail_bits != 0 {
        return Err(DeltaSyncError::InvalidPadding);
    }
    if !plant.has(DeltaSyncPlant::SkipRibbonTrailerVerify)
        && !ct_eq(&domain_hash(RIBBON_TRAILER_DOMAIN, payload), trailer)
    {
        return Err(DeltaSyncError::InvalidDigest);
    }
    Ok(VerifiedRibbonFilter {
        num_slots, seed, fp_bits, packed, trailer,
    })
}

pub const IBLT_MAGIC: [u8; 8] = *b"BLZIBL01";
pub const IBLT_VERSION: u32 = 1;
pub const IBLT_HEADER_BYTES: usize = 20;
pub const IBLT_TRAILER_BYTES: usize = 32;
pub const IBLT_SYMBOL_BYTES: usize = 44;
pub const IBLT_TRAILER_DOMAIN: &[u8] = b"blaze-remote-cas-iblt-v1\0";
pub const MAX_IBLT_SYMBOLS: u32 = 4096;
pub const DEFAULT_INITIAL_IBLT_SYMBOLS: u32 = 128;
pub const IBLT_KIND_RECONCILE_REQ: u8 = 1;
pub const IBLT_KIND_RECONCILE_RESP: u8 = 2;
pub const IBLT_KIND_SKETCH_SLICE: u8 = 3;
pub const IBLT_STATUS_COMPLETE: u8 = 0;
pub const IBLT_STATUS_NEED_MORE: u8 = 1;

pub fn iblt_key_hash(key: &[u8; 32]) -> u64 {
    let [a, b, c, d] = key_lanes(key, 0);
    let hash = mix64(a ^ b.rotate_left(13) ^ c.rotate_left(29) ^ d.rotate_left(47));
    if hash == 0 { 1 } else { hash }
}

struct KeyMapper {
    prng: u64,
    idx: u64,
}

impl KeyMapper {
    fn new(key: &[u8; 32], seed: u32) -> Self {
        let s = u64::from(seed).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let [w0, w1, w2, w3] = key_words(key);
        let prng = mix64(w0 ^ 0xd6e8_feb8_6659_fd93 ^ s)
            ^ mix64(w1 ^ w2 ^ w3 ^ s.rotate_left(19))
                .rotate_left(29);
        Self { prng, idx: 0 }
    }

    // Called only while idx is below the checked sketch end (at most 4096).
    fn symbol_index(&self) -> usize {
        let [lo, hi, ..] = self.idx.to_le_bytes();
        usize::from(u16::from_le_bytes([lo, hi]))
    }

    fn advance(&mut self) {
        self.prng = mix64(self.prng.wrapping_add(0x9e37_79b9_7f4a_7c15));
        let u_num = (self.prng >> 32) | 1;
        let s = u128::from((u_num << 32).isqrt());
        let num = (2 * u128::from(self.idx) + 3) * ((1u128 << 32) - s);
        let next = u128::from(self.idx) + num / (2 * s) + 1;
        self.idx = u64::try_from(next).unwrap_or(u64::MAX);
    }
}

fn key_maps_to(key: &[u8; 32], seed: u32, target: u64) -> bool {
    let mut mapper = KeyMapper::new(key, seed);
    while mapper.idx < target {
        mapper.advance();
    }
    mapper.idx == target
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct CodedSymbol {
    pub count: i32,
    pub key_sum: [u8; 32],
    pub hash_sum: u64,
}

impl CodedSymbol {
    fn add(&mut self, count: i32, key: &[u8; 32], hash: u64) {
        self.count = self.count.wrapping_add(count);
        for (sum, byte) in self.key_sum.iter_mut().zip(key) {
            *sum ^= *byte;
        }
        self.hash_sum ^= hash;
    }

    fn is_pure(&self, seed: u32, index: usize) -> bool {
        matches!(self.count, -1 | 1)
            && iblt_key_hash(&self.key_sum) == self.hash_sum
            && key_maps_to(&self.key_sum, seed, u64::from(symbol_count(index)))
    }
}

#[blaze::linear]
pub struct RatelessSketch {
    seed: u32,
    start_index: u32,
    symbols: Vec<CodedSymbol>,
}

fn checked_end(start: u32, count: u32, max: u32) -> Result<u32, DeltaSyncError> {
    start.checked_add(count)
        .filter(|&end| end <= max.min(MAX_IBLT_SYMBOLS))
        .ok_or(DeltaSyncError::SymbolLimitExceeded)
}

fn symbol_count(len: usize) -> u32 {
    // Sketch indices and lengths are bounded by MAX_IBLT_SYMBOLS.
    let [lo, hi, ..] = len.to_le_bytes();
    u32::from(u16::from_le_bytes([lo, hi]))
}

fn fill_symbols(
    keys: &[[u8; 32]], start: u32, seed: u32, symbols: &mut [CodedSymbol],
) -> Result<(), DeltaSyncError> {
    let end = u64::from(start + symbol_count(symbols.len()));
    for key in keys {
        let hash = iblt_key_hash(key);
        let mut mapper = KeyMapper::new(key, seed);
        while mapper.idx < u64::from(start) {
            mapper.advance();
        }
        while mapper.idx < end {
            let index = mapper.symbol_index() - size(start);
            symbols.get_mut(index).ok_or(DeltaSyncError::SketchMismatch)?.add(1, key, hash);
            mapper.advance();
        }
    }
    Ok(())
}

impl RatelessSketch {
    pub fn from_keys(
        keys: &[[u8; 32]], start_index: u32, count: u32, seed: u32,
    ) -> Result<Self, DeltaSyncError> using alloc: Alloc<'_> {
        checked_end(start_index, count, MAX_IBLT_SYMBOLS)?;
        let mut symbols = LinearGuard::new(
            filled_vec(size(count), CodedSymbol::default())?, move |v: Vec<CodedSymbol>| v.drop_with(alloc),
        );
        if count != 0 {
            if keys.windows(2).all(|pair| matches!(pair, [a, b] if a < b)) {
                fill_symbols(keys, start_index, seed, symbols.as_mut_slice())?;
            } else {
                let keys = LinearGuard::new(sorted_keys(keys)?, move |v: Vec<[u8; 32]>| v.drop_with(alloc));
                fill_symbols(keys.as_slice(), start_index, seed, symbols.as_mut_slice())?;
            }
        }
        Ok(Self { seed, start_index, symbols: LinearGuard::dismiss(symbols) })
    }

    pub const fn seed(&self) -> u32 { self.seed }
    pub const fn start_index(&self) -> u32 { self.start_index }
    pub fn symbols(&self) -> &[CodedSymbol] { self.symbols.as_slice() }

    pub fn subtract(&self, other: &Self) -> Result<Self, DeltaSyncError> using alloc: Alloc<'_> {
        if self.seed != other.seed || self.start_index != other.start_index
            || self.symbols.len() != other.symbols.len()
        {
            return Err(DeltaSyncError::SketchMismatch);
        }
        let mut symbols = copy_vec(self.symbols())?;
        for (symbol, rhs) in symbols.as_mut_slice().iter_mut().zip(other.symbols()) {
            symbol.add(rhs.count.wrapping_neg(), &rhs.key_sum, rhs.hash_sum);
        }
        Ok(Self { seed: self.seed, start_index: self.start_index, symbols })
    }

    pub fn extend_from(&mut self, tail: &Self) -> Result<(), DeltaSyncError> using alloc: Alloc<'_> {
        let end = self.start_index + symbol_count(self.symbols.len());
        if self.seed != tail.seed || end != tail.start_index {
            return Err(DeltaSyncError::SketchMismatch);
        }
        checked_end(end, symbol_count(tail.symbols.len()), MAX_IBLT_SYMBOLS)?;
        self.symbols.try_extend_from_slice(tail.symbols()).map_err(DeltaSyncError::allocation)
    }

    pub fn peel(&self) -> Result<PeelOutcome, DeltaSyncError> using alloc: Alloc<'_> {
        self.peel_planted(DeltaSyncPlants::NONE)
    }

    pub fn peel_planted(&self, plant: DeltaSyncPlants) -> Result<PeelOutcome, DeltaSyncError> using alloc: Alloc<'_> {
        if self.start_index != 0 {
            return Err(DeltaSyncError::SketchMismatch);
        }
        let mut symbols = LinearGuard::new(copy_vec(self.symbols())?, move |v: Vec<CodedSymbol>| v.drop_with(alloc));
        let mut queue = LinearGuard::new(VecDeque::new(), move |v: VecDeque<usize>| v.drop_with(alloc));
        // At most one outstanding queue entry per row.
        let mut queued = LinearGuard::new(filled_vec(symbols.len(), false)?, move |v: Vec<bool>| v.drop_with(alloc));
        for (index, (symbol, flag)) in symbols.as_slice().iter().zip(queued.as_mut_slice()).enumerate() {
            if symbol.is_pure(self.seed, index) {
                queue.try_push_back(index).map_err(DeltaSyncError::insertion)?;
                *flag = true;
            }
        }
        let mut only_local = LinearGuard::new(Vec::new(), move |v: Vec<[u8; 32]>| v.drop_with(alloc));
        let mut only_remote = LinearGuard::new(Vec::new(), move |v: Vec<[u8; 32]>| v.drop_with(alloc));
        let next_symbol_count = (symbol_count(symbols.len()) * 2).clamp(16, MAX_IBLT_SYMBOLS);
        while let Some(index) = queue.pop_front() {
            *queued.as_mut_slice().get_mut(index).ok_or(DeltaSyncError::SketchMismatch)? = false;
            let symbol = *symbols.as_slice().get(index).ok_or(DeltaSyncError::SketchMismatch)?;
            if !symbol.is_pure(self.seed, index) {
                continue;
            }
            if only_local.len() + only_remote.len() == symbols.len() {
                return Ok(PeelOutcome::NeedMore { next_symbol_count });
            }
            let key = symbol.key_sum;
            let output: &mut Vec<[u8; 32]> =
                if symbol.count == 1 { &mut *only_local } else { &mut *only_remote };
            output.try_push(key).map_err(DeltaSyncError::insertion)?;
            let mut mapper = KeyMapper::new(&key, self.seed);
            while mapper.idx < u64::from(symbol_count(symbols.len())) {
                let index = mapper.symbol_index();
                let row = symbols.as_mut_slice().get_mut(index).ok_or(DeltaSyncError::SketchMismatch)?;
                let flag = queued.as_mut_slice().get_mut(index).ok_or(DeltaSyncError::SketchMismatch)?;
                row.add(-symbol.count, &key, symbol.hash_sum);
                if plant.has(DeltaSyncPlant::CorruptIbltPeelXor) {
                    let [first, ..] = &mut row.key_sum;
                    *first ^= 0x01;
                }
                if !*flag && row.is_pure(self.seed, index) {
                    queue.try_push_back(index).map_err(DeltaSyncError::insertion)?;
                    *flag = true;
                }
                mapper.advance();
            }
        }
        if symbols.as_slice().iter().any(|symbol| *symbol != CodedSymbol::default()) {
            return Ok(PeelOutcome::NeedMore { next_symbol_count });
        }
        canonicalize(&mut only_local)?;
        canonicalize(&mut only_remote)?;
        Ok(PeelOutcome::Complete {
            only_local: LinearGuard::dismiss(only_local),
            only_remote: LinearGuard::dismiss(only_remote),
        })
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> { self.drop_with(alloc); }
}

impl<'a> DropWith<Alloc<'a>> for RatelessSketch {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { symbols, .. } = self;
        symbols.drop_with(alloc);
    }
}

#[blaze::linear]
pub enum PeelOutcome {
    Complete { only_local: Vec<[u8; 32]>, only_remote: Vec<[u8; 32]> },
    NeedMore { next_symbol_count: u32 },
}

impl PeelOutcome {
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> { self.drop_with(alloc); }
}

impl<'a> DropWith<Alloc<'a>> for PeelOutcome {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        match self {
            Self::Complete { only_local, only_remote } => {
                only_local.drop_with(alloc);
                only_remote.drop_with(alloc);
            }
            Self::NeedMore { next_symbol_count: _ } => {}
        }
    }
}

#[blaze::linear]
pub enum IbltMessage {
    ReconcileReq(RatelessSketch),
    ReconcileResp { seed: u32, outcome: PeelOutcome },
    SketchSlice(RatelessSketch),
}

impl IbltMessage {
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> { self.drop_with(alloc); }
}

impl<'a> DropWith<Alloc<'a>> for IbltMessage {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        match self {
            Self::ReconcileReq(sketch) | Self::SketchSlice(sketch) => sketch.drop_with(alloc),
            Self::ReconcileResp { outcome, .. } => outcome.drop_with(alloc),
        }
    }
}

fn check_reconcile_request(start: u32, count: u32) -> Result<(), DeltaSyncError> {
    if start != 0 {
        return Err(DeltaSyncError::SketchMismatch);
    }
    if count == 0 {
        return Err(DeltaSyncError::InvalidLength);
    }
    Ok(())
}

pub fn encode_iblt_message(message: &IbltMessage) -> Result<Vec<u8>, DeltaSyncError> using alloc: Alloc<'_> {
    let (kind, status, seed, body_len) = match message {
        IbltMessage::ReconcileReq(sketch) | IbltMessage::SketchSlice(sketch) => {
            let kind = if matches!(message, IbltMessage::ReconcileReq(_)) {
                check_reconcile_request(sketch.start_index, symbol_count(sketch.symbols.len()))?;
                IBLT_KIND_RECONCILE_REQ
            } else {
                IBLT_KIND_SKETCH_SLICE
            };
            (kind, IBLT_STATUS_COMPLETE, sketch.seed, 8 + sketch.symbols.len() * IBLT_SYMBOL_BYTES)
        }
        IbltMessage::ReconcileResp { seed, outcome } => match outcome {
            PeelOutcome::Complete { only_local, only_remote } => {
                if only_local.len().saturating_add(only_remote.len()) > size(MAX_IBLT_SYMBOLS) {
                    return Err(DeltaSyncError::DigestLimitExceeded);
                }
                let mut len = 8usize;
                for keys in [only_local, only_remote] {
                    if keys.as_slice().windows(2).any(|pair| matches!(pair, [a, b] if a >= b)) {
                        return Err(DeltaSyncError::NonCanonicalKeys);
                    }
                    len = keys.len().checked_mul(32).and_then(|n| len.checked_add(n))
                        .ok_or(DeltaSyncError::InvalidLength)?;
                }
                (IBLT_KIND_RECONCILE_RESP, IBLT_STATUS_COMPLETE, *seed, len)
            }
            PeelOutcome::NeedMore { next_symbol_count } => {
                checked_end(0, *next_symbol_count, MAX_IBLT_SYMBOLS)?;
                (IBLT_KIND_RECONCILE_RESP, IBLT_STATUS_NEED_MORE, *seed, 4)
            }
        },
    };
    let len = body_len.checked_add(IBLT_HEADER_BYTES + IBLT_TRAILER_BYTES)
        .ok_or(DeltaSyncError::InvalidLength)?;
    let mut bytes = LinearGuard::new(
        Vec::try_with_capacity(len).map_err(DeltaSyncError::allocation)?,
        move |v: Vec<u8>| v.drop_with(alloc),
    );
    let mut append = |part: &[u8]| bytes.try_extend_from_slice(part).map_err(DeltaSyncError::allocation);
    append(&IBLT_MAGIC)?;
    append(&IBLT_VERSION.to_le_bytes())?;
    append(&[kind, status, 0, 0])?;
    append(&seed.to_le_bytes())?;
    match message {
        IbltMessage::ReconcileReq(sketch) | IbltMessage::SketchSlice(sketch) => {
            append(&sketch.start_index.to_le_bytes())?;
            append(&symbol_count(sketch.symbols.len()).to_le_bytes())?;
            for symbol in sketch.symbols() {
                append(&symbol.count.to_le_bytes())?;
                append(&symbol.key_sum)?;
                append(&symbol.hash_sum.to_le_bytes())?;
            }
        }
        IbltMessage::ReconcileResp { outcome, .. } => match outcome {
            PeelOutcome::Complete { only_local, only_remote } => {
                for keys in [only_local, only_remote] {
                    append(&symbol_count(keys.len()).to_le_bytes())?;
                }
                for key in only_local.as_slice().iter().chain(only_remote.as_slice()) {
                    append(key)?;
                }
            }
            PeelOutcome::NeedMore { next_symbol_count } => append(&next_symbol_count.to_le_bytes())?,
        },
    }
    let trailer = domain_hash(IBLT_TRAILER_DOMAIN, bytes.as_slice());
    bytes.try_extend_from_slice(&trailer).map_err(DeltaSyncError::allocation)?;
    Ok(LinearGuard::dismiss(bytes))
}

fn decode_keys(bytes: &[u8]) -> Result<Vec<[u8; 32]>, DeltaSyncError> using alloc: Alloc<'_> {
    let mut keys = LinearGuard::new(
        Vec::try_with_capacity(bytes.len() / 32).map_err(DeltaSyncError::allocation)?,
        move |v: Vec<[u8; 32]>| v.drop_with(alloc),
    );
    for chunk in bytes.chunks_exact(32) {
        let key: [u8; 32] = chunk.try_into().map_err(DeltaSyncError::field_width)?;
        if keys.as_slice().last().is_some_and(|last| *last >= key) {
            return Err(DeltaSyncError::NonCanonicalKeys);
        }
        keys.try_push(key).map_err(DeltaSyncError::insertion)?;
    }
    Ok(LinearGuard::dismiss(keys))
}

pub fn decode_iblt_message(bytes: &[u8], limits: DeltaSyncLimits) -> Result<IbltMessage, DeltaSyncError>
using alloc: Alloc<'_> {
    if !(IBLT_HEADER_BYTES + IBLT_TRAILER_BYTES + 4..=limits.max_frame_bytes).contains(&bytes.len()) {
        return Err(DeltaSyncError::InvalidLength);
    }
    if !bytes.starts_with(&IBLT_MAGIC) || read_u32(bytes, 8)? != IBLT_VERSION {
        return Err(DeltaSyncError::InvalidHeader);
    }
    let Some(&[kind, status, 0, 0]) = bytes.get(12..16) else {
        return Err(DeltaSyncError::InvalidHeader);
    };
    match (kind, status) {
        (IBLT_KIND_RECONCILE_REQ | IBLT_KIND_SKETCH_SLICE, IBLT_STATUS_COMPLETE)
        | (IBLT_KIND_RECONCILE_RESP, IBLT_STATUS_COMPLETE | IBLT_STATUS_NEED_MORE) => {}
        (IBLT_KIND_RECONCILE_REQ | IBLT_KIND_SKETCH_SLICE | IBLT_KIND_RECONCILE_RESP, _) => {
            return Err(DeltaSyncError::InvalidStatus);
        }
        (0 | 4..=u8::MAX, _) => return Err(DeltaSyncError::InvalidKind),
    }
    let seed = read_u32(bytes, 16)?;
    let end = bytes.len() - IBLT_TRAILER_BYTES;
    let payload = bytes.get(..end).ok_or(DeltaSyncError::InvalidLength)?;
    let trailer = bytes.get(end..).ok_or(DeltaSyncError::InvalidLength)?;
    let body = payload.get(IBLT_HEADER_BYTES..).ok_or(DeltaSyncError::InvalidLength)?;
    let first = read_u32(body, 0)?;
    let need_more = status == IBLT_STATUS_NEED_MORE;
    let second = if need_more {
        0
    } else {
        read_u32(body, 4)?
    };
    let is_sketch = kind != IBLT_KIND_RECONCILE_RESP;
    let expected_len = if is_sketch {
        checked_end(first, second, limits.max_iblt_symbols)?;
        if kind == IBLT_KIND_RECONCILE_REQ {
            check_reconcile_request(first, second)?;
        }
        8 + size(second) * IBLT_SYMBOL_BYTES
    } else if need_more {
        // This is a proposed count. The client applies its own reconciliation budget.
        checked_end(0, first, MAX_IBLT_SYMBOLS)?;
        4
    } else {
        let count = size(first).checked_add(size(second)).ok_or(DeltaSyncError::DigestLimitExceeded)?;
        if count > limits.max_digest_count.min(size(MAX_IBLT_SYMBOLS)) {
            return Err(DeltaSyncError::DigestLimitExceeded);
        }
        count.checked_mul(32).and_then(|n| n.checked_add(8)).ok_or(DeltaSyncError::InvalidLength)?
    };
    if body.len() != expected_len {
        return Err(DeltaSyncError::InvalidLength);
    }
    if !ct_eq(&domain_hash(IBLT_TRAILER_DOMAIN, payload), trailer) {
        return Err(DeltaSyncError::InvalidDigest);
    }
    if is_sketch {
        let mut symbols = LinearGuard::new(
            Vec::try_with_capacity(size(second)).map_err(DeltaSyncError::allocation)?,
            move |v: Vec<CodedSymbol>| v.drop_with(alloc),
        );
        let rows = body.get(8..).ok_or(DeltaSyncError::InvalidLength)?;
        for symbol in rows.chunks_exact(IBLT_SYMBOL_BYTES) {
            let count = symbol.get(..4).ok_or(DeltaSyncError::InvalidLength)?;
            let key = symbol.get(4..36).ok_or(DeltaSyncError::InvalidLength)?;
            let hash = symbol.get(36..).ok_or(DeltaSyncError::InvalidLength)?;
            symbols.try_push(CodedSymbol {
                count: i32::from_le_bytes(count.try_into().map_err(DeltaSyncError::field_width)?),
                key_sum: key.try_into().map_err(DeltaSyncError::field_width)?,
                hash_sum: u64::from_le_bytes(hash.try_into().map_err(DeltaSyncError::field_width)?),
            }).map_err(DeltaSyncError::insertion)?;
        }
        let sketch = RatelessSketch { seed, start_index: first, symbols: LinearGuard::dismiss(symbols) };
        return Ok(if kind == IBLT_KIND_RECONCILE_REQ {
            IbltMessage::ReconcileReq(sketch)
        } else {
            IbltMessage::SketchSlice(sketch)
        });
    }
    let outcome = if need_more {
        PeelOutcome::NeedMore { next_symbol_count: first }
    } else {
        let local_len = size(first).checked_mul(32).ok_or(DeltaSyncError::InvalidLength)?;
        // The exact body length above covers both key lists.
        let keys = body.get(8..).ok_or(DeltaSyncError::InvalidLength)?;
        let local = keys.get(..local_len).ok_or(DeltaSyncError::InvalidLength)?;
        let remote = keys.get(local_len..).ok_or(DeltaSyncError::InvalidLength)?;
        let only_local = LinearGuard::new(decode_keys(local)?, move |v: Vec<[u8; 32]>| v.drop_with(alloc));
        let only_remote = decode_keys(remote)?;
        PeelOutcome::Complete { only_local: LinearGuard::dismiss(only_local), only_remote }
    };
    Ok(IbltMessage::ReconcileResp { seed, outcome })
}

/// Buffers remote symbols by absolute index, so retransmissions consume no extra space.
#[blaze::linear]
pub struct IbltPeerSession {
    limits: DeltaSyncLimits,
    local_keys: Vec<[u8; 32]>,
    remote: Vec<Option<CodedSymbol>>,
    difference: RatelessSketch,
}

impl IbltPeerSession {
    pub fn start(local_keys: &[[u8; 32]], seed: u32, limits: DeltaSyncLimits) -> Result<Self, DeltaSyncError>
    using alloc: Alloc<'_> {
        let local_keys = sorted_keys(local_keys)?;
        Ok(Self {
            limits,
            local_keys,
            remote: Vec::new(),
            difference: RatelessSketch { seed, start_index: 0, symbols: Vec::new() },
        })
    }

    pub fn contiguous_symbol_count(&self) -> u32 {
        symbol_count(self.difference.symbols.len())
    }

    /// Returns an outcome whenever a nonempty contiguous prefix is available.
    pub fn on_slice(&mut self, frame: &[u8]) -> Result<Option<PeelOutcome>, DeltaSyncError> using alloc: Alloc<'_> {
        let message = LinearGuard::new(
            decode_iblt_message(frame, self.limits)?, move |v: IbltMessage| v.drop_with(alloc),
        );
        let IbltMessage::SketchSlice(slice) = &*message else {
            return Err(DeltaSyncError::UnexpectedResponse);
        };
        if slice.seed != self.difference.seed {
            return Err(DeltaSyncError::SketchMismatch);
        }
        let start = size(slice.start_index);
        let end = start + slice.symbols.len();
        for (index, symbol) in (start..end).zip(slice.symbols()) {
            if let Some(Some(previous)) = self.remote.as_slice().get(index) {
                if previous != symbol {
                    return Err(DeltaSyncError::SketchMismatch);
                }
            }
        }
        if !slice.symbols.is_empty() && end > self.remote.len() {
            self.remote.try_reserve(end - self.remote.len()).map_err(DeltaSyncError::allocation)?;
            while self.remote.len() < end {
                self.remote.try_push(None).map_err(DeltaSyncError::insertion)?;
            }
        }
        for (index, &symbol) in (start..end).zip(slice.symbols()) {
            *self.remote.as_mut_slice().get_mut(index).ok_or(DeltaSyncError::SketchMismatch)? = Some(symbol);
        }

        let prefix = self.difference.symbols.len();
        let suffix = self.remote.as_slice().get(prefix..).ok_or(DeltaSyncError::SketchMismatch)?;
        let contiguous = suffix.iter().take_while(|slot| slot.is_some()).count();
        if contiguous != 0 {
            let tail = LinearGuard::new(
                RatelessSketch::from_keys(
                    self.local_keys.as_slice(), symbol_count(prefix), symbol_count(contiguous), self.difference.seed,
                )?,
                move |v: RatelessSketch| v.drop_with(alloc),
            );
            self.difference.symbols.try_reserve(contiguous).map_err(DeltaSyncError::allocation)?;
            for (&remote, local) in suffix.iter().zip(tail.symbols()) {
                let mut symbol = remote.ok_or(DeltaSyncError::SketchMismatch)?;
                symbol.add(local.count.wrapping_neg(), &local.key_sum, local.hash_sum);
                self.difference.symbols.try_push(symbol).map_err(DeltaSyncError::insertion)?;
            }
        }
        if self.difference.symbols.is_empty() {
            return Ok(None);
        }
        let outcome = LinearGuard::new(self.difference.peel()?, move |v: PeelOutcome| v.drop_with(alloc));
        if let PeelOutcome::Complete { only_local, only_remote } = &*outcome {
            if only_local.len() + only_remote.len() > self.limits.max_digest_count {
                return Err(DeltaSyncError::DigestLimitExceeded);
            }
        }
        Ok(Some(LinearGuard::dismiss(outcome)))
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> { self.drop_with(alloc); }
}

impl<'a> DropWith<Alloc<'a>> for IbltPeerSession {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { limits: _, local_keys, remote, difference } = self;
        local_keys.drop_with(alloc);
        remote.drop_with(alloc);
        difference.drop_with(alloc);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct DeltaSyncStats {
    pub sync_rtt_count: u64,
    pub sync_iblt_decoded_deltas: u64,
    pub sync_ribbon_filtered_hits: u64,
    pub sync_ribbon_filtered_misses: u64,
    pub sync_verified_records: u64,
    pub sync_rejected_untrusted: u64,
    pub sync_singleflight_coalesced: u64,
    pub sync_batch_frames_sent: u64,
    pub sync_local_worktree_hits: u64,
    pub sync_bytes_pulled: u64,
    pub sync_bytes_pushed: u64,
}

impl DeltaSyncStats {
    pub const ZERO: Self = Self {
        sync_rtt_count: 0,
        sync_iblt_decoded_deltas: 0,
        sync_ribbon_filtered_hits: 0,
        sync_ribbon_filtered_misses: 0,
        sync_verified_records: 0,
        sync_rejected_untrusted: 0,
        sync_singleflight_coalesced: 0,
        sync_batch_frames_sent: 0,
        sync_local_worktree_hits: 0,
        sync_bytes_pulled: 0,
        sync_bytes_pushed: 0,
    };
}

impl Show for DeltaSyncStats {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        for (name, value) in [
            ("sync_rtt_count", self.sync_rtt_count),
            ("sync_iblt_decoded_deltas", self.sync_iblt_decoded_deltas),
            ("sync_ribbon_filtered_hits", self.sync_ribbon_filtered_hits),
            ("sync_ribbon_filtered_misses", self.sync_ribbon_filtered_misses),
            ("sync_verified_records", self.sync_verified_records),
            ("sync_rejected_untrusted", self.sync_rejected_untrusted),
            ("sync_singleflight_coalesced", self.sync_singleflight_coalesced),
            ("sync_batch_frames_sent", self.sync_batch_frames_sent),
            ("sync_local_worktree_hits", self.sync_local_worktree_hits),
            ("sync_bytes_pulled", self.sync_bytes_pulled),
            ("sync_bytes_pushed", self.sync_bytes_pushed),
        ] {
            out.str(name).str("=").int(value).str("\n");
        }
    }
}

impl blaze_text::DebugForm for DeltaSyncStats {
    fn debug_form(&self, out: &mut dyn Put) {
        self.show(out);
    }
}

#[derive(Clone, Copy)]
pub struct DeltaSyncConfig {
    pub org_id: Option<FixedOrgId>,
    pub limits: DeltaSyncLimits,
    pub flush_batch_threshold: usize,
    pub flush_window_ms: u64,
    pub initial_iblt_symbols: u32,
    pub require_signed_public: bool,
}

#[derive(Clone, Copy)]
pub enum DeltaSyncAction {
    PrefetchRibbon { url: FixedString<MAX_URL_BYTES>, requires_oidc: bool },
    PostIbltReconcile { url: FixedString<MAX_URL_BYTES>, frame_id: u32, symbol_count: u32, requires_oidc: bool },
    FetchBatch { batch_id: u32, namespace: RecordNamespace, endpoint_url: FixedString<MAX_URL_BYTES>,
        key_count: u16, requires_oidc: bool },
    PushDeltaBatch { batch_id: u32, namespace: RecordNamespace, endpoint_url: FixedString<MAX_URL_BYTES>,
        record_count: u16, total_bytes: u64, requires_oidc: bool },
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum DeltaKeyResolution {
    LocalHit,
    CompileLocallyNow,
    QueuedRemoteFetch,
    CoalescedInFlight,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ReconcileStep {
    Complete { missing_on_local: usize, missing_on_remote: usize },
    NeedMore { frame_id: u32, next_symbol_count: u32 },
}

#[derive(Clone, Copy)]
struct BatchRange {
    start: usize,
    end: usize,
}

#[derive(Clone, Copy)]
struct Queued<T> {
    item: T,
    since_ms: u64,
}

// A session admits public records and at most one configured organization.
type SessionKey = (usize, [u8; 32]);

#[derive(Clone, Copy, Default)]
struct PullState {
    waiting: Option<usize>,
    queued: usize,
    next_idle: Option<SessionKey>,
}

impl PullState {
    fn idle(&self) -> bool {
        self.waiting.is_none() && self.queued == 0
    }
}

#[derive(Clone, Copy)]
struct RibbonWaiter {
    key: NamespacedKey,
    since_ms: u64,
    // Only the duplicate-request fault injection can put two waiters on one key.
    previous: Option<usize>,
}

fn requires_oidc(namespace: RecordNamespace) -> bool {
    matches!(namespace, RecordNamespace::OrgPrivate { .. })
}

fn namespace_index(namespace: RecordNamespace) -> usize {
    usize::from(requires_oidc(namespace))
}

/// Bound retained build history even when a peer sends many individually valid frames.
fn reserve_batch<T: Copy>(values: &mut Vec<T>, additional: usize) -> Result<(), DeltaSyncError>
using alloc: Alloc<'_> {
    if values.len().saturating_add(additional) > MAX_BATCH_PAYLOAD_BYTES / core::mem::size_of::<T>().max(1) {
        return Err(DeltaSyncError::BatchLimitExceeded);
    }
    values.try_reserve(additional).map_err(DeltaSyncError::allocation)
}

fn push<T: Copy>(values: &mut Vec<T>, value: T) -> Result<(), DeltaSyncError> using alloc: Alloc<'_> {
    values.try_push(value).map_err(DeltaSyncError::insertion)
}

#[derive(Clone, Copy)]
struct ReconcileRequest {
    seed: u32,
    symbols: u32,
    round: u32,
}

#[blaze::linear]
pub struct DeltaSyncMachine {
    config: DeltaSyncConfig,
    ribbon: RibbonFilter,
    ribbon_ready: bool,
    finished: bool,
    stats: DeltaSyncStats,
    actions: Vec<DeltaSyncAction>,
    awaiting_ribbon: Vec<Option<RibbonWaiter>>,
    compile_now: Vec<NamespacedKey>,
    in_flight_pulls: BTreeMap<SessionKey, PullState>,
    idle_head: Option<SessionKey>,
    pending_pulls: [Vec<Queued<[u8; 32]>>; 2],
    pending_pushes: [Vec<Queued<ProducedRecord>>; 2],
    pending_push_bytes: [u64; 2],
    pulled_keys: Vec<[u8; 32]>,
    pull_batches: Vec<BatchRange>,
    pushed_records: Vec<ProducedRecord>,
    push_batches: Vec<BatchRange>,
    pushed_keys: BTreeSet<SessionKey>,
    reconcile_frames: Vec<BatchRange>,
    reconcile_bytes: Vec<u8>,
    reconcile: Option<ReconcileRequest>,
    last_iblt_client_only: Vec<[u8; 32]>,
}

impl DeltaSyncMachine {
    pub fn start(mut config: DeltaSyncConfig) -> Result<Self, DeltaSyncError> using alloc: Alloc<'_> {
        config.limits.max_batch_keys = config.limits.max_batch_keys.min(MAX_BATCH_KEYS);
        if config.limits.max_batch_keys == 0 {
            return Err(DeltaSyncError::BatchLimitExceeded);
        }
        config.flush_batch_threshold = config.flush_batch_threshold.clamp(1, config.limits.max_batch_keys);
        let namespace = config.org_id.map_or(RecordNamespace::PublicOss, |org_id| RecordNamespace::OrgPrivate { org_id });
        namespace.validate()?;
        let url = match namespace {
            RecordNamespace::PublicOss => fixed_url(PUBLIC_RIBBON_URL),
            RecordNamespace::OrgPrivate { org_id } => org_private_ribbon_url(org_id.as_str())?,
        };
        let actions = copy_vec(&[DeltaSyncAction::PrefetchRibbon {
            url,
            requires_oidc: requires_oidc(namespace),
        }])?;
        Ok(Self {
            config, ribbon: RibbonFilter::empty(), ribbon_ready: false, finished: false,
            stats: DeltaSyncStats::ZERO, actions, awaiting_ribbon: Vec::new(),
            compile_now: Vec::new(), in_flight_pulls: BTreeMap::new(), idle_head: None,
            pending_pulls: [Vec::new(), Vec::new()], pending_pushes: [Vec::new(), Vec::new()],
            pending_push_bytes: [0; 2], pulled_keys: Vec::new(), pull_batches: Vec::new(),
            pushed_records: Vec::new(), push_batches: Vec::new(), pushed_keys: BTreeSet::new(),
            reconcile_frames: Vec::new(), reconcile_bytes: Vec::new(), reconcile: None,
            last_iblt_client_only: Vec::new(),
        })
    }

    fn prefetch_namespace(&self) -> RecordNamespace {
        self.config.org_id.map_or(RecordNamespace::PublicOss, |org_id| RecordNamespace::OrgPrivate { org_id })
    }

    fn validate_namespace(&self, namespace: RecordNamespace) -> Result<(), DeltaSyncError> {
        if namespace == RecordNamespace::PublicOss || namespace == self.prefetch_namespace() {
            Ok(())
        } else {
            Err(DeltaSyncError::InvalidNamespace)
        }
    }

    pub fn on_ribbon_received(&mut self, wire: &[u8]) -> Result<(), DeltaSyncError> using alloc: Alloc<'_> {
        self.on_ribbon_received_planted(wire, DeltaSyncPlants::NONE)
    }

    pub fn on_ribbon_received_planted(&mut self, wire: &[u8], plant: DeltaSyncPlants) -> Result<(), DeltaSyncError>
    using alloc: Alloc<'_> {
        self.reclaim_idle_pulls()?;
        if self.finished {
            return Err(DeltaSyncError::BuildFinished);
        }
        if self.ribbon_ready {
            return Err(DeltaSyncError::UnexpectedResponse);
        }
        let filter = match decode_ribbon_planted(wire, self.config.limits.max_frame_bytes, plant) {
            Ok(filter) => filter,
            Err(error) => {
                self.stats.sync_rejected_untrusted = self.stats.sync_rejected_untrusted.saturating_add(1);
                return Err(error);
            }
        };
        let owned = RibbonFilter::from_verified(filter)?;
        let previous = blaze_own::replace_linear(&mut self.ribbon, owned);
        previous.drop_with(alloc);
        self.ribbon_ready = true;
        self.resolve_awaiting()
    }

    pub fn on_ribbon_absent(&mut self) -> Result<(), DeltaSyncError> using alloc: Alloc<'_> {
        self.reclaim_idle_pulls()?;
        if self.finished {
            return Err(DeltaSyncError::BuildFinished);
        }
        self.ribbon_ready = true;
        self.resolve_awaiting()
    }

    fn resolve_awaiting(&mut self) -> Result<(), DeltaSyncError> using alloc: Alloc<'_> {
        // Keep entries until their resolution is committed so an allocator refusal can be resumed.
        let namespace = self.prefetch_namespace();
        while let Some(slot) = self.awaiting_ribbon.as_slice().last().copied() {
            if let Some(waiter) = slot {
                let id = (namespace_index(namespace), waiter.key.key);
                if self.ribbon.contains(&waiter.key.key) {
                    self.append_pull(waiter.key, waiter.since_ms)?;
                    self.stats.sync_ribbon_filtered_hits = self.stats.sync_ribbon_filtered_hits.saturating_add(1);
                } else {
                    reserve_batch(&mut self.compile_now, 1)?;
                    push(&mut self.compile_now, waiter.key)?;
                    self.stats.sync_ribbon_filtered_misses = self.stats.sync_ribbon_filtered_misses.saturating_add(1);
                }
                let state = self.in_flight_pulls.get_mut(&id).ok_or(DeltaSyncError::UnexpectedResponse)?;
                state.waiting = waiter.previous;
                if state.idle() {
                    self.in_flight_pulls.remove(&id).ok_or(DeltaSyncError::UnexpectedResponse)?;
                }
            }
            self.awaiting_ribbon.pop();
            if self.pulls_full(namespace) {
                self.flush_pulls(namespace)?;
            }
        }
        Ok(())
    }

    pub fn on_key_needed(&mut self, key: NamespacedKey, local_hit: bool, now_ms: u64)
        -> Result<DeltaKeyResolution, DeltaSyncError> using alloc: Alloc<'_> {
        self.on_key_needed_planted(key, local_hit, now_ms, DeltaSyncPlants::NONE)
    }

    pub fn on_key_needed_planted(&mut self, key: NamespacedKey, local_hit: bool, now_ms: u64, plant: DeltaSyncPlants)
        -> Result<DeltaKeyResolution, DeltaSyncError> using alloc: Alloc<'_> {
        self.reclaim_idle_pulls()?;
        if self.finished {
            return Err(DeltaSyncError::BuildFinished);
        }
        self.validate_namespace(key.namespace)?;
        if local_hit {
            self.stats.sync_local_worktree_hits = self.stats.sync_local_worktree_hits.saturating_add(1);
            return Ok(DeltaKeyResolution::LocalHit);
        }
        if self.coalesce(key, plant) {
            return Ok(DeltaKeyResolution::CoalescedInFlight);
        }
        if key.namespace == self.prefetch_namespace() {
            if !self.ribbon_ready {
                let id = (namespace_index(key.namespace), key.key);
                let mut state = self.in_flight_pulls.get(&id).copied().unwrap_or_default();
                let waiter = RibbonWaiter { key, since_ms: now_ms, previous: state.waiting };
                reserve_batch(&mut self.awaiting_ribbon, 1)?;
                state.waiting = Some(self.awaiting_ribbon.len());
                let _previous = self.in_flight_pulls.try_insert(id, state).map_err(DeltaSyncError::insertion)?;
                self.awaiting_ribbon.push(Some(waiter));
                return Ok(DeltaKeyResolution::QueuedRemoteFetch);
            }
            if !self.ribbon.contains(&key.key) {
                self.stats.sync_ribbon_filtered_misses = self.stats.sync_ribbon_filtered_misses.saturating_add(1);
                return Ok(DeltaKeyResolution::CompileLocallyNow);
            }
        }
        self.queue_pull(key, now_ms)?;
        if key.namespace == self.prefetch_namespace() {
            self.stats.sync_ribbon_filtered_hits = self.stats.sync_ribbon_filtered_hits.saturating_add(1);
        }
        Ok(DeltaKeyResolution::QueuedRemoteFetch)
    }

    fn coalesce(&mut self, key: NamespacedKey, plant: DeltaSyncPlants) -> bool {
        let id = (namespace_index(key.namespace), key.key);
        if !plant.has(DeltaSyncPlant::SkipSingleflightDedup)
            && self.in_flight_pulls.get(&id).is_some_and(|state| !state.idle())
        {
            self.stats.sync_singleflight_coalesced = self.stats.sync_singleflight_coalesced.saturating_add(1);
            return true;
        }
        false
    }

    fn append_pull(&mut self, key: NamespacedKey, now_ms: u64) -> Result<(), DeltaSyncError> using alloc: Alloc<'_> {
        let index = namespace_index(key.namespace);
        if self.pulls_full(key.namespace) {
            self.flush_pulls(key.namespace)?;
        }
        let id = (index, key.key);
        let mut state = self.in_flight_pulls.get(&id).copied().unwrap_or_default();
        state.queued = state.queued.checked_add(1).ok_or(DeltaSyncError::BatchLimitExceeded)?;
        let pending = self.pending_pulls.get_mut(index).ok_or(DeltaSyncError::InvalidNamespace)?;
        reserve_batch(pending, 1)?;
        let _previous = self.in_flight_pulls.try_insert(id, state).map_err(DeltaSyncError::insertion)?;
        pending.push(Queued { item: key.key, since_ms: now_ms });
        Ok(())
    }

    pub(crate) fn queue_confirmed_missing_keys(
        &mut self,
        namespace: RecordNamespace,
        keys: &[[u8; 32]],
        now_ms: u64,
    ) -> Result<(), DeltaSyncError> using alloc: Alloc<'_> {
        self.reclaim_idle_pulls()?;
        if self.finished {
            return Err(DeltaSyncError::BuildFinished);
        }
        self.validate_namespace(namespace)?;
        for &raw_key in keys {
            let key = NamespacedKey { namespace, key: raw_key };
            let id = (namespace_index(namespace), raw_key);
            if let Some(index) = self.in_flight_pulls.get(&id).and_then(|state| state.waiting) {
                let queued = self.awaiting_ribbon.as_slice().get(index).copied().flatten()
                    .ok_or(DeltaSyncError::UnexpectedResponse)?;
                self.append_pull(key, queued.since_ms)?;
                // Leave a hole until the stack drains so every other index remains stable.
                *self.awaiting_ribbon.as_mut_slice().get_mut(index)
                    .ok_or(DeltaSyncError::UnexpectedResponse)? = None;
                self.in_flight_pulls.get_mut(&id).ok_or(DeltaSyncError::UnexpectedResponse)?.waiting = queued.previous;
                self.stats.sync_singleflight_coalesced = self.stats.sync_singleflight_coalesced.saturating_add(1);
                if self.pulls_full(namespace) {
                    self.flush_pulls(namespace)?;
                }
            } else if !self.coalesce(key, DeltaSyncPlants::NONE) {
                self.queue_pull(key, now_ms)?;
            }
        }
        Ok(())
    }

    fn queue_pull(&mut self, key: NamespacedKey, now_ms: u64) -> Result<(), DeltaSyncError> using alloc: Alloc<'_> {
        self.append_pull(key, now_ms)?;
        if self.pulls_full(key.namespace) {
            self.flush_pulls(key.namespace)?;
        }
        Ok(())
    }

    fn pulls_full(&self, namespace: RecordNamespace) -> bool {
        let [public, private] = &self.pending_pulls;
        let pending = if requires_oidc(namespace) { private } else { public };
        pending.len() >= self.config.flush_batch_threshold
    }

    fn flush_pulls(&mut self, namespace: RecordNamespace) -> Result<(), DeltaSyncError> using alloc: Alloc<'_> {
        let pending = self.pending_pulls.get_mut(namespace_index(namespace))
            .ok_or(DeltaSyncError::InvalidNamespace)?;
        if pending.is_empty() {
            return Ok(());
        }
        let batch_id = u32::try_from(self.pull_batches.len()).map_err(DeltaSyncError::batch_limit)?;
        let key_count = u16::try_from(pending.len()).map_err(DeltaSyncError::batch_limit)?;
        let endpoint_url = match namespace {
            RecordNamespace::PublicOss => public_batch_url(),
            RecordNamespace::OrgPrivate { org_id } => org_private_batch_url(org_id.as_str())?,
        };
        reserve_batch(&mut self.pulled_keys, pending.len())?;
        reserve_batch(&mut self.pull_batches, 1)?;
        reserve_batch(&mut self.actions, 1)?;
        let start = self.pulled_keys.len();
        for queued in pending.as_slice() {
            push(&mut self.pulled_keys, queued.item)?;
        }
        push(&mut self.pull_batches, BatchRange { start, end: self.pulled_keys.len() })?;
        push(&mut self.actions, DeltaSyncAction::FetchBatch {
            batch_id, namespace, endpoint_url, key_count, requires_oidc: requires_oidc(namespace),
        })?;
        pending.clear();
        self.stats.sync_batch_frames_sent = self.stats.sync_batch_frames_sent.saturating_add(1);
        Ok(())
    }

    pub fn begin_iblt_reconcile(
        &mut self, local_keys: &[[u8; 32]], seed: u32, initial_symbols: u32,
    ) -> Result<u32, DeltaSyncError> using alloc: Alloc<'_> {
        self.reclaim_idle_pulls()?;
        if self.finished {
            return Err(DeltaSyncError::BuildFinished);
        }
        if self.reconcile.is_some() {
            return Err(DeltaSyncError::UnexpectedResponse);
        }
        let symbols = if initial_symbols == 0 { self.config.initial_iblt_symbols } else { initial_symbols };
        if self.config.limits.max_reconcile_rounds == 0 {
            return Err(DeltaSyncError::ReconcileBudgetExceeded);
        }
        self.post_reconcile(local_keys, ReconcileRequest { seed, symbols, round: 1 })
    }

    fn max_reconcile_symbols(&self) -> u32 {
        self.config.limits.max_iblt_symbols.min(MAX_IBLT_SYMBOLS)
    }

    fn post_reconcile(
        &mut self, local_keys: &[[u8; 32]], request: ReconcileRequest,
    ) -> Result<u32, DeltaSyncError> using alloc: Alloc<'_> {
        if request.symbols == 0 || request.symbols > self.max_reconcile_symbols() {
            return Err(DeltaSyncError::ReconcileBudgetExceeded);
        }
        let frame_len = IBLT_HEADER_BYTES + IBLT_TRAILER_BYTES + 8 + size(request.symbols) * IBLT_SYMBOL_BYTES;
        if frame_len > self.config.limits.max_frame_bytes
            || self.reconcile_bytes.len().saturating_add(frame_len) > MAX_BATCH_PAYLOAD_BYTES
        {
            return Err(DeltaSyncError::ReconcileBudgetExceeded);
        }
        let namespace = self.prefetch_namespace();
        let url = match namespace {
            RecordNamespace::PublicOss => fixed_url(PUBLIC_RECONCILE_URL),
            RecordNamespace::OrgPrivate { org_id } => org_private_reconcile_url(org_id.as_str())?,
        };
        let frame_id = u32::try_from(self.reconcile_frames.len()).map_err(DeltaSyncError::batch_limit)?;
        let message = LinearGuard::new(
            IbltMessage::ReconcileReq(RatelessSketch::from_keys(local_keys, 0, request.symbols, request.seed)?),
            move |v: IbltMessage| v.drop_with(alloc),
        );
        let bytes = LinearGuard::new(encode_iblt_message(&message)?, move |v: Vec<u8>| v.drop_with(alloc));
        reserve_batch(&mut self.reconcile_frames, 1)?;
        reserve_batch(&mut self.actions, 1)?;
        let start = self.reconcile_bytes.len();
        self.reconcile_bytes.try_extend_from_slice(bytes.as_slice()).map_err(DeltaSyncError::allocation)?;
        push(&mut self.reconcile_frames, BatchRange { start, end: self.reconcile_bytes.len() })?;
        push(&mut self.actions, DeltaSyncAction::PostIbltReconcile {
            url, frame_id, symbol_count: request.symbols, requires_oidc: requires_oidc(namespace),
        })?;
        self.reconcile = Some(request);
        Ok(frame_id)
    }

    pub fn reconcile_req_bytes(&self, frame_id: u32) -> Option<&[u8]> {
        let range = self.reconcile_frames.as_slice().get(size(frame_id))?;
        self.reconcile_bytes.as_slice().get(range.start..range.end)
    }

    pub(crate) fn take_reconcile_action(&mut self, frame_id: u32) -> bool {
        let Some(index) = self.actions.as_slice().iter().position(|action| {
            matches!(action, DeltaSyncAction::PostIbltReconcile { frame_id: id, .. } if *id == frame_id)
        }) else {
            return false;
        };
        self.actions.remove_swap(index);
        true
    }

    pub fn on_iblt_reconcile_response(
        &mut self, resp_wire: &[u8], local_keys: &[[u8; 32]], namespace: RecordNamespace, now_ms: u64,
    ) -> Result<ReconcileStep, DeltaSyncError> using alloc: Alloc<'_> {
        self.reclaim_idle_pulls()?;
        if self.finished {
            return Err(DeltaSyncError::BuildFinished);
        }
        let request = self.reconcile.ok_or(DeltaSyncError::UnexpectedResponse)?;
        if namespace != self.prefetch_namespace() {
            return Err(DeltaSyncError::InvalidNamespace);
        }
        self.record_batch_rtt();
        let mut message = match decode_iblt_message(resp_wire, self.config.limits) {
            Ok(message) => LinearGuard::new(message, move |v: IbltMessage| v.drop_with(alloc)),
            Err(error) => {
                self.stats.sync_rejected_untrusted = self.stats.sync_rejected_untrusted.saturating_add(1);
                return Err(error);
            }
        };
        let IbltMessage::ReconcileResp { seed, outcome } = &mut *message else {
            self.stats.sync_rejected_untrusted = self.stats.sync_rejected_untrusted.saturating_add(1);
            return Err(DeltaSyncError::UnexpectedResponse);
        };
        if *seed != request.seed {
            self.stats.sync_rejected_untrusted = self.stats.sync_rejected_untrusted.saturating_add(1);
            return Err(DeltaSyncError::SketchMismatch);
        }
        match outcome {
            PeelOutcome::Complete { only_local: server_only, only_remote: client_only } => {
                let missing_on_local = server_only.len();
                let missing_on_remote = client_only.len();
                self.queue_confirmed_missing_keys(namespace, server_only.as_slice(), now_ms)?;
                self.flush_pulls(namespace)?;
                let incoming = blaze_own::replace_linear(client_only, Vec::new());
                blaze_own::replace_linear(&mut self.last_iblt_client_only, incoming).drop_with(alloc);
                self.reconcile = None;
                self.stats.sync_iblt_decoded_deltas = self.stats.sync_iblt_decoded_deltas
                    .saturating_add(u64::try_from(missing_on_local.saturating_add(missing_on_remote)).unwrap_or(u64::MAX));
                Ok(ReconcileStep::Complete { missing_on_local, missing_on_remote })
            }
            PeelOutcome::NeedMore { next_symbol_count } => {
                let next_symbol_count = *next_symbol_count;
                // This round has ended. Only a successfully posted successor owns the slot.
                self.reconcile = None;
                if request.round >= self.config.limits.max_reconcile_rounds
                    || next_symbol_count <= request.symbols
                    || next_symbol_count > self.max_reconcile_symbols()
                {
                    return Err(DeltaSyncError::ReconcileBudgetExceeded);
                }
                let frame_id = self.post_reconcile(local_keys, ReconcileRequest {
                    seed: request.seed, symbols: next_symbol_count, round: request.round + 1,
                })?;
                Ok(ReconcileStep::NeedMore { frame_id, next_symbol_count })
            }
        }
    }

    pub fn on_tick(&mut self, now_ms: u64) -> Result<(), DeltaSyncError> using alloc: Alloc<'_> {
        self.reclaim_idle_pulls()?;
        if self.ribbon_ready {
            self.resolve_awaiting()?;
        }
        for namespace in self.batch_namespaces().into_iter().flatten() {
            let index = namespace_index(namespace);
            let expired = |since_ms| now_ms.saturating_sub(since_ms) >= self.config.flush_window_ms;
            // A previous threshold flush may have failed its reservation.
            let pulls = self.pending_pulls.get(index).ok_or(DeltaSyncError::InvalidNamespace)?;
            let pushes = self.pending_pushes.get(index).ok_or(DeltaSyncError::InvalidNamespace)?;
            let flush_pulls = pulls.len() >= self.config.flush_batch_threshold
                || pulls.as_slice().iter().any(|entry| expired(entry.since_ms));
            let flush_pushes = pushes.len() >= self.config.flush_batch_threshold
                || pushes.as_slice().iter().any(|entry| expired(entry.since_ms));
            if flush_pulls {
                self.flush_pulls(namespace)?;
            }
            if flush_pushes {
                self.flush_pushes(namespace)?;
            }
        }
        Ok(())
    }

    fn batch_namespaces(&self) -> [Option<RecordNamespace>; 2] {
        [Some(RecordNamespace::PublicOss), self.config.org_id.map(|org_id| RecordNamespace::OrgPrivate { org_id })]
    }

    pub fn verify_fetched_item<'a>(
        &mut self, expected_ns: RecordNamespace, expected_key: &[u8; 32], payload: &'a [u8],
        trust: RecordTrust, trusted_pubkeys: &[[u8; 32]],
    ) -> Result<VerifiedCasRecord<'a>, DeltaSyncError> {
        self.verify_fetched_item_planted(expected_ns, expected_key, payload, trust, trusted_pubkeys, DeltaSyncPlants::NONE)
    }

    pub fn verify_fetched_item_planted<'a>(
        &mut self, expected_ns: RecordNamespace, expected_key: &[u8; 32], payload: &'a [u8],
        trust: RecordTrust, trusted_pubkeys: &[[u8; 32]], plant: DeltaSyncPlants,
    ) -> Result<VerifiedCasRecord<'a>, DeltaSyncError> {
        let result = self.validate_namespace(expected_ns).and_then(|()| verify_record_for_cas_planted(
            expected_ns, expected_key, payload, trust, trusted_pubkeys,
            expected_ns == RecordNamespace::PublicOss && self.config.require_signed_public,
            self.config.limits, plant,
        ));
        // A rejected reply also ends this attempt. A retry must issue a fresh request.
        self.clear_pull(NamespacedKey { namespace: expected_ns, key: *expected_key });
        match result {
            Ok(record) => {
                self.stats.sync_verified_records = self.stats.sync_verified_records.saturating_add(1);
                self.stats.sync_bytes_pulled = self.stats.sync_bytes_pulled
                    .saturating_add(u64::try_from(payload.len()).unwrap_or(u64::MAX));
                Ok(record)
            }
            Err(error) => {
                self.stats.sync_rejected_untrusted = self.stats.sync_rejected_untrusted.saturating_add(1);
                Err(error)
            }
        }
    }

    pub fn on_remote_miss(&mut self, key: NamespacedKey) {
        self.clear_pull(key);
    }

    pub fn record_batch_rtt(&mut self) {
        self.stats.sync_rtt_count = self.stats.sync_rtt_count.saturating_add(1);
    }

    pub fn on_record_produced(
        &mut self, record: ProducedRecord, auth: PushAuth<'_>, now_ms: u64,
    ) -> Result<PushEnqueueOutcome, DeltaSyncError> using alloc: Alloc<'_> {
        self.reclaim_idle_pulls()?;
        if self.finished {
            return Err(DeltaSyncError::BuildFinished);
        }
        let namespace = record.namespace;
        self.validate_namespace(namespace)?;
        match authorize_push(namespace, auth) {
            Ok(()) => {}
            Err(RemoteCasError::UnauthorizedPush { .. }) => return Ok(PushEnqueueOutcome::BlockedByAuth),
            Err(error) => return Err(error.into()),
        }
        let key = (namespace_index(namespace), record.key);
        if (self.ribbon_ready && namespace == self.prefetch_namespace() && self.ribbon.contains(&record.key))
            || self.pushed_keys.contains(&key)
        {
            return Ok(PushEnqueueOutcome::SkippedAlreadyCached);
        }
        let max_bytes = u64::try_from(MAX_BATCH_PAYLOAD_BYTES).map_err(DeltaSyncError::batch_limit)?;
        if record.byte_len > self.config.limits.max_record_bytes.min(max_bytes) {
            return Err(DeltaSyncError::RecordTooLarge);
        }
        let index = namespace_index(namespace);
        let pending = self.pending_pushes.get(index).ok_or(DeltaSyncError::InvalidNamespace)?;
        let bytes = *self.pending_push_bytes.get(index).ok_or(DeltaSyncError::InvalidNamespace)?;
        if pending.len() >= self.config.flush_batch_threshold || bytes > max_bytes - record.byte_len {
            self.flush_pushes(namespace)?;
        }
        let pending = self.pending_pushes.get_mut(index).ok_or(DeltaSyncError::InvalidNamespace)?;
        let bytes = self.pending_push_bytes.get_mut(index).ok_or(DeltaSyncError::InvalidNamespace)?;
        reserve_batch(pending, 1)?;
        self.pushed_keys.try_insert(key).map_err(DeltaSyncError::insertion)?;
        pending.push(Queued { item: record, since_ms: now_ms });
        *bytes += record.byte_len;
        if pending.len() >= self.config.flush_batch_threshold {
            self.flush_pushes(namespace)?;
        }
        Ok(PushEnqueueOutcome::QueuedBackgroundPush)
    }

    fn flush_pushes(&mut self, namespace: RecordNamespace) -> Result<(), DeltaSyncError> using alloc: Alloc<'_> {
        let index = namespace_index(namespace);
        let pending = self.pending_pushes.get_mut(index).ok_or(DeltaSyncError::InvalidNamespace)?;
        if pending.is_empty() {
            return Ok(());
        }
        let batch_id = u32::try_from(self.push_batches.len()).map_err(DeltaSyncError::batch_limit)?;
        let record_count = u16::try_from(pending.len()).map_err(DeltaSyncError::batch_limit)?;
        let endpoint_url = match namespace {
            RecordNamespace::PublicOss => public_trusted_push_batch_url(),
            RecordNamespace::OrgPrivate { org_id } => org_private_batch_url(org_id.as_str())?,
        };
        let bytes = self.pending_push_bytes.get_mut(index).ok_or(DeltaSyncError::InvalidNamespace)?;
        let total_bytes = *bytes;
        reserve_batch(&mut self.pushed_records, pending.len())?;
        reserve_batch(&mut self.push_batches, 1)?;
        reserve_batch(&mut self.actions, 1)?;
        let start = self.pushed_records.len();
        for queued in pending.as_slice() {
            push(&mut self.pushed_records, queued.item)?;
        }
        push(&mut self.push_batches, BatchRange { start, end: self.pushed_records.len() })?;
        push(&mut self.actions, DeltaSyncAction::PushDeltaBatch {
            batch_id, namespace, endpoint_url, record_count, total_bytes, requires_oidc: true,
        })?;
        pending.clear();
        *bytes = 0;
        self.stats.sync_batch_frames_sent = self.stats.sync_batch_frames_sent.saturating_add(1);
        self.stats.sync_bytes_pushed = self.stats.sync_bytes_pushed.saturating_add(total_bytes);
        Ok(())
    }

    pub fn finish_build(&mut self) -> Result<(), DeltaSyncError> using alloc: Alloc<'_> {
        self.reclaim_idle_pulls()?;
        self.resolve_awaiting()?;
        for namespace in self.batch_namespaces().into_iter().flatten() {
            self.flush_pulls(namespace)?;
            self.flush_pushes(namespace)?;
        }
        self.reconcile = None;
        self.finished = true;
        Ok(())
    }

    pub(crate) fn pending_actions(&self) -> &[DeltaSyncAction] {
        self.actions.as_slice()
    }

    pub fn drain_actions(&mut self) -> Vec<DeltaSyncAction> {
        blaze_own::replace_linear(&mut self.actions, Vec::new())
    }

    pub fn drain_compile_now(&mut self) -> Vec<NamespacedKey> {
        blaze_own::replace_linear(&mut self.compile_now, Vec::new())
    }

    pub fn pull_batch_keys(&self, batch_id: u32) -> Option<&[[u8; 32]]> {
        let range = self.pull_batches.as_slice().get(size(batch_id))?;
        self.pulled_keys.as_slice().get(range.start..range.end)
    }

    pub fn push_batch_records(&self, batch_id: u32) -> Option<&[ProducedRecord]> {
        let range = self.push_batches.as_slice().get(size(batch_id))?;
        self.pushed_records.as_slice().get(range.start..range.end)
    }

    pub fn last_iblt_client_only(&self) -> &[[u8; 32]] {
        self.last_iblt_client_only.as_slice()
    }

    pub fn stats(&self) -> DeltaSyncStats {
        self.stats
    }

    pub fn ribbon(&self) -> &RibbonFilter {
        &self.ribbon
    }

    pub fn is_ribbon_ready(&self) -> bool {
        self.ribbon_ready
    }

    fn clear_pull(&mut self, key: NamespacedKey) {
        if self.validate_namespace(key.namespace).is_err() {
            return;
        }
        // Completion has no allocator. Link only the transition to idle so a
        // duplicate reply cannot put the same slot on the list twice.
        let id = (namespace_index(key.namespace), key.key);
        if let Some(state) = self.in_flight_pulls.get_mut(&id) {
            if state.queued == 0 {
                return;
            }
            state.queued -= 1;
            if state.idle() {
                state.next_idle = self.idle_head;
                self.idle_head = Some(id);
            }
        }
    }

    fn reclaim_idle_pulls(&mut self) -> Result<(), DeltaSyncError> using alloc: Alloc<'_> {
        while let Some(id) = self.idle_head {
            let state = self.in_flight_pulls.get_mut(&id).ok_or(DeltaSyncError::UnexpectedResponse)?;
            self.idle_head = state.next_idle.take();
            if state.idle() {
                self.in_flight_pulls.remove(&id).ok_or(DeltaSyncError::UnexpectedResponse)?;
            }
        }
        Ok(())
    }

    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.drop_with(alloc);
    }
}

impl<'a> DropWith<Alloc<'a>> for DeltaSyncMachine {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self {
            ribbon, actions, awaiting_ribbon, compile_now, in_flight_pulls,
            pending_pulls: [public_pulls, private_pulls],
            pending_pushes: [public_pushes, private_pushes],
            pulled_keys, pull_batches, pushed_records, push_batches, pushed_keys,
            reconcile_frames, reconcile_bytes, last_iblt_client_only, ..
        } = self;
        ribbon.drop_with(alloc);
        actions.drop_with(alloc);
        awaiting_ribbon.drop_with(alloc);
        compile_now.drop_with(alloc);
        in_flight_pulls.drop_with(alloc);
        public_pulls.drop_with(alloc);
        private_pulls.drop_with(alloc);
        public_pushes.drop_with(alloc);
        private_pushes.drop_with(alloc);
        pulled_keys.drop_with(alloc);
        pull_batches.drop_with(alloc);
        pushed_records.drop_with(alloc);
        push_batches.drop_with(alloc);
        pushed_keys.drop_with(alloc);
        reconcile_frames.drop_with(alloc);
        reconcile_bytes.drop_with(alloc);
        last_iblt_client_only.drop_with(alloc);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_own::Erased;
    use blaze_own::testing::{Counting, TestHeap};
    use blaze_pqc::ed25519_sign::Ed25519SigningKey;
    use blaze_sim::{Broke, Config, Tape};

    const PUBLIC: RecordNamespace = RecordNamespace::PublicOss;

    fn must<#[blaze::linear] T>(result: Result<T, DeltaSyncError>) -> T {
        match result {
            Ok(value) => value,
            Err(_) => panic!("delta sync operation failed"),
        }
    }

    fn decode_error(bytes: &[u8], limits: DeltaSyncLimits) -> DeltaSyncError using alloc: Alloc<'_> {
        match decode_iblt_message(bytes, limits) {
            Err(error) => error,
            Ok(message) => {
                message.free();
                panic!("expected IBLT decoding to fail");
            }
        }
    }

    fn config(limits: DeltaSyncLimits, threshold: usize) -> DeltaSyncConfig {
        DeltaSyncConfig {
            org_id: None, limits, flush_batch_threshold: threshold, flush_window_ms: 10,
            initial_iblt_symbols: DEFAULT_INITIAL_IBLT_SYMBOLS, require_signed_public: true,
        }
    }

    fn numbered_key(n: u32) -> [u8; 32] {
        let mut key = [0; 32];
        key[..4].copy_from_slice(&n.to_be_bytes());
        key[4..].copy_from_slice(&blaze_ids::b3::hash(&n.to_be_bytes())[..28]);
        key
    }

    fn encode_owned(message: IbltMessage) -> Vec<u8> using alloc: Alloc<'_> {
        let message = LinearGuard::new(message, move |v: IbltMessage| v.drop_with(alloc));
        must(encode_iblt_message(&message))
    }

    fn oracle(ok: bool, reason: &'static str) -> Result<(), Broke> {
        if ok { Ok(()) } else { Err(Broke::oracle(reason)) }
    }

    #[test]
    fn ribbon_single_zero_key_matches_edge_worker_golden_vector() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let ribbon = must(RibbonFilter::from_keys(&[[0; 32]]));
            let wire = must(ribbon.encode());
            let bytes = wire.as_slice();
            assert!(bytes[..24] == *b"BLZRIB01\x01\x00\x00\x00\x42\x00\x00\x00\x00\x00\x00\x00\x0a\x40\x00\x00");
            let body = &bytes[24..bytes.len() - RIBBON_TRAILER_BYTES];
            assert!(body.len() == 83 && body[..2] == [0x4c, 0x02]);
            assert!(body[2..].iter().all(|&byte| byte == 0));
            assert!(must(decode_ribbon(bytes, bytes.len())).contains(&[0; 32]));
            wire.drop_with(alloc);
            ribbon.free();
        }
        counting.assert_empty();
    }

    #[test]
    fn iblt_wire_round_trips_and_rejects_tamper_and_noncanonical() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let limits = DeltaSyncLimits::SHIPPED;
            let keys = [numbered_key(1), numbered_key(2)];
            let request = IbltMessage::ReconcileReq(must(RatelessSketch::from_keys(&keys, 0, 4, 7)));
            let req_wire = must(encode_iblt_message(&request));
            let decoded = must(decode_iblt_message(req_wire.as_slice(), limits));
            assert!(matches!((&request, &decoded),
                (IbltMessage::ReconcileReq(a), IbltMessage::ReconcileReq(b))
                    if a.seed() == b.seed() && a.start_index() == b.start_index() && a.symbols() == b.symbols()
            ));
            decoded.free();
            request.free();
            req_wire.drop_with(alloc);

            let response = IbltMessage::ReconcileResp { seed: 7, outcome: PeelOutcome::Complete {
                only_local: must(copy_vec(&keys)), only_remote: Vec::new(),
            }};
            let mut wire = encode_owned(response);
            let decoded = must(decode_iblt_message(wire.as_slice(), limits));
            assert!(matches!(&decoded, IbltMessage::ReconcileResp {
                seed: 7, outcome: PeelOutcome::Complete { only_local, only_remote },
            } if only_local.as_slice() == keys && only_remote.is_empty()));
            decoded.free();

            let trailer_at = wire.len() - IBLT_TRAILER_BYTES;
            wire.as_mut_slice()[trailer_at] ^= 1;
            assert!(decode_error(wire.as_slice(), limits) == DeltaSyncError::InvalidDigest);
            // Recompute the trailer so ordering, rather than integrity, decides acceptance.
            let (payload, trailer) = wire.as_mut_slice().split_at_mut(trailer_at);
            payload[IBLT_HEADER_BYTES + 8 + 32..].copy_from_slice(&keys[0]);
            trailer.copy_from_slice(&domain_hash(IBLT_TRAILER_DOMAIN, payload));
            assert!(decode_error(wire.as_slice(), limits) == DeltaSyncError::NonCanonicalKeys);
            wire.drop_with(alloc);
        }
        counting.assert_empty();
    }

    #[test]
    fn exhausted_round_releases_reconcile_slot() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let limits = DeltaSyncLimits { max_reconcile_rounds: 1, ..DeltaSyncLimits::SHIPPED };
            let mut machine = must(DeltaSyncMachine::start(config(limits, 1)));
            let first = must(machine.begin_iblt_reconcile(&[], 7, 8));
            assert!(machine.take_reconcile_action(first));
            let wire = encode_owned(IbltMessage::ReconcileResp {
                seed: 7,
                outcome: PeelOutcome::NeedMore { next_symbol_count: 16 },
            });
            assert!(machine.on_iblt_reconcile_response(wire.as_slice(), &[], PUBLIC, 0)
                == Err(DeltaSyncError::ReconcileBudgetExceeded));
            wire.drop_with(alloc);
            let next = must(machine.begin_iblt_reconcile(&[], 8, 16));
            assert!(next != first && machine.take_reconcile_action(next));
            machine.free();
        }
        counting.assert_empty();
    }

    #[test]
    fn completed_pulls_are_reclaimed_without_losing_live_requests() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let mut machine = must(DeltaSyncMachine::start(config(DeltaSyncLimits::SHIPPED, 1)));
            let first = NamespacedKey { namespace: PUBLIC, key: numbered_key(1) };
            let second = NamespacedKey { namespace: PUBLIC, key: numbered_key(2) };
            let live = NamespacedKey { namespace: PUBLIC, key: numbered_key(3) };
            must(machine.queue_confirmed_missing_keys(PUBLIC, &[first.key, second.key, live.key], 0));
            machine.on_remote_miss(first);
            machine.on_remote_miss(second);
            machine.on_remote_miss(second);
            must(machine.on_tick(1));
            assert!(machine.in_flight_pulls.len() == 1);
            assert!(must(machine.on_key_needed(live, false, 2)) == DeltaKeyResolution::CoalescedInFlight);
            must(machine.queue_confirmed_missing_keys(PUBLIC, &[first.key], 3));
            assert!(machine.in_flight_pulls.len() == 2);
            machine.free();
        }
        counting.assert_empty();
    }

    #[test]
    fn confirmed_ribbon_waiter_flushes_at_threshold() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let mut machine = must(DeltaSyncMachine::start(config(DeltaSyncLimits::SHIPPED, 1)));
            machine.drain_actions().drop_with(alloc);
            let key = NamespacedKey { namespace: PUBLIC, key: numbered_key(1) };
            assert!(must(machine.on_key_needed(key, false, 0)) == DeltaKeyResolution::QueuedRemoteFetch);
            must(machine.queue_confirmed_missing_keys(PUBLIC, &[key.key], 0));
            let actions = machine.drain_actions();
            let [DeltaSyncAction::FetchBatch { batch_id, .. }] = actions.as_slice()
                else { panic!("expected immediate pull") };
            assert!(machine.pull_batch_keys(*batch_id) == Some(&[key.key][..]));
            actions.drop_with(alloc);
            must(machine.on_ribbon_absent());
            assert!(machine.compile_now.is_empty());
            machine.free();
        }
        counting.assert_empty();
    }

    #[test]
    fn out_of_order_confirmations_keep_waiters_and_namespaces_distinct() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let private = must(RecordNamespace::org_private("acme").map_err(DeltaSyncError::from));
            let other = must(RecordNamespace::org_private("other").map_err(DeltaSyncError::from));
            let RecordNamespace::OrgPrivate { org_id } = private else { panic!("expected org") };
            let mut settings = config(DeltaSyncLimits::SHIPPED, 1);
            settings.org_id = Some(org_id);
            let mut machine = must(DeltaSyncMachine::start(settings));
            let first = NamespacedKey { namespace: private, key: numbered_key(1) };
            let second = NamespacedKey { namespace: private, key: numbered_key(2) };
            let third = NamespacedKey { namespace: private, key: numbered_key(3) };
            for key in [first, second, third] {
                assert!(must(machine.on_key_needed(key, false, 0)) == DeltaKeyResolution::QueuedRemoteFetch);
            }
            let duplicate = DeltaSyncPlants::single(DeltaSyncPlant::SkipSingleflightDedup);
            assert!(must(machine.on_key_needed_planted(first, false, 0, duplicate))
                == DeltaKeyResolution::QueuedRemoteFetch);
            must(machine.queue_confirmed_missing_keys(private, &[second.key, first.key, third.key, first.key], 1));
            must(machine.on_ribbon_absent());
            assert!(machine.compile_now.is_empty());
            assert!(machine.pulled_keys.as_slice() == &[second.key, first.key, third.key, first.key]);
            let public = NamespacedKey { namespace: PUBLIC, key: first.key };
            assert!(must(machine.on_key_needed(public, false, 2)) == DeltaKeyResolution::QueuedRemoteFetch);
            machine.on_remote_miss(NamespacedKey { namespace: other, key: first.key });
            machine.on_remote_miss(first);
            assert!(must(machine.on_key_needed(first, false, 3)) == DeltaKeyResolution::CoalescedInFlight);
            machine.on_remote_miss(first);
            assert!(must(machine.on_key_needed(first, false, 4)) == DeltaKeyResolution::CompileLocallyNow);
            assert!(must(machine.on_key_needed(public, false, 4)) == DeltaKeyResolution::CoalescedInFlight);
            machine.free();
        }
        counting.assert_empty();
    }

    #[test]
    fn ten_thousand_item_peer_reconciles_exact_delta_in_one_rtt() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let limits = DeltaSyncLimits::SHIPPED;
            let mut catalog = must(filled_vec(10_050, [0; 32]));
            for (index, key) in catalog.as_mut_slice().iter_mut().enumerate() {
                *key = numbered_key(u32::try_from(index).expect("catalog index"));
            }
            let local = &catalog.as_slice()[..10_000];
            for delta in [10, 30, 50] {
                let remote = &catalog.as_slice()[..10_000 + delta];
                let missing = &remote[10_000..];
                let mut machine = must(DeltaSyncMachine::start(config(limits, 16)));
                let frame_id = must(machine.begin_iblt_reconcile(local, 7, 256));
                let request = must(decode_iblt_message(
                    machine.reconcile_req_bytes(frame_id).expect("posted request"), limits,
                ));
                let IbltMessage::ReconcileReq(client) = &request else { panic!("expected request") };
                let server = must(RatelessSketch::from_keys(remote, 0, symbol_count(client.symbols().len()), client.seed()));
                let difference = must(server.subtract(client));
                let wire = encode_owned(IbltMessage::ReconcileResp { seed: client.seed(), outcome: must(difference.peel()) });
                difference.free();
                server.free();
                request.free();

                // The completion path receives no client catalog and requests only the peeled keys.
                let step = must(machine.on_iblt_reconcile_response(wire.as_slice(), &[], PUBLIC, 0));
                assert!(step == (ReconcileStep::Complete { missing_on_local: delta, missing_on_remote: 0 }));
                let stats = machine.stats();
                assert!(stats.sync_rtt_count == 1);
                assert!(stats.sync_iblt_decoded_deltas == u64::try_from(delta).expect("delta fits"));
                assert!(stats.sync_local_worktree_hits == 0 && machine.last_iblt_client_only().is_empty());

                let actions = machine.drain_actions();
                let mut fetched = 0;
                let mut posts = 0;
                for action in actions.as_slice() {
                    match action {
                        DeltaSyncAction::PrefetchRibbon { .. } => {}
                        DeltaSyncAction::PostIbltReconcile { frame_id: posted_id, .. } => {
                            assert!(*posted_id == frame_id);
                            posts += 1;
                        }
                        DeltaSyncAction::FetchBatch { batch_id, key_count, .. } => {
                            let keys = machine.pull_batch_keys(*batch_id).expect("posted batch");
                            assert!(keys.len() == usize::from(*key_count));
                            assert!(keys == &missing[fetched..fetched + keys.len()]);
                            fetched += keys.len();
                        }
                        DeltaSyncAction::PushDeltaBatch { .. } => panic!("unexpected push"),
                    }
                }
                assert!(posts == 1 && fetched == delta);
                actions.drop_with(alloc);
                wire.drop_with(alloc);
                machine.free();
            }
            catalog.drop_with(alloc);
        }
        counting.assert_empty();
    }

    fn network_case(tape: &Tape, plant: DeltaSyncPlants) -> Result<(), Broke> using alloc: Alloc<'_> {
        let limits = DeltaSyncLimits {
            max_batch_keys: tape.tiny_cap(1usize, 4, "batch keys"),
            max_iblt_symbols: tape.tiny_cap(4u32, 16, "symbols"),
            max_frame_bytes: tape.tiny_cap(148usize, 256, "frame bytes"),
            ..DeltaSyncLimits::SHIPPED
        };
        let payload = b"worktree CAS record";
        let key = blaze_ids::b3::hash(payload);
        let named = NamespacedKey { namespace: PUBLIC, key };
        let seed = u32::try_from(tape.range(0..65_536, "IBLT seed")).expect("seed fits");
        let mut machine = LinearGuard::new(
            must(DeltaSyncMachine::start(config(limits, limits.max_batch_keys))),
            move |v: DeltaSyncMachine| v.drop_with(alloc),
        );

        let ribbon = LinearGuard::new(must(RibbonFilter::from_keys(&[key])), move |v: RibbonFilter| v.drop_with(alloc));
        let mut ribbon_wire = LinearGuard::new(must(ribbon.encode()), move |v: Vec<u8>| v.drop_with(alloc));
        let trailer_at = ribbon_wire.len() - RIBBON_TRAILER_BYTES;
        ribbon_wire.as_mut_slice()[trailer_at] ^= 1;
        tape.reached("ribbon trailer");
        oracle(
            machine.on_ribbon_received_planted(ribbon_wire.as_slice(), plant) == Err(DeltaSyncError::InvalidDigest),
            "tampered ribbon accepted",
        )?;
        ribbon_wire.as_mut_slice()[trailer_at] ^= 1;
        must(machine.on_ribbon_received(ribbon_wire.as_slice()));

        let mut peer = LinearGuard::new(
            must(IbltPeerSession::start(&[], seed, limits)), move |v: IbltPeerSession| v.drop_with(alloc),
        );
        let head = LinearGuard::new(
            encode_owned(IbltMessage::SketchSlice(must(RatelessSketch::from_keys(&[key], 0, 1, seed)))),
            move |v: Vec<u8>| v.drop_with(alloc),
        );
        let tail = LinearGuard::new(
            encode_owned(IbltMessage::SketchSlice(must(RatelessSketch::from_keys(&[key], 1, 2, seed)))),
            move |v: Vec<u8>| v.drop_with(alloc),
        );
        tape.reached("truncated packet");
        let truncated_rejected = match peer.on_slice(&head.as_slice()[..head.len() - 1]) {
            Err(DeltaSyncError::InvalidLength) => true,
            Ok(Some(outcome)) => {
                outcome.drop_with(alloc);
                false
            }
            Ok(None) | Err(_) => false,
        };
        oracle(truncated_rejected, "truncated sketch accepted")?;
        let oversized = [0; 257];
        tape.reached("oversized packet");
        let oversized_rejected = match peer.on_slice(&oversized[..limits.max_frame_bytes + 1]) {
            Err(DeltaSyncError::InvalidLength) => true,
            Ok(Some(outcome)) => {
                outcome.drop_with(alloc);
                false
            }
            Ok(None) | Err(_) => false,
        };
        oracle(oversized_rejected, "oversized sketch accepted")?;

        // Drop head transmissions, then deliver the tail before the head retransmission.
        for _ in 0..tape.range(1..5, "lost transmissions") {
            tape.reached("packet lost");
            oracle(peer.contiguous_symbol_count() == 0, "a dropped packet advanced the prefix")?;
        }
        tape.reached("reordered slices");
        let waiting_for_head = match peer.on_slice(tail.as_slice()) {
            Ok(None) => true,
            Ok(Some(outcome)) => {
                outcome.drop_with(alloc);
                false
            }
            Err(_) => false,
        };
        oracle(
            waiting_for_head && peer.contiguous_symbol_count() == 0,
            "a slice past a hole advanced the prefix",
        )?;
        let recovered = must(peer.on_slice(head.as_slice())).expect("contiguous sketch");
        let recovered = LinearGuard::new(recovered, move |v: PeelOutcome| v.drop_with(alloc));
        oracle(peer.contiguous_symbol_count() == 3 && matches!(&*recovered,
            PeelOutcome::Complete { only_local, only_remote }
                if only_local.as_slice() == [key] && only_remote.is_empty()), "reordered sketch lost its delta")?;

        let sketch = LinearGuard::new(
            must(RatelessSketch::from_keys(&[key], 0, limits.max_iblt_symbols, seed)),
            move |v: RatelessSketch| v.drop_with(alloc),
        );
        let peeled = LinearGuard::new(must(sketch.peel_planted(plant)), move |v: PeelOutcome| v.drop_with(alloc));
        tape.reached("exact peel");
        oracle(matches!(&*peeled, PeelOutcome::Complete { only_local, only_remote }
            if only_local.as_slice() == [key] && only_remote.is_empty()), "peel lost the exact delta")?;

        // Interleave worker requests before any remote completion clears the in-flight key.
        let first = must(machine.on_key_needed_planted(named, false, 0, plant));
        let second = must(machine.on_key_needed_planted(named, false, 1, plant));
        must(machine.on_tick(11));
        let actions = LinearGuard::new(machine.drain_actions(), move |v: Vec<DeltaSyncAction>| v.drop_with(alloc));
        let mut emitted = 0;
        for action in actions.as_slice() {
            if let DeltaSyncAction::FetchBatch { batch_id, .. } = action {
                let keys = machine.pull_batch_keys(*batch_id).expect("posted batch");
                oracle(keys.iter().all(|candidate| *candidate == key), "pull emitted an unexpected key")?;
                emitted += keys.len();
            }
        }
        tape.reached("single flight");
        oracle(first == DeltaKeyResolution::QueuedRemoteFetch && second == DeltaKeyResolution::CoalescedInFlight
            && emitted == 1 && machine.stats().sync_singleflight_coalesced > 0, "duplicate pull escaped single flight")?;

        let signing_key = Ed25519SigningKey::from_seed(&[7; 32]);
        let public_key = *signing_key.public_key();
        let signature = signing_key.sign_parts(&statement_signing_parts(
            &PUBLIC, &key, &u64::try_from(payload.len()).expect("payload length").to_le_bytes(),
        ));
        let signed = RecordTrust::Ed25519Signed { public_key, signature };
        let mut forged = signature;
        forged[0] ^= 1;
        let mut corrupted = *payload;
        let bit = u8::try_from(tape.range(0..8, "payload bit")).expect("bit index");
        corrupted[0] ^= 1 << bit;

        // Only a verified record may contribute bytes to the simulated CAS.
        let mut cas = LinearGuard::new(
            must(filled_vec(3 * payload.len(), 0u8)), move |v: Vec<u8>| v.drop_with(alloc),
        );
        let mut written = 0;
        let attempts = [
            (payload.as_slice(), RecordTrust::Ed25519Signed { public_key, signature: forged }, "forged signature",
                DeltaSyncError::UntrustedRecord),
            (payload.as_slice(), RecordTrust::Unsigned, "unsigned public", DeltaSyncError::UntrustedRecord),
            (corrupted.as_slice(), signed, "payload bit flip", DeltaSyncError::RecordDigestMismatch),
        ];
        for (bytes, trust, point, expected) in attempts {
            tape.reached(point);
            let result = machine.verify_fetched_item_planted(PUBLIC, &key, bytes, trust, &[public_key], plant);
            if let Ok(verified) = result {
                let end = written + verified.payload().len();
                cas.as_mut_slice()[written..end].copy_from_slice(verified.payload());
                written = end;
            }
            oracle(written == 0, if point == "payload bit flip" {
                "untrusted digest reached CAS"
            } else {
                "untrusted signature reached CAS"
            })?;
            oracle(matches!(result, Err(error) if error == expected), "record rejected for the wrong reason")?;
        }
        oracle(machine.stats().sync_rejected_untrusted == 4 && cas.as_slice().iter().all(|&byte| byte == 0),
            "untrusted record was not accounted for")?;
        let valid = must(machine.verify_fetched_item(PUBLIC, &key, payload, signed, &[public_key]));
        cas.as_mut_slice()[..valid.payload().len()].copy_from_slice(valid.payload());
        oracle(&cas.as_slice()[..payload.len()] == payload && machine.stats().sync_verified_records == 1
            && machine.stats().sync_bytes_pulled == u64::try_from(payload.len()).expect("payload length"),
            "verified record did not reach CAS")?;

        let mut catalog = [[0; 32]; 101];
        for (index, digest) in catalog[..100].iter_mut().enumerate() {
            *digest = numbered_key(u32::try_from(index).expect("catalog index"));
            let request = NamespacedKey { namespace: PUBLIC, key: *digest };
            oracle(must(machine.on_key_needed(request, true, 12)) == DeltaKeyResolution::LocalHit,
                "second worktree lost a shared hit")?;
        }
        catalog[100] = key;
        let plan = LinearGuard::new(must(CrossWorktreeSync::reconcile_worktree_stores(
            &catalog[..100], &catalog, &catalog, seed, limits,
        )), move |v: WorktreeSyncPlan| v.drop_with(alloc));
        tape.reached("second worktree");
        oracle(machine.stats().sync_local_worktree_hits == 100
            && matches!(plan.hits(), [hit] if hit.key == key && hit.kind == WorktreeSyncKind::DirectCasHit),
            "second worktree did not recover the exact shared CAS hit")?;
        Ok(())
    }

    fn fault_case(tape: &Tape, plant: DeltaSyncPlants) -> Result<(), Broke> {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        let result = with alloc = erased.handle() { network_case(tape, plant) };
        counting.assert_empty();
        result
    }

    /// The invariant: delta sync reconciles exact missing keys, rejects forged signatures, corrupt
    /// payloads, and invalid trailers, deduplicates single-flight fetches, and recovers shared
    /// cross-worktree hits under network faults.
    #[test]
    fn delta_sync_256_seed_fault_network_and_worktree_dst() {
        blaze_sim::check(Config::cases(256).must_reach(&[
            "ribbon trailer", "truncated packet", "oversized packet", "packet lost", "reordered slices",
            "exact peel", "single flight", "forged signature", "unsigned public", "payload bit flip", "second worktree",
        ]), |tape| fault_case(tape, DeltaSyncPlants::NONE));
    }

    fn control_case(tape: &Tape, tag: &'static str) -> Result<(), Broke> {
        let plant = match tag {
            "none" => DeltaSyncPlants::NONE,
            "digest" => DeltaSyncPlants::single(DeltaSyncPlant::SkipRecordDigestVerify),
            "peel" => DeltaSyncPlants::single(DeltaSyncPlant::CorruptIbltPeelXor),
            "signature" => DeltaSyncPlants::single(DeltaSyncPlant::SkipSignatureVerify),
            "trailer" => DeltaSyncPlants::single(DeltaSyncPlant::SkipRibbonTrailerVerify),
            "dedup" => DeltaSyncPlants::single(DeltaSyncPlant::SkipSingleflightDedup),
            _ => panic!("unknown delta sync plant"),
        };
        fault_case(tape, plant)
    }

    #[test]
    fn the_oracle_catches_delta_sync_skip_record_digest_verify() {
        blaze_sim::control(Config::cases(256), "none", "digest", "untrusted digest reached CAS", control_case);
    }

    #[test]
    fn the_oracle_catches_delta_sync_corrupt_iblt_peel_xor() {
        blaze_sim::control(Config::cases(256), "none", "peel", "peel lost the exact delta", control_case);
    }

    #[test]
    fn the_oracle_catches_delta_sync_skip_signature_verify() {
        blaze_sim::control(Config::cases(256), "none", "signature", "untrusted signature reached CAS", control_case);
    }

    #[test]
    fn the_oracle_catches_delta_sync_skip_ribbon_trailer_verify() {
        blaze_sim::control(Config::cases(256), "none", "trailer", "tampered ribbon accepted", control_case);
    }

    #[test]
    fn the_oracle_catches_delta_sync_skip_singleflight_dedup() {
        blaze_sim::control(Config::cases(256), "none", "dedup", "duplicate pull escaped single flight", control_case);
    }

    #[test]
    fn empty_code_streams_follow_the_wire_decoder() {
        let mut frame = [0u8; BZWC01_HEADER_BYTES + 1];
        frame[..6].copy_from_slice(&BZWC01_MAGIC);
        frame[6] = 1;
        frame[8] = 3;
        frame[9] = 3;
        frame[24..56].copy_from_slice(&bzwc01_payload_digest(3, &[]));
        assert!(validate_bzwc01_frame(&frame[..56]).is_ok());
        assert!(matches!(validate_bzwc01_frame(&frame), Err(DeltaSyncError::InvalidLength)));
        frame[24] ^= 1;
        assert!(matches!(validate_bzwc01_frame(&frame[..56]), Err(DeltaSyncError::InvalidDigest)));
        frame[24] ^= 1;
        frame[9] = 4;
        assert!(matches!(validate_bzwc01_frame(&frame[..56]), Err(DeltaSyncError::InvalidLength)));
    }

    fn make_bzwc01_code_record(fn_id: u32, revision: u8, total_len: usize) -> Vec<u8>
    using alloc: Alloc<'_> {
        let mut frame = must(filled_vec(total_len, 0u8));
        let slice = frame.as_mut_slice();
        slice[..6].copy_from_slice(&BZWC01_MAGIC);
        slice[6..8].copy_from_slice(&1u16.to_le_bytes());
        slice[8] = 3; // PayloadKind::Aarch64Code
        slice[9] = 0; // Method::Raw
        let raw_len = u64::try_from(total_len - BZWC01_HEADER_BYTES).expect("raw len fits u64");
        slice[16..24].copy_from_slice(&raw_len.to_le_bytes());
        let seed = blaze_ids::b3::hash(&[
            fn_id.to_le_bytes()[0],
            fn_id.to_le_bytes()[1],
            fn_id.to_le_bytes()[2],
            fn_id.to_le_bytes()[3],
            revision,
        ]);
        for (i, byte) in slice[BZWC01_HEADER_BYTES..].iter_mut().enumerate() {
            *byte = seed[i % 32] ^ u8::try_from(i & 0xff).unwrap_or(0);
        }
        let body_digest = bzwc01_payload_digest(3, &slice[BZWC01_HEADER_BYTES..]);
        slice[24..56].copy_from_slice(&body_digest);
        frame
    }

    #[test]
    fn shared_missing_records_preserve_function_order_and_charge_once() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let first = FunctionCodeRecordRef {
                fn_id: 1,
                key: [2; 32],
                wire_bytes: 4096,
                namespace: PUBLIC,
            };
            let functions = [
                first,
                FunctionCodeRecordRef { fn_id: 2, key: [1; 32], wire_bytes: 8192, namespace: PUBLIC },
                FunctionCodeRecordRef { fn_id: 3, ..first },
            ];
            let plan = must(plan_function_delta_upgrade(
                LocalStoreIndex { namespace: PUBLIC, local_keys: &[], bloom_blocks: Some(&[BloomBlock::ZERO]) },
                RemoteReleaseManifest {
                    namespace: PUBLIC,
                    functions: &functions,
                    iblt_seed: 42,
                    require_signed_public: true,
                },
                DeltaSyncLimits::SHIPPED,
            ));
            assert!(plan.missing_functions() == &functions[..]);
            assert!(plan.full_segment_bytes() == 16384);
            assert!(plan.delta_bytes() == 12288);
            plan.free();
        }
        counting.assert_empty();
    }

    #[test]
    fn function_delta_upgrade_1_edit_in_500_fn_5mb_app_transfers_under_1pct_and_fails_closed_on_tamper() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            const FN_COUNT: usize = 500;
            const UNCHANGED_FN_BYTES: u64 = 10_000; // 500 * 10 KB ~= 5 MB full release segment
            const CHANGED_FN_ID: u32 = 237;
            const CHANGED_FN_BYTES: usize = 4_096; // ~4 KB single changed CodeRecord over BZWC01

            let org_a = must(RecordNamespace::org_private("acme-corp").map_err(DeltaSyncError::from));
            let org_b = must(RecordNamespace::org_private("other-org").map_err(DeltaSyncError::from));

            // Build v1 local store (500 functions in PublicOss) and v2 remote manifest (only fn 237 edited).
            let mut local_keys = must(Vec::try_with_capacity(FN_COUNT).map_err(DeltaSyncError::allocation));
            let mut remote_manifest_fns =
                must(Vec::try_with_capacity(FN_COUNT).map_err(DeltaSyncError::allocation));
            for i in 0..FN_COUNT {
                let fn_id = u32::try_from(i).expect("fn index fits u32");
                let v1_key = numbered_key(fn_id);
                must(local_keys.try_push(v1_key).map_err(DeltaSyncError::insertion));
                if fn_id != CHANGED_FN_ID {
                    must(
                        remote_manifest_fns
                            .try_push(FunctionCodeRecordRef {
                                fn_id,
                                key: v1_key,
                                wire_bytes: UNCHANGED_FN_BYTES,
                                namespace: PUBLIC,
                            })
                            .map_err(DeltaSyncError::insertion),
                    );
                }
            }

            let changed_bzwc01 = make_bzwc01_code_record(CHANGED_FN_ID, 2, CHANGED_FN_BYTES);
            let changed_key = blaze_ids::b3::hash(changed_bzwc01.as_slice());
            must(
                remote_manifest_fns
                    .try_push(FunctionCodeRecordRef {
                        fn_id: CHANGED_FN_ID,
                        key: changed_key,
                        wire_bytes: u64::try_from(CHANGED_FN_BYTES).expect("changed bytes fits u64"),
                        namespace: PUBLIC,
                    })
                    .map_err(DeltaSyncError::insertion),
            );

            // 1. Causal delta proof: 1-function edit in a 500-function (~5 MB) app transfers ONLY
            //    that single ~4 KB BZWC01 CodeRecord (< 1% of full segment bytes) in 1 IBLT round!
            let plan = must(plan_function_delta_upgrade(
                LocalStoreIndex {
                    namespace: PUBLIC,
                    local_keys: local_keys.as_slice(),
                    bloom_blocks: None,
                },
                RemoteReleaseManifest {
                    namespace: PUBLIC,
                    functions: remote_manifest_fns.as_slice(),
                    iblt_seed: 42,
                    require_signed_public: true,
                },
                DeltaSyncLimits::SHIPPED,
            ));
            assert!(plan.reconcile_rounds() == 1);
            assert!(plan.reused_functions() == 499);
            assert!(plan.missing_functions().len() == 1);
            assert!(plan.missing_functions()[0].fn_id == CHANGED_FN_ID);
            assert!(plan.missing_functions()[0].key == changed_key);
            assert!(plan.delta_bytes() == u64::try_from(CHANGED_FN_BYTES).expect("u64"));
            assert!(plan.full_segment_bytes() > 4_900_000);
            assert!(plan.delta_bytes() * 100 < plan.full_segment_bytes());

            // 2. Verify valid signed PublicOss BZWC01 delta payload passes.
            let signing_key = Ed25519SigningKey::from_seed(&[19; 32]);
            let public_key = *signing_key.public_key();
            let signature = signing_key.sign_parts(&statement_signing_parts(
                &PUBLIC,
                &changed_key,
                &u64::try_from(CHANGED_FN_BYTES).expect("u64").to_le_bytes(),
            ));
            let trust = RecordTrust::Ed25519Signed { public_key, signature };
            let verified = must(plan.verify_delta_payload(
                &changed_key,
                changed_bzwc01.as_slice(),
                trust,
                &[public_key],
            ));
            assert!(verified.payload() == changed_bzwc01.as_slice());

            // 3. Unsigned PublicOss delta payload MUST fail closed.
            assert!(matches!(
                plan.verify_delta_payload(
                    &changed_key,
                    changed_bzwc01.as_slice(),
                    RecordTrust::Unsigned,
                    &[public_key],
                ),
                Err(DeltaSyncError::UntrustedRecord)
            ));

            // 4. 1-bit tampered delta payload (in BZWC01 body AND header) MUST fail closed!
            let mut tampered_body = must(copy_vec(changed_bzwc01.as_slice()));
            tampered_body.as_mut_slice()[BZWC01_HEADER_BYTES + 17] ^= 0x01;
            assert!(matches!(
                plan.verify_delta_payload(
                    &changed_key,
                    tampered_body.as_slice(),
                    trust,
                    &[public_key],
                ),
                Err(DeltaSyncError::InvalidDigest | DeltaSyncError::RecordDigestMismatch)
            ));
            let mut tampered_magic = must(copy_vec(changed_bzwc01.as_slice()));
            tampered_magic.as_mut_slice()[0] ^= 0x01;
            assert!(matches!(
                plan.verify_delta_payload(
                    &changed_key,
                    tampered_magic.as_slice(),
                    trust,
                    &[public_key],
                ),
                Err(DeltaSyncError::InvalidHeader)
            ));
            // Also verify OrgPrivate rejects RecordTrust::Unsigned fail-closed!

            // 5. Strict PublicOss vs OrgPrivate tenant isolation: cross-tenant planning fails closed!
            assert!(matches!(
                plan_function_delta_upgrade(
                    LocalStoreIndex {
                        namespace: org_a,
                        local_keys: local_keys.as_slice(),
                        bloom_blocks: None,
                    },
                    RemoteReleaseManifest {
                        namespace: PUBLIC,
                        functions: remote_manifest_fns.as_slice(),
                        iblt_seed: 42,
                        require_signed_public: true,
                    },
                    DeltaSyncLimits::SHIPPED,
                ),
                Err(DeltaSyncError::InvalidNamespace)
            ));

            // Mixed-tenant manifest (PublicOss entry inside OrgPrivate manifest) fails closed!
            assert!(matches!(
                plan_function_delta_upgrade(
                    LocalStoreIndex {
                        namespace: org_a,
                        local_keys: local_keys.as_slice(),
                        bloom_blocks: None,
                    },
                    RemoteReleaseManifest {
                        namespace: org_a,
                        functions: remote_manifest_fns.as_slice(),
                        iblt_seed: 42,
                        require_signed_public: true,
                    },
                    DeltaSyncLimits::SHIPPED,
                ),
                Err(DeltaSyncError::InvalidNamespace)
            ));

            // OrgPrivate upgrade succeeds ONLY for its own org_id and rejects other orgs' auth!
            let org_a_fn = [FunctionCodeRecordRef {
                fn_id: CHANGED_FN_ID,
                key: changed_key,
                wire_bytes: u64::try_from(CHANGED_FN_BYTES).expect("u64"),
                namespace: org_a,
            }];
            let org_plan = must(plan_function_delta_upgrade(
                LocalStoreIndex {
                    namespace: org_a,
                    local_keys: &[],
                    bloom_blocks: None,
                },
                RemoteReleaseManifest {
                    namespace: org_a,
                    functions: &org_a_fn,
                    iblt_seed: 42,
                    require_signed_public: true,
                },
                DeltaSyncLimits::SHIPPED,
            ));
            let RecordNamespace::OrgPrivate { org_id: org_a_id } = org_a else { panic!("org_a") };
            let RecordNamespace::OrgPrivate { org_id: org_b_id } = org_b else { panic!("org_b") };
            assert!(matches!(
                org_plan.verify_delta_payload(
                    &changed_key,
                    changed_bzwc01.as_slice(),
                    RecordTrust::OrgAuthenticatedBatch { org_id: org_b_id },
                    &[],
                ),
                Err(DeltaSyncError::UntrustedRecord)
            ));
            assert!(matches!(
                org_plan.verify_delta_payload(
                    &changed_key,
                    changed_bzwc01.as_slice(),
                    RecordTrust::Unsigned,
                    &[],
                ),
                Err(DeltaSyncError::UntrustedRecord)
            ));
            let org_verified = must(org_plan.verify_delta_payload(
                &changed_key,
                changed_bzwc01.as_slice(),
                RecordTrust::OrgAuthenticatedBatch { org_id: org_a_id },
                &[],
            ));
            assert!(org_verified.namespace() == org_a);

            org_plan.free();
            tampered_magic.drop_with(alloc);
            tampered_body.drop_with(alloc);
            plan.free();
            changed_bzwc01.drop_with(alloc);
            remote_manifest_fns.drop_with(alloc);
            local_keys.drop_with(alloc);
        }
        counting.assert_empty();
    }
}
