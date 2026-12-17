//! Cross-app function-level `CodeRecord` content-addressed store & deduplication engine.
//!
//! Every installed application (`blaze`, `ripgrep`, `arbor`, `ix`, ...) is represented as an
//! immutable [`AppManifest`] referencing content-addressed `CodeRecord` pages keyed by
//! the complete [`CodeRecordIdentity`].
//!
//! - **Verify-once integrity (Rule 74):** every `CodeRecord` payload is verified against its
//!   expected `BLAKE3` digest AND its full key identity
//!   exactly once on install or wire decode. Subsequent launches read a [`VerifiedCodePage`]
//!   directly from the read-only slab in O(1) with zero re-hashing.
//! - **Single-slab SoA layout (Rule 95):** page metadata lives in one alignment-sorted
//!   [`Soa`] paired with a 1-bit-per-page [`UnmanagedBitCol`] liveness mask, a slot
//!   free-list for bounded reuse across GC churn, and contiguous payload/key byte slabs compacted
//!   atomically during GC.
//! - The branded store supplies the allocator capability for its slabs and manifests.

#![blaze::sans_io]

use core::alloc::Allocator;
use core::hash::{Hash, Hasher as CoreHasher};

use blaze_blake3::{Engine, Hasher as Blake3Hasher, Mode};
use blaze_hash::{BuildKeyHasher, UnmanagedMap};
use blaze_ids::extent::{ExtentEntry, ExtentGraphManifest, ExtentId, ExtentKind, ExtentRef, ManifestError, STORE_EXTENT_ALIGNMENT};
use blaze_own::{
    Alloc, AllocFailure, Brand, BrandedAlloc, DropWith, Erased, LinearGuard, Refused,
    UnmanagedBitCol, cap::{CompactVec, Soa, String}, swap_linear,
};

use crate::generation::GenerationId;

/// Domain for the complete compilation identity.
const DOMAIN_CODE_RECORD_KEY: &[u8] = b"blaze-profile.v2.code-record-key";
/// Reserved producer tags in the v2 CodeRecord identity.
pub const AUXILIARY_CHIP: &str = "bundle-code-page-v1";
pub const SEGMENT_CHIP: &str = "bzex01-segment-v1";
/// Domain tag for `DefHash` helper construction.
const DOMAIN_DEF_HASH: &[u8] = b"blaze-profile.v1.def-hash";

/// Maximum UTF-8 byte length for an app name, command name, target triple, or chip name.
pub const MAX_NAME_LEN: usize = 256;
/// Maximum byte length for `mono_args` on a single `CodeRecord`.
pub const MAX_MONO_ARGS_LEN: usize = 64 * 1024;
/// Maximum compiled payload byte length for a single `CodeRecord` (matches wire limit).
pub const MAX_CODE_RECORD_BYTES: usize = 64 * 1024 * 1024;

/// 32-byte BLAKE3 identity of a function definition (HIR/LIR body + callees).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Default)]
#[repr(transparent)]
pub struct DefHash(pub [u8; 32]);

impl Hash for DefHash {
    #[inline]
    fn hash<H: CoreHasher>(&self, state: &mut H) {
        state.write(&self.0);
    }
}

impl DefHash {
    pub const ZERO: Self = Self([0u8; 32]);

    #[inline]
    #[must_use]
    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// 32-byte BLAKE3 digest of a [`CodeRecordIdentity`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Default)]
#[repr(transparent)]
pub struct CodeRecordHash(pub [u8; 32]);

impl Hash for CodeRecordHash {
    #[inline]
    fn hash<H: CoreHasher>(&self, state: &mut H) {
        state.write(&self.0);
    }
}

impl CodeRecordHash {
    pub const ZERO: Self = Self([0u8; 32]);

    #[inline]
    #[must_use]
    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// 32-byte BLAKE3 root digest of an immutable [`AppManifest`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Default)]
#[repr(transparent)]
pub struct AppHash(pub [u8; 32]);

impl Hash for AppHash {
    #[inline]
    fn hash<H: CoreHasher>(&self, state: &mut H) {
        state.write(&self.0);
    }
}

impl AppHash {
    pub const ZERO: Self = Self([0u8; 32]);

    #[inline]
    #[must_use]
    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// 32-byte BLAKE3 root digest of an immutable profile generation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Default)]
#[repr(transparent)]
pub struct GenerationHash(pub [u8; 32]);

impl Hash for GenerationHash {
    #[inline]
    fn hash<H: CoreHasher>(&self, state: &mut H) {
        state.write(&self.0);
    }
}

impl GenerationHash {
    pub const ZERO: Self = Self([0u8; 32]);

    #[inline]
    #[must_use]
    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// 32-byte BLAKE3 root digest of a serialized `BZEX01` wire image.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Default)]
#[repr(transparent)]
pub struct ProfileDigest(pub [u8; 32]);

impl Hash for ProfileDigest {
    #[inline]
    fn hash<H: CoreHasher>(&self, state: &mut H) {
        state.write(&self.0);
    }
}

impl ProfileDigest {
    pub const ZERO: Self = Self([0u8; 32]);

    #[inline]
    #[must_use]
    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// Feeds a length-prefixed byte slice (`u64` LE length followed by bytes) into a BLAKE3 hasher.
#[inline]
fn hash_bytes(h: &mut Blake3Hasher, bytes: &[u8]) {
    let len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    h.update(&len.to_le_bytes());
    h.update(bytes);
}

/// Computes a deterministic [`DefHash`] from canonical function definition bytes.
#[must_use]
pub fn compute_def_hash(def_bytes: &[u8]) -> DefHash {
    let mut h = Blake3Hasher::on(Engine::SCALAR, Mode::Hash);
    hash_bytes(&mut h, DOMAIN_DEF_HASH);
    hash_bytes(&mut h, def_bytes);
    DefHash(h.finalize())
}

/// Producer-supplied compilation contract. The three digests commit to canonical
/// feature sets, target data layout (including platform ABI), and optimization
/// assumptions respectively. Versions describe the producer, never the host.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CodeRecordContext {
    pub abi_version: u32,
    pub cpu_features: [u8; 32],
    pub layout_digest: [u8; 32],
    pub producer_semantics: u32,
    pub opt_assumptions: [u8; 32],
}

/// Every input that determines whether two compiled records can be shared.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CodeRecordIdentity<'a> {
    pub def_hash: DefHash,
    pub mono_args: &'a [u8],
    pub target_chip: &'a str,
    pub context: CodeRecordContext,
}

/// Hash fields in schema order, with independent length framing for every field.
#[must_use]
pub fn compute_code_record_hash(identity: CodeRecordIdentity<'_>) -> CodeRecordHash {
    let CodeRecordIdentity { def_hash, mono_args, target_chip, context } = identity;
    let CodeRecordContext {
        abi_version, cpu_features, layout_digest, producer_semantics, opt_assumptions,
    } = context;
    let mut h = Blake3Hasher::on(Engine::SCALAR, Mode::Hash);
    hash_bytes(&mut h, DOMAIN_CODE_RECORD_KEY);
    hash_bytes(&mut h, def_hash.as_bytes());
    hash_bytes(&mut h, mono_args);
    hash_bytes(&mut h, target_chip.as_bytes());
    hash_bytes(&mut h, &abi_version.to_le_bytes());
    hash_bytes(&mut h, &cpu_features);
    hash_bytes(&mut h, &layout_digest);
    hash_bytes(&mut h, &producer_semantics.to_le_bytes());
    hash_bytes(&mut h, &opt_assumptions);
    CodeRecordHash(h.finalize())
}

// The authenticated producer tag must agree with the kind in its extent descriptor.
pub(crate) fn payload_kind(chip: &str) -> ExtentKind {
    match chip {
        SEGMENT_CHIP => ExtentKind::ReadOnly,
        AUXILIARY_CHIP => ExtentKind::ColdPayload,
        _ => ExtentKind::Executable,
    }
}

/// Transport packing does not change the store alignment. The authenticated producer
/// tag distinguishes startup code from read-only segments and cold records.
#[must_use]
pub fn record_payload_digest(chip: &str, payload: &[u8]) -> ExtentId {
    ExtentRef::new(payload_kind(chip), STORE_EXTENT_ALIGNMENT, payload).id
}

/// One descriptor policy for the application root and the enclosing profile graph.
pub(crate) fn page_entry(kind: ExtentKind, id: ExtentId, len: u64) -> ExtentEntry {
    ExtentEntry {
        extent: ExtentRef { kind, id, alignment: STORE_EXTENT_ALIGNMENT, len },
        startup: kind == ExtentKind::Executable,
    }
}

/// Computes the canonical [`AppHash`] root digest for an [`AppManifest`].
#[must_use]
pub fn compute_app_hash(
    app_name: &str,
    target_triple: &str,
    code_records: &[CodeRecordRef],
) -> AppHash {
    let mut graph = ExtentGraphManifest::new(b"BZEX01.app");
    graph.push(ExtentRef::new(ExtentKind::Metadata, 1, app_name.as_bytes()), true);
    graph.push(ExtentRef::new(ExtentKind::Metadata, 1, target_triple.as_bytes()), true);
    for rec in code_records {
        let entry = page_entry(rec.kind, rec.payload_digest, u64::from(rec.byte_len));
        let mut identity = [0; 64];
        for (dest, src) in identity.iter_mut().zip(
            rec.record_hash.as_bytes().iter().chain(rec.def_hash.as_bytes()),
        ) {
            *dest = *src;
        }
        graph.push(ExtentRef::new(ExtentKind::Metadata, 1, &identity), entry.startup);
        graph.push(entry.extent, entry.startup);
    }
    AppHash(graph.root())
}

/// Generational read-only shared page handle inside [`SharedCodeRegistry`].
///
/// Pairing the dense 0-based `slot` with a monotonically increasing `epoch` prevents stale
/// handles from silently resolving to unrelated code if a slot is reclaimed by GC and later
/// recycled for a new `CodeRecord`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SharedPageId {
    slot: u32,
    epoch: u32,
}

impl SharedPageId {
    #[inline]
    pub(crate) const fn new(slot: u32, epoch: u32) -> Self {
        Self { slot, epoch }
    }

    /// Raw 0-based page slot id.
    #[inline]
    #[must_use]
    pub const fn raw(self) -> u32 {
        self.slot
    }

    /// Monotonic slot generation epoch (starts at 1; increments on every slot reclaim).
    #[inline]
    #[must_use]
    pub const fn epoch(self) -> u32 {
        self.epoch
    }

    /// Widened `usize` slot index (checked, zero `as` casts).
    #[inline]
    #[must_use]
    pub fn index(self) -> usize {
        usize::try_from(self.slot).unwrap_or(usize::MAX)
    }
}

/// Compact 8-byte `(offset, len)` span into a contiguous byte slab.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct SlabSpan {
    pub offset: u32,
    pub len: u32,
}

impl SlabSpan {
    pub const EMPTY: Self = Self { offset: 0, len: 0 };

    #[inline]
    #[must_use]
    pub fn slice<'a>(self, slab: &'a [u8]) -> Option<&'a [u8]> {
        let off = usize::try_from(self.offset).ok()?;
        let len = usize::try_from(self.len).ok()?;
        let end = off.checked_add(len)?;
        slab.get(off..end)
    }
}

/// Packed metadata stored per page in [`SharedCodeRegistry`]'s SoA slab.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct PageMeta {
    pub context: CodeRecordContext,
    pub payload: SlabSpan,
    pub mono_args: SlabSpan,
    pub target_chip: SlabSpan,
    pub app_ref_count: u32,
    pub slot_epoch: u32,
}

/// Immutable reference to one content-addressed `CodeRecord` inside an [`AppManifest`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CodeRecordRef {
    /// Derived from the verified producer tag.
    pub kind: ExtentKind,
    /// Content-addressed key for the complete compilation identity.
    pub record_hash: CodeRecordHash,
    /// Expected `BLAKE3` digest of the compiled page bytes.
    pub payload_digest: ExtentId,
    /// Function definition identity.
    pub def_hash: DefHash,
    /// Exact byte length of the compiled page.
    pub byte_len: u32,
}

/// Unverified input descriptor passed to [`SharedCodeRegistry::install_app`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CodeRecordInput<'a> {
    pub identity: CodeRecordIdentity<'a>,
    pub expected_payload_digest: ExtentId,
    pub payload: &'a [u8],
}

impl CodeRecordInput<'_> {
    fn validate_lengths(&self) -> Result<u32, ProfileError> {
        validate_target_str(self.identity.target_chip, ProfileError::InvalidTargetChip)?;
        let mono_len = self.identity.mono_args.len();
        if mono_len > MAX_MONO_ARGS_LEN {
            return Err(ProfileError::MonoArgsTooLarge { len: mono_len });
        }
        let len = self.payload.len();
        if len == 0 {
            return Err(ProfileError::EmptyCodeRecord);
        }
        if len > MAX_CODE_RECORD_BYTES {
            return Err(ProfileError::PayloadTooLarge { len });
        }
        u32::try_from(len).map_err(|cause| ProfileError::RecordInteger { field: "payload length", cause })
    }
}

/// Read-only proof handle returned exclusively by [`SharedCodeRegistry`] for a page whose
/// `BLAKE3` digest and key identity were verified at install/load time (Rule 74: verify-once,
/// never re-hash on launch).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedCodePage<'a> {
    page_id: SharedPageId,
    record_hash: CodeRecordHash,
    payload_digest: ExtentId,
    identity: CodeRecordIdentity<'a>,
    bytes: &'a [u8],
    app_ref_count: u32,
}

impl<'a> VerifiedCodePage<'a> {
    #[inline]
    #[must_use]
    pub const fn page_id(&self) -> SharedPageId {
        self.page_id
    }

    #[inline]
    #[must_use]
    pub const fn record_hash(&self) -> CodeRecordHash {
        self.record_hash
    }

    #[inline]
    #[must_use]
    pub const fn payload_digest(&self) -> ExtentId {
        self.payload_digest
    }

    #[inline]
    #[must_use]
    pub const fn identity(&self) -> CodeRecordIdentity<'a> {
        self.identity
    }

    #[inline]
    #[must_use]
    pub const fn bytes(&self) -> &'a [u8] {
        self.bytes
    }

    #[inline]
    #[must_use]
    pub const fn app_ref_count(&self) -> u32 {
        self.app_ref_count
    }
}

/// Immutable manifest of an installed application referencing deduplicated `CodeRecord`s.
#[blaze::linear]
pub struct AppManifest<'id> {
    _brand: Brand<'id>,
    app_name: String,
    pub root_hash: AppHash,
    target_triple: String,
    code_records: CompactVec<CodeRecordRef>,
}

/// Zero-allocation borrowed view of an [`AppManifest`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AppManifestView<'a> {
    pub app_name: &'a str,
    pub root_hash: AppHash,
    pub target_triple: &'a str,
    pub code_records: &'a [CodeRecordRef],
}

impl<'id> AppManifest<'id> {
    /// Returns a read-only borrowed view of this manifest.
    #[inline]
    #[must_use]
    pub fn view(&self) -> AppManifestView<'_> {
        AppManifestView {
            app_name: self.app_name.as_str(),
            root_hash: self.root_hash,
            target_triple: self.target_triple.as_str(),
            code_records: self.code_records.as_slice(),
        }
    }

    /// Frees all backing buffers back to `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.drop_with(Erased::new(alloc.alloc()).handle());
    }
}

impl DropWith<Alloc<'_>> for AppManifest<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.code_records.drop_with(alloc);
        self.target_triple.drop_with(alloc);
        self.app_name.drop_with(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for AppManifest<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

/// Exact cross-app deduplication metrics computed over live pages and installed apps.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct DedupStats {
    /// Sum of `byte_len` across every `CodeRecordRef` in every installed app (as if monolithic).
    pub logical_bytes: u64,
    /// Sum of `byte_len` across every distinct live `CodeRecord` stored physically once.
    pub physical_bytes: u64,
    /// Exact bytes saved by cross-app function-level sharing (`sum_{refs>=2} byte_len * (refs - 1)`).
    pub shared_bytes_saved: u64,
    /// Count of distinct live `CodeRecord`s referenced by 2 or more installed apps.
    pub shared_records_count: u64,
    /// Fixed-point deduplication ratio `floor(logical_bytes * 1000 / physical_bytes)` (`1000` = 1.000x).
    pub dedup_ratio_x1000: u64,
}

/// Exhaustive, lossless errors for every failure mode in `blaze-profile`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProfileError {
    AllocFailed(AllocFailure),
    NameBitOverflow(core::num::TryFromIntError),
    RecordInteger { field: &'static str, cause: core::num::TryFromIntError },
    InvalidName,
    InvalidTargetTriple,
    InvalidTargetChip,
    EmptyManifest,
    EmptyCodeRecord,
    PayloadTooLarge { len: usize },
    MonoArgsTooLarge { len: usize },
    DuplicateRecordInManifest { record_hash: CodeRecordHash },
    CorruptCodeRecord {
        record_hash: CodeRecordHash,
        expected: ExtentId,
        actual: ExtentId,
    },
    ConflictingCodeRecord {
        record_hash: CodeRecordHash,
        existing_digest: ExtentId,
        incoming_digest: ExtentId,
        existing_def: DefHash,
        incoming_def: DefHash,
        existing_len: u32,
        incoming_len: u32,
    },
    PageTableOverflow,
    SlabOverflow,
    AppNotFound { app_hash: AppHash },
    GenerationNotFound { id: GenerationId },
    NoActiveGeneration,
    NoParentGeneration { id: GenerationId },
    GenerationIdOverflow,
    PathTraversal,
    InvalidPath,
    CannotReclaimLiveRecord { record_hash: CodeRecordHash },
    CannotReclaimLiveApp { app_hash: AppHash },
    CannotReclaimLiveGeneration { id: GenerationId },
    WireManifest(ManifestError),
    WireWrongRole,
    WireTruncated,
    WireTrailingBytes { remaining: usize },
    WireLimitExceeded,
    WireInteger { field: &'static str, cause: core::num::TryFromIntError },
    WireInvalidUtf8 { at: usize, cause: core::str::Utf8Error },
    WireInvalidBool { byte: u8 },
    WireRecordHashMismatch { expected: CodeRecordHash, actual: CodeRecordHash },
    WireManifestHashMismatch { expected: AppHash, actual: AppHash },
    WireGenerationHashMismatch { expected: GenerationHash, actual: GenerationHash },
    WireMissingReferencedRecord { record_hash: CodeRecordHash },
    WireRecordMetadataMismatch { record_hash: CodeRecordHash },
    WireDuplicatePage { record_hash: CodeRecordHash },
    WireDuplicateApp { app_hash: AppHash },
    WireDuplicateGeneration { id: GenerationId },
    WireNonMonotonicGeneration { prev: GenerationId, next: GenerationId },
    WireInvalidParent { id: GenerationId, parent: GenerationId },
    WireMissingActiveGeneration,
    WireUnsortedPages,
    WireUnsortedApps,
    WireUnsortedBindings,
    WireUnsortedDirectoryPins,
    WireOrphanPage { record_hash: CodeRecordHash },
}

impl From<AllocFailure> for ProfileError {
    #[inline]
    fn from(cause: AllocFailure) -> Self {
        Self::AllocFailed(cause)
    }
}

impl<T: Copy> From<Refused<T>> for ProfileError {
    #[inline]
    fn from(refused: Refused<T>) -> Self {
        Self::AllocFailed(refused.why)
    }
}

/// Validates a tool/command/app identifier: non-empty, bounded, no separators, no traversal,
/// no control or whitespace characters.
pub(crate) fn validate_identifier(name: &str) -> Result<(), ProfileError> {
    if name.is_empty() || name.len() > MAX_NAME_LEN || name == "." || name == ".." {
        return Err(ProfileError::InvalidName);
    }
    for &b in name.as_bytes() {
        if b == b'/' || b == b'\\' || b == b'\0' || b <= 0x20 || b == 0x7f {
            return Err(ProfileError::InvalidName);
        }
    }
    Ok(())
}

/// Validates a target triple or chip string: non-empty, bounded, no path separators or control chars.
pub(crate) fn validate_target_str(text: &str, err: ProfileError) -> Result<(), ProfileError> {
    if text.is_empty() || text.len() > MAX_NAME_LEN {
        return Err(err);
    }
    for &b in text.as_bytes() {
        if b == b'/' || b == b'\\' || b == b'\0' || b <= 0x20 || b == 0x7f {
            return Err(err);
        }
    }
    Ok(())
}

/// Pre-allocated, verified page-reclaim & compaction transaction produced by
/// [`SharedCodeRegistry::prepare_page_reclaim`] and committed infallibly via
/// [`SharedCodeRegistry::commit_page_reclaim`].
#[blaze::linear]
pub(crate) struct PreparedPageReclaim<'id> {
    _brand: Brand<'id>,
    dead_slots: CompactVec<(SharedPageId, CodeRecordHash)>,
    new_payload_slab: CompactVec<u8>,
    new_key_slab: CompactVec<u8>,
    new_offsets: CompactVec<(usize, u32, u32, u32)>,
    reclaimed_bytes: u64,
}

impl DropWith<Alloc<'_>> for PreparedPageReclaim<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.new_offsets.drop_with(alloc);
        self.new_key_slab.drop_with(alloc);
        self.new_payload_slab.drop_with(alloc);
        self.dead_slots.drop_with(alloc);
    }
}

/// Single-slab SoA row for each `CodeRecord` page in [`SharedCodeRegistry`]:
/// `(record_hash, payload_digest, def_hash, PageMeta)`.
pub type PageColumns = (CodeRecordHash, ExtentId, DefHash, PageMeta);

/// Universal cross-app content-addressed `CodeRecord` registry and manifest store.
///
/// Deduplicates identical compiled function pages across every installed app on the machine,
/// maps each unique page to a stable read-only [`SharedPageId`], verifies every payload and key
/// identity against `BLAKE3` once on install/decode, reuses reclaimed slots across GC cycles,
/// and compacts dead bytes atomically during GC.
#[blaze::linear]
pub struct SharedCodeRegistry<'id> {
    pages: Soa<PageColumns>,
    live: UnmanagedBitCol<'id>,
    free_slots: CompactVec<SharedPageId>,
    payload_slab: CompactVec<u8>,
    key_slab: CompactVec<u8>,
    by_hash: UnmanagedMap<'id, CodeRecordHash, SharedPageId, BuildKeyHasher>,
    apps: CompactVec<AppManifest<'id>>,
    app_index: UnmanagedMap<'id, AppHash, usize, BuildKeyHasher>,
    install_verifications: u64,
    dedup_hits: u64,
}

impl<'id> SharedCodeRegistry<'id> {
    /// Creates an empty registry with zero allocations.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self {
            pages: Soa::new(),
            live: UnmanagedBitCol::new(),
            free_slots: CompactVec::new(),
            payload_slab: CompactVec::new(),
            key_slab: CompactVec::new(),
            by_hash: UnmanagedMap::with_hasher(BuildKeyHasher::new()),
            apps: CompactVec::new(),
            app_index: UnmanagedMap::with_hasher(BuildKeyHasher::new()),
            install_verifications: 0,
            dedup_hits: 0,
        }
    }

    /// Number of installed [`AppManifest`]s currently in the registry.
    #[inline]
    #[must_use]
    pub fn app_count(&self) -> usize {
        self.apps.len()
    }

    /// Total number of page slots allocated (live + reusable free slots).
    #[inline]
    #[must_use]
    pub fn page_slot_count(&self) -> usize {
        self.pages.len()
    }

    /// Number of currently live, deduplicated `CodeRecord` pages.
    #[inline]
    #[must_use]
    pub fn live_page_count(&self) -> usize {
        self.by_hash.len()
    }

    /// Exact physical byte length of the live compacted `CodeRecord` payload slab.
    #[inline]
    #[must_use]
    pub fn physical_slab_bytes(&self) -> usize {
        self.payload_slab.len()
    }

    /// Total number of BLAKE3 payload verifications executed on install/decode.
    ///
    /// Reading a page via [`Self::read_verified_page`] or [`Self::read_verified_page_by_hash`]
    /// NEVER increments this counter (Rule 74: verify-once).
    #[inline]
    #[must_use]
    pub const fn install_verifications(&self) -> u64 {
        self.install_verifications
    }

    /// Total number of cross-app `CodeRecord` deduplication hits observed during installs.
    #[inline]
    #[must_use]
    pub const fn dedup_hits(&self) -> u64 {
        self.dedup_hits
    }

    /// Returns `true` if `app_hash` is currently installed in the registry.
    #[inline]
    #[must_use]
    pub fn contains_app(&self, app_hash: &AppHash) -> bool {
        self.app_index.contains_key(app_hash)
    }

    /// Returns the immutable [`AppManifestView`] for `app_hash`, if installed.
    #[inline]
    #[must_use]
    pub fn resolve_app(&self, app_hash: &AppHash) -> Option<AppManifestView<'_>> {
        let &idx = self.app_index.get(app_hash)?;
        self.apps.as_slice().get(idx).map(AppManifest::view)
    }

    /// Slice of all currently installed [`AppManifest`]s.
    #[inline]
    #[must_use]
    pub fn installed_apps(&self) -> &[AppManifest<'id>] {
        self.apps.as_slice()
    }

    /// O(1) lookup from [`CodeRecordHash`] to its shared read-only [`SharedPageId`].
    #[inline]
    #[must_use]
    pub fn lookup_page(&self, record_hash: &CodeRecordHash) -> Option<SharedPageId> {
        self.by_hash.get(record_hash).copied()
    }

    /// O(1) zero-hash read of a verified live `CodeRecord` page by [`SharedPageId`].
    ///
    /// Returns `None` if the page was reclaimed or if `page_id` carries a stale epoch from a
    /// previously recycled slot.
    #[inline]
    #[must_use]
    pub fn read_verified_page(&self, page_id: SharedPageId) -> Option<VerifiedCodePage<'_>> {
        let idx = page_id.index();
        if !self.live.get(idx).unwrap_or(false) {
            return None;
        }
        let meta = *self.pages.column::<3>().get(idx)?;
        if meta.slot_epoch != page_id.epoch() {
            return None;
        }
        let record_hash = *self.pages.column::<0>().get(idx)?;
        let payload_digest = *self.pages.column::<1>().get(idx)?;
        let def_hash = *self.pages.column::<2>().get(idx)?;
        let bytes = meta.payload.slice(self.payload_slab.as_slice())?;
        let mono_args = meta.mono_args.slice(self.key_slab.as_slice())?;
        let chip_bytes = meta.target_chip.slice(self.key_slab.as_slice())?;
        let target_chip = core::str::from_utf8(chip_bytes).ok()?;
        Some(VerifiedCodePage {
            page_id,
            record_hash,
            payload_digest,
            identity: CodeRecordIdentity { def_hash, mono_args, target_chip, context: meta.context },
            bytes,
            app_ref_count: meta.app_ref_count,
        })
    }

    /// O(1) zero-hash lookup and read of a verified live `CodeRecord` page by hash.
    #[inline]
    #[must_use]
    pub fn read_verified_page_by_hash(
        &self,
        record_hash: &CodeRecordHash,
    ) -> Option<VerifiedCodePage<'_>> {
        let page_id = self.lookup_page(record_hash)?;
        self.read_verified_page(page_id)
    }

    /// Computes exact cross-app deduplication statistics in a single allocation-free SoA scan.
    #[must_use]
    pub fn dedup_stats(&self) -> DedupStats {
        let metas = self.pages.column::<3>();
        let mut logical_bytes = 0u64;
        let mut physical_bytes = 0u64;
        let mut shared_bytes_saved = 0u64;
        let mut shared_records_count = 0u64;

        for meta in self.live.iter_ones().filter_map(|idx| metas.get(idx)) {
            let len = u64::from(meta.payload.len);
            let refs = u64::from(meta.app_ref_count);
            physical_bytes = physical_bytes.saturating_add(len);
            logical_bytes = logical_bytes.saturating_add(len.saturating_mul(refs));
            if refs >= 2 {
                shared_records_count = shared_records_count.saturating_add(1);
                shared_bytes_saved =
                    shared_bytes_saved.saturating_add(len.saturating_mul(refs - 1));
            }
        }

        let dedup_ratio_x1000 = if physical_bytes == 0 {
            1000
        } else {
            let scaled =
                u128::from(logical_bytes).saturating_mul(1000) / u128::from(physical_bytes);
            u64::try_from(scaled).unwrap_or(u64::MAX)
        };

        DedupStats {
            logical_bytes,
            physical_bytes,
            shared_bytes_saved,
            shared_records_count,
            dedup_ratio_x1000,
        }
    }

    /// Installs an application manifest and deduplicates its verified `CodeRecord`s across all
    /// installed apps.
    ///
    /// Logical state is atomic on error: any validation error, corrupted payload digest,
    /// conflicting record metadata/payload, or allocation failure leaves logical registry state
    /// completely unchanged.
    pub fn install_app<A: Allocator>(
        &mut self,
        brand: &BrandedAlloc<'id, A>,
        app_name: &str,
        target_triple: &str,
        records: &[CodeRecordInput<'_>],
    ) -> Result<AppHash, ProfileError> {
        let erased = Erased::new(brand.alloc());
        with alloc = erased.handle() {
            self.install(brand, app_name, target_triple, records)
        }
    }

    fn install<A: Allocator>(
        &mut self,
        brand: &BrandedAlloc<'id, A>,
        app_name: &str,
        target_triple: &str,
        records: &[CodeRecordInput<'_>],
    ) -> Result<AppHash, ProfileError> using alloc: Alloc<'_> {
        validate_identifier(app_name)?;
        validate_target_str(target_triple, ProfileError::InvalidTargetTriple)?;
        if records.is_empty() {
            return Err(ProfileError::EmptyManifest);
        }
        if records.len() > crate::wire::MAX_WIRE_REFS_PER_APP {
            return Err(ProfileError::WireLimitExceeded);
        }

        // Phase 1: Pure validation & verify-once BLAKE3 digest checking (zero logical mutation).
        let mut refs = LinearGuard::new(
            CompactVec::try_with_capacity(records.len())?,
            |v| v.drop_with(alloc),
        );
        let mut seen = LinearGuard::new(
            UnmanagedMap::try_with_capacity_and_hasher_in(
                brand,
                records.len(),
                BuildKeyHasher::new(),
            )?,
            |m| m.free(brand),
        );

        let mut new_page_count = 0usize;
        let mut new_payload_bytes = 0usize;
        let mut new_key_bytes = 0usize;
        let mut batch_dedup_hits = 0u64;

        for input in records {
            let identity = input.identity;
            let byte_len = input.validate_lengths()?;
            let record_hash = compute_code_record_hash(identity);
            if seen.contains_key(&record_hash) {
                return Err(ProfileError::DuplicateRecordInManifest { record_hash });
            }
            seen.try_insert(brand, record_hash, ())?;

            // Verify-once cryptographic integrity check.
            let actual_digest = record_payload_digest(identity.target_chip, input.payload);
            self.install_verifications = self.install_verifications.saturating_add(1);
            if actual_digest != input.expected_payload_digest {
                return Err(ProfileError::CorruptCodeRecord {
                    record_hash,
                    expected: input.expected_payload_digest,
                    actual: actual_digest,
                });
            }

            if let Some(existing_id) = self.by_hash.get(&record_hash).copied() {
                let page = self.read_verified_page(existing_id).ok_or(ProfileError::SlabOverflow)?;
                let existing_digest = page.payload_digest();
                let existing_len = u32::try_from(page.bytes().len())
                    .map_err(|cause| ProfileError::RecordInteger { field: "existing payload length", cause })?;
                if existing_digest != actual_digest
                    || page.identity() != identity
                    || existing_len != byte_len
                {
                    return Err(ProfileError::ConflictingCodeRecord {
                        record_hash,
                        existing_digest,
                        incoming_digest: actual_digest,
                        existing_def: page.identity().def_hash,
                        incoming_def: identity.def_hash,
                        existing_len,
                        incoming_len: byte_len,
                    });
                }
                batch_dedup_hits = batch_dedup_hits.saturating_add(1);
            } else {
                new_page_count = new_page_count
                    .checked_add(1)
                    .ok_or(ProfileError::PageTableOverflow)?;
                new_payload_bytes = new_payload_bytes
                    .checked_add(input.payload.len())
                    .ok_or(ProfileError::SlabOverflow)?;
                new_key_bytes = new_key_bytes
                    .checked_add(identity.mono_args.len())
                    .and_then(|v| v.checked_add(identity.target_chip.len()))
                    .ok_or(ProfileError::SlabOverflow)?;
            }

            refs.try_push(
                CodeRecordRef {
                    kind: payload_kind(identity.target_chip),
                    record_hash,
                    payload_digest: actual_digest,
                    def_hash: identity.def_hash,
                    byte_len,
                },
            )?;
        }

        let root_hash = compute_app_hash(app_name, target_triple, refs.as_slice());
        if self.app_index.contains_key(&root_hash) {
            return Ok(root_hash);
        }

        // Phase 2: Pre-check u32 bounds & pre-allocate rollback/manifest buffers before touching `self`.
        let reuse_count = new_page_count.min(self.free_slots.len());
        let append_count = new_page_count - reuse_count;
        let final_pages = self
            .pages
            .len()
            .checked_add(append_count)
            .ok_or(ProfileError::PageTableOverflow)?;
        if u32::try_from(final_pages).is_err() {
            return Err(ProfileError::PageTableOverflow);
        }
        let final_slab = self
            .payload_slab
            .len()
            .checked_add(new_payload_bytes)
            .ok_or(ProfileError::SlabOverflow)?;
        if u32::try_from(final_slab).is_err() {
            return Err(ProfileError::SlabOverflow);
        }
        let final_key_slab = self
            .key_slab
            .len()
            .checked_add(new_key_bytes)
            .ok_or(ProfileError::SlabOverflow)?;
        if u32::try_from(final_key_slab).is_err() {
            return Err(ProfileError::SlabOverflow);
        }

        let manifest_name = LinearGuard::new(
            String::try_from_str(app_name)?,
            |s| s.drop_with(alloc),
        );
        let manifest_triple = LinearGuard::new(
            String::try_from_str(target_triple)?,
            |s| s.drop_with(alloc),
        );
        let mut incremented_existing = LinearGuard::new(
            CompactVec::try_with_capacity(records.len())?,
            |v| v.drop_with(alloc),
        );
        let mut reused_slots = LinearGuard::new(
            CompactVec::try_with_capacity(reuse_count)?,
            |v| v.drop_with(alloc),
        );

        self.pages.try_reserve(append_count)?;
        self.payload_slab.try_reserve(new_payload_bytes)?;
        self.key_slab.try_reserve(new_key_bytes)?;
        self.by_hash.try_reserve(brand, new_page_count)?;
        self.apps.try_reserve(1)?;
        self.app_index.try_reserve(brand, 1)?;

        // Phase 3: Commit with complete rollback on any unexpected allocation refusal.
        let prev_pages_len = self.pages.len();
        let prev_slab_len = self.payload_slab.len();
        let prev_key_slab_len = self.key_slab.len();

        for (input, rec_ref) in records.iter().zip(refs.as_slice()) {
            let identity = input.identity;
            if let Some(existing_id) = self.by_hash.get(&rec_ref.record_hash).copied() {
                // One reserved slot per input. Record the undo before changing the count.
                let Some(meta) = self.pages.column_mut::<3>().get_mut(existing_id.index()) else {
                    self.rollback_partial_install(
                        prev_pages_len,
                        prev_slab_len,
                        prev_key_slab_len,
                        incremented_existing.as_slice(),
                        reused_slots.as_slice(),
                    );
                    return Err(ProfileError::SlabOverflow);
                };
                incremented_existing.push(existing_id);
                meta.app_ref_count = meta.app_ref_count.saturating_add(1);
            } else {
                let payload_off = match u32::try_from(self.payload_slab.len()) {
                    Ok(v) => v,
                    Err(_) => {
                        self.rollback_partial_install(
                            prev_pages_len,
                            prev_slab_len,
                            prev_key_slab_len,
                            incremented_existing.as_slice(),
                            reused_slots.as_slice(),
                        );
                        return Err(ProfileError::SlabOverflow);
                    }
                };
                let mono_off = match u32::try_from(self.key_slab.len()) {
                    Ok(v) => v,
                    Err(_) => {
                        self.rollback_partial_install(
                            prev_pages_len,
                            prev_slab_len,
                            prev_key_slab_len,
                            incremented_existing.as_slice(),
                            reused_slots.as_slice(),
                        );
                        return Err(ProfileError::SlabOverflow);
                    }
                };
                let mono_len = match u32::try_from(identity.mono_args.len()) {
                    Ok(v) => v,
                    Err(_) => {
                        self.rollback_partial_install(
                            prev_pages_len,
                            prev_slab_len,
                            prev_key_slab_len,
                            incremented_existing.as_slice(),
                            reused_slots.as_slice(),
                        );
                        return Err(ProfileError::MonoArgsTooLarge { len: identity.mono_args.len() });
                    }
                };
                let chip_len = match u32::try_from(identity.target_chip.len()) {
                    Ok(v) => v,
                    Err(_) => {
                        self.rollback_partial_install(
                            prev_pages_len,
                            prev_slab_len,
                            prev_key_slab_len,
                            incremented_existing.as_slice(),
                            reused_slots.as_slice(),
                        );
                        return Err(ProfileError::InvalidTargetChip);
                    }
                };

                if let Err(cause) = self.payload_slab.try_extend_from_slice(input.payload)
                    .and_then(|()| self.key_slab.try_extend_from_slice(identity.mono_args))
                {
                    self.rollback_partial_install(
                        prev_pages_len,
                        prev_slab_len,
                        prev_key_slab_len,
                        incremented_existing.as_slice(),
                        reused_slots.as_slice(),
                    );
                    return Err(ProfileError::AllocFailed(cause));
                }
                let chip_off = match u32::try_from(self.key_slab.len()) {
                    Ok(v) => v,
                    Err(_) => {
                        self.rollback_partial_install(
                            prev_pages_len,
                            prev_slab_len,
                            prev_key_slab_len,
                            incremented_existing.as_slice(),
                            reused_slots.as_slice(),
                        );
                        return Err(ProfileError::SlabOverflow);
                    }
                };
                if let Err(cause) = self.key_slab.try_extend_from_slice(identity.target_chip.as_bytes()) {
                    self.rollback_partial_install(
                        prev_pages_len,
                        prev_slab_len,
                        prev_key_slab_len,
                        incremented_existing.as_slice(),
                        reused_slots.as_slice(),
                    );
                    return Err(ProfileError::AllocFailed(cause));
                }

                let make_row = |slot_epoch| -> PageColumns {
                    let meta = PageMeta {
                        context: identity.context,
                        payload: SlabSpan { offset: payload_off, len: rec_ref.byte_len },
                        mono_args: SlabSpan { offset: mono_off, len: mono_len },
                        target_chip: SlabSpan { offset: chip_off, len: chip_len },
                        app_ref_count: 1,
                        slot_epoch,
                    };
                    (rec_ref.record_hash, rec_ref.payload_digest, rec_ref.def_hash, meta)
                };
                if let Some(slot_id) = self.free_slots.pop() {
                    let idx = slot_id.index();
                    if let Err(refused) = self.by_hash.try_insert(brand, rec_ref.record_hash, slot_id) {
                        self.free_slots.push(slot_id);
                        self.rollback_partial_install(
                            prev_pages_len,
                            prev_slab_len,
                            prev_key_slab_len,
                            incremented_existing.as_slice(),
                            reused_slots.as_slice(),
                        );
                        return Err(ProfileError::AllocFailed(refused.why));
                    }
                    self.pages.set(idx, make_row(slot_id.epoch()));
                    self.live.set(idx, true);
                    reused_slots.push(slot_id);
                } else {
                    let raw_id = match u32::try_from(self.pages.len()) {
                        Ok(v) => v,
                        Err(_) => {
                            self.rollback_partial_install(
                                prev_pages_len,
                                prev_slab_len,
                                prev_key_slab_len,
                                incremented_existing.as_slice(),
                                reused_slots.as_slice(),
                            );
                            return Err(ProfileError::PageTableOverflow);
                        }
                    };
                    let page_id = SharedPageId::new(raw_id, 1);
                    if let Err(cause) = self.pages.try_push(make_row(page_id.epoch())).map_err(|e| e.why)
                        .and_then(|()| self.live.try_push(brand, true))
                        .and_then(|()| self.by_hash.try_insert(brand, rec_ref.record_hash, page_id).map_err(|e| e.why))
                    {
                        self.rollback_partial_install(
                            prev_pages_len,
                            prev_slab_len,
                            prev_key_slab_len,
                            incremented_existing.as_slice(),
                            reused_slots.as_slice(),
                        );
                        return Err(ProfileError::AllocFailed(cause));
                    }
                }
            }
        }

        let manifest = AppManifest {
            _brand: brand.brand(),
            app_name: LinearGuard::dismiss(manifest_name),
            root_hash,
            target_triple: LinearGuard::dismiss(manifest_triple),
            code_records: LinearGuard::dismiss(refs),
        };

        let app_slot = self.apps.len();
        if let Err(refused) = self.apps.try_push(manifest) {
            refused.value.drop_with(alloc);
            self.rollback_partial_install(
                prev_pages_len,
                prev_slab_len,
                prev_key_slab_len,
                incremented_existing.as_slice(),
                reused_slots.as_slice(),
            );
            return Err(ProfileError::AllocFailed(refused.why));
        }
        if let Err(refused) = self.app_index.try_insert(brand, root_hash, app_slot) {
            if let Some(m) = self.apps.pop() {
                m.drop_with(alloc);
            }
            self.rollback_partial_install(
                prev_pages_len,
                prev_slab_len,
                prev_key_slab_len,
                incremented_existing.as_slice(),
                reused_slots.as_slice(),
            );
            return Err(ProfileError::AllocFailed(refused.why));
        }

        self.dedup_hits = self.dedup_hits.saturating_add(batch_dedup_hits);
        Ok(root_hash)
    }

    fn rollback_partial_install(
        &mut self,
        prev_pages_len: usize,
        prev_slab_len: usize,
        prev_key_slab_len: usize,
        incremented_existing: &[SharedPageId],
        reused_slots: &[SharedPageId],
    ) using alloc: Alloc<'_> {
        for &id in incremented_existing {
            let idx = id.index();
            if let Some(meta) = self.pages.column_mut::<3>().get_mut(idx) {
                meta.app_ref_count = meta.app_ref_count.saturating_sub(1);
            }
        }
        // Undo pops in reverse so the next install sees the original free-list order.
        for &slot_id in reused_slots.iter().rev() {
            let idx = slot_id.index();
            if let Some(h) = self.pages.column::<0>().get(idx) {
                let _ = self.by_hash.remove(h);
            }
            self.live.set(idx, false);
            if let Some(meta) = self.pages.column_mut::<3>().get_mut(idx) {
                *meta = PageMeta::default();
            }
            // `free_slots` previously held `slot_id`, so capacity is already sufficient.
            self.free_slots.push(slot_id);
        }
        let hashes = self.pages.column::<0>();
        for hash in hashes.iter().skip(prev_pages_len) {
            let _ = self.by_hash.remove(hash);
        }
        self.pages.truncate(prev_pages_len);
        self.live.truncate(prev_pages_len);
        self.payload_slab.truncate(prev_slab_len);
        self.key_slab.truncate(prev_key_slab_len);
    }

    /// Inserts a single verified `CodeRecord` page during wire decoding, verifying BOTH
    /// `compute_code_record_hash(identity) == record_hash` AND
    /// `record_payload_digest(identity.target_chip, payload) == expected_payload_digest`.
    pub(crate) fn insert_verified_wire_page<A: Allocator>(
        &mut self,
        brand: &BrandedAlloc<'id, A>,
        record_hash: CodeRecordHash,
        expected_payload_digest: ExtentId,
        identity: CodeRecordIdentity<'_>,
        payload: &[u8],
    ) -> Result<SharedPageId, ProfileError> using alloc: Alloc<'_> {
        let CodeRecordIdentity { def_hash, mono_args, target_chip, context } = identity;
        let byte_len = CodeRecordInput { identity, expected_payload_digest, payload }
            .validate_lengths()?;
        let mono_len = u32::try_from(mono_args.len())
            .map_err(|cause| ProfileError::RecordInteger { field: "mono argument length", cause })?;
        let chip_len = u32::try_from(target_chip.len())
            .map_err(|cause| ProfileError::RecordInteger { field: "target chip length", cause })?;

        // Recompute key identity BEFORE inserting into hash table (prevents forged keys & hash flooding).
        let actual_record_hash = compute_code_record_hash(identity);
        if actual_record_hash != record_hash {
            return Err(ProfileError::WireRecordHashMismatch {
                expected: record_hash,
                actual: actual_record_hash,
            });
        }
        if self.by_hash.contains_key(&record_hash) {
            return Err(ProfileError::WireDuplicatePage { record_hash });
        }

        let actual_digest = record_payload_digest(target_chip, payload);
        self.install_verifications = self.install_verifications.saturating_add(1);
        if actual_digest != expected_payload_digest {
            return Err(ProfileError::CorruptCodeRecord {
                record_hash,
                expected: expected_payload_digest,
                actual: actual_digest,
            });
        }

        let raw_id = u32::try_from(self.pages.len()).map_err(|cause| ProfileError::RecordInteger { field: "page index", cause })?;
        let payload_off =
            u32::try_from(self.payload_slab.len()).map_err(|cause| ProfileError::RecordInteger { field: "payload offset", cause })?;
        let mono_off = u32::try_from(self.key_slab.len()).map_err(|cause| ProfileError::RecordInteger { field: "argument offset", cause })?;
        let final_slab = self
            .payload_slab
            .len()
            .checked_add(payload.len())
            .ok_or(ProfileError::SlabOverflow)?;
        if u32::try_from(final_slab).is_err() {
            return Err(ProfileError::SlabOverflow);
        }
        let final_key_slab = self
            .key_slab
            .len()
            .checked_add(mono_args.len())
            .and_then(|v| v.checked_add(target_chip.len()))
            .ok_or(ProfileError::SlabOverflow)?;
        if u32::try_from(final_key_slab).is_err() {
            return Err(ProfileError::SlabOverflow);
        }

        self.pages.try_reserve(1)?;
        self.payload_slab.try_reserve(payload.len())?;
        self.key_slab
            .try_reserve(mono_args.len() + target_chip.len())?;
        self.by_hash.try_reserve(brand, 1)?;

        let prev_pages = self.pages.len();
        let prev_slab = self.payload_slab.len();
        let prev_key = self.key_slab.len();
        let page_id = SharedPageId::new(raw_id, 1);
        let chip_off = u32::try_from(self.key_slab.len() + mono_args.len())
            .map_err(|cause| ProfileError::RecordInteger { field: "chip offset", cause })?;
        let meta = PageMeta {
            context,
            payload: SlabSpan { offset: payload_off, len: byte_len },
            mono_args: SlabSpan { offset: mono_off, len: mono_len },
            target_chip: SlabSpan { offset: chip_off, len: chip_len },
            app_ref_count: 0,
            slot_epoch: 1,
        };
        let row: PageColumns = (record_hash, actual_digest, def_hash, meta);

        if let Err(cause) = self.payload_slab.try_extend_from_slice(payload)
            .and_then(|()| self.key_slab.try_extend_from_slice(mono_args))
            .and_then(|()| self.key_slab.try_extend_from_slice(target_chip.as_bytes()))
            .and_then(|()| self.pages.try_push(row).map_err(|e| e.why))
            .and_then(|()| self.live.try_push(brand, true))
            .and_then(|()| self.by_hash.try_insert(brand, record_hash, page_id).map_err(|e| e.why))
        {
            let _ = self.by_hash.remove(&record_hash);
            self.pages.truncate(prev_pages);
            self.live.truncate(prev_pages);
            self.payload_slab.truncate(prev_slab);
            self.key_slab.truncate(prev_key);
            return Err(ProfileError::AllocFailed(cause));
        }

        Ok(page_id)
    }

    /// Inserts a verified [`AppManifest`] during wire decoding, checking its `root_hash` and
    /// verifying every referenced `CodeRecord` page exists with identical metadata.
    pub(crate) fn insert_verified_wire_manifest<A: Allocator>(
        &mut self,
        brand: &BrandedAlloc<'id, A>,
        expected_root_hash: AppHash,
        app_name: &str,
        target_triple: &str,
        records: CompactVec<CodeRecordRef>,
    ) -> Result<(), ProfileError> using alloc: Alloc<'_> {
        let records = LinearGuard::new(records, |v| v.drop_with(alloc));
        validate_identifier(app_name)?;
        validate_target_str(target_triple, ProfileError::InvalidTargetTriple)?;
        if records.is_empty() {
            return Err(ProfileError::EmptyManifest);
        }

        let actual_root = compute_app_hash(app_name, target_triple, records.as_slice());
        if actual_root != expected_root_hash {
            return Err(ProfileError::WireManifestHashMismatch {
                expected: expected_root_hash,
                actual: actual_root,
            });
        }
        if self.app_index.contains_key(&actual_root) {
            return Err(ProfileError::WireDuplicateApp { app_hash: actual_root });
        }

        let mut seen = LinearGuard::new(
            UnmanagedMap::try_with_capacity_and_hasher_in(
                brand,
                records.len(),
                BuildKeyHasher::new(),
            )?,
            |m| m.free(brand),
        );
        for rec in records.as_slice() {
            if seen.contains_key(&rec.record_hash) {
                return Err(ProfileError::DuplicateRecordInManifest {
                    record_hash: rec.record_hash,
                });
            }
            seen.try_insert(brand, rec.record_hash, ())?;
            let Some(page_id) = self.by_hash.get(&rec.record_hash).copied() else {
                return Err(ProfileError::WireMissingReferencedRecord {
                    record_hash: rec.record_hash,
                });
            };
            let idx = page_id.index();
            if self.pages.column::<1>().get(idx) != Some(&rec.payload_digest)
                || self.pages.column::<2>().get(idx) != Some(&rec.def_hash)
                || self.pages.column::<3>().get(idx).map(|meta| meta.payload.len) != Some(rec.byte_len)
            {
                return Err(ProfileError::WireRecordMetadataMismatch {
                    record_hash: rec.record_hash,
                });
            }
        }

        let name_str = LinearGuard::new(
            String::try_from_str(app_name)?,
            |s| s.drop_with(alloc),
        );
        let triple_str = LinearGuard::new(
            String::try_from_str(target_triple)?,
            |s| s.drop_with(alloc),
        );

        self.apps.try_reserve(1)?;
        self.app_index.try_reserve(brand, 1)?;

        let manifest = AppManifest {
            _brand: brand.brand(),
            app_name: LinearGuard::dismiss(name_str),
            root_hash: actual_root,
            target_triple: LinearGuard::dismiss(triple_str),
            code_records: LinearGuard::dismiss(records),
        };

        let app_slot = self.apps.len();
        if let Err(refused) = self.apps.try_push(manifest) {
            refused.value.drop_with(alloc);
            return Err(ProfileError::AllocFailed(refused.why));
        }
        if let Err(refused) = self.app_index.try_insert(brand, actual_root, app_slot) {
            if let Some(m) = self.apps.pop() {
                m.drop_with(alloc);
            }
            return Err(ProfileError::AllocFailed(refused.why));
        }

        let app = self.apps.as_slice().get(app_slot).ok_or(ProfileError::WireTruncated)?;
        for rec in app.code_records.as_slice() {
            if let Some(page_id) = self.by_hash.get(&rec.record_hash).copied() {
                let idx = page_id.index();
                let meta = self.pages.column_mut::<3>().get_mut(idx)
                    .ok_or(ProfileError::WireTruncated)?;
                meta.app_ref_count = meta.app_ref_count.saturating_add(1);
            }
        }

        Ok(())
    }

    /// Ensures no live page in a wire-decoded registry has `app_ref_count == 0`.
    pub(crate) fn verify_no_orphan_pages(&self) -> Result<(), ProfileError> {
        let hashes = self.pages.column::<0>();
        let metas = self.pages.column::<3>();
        for idx in self.live.iter_ones() {
            if metas.get(idx).ok_or(ProfileError::WireTruncated)?.app_ref_count == 0 {
                let record_hash = *hashes.get(idx).ok_or(ProfileError::WireTruncated)?;
                return Err(ProfileError::WireOrphanPage { record_hash });
            }
        }
        Ok(())
    }

    /// Returns `(page_id, record_hash, byte_len)` for every live page slot.
    pub(crate) fn live_pages_iter(
        &self,
    ) -> impl Iterator<Item = (SharedPageId, CodeRecordHash, u32)> + '_ {
        let hashes = self.pages.column::<0>();
        let metas = self.pages.column::<3>();
        self.live.iter_ones().filter_map(move |idx| {
            let raw = u32::try_from(idx).ok()?;
            let meta = metas.get(idx)?;
            Some((SharedPageId::new(raw, meta.slot_epoch), *hashes.get(idx)?, meta.payload.len))
        })
    }

    /// Removes dead applications and decrements `app_ref_count` on their referenced `CodeRecord`s.
    pub(crate) fn remove_dead_apps<A: Allocator>(
        &mut self,
        alloc: &BrandedAlloc<'id, A>,
        dead_apps: &[AppHash],
    ) -> u64 {
        let mut removed_count = 0u64;
        for app_hash in dead_apps {
            if let Some(idx) = self.app_index.remove(app_hash) {
                let manifest = LinearGuard::new(self.apps.remove_swap(idx), |m| m.free(alloc));
                if let Some(swapped) = self.apps.as_slice().get(idx) {
                    if let Some(slot_ref) = self.app_index.get_mut(&swapped.root_hash) {
                        *slot_ref = idx;
                    }
                }
                for rec in manifest.code_records.as_slice() {
                    if let Some(page_id) = self.by_hash.get(&rec.record_hash).copied() {
                        let p_idx = page_id.index();
                        if let Some(meta) = self.pages.column_mut::<3>().get_mut(p_idx) {
                            meta.app_ref_count = meta.app_ref_count.saturating_sub(1);
                        }
                    }
                }
                removed_count = removed_count.saturating_add(1);
            }
        }
        removed_count
    }

    /// Phase 1 of atomic GC: computes effective post-`dead_apps` reference counts, verifies every
    /// entry in `dead_records` will have ref-count 0, builds compacted payload & key slabs, and
    /// pre-reserves `free_slots` — performing ZERO logical mutation of `self`.
    pub(crate) fn prepare_page_reclaim<A: Allocator>(
        &mut self,
        brand: &BrandedAlloc<'id, A>,
        dead_apps: &[AppHash],
        dead_records: &[CodeRecordHash],
    ) -> Result<PreparedPageReclaim<'id>, ProfileError> using alloc: Alloc<'_> {
        if dead_records.is_empty() && dead_apps.is_empty() {
            return Ok(PreparedPageReclaim {
                _brand: brand.brand(),
                dead_slots: CompactVec::new(),
                new_payload_slab: CompactVec::new(),
                new_key_slab: CompactVec::new(),
                new_offsets: CompactVec::new(),
                reclaimed_bytes: 0,
            });
        }

        // Count how many references each dead app will drop (deduplicated by AppHash).
        let record_capacity = dead_records.len().min(self.live_page_count());
        let mut seen_dead_apps = LinearGuard::new(
            UnmanagedMap::try_with_capacity_and_hasher_in(
                brand,
                dead_apps.len().min(self.app_count()),
                BuildKeyHasher::new(),
            )?,
            |m| m.free(brand),
        );
        let mut dropped_refs = LinearGuard::new(
            UnmanagedMap::<CodeRecordHash, u32, BuildKeyHasher>::try_with_capacity_and_hasher_in(
                brand,
                record_capacity,
                BuildKeyHasher::new(),
            )?,
            |m| m.free(brand),
        );
        for &app_hash in dead_apps {
            if seen_dead_apps.contains_key(&app_hash) {
                continue;
            }
            seen_dead_apps.try_insert(brand, app_hash, ())?;
            if let Some(manifest) = self.resolve_app(&app_hash) {
                for rec in manifest.code_records {
                    if let Some(cnt) = dropped_refs.get_mut(&rec.record_hash) {
                        *cnt = cnt.saturating_add(1);
                    } else {
                        dropped_refs.try_insert(brand, rec.record_hash, 1u32)?;
                    }
                }
            }
        }

        // Validate & deduplicate dead_records against post-dead_apps reference counts.
        let mut dead_map = LinearGuard::new(
            UnmanagedMap::try_with_capacity_and_hasher_in(
                brand,
                record_capacity,
                BuildKeyHasher::new(),
            )?,
            |m| m.free(brand),
        );
        let mut dead_slots = LinearGuard::new(
            CompactVec::try_with_capacity(record_capacity)?,
            |v| v.drop_with(alloc),
        );
        let mut reclaimed_bytes = 0u64;

        for &rec_hash in dead_records {
            if dead_map.contains_key(&rec_hash) {
                continue;
            }
            if let Some(page_id) = self.by_hash.get(&rec_hash).copied() {
                let idx = page_id.index();
                let meta = self.pages.column::<3>().get(idx).ok_or(ProfileError::SlabOverflow)?;
                let drop_cnt = dropped_refs.get(&rec_hash).copied().unwrap_or(0);
                if meta.app_ref_count != drop_cnt {
                    return Err(ProfileError::CannotReclaimLiveRecord { record_hash: rec_hash });
                }
                dead_map.try_insert(brand, rec_hash, ())?;
                dead_slots.try_push((page_id, rec_hash))?;
                reclaimed_bytes = reclaimed_bytes.saturating_add(u64::from(meta.payload.len));
            }
        }

        // A stale plan may have retained a page because another app shared it.
        // If that app was collected meanwhile, deleting the last owner without
        // its page would produce an image that the wire decoder rejects.
        // Report the smallest offending key regardless of hash-table order.
        let mut invalid: Option<(CodeRecordHash, ProfileError)> = None;
        for (&record_hash, &dropped) in dropped_refs.iter() {
            if !dead_map.contains_key(&record_hash) {
                let meta = self.lookup_page(&record_hash)
                    .and_then(|id| self.pages.column::<3>().get(id.index()));
                let error = match meta {
                    None => ProfileError::WireMissingReferencedRecord { record_hash },
                    Some(page) if page.app_ref_count <= dropped =>
                        ProfileError::WireOrphanPage { record_hash },
                    Some(_) => continue,
                };
                if invalid.as_ref().map_or(true, |&(key, _)| record_hash < key) {
                    invalid = Some((record_hash, error));
                }
            }
        }
        if let Some((_, error)) = invalid {
            return Err(error);
        }

        if dead_slots.is_empty() {
            return Ok(PreparedPageReclaim {
                _brand: brand.brand(),
                dead_slots: LinearGuard::dismiss(dead_slots),
                new_payload_slab: CompactVec::new(),
                new_key_slab: CompactVec::new(),
                new_offsets: CompactVec::new(),
                reclaimed_bytes: 0,
            });
        }

        // Build compacted payload & key slabs for surviving pages BEFORE mutating anything.
        let hashes = self.pages.column::<0>();
        let metas = self.pages.column::<3>();
        let mut live_payload_total = 0usize;
        let mut live_key_total = 0usize;
        let mut live_survivor_count = 0usize;

        for idx in self.live.iter_ones() {
            if dead_map.contains_key(hashes.get(idx).ok_or(ProfileError::SlabOverflow)?) {
                continue;
            }
            let meta = metas.get(idx).ok_or(ProfileError::SlabOverflow)?;
            let plen =
                usize::try_from(meta.payload.len).map_err(|cause| ProfileError::RecordInteger { field: "payload length", cause })?;
            let mlen =
                usize::try_from(meta.mono_args.len).map_err(|cause| ProfileError::RecordInteger { field: "mono argument length", cause })?;
            let clen =
                usize::try_from(meta.target_chip.len).map_err(|cause| ProfileError::RecordInteger { field: "target chip length", cause })?;
            live_payload_total = live_payload_total
                .checked_add(plen)
                .ok_or(ProfileError::SlabOverflow)?;
            live_key_total = live_key_total
                .checked_add(mlen)
                .and_then(|v| v.checked_add(clen))
                .ok_or(ProfileError::SlabOverflow)?;
            live_survivor_count += 1;
        }

        let mut new_payload_slab = LinearGuard::new(
            CompactVec::try_with_capacity(live_payload_total)?,
            |v| v.drop_with(alloc),
        );
        let mut new_key_slab = LinearGuard::new(
            CompactVec::try_with_capacity(live_key_total)?,
            |v| v.drop_with(alloc),
        );
        let mut new_offsets = LinearGuard::new(
            CompactVec::try_with_capacity(live_survivor_count)?,
            |v| v.drop_with(alloc),
        );

        for idx in self.live.iter_ones() {
            if dead_map.contains_key(hashes.get(idx).ok_or(ProfileError::SlabOverflow)?) {
                continue;
            }
            let meta = metas.get(idx).ok_or(ProfileError::SlabOverflow)?;
            let p_slice = meta
                .payload
                .slice(self.payload_slab.as_slice())
                .ok_or(ProfileError::SlabOverflow)?;
            let m_slice = meta
                .mono_args
                .slice(self.key_slab.as_slice())
                .ok_or(ProfileError::SlabOverflow)?;
            let c_slice = meta
                .target_chip
                .slice(self.key_slab.as_slice())
                .ok_or(ProfileError::SlabOverflow)?;

            let new_p_off = u32::try_from(new_payload_slab.len())
                .map_err(|cause| ProfileError::RecordInteger { field: "new payload offset", cause })?;
            let new_m_off =
                u32::try_from(new_key_slab.len()).map_err(|cause| ProfileError::RecordInteger { field: "new argument offset", cause })?;
            new_payload_slab.try_extend_from_slice(p_slice)?;
            new_key_slab.try_extend_from_slice(m_slice)?;
            let new_c_off =
                u32::try_from(new_key_slab.len()).map_err(|cause| ProfileError::RecordInteger { field: "new chip offset", cause })?;
            new_key_slab.try_extend_from_slice(c_slice)?;

            new_offsets.try_push((idx, new_p_off, new_m_off, new_c_off))?;
        }

        // Pre-reserve free_slots so commit is 100% infallible.
        self.free_slots.try_reserve(dead_slots.len())?;

        Ok(PreparedPageReclaim {
            _brand: brand.brand(),
            dead_slots: LinearGuard::dismiss(dead_slots),
            new_payload_slab: LinearGuard::dismiss(new_payload_slab),
            new_key_slab: LinearGuard::dismiss(new_key_slab),
            new_offsets: LinearGuard::dismiss(new_offsets),
            reclaimed_bytes,
        })
    }

    /// Phase 2 of atomic GC: infallibly commits a [`PreparedPageReclaim`] after dead apps have
    /// been removed, bumping slot epochs on recycled slots so stale [`SharedPageId`]s can never
    /// alias newly installed pages.
    pub(crate) fn commit_page_reclaim(
        &mut self,
        prepared: PreparedPageReclaim<'id>,
    ) -> (u64, u64) using alloc: Alloc<'_> {
        let mut prepared = LinearGuard::new(prepared, |p| p.drop_with(alloc));
        if prepared.dead_slots.is_empty() {
            return (0, 0);
        }

        let reclaimed_records = u64::try_from(prepared.dead_slots.len()).unwrap_or(u64::MAX);
        let reclaimed_bytes = prepared.reclaimed_bytes;

        for &(page_id, rec_hash) in prepared.dead_slots.as_slice() {
            let _ = self.by_hash.remove(&rec_hash);
            let idx = page_id.index();
            self.live.set(idx, false);
            if let Some(meta) = self.pages.column_mut::<3>().get_mut(idx) {
                *meta = PageMeta::default();
            }
            // Advance epoch before recycling; retire slot permanently if u32::MAX is ever reached.
            if let Some(next_epoch) = page_id.epoch().checked_add(1) {
                let recycled = SharedPageId::new(page_id.raw(), next_epoch);
                self.free_slots.push(recycled);
            }
        }
        // Apply updated compacted slab offsets while preserving post-`remove_dead_apps` ref counts.
        for &(idx, payload, mono, chip) in prepared.new_offsets.as_slice() {
            if let Some(cur) = self.pages.column_mut::<3>().get_mut(idx) {
                cur.payload.offset = payload;
                cur.mono_args.offset = mono;
                cur.target_chip.offset = chip;
            }
        }

        swap_linear(&mut self.payload_slab, &mut prepared.new_payload_slab);
        swap_linear(&mut self.key_slab, &mut prepared.new_key_slab);

        (reclaimed_records, reclaimed_bytes)
    }

    /// Frees all manifests, page metadata, bitmaps, free-list, hash indexes, and slabs.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        let erased = Erased::new(alloc.alloc());
        let handle = erased.handle();
        self.app_index.free(alloc);
        self.apps.drop_with_alloc_elems(handle);
        self.by_hash.free(alloc);
        self.key_slab.drop_with(handle);
        self.payload_slab.drop_with(handle);
        self.free_slots.drop_with(handle);
        self.live.free(alloc);
        self.pages.drop_with(handle);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for SharedCodeRegistry<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}
