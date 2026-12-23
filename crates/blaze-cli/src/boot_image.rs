//! Content-addressed relocatable mmap boot images (`BZEX01`) for `blaze run`.
//!
//! A `WarmBootImage` pre-places a run's start-list groups (either the full `Held::Today` set or
//! the workspace-independent `Closed` prefix under `Held::Other`) against `code_base = 0` and
//! `data_base = 0`, producing a single deterministic, content-addressed, mmap-able binary blob:
//!
//! - All executable machine code sits contiguously in `area_bytes[0..code_exec_len)` so the
//!   launcher issues ONE `sys_icache_invalidate` over executable bytes alone (killing ~87,000
//!   per-function/per-stub/per-relro icache flushes) and gets maximum i-cache / iTLB density.
//! - Because AArch64 `adrp` + `ldr`/`add` offsets depend only on 4 KiB page differences and
//!   `Code::base()` is OS-page-aligned (a multiple of 4 KiB) while `area_start` is 4 KiB-aligned,
//!   ZERO instructions in `area_bytes[0..code_exec_len)` require patching at load time.
//! - Only 8-byte absolute pointer words (in `relro`, `.eh_frame`, and statics/vtables) appear in
//!   the compact flat `Fix` rebase table (`CodeBase`, `DataBase`, `Outside(idx)`).
//! - Unwind spans are pre-sorted monotonically by `code_lo_off` for O(1)-per-span registration.
//! - Zeroed writable statics and the 2 MiB thread-local descriptor tail occupy virtual reservation
//!   space (`area_reserved_len`, `data_reserved_len`) with ZERO bytes stored on disk.
//!
//! Persistence (Rules 21, 25, 51, 74):
//! - Keyed deterministically by content (`full_key` for `Held::Today`, `closed_key` for
//!   `Held::Other`), covering every input (certificate or `closed_crates_digest`, entry head,
//!   start-list / closed-groups digest, launcher geometry, host page size, ISA/OS, format version).
//! - The CAS root `boot.<id>` retains the pointer, LocalStore manifest and image extent.
//! - Publish at `<home>/.blaze/store/extents/<64hex>` for `BLAZE_LAUNCH_IMAGE`.
//!   The launcher checks its snapshot against `BLAZE_LAUNCH_IMAGE_DIGEST`.

use core::fmt;

use blaze_cas::Key as CasKey;
use blaze_cas::plain::{Lent, LentError, Namespace, Par};
use blaze_code::datum::{self, DatumError, DatumView, OWN_DATUM, Place as DatumPlace};
use blaze_code::eh::{self, EhError, Placed};
use blaze_code::image::ImageError;
use blaze_code::place::{At, PlaceError, Words};
use blaze_code::record::{LEAST_CODE_ALIGN, OWN_CODE, OWN_RELRO, Space, Symbol as CodeSymbol, Target};
use blaze_tier::record::{FormError, RecordView, place_resolved, read as read_record};
use blaze_code::tls::{CAP as TLS_CAP, DESC_BYTES as TLS_DESC_BYTES, ROW_BYTES as TLS_ROW_BYTES};
use blaze_code::unwind::{self, UnwindError};
use blaze_core::{Driver, Mapping};
use blaze_emit::Isa;
use blaze_export::exttsp::{CallEdge, order_functions};
use blaze_export::layout::for_each_direct_call;
use blaze_hash::{BuildKeyHasher, ByHash};
use blaze_hash::cap::{Map, Set};
use blaze_hex::Hex;
use blaze_ids::extent::{
    ExtentEntry, ExtentManifestMode, ExtentRef, MANIFEST_HEADER_LEN, MANIFEST_MAGIC,
    ManifestHeader, ManifestRole, UnifiedExtentManifest,
};
use blaze_ids::{ContentId, Hasher};
use blaze_keyed::kind::ReservedTag;
use blaze_ladder::code_records::{CodeStore, EntryError, StoreError};
use blaze_ladder::run::special::{EntryForm, StartHead};
use blaze_launch::wire::data::Datum;
use blaze_launch::wire::run::Symbol;
use blaze_own::{Alloc, DropWith, LinearGuard, SharedAlloc};
use blaze_own::cap::Vec as CapVec;
use bstd::Cx;
use bstd::fs::{
    Content, Dir, Durable, EntryKind, FileMode, FsError, ReadWrite, RemoveAllOpts, TempDirError,
    Unsynced, WalkError, WalkLimits,
};
use bstd::path::{Path, PathError};

use crate::guarded::{Scratch, dedup_sorted, guard};

use crate::run_bytes::admit_record;
use crate::run_parent::{Front, ParentError};
use crate::start_list::{Certificate, Group, Row, TodayGroup};
use crate::store::plain_place::StoreAlloc;

/// Why boot_image.rs drops an error on purpose ([`bstd::error::ignored`]): one variant per reason.
#[derive(Clone, Copy)]
enum Ignore {
    /// A refusal met after the first one `BuildBinder::refused` already holds.
    AfterFirstRefusal,
    AfterEarlierChunk,
    DuplicateChunk,
    AdmissionReported,
    BindingReported,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::AdmissionReported => "admission-reported: the worker returns the full text of the non-Send admission error",
            Ignore::BindingReported => "binding-reported: the binder retained the precise cause of the unbound target",
            Ignore::AfterFirstRefusal => "after-first-refusal: BuildBinder::refused already holds the first failure that the build returns; this later one was met on the way out",
            Ignore::AfterEarlierChunk => "after-earlier-chunk: the build returns the placement failure at the earliest image offset",
            Ignore::DuplicateChunk => "duplicate-chunk: running a chunk twice invalidates its earlier placement result",
        }
    }
}

/// Canonical `BZEX01` constants and schema types owned by `blaze-launch-rt::bzex` (Rule 30).
pub(crate) use blaze_launch_rt::bzex::{
    BzexError, BzexView, DATA_BYTES, FLAG_CLOSED_PREFIX, FLAG_HAS_TLS,
    FLAG_OPT_PROMOTED, FixEntry, FixKind, HEADER_LEN, HOT_BYTES, MOST_FIXES,
    MOST_IMAGE_BYTES, MOST_OUTSIDE, MOST_OUTSIDE_TEXT, MOST_SLOTS, MOST_STATICS,
    MOST_UNWIND_SPANS, NONE_U32, OutsideEntry, REACH_BYTES, SLOT_FLAG_NO_TIERUP,
    SLOT_FLAG_OPT, SLOT_FLAGS_KNOWN, Slab, SlotEntry, StaticEntry, TABLE_START, TlsVarEntry,
    UnwindSpanEntry, opt_digest_of,
};

/// Cache / key domain strings (also documented in `docs/plan/design/caches.md`).
/// ExtTSP changes executable offsets in all three builders, without changing BZEX01.
pub(crate) const FULL_KEY_DOMAIN: &str = "blaze-cli warm boot image key 3";
pub(crate) const CLOSED_KEY_DOMAIN: &str = "blaze-cli warm boot closed image key 4";
pub(crate) const BIN_KEY_DOMAIN: &str = "blaze-cli test bin warm boot image key 3";
const TEST_KEY_DOMAIN: &str = "blaze-cli warm boot test key 1";
pub(crate) const BIN_FRONTIER_PTR_DOMAIN: &str = "blaze-cli test bin warm boot frontier ptr 1";
pub(crate) const BIN_FRONTIER_REC_DOMAIN: &str = "blaze-cli test bin warm boot frontier rec 1";
pub(crate) const PTR_DOMAIN: &str = "blaze-cli local image manifest ptr 1";
pub(crate) const ROOT_DOMAIN: &str = "blaze-cli warm boot image root 1";

/// Exact reservation geometry delegated to [`blaze_launch_rt::bzex::Geometry`] (Rule 30).
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Geometry(pub(crate) blaze_launch_rt::bzex::Geometry);

impl core::ops::Deref for Geometry {
    type Target = blaze_launch_rt::bzex::Geometry;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl Geometry {
    /// Computes the exact launcher layout geometry for `page_size`.
    #[cfg(test)]
    pub(crate) fn for_page_size(page_size: usize) -> Result<Geometry, BootImageError> {
        blaze_launch_rt::bzex::Geometry::for_page_size(page_size)
            .map(Geometry)
            .map_err(BootImageError::from_bzex)
    }

    /// Computes geometry for the current host OS page size.
    pub(crate) fn for_host() -> Result<Geometry, BootImageError> {
        blaze_launch_rt::bzex::Geometry::for_host()
            .map(Geometry)
            .map_err(BootImageError::from_bzex)
    }

    fn hash_into(self, h: &mut Hasher) {
        h.update(&self.page_size.to_le_bytes());
        h.update(&self.words.to_le_bytes());
        h.update(&self.address_words.to_le_bytes());
        h.update(&self.outside.to_le_bytes());
        h.update(&self.statics.to_le_bytes());
        h.update(&self.stubs.to_le_bytes());
        h.update(&self.thunks.to_le_bytes());
        h.update(&self.area_start.to_le_bytes());
    }
}

/// Deterministic content key identifying a `WarmBootImage`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct ImageKey(pub(crate) ContentId);

impl ImageKey {
    /// Key for a full `Held::Today` warm-boot image, mixing an optional native library record
    /// digest into the BLAKE3 key (Rule 21: covers the native dylib resolving external symbols).
    pub(crate) fn full(
        certificate: &Certificate,
        head: StartHead,
        start_list_bytes: &[u8],
        geometry: Geometry,
        isa: Isa,
        native_library: Option<[u8; 32]>,
    ) -> ImageKey {
        let list_id = ContentId::of("blaze-cli warm boot start list digest 1", start_list_bytes);
        let mut h = Hasher::new(FULL_KEY_DOMAIN);
        h.update(&MANIFEST_MAGIC);
        h.update(certificate.bytes());
        hash_head(&mut h, head);
        h.id(&list_id);
        geometry.hash_into(&mut h);
        hash_isa(&mut h, isa);
        hash_native_library(&mut h, native_library);
        ImageKey(h.finish())
    }

    /// Key for a `Closed` prefix warm-boot image (`Held::Other`), surviving workspace edits,
    /// mixing an optional native library record digest into the BLAKE3 key (Rule 21).
    pub(crate) fn closed_prefix(
        closed_crates_digest: [u8; 32],
        head: StartHead,
        closed_groups: &[TodayGroup<'_>],
        geometry: Geometry,
        isa: Isa,
        native_library: Option<[u8; 32]>,
    ) -> ImageKey {
        let mut h = Hasher::new(CLOSED_KEY_DOMAIN);
        h.update(&MANIFEST_MAGIC);
        h.update(&closed_crates_digest);
        hash_head(&mut h, head);
        geometry.hash_into(&mut h);
        hash_isa(&mut h, isa);
        hash_native_library(&mut h, native_library);
        let count = u64::try_from(closed_groups.len()).unwrap_or(u64::MAX);
        h.update(&count.to_le_bytes());
        for group in closed_groups {
            let code = group.code();
            h.update(&code.symbol.0);
            h.update(&code.key.0.0);
            h.update(&code.record.0);
            let view = group.view();
            let data_count = u32::try_from(view.data().len()).unwrap_or(u32::MAX);
            h.update(&data_count.to_le_bytes());
            for datum in view.data() {
                h.update(&datum.symbol.0);
                h.update(&datum.record.0);
            }
            h.update(&u64::try_from(view.named().len()).unwrap_or(u64::MAX).to_le_bytes());
            for name in view.named() {
                h.update(&name.0);
            }
            h.update(&u64::try_from(view.values().len()).unwrap_or(u64::MAX).to_le_bytes());
            for chunk in view.values() {
                h.part(chunk);
            }
        }
        ImageKey(h.finish())
    }

    /// Deterministic key for a `blaze test` workspace helper binary's warm-boot image (`BZEX01`),
    /// covering every build/runtime input: format version, today's workspace/toolchain certificate,
    /// binary `cache_id` (package, bin name, `CrateItemKey`, builder settings), entry/personality
    /// `StartHead`, host reservation `Geometry`, target `Isa`, and optional native library digest
    /// (Rule 21: keys-cover-every-input).
    pub(crate) fn for_bin(
        certificate: &Certificate,
        cache_id: ContentId,
        head: StartHead,
        geometry: Geometry,
        isa: Isa,
        native_library: Option<[u8; 32]>,
    ) -> ImageKey {
        Self::for_suite(BIN_KEY_DOMAIN, certificate, cache_id, head, geometry, isa, native_library)
    }

    /// A test's entry is unique within the suite. Both certificates must still stand before
    /// this image can suppress even one demand from a row unkeepable at launch.
    pub(crate) fn for_test(
        certificate: &Certificate,
        suite_cert: [u8; 32],
        head: StartHead,
        geometry: Geometry,
        isa: Isa,
        native_library: Option<[u8; 32]>,
    ) -> ImageKey {
        Self::for_suite(TEST_KEY_DOMAIN, certificate, ContentId(suite_cert), head, geometry, isa, native_library)
    }

    fn for_suite(
        domain: &'static str,
        certificate: &Certificate,
        cache_id: ContentId,
        head: StartHead,
        geometry: Geometry,
        isa: Isa,
        native_library: Option<[u8; 32]>,
    ) -> ImageKey {
        let mut h = Hasher::new(domain);
        h.update(&MANIFEST_MAGIC);
        h.update(certificate.bytes());
        h.id(&cache_id);
        hash_head(&mut h, head);
        geometry.hash_into(&mut h);
        hash_isa(&mut h, isa);
        hash_native_library(&mut h, native_library);
        ImageKey(h.finish())
    }

    /// Mutable pointer to this key's authenticated local manifest.
    fn ptr_key(self) -> CasKey {
        CasKey(ContentId::of(PTR_DOMAIN, &self.0.0))
    }

    /// Root id for `store/roots.rs::keep_warm_boot_image`.
    pub(crate) fn root_id(self) -> ContentId {
        ContentId::of(ROOT_DOMAIN, &self.0.0)
    }

    pub(crate) fn rooted<const N: usize>(self, keys: [CasKey; N]) -> [(ContentId, CasKey); N] {
        let root = self.root_id();
        keys.map(|key| (root, key))
    }
}

/// Name a materialized image by its immutable CAS record digest.
pub(crate) fn record_file_name(record: CasKey) -> [u8; 64] {
    blaze_hex::encode_array(&record.0.0)
}

fn hash_head(h: &mut Hasher, head: StartHead) {
    let form_byte: u8 = match head.line.form {
        EntryForm::Unit => 0,
        EntryForm::CMain => 1,
        EntryForm::Hosted => 2,
        EntryForm::Comptime => 3,
    };
    h.update(&[form_byte]);
    h.update(&head.line.symbol.0);
    match head.personality {
        None => {
            h.update(&[0]);
        }
        Some(sym) => {
            h.update(&[1]);
            h.update(&sym.0);
        }
    }
}

fn hash_isa(h: &mut Hasher, isa: Isa) {
    let arch_byte: u8 = match isa.arch {
        blaze_emit::Arch::Arm64 => 0,
        blaze_emit::Arch::X86_64 => 1,
        blaze_emit::Arch::Nvptx64 => 2,
        blaze_emit::Arch::Amdgpu => 3,
    };
    let os_byte: u8 = match isa.os {
        blaze_emit::Os::MacOs => 0,
        blaze_emit::Os::Linux => 1,
    };
    h.update(&[arch_byte, u8::from(isa.lse), os_byte]);
}

fn hash_native_library(h: &mut Hasher, native_library: Option<[u8; 32]>) {
    match native_library {
        None => {
            h.update(&[0]);
        }
        Some(digest) => {
            h.update(&[1]);
            h.update(&digest);
        }
    }
}

/// Decoded header of a `BZEX01` image, wrapping [`blaze_launch_rt::bzex::Header`] with
/// [`Geometry`] typed as `boot_image::Geometry`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Header {
    inner: blaze_launch_rt::bzex::Header,
    pub(crate) geometry: Geometry,
}

impl core::ops::Deref for Header {
    type Target = blaze_launch_rt::bzex::Header;

    fn deref(&self) -> &Self::Target {
        &self.inner
    }
}

impl Header {
    const fn from_bzex(inner: blaze_launch_rt::bzex::Header) -> Self {
        Self { inner, geometry: Geometry(inner.geometry) }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub(crate) enum BootImageOutcome {
    #[default]
    Disabled,
    Miss,
    Rebuilt,
    Reused,
}

impl BootImageOutcome {
    pub(crate) const fn as_str(self) -> &'static str {
        match self {
            Self::Disabled => "disabled",
            Self::Miss => "miss",
            Self::Rebuilt => "rebuilt",
            Self::Reused => "reused",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub(crate) enum BootImagePublishOutcome {
    #[default]
    Skipped,
    SkippedSmallDelta,
    Unchanged,
    Published,
    Declined,
}

impl BootImagePublishOutcome {
    pub(crate) const fn as_str(self) -> &'static str {
        match self {
            Self::Skipped => "skipped",
            Self::SkippedSmallDelta => "skipped_small_delta",
            Self::Unchanged => "unchanged",
            Self::Published => "published",
            Self::Declined => "declined",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BootImageMissReason {
    NoStartList,
    UnreadableStartList,
    CertificateChanged,
    GeometryUnavailable,
    NoImagePointer,
    MissingManifest,
    MissingExtent,
    MissingCode,
    MovedCode,
    MissingDatum,
    MissingVtable,
    IncompleteOptScan,
    EmptyGroups,
    OptChanged,
    Comptime,
}

impl BootImageMissReason {
    pub(crate) const fn as_str(self) -> &'static str {
        match self {
            Self::NoStartList => "no_start_list",
            Self::UnreadableStartList => "unreadable_start_list",
            Self::CertificateChanged => "certificate_changed",
            Self::GeometryUnavailable => "geometry_unavailable",
            Self::NoImagePointer => "no_image_pointer",
            Self::MissingManifest => "missing_manifest",
            Self::MissingExtent => "missing_extent",
            Self::MissingCode => "missing_code",
            Self::MovedCode => "moved_code",
            Self::MissingDatum => "missing_datum",
            Self::MissingVtable => "missing_vtable",
            Self::IncompleteOptScan => "incomplete_opt_scan",
            Self::EmptyGroups => "empty_groups",
            Self::OptChanged => "opt_changed",
            Self::Comptime => "comptime",
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct BootImageBuild {
    pub(crate) built: bool,
    pub(crate) omitted: usize,
    pub(crate) first_omission: Option<BootImageMissReason>,
}

/// Why a `WarmBootImage` could not be built, decoded, verified, or persisted.
#[derive(Debug)]
pub(crate) enum BootImageError {
    Oversized { len: usize },
    Short { len: usize, want: usize },
    Manifest(blaze_ids::extent::ManifestError),
    BadFlags { found: u32 },
    DigestMismatch,
    InvalidGeometry { what: &'static str },
    Overflow { what: &'static str },
    LimitExceeded { what: &'static str, count: usize, cap: usize },
    BadSection { what: &'static str },
    MissingRecord { symbol: [u8; 32] },
    MissingStatic { symbol: [u8; 32] },
    MissingOutsideName { symbol: [u8; 32] },
    DuplicateSlot { symbol: [u8; 32] },
    DuplicateStatic { symbol: [u8; 32] },
    DecodeCode { symbol: [u8; 32], why: FormError },
    DecodeDatum { symbol: [u8; 32], why: DatumError },
    Place { symbol: [u8; 32], why: PlaceError },
    Fill { symbol: [u8; 32], why: datum::FillError },
    Unwind { symbol: [u8; 32], why: UnwindError },
    Eh { symbol: [u8; 32], why: EhError },
    EhOffsetMismatch { symbol: [u8; 32], what: &'static str },
    UnsupportedTarget { symbol: [u8; 32], space: Space },
    Store(StoreError),
    Entry(EntryError),
    AdmissionRecord { record: [u8; 32], why: crate::run_bytes::SentWhy },
    Admission(blaze_own::String<SharedAlloc<'static>>),
    Cas(LentError),
    Path(PathError),
    Fs(FsError),
    StageCleanup { publish: Option<FsError>, cleanup: WalkError<core::convert::Infallible> },
}

impl fmt::Display for BootImageError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BootImageError::Oversized { len } => write!(f, "BZEX01 image is {len} bytes, past cap {MOST_IMAGE_BYTES}"),
            BootImageError::Short { len, want } => write!(f, "BZEX01 image is {len} bytes, expected {want}"),
            BootImageError::Manifest(why) => write!(f, "boot image: {why}"),
            BootImageError::BadFlags { found } => write!(f, "BZEX01 unknown flags {found:#x}"),
            BootImageError::DigestMismatch => f.write_str("BZEX01 content digest mismatch"),
            BootImageError::InvalidGeometry { what } => write!(f, "BZEX01 invalid geometry: {what}"),
            BootImageError::Overflow { what } => write!(f, "BZEX01 arithmetic overflow in {what}"),
            BootImageError::LimitExceeded { what, count, cap } => write!(f, "BZEX01 {what} count {count} exceeds cap {cap}"),
            BootImageError::BadSection { what } => write!(f, "BZEX01 malformed section: {what}"),
            BootImageError::MissingRecord { symbol } => write!(f, "BZEX01 missing code or datum record {}", Hex(symbol)),
            BootImageError::MissingStatic { symbol } => write!(f, "BZEX01 referenced static {} missing from image groups", Hex(symbol)),
            BootImageError::MissingOutsideName { symbol } => write!(f, "BZEX01 outside target {} missing C symbol name", Hex(symbol)),
            BootImageError::DuplicateSlot { symbol } => write!(f, "BZEX01 duplicate bound function slot {}", Hex(symbol)),
            BootImageError::DuplicateStatic { symbol } => write!(f, "BZEX01 duplicate static symbol {}", Hex(symbol)),
            BootImageError::DecodeCode { symbol, why } => write!(f, "BZEX01 code decode {}: {why}", Hex(symbol)),
            BootImageError::DecodeDatum { symbol, why } => write!(f, "BZEX01 datum decode {}: {why}", Hex(symbol)),
            BootImageError::Place { symbol, why } => write!(f, "BZEX01 place {}: {why}", Hex(symbol)),
            BootImageError::Fill { symbol, why } => write!(f, "BZEX01 datum fill {}: {why}", Hex(symbol)),
            BootImageError::Unwind { symbol, why } => write!(f, "BZEX01 unwind {}: {why}", Hex(symbol)),
            BootImageError::Eh { symbol, why } => write!(f, "BZEX01 eh {}: {why}", Hex(symbol)),
            BootImageError::EhOffsetMismatch { symbol, what } => write!(f, "BZEX01 eh ABSPTR offset mismatch for {what} in {}", Hex(symbol)),
            BootImageError::UnsupportedTarget { symbol, space } => write!(f, "BZEX01 unsupported target space {space:?} for {}", Hex(symbol)),
            BootImageError::Store(why) => write!(f, "BZEX01 code store: {why}"),
            BootImageError::Entry(why) => write!(f, "BZEX01 entry decode: {why}"),
            BootImageError::AdmissionRecord { record, why } => write!(f, "BZEX01 group admission record {}: {why}", Hex(record)),
            BootImageError::Admission(why) => write!(f, "BZEX01 group admission: {why}"),
            BootImageError::Cas(why) => write!(f, "BZEX01 CAS store: {why}"),
            BootImageError::Path(why) => write!(f, "BZEX01 path: {why}"),
            BootImageError::Fs(why) => write!(f, "BZEX01 fs: {why}"),
            BootImageError::StageCleanup { publish, cleanup } => {
                if let Some(why) = publish {
                    write!(f, "BZEX01 publication failed ({why}). ")?;
                }
                write!(f, "BZEX01 staging cleanup failed ({cleanup})")
            }
        }
    }
}

impl BootImageError {
    // Image workers return Send errors. ParentError also carries non-Send walk
    // state. Keep all admission causes typed. A custom Front can also return
    // arbitrary walk errors. Their text must outlive the caller's local scratch.
    fn admission(error: ParentError) -> Self {
        if let ParentError::Store { why, .. } = error {
            Self::Store(why)
        } else if let ParentError::Entry { why, .. } = error {
            Self::Entry(why)
        } else if let ParentError::Sent { record, why } = error {
            Self::AdmissionRecord { record, why }
        } else {
            let detail = blaze_own::text::format(SharedAlloc::global(), core::format_args!("{error}"));
            bstd::error::ignored(error, Ignore::AdmissionReported);
            Self::Admission(detail)
        }
    }

    pub(crate) const fn from_bzex(err: BzexError) -> Self {
        match err {
            BzexError::Oversized { len } => BootImageError::Oversized { len },
            BzexError::Short { len, want } => BootImageError::Short { len, want },
            BzexError::Manifest(why) => BootImageError::Manifest(why),
            BzexError::BadFlags { found } => BootImageError::BadFlags { found },
            BzexError::DigestMismatch => BootImageError::DigestMismatch,
            BzexError::InvalidGeometry { what } => BootImageError::InvalidGeometry { what },
            BzexError::Overflow { what } => BootImageError::Overflow { what },
            BzexError::LimitExceeded { what, count, cap } => {
                BootImageError::LimitExceeded { what, count, cap }
            }
            BzexError::BadSection { what } => BootImageError::BadSection { what },
        }
    }
}

impl core::error::Error for BootImageError {}

/// One pre-resolved datum input for sans-IO [`build_image`].
#[derive(Clone, Copy)]
pub(crate) struct DatumInput<'a> {
    pub(crate) symbol: [u8; 32],
    pub(crate) bytes: &'a [u8],
}

/// An opt-promoted `CodeRecord` that supersedes a symbol's `-O0` record when building `BZEX01`.
#[derive(Clone, Copy)]
pub(crate) struct OptOverride<'a> {
    pub(crate) baseline: Row,
    /// Callees whose exact baseline keys the selected BZSI manifest proved
    /// in this list. A projection of the list must still contain them all.
    pub(crate) inlined: &'a [([u8; 32], [u8; 32])],
    record_id: [u8; 32],
    code_bytes: blaze_tier::record::VerifiedRecordBytes<'a>,
    pub(crate) values: &'a [u8],
}

impl<'a> OptOverride<'a> {
    /// The wire ID covers the entire record and differs from its trailing digest.
    /// Bind it to the proof once, before projecting the override into either image.
    pub(crate) fn new(
        baseline: Row,
        inlined: &'a [([u8; 32], [u8; 32])],
        code_bytes: blaze_tier::record::VerifiedRecordBytes<'a>,
        values: &'a [u8],
    ) -> Self {
        Self { baseline, inlined, record_id: blaze_blake3::hash(code_bytes.bytes()), code_bytes, values }
    }

    pub(crate) fn record_id(&self) -> [u8; 32] {
        self.record_id
    }

    pub(crate) fn code(&self) -> blaze_tier::record::VerifiedRecordBytes<'a> {
        self.code_bytes
    }
}

/// One pre-resolved function group input for sans-IO [`build_image`].
#[derive(Clone, Copy)]
pub(crate) struct GroupInput<'a> {
    pub(crate) symbol: [u8; 32],
    pub(crate) record_id: [u8; 32],
    pub(crate) code_bytes: &'a [u8],
    pub(crate) proof: Option<blaze_tier::record::VerifiedRecordBytes<'a>>,
    pub(crate) values: &'a [u8],
    pub(crate) datums: &'a [DatumInput<'a>],
    pub(crate) names_tls_desc: bool,
    pub(crate) slot_flags: u32,
}

/// Zero-copy validated view over a `BZEX01` byte buffer, delegating directly to the canonical
/// [`blaze_launch_rt::bzex::BzexView`] parser and verifier (Rule 30).
#[derive(Clone, Copy)]
pub(crate) struct ImageView<'b> {
    pub(crate) inner: BzexView<'b>,
    pub(crate) header: Header,
}

impl<'b> ImageView<'b> {
    /// Parses and structurally validates all header fields, limits, and section bounds.
    pub(crate) fn read(bytes: &'b [u8]) -> Result<ImageView<'b>, BootImageError> {
        let inner = BzexView::read(bytes).map_err(BootImageError::from_bzex)?;
        Ok(ImageView { header: Header::from_bzex(inner.header), inner })
    }

    /// Authenticates the boot manifest and its inline extents.
    pub(crate) fn verify(bytes: &'b [u8]) -> Result<ImageView<'b>, BootImageError> {
        let inner = BzexView::verify(bytes).map_err(BootImageError::from_bzex)?;
        Ok(ImageView { header: Header::from_bzex(inner.header), inner })
    }

    pub(crate) fn verify_record(bytes: &'b [u8], expected: CasKey) -> Result<Self, BootImageError> {
        let inner = blaze_launch_rt::bzex::VerifiedImage::verify(bytes, Some(expected.0.0))
            .map_err(BootImageError::from_bzex)?.view();
        Ok(Self { header: Header::from_bzex(inner.header), inner })
    }

    /// A checkpoint names a previously sealed or fully verified image. The
    /// outer digest covers every mapped byte, including the inline table.
    /// Recheck it on each mapping before using the structural reader.
    pub(crate) fn reopen_record(bytes: &'b [u8], expected: CasKey) -> Result<Self, BootImageError> {
        if bytes.len() > MOST_IMAGE_BYTES {
            return Err(BootImageError::Oversized { len: bytes.len() });
        }
        if blaze_launch_rt::bzex::record_id(bytes) != expected.0.0 {
            return Err(BootImageError::DigestMismatch);
        }
        Self::read(bytes)
    }

    pub(crate) fn slot_count(&self) -> usize {
        self.inner.slot_count()
    }

    pub(crate) fn slot(&self, i: usize) -> SlotEntry {
        self.inner.slot(i)
    }

    /// Stub slots are callable on demand but carry no start-list proof.
    pub(crate) fn bound_symbols<'a>(&self, alloc: Alloc<'a>) -> ByHash<[u8; 32], (), Alloc<'a>> {
        let mut bound = ByHash::with_capacity_in(self.slot_count(), alloc);
        for index in 0..self.slot_count() {
            let slot = self.slot(index);
            if slot.code_off != NONE_U32 {
                bound.insert(slot.symbol, ());
            }
        }
        bound
    }

    pub(crate) fn static_count(&self) -> usize {
        self.inner.static_count()
    }

    pub(crate) fn static_entry(&self, i: usize) -> Result<StaticEntry, BootImageError> {
        self.inner.static_entry(i).map_err(BootImageError::from_bzex)
    }
}

#[cfg(test)]
impl<'b> ImageView<'b> {
    pub(crate) fn raw(&self) -> &'b [u8] {
        self.inner.raw()
    }

    pub(crate) fn area_bytes(&self) -> &'b [u8] {
        self.inner.area_bytes()
    }

    pub(crate) fn data_bytes(&self) -> &'b [u8] {
        self.inner.data_bytes()
    }

    pub(crate) fn outside_count(&self) -> usize {
        self.inner.outside_count()
    }

    pub(crate) fn outside_entry(&self, i: usize) -> Result<OutsideEntry, BootImageError> {
        self.inner.outside_entry(i).map_err(BootImageError::from_bzex)
    }

    pub(crate) fn outside_name(&self, entry: OutsideEntry) -> Option<&'b str> {
        self.inner.outside_name(entry)
    }

    pub(crate) fn tls_var_count(&self) -> usize {
        self.inner.tls_var_count()
    }

    pub(crate) fn tls_var(&self, i: usize) -> TlsVarEntry {
        self.inner.tls_var(i)
    }

    pub(crate) fn fix_count(&self) -> usize {
        self.inner.fix_count()
    }

    pub(crate) fn unwind_count(&self) -> usize {
        self.inner.unwind_count()
    }

    pub(crate) fn unwind_span(&self, i: usize) -> UnwindSpanEntry {
        self.inner.unwind_span(i)
    }
}

/// Pure sans-IO `BZEX01` builder: lays out all `groups` against `code_base = 0` and
/// `data_base = 0` for `geometry`, records every absolute-pointer `Fix` and pre-sorted
/// `UnwindSpanEntry`, and appends the canonical sealed `BZEX01` bytes to `out`.
pub(crate) fn build_image(
    head: StartHead,
    groups: &[GroupInput<'_>],
    geometry: Geometry,
    closed_prefix: bool,
    alloc: Alloc<'_>,
    out: &mut CapVec<u8>,
) -> Result<(), BootImageError> {
    build_image_with_cx(head, groups, geometry, closed_prefix, alloc, None, out)
}

pub(crate) fn build_image_par(
    head: StartHead,
    groups: &[GroupInput<'_>],
    geometry: Geometry,
    closed_prefix: bool,
    heap: blaze_own::SharedAlloc<'_>,
    cx: &Cx,
    out: &mut CapVec<u8>,
) -> Result<(), BootImageError> {
    let workers = (cx.workers() > 1).then(|| (crate::store::CxPar::new(cx), heap));
    build_image_with_cx(head, groups, geometry, closed_prefix, heap.local(), workers.as_ref(), out)
}

type Workers<'a> = (crate::store::CxPar<'a>, blaze_own::SharedAlloc<'a>);

// Each chunk reuses one EH buffer. Only its completed rows cross the scope boundary.
fn image_rows<'a, T: Copy + Send>(
    count: usize,
    alloc: Alloc<'a>,
    workers: Option<&Workers<'_>>,
    row: impl Fn(usize, &mut (&mut CapVec<u8>, Alloc<'_>)) -> Result<T, BootImageError> + Sync,
) -> Result<Scratch<'a, T>, BootImageError> {
    let mut rows = with alloc = alloc { Scratch::with_capacity(count) };
    if let Some((par, heap)) = workers {
        let target = par.workers().saturating_mul(4);
        let grain = (count / target + usize::from(count % target != 0)).max(1);
        let mut chunks = par.map_range(count, grain, alloc, |lo, hi| {
            let mut scratch = with alloc = heap.local() { Scratch::new() };
            // Only the shared allocator may cross the worker boundary.
            let shared = *heap;
            let mut chunk = with alloc = shared.local() {
                LinearGuard::new(CapVec::<T>::with_capacity(hi - lo), move |v| v.drop_with(shared.local()))
            };
            with alloc = shared.local() {
                for i in lo..hi {
                    chunk.push(row(i, &mut (&mut *scratch, shared.local()))?);
                }
            }
            Ok::<_, BootImageError>(chunk)
        });
        // Drain all worker results even after a failure, preserving image order.
        let mut first = None;
        chunks.as_mut_slice().reverse();
        while let Some(result) = chunks.pop() {
            match result {
                Ok(chunk) => {
                    if first.is_none() {
                        with alloc = alloc { rows.extend_from_slice(chunk.as_slice()); }
                    }
                }
                Err(why) if first.is_none() => { first.get_or_insert(why); }
                Err(why) => bstd::error::ignored(why, Ignore::AfterEarlierChunk),
            }
        }
        if let Some(why) = first {
            return Err(why);
        }
    } else {
        let mut scratch = with alloc = alloc { Scratch::new() };
        for i in 0..count {
            with alloc = alloc { rows.push(row(i, &mut (&mut *scratch, alloc))?); }
        }
    }
    if rows.len() != count {
        return Err(BootImageError::BadSection { what: "incomplete image rows" });
    }
    Ok(rows)
}

// place_resolved writes two disjoint sets of absolute pointers. The record
// validator proves that exactly the Abs64 relocations have in_relro set.
fn relro_sites<'a>(view: &'a RecordView<'a>) -> impl Iterator<Item = (u32, u32)> + 'a {
    let absolute = (0..view.relocs()).filter_map(move |i| {
        let r = view.reloc(i);
        r.in_relro.then_some((r.at, r.target))
    });
    absolute.chain((0..view.words()).map(move |i| {
        let word = view.word(i);
        (word.at, word.target)
    }))
}

fn aligned_offset(offset: usize, alignment: usize) -> Option<usize> {
    if !alignment.is_power_of_two() {
        return None;
    }
    let mask = alignment - 1;
    offset.checked_add(mask).map(|end| end & !mask)
}

fn build_image_with_cx(
    head: StartHead,
    groups: &[GroupInput<'_>],
    geometry: Geometry,
    closed_prefix: bool,
    alloc: Alloc<'_>,
    workers: Option<&Workers<'_>>,
    out: &mut CapVec<u8>,
) -> Result<(), BootImageError> {
    let tls_desc_sym = blaze_ladder::symbols::tls_desc_symbol().0;
    let tls_ender_sym = blaze_ladder::tls_index::tls_ender_symbol().0;

    // Every group binds a distinct slot. Bound the worker tables before decoding.
    if groups.len() > MOST_SLOTS {
        return Err(BootImageError::LimitExceeded { what: "groups", count: groups.len(), cap: MOST_SLOTS });
    }
    let bad_group = || BootImageError::BadSection { what: "group index" };
    let bad_datum = || BootImageError::BadSection { what: "datum index" };
    // 1. Decode in parallel, retaining first occurrence order for shared datums.
    let decoded = image_rows(groups.len(), alloc, workers, |gi, _| {
        let g = groups.get(gi).ok_or_else(bad_group)?;
        let record = match g.proof {
            Some(proof) if core::ptr::eq(proof.bytes(), g.code_bytes) => blaze_tier::record::read_preverified(proof),
            Some(_) => Err(FormError::Digest),
            None => read_record(g.code_bytes),
        };
        Ok(record.map(|view| {
            let tls = g.names_tls_desc || (0..view.targets()).any(|i| {
                let target = view.target(i);
                target.space == Space::Tls || target.symbol.0 == tls_desc_sym
            });
            (view, tls)
        }))
    })?;
    let mut code_views = with alloc = alloc { Scratch::with_capacity(groups.len()) };
    let mut unique = with alloc = alloc { Scratch::new() };
    let mut datum_seen = guard(Map::<[u8; 32], (), _>::with_hasher(BuildKeyHasher::default()), alloc);
    let mut has_tls = false;
    let mut code_error = None;
    for (group, result) in groups.iter().zip(decoded.iter().copied()) {
        let (view, tls) = match result {
            Ok(row) => row,
            Err(why) => {
                // The serial walk visited each group's datums before the next code record.
                code_error = Some(BootImageError::DecodeCode { symbol: group.symbol, why });
                break;
            }
        };
        has_tls |= tls;
        with alloc = alloc {
            code_views.push(view);
            for d in group.datums {
                if datum_seen.0.insert(d.symbol, ()).is_none() {
                    if unique.len() >= MOST_STATICS {
                        return Err(BootImageError::LimitExceeded { what: "statics", count: unique.len() + 1, cap: MOST_STATICS });
                    }
                    unique.push(*d);
                }
            }
        }
    }
    drop(decoded);
    let code_views = code_views.as_slice();
    let unique = unique.as_slice();
    let all_datums = image_rows(unique.len(), alloc, workers, |i, _| {
        let d = unique.get(i).ok_or_else(bad_datum)?;
        let view = DatumView::read(d.bytes).map_err(|why| BootImageError::DecodeDatum { symbol: d.symbol, why })?;
        Ok((d.symbol, view))
    })?;
    let all_datums = all_datums.as_slice();
    if let Some(why) = code_error {
        return Err(why);
    }

    // 2. Assign deterministic slot numbers:
    //    slot 0 = entry_symbol, then personality (if any), then tls_ender (if has_tls),
    //    then each group's code symbol, then every Space::Func target referenced anywhere.
    let mut slot_list = with alloc = alloc { Scratch::<SlotEntry>::new() };
    let mut slot_map = guard(Map::<[u8; 32], u32, _>::with_hasher(BuildKeyHasher::default()), alloc);
    let ensure_slot = |sym: [u8; 32], list: &mut CapVec<SlotEntry>, map: &mut Map<[u8; 32], u32, BuildKeyHasher>| -> Result<u32, BootImageError> {
        if let Some(&idx) = map.get(&sym) {
            return Ok(idx);
        }
        if list.len() >= MOST_SLOTS {
            return Err(BootImageError::LimitExceeded { what: "slots", count: list.len() + 1, cap: MOST_SLOTS });
        }
        let idx = u32::try_from(list.len()).map_err(|_| BootImageError::Overflow { what: "slot index" })?;
        with alloc = alloc {
            list.push(SlotEntry { symbol: sym, record_id: [0; 32], code_off: NONE_U32, code_len: 0, relro_off: 0, relro_len: 0, flags: 0 });
            map.insert(sym, idx);
        }
        Ok(idx)
    };

    let _entry_slot = ensure_slot(head.line.symbol.0, &mut slot_list, &mut slot_map.0)?;
    let personality_slot = match head.personality {
        Some(p) => ensure_slot(p.0, &mut slot_list, &mut slot_map.0)?,
        None => NONE_U32,
    };
    let tls_ender_slot = if has_tls {
        ensure_slot(tls_ender_sym, &mut slot_list, &mut slot_map.0)?
    } else {
        NONE_U32
    };

    let mut group_slots = with alloc = alloc { Scratch::with_capacity(groups.len()) };
    let mut bound_groups = guard(SymbolIndices::with_hasher(BuildKeyHasher::default()), alloc);
    for (gi, g) in groups.iter().enumerate() {
        let index = u32::try_from(gi).map_err(|_| BootImageError::Overflow { what: "group index" })?;
        if (with alloc = alloc { bound_groups.0.insert(g.symbol, index) }).is_some() {
            return Err(BootImageError::DuplicateSlot { symbol: g.symbol });
        }
        let s = ensure_slot(g.symbol, &mut slot_list, &mut slot_map.0)?;
        with alloc = alloc {
            group_slots.push(s);
        }
    }
    for (_, dview) in all_datums {
        for t in 0..dview.targets() {
            let target = dview.target(t);
            if target.space == Space::Func {
                ensure_slot(target.symbol.0, &mut slot_list, &mut slot_map.0)?;
            }
        }
    }
    let mut tls_symbols = with alloc = alloc { Scratch::new() };
    for view in code_views {
        for t in 0..view.targets() {
            let target = view.target(t);
            if target.space == Space::Func {
                ensure_slot(target.symbol.0, &mut slot_list, &mut slot_map.0)?;
            } else if target.space == Space::Tls {
                with alloc = alloc {
                    tls_symbols.push(target.symbol.0);
                }
            }
        }
    }

    // 3. Layout pass 1: executable code slab [0 .. code_exec_len).
    // The start list has no execution counts. Count real call sites to bound bodies
    // only, leaving stubs and address-taken references out of the static graph.
    let order = with alloc = alloc {
        let mut lengths = Scratch::with_capacity(groups.len());
        let mut edges = Scratch::new();
        for &view in code_views {
            let caller = u32::try_from(lengths.len()).map_err(|_| BootImageError::Overflow { what: "caller index" })?;
            // Every successor has at least 16-byte alignment. Larger alignments
            // depend on the chosen successor and are applied during placement.
            let footprint = aligned_offset(view.code().len(), 1usize << LEAST_CODE_ALIGN)
                .and_then(|len| u32::try_from(len).ok())
                .ok_or_else(|| BootImageError::Overflow { what: "code footprint" })?;
            lengths.push(footprint);
            for_each_direct_call(view, |target| {
                // BuildBinder also resolves outside calls to matching local slots.
                if let Some(&callee) = bound_groups.0.get(&target.symbol.0) {
                    with alloc = alloc { edges.push(CallEdge { caller, callee, weight: 1 }); }
                }
            });
        }
        guard(order_functions(&lengths, &[], &edges), alloc)
    };
    drop(bound_groups);
    // Only physical code order changes. Keep every offset table indexed by input group.
    let code_order = order.0.iter().map(|&gi| {
        usize::try_from(gi).map_err(|_| BootImageError::Overflow { what: "group index" })
    });
    let mut code_cursor = 0usize;
    let mut group_code_off = with alloc = alloc { Scratch::with_capacity(groups.len()) };
    with alloc = alloc { group_code_off.resize(groups.len(), 0u32); }
    for gi in code_order.clone() {
        let gi = gi?;
        let view = *code_views.get(gi).ok_or_else(bad_group)?;
        // The record reader checks LEAST_CODE_ALIGN. Pad between bodies, never inside a PC range.
        let align = 1usize.checked_shl(u32::from(view.code_align()))
            .ok_or_else(|| BootImageError::Overflow { what: "code_align shift" })?;
        let off = aligned_offset(code_cursor, align).ok_or_else(|| BootImageError::Overflow { what: "code align" })?;
        let end = off.checked_add(view.code().len()).ok_or_else(|| BootImageError::Overflow { what: "code len" })?;
        *group_code_off.get_mut(gi).ok_or_else(bad_group)? =
            u32::try_from(off).map_err(|_| BootImageError::Overflow { what: "code_off" })?;
        code_cursor = end;
    }
    let code_exec_len = aligned_offset(code_cursor, 16).ok_or_else(|| BootImageError::Overflow { what: "code_exec_len" })?;

    // 4. Layout pass 1: non-executable area data (RO statics, relro, eh, TLS index words) + writable/zeroed data.
    let mut area_cursor = code_exec_len;
    let mut data_cursor = 0usize;

    let mut static_list = with alloc = alloc { Scratch::with_capacity(all_datums.len() + usize::from(has_tls)) };
    let mut static_map = guard(Map::<[u8; 32], u32, _>::with_hasher(BuildKeyHasher::default()), alloc);

    // 4a. Read-only and initialized writable statics first.
    let mut zeroed_indices = with alloc = alloc { Scratch::new() };
    for (di, &(sym, dview)) in all_datums.iter().enumerate() {
        let idx = u32::try_from(static_list.len()).map_err(|_| BootImageError::Overflow { what: "static index" })?;
        let align_usize = usize::try_from(dview.align()).map_err(|_| BootImageError::Overflow { what: "static align" })?;
        let align_u32 = u32::try_from(align_usize).map_err(|_| BootImageError::Overflow { what: "static align u32" })?;
        let len_usize = usize::try_from(dview.len()).map_err(|_| BootImageError::Overflow { what: "static len" })?;
        let len_u32 = u32::try_from(len_usize).map_err(|_| BootImageError::Overflow { what: "static len u32" })?;
        match dview.place() {
            DatumPlace::ReadOnly => {
                let off = aligned_offset(area_cursor, align_usize).ok_or_else(|| BootImageError::Overflow { what: "ro static align" })?;
                area_cursor = off.checked_add(len_usize.max(1)).ok_or_else(|| BootImageError::Overflow { what: "ro static len" })?;
                let off_u32 = u32::try_from(off).map_err(|_| BootImageError::Overflow { what: "ro static off" })?;
                with alloc = alloc {
                    static_list.push(StaticEntry { symbol: sym, off: off_u32, len: len_u32, align: align_u32, room: Slab::Area });
                }
            }
            DatumPlace::Writable => {
                let off = aligned_offset(data_cursor, align_usize).ok_or_else(|| BootImageError::Overflow { what: "rw static align" })?;
                data_cursor = off.checked_add(len_usize.max(1)).ok_or_else(|| BootImageError::Overflow { what: "rw static len" })?;
                let off_u32 = u32::try_from(off).map_err(|_| BootImageError::Overflow { what: "rw static off" })?;
                with alloc = alloc {
                    static_list.push(StaticEntry { symbol: sym, off: off_u32, len: len_u32, align: align_u32, room: Slab::Data });
                }
            }
            DatumPlace::Zeroed { .. } => {
                // Placeholder offset; placed in demand-zero tail `[data_bytes_len .. data_reserved_len)` below.
                let st_pos = static_list.len();
                with alloc = alloc {
                    static_list.push(StaticEntry { symbol: sym, off: 0, len: len_u32, align: align_u32, room: Slab::Data });
                }
                with alloc = alloc {
                    zeroed_indices.push((di, st_pos));
                }
            }
        }
        if (with alloc = alloc { static_map.0.insert(sym, idx) }).is_some() {
            return Err(BootImageError::DuplicateStatic { symbol: sym });
        }
    }
    let data_bytes_len = data_cursor;
    let mut data_reserved_cursor = data_bytes_len;
    for &(_, st_pos) in zeroed_indices.iter() {
        let st = static_list.get_mut(st_pos).ok_or_else(|| BootImageError::BadSection { what: "zeroed static index out of range" })?;
        let align_usize = usize::try_from(st.align).map_err(|_| BootImageError::Overflow { what: "zeroed align" })?;
        let len_usize = usize::try_from(st.len).map_err(|_| BootImageError::Overflow { what: "zeroed len" })?;
        let off = aligned_offset(data_reserved_cursor, align_usize).ok_or_else(|| BootImageError::Overflow { what: "zeroed off" })?;
        data_reserved_cursor = off.checked_add(len_usize.max(1)).ok_or_else(|| BootImageError::Overflow { what: "zeroed end" })?;
        st.off = u32::try_from(off).map_err(|_| BootImageError::Overflow { what: "zeroed off u32" })?;
    }
    let data_reserved_len = data_reserved_cursor;

    // 4b. Relro parts.
    let relro_start = area_cursor;
    let mut group_relro_off = with alloc = alloc { Scratch::with_capacity(groups.len()) };
    for view in code_views {
        if view.relro().is_empty() {
            with alloc = alloc {
                group_relro_off.push(0);
            }
        } else {
            let align = 1usize.checked_shl(u32::from(view.relro_align()))
                .ok_or_else(|| BootImageError::Overflow { what: "relro_align shift" })?;
            let off = aligned_offset(area_cursor, align).ok_or_else(|| BootImageError::Overflow { what: "relro align" })?;
            area_cursor = off.checked_add(view.relro().len()).ok_or_else(|| BootImageError::Overflow { what: "relro len" })?;
            with alloc = alloc {
                group_relro_off.push(u32::try_from(off).map_err(|_| BootImageError::Overflow { what: "relro off" })?);
            }
        }
    }

    // 4c. `.eh_frame` + LSDA entries (sized at base 0).
    let personality_thunk = if personality_slot != NONE_U32 {
        Some(geometry.thunk_off(personality_slot))
    } else {
        None
    };
    let eh_start = area_cursor;
    let group_code_off = group_code_off.as_slice();
    let sizes = image_rows(groups.len(), alloc, workers, |gi, scratch| {
        let symbol = groups.get(gi).ok_or_else(bad_group)?.symbol;
        let view = code_views.get(gi).ok_or_else(bad_group)?;
        let relro_fixes = relro_sites(view).count();
        let uw = view.unwind().map_err(|why| BootImageError::Unwind { symbol, why })?;
        if uw.frame().is_none() {
            return Ok((0, relro_fixes));
        }
        let code_at = u64::from(geometry.area_start) + u64::from(*group_code_off.get(gi).ok_or_else(bad_group)?);
        let parts = eh::entry(&uw, Placed { entry_at: 0, code_at, personality: personality_thunk }, scratch)
            .map_err(|why| BootImageError::Eh { symbol, why })?;
        let eh_fixes = 1 + usize::from(uw.lands()) + usize::from(parts.lsda.is_some());
        Ok((scratch.0.len(), relro_fixes + eh_fixes))
    })?;
    let mut group_eh_off = with alloc = alloc { Scratch::with_capacity(groups.len()) };
    for &(len, _) in sizes.iter() {
        let offset = if len == 0 {
            NONE_U32
        } else {
            let off = aligned_offset(area_cursor, 8).ok_or_else(|| BootImageError::Overflow { what: "eh align" })?;
            area_cursor = off.checked_add(len).ok_or_else(|| BootImageError::Overflow { what: "eh len" })?;
            u32::try_from(off).map_err(|_| BootImageError::Overflow { what: "eh off" })?
        };
        with alloc = alloc {
            group_eh_off.push(offset);
        }
    }

    // 4d. Thread-local descriptor and index words live in the virtual reserved tail
    // `[area_bytes_len .. area_reserved_len)` (0 bytes on disk), matching the exact reservation
    // sequence of `blaze-launch-rt/src/run_mode/thread_locals.rs` (`make_thread_locals` followed
    // by `Made::index_word` in canonical sorted order).
    let area_bytes_len = area_cursor;
    if has_tls {
        tls_symbols.sort_unstable();
        dedup_sorted(&mut tls_symbols);
        let tls_cap = usize::try_from(TLS_CAP).map_err(|_| BootImageError::Overflow { what: "tls_cap" })?;
        if tls_symbols.len() > tls_cap {
            return Err(BootImageError::LimitExceeded { what: "tls_vars", count: tls_symbols.len(), cap: tls_cap });
        }
    }
    let mut tls_vars = with alloc = alloc { Scratch::with_capacity(tls_symbols.len()) };
    let mut tls_var_map = guard(Map::<[u8; 32], u32, _>::with_hasher(BuildKeyHasher::default()), alloc);
    let (tls_desc_static_index, tls_desc_area_off, area_reserved_len) = if has_tls {
        if static_list.len() >= MOST_STATICS {
            return Err(BootImageError::LimitExceeded { what: "statics", count: static_list.len() + 1, cap: MOST_STATICS });
        }
        let desc_off = aligned_offset(area_bytes_len, 16).ok_or_else(|| BootImageError::Overflow { what: "tls desc align" })?;
        let desc_total = usize::try_from(TLS_CAP).map_err(|_| BootImageError::Overflow { what: "tls cap" })?
            .checked_mul(TLS_ROW_BYTES)
            .and_then(|rows| TLS_DESC_BYTES.checked_add(rows))
            .ok_or_else(|| BootImageError::Overflow { what: "tls desc size" })?;
        let desc_end = desc_off.checked_add(desc_total).ok_or_else(|| BootImageError::Overflow { what: "tls desc end" })?;
        for (vi, &sym) in tls_symbols.iter().enumerate() {
            let Some(&tpl_idx) = static_map.0.get(&sym) else {
                return Err(BootImageError::MissingStatic { symbol: sym });
            };
            let word_off = desc_end
                .checked_add(vi.checked_mul(8).ok_or_else(|| BootImageError::Overflow { what: "tls word off" })?).ok_or_else(|| BootImageError::Overflow { what: "tls word off" })?;
            let word_off_u32 = u32::try_from(word_off).map_err(|_| BootImageError::Overflow { what: "tls word off" })?;
            let var_index = u32::try_from(vi).map_err(|_| BootImageError::Overflow { what: "tls var index" })?;
            with alloc = alloc {
                tls_vars.push(TlsVarEntry {
                    symbol: sym,
                    template_static_index: tpl_idx,
                    index_word_off: word_off_u32,
                    var_index,
                });
            }
            with alloc = alloc {
                tls_var_map.0.insert(sym, word_off_u32);
            }
        }
        let reserved = desc_end
            .checked_add(tls_symbols.len().checked_mul(8).ok_or_else(|| BootImageError::Overflow { what: "area_reserved_len" })?).ok_or_else(|| BootImageError::Overflow { what: "area_reserved_len" })?;
        let desc_off_u32 = u32::try_from(desc_off).map_err(|_| BootImageError::Overflow { what: "tls_desc_area_off" })?;
        let st_idx = u32::try_from(static_list.len()).map_err(|_| BootImageError::Overflow { what: "tls desc static index" })?;
        let desc_len_u32 = u32::try_from(TLS_DESC_BYTES).map_err(|_| BootImageError::Overflow { what: "tls desc len" })?;
        with alloc = alloc {
            static_list.push(StaticEntry {
                symbol: tls_desc_sym,
                off: desc_off_u32,
                len: desc_len_u32,
                align: 16,
                room: Slab::Area,
            });
        }
        with alloc = alloc {
            static_map.0.insert(tls_desc_sym, st_idx);
        }
        (st_idx, desc_off_u32, reserved)
    } else {
        (NONE_U32, 0u32, area_bytes_len)
    };

    let area_reserved_u64 = u64::try_from(area_reserved_len).map_err(|_| BootImageError::Overflow { what: "area_reserved_len" })?;
    let max_area_u64 = u64::try_from(REACH_BYTES - HOT_BYTES).map_err(|_| BootImageError::Overflow { what: "max area" })?;
    if u64::from(geometry.area_start).saturating_add(area_reserved_u64) > max_area_u64 {
        return Err(BootImageError::Overflow { what: "area_reserved_len exceeds code area" });
    }
    if data_reserved_len > DATA_BYTES {
        return Err(BootImageError::Overflow { what: "data_reserved_len exceeds DATA_BYTES" });
    }

    // 5. Pass 2: allocate slabs, fill datums, place code/relro/eh, record fixes & unwind spans.
    let mut area_bytes = with alloc = alloc { guard(CapVec::from_elem(0u8, area_bytes_len), alloc) };
    let mut data_bytes = with alloc = alloc { guard(CapVec::from_elem(0u8, data_bytes_len), alloc) };
    let mut outside_list = with alloc = alloc { Scratch::<OutsideEntry>::new() };
    let mut outside_text = with alloc = alloc { Scratch::<u8>::new() };
    let mut outside_map = guard(Map::<[u8; 32], u32, _>::with_hasher(BuildKeyHasher::default()), alloc);
    collect_outside(
        all_datums, code_views, &slot_map.0, &static_map.0,
        &mut OutsideTable { map: &mut outside_map.0, list: &mut outside_list, text: &mut outside_text },
        alloc,
    )?;
    // Borrow the immutable tables directly. Their allocation guards are caller-local.
    let slot_map = &slot_map.0;
    let static_map = &static_map.0;
    let static_list = static_list.as_slice();
    let tls_var_map = &tls_var_map.0;
    let outside_map = &outside_map.0;
    let binder_for_row = || BuildBinder {
        geometry, slot_map, static_map, static_list, tls_var_map, outside_map, refused: None,
    };

    // Assign fix ranges before dispatch. This merges in wire order without
    // allocating or copying a second fix table, regardless of worker count.
    let datum_counts = all_datums.iter()
        .filter(|(_, d)| !matches!(d.place(), DatumPlace::Zeroed { .. }))
        .map(|(_, d)| d.words());
    let group_counts = sizes.iter().map(|&(_, n)| n);
    let fix_count = datum_counts.chain(group_counts).try_fold(0usize, |total, count| {
        let count = total.checked_add(count).ok_or_else(|| BootImageError::Overflow { what: "fix count" })?;
        if count > MOST_FIXES {
            return Err(BootImageError::LimitExceeded { what: "fixes", count, cap: MOST_FIXES });
        }
        Ok(count)
    })?;
    let mut fixes = with alloc = alloc { Scratch::with_capacity(fix_count) };
    with alloc = alloc {
        fixes.resize(fix_count, FixEntry { offset: 0, index: 0, slab: Slab::Area, kind: FixKind::CodeBase });
    }
    let mut remaining = fixes.as_mut_slice();
    if code_exec_len > relro_start || relro_start > eh_start || eh_start > area_bytes.0.len() {
        return Err(BootImageError::BadSection { what: "slab boundaries" });
    }
    let (exec, ro) = area_bytes.0.split_at_mut(code_exec_len);
    let (statics, rest) = ro.split_at_mut(relro_start - code_exec_len);
    let (relro, eh_bytes) = rest.split_at_mut(eh_start - relro_start);
    let mut ro_cursor = SlabCursor { rest: statics, offset: code_exec_len };
    let mut rw_cursor = SlabCursor { rest: data_bytes.0.as_mut_slice(), offset: 0 };
    let mut datum_jobs = with alloc = alloc { Scratch::with_capacity(all_datums.len()) };
    for (di, &(_, dview)) in all_datums.iter().enumerate() {
        if matches!(dview.place(), DatumPlace::Zeroed { .. }) {
            continue;
        }
        let st = static_list.get(di).ok_or_else(bad_datum)?;
        let dst = match st.room {
            Slab::Area => ro_cursor.take(st.off, dview.bytes().len())?,
            Slab::Data => rw_cursor.take(st.off, dview.bytes().len())?,
        };
        if dview.words() > remaining.len() {
            return Err(BootImageError::BadSection { what: "datum fix range" });
        }
        let (row_fixes, rest) = remaining.split_at_mut(dview.words());
        remaining = rest;
        with alloc = alloc { datum_jobs.push((di, dst, row_fixes)); }
    }
    place_rows(datum_jobs.as_mut_slice(), alloc, workers, |_, (di, dst, row_fixes), _| {
        let &(sym, dview) = all_datums.get(*di).ok_or_else(bad_datum)?;
        let st = static_list.get(*di).ok_or_else(bad_datum)?;
        let base_at = match st.room {
            Slab::Area => u64::from(geometry.area_start) + u64::from(st.off),
            Slab::Data => u64::from(st.off),
        };
        let mut binder = binder_for_row();
        let filled = datum::fill(&dview, CodeSymbol(sym), base_at, &mut binder, dst);
        if let Some(why) = binder.refused {
            if let Err(generic) = filled {
                bstd::error::ignored(generic, Ignore::BindingReported);
            }
            return Err(why);
        }
        filled.map_err(|why| BootImageError::Fill { symbol: sym, why })?;

        // Record rebase fixes for every word of the datum.
        for (w, fix) in row_fixes.iter_mut().enumerate() {
            let word = dview.word(w);
            let fix_off = st.off.checked_add(word.at).ok_or_else(|| BootImageError::Overflow { what: "datum word off" })?;
            let (kind, index) = match word.target {
                OWN_DATUM => match st.room {
                    Slab::Area => (FixKind::CodeBase, 0),
                    Slab::Data => (FixKind::DataBase, 0),
                },
                t_idx => {
                    let target = dview.target(usize::try_from(t_idx).map_err(|_| BootImageError::Overflow { what: "datum target" })?);
                    binder.fix_for_value(target)?
                }
            };
            *fix = FixEntry { offset: fix_off, index, slab: st.room, kind };
        }
        Ok(())
    })?;
    drop(datum_jobs);

    let mut relro_cursor = SlabCursor { rest: relro, offset: relro_start };
    let mut eh_cursor = SlabCursor { rest: eh_bytes, offset: eh_start };
    let mut destinations = with alloc = alloc { Scratch::with_capacity(groups.len()) };
    for (gi, g) in groups.iter().enumerate() {
        let view = code_views.get(gi).ok_or_else(bad_group)?;
        let code_off = *group_code_off.get(gi).ok_or_else(bad_group)?;
        let relro_off = *group_relro_off.get(gi).ok_or_else(bad_group)?;
        let &(eh_len, group_fixes) = sizes.get(gi).ok_or_else(bad_group)?;
        if group_fixes > remaining.len() {
            return Err(BootImageError::BadSection { what: "group fix range" });
        }
        let (row_fixes, rest) = remaining.split_at_mut(group_fixes);
        remaining = rest;
        with alloc = alloc {
            destinations.push(GroupDest {
                code: &mut [],
                relro: relro_cursor.take(relro_off, view.relro().len())?,
                eh: eh_cursor.take(*group_eh_off.get(gi).ok_or_else(bad_group)?, eh_len)?,
                fixes: row_fixes,
                span: None,
            });
        }
        let slot = usize::try_from(*group_slots.get(gi).ok_or_else(bad_group)?)
            .map_err(|_| BootImageError::Overflow { what: "slot index" })?;
        *slot_list.get_mut(slot).ok_or_else(|| BootImageError::BadSection { what: "slot index" })? = SlotEntry {
            symbol: g.symbol,
            record_id: g.record_id,
            code_off,
            code_len: u32::try_from(view.code().len()).map_err(|_| BootImageError::Overflow { what: "code_len" })?,
            relro_off,
            relro_len: u32::try_from(view.relro().len()).map_err(|_| BootImageError::Overflow { what: "relro_len" })?,
            flags: g.slot_flags & SLOT_FLAGS_KNOWN,
        };
    }
    // SlabCursor must split the executable slab monotonically. Attach these slices
    // to the existing jobs so relro, EH, fix ranges and diagnostics stay in wire order.
    let mut exec_cursor = SlabCursor { rest: exec, offset: 0 };
    for gi in code_order.clone() {
        let gi = gi?;
        let off = *group_code_off.get(gi).ok_or_else(bad_group)?;
        let len = code_views.get(gi).ok_or_else(bad_group)?.code().len();
        destinations.get_mut(gi).ok_or_else(bad_group)?.code = exec_cursor.take(off, len)?;
    }
    let group_slots = group_slots.as_slice();
    let group_relro_off = group_relro_off.as_slice();
    let group_eh_off = group_eh_off.as_slice();
    place_rows(destinations.as_mut_slice(), alloc, workers, |gi, dst, eh_scratch| {
        let g = groups.get(gi).ok_or_else(bad_group)?;
        let view = *code_views.get(gi).ok_or_else(bad_group)?;
        let code_off = *group_code_off.get(gi).ok_or_else(bad_group)?;
        let code_len = u32::try_from(dst.code.len()).map_err(|_| BootImageError::Overflow { what: "code_len" })?;
        let relro_off = *group_relro_off.get(gi).ok_or_else(bad_group)?;
        let code_at = u64::from(geometry.area_start) + u64::from(code_off);
        let relro_at = u64::from(geometry.area_start) + u64::from(relro_off);
        let mut binder = binder_for_row();
        let mut entries = dst.fixes.iter_mut();
        let mut emit = |fix| {
            *entries.next().ok_or_else(|| BootImageError::BadSection { what: "too many group fixes" })? = fix;
            Ok::<(), BootImageError>(())
        };
        let placed = place_resolved(
            &view,
            CodeSymbol(g.symbol),
            At { code: code_at, relro: relro_at },
            &mut binder,
            dst.code,
            dst.relro,
            g.values,
        );
        if let Some(why) = binder.refused {
            if let Err(generic) = placed {
                bstd::error::ignored(generic, Ignore::BindingReported);
            }
            return Err(why);
        }
        placed.map_err(|why| BootImageError::Place { symbol: g.symbol, why })?;

        // Placement already included the addend. Rebase only the target base.
        for (at, target_index) in relro_sites(&view) {
            let fix_off = relro_off.checked_add(at).ok_or_else(|| BootImageError::Overflow { what: "relro word off" })?;
            let (kind, index) = match target_index {
                OWN_CODE | OWN_RELRO => (FixKind::CodeBase, 0),
                t_idx => {
                    let target = view.target(usize::try_from(t_idx).map_err(|_| BootImageError::Overflow { what: "code word target" })?);
                    binder.fix_for_value(target)?
                }
            };
            emit(FixEntry { offset: fix_off, index, slab: Slab::Area, kind })?;
        }

        let eh_off = *group_eh_off.get(gi).ok_or_else(bad_group)?;
        if eh_off != NONE_U32 {
            let uw = view.unwind().map_err(|why| BootImageError::Unwind { symbol: g.symbol, why })?;
            let entry_at = u64::from(geometry.area_start) + u64::from(eh_off);
            let parts = eh::entry(&uw, Placed { entry_at, code_at, personality: personality_thunk }, eh_scratch)
                .map_err(|why| BootImageError::Eh { symbol: g.symbol, why })?;
            let eh_scratch = eh_scratch.0.as_slice();
            if dst.eh.len() != eh_scratch.len() {
                return Err(BootImageError::BadSection { what: "EH size changed during placement" });
            }
            dst.eh.copy_from_slice(eh_scratch);

            // Verify exact ABSPTR byte offsets written by `blaze_code::eh::entry` before recording fixes.
            if uw.lands() {
                let p_addr = personality_thunk.ok_or_else(|| BootImageError::Eh { symbol: g.symbol, why: EhError::NoPersonality })?;
                if eh_scratch.get(19..27) != Some(&p_addr.to_le_bytes()) {
                    return Err(BootImageError::EhOffsetMismatch { symbol: g.symbol, what: "CIE personality" });
                }
                emit(FixEntry { offset: eh_off + 19, index: 0, slab: Slab::Area, kind: FixKind::CodeBase })?;
            }
            let fde_code_off = parts.fde + 8;
            if eh_scratch.get(fde_code_off..fde_code_off + 8) != Some(&code_at.to_le_bytes()) {
                return Err(BootImageError::EhOffsetMismatch { symbol: g.symbol, what: "FDE code_at" });
            }
            let fde_code_u32 = u32::try_from(fde_code_off).map_err(|_| BootImageError::Overflow { what: "fde_code_off" })?;
            emit(FixEntry { offset: eh_off + fde_code_u32, index: 0, slab: Slab::Area, kind: FixKind::CodeBase })?;

            if let Some(lsda_rel) = parts.lsda {
                let fde_lsda_off = parts.fde + 25;
                let lsda_rel_u64 = u64::try_from(lsda_rel).map_err(|_| BootImageError::Overflow { what: "lsda_rel" })?;
                let lsda_addr = entry_at + lsda_rel_u64;
                if eh_scratch.get(fde_lsda_off..fde_lsda_off + 8) != Some(&lsda_addr.to_le_bytes()) {
                    return Err(BootImageError::EhOffsetMismatch { symbol: g.symbol, what: "FDE lsda" });
                }
                let fde_lsda_u32 = u32::try_from(fde_lsda_off).map_err(|_| BootImageError::Overflow { what: "fde_lsda_off" })?;
                emit(FixEntry { offset: eh_off + fde_lsda_u32, index: 0, slab: Slab::Area, kind: FixKind::CodeBase })?;
            }

            let eh_len = u32::try_from(parts.lsda.unwrap_or(eh_scratch.len())).map_err(|_| BootImageError::Overflow { what: "eh_len" })?;
            if code_len > 0 && eh_len > 0 {
                dst.span = Some(UnwindSpanEntry {
                    code_lo_off: code_off,
                    code_hi_off: code_off + code_len,
                    eh_at_off: eh_off,
                    eh_len,
                    slot: *group_slots.get(gi).ok_or_else(bad_group)?,
                });
            }
        }
        if entries.next().is_some() {
            return Err(BootImageError::BadSection { what: "missing group fixes" });
        }
        Ok(())
    })?;
    let mut unwind_spans = with alloc = alloc { Scratch::with_capacity(groups.len()) };
    for gi in code_order {
        let Some(span) = destinations.get(gi?).ok_or_else(bad_group)?.span else { continue };
        if unwind_spans.len() >= MOST_UNWIND_SPANS {
            return Err(BootImageError::LimitExceeded { what: "unwind_spans", count: unwind_spans.len() + 1, cap: MOST_UNWIND_SPANS });
        }
        with alloc = alloc {
            unwind_spans.push(span);
        }
    }
    drop(destinations);

    // 6. Encode the boot contract and inline sections, then seal the manifest.
    let mut opt_entries = with alloc = alloc { Scratch::new() };
    for s in slot_list.iter() {
        if s.code_off != NONE_U32 && (s.flags & SLOT_FLAG_OPT) != 0 {
            with alloc = alloc {
                opt_entries.push((s.symbol, s.record_id));
            }
        }
    }
    let opt_slot_count = u32::try_from(opt_entries.len()).map_err(|_| BootImageError::Overflow { what: "opt_slot_count" })?;
    let opt_digest = opt_digest_of(&mut opt_entries);
    let has_opt_slots = opt_slot_count > 0;

    let start_pos = out.len();
    let flags = (if has_tls { FLAG_HAS_TLS } else { 0 })
        | (if closed_prefix { FLAG_CLOSED_PREFIX } else { 0 })
        | (if has_opt_slots { FLAG_OPT_PROMOTED } else { 0 });

    let to_u32 = |v: usize, what: &'static str| u32::try_from(v).map_err(|_| BootImageError::Overflow { what });
    let meta_words: [u32; 24] = [
        geometry.page_size,
        geometry.area_start,
        personality_slot,
        tls_ender_slot,
        tls_desc_static_index,
        tls_desc_area_off,
        to_u32(code_exec_len, "code_exec_len")?,
        to_u32(area_bytes.0.len(), "area_bytes_len")?,
        to_u32(area_reserved_len, "area_reserved_len")?,
        to_u32(data_bytes.0.len(), "data_bytes_len")?,
        to_u32(data_reserved_len, "data_reserved_len")?,
        to_u32(slot_list.len(), "slot_count")?,
        to_u32(static_list.len(), "static_count")?,
        to_u32(outside_list.len(), "outside_count")?,
        to_u32(outside_text.len(), "outside_text_len")?,
        to_u32(tls_vars.len(), "tls_var_count")?,
        to_u32(fixes.len(), "fix_count")?,
        to_u32(unwind_spans.len(), "unwind_count")?,
        geometry.words,
        geometry.address_words,
        geometry.outside,
        geometry.statics,
        geometry.stubs,
        geometry.thunks,
    ];
    with alloc = alloc {
        out.extend_from_slice(&[0; MANIFEST_HEADER_LEN]);
        out.extend_from_slice(&flags.to_le_bytes());
        out.extend_from_slice(&head.line.symbol.0);
        for w in meta_words {
            out.extend_from_slice(&w.to_le_bytes());
        }
        // Optimization summary (count + reserved + 32-byte digest + 8-byte reserved).
        out.extend_from_slice(&opt_slot_count.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&opt_digest);
        out.extend_from_slice(&[0u8; 8]);
        if out.len().checked_sub(start_pos) != Some(TABLE_START) {
            out.truncate(start_pos);
            return Err(BootImageError::BadSection { what: "header table offset" });
        }
        out.extend_from_slice(&[0; HEADER_LEN - TABLE_START]);

        let pad8 = |buf: &mut CapVec<u8>, base: usize| {
            while (buf.len() - base) % 8 != 0 {
                with alloc = alloc { buf.push(0); }
            }
        };

        // Section 1: area_bytes
        out.extend_from_slice(&area_bytes.0);
        pad8(out, start_pos);

        // Section 2: data_bytes
        out.extend_from_slice(&data_bytes.0);
        pad8(out, start_pos);

        // Section 3: slots (88 bytes each)
        for s in slot_list.iter() {
            out.extend_from_slice(&s.symbol);
            out.extend_from_slice(&s.record_id);
            out.extend_from_slice(&s.code_off.to_le_bytes());
            out.extend_from_slice(&s.code_len.to_le_bytes());
            out.extend_from_slice(&s.relro_off.to_le_bytes());
            out.extend_from_slice(&s.relro_len.to_le_bytes());
            out.extend_from_slice(&s.flags.to_le_bytes());
            out.extend_from_slice(&0u32.to_le_bytes());
        }
        pad8(out, start_pos);

        let slab_byte = |slab| match slab {
            Slab::Area => 0,
            Slab::Data => 1,
        };
        // Section 4: statics (48 bytes each)
        for st in static_list {
            out.extend_from_slice(&st.symbol);
            out.extend_from_slice(&st.off.to_le_bytes());
            out.extend_from_slice(&st.len.to_le_bytes());
            out.extend_from_slice(&st.align.to_le_bytes());
            out.push(slab_byte(st.room));
            out.extend_from_slice(&[0u8; 3]);
        }
        pad8(out, start_pos);

        // Section 5: outside_entries (44 bytes each)
        for o in outside_list.iter() {
            out.extend_from_slice(&o.symbol);
            out.extend_from_slice(&o.name_off.to_le_bytes());
            out.extend_from_slice(&o.name_len.to_le_bytes());
            out.push(u8::from(o.weak));
            out.extend_from_slice(&[0u8; 3]);
        }
        pad8(out, start_pos);

        // Section 6: outside_text
        out.extend_from_slice(&outside_text);
        pad8(out, start_pos);

        // Section 7: tls_vars (48 bytes each)
        for tv in tls_vars.iter() {
            out.extend_from_slice(&tv.symbol);
            out.extend_from_slice(&tv.template_static_index.to_le_bytes());
            out.extend_from_slice(&tv.index_word_off.to_le_bytes());
            out.extend_from_slice(&tv.var_index.to_le_bytes());
            out.extend_from_slice(&0u32.to_le_bytes());
        }
        pad8(out, start_pos);

        // Section 8: fixes (12 bytes each)
        for fix in fixes.iter() {
            out.extend_from_slice(&fix.offset.to_le_bytes());
            out.extend_from_slice(&fix.index.to_le_bytes());
            out.push(slab_byte(fix.slab));
            out.push(match fix.kind {
                FixKind::CodeBase => 0,
                FixKind::DataBase => 1,
                FixKind::Outside => 2,
            });
            out.extend_from_slice(&[0u8; 2]);
        }
        pad8(out, start_pos);

        // Section 9: unwind_spans (24 bytes each)
        for span in unwind_spans.iter() {
            out.extend_from_slice(&span.code_lo_off.to_le_bytes());
            out.extend_from_slice(&span.code_hi_off.to_le_bytes());
            out.extend_from_slice(&span.eh_at_off.to_le_bytes());
            out.extend_from_slice(&span.eh_len.to_le_bytes());
            out.extend_from_slice(&span.slot.to_le_bytes());
            out.extend_from_slice(&0u32.to_le_bytes());
        }
        pad8(out, start_pos);
    }

    let total_len = out.len().checked_sub(start_pos).ok_or_else(|| BootImageError::BadSection { what: "image start" })?;
    if total_len > MOST_IMAGE_BYTES {
        out.truncate(start_pos);
        return Err(BootImageError::Oversized { len: total_len });
    }
    let bytes = out.as_mut_slice().get_mut(start_pos..).ok_or_else(|| BootImageError::BadSection { what: "image start" })?;
    let sealed = if let Some((par, _)) = workers {
        blaze_launch_rt::bzex::seal_image_with(bytes, |jobs| {
            // CxPar assigns contiguous ranges. Separate the code and RO slabs.
            if jobs.len() > 1 {
                jobs.swap(1, jobs.len() / 2);
            }
            par.for_each_mut_chunks(jobs, 1, |_, batch| {
                for job in batch {
                    job.hash();
                }
            });
        })
    } else {
        blaze_launch_rt::bzex::seal_image(bytes)
    };
    if let Err(why) = sealed {
        out.truncate(start_pos);
        return Err(BootImageError::from_bzex(why));
    }
    Ok(())
}

// A monotone cursor in one slab. Discard alignment gaps and lend each row
// exactly its bytes. Empty relro/EH rows carry sentinel offsets and consume nothing.
struct SlabCursor<'a> {
    rest: &'a mut [u8],
    offset: usize,
}

impl<'a> SlabCursor<'a> {
    fn take(&mut self, off: u32, len: usize) -> Result<&'a mut [u8], BootImageError> {
        if len == 0 {
            return Ok(&mut []);
        }
        let off = usize::try_from(off).map_err(|_| BootImageError::Overflow { what: "slab offset" })?;
        let gap = off.checked_sub(self.offset).ok_or_else(|| BootImageError::BadSection { what: "overlapping slab rows" })?;
        let tail = core::mem::take(&mut self.rest).get_mut(gap..)
            .filter(|tail| len <= tail.len())
            .ok_or_else(|| BootImageError::BadSection { what: "slab row out of range" })?;
        let (row, rest) = tail.split_at_mut(len);
        self.offset = off + len;
        self.rest = rest;
        Ok(row)
    }
}

// Workers borrow disjoint output slots. Pop from the end so that the last
// error retained is the first one in image order, independent of completion.
fn place_rows<T: Send>(
    rows: &mut [T],
    alloc: Alloc<'_>,
    workers: Option<&Workers<'_>>,
    place: impl Fn(usize, &mut T, &mut (&mut CapVec<u8>, Alloc<'_>)) -> Result<(), BootImageError> + Sync,
) -> Result<(), BootImageError> {
    let run = |start: usize, chunk: &mut [T], local: Alloc<'_>| {
        let mut scratch = with alloc = local { Scratch::new() };
        for (i, row) in chunk.iter_mut().enumerate() {
            place(start + i, row, &mut (&mut *scratch, local))?;
        }
        Ok(())
    };
    let Some((par, heap)) = workers else {
        return run(0, rows, alloc);
    };
    let width = par.workers();
    let grain = (rows.len() / width + usize::from(rows.len() % width != 0)).max(1);
    let count = rows.len() / grain + usize::from(rows.len() % grain != 0);
    let mut results = with alloc = alloc { Scratch::with_capacity(count) };
    for _ in 0..count {
        with alloc = alloc { results.push((None, false)); }
    }
    {
        let mut jobs = with alloc = alloc { Scratch::with_capacity(count) };
        for (chunk, slot) in rows.chunks_mut(grain).zip(results.as_mut_slice()) {
            with alloc = alloc { jobs.push((chunk, slot)); }
        }
        par.for_each_mut_chunks(jobs.as_mut_slice(), 1, |start, batch| {
            for (i, (chunk, (slot, duplicate))) in batch.iter_mut().enumerate() {
                if slot.is_none() {
                    slot.get_or_insert(run((start + i) * grain, chunk, heap.local()));
                } else {
                    *duplicate = true;
                }
            }
        });
    }
    let mut first = None;
    while let Some((result, duplicate)) = results.pop() {
        let why = match (result, duplicate) {
            (Some(Ok(())), false) => continue,
            (Some(Err(why)), false) => why,
            (None, false) => BootImageError::BadSection { what: "unfinished placement chunk" },
            (outcome, true) => {
                if let Some(Err(previous)) = outcome {
                    bstd::error::ignored(previous, Ignore::DuplicateChunk);
                }
                BootImageError::BadSection { what: "placement chunk ran twice" }
            }
        };
        if let Some(later) = first.replace(why) {
            bstd::error::ignored(later, Ignore::AfterEarlierChunk);
        }
    }
    match first {
        Some(why) => Err(why),
        None => Ok(()),
    }
}

struct GroupDest<'a> {
    code: &'a mut [u8],
    relro: &'a mut [u8],
    eh: &'a mut [u8],
    fixes: &'a mut [FixEntry],
    span: Option<UnwindSpanEntry>,
}

type SymbolIndices = Map<[u8; 32], u32, BuildKeyHasher>;

struct OutsideTable<'a> {
    map: &'a mut SymbolIndices,
    list: &'a mut CapVec<OutsideEntry>,
    text: &'a mut CapVec<u8>,
}

/// Assign indices in first-use order. A later strong use promotes the original
/// row in place. Target tables can contain unused or differently ordered names.
fn collect_outside(
    datums: &[([u8; 32], DatumView<'_>)],
    views: &[RecordView<'_>],
    slots: &SymbolIndices,
    statics: &SymbolIndices,
    table: &mut OutsideTable<'_>,
    alloc: Alloc<'_>,
) -> Result<(), BootImageError> {
    fn visit<'a>(
        target: Target,
        name: impl FnOnce(CodeSymbol) -> Option<&'a str>,
        slots: &SymbolIndices,
        statics: &SymbolIndices,
        table: &mut OutsideTable<'_>,
        alloc: Alloc<'_>,
    ) -> Result<(), BootImageError> {
        let sym = target.symbol.0;
        if !target.space.is_outside() || slots.contains_key(&sym) || statics.contains_key(&sym) {
            return Ok(());
        }
        let weak = target.space == Space::WeakOutside;
        if let Some(&idx) = table.map.get(&sym) {
            if !weak {
                let i = usize::try_from(idx).map_err(|_| BootImageError::Overflow { what: "outside index" })?;
                let row = table.list.get_mut(i).ok_or_else(|| BootImageError::BadSection { what: "outside index out of range" })?;
                row.weak = false;
            }
            return Ok(());
        }
        let Some(name) = name(target.symbol) else {
            return Err(BootImageError::MissingOutsideName { symbol: sym });
        };
        if table.list.len() >= MOST_OUTSIDE {
            return Err(BootImageError::LimitExceeded { what: "outside", count: table.list.len() + 1, cap: MOST_OUTSIDE });
        }
        if table.text.len().saturating_add(name.len()) > MOST_OUTSIDE_TEXT {
            return Err(BootImageError::LimitExceeded {
                what: "outside_text",
                count: table.text.len().saturating_add(name.len()),
                cap: MOST_OUTSIDE_TEXT,
            });
        }
        let name_off = u32::try_from(table.text.len()).map_err(|_| BootImageError::Overflow { what: "outside_text off" })?;
        let name_len = u32::try_from(name.len()).map_err(|_| BootImageError::Overflow { what: "outside_text len" })?;
        let idx = u32::try_from(table.list.len()).map_err(|_| BootImageError::Overflow { what: "outside index" })?;
        with alloc = alloc {
            table.text.extend_from_slice(name.as_bytes());
            table.list.push(OutsideEntry { symbol: sym, name_off, name_len, weak });
            table.map.insert(sym, idx);
        }
        Ok(())
    }

    // datum::fill asks for each initialized datum's non-self words in order.
    for (_, datum) in datums {
        if matches!(datum.place(), DatumPlace::Zeroed { .. }) {
            continue;
        }
        for w in 0..datum.words() {
            let index = datum.word(w).target;
            if index != OWN_DATUM {
                let i = usize::try_from(index).map_err(|_| BootImageError::Overflow { what: "datum target" })?;
                visit(datum.target(i), |sym| datum.name(sym), slots, statics, table, alloc)?;
            }
        }
    }
    // place_resolved asks for each relocation (word or value), then relro
    // words. Recording fixes afterwards only revisits those same words.
    for view in views {
        let relocs = (0..view.relocs()).map(|i| view.reloc(i).target);
        let words = (0..view.words()).map(|i| view.word(i).target);
        for index in relocs.chain(words) {
            if !matches!(index, OWN_CODE | OWN_RELRO) {
                let i = usize::try_from(index).map_err(|_| BootImageError::Overflow { what: "code target" })?;
                visit(view.target(i), |sym| view.name(sym), slots, statics, table, alloc)?;
            }
        }
    }
    Ok(())
}

struct BuildBinder<'b> {
    geometry: Geometry,
    slot_map: &'b SymbolIndices,
    static_map: &'b SymbolIndices,
    static_list: &'b [StaticEntry],
    tls_var_map: &'b SymbolIndices,
    outside_map: &'b SymbolIndices,
    refused: Option<BootImageError>,
}

impl BuildBinder<'_> {
    fn outside_index(&self, symbol: [u8; 32]) -> Result<u32, BootImageError> {
        self.outside_map.get(&symbol).copied().ok_or_else(|| BootImageError::MissingOutsideName { symbol })
    }

    fn fix_for_value(&self, target: Target) -> Result<(FixKind, u32), BootImageError> {
        match target.space {
            Space::Func => Ok((FixKind::CodeBase, 0)),
            Space::Static | Space::Vtable => {
                let Some(&st_idx) = self.static_map.get(&target.symbol.0) else {
                    return Err(BootImageError::MissingStatic { symbol: target.symbol.0 });
                };
                let st_usize = usize::try_from(st_idx).map_err(|_| BootImageError::Overflow { what: "st_idx" })?;
                let st = *self.static_list.get(st_usize).ok_or_else(|| BootImageError::MissingStatic { symbol: target.symbol.0 })?;
                Ok(match st.room {
                    Slab::Area => (FixKind::CodeBase, 0),
                    Slab::Data => (FixKind::DataBase, 0),
                })
            }
            Space::Outside | Space::WeakOutside => {
                if self.slot_map.contains_key(&target.symbol.0) {
                    return Ok((FixKind::CodeBase, 0));
                }
                if let Some(&st_idx) = self.static_map.get(&target.symbol.0) {
                    let st_usize = usize::try_from(st_idx).map_err(|_| BootImageError::Overflow { what: "st_idx" })?;
                    let st = *self.static_list.get(st_usize).ok_or_else(|| BootImageError::MissingStatic { symbol: target.symbol.0 })?;
                    return Ok(match st.room {
                        Slab::Area => (FixKind::CodeBase, 0),
                        Slab::Data => (FixKind::DataBase, 0),
                    });
                }
                let idx = self.outside_index(target.symbol.0)?;
                Ok((FixKind::Outside, idx))
            }
            Space::Tls => Err(BootImageError::UnsupportedTarget { symbol: target.symbol.0, space: Space::Tls }),
        }
    }

    fn fail(&mut self, target: Target, why: BootImageError) -> ImageError {
        if self.refused.is_none() {
            self.refused.get_or_insert(why);
        } else {
            bstd::error::ignored(why, Ignore::AfterFirstRefusal);
        }
        ImageError::Unbound { target }
    }
}

impl Words for BuildBinder<'_> {
    fn word(&mut self, target: Target, call: bool) -> Result<u64, ImageError> {
        match target.space {
            Space::Func => {
                let Some(&slot) = self.slot_map.get(&target.symbol.0) else {
                    return Err(self.fail(target, BootImageError::MissingRecord { symbol: target.symbol.0 }));
                };
                Ok(if call { self.geometry.slot_word_off(slot) } else { self.geometry.address_word_off(slot) })
            }
            Space::Outside | Space::WeakOutside => {
                if let Some(&slot) = self.slot_map.get(&target.symbol.0) {
                    return Ok(if call { self.geometry.slot_word_off(slot) } else { self.geometry.address_word_off(slot) });
                }
                if let Some(&st_idx) = self.static_map.get(&target.symbol.0) {
                    if call {
                        return Err(self.fail(target, BootImageError::UnsupportedTarget { symbol: target.symbol.0, space: target.space }));
                    }
                    return Ok(self.geometry.static_word_off(st_idx));
                }
                let idx = match self.outside_index(target.symbol.0) {
                    Ok(idx) => idx,
                    Err(why) => return Err(self.fail(target, why)),
                };
                Ok(self.geometry.outside_word_off(idx))
            }
            Space::Static | Space::Vtable if !call => {
                let Some(&st_idx) = self.static_map.get(&target.symbol.0) else {
                    return Err(self.fail(target, BootImageError::MissingStatic { symbol: target.symbol.0 }));
                };
                Ok(self.geometry.static_word_off(st_idx))
            }
            Space::Tls if !call => {
                let Some(&word_off) = self.tls_var_map.get(&target.symbol.0) else {
                    return Err(self.fail(target, BootImageError::MissingStatic { symbol: target.symbol.0 }));
                };
                Ok(u64::from(self.geometry.area_start) + u64::from(word_off))
            }
            Space::Static | Space::Vtable | Space::Tls => {
                Err(self.fail(target, BootImageError::UnsupportedTarget { symbol: target.symbol.0, space: target.space }))
            }
        }
    }

    fn value(&mut self, target: Target) -> Result<u64, ImageError> {
        match target.space {
            Space::Func => {
                let Some(&slot) = self.slot_map.get(&target.symbol.0) else {
                    return Err(self.fail(target, BootImageError::MissingRecord { symbol: target.symbol.0 }));
                };
                Ok(self.geometry.thunk_off(slot))
            }
            Space::Outside | Space::WeakOutside => {
                if let Some(&slot) = self.slot_map.get(&target.symbol.0) {
                    return Ok(self.geometry.thunk_off(slot));
                }
                if let Some(&st_idx) = self.static_map.get(&target.symbol.0) {
                    let Some(st) = usize::try_from(st_idx).ok().and_then(|i| self.static_list.get(i)).copied() else {
                        return Err(self.fail(target, BootImageError::MissingStatic { symbol: target.symbol.0 }));
                    };
                    return Ok(match st.room {
                        Slab::Area => u64::from(self.geometry.area_start) + u64::from(st.off),
                        Slab::Data => u64::from(st.off),
                    });
                }
                if let Err(why) = self.outside_index(target.symbol.0) {
                    return Err(self.fail(target, why));
                }
                Ok(0)
            }
            Space::Static | Space::Vtable => {
                let Some(&st_idx) = self.static_map.get(&target.symbol.0) else {
                    return Err(self.fail(target, BootImageError::MissingStatic { symbol: target.symbol.0 }));
                };
                let Some(st) = usize::try_from(st_idx).ok().and_then(|i| self.static_list.get(i)).copied() else {
                    return Err(self.fail(target, BootImageError::MissingStatic { symbol: target.symbol.0 }));
                };
                Ok(match st.room {
                    Slab::Area => u64::from(self.geometry.area_start) + u64::from(st.off),
                    Slab::Data => u64::from(st.off),
                })
            }
            Space::Tls => {
                Err(self.fail(target, BootImageError::UnsupportedTarget { symbol: target.symbol.0, space: Space::Tls }))
            }
        }
    }
}

/// Pure sans-IO rebase helper delegating to [`blaze_launch_rt::bzex::rebase_buffers`] (Rule 30).
#[cfg(test)]
pub(crate) fn rebase_buffers(
    view: &ImageView<'_>,
    code_base: u64,
    data_base: u64,
    outside_addrs: &[u64],
    area_buf: &mut [u8],
    data_buf: &mut [u8],
) -> Result<(), BootImageError> {
    blaze_launch_rt::bzex::rebase_buffers(
        &view.inner,
        code_base,
        data_base,
        outside_addrs,
        area_buf,
        data_buf,
    )
    .map_err(BootImageError::from_bzex)
}

/// The wire publishes each group's data as one batch, allowing intra-group cycles.
pub(crate) fn standing(
    available: impl Fn(&[u8; 32]) -> bool,
    data: impl ExactSizeIterator<Item = Datum>,
    mut named: impl Iterator<Item = Symbol>,
    alloc: Alloc<'_>,
) -> bool {
    let descriptor = blaze_ladder::symbols::tls_desc_symbol().0;
    let mut own = with alloc = alloc {
        guard(Set::with_capacity_and_hasher(data.len().min(MOST_STATICS), BuildKeyHasher::default()), alloc)
    };
    with alloc = alloc {
        for datum in data {
            own.0.insert(datum.symbol.0);
        }
    }
    named.all(|s| s.0 == descriptor || available(&s.0) || own.0.contains(&s.0))
}

pub(crate) fn filter_standing_groups<'b, 'a>(
    groups: impl Iterator<Item = TodayGroup<'b>>,
    alloc: Alloc<'a>,
) -> Scratch<'a, TodayGroup<'b>> {
    let mut available = guard(Set::with_hasher(BuildKeyHasher::default()), alloc);
    let mut kept = with alloc = alloc { Scratch::new() };
    for group in groups {
        let view = group.view();
        if standing(|sym| available.0.contains(sym), view.data(), view.named(), alloc) {
            with alloc = alloc {
                for datum in view.data() {
                    available.0.insert(datum.symbol.0);
                }
                kept.push(group);
            }
        }
    }
    kept
}

// Code borrows the store. Vtables are lent only for the admission callback.
struct StagedGroup<'a, 's> {
    symbol: [u8; 32],
    record_id: [u8; 32],
    code_bytes: &'s [u8],
    entry: &'s [u8],
    proof: Option<blaze_tier::record::VerifiedRecordBytes<'s>>,
    values: Scratch<'a, u8>,
    datums: Scratch<'a, ([u8; 32], Scratch<'a, u8>)>,
    names_tls_desc: bool,
    slot_flags: u32,
}

/// Both the exit walk and a mapped start list use the same ordered admission pass.
#[expect(clippy::too_many_arguments, reason = "image builder with optional opt record overrides")]
pub(crate) fn build_from_groups_with_opt<'g, 'a, F: Front, I: Iterator<Item = Group<'g>>>(
    head: StartHead,
    groups: I,
    front: &F,
    store: &dyn CodeStore,
    opt: Option<&ByHash<[u8; 32], OptOverride<'_>, Alloc<'_>>>,
    no_tierup: Option<&ByHash<[u8; 32], (), Alloc<'_>>>,
    geometry: Geometry,
    closed_prefix: bool,
    alloc: Alloc<'a>,
    out: &mut CapVec<u8>,
) -> Result<BootImageBuild, BootImageError> {
    let rows = groups.map(|g| (g.code, g.data.iter().copied(), g.named.iter().copied(), core::iter::once(g.values)));
    build_admitted(head, rows, front, store, opt, no_tierup, geometry, closed_prefix, alloc, out)
}

#[expect(clippy::too_many_arguments, reason = "closed-prefix image builder with optional opt record overrides")]
pub(crate) fn build_from_today_groups_with_opt<F: Front>(
    head: StartHead,
    groups: &[TodayGroup<'_>],
    front: &F,
    store: &dyn CodeStore,
    opt: Option<&ByHash<[u8; 32], OptOverride<'_>, Alloc<'_>>>,
    no_tierup: Option<&ByHash<[u8; 32], (), Alloc<'_>>>,
    geometry: Geometry,
    closed_prefix: bool,
    alloc: Alloc<'_>,
    out: &mut CapVec<u8>,
) -> Result<BootImageBuild, BootImageError> {
    let rows = groups.iter().map(|g| {
        let view = g.view();
        (g.code(), view.data(), view.named(), view.values())
    });
    build_admitted(head, rows, front, store, opt, no_tierup, geometry, closed_prefix, alloc, out)
}

#[expect(clippy::too_many_arguments, reason = "image builder with optional opt record overrides")]
fn build_admitted<'g, 'a, F: Front, D, N, V>(
    head: StartHead,
    groups: impl Iterator<Item = (Row, D, N, V)>,
    front: &F,
    store: &dyn CodeStore,
    opt: Option<&ByHash<[u8; 32], OptOverride<'_>, Alloc<'_>>>,
    no_tierup: Option<&ByHash<[u8; 32], (), Alloc<'_>>>,
    geometry: Geometry,
    closed_prefix: bool,
    alloc: Alloc<'a>,
    out: &mut CapVec<u8>,
) -> Result<BootImageBuild, BootImageError>
where
    D: ExactSizeIterator<Item = Datum> + Clone,
    N: Iterator<Item = Symbol> + Clone,
    V: Iterator<Item = &'g [u8]>,
{
    let descriptor = blaze_ladder::symbols::tls_desc_symbol().0;
    let mut available = ByHash::new_in(alloc);
    let mut symbols = guard(Map::with_hasher(BuildKeyHasher::default()), alloc);
    let mut staged = with alloc = alloc { Scratch::new() };
    let mut result = BootImageBuild::default();
    let mut vtables = crate::run_bytes::VtableCache::new(alloc);
    for (code, data, mut named, chunks) in groups {
        let mut baseline = None;
        let mut datums = with alloc = alloc { Scratch::with_capacity(data.len().min(MOST_STATICS)) };
        let mut missing = if standing(|sym| available.contains_key(sym), data.clone(), named.clone(), alloc) {
            crate::run_bytes::admit_code(code, front, store, |bytes, _, entry| {
                baseline = Some((bytes, entry.bytes(), entry.proof()));
                Ok(())
            }).map_err(BootImageError::admission)?
        } else {
            Some(BootImageMissReason::MissingDatum)
        };
        if missing.is_none() {
            for datum in data {
                missing = admit_record(datum.symbol, datum.record, None, front, store, &mut vtables, |bytes, _| {
                    with alloc = alloc {
                        let mut owned = Scratch::with_capacity(bytes.len());
                        owned.extend_from_slice(bytes);
                        datums.push((datum.symbol.0, owned));
                    }
                    Ok(())
                }).map_err(BootImageError::admission)?;
                if missing.is_some() {
                    break;
                }
            }
        }
        if let Some(reason) = missing {
            result.omitted += 1;
            result.first_omission.get_or_insert(reason);
            continue;
        }
        let (code_bytes, entry, proof) = baseline.ok_or_else(|| BootImageError::BadSection { what: "admitted code without entry" })?;
        for (symbol, _) in datums.iter() {
            available.insert(*symbol, ());
        }
        with alloc = alloc { symbols.0.insert(code.symbol.0, code); }
        let mut values = with alloc = alloc { Scratch::new() };
        with alloc = alloc {
            for chunk in chunks {
                values.extend_from_slice(chunk);
            }
        }
        let slot_flags = if no_tierup.map_or(false, |set| set.contains_key(&code.symbol.0)) {
            SLOT_FLAG_NO_TIERUP
        } else {
            0
        };
        with alloc = alloc {
            staged.push(StagedGroup {
                symbol: code.symbol.0,
                record_id: code.record.0,
                code_bytes,
                entry,
                proof,
                values,
                datums,
                names_tls_desc: named.any(|s| s.0 == descriptor),
                slot_flags,
            });
        }
    }
    if staged.is_empty() {
        result.first_omission.get_or_insert(BootImageMissReason::EmptyGroups);
        return Ok(result);
    }

    let mut flat_datums = with alloc = alloc { Scratch::new() };
    let mut datum_spans = with alloc = alloc { Scratch::with_capacity(staged.len()) };
    for sg in staged.iter() {
        let from = flat_datums.len();
        for (sym, bytes) in sg.datums.iter() {
            with alloc = alloc {
                flat_datums.push(DatumInput { symbol: *sym, bytes: bytes.as_slice() });
            }
        }
        with alloc = alloc {
            datum_spans.push((from, flat_datums.len()));
        }
    }
    let mut inputs = with alloc = alloc { Scratch::with_capacity(staged.len()) };
    let symbols = &symbols.0;
    for (sg, &(from, to)) in staged.iter().zip(datum_spans.iter()) {
        let datums = flat_datums.get(from..to).ok_or_else(|| BootImageError::BadSection { what: "datum span out of range" })?;
        let mut input = GroupInput {
            symbol: sg.symbol,
            record_id: sg.record_id,
            code_bytes: sg.code_bytes,
            proof: sg.proof,
            values: sg.values.as_slice(),
            datums,
            names_tls_desc: sg.names_tls_desc,
            slot_flags: sg.slot_flags,
        };
        // The next walk can reconstruct a cold edge from this exact baseline.
        // A declaration introduced by optimized code alone is insufficient.
        let promoted = opt.and_then(|map| map.get(&sg.symbol)).filter(|promoted| {
            symbols.get(&sg.symbol) == Some(&promoted.baseline)
                && promoted.inlined.iter().all(|(s, key)| symbols.get(s).map_or(false, |r| r.key.0.0 == *key))
        });
        if let Some(promoted) = promoted {
            let view = blaze_tier::record::read_preverified(promoted.code_bytes)
                .map_err(|why| BootImageError::DecodeCode { symbol: sg.symbol, why })?;
            let cold = if crate::run_parent::opt_functions_known(&view, |target| symbols.contains_key(&target.0)) {
                None
            } else {
                Some(crate::run_bytes::staged_functions(front, sg.symbol, sg.entry, sg.proof, alloc)
                    .map_err(BootImageError::admission)?)
            };
            if let Some(names_tls_desc) = admitted_opt(
                sg.symbol, promoted, head.personality.is_some(),
                |target| symbols.contains_key(&target.0) || cold.as_ref().map_or(false, |set| set.contains(&target.0)),
                &available,
            )? {
                input.record_id = promoted.record_id;
                input.code_bytes = promoted.code_bytes.bytes();
                input.proof = Some(promoted.code_bytes);
                input.values = promoted.values;
                input.slot_flags = SLOT_FLAG_OPT;
                input.names_tls_desc |= names_tls_desc;
            }
        }
        with alloc = alloc {
            inputs.push(input);
        }
    }
    build_image(head, inputs.as_slice(), geometry, closed_prefix, alloc, out)?;
    result.built = true;
    Ok(result)
}

/// Use identical admission for the image builder and the reuse signature. An
/// admitted override reports whether the image must supply a TLS descriptor.
pub(crate) fn admitted_opt(
    symbol: [u8; 32],
    promoted: &OptOverride<'_>,
    has_personality: bool,
    function_known: impl FnMut(CodeSymbol) -> bool,
    available: &ByHash<[u8; 32], (), Alloc<'_>>,
) -> Result<Option<bool>, BootImageError> {
    let descriptor = blaze_ladder::symbols::tls_desc_symbol().0;
    let mut names_tls_desc = false;
    let Some(view) = crate::run_parent::opt_publication_verified(
        promoted.code_bytes,
        function_known,
        |target| available.contains_key(&target.0),
        |target| names_tls_desc |= target.0 == descriptor,
    ).map_err(|why| BootImageError::DecodeCode { symbol, why })? else {
        return Ok(None);
    };
    if !has_personality && view.unwind().map_err(|why| BootImageError::Unwind { symbol, why })?.lands() {
        return Ok(None);
    }
    if view.position_slots().checked_mul(4) != Some(promoted.values.len()) {
        return Err(BootImageError::BadSection { what: "optimized position value count" });
    }
    Ok(Some(names_tls_desc))
}

/// GC retains the mutable pointer, the authenticated manifest and its immutable backing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ImageKeys {
    pointer: CasKey,
    manifest: CasKey,
    pub(crate) record: CasKey,
}

impl ImageKeys {
    pub(crate) fn all(self) -> [CasKey; 3] {
        [self.pointer, self.manifest, self.record]
    }

    pub(crate) fn with_companion(self, pointer: CasKey, record: CasKey) -> [CasKey; 5] {
        let [image, manifest, extent] = self.all();
        [image, manifest, extent, pointer, record]
    }
}

fn manifest_target(
    pointer: Result<Option<CasKey>, LentError>,
) -> Result<Result<CasKey, BootImageMissReason>, BootImageError> {
    match pointer {
        Ok(Some(found)) => Ok(Ok(found)),
        Ok(None) => Ok(Err(BootImageMissReason::NoImagePointer)),
        Err(LentError::TargetGone { .. }) => Ok(Err(BootImageMissReason::MissingManifest)),
        Err(why) => Err(BootImageError::Cas(why)),
    }
}

fn local_image<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    key: ImageKey,
) -> Result<Result<(ImageKeys, ExtentRef), BootImageMissReason>, BootImageError> {
    let ptr = key.ptr_key();
    let manifest = match manifest_target(lent.pointed(ReservedTag::Image.tag(), &ptr))? {
        Ok(found) => found,
        Err(reason) => return Ok(Err(reason)),
    };
    let Some(held) = lent.get(&manifest).map_err(BootImageError::Cas)? else {
        return Ok(Err(BootImageMissReason::MissingManifest));
    };
    if held.tag != ReservedTag::Image.tag() {
        return Err(BootImageError::BadSection { what: "local boot manifest tag" });
    }
    let (image_key, extent) = blaze_launch_rt::bzex::local_extent(held.bytes, manifest.0.0)
        .map_err(BootImageError::from_bzex)?;
    if image_key != key.0.0 {
        return Err(BootImageError::DigestMismatch);
    }
    let record = CasKey(ContentId(extent.id.0));
    Ok(Ok((ImageKeys { pointer: ptr, manifest, record }, extent)))
}

/// Probe liveness without faulting in the image's pages. Execution verifies the file digest.
pub(crate) fn probe_cas<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    key: ImageKey,
) -> Result<Option<CasKey>, BootImageError> {
    let Ok((ImageKeys { record, .. }, _)) = local_image(lent, key)? else {
        return Ok(None);
    };
    match lent.tag_of(&record).map_err(BootImageError::Cas)? {
        None => Ok(None),
        Some(tag) if tag == ReservedTag::Image.tag() => Ok(Some(record)),
        Some(_) => Err(BootImageError::BadSection { what: "local boot image tag" }),
    }
}

/// Resolve the store extent in place without concatenation or decompression.
/// Alignment describes the destination mapping. CAS packs records at 16-byte offsets,
/// so the standalone extent starts at file offset zero. Only immutable backing may
/// remain mapped after verification.
pub(crate) fn load_cas<'m, D: Driver>(
    lent: &'m Lent<D, StoreAlloc>,
    key: ImageKey,
) -> Result<Option<(ImageKeys, &'m [u8])>, BootImageError> {
    let Ok((keys, extent)) = local_image(lent, key)? else {
        return Ok(None);
    };
    load_extent(lent, keys, extent)
}

fn load_extent<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    keys: ImageKeys,
    extent: ExtentRef,
) -> Result<Option<(ImageKeys, &[u8])>, BootImageError> {
    let Some(held) = lent.get(&keys.record).map_err(BootImageError::Cas)? else {
        return Ok(None);
    };
    if held.tag != ReservedTag::Image.tag() || bstd::int::Cast::<usize, u64>::widen(held.bytes.len()) != extent.len
        || blaze_launch_rt::bzex::record_id(held.bytes) != extent.id.0
    {
        return Err(BootImageError::DigestMismatch);
    }
    Ok(Some((keys, held.bytes)))
}

/// Publish the extent before its manifest and update the mutable pointer last.
pub(crate) fn save_cas<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    key: ImageKey,
    bytes: &[u8],
) -> Result<ImageKeys, BootImageError> {
    if bytes.len() > MOST_IMAGE_BYTES {
        return Err(BootImageError::Oversized { len: bytes.len() });
    }
    save_record(lent, key, blaze_launch_rt::bzex::ImageRecord::new(bytes))
}

/// Both the materialized name and the LocalStore entry use this exact extent.
pub(crate) fn save_record<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    key: ImageKey,
    image: blaze_launch_rt::bzex::ImageRecord<'_>,
) -> Result<ImageKeys, BootImageError> {
    let bytes = image.bytes();
    if bytes.len() > MOST_IMAGE_BYTES {
        return Err(BootImageError::Oversized { len: bytes.len() });
    }
    let ptr = key.ptr_key();
    let extent = image.extent();
    let backing = CasKey(ContentId(extent.id.0));
    let table = ExtentEntry { extent, startup: true }.encode();
    let contract = &key.0.0;
    let header = UnifiedExtentManifest::encode(
        ExtentManifestMode::LocalStore, ManifestRole::BootImage, contract, &table,
    ).map_err(BootImageError::Manifest)?;
    let manifest = CasKey(ContentId(ManifestHeader::parse(&header)
        .map_err(BootImageError::Manifest)?.root));
    let tag = ReservedTag::Image.tag();
    // The command commits the image, its pointer and its roots together. Keep
    // that commit durable even when this store opened for derived caches.
    lent.set_commit_durability(blaze_cas::plain::CommitDurability::Full);
    lent.put(&backing, Namespace::LOCAL, tag, bytes).map_err(BootImageError::Cas)?;
    lent.put_parts(&manifest, Namespace::LOCAL, tag, &[&header, contract, &table]).map_err(BootImageError::Cas)?;
    lent.point(tag, &ptr, &manifest).map_err(BootImageError::Cas)?;
    Ok(ImageKeys { pointer: ptr, manifest, record: backing })
}

/// CAS pointer key linking a specific `BZEX01` content record (`rec`) to its matching
/// `BinBootFrontier` walk-seed record (`BZBF01`) so the two can never drift out of sync.
pub(crate) fn bin_frontier_ptr_key(rec: CasKey) -> CasKey {
    CasKey(ContentId::of(BIN_FRONTIER_PTR_DOMAIN, &rec.0.0))
}

/// Persists `frontier_bytes` (`BZBF01`) into CAS under `ReservedTag::Image` and points
/// [`bin_frontier_ptr_key(rec)`] at it; returns `(frontier_ptr, frontier_rec)` for GC rooting.
pub(crate) fn save_bin_frontier<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    rec: CasKey,
    frontier_bytes: &[u8],
) -> Result<(CasKey, CasKey), BootImageError> {
    let ptr = bin_frontier_ptr_key(rec);
    let frec = CasKey(ContentId::of(BIN_FRONTIER_REC_DOMAIN, frontier_bytes));
    let tag = ReservedTag::Image.tag();
    let already = match lent.pointed(tag, &ptr) {
        Ok(Some(cur)) => cur == frec,
        Ok(None) | Err(LentError::TargetGone { .. }) => false,
        Err(why) => return Err(BootImageError::Cas(why)),
    };
    if !already {
        lent.put(&frec, Namespace::LOCAL, tag, frontier_bytes).map_err(BootImageError::Cas)?;
        lent.point(tag, &ptr, &frec).map_err(BootImageError::Cas)?;
    }
    Ok((ptr, frec))
}

/// Loads the `BZBF01` walk-seed frontier associated with a specific `BZEX01` content record `rec`.
pub(crate) fn load_bin_frontier<'m, D: Driver>(
    lent: &'m Lent<D, StoreAlloc>,
    rec: CasKey,
) -> Result<Option<(CasKey, CasKey, &'m [u8])>, BootImageError> {
    let ptr = bin_frontier_ptr_key(rec);
    let tag = ReservedTag::Image.tag();
    let frec = match lent.pointed(tag, &ptr) {
        Ok(Some(frec)) => frec,
        Ok(None) | Err(LentError::TargetGone { .. }) => return Ok(None),
        Err(why) => return Err(BootImageError::Cas(why)),
    };
    let Some(held) = lent.get(&frec).map_err(BootImageError::Cas)? else {
        return Ok(None);
    };
    if held.tag != tag || CasKey(ContentId::of(BIN_FRONTIER_REC_DOMAIN, held.bytes)) != frec {
        return Err(BootImageError::DigestMismatch);
    }
    Ok(Some((ptr, frec, held.bytes)))
}

/// The image and its walk frontier have a single lifetime under GC.
#[derive(Clone, Copy)]
pub(crate) struct WarmRoot {
    pub(crate) root_id: ContentId,
    pub(crate) keys: [CasKey; 5],
}

pub(crate) struct WarmImage<'m> {
    pub(crate) view: ImageView<'m>,
    pub(crate) frontier: &'m [u8],
    pub(crate) record: CasKey,
    pub(crate) root: WarmRoot,
}

pub(crate) fn load_warm_image<'m, D: Driver>(
    cx: &Cx,
    records_dir: &Dir<ReadWrite>,
    lent: &'m Lent<D, StoreAlloc>,
    key: ImageKey,
    head: StartHead,
    geom: Geometry,
) -> Result<Option<WarmImage<'m>>, BootImageError> {
    let Some((keys, bytes)) = load_cas(lent, key)? else { return Ok(None) };
    let record = keys.record;
    // load_cas authenticated the outer record digest on this immutable slice.
    // Verify its inline extents without hashing the entire record a second time.
    let view = ImageView::verify(bytes)?;
    if view.header.entry_symbol != head.line.symbol.0 || view.header.geometry != geom {
        return Ok(None);
    }
    let Some((ptr, rec, frontier)) = load_bin_frontier(lent, record)? else { return Ok(None) };
    materialize_record(cx, records_dir, record, bytes)?;
    let root = WarmRoot { root_id: key.root_id(), keys: keys.with_companion(ptr, rec) };
    Ok(Some(WarmImage { view, frontier, record, root }))
}

pub(crate) fn save_warm_image<D: Driver>(
    cx: &Cx,
    records_dir: &Dir<ReadWrite>,
    lent: &Lent<D, StoreAlloc>,
    key: ImageKey,
    bytes: &[u8],
    frontier: &[u8],
) -> Result<(CasKey, WarmRoot), BootImageError> {
    let keys = save_cas(lent, key, bytes)?;
    let (ptr, rec) = save_bin_frontier(lent, keys.record, frontier)?;
    materialize_record(cx, records_dir, keys.record, bytes)?;
    Ok((keys.record, WarmRoot { root_id: key.root_id(), keys: keys.with_companion(ptr, rec) }))
}

fn record_path(record: CasKey) -> Result<Path, BootImageError> {
    let name = record_file_name(record);
    let text = core::str::from_utf8(&name).map_err(|_| BootImageError::BadSection { what: "file name not UTF-8" })?;
    Path::new(text).map_err(BootImageError::Path)
}

const BOOT_MODE: Option<FileMode> = match FileMode::new(0o444) {
    Ok(mode) => Some(mode),
    Err(_) => None,
};

#[cfg(test)]
const READ_ONLY: FileMode = match BOOT_MODE {
    Some(mode) => mode,
    None => panic!("invalid boot extent permissions"),
};

fn boot_mode() -> Result<FileMode, BootImageError> {
    BOOT_MODE.ok_or_else(|| BootImageError::BadSection { what: "invalid boot extent permissions" })
}

/// The digest path comes from the authenticated LocalStore manifest. Only borrow the
/// immutable inode for planning. Both parent and launcher authenticate it before use.
fn mapped_record(
    cx: &Cx,
    dir: &Dir<ReadWrite>,
    path: &Path,
    len: u64,
) -> Result<Option<Mapping>, BootImageError> {
    let meta = dir.look(cx, path).map_err(BootImageError::Fs)?;
    match meta.look.kind {
        EntryKind::Gone => return Ok(None),
        EntryKind::File => {}
        EntryKind::Unknown => return Err(BootImageError::BadSection { what: "cannot stat boot extent" }),
        EntryKind::Dir | EntryKind::Link | EntryKind::Other => {
            return Err(BootImageError::BadSection { what: "boot extent is not a regular file" });
        }
    }
    // A writable or truncated copy needs fresh publication from verified bytes.
    if meta.mode & 0o7777 != boot_mode()?.bits() || meta.look.len != len {
        return Ok(None);
    }
    if len < bstd::int::Cast::<usize, u64>::widen(HEADER_LEN) || len > bstd::int::Cast::<usize, u64>::widen(MOST_IMAGE_BYTES) {
        return Err(BootImageError::BadSection { what: "invalid boot extent length" });
    }
    let mapping = dir.map_read(cx, path).map_err(BootImageError::Fs)?;
    if bstd::int::Cast::<usize, u64>::widen(mapping.bytes().len()) != len {
        return Err(BootImageError::DigestMismatch);
    }
    Ok(Some(mapping))
}

/// Stage privately so concurrent publishers never chmod or truncate a live mapping.
/// Order the bytes before rename so a crash cannot expose a torn read-only extent.
fn publish_record(
    cx: &Cx,
    dir: &Dir<ReadWrite>,
    path: &Path,
    bytes: &[u8],
) -> Result<(), BootImageError> {
    blaze_launch_rt::bzex::image_header(bytes).map_err(BootImageError::from_bzex)?;
    let read_only = boot_mode()?;
    let stage = dir.temp_dir(cx, "bzex", Unsynced::No).map_err(|why| match why {
        TempDirError::Fs(why) => BootImageError::Fs(why),
        TempDirError::Name(why) => BootImageError::Path(why),
        TempDirError::Prefix { .. } | TempDirError::Stopped(_) =>
            BootImageError::BadSection { what: "cannot create boot image staging name" },
    })?;
    let staged = stage.path().join(path);
    let published = (|| {
        // Windows requires a writable flush handle and has no SyncDir effect.
        // The full CAS commit owns recovery if the derived mapping disappears
        // or loses its read-only bit. mapped_record rejects either state.
        if cfg!(windows) && !cx.is_simulated() {
            dir.publish_synced(cx, &staged, Content::bytes(bytes))?;
            dir.set_mode(cx, &staged, read_only, Durable::No)?;
            return dir.rename_replacing(cx, &staged, path, Durable::No);
        }
        // Sync bytes and read-only mode together, then the destination name.
        dir.publish_unsynced(cx, &staged, Content::bytes(bytes), Unsynced::No)?;
        dir.set_mode_synced(cx, &staged, read_only)?;
        dir.rename_replacing(cx, &staged, path, Durable::No)?;
        dir.sync_names(cx)
    })();
    let cleanup = stage.finish(cx, RemoveAllOpts {
        limits: WalkLimits { folders: 1, entries: 2, depth: 1 },
        frame: cx.frame(),
    });
    match cleanup {
        Ok(_) => published.map_err(BootImageError::Fs),
        Err(cleanup) => Err(BootImageError::StageCleanup { publish: published.err(), cleanup }),
    }
}

/// `record` is the digest computed for these bytes by save_cas or verified by load_cas.
pub(crate) fn materialize_record(
    cx: &Cx,
    records_dir: &Dir<ReadWrite>,
    record: CasKey,
    bytes: &[u8],
) -> Result<(), BootImageError> {
    let path = record_path(record)?;
    if let Some(mapping) = mapped_record(cx, records_dir, &path, bstd::int::Cast::<usize, u64>::widen(bytes.len()))? {
        // An intact header does not certify the code pages under this name.
        if mapping.bytes() != bytes {
            return Err(BootImageError::DigestMismatch);
        }
        blaze_launch_rt::bzex::image_header(bytes).map_err(BootImageError::from_bzex)?;
    } else {
        publish_record(cx, records_dir, &path, bytes)?;
    }
    Ok(())
}

/// Return the mapping that owns the caller's structural ImageView. A warm hit
/// consults only the pointer and manifest, never the packed CAS image. The caller
/// must verify the record (or reopen an exact checkpoint) before using it.
pub(crate) fn find_and_materialize<D: Driver>(
    cx: &Cx,
    records_dir: &Dir<ReadWrite>,
    lent: &Lent<D, StoreAlloc>,
    key: ImageKey,
) -> Result<Result<(ImageKeys, Mapping), BootImageMissReason>, BootImageError> {
    let (keys, extent) = match local_image(lent, key)? {
        Ok(found) => found,
        Err(reason) => return Ok(Err(reason)),
    };
    let path = record_path(keys.record)?;
    if let Some(mapping) = mapped_record(cx, records_dir, &path, extent.len)? {
        return Ok(Ok((keys, mapping)));
    }
    let Some((_, bytes)) = load_extent(lent, keys, extent)? else {
        return Ok(Err(BootImageMissReason::MissingExtent));
    };
    publish_record(cx, records_dir, &path, bytes)?;
    let Some(mapping) = mapped_record(cx, records_dir, &path, extent.len)? else {
        return Err(BootImageError::BadSection { what: "missing or invalid boot extent after publication" });
    };
    Ok(Ok((keys, mapping)))
}

/// Authenticate the standalone launcher ABI and bundle scope in one pass.
pub(crate) fn set_bundle_flags(bytes: &mut [u8], form: EntryForm, hot: bool) -> Result<(), BootImageError> {
    let entry_flag = match form {
        EntryForm::CMain => blaze_launch::BUNDLE_C_MAIN_IMAGE_FLAG,
        EntryForm::Hosted => blaze_launch::BUNDLE_HOSTED_IMAGE_FLAG,
        EntryForm::Unit | EntryForm::Comptime => 0,
    };
    let flags = entry_flag | if hot { blaze_launch::BUNDLE_HOT_IMAGE_FLAG } else { 0 };
    blaze_launch_rt::bzex::add_bundle_flags(bytes, flags).map_err(BootImageError::from_bzex)
}

#[cfg(test)]
fn read_u32(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().expect("test field"))
}

#[cfg(test)]
mod tests {
    use super::{
        Alloc, BootImageBuild, BootImageError, BootImageMissReason, ByHash, CapVec, CasKey,
        Certificate, CodeStore, CodeSymbol, Content, ContentId, Datum, DatumInput, Durable,
        EntryError, EntryForm, EntryKind, ExtentManifestMode, ExtentRef, FLAG_CLOSED_PREFIX,
        FLAG_HAS_TLS, FLAG_OPT_PROMOTED, FileMode, Front, Geometry, Group, GroupInput, HEADER_LEN,
        ImageKey, ImageView, Isa, LentError, ManifestRole, NONE_U32, Namespace, OWN_CODE, OWN_RELRO,
        OptOverride, ParentError, Path, READ_ONLY, ReservedTag, Row, SLOT_FLAG_NO_TIERUP,
        SLOT_FLAG_OPT, Scratch, Space, StartHead, StoreError, Symbol, Target, UnifiedExtentManifest,
        build_from_groups_with_opt, build_image, build_image_par, find_and_materialize, guard,
        load_cas, manifest_target, materialize_record, probe_cas, read_record, read_u32,
        rebase_buffers, record_file_name, record_path, save_cas,
    };
    use blaze_code::datum::{Datum as CodeDatum, OWN_DATUM, Place as DatumPlace};
    use blaze_code::record::{PositionField, PositionPart, PositionRow, Word};
    use blaze_code::unwind::{Action, Frame as UnwindFrame, Row as UnwindRow};
    use blaze_ladder::code_records::{CodeClass, CodeKey, MemoryStore};
    use blaze_ladder::run::special::EntryLine;
    use blaze_launch::wire::RecordId;
    use blaze_tier::record::{BasicDeclares, Emitted, RecordBytes, Reloc, RelocKind, declare, encoded, seal};
    use crate::run_parent::{Gate, Publication, Start};

    fn make_test_code_record<'a>(
        alloc: Alloc<'a>,
        callee_sym: [u8; 32],
        static_sym: [u8; 32],
        outside_name: &str,
        with_unwind: bool,
        with_position: bool,
    ) -> RecordBytes<'a> {
        let mut rec = Emitted::new_in(alloc);
        // Standard AArch64 prologue (0..8) followed by call/load/relro sites:
        // 0..8:   stp x29, x30, [sp, #-16]!; mov x29, sp
        // 8..20:  adrp x16, #0; ldr x16, [x16, #0]; blr x16   (Call callee)
        // 20..28: adrp x0, #0; ldr x0, [x0, #0]                (Load static)
        // 28..36: adrp x1, #0; add x1, x1, #0                  (Relro)
        // 36..40: ret
        let insts: [u32; 10] = [
            0xa9bf_7bfd, // stp x29, x30, [sp, #-16]!
            0x9100_03fd, // mov x29, sp
            0x9000_0010, // adrp x16, 0
            0xf940_0210, // ldr x16, [x16, #0]
            0xd63f_0200, // blr x16
            0x9000_0000, // adrp x0, 0
            0xf940_0000, // ldr x0, [x0, #0]
            0x9000_0001, // adrp x1, 0
            0x9100_0021, // add x1, x1, #0
            0xd65f_03c0, // ret
        ];
        with alloc = alloc {
            for inst in insts {
                rec.code.extend_from_slice(&inst.to_le_bytes());
            }
            // Relro: 40 bytes = 5 words:
            // [0..8]: OWN_CODE + 4
            // [8..16]: Func(callee) thunk
            // [16..24]: Static(static_sym) + 8
            // [24..32]: Outside(outside_name)
            // [32..40]: position slot (u32 line + u32 col)
            rec.relro.resize(40, 0);
            let t_callee = rec.target(Target { space: Space::Func, symbol: CodeSymbol(callee_sym) });
            let t_static = rec.target(Target { space: Space::Static, symbol: CodeSymbol(static_sym) });
            let t_outside = rec.outside(outside_name);
            rec.relocs.push(Reloc { at: 8, in_relro: false, kind: RelocKind::GotPage21, target: t_callee, addend: 0 });
            rec.relocs.push(Reloc { at: 12, in_relro: false, kind: RelocKind::GotPageOff12, target: t_callee, addend: 0 });
            rec.relocs.push(Reloc { at: 20, in_relro: false, kind: RelocKind::GotPage21, target: t_static, addend: 0 });
            rec.relocs.push(Reloc { at: 24, in_relro: false, kind: RelocKind::GotPageOff12, target: t_static, addend: 0 });
            rec.relocs.push(Reloc { at: 28, in_relro: false, kind: RelocKind::Page21, target: OWN_RELRO, addend: 0 });
            rec.relocs.push(Reloc { at: 32, in_relro: false, kind: RelocKind::PageOff12 { scale: 0 }, target: OWN_RELRO, addend: 0 });
            rec.words.push(Word { at: 0, target: OWN_CODE, addend: 4 });
            rec.words.push(Word { at: 8, target: t_callee, addend: 0 });
            rec.words.push(Word { at: 16, target: t_static, addend: 8 });
            rec.words.push(Word { at: 24, target: t_outside, addend: 0 });
            if with_position {
                rec.position_slots.push(PositionRow { part: PositionPart::Relro, at: 32, item: 7, site: 1, field: PositionField::Line });
                rec.position_slots.push(PositionRow { part: PositionPart::Relro, at: 36, item: 7, site: 1, field: PositionField::Col });
            }
            if with_unwind {
                rec.unwind_frame = Some(UnwindFrame::PLAIN);
                rec.unwind.push(UnwindRow { start: 8, len: 12, landing: 36, action: Action::Cleanup });
            }
        }
        declare(&mut rec, &BasicDeclares).expect("declared code record");
        encoded(&seal(rec).expect("sealed code record"), alloc)
    }

    fn make_test_datum<'a>(alloc: Alloc<'a>, place: DatumPlace, fn_sym: [u8; 32]) -> Scratch<'a, u8> {
        let mut d = CodeDatum::new_in(place, 3, alloc);
        match place {
            DatumPlace::Zeroed { .. } => {}
            DatumPlace::ReadOnly | DatumPlace::Writable => {
                with alloc = alloc {
                    d.bytes.resize(16, 0);
                    let t_fn = d.target(Target { space: Space::Func, symbol: CodeSymbol(fn_sym) });
                    d.words.push(Word { at: 0, target: OWN_DATUM, addend: 8 });
                    d.words.push(Word { at: 8, target: t_fn, addend: 0 });
                }
            }
        }
        let mut out = with alloc = alloc { Scratch::new() };
        d.seal().expect("sealed datum").encode(&mut (&mut *out, alloc));
        out
    }

    fn inline_rodata_record(alloc: Alloc<'_>) -> RecordBytes<'_> {
        let mut rec = Emitted::new_in(alloc);
        with alloc = alloc {
            rec.code.extend_from_slice(&0x5280_0540u32.to_le_bytes()); // mov w0, #42
            rec.code.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); // ret
            rec.code.extend_from_slice(b"src/lib.rs\0");
        }
        rec.unwind_frame = Some(UnwindFrame::PLAIN);
        declare(&mut rec, &BasicDeclares).expect("declare inline data record");
        encoded(&seal(rec).expect("seal inline data record"), alloc)
    }

    fn test_group<'a>(symbol: [u8; 32], code_bytes: &'a [u8], datums: &'a [DatumInput<'a>]) -> GroupInput<'a> {
        GroupInput {
            symbol,
            record_id: blaze_blake3::hash(code_bytes),
            code_bytes,
            proof: None,
            values: &[],
            datums,
            names_tls_desc: false,
            slot_flags: 0,
        }
    }

    #[test]
    fn static_calls_pack_bound_bodies_without_renumbering_slots() {
        let alloc = blaze_own::testing::heap().alloc();
        let caller_symbol = [1; 32];
        let cold = [2; 32];
        let entry = [3; 32];
        let rw = [4; 32];
        let personality = [5; 32];
        let caller = make_test_code_record(alloc, entry, rw, "write", true, false);
        let leaf = inline_rodata_record(alloc);
        let data = make_test_datum(alloc, DatumPlace::Writable, cold);
        let datums = [DatumInput { symbol: rw, bytes: &data }];
        let groups = [
            test_group(cold, leaf.as_slice(), &[]),
            GroupInput { names_tls_desc: true, ..test_group(caller_symbol, caller.as_slice(), &datums) },
            test_group(entry, leaf.as_slice(), &[]),
        ];
        let head = StartHead {
            line: EntryLine { form: EntryForm::CMain, symbol: CodeSymbol(entry) },
            personality: Some(CodeSymbol(personality)),
        };
        let geom = Geometry::for_page_size(16_384).expect("16K geometry");
        let build = || {
            let mut image = with alloc = alloc { Scratch::new() };
            build_image(head, &groups, geom, false, alloc, &mut image).expect("build image");
            image
        };
        let image = build();
        assert_eq!(image.as_slice(), build().as_slice());
        let view = ImageView::verify(&image).expect("verify ordered image");
        assert_eq!(view.slot_count(), 5);
        assert_eq!(view.header.entry_symbol, entry);
        assert_eq!(view.header.personality_slot, 1);
        assert_eq!((view.slot(1).symbol, view.slot(1).code_off), (personality, NONE_U32));
        assert_eq!(view.header.tls_ender_slot, 2);
        assert_eq!(view.slot(2).symbol, blaze_ladder::tls_index::tls_ender_symbol().0);
        assert_eq!(view.slot(2).code_off, NONE_U32);
        assert_eq!(view.unwind_count(), 3);
        let base = 0x1_0000_0000u64;
        let mut area = with alloc = alloc { guard(CapVec::from_elem(0u8, view.area_bytes().len()), alloc) };
        let area = area.0.as_mut_slice();
        rebase_buffers(&view, base, 0, &[0x2000], area, &mut [0; 16]).expect("rebase ordered image");
        // 40-byte caller, then two 19-byte leaves, all 16-byte aligned.
        for (i, (slot, group, off)) in [(4, 1, 0), (0, 2, 48), (3, 0, 80)].into_iter().enumerate() {
            let row = view.slot(slot);
            assert_eq!(row.symbol, groups[group].symbol);
            assert_eq!(row.record_id, groups[group].record_id);
            assert_eq!(row.code_off, off);
            let span = view.unwind_span(i);
            assert_eq!(usize::try_from(span.slot).expect("span slot"), slot);
            assert_eq!((span.code_lo_off, span.code_hi_off), (off, off + row.code_len));
            let cie = usize::try_from(span.eh_at_off).expect("CIE offset");
            let fde = cie + 4 + usize::try_from(read_u32(area, cie)).expect("CIE size");
            let pc = base + u64::from(geom.area_start) + u64::from(off);
            assert_eq!(&area[fde + 8..fde + 16], &pc.to_le_bytes());
        }
        let relro = usize::try_from(view.slot(4).relro_off).expect("relro offset");
        assert_eq!(&area[relro + 8..relro + 16], &(base + geom.thunk_off(0)).to_le_bytes());
    }

    #[test]
    fn inline_rodata_preserves_raw_unwind_ranges_and_aligns_the_next_entry() {
        let frame = bstd::mem::Frame::new(bstd::mem::Tag::Other).expect("frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let code = inline_rodata_record(alloc);
        let groups = [test_group([1; 32], code.as_slice(), &[]), test_group([2; 32], code.as_slice(), &[])];
        let head = StartHead {
            line: EntryLine { form: EntryForm::CMain, symbol: CodeSymbol(groups[0].symbol) },
            personality: None,
        };
        let geom = Geometry::for_page_size(16_384).expect("16K geometry");
        let mut image = with alloc = alloc { Scratch::new() };
        build_image(head, &groups, geom, false, alloc, &mut image).expect("build image");
        let view = ImageView::verify(&image).expect("verify inline data image");
        assert_eq!(view.header.code_exec_len, 64);
        assert_eq!(view.slot_count(), 2);
        assert_eq!(view.unwind_count(), 2);
        let area = view.area_bytes();
        for (i, start) in [0u32, 32].into_iter().enumerate() {
            let slot = view.slot(i);
            assert_eq!((slot.code_off, slot.code_len), (start, 19));
            let span = view.unwind_span(i);
            assert_eq!(usize::try_from(span.slot).expect("slot"), i);
            assert_eq!((span.code_lo_off, span.code_hi_off), (start, start + 19));
            let tail = usize::try_from(start).expect("entry") + 8;
            assert_eq!(&area[tail..tail + 11], b"src/lib.rs\0");
            let cie = usize::try_from(span.eh_at_off).expect("CIE offset");
            let fde = cie + 4 + usize::try_from(read_u32(area, cie)).expect("CIE size");
            assert_eq!(&area[fde + 16..fde + 24], &19u64.to_le_bytes(), "FDE pc_range");
        }
    }

    #[test]
    fn decode_reports_an_earlier_groups_bad_datum_before_later_bad_code() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let code = inline_rodata_record(alloc);
        let datums = [DatumInput { symbol: [3; 32], bytes: &[] }];
        let groups = [test_group([1; 32], code.as_slice(), &datums), test_group([2; 32], &[], &[])];
        let head = StartHead {
            line: EntryLine { form: EntryForm::CMain, symbol: CodeSymbol(groups[0].symbol) },
            personality: None,
        };
        let geom = Geometry::for_page_size(16_384).expect("16K geometry");
        let mut image = with alloc = alloc { Scratch::new() };
        match bstd::test::expect_err(build_image(head, &groups, geom, false, alloc, &mut image)) {
            BootImageError::DecodeDatum { symbol, .. } => assert_eq!(symbol, datums[0].symbol),
            other => panic!("expected a bad datum, got {other:?}"),
        }
        assert!(image.is_empty());
    }

    #[test]
    fn parallel_image_matches_serial_placement_and_outside_order() {
        use bstd::io::{Io, Limits, SimWorld};

        let frame = bstd::mem::Frame::new(bstd::mem::Tag::Other).expect("frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();
        let entry = [1; 32];
        let rw = [2; 32];
        let code = inline_rodata_record(alloc);
        // Leave a gap in the EH rows between two entries with unwind data.
        let read = make_test_code_record(alloc, entry, rw, "read", false, false);
        let write = make_test_code_record(alloc, entry, rw, "write", true, false);
        let writable = make_test_datum(alloc, DatumPlace::Writable, entry);
        let zero = make_test_datum(alloc, DatumPlace::Zeroed { len: 64 }, entry);
        // Visit weak "write" before either group, then promote it in the last group.
        let mut ro = CodeDatum::new_in(DatumPlace::ReadOnly, 3, alloc);
        with alloc = alloc {
            ro.bytes.resize(8, 0);
            let target = ro.weak_outside("write");
            ro.words.push(Word { at: 0, target, addend: 0 });
        }
        let mut readonly = with alloc = alloc { Scratch::new() };
        ro.seal().expect("seal weak datum").encode(&mut (&mut *readonly, alloc));
        let datums = [
            DatumInput { symbol: rw, bytes: &writable },
            DatumInput { symbol: [3; 32], bytes: &zero },
            DatumInput { symbol: [4; 32], bytes: &readonly },
        ];
        let groups = [
            test_group(entry, code.as_slice(), &[]),
            test_group([5; 32], read.as_slice(), &datums),
            test_group([6; 32], write.as_slice(), &datums),
        ];
        let head = StartHead {
            line: EntryLine { form: EntryForm::CMain, symbol: CodeSymbol(entry) },
            personality: Some(CodeSymbol([7; 32])),
        };
        let geom = Geometry::for_page_size(16_384).expect("16K geometry");
        let mut serial = with alloc = alloc { Scratch::new() };
        build_image(head, &groups, geom, false, alloc, &mut serial).expect("serial image");
        let view = ImageView::verify(&serial).expect("verify serial image");
        assert_eq!(view.static_count(), 3);
        assert_eq!(view.unwind_count(), 2);
        let mut framed = [0, 3];
        framed.sort_unstable_by_key(|&slot| view.slot(slot).code_off);
        for (i, slot) in framed.into_iter().enumerate() {
            assert_eq!(usize::try_from(view.unwind_span(i).slot).expect("span slot"), slot);
            assert_eq!(view.unwind_span(i).code_lo_off, view.slot(slot).code_off);
        }
        assert_eq!(view.outside_count(), 2);
        let first = view.outside_entry(0).expect("first outside");
        assert_eq!(view.outside_name(first), Some("write"));
        assert!(!first.weak);
        assert_eq!(view.outside_name(view.outside_entry(1).expect("second outside")), Some("read"));
        let shared = blaze_own::testing::heap().shared();
        let io = Io::simulated(SimWorld::new(707, Limits::USUAL));
        let zeros = [DatumInput { symbol: rw, bytes: &zero }];
        let zeroed_only = [test_group(entry, read.as_slice(), &zeros)];
        for width in [2, 4] {
            io.with_test_workers(core::num::NonZeroU32::new(width).expect("worker count"), |cx| {
                assert_eq!(cx.workers(), width);
                let workers = (crate::store::CxPar::new(cx), shared);
                let mut attempted = [false; 4];
                let failed = super::place_rows(&mut attempted, shared.local(), Some(&workers), |i, seen, _| {
                    *seen = true;
                    Err(BootImageError::MissingOutsideName { symbol: [u8::try_from(i).expect("row index"); 32] })
                });
                match bstd::test::expect_err(failed) {
                    BootImageError::MissingOutsideName { symbol } => assert_eq!(symbol, [0; 32]),
                    other => panic!("unexpected placement failure: {other:?}"),
                }
                assert_eq!(attempted, [true, width == 4, true, width == 4]);
                let mut parallel = with alloc = shared.local() { Scratch::new() };
                build_image_par(head, &groups, geom, false, shared, cx, &mut parallel).expect("parallel image");
                assert_eq!(parallel.as_slice(), serial.as_slice(), "{width} workers");
                for subset in [&groups[..0], &groups[..1], &zeroed_only[..]] {
                    let mut expected = with alloc = alloc { Scratch::new() };
                    build_image(head, subset, geom, true, alloc, &mut expected).expect("serial prefix");
                    parallel.clear();
                    build_image_par(head, subset, geom, true, shared, cx, &mut parallel).expect("parallel prefix");
                    assert_eq!(parallel.as_slice(), expected.as_slice(), "{width} workers, {} groups", subset.len());
                    ImageView::verify(&parallel).expect("verify sparse prefix");
                }
            });
        }
    }

    #[test]
    fn abs64_relocations_and_words_each_rebase_once() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut rec = Emitted::new_in(alloc);
        with alloc = alloc {
            rec.code.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); // ret
            rec.relro.resize(24, 0);
            let outside = rec.outside("write");
            rec.relocs.push(Reloc { at: 0, in_relro: true, kind: RelocKind::Abs64, target: OWN_RELRO, addend: 8 });
            rec.words.push(Word { at: 8, target: OWN_CODE, addend: 0 });
            rec.relocs.push(Reloc { at: 16, in_relro: true, kind: RelocKind::Abs64, target: outside, addend: 0 });
        }
        declare(&mut rec, &BasicDeclares).expect("declare Abs64 record");
        let bytes = encoded(&seal(rec).expect("seal Abs64 record"), alloc);
        let group = test_group([1; 32], bytes.as_slice(), &[]);
        let head = StartHead {
            line: EntryLine { form: EntryForm::Unit, symbol: CodeSymbol(group.symbol) },
            personality: None,
        };
        let geom = Geometry::for_page_size(16_384).expect("geometry");
        let mut image = with alloc = alloc { Scratch::new() };
        build_image(head, &[group], geom, false, alloc, &mut image).expect("build Abs64 image");
        let view = ImageView::verify(&image).expect("verify Abs64 image");
        assert_eq!(view.fix_count(), 3);
        let base = 0x1_0000_0000u64;
        let write = 0x2_0000_0000u64;
        let mut area = with alloc = alloc { guard(CapVec::from_elem(0u8, view.area_bytes().len()), alloc) };
        let area = area.0.as_mut_slice();
        rebase_buffers(&view, base, 0, &[write], area, &mut []).expect("rebase Abs64 image");
        let off = view.slot(0).relro_off;
        let start = usize::try_from(off).expect("relro offset");
        let code = base + u64::from(geom.area_start);
        assert_eq!(&area[start..start + 8], &(code + u64::from(off) + 8).to_le_bytes());
        assert_eq!(&area[start + 8..start + 16], &code.to_le_bytes());
        assert_eq!(&area[start + 16..start + 24], &write.to_le_bytes());
    }

    #[test]
    fn round_trip_verify_determinism_and_rebase() {
        let frame = bstd::mem::Frame::with_reserve(1 << 22, bstd::mem::Tag::Other).expect("frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        let entry_sym = [0x11u8; 32];
        let pers_sym = [0x22u8; 32];
        let callee_sym = [0x33u8; 32];
        let ro_sym = [0x44u8; 32];
        let rw_sym = [0x55u8; 32];
        let zero_sym = [0x66u8; 32];

        let code_bytes = make_test_code_record(alloc, callee_sym, rw_sym, "write", true, true);
        let code_id = blaze_blake3::hash(code_bytes.as_slice());
        let ro_bytes = make_test_datum(alloc, DatumPlace::ReadOnly, callee_sym);
        let rw_bytes = make_test_datum(alloc, DatumPlace::Writable, entry_sym);
        let zero_bytes = make_test_datum(alloc, DatumPlace::Zeroed { len: 64 }, entry_sym);

        let pos_values = [42, 0, 0, 0, 9, 0, 0, 0];
        let datums = [
            DatumInput { symbol: ro_sym, bytes: &ro_bytes },
            DatumInput { symbol: rw_sym, bytes: &rw_bytes },
            DatumInput { symbol: zero_sym, bytes: &zero_bytes },
        ];
        let groups = [GroupInput {
            symbol: entry_sym,
            record_id: code_id,
            code_bytes: code_bytes.as_slice(),
            proof: None,
            values: &pos_values,
            datums: &datums,
            names_tls_desc: false,
            slot_flags: 0,
        }];
        let head = StartHead {
            line: EntryLine { form: EntryForm::CMain, symbol: CodeSymbol(entry_sym) },
            personality: Some(CodeSymbol(pers_sym)),
        };
        let geom = Geometry::for_page_size(16_384).expect("16K geometry");

        let mut img_a = with alloc = alloc { Scratch::new() };
        build_image(head, &groups, geom, false, alloc, &mut img_a).expect("build A");
        let mut img_b = with alloc = alloc { Scratch::new() };
        with alloc = alloc { img_b.extend_from_slice(b"prefix"); }
        build_image(head, &groups, geom, false, alloc, &mut img_b).expect("build B");
        let (before, appended) = img_b.as_slice().split_at(b"prefix".len());
        assert_eq!(before, b"prefix");
        assert_eq!(img_a.as_slice(), appended, "manifest offsets are relative to the image");
        let graph = UnifiedExtentManifest::decode(appended).expect("authenticated boot prefix");
        assert_eq!(graph.header.mode, ExtentManifestMode::InlineStream);
        assert_eq!(graph.header.role, ManifestRole::BootImage);
        assert_eq!(graph.header.prefix_len, HEADER_LEN);

        let view = ImageView::verify(&img_a).expect("verify digest & structure");
        assert_eq!(view.header.content_digest, graph.header.root);
        assert_eq!(view.header.entry_symbol, entry_sym);
        assert_eq!(view.header.geometry, geom);
        assert_eq!(view.header.personality_slot, 1);
        assert_eq!(view.slot_count(), 3, "entry, personality, callee");
        assert_eq!(view.slot(0).code_off, 0);
        assert_eq!(view.slot(1).code_off, NONE_U32, "personality stays stubbed");
        assert_eq!(view.slot(2).code_off, NONE_U32, "unplaced callee stays stubbed");
        assert_eq!(view.static_count(), 3);
        assert_eq!(view.outside_count(), 1);
        assert_eq!(view.outside_name(view.outside_entry(0).expect("outside 0")), Some("write"));
        assert_eq!(view.unwind_count(), 1);
        assert!(view.header.data_reserved_len >= view.header.data_bytes_len + 64, "zeroed static reserved without disk bytes");

        // Verify rebase determinism at two arbitrary runtime bases.
        let code_base = 0x0000_0001_2000_0000u64;
        let data_base = 0x0000_0002_4000_0000u64;
        let write_addr = 0x0000_7fff_dead_beefu64;
        let mut area_1 = with alloc = alloc { guard(CapVec::from_elem(0u8, view.area_bytes().len()), alloc) };
        let area_1 = area_1.0.as_mut_slice();
        let mut data_1 = with alloc = alloc { guard(CapVec::from_elem(0u8, view.data_bytes().len()), alloc) };
        let data_1 = data_1.0.as_mut_slice();
        rebase_buffers(&view, code_base, data_base, &[write_addr], area_1, data_1).expect("rebase 1");
        let mut area_2 = with alloc = alloc { guard(CapVec::from_elem(0u8, view.area_bytes().len()), alloc) };
        let area_2 = area_2.0.as_mut_slice();
        let mut data_2 = with alloc = alloc { guard(CapVec::from_elem(0u8, view.data_bytes().len()), alloc) };
        let data_2 = data_2.0.as_mut_slice();
        rebase_buffers(&view, code_base, data_base, &[write_addr], area_2, data_2).expect("rebase 2");
        assert_eq!(area_1, area_2);
        assert_eq!(data_1, data_2);

        // Check rebased relro words directly.
        let relro_off = usize::try_from(view.slot(0).relro_off).expect("relro_off");
        let read_u64 = |buf: &[u8], at: usize| u64::from_le_bytes(buf[at..at + 8].try_into().expect("8 bytes"));
        let expected_own_code = code_base + u64::from(geom.area_start) + 4;
        let expected_callee_thunk = code_base + geom.thunk_off(2);
        let rw_static = view.static_entry(1).expect("rw static");
        let expected_rw_plus_8 = data_base + u64::from(rw_static.off) + 8;
        assert_eq!(read_u64(area_1, relro_off), expected_own_code);
        assert_eq!(read_u64(area_1, relro_off + 8), expected_callee_thunk);
        assert_eq!(read_u64(area_1, relro_off + 16), expected_rw_plus_8);
        assert_eq!(read_u64(area_1, relro_off + 24), write_addr);
        assert_eq!(read_u32(area_1, relro_off + 32), 42, "source line preserved");
        assert_eq!(read_u32(area_1, relro_off + 36), 9, "source col preserved");

        // Check rebased writable datum words.
        let rw_off = usize::try_from(rw_static.off).expect("rw_off");
        assert_eq!(read_u64(data_1, rw_off), data_base + u64::from(rw_static.off) + 8);
        assert_eq!(read_u64(data_1, rw_off + 8), code_base + geom.thunk_off(0));

        // Corruption detection: flipping a byte in the payload must fail digest verify.
        let mut corrupt = with alloc = alloc { guard(CapVec::from_slice(&img_a), alloc) };
        let corrupt = corrupt.0.as_mut_slice();
        let last = corrupt.len() - 1;
        corrupt[last] ^= 0xff;
        let error = bstd::test::expect_err(ImageView::verify(corrupt));
        match error {
            BootImageError::DigestMismatch => {}
            error => panic!("expected DigestMismatch, got {error:?}"),
        }
    }

    #[test]
    fn closed_prefix_keeps_workspace_entry_stubbed() {
        let frame = bstd::mem::Frame::with_reserve(1 << 21, bstd::mem::Tag::Other).expect("frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        let workspace_entry = [0xaa; 32];
        let closed_fn = [0xbb; 32];
        let closed_static = [0xcc; 32];
        let code_bytes = make_test_code_record(alloc, workspace_entry, closed_static, "getpid", false, false);
        let ro_bytes = make_test_datum(alloc, DatumPlace::ReadOnly, closed_fn);
        let datums = [DatumInput { symbol: closed_static, bytes: &ro_bytes }];
        let groups = [GroupInput {
            symbol: closed_fn,
            record_id: blaze_blake3::hash(code_bytes.as_slice()),
            code_bytes: code_bytes.as_slice(),
            proof: None,
            values: &[],
            datums: &datums,
            names_tls_desc: false,
            slot_flags: 0,
        }];
        let head = StartHead {
            line: EntryLine { form: EntryForm::Unit, symbol: CodeSymbol(workspace_entry) },
            personality: None,
        };
        let geom = Geometry::for_page_size(4096).expect("4K geometry");
        let mut img = with alloc = alloc { Scratch::new() };
        build_image(head, &groups, geom, true, alloc, &mut img).expect("closed prefix image");
        let view = ImageView::verify(&img).expect("verified");
        assert_ne!(view.header.flags & FLAG_CLOSED_PREFIX, 0);
        assert_eq!(view.slot(0).symbol, workspace_entry);
        assert_eq!(view.slot(0).code_off, NONE_U32, "workspace entry must remain stubbed in closed prefix");
        assert_eq!(view.slot(1).symbol, closed_fn);
        assert_ne!(view.slot(1).code_off, NONE_U32, "closed dependency fn is pre-placed");
    }

    #[test]
    fn tls_image_places_descriptor_and_index_words_in_reserved_tail() {
        let frame = bstd::mem::Frame::with_reserve(1 << 21, bstd::mem::Tag::Other).expect("frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        let entry_sym = [0x12u8; 32];
        let tls_sym = [0x34u8; 32];
        let mut rec = Emitted::new_in(alloc);
        let insts: [u32; 5] = [
            0xa9bf_7bfd,
            0x9100_03fd,
            0x9000_0000, // adrp x0, 0 (Load Space::Tls index word)
            0xf940_0000, // ldr x0, [x0, #0]
            0xd65f_03c0, // ret
        ];
        with alloc = alloc {
            for inst in insts {
                rec.code.extend_from_slice(&inst.to_le_bytes());
            }
            let t_tls = rec.target(Target { space: Space::Tls, symbol: CodeSymbol(tls_sym) });
            rec.relocs.push(Reloc { at: 8, in_relro: false, kind: RelocKind::GotPage21, target: t_tls, addend: 0 });
            rec.relocs.push(Reloc { at: 12, in_relro: false, kind: RelocKind::GotPageOff12, target: t_tls, addend: 0 });
        }
        declare(&mut rec, &BasicDeclares).expect("declared");
        let code_bytes = encoded(&seal(rec).expect("sealed"), alloc);

        let mut tpl = CodeDatum::new_in(DatumPlace::ReadOnly, 3, alloc);
        with alloc = alloc { tpl.bytes.extend_from_slice(&42u64.to_le_bytes()); }
        let mut tpl_bytes = with alloc = alloc { Scratch::new() };
        tpl.seal().expect("sealed tpl").encode(&mut (&mut *tpl_bytes, alloc));

        let datums = [DatumInput { symbol: tls_sym, bytes: &tpl_bytes }];
        let groups = [GroupInput {
            symbol: entry_sym,
            record_id: blaze_blake3::hash(code_bytes.as_slice()),
            code_bytes: code_bytes.as_slice(),
            proof: None,
            values: &[],
            datums: &datums,
            names_tls_desc: true,
            slot_flags: 0,
        }];
        let head = StartHead {
            line: EntryLine { form: EntryForm::Unit, symbol: CodeSymbol(entry_sym) },
            personality: None,
        };
        let geom = Geometry::for_page_size(16_384).expect("16K geometry");
        let mut img = with alloc = alloc { Scratch::new() };
        build_image(head, &groups, geom, false, alloc, &mut img).expect("tls image");
        let view = ImageView::verify(&img).expect("verified tls image");
        assert_ne!(view.header.flags & FLAG_HAS_TLS, 0);
        assert_eq!(view.tls_var_count(), 1);
        assert_eq!(view.header.tls_desc_static_index, view.header.static_count - 1);
        assert!(view.header.tls_desc_area_off >= view.header.area_bytes_len);
        assert_eq!(view.tls_var(0).symbol, tls_sym);
        assert_eq!(view.tls_var(0).var_index, 0);
        assert!(view.header.area_reserved_len >= view.tls_var(0).index_word_off + 8);
    }

    struct DummyFront;
    impl Publication for DummyFront {
        fn for_publication(&mut self, _: [u8; 32], _: &[u8], _: bool, _: &mut blaze_ladder::Covariant<'_, CapVec<u8>>) -> Result<bool, ParentError> {
            unreachable!("image construction reads the start list's resolved position values")
        }
    }
    struct DummyStart;
    impl Start for DummyStart {
        fn head(&self) -> StartHead { unreachable!() }
        fn root_count(&self) -> usize { 0 }
        fn root_row(&self, _: usize) -> (blaze_typeck::ItemKey, &[u8]) { unreachable!() }
        fn maker_entry(&self) -> Option<blaze_typeck::ItemKey> { None }
        fn special(&self, _: &CodeSymbol, _: &blaze_ladder::code_records::Builder, _: &mut dyn CodeStore, _: Alloc<'_>) -> Result<Option<blaze_ladder::run::special::SpecialMade>, ParentError> {
            Ok(None)
        }
    }
    struct DummyIds;
    impl blaze_ladder::body_ids::BodyIds for DummyIds {
        fn body_check(&self, _: blaze_typeck::ItemKey) -> Option<blaze_ladder::body_ids::BodyId<'_>> { None }
        fn crate_fact(&self, _: blaze_typeck::ItemKey) -> Option<blaze_ladder::body_ids::Read> { None }
        fn today(&self, _: &[u8; 32]) -> Option<[u8; 32]> { None }
        fn class(&self, _: blaze_typeck::ItemKey) -> CodeClass { CodeClass::Program }
    }
    impl Gate for DummyIds {
        fn runnable(&self, _: blaze_typeck::ItemKey) -> Result<crate::run_ids::Runnable, crate::run_ids::NotRunnable> {
            unreachable!()
        }
    }
    struct DummyMaker;
    impl blaze_ladder::body_ids::Make for DummyMaker {
        type Error = blaze_ladder::run::RunError;
        type Grant = crate::code_pool::PoolGrant<crate::run_ids::Runnable>;
        fn make(&mut self, _: &Self::Grant, _: blaze_typeck::ItemKey, _: &[u8], _: &mut blaze_ladder::body_ids::EntryBuffer<'_>) -> Result<(), Self::Error> {
            unreachable!()
        }
        fn make_static(&mut self, _: &Self::Grant, _: blaze_typeck::ItemKey, _: &mut blaze_ladder::body_ids::EntryBuffer<'_>) -> Result<(), Self::Error> {
            unreachable!()
        }
        fn make_thread_local(&mut self, _: &Self::Grant, _: blaze_typeck::ItemKey, _: &mut blaze_ladder::body_ids::EntryBuffer<'_>) -> Result<(), Self::Error> {
            unreachable!()
        }
        fn verify(&mut self, _: blaze_typeck::ItemKey, _: &[u8], _: &[u8]) -> Result<Option<blaze_ladder::code_records::reads::Verdict>, Self::Error> {
            Ok(None)
        }
    }
    impl Front for DummyFront {
        type Start = DummyStart;
        type Ids = DummyIds;
        type Maker = DummyMaker;
        fn start(&mut self) -> Result<Self::Start, ParentError> { Ok(DummyStart) }
        fn ids(&mut self) -> Result<Self::Ids, ParentError> { Ok(DummyIds) }
        fn maker(&mut self, _: &Self::Start, _: &Self::Ids) -> Result<Self::Maker, ParentError> { Ok(DummyMaker) }
        fn form(&self) -> &dyn blaze_ladder::body_ids::Form { &crate::run_bytes::RawRecordForm }
        fn record_of<'e>(&self, entry: &'e [u8]) -> Result<&'e [u8], EntryError> { Ok(entry) }
    }

    fn return_constant(alloc: Alloc<'_>, value: u16) -> RecordBytes<'_> {
        let mut rec = Emitted::new_in(alloc);
        with alloc = alloc {
            rec.code.extend_from_slice(&(0xd280_0000 | (u32::from(value) << 5)).to_le_bytes()); // mov x0, #value
            rec.code.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); // ret
        }
        declare(&mut rec, &BasicDeclares).expect("declare constant function");
        encoded(&seal(rec).expect("seal constant function"), alloc)
    }

    #[test]
    fn opt_override_supersedes_o0_and_sets_flag() {
        let frame = bstd::mem::Frame::with_reserve(1 << 21, bstd::mem::Tag::Other).expect("frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        let hot_sym = [0x11u8; 32];
        let cold_sym = [0x22u8; 32];

        let o0_hot_bytes = return_constant(alloc, 0);
        let o0_hot_id = blaze_blake3::hash(o0_hot_bytes.as_slice());
        let opt_hot_bytes = return_constant(alloc, 42);
        let opt_hot_id = blaze_blake3::hash(opt_hot_bytes.as_slice());
        let o0_cold_bytes = return_constant(alloc, 1);
        let o0_cold_id = blaze_blake3::hash(o0_cold_bytes.as_slice());

        let mut store = MemoryStore::new_in(alloc);
        let key_hot = CodeKey(ContentId([0xA1; 32]));
        let key_cold = CodeKey(ContentId([0xA2; 32]));
        store.put(CodeClass::Program, key_hot, o0_hot_bytes.as_slice()).expect("put hot");
        store.put(CodeClass::Program, key_cold, o0_cold_bytes.as_slice()).expect("put cold");

        let groups = [
            Group::code(Row {
                symbol: blaze_launch::wire::run::Symbol(hot_sym),
                key: key_hot,
                record: RecordId(o0_hot_id),
            }),
            Group::code(Row {
                symbol: blaze_launch::wire::run::Symbol(cold_sym),
                key: key_cold,
                record: RecordId(o0_cold_id),
            }),
        ];
        let head = StartHead {
            line: EntryLine { form: EntryForm::Unit, symbol: CodeSymbol(hot_sym) },
            personality: None,
        };
        let geom = Geometry::for_page_size(16_384).expect("16K geometry");

        let mut opt_map: ByHash<[u8; 32], OptOverride<'_>, Alloc<'_>> = ByHash::new_in(alloc);
        opt_map.insert(
            hot_sym,
            OptOverride::new(
                groups[0].code, &[], read_record(opt_hot_bytes.as_slice()).expect("hot code").verified_bytes(), &[],
            ),
        );

        let mut img = with alloc = alloc { Scratch::new() };
        let built = build_from_groups_with_opt(
            head,
            groups.iter().copied(),
            &DummyFront,
            &store,
            Some(&opt_map),
            None,
            geom,
            false,
            alloc,
            &mut img,
        )
        .expect("build with opt");
        assert!(built.built);
        assert_eq!(built.omitted, 0);
        let view = ImageView::verify(&img).expect("verify opt BZEX01");
        assert_ne!(view.header.flags & FLAG_OPT_PROMOTED, 0, "FLAG_OPT_PROMOTED must be set");
        assert_eq!(view.header.opt_slot_count, 1, "opt_slot_count must equal 1");
        assert_ne!(view.header.opt_digest, [0u8; 32], "opt_digest must be populated");
        assert_eq!(view.slot(0).symbol, hot_sym);
        assert_eq!(view.slot(0).record_id, opt_hot_id, "hot symbol must embed opt record_id");
        assert_ne!(view.slot(0).flags & SLOT_FLAG_OPT, 0, "hot slot must carry SLOT_FLAG_OPT");
        assert_eq!(
            &view.area_bytes()[0..4],
            &0xd280_0540u32.to_le_bytes(),
            "hot symbol must embed opt machine code bytes",
        );
        assert_eq!(view.slot(1).symbol, cold_sym);
        assert_eq!(view.slot(1).record_id, o0_cold_id, "cold symbol stays on -O0 record");
        assert_eq!(view.slot(1).flags & SLOT_FLAG_OPT, 0, "cold slot must NOT carry SLOT_FLAG_OPT");
    }

    #[test]
    fn partial_boot_reopens_only_the_admitted_groups_after_commit() {
        use blaze_cas::plain::Settings;
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use bstd::io::{Io, Limits, SimWorld};
        use crate::run_bytes::{VTABLE_OF, pointer};
        use crate::start_list;
        use crate::store::plain_place::{Facts, config, open};

        let alloc = blaze_own::testing::heap().alloc();
        let mut store = MemoryStore::new_in(alloc);
        let code = inline_rodata_record(alloc);
        let live = Row { symbol: Symbol([1; 32]), key: CodeKey(ContentId([2; 32])), record: RecordId(blaze_blake3::hash(code.as_slice())) };
        let stale = Row { symbol: Symbol([3; 32]), key: CodeKey(ContentId([4; 32])), record: RecordId([5; 32]) };
        let missing = Group::code(stale);
        let good = Group::code(live);
        let head = StartHead { line: EntryLine { form: EntryForm::Unit, symbol: CodeSymbol(live.symbol.0) }, personality: None };
        let geom = Geometry::for_page_size(16_384).expect("geometry");
        let isa = Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: blaze_emit::Os::MacOs };
        store.put(CodeClass::Program, live.key, code.as_slice()).expect("put baseline");
        let mut refused = with alloc = alloc { Scratch::new() };
        let empty = build_from_groups_with_opt(
            head, core::iter::empty(), &DummyFront, &store, None, None, geom, false, alloc, &mut refused,
        ).expect("empty admission");
        assert_eq!(empty, BootImageBuild {
            built: false, omitted: 0, first_omission: Some(BootImageMissReason::EmptyGroups),
        });
        let corrupt = Group::code(Row { key: live.key, ..stale });
        match bstd::test::expect_err(build_from_groups_with_opt(
            head, [corrupt, good].into_iter(), &DummyFront, &store, None, None, geom, false, alloc, &mut refused,
        )) {
            BootImageError::Store(StoreError::Failed { .. }) => {}
            other => panic!("expected a store failure, got {other:?}"),
        }
        assert!(refused.is_empty());
        let check = |source: &dyn CodeStore, bad: Group<'_>, reason| {
            let mut image = with alloc = alloc { Scratch::new() };
            let built = build_from_groups_with_opt(
                head, [bad, good].into_iter(), &DummyFront, source, None, None, geom, false, alloc, &mut image,
            ).expect("admit good sibling");
            assert_eq!(built, BootImageBuild { built: true, omitted: 1, first_omission: Some(reason) });
            let view = ImageView::verify(&image).expect("verify partial image");
            assert_eq!(view.slot_count(), 1);
            assert_eq!(view.slot(0).record_id, live.record.0);
            image
        };
        let image = check(&store, missing, BootImageMissReason::MissingCode);
        // An override can need more than its baseline. Keep the baseline when an
        // opt-only target was omitted or the entry has no personality for landing pads.
        let descriptor = blaze_ladder::symbols::tls_desc_symbol().0;
        for (callee, data, lands) in [
            (stale.symbol.0, descriptor, false),
            (live.symbol.0, [6; 32], false),
            (live.symbol.0, descriptor, true),
        ] {
            let promoted = make_test_code_record(alloc, callee, data, "getpid", lands, false);
            let mut overrides = ByHash::new_in(alloc);
            overrides.insert(live.symbol.0, OptOverride::new(
                live, &[], read_record(promoted.as_slice()).expect("promoted code").verified_bytes(), &[],
            ));
            let mut baseline = with alloc = alloc { Scratch::new() };
            let built = build_from_groups_with_opt(
                head, [missing, good].into_iter(), &DummyFront, &store, Some(&overrides), None,
                geom, false, alloc, &mut baseline,
            ).expect("retain the valid baseline");
            assert_eq!(built.omitted, 1);
            assert_eq!(baseline.as_slice(), image.as_slice());
        }
        store.point(CodeClass::Program, stale.key, live.key).expect("move code pointer");
        assert_eq!(image.as_slice(), check(&store, missing, BootImageMissReason::MovedCode).as_slice());
        let datum = Datum { symbol: Symbol([6; 32]), record: RecordId([7; 32]) };
        let with_data = Group {
            code: Row { symbol: stale.symbol, ..live },
            data: &[datum],
            named: &[datum.symbol],
            values: &[],
        };
        assert_eq!(image.as_slice(), check(&store, with_data, BootImageMissReason::MissingDatum).as_slice());
        let gone_entry = CodeKey(ContentId([12; 32]));
        store.point(CodeClass::Program, pointer(VTABLE_OF, &datum.record.0), gone_entry).expect("lost vtable entry");
        assert_eq!(image.as_slice(), check(&store, with_data, BootImageMissReason::MissingVtable).as_slice());

        // A sibling requiring the omitted datum must not inherit its uncommitted data.
        let dependent = Group { code: Row { symbol: Symbol([8; 32]), ..live }, data: &[], ..with_data };
        let mut partial = with alloc = alloc { Scratch::new() };
        let result = build_from_groups_with_opt(
            head, [with_data, dependent, good].into_iter(), &DummyFront, &store, None, None, geom, false, alloc, &mut partial,
        ).expect("dependent omission");
        assert_eq!(result.omitted, 2);
        assert_eq!(partial.as_slice(), image.as_slice());

        let reopen = |sim, nonce| {
            let cfg = config(
                FileName::new("partial").expect("store path"), &Settings::default(),
                Facts { boot: Some(1), nonce }, alloc,
            );
            open(sim, cfg, alloc).expect("open store")
        };
        let mut lent = reopen(Sim::new(2204, Faults::default()), 1);
        let cert = Certificate::for_tests([9; 32]);
        let name = start_list::ListName::of(&ContentId([10; 32]));
        let mut bytes = with alloc = alloc { Scratch::new() };
        with alloc = alloc { start_list::encode(&cert, head, &[missing, good], &mut bytes) }.expect("encode");
        start_list::write(&lent, &name, None, &bytes).expect("write list");
        let key = ImageKey::full(&cert, head, &bytes, geom, isa, None);
        let saved = save_cas(&lent, key, &image).expect("save image");
        lent.commit().expect("commit both");
        let io = Io::simulated(SimWorld::new(2204, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("context");
        let records = io.need_fs().expect("files").root();
        for nonce in [2, 3] {
            lent = reopen(lent.into_store().into_driver(), nonce);
            let held = start_list::held(&lent, &name).expect("read list").expect("committed");
            assert_eq!(held, bytes.as_slice());
            let start_list::Held::Today(rows) = start_list::read(held, alloc).expect("list").under(&cert) else {
                panic!("same certificate");
            };
            let key = ImageKey::full(&cert, rows.head(), held, geom, isa, None);
            let (keys, mapping) = find_and_materialize(&cx, &records, &lent, key).expect("probe").expect("reused");
            assert_eq!(keys, saved);
            let view = ImageView::verify(mapping.bytes()).expect("authenticated partial image");
            let bound = view.bound_symbols(alloc);
            let mut admitted = rows.groups().filter(|group| bound.contains_key(&group.code().symbol.0));
            assert_eq!(admitted.next().expect("admitted group").code(), live);
            assert!(admitted.next().is_none());
            assert_eq!(start_list::write(&lent, &name, Some(held), held).expect("unchanged"), start_list::Wrote::Nothing);
        }
    }

    #[test]
    fn revisions_under_one_start_list_key_keep_both_materialized_images() {
        use blaze_cas::plain::{Liveness, Settings};
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use bstd::io::{Io, Limits, SimWorld};
        use crate::store::plain_place::{Facts, config, open};

        let alloc = blaze_own::testing::heap().alloc();
        let store = || {
            let mut cfg = config(
                FileName::new("store").expect("store path"),
                &Settings::default(),
                Facts { boot: Some(1), nonce: 9 },
                alloc,
            );
            cfg.liveness = Liveness::Reached;
            let Ok(lent) = open(Sim::new(2040, Faults::default()), cfg, alloc) else {
                panic!("open store");
            };
            lent
        };
        let lent = store();
        let io = Io::simulated(SimWorld::new(2040, Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("context");
        let records = io.need_fs().expect("files").root();

        let entry = [0x11; 32];
        let head = StartHead {
            line: EntryLine { form: EntryForm::Unit, symbol: CodeSymbol(entry) },
            personality: None,
        };
        let geom = Geometry::for_page_size(16_384).expect("geometry");
        let isa = Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: blaze_emit::Os::MacOs };
        let cert = Certificate::for_tests([0x5a; 32]);
        let key = ImageKey::full(&cert, head, b"one start list", geom, isa, None);
        assert_eq!(find_and_materialize(&cx, &records, &lent, key).expect("no pointer").err(),
            Some(BootImageMissReason::NoImagePointer));
        // Lent::point rejects dangling targets, so inject the exact GC read result.
        let gone = LentError::TargetGone { name: key.ptr_key(), target: CasKey(ContentId([9; 32])) };
        assert_eq!(manifest_target(Err(gone)).expect("collected manifest"), Err(BootImageMissReason::MissingManifest));
        let static_symbol = [0x33; 32];
        let code = make_test_code_record(alloc, entry, static_symbol, "getpid", false, false);
        let datum = make_test_datum(alloc, DatumPlace::ReadOnly, entry);
        let datums = [DatumInput { symbol: static_symbol, bytes: &datum }];
        let save_revision = |slot_flags| {
            let group = GroupInput {
                symbol: entry,
                record_id: blaze_blake3::hash(code.as_slice()),
                code_bytes: code.as_slice(),
                proof: None,
                values: &[],
                datums: &datums,
                names_tls_desc: false,
                slot_flags,
            };
            let mut image = with alloc = alloc { Scratch::new() };
            build_image(head, &[group], geom, false, alloc, &mut image).expect("build image");
            let saved = save_cas(&lent, key, &image).expect("save CAS revision");
            let (selected, _) = find_and_materialize(&cx, &records, &lent, key)
                .expect("materialize revision")
                .expect("cached image");
            assert_eq!(saved, selected);
            assert_eq!(probe_cas(&lent, key).expect("probe local image"), Some(saved.record));
            (record_file_name(saved.record), image)
        };

        let (old_name, old_image) = save_revision(0);
        let (new_name, new_image) = save_revision(SLOT_FLAG_NO_TIERUP);
        assert_ne!(old_name, new_name);
        let (selected, _) = load_cas(&lent, key).expect("resolve revision").expect("selected revision");

        // A store with just the pointer and manifest cannot serve a payload read.
        let sparse = store();
        let manifest = lent.get(&selected.manifest).expect("get manifest").expect("saved manifest");
        let tag = ReservedTag::Image.tag();
        sparse.put(&selected.manifest, Namespace::LOCAL, tag, manifest.bytes).expect("copy manifest");
        sparse.point(tag, &selected.pointer, &selected.manifest).expect("point to manifest");
        assert!(load_cas(&sparse, key).expect("no backing").is_none());
        let (warm, mapping) = find_and_materialize(&cx, &records, &sparse, key)
            .expect("warm lookup").expect("standalone extent");
        assert_eq!(warm, selected);
        assert_eq!(mapping.bytes(), new_image.as_slice());
        let path = record_path(selected.record).expect("record path");
        records.publish(&cx, &path, Content::bytes(&new_image), Durable::No).expect("legacy writable image");
        assert_eq!(find_and_materialize(&cx, &records, &sparse, key).expect("writable lookup").err(),
            Some(BootImageMissReason::MissingExtent));
        records.publish(&cx, &path, Content::bytes(&new_image[..HEADER_LEN]), Durable::No).expect("short copy");
        records.set_mode(&cx, &path, READ_ONLY, Durable::No).expect("seal short copy");
        assert_eq!(find_and_materialize(&cx, &records, &sparse, key).expect("short lookup").err(),
            Some(BootImageMissReason::MissingExtent));
        assert_eq!(mapping.bytes(), new_image.as_slice(), "old mapping survives a truncated replacement");
        materialize_record(&cx, &records, selected.record, &new_image).expect("replace truncated inode");
        let mut corrupt = with alloc = alloc { guard(CapVec::from_slice(new_image.as_slice()), alloc) };
        let corrupt = corrupt.0.as_mut_slice();
        corrupt[0] ^= 1;
        records.publish(&cx, &path, Content::bytes(corrupt), Durable::No).expect("corrupt copy");
        records.set_mode(&cx, &path, READ_ONLY, Durable::No).expect("seal corrupt copy");
        bstd::test::assert_err(materialize_record(&cx, &records, selected.record, &new_image));
        let (_, bad) = find_and_materialize(&cx, &records, &lent, key).expect("lookup").expect("mapped file");
        bstd::test::assert_err(ImageView::read(bad.bytes()));
        drop(bad);
        records.set_mode(&cx, &path, FileMode::FILE, Durable::No).expect("legacy writable mode");
        materialize_record(&cx, &records, selected.record, &new_image).expect("replace writable inode");
        assert_eq!(mapping.bytes(), new_image.as_slice(), "previous mapping survives replacement");

        // Both the final name and all image bytes must survive publication.
        for seed in 1..=16 {
            let disk = Io::simulated(SimWorld::new(seed, Limits::USUAL));
            let dir = disk.need_fs().expect("files").root();
            let before = disk.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("writer");
            materialize_record(&before, &dir, selected.record, &new_image).expect("publish before crash");
            drop(before);
            assert!(disk.crash());
            let after = disk.cx(bstd::test::BUDGET, bstd::mem::TASK_FRAME).expect("reader");
            let seen = dir.look(&after, &path).expect("inspect after crash");
            assert_eq!(seen.look.kind, EntryKind::File);
            assert_eq!(seen.mode & 0o7777, READ_ONLY.bits());
            assert_eq!(dir.map_read(&after, &path).expect("map after crash").bytes(), new_image.as_slice());
        }

        // Sharing the extent across two launch contracts is valid. Replaying one
        // contract's authentic manifest under the other pointer must be rejected.
        let other = ImageKey(ContentId([0x99; 32]));
        let shared = save_cas(&lent, other, &new_image).expect("reuse backing");
        assert_eq!(selected.record, shared.record);
        assert_ne!(selected.manifest, shared.manifest);
        lent.point(ReservedTag::Image.tag(), &shared.pointer, &selected.manifest).expect("swap manifest");
        let error = bstd::test::expect_err(load_cas(&lent, other));
        match error {
            BootImageError::DigestMismatch => {}
            error => panic!("swapped manifest must fail authentication, got {error:?}"),
        }
        for (name, image) in [(old_name, old_image), (new_name, new_image)] {
            let path = Path::new(core::str::from_utf8(&name).expect("ASCII filename")).expect("image path");
            assert_eq!(records.look(&cx, &path).expect("image mode").mode & 0o7777, 0o444);
            let mut read = bstd::mem::Bytes::new_in(cx.frame(), "materialized image revision");
            records.read_all(&cx, &path, &mut read).expect("read both revisions");
            assert_eq!(read.as_slice(), image.as_slice());
        }
    }

    #[test]
    fn test_image_key_covers_both_certificates_and_launch_inputs() {
        let cert = Certificate::for_tests([1; 32]);
        let suite = [2; 32];
        let head = StartHead {
            line: EntryLine { form: EntryForm::Unit, symbol: CodeSymbol([3; 32]) },
            personality: None,
        };
        let geom = Geometry::for_page_size(16_384).expect("16K geometry");
        let isa = Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: blaze_emit::Os::MacOs };
        let key = ImageKey::for_test(&cert, suite, head, geom, isa, None);
        assert_eq!(key, ImageKey::for_test(&cert, suite, head, geom, isa, None));
        assert_ne!(key, ImageKey::for_bin(&cert, ContentId(suite), head, geom, isa, None));
        assert_ne!(key, ImageKey::for_test(&Certificate::for_tests([4; 32]), suite, head, geom, isa, None));
        assert_ne!(key, ImageKey::for_test(&cert, [5; 32], head, geom, isa, None));
        for other in [
            StartHead { line: EntryLine { symbol: CodeSymbol([6; 32]), ..head.line }, ..head },
            StartHead { line: EntryLine { form: EntryForm::CMain, ..head.line }, ..head },
            StartHead { personality: Some(CodeSymbol([7; 32])), ..head },
        ] {
            assert_ne!(key, ImageKey::for_test(&cert, suite, other, geom, isa, None));
        }
        let small = Geometry::for_page_size(4096).expect("4K geometry");
        assert_ne!(key, ImageKey::for_test(&cert, suite, head, small, isa, None));
        assert_ne!(key, ImageKey::for_test(&cert, suite, head, geom, Isa { lse: false, ..isa }, None));
        assert_ne!(key, ImageKey::for_test(&cert, suite, head, geom, isa, Some([8; 32])));
    }

    #[test]
    fn image_key_mixes_native_library_digest() {
        let cert = Certificate::for_tests([0x5au8; 32]);
        let head = StartHead {
            line: EntryLine { form: EntryForm::CMain, symbol: CodeSymbol([0x11u8; 32]) },
            personality: None,
        };
        let geom = Geometry::for_page_size(16_384).expect("16K geometry");
        let isa = Isa { arch: blaze_emit::Arch::Arm64, lse: true, os: blaze_emit::Os::MacOs };
        let start_list_bytes = b"sample-start-list-bytes";
        let closed_digest = [0x33u8; 32];
        let a = [0xaau8; 32];
        let b = [0xbbu8; 32];

        let full_none = ImageKey::full(&cert, head, start_list_bytes, geom, isa, None);
        let other = Certificate::for_tests([0x13; 32]);
        let small = Geometry::for_page_size(4096).expect("4K geometry");
        assert_ne!(full_none, ImageKey::full(&other, head, start_list_bytes, geom, isa, None));
        assert_ne!(full_none, ImageKey::full(&cert, head, start_list_bytes, small, isa, None));
        assert_ne!(full_none, ImageKey::full(&cert, head, start_list_bytes, geom, Isa { lse: false, ..isa }, None));
        assert_ne!(full_none, ImageKey::full(&cert, head, b"other list", geom, isa, None));
        let full_a = ImageKey::full(&cert, head, start_list_bytes, geom, isa, Some(a));
        let full_b = ImageKey::full(&cert, head, start_list_bytes, geom, isa, Some(b));
        assert_ne!(full_a, full_none);
        assert_ne!(full_b, full_none);
        assert_ne!(full_a, full_b);
        assert_eq!(full_a, ImageKey::full(&cert, head, start_list_bytes, geom, isa, Some(a)));

        let closed_none = ImageKey::closed_prefix(closed_digest, head, &[], geom, isa, None);
        let closed_a = ImageKey::closed_prefix(closed_digest, head, &[], geom, isa, Some(a));
        let closed_b = ImageKey::closed_prefix(closed_digest, head, &[], geom, isa, Some(b));
        assert_ne!(closed_a, closed_none);
        assert_ne!(closed_b, closed_none);
        assert_ne!(closed_a, closed_b);
        assert_eq!(closed_a, ImageKey::closed_prefix(closed_digest, head, &[], geom, isa, Some(a)));
    }

    #[test]
    fn cas_record_digest_matches_launcher_extent_id() {
        use blaze_ids::extent::{ExtentKind, STORE_EXTENT_ALIGNMENT};
        let sample = b"sample-warm-boot-image-bytes";
        let extent = ExtentRef::new(ExtentKind::ReadOnly, STORE_EXTENT_ALIGNMENT, sample);
        assert_eq!(extent.id.0, blaze_launch_rt::bzex::record_id(sample));
    }

    #[cfg(target_arch = "aarch64")]
    #[test]
    fn built_bzex_executes_and_hotswaps_via_embedded_runtime() {
        let frame = bstd::mem::Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        // Build a real executable AArch64 CodeRecord returning 42.
        let code_bytes = return_constant(alloc, 42);

        let entry_sym = CodeSymbol::of_name("cli_embed_entry").0;
        let head = StartHead {
            line: EntryLine { form: EntryForm::Unit, symbol: CodeSymbol(entry_sym) },
            personality: None,
        };
        let geom = Geometry::for_host().expect("host geometry");
        let group = GroupInput {
            symbol: entry_sym,
            record_id: blaze_blake3::hash(code_bytes.as_slice()),
            code_bytes: code_bytes.as_slice(),
            proof: None,
            values: &[],
            datums: &[],
            names_tls_desc: false,
            slot_flags: 0,
        };
        let mut img = with alloc = alloc { Scratch::new() };
        build_image(head, &[group], geom, false, alloc, &mut img).expect("build BZEX01");

        let mut opts = blaze_launch_rt::EmbedOpts::new(blaze_own::testing::heap().shared());
        opts.expected_digest = Some(blaze_launch_rt::bzex::record_id(&img));
        let mut rt = blaze_launch_rt::EmbeddedRuntime::from_bundle_bytes(
            &img,
            &blaze_launch_rt::NoExternalResolver,
            opts,
        )
        .expect("load built BZEX01 in EmbeddedRuntime");
        assert_eq!(rt.call_i64("cli_embed_entry", &[]).expect("call v1"), 42);

        let mov = (0xd280_0000u32 | (99u32 << 5)).to_le_bytes();
        let ret = 0xd65f_03c0u32.to_le_bytes();
        let v2: [u8; 8] = [mov[0], mov[1], mov[2], mov[3], ret[0], ret[1], ret[2], ret[3]];

        let v2_id = blaze_launch::wire::RecordId(blaze_blake3::hash(&v2));
        let rep = rt
            .reload_records(
                &[blaze_launch_rt::ReloadItem::raw_code(
                    "cli_embed_entry",
                    v2_id,
                    &v2,
                    16,
                    blaze_launch::Tier::Optimized,
                )],
                blaze_launch_rt::ReloadMode::AtomicTogether,
            )
            .expect("atomic hot-swap");
        assert_eq!(rep.slots_updated, 1);
        assert_eq!(rt.call_i64("cli_embed_entry", &[]).expect("call v2"), 99);
        drop(rt);
    }
}
