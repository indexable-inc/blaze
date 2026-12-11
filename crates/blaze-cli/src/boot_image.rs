//! Content-addressed relocatable mmap boot images (`BZBI01`) for `blaze run`.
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
//! - Stored in the command's CAS under [`ReservedTag::Image`] (`Namespace::LOCAL`) via pointer +
//!   content record and rooted under [`crate::store::roots::WarmBootImage`] (`boot.<id>`).
//! - Materialized atomically at `<home>/.blaze/run/records/<64hex>.bzbi` for direct read-only
//!   `mmap` via `BLAZE_LAUNCH_IMAGE`, authenticated explicitly via `BLAZE_LAUNCH_IMAGE_DIGEST`.

use core::fmt;

use blaze_cas::Key as CasKey;
use blaze_cas::plain::{Lent, LentError, Namespace};
use blaze_code::datum::{self, DatumError, DatumView, OWN_DATUM, Place as DatumPlace};
use blaze_code::eh::{self, EhError, Placed};
use blaze_code::image::ImageError;
use blaze_code::place::{At, PlaceError, Words};
use blaze_code::record::{OWN_CODE, OWN_RELRO, Space, Symbol as CodeSymbol, Target};
use blaze_tier::record::{FormError, RecordView, place_resolved, read as read_record};
use blaze_code::tls::{CAP as TLS_CAP, DESC_BYTES as TLS_DESC_BYTES, ROW_BYTES as TLS_ROW_BYTES};
use blaze_code::unwind::{self, UnwindError};
use blaze_core::Driver;
use blaze_emit::Isa;
use blaze_hash::{BuildKeyHasher, ByHash};
use blaze_hash::cap::Map;
use blaze_ids::{ContentId, Hasher};
use blaze_keyed::kind::ReservedTag;
use blaze_ladder::code_records::{CodeKey, CodeStore, EntryError, StoreError, entry_of};
use blaze_ladder::run::special::{EntryForm, StartHead};
use blaze_launch::wire::RecordId;
use blaze_launch::wire::data::Datum;
use blaze_own::{AVec, Alloc, Vec};
use blaze_own::cap::Vec as CapVec;
use bstd::Cx;
use bstd::fs::{Content, Dir, Durable, FsError, ReadWrite};
use bstd::path::{Path, PathError};

use crate::guarded::{Scratch, dedup_sorted, guard};

use crate::run_bytes::{RECORD_OF, VTABLE_OF, pointer};
use crate::run_parent::Front;
use crate::start_list::{Certificate, Group, TodayGroup};
use crate::store::plain_place::StoreAlloc;

/// Why boot_image.rs drops an error on purpose ([`bstd::error::ignored`]): one variant per reason.
#[derive(Clone, Copy)]
enum Ignore {
    /// A refusal met after the first one `BuildBinder::refused` already holds.
    AfterFirstRefusal,
    /// A malformed vtable entry skipped while scanning for a vtable datum; missing datum fails at the caller.
    MalformedVtableEntry,
    /// A cached `BZBI01` image that fails structural validation is treated as a cache miss and rebuilt.
    InvalidCachedImage,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::AfterFirstRefusal => "after-first-refusal: BuildBinder::refused already holds the first failure that the build returns; this later one was met on the way out",
            Ignore::MalformedVtableEntry => "malformed-vtable-entry: vtable entry scan failed while searching for a datum; absent datum is refused by the caller as MissingStatic",
            Ignore::InvalidCachedImage => "invalid-cached-image: cached BZBI01 bytes failed structural verification and are treated as a cache miss so a fresh image is built",
        }
    }
}

/// Magic header for `WarmBootImage` (`BZBI01\0\0`, owned by `blaze_launch`).
pub(crate) const MAGIC: [u8; 8] = blaze_launch::WARM_BOOT_IMAGE_MAGIC;

/// Binary schema version of `WarmBootImage` (v2 adds per-slot `SLOT_FLAG_OPT` + header opt count/digest).
pub(crate) const VERSION: u32 = 2;

/// Fixed header length in bytes (multiple of 16).
pub(crate) const HEADER_LEN: usize = 224;

/// Sentinel value for absent `u32` slot / static indices.
pub(crate) const NONE_U32: u32 = u32::MAX;

/// Header flag: image uses thread-locals (descriptor + ender slot present).
pub(crate) const FLAG_HAS_TLS: u32 = 1 << 0;

/// Header flag: image is a `Closed` prefix image (workspace functions stay stubbed).
pub(crate) const FLAG_CLOSED_PREFIX: u32 = 1 << 1;

/// Header flag: image embeds one or more opt-promoted `CodeRecord`s in place of `-O0` code.
pub(crate) const FLAG_OPT_PROMOTED: u32 = 1 << 2;

/// Per-slot row flag: slot embeds an opt-promoted `CodeRecord` (never armed with a count stub).
pub(crate) const SLOT_FLAG_OPT: u32 = 1 << 0;

/// Per-slot row flag: slot is verified ineligible for opt tier-up (e.g. non-Instance, byte-identical,
/// or opt-skipped), so neither count stubs nor proactive/on-demand tier-up will retry it.
pub(crate) const SLOT_FLAG_NO_TIERUP: u32 = 1 << 1;

const SLOT_FLAGS_KNOWN: u32 = SLOT_FLAG_OPT | SLOT_FLAG_NO_TIERUP;

/// Hard bounds (Rule 18: every table and buffer is bounded).
use blaze_launch::MOST_BOOT_IMAGE_BYTES as MOST_IMAGE_BYTES;
pub(crate) const MOST_SLOTS: usize = 1 << 20;
pub(crate) const MOST_STATICS: usize = 1 << 16;
pub(crate) const MOST_OUTSIDE: usize = 1 << 14;
pub(crate) const MOST_OUTSIDE_TEXT: usize = 4 << 20;
pub(crate) const MOST_FIXES: usize = 1 << 22;
pub(crate) const MOST_UNWIND_SPANS: usize = 1 << 20;

/// Row byte sizes in the `BZBI01` binary sections.
pub(crate) const SLOT_ROW_LEN: usize = 88;
pub(crate) const STATIC_ROW_LEN: usize = 48;
pub(crate) const OUTSIDE_ROW_LEN: usize = 44;
pub(crate) const TLS_VAR_ROW_LEN: usize = 48;
pub(crate) const FIX_ROW_LEN: usize = 12;
pub(crate) const UNWIND_ROW_LEN: usize = 24;

/// Cache / key domain strings (also documented in `docs/plan/design/caches.md`).
pub(crate) const FULL_KEY_DOMAIN: &str = "blaze-cli warm boot image key 1";
pub(crate) const CLOSED_KEY_DOMAIN: &str = "blaze-cli warm boot closed image key 1";
pub(crate) const BIN_KEY_DOMAIN: &str = "blaze-cli test bin warm boot image key 1";
pub(crate) const BIN_FRONTIER_PTR_DOMAIN: &str = "blaze-cli test bin warm boot frontier ptr 1";
pub(crate) const BIN_FRONTIER_REC_DOMAIN: &str = "blaze-cli test bin warm boot frontier rec 1";
pub(crate) const PTR_DOMAIN: &str = "blaze-cli warm boot image ptr 1";
pub(crate) const REC_DOMAIN: &str = blaze_launch::WARM_BOOT_IMAGE_RECORD_DOMAIN;
pub(crate) const ROOT_DOMAIN: &str = "blaze-cli warm boot image root 1";

/// Launcher reservation constants matching `blaze-launch-rt/src/run_mode.rs` (`Layout::of`)
/// and `blaze-launch-rt/src/arch.rs` (`STUB_HEAD`, `STUB`, `THUNK`) and `observe::VENEER`.
const ARCH_STUB_HEAD: usize = 32;
#[cfg(not(target_arch = "x86_64"))]
const ARCH_STUB: usize = 8;
#[cfg(target_arch = "x86_64")]
const ARCH_STUB: usize = 16;
#[cfg(not(target_arch = "x86_64"))]
const ARCH_THUNK: usize = 16;
#[cfg(target_arch = "x86_64")]
const ARCH_THUNK: usize = 8;
const OBSERVE_VENEERS_BYTES: usize = 3 * 16;
const REACH_BYTES: usize = 2 << 30;
const HOT_BYTES: usize = 256 << 20;
const DATA_BYTES: usize = 1 << 30;

/// Exact reservation geometry shared between `boot_image` and `blaze-launch-rt/src/run_mode.rs`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Geometry {
    pub(crate) page_size: u32,
    pub(crate) words: u32,
    pub(crate) address_words: u32,
    pub(crate) outside: u32,
    pub(crate) statics: u32,
    pub(crate) stubs: u32,
    pub(crate) thunks: u32,
    /// Offset of `area_bytes[0]` from `Code::base()` (4 KiB aligned, past the 3 observe veneers).
    pub(crate) area_start: u32,
}

impl Geometry {
    /// Computes the exact AArch64 launcher layout geometry for `page_size`.
    pub(crate) fn for_page_size(page_size: usize) -> Result<Geometry, BootImageError> {
        if !page_size.is_power_of_two() || page_size < 4096 {
            return Err(BootImageError::InvalidGeometry { what: "page_size must be a power of two >= 4096" });
        }
        let words = 0usize;
        let address_words = words + MOST_SLOTS * 8;
        let outside = address_words + MOST_SLOTS * 8;
        let statics = outside + MOST_OUTSIDE * 8;
        let stubs = (statics + MOST_STATICS * 8).next_multiple_of(16);
        let thunks = (stubs + ARCH_STUB_HEAD + MOST_SLOTS * ARCH_STUB).next_multiple_of(16);
        let area = (thunks + MOST_SLOTS * ARCH_THUNK).next_multiple_of(page_size);
        let area_start = (area + OBSERVE_VENEERS_BYTES).next_multiple_of(4096);
        if area_start >= REACH_BYTES - HOT_BYTES {
            return Err(BootImageError::InvalidGeometry { what: "area_start exceeds hot boundary" });
        }
        let to_u32 = |v: usize, what: &'static str| u32::try_from(v).map_err(|_| BootImageError::Overflow { what });
        Ok(Geometry {
            page_size: to_u32(page_size, "page_size")?,
            words: to_u32(words, "words")?,
            address_words: to_u32(address_words, "address_words")?,
            outside: to_u32(outside, "outside")?,
            statics: to_u32(statics, "statics")?,
            stubs: to_u32(stubs, "stubs")?,
            thunks: to_u32(thunks, "thunks")?,
            area_start: to_u32(area_start, "area_start")?,
        })
    }

    /// Computes geometry for the current host OS page size (safe, zero `unsafe`).
    pub(crate) fn for_host() -> Result<Geometry, BootImageError> {
        Geometry::for_page_size(host_page_size())
    }

    fn slot_word_off(self, slot: u32) -> u64 {
        u64::from(self.words) + u64::from(slot) * 8
    }

    fn address_word_off(self, slot: u32) -> u64 {
        u64::from(self.address_words) + u64::from(slot) * 8
    }

    fn thunk_off(self, slot: u32) -> u64 {
        u64::from(self.thunks) + u64::from(slot) * u64::try_from(ARCH_THUNK).unwrap_or(0)
    }

    fn outside_word_off(self, index: u32) -> u64 {
        u64::from(self.outside) + u64::from(index) * 8
    }

    fn static_word_off(self, index: u32) -> u64 {
        u64::from(self.statics) + u64::from(index) * 8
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

/// Safe host page size lookup without `unsafe`.
pub(crate) fn host_page_size() -> usize {
    #[cfg(target_os = "macos")]
    {
        blaze_sys::facts::Aux::from_system().map(|a| a.page_size()).unwrap_or(16_384)
    }
    #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
    {
        blaze_sys::facts::Aux::from_prctl()
            .or_else(|_| blaze_sys::facts::Aux::from_proc())
            .map(|a| a.page_size())
            .unwrap_or(4096)
    }
    #[cfg(not(any(target_os = "macos", all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))))]
    {
        4096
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
        h.update(&VERSION.to_le_bytes());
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
        h.update(&VERSION.to_le_bytes());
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
            for chunk in view.values() {
                h.part(chunk);
            }
        }
        ImageKey(h.finish())
    }

    /// Deterministic key for a `blaze test` workspace helper binary's warm-boot image (`BZBI01`),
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
        let mut h = Hasher::new(BIN_KEY_DOMAIN);
        h.update(&VERSION.to_le_bytes());
        h.update(certificate.bytes());
        h.id(&cache_id);
        hash_head(&mut h, head);
        geometry.hash_into(&mut h);
        hash_isa(&mut h, isa);
        hash_native_library(&mut h, native_library);
        ImageKey(h.finish())
    }

    /// CAS pointer key pointing to the `ReservedTag::Image` content record.
    pub(crate) fn ptr_key(self) -> CasKey {
        CasKey(ContentId::of(PTR_DOMAIN, &self.0.0))
    }

    /// Root id for `store/roots.rs::keep_warm_boot_image`.
    pub(crate) fn root_id(self) -> ContentId {
        ContentId::of(ROOT_DOMAIN, &self.0.0)
    }
}

/// Name a materialized image by its immutable CAS record digest.
pub(crate) fn record_file_name(record: CasKey) -> [u8; 69] {
    let digits: [u8; 64] = blaze_hex::encode_array(&record.0.0);
    let mut out = [0u8; 69];
    out[..64].copy_from_slice(&digits);
    out[64..69].copy_from_slice(b".bzbi");
    out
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

/// Which slab a static or relocation lives in.
#[repr(u8)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Slab {
    Area = 0,
    Data = 1,
}

impl Slab {
    fn from_byte(b: u8) -> Option<Slab> {
        match b {
            0 => Some(Slab::Area),
            1 => Some(Slab::Data),
            _ => None,
        }
    }
}

/// Which runtime base is added to an 8-byte little-endian word during rebase.
#[repr(u8)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum FixKind {
    /// Add `Code::base()`.
    CodeBase = 0,
    /// Add `data_base`.
    DataBase = 1,
    /// Add `outside_addrs[index]`.
    Outside = 2,
}

impl FixKind {
    fn from_byte(b: u8) -> Option<FixKind> {
        match b {
            0 => Some(FixKind::CodeBase),
            1 => Some(FixKind::DataBase),
            2 => Some(FixKind::Outside),
            _ => None,
        }
    }
}

/// One 8-byte pointer word requiring load-time rebasing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct FixEntry {
    pub(crate) offset: u32,
    pub(crate) index: u32,
    pub(crate) slab: Slab,
    pub(crate) kind: FixKind,
}

/// One function slot entry in the image's symbol table.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct SlotEntry {
    pub(crate) symbol: [u8; 32],
    pub(crate) record_id: [u8; 32],
    /// Offset of machine code from `area_start`, or [`NONE_U32`] when stubbed.
    pub(crate) code_off: u32,
    pub(crate) code_len: u32,
    /// Offset of relro from `area_start`, or 0 when empty.
    pub(crate) relro_off: u32,
    pub(crate) relro_len: u32,
    /// Per-slot flags (`SLOT_FLAG_OPT`).
    pub(crate) flags: u32,
}

/// Deterministic digest over a set of opt-promoted `(symbol, record_id)` pairs (sorted ascending),
/// returning `[0; 32]` when empty. Shared by `build_image`, `ImageView::read`, and `own_process`
/// upgrade checks so header comparison is exact.
pub(crate) fn opt_digest_of(entries: &mut [([u8; 32], [u8; 32])]) -> [u8; 32] {
    if entries.is_empty() {
        return [0u8; 32];
    }
    entries.sort_unstable();
    let mut h = blaze_blake3::Hasher::new();
    for &(sym, rec) in entries.iter() {
        h.update(&sym);
        h.update(&rec);
    }
    h.finalize().into()
}

/// One static or vtable entry in the image.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct StaticEntry {
    pub(crate) symbol: [u8; 32],
    pub(crate) off: u32,
    pub(crate) len: u32,
    pub(crate) align: u32,
    pub(crate) room: Slab,
}

/// One deduplicated external C symbol referenced by placed code or statics.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct OutsideEntry {
    pub(crate) symbol: [u8; 32],
    pub(crate) name_off: u32,
    pub(crate) name_len: u32,
    pub(crate) weak: bool,
}

/// One thread-local variable row (sorted ascending by `symbol`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct TlsVarEntry {
    pub(crate) symbol: [u8; 32],
    pub(crate) template_static_index: u32,
    pub(crate) index_word_off: u32,
    pub(crate) var_index: u32,
}

/// One pre-sorted unwind span (offsets relative to `area_start`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct UnwindSpanEntry {
    pub(crate) code_lo_off: u32,
    pub(crate) code_hi_off: u32,
    pub(crate) eh_at_off: u32,
    pub(crate) eh_len: u32,
    pub(crate) slot: u32,
}

/// Decoded header of a `BZBI01` image.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Header {
    pub(crate) flags: u32,
    pub(crate) content_digest: [u8; 32],
    pub(crate) entry_symbol: [u8; 32],
    pub(crate) geometry: Geometry,
    pub(crate) personality_slot: u32,
    pub(crate) tls_ender_slot: u32,
    pub(crate) tls_desc_static_index: u32,
    pub(crate) tls_desc_area_off: u32,
    pub(crate) code_exec_len: u32,
    pub(crate) area_bytes_len: u32,
    pub(crate) area_reserved_len: u32,
    pub(crate) data_bytes_len: u32,
    pub(crate) data_reserved_len: u32,
    pub(crate) slot_count: u32,
    pub(crate) static_count: u32,
    pub(crate) outside_count: u32,
    pub(crate) outside_text_len: u32,
    pub(crate) tls_var_count: u32,
    pub(crate) fix_count: u32,
    pub(crate) unwind_count: u32,
    pub(crate) opt_slot_count: u32,
    pub(crate) opt_digest: [u8; 32],
}

/// Why a `WarmBootImage` could not be built, decoded, verified, or persisted.
#[derive(Debug)]
pub(crate) enum BootImageError {
    Oversized { len: usize },
    Short { len: usize, want: usize },
    BadMagic { found: [u8; 8] },
    BadVersion { found: u32 },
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
    Cas(LentError),
    Entry(EntryError),
    Path(PathError),
    Fs(FsError),
}

impl fmt::Display for BootImageError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BootImageError::Oversized { len } => write!(f, "BZBI01 image is {len} bytes, past cap {MOST_IMAGE_BYTES}"),
            BootImageError::Short { len, want } => write!(f, "BZBI01 image is {len} bytes, expected {want}"),
            BootImageError::BadMagic { found } => write!(f, "BZBI01 bad magic {found:?}"),
            BootImageError::BadVersion { found } => write!(f, "BZBI01 unsupported version {found} (want {VERSION})"),
            BootImageError::BadFlags { found } => write!(f, "BZBI01 unknown flags {found:#x}"),
            BootImageError::DigestMismatch => f.write_str("BZBI01 content digest mismatch"),
            BootImageError::InvalidGeometry { what } => write!(f, "BZBI01 invalid geometry: {what}"),
            BootImageError::Overflow { what } => write!(f, "BZBI01 arithmetic overflow in {what}"),
            BootImageError::LimitExceeded { what, count, cap } => write!(f, "BZBI01 {what} count {count} exceeds cap {cap}"),
            BootImageError::BadSection { what } => write!(f, "BZBI01 malformed section: {what}"),
            BootImageError::MissingRecord { .. } => f.write_str("BZBI01 missing code or datum record in store"),
            BootImageError::MissingStatic { .. } => f.write_str("BZBI01 referenced static not present in image groups"),
            BootImageError::MissingOutsideName { .. } => f.write_str("BZBI01 outside target missing C symbol name"),
            BootImageError::DuplicateSlot { .. } => f.write_str("BZBI01 duplicate bound function slot"),
            BootImageError::DuplicateStatic { .. } => f.write_str("BZBI01 duplicate static symbol"),
            BootImageError::DecodeCode { why, .. } => write!(f, "BZBI01 code decode: {why}"),
            BootImageError::DecodeDatum { why, .. } => write!(f, "BZBI01 datum decode: {why}"),
            BootImageError::Place { why, .. } => write!(f, "BZBI01 place: {why}"),
            BootImageError::Fill { why, .. } => write!(f, "BZBI01 datum fill: {why}"),
            BootImageError::Unwind { why, .. } => write!(f, "BZBI01 unwind: {why}"),
            BootImageError::Eh { why, .. } => write!(f, "BZBI01 eh: {why}"),
            BootImageError::EhOffsetMismatch { what, .. } => write!(f, "BZBI01 eh ABSPTR offset mismatch for {what}"),
            BootImageError::UnsupportedTarget { space, .. } => write!(f, "BZBI01 unsupported target space {space:?}"),
            BootImageError::Store(why) => write!(f, "BZBI01 code store: {why}"),
            BootImageError::Cas(why) => write!(f, "BZBI01 CAS store: {why}"),
            BootImageError::Entry(why) => write!(f, "BZBI01 entry decode: {why}"),
            BootImageError::Path(why) => write!(f, "BZBI01 path: {why}"),
            BootImageError::Fs(why) => write!(f, "BZBI01 fs: {why}"),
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

/// An opt-promoted `CodeRecord` that supersedes a symbol's `-O0` record when building `BZBI01`.
#[derive(Clone, Copy)]
pub(crate) struct OptOverride<'a> {
    pub(crate) record_id: [u8; 32],
    pub(crate) code_bytes: &'a [u8],
    pub(crate) values: &'a [u8],
}

/// One pre-resolved function group input for sans-IO [`build_image`].
#[derive(Clone, Copy)]
pub(crate) struct GroupInput<'a> {
    pub(crate) symbol: [u8; 32],
    pub(crate) record_id: [u8; 32],
    pub(crate) code_bytes: &'a [u8],
    pub(crate) values: &'a [u8],
    pub(crate) datums: &'a [DatumInput<'a>],
    pub(crate) names_tls_desc: bool,
    pub(crate) slot_flags: u32,
}

/// Zero-copy validated view over a `BZBI01` byte buffer.
#[derive(Clone, Copy)]
pub(crate) struct ImageView<'b> {
    bytes: &'b [u8],
    pub(crate) header: Header,
    area_bytes: &'b [u8],
    data_bytes: &'b [u8],
    slots: &'b [u8],
    statics: &'b [u8],
    outside: &'b [u8],
    outside_text: &'b [u8],
    tls_vars: &'b [u8],
    fixes: &'b [u8],
    unwind_spans: &'b [u8],
}

impl<'b> ImageView<'b> {
    /// Parses and structurally validates all header fields, limits, and section bounds.
    pub(crate) fn read(bytes: &'b [u8]) -> Result<ImageView<'b>, BootImageError> {
        let len = bytes.len();
        if len > MOST_IMAGE_BYTES {
            return Err(BootImageError::Oversized { len });
        }
        if len < HEADER_LEN {
            return Err(BootImageError::Short { len, want: HEADER_LEN });
        }
        let mut magic = [0u8; 8];
        magic.copy_from_slice(&bytes[..8]);
        if magic != MAGIC {
            return Err(BootImageError::BadMagic { found: magic });
        }
        let version = read_u32(bytes, 8);
        if version != VERSION {
            return Err(BootImageError::BadVersion { found: version });
        }
        let flags = read_u32(bytes, 12);
        let bundle_flags = blaze_launch::BUNDLE_C_MAIN_IMAGE_FLAG | blaze_launch::BUNDLE_HOSTED_IMAGE_FLAG;
        if flags & !(FLAG_HAS_TLS | FLAG_CLOSED_PREFIX | FLAG_OPT_PROMOTED | bundle_flags | blaze_launch::BUNDLE_HOT_IMAGE_FLAG) != 0
            || flags & bundle_flags == bundle_flags
        {
            return Err(BootImageError::BadFlags { found: flags });
        }
        let mut content_digest = [0u8; 32];
        content_digest.copy_from_slice(&bytes[16..48]);
        let mut entry_symbol = [0u8; 32];
        entry_symbol.copy_from_slice(&bytes[48..80]);

        let page_size = read_u32(bytes, 80);
        let area_start = read_u32(bytes, 84);
        let personality_slot = read_u32(bytes, 88);
        let tls_ender_slot = read_u32(bytes, 92);
        let tls_desc_static_index = read_u32(bytes, 96);
        let tls_desc_area_off = read_u32(bytes, 100);
        let code_exec_len = read_u32(bytes, 104);
        let area_bytes_len = read_u32(bytes, 108);
        let area_reserved_len = read_u32(bytes, 112);
        let data_bytes_len = read_u32(bytes, 116);
        let data_reserved_len = read_u32(bytes, 120);
        let slot_count = read_u32(bytes, 124);
        let static_count = read_u32(bytes, 128);
        let outside_count = read_u32(bytes, 132);
        let outside_text_len = read_u32(bytes, 136);
        let tls_var_count = read_u32(bytes, 140);
        let fix_count = read_u32(bytes, 144);
        let unwind_count = read_u32(bytes, 148);

        let geometry = Geometry {
            page_size,
            words: read_u32(bytes, 152),
            address_words: read_u32(bytes, 156),
            outside: read_u32(bytes, 160),
            statics: read_u32(bytes, 164),
            stubs: read_u32(bytes, 168),
            thunks: read_u32(bytes, 172),
            area_start,
        };
        let opt_slot_count = read_u32(bytes, 176);
        let reserved_opt = read_u32(bytes, 180);
        if reserved_opt != 0 || bytes[216..224] != [0u8; 8] {
            return Err(BootImageError::BadSection { what: "non-zero reserved header bytes" });
        }
        let mut opt_digest = [0u8; 32];
        opt_digest.copy_from_slice(&bytes[184..216]);
        if opt_slot_count > slot_count {
            return Err(BootImageError::BadSection { what: "opt_slot_count exceeds slot_count" });
        }
        let flag_opt = (flags & FLAG_OPT_PROMOTED) != 0;
        if flag_opt != (opt_slot_count > 0) {
            return Err(BootImageError::BadSection { what: "FLAG_OPT_PROMOTED disagrees with opt_slot_count" });
        }
        if opt_slot_count == 0 && opt_digest != [0u8; 32] {
            return Err(BootImageError::BadSection { what: "non-zero opt_digest with zero opt_slot_count" });
        }

        let expected = Geometry::for_page_size(usize::try_from(page_size).map_err(|_| BootImageError::Overflow { what: "page_size" })?)?;
        if geometry != expected {
            return Err(BootImageError::InvalidGeometry { what: "header geometry does not match page_size" });
        }

        let check_cap = |count: u32, cap: usize, what: &'static str| -> Result<usize, BootImageError> {
            let n = usize::try_from(count).map_err(|_| BootImageError::Overflow { what })?;
            if n > cap {
                return Err(BootImageError::LimitExceeded { what, count: n, cap });
            }
            Ok(n)
        };
        let n_slots = check_cap(slot_count, MOST_SLOTS, "slots")?;
        let n_statics = check_cap(static_count, MOST_STATICS, "statics")?;
        let n_outside = check_cap(outside_count, MOST_OUTSIDE, "outside")?;
        let n_outside_text = check_cap(outside_text_len, MOST_OUTSIDE_TEXT, "outside_text")?;
        let tls_cap = usize::try_from(TLS_CAP).map_err(|_| BootImageError::Overflow { what: "tls_cap" })?;
        let n_tls_vars = check_cap(tls_var_count, tls_cap, "tls_vars")?;
        let n_fixes = check_cap(fix_count, MOST_FIXES, "fixes")?;
        let n_unwinds = check_cap(unwind_count, MOST_UNWIND_SPANS, "unwind_spans")?;

        if n_slots == 0 {
            return Err(BootImageError::BadSection { what: "image must contain at least slot 0 (entry)" });
        }
        if code_exec_len > area_bytes_len || area_bytes_len > area_reserved_len {
            return Err(BootImageError::BadSection { what: "area length ordering invalid" });
        }
        if data_bytes_len > data_reserved_len {
            return Err(BootImageError::BadSection { what: "data length ordering invalid" });
        }
        if usize::try_from(data_reserved_len).map_err(|_| BootImageError::Overflow { what: "data_reserved_len" })? > DATA_BYTES {
            return Err(BootImageError::BadSection { what: "data_reserved_len exceeds DATA_BYTES" });
        }
        if personality_slot != NONE_U32 && personality_slot >= slot_count {
            return Err(BootImageError::BadSection { what: "personality_slot out of range" });
        }
        let has_tls = (flags & FLAG_HAS_TLS) != 0;
        let tls_desc_end = if has_tls {
            if tls_ender_slot >= slot_count || static_count == 0 || tls_desc_static_index != static_count - 1 {
                return Err(BootImageError::BadSection { what: "tls slot/static index out of range" });
            }
            if u64::from(tls_desc_area_off) < u64::from(area_bytes_len) || !tls_desc_area_off.is_multiple_of(16) {
                return Err(BootImageError::BadSection { what: "tls_desc_area_off must be 16-byte aligned past area_bytes_len" });
            }
            let desc_bytes = u64::try_from(TLS_DESC_BYTES).map_err(|_| BootImageError::Overflow { what: "tls_desc_bytes" })?;
            let row_bytes = u64::try_from(TLS_ROW_BYTES).map_err(|_| BootImageError::Overflow { what: "tls_row_bytes" })?;
            let desc_end = u64::from(tls_desc_area_off)
                .checked_add(desc_bytes + TLS_CAP * row_bytes).ok_or_else(|| BootImageError::Overflow { what: "tls_desc_area_off" })?;
            let vars_bytes = u64::try_from(n_tls_vars)
                .map_err(|_| BootImageError::Overflow { what: "tls_vars" })?
                .checked_mul(8).ok_or_else(|| BootImageError::Overflow { what: "tls_vars end" })?;
            let vars_end = desc_end
                .checked_add(vars_bytes).ok_or_else(|| BootImageError::Overflow { what: "tls_vars end" })?;
            if vars_end > u64::from(area_reserved_len) {
                return Err(BootImageError::BadSection { what: "tls descriptor or index words past area_reserved_len" });
            }
            desc_end
        } else {
            if tls_ender_slot != NONE_U32 || tls_desc_static_index != NONE_U32 || n_tls_vars != 0 {
                return Err(BootImageError::BadSection { what: "tls fields set without FLAG_HAS_TLS" });
            }
            0
        };

        let mut cursor = HEADER_LEN;
        let take_padded = |cur: &mut usize, raw_len: usize, what: &'static str| -> Result<&'b [u8], BootImageError> {
            let end = cur.checked_add(raw_len).ok_or_else(|| BootImageError::Overflow { what })?;
            let padded = end.checked_next_multiple_of(8).ok_or_else(|| BootImageError::Overflow { what })?;
            if padded > bytes.len() {
                return Err(BootImageError::Short { len: bytes.len(), want: padded });
            }
            let Some(slice) = bytes.get(*cur..end) else {
                return Err(BootImageError::Short { len: bytes.len(), want: end });
            };
            let Some(pad) = bytes.get(end..padded) else {
                return Err(BootImageError::Short { len: bytes.len(), want: padded });
            };
            if pad.iter().any(|&b| b != 0) {
                return Err(BootImageError::BadSection { what: "non-zero section alignment padding" });
            }
            *cur = padded;
            Ok(slice)
        };

        let area_len = usize::try_from(area_bytes_len).map_err(|_| BootImageError::Overflow { what: "area_bytes_len" })?;
        let data_len = usize::try_from(data_bytes_len).map_err(|_| BootImageError::Overflow { what: "data_bytes_len" })?;
        let area_bytes = take_padded(&mut cursor, area_len, "area_bytes")?;
        let data_bytes = take_padded(&mut cursor, data_len, "data_bytes")?;
        let slots = take_padded(&mut cursor, n_slots.checked_mul(SLOT_ROW_LEN).ok_or_else(|| BootImageError::Overflow { what: "slots" })?, "slots")?;
        let statics = take_padded(&mut cursor, n_statics.checked_mul(STATIC_ROW_LEN).ok_or_else(|| BootImageError::Overflow { what: "statics" })?, "statics")?;
        let outside = take_padded(&mut cursor, n_outside.checked_mul(OUTSIDE_ROW_LEN).ok_or_else(|| BootImageError::Overflow { what: "outside" })?, "outside")?;
        let outside_text = take_padded(&mut cursor, n_outside_text, "outside_text")?;
        let tls_vars = take_padded(&mut cursor, n_tls_vars.checked_mul(TLS_VAR_ROW_LEN).ok_or_else(|| BootImageError::Overflow { what: "tls_vars" })?, "tls_vars")?;
        let fixes = take_padded(&mut cursor, n_fixes.checked_mul(FIX_ROW_LEN).ok_or_else(|| BootImageError::Overflow { what: "fixes" })?, "fixes")?;
        let unwind_spans = take_padded(&mut cursor, n_unwinds.checked_mul(UNWIND_ROW_LEN).ok_or_else(|| BootImageError::Overflow { what: "unwind_spans" })?, "unwind_spans")?;

        if cursor != bytes.len() {
            return Err(BootImageError::Short { len: bytes.len(), want: cursor });
        }

        let header = Header {
            flags,
            content_digest,
            entry_symbol,
            geometry,
            personality_slot,
            tls_ender_slot,
            tls_desc_static_index,
            tls_desc_area_off,
            code_exec_len,
            area_bytes_len,
            area_reserved_len,
            data_bytes_len,
            data_reserved_len,
            slot_count,
            static_count,
            outside_count,
            outside_text_len,
            tls_var_count,
            fix_count,
            unwind_count,
            opt_slot_count,
            opt_digest,
        };
        let view = ImageView { bytes, header, area_bytes, data_bytes, slots, statics, outside, outside_text, tls_vars, fixes, unwind_spans };

        // Validate slot 0 matches `entry_symbol` and all row invariants.
        if view.slot(0).symbol != entry_symbol {
            return Err(BootImageError::BadSection { what: "slot 0 symbol does not match entry_symbol" });
        }
        let mut counted_opt_slots = 0u32;
        for i in 0..n_slots {
            let s = view.slot(i);
            let row_base = i * SLOT_ROW_LEN;
            if read_u32(slots, row_base + 84) != 0 {
                return Err(BootImageError::BadSection { what: "non-zero slot row padding" });
            }
            if s.flags & !SLOT_FLAGS_KNOWN != 0 {
                return Err(BootImageError::BadSection { what: "unknown slot row flags" });
            }
            if s.code_off != NONE_U32 {
                let code_end = u64::from(s.code_off).checked_add(u64::from(s.code_len)).ok_or_else(|| BootImageError::Overflow { what: "slot code range" })?;
                if code_end > u64::from(code_exec_len) {
                    return Err(BootImageError::BadSection { what: "slot code past code_exec_len" });
                }
                let relro_end = u64::from(s.relro_off).checked_add(u64::from(s.relro_len)).ok_or_else(|| BootImageError::Overflow { what: "slot relro range" })?;
                if s.relro_len > 0 && relro_end > u64::from(area_bytes_len) {
                    return Err(BootImageError::BadSection { what: "slot relro past area_bytes_len" });
                }
                if (s.flags & SLOT_FLAG_OPT) != 0 {
                    counted_opt_slots = counted_opt_slots.saturating_add(1);
                }
            } else if (s.flags & SLOT_FLAGS_KNOWN) != 0 {
                return Err(BootImageError::BadSection { what: "slot tier-up flag set on stubbed slot" });
            }
        }
        if counted_opt_slots != opt_slot_count {
            return Err(BootImageError::BadSection { what: "opt_slot_count does not match SLOT_FLAG_OPT rows" });
        }
        for i in 0..n_statics {
            let st = view.static_entry(i)?;
            let limit = match st.room {
                Slab::Area => u64::from(area_reserved_len),
                Slab::Data => u64::from(data_reserved_len),
            };
            let end = u64::from(st.off).checked_add(u64::from(st.len)).ok_or_else(|| BootImageError::Overflow { what: "static range" })?;
            if end > limit || !st.align.is_power_of_two() {
                return Err(BootImageError::BadSection { what: "static out of range or bad alignment" });
            }
        }
        for i in 0..n_outside {
            let o = view.outside_entry(i)?;
            let start = usize::try_from(o.name_off).map_err(|_| BootImageError::Overflow { what: "outside name_off" })?;
            let end = start.checked_add(usize::try_from(o.name_len).map_err(|_| BootImageError::Overflow { what: "outside name_len" })?).ok_or_else(|| BootImageError::Overflow { what: "outside name end" })?;
            let Some(name_bytes) = outside_text.get(start..end) else {
                return Err(BootImageError::BadSection { what: "outside name past outside_text" });
            };
            if core::str::from_utf8(name_bytes).is_err() {
                return Err(BootImageError::BadSection { what: "outside name not UTF-8" });
            }
        }
        for i in 0..n_tls_vars {
            let tv = view.tls_var(i);
            let want_idx = u32::try_from(i).map_err(|_| BootImageError::Overflow { what: "tls var index" })?;
            let want_off = tls_desc_end
                .checked_add(u64::from(want_idx).checked_mul(8).ok_or_else(|| BootImageError::Overflow { what: "tls var off" })?).ok_or_else(|| BootImageError::Overflow { what: "tls var off" })?;
            if tv.var_index != want_idx || tv.template_static_index >= tls_desc_static_index || u64::from(tv.index_word_off) != want_off {
                return Err(BootImageError::BadSection { what: "tls_var entry out of order or out of range" });
            }
        }
        for i in 0..n_fixes {
            let fix = view.fix_entry(i)?;
            let limit = match fix.slab {
                Slab::Area => u64::from(area_bytes_len),
                Slab::Data => u64::from(data_bytes_len),
            };
            let end = u64::from(fix.offset).checked_add(8).ok_or_else(|| BootImageError::Overflow { what: "fix offset" })?;
            if end > limit {
                return Err(BootImageError::BadSection { what: "fix offset past slab" });
            }
            if fix.kind == FixKind::Outside && fix.index >= outside_count {
                return Err(BootImageError::BadSection { what: "fix outside index out of range" });
            }
        }
        let mut prev_hi = 0u32;
        for i in 0..n_unwinds {
            let span = view.unwind_span(i);
            if span.code_lo_off >= span.code_hi_off || span.code_hi_off > code_exec_len || span.eh_len == 0 {
                return Err(BootImageError::BadSection { what: "invalid unwind span" });
            }
            let eh_end = u64::from(span.eh_at_off).checked_add(u64::from(span.eh_len)).ok_or_else(|| BootImageError::Overflow { what: "eh_end" })?;
            if eh_end > u64::from(area_bytes_len) || span.slot >= slot_count {
                return Err(BootImageError::BadSection { what: "unwind span eh/slot out of range" });
            }
            if i > 0 && span.code_lo_off < prev_hi {
                return Err(BootImageError::BadSection { what: "unwind spans not strictly sorted and disjoint" });
            }
            prev_hi = span.code_hi_off;
        }
        Ok(view)
    }

    /// Reads and verifies the full BLAKE3 content digest over `bytes[48..]`.
    pub(crate) fn verify(bytes: &'b [u8]) -> Result<ImageView<'b>, BootImageError> {
        let view = ImageView::read(bytes)?;
        let got = blaze_blake3::hash(&bytes[48..]);
        if got != view.header.content_digest {
            return Err(BootImageError::DigestMismatch);
        }
        Ok(view)
    }

    pub(crate) fn raw(&self) -> &'b [u8] {
        self.bytes
    }

    pub(crate) fn area_bytes(&self) -> &'b [u8] {
        self.area_bytes
    }

    pub(crate) fn data_bytes(&self) -> &'b [u8] {
        self.data_bytes
    }

    pub(crate) fn slot_count(&self) -> usize {
        self.slots.len() / SLOT_ROW_LEN
    }

    pub(crate) fn slot(&self, i: usize) -> SlotEntry {
        let Some(row) = i.checked_mul(SLOT_ROW_LEN).and_then(|base| self.slots.get(base..base + SLOT_ROW_LEN)) else {
            return SlotEntry { symbol: [0u8; 32], record_id: [0u8; 32], code_off: NONE_U32, code_len: 0, relro_off: 0, relro_len: 0, flags: 0 };
        };
        let mut symbol = [0u8; 32];
        symbol.copy_from_slice(&row[0..32]);
        let mut record_id = [0u8; 32];
        record_id.copy_from_slice(&row[32..64]);
        SlotEntry {
            symbol,
            record_id,
            code_off: read_u32(row, 64),
            code_len: read_u32(row, 68),
            relro_off: read_u32(row, 72),
            relro_len: read_u32(row, 76),
            flags: read_u32(row, 80),
        }
    }

    pub(crate) fn static_count(&self) -> usize {
        self.statics.len() / STATIC_ROW_LEN
    }

    pub(crate) fn static_entry(&self, i: usize) -> Result<StaticEntry, BootImageError> {
        let row = i
            .checked_mul(STATIC_ROW_LEN)
            .and_then(|base| self.statics.get(base..base + STATIC_ROW_LEN)).ok_or_else(|| BootImageError::BadSection { what: "static entry index out of range" })?;
        let mut symbol = [0u8; 32];
        symbol.copy_from_slice(&row[0..32]);
        let room = Slab::from_byte(row[44]).ok_or_else(|| BootImageError::BadSection { what: "invalid static room byte" })?;
        Ok(StaticEntry {
            symbol,
            off: read_u32(row, 32),
            len: read_u32(row, 36),
            align: read_u32(row, 40),
            room,
        })
    }

    pub(crate) fn outside_count(&self) -> usize {
        self.outside.len() / OUTSIDE_ROW_LEN
    }

    pub(crate) fn outside_entry(&self, i: usize) -> Result<OutsideEntry, BootImageError> {
        let row = i
            .checked_mul(OUTSIDE_ROW_LEN)
            .and_then(|base| self.outside.get(base..base + OUTSIDE_ROW_LEN)).ok_or_else(|| BootImageError::BadSection { what: "outside entry index out of range" })?;
        let mut symbol = [0u8; 32];
        symbol.copy_from_slice(&row[0..32]);
        let weak = match row[40] {
            0 => false,
            1 => true,
            _ => return Err(BootImageError::BadSection { what: "invalid outside weak flag" }),
        };
        Ok(OutsideEntry {
            symbol,
            name_off: read_u32(row, 32),
            name_len: read_u32(row, 36),
            weak,
        })
    }

    pub(crate) fn outside_name(&self, entry: OutsideEntry) -> Option<&'b str> {
        let start = usize::try_from(entry.name_off).ok()?;
        let len = usize::try_from(entry.name_len).ok()?;
        let end = start.checked_add(len)?;
        core::str::from_utf8(self.outside_text.get(start..end)?).ok()
    }

    pub(crate) fn tls_var_count(&self) -> usize {
        self.tls_vars.len() / TLS_VAR_ROW_LEN
    }

    pub(crate) fn tls_var(&self, i: usize) -> TlsVarEntry {
        let Some(row) = i.checked_mul(TLS_VAR_ROW_LEN).and_then(|base| self.tls_vars.get(base..base + TLS_VAR_ROW_LEN)) else {
            return TlsVarEntry { symbol: [0u8; 32], template_static_index: NONE_U32, index_word_off: 0, var_index: NONE_U32 };
        };
        let mut symbol = [0u8; 32];
        symbol.copy_from_slice(&row[0..32]);
        TlsVarEntry {
            symbol,
            template_static_index: read_u32(row, 32),
            index_word_off: read_u32(row, 36),
            var_index: read_u32(row, 40),
        }
    }

    pub(crate) fn fix_count(&self) -> usize {
        self.fixes.len() / FIX_ROW_LEN
    }

    pub(crate) fn fix_entry(&self, i: usize) -> Result<FixEntry, BootImageError> {
        let row = i
            .checked_mul(FIX_ROW_LEN)
            .and_then(|base| self.fixes.get(base..base + FIX_ROW_LEN)).ok_or_else(|| BootImageError::BadSection { what: "fix entry index out of range" })?;
        let slab = Slab::from_byte(row[8]).ok_or_else(|| BootImageError::BadSection { what: "invalid fix slab" })?;
        let kind = FixKind::from_byte(row[9]).ok_or_else(|| BootImageError::BadSection { what: "invalid fix kind" })?;
        Ok(FixEntry { offset: read_u32(row, 0), index: read_u32(row, 4), slab, kind })
    }

    pub(crate) fn unwind_count(&self) -> usize {
        self.unwind_spans.len() / UNWIND_ROW_LEN
    }

    pub(crate) fn unwind_span(&self, i: usize) -> UnwindSpanEntry {
        let Some(row) = i.checked_mul(UNWIND_ROW_LEN).and_then(|base| self.unwind_spans.get(base..base + UNWIND_ROW_LEN)) else {
            return UnwindSpanEntry { code_lo_off: 0, code_hi_off: 0, eh_at_off: 0, eh_len: 0, slot: NONE_U32 };
        };
        UnwindSpanEntry {
            code_lo_off: read_u32(row, 0),
            code_hi_off: read_u32(row, 4),
            eh_at_off: read_u32(row, 8),
            eh_len: read_u32(row, 12),
            slot: read_u32(row, 16),
        }
    }
}

/// Pure sans-IO `BZBI01` builder: lays out all `groups` against `code_base = 0` and
/// `data_base = 0` for `geometry`, records every absolute-pointer `Fix` and pre-sorted
/// `UnwindSpanEntry`, and appends the canonical sealed `BZBI01` bytes to `out`.
pub(crate) fn build_image(
    head: StartHead,
    groups: &[GroupInput<'_>],
    geometry: Geometry,
    closed_prefix: bool,
    alloc: Alloc<'_>,
    out: &mut AVec<'_, u8>,
) -> Result<(), BootImageError> {
    let tls_desc_sym = blaze_ladder::symbols::tls_desc_symbol().0;
    let tls_ender_sym = blaze_ladder::tls_index::tls_ender_symbol().0;

    // 1. Decode all code views & datum views upfront so every later step works on validated views.
    let mut code_views = with alloc = alloc { Scratch::with_capacity(groups.len()) };
    let mut all_datums = with alloc = alloc { Scratch::new() };
    let mut datum_seen = guard(Map::<[u8; 32], usize, _>::with_hasher(BuildKeyHasher::default()), alloc);
    let mut has_tls = false;

    for (gi, g) in groups.iter().enumerate() {
        let view = read_record(g.code_bytes).map_err(|why| BootImageError::DecodeCode { symbol: g.symbol, why })?;
        if g.names_tls_desc {
            has_tls = true;
        }
        for t in 0..view.targets() {
            let target = view.target(t);
            if target.space == Space::Tls || target.symbol.0 == tls_desc_sym {
                has_tls = true;
            }
        }
        with alloc = alloc {
            code_views.push(view);
        }
        for d in g.datums {
            if !datum_seen.0.contains_key(&d.symbol) {
                let dview = DatumView::read(d.bytes).map_err(|why| BootImageError::DecodeDatum { symbol: d.symbol, why })?;
                let idx = all_datums.len();
                with alloc = alloc {
                    datum_seen.0.insert(d.symbol, idx);
                    all_datums.push((gi, d.symbol, dview));
                }
            }
        }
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
    let mut bound_seen = guard(Map::<[u8; 32], (), _>::with_hasher(BuildKeyHasher::default()), alloc);
    for g in groups {
        if (with alloc = alloc { bound_seen.0.insert(g.symbol, ()) }).is_some() {
            return Err(BootImageError::DuplicateSlot { symbol: g.symbol });
        }
        let s = ensure_slot(g.symbol, &mut slot_list, &mut slot_map.0)?;
        with alloc = alloc {
            group_slots.push(s);
        }
    }
    for (_, _, dview) in all_datums.iter() {
        for t in 0..dview.targets() {
            let target = dview.target(t);
            if target.space == Space::Func {
                let _ = ensure_slot(target.symbol.0, &mut slot_list, &mut slot_map.0)?;
            }
        }
    }
    for view in code_views.iter() {
        for t in 0..view.targets() {
            let target = view.target(t);
            if target.space == Space::Func {
                let _ = ensure_slot(target.symbol.0, &mut slot_list, &mut slot_map.0)?;
            }
        }
    }

    // 3. Layout pass 1: executable code slab [0 .. code_exec_len).
    let mut code_cursor = 0usize;
    let mut group_code_off = with alloc = alloc { Scratch::with_capacity(groups.len()) };
    for view in code_views.iter() {
        let align = 1usize << usize::from(view.code_align());
        let off = code_cursor.checked_next_multiple_of(align).ok_or_else(|| BootImageError::Overflow { what: "code align" })?;
        let end = off.checked_add(view.code().len()).ok_or_else(|| BootImageError::Overflow { what: "code len" })?;
        with alloc = alloc {
            group_code_off.push(u32::try_from(off).map_err(|_| BootImageError::Overflow { what: "code_off" })?);
        }
        code_cursor = end;
    }
    let code_exec_len = code_cursor.checked_next_multiple_of(16).ok_or_else(|| BootImageError::Overflow { what: "code_exec_len" })?;

    // 4. Layout pass 1: non-executable area data (RO statics, relro, eh, TLS index words) + writable/zeroed data.
    let mut area_cursor = code_exec_len;
    let mut data_cursor = 0usize;

    let mut static_list = with alloc = alloc { Scratch::with_capacity(all_datums.len() + usize::from(has_tls)) };
    let mut static_map = guard(Map::<[u8; 32], u32, _>::with_hasher(BuildKeyHasher::default()), alloc);

    // 4a. Read-only and initialized writable statics first.
    let mut zeroed_indices = with alloc = alloc { Scratch::new() };
    for (di, &(_, sym, dview)) in all_datums.iter().enumerate() {
        if static_list.len() >= MOST_STATICS {
            return Err(BootImageError::LimitExceeded { what: "statics", count: static_list.len() + 1, cap: MOST_STATICS });
        }
        let idx = u32::try_from(static_list.len()).map_err(|_| BootImageError::Overflow { what: "static index" })?;
        let align_usize = usize::try_from(dview.align()).map_err(|_| BootImageError::Overflow { what: "static align" })?;
        let align_u32 = u32::try_from(align_usize).map_err(|_| BootImageError::Overflow { what: "static align u32" })?;
        let len_usize = usize::try_from(dview.len()).map_err(|_| BootImageError::Overflow { what: "static len" })?;
        let len_u32 = u32::try_from(len_usize).map_err(|_| BootImageError::Overflow { what: "static len u32" })?;
        match dview.place() {
            DatumPlace::ReadOnly => {
                let off = area_cursor.checked_next_multiple_of(align_usize).ok_or_else(|| BootImageError::Overflow { what: "ro static align" })?;
                area_cursor = off.checked_add(len_usize.max(1)).ok_or_else(|| BootImageError::Overflow { what: "ro static len" })?;
                let off_u32 = u32::try_from(off).map_err(|_| BootImageError::Overflow { what: "ro static off" })?;
                with alloc = alloc {
                    static_list.push(StaticEntry { symbol: sym, off: off_u32, len: len_u32, align: align_u32, room: Slab::Area });
                }
            }
            DatumPlace::Writable => {
                let off = data_cursor.checked_next_multiple_of(align_usize).ok_or_else(|| BootImageError::Overflow { what: "rw static align" })?;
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
        let off = data_reserved_cursor.checked_next_multiple_of(align_usize).ok_or_else(|| BootImageError::Overflow { what: "zeroed off" })?;
        data_reserved_cursor = off.checked_add(len_usize.max(1)).ok_or_else(|| BootImageError::Overflow { what: "zeroed end" })?;
        st.off = u32::try_from(off).map_err(|_| BootImageError::Overflow { what: "zeroed off u32" })?;
    }
    let data_reserved_len = data_reserved_cursor;

    // 4b. Relro parts.
    let mut group_relro_off = with alloc = alloc { Scratch::with_capacity(groups.len()) };
    for view in code_views.iter() {
        if view.relro().is_empty() {
            with alloc = alloc {
                group_relro_off.push(0);
            }
        } else {
            let align = 1usize << usize::from(view.relro_align());
            let off = area_cursor.checked_next_multiple_of(align).ok_or_else(|| BootImageError::Overflow { what: "relro align" })?;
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
    let mut group_eh_off = with alloc = alloc { Scratch::with_capacity(groups.len()) };
    let mut eh_scratch: AVec<'_, u8> = Vec::new_in(alloc);
    for ((view, g), &code_off) in code_views.iter().zip(groups.iter()).zip(group_code_off.iter()) {
        let uw = view.unwind().map_err(|why| BootImageError::Unwind { symbol: g.symbol, why })?;
        if uw.frame().is_none() {
            with alloc = alloc {
                group_eh_off.push(NONE_U32);
            }
            continue;
        }
        let code_at = u64::from(geometry.area_start) + u64::from(code_off);
        eh::entry(&uw, Placed { entry_at: 0, code_at, personality: personality_thunk }, &mut eh_scratch)
            .map_err(|why| BootImageError::Eh { symbol: g.symbol, why })?;
        let off = area_cursor.checked_next_multiple_of(8).ok_or_else(|| BootImageError::Overflow { what: "eh align" })?;
        area_cursor = off.checked_add(eh_scratch.len()).ok_or_else(|| BootImageError::Overflow { what: "eh len" })?;
        with alloc = alloc {
            group_eh_off.push(u32::try_from(off).map_err(|_| BootImageError::Overflow { what: "eh off" })?);
        }
    }

    // 4d. Thread-local descriptor and index words live in the virtual reserved tail
    // `[area_bytes_len .. area_reserved_len)` (0 bytes on disk), matching the exact reservation
    // sequence of `blaze-launch-rt/src/run_mode/thread_locals.rs` (`make_thread_locals` followed
    // by `Made::index_word` in canonical sorted order).
    let area_bytes_len = area_cursor;
    let mut tls_symbols = with alloc = alloc { Scratch::new() };
    if has_tls {
        for view in code_views.iter() {
            for t in 0..view.targets() {
                let target = view.target(t);
                if target.space == Space::Tls {
                    with alloc = alloc {
                        tls_symbols.push(target.symbol.0);
                    }
                }
            }
        }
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
        let desc_off = area_bytes_len.checked_next_multiple_of(16).ok_or_else(|| BootImageError::Overflow { what: "tls desc align" })?;
        let desc_total = TLS_DESC_BYTES
            .checked_add(usize::try_from(TLS_CAP).map_err(|_| BootImageError::Overflow { what: "tls cap" })? * TLS_ROW_BYTES).ok_or_else(|| BootImageError::Overflow { what: "tls desc size" })?;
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
    let mut fixes = with alloc = alloc { Scratch::<FixEntry>::new() };
    let mut unwind_spans = with alloc = alloc { Scratch::with_capacity(groups.len()) };

    // Fill read-only and initialized writable datums.
    for &(_, sym, dview) in all_datums.iter() {
        if matches!(dview.place(), DatumPlace::Zeroed { .. }) {
            continue;
        }
        let Some(&st_idx) = static_map.0.get(&sym) else {
            return Err(BootImageError::MissingStatic { symbol: sym });
        };
        let st_usize = usize::try_from(st_idx).map_err(|_| BootImageError::Overflow { what: "st_idx" })?;
        let st = *static_list.get(st_usize).ok_or_else(|| BootImageError::MissingStatic { symbol: sym })?;
        let off = usize::try_from(st.off).map_err(|_| BootImageError::Overflow { what: "static off" })?;
        let len = dview.bytes().len();
        let end = off.checked_add(len).ok_or_else(|| BootImageError::Overflow { what: "static end" })?;
        let (base_at, dst_slice) = match st.room {
            Slab::Area => (
                u64::from(geometry.area_start) + u64::from(st.off),
                area_bytes.0.get_mut(off..end).ok_or_else(|| BootImageError::BadSection { what: "area static slice out of range" })?,
            ),
            Slab::Data => (
                u64::from(st.off),
                data_bytes.0.get_mut(off..end).ok_or_else(|| BootImageError::BadSection { what: "data static slice out of range" })?,
            ),
        };
        let mut binder = BuildBinder {
            alloc,
            geometry,
            slot_map: &slot_map.0,
            static_map: &static_map.0,
            static_list: &static_list,
            tls_var_map: &tls_var_map.0,
            outside_map: &mut outside_map.0,
            outside_list: &mut outside_list,
            outside_text: &mut outside_text,
            names: BuildNames::Datum(dview),
            refused: None,
        };
        let filled = datum::fill(&dview, CodeSymbol(sym), base_at, &mut binder, dst_slice);
        match binder.refused {
            Some(why) => return Err(why),
            None => binder.refused = None,
        }
        filled.map_err(|why| BootImageError::Fill { symbol: sym, why })?;

        // Record rebase fixes for every word of the datum.
        for w in 0..dview.words() {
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
            with alloc = alloc {
                push_fix(&mut fixes, FixEntry { offset: fix_off, index, slab: st.room, kind })?;
            }
        }
    }

    // Place every function group's code, relro, and `.eh_frame`.
    for (gi, g) in groups.iter().enumerate() {
        let view = *code_views.get(gi).ok_or_else(|| BootImageError::BadSection { what: "code_views index out of range" })?;
        let slot_idx = *group_slots.get(gi).ok_or_else(|| BootImageError::BadSection { what: "group_slots index out of range" })?;
        let code_off = *group_code_off.get(gi).ok_or_else(|| BootImageError::BadSection { what: "group_code_off index out of range" })?;
        let code_len = u32::try_from(view.code().len()).map_err(|_| BootImageError::Overflow { what: "code_len" })?;
        let relro_off = *group_relro_off.get(gi).ok_or_else(|| BootImageError::BadSection { what: "group_relro_off index out of range" })?;
        let relro_len = u32::try_from(view.relro().len()).map_err(|_| BootImageError::Overflow { what: "relro_len" })?;

        let code_start = usize::try_from(code_off).map_err(|_| BootImageError::Overflow { what: "code_start" })?;
        let code_end = code_start + view.code().len();
        let relro_start = usize::try_from(relro_off).map_err(|_| BootImageError::Overflow { what: "relro_start" })?;
        let relro_end = relro_start + view.relro().len();

        let code_at = u64::from(geometry.area_start) + u64::from(code_off);
        let relro_at = if relro_len == 0 {
            u64::from(geometry.area_start)
        } else {
            u64::from(geometry.area_start) + u64::from(relro_off)
        };

        let mut binder = BuildBinder {
            alloc,
            geometry,
            slot_map: &slot_map.0,
            static_map: &static_map.0,
            static_list: &static_list,
            tls_var_map: &tls_var_map.0,
            outside_map: &mut outside_map.0,
            outside_list: &mut outside_list,
            outside_text: &mut outside_text,
            names: BuildNames::Code(view),
            refused: None,
        };
        // Code slab is strictly below `code_exec_len` and relro slab is at/above `code_exec_len`,
        // so `split_at_mut(code_exec_len)` gives disjoint mutable slices with zero extra copy!
        let (exec_slab, ro_slab) = area_bytes.0.split_at_mut(code_exec_len);
        let code_dst = exec_slab
            .get_mut(code_start..code_end).ok_or_else(|| BootImageError::BadSection { what: "code slice out of range" })?;
        let mut empty_relro = [0u8; 0];
        let relro_dst: &mut [u8] = if relro_len == 0 {
            &mut empty_relro
        } else {
            let rel_start = relro_start.checked_sub(code_exec_len).ok_or_else(|| BootImageError::BadSection { what: "relro before code_exec_len" })?;
            let rel_end = relro_end.checked_sub(code_exec_len).ok_or_else(|| BootImageError::BadSection { what: "relro end before code_exec_len" })?;
            ro_slab
                .get_mut(rel_start..rel_end).ok_or_else(|| BootImageError::BadSection { what: "relro slice out of range" })?
        };

        let placed = place_resolved(
            &view,
            CodeSymbol(g.symbol),
            At { code: code_at, relro: relro_at },
            &mut binder,
            code_dst,
            relro_dst,
            g.values,
        );
        match binder.refused {
            Some(why) => return Err(why),
            None => binder.refused = None,
        }
        placed.map_err(|why| BootImageError::Place { symbol: g.symbol, why })?;

        // Record rebase fixes for relro words.
        for w in 0..view.words() {
            let word = view.word(w);
            let fix_off = relro_off.checked_add(word.at).ok_or_else(|| BootImageError::Overflow { what: "relro word off" })?;
            let (kind, index) = match word.target {
                OWN_CODE | OWN_RELRO => (FixKind::CodeBase, 0),
                t_idx => {
                    let target = view.target(usize::try_from(t_idx).map_err(|_| BootImageError::Overflow { what: "code word target" })?);
                    binder.fix_for_value(target)?
                }
            };
            with alloc = alloc {
                push_fix(&mut fixes, FixEntry { offset: fix_off, index, slab: Slab::Area, kind })?;
            }
        }

        // Update slot metadata.
        let slot_usize = usize::try_from(slot_idx).map_err(|_| BootImageError::Overflow { what: "slot_idx" })?;
        let slot_entry = slot_list.get_mut(slot_usize).ok_or_else(|| BootImageError::BadSection { what: "slot_list index out of range" })?;
        *slot_entry = SlotEntry {
            symbol: g.symbol,
            record_id: g.record_id,
            code_off,
            code_len,
            relro_off,
            relro_len,
            flags: g.slot_flags & SLOT_FLAGS_KNOWN,
        };

        // Build `.eh_frame` + LSDA entry and verify & record its 1–3 ABSPTR CodeBase fixes.
        let eh_off = *group_eh_off.get(gi).ok_or_else(|| BootImageError::BadSection { what: "group_eh_off index out of range" })?;
        if eh_off != NONE_U32 {
            let uw = view.unwind().map_err(|why| BootImageError::Unwind { symbol: g.symbol, why })?;
            let entry_at = u64::from(geometry.area_start) + u64::from(eh_off);
            let parts = eh::entry(&uw, Placed { entry_at, code_at, personality: personality_thunk }, &mut eh_scratch)
                .map_err(|why| BootImageError::Eh { symbol: g.symbol, why })?;
            let eh_start = usize::try_from(eh_off).map_err(|_| BootImageError::Overflow { what: "eh_start" })?;
            let eh_end = eh_start + eh_scratch.len();
            area_bytes.0
                .get_mut(eh_start..eh_end).ok_or_else(|| BootImageError::BadSection { what: "eh slice out of range" })?
                .copy_from_slice(&eh_scratch);

            // Verify exact ABSPTR byte offsets written by `blaze_code::eh::entry` before recording fixes.
            if uw.lands() {
                let p_addr = personality_thunk.ok_or_else(|| BootImageError::Eh { symbol: g.symbol, why: EhError::NoPersonality })?;
                if eh_scratch.get(19..27) != Some(&p_addr.to_le_bytes()) {
                    return Err(BootImageError::EhOffsetMismatch { symbol: g.symbol, what: "CIE personality" });
                }
                with alloc = alloc {
                    push_fix(&mut fixes, FixEntry { offset: eh_off + 19, index: 0, slab: Slab::Area, kind: FixKind::CodeBase })?;
                }
            }
            let fde_code_off = parts.fde + 8;
            if eh_scratch.get(fde_code_off..fde_code_off + 8) != Some(&code_at.to_le_bytes()) {
                return Err(BootImageError::EhOffsetMismatch { symbol: g.symbol, what: "FDE code_at" });
            }
            let fde_code_u32 = u32::try_from(fde_code_off).map_err(|_| BootImageError::Overflow { what: "fde_code_off" })?;
            with alloc = alloc {
                push_fix(&mut fixes, FixEntry { offset: eh_off + fde_code_u32, index: 0, slab: Slab::Area, kind: FixKind::CodeBase })?;
            }

            if let Some(lsda_rel) = parts.lsda {
                let fde_lsda_off = parts.fde + 25;
                let lsda_rel_u64 = u64::try_from(lsda_rel).map_err(|_| BootImageError::Overflow { what: "lsda_rel" })?;
                let lsda_addr = entry_at + lsda_rel_u64;
                if eh_scratch.get(fde_lsda_off..fde_lsda_off + 8) != Some(&lsda_addr.to_le_bytes()) {
                    return Err(BootImageError::EhOffsetMismatch { symbol: g.symbol, what: "FDE lsda" });
                }
                let fde_lsda_u32 = u32::try_from(fde_lsda_off).map_err(|_| BootImageError::Overflow { what: "fde_lsda_off" })?;
                with alloc = alloc {
                    push_fix(&mut fixes, FixEntry { offset: eh_off + fde_lsda_u32, index: 0, slab: Slab::Area, kind: FixKind::CodeBase })?;
                }
            }

            let eh_len = u32::try_from(parts.lsda.unwrap_or(eh_scratch.len())).map_err(|_| BootImageError::Overflow { what: "eh_len" })?;
            if code_len > 0 && eh_len > 0 {
                if unwind_spans.len() >= MOST_UNWIND_SPANS {
                    return Err(BootImageError::LimitExceeded { what: "unwind_spans", count: unwind_spans.len() + 1, cap: MOST_UNWIND_SPANS });
                }
                with alloc = alloc {
                    unwind_spans.push(UnwindSpanEntry {
                        code_lo_off: code_off,
                        code_hi_off: code_off + code_len,
                        eh_at_off: eh_off,
                        eh_len,
                        slot: slot_idx,
                    });
                }
            }
        }
    }

    // 6. Encode header + all sections canonically, then stamp BLAKE3 digest in [16..48].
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
    let header_words = [
        VERSION,
        flags,
    ];
    out.extend_from_slice(&MAGIC);
    for w in header_words {
        out.extend_from_slice(&w.to_le_bytes());
    }
    // Digest placeholder [16..48], filled at the end.
    out.extend_from_slice(&[0u8; 32]);
    // [48..80]: entry_symbol.
    out.extend_from_slice(&head.line.symbol.0);
    // [80..176]: 24 u32 fields.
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
    for w in meta_words {
        out.extend_from_slice(&w.to_le_bytes());
    }
    // [176..224]: opt header summary (count + reserved + 32-byte digest + 8-byte reserved).
    out.extend_from_slice(&opt_slot_count.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend_from_slice(&opt_digest);
    out.extend_from_slice(&[0u8; 8]);
    debug_assert_eq!(out.len() - start_pos, HEADER_LEN);

    let pad8 = |buf: &mut AVec<'_, u8>, base: usize| {
        while !(buf.len() - base).is_multiple_of(8) {
            buf.push(0);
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

    // Section 4: statics (48 bytes each)
    for st in static_list.iter() {
        out.extend_from_slice(&st.symbol);
        out.extend_from_slice(&st.off.to_le_bytes());
        out.extend_from_slice(&st.len.to_le_bytes());
        out.extend_from_slice(&st.align.to_le_bytes());
        out.push(st.room as u8);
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
        out.push(fix.slab as u8);
        out.push(fix.kind as u8);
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

    let total_len = out.len() - start_pos;
    if total_len > MOST_IMAGE_BYTES {
        out.truncate(start_pos);
        return Err(BootImageError::Oversized { len: total_len });
    }
    let payload = out.get(start_pos + 48..).ok_or_else(|| BootImageError::Short { len: out.len(), want: start_pos + 48 })?;
    let digest = blaze_blake3::hash(payload);
    let out_len = out.len();
    out.get_mut(start_pos + 16..start_pos + 48).ok_or_else(|| BootImageError::Short { len: out_len, want: start_pos + 48 })?
        .copy_from_slice(&digest);
    Ok(())
}

fn push_fix(fixes: &mut CapVec<FixEntry>, fix: FixEntry) -> Result<(), BootImageError> using alloc: Alloc<'_> {
    if fixes.len() >= MOST_FIXES {
        return Err(BootImageError::LimitExceeded { what: "fixes", count: fixes.len() + 1, cap: MOST_FIXES });
    }
    fixes.push(fix);
    Ok(())
}

#[derive(Clone, Copy)]
enum BuildNames<'a> {
    Code(RecordView<'a>),
    Datum(DatumView<'a>),
}

impl<'a> BuildNames<'a> {
    fn name(self, symbol: CodeSymbol) -> Option<&'a str> {
        match self {
            BuildNames::Code(v) => v.name(symbol),
            BuildNames::Datum(v) => v.name(symbol),
        }
    }
}

struct BuildBinder<'b, 'a> {
    alloc: Alloc<'a>,
    geometry: Geometry,
    slot_map: &'b Map<[u8; 32], u32, BuildKeyHasher>,
    static_map: &'b Map<[u8; 32], u32, BuildKeyHasher>,
    static_list: &'b [StaticEntry],
    tls_var_map: &'b Map<[u8; 32], u32, BuildKeyHasher>,
    outside_map: &'b mut Map<[u8; 32], u32, BuildKeyHasher>,
    outside_list: &'b mut CapVec<OutsideEntry>,
    outside_text: &'b mut CapVec<u8>,
    names: BuildNames<'b>,
    refused: Option<BootImageError>,
}

impl BuildBinder<'_, '_> {
    fn ensure_outside(&mut self, sym: [u8; 32], weak: bool) -> Result<u32, BootImageError> {
        if let Some(&idx) = self.outside_map.get(&sym) {
            // Promote weak -> strong if any strong reference exists.
            if !weak
                && let Ok(i) = usize::try_from(idx)
                && let Some(entry) = self.outside_list.get_mut(i)
            {
                entry.weak = false;
            }
            return Ok(idx);
        }
        let Some(name) = self.names.name(CodeSymbol(sym)) else {
            return Err(BootImageError::MissingOutsideName { symbol: sym });
        };
        if self.outside_list.len() >= MOST_OUTSIDE {
            return Err(BootImageError::LimitExceeded { what: "outside", count: self.outside_list.len() + 1, cap: MOST_OUTSIDE });
        }
        if self.outside_text.len().saturating_add(name.len()) > MOST_OUTSIDE_TEXT {
            return Err(BootImageError::LimitExceeded {
                what: "outside_text",
                count: self.outside_text.len().saturating_add(name.len()),
                cap: MOST_OUTSIDE_TEXT,
            });
        }
        let name_off = u32::try_from(self.outside_text.len()).map_err(|_| BootImageError::Overflow { what: "outside_text off" })?;
        let name_len = u32::try_from(name.len()).map_err(|_| BootImageError::Overflow { what: "outside_text len" })?;
        let alloc = self.alloc;
        with alloc = alloc {
            self.outside_text.extend_from_slice(name.as_bytes());
        }
        let idx = u32::try_from(self.outside_list.len()).map_err(|_| BootImageError::Overflow { what: "outside index" })?;
        with alloc = alloc {
            self.outside_list.push(OutsideEntry { symbol: sym, name_off, name_len, weak });
            self.outside_map.insert(sym, idx);
        }
        Ok(idx)
    }

    fn fix_for_value(&mut self, target: Target) -> Result<(FixKind, u32), BootImageError> {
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
                let idx = self.ensure_outside(target.symbol.0, target.space == Space::WeakOutside)?;
                Ok((FixKind::Outside, idx))
            }
            Space::Tls => Err(BootImageError::UnsupportedTarget { symbol: target.symbol.0, space: Space::Tls }),
        }
    }

    fn fail(&mut self, target: Target, why: BootImageError) -> ImageError {
        if self.refused.is_none() {
            self.refused = Some(why);
        } else {
            bstd::error::ignored(why, Ignore::AfterFirstRefusal);
        }
        ImageError::Unbound { target }
    }
}

impl Words for BuildBinder<'_, '_> {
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
                let idx = match self.ensure_outside(target.symbol.0, target.space == Space::WeakOutside) {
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
                if let Err(why) = self.ensure_outside(target.symbol.0, target.space == Space::WeakOutside) {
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

/// Pure sans-IO rebase helper: applies all `Fix` entries of `view` onto mutable copies of
/// `area_buf` and `data_buf` for the given runtime `(code_base, data_base, outside_addrs)`.
#[cfg_attr(not(test), allow(dead_code, reason = "exercised by boot_image unit tests to prove rebase determinism"))]
pub(crate) fn rebase_buffers(
    view: &ImageView<'_>,
    code_base: u64,
    data_base: u64,
    outside_addrs: &[u64],
    area_buf: &mut [u8],
    data_buf: &mut [u8],
) -> Result<(), BootImageError> {
    if area_buf.len() < view.area_bytes().len() || data_buf.len() < view.data_bytes().len() {
        return Err(BootImageError::BadSection { what: "rebase buffer shorter than image slab" });
    }
    if outside_addrs.len() != view.outside_count() {
        return Err(BootImageError::BadSection { what: "outside_addrs length mismatch" });
    }
    area_buf
        .get_mut(..view.area_bytes().len()).ok_or_else(|| BootImageError::BadSection { what: "rebase buffer shorter than image slab" })?
        .copy_from_slice(view.area_bytes());
    data_buf
        .get_mut(..view.data_bytes().len()).ok_or_else(|| BootImageError::BadSection { what: "rebase buffer shorter than image slab" })?
        .copy_from_slice(view.data_bytes());
    for i in 0..view.fix_count() {
        let fix = view.fix_entry(i)?;
        let delta = match fix.kind {
            FixKind::CodeBase => code_base,
            FixKind::DataBase => data_base,
            FixKind::Outside => {
                let idx = usize::try_from(fix.index).map_err(|_| BootImageError::Overflow { what: "outside fix idx" })?;
                *outside_addrs.get(idx).ok_or_else(|| BootImageError::BadSection { what: "outside fix index out of range" })?
            }
        };
        let off = usize::try_from(fix.offset).map_err(|_| BootImageError::Overflow { what: "fix off" })?;
        let target_buf: &mut [u8] = match fix.slab {
            Slab::Area => area_buf,
            Slab::Data => data_buf,
        };
        let Some(slot) = target_buf.get_mut(off..off + 8) else {
            return Err(BootImageError::BadSection { what: "fix offset past target buffer" });
        };
        let mut raw = [0u8; 8];
        raw.copy_from_slice(slot);
        let updated = u64::from_le_bytes(raw).wrapping_add(delta).to_le_bytes();
        slot.copy_from_slice(&updated);
    }
    Ok(())
}

/// Filters `groups` to the standing subset whose named statics are all satisfied by the
/// thread-local descriptor, earlier kept groups' `data()`, or the group's own `data()`.
pub(crate) fn filter_standing_groups<'b, 'a>(
    groups: impl Iterator<Item = TodayGroup<'b>>,
    alloc: Alloc<'a>,
) -> Scratch<'a, TodayGroup<'b>> {
    let descriptor = blaze_ladder::symbols::tls_desc_symbol().0;
    let mut on = guard(Map::<[u8; 32], (), _>::with_hasher(BuildKeyHasher::default()), alloc);
    let mut kept = with alloc = alloc { Scratch::new() };
    for group in groups {
        let view = group.view();
        let stands = |sym: &[u8; 32]| *sym == descriptor || on.0.contains_key(sym) || view.data().any(|d| d.symbol.0 == *sym);
        if !view.named().all(|sym| stands(&sym.0)) {
            continue;
        }
        with alloc = alloc {
            for datum in view.data() {
                on.0.insert(datum.symbol.0, ());
            }
            kept.push(group);
        }
    }
    kept
}

/// Resolves a list of [`Group`]s (e.g. from `needs.first()` at exit) against `store`, builds
/// a `BZBI01` image into `out`, and returns `Ok(true)` if built, or `Ok(false)` if any record
/// was missing from the store (e.g. unkeyed instance) so the caller can skip caching cleanly.
pub(crate) fn build_from_groups<'g, 'a, 'o, F: Front, I: Iterator<Item = Group<'g>>>(
    head: StartHead,
    groups: I,
    front: &F,
    store: &dyn CodeStore,
    geometry: Geometry,
    closed_prefix: bool,
    alloc: Alloc<'a>,
    out: &mut AVec<'o, u8>,
) -> Result<bool, BootImageError> {
    build_from_groups_with_opt(head, groups, front, store, None, None, geometry, closed_prefix, alloc, out)
}

// Owns the gathered record slices since `store.get` borrows the store per call.
struct StagedGroup<'a> {
    symbol: [u8; 32],
    record_id: [u8; 32],
    code_bytes: AVec<'a, u8>,
    values: AVec<'a, u8>,
    datums: Scratch<'a, ([u8; 32], AVec<'a, u8>)>,
    names_tls_desc: bool,
    slot_flags: u32,
}

/// Like [`build_from_groups`], preferring any opt-promoted `CodeRecord` in `opt` over the
/// group's `-O0` record so subsequent runs mmap-boot straight into opt machine code, and marking
/// verified non-tierable symbols in `no_tierup` with [`SLOT_FLAG_NO_TIERUP`].
#[expect(clippy::too_many_arguments, reason = "image builder with optional opt record overrides")]
pub(crate) fn build_from_groups_with_opt<'g, 'a, 'o, F: Front, I: Iterator<Item = Group<'g>>>(
    head: StartHead,
    groups: I,
    front: &F,
    store: &dyn CodeStore,
    opt: Option<&ByHash<[u8; 32], OptOverride<'_>, Alloc<'_>>>,
    no_tierup: Option<&ByHash<[u8; 32], (), Alloc<'_>>>,
    geometry: Geometry,
    closed_prefix: bool,
    alloc: Alloc<'a>,
    out: &mut AVec<'o, u8>,
) -> Result<bool, BootImageError> {
    let descriptor = blaze_ladder::symbols::tls_desc_symbol().0;
    let mut staged = with alloc = alloc { Scratch::new() };
    for group in groups {
        let code = group.code;
        let (record_id, code_bytes, values, slot_flags) = if let Some(promoted) = opt.and_then(|map| map.get(&code.symbol.0))
            && blaze_blake3::hash(promoted.code_bytes) == promoted.record_id
        {
            (
                promoted.record_id,
                Vec::from_slice_in(promoted.code_bytes, alloc),
                Vec::from_slice_in(promoted.values, alloc),
                SLOT_FLAG_OPT,
            )
        } else {
            let Some(entry) = entry_of(store, code.key).map_err(BootImageError::Store)? else {
                return Ok(false);
            };
            let rec_bytes = front.record_of(entry).map_err(BootImageError::Entry)?;
            if store.pointed(code.key).map_err(BootImageError::Store)?.is_some() && blaze_blake3::hash(rec_bytes) != code.record.0 {
                return Ok(false);
            }
            let flags = if no_tierup.is_some_and(|set| set.contains_key(&code.symbol.0)) {
                SLOT_FLAG_NO_TIERUP
            } else {
                0
            };
            (
                code.record.0,
                Vec::from_slice_in(rec_bytes, alloc),
                Vec::from_slice_in(group.values, alloc),
                flags,
            )
        };
        let mut datums = with alloc = alloc { Scratch::with_capacity(group.data.len()) };
        for d in group.data {
            let Some(datum_bytes) = fetch_datum_bytes(d, front, store, alloc)? else {
                return Ok(false);
            };
            with alloc = alloc {
                datums.push((d.symbol.0, datum_bytes));
            }
        }
        let names_tls_desc = group.named.iter().any(|s| s.0 == descriptor);
        with alloc = alloc {
            staged.push(StagedGroup {
                symbol: code.symbol.0,
                record_id,
                code_bytes,
                values,
                datums,
                names_tls_desc,
                slot_flags,
            });
        }
    }

    if staged.is_empty() {
        return Ok(false);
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
    for (sg, &(from, to)) in staged.iter().zip(datum_spans.iter()) {
        let datums = flat_datums.get(from..to).ok_or_else(|| BootImageError::BadSection { what: "datum span out of range" })?;
        with alloc = alloc {
            inputs.push(GroupInput {
                symbol: sg.symbol,
                record_id: sg.record_id,
                code_bytes: sg.code_bytes.as_slice(),
                values: sg.values.as_slice(),
                datums,
                names_tls_desc: sg.names_tls_desc,
                slot_flags: sg.slot_flags,
            });
        }
    }
    build_image(head, inputs.as_slice(), geometry, closed_prefix, alloc, out)?;
    Ok(true)
}

/// Like [`build_from_groups`], for a slice of [`TodayGroup`]s (used for closed-prefix images).
pub(crate) fn build_from_today_groups<F: Front>(
    head: StartHead,
    groups: &[TodayGroup<'_>],
    front: &F,
    store: &dyn CodeStore,
    geometry: Geometry,
    closed_prefix: bool,
    alloc: Alloc<'_>,
    out: &mut AVec<'_, u8>,
) -> Result<bool, BootImageError> {
    build_from_today_groups_with_opt(head, groups, front, store, None, None, geometry, closed_prefix, alloc, out)
}

/// Like [`build_from_today_groups`], preferring any opt-promoted `CodeRecord` in `opt` and
/// marking verified non-tierable symbols in `no_tierup` with [`SLOT_FLAG_NO_TIERUP`].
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
    out: &mut AVec<'_, u8>,
) -> Result<bool, BootImageError> {
    let descriptor = blaze_ladder::symbols::tls_desc_symbol().0;
    let mut staged = with alloc = alloc { Scratch::with_capacity(groups.len()) };
    for group in groups {
        let code = group.code();
        let view = group.view();
        let (record_id, code_bytes, values, slot_flags) = if let Some(promoted) = opt.and_then(|map| map.get(&code.symbol.0))
            && blaze_blake3::hash(promoted.code_bytes) == promoted.record_id
        {
            (
                promoted.record_id,
                Vec::from_slice_in(promoted.code_bytes, alloc),
                Vec::from_slice_in(promoted.values, alloc),
                SLOT_FLAG_OPT,
            )
        } else {
            let Some(entry) = entry_of(store, code.key).map_err(BootImageError::Store)? else {
                return Ok(false);
            };
            let rec_bytes = front.record_of(entry).map_err(BootImageError::Entry)?;
            if store.pointed(code.key).map_err(BootImageError::Store)?.is_some() && blaze_blake3::hash(rec_bytes) != code.record.0 {
                return Ok(false);
            }
            let mut values: AVec<'_, u8> = Vec::new_in(alloc);
            for chunk in view.values() {
                values.extend_from_slice(chunk);
            }
            let flags = if no_tierup.is_some_and(|set| set.contains_key(&code.symbol.0)) {
                SLOT_FLAG_NO_TIERUP
            } else {
                0
            };
            (code.record.0, Vec::from_slice_in(rec_bytes, alloc), values, flags)
        };
        let mut datums = with alloc = alloc { Scratch::new() };
        for d in view.data() {
            let Some(datum_bytes) = fetch_datum_bytes(&d, front, store, alloc)? else {
                return Ok(false);
            };
            with alloc = alloc {
                datums.push((d.symbol.0, datum_bytes));
            }
        }
        let names_tls_desc = view.named().any(|s| s.0 == descriptor);
        with alloc = alloc {
            staged.push(StagedGroup {
                symbol: code.symbol.0,
                record_id,
                code_bytes,
                values,
                datums,
                names_tls_desc,
                slot_flags,
            });
        }
    }
    if staged.is_empty() {
        return Ok(false);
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
    for (sg, &(from, to)) in staged.iter().zip(datum_spans.iter()) {
        let datums = flat_datums.get(from..to).ok_or_else(|| BootImageError::BadSection { what: "datum span out of range" })?;
        with alloc = alloc {
            inputs.push(GroupInput {
                symbol: sg.symbol,
                record_id: sg.record_id,
                code_bytes: sg.code_bytes.as_slice(),
                values: sg.values.as_slice(),
                datums,
                names_tls_desc: sg.names_tls_desc,
                slot_flags: sg.slot_flags,
            });
        }
    }
    build_image(head, inputs.as_slice(), geometry, closed_prefix, alloc, out)?;
    Ok(true)
}

/// Resolves datum bytes for a static or vtable datum via `RECORD_OF` / `VTABLE_OF` store pointers.
fn fetch_datum_bytes<'a, F: Front>(
    datum: &Datum,
    front: &F,
    store: &dyn CodeStore,
    alloc: Alloc<'a>,
) -> Result<Option<AVec<'a, u8>>, BootImageError> {
    if let Some(under) = store.pointed(pointer(RECORD_OF, &datum.record.0)).map_err(BootImageError::Store)?
        && let Some(entry) = store.get(under).map_err(BootImageError::Store)?
    {
        let bytes = front.record_of(entry).map_err(BootImageError::Entry)?;
        return Ok(Some(Vec::from_slice_in(bytes, alloc)));
    }
    if let Some(under) = store.pointed(pointer(VTABLE_OF, &datum.record.0)).map_err(BootImageError::Store)?
        && let Some(entry) = store.get(under).map_err(BootImageError::Store)?
    {
        let mut found: Option<AVec<'a, u8>> = None;
        if let Err(why) = front.each_vtable(datum.symbol.0, entry, &mut |vtable_sym, bytes| {
            if found.is_none() && vtable_sym == datum.symbol && blaze_blake3::hash(bytes) == datum.record.0 {
                found = Some(Vec::from_slice_in(bytes, alloc));
            }
            Ok(())
        }) {
            bstd::error::ignored(why, Ignore::MalformedVtableEntry);
        }
        return Ok(found);
    }
    Ok(None)
}

/// Loads a `WarmBootImage` from CAS (`ReservedTag::Image`) via `key.ptr_key()`.
pub(crate) fn load_cas<'m, D: Driver>(
    lent: &'m Lent<D, StoreAlloc>,
    key: ImageKey,
) -> Result<Option<(CasKey, CasKey, &'m [u8])>, BootImageError> {
    let ptr = key.ptr_key();
    let tag = ReservedTag::Image.tag();
    let rec = match lent.pointed(tag, &ptr) {
        Ok(Some(rec)) => rec,
        Ok(None) | Err(LentError::TargetGone { .. }) => return Ok(None),
        Err(why) => return Err(BootImageError::Cas(why)),
    };
    let Some(held) = lent.get(&rec).map_err(BootImageError::Cas)? else {
        return Ok(None);
    };
    Ok(Some((ptr, rec, held.bytes)))
}

/// Persists `bytes` (already built `BZBI01`) into CAS under `ReservedTag::Image` and points
/// `key.ptr_key()` at it; returns `(ptr_key, rec_key)` for GC rooting.
pub(crate) fn save_cas<D: Driver>(
    lent: &Lent<D, StoreAlloc>,
    key: ImageKey,
    bytes: &[u8],
) -> Result<(CasKey, CasKey), BootImageError> {
    let ptr = key.ptr_key();
    let rec = CasKey(ContentId::of(REC_DOMAIN, bytes));
    let tag = ReservedTag::Image.tag();
    let already = match lent.pointed(tag, &ptr) {
        Ok(Some(cur)) => cur == rec,
        Ok(None) | Err(LentError::TargetGone { .. }) => false,
        Err(why) => return Err(BootImageError::Cas(why)),
    };
    if !already {
        lent.put(&rec, Namespace::LOCAL, tag, bytes).map_err(BootImageError::Cas)?;
        lent.point(tag, &ptr, &rec).map_err(BootImageError::Cas)?;
    }
    Ok((ptr, rec))
}

/// CAS pointer key linking a specific `BZBI01` content record (`rec`) to its matching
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

/// Loads the `BZBF01` walk-seed frontier associated with a specific `BZBI01` content record `rec`.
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
    Ok(Some((ptr, frec, held.bytes)))
}

/// Publish the complete image atomically and leave an existing digest path in place.
pub(crate) fn materialize_record(
    cx: &Cx,
    records_dir: &Dir<ReadWrite>,
    record: CasKey,
    bytes: &[u8],
) -> Result<(), BootImageError> {
    let name_buf = record_file_name(record);
    let name = core::str::from_utf8(&name_buf).map_err(|_| BootImageError::BadSection { what: "file name not UTF-8" })?;
    let rel = Path::new(name).map_err(BootImageError::Path)?;
    if records_dir.stat(cx, &rel).map_err(BootImageError::Fs)?.is_none() {
        if ContentId::of(REC_DOMAIN, bytes) != record.0 {
            return Err(BootImageError::DigestMismatch);
        }
        records_dir.publish_new(cx, &rel, Content::bytes(bytes), Durable::No).map_err(BootImageError::Fs)?;
    }
    Ok(())
}

/// Resolves `key` in CAS and materializes the image under its record digest if needed.
/// Validates structural integrity once (Rule 74 `verify-once`)
/// and returns `Ok(Some((ptr_key, rec_key, view)))` on hit so callers reuse the proof-carrying view.
pub(crate) fn find_and_materialize<'m, D: Driver>(
    cx: &Cx,
    records_dir: &Dir<ReadWrite>,
    lent: &'m Lent<D, StoreAlloc>,
    key: ImageKey,
) -> Result<Option<(CasKey, CasKey, ImageView<'m>)>, BootImageError> {
    let Some((ptr, rec, bytes)) = load_cas(lent, key)? else {
        return Ok(None);
    };
    // Structural check once before trusting cached image for fast boot (Rule 74).
    let view = match ImageView::read(bytes) {
        Ok(view) => view,
        Err(why) => {
            bstd::error::ignored(why, Ignore::InvalidCachedImage);
            return Ok(None);
        }
    };
    materialize_record(cx, records_dir, rec, bytes)?;
    Ok(Some((ptr, rec, view)))
}

/// Annotate a newly built image with the entry ABI for the standalone launcher.
pub(crate) fn set_bundle_entry_form(bytes: &mut [u8], form: EntryForm) {
    let entry_flag = match form {
        EntryForm::CMain => blaze_launch::BUNDLE_C_MAIN_IMAGE_FLAG,
        EntryForm::Hosted => blaze_launch::BUNDLE_HOSTED_IMAGE_FLAG,
        EntryForm::Unit | EntryForm::Comptime => 0,
    };
    set_bundle_image_flag(bytes, entry_flag);
}

/// Mark a newly built image as a hot bundle before hashing the outer archive.
pub(crate) fn set_bundle_hot_flag(bytes: &mut [u8]) {
    set_bundle_image_flag(bytes, blaze_launch::BUNDLE_HOT_IMAGE_FLAG);
}

fn set_bundle_image_flag(bytes: &mut [u8], flag: u32) {
    // The flags precede the image's content digest range and are covered by
    // the outer bundle digest.
    let flags = read_u32(bytes, 12) | flag;
    bytes[12..16].copy_from_slice(&flags.to_le_bytes());
}

fn read_u32(bytes: &[u8], at: usize) -> u32 {
    match bytes.get(at..at + 4) {
        Some(&[b0, b1, b2, b3]) => u32::from_le_bytes([b0, b1, b2, b3]),
        _ => 0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_code::datum::{Datum as CodeDatum, OWN_DATUM, Place as DatumPlace};
    use blaze_code::record::{PositionField, PositionPart, PositionRow, Word};
    use blaze_code::unwind::{Action, Frame as UnwindFrame, Row as UnwindRow};
    use blaze_ladder::run::special::EntryLine;
    use blaze_tier::record::{BasicDeclares, Emitted, Reloc, RelocKind, declare, encode, seal};

    fn make_test_code_record<'a>(
        alloc: Alloc<'a>,
        callee_sym: [u8; 32],
        static_sym: [u8; 32],
        outside_name: &str,
        with_unwind: bool,
        with_position: bool,
    ) -> AVec<'a, u8> {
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
        declare(&mut rec, &BasicDeclares).expect("declared code record");
        let mut out = Vec::new_in(alloc);
        encode(&seal(rec).expect("sealed code record"), &mut out);
        out
    }

    fn make_test_datum<'a>(alloc: Alloc<'a>, place: DatumPlace, fn_sym: [u8; 32]) -> AVec<'a, u8> {
        let mut d = CodeDatum::new_in(place, 3, alloc);
        match place {
            DatumPlace::Zeroed { .. } => {}
            DatumPlace::ReadOnly | DatumPlace::Writable => {
                d.bytes.resize(16, 0);
                let t_fn = d.target(Target { space: Space::Func, symbol: CodeSymbol(fn_sym) });
                d.words.push(Word { at: 0, target: OWN_DATUM, addend: 8 });
                d.words.push(Word { at: 8, target: t_fn, addend: 0 });
            }
        }
        let mut out = Vec::new_in(alloc);
        d.seal().expect("sealed datum").encode(&mut out);
        out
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
        let code_id = blaze_blake3::hash(&code_bytes);
        let ro_bytes = make_test_datum(alloc, DatumPlace::ReadOnly, callee_sym);
        let rw_bytes = make_test_datum(alloc, DatumPlace::Writable, entry_sym);
        let zero_bytes = make_test_datum(alloc, DatumPlace::Zeroed { len: 64 }, entry_sym);

        let pos_values = [42u32.to_le_bytes(), 9u32.to_le_bytes()].concat();
        let datums = [
            DatumInput { symbol: ro_sym, bytes: &ro_bytes },
            DatumInput { symbol: rw_sym, bytes: &rw_bytes },
            DatumInput { symbol: zero_sym, bytes: &zero_bytes },
        ];
        let groups = [GroupInput {
            symbol: entry_sym,
            record_id: code_id,
            code_bytes: &code_bytes,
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

        let mut img_a = Vec::new_in(alloc);
        build_image(head, &groups, geom, false, alloc, &mut img_a).expect("build A");
        let mut img_b = Vec::new_in(alloc);
        build_image(head, &groups, geom, false, alloc, &mut img_b).expect("build B");
        assert_eq!(img_a.as_slice(), img_b.as_slice(), "BZBI01 build must be deterministic");

        let view = ImageView::verify(&img_a).expect("verify digest & structure");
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
        let mut area_1 = Vec::from_elem_in(0u8, view.area_bytes().len(), alloc);
        let mut data_1 = Vec::from_elem_in(0u8, view.data_bytes().len(), alloc);
        rebase_buffers(&view, code_base, data_base, &[write_addr], &mut area_1, &mut data_1).expect("rebase 1");
        let mut area_2 = Vec::from_elem_in(0u8, view.area_bytes().len(), alloc);
        let mut data_2 = Vec::from_elem_in(0u8, view.data_bytes().len(), alloc);
        rebase_buffers(&view, code_base, data_base, &[write_addr], &mut area_2, &mut data_2).expect("rebase 2");
        assert_eq!(area_1.as_slice(), area_2.as_slice());
        assert_eq!(data_1.as_slice(), data_2.as_slice());

        // Check rebased relro words directly.
        let relro_off = usize::try_from(view.slot(0).relro_off).expect("relro_off");
        let read_u64 = |buf: &[u8], at: usize| u64::from_le_bytes(buf[at..at + 8].try_into().expect("8 bytes"));
        let expected_own_code = code_base + u64::from(geom.area_start) + 4;
        let expected_callee_thunk = code_base + geom.thunk_off(2);
        let rw_static = view.static_entry(1).expect("rw static");
        let expected_rw_plus_8 = data_base + u64::from(rw_static.off) + 8;
        assert_eq!(read_u64(&area_1, relro_off), expected_own_code);
        assert_eq!(read_u64(&area_1, relro_off + 8), expected_callee_thunk);
        assert_eq!(read_u64(&area_1, relro_off + 16), expected_rw_plus_8);
        assert_eq!(read_u64(&area_1, relro_off + 24), write_addr);
        assert_eq!(read_u32(&area_1, relro_off + 32), 42, "source line preserved");
        assert_eq!(read_u32(&area_1, relro_off + 36), 9, "source col preserved");

        // Check rebased writable datum words.
        let rw_off = usize::try_from(rw_static.off).expect("rw_off");
        assert_eq!(read_u64(&data_1, rw_off), data_base + u64::from(rw_static.off) + 8);
        assert_eq!(read_u64(&data_1, rw_off + 8), code_base + geom.thunk_off(0));

        // Corruption detection: flipping a byte in the payload must fail digest verify.
        let mut corrupt = Vec::from_slice_in(&img_a, alloc);
        let last = corrupt.len() - 1;
        corrupt[last] ^= 0xff;
        match bstd::test::expect_err(ImageView::verify(&corrupt)) {
            BootImageError::DigestMismatch => {}
            other => panic!("expected DigestMismatch, got {other:?}"),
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
            record_id: blaze_blake3::hash(&code_bytes),
            code_bytes: &code_bytes,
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
        let mut img = Vec::new_in(alloc);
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
        for inst in insts {
            rec.code.extend_from_slice(&inst.to_le_bytes());
        }
        let t_tls = rec.target(Target { space: Space::Tls, symbol: CodeSymbol(tls_sym) });
        rec.relocs.push(Reloc { at: 8, in_relro: false, kind: RelocKind::GotPage21, target: t_tls, addend: 0 });
        rec.relocs.push(Reloc { at: 12, in_relro: false, kind: RelocKind::GotPageOff12, target: t_tls, addend: 0 });
        declare(&mut rec, &BasicDeclares).expect("declared");
        let mut code_bytes = Vec::new_in(alloc);
        encode(&seal(rec).expect("sealed"), &mut code_bytes);

        let mut tpl = CodeDatum::new_in(DatumPlace::ReadOnly, 3, alloc);
        tpl.bytes.extend_from_slice(&42u64.to_le_bytes());
        let mut tpl_bytes = Vec::new_in(alloc);
        tpl.seal().expect("sealed tpl").encode(&mut tpl_bytes);

        let datums = [DatumInput { symbol: tls_sym, bytes: &tpl_bytes }];
        let groups = [GroupInput {
            symbol: entry_sym,
            record_id: blaze_blake3::hash(&code_bytes),
            code_bytes: &code_bytes,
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
        let mut img = Vec::new_in(alloc);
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

    #[test]
    fn opt_override_supersedes_o0_and_sets_flag() {
        use blaze_ladder::code_records::{CodeClass, MemoryStore};
        use crate::run_parent::{Gate, ParentError, Publication, Start};
        use crate::start_list::{Group, Row};

        struct DummyFront;
        impl Publication for DummyFront {
            fn for_publication(&mut self, _: [u8; 32], _: &[u8], _: bool, _: &mut AVec<'_, u8>) -> Result<bool, ParentError> {
                Ok(false)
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
            fn make(&mut self, _: &Self::Grant, _: blaze_typeck::ItemKey, _: &[u8], _: &mut AVec<'_, u8>) -> Result<(), Self::Error> {
                unreachable!()
            }
            fn make_static(&mut self, _: &Self::Grant, _: blaze_typeck::ItemKey, _: &mut AVec<'_, u8>) -> Result<(), Self::Error> {
                unreachable!()
            }
            fn make_thread_local(&mut self, _: &Self::Grant, _: blaze_typeck::ItemKey, _: &mut AVec<'_, u8>) -> Result<(), Self::Error> {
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
            fn record_of<'e>(&self, entry: &'e [u8]) -> Result<&'e [u8], EntryError> { Ok(entry) }
        }

        let frame = bstd::mem::Frame::with_reserve(1 << 21, bstd::mem::Tag::Other).expect("frame");
        let erased = blaze_own::Erased::new(&frame);
        let alloc = erased.handle();

        let hot_sym = [0x11u8; 32];
        let cold_sym = [0x22u8; 32];

        let mut o0_hot = Emitted::new_in(alloc);
        o0_hot.code.extend_from_slice(&0xd280_0000u32.to_le_bytes()); // mov x0, #0
        o0_hot.code.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); // ret
        let mut o0_hot_bytes = Vec::new_in(alloc);
        encode(&seal(o0_hot).expect("o0 hot"), &mut o0_hot_bytes);
        let o0_hot_id = blaze_blake3::hash(&o0_hot_bytes);

        let mut opt_hot = Emitted::new_in(alloc);
        opt_hot.code.extend_from_slice(&0xd280_0540u32.to_le_bytes()); // mov x0, #42
        opt_hot.code.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); // ret
        let mut opt_hot_bytes = Vec::new_in(alloc);
        encode(&seal(opt_hot).expect("opt hot"), &mut opt_hot_bytes);
        let opt_hot_id = blaze_blake3::hash(&opt_hot_bytes);

        let mut o0_cold = Emitted::new_in(alloc);
        o0_cold.code.extend_from_slice(&0xd280_0020u32.to_le_bytes()); // mov x0, #1
        o0_cold.code.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); // ret
        let mut o0_cold_bytes = Vec::new_in(alloc);
        encode(&seal(o0_cold).expect("o0 cold"), &mut o0_cold_bytes);
        let o0_cold_id = blaze_blake3::hash(&o0_cold_bytes);

        let mut store = MemoryStore::new_in(alloc);
        let key_hot = CodeKey(ContentId([0xA1; 32]));
        let key_cold = CodeKey(ContentId([0xA2; 32]));
        store.put(CodeClass::Program, key_hot, &o0_hot_bytes).expect("put hot");
        store.put(CodeClass::Program, key_cold, &o0_cold_bytes).expect("put cold");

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
            OptOverride {
                record_id: opt_hot_id,
                code_bytes: opt_hot_bytes.as_slice(),
                values: &[],
            },
        );

        let mut img = Vec::new_in(alloc);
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
        assert!(built);
        let view = ImageView::verify(&img).expect("verify opt BZBI01");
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
    fn revisions_under_one_start_list_key_keep_both_materialized_images() {
        use blaze_cas::plain::{Liveness, Settings};
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use bstd::io::{Io, Limits, SimWorld};
        use crate::store::plain_place::{Facts, config, open};

        let alloc = blaze_own::testing::heap().alloc();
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
        let static_symbol = [0x33; 32];
        let code = make_test_code_record(alloc, entry, static_symbol, "getpid", false, false);
        let datum = make_test_datum(alloc, DatumPlace::ReadOnly, entry);
        let datums = [DatumInput { symbol: static_symbol, bytes: &datum }];
        let save_revision = |slot_flags| {
            let group = GroupInput {
                symbol: entry,
                record_id: blaze_blake3::hash(&code),
                code_bytes: &code,
                values: &[],
                datums: &datums,
                names_tls_desc: false,
                slot_flags,
            };
            let mut image = Vec::new_in(alloc);
            build_image(head, &[group], geom, false, alloc, &mut image).expect("build image");
            let (_, rec) = save_cas(&lent, key, &image).expect("save CAS revision");
            let (_, selected, _) = find_and_materialize(&cx, &records, &lent, key)
                .expect("materialize revision")
                .expect("cached image");
            assert_eq!(rec, selected);
            (record_file_name(rec), image)
        };

        let (old_name, old_image) = save_revision(0);
        let (new_name, new_image) = save_revision(SLOT_FLAG_NO_TIERUP);
        assert_ne!(old_name, new_name);
        for (name, image) in [(old_name, old_image), (new_name, new_image)] {
            let path = Path::new(core::str::from_utf8(&name).expect("ASCII filename")).expect("image path");
            let mut read = bstd::mem::Bytes::new_in(cx.frame(), "materialized image revision");
            records.read_all(&cx, &path, &mut read).expect("read both revisions");
            assert_eq!(read.as_slice(), image.as_slice());
        }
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
    fn cas_record_digest_matches_launcher_derive_key_formula() {
        let sample = b"BZBI01\0\0sample-warm-boot-image-bytes";
        assert_eq!(REC_DOMAIN, blaze_launch::WARM_BOOT_IMAGE_RECORD_DOMAIN);
        let cas_id = ContentId::of(REC_DOMAIN, sample);
        let launcher_digest = blaze_blake3::derive_key(blaze_launch::WARM_BOOT_IMAGE_RECORD_DOMAIN, sample);
        assert_eq!(cas_id.0, launcher_digest);
    }
}
