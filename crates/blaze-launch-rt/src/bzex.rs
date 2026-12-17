//! Canonical zero-copy `BZEX01` boot-image schema, launcher reservation geometry, structural
//! validation, BLAKE3 verification, and pure rebase helper (Rule 30: one concept, one home).
//!
//! Shared across:
//! - [`crate::embed`] (`EmbeddedRuntime::from_bundle_bytes` / `from_store`),
//! - [`crate::run_mode`] (`boot_image_rt` fast warm-boot & standalone `--bundle` loader), and
//! - `blaze-cli` (`boot_image.rs` builder & CAS verification).
//!
//! The parser and mapping geometry are allocation free. Linux can also materialize a reusable
//! sealed backing whose page offsets match the launcher's reservation.

use core::fmt;

use blaze_code::record::Symbol;

use blaze_ids::extent::{
    EXTENT_ENTRY_LEN, ExtentEntry, ExtentKind, ExtentManifestMode, ExtentRef,
    MANIFEST_HEADER_LEN, ManifestError, ManifestRole, STORE_EXTENT_ALIGNMENT, UnifiedExtentManifest,
};
#[cfg(target_os = "linux")]
use blaze_ids::extent::ExtentId;

use blaze_code::tls::{CAP as TLS_CAP, DESC_BYTES as TLS_DESC_BYTES, ROW_BYTES as TLS_ROW_BYTES};

use crate::arch::{STUB as ARCH_STUB, STUB_HEAD as ARCH_STUB_HEAD, THUNK as ARCH_THUNK};

/// The boot contract is flags, entry symbol, geometry and optimization summary.
const CONTRACT_LEN: usize = 4 + 32 + 24 * 4 + 48;
const EXTENT_COUNT: usize = 10;
pub const TABLE_START: usize = MANIFEST_HEADER_LEN + CONTRACT_LEN;
/// First inline byte after the authenticated boot contract and extent table.
pub const HEADER_LEN: usize = TABLE_START + EXTENT_COUNT * EXTENT_ENTRY_LEN;

/// Sentinel value for absent `u32` slot / static indices.
pub const NONE_U32: u32 = u32::MAX;

/// Header flag: image uses thread-locals (descriptor + ender slot present).
pub const FLAG_HAS_TLS: u32 = 1 << 0;

/// Header flag: image is a `Closed` prefix image (workspace functions stay stubbed).
pub const FLAG_CLOSED_PREFIX: u32 = 1 << 1;

/// Header flag: image embeds one or more opt-promoted `CodeRecord`s in place of `-O0` code.
pub const FLAG_OPT_PROMOTED: u32 = 1 << 2;

/// Per-slot row flag: slot embeds an opt-promoted `CodeRecord` (never armed with a count stub).
pub const SLOT_FLAG_OPT: u32 = 1 << 0;

/// Per-slot row flag: slot is verified ineligible for opt tier-up.
pub const SLOT_FLAG_NO_TIERUP: u32 = 1 << 1;

/// Bitmask of all valid per-slot flags in the boot contract.
pub const SLOT_FLAGS_KNOWN: u32 = SLOT_FLAG_OPT | SLOT_FLAG_NO_TIERUP;

/// Hard bounds (Rule 18: every table and buffer is bounded).
pub const MOST_IMAGE_BYTES: usize = blaze_launch::MOST_BOOT_IMAGE_BYTES;
pub const MOST_SLOTS: usize = 1 << 20;
pub const MOST_STATICS: usize = 1 << 16;
pub const MOST_OUTSIDE: usize = 1 << 14;
pub const MOST_OUTSIDE_TEXT: usize = 4 << 20;
pub const MOST_FIXES: usize = 1 << 22;
pub const MOST_UNWIND_SPANS: usize = 1 << 20;

/// Row byte sizes in the `BZEX01` binary sections.
pub const SLOT_ROW_LEN: usize = 88;
pub const STATIC_ROW_LEN: usize = 48;
pub const OUTSIDE_ROW_LEN: usize = 44;
pub const TLS_VAR_ROW_LEN: usize = 48;
pub const FIX_ROW_LEN: usize = 12;
pub const UNWIND_ROW_LEN: usize = 24;

/// Bytes reserved at the start of `Layout::area` for the 3 shared observe veneers.
pub const OBSERVE_VENEERS_BYTES: usize = 3 * 16;

/// Launcher code mapping reach and hot/data reservation bounds.
pub const REACH_BYTES: usize = crate::drive::REACH as usize;
pub const HOT_BYTES: usize = 256 << 20;
pub const DATA_BYTES: usize = 1 << 30;

/// Exact reservation geometry shared between `BZEX01` builders, `run_mode`, and `EmbeddedRuntime`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Geometry {
    pub page_size: u32,
    pub words: u32,
    pub address_words: u32,
    pub outside: u32,
    pub statics: u32,
    pub stubs: u32,
    pub thunks: u32,
    /// Offset of `area_bytes[0]` from `Code::base()` (4 KiB aligned, past the 3 observe veneers).
    pub area_start: u32,
}

impl Geometry {
    /// Computes the exact launcher layout geometry for `page_size` on the current target architecture.
    pub fn for_page_size(page_size: usize) -> Result<Geometry, BzexError> {
        if !page_size.is_power_of_two() || page_size < 4096 {
            return Err(BzexError::InvalidGeometry {
                what: "page_size must be a power of two >= 4096",
            });
        }
        let words = 0usize;
        let address_words = words + MOST_SLOTS * 8;
        let outside = address_words + MOST_SLOTS * 8;
        let statics = outside + MOST_OUTSIDE * 8;
        let stubs = (statics + MOST_STATICS * 8).next_multiple_of(16);
        let thunks = (stubs + ARCH_STUB_HEAD + MOST_SLOTS * ARCH_STUB).next_multiple_of(16);
        let area_start = (thunks + MOST_SLOTS * ARCH_THUNK).checked_next_multiple_of(page_size)
            .and_then(|area| area.checked_add(OBSERVE_VENEERS_BYTES))
            .and_then(|end| end.checked_next_multiple_of(4096))
            .ok_or(BzexError::Overflow { what: "area alignment" })?;
        if area_start >= REACH_BYTES - HOT_BYTES {
            return Err(BzexError::InvalidGeometry { what: "area_start exceeds hot boundary" });
        }
        let to_u32 = |v: usize, what: &'static str| {
            u32::try_from(v).map_err(|_| BzexError::Overflow { what })
        };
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

    /// Computes geometry for the current host OS page size.
    pub fn for_host() -> Result<Geometry, BzexError> {
        Geometry::for_page_size(host_page_size())
    }

    /// Offset of slot `slot`'s jump word from `Code::base()`.
    pub const fn slot_word_off(self, slot: u32) -> u64 {
        self.words as u64 + (slot as u64) * 8
    }

    /// Offset of slot `slot`'s function-address word from `Code::base()`.
    pub const fn address_word_off(self, slot: u32) -> u64 {
        self.address_words as u64 + (slot as u64) * 8
    }

    /// Offset of slot `slot`'s entry thunk from `Code::base()`.
    pub const fn thunk_off(self, slot: u32) -> u64 {
        self.thunks as u64 + (slot as u64) * (ARCH_THUNK as u64)
    }

    /// Offset of external symbol `index`'s address word from `Code::base()`.
    pub const fn outside_word_off(self, index: u32) -> u64 {
        self.outside as u64 + (index as u64) * 8
    }

    /// Offset of static `index`'s address word from `Code::base()`.
    pub const fn static_word_off(self, index: u32) -> u64 {
        self.statics as u64 + (index as u64) * 8
    }

    /// Offset of slot `slot`'s lazy stub from `Code::base()`.
    pub const fn stub_off(self, slot: u32) -> u64 {
        self.stubs as u64 + (ARCH_STUB_HEAD as u64) + (slot as u64) * (ARCH_STUB as u64)
    }
}

/// Safe host OS page size lookup.
pub fn host_page_size() -> usize {
    #[cfg(target_os = "macos")]
    {
        crate::sys::page().unwrap_or(16_384)
    }
    #[cfg(not(target_os = "macos"))]
    {
        crate::sys::page().unwrap_or(4096)
    }
}

/// The complete inline stream is a read-only extent when kept in the local store.
pub fn record_id(bytes: &[u8]) -> [u8; 32] {
    image_extent(bytes).id.0
}

/// A complete inline image can itself be shared as one immutable store extent.
pub fn image_extent(bytes: &[u8]) -> ExtentRef {
    #[cfg(test)]
    RECORD_HASHES.set(RECORD_HASHES.get() + 1);
    ExtentRef::new(ExtentKind::ReadOnly, STORE_EXTENT_ALIGNMENT, bytes)
}

/// The store identity bound to the exact immutable bytes being published.
/// Compute it after sealing and any bundle flag edits. The inline manifest
/// authenticates typed sections separately, whereas this extent includes
/// the final manifest and padding. It does not establish structural validity.
pub struct ImageRecord<'a> {
    bytes: &'a [u8],
    extent: ExtentRef,
}

impl<'a> ImageRecord<'a> {
    pub fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, extent: image_extent(bytes) }
    }

    pub const fn bytes(&self) -> &'a [u8] {
        self.bytes
    }

    pub const fn extent(&self) -> ExtentRef {
        self.extent
    }
}

#[cfg(test)]
#[thread_local]
static RECORD_HASHES: core::cell::Cell<usize> = core::cell::Cell::new(0);

#[cfg(test)]
#[thread_local]
static INLINE_HASHES: core::cell::Cell<usize> = core::cell::Cell::new(0);

/// A LocalStore boot contract binds a 32-byte image key to one inline image.
pub fn local_extent(bytes: &[u8], root: [u8; 32]) -> Result<([u8; 32], ExtentRef), BzexError> {
    if bytes.len() != MANIFEST_HEADER_LEN + 32 + EXTENT_ENTRY_LEN {
        return Err(BzexError::BadSection { what: "local boot manifest length" });
    }
    let graph = UnifiedExtentManifest::decode(bytes).map_err(BzexError::Manifest)?;
    if graph.header.root != root {
        return Err(BzexError::DigestMismatch);
    }
    if graph.header.mode != ExtentManifestMode::LocalStore || graph.header.role != ManifestRole::BootImage
        || graph.header.count != 1
    {
        return Err(BzexError::BadSection { what: "local boot manifest" });
    }
    let key = graph.contract.try_into().map_err(|_| BzexError::BadSection { what: "local image key" })?;
    let entry = graph.entries().next().ok_or(BzexError::BadSection { what: "missing boot extent" })?;
    if !entry.startup || entry.extent.kind != ExtentKind::ReadOnly
        || entry.extent.alignment != STORE_EXTENT_ALIGNMENT
        || entry.extent.len > MOST_IMAGE_BYTES as u64
    {
        return Err(BzexError::BadSection { what: "local boot extent" });
    }
    Ok((key, entry.extent))
}

/// Deterministic digest over a set of opt-promoted `(symbol, record_id)` pairs (sorted ascending),
/// returning `[0; 32]` when empty.
pub fn opt_digest_of(entries: &mut [([u8; 32], [u8; 32])]) -> [u8; 32] {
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

/// Which slab a static or relocation lives in.
#[repr(u8)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Slab {
    Area = 0,
    Data = 1,
}

impl Slab {
    pub const fn from_byte(b: u8) -> Option<Slab> {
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
pub enum FixKind {
    /// Add `Code::base()`.
    CodeBase = 0,
    /// Add `data_base`.
    DataBase = 1,
    /// Add `outside_addrs[index]`.
    Outside = 2,
}

impl FixKind {
    pub const fn from_byte(b: u8) -> Option<FixKind> {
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
pub struct FixEntry {
    pub offset: u32,
    pub index: u32,
    pub slab: Slab,
    pub kind: FixKind,
}

/// One function slot entry in the image's symbol table.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SlotEntry {
    pub symbol: [u8; 32],
    pub record_id: [u8; 32],
    /// Offset of machine code from `area_start`, or [`NONE_U32`] when stubbed.
    pub code_off: u32,
    pub code_len: u32,
    /// Offset of relro from `area_start`, or 0 when empty.
    pub relro_off: u32,
    pub relro_len: u32,
    /// Per-slot flags (`SLOT_FLAG_OPT` | `SLOT_FLAG_NO_TIERUP`).
    pub flags: u32,
}

/// One static or vtable entry in the image.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct StaticEntry {
    pub symbol: [u8; 32],
    pub off: u32,
    pub len: u32,
    pub align: u32,
    pub room: Slab,
}

/// One deduplicated external C symbol referenced by placed code or statics.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct OutsideEntry {
    pub symbol: [u8; 32],
    pub name_off: u32,
    pub name_len: u32,
    pub weak: bool,
}

/// One thread-local variable row (sorted ascending by `symbol`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TlsVarEntry {
    pub symbol: [u8; 32],
    pub template_static_index: u32,
    pub index_word_off: u32,
    pub var_index: u32,
}

/// One pre-sorted unwind span (offsets relative to `area_start`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct UnwindSpanEntry {
    pub code_lo_off: u32,
    pub code_hi_off: u32,
    pub eh_at_off: u32,
    pub eh_len: u32,
    pub slot: u32,
}

/// The one CIE, one FDE and zero terminator emitted by blaze_code::eh::entry.
/// ELF walks lengths without a byte limit. Darwin gets this same run without
/// the trailing LSDA. Check again after fixups, before OS registration.
pub(crate) fn validate_eh_run(
    len: usize,
    code_at: u64,
    code_len: u32,
    word: impl Fn(usize) -> Option<u32>,
) -> Result<(), BzexError> {
    let invalid = BzexError::BadSection { what: "invalid BZEX01 unwind entry" };
    let fde = (word(0).ok_or(invalid)? as usize).checked_add(4).ok_or(invalid)?;
    // Both entries are padded to 8 bytes. The FDE includes two absptrs
    // followed by the augmentation length and at least 8 bytes of CFI.
    if fde < 24 || !fde.is_multiple_of(8) || word(4) != Some(0)
        || len.checked_sub(fde).is_none_or(|rest| rest < 40 + 4 || rest % 8 != 4)
        || word(fde).map(|n| n as usize) != Some(len - fde - 8)
        || word(fde + 4).map(|n| n as usize) != Some(fde + 4)
        || (u64::from(word(fde + 8).ok_or(invalid)?)
            | (u64::from(word(fde + 12).ok_or(invalid)?) << 32)) != code_at
        || word(fde + 16) != Some(code_len)
        || word(fde + 20) != Some(0)
        || word(len - 4) != Some(0)
    {
        return Err(invalid);
    }
    // The system unwinder reads the NUL-terminated augmentation and its
    // LEB128 fields before it can interpret either absolute pointer. A
    // damaged header must not change the encoding or skip past the FDE.
    // 0x78 is SLEB128(-8), the data alignment on both architectures.
    let header = word(8).ok_or(invalid)?.to_le_bytes();
    let factors = word(12).ok_or(invalid)?.to_le_bytes();
    let aug = word(16).ok_or(invalid)?.to_le_bytes();
    let fde_aug = word(fde + 24).ok_or(invalid)?.to_le_bytes()[0];
    let valid = if header == *b"\x01zR\0" {
        fde == 24 && matches!(factors, [4, 0x78, 30, 1] | [1, 0x78, 16, 1])
            && aug[0] == 0 && fde_aug == 0
    } else {
        // zPLR has an unaligned personality pointer at 19..27, then
        // absolute LSDA and PC encodings. The FDE carries an 8-byte LSDA.
        header == *b"\x01zPL"
            && matches!((factors, aug, fde),
                ([b'R', 0, 4, 0x78], [30, 11, 0, _], 32)
                | ([b'R', 0, 1, 0x78], [16, 11, 0, _], 40))
            && word(24).ok_or(invalid)?.to_le_bytes()[3] == 0
            && word(28).ok_or(invalid)?.to_le_bytes()[0] == 0
            && fde_aug == 8 && len - fde >= 48 + 4
    };
    if !valid {
        return Err(invalid);
    }
    Ok(())
}

/// Decoded header of a `BZEX01` image.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Header {
    pub flags: u32,
    pub content_digest: [u8; 32],
    pub entry_symbol: [u8; 32],
    pub geometry: Geometry,
    pub personality_slot: u32,
    pub tls_ender_slot: u32,
    pub tls_desc_static_index: u32,
    pub tls_desc_area_off: u32,
    pub code_exec_len: u32,
    pub area_bytes_len: u32,
    pub area_reserved_len: u32,
    pub data_bytes_len: u32,
    pub data_reserved_len: u32,
    pub slot_count: u32,
    pub static_count: u32,
    pub outside_count: u32,
    pub outside_text_len: u32,
    pub tls_var_count: u32,
    pub fix_count: u32,
    pub unwind_count: u32,
    pub opt_slot_count: u32,
    pub opt_digest: [u8; 32],
}

/// Why a `BZEX01` image could not be parsed, validated, verified, or rebased.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BzexError {
    Oversized { len: usize },
    Short { len: usize, want: usize },
    Manifest(ManifestError),
    BadFlags { found: u32 },
    DigestMismatch,
    InvalidGeometry { what: &'static str },
    Overflow { what: &'static str },
    LimitExceeded { what: &'static str, count: usize, cap: usize },
    BadSection { what: &'static str },
}

impl fmt::Display for BzexError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            BzexError::Oversized { len } => {
                write!(f, "BZEX01 image is {len} bytes, past cap {MOST_IMAGE_BYTES}")
            }
            BzexError::Short { len, want } => {
                write!(f, "BZEX01 image is {len} bytes, expected {want}")
            }
            BzexError::Manifest(why) => write!(f, "boot image: {why}"),
            BzexError::BadFlags { found } => write!(f, "BZEX01 unknown flags {found:#x}"),
            BzexError::DigestMismatch => f.write_str("BZEX01 content digest mismatch"),
            BzexError::InvalidGeometry { what } => write!(f, "BZEX01 invalid geometry: {what}"),
            BzexError::Overflow { what } => write!(f, "BZEX01 arithmetic overflow in {what}"),
            BzexError::LimitExceeded { what, count, cap } => {
                write!(f, "BZEX01 {what} count {count} exceeds cap {cap}")
            }
            BzexError::BadSection { what } => write!(f, "BZEX01 malformed section: {what}"),
        }
    }
}

impl core::error::Error for BzexError {}

fn read_u32_le<const AT: usize, const N: usize>(bytes: &[u8; N]) -> u32 {
    const { assert!(AT + 4 <= N) };
    u32::from_le_bytes([bytes[AT], bytes[AT + 1], bytes[AT + 2], bytes[AT + 3]])
}

fn check_size(len: usize) -> Result<(), BzexError> {
    if len > MOST_IMAGE_BYTES {
        return Err(BzexError::Oversized { len });
    }
    if len < HEADER_LEN {
        return Err(BzexError::Short { len, want: HEADER_LEN });
    }
    Ok(())
}

fn manifest(bytes: &[u8]) -> Result<UnifiedExtentManifest<'_>, BzexError> {
    check_size(bytes.len())?;
    // Limit work even for a hostile count or contract length.
    let manifest = UnifiedExtentManifest::decode(&bytes[..HEADER_LEN])
        .map_err(BzexError::Manifest)?;
    if manifest.header.mode != ExtentManifestMode::InlineStream
        || manifest.header.role != ManifestRole::BootImage
        || manifest.contract.len() != CONTRACT_LEN
        || manifest.header.count as usize != EXTENT_COUNT
    {
        return Err(BzexError::BadSection { what: "wrong boot manifest shape" });
    }
    Ok(manifest)
}

/// Authenticate the fixed prefix before interpreting the entry ABI.
pub fn image_header(bytes: &[u8]) -> Result<(u32, [u8; 32]), BzexError> {
    entry(manifest(bytes)?.contract)
}

fn entry(contract: &[u8]) -> Result<(u32, [u8; 32]), BzexError> {
    let contract = contract.first_chunk::<CONTRACT_LEN>()
        .ok_or(BzexError::BadSection { what: "short boot contract" })?;
    let flags = read_u32_le::<0, _>(contract);
    let bundle_entry_flags =
        blaze_launch::BUNDLE_C_MAIN_IMAGE_FLAG | blaze_launch::BUNDLE_HOSTED_IMAGE_FLAG;
    let known = FLAG_HAS_TLS
        | FLAG_CLOSED_PREFIX
        | FLAG_OPT_PROMOTED
        | bundle_entry_flags
        | blaze_launch::BUNDLE_HOT_IMAGE_FLAG;
    if flags & !known != 0 || (flags & bundle_entry_flags) == bundle_entry_flags {
        return Err(BzexError::BadFlags { found: flags });
    }
    let mut entry_symbol = [0u8; 32];
    entry_symbol.copy_from_slice(&contract[4..36]);
    Ok((flags, entry_symbol))
}

/// Finalize a freshly written boot contract and its inline, padded sections.
/// Derive all edges from exactly the same checked slices the loader will consume.
pub fn seal_image(bytes: &mut [u8]) -> Result<(), BzexError> {
    seal_image_with(bytes, |jobs| {
        for job in jobs {
            job.hash();
        }
    })
}

/// One checked inline extent paired with its destination in manifest order.
pub struct ExtentJob<'a> {
    input: InlineExtent<'a>,
    output: Option<&'a mut Option<ExtentEntry>>,
}

impl ExtentJob<'_> {
    /// Hash the complete typed, aligned extent, including its canonical framing.
    pub fn hash(&mut self) {
        if let Some(output) = self.output.take() {
            *output = Some(self.input.entry());
        }
    }
}

struct InlineExtent<'a> {
    kind: ExtentKind,
    alignment: u64,
    bytes: &'a [u8],
}

impl InlineExtent<'_> {
    fn entry(&self) -> ExtentEntry {
        #[cfg(test)]
        INLINE_HASHES.set(INLINE_HASHES.get() + 1);
        ExtentEntry {
            extent: ExtentRef::new(self.kind, self.alignment, self.bytes),
            startup: true,
        }
    }
}

/// Schedule independent hashes in any order. Each job owns its table position,
/// so the scheduler can reorder work without changing the sealed image.
/// An incomplete schedule fails before writing any part of the manifest.
pub fn seal_image_with(
    bytes: &mut [u8],
    hash: impl FnOnce(&mut [ExtentJob<'_>]),
) -> Result<(), BzexError> {
    check_size(bytes.len())?;
    let (view, tls_desc_end) = BzexView::parse_sections(bytes, [0; 32])?;
    // Check producer invariants here. Only the prefix changes below, so
    // publication never needs to recompute the inline hashes to check rows.
    view.validate_rows(tls_desc_end)?;
    let mut entries = [None; EXTENT_COUNT];
    let mut outputs = entries.iter_mut();
    let mut jobs = view.extents().map(|input| ExtentJob {
        input,
        output: outputs.next(),
    });
    hash(&mut jobs);
    if entries.contains(&None) {
        return Err(BzexError::BadSection { what: "missing inline extent hash" });
    }
    let rows = bytes[TABLE_START..HEADER_LEN].chunks_exact_mut(EXTENT_ENTRY_LEN);
    for (row, edge) in rows.zip(entries.into_iter().flatten()) {
        row.copy_from_slice(&edge.encode());
    }
    seal_prefix(bytes)
}

fn seal_prefix(bytes: &mut [u8]) -> Result<(), BzexError> {
    let (header, rest) = bytes[..HEADER_LEN].split_at_mut(MANIFEST_HEADER_LEN);
    let (contract, table) = rest.split_at(CONTRACT_LEN);
    let encoded = UnifiedExtentManifest::encode(
        ExtentManifestMode::InlineStream, ManifestRole::BootImage, contract, table,
    ).map_err(BzexError::Manifest)?;
    header.copy_from_slice(&encoded);
    Ok(())
}

/// Bind standalone ABI and hot-mode flags without rehashing unchanged slabs.
pub fn add_bundle_flags(bytes: &mut [u8], flags: u32) -> Result<(), BzexError> {
    let (current, _) = image_header(bytes)?;
    let contract = &mut bytes[MANIFEST_HEADER_LEN..TABLE_START];
    contract[..4].copy_from_slice(&(current | flags).to_le_bytes());
    entry(contract)?;
    seal_prefix(bytes)
}

/// Zero-copy structurally validated view over a `BZEX01` byte buffer.
#[derive(Clone, Copy)]
pub struct BzexView<'b> {
    bytes: &'b [u8],
    pub header: Header,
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

impl<'b> BzexView<'b> {
    /// Parses and structurally validates all header fields, geometry, limits, section bounds, and
    /// row invariants without recomputing the full-body BLAKE3 digest (use [`BzexView::verify`]
    /// unless an outer digest has already authenticated `bytes`).
    pub fn read(bytes: &'b [u8]) -> Result<BzexView<'b>, BzexError> {
        let (view, tls_desc_end) = Self::sections(bytes)?;
        view.validate_rows(tls_desc_end)?;
        Ok(view)
    }

    // Constant-time section slicing is also used to reborrow a previously validated sealed image.
    fn sections(bytes: &'b [u8]) -> Result<(Self, u64), BzexError> {
        Self::parse_sections(bytes, manifest(bytes)?.header.root)
    }

    fn parse_sections(bytes: &'b [u8], content_digest: [u8; 32]) -> Result<(Self, u64), BzexError> {
        let contract = bytes.get(MANIFEST_HEADER_LEN..)
            .and_then(|tail| tail.first_chunk::<CONTRACT_LEN>())
            .ok_or(BzexError::BadSection { what: "short boot contract" })?;
        let (flags, entry_symbol) = entry(contract)?;
        let page_size = read_u32_le::<36, _>(contract);
        let area_start = read_u32_le::<40, _>(contract);
        let personality_slot = read_u32_le::<44, _>(contract);
        let tls_ender_slot = read_u32_le::<48, _>(contract);
        let tls_desc_static_index = read_u32_le::<52, _>(contract);
        let tls_desc_area_off = read_u32_le::<56, _>(contract);
        let code_exec_len = read_u32_le::<60, _>(contract);
        let area_bytes_len = read_u32_le::<64, _>(contract);
        let area_reserved_len = read_u32_le::<68, _>(contract);
        let data_bytes_len = read_u32_le::<72, _>(contract);
        let data_reserved_len = read_u32_le::<76, _>(contract);
        let slot_count = read_u32_le::<80, _>(contract);
        let static_count = read_u32_le::<84, _>(contract);
        let outside_count = read_u32_le::<88, _>(contract);
        let outside_text_len = read_u32_le::<92, _>(contract);
        let tls_var_count = read_u32_le::<96, _>(contract);
        let fix_count = read_u32_le::<100, _>(contract);
        let unwind_count = read_u32_le::<104, _>(contract);

        let geometry = Geometry {
            page_size,
            words: read_u32_le::<108, _>(contract),
            address_words: read_u32_le::<112, _>(contract),
            outside: read_u32_le::<116, _>(contract),
            statics: read_u32_le::<120, _>(contract),
            stubs: read_u32_le::<124, _>(contract),
            thunks: read_u32_le::<128, _>(contract),
            area_start,
        };
        let opt_slot_count = read_u32_le::<132, _>(contract);
        let reserved_opt = read_u32_le::<136, _>(contract);
        if reserved_opt != 0 || contract[172..180] != [0u8; 8] {
            return Err(BzexError::BadSection { what: "non-zero reserved header bytes" });
        }
        let mut opt_digest = [0u8; 32];
        opt_digest.copy_from_slice(&contract[140..172]);
        if opt_slot_count > slot_count {
            return Err(BzexError::BadSection { what: "opt_slot_count exceeds slot_count" });
        }
        let flag_opt = (flags & FLAG_OPT_PROMOTED) != 0;
        if flag_opt != (opt_slot_count > 0) {
            return Err(BzexError::BadSection {
                what: "FLAG_OPT_PROMOTED disagrees with opt_slot_count",
            });
        }
        if opt_slot_count == 0 && opt_digest != [0u8; 32] {
            return Err(BzexError::BadSection {
                what: "non-zero opt_digest with zero opt_slot_count",
            });
        }

        let expected = Geometry::for_page_size(
            usize::try_from(page_size).map_err(|_| BzexError::Overflow { what: "page_size" })?,
        )?;
        if geometry != expected {
            return Err(BzexError::InvalidGeometry {
                what: "header geometry does not match page_size",
            });
        }

        let check_cap = |count: u32, cap: usize, what: &'static str| -> Result<usize, BzexError> {
            let n = usize::try_from(count).map_err(|_| BzexError::Overflow { what })?;
            if n > cap {
                return Err(BzexError::LimitExceeded { what, count: n, cap });
            }
            Ok(n)
        };
        let n_slots = check_cap(slot_count, MOST_SLOTS, "slots")?;
        let n_statics = check_cap(static_count, MOST_STATICS, "statics")?;
        let n_outside = check_cap(outside_count, MOST_OUTSIDE, "outside")?;
        let n_outside_text = check_cap(outside_text_len, MOST_OUTSIDE_TEXT, "outside_text")?;
        let tls_cap =
            usize::try_from(TLS_CAP).map_err(|_| BzexError::Overflow { what: "tls_cap" })?;
        let n_tls_vars = check_cap(tls_var_count, tls_cap, "tls_vars")?;
        let n_fixes = check_cap(fix_count, MOST_FIXES, "fixes")?;
        let n_unwinds = check_cap(unwind_count, MOST_UNWIND_SPANS, "unwind_spans")?;

        if n_slots == 0 {
            return Err(BzexError::BadSection {
                what: "image must contain at least slot 0 (entry)",
            });
        }
        if code_exec_len > area_bytes_len || area_bytes_len > area_reserved_len {
            return Err(BzexError::BadSection { what: "area length ordering invalid" });
        }
        let area_end = usize::try_from(area_start)
            .ok()
            .and_then(|start| {
                usize::try_from(area_reserved_len).ok().and_then(|len| start.checked_add(len))
            })
            .ok_or(BzexError::Overflow { what: "area_reserved_len" })?;
        if area_end > REACH_BYTES - HOT_BYTES {
            return Err(BzexError::BadSection { what: "image area exceeds code reservation" });
        }
        if data_bytes_len > data_reserved_len {
            return Err(BzexError::BadSection { what: "data length ordering invalid" });
        }
        if usize::try_from(data_reserved_len)
            .map_err(|_| BzexError::Overflow { what: "data_reserved_len" })?
            > DATA_BYTES
        {
            return Err(BzexError::BadSection { what: "data_reserved_len exceeds DATA_BYTES" });
        }
        if personality_slot != NONE_U32 && personality_slot >= slot_count {
            return Err(BzexError::BadSection { what: "personality_slot out of range" });
        }

        let has_tls = (flags & FLAG_HAS_TLS) != 0;
        let tls_desc_end = if has_tls {
            if tls_ender_slot >= slot_count
                || static_count == 0
                || tls_desc_static_index != static_count - 1
            {
                return Err(BzexError::BadSection { what: "tls slot/static index out of range" });
            }
            if u64::from(tls_desc_area_off) < u64::from(area_bytes_len)
                || !tls_desc_area_off.is_multiple_of(16)
            {
                return Err(BzexError::BadSection {
                    what: "tls_desc_area_off must be 16-byte aligned past area_bytes_len",
                });
            }
            let desc_bytes = u64::try_from(TLS_DESC_BYTES)
                .map_err(|_| BzexError::Overflow { what: "tls_desc_bytes" })?;
            let row_bytes = u64::try_from(TLS_ROW_BYTES)
                .map_err(|_| BzexError::Overflow { what: "tls_row_bytes" })?;
            let desc_end = u64::from(tls_desc_area_off)
                .checked_add(desc_bytes + TLS_CAP * row_bytes)
                .ok_or(BzexError::Overflow { what: "tls_desc_area_off" })?;
            let vars_bytes = u64::try_from(n_tls_vars)
                .map_err(|_| BzexError::Overflow { what: "tls_vars" })?
                .checked_mul(8)
                .ok_or(BzexError::Overflow { what: "tls_vars end" })?;
            let vars_end = desc_end
                .checked_add(vars_bytes)
                .ok_or(BzexError::Overflow { what: "tls_vars end" })?;
            if vars_end > u64::from(area_reserved_len) {
                return Err(BzexError::BadSection {
                    what: "tls descriptor or index words past area_reserved_len",
                });
            }
            desc_end
        } else {
            if tls_ender_slot != NONE_U32
                || tls_desc_static_index != NONE_U32
                || n_tls_vars != 0
            {
                return Err(BzexError::BadSection { what: "tls fields set without FLAG_HAS_TLS" });
            }
            0
        };

        let mut cursor = HEADER_LEN;
        let take_padded =
            |cur: &mut usize, raw_len: usize, what: &'static str| -> Result<&'b [u8], BzexError> {
                let end = cur.checked_add(raw_len).ok_or(BzexError::Overflow { what })?;
                let padded = end.checked_next_multiple_of(8).ok_or(BzexError::Overflow { what })?;
                if padded > bytes.len() {
                    return Err(BzexError::Short { len: bytes.len(), want: padded });
                }
                let Some(slice) = bytes.get(*cur..end) else {
                    return Err(BzexError::Short { len: bytes.len(), want: end });
                };
                let Some(pad) = bytes.get(end..padded) else {
                    return Err(BzexError::Short { len: bytes.len(), want: padded });
                };
                if pad.iter().any(|&b| b != 0) {
                    return Err(BzexError::BadSection {
                        what: "non-zero section alignment padding",
                    });
                }
                *cur = padded;
                Ok(slice)
            };

        let area_len = usize::try_from(area_bytes_len)
            .map_err(|_| BzexError::Overflow { what: "area_bytes_len" })?;
        let data_len = usize::try_from(data_bytes_len)
            .map_err(|_| BzexError::Overflow { what: "data_bytes_len" })?;
        let area_bytes = take_padded(&mut cursor, area_len, "area_bytes")?;
        let data_bytes = take_padded(&mut cursor, data_len, "data_bytes")?;
        let slots = take_padded(
            &mut cursor,
            n_slots.checked_mul(SLOT_ROW_LEN).ok_or(BzexError::Overflow { what: "slots" })?,
            "slots",
        )?;
        let statics = take_padded(
            &mut cursor,
            n_statics
                .checked_mul(STATIC_ROW_LEN)
                .ok_or(BzexError::Overflow { what: "statics" })?,
            "statics",
        )?;
        let outside = take_padded(
            &mut cursor,
            n_outside
                .checked_mul(OUTSIDE_ROW_LEN)
                .ok_or(BzexError::Overflow { what: "outside" })?,
            "outside",
        )?;
        let outside_text = take_padded(&mut cursor, n_outside_text, "outside_text")?;
        let tls_vars = take_padded(
            &mut cursor,
            n_tls_vars
                .checked_mul(TLS_VAR_ROW_LEN)
                .ok_or(BzexError::Overflow { what: "tls_vars" })?,
            "tls_vars",
        )?;
        let fixes = take_padded(
            &mut cursor,
            n_fixes.checked_mul(FIX_ROW_LEN).ok_or(BzexError::Overflow { what: "fixes" })?,
            "fixes",
        )?;
        let unwind_spans = take_padded(
            &mut cursor,
            n_unwinds
                .checked_mul(UNWIND_ROW_LEN)
                .ok_or(BzexError::Overflow { what: "unwind_spans" })?,
            "unwind_spans",
        )?;

        if cursor != bytes.len() {
            return Err(BzexError::Short { len: bytes.len(), want: cursor });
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
        let view = BzexView {
            bytes,
            header,
            area_bytes,
            data_bytes,
            slots,
            statics,
            outside,
            outside_text,
            tls_vars,
            fixes,
            unwind_spans,
        };

        Ok((view, tls_desc_end))
    }

    fn validate_rows(&self, tls_desc_end: u64) -> Result<(), BzexError> {
        let Header {
            entry_symbol, code_exec_len, area_bytes_len, area_reserved_len, data_bytes_len,
            data_reserved_len, opt_slot_count, outside_count, tls_desc_static_index, slot_count, ..
        } = self.header;
        if self.slot(0).symbol != entry_symbol {
            return Err(BzexError::BadSection {
                what: "slot 0 symbol does not match entry_symbol",
            });
        }
        let mut counted_opt_slots = 0u32;
        for (i, row) in self.slots.as_chunks::<SLOT_ROW_LEN>().0.iter().enumerate() {
            let s = self.slot(i);
            if read_u32_le::<84, _>(row) != 0 {
                return Err(BzexError::BadSection { what: "non-zero slot row padding" });
            }
            if s.flags & !SLOT_FLAGS_KNOWN != 0 {
                return Err(BzexError::BadSection { what: "unknown slot row flags" });
            }
            if s.code_off != NONE_U32 {
                // Loaders publish this offset directly as a callable target.
                if s.code_len == 0 {
                    return Err(BzexError::BadSection { what: "empty placed slot" });
                }
                #[cfg(target_arch = "aarch64")]
                if !s.code_off.is_multiple_of(4) || s.code_len < 4 {
                    return Err(BzexError::BadSection { what: "invalid AArch64 slot entry" });
                }
                let code_end = u64::from(s.code_off)
                    .checked_add(u64::from(s.code_len))
                    .ok_or(BzexError::Overflow { what: "slot code range" })?;
                if code_end > u64::from(code_exec_len) {
                    return Err(BzexError::BadSection { what: "slot code past code_exec_len" });
                }
                let relro_end = u64::from(s.relro_off)
                    .checked_add(u64::from(s.relro_len))
                    .ok_or(BzexError::Overflow { what: "slot relro range" })?;
                if s.relro_len > 0 && relro_end > u64::from(area_bytes_len) {
                    return Err(BzexError::BadSection { what: "slot relro past area_bytes_len" });
                }
                if (s.flags & SLOT_FLAG_OPT) != 0 {
                    counted_opt_slots = counted_opt_slots.saturating_add(1);
                }
            } else if (s.flags & SLOT_FLAGS_KNOWN) != 0 {
                return Err(BzexError::BadSection { what: "slot tier-up flag set on stubbed slot" });
            }
        }
        if counted_opt_slots != opt_slot_count {
            return Err(BzexError::BadSection {
                what: "opt_slot_count does not match SLOT_FLAG_OPT rows",
            });
        }
        for i in 0..self.static_count() {
            let st = self.static_entry(i)?;
            let limit = match st.room {
                Slab::Area => u64::from(area_reserved_len),
                Slab::Data => u64::from(data_reserved_len),
            };
            // Even a zero-sized datum owns one addressable byte in the image.
            let end = u64::from(st.off)
                .checked_add(u64::from(st.len.max(1)))
                .ok_or(BzexError::Overflow { what: "static range" })?;
            // The area and data bases guarantee the datum ABI's 4 KiB alignment.
            if end > limit
                || !st.align.is_power_of_two()
                || st.align > (1u32 << blaze_code::datum::MOST_ALIGN)
                || !st.off.is_multiple_of(st.align)
            {
                return Err(BzexError::BadSection { what: "static out of range or bad alignment" });
            }
        }
        // The writer appends each name once. Bound total decoding work even
        // when many rows point back at the same large UTF-8 range.
        let mut remaining_text = self.outside_text.len();
        for i in 0..self.outside_count() {
            let o = self.outside_entry(i)?;
            let start = usize::try_from(o.name_off)
                .map_err(|_| BzexError::Overflow { what: "outside name_off" })?;
            let end = start
                .checked_add(
                    usize::try_from(o.name_len)
                        .map_err(|_| BzexError::Overflow { what: "outside name_len" })?,
                )
                .ok_or(BzexError::Overflow { what: "outside name end" })?;
            let Some(name_bytes) = self.outside_text.get(start..end) else {
                return Err(BzexError::BadSection { what: "outside name past outside_text" });
            };
            remaining_text = remaining_text.checked_sub(name_bytes.len()).ok_or(
                BzexError::BadSection { what: "outside names exceed outside_text length" },
            )?;
            let name = core::str::from_utf8(name_bytes)
                .map_err(|_| BzexError::BadSection { what: "outside name not UTF-8" })?;
            // Resolution uses the C spelling while the binding cache uses the symbol.
            if name_bytes.contains(&0) || Symbol::of_name(name).0 != o.symbol {
                return Err(BzexError::BadSection { what: "invalid outside name or symbol" });
            }
        }
        for i in 0..self.tls_var_count() {
            let tv = self.tls_var(i);
            let want_idx =
                u32::try_from(i).map_err(|_| BzexError::Overflow { what: "tls var index" })?;
            let want_off = tls_desc_end
                .checked_add(
                    u64::from(want_idx)
                        .checked_mul(8)
                        .ok_or(BzexError::Overflow { what: "tls var off" })?,
                )
                .ok_or(BzexError::Overflow { what: "tls var off" })?;
            if tv.var_index != want_idx
                || tv.template_static_index >= tls_desc_static_index
                || u64::from(tv.index_word_off) != want_off
            {
                return Err(BzexError::BadSection {
                    what: "tls_var entry out of order or out of range",
                });
            }
        }
        for i in 0..self.fix_count() {
            let fix = self.fix_entry(i)?;
            let limit = match fix.slab {
                Slab::Area => u64::from(area_bytes_len),
                Slab::Data => u64::from(data_bytes_len),
            };
            let end = u64::from(fix.offset)
                .checked_add(8)
                .ok_or(BzexError::Overflow { what: "fix offset" })?;
            if end > limit {
                return Err(BzexError::BadSection { what: "fix offset past slab" });
            }
            if fix.kind == FixKind::Outside && fix.index >= outside_count {
                return Err(BzexError::BadSection { what: "fix outside index out of range" });
            }
        }
        let mut prev_hi = 0u32;
        for i in 0..self.unwind_count() {
            let span = self.unwind_span(i);
            if span.code_lo_off >= span.code_hi_off
                || span.code_hi_off > code_exec_len
                || span.eh_len == 0
            {
                return Err(BzexError::BadSection { what: "invalid unwind span" });
            }
            let eh_end = u64::from(span.eh_at_off)
                .checked_add(u64::from(span.eh_len))
                .ok_or(BzexError::Overflow { what: "eh_end" })?;
            if eh_end > u64::from(area_bytes_len) || span.slot >= slot_count {
                return Err(BzexError::BadSection { what: "unwind span eh/slot out of range" });
            }
            let owner = self.slot(span.slot as usize);
            if owner.code_off != span.code_lo_off || owner.code_len != span.code_hi_off - span.code_lo_off
                || span.eh_at_off < code_exec_len || !span.eh_at_off.is_multiple_of(8)
            {
                return Err(BzexError::BadSection { what: "unwind span does not match placed slot or EH alignment" });
            }
            let eh = self.area_bytes.get(span.eh_at_off as usize..eh_end as usize)
                .ok_or(BzexError::BadSection { what: "unwind span outside area" })?;
            let code_at = u64::from(self.header.geometry.area_start) + u64::from(owner.code_off);
            validate_eh_run(eh.len(), code_at, owner.code_len, |at| {
                eh.as_chunks::<4>().0.get(at / 4).copied().map(u32::from_le_bytes)
            })?;
            if i > 0 && span.code_lo_off < prev_hi {
                return Err(BzexError::BadSection {
                    what: "unwind spans not strictly sorted and disjoint",
                });
            }
            prev_hi = span.code_hi_off;
        }
        Ok(())
    }

    /// Verify each inline extent against the authenticated ordered table.
    pub fn verify(bytes: &'b [u8]) -> Result<BzexView<'b>, BzexError> {
        let graph = manifest(bytes)?;
        let (view, tls_desc_end) = Self::parse_sections(bytes, graph.header.root)?;
        if !graph.entries().eq(view.extents().iter().map(InlineExtent::entry)) {
            return Err(BzexError::DigestMismatch);
        }
        view.validate_rows(tls_desc_end)?;
        Ok(view)
    }

    fn extents(&self) -> [InlineExtent<'b>; EXTENT_COUNT] {
        let (code, ro) = self.area_bytes.split_at(self.header.code_exec_len as usize);
        let startup = |kind, alignment, bytes: &'b [u8]| InlineExtent { kind, alignment, bytes };
        // Alignment describes the installed address, independent of transport
        // padding. Code starts after the veneers (4 KiB into a 16 KiB page on
        // macOS), RO follows code, and private data starts at a fresh page.
        let geometry = self.header.geometry;
        let page = u64::from(geometry.page_size);
        let installed_alignment = |offset: u32| (1u64 << offset.trailing_zeros()).min(page);
        [
            startup(ExtentKind::Executable, installed_alignment(geometry.area_start), code),
            startup(ExtentKind::ReadOnly, installed_alignment(geometry.area_start + self.header.code_exec_len), ro),
            startup(ExtentKind::WritableInit, page, self.data_bytes),
            startup(ExtentKind::SlotTable, 8, self.slots),
            startup(ExtentKind::Metadata, 8, self.statics),
            startup(ExtentKind::Metadata, 8, self.outside),
            startup(ExtentKind::Metadata, 8, self.outside_text),
            startup(ExtentKind::Metadata, 8, self.tls_vars),
            startup(ExtentKind::RelocTable, 8, self.fixes),
            startup(ExtentKind::Metadata, 8, self.unwind_spans),
        ]
    }

    pub const fn raw(&self) -> &'b [u8] {
        self.bytes
    }

    pub const fn area_bytes(&self) -> &'b [u8] {
        self.area_bytes
    }

    pub const fn data_bytes(&self) -> &'b [u8] {
        self.data_bytes
    }

    pub const fn slots_bytes(&self) -> &'b [u8] {
        self.slots
    }

    pub const fn statics_bytes(&self) -> &'b [u8] {
        self.statics
    }

    pub const fn outside_bytes(&self) -> &'b [u8] {
        self.outside
    }

    pub const fn outside_text_bytes(&self) -> &'b [u8] {
        self.outside_text
    }

    pub const fn tls_vars_bytes(&self) -> &'b [u8] {
        self.tls_vars
    }

    pub const fn fixes_bytes(&self) -> &'b [u8] {
        self.fixes
    }

    pub const fn unwind_spans_bytes(&self) -> &'b [u8] {
        self.unwind_spans
    }

    pub const fn slot_count(&self) -> usize {
        self.slots.len() / SLOT_ROW_LEN
    }

    pub fn slot(&self, i: usize) -> SlotEntry {
        let Some(row) = self.slots.as_chunks::<SLOT_ROW_LEN>().0.get(i) else {
            return SlotEntry {
                symbol: [0u8; 32],
                record_id: [0u8; 32],
                code_off: NONE_U32,
                code_len: 0,
                relro_off: 0,
                relro_len: 0,
                flags: 0,
            };
        };
        let mut symbol = [0u8; 32];
        symbol.copy_from_slice(&row[0..32]);
        let mut record_id = [0u8; 32];
        record_id.copy_from_slice(&row[32..64]);
        SlotEntry {
            symbol,
            record_id,
            code_off: read_u32_le::<64, _>(row),
            code_len: read_u32_le::<68, _>(row),
            relro_off: read_u32_le::<72, _>(row),
            relro_len: read_u32_le::<76, _>(row),
            flags: read_u32_le::<80, _>(row),
        }
    }

    pub const fn static_count(&self) -> usize {
        self.statics.len() / STATIC_ROW_LEN
    }

    pub fn static_entry(&self, i: usize) -> Result<StaticEntry, BzexError> {
        let row = self.statics.as_chunks::<STATIC_ROW_LEN>().0.get(i)
            .ok_or(BzexError::BadSection { what: "static entry index out of range" })?;
        let mut symbol = [0u8; 32];
        symbol.copy_from_slice(&row[0..32]);
        let room = Slab::from_byte(row[44])
            .ok_or(BzexError::BadSection { what: "invalid static room byte" })?;
        Ok(StaticEntry {
            symbol,
            off: read_u32_le::<32, _>(row),
            len: read_u32_le::<36, _>(row),
            align: read_u32_le::<40, _>(row),
            room,
        })
    }

    pub const fn outside_count(&self) -> usize {
        self.outside.len() / OUTSIDE_ROW_LEN
    }

    pub fn outside_entry(&self, i: usize) -> Result<OutsideEntry, BzexError> {
        let row = self.outside.as_chunks::<OUTSIDE_ROW_LEN>().0.get(i)
            .ok_or(BzexError::BadSection { what: "outside entry index out of range" })?;
        let mut symbol = [0u8; 32];
        symbol.copy_from_slice(&row[0..32]);
        let weak = match row[40] {
            0 => false,
            1 => true,
            _ => return Err(BzexError::BadSection { what: "invalid outside weak flag" }),
        };
        Ok(OutsideEntry {
            symbol,
            name_off: read_u32_le::<32, _>(row),
            name_len: read_u32_le::<36, _>(row),
            weak,
        })
    }

    pub fn outside_name(&self, entry: OutsideEntry) -> Option<&'b str> {
        let start = usize::try_from(entry.name_off).ok()?;
        let len = usize::try_from(entry.name_len).ok()?;
        let end = start.checked_add(len)?;
        core::str::from_utf8(self.outside_text.get(start..end)?).ok()
    }

    pub const fn tls_var_count(&self) -> usize {
        self.tls_vars.len() / TLS_VAR_ROW_LEN
    }

    pub fn tls_var(&self, i: usize) -> TlsVarEntry {
        let Some(row) = self.tls_vars.as_chunks::<TLS_VAR_ROW_LEN>().0.get(i) else {
            return TlsVarEntry {
                symbol: [0u8; 32],
                template_static_index: NONE_U32,
                index_word_off: 0,
                var_index: NONE_U32,
            };
        };
        let mut symbol = [0u8; 32];
        symbol.copy_from_slice(&row[0..32]);
        TlsVarEntry {
            symbol,
            template_static_index: read_u32_le::<32, _>(row),
            index_word_off: read_u32_le::<36, _>(row),
            var_index: read_u32_le::<40, _>(row),
        }
    }

    pub const fn fix_count(&self) -> usize {
        self.fixes.len() / FIX_ROW_LEN
    }

    pub fn fix_entry(&self, i: usize) -> Result<FixEntry, BzexError> {
        let row = self.fixes.as_chunks::<FIX_ROW_LEN>().0.get(i)
            .ok_or(BzexError::BadSection { what: "fix entry index out of range" })?;
        let slab =
            Slab::from_byte(row[8]).ok_or(BzexError::BadSection { what: "invalid fix slab" })?;
        let kind =
            FixKind::from_byte(row[9]).ok_or(BzexError::BadSection { what: "invalid fix kind" })?;
        Ok(FixEntry { offset: read_u32_le::<0, _>(row), index: read_u32_le::<4, _>(row), slab, kind })
    }

    pub const fn unwind_count(&self) -> usize {
        self.unwind_spans.len() / UNWIND_ROW_LEN
    }

    pub fn unwind_span(&self, i: usize) -> UnwindSpanEntry {
        let Some(row) = self.unwind_spans.as_chunks::<UNWIND_ROW_LEN>().0.get(i) else {
            return UnwindSpanEntry {
                code_lo_off: 0,
                code_hi_off: 0,
                eh_at_off: 0,
                eh_len: 0,
                slot: NONE_U32,
            };
        };
        UnwindSpanEntry {
            code_lo_off: read_u32_le::<0, _>(row),
            code_hi_off: read_u32_le::<4, _>(row),
            eh_at_off: read_u32_le::<8, _>(row),
            eh_len: read_u32_le::<12, _>(row),
            slot: read_u32_le::<16, _>(row),
        }
    }
}

/// Pure sans-IO rebase helper: copies `area_bytes` and `data_bytes` into `area_buf` and `data_buf`
/// and applies all [`FixEntry`] words for the given `(code_base, data_base, outside_addrs)`.
pub fn rebase_buffers(
    view: &BzexView<'_>,
    code_base: u64,
    data_base: u64,
    outside_addrs: &[u64],
    area_buf: &mut [u8],
    data_buf: &mut [u8],
) -> Result<(), BzexError> {
    if area_buf.len() < view.area_bytes().len() || data_buf.len() < view.data_bytes().len() {
        return Err(BzexError::BadSection { what: "rebase buffer shorter than image slab" });
    }
    if outside_addrs.len() != view.outside_count() {
        return Err(BzexError::BadSection { what: "outside_addrs length mismatch" });
    }
    area_buf
        .get_mut(..view.area_bytes().len())
        .ok_or(BzexError::BadSection { what: "rebase buffer shorter than image slab" })?
        .copy_from_slice(view.area_bytes());
    data_buf
        .get_mut(..view.data_bytes().len())
        .ok_or(BzexError::BadSection { what: "rebase buffer shorter than image slab" })?
        .copy_from_slice(view.data_bytes());
    for i in 0..view.fix_count() {
        let fix = view.fix_entry(i)?;
        let delta = match fix.kind {
            FixKind::CodeBase => code_base,
            FixKind::DataBase => data_base,
            FixKind::Outside => {
                let idx = usize::try_from(fix.index)
                    .map_err(|_| BzexError::Overflow { what: "outside fix idx" })?;
                *outside_addrs
                    .get(idx)
                    .ok_or(BzexError::BadSection { what: "outside fix index out of range" })?
            }
        };
        let off = usize::try_from(fix.offset)
            .map_err(|_| BzexError::Overflow { what: "fix off" })?;
        let target_buf: &mut [u8] = match fix.slab {
            Slab::Area => area_buf,
            Slab::Data => data_buf,
        };
        let Some(slot) = target_buf.get_mut(off..).and_then(|tail| tail.get_mut(..8)) else {
            return Err(BzexError::BadSection { what: "fix offset past target buffer" });
        };
        let mut raw = [0u8; 8];
        raw.copy_from_slice(slot);
        slot.copy_from_slice(&u64::from_le_bytes(raw).wrapping_add(delta).to_le_bytes());
    }
    Ok(())
}

/// A checked borrow of the exact bytes consumed by the loader. An optional external CAS id
/// authenticates the complete inline file, including the manifest root.
#[derive(Clone, Copy)]
pub struct VerifiedImage<'b> {
    view: BzexView<'b>,
    expected: Option<[u8; 32]>,
}

impl<'b> VerifiedImage<'b> {
    pub fn verify(bytes: &'b [u8], expected: Option<[u8; 32]>) -> Result<Self, BzexError> {
        if bytes.len() > MOST_IMAGE_BYTES {
            return Err(BzexError::Oversized { len: bytes.len() });
        }
        if expected.is_some_and(|id| record_id(bytes) != id) {
            return Err(BzexError::DigestMismatch);
        }
        Ok(Self { view: BzexView::verify(bytes)?, expected })
    }

    pub const fn view(&self) -> BzexView<'b> {
        self.view
    }

    /// Portable logical identity, independent of the host's backing file layout.
    pub fn manifest_root(&self) -> [u8; 32] {
        self.view.header.content_digest
    }

    /// Rebind the checked graph to an immutable launch backing. Parsing bounds and
    /// canonical padding first makes every byte either a graph input or a checked zero.
    fn verify_backing(&self, bytes: &[u8]) -> Result<(), BzexError> {
        let installed = BzexView::verify(bytes)?;
        if installed.header.content_digest != self.manifest_root() {
            return Err(BzexError::DigestMismatch);
        }
        Ok(())
    }

    pub fn digest(&self) -> [u8; 32] {
        self.expected.unwrap_or_else(|| record_id(self.view.raw()))
    }
}

/// Immutable owned snapshot for platforms which copy into private reservations.
#[cfg(not(target_os = "linux"))]
pub(crate) struct PinnedImage {
    bytes: Box<[u8]>,
    digest: [u8; 32],
}

#[cfg(not(target_os = "linux"))]
impl PinnedImage {
    pub(crate) fn new(bytes: &[u8], expected: [u8; 32]) -> Result<Self, BzexError> {
        let checked = VerifiedImage::verify(bytes, Some(expected))?;
        let snapshot = Box::<[u8]>::from(bytes);
        checked.verify_backing(&snapshot)?;
        Ok(Self { bytes: snapshot, digest: checked.digest() })
    }

    pub(crate) const fn digest(&self) -> [u8; 32] {
        self.digest
    }

    pub(crate) fn view(&self) -> BzexView<'_> {
        BzexView::sections(&self.bytes)
            .expect("owned image sections were validated before publication").0
    }
}

/// Page protections after installation. Indirection words are process-local and never RX.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg(target_os = "linux")]
pub enum ExtentAccess {
    Execute,
    ReadOnly,
    PrivateData,
}

#[cfg(target_os = "linux")]
impl ExtentAccess {
    const fn kind(self) -> ExtentKind {
        match self {
            Self::Execute => ExtentKind::Executable,
            Self::ReadOnly => ExtentKind::ReadOnly,
            Self::PrivateData => ExtentKind::WritableInit,
        }
    }
}

/// A whole-page interval in an immutable backing. The target is relative to the code base
/// for RX/R pages and the private data base for RW pages. The digest covers exactly these
/// source bytes, so physical placement in the backing does not change the content identity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg(target_os = "linux")]
pub struct PageMapping {
    pub access: ExtentAccess,
    pub file_offset: usize,
    pub target_offset: usize,
    pub len: usize,
    pub digest: ExtentId,
}

#[cfg(target_os = "linux")]
pub use sealed::SealedImage;

#[cfg(target_os = "linux")]
mod sealed {
    use super::*;
    use crate::bundle_mmap::MmapBundleSlice;
    use blaze_sys::{Errno, Fd, Path, posix::{io, proc}};

    /// An authenticated, immutable object, never a path or a cache stamp. All views borrow
    /// the same sealed mapping. A private mapping made from its fd retains its own kernel
    /// reference even after the last loader drops this object.
    pub struct SealedImage {
        fd: io::OwnedFd,
        mapping: MmapBundleSlice,
        wire: core::ops::Range<usize>,
        digest: [u8; 32],
        slabs: [PageMapping; 3],
        slots: [PageMapping; 2],
        patch_pages: Box<[usize]>,
    }

    // SAFETY: MmapBundleSlice owns an immutable read-only mapping. All file mutation and
    // truncation is sealed before mmap, and the last owner alone drops the mapping and fd.
    unsafe impl Send for SealedImage {}
    // SAFETY: shared borrows expose only read-only bytes, immutable descriptors and a
    // crate-private borrowed descriptor for mmap. No method mutates the mapping.
    unsafe impl Sync for SealedImage {}

    fn write_at(fd: Fd, mut offset: usize, mut bytes: &[u8]) -> Result<(), BzexError> {
        while !bytes.is_empty() {
            match io::pwrite(fd, bytes, offset as u64) {
                Err(Errno::Intr) => continue,
                Err(_) | Ok(0) => return Err(BzexError::BadSection { what: "pwrite image extent" }),
                Ok(n) => {
                    offset += n;
                    bytes = bytes.get(n..).ok_or(BzexError::BadSection { what: "pwrite count" })?;
                }
            }
        }
        Ok(())
    }

    /// Only pages containing area rebases need the launcher's writable alias. Bound
    /// temporary space by image pages, even if every fix references the same page.
    fn patch_pages(view: BzexView<'_>, page: usize) -> Result<Box<[usize]>, BzexError> {
        if view.fix_count() == 0 {
            return Ok(Box::default());
        }
        let start = view.header.geometry.area_start as usize;
        let base = start / page;
        let mut marked = vec![false; (start + view.area_bytes().len()).div_ceil(page) - base];
        for i in 0..view.fix_count() {
            let fix = view.fix_entry(i)?;
            if fix.slab == Slab::Area {
                let at = start + fix.offset as usize;
                // The parser checked all eight bytes, including unaligned page crossings.
                marked.get_mut(at / page - base..=(at + 7) / page - base)
                    .ok_or(BzexError::BadSection { what: "fix outside marked pages" })?
                    .fill(true);
            }
        }
        Ok(marked.into_iter().enumerate()
            .filter_map(|(i, set)| set.then_some((base + i) * page))
            .collect())
    }

    /// Source and destination have identical page phase. Exclude both partial pages so
    /// installing a range cannot replace adjacent mutable words, veneers or TLS bytes.
    fn whole_pages(
        page: usize, access: ExtentAccess, source: usize, target: usize, len: usize,
    ) -> Result<PageMapping, BzexError> {
        let overflow = BzexError::Overflow { what: "whole-page mapping" };
        let target_offset = target.checked_next_multiple_of(page).ok_or(overflow)?;
        let head = target_offset - target;
        let len = len.saturating_sub(head) & !(page - 1);
        Ok(PageMapping {
            access,
            file_offset: source.checked_add(head).ok_or(overflow)?,
            target_offset,
            len,
            digest: ExtentId([0; 32]),
        })
    }

    /// Stubs and thunks are PC-relative on both architectures. Generate their complete
    /// pages once. Empty stub blocks remain holes in the memfd, never executable targets.
    fn emit_slots(
        fd: Fd, view: BzexView<'_>, file_offset: usize, stubs: bool,
    ) -> Result<PageMapping, BzexError> {
        let g = view.header.geometry;
        let (first, stride) = if stubs {
            (g.stubs as usize + ARCH_STUB_HEAD, ARCH_STUB)
        } else {
            (g.thunks as usize, ARCH_THUNK)
        };
        let page = g.page_size as usize;
        let mut extent = whole_pages(
            page, ExtentAccess::Execute, file_offset + first % page, first,
            view.slot_count() * stride,
        )?;
        let first_slot = (extent.target_offset - first) / stride;
        let mut hasher = ExtentId::hasher(extent.access.kind(), page as u64, extent.len as u64);
        let mut block = [0u8; 4096];
        for offset in (0..extent.len).step_by(block.len()) {
            block.fill(0);
            let mut populated = false;
            for (i, dst) in block.chunks_exact_mut(stride).enumerate() {
                let index = first_slot + offset / stride + i;
                let slot = u32::try_from(index)
                    .map_err(|_| BzexError::Overflow { what: "sealed slot index" })?;
                if stubs {
                    if view.slot(index).code_off != NONE_U32 {
                        continue;
                    }
                    dst.copy_from_slice(&crate::arch::stub(slot).map_err(|_| {
                        BzexError::InvalidGeometry { what: "sealed stub out of reach" }
                    })?);
                } else {
                    dst.copy_from_slice(&crate::arch::thunk(g.thunk_off(slot), g.slot_word_off(slot))
                        .map_err(|_| BzexError::InvalidGeometry { what: "sealed thunk out of reach" })?);
                }
                populated = true;
            }
            hasher.update(&block);
            if populated {
                write_at(fd, extent.file_offset + offset, &block)?;
            }
        }
        extent.digest = hasher.finish()
            .ok_or(BzexError::BadSection { what: "generated slot extent length" })?.id;
        Ok(extent)
    }

    impl SealedImage {
        /// Prepare once from a stable snapshot. No mutable source fd survives this call.
        /// The wire image remains contiguous for zero-copy metadata views. The inline stream has an
        /// eight-byte data alignment, so only incongruent full data pages need a second home.
        pub fn new(bytes: &[u8], expected: [u8; 32]) -> Result<Self, BzexError> {
            let checked = VerifiedImage::verify(bytes, Some(expected))?;
            let view = checked.view();
            let g = view.header.geometry;
            let page = crate::sys::page()
                .map_err(|_| BzexError::InvalidGeometry { what: "host page size" })?;
            if page != g.page_size as usize {
                return Err(BzexError::InvalidGeometry { what: "image and host page size differ" });
            }
            // All supported targets are 64-bit. Image, code reservation, slot count and
            // data lengths are already bounded by the structural parser.
            let area = g.area_start as usize;
            let start = (area - HEADER_LEN) % page;
            let wire = start..start + bytes.len();
            let flags = io::MemfdFlags::CLOSE_ON_EXEC.with(io::MemfdFlags::ALLOW_SEALING);
            let fd = io::memfd_create(Path::new(c"blaze-bzex"), flags)
                .map_err(|_| BzexError::BadSection { what: "memfd_create image" })?;
            write_at(fd.fd(), start, bytes)?;
            let area_file = start + HEADER_LEN;
            let overflow = BzexError::Overflow { what: "sealed image alignment" };
            let exec = area.checked_add(view.header.code_exec_len as usize)
                .and_then(|end| end.checked_next_multiple_of(page))
                .ok_or(overflow)?.saturating_sub(area).min(view.area_bytes().len());
            let data_file = view.area_bytes().len().checked_next_multiple_of(8)
                .and_then(|len| area_file.checked_add(len)).ok_or(overflow)?;
            let mut cursor = wire.end.checked_next_multiple_of(page).ok_or(overflow)?;
            let data_len = view.data_bytes().len() & !(page - 1);
            let data = view.data_bytes().get(..data_len).ok_or(overflow)?;
            let data_source = if data_file.is_multiple_of(page) {
                data_file
            } else {
                let source = cursor;
                write_at(fd.fd(), source, data)?;
                cursor = cursor.checked_add(data_len).ok_or(overflow)?;
                source
            };
            let mut slabs = [
                whole_pages(page, ExtentAccess::Execute, area_file, area, exec)?,
                whole_pages(page, ExtentAccess::ReadOnly, area_file + exec, area + exec,
                    view.area_bytes().len() - exec)?,
                whole_pages(page, ExtentAccess::PrivateData, data_source, 0, data_len)?,
            ];
            let stubs = emit_slots(fd.fd(), view, cursor, true)?;
            let thunks = emit_slots(fd.fd(), view, stubs.file_offset + stubs.len, false)?;
            let len = thunks.file_offset + thunks.len;
            io::ftruncate(fd.fd(), len as u64)
                .map_err(|_| BzexError::BadSection { what: "ftruncate image" })?;
            let seals = io::Seals::SHRINK.with(io::Seals::GROW)
                .with(io::Seals::WRITE).with(io::Seals::SEAL);
            io::add_seals(fd.fd(), seals)
                .map_err(|_| BzexError::BadSection { what: "seal image" })?;
            let stat = proc::stat_fd(fd.fd())
                .map_err(|_| BzexError::BadSection { what: "stat sealed image" })?;
            if usize::try_from(stat.st_size) != Ok(len) {
                return Err(BzexError::BadSection { what: "sealed image size changed" });
            }
            // SAFETY: this live memfd has permanent write and shrink seals, and
            // stat confirmed the entire range after those seals took effect.
            let mapping = unsafe { MmapBundleSlice::map_sealed(&fd, len) }
                .map_err(|_| BzexError::BadSection { what: "map sealed image" })?;
            let sealed = mapping.as_bytes();
            // Compare *after* sealing, including any separately aligned copy and the
            // deterministic code generated from authenticated rows. No pre-seal write can
            // race this check and execution.
            checked.verify_backing(sealed.get(wire.clone()).ok_or(overflow)?)?;
            if sealed.get(data_source..).and_then(|tail| tail.get(..data_len)) != Some(data) {
                return Err(BzexError::DigestMismatch);
            }
            let hash = |e: &PageMapping| -> Result<ExtentId, BzexError> {
                let bytes = sealed.get(e.file_offset..).and_then(|tail| tail.get(..e.len))
                    .ok_or(BzexError::BadSection { what: "extent outside sealed image" })?;
                Ok(ExtentRef::new(e.access.kind(), page as u64, bytes).id)
            };
            for extent in &mut slabs {
                extent.digest = hash(extent)?;
            }
            let slots = [stubs, thunks];
            for extent in &slots {
                if hash(extent)? != extent.digest {
                    return Err(BzexError::DigestMismatch);
                }
            }
            let patch_pages = patch_pages(view, page)?;
            Ok(Self { fd, mapping, wire, digest: checked.digest(), slabs, slots, patch_pages })
        }

        pub fn view(&self) -> BzexView<'_> {
            BzexView::sections(&self.mapping.as_bytes()[self.wire.clone()])
                .expect("sealed image sections were validated before publication").0
        }

        pub const fn digest(&self) -> [u8; 32] {
            self.digest
        }

        pub(crate) fn fd(&self) -> Fd {
            self.fd.fd()
        }

        pub const fn extents(&self) -> [PageMapping; 3] {
            self.slabs
        }

        pub const fn slot_extents(&self) -> [PageMapping; 2] {
            self.slots
        }

        pub(crate) fn patch_pages(&self) -> &[usize] {
            &self.patch_pages
        }

        /// Require the exact digest, protections and bounds from this sealed plan.
        pub(crate) fn contains(&self, extent: &PageMapping) -> bool {
            self.slabs.contains(extent) || self.slots.contains(extent)
        }
    }
}

#[cfg(test)]
mod extent_tests {
    use super::*;

    // Deliberately unaligned data, a complete cold stub block and a block with no stubs.
    fn image(page: usize) -> Vec<u8> {
        let g = Geometry::for_page_size(page).expect("test geometry");
        let area = 4 * page + 8;
        let data = page + 8;
        let count = 6 * page / ARCH_STUB;
        let slots = HEADER_LEN + area + data;
        let mut bytes = vec![0u8; slots + count * SLOT_ROW_LEN];
        for (off, word) in [
            (36, g.page_size), (40, g.area_start),
            (44, NONE_U32), (48, NONE_U32), (52, NONE_U32),
            (60, (2 * page) as u32), (64, area as u32), (68, area as u32),
            (72, data as u32), (76, data as u32), (80, count as u32),
            (108, g.words), (112, g.address_words), (116, g.outside), (120, g.statics),
            (124, g.stubs), (128, g.thunks),
        ] {
            let off = MANIFEST_HEADER_LEN + off;
            bytes[off..off + 4].copy_from_slice(&word.to_le_bytes());
        }
        bytes[HEADER_LEN..HEADER_LEN + area].fill(0x51);
        bytes[HEADER_LEN + area..slots].fill(0x63);
        for (i, row) in bytes[slots..].chunks_exact_mut(SLOT_ROW_LEN).enumerate() {
            row[..4].copy_from_slice(&(i as u32).to_le_bytes());
            if i > 0 && i < count / 2 {
                row[64..68].copy_from_slice(&NONE_U32.to_le_bytes());
            } else {
                row[68..72].copy_from_slice(&4u32.to_le_bytes());
            }
        }
        seal_image(&mut bytes).expect("seal test image");
        bytes
    }

    #[test]
    fn publication_hashes_each_section_and_the_final_store_record_once() {
        let original = image(4096);
        // Pin the wire framing independently of image_extent and ExtentRef::new.
        let len = u64::try_from(original.len()).expect("test image length");
        let mut expected = blaze_ids::Hasher::new("blaze extent 1");
        expected.update(&[2]).update(&16384u64.to_le_bytes()).update(&len.to_le_bytes()).update(&original);
        let mut bytes = original.clone();
        bytes[..MANIFEST_HEADER_LEN].fill(0);
        bytes[TABLE_START..HEADER_LEN].fill(0);
        INLINE_HASHES.set(0);
        RECORD_HASHES.set(0);
        seal_image(&mut bytes).expect("seal freshly built sections");
        let record = ImageRecord::new(&bytes);
        assert_eq!(record.bytes(), original.as_slice());
        assert_eq!(record.extent().kind, ExtentKind::ReadOnly);
        assert_eq!(record.extent().alignment, 16384);
        assert_eq!(record.extent().len, len);
        let id = record.extent().id.0;
        assert_eq!(id, expected.finish().0);
        assert_eq!(INLINE_HASHES.get(), EXTENT_COUNT);
        assert_eq!(RECORD_HASHES.get(), 1);

        let checked = VerifiedImage::verify(record.bytes(), Some(id)).expect("admit from store");
        assert_eq!(checked.digest(), id);
        assert_ne!(checked.manifest_root(), id);
        assert_eq!(INLINE_HASHES.get(), 2 * EXTENT_COUNT);
        assert_eq!(RECORD_HASHES.get(), 2);
    }

    #[test]
    fn row_indices_with_overflowing_end_are_out_of_range() {
        let bytes = image(4096);
        let view = BzexView::read(&bytes).expect("valid image");
        assert_eq!(view.slot(usize::MAX / SLOT_ROW_LEN).code_off, NONE_U32);
        assert!(view.static_entry(usize::MAX / STATIC_ROW_LEN).is_err());
        assert!(view.outside_entry(usize::MAX / OUTSIDE_ROW_LEN).is_err());
        assert_eq!(view.tls_var(usize::MAX / TLS_VAR_ROW_LEN).var_index, NONE_U32);
        assert!(view.fix_entry(usize::MAX / FIX_ROW_LEN).is_err());
        assert_eq!(view.unwind_span(usize::MAX / UNWIND_ROW_LEN).slot, NONE_U32);
    }

    #[test]
    fn unwind_run_matches_its_slot_and_ends_before_the_lsda() {
        use blaze_code::{eh, unwind::{Action, Frame, Row, of_rows, of_rows_x86_64}};
        let alloc = blaze_own::Alloc::global();
        let cleanup = [Row { start: 8, len: 4, landing: 12, action: Action::Cleanup }];
        for rows in [&cleanup[..], &[][..]] {
            for decode in [of_rows, of_rows_x86_64] {
                let unwind = decode(Some(Frame::PLAIN), rows, 16).expect("frame");
                let mut bytes = image(4096);
                let area = u64::from(Geometry::for_page_size(4096).expect("geometry").area_start);
                let placed = eh::Placed { entry_at: area + 8192, code_at: area, personality: Some(128) };
                let mut out = crate::guarded::guard(blaze_own::cap::Vec::new(), alloc);
                let entry = eh::entry(&unwind, placed, &mut (&mut *out, alloc)).expect("entry");
                let len = entry.lsda.unwrap_or(out.len());
                let start = HEADER_LEN + 8192;
                bytes[start..start + out.len()].copy_from_slice(&out);
                let slot = HEADER_LEN + (4 * 4096 + 8) + (4096 + 8);
                bytes[slot + 68..slot + 72].copy_from_slice(&16u32.to_le_bytes());
                let count = MANIFEST_HEADER_LEN + 104;
                bytes[count..count + 4].copy_from_slice(&1u32.to_le_bytes());
                for word in [0u32, 16, 8192, len as u32, 0, 0] {
                    bytes.extend_from_slice(&word.to_le_bytes());
                }
                seal_image(&mut bytes).expect("matching frame");
                let rebased = area + (1u64 << 32);
                let validate = |entry_bytes: &[u8]| validate_eh_run(len, rebased, 16, |at| {
                    entry_bytes.as_chunks::<4>().0.get(at / 4).copied().map(u32::from_le_bytes)
                });
                assert!(validate(&out).is_err(), "missing FDE rebase");
                out[entry.fde + 8..entry.fde + 16].copy_from_slice(&rebased.to_le_bytes());
                validate(&out).expect("rebased code address");
                for at in [slot + 68, start, start + 8, start + 11, start + 15, start + 16,
                    start + entry.fde, start + entry.fde + 4, start + entry.fde + 8,
                    start + entry.fde + 16, start + entry.fde + 24, start + len - 4] {
                    bytes[at] ^= 8;
                    assert!(matches!(seal_image(&mut bytes), Err(BzexError::BadSection { .. })));
                    bytes[at] ^= 8;
                }
            }
        }
    }

    #[test]
    fn placed_entry_requires_an_instruction_inside_executable_bytes() {
        let mut bytes = image(4096);
        let first = HEADER_LEN + (4 * 4096 + 8) + (4096 + 8);
        bytes[first + 64..first + 68].copy_from_slice(&8192u32.to_le_bytes());
        bytes[first + 68..first + 72].fill(0);
        assert!(matches!(seal_image(&mut bytes), Err(BzexError::BadSection { what: "empty placed slot" })));
        #[cfg(target_arch = "aarch64")]
        for (off, len) in [(1u32, 4u32), (0, 3)] {
            bytes[first + 64..first + 68].copy_from_slice(&off.to_le_bytes());
            bytes[first + 68..first + 72].copy_from_slice(&len.to_le_bytes());
            assert!(matches!(
                seal_image(&mut bytes),
                Err(BzexError::BadSection { what: "invalid AArch64 slot entry" })
            ));
        }
    }

    #[test]
    fn static_offsets_honor_alignment_and_reservation_in_both_slabs() {
        let mut bytes = image(4096);
        let count = MANIFEST_HEADER_LEN + 84;
        bytes[count..count + 4].copy_from_slice(&1u32.to_le_bytes());
        let row = bytes.len();
        bytes.resize(row + STATIC_ROW_LEN, 0);
        for (slab, limit) in [(Slab::Area, 4 * 4096u32 + 8), (Slab::Data, 4096 + 8)] {
            bytes[row + 44] = slab as u8;
            bytes[row + 36..row + 40].copy_from_slice(&8u32.to_le_bytes());
            bytes[row + 40..row + 44].copy_from_slice(&8u32.to_le_bytes());
            bytes[row + 32..row + 36].copy_from_slice(&8u32.to_le_bytes());
            seal_image(&mut bytes).expect("aligned static");
            bytes[row + 32] = 7;
            assert!(matches!(
                seal_image(&mut bytes),
                Err(BzexError::BadSection { what: "static out of range or bad alignment" })
            ));
            bytes[row + 32] = 0;
            for align in [0u32, 3, 8192] {
                bytes[row + 40..row + 44].copy_from_slice(&align.to_le_bytes());
                assert!(matches!(
                    seal_image(&mut bytes),
                    Err(BzexError::BadSection { what: "static out of range or bad alignment" })
                ));
            }
            bytes[row + 40..row + 44].copy_from_slice(&8u32.to_le_bytes());
            bytes[row + 32..row + 36].copy_from_slice(&(u32::MAX - 7).to_le_bytes());
            assert!(matches!(
                seal_image(&mut bytes),
                Err(BzexError::BadSection { what: "static out of range or bad alignment" })
            ));
            bytes[row + 36..row + 40].fill(0);
            bytes[row + 40..row + 44].copy_from_slice(&1u32.to_le_bytes());
            bytes[row + 32..row + 36].copy_from_slice(&(limit - 1).to_le_bytes());
            seal_image(&mut bytes).expect("zero-sized static at final byte");
            bytes[row + 32..row + 36].copy_from_slice(&limit.to_le_bytes());
            assert!(matches!(
                seal_image(&mut bytes),
                Err(BzexError::BadSection { what: "static out of range or bad alignment" })
            ));
        }
    }

    #[test]
    fn outside_symbols_must_identify_the_complete_c_name() {
        for (name, key) in [("read", "puts"), ("w\0it", "w\0it")] {
            let mut bytes = image(4096);
            let count = MANIFEST_HEADER_LEN + 88;
            bytes[count..count + 4].copy_from_slice(&1u32.to_le_bytes());
            bytes[count + 4..count + 8].copy_from_slice(&4u32.to_le_bytes());
            let row = bytes.len();
            bytes.resize(row + OUTSIDE_ROW_LEN.next_multiple_of(8), 0);
            bytes[row..row + 32].copy_from_slice(&Symbol::of_name(key).0);
            bytes[row + 36] = 4;
            bytes.extend_from_slice(name.as_bytes());
            bytes.extend_from_slice(&[0; 4]);
            assert!(matches!(
                seal_image(&mut bytes),
                Err(BzexError::BadSection { what: "invalid outside name or symbol" })
            ));
        }
    }

    #[test]
    fn repeated_outside_ranges_cannot_amplify_decoding_work() {
        let mut bytes = image(4096);
        let count = MANIFEST_HEADER_LEN + 88;
        bytes[count..count + 4].copy_from_slice(&2u32.to_le_bytes());
        bytes[count + 4..count + 8].copy_from_slice(&8u32.to_le_bytes());
        let rows = bytes.len();
        bytes.resize(rows + 2 * OUTSIDE_ROW_LEN, 0);
        bytes[rows..rows + 32].copy_from_slice(&Symbol::of_name("abcd").0);
        bytes[rows + OUTSIDE_ROW_LEN..rows + OUTSIDE_ROW_LEN + 32].copy_from_slice(&Symbol::of_name("efgh").0);
        bytes[rows + 36] = 4;
        bytes[rows + OUTSIDE_ROW_LEN + 32] = 4;
        bytes[rows + OUTSIDE_ROW_LEN + 36] = 4;
        bytes.extend_from_slice(b"abcdefgh");
        seal_image(&mut bytes).expect("packed names");
        bytes[rows..rows + 32].copy_from_slice(&Symbol::of_name("abcdefgh").0);
        bytes[rows + 36] = 8;
        assert!(matches!(
            seal_image(&mut bytes),
            Err(BzexError::BadSection { what: "outside names exceed outside_text length" })
        ));
    }

    #[test]
    fn invalid_rows_fail_before_sealing_or_hashing_payloads() {
        let mut bytes = image(4096);
        let first_slot = HEADER_LEN + (4 * 4096 + 8) + (4096 + 8);
        bytes[first_slot + 84] = 1;
        INLINE_HASHES.set(0);
        assert!(matches!(
            seal_image(&mut bytes),
            Err(BzexError::BadSection { what: "non-zero slot row padding" })
        ));
        assert_eq!(INLINE_HASHES.get(), 0);
    }

    #[test]
    fn sealing_preserves_manifest_order_and_requires_every_hash() {
        let original = image(4096);
        let mut bytes = original.clone();
        bytes[TABLE_START..HEADER_LEN].fill(0);
        INLINE_HASHES.set(0);
        seal_image_with(&mut bytes, |jobs| {
            jobs.reverse();
            jobs[0].hash();
            for job in jobs {
                job.hash();
            }
        }).expect("reverse schedule");
        assert_eq!(INLINE_HASHES.get(), EXTENT_COUNT);
        assert_eq!(bytes, original);
        bytes[TABLE_START..HEADER_LEN].fill(0);
        assert!(matches!(
            seal_image_with(&mut bytes, |jobs| jobs[0].hash()),
            Err(BzexError::BadSection { what: "missing inline extent hash" })
        ));
        assert_eq!(bytes[TABLE_START..HEADER_LEN], [0; HEADER_LEN - TABLE_START]);
    }

    #[test]
    fn inline_graph_binds_placement_flags_and_padding() {
        for page in [4096, 16_384] {
            let mut bytes = image(page);
            let graph = manifest(&bytes).expect("boot graph");
            let original = graph.header.root;
            assert_eq!(graph.header.prefix_len, HEADER_LEN);
            assert_eq!(graph.entries().next().expect("code").extent.alignment, 4096);
            assert_eq!(graph.entries().nth(2).expect("data").extent.alignment, page as u64);
            add_bundle_flags(&mut bytes, blaze_launch::BUNDLE_HOT_IMAGE_FLAG).expect("mark hot");
            let view = BzexView::verify(&bytes).expect("updated ABI");
            assert_ne!(view.header.content_digest, original);
            assert_eq!(view.header.flags, blaze_launch::BUNDLE_HOT_IMAGE_FLAG);

            // A single twelve-byte fix ends in four bytes of canonical padding.
            let count = MANIFEST_HEADER_LEN + 100;
            bytes[count..count + 4].copy_from_slice(&1u32.to_le_bytes());
            bytes.extend_from_slice(&[0; FIX_ROW_LEN + 4]);
            seal_image(&mut bytes).expect("one fix");
            BzexView::verify(&bytes).expect("canonical padding");
            *bytes.last_mut().expect("fix padding") = 1;
            assert!(matches!(BzexView::verify(&bytes), Err(BzexError::BadSection {
                what: "non-zero section alignment padding",
            })));
        }
    }

    #[test]
    fn root_binds_both_slabs_even_when_the_manifest_is_resealed() {
        let original = image(4096);
        let root = record_id(&original);
        let verified = VerifiedImage::verify(&original, Some(root)).expect("valid root");
        assert_eq!(verified.digest(), root);
        verified.verify_backing(&original).expect("identical graph");
        let data = HEADER_LEN + verified.view().area_bytes().len();
        let slots = data + verified.view().data_bytes().len();
        // The original root must detect replacements of contract, edges or payload.
        for at in [MANIFEST_HEADER_LEN, TABLE_START, HEADER_LEN, HEADER_LEN + 8192, data, slots + 32] {
            let mut replaced = original.clone();
            replaced[at] ^= if at == MANIFEST_HEADER_LEN { 2 } else { 1 };
            assert!(matches!(
                verified.verify_backing(&replaced),
                Err(BzexError::DigestMismatch | BzexError::Manifest(ManifestError::RootMismatch))
            ));
        }
        for at in [HEADER_LEN, data] {
            let mut tampered = original.clone();
            tampered[at] ^= 1;
            assert!(matches!(VerifiedImage::verify(&tampered, None), Err(BzexError::DigestMismatch)));
            seal_image(&mut tampered).expect("reseal tampered graph");
            let changed = VerifiedImage::verify(&tampered, None).expect("resealed graph");
            assert_ne!(changed.manifest_root(), verified.manifest_root());
            assert!(matches!(verified.verify_backing(&tampered), Err(BzexError::DigestMismatch)));
            assert!(matches!(
                VerifiedImage::verify(&tampered, Some(root)), Err(BzexError::DigestMismatch)
            ));
        }
    }

    #[cfg(not(target_os = "linux"))]
    #[test]
    fn pinned_backing_outlives_source_and_rejects_replacement() {
        let mut bytes = image(16_384);
        let digest = record_id(&bytes);
        let pinned = PinnedImage::new(&bytes, digest).expect("verified snapshot");
        bytes[HEADER_LEN] ^= 1;
        assert!(matches!(PinnedImage::new(&bytes, digest), Err(BzexError::DigestMismatch)));
        drop(bytes);
        assert_eq!(pinned.digest(), digest);
        assert_eq!(pinned.view().area_bytes()[0], 0x51);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn patch_pages_include_both_sides_of_a_crossing_only_once() {
        let page = crate::sys::page().expect("page size");
        let mut bytes = image(page);
        let start = BzexView::read(&bytes).expect("test image").header.geometry.area_start as usize;
        let edge = (start + 2 * page).next_multiple_of(page);
        bytes[MANIFEST_HEADER_LEN + 100..MANIFEST_HEADER_LEN + 104].copy_from_slice(&3u32.to_le_bytes());
        for (at, slab) in [
            (edge - start - 4, Slab::Area),
            (edge - start - 12, Slab::Area),
            (0, Slab::Data),
        ] {
            let mut row = [0; FIX_ROW_LEN];
            row[..4].copy_from_slice(&(at as u32).to_le_bytes());
            row[8] = slab as u8;
            bytes.extend_from_slice(&row);
        }
        bytes.resize(bytes.len().next_multiple_of(8), 0);
        seal_image(&mut bytes).expect("seal test image");
        let sealed = SealedImage::new(&bytes, record_id(&bytes)).expect("seal image");
        assert_eq!(sealed.patch_pages(), &[edge - page, edge]);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn sealed_pages_are_aligned_authenticated_and_immutable() {
        use blaze_sys::posix::io;

        let page = crate::sys::page().expect("page size");
        let mut bytes = image(page);
        let root = record_id(&bytes);
        let sealed = SealedImage::new(&bytes, root).expect("seal image");
        bytes[HEADER_LEN] ^= 1;
        assert!(matches!(SealedImage::new(&bytes, root), Err(BzexError::DigestMismatch)));
        assert_eq!(sealed.view().area_bytes()[0], 0x51);
        assert_eq!(sealed.digest(), root);
        let [rx, ro, rw] = sealed.extents();
        assert_eq!(rx.access, ExtentAccess::Execute);
        assert_eq!(ro.access, ExtentAccess::ReadOnly);
        assert_eq!(rw.access, ExtentAccess::PrivateData);
        assert_eq!(rx.target_offset + rx.len, ro.target_offset);
        assert_eq!(rw.len, page);
        assert!(!sealed.contains(&PageMapping { access: ExtentAccess::Execute, ..rw }));
        let [stubs, thunks] = sealed.slot_extents();
        let g = sealed.view().header.geometry;
        assert!(stubs.target_offset >= g.stubs as usize + ARCH_STUB_HEAD);
        assert!(stubs.target_offset + stubs.len <= g.thunks as usize);
        for extent in [rx, ro, rw, stubs, thunks] {
            assert!(extent.len > 0 && extent.len.is_multiple_of(page));
            assert!(extent.file_offset.is_multiple_of(page));
            assert!(extent.target_offset.is_multiple_of(page));
            let mapped = crate::bundle_mmap::MmapBundleSlice::map_fd(
                sealed.fd(), extent.file_offset as u64, extent.len, page,
            ).expect("map checked extent");
            assert_eq!(
                ExtentRef::new(extent.access.kind(), page as u64, mapped.as_bytes()).id,
                extent.digest,
            );
            assert!(io::pwrite(sealed.fd(), &[0xff], extent.file_offset as u64).is_err());
            if extent == stubs {
                let first = (stubs.target_offset - g.stubs as usize - ARCH_STUB_HEAD) / ARCH_STUB;
                let expected = crate::arch::stub(first as u32).expect("cold stub");
                assert_eq!(&mapped.as_bytes()[..ARCH_STUB], &expected);
                assert!(mapped.as_bytes()[stubs.len - page..].iter().all(|&b| b == 0));
            }
        }
        assert!(io::ftruncate(sealed.fd(), 0).is_err());
    }
}
