//! Canonical zero-copy `BZBI01` boot-image schema, launcher reservation geometry, structural
//! validation, BLAKE3 verification, and pure rebase helper (Rule 30: one concept, one home).
//!
//! Shared across:
//! - [`crate::embed`] (`EmbeddedRuntime::from_bundle_bytes` / `from_store`),
//! - [`crate::run_mode`] (`boot_image_rt` fast warm-boot & standalone `--bundle` loader), and
//! - `blaze-cli` (`boot_image.rs` builder & CAS verification).
//!
//! Pure `core` + `blaze-blake3` + `blaze-code` + `blaze-launch` (zero heap allocation, zero
//! ambient state).

use core::fmt;

use blaze_code::tls::{CAP as TLS_CAP, DESC_BYTES as TLS_DESC_BYTES, ROW_BYTES as TLS_ROW_BYTES};

use crate::arch::{STUB as ARCH_STUB, STUB_HEAD as ARCH_STUB_HEAD, THUNK as ARCH_THUNK};

/// Magic header for `WarmBootImage` (`BZBI01\0\0`, owned by `blaze_launch`).
pub const MAGIC: [u8; 8] = blaze_launch::WARM_BOOT_IMAGE_MAGIC;

/// Binary schema version of `WarmBootImage` (v2 adds per-slot `SLOT_FLAG_OPT` + header opt count/digest).
pub const VERSION: u32 = 2;

/// Fixed header length in bytes (multiple of 16).
pub const HEADER_LEN: usize = 224;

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

/// Bitmask of all valid per-slot flags in schema version 2.
pub const SLOT_FLAGS_KNOWN: u32 = SLOT_FLAG_OPT | SLOT_FLAG_NO_TIERUP;

/// Hard bounds (Rule 18: every table and buffer is bounded).
pub const MOST_IMAGE_BYTES: usize = blaze_launch::MOST_BOOT_IMAGE_BYTES;
pub const MOST_SLOTS: usize = 1 << 20;
pub const MOST_STATICS: usize = 1 << 16;
pub const MOST_OUTSIDE: usize = 1 << 14;
pub const MOST_OUTSIDE_TEXT: usize = 4 << 20;
pub const MOST_FIXES: usize = 1 << 22;
pub const MOST_UNWIND_SPANS: usize = 1 << 20;

/// Row byte sizes in the `BZBI01` binary sections.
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

/// CAS keyed-BLAKE3 domain for `BZBI01` content records (owned by `blaze_launch`).
pub const RECORD_DOMAIN: &str = blaze_launch::WARM_BOOT_IMAGE_RECORD_DOMAIN;

/// Exact reservation geometry shared between `BZBI01` builders, `run_mode`, and `EmbeddedRuntime`.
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
    pub fn for_page_size(page_size: usize) -> Result<Geometry, BzbiError> {
        if !page_size.is_power_of_two() || page_size < 4096 {
            return Err(BzbiError::InvalidGeometry {
                what: "page_size must be a power of two >= 4096",
            });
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
            return Err(BzbiError::InvalidGeometry { what: "area_start exceeds hot boundary" });
        }
        let to_u32 = |v: usize, what: &'static str| {
            u32::try_from(v).map_err(|_| BzbiError::Overflow { what })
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
    pub fn for_host() -> Result<Geometry, BzbiError> {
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

/// Computes the canonical keyed-BLAKE3 CAS record digest for a `BZBI01` byte buffer.
pub fn record_id(bytes: &[u8]) -> [u8; 32] {
    blaze_blake3::derive_key(RECORD_DOMAIN, bytes)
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

/// Decoded header of a `BZBI01` image.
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

/// Why a `BZBI01` image could not be parsed, validated, verified, or rebased.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BzbiError {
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
}

impl fmt::Display for BzbiError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            BzbiError::Oversized { len } => {
                write!(f, "BZBI01 image is {len} bytes, past cap {MOST_IMAGE_BYTES}")
            }
            BzbiError::Short { len, want } => {
                write!(f, "BZBI01 image is {len} bytes, expected {want}")
            }
            BzbiError::BadMagic { found } => write!(f, "BZBI01 bad magic {found:?}"),
            BzbiError::BadVersion { found } => {
                write!(f, "BZBI01 unsupported version {found} (want {VERSION})")
            }
            BzbiError::BadFlags { found } => write!(f, "BZBI01 unknown flags {found:#x}"),
            BzbiError::DigestMismatch => f.write_str("BZBI01 content digest mismatch"),
            BzbiError::InvalidGeometry { what } => write!(f, "BZBI01 invalid geometry: {what}"),
            BzbiError::Overflow { what } => write!(f, "BZBI01 arithmetic overflow in {what}"),
            BzbiError::LimitExceeded { what, count, cap } => {
                write!(f, "BZBI01 {what} count {count} exceeds cap {cap}")
            }
            BzbiError::BadSection { what } => write!(f, "BZBI01 malformed section: {what}"),
        }
    }
}

impl core::error::Error for BzbiError {}

fn read_u32_le(bytes: &[u8], at: usize) -> u32 {
    match bytes.get(at..at + 4) {
        Some(&[b0, b1, b2, b3]) => u32::from_le_bytes([b0, b1, b2, b3]),
        _ => 0,
    }
}

/// Parses just the fixed header prefix (magic, version, flags, and entry symbol) in O(1).
pub fn image_header(bytes: &[u8]) -> Result<(u32, [u8; 32]), BzbiError> {
    let len = bytes.len();
    if len > MOST_IMAGE_BYTES {
        return Err(BzbiError::Oversized { len });
    }
    if len < HEADER_LEN {
        return Err(BzbiError::Short { len, want: HEADER_LEN });
    }
    let mut magic = [0u8; 8];
    magic.copy_from_slice(&bytes[..8]);
    if magic != MAGIC {
        return Err(BzbiError::BadMagic { found: magic });
    }
    let version = read_u32_le(bytes, 8);
    if version != VERSION {
        return Err(BzbiError::BadVersion { found: version });
    }
    let flags = read_u32_le(bytes, 12);
    let bundle_entry_flags =
        blaze_launch::BUNDLE_C_MAIN_IMAGE_FLAG | blaze_launch::BUNDLE_HOSTED_IMAGE_FLAG;
    let known = FLAG_HAS_TLS
        | FLAG_CLOSED_PREFIX
        | FLAG_OPT_PROMOTED
        | bundle_entry_flags
        | blaze_launch::BUNDLE_HOT_IMAGE_FLAG;
    if flags & !known != 0 || (flags & bundle_entry_flags) == bundle_entry_flags {
        return Err(BzbiError::BadFlags { found: flags });
    }
    let mut entry_symbol = [0u8; 32];
    entry_symbol.copy_from_slice(&bytes[48..80]);
    Ok((flags, entry_symbol))
}

/// Zero-copy structurally validated view over a `BZBI01` byte buffer.
#[derive(Clone, Copy)]
pub struct BzbiView<'b> {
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

impl<'b> BzbiView<'b> {
    /// Parses and structurally validates all header fields, geometry, limits, section bounds, and
    /// row invariants without recomputing the full-body BLAKE3 digest (use [`BzbiView::verify`]
    /// unless an outer digest has already authenticated `bytes`).
    pub fn read(bytes: &'b [u8]) -> Result<BzbiView<'b>, BzbiError> {
        let (flags, entry_symbol) = image_header(bytes)?;
        let mut content_digest = [0u8; 32];
        content_digest.copy_from_slice(&bytes[16..48]);

        let page_size = read_u32_le(bytes, 80);
        let area_start = read_u32_le(bytes, 84);
        let personality_slot = read_u32_le(bytes, 88);
        let tls_ender_slot = read_u32_le(bytes, 92);
        let tls_desc_static_index = read_u32_le(bytes, 96);
        let tls_desc_area_off = read_u32_le(bytes, 100);
        let code_exec_len = read_u32_le(bytes, 104);
        let area_bytes_len = read_u32_le(bytes, 108);
        let area_reserved_len = read_u32_le(bytes, 112);
        let data_bytes_len = read_u32_le(bytes, 116);
        let data_reserved_len = read_u32_le(bytes, 120);
        let slot_count = read_u32_le(bytes, 124);
        let static_count = read_u32_le(bytes, 128);
        let outside_count = read_u32_le(bytes, 132);
        let outside_text_len = read_u32_le(bytes, 136);
        let tls_var_count = read_u32_le(bytes, 140);
        let fix_count = read_u32_le(bytes, 144);
        let unwind_count = read_u32_le(bytes, 148);

        let geometry = Geometry {
            page_size,
            words: read_u32_le(bytes, 152),
            address_words: read_u32_le(bytes, 156),
            outside: read_u32_le(bytes, 160),
            statics: read_u32_le(bytes, 164),
            stubs: read_u32_le(bytes, 168),
            thunks: read_u32_le(bytes, 172),
            area_start,
        };
        let opt_slot_count = read_u32_le(bytes, 176);
        let reserved_opt = read_u32_le(bytes, 180);
        if reserved_opt != 0 || bytes[216..224] != [0u8; 8] {
            return Err(BzbiError::BadSection { what: "non-zero reserved header bytes" });
        }
        let mut opt_digest = [0u8; 32];
        opt_digest.copy_from_slice(&bytes[184..216]);
        if opt_slot_count > slot_count {
            return Err(BzbiError::BadSection { what: "opt_slot_count exceeds slot_count" });
        }
        let flag_opt = (flags & FLAG_OPT_PROMOTED) != 0;
        if flag_opt != (opt_slot_count > 0) {
            return Err(BzbiError::BadSection {
                what: "FLAG_OPT_PROMOTED disagrees with opt_slot_count",
            });
        }
        if opt_slot_count == 0 && opt_digest != [0u8; 32] {
            return Err(BzbiError::BadSection {
                what: "non-zero opt_digest with zero opt_slot_count",
            });
        }

        let expected = Geometry::for_page_size(
            usize::try_from(page_size).map_err(|_| BzbiError::Overflow { what: "page_size" })?,
        )?;
        if geometry != expected {
            return Err(BzbiError::InvalidGeometry {
                what: "header geometry does not match page_size",
            });
        }

        let check_cap = |count: u32, cap: usize, what: &'static str| -> Result<usize, BzbiError> {
            let n = usize::try_from(count).map_err(|_| BzbiError::Overflow { what })?;
            if n > cap {
                return Err(BzbiError::LimitExceeded { what, count: n, cap });
            }
            Ok(n)
        };
        let n_slots = check_cap(slot_count, MOST_SLOTS, "slots")?;
        let n_statics = check_cap(static_count, MOST_STATICS, "statics")?;
        let n_outside = check_cap(outside_count, MOST_OUTSIDE, "outside")?;
        let n_outside_text = check_cap(outside_text_len, MOST_OUTSIDE_TEXT, "outside_text")?;
        let tls_cap =
            usize::try_from(TLS_CAP).map_err(|_| BzbiError::Overflow { what: "tls_cap" })?;
        let n_tls_vars = check_cap(tls_var_count, tls_cap, "tls_vars")?;
        let n_fixes = check_cap(fix_count, MOST_FIXES, "fixes")?;
        let n_unwinds = check_cap(unwind_count, MOST_UNWIND_SPANS, "unwind_spans")?;

        if n_slots == 0 {
            return Err(BzbiError::BadSection {
                what: "image must contain at least slot 0 (entry)",
            });
        }
        if code_exec_len > area_bytes_len || area_bytes_len > area_reserved_len {
            return Err(BzbiError::BadSection { what: "area length ordering invalid" });
        }
        let area_end = usize::try_from(area_start)
            .ok()
            .and_then(|start| {
                usize::try_from(area_reserved_len).ok().and_then(|len| start.checked_add(len))
            })
            .ok_or(BzbiError::Overflow { what: "area_reserved_len" })?;
        if area_end > REACH_BYTES - HOT_BYTES {
            return Err(BzbiError::BadSection { what: "image area exceeds code reservation" });
        }
        if data_bytes_len > data_reserved_len {
            return Err(BzbiError::BadSection { what: "data length ordering invalid" });
        }
        if usize::try_from(data_reserved_len)
            .map_err(|_| BzbiError::Overflow { what: "data_reserved_len" })?
            > DATA_BYTES
        {
            return Err(BzbiError::BadSection { what: "data_reserved_len exceeds DATA_BYTES" });
        }
        if personality_slot != NONE_U32 && personality_slot >= slot_count {
            return Err(BzbiError::BadSection { what: "personality_slot out of range" });
        }

        let has_tls = (flags & FLAG_HAS_TLS) != 0;
        let tls_desc_end = if has_tls {
            if tls_ender_slot >= slot_count
                || static_count == 0
                || tls_desc_static_index != static_count - 1
            {
                return Err(BzbiError::BadSection { what: "tls slot/static index out of range" });
            }
            if u64::from(tls_desc_area_off) < u64::from(area_bytes_len)
                || !tls_desc_area_off.is_multiple_of(16)
            {
                return Err(BzbiError::BadSection {
                    what: "tls_desc_area_off must be 16-byte aligned past area_bytes_len",
                });
            }
            let desc_bytes = u64::try_from(TLS_DESC_BYTES)
                .map_err(|_| BzbiError::Overflow { what: "tls_desc_bytes" })?;
            let row_bytes = u64::try_from(TLS_ROW_BYTES)
                .map_err(|_| BzbiError::Overflow { what: "tls_row_bytes" })?;
            let desc_end = u64::from(tls_desc_area_off)
                .checked_add(desc_bytes + TLS_CAP * row_bytes)
                .ok_or(BzbiError::Overflow { what: "tls_desc_area_off" })?;
            let vars_bytes = u64::try_from(n_tls_vars)
                .map_err(|_| BzbiError::Overflow { what: "tls_vars" })?
                .checked_mul(8)
                .ok_or(BzbiError::Overflow { what: "tls_vars end" })?;
            let vars_end = desc_end
                .checked_add(vars_bytes)
                .ok_or(BzbiError::Overflow { what: "tls_vars end" })?;
            if vars_end > u64::from(area_reserved_len) {
                return Err(BzbiError::BadSection {
                    what: "tls descriptor or index words past area_reserved_len",
                });
            }
            desc_end
        } else {
            if tls_ender_slot != NONE_U32
                || tls_desc_static_index != NONE_U32
                || n_tls_vars != 0
            {
                return Err(BzbiError::BadSection { what: "tls fields set without FLAG_HAS_TLS" });
            }
            0
        };

        let mut cursor = HEADER_LEN;
        let take_padded =
            |cur: &mut usize, raw_len: usize, what: &'static str| -> Result<&'b [u8], BzbiError> {
                let end = cur.checked_add(raw_len).ok_or(BzbiError::Overflow { what })?;
                let padded = end.checked_next_multiple_of(8).ok_or(BzbiError::Overflow { what })?;
                if padded > bytes.len() {
                    return Err(BzbiError::Short { len: bytes.len(), want: padded });
                }
                let Some(slice) = bytes.get(*cur..end) else {
                    return Err(BzbiError::Short { len: bytes.len(), want: end });
                };
                let Some(pad) = bytes.get(end..padded) else {
                    return Err(BzbiError::Short { len: bytes.len(), want: padded });
                };
                if pad.iter().any(|&b| b != 0) {
                    return Err(BzbiError::BadSection {
                        what: "non-zero section alignment padding",
                    });
                }
                *cur = padded;
                Ok(slice)
            };

        let area_len = usize::try_from(area_bytes_len)
            .map_err(|_| BzbiError::Overflow { what: "area_bytes_len" })?;
        let data_len = usize::try_from(data_bytes_len)
            .map_err(|_| BzbiError::Overflow { what: "data_bytes_len" })?;
        let area_bytes = take_padded(&mut cursor, area_len, "area_bytes")?;
        let data_bytes = take_padded(&mut cursor, data_len, "data_bytes")?;
        let slots = take_padded(
            &mut cursor,
            n_slots.checked_mul(SLOT_ROW_LEN).ok_or(BzbiError::Overflow { what: "slots" })?,
            "slots",
        )?;
        let statics = take_padded(
            &mut cursor,
            n_statics
                .checked_mul(STATIC_ROW_LEN)
                .ok_or(BzbiError::Overflow { what: "statics" })?,
            "statics",
        )?;
        let outside = take_padded(
            &mut cursor,
            n_outside
                .checked_mul(OUTSIDE_ROW_LEN)
                .ok_or(BzbiError::Overflow { what: "outside" })?,
            "outside",
        )?;
        let outside_text = take_padded(&mut cursor, n_outside_text, "outside_text")?;
        let tls_vars = take_padded(
            &mut cursor,
            n_tls_vars
                .checked_mul(TLS_VAR_ROW_LEN)
                .ok_or(BzbiError::Overflow { what: "tls_vars" })?,
            "tls_vars",
        )?;
        let fixes = take_padded(
            &mut cursor,
            n_fixes.checked_mul(FIX_ROW_LEN).ok_or(BzbiError::Overflow { what: "fixes" })?,
            "fixes",
        )?;
        let unwind_spans = take_padded(
            &mut cursor,
            n_unwinds
                .checked_mul(UNWIND_ROW_LEN)
                .ok_or(BzbiError::Overflow { what: "unwind_spans" })?,
            "unwind_spans",
        )?;

        if cursor != bytes.len() {
            return Err(BzbiError::Short { len: bytes.len(), want: cursor });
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
        let view = BzbiView {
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

        // Validate slot 0 matches `entry_symbol` and all row invariants.
        if view.slot(0).symbol != entry_symbol {
            return Err(BzbiError::BadSection {
                what: "slot 0 symbol does not match entry_symbol",
            });
        }
        let mut counted_opt_slots = 0u32;
        for i in 0..n_slots {
            let s = view.slot(i);
            let row_base = i * SLOT_ROW_LEN;
            if read_u32_le(slots, row_base + 84) != 0 {
                return Err(BzbiError::BadSection { what: "non-zero slot row padding" });
            }
            if s.flags & !SLOT_FLAGS_KNOWN != 0 {
                return Err(BzbiError::BadSection { what: "unknown slot row flags" });
            }
            if s.code_off != NONE_U32 {
                let code_end = u64::from(s.code_off)
                    .checked_add(u64::from(s.code_len))
                    .ok_or(BzbiError::Overflow { what: "slot code range" })?;
                if code_end > u64::from(code_exec_len) {
                    return Err(BzbiError::BadSection { what: "slot code past code_exec_len" });
                }
                let relro_end = u64::from(s.relro_off)
                    .checked_add(u64::from(s.relro_len))
                    .ok_or(BzbiError::Overflow { what: "slot relro range" })?;
                if s.relro_len > 0 && relro_end > u64::from(area_bytes_len) {
                    return Err(BzbiError::BadSection { what: "slot relro past area_bytes_len" });
                }
                if (s.flags & SLOT_FLAG_OPT) != 0 {
                    counted_opt_slots = counted_opt_slots.saturating_add(1);
                }
            } else if (s.flags & SLOT_FLAGS_KNOWN) != 0 {
                return Err(BzbiError::BadSection { what: "slot tier-up flag set on stubbed slot" });
            }
        }
        if counted_opt_slots != opt_slot_count {
            return Err(BzbiError::BadSection {
                what: "opt_slot_count does not match SLOT_FLAG_OPT rows",
            });
        }
        for i in 0..n_statics {
            let st = view.static_entry(i)?;
            let limit = match st.room {
                Slab::Area => u64::from(area_reserved_len),
                Slab::Data => u64::from(data_reserved_len),
            };
            let end = u64::from(st.off)
                .checked_add(u64::from(st.len))
                .ok_or(BzbiError::Overflow { what: "static range" })?;
            if end > limit || !st.align.is_power_of_two() {
                return Err(BzbiError::BadSection { what: "static out of range or bad alignment" });
            }
        }
        for i in 0..n_outside {
            let o = view.outside_entry(i)?;
            let start = usize::try_from(o.name_off)
                .map_err(|_| BzbiError::Overflow { what: "outside name_off" })?;
            let end = start
                .checked_add(
                    usize::try_from(o.name_len)
                        .map_err(|_| BzbiError::Overflow { what: "outside name_len" })?,
                )
                .ok_or(BzbiError::Overflow { what: "outside name end" })?;
            let Some(name_bytes) = outside_text.get(start..end) else {
                return Err(BzbiError::BadSection { what: "outside name past outside_text" });
            };
            if core::str::from_utf8(name_bytes).is_err() {
                return Err(BzbiError::BadSection { what: "outside name not UTF-8" });
            }
        }
        for i in 0..n_tls_vars {
            let tv = view.tls_var(i);
            let want_idx =
                u32::try_from(i).map_err(|_| BzbiError::Overflow { what: "tls var index" })?;
            let want_off = tls_desc_end
                .checked_add(
                    u64::from(want_idx)
                        .checked_mul(8)
                        .ok_or(BzbiError::Overflow { what: "tls var off" })?,
                )
                .ok_or(BzbiError::Overflow { what: "tls var off" })?;
            if tv.var_index != want_idx
                || tv.template_static_index >= tls_desc_static_index
                || u64::from(tv.index_word_off) != want_off
            {
                return Err(BzbiError::BadSection {
                    what: "tls_var entry out of order or out of range",
                });
            }
        }
        for i in 0..n_fixes {
            let fix = view.fix_entry(i)?;
            let limit = match fix.slab {
                Slab::Area => u64::from(area_bytes_len),
                Slab::Data => u64::from(data_bytes_len),
            };
            let end = u64::from(fix.offset)
                .checked_add(8)
                .ok_or(BzbiError::Overflow { what: "fix offset" })?;
            if end > limit {
                return Err(BzbiError::BadSection { what: "fix offset past slab" });
            }
            if fix.kind == FixKind::Outside && fix.index >= outside_count {
                return Err(BzbiError::BadSection { what: "fix outside index out of range" });
            }
        }
        let mut prev_hi = 0u32;
        for i in 0..n_unwinds {
            let span = view.unwind_span(i);
            if span.code_lo_off >= span.code_hi_off
                || span.code_hi_off > code_exec_len
                || span.eh_len == 0
            {
                return Err(BzbiError::BadSection { what: "invalid unwind span" });
            }
            let eh_end = u64::from(span.eh_at_off)
                .checked_add(u64::from(span.eh_len))
                .ok_or(BzbiError::Overflow { what: "eh_end" })?;
            if eh_end > u64::from(area_bytes_len) || span.slot >= slot_count {
                return Err(BzbiError::BadSection { what: "unwind span eh/slot out of range" });
            }
            if i > 0 && span.code_lo_off < prev_hi {
                return Err(BzbiError::BadSection {
                    what: "unwind spans not strictly sorted and disjoint",
                });
            }
            prev_hi = span.code_hi_off;
        }
        Ok(view)
    }

    /// Reads and verifies the full BLAKE3 content digest over `bytes[48..]` (Rule 74: verify once).
    pub fn verify(bytes: &'b [u8]) -> Result<BzbiView<'b>, BzbiError> {
        let view = BzbiView::read(bytes)?;
        let got = blaze_blake3::hash(&bytes[48..]);
        if got != view.header.content_digest {
            return Err(BzbiError::DigestMismatch);
        }
        Ok(view)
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
        let Some(row) =
            i.checked_mul(SLOT_ROW_LEN).and_then(|base| self.slots.get(base..base + SLOT_ROW_LEN))
        else {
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
            code_off: read_u32_le(row, 64),
            code_len: read_u32_le(row, 68),
            relro_off: read_u32_le(row, 72),
            relro_len: read_u32_le(row, 76),
            flags: read_u32_le(row, 80),
        }
    }

    pub const fn static_count(&self) -> usize {
        self.statics.len() / STATIC_ROW_LEN
    }

    pub fn static_entry(&self, i: usize) -> Result<StaticEntry, BzbiError> {
        let row = i
            .checked_mul(STATIC_ROW_LEN)
            .and_then(|base| self.statics.get(base..base + STATIC_ROW_LEN))
            .ok_or(BzbiError::BadSection { what: "static entry index out of range" })?;
        let mut symbol = [0u8; 32];
        symbol.copy_from_slice(&row[0..32]);
        let room = Slab::from_byte(row[44])
            .ok_or(BzbiError::BadSection { what: "invalid static room byte" })?;
        Ok(StaticEntry {
            symbol,
            off: read_u32_le(row, 32),
            len: read_u32_le(row, 36),
            align: read_u32_le(row, 40),
            room,
        })
    }

    pub const fn outside_count(&self) -> usize {
        self.outside.len() / OUTSIDE_ROW_LEN
    }

    pub fn outside_entry(&self, i: usize) -> Result<OutsideEntry, BzbiError> {
        let row = i
            .checked_mul(OUTSIDE_ROW_LEN)
            .and_then(|base| self.outside.get(base..base + OUTSIDE_ROW_LEN))
            .ok_or(BzbiError::BadSection { what: "outside entry index out of range" })?;
        let mut symbol = [0u8; 32];
        symbol.copy_from_slice(&row[0..32]);
        let weak = match row[40] {
            0 => false,
            1 => true,
            _ => return Err(BzbiError::BadSection { what: "invalid outside weak flag" }),
        };
        Ok(OutsideEntry {
            symbol,
            name_off: read_u32_le(row, 32),
            name_len: read_u32_le(row, 36),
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
        let Some(row) = i
            .checked_mul(TLS_VAR_ROW_LEN)
            .and_then(|base| self.tls_vars.get(base..base + TLS_VAR_ROW_LEN))
        else {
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
            template_static_index: read_u32_le(row, 32),
            index_word_off: read_u32_le(row, 36),
            var_index: read_u32_le(row, 40),
        }
    }

    pub const fn fix_count(&self) -> usize {
        self.fixes.len() / FIX_ROW_LEN
    }

    pub fn fix_entry(&self, i: usize) -> Result<FixEntry, BzbiError> {
        let row = i
            .checked_mul(FIX_ROW_LEN)
            .and_then(|base| self.fixes.get(base..base + FIX_ROW_LEN))
            .ok_or(BzbiError::BadSection { what: "fix entry index out of range" })?;
        let slab =
            Slab::from_byte(row[8]).ok_or(BzbiError::BadSection { what: "invalid fix slab" })?;
        let kind =
            FixKind::from_byte(row[9]).ok_or(BzbiError::BadSection { what: "invalid fix kind" })?;
        Ok(FixEntry { offset: read_u32_le(row, 0), index: read_u32_le(row, 4), slab, kind })
    }

    pub const fn unwind_count(&self) -> usize {
        self.unwind_spans.len() / UNWIND_ROW_LEN
    }

    pub fn unwind_span(&self, i: usize) -> UnwindSpanEntry {
        let Some(row) = i
            .checked_mul(UNWIND_ROW_LEN)
            .and_then(|base| self.unwind_spans.get(base..base + UNWIND_ROW_LEN))
        else {
            return UnwindSpanEntry {
                code_lo_off: 0,
                code_hi_off: 0,
                eh_at_off: 0,
                eh_len: 0,
                slot: NONE_U32,
            };
        };
        UnwindSpanEntry {
            code_lo_off: read_u32_le(row, 0),
            code_hi_off: read_u32_le(row, 4),
            eh_at_off: read_u32_le(row, 8),
            eh_len: read_u32_le(row, 12),
            slot: read_u32_le(row, 16),
        }
    }
}

/// Pure sans-IO rebase helper: copies `area_bytes` and `data_bytes` into `area_buf` and `data_buf`
/// and applies all [`FixEntry`] words for the given `(code_base, data_base, outside_addrs)`.
pub fn rebase_buffers(
    view: &BzbiView<'_>,
    code_base: u64,
    data_base: u64,
    outside_addrs: &[u64],
    area_buf: &mut [u8],
    data_buf: &mut [u8],
) -> Result<(), BzbiError> {
    if area_buf.len() < view.area_bytes().len() || data_buf.len() < view.data_bytes().len() {
        return Err(BzbiError::BadSection { what: "rebase buffer shorter than image slab" });
    }
    if outside_addrs.len() != view.outside_count() {
        return Err(BzbiError::BadSection { what: "outside_addrs length mismatch" });
    }
    area_buf
        .get_mut(..view.area_bytes().len())
        .ok_or(BzbiError::BadSection { what: "rebase buffer shorter than image slab" })?
        .copy_from_slice(view.area_bytes());
    data_buf
        .get_mut(..view.data_bytes().len())
        .ok_or(BzbiError::BadSection { what: "rebase buffer shorter than image slab" })?
        .copy_from_slice(view.data_bytes());
    for i in 0..view.fix_count() {
        let fix = view.fix_entry(i)?;
        let delta = match fix.kind {
            FixKind::CodeBase => code_base,
            FixKind::DataBase => data_base,
            FixKind::Outside => {
                let idx = usize::try_from(fix.index)
                    .map_err(|_| BzbiError::Overflow { what: "outside fix idx" })?;
                *outside_addrs
                    .get(idx)
                    .ok_or(BzbiError::BadSection { what: "outside fix index out of range" })?
            }
        };
        let off = usize::try_from(fix.offset)
            .map_err(|_| BzbiError::Overflow { what: "fix off" })?;
        let target_buf: &mut [u8] = match fix.slab {
            Slab::Area => area_buf,
            Slab::Data => data_buf,
        };
        let Some(slot) = target_buf.get_mut(off..off + 8) else {
            return Err(BzbiError::BadSection { what: "fix offset past target buffer" });
        };
        let mut raw = [0u8; 8];
        raw.copy_from_slice(slot);
        let updated = u64::from_le_bytes(raw).wrapping_add(delta).to_le_bytes();
        slot.copy_from_slice(&updated);
    }
    Ok(())
}
