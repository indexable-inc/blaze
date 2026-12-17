//! Startup `CodeRecord` GOT-Overlay (`BZOV01`) codec, strict `abi_hash` verifier, and sans-IO
//! runtime relocation + GOT-swap planner.
//!
//! A `BZOV01` overlay carries a compact, BLAKE3-checksummed set of replacement `bzcode10`
//! [`RecordView`]s keyed by `(symbol, expected_abi_hash)`. At process startup (when
//! `BLAZE_OVERLAY` is set, or via `blaze patch`), the runtime pairs the overlay with the
//! executable's `BLZSLT01` [`SlotTable`], verifies every `expected_abi_hash` before touching
//! memory, relocates the replacement code (synthesizing 16-byte 64-bit veneers for any
//! out-of-range calls into the baseline binary), and atomically swaps the 8-byte GOT slots.
//!
//! Pure `#![no_std]` sans-IO core (Rule 14).

use core::fmt;

use blaze_code::record::{OWN_CODE, OWN_RELRO, Space, Symbol, Target};
use blaze_ids::Hasher;
use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_tier::record::{FormError, RecordView, RelocKind, read as read_record};

use crate::error::ExportError;
use crate::input::Platform;
use crate::layout::{
    PlacedVeneer, RelocationSites, SlotTable, compute_record_abi_hash, emit_function, fill_traps,
    hash_record_relro, hash_record_unwind,
};
use crate::par::usize_to_u64;

/// Canonical 6-byte magic header for startup `CodeRecord` GOT-overlay files (`BZOV01`).
pub const OVERLAY_MAGIC: &[u8; 6] = b"BZOV01";
/// Wire format version for `BZOV01` overlay files.
pub const OVERLAY_VERSION: u16 = 1;
const OVERLAY_CHECKSUM_DOMAIN: &str = "blaze-export overlay bzov01";
const OVERLAY_HEADER_LEN: usize = 48;
const OVERLAY_ENTRY_HEADER_LEN: usize = 72;
const OVERLAY_CHECKSUM_LEN: usize = 32;
/// Fixed size in bytes of one 64-bit absolute branch veneer inside an overlay slab.
const OVERLAY_VENEER_LEN: u64 = 16;

/// AArch64 `ldr x16, #8`: loads the 64-bit absolute address immediately after `br x16`.
const A64_LDR_X16_LITERAL_8: u32 = 0x5800_0050;
/// AArch64 `br x16`.
const A64_BR_X16: u32 = 0xD61F_0200;

/// Why encoding or decoding a `BZOV01` overlay failed (Rule 3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OverlayCodecError {
    Allocation { what: &'static str, cause: blaze_own::AllocFailure },
    Integer { what: &'static str, cause: core::num::TryFromIntError },
    Truncated { need: usize, have: usize },
    TrailingBytes { extra: usize },
    BadMagic,
    ChecksumMismatch,
    UnsupportedVersion { version: u16 },
    InvalidPlatform { value: u32 },
    InvalidFlags { value: u32 },
    InvalidReserved { value: u32 },
    UnsortedOrDuplicate { symbol: Symbol },
    InvalidAlign { symbol: Symbol, align: u32 },
    InvalidRecord { symbol: Symbol, error: FormError },
    ArchMismatch { symbol: Symbol },
    TooLarge { what: &'static str },
}

impl fmt::Display for OverlayCodecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            OverlayCodecError::Truncated { need, have } => {
                write!(f, "BZOV01 overlay truncated: need {need} bytes, have {have}")
            }
            OverlayCodecError::TrailingBytes { extra } => {
                write!(f, "BZOV01 overlay has {extra} unexpected trailing bytes")
            }
            OverlayCodecError::BadMagic => write!(f, "BZOV01 overlay has invalid magic header"),
            OverlayCodecError::ChecksumMismatch => {
                write!(f, "BZOV01 overlay BLAKE3 integrity checksum mismatch")
            }
            OverlayCodecError::UnsupportedVersion { version } => {
                write!(f, "BZOV01 overlay version {version} is not supported")
            }
            OverlayCodecError::InvalidPlatform { value } => {
                write!(f, "BZOV01 overlay has invalid platform tag {value}")
            }
            OverlayCodecError::InvalidFlags { value } => {
                write!(f, "BZOV01 overlay has unknown flags ({value:#x})")
            }
            OverlayCodecError::InvalidReserved { value } => {
                write!(f, "BZOV01 overlay has non-zero reserved header field ({value:#x})")
            }
            OverlayCodecError::UnsortedOrDuplicate { symbol } => {
                write!(f, "BZOV01 overlay entries are unsorted or duplicate symbol {symbol}")
            }
            OverlayCodecError::InvalidAlign { symbol, align } => {
                write!(f, "BZOV01 overlay entry {symbol} has invalid code alignment {align}")
            }
            OverlayCodecError::InvalidRecord { symbol, error } => {
                write!(f, "BZOV01 overlay entry {symbol} carries invalid bzcode10 record: {error}")
            }
            OverlayCodecError::ArchMismatch { symbol } => {
                write!(f, "BZOV01 overlay entry {symbol} ISA does not match overlay platform")
            }
            OverlayCodecError::Integer { what, cause } => write!(f, "BZOV01 overlay {what}: {cause}"),
            OverlayCodecError::Allocation { what, cause } => write!(f, "BZOV01 overlay {what}: {cause}"),
            OverlayCodecError::TooLarge { what } => {
                write!(f, "BZOV01 overlay {what} exceeds representable size")
            }
        }
    }
}

impl core::error::Error for OverlayCodecError {}

/// Why planning or verifying a `BZOV01` overlay against a baseline [`SlotTable`] failed (Rule 3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OverlayApplyError {
    Allocation { what: &'static str, cause: blaze_own::AllocFailure },
    Integer { what: &'static str, cause: core::num::TryFromIntError },
    PlatformMismatch { overlay: Platform, baseline: Platform },
    BinaryUuidMismatch { overlay: [u8; 16], baseline: [u8; 16] },
    BaselineNotPatchable,
    SymbolNotInBaseline { symbol: Symbol },
    MissingGotSlot { symbol: Symbol },
    FoldedSlotShared { symbol: Symbol },
    AbiHashMismatch { symbol: Symbol, expected: [u8; 32], actual: [u8; 32] },
    UnresolvedPosition { symbol: Symbol },
    RelroNotSupported { symbol: Symbol },
    UnwindChanged { symbol: Symbol },
    TargetNotInBaseline { from: Symbol, target: Target },
    ImportNotInBaseline { from: Symbol, symbol: Symbol },
    TlsNotInBaseline { from: Symbol, symbol: Symbol },
    RelocationOutOfReach {
        symbol: Symbol,
        at: u64,
        what: &'static str,
        cause: Option<core::num::TryFromIntError>,
    },
    RelocationFailed { symbol: Symbol, error: ExportError },
    AddressOverflow { what: &'static str },
}

impl fmt::Display for OverlayApplyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            OverlayApplyError::PlatformMismatch { overlay, baseline } => {
                write!(f, "BZOV01 overlay platform {overlay:?} does not match baseline {baseline:?}")
            }
            OverlayApplyError::BinaryUuidMismatch { .. } => {
                write!(f, "BZOV01 overlay base binary UUID does not match running executable")
            }
            OverlayApplyError::BaselineNotPatchable => {
                write!(
                    f,
                    "baseline executable was built without incremental GOT slots (rebuild with `--incremental-link` or non-release AOT)"
                )
            }
            OverlayApplyError::SymbolNotInBaseline { symbol } => {
                write!(f, "BZOV01 overlay symbol {symbol} is absent from baseline SlotTable")
            }
            OverlayApplyError::MissingGotSlot { symbol } => {
                write!(f, "BZOV01 overlay symbol {symbol} has no GOT slot in baseline SlotTable")
            }
            OverlayApplyError::FoldedSlotShared { symbol } => {
                write!(f, "BZOV01 overlay symbol {symbol} shares a folded physical slot with another symbol")
            }
            OverlayApplyError::AbiHashMismatch { symbol, expected, actual } => {
                let mut exp_hex = [0u8; 16];
                let mut act_hex = [0u8; 16];
                let exp_short = <&[u8; 8]>::try_from(expected.get(..8).ok_or(fmt::Error)?)
                    .map_err(|_| fmt::Error)?;
                let act_short = <&[u8; 8]>::try_from(actual.get(..8).ok_or(fmt::Error)?)
                    .map_err(|_| fmt::Error)?;
                let exp_s = blaze_hex::encode_array_str::<8, 16>(exp_short, &mut exp_hex);
                let act_s = blaze_hex::encode_array_str::<8, 16>(act_short, &mut act_hex);
                write!(
                    f,
                    "BZOV01 ABI hash mismatch for symbol {symbol}: overlay expects {exp_s}.., baseline binary has {act_s}.."
                )
            }
            OverlayApplyError::UnresolvedPosition { symbol } => {
                write!(f, "BZOV01 overlay symbol {symbol} carries unresolved item-relative positions")
            }
            OverlayApplyError::RelroNotSupported { symbol } => {
                write!(f, "BZOV01 overlay symbol {symbol} carries relro bytes or relro relocations")
            }
            OverlayApplyError::UnwindChanged { symbol } => {
                write!(f, "BZOV01 overlay symbol {symbol} changed unwind metadata relative to baseline")
            }
            OverlayApplyError::TargetNotInBaseline { from, target } => {
                write!(
                    f,
                    "BZOV01 overlay symbol {from} references {:?} {} absent from baseline image",
                    target.space, target.symbol
                )
            }
            OverlayApplyError::ImportNotInBaseline { from, symbol } => {
                write!(
                    f,
                    "BZOV01 overlay symbol {from} references external import {symbol} absent from baseline GOT"
                )
            }
            OverlayApplyError::TlsNotInBaseline { from, symbol } => {
                write!(
                    f,
                    "BZOV01 overlay symbol {from} references TLS variable {symbol} absent from baseline"
                )
            }
            OverlayApplyError::RelocationOutOfReach { symbol, at, what, cause } => {
                write!(f, "BZOV01 overlay symbol {symbol} relocation out of reach ({what}) at {at:#x}")?;
                if let Some(cause) = cause {
                    write!(f, ": {cause}")?;
                }
                Ok(())
            }
            OverlayApplyError::RelocationFailed { symbol, error } => {
                write!(f, "BZOV01 overlay symbol {symbol} relocation failed: {error}")
            }
            OverlayApplyError::Integer { what, cause } => write!(f, "BZOV01 overlay {what}: {cause}"),
            OverlayApplyError::Allocation { what, cause } => write!(f, "BZOV01 overlay {what}: {cause}"),
            OverlayApplyError::AddressOverflow { what } => {
                write!(f, "BZOV01 overlay address arithmetic overflowed ({what})")
            }
        }
    }
}

impl core::error::Error for OverlayApplyError {}

/// One replacement `CodeRecord` input passed to [`encode_overlay`].
#[derive(Clone, Copy)]
pub struct OverlayEntryIn<'r> {
    pub symbol: Symbol,
    pub expected_abi_hash: [u8; 32],
    pub record: RecordView<'r>,
}

impl<'r> OverlayEntryIn<'r> {
    /// Builds an [`OverlayEntryIn`] with `expected_abi_hash` computed via [`compute_record_abi_hash`].
    pub fn from_record(symbol: Symbol, record: RecordView<'r>) -> Self {
        Self {
            symbol,
            expected_abi_hash: compute_record_abi_hash(symbol, record, None),
            record,
        }
    }
}

/// Zero-copy decoded view of one entry inside an [`OverlayManifest`].
#[derive(Clone, Copy)]
pub struct OverlayEntryRef<'b> {
    pub symbol: Symbol,
    pub expected_abi_hash: [u8; 32],
    pub code_align: u32,
    pub record: RecordView<'b>,
}

#[blaze::linear]
struct ManifestEntries<'b> {
    entries: CapVec<OverlayEntryRef<'b>>,
}

type ManifestEntriesGuard<'a, 'b> =
    LinearGuard<(ManifestEntries<'b>, Alloc<'a>), fn((ManifestEntries<'b>, Alloc<'a>))>;

impl<'b> ManifestEntries<'b> {
    fn guarded<'a>(cap: usize, alloc: Alloc<'a>) -> Result<ManifestEntriesGuard<'a, 'b>, OverlayCodecError> {
        let state = Self { entries: CapVec::new() };
        let release: fn((Self, Alloc<'a>)) = Self::release;
        let mut guard = LinearGuard::new((state, alloc), release);
        with alloc = alloc {
            guard.0.entries.try_reserve_exact(cap)
                .map_err(|cause| OverlayCodecError::Allocation { what: "entries", cause })?;
        }
        Ok(guard)
    }

    fn release(#[blaze::consumes] owned: (Self, Alloc<'_>)) {
        let (state, alloc) = owned;
        with alloc = alloc {
            state.entries.free();
        }
    }
}

/// Verified, decoded `BZOV01` startup GOT-overlay manifest borrowing record payloads from the
/// raw overlay bytes.
pub struct OverlayManifest<'a, 'b> {
    pub platform: Platform,
    pub base_binary_uuid: [u8; 16],
    pub base_generation: u64,
    entries: ManifestEntriesGuard<'a, 'b>,
}

impl<'a, 'b> OverlayManifest<'a, 'b> {
    /// Decodes and validates a canonical `BZOV01` binary buffer, verifying magic, BLAKE3
    /// checksum, version, header fields, strict ascending symbol order, and every `bzcode10`
    /// record payload.
    pub fn decode(bytes: &'b [u8], alloc: Alloc<'a>) -> Result<Self, OverlayCodecError> {
        let min_len = OVERLAY_HEADER_LEN
            .checked_add(OVERLAY_CHECKSUM_LEN)
            .ok_or(OverlayCodecError::TooLarge { what: "minimum overlay length" })?;
        if bytes.len() < OVERLAY_MAGIC.len() {
            return Err(OverlayCodecError::Truncated { need: min_len, have: bytes.len() });
        }
        if bytes.get(..OVERLAY_MAGIC.len()) != Some(OVERLAY_MAGIC.as_slice()) {
            return Err(OverlayCodecError::BadMagic);
        }
        if bytes.len() < min_len {
            return Err(OverlayCodecError::Truncated { need: min_len, have: bytes.len() });
        }
        let payload_len = bytes.len().saturating_sub(OVERLAY_CHECKSUM_LEN);
        let Some(payload) = bytes.get(..payload_len) else {
            return Err(OverlayCodecError::Truncated { need: min_len, have: bytes.len() });
        };
        let Some(stored_checksum) = bytes.get(payload_len..) else {
            return Err(OverlayCodecError::Truncated { need: min_len, have: bytes.len() });
        };
        let expected_checksum = Hasher::new(OVERLAY_CHECKSUM_DOMAIN).update(payload).finish().0;
        if stored_checksum != expected_checksum.as_slice() {
            return Err(OverlayCodecError::ChecksumMismatch);
        }

        let mut r = Reader::new(payload);
        let _magic = r.take(OVERLAY_MAGIC.len())?;
        let version = r.u16()?;
        if version != OVERLAY_VERSION {
            return Err(OverlayCodecError::UnsupportedVersion { version });
        }
        let platform = match r.u32()? {
            0 => Platform::MacosArm64,
            1 => Platform::LinuxArm64,
            2 => Platform::LinuxX86_64,
            3 => Platform::WindowsX86_64,
            4 => Platform::WindowsArm64,
            value => return Err(OverlayCodecError::InvalidPlatform { value }),
        };
        let flags = r.u32()?;
        if flags != 0 {
            return Err(OverlayCodecError::InvalidFlags { value: flags });
        }
        let base_binary_uuid = r.fixed::<16>()?;
        let base_generation = r.u64()?;
        let entry_count = usize::try_from(r.u32()?)
            .map_err(|cause| OverlayCodecError::Integer { what: "entry count", cause })?;
        let reserved = r.u32()?;
        if reserved != 0 {
            return Err(OverlayCodecError::InvalidReserved { value: reserved });
        }

        let min_entries_bytes = entry_count
            .checked_mul(OVERLAY_ENTRY_HEADER_LEN)
            .ok_or(OverlayCodecError::TooLarge { what: "entries header size" })?;
        if r.remaining() < min_entries_bytes {
            let need = OVERLAY_HEADER_LEN
                .saturating_add(min_entries_bytes)
                .saturating_add(OVERLAY_CHECKSUM_LEN);
            return Err(OverlayCodecError::Truncated { need, have: bytes.len() });
        }

        let mut entries = ManifestEntries::guarded(entry_count, alloc)?;
        let mut prev_sym: Option<Symbol> = None;
        let min_align = if platform.is_x86_64() { 1u32 } else { 4u32 };
        for _ in 0..entry_count {
            let symbol = Symbol(r.fixed::<32>()?);
            if prev_sym.map_or(false, |prev| symbol <= prev) {
                return Err(OverlayCodecError::UnsortedOrDuplicate { symbol });
            }
            prev_sym = Some(symbol);
            let expected_abi_hash = r.fixed::<32>()?;
            let code_align = r.u32()?;
            if !code_align.is_power_of_two() || code_align < min_align || code_align > 4096 {
                return Err(OverlayCodecError::InvalidAlign { symbol, align: code_align });
            }
            let record_len = usize::try_from(r.u32()?)
                .map_err(|cause| OverlayCodecError::Integer { what: "record length", cause })?;
            let record_bytes = r.take(record_len)?;
            let record = read_record(record_bytes)
                .map_err(|error| OverlayCodecError::InvalidRecord { symbol, error })?;
            if record.is_x86_64() != platform.is_x86_64() {
                return Err(OverlayCodecError::ArchMismatch { symbol });
            }
            if code_align.trailing_zeros() < u32::from(record.code_align()) {
                return Err(OverlayCodecError::InvalidAlign { symbol, align: code_align });
            }
            with alloc = alloc {
                entries.0.entries.push(OverlayEntryRef {
                    symbol,
                    expected_abi_hash,
                    code_align,
                    record,
                });
            }
        }
        if r.remaining() != 0 {
            return Err(OverlayCodecError::TrailingBytes { extra: r.remaining() });
        }
        Ok(Self { platform, base_binary_uuid, base_generation, entries })
    }

    /// All decoded overlay entries, guaranteed strictly sorted ascending by [`Symbol`].
    pub fn entries(&self) -> &[OverlayEntryRef<'b>] {
        self.entries.0.entries.as_slice()
    }

    /// O(log N) lookup of an entry by [`Symbol`].
    pub fn entry_of(&self, symbol: Symbol) -> Option<&OverlayEntryRef<'b>> {
        let idx = self.entries.0.entries.binary_search_by_key(&symbol, |e| e.symbol).ok()?;
        self.entries.0.entries.get(idx)
    }
}

/// Encodes `entries` into a canonical, deterministic, BLAKE3-checksummed `BZOV01` binary buffer.
///
/// Entries are sorted ascending by [`Symbol`] and duplicate symbols are refused.
pub fn encode_overlay(
    platform: Platform,
    base_binary_uuid: [u8; 16],
    base_generation: u64,
    entries: &[OverlayEntryIn<'_>],
) -> Result<CapVec<u8>, OverlayCodecError> using alloc: Alloc<'_> {
    let entry_count = u32::try_from(entries.len())
        .map_err(|cause| OverlayCodecError::Integer { what: "entry count", cause })?;
    let rows = CapVec::try_from_slice(entries)
        .map_err(|cause| OverlayCodecError::Allocation { what: "entry table", cause })?;
    let mut sorted = LinearGuard::new(rows, move |v| v.drop_with(alloc));
    sorted.sort_unstable_by_key(|e| e.symbol);
    for (left, right) in sorted.iter().zip(sorted.iter().skip(1)) {
        if left.symbol == right.symbol {
            return Err(OverlayCodecError::UnsortedOrDuplicate { symbol: left.symbol });
        }
    }
    let min_align = if platform.is_x86_64() { 1u32 } else { 4u32 };

    let mut total = OVERLAY_HEADER_LEN
        .checked_add(OVERLAY_CHECKSUM_LEN)
        .ok_or(OverlayCodecError::TooLarge { what: "overlay byte length" })?;
    for entry in sorted.iter() {
        if entry.record.is_x86_64() != platform.is_x86_64() {
            return Err(OverlayCodecError::ArchMismatch { symbol: entry.symbol });
        }
        let rec_len = entry.record.bytes().len();
        let _ = u32::try_from(rec_len)
            .map_err(|cause| OverlayCodecError::Integer { what: "record byte length", cause })?;
        total = total
            .checked_add(OVERLAY_ENTRY_HEADER_LEN)
            .and_then(|n| n.checked_add(rec_len))
            .ok_or(OverlayCodecError::TooLarge { what: "overlay byte length" })?;
    }

    let mut out = LinearGuard::new(CapVec::try_with_capacity(total)
        .map_err(|cause| OverlayCodecError::Allocation { what: "encoded bytes", cause })?, move |v| v.drop_with(alloc));
    let platform_tag: u32 = match platform {
        Platform::MacosArm64 => 0,
        Platform::LinuxArm64 => 1,
        Platform::LinuxX86_64 => 2,
        Platform::WindowsX86_64 => 3,
        Platform::WindowsArm64 => 4,
    };
    out.extend_from_slice(OVERLAY_MAGIC);
    out.extend_from_slice(&OVERLAY_VERSION.to_le_bytes());
    out.extend_from_slice(&platform_tag.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes()); // flags
    out.extend_from_slice(&base_binary_uuid);
    out.extend_from_slice(&base_generation.to_le_bytes());
    out.extend_from_slice(&entry_count.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes()); // reserved

    for entry in sorted.iter() {
        let align = 1u32
            .checked_shl(u32::from(entry.record.code_align()))
            .filter(|&a| a <= 4096)
            .ok_or(OverlayCodecError::TooLarge { what: "record alignment" })?
            .max(min_align);
        let rec_bytes = entry.record.bytes();
        let rec_len = u32::try_from(rec_bytes.len())
            .map_err(|cause| OverlayCodecError::Integer { what: "record byte length", cause })?;
        out.extend_from_slice(&entry.symbol.0);
        out.extend_from_slice(&entry.expected_abi_hash);
        out.extend_from_slice(&align.to_le_bytes());
        out.extend_from_slice(&rec_len.to_le_bytes());
        out.extend_from_slice(rec_bytes);
    }

    let checksum = Hasher::new(OVERLAY_CHECKSUM_DOMAIN).update(out.as_slice()).finish().0;
    out.extend_from_slice(&checksum);
    Ok(LinearGuard::dismiss(out))
}

/// Required executable slab capacity computed before mapping W^X memory.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct OverlaySlabMeasure {
    /// Bytes needed for all aligned overlay function bodies.
    pub code_len: usize,
    /// Upper bound on 16-byte 64-bit veneers that may be emitted after the code bodies.
    pub max_veneers: usize,
    /// Total upper-bound executable slab size in bytes (`>= code_len + max_veneers * 16`).
    pub slab_len: usize,
    /// Number of functions in the overlay.
    pub entry_count: usize,
}

/// One atomic 8-byte GOT pointer swap to perform at process startup after mapping and flushing
/// the W^X overlay slab.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct GotSwap {
    pub symbol: Symbol,
    /// Runtime virtual address of the baseline binary's 8-byte GOT slot.
    pub got_vm_addr: u64,
    /// Expected current 8-byte pointer inside `got_vm_addr` before swapping (`image_base + slot.at`).
    pub expected_old_addr: u64,
    /// Runtime virtual address of the relocated replacement function inside the overlay slab.
    pub new_exec_addr: u64,
    /// Runtime virtual address of the function's canonical home (`image_base + slot.home_at`).
    pub home_vm_addr: u64,
    /// `true` iff `home_vm_addr` already holds a GOT trampoline stub (`slot.at != slot.home_at`).
    pub has_live_got_stub: bool,
}

#[blaze::linear]
struct OverlayPlanBuffers {
    code_bytes: CapVec<u8>,
    got_swaps: CapVec<GotSwap>,
}

type OverlayPlanBuffersGuard<'a> =
    LinearGuard<(OverlayPlanBuffers, Alloc<'a>), fn((OverlayPlanBuffers, Alloc<'a>))>;

impl OverlayPlanBuffers {
    fn guarded<'a>(code_cap: usize, swaps_cap: usize, alloc: Alloc<'a>) -> Result<OverlayPlanBuffersGuard<'a>, OverlayApplyError> {
        let state = Self { code_bytes: CapVec::new(), got_swaps: CapVec::new() };
        let release: fn((Self, Alloc<'a>)) = Self::release;
        let mut guard = LinearGuard::new((state, alloc), release);
        with alloc = alloc {
            guard.0.code_bytes.try_reserve_exact(code_cap)
                .map_err(|cause| OverlayApplyError::Allocation { what: "slab", cause })?;
            guard.0.got_swaps.try_reserve_exact(swaps_cap)
                .map_err(|cause| OverlayApplyError::Allocation { what: "GOT swaps", cause })?;
        }
        Ok(guard)
    }

    fn release(#[blaze::consumes] owned: (Self, Alloc<'_>)) {
        let (state, alloc) = owned;
        with alloc = alloc {
            state.code_bytes.free();
            state.got_swaps.free();
        }
    }
}

/// Relocated machine-code slab + verified atomic GOT swap plan produced by
/// [`plan_overlay_application`].
pub struct OverlayPlan<'a> {
    pub slab_len: usize,
    pub veneer_count: usize,
    buffers: OverlayPlanBuffersGuard<'a>,
}

impl<'a> OverlayPlan<'a> {
    /// Relocated machine code + 64-bit veneers ready to copy into the W^X slab at `overlay_exec_base`.
    pub fn code_bytes(&self) -> &[u8] {
        self.buffers.0.code_bytes.as_slice()
    }

    /// Atomic 8-byte GOT swaps sorted ascending by [`Symbol`].
    pub fn got_swaps(&self) -> &[GotSwap] {
        self.buffers.0.got_swaps.as_slice()
    }
}

/// Verifies that the running executable's on-disk header (`LC_UUID` on Mach-O, GNU build ID on
/// ELF) matches `slots.binary_uuid()` before trusting `slots`'s GOT virtual offsets at startup.
pub fn executable_matches_slots_identity(exe_bytes: &[u8], slots: &SlotTable<'_>) -> bool {
    let expected = slots.binary_uuid();
    match slots.platform() {
        Platform::MacosArm64 => crate::export::read_macho_uuid(exe_bytes) == Some(expected),
        Platform::LinuxArm64 | Platform::LinuxX86_64 => {
            crate::elf::matches_patch_image(
                exe_bytes,
                crate::elf::ElfArch::of_platform(slots.platform()),
                expected,
            )
        }
        Platform::WindowsX86_64 | Platform::WindowsArm64 => false,
    }
}

/// Validates EVERY `BZOV01` entry against `slots` (platform, binary UUID, incremental GOT presence,
/// strict `abi_hash`, unwind/relro invariants, and relocation target presence) and measures the
/// exact W^X executable slab capacity needed.
pub fn measure_overlay_slab(
    manifest: &OverlayManifest<'_, '_>,
    slots: &SlotTable<'_>,
) -> Result<OverlaySlabMeasure, OverlayApplyError> {
    if manifest.platform != slots.platform() {
        return Err(OverlayApplyError::PlatformMismatch {
            overlay: manifest.platform,
            baseline: slots.platform(),
        });
    }
    if manifest.base_binary_uuid != slots.binary_uuid() {
        return Err(OverlayApplyError::BinaryUuidMismatch {
            overlay: manifest.base_binary_uuid,
            baseline: slots.binary_uuid(),
        });
    }
    if manifest.base_generation != slots.generation() || slots.commit_state() != crate::layout::PatchCommitState::Clean
        || !slots.is_incremental_padded() || slots.fn_got_at() == 0
    {
        return Err(OverlayApplyError::BaselineNotPatchable);
    }

    let view = slots.view();
    let mut cursor: u64 = 0;
    let mut max_veneers: usize = 0;

    for entry in manifest.entries() {
        // The manifest's platform is public. Recheck even leaf records that
        // have no relocation to expose an ISA mismatch. Empty bodies would
        // alias the next function or veneer.
        let symbol = entry.symbol;
        if entry.record.is_x86_64() != manifest.platform.is_x86_64() {
            return Err(OverlayApplyError::RelocationFailed { symbol, error: ExportError::UnsupportedPlatform });
        }
        let need = if manifest.platform.is_x86_64() { 1 } else { 4 };
        let have = usize_to_u64(entry.record.code().len());
        if have < need {
            return Err(OverlayApplyError::RelocationFailed {
                symbol,
                error: ExportError::Record { symbol, error: FormError::Length { need, have } },
            });
        }
        let idx = slots
            .slot_index(entry.symbol)
            .ok_or(OverlayApplyError::SymbolNotInBaseline { symbol: entry.symbol })?;
        let old = slots.slots().get(idx)
            .ok_or(OverlayApplyError::SymbolNotInBaseline { symbol })?;
        let meta = slots.slot_meta(idx);

        if old.got_at == 0 {
            return Err(OverlayApplyError::MissingGotSlot { symbol: entry.symbol });
        }
        if entry.expected_abi_hash != old.abi_hash {
            return Err(OverlayApplyError::AbiHashMismatch {
                symbol: entry.symbol,
                expected: entry.expected_abi_hash,
                actual: old.abi_hash,
            });
        }
        if old.shared_slot {
            return Err(OverlayApplyError::FoldedSlotShared { symbol: entry.symbol });
        }
        if entry.record.position_slots() != 0 {
            return Err(OverlayApplyError::UnresolvedPosition { symbol: entry.symbol });
        }
        if !entry.record.relro().is_empty()
            || entry.record.words() != 0
            || meta.map_or(false, |m| m.relro_digest != hash_record_relro(entry.record))
        {
            return Err(OverlayApplyError::RelroNotSupported { symbol: entry.symbol });
        }
        // Relocated overlay code executes outside the baseline binary's registered `.eh_frame` /
        // `__unwind_info` PC range; match `patch.rs`'s overflow rule and refuse unwind-bearing
        // functions until dynamic FDE registration is wired.
        if entry.record.unwind_frame().is_some()
            || entry.record.unwind_rows() != 0
            || meta.map_or(false, |m| m.has_unwind || m.has_lsda || hash_record_unwind(entry.record) != m.unwind_digest)
        {
            return Err(OverlayApplyError::UnwindChanged { symbol: entry.symbol });
        }

        // Validate every relocation target exists in the baseline image or overlay.
        for k in 0..entry.record.relocs() {
            let reloc = entry.record.reloc(k);
            if reloc.in_relro || reloc.kind == RelocKind::Abs64 || reloc.target == OWN_RELRO {
                return Err(OverlayApplyError::RelroNotSupported { symbol: entry.symbol });
            }
            if reloc.target == OWN_CODE {
                continue;
            }
            let target_index = usize::try_from(reloc.target)
                .map_err(|cause| OverlayApplyError::Integer { what: "overlay target index", cause })?;
            if target_index >= entry.record.targets() {
                return Err(OverlayApplyError::AddressOverflow { what: "overlay target index" });
            }
            let target = entry.record.target(target_index);
            match target.space {
                Space::Func => {
                    if manifest.entry_of(target.symbol).is_none() && view.slot_of(target.symbol).is_none() {
                        return Err(OverlayApplyError::TargetNotInBaseline { from: entry.symbol, target });
                    }
                    if matches!(reloc.kind, RelocKind::Branch26 | RelocKind::Pc32) {
                        max_veneers = max_veneers
                            .checked_add(1)
                            .ok_or(OverlayApplyError::AddressOverflow { what: "veneer count" })?;
                    }
                }
                Space::Outside | Space::WeakOutside => {
                    if view.got_of(target.symbol).map_or(true, |(_, weak)| weak && target.space == Space::Outside) {
                        return Err(OverlayApplyError::ImportNotInBaseline {
                            from: entry.symbol,
                            symbol: target.symbol,
                        });
                    }
                    if matches!(reloc.kind, RelocKind::Branch26 | RelocKind::Pc32) {
                        if view.stub_at(target.symbol).is_none() {
                            return Err(OverlayApplyError::ImportNotInBaseline {
                                from: entry.symbol,
                                symbol: target.symbol,
                            });
                        }
                        max_veneers = max_veneers
                            .checked_add(1)
                            .ok_or(OverlayApplyError::AddressOverflow { what: "veneer count" })?;
                    }
                }
                Space::Static | Space::Vtable => {
                    if view.data_home(target).is_none() {
                        return Err(OverlayApplyError::TargetNotInBaseline { from: entry.symbol, target });
                    }
                }
                Space::Tls => {
                    if view.tls_index_word_of(target.symbol).is_none() {
                        return Err(OverlayApplyError::TlsNotInBaseline {
                            from: entry.symbol,
                            symbol: target.symbol,
                        });
                    }
                }
            }
        }

        let align = u64::from(entry.code_align).max(16);
        cursor = crate::error::aligned(cursor, align)
            .ok_or(OverlayApplyError::AddressOverflow { what: "overlay alignment" })?;
        cursor = cursor
            .checked_add(usize_to_u64(entry.record.code().len()))
            .ok_or(OverlayApplyError::AddressOverflow { what: "overlay code slab" })?;
    }

    let code_end = crate::error::aligned(cursor, 16)
        .ok_or(OverlayApplyError::AddressOverflow { what: "overlay code end" })?;
    let veneer_bytes = usize_to_u64(max_veneers)
        .checked_mul(OVERLAY_VENEER_LEN)
        .ok_or(OverlayApplyError::AddressOverflow { what: "overlay veneer bytes" })?;
    let total_u64 = code_end
        .checked_add(veneer_bytes)
        .ok_or(OverlayApplyError::AddressOverflow { what: "overlay slab bytes" })?;
    let code_len = usize::try_from(code_end)
        .map_err(|cause| OverlayApplyError::Integer { what: "overlay code slab", cause })?;
    let slab_len = usize::try_from(total_u64)
        .map_err(|cause| OverlayApplyError::Integer { what: "overlay slab bytes", cause })?;

    Ok(OverlaySlabMeasure {
        code_len,
        max_veneers,
        slab_len,
        entry_count: manifest.entries().len(),
    })
}

/// Relocates all replacement `CodeRecord`s in `manifest` for execution at `overlay_exec_base`
/// against a running baseline executable loaded at `image_base_addr` (`image_base_vaddr + slide`),
/// synthesizing 16-byte 64-bit veneers for any out-of-range branch targets and returning the exact
/// atomic GOT swaps.
pub fn plan_overlay_application<'a>(
    manifest: &OverlayManifest<'_, '_>,
    slots: &SlotTable<'_>,
    image_base_addr: u64,
    overlay_exec_base: u64,
    alloc: Alloc<'a>,
) -> Result<OverlayPlan<'a>, OverlayApplyError> {
    with alloc = alloc { plan_overlay(manifest, slots, image_base_addr, overlay_exec_base) }
}

fn plan_overlay<'a>(
    manifest: &OverlayManifest<'_, '_>,
    slots: &SlotTable<'_>,
    image_base_addr: u64,
    overlay_exec_base: u64,
) -> Result<OverlayPlan<'a>, OverlayApplyError> using alloc: Alloc<'a> {
    let measure = measure_overlay_slab(manifest, slots)?;
    let x86 = manifest.platform.is_x86_64();
    let entries = manifest.entries();
    let view = slots.view();

    // Pass 1: assign deterministic offsets for each overlay entry inside the slab.
    // SlotTable validates the image-relative GOT offsets. The runtime slide
    // must preserve alignment for each atomic 64-bit pointer swap.
    if !entries.is_empty() && image_base_addr % 8 != 0 {
        return Err(OverlayApplyError::AddressOverflow { what: "unaligned GOT base" });
    }
    let mut entry_offsets = LinearGuard::new(CapVec::try_with_capacity(entries.len())
        .map_err(|cause| OverlayApplyError::Allocation { what: "entry offsets", cause })?,
        move |v| v.drop_with(alloc));
    let mut cursor: u64 = 0;
    for entry in entries {
        let align = u64::from(entry.code_align).max(16);
        cursor = crate::error::aligned(cursor, align)
            .ok_or(OverlayApplyError::AddressOverflow { what: "overlay alignment" })?;
        if overlay_exec_base % align != 0 {
            return Err(OverlayApplyError::AddressOverflow { what: "unaligned overlay base" });
        }
        entry_offsets.push(cursor);
        cursor = cursor
            .checked_add(usize_to_u64(entry.record.code().len()))
            .ok_or(OverlayApplyError::AddressOverflow { what: "overlay entry offset" })?;
    }
    let code_end = usize_to_u64(measure.code_len);
    overlay_exec_base.checked_add(code_end)
        .ok_or(OverlayApplyError::AddressOverflow { what: "overlay code address" })?;
    let image_addr = |off: u64| image_base_addr.checked_add(off)
        .ok_or(OverlayApplyError::AddressOverflow { what: "baseline address" });

    let overlay_addr_of = |sym: Symbol| -> Option<u64> {
        let idx = entries.binary_search_by_key(&sym, |e| e.symbol).ok()?;
        let off = *entry_offsets.get(idx)?;
        overlay_exec_base.checked_add(off)
    };

    // Pass 2: collect unique branch targets needing 64-bit veneers when out of direct branch reach.
    let mut veneer_targets = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    for (entry, &offset) in entries.iter().zip(entry_offsets.iter()) {
        let fn_addr = overlay_exec_base.checked_add(offset)
            .ok_or(OverlayApplyError::AddressOverflow { what: "overlay function address" })?;
        for k in 0..entry.record.relocs() {
            let reloc = entry.record.reloc(k);
            if !matches!(reloc.kind, RelocKind::Branch26 | RelocKind::Pc32) || reloc.target == OWN_CODE {
                continue;
            }
            let target_index = usize::try_from(reloc.target)
                .map_err(|cause| OverlayApplyError::Integer { what: "overlay target index", cause })?;
            if target_index >= entry.record.targets() {
                return Err(OverlayApplyError::AddressOverflow { what: "overlay target index" });
            }
            let target = entry.record.target(target_index);
            let target_abs = match target.space {
                Space::Func => {
                    let base = if let Some(addr) = overlay_addr_of(target.symbol) {
                        addr
                    } else if let Some(slot) = view.slot_of(target.symbol) {
                        image_addr(slot.home_at)?
                    } else {
                        return Err(OverlayApplyError::TargetNotInBaseline { from: entry.symbol, target });
                    };
                    if x86 { base } else {
                        base.checked_add_signed(reloc.addend)
                            .ok_or(OverlayApplyError::AddressOverflow { what: "branch addend" })?
                    }
                }
                Space::Outside | Space::WeakOutside => {
                    let Some(stub) = view.stub_at(target.symbol) else {
                        return Err(OverlayApplyError::ImportNotInBaseline {
                            from: entry.symbol,
                            symbol: target.symbol,
                        });
                    };
                    image_addr(stub)?
                }
                Space::Static | Space::Vtable | Space::Tls => continue,
            };
            let pc = fn_addr.checked_add(u64::from(reloc.at))
                .ok_or(OverlayApplyError::AddressOverflow { what: "branch PC" })?;
            let in_reach = if x86 {
                let delta = i128::from(target_abs) + i128::from(reloc.addend) - i128::from(pc);
                i32::try_from(delta).is_ok()
            } else {
                let delta = i128::from(target_abs) - i128::from(pc);
                delta % 4 == 0 && (-(1i128 << 27)..(1i128 << 27)).contains(&delta)
            };
            if !in_reach {
                // A veneer jumps to the exact target. A different PC bias would
                // enter the middle of the veneer, and BR requires aligned code.
                if x86 && !crate::layout::x64_is_pc32_branch(entry.record.code(), reloc.at) {
                    continue;
                }
                if (x86 && reloc.addend != -4) || (!x86 && target_abs % 4 != 0) {
                    return Err(OverlayApplyError::RelocationOutOfReach {
                        symbol: entry.symbol, at: pc, what: "invalid veneer destination", cause: None,
                    });
                }
                veneer_targets.try_push((target_abs, target.symbol))
                    .map_err(|e| OverlayApplyError::Allocation { what: "veneer targets", cause: e.why })?;
            }
        }
    }
    // Keep the lowest symbol as the diagnostic name for aliased targets.
    veneer_targets.sort_unstable();
    crate::layout::dedup_by(&mut veneer_targets, |a, b| a.0 == b.0);
    let veneer_count = veneer_targets.len();
    let veneer_bytes = usize_to_u64(veneer_count).checked_mul(OVERLAY_VENEER_LEN)
        .ok_or(OverlayApplyError::AddressOverflow { what: "overlay veneer bytes" })?;
    let total_slab_u64 = code_end
        .checked_add(veneer_bytes)
        .ok_or(OverlayApplyError::AddressOverflow { what: "overlay slab total" })?;
    let total_slab_len = usize::try_from(total_slab_u64)
        .map_err(|cause| OverlayApplyError::Integer { what: "overlay slab total", cause })?;
    overlay_exec_base.checked_add(total_slab_u64)
        .ok_or(OverlayApplyError::AddressOverflow { what: "overlay slab address" })?;

    let mut placed_veneers = LinearGuard::new(CapVec::try_with_capacity(veneer_count)
        .map_err(|cause| OverlayApplyError::Allocation { what: "veneers", cause })?,
        move |v| v.drop_with(alloc));
    for (i, &(target_addr, symbol)) in veneer_targets.iter().enumerate() {
        let off = code_end + usize_to_u64(i) * OVERLAY_VENEER_LEN;
        placed_veneers.push(PlacedVeneer {
            at: overlay_exec_base + off,
            target_addr,
            symbol,
        });
    }
    // The unique input targets were already sorted by runtime address.
    drop(veneer_targets);

    let mut buffers = OverlayPlanBuffers::guarded(total_slab_len, entries.len(), alloc)?;
    buffers.0.code_bytes.resize(total_slab_len, 0);
    fill_traps(buffers.0.code_bytes.as_mut_slice(), x86);

    // Pass 3: emit and relocate every overlay function body.
    let sites = RelocationSites {
        target: &|t| match t.space {
            Space::Func => overlay_addr_of(t.symbol)
                .or_else(|| view.slot_of(t.symbol).and_then(|s| image_base_addr.checked_add(s.home_at))),
            Space::Static | Space::Vtable | Space::Tls | Space::Outside | Space::WeakOutside => {
                view.data_home(t).and_then(|off| image_base_addr.checked_add(off))
            }
        },
        got: &|s| view.got_of(s).and_then(|(off, _)| image_base_addr.checked_add(off)),
        stub: &|s| view.stub_at(s).and_then(|off| image_base_addr.checked_add(off)),
        tls: &|s| view.tls_index_word_of(s).and_then(|off| image_base_addr.checked_add(off)),
        veneers: placed_veneers.as_slice(),
        is_x86_64: x86,
    };

    for (entry, &offset) in entries.iter().zip(entry_offsets.iter()) {
        let off = usize::try_from(offset)
            .map_err(|cause| OverlayApplyError::Integer { what: "overlay entry offset", cause })?;
        let end = off
            .checked_add(entry.record.code().len())
            .ok_or(OverlayApplyError::AddressOverflow { what: "overlay entry end" })?;
        let exec_addr = overlay_exec_base.checked_add(offset)
            .ok_or(OverlayApplyError::AddressOverflow { what: "overlay function address" })?;
        let dst = buffers
            .0
            .code_bytes
            .as_mut_slice()
            .get_mut(off..end)
            .ok_or(OverlayApplyError::AddressOverflow { what: "overlay code slice" })?;
        emit_function(entry.symbol, entry.record, exec_addr, 0, dst, &sites).map_err(|error| {
            if let ExportError::Patch(blaze_code::image::ImageError::OutOfReach { symbol, at, what }) = error {
                OverlayApplyError::RelocationOutOfReach { symbol, at, what, cause: None }
            } else if let ExportError::Displacement { symbol, at, what, cause } = error {
                OverlayApplyError::RelocationOutOfReach { symbol, at, what, cause: Some(cause) }
            } else {
                OverlayApplyError::RelocationFailed { symbol: entry.symbol, error }
            }
        })?;

        let slot = slots
            .slot_of(entry.symbol)
            .ok_or(OverlayApplyError::SymbolNotInBaseline { symbol: entry.symbol })?;
        buffers.0.got_swaps.push(GotSwap {
            symbol: entry.symbol,
            got_vm_addr: image_addr(slot.got_at)?,
            expected_old_addr: image_addr(slot.at)?,
            new_exec_addr: exec_addr,
            home_vm_addr: image_addr(slot.home_at)?,
            has_live_got_stub: slot.at != slot.home_at,
        });
    }

    // Pass 4: emit 16-byte 64-bit absolute jump veneers into the slab tail.
    for veneer in placed_veneers.iter() {
        let rel = veneer.at - overlay_exec_base;
        let off = usize::try_from(rel)
            .map_err(|cause| OverlayApplyError::Integer { what: "veneer offset", cause })?;
        let slice = buffers
            .0
            .code_bytes
            .as_mut_slice()
            .get_mut(off..)
            .and_then(|tail| tail.get_mut(..16))
            .ok_or(OverlayApplyError::AddressOverflow { what: "veneer slice" })?;
        let slice = <&mut [u8; 16]>::try_from(slice)
            .map_err(|_| OverlayApplyError::AddressOverflow { what: "veneer length" })?;
        emit_abs64_veneer(slice, veneer.target_addr, x86);
    }

    Ok(OverlayPlan { slab_len: total_slab_len, veneer_count, buffers })
}

fn emit_abs64_veneer(out: &mut [u8; 16], target_abs_addr: u64, is_x86_64: bool) {
    let [a, b, c, d, e, f, g, h] = target_abs_addr.to_le_bytes();
    *out = if is_x86_64 {
        // jmp qword ptr [rip + 0]; .quad target_abs_addr; int3; int3
        [0xFF, 0x25, 0, 0, 0, 0, a, b, c, d, e, f, g, h, 0xCC, 0xCC]
    } else {
        // ldr x16, #8; br x16; .quad target_abs_addr
        let [i, j, k, l] = A64_LDR_X16_LITERAL_8.to_le_bytes();
        let [m, n, o, p] = A64_BR_X16.to_le_bytes();
        [i, j, k, l, m, n, o, p, a, b, c, d, e, f, g, h]
    };
}

struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    fn remaining(&self) -> usize {
        self.bytes.len().saturating_sub(self.pos)
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8], OverlayCodecError> {
        let end = self
            .pos
            .checked_add(n)
            .ok_or(OverlayCodecError::TooLarge { what: "read offset" })?;
        let slice = self.bytes.get(self.pos..end).ok_or(OverlayCodecError::Truncated {
            need: end.saturating_add(OVERLAY_CHECKSUM_LEN),
            have: self.bytes.len().saturating_add(OVERLAY_CHECKSUM_LEN),
        })?;
        self.pos = end;
        Ok(slice)
    }

    fn fixed<const N: usize>(&mut self) -> Result<[u8; N], OverlayCodecError> {
        let bytes = self.take(N)?;
        bytes.try_into().map_err(|_| OverlayCodecError::Truncated { need: N, have: bytes.len() })
    }

    fn u16(&mut self) -> Result<u16, OverlayCodecError> {
        Ok(u16::from_le_bytes(self.fixed()?))
    }

    fn u32(&mut self) -> Result<u32, OverlayCodecError> {
        Ok(u32::from_le_bytes(self.fixed()?))
    }

    fn u64(&mut self) -> Result<u64, OverlayCodecError> {
        Ok(u64::from_le_bytes(self.fixed()?))
    }
}
