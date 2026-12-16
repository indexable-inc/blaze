//! Opt-in AArch64 Spectre mitigation encoders (`blaze_emit::aarch64_spectre`).
//!
//! Provides exact, verified 32-bit ARMv8.5-A / ARMv8.0-A instruction encoders and policy-driven
//! sequence emitters for [`blaze_lir::tenant_cert::SpectrePolicy`]:
//!
//! - [`SpectrePolicy::Off`] (default): emits **0 bytes** — 0% overhead on normal builds.
//! - [`SpectrePolicy::Slh`]:
//!   - [`BTI_C`] (`0xD503_245F`, `bti c`) landing pad on slot-table indirect call targets (Spectre v2),
//!   - [`SB`] (`0xD503_30FF`, `sb`) speculation barrier on tenant entry,
//!   - [`csel_csdb`] (`csel xD, xN, xM, cond` followed by [`CSDB`] `0xD503_229F`) for branchless
//!     Spectre v1 index/pointer clamping.
//! - [`SpectrePolicy::Strict`]:
//!   - Everything in `Slh`, plus [`MSR_SSBS_0`] (`0xD503_403F`, `msr ssbs, #0`) on tenant entry
//!     and [`MSR_SSBS_1`] (`0xD503_413F`, `msr ssbs, #1`) on tenant exit (Spectre v4 hardware
//!     Speculative Store Bypass mitigation).
//!
//! Also provides SOTA low-overhead tenant memory isolation & Spectre-PHT mitigation encoders
//! ([`SpectreMitigationMode`]):
//! - [`SpectreMitigationMode::CselSlh`]: 4-word `cmp; b.hs; csel; csdb` SLH bounds clamping.
//! - [`SpectreMitigationMode::AndMaskPht`]: Monocle (ASIA CCS '25) 1-word data-flow
//!   `and rm, rn, x25` masking immediately before `[x26, rm]` (power-of-2 slices).
//! - [`SpectreMitigationMode::Uxtw4GiB`]: LFI / LFI-XL (ASPLOS '24) zero-instruction
//!   `ldr/str [x26, wN, uxtw]` (`S = 0`) 4 GiB hardware-guarded register-offset addressing.

use core::alloc::Allocator;

use blaze_lir::tenant_cert::SpectrePolicy;
use blaze_own::Vec;

/// ARM64 `CSDB` — Consumption of Speculative Data Barrier (`HINT #20`, ARM ARM C6.2.67).
///
/// Encoding: `1101_0101_0000_0011_0010_0010_1001_1111` = `0xD503_229F`.
pub const CSDB: u32 = 0xD503_229F;

/// ARM64 `SB` — Speculation Barrier (FEAT_SB, ARM ARM C6.2.257).
///
/// Encoding: `1101_0101_0000_0011_0011_0000_1111_1111` = `0xD503_30FF`.
pub const SB: u32 = 0xD503_30FF;

/// ARM64 `BTI c` — Branch Target Identification landing pad for `BLR` indirect calls (`HINT #34`,
/// FEAT_BTI, ARM ARM C6.2.37).
///
/// Encoding: `1101_0101_0000_0011_0010_0100_0101_1111` = `0xD503_245F`.
pub const BTI_C: u32 = 0xD503_245F;

/// ARM64 `BTI j` — Branch Target Identification landing pad for `BR` indirect jumps (`HINT #36`).
///
/// Encoding: `0xD503_249F`.
pub const BTI_J: u32 = 0xD503_249F;

/// ARM64 `BTI jc` — Branch Target Identification landing pad for both `BR` and `BLR` (`HINT #38`).
///
/// Encoding: `0xD503_24DF`.
pub const BTI_JC: u32 = 0xD503_24DF;

/// ARM64 `MSR SSBS, #0` — Disable Speculative Store Bypass (FEAT_SSBS, Spectre v4 mitigation on
/// tenant entry, ARM ARM C6.2.212: `op1=0b011, CRm=0b0000, op2=0b001`).
///
/// Encoding: `1101_0101_0000_0011_0100_0000_0011_1111` = `0xD503_403F`.
/// (Note: `0xD500_40BF` is privileged `MSR SPSel, #0`, not `MSR SSBS`.)
pub const MSR_SSBS_0: u32 = 0xD503_403F;

/// ARM64 `MSR SSBS, #1` — Re-enable Speculative Store Bypass Safe on tenant exit
/// (`op1=0b011, CRm=0b0001, op2=0b001`).
///
/// Encoding: `1101_0101_0000_0011_0100_0001_0011_1111` = `0xD503_413F`.
pub const MSR_SSBS_1: u32 = 0xD503_413F;

/// Pinned 2^k-aligned / 4 GiB-guarded tenant slice base pointer (`x26`).
pub const SFI_SLICE_BASE_REG: u8 = 26;

/// Pinned power-of-two tenant slice mask `(1 << k) - 1` (`x25`) for Monocle `AndMaskPht`.
pub const SFI_SLICE_MASK_REG: u8 = 25;

/// Pinned tenant slice byte length (`x24`) for `CselSlh`.
pub const SFI_SLICE_LEN_REG: u8 = 24;

/// ARM64 condition code `HS` / `CS` (unsigned `>=`, `0b0010`).
pub const COND_HS: u8 = 0b0010;

/// ARM64 condition code `LO` / `CC` (unsigned `<`, `0b0011`).
pub const COND_LO: u8 = 0b0011;

/// AArch64 tenant memory isolation & Spectre-PHT mitigation mode.
///
/// Selects the address-containment sequence emitted around dynamic tenant slice loads/stores:
/// - [`SpectreMitigationMode::CselSlh`]: 4-word `cmp; b.hs; csel; csdb` branchless SLH clamp.
/// - [`SpectreMitigationMode::AndMaskPht`]: Monocle (ASIA CCS '25) 1-word data-flow
///   `and rm, rn, x25` address mask before `[x26, rm]` (power-of-2 slices).
/// - [`SpectreMitigationMode::Uxtw4GiB`]: LFI / LFI-XL (ASPLOS '24) zero-instruction
///   `ldr/str [x26, wN, uxtw]` (`option = 0b010`, `S = 0`) over a 4 GiB guarded slice.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum SpectreMitigationMode {
    /// 4-word `cmp; b.hs; csel; csdb` Speculative Load Hardening (arbitrary slice lengths).
    CselSlh = 0,
    /// Monocle (ASIA CCS '25) data-flow `and rm, rn, x25` masking before `[x26, rm]`.
    AndMaskPht = 1,
    /// LFI (ASPLOS '24) zero-instruction `ldr/str [x26, wN, uxtw]` 4 GiB guard isolation.
    Uxtw4GiB = 2,
}

impl SpectreMitigationMode {
    /// Number of extra guard instructions emitted before each tenant load/store.
    #[inline]
    pub const fn mask_instruction_count(self) -> usize {
        match self {
            Self::CselSlh => 4,
            Self::AndMaskPht => 1,
            Self::Uxtw4GiB => 0,
        }
    }

    /// Whether this mode requires the tenant slice size to be a power of two (`x25 = 2^k - 1`).
    #[inline]
    pub const fn requires_power_of_two_slice(self) -> bool {
        matches!(self, Self::AndMaskPht)
    }

    /// Whether this mode requires a 4 GiB virtual address reservation starting at `x26`.
    #[inline]
    pub const fn requires_4gib_guard_region(self) -> bool {
        matches!(self, Self::Uxtw4GiB)
    }
}

/// Memory access width for zero-instruction `Uxtw4GiB` register-offset loads and stores.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum UxtwAccessWidth {
    /// 8-bit (`ldrb` / `strb`, `size = 0b00`).
    B8 = 0,
    /// 16-bit (`ldrh` / `strh`, `size = 0b01`).
    B16 = 1,
    /// 32-bit (`ldr Wt` / `str Wt`, `size = 0b10`).
    B32 = 2,
    /// 64-bit (`ldr Xt` / `str Xt`, `size = 0b11`).
    B64 = 3,
}

impl UxtwAccessWidth {
    #[inline]
    const fn size_bits(self) -> u32 {
        match self {
            Self::B8 => 0,
            Self::B16 => 1,
            Self::B32 => 2,
            Self::B64 => 3,
        }
    }
}

#[inline]
const fn u32_of(v: u8) -> u32 {
    u32::from_le_bytes([v, 0, 0, 0])
}

/// Encodes an unscaled LFI `Uxtw4GiB` register-offset load `ldr{b,h,,} Rt, [x26, Wm, uxtw]`
/// (`Rn = x26`, `option = 0b010` (`UXTW`), `S = 0`).
///
/// Hardware zero-extension of `Wm` guarantees `x26 + zero_extend_32(Wm) ∈ [x26, x26 + 4 GiB)`
/// with zero preceding mask instructions.
#[inline]
pub const fn encode_ldr_uxtw_base_sized(width: UxtwAccessWidth, rt: u8, rm: u8) -> u32 {
    assert!(rt < 32 && rm < 32);
    0x3860_4800
        | (width.size_bits() << 30)
        | (u32_of(rm) << 16)
        | (u32_of(SFI_SLICE_BASE_REG) << 5)
        | u32_of(rt)
}

/// Encodes an unscaled LFI `Uxtw4GiB` register-offset store `str{b,h,,} Rt, [x26, Wm, uxtw]`
/// (`Rn = x26`, `option = 0b010` (`UXTW`), `S = 0`).
#[inline]
pub const fn encode_str_uxtw_base_sized(width: UxtwAccessWidth, rt: u8, rm: u8) -> u32 {
    assert!(rt < 32 && rm < 32);
    0x3820_4800
        | (width.size_bits() << 30)
        | (u32_of(rm) << 16)
        | (u32_of(SFI_SLICE_BASE_REG) << 5)
        | u32_of(rt)
}

/// Encodes a 64-bit LFI `Uxtw4GiB` load `ldr Xt, [x26, Wm, uxtw]` (`option = 0b010`, `S = 0`).
#[inline]
pub const fn encode_ldr_uxtw_base(rt: u8, rm: u8) -> u32 {
    encode_ldr_uxtw_base_sized(UxtwAccessWidth::B64, rt, rm)
}

/// Encodes a 64-bit LFI `Uxtw4GiB` store `str Xt, [x26, Wm, uxtw]` (`option = 0b010`, `S = 0`).
#[inline]
pub const fn encode_str_uxtw_base(rt: u8, rm: u8) -> u32 {
    encode_str_uxtw_base_sized(UxtwAccessWidth::B64, rt, rm)
}

/// Encodes a non-negative 64-bit unscaled-immediate load `ldur Xt, [x26, #imm8]` (`0 <= imm8 <= 255`).
///
/// Accepting `u8` makes negative offsets below `x26` unrepresentable at compile time.
#[inline]
pub const fn encode_ldur_base(rt: u8, imm8: u8) -> u32 {
    assert!(rt < 32);
    0xF840_0000
        | (u32_of(imm8) << 12)
        | (u32_of(SFI_SLICE_BASE_REG) << 5)
        | u32_of(rt)
}

/// Encodes a non-negative 64-bit unscaled-immediate store `stur Xt, [x26, #imm8]` (`0 <= imm8 <= 255`).
#[inline]
pub const fn encode_stur_base(rt: u8, imm8: u8) -> u32 {
    assert!(rt < 32);
    0xF800_0000
        | (u32_of(imm8) << 12)
        | (u32_of(SFI_SLICE_BASE_REG) << 5)
        | u32_of(rt)
}

/// Encodes Monocle `AndMaskPht` data-flow index mask `and Xd, Xn, x25` (64-bit, `LSL #0`).
#[inline]
pub const fn encode_and_mask_x(rd: u8, rn: u8) -> u32 {
    assert!(rd < 32 && rn < 32);
    0x8A00_0000
        | (u32_of(SFI_SLICE_MASK_REG) << 16)
        | (u32_of(rn) << 5)
        | u32_of(rd)
}

/// Encodes a 64-bit tenant slice register-offset load `ldr Xt, [x26, Xm]` (`option = 0b011` LSL, `S = 0`).
#[inline]
pub const fn encode_ldr_reg64_base(rt: u8, rm: u8) -> u32 {
    assert!(rt < 32 && rm < 32);
    0xF860_6800
        | (u32_of(rm) << 16)
        | (u32_of(SFI_SLICE_BASE_REG) << 5)
        | u32_of(rt)
}

/// Encodes a 64-bit tenant slice register-offset store `str Xt, [x26, Xm]` (`option = 0b011` LSL, `S = 0`).
#[inline]
pub const fn encode_str_reg64_base(rt: u8, rm: u8) -> u32 {
    assert!(rt < 32 && rm < 32);
    0xF820_6800
        | (u32_of(rm) << 16)
        | (u32_of(SFI_SLICE_BASE_REG) << 5)
        | u32_of(rt)
}

/// Encodes a Monocle (ASIA CCS '25) 2-word Spectre-PHT masked load:
/// `and X<masked_reg>, X<idx_reg>, x25; ldr X<rt>, [x26, X<masked_reg>]`.
#[inline]
pub const fn encode_and_mask_pht_load(rt: u8, masked_reg: u8, idx_reg: u8) -> [u32; 2] {
    [
        encode_and_mask_x(masked_reg, idx_reg),
        encode_ldr_reg64_base(rt, masked_reg),
    ]
}

/// Encodes a Monocle (ASIA CCS '25) 2-word Spectre-PHT masked store:
/// `and X<masked_reg>, X<idx_reg>, x25; str X<rt>, [x26, X<masked_reg>]`.
#[inline]
pub const fn encode_and_mask_pht_store(rt: u8, masked_reg: u8, idx_reg: u8) -> [u32; 2] {
    [
        encode_and_mask_x(masked_reg, idx_reg),
        encode_str_reg64_base(rt, masked_reg),
    ]
}

/// Encodes 64-bit `cmp Xn, x24` (`subs xzr, Xn, x24`) for `CselSlh` slice length check.
#[inline]
pub const fn encode_cmp_slice_len(rn: u8) -> u32 {
    assert!(rn < 32);
    0xEB00_0000
        | (u32_of(SFI_SLICE_LEN_REG) << 16)
        | (u32_of(rn) << 5)
        | 31
}

/// Encodes conditional branch `b.<cond> #imm19` (PC-relative word delta in `-262144..=262143`).
#[inline]
pub const fn encode_b_cond(cond: u8, imm19: i32) -> u32 {
    assert!(cond < 16);
    assert!(imm19 >= -(1 << 18) && imm19 < (1 << 18));
    0x5400_0000 | ((imm19.cast_unsigned() & 0x7_FFFF) << 5) | u32_of(cond)
}

/// Encodes a 64-bit ARM64 `CSEL Xd, Xn, Xm, cond` instruction (`sf=1`, ARM ARM C6.2.68).
///
/// `rd`, `rn`, `rm` are general-purpose register indices `0..=31` (`31 == xzr`), and `cond` is a
/// 4-bit ARM64 condition code (`0..=15`, e.g., `0b0011` = `LO` / unsigned `<`).
#[inline]
pub const fn encode_csel_x(rd: u8, rn: u8, rm: u8, cond: u8) -> u32 {
    assert!(rd < 32 && rn < 32 && rm < 32 && cond < 16);
    0x9A80_0000
        | (u32_of(rm) << 16)
        | (u32_of(cond) << 12)
        | (u32_of(rn) << 5)
        | u32_of(rd)
}

/// Appends one 32-bit ARM64 instruction word in little-endian order into `code`.
#[inline]
pub fn push_word<A: Allocator>(code: &mut Vec<u8, A>, word: u32) {
    code.extend_from_slice(&word.to_le_bytes());
}

/// Emits the indirect-call landing pad for slot-table targets under `policy`.
///
/// - `Off`: 0 bytes.
/// - `Slh` / `Strict`: `BTI c` (`0xD503_245F`).
pub fn emit_indirect_target_pad<A: Allocator>(code: &mut Vec<u8, A>, policy: SpectrePolicy) -> usize {
    match policy {
        SpectrePolicy::Off => 0,
        SpectrePolicy::Slh | SpectrePolicy::Strict => {
            push_word(code, BTI_C);
            4
        }
    }
}

/// Emits the tenant entry speculation barrier sequence under `policy`.
///
/// - `Off`: 0 bytes (100% zero overhead).
/// - `Slh`: `BTI c; SB` (8 bytes).
/// - `Strict`: `BTI c; MSR SSBS, #0; SB` (12 bytes).
pub fn emit_tenant_entry_barrier<A: Allocator>(code: &mut Vec<u8, A>, policy: SpectrePolicy) -> usize {
    match policy {
        SpectrePolicy::Off => 0,
        SpectrePolicy::Slh => {
            push_word(code, BTI_C);
            push_word(code, SB);
            8
        }
        SpectrePolicy::Strict => {
            push_word(code, BTI_C);
            push_word(code, MSR_SSBS_0);
            push_word(code, SB);
            12
        }
    }
}

/// Emits the tenant exit speculation barrier sequence under `policy`.
///
/// - `Off` / `Slh`: 0 bytes.
/// - `Strict`: `MSR SSBS, #1; SB` (8 bytes).
pub fn emit_tenant_exit_barrier<A: Allocator>(code: &mut Vec<u8, A>, policy: SpectrePolicy) -> usize {
    match policy {
        SpectrePolicy::Off | SpectrePolicy::Slh => 0,
        SpectrePolicy::Strict => {
            push_word(code, MSR_SSBS_1);
            push_word(code, SB);
            8
        }
    }
}

/// Emits a Spectre v1 Speculative Load Hardening branchless clamp (`CSEL Xd, Xn, Xm, cond; CSDB`)
/// under `policy`.
///
/// - `Off`: emits plain `CSEL` only (4 bytes, zero barrier cost) or 0 barrier bytes.
/// - `Slh` / `Strict`: emits `CSEL Xd, Xn, Xm, cond` immediately followed by `CSDB` (8 bytes),
///   guaranteeing speculative execution cannot consume an unclamped out-of-bounds index/pointer.
pub fn emit_slh_csel_barrier<A: Allocator>(
    code: &mut Vec<u8, A>,
    policy: SpectrePolicy,
    rd: u8,
    rn: u8,
    rm: u8,
    cond: u8,
) -> usize {
    push_word(code, encode_csel_x(rd, rn, rm, cond));
    match policy {
        SpectrePolicy::Off => 4,
        SpectrePolicy::Slh | SpectrePolicy::Strict => {
            push_word(code, CSDB);
            8
        }
    }
}

/// Emits a standalone `CSDB` barrier after an already-emitted `CSEL` instruction under `policy`.
///
/// - `Off`: 0 bytes (100% zero overhead).
/// - `Slh` / `Strict`: `CSDB` (`0xD503_229F`, 4 bytes).
pub fn emit_csdb_if_enabled<A: Allocator>(code: &mut Vec<u8, A>, policy: SpectrePolicy) -> usize {
    match policy {
        SpectrePolicy::Off => 0,
        SpectrePolicy::Slh | SpectrePolicy::Strict => {
            push_word(code, CSDB);
            4
        }
    }
}

/// Emits a zero-instruction `Uxtw4GiB` 64-bit load `ldr Xt, [x26, Wm, uxtw]` (4 bytes).
pub fn emit_uxtw_load<A: Allocator>(code: &mut Vec<u8, A>, rt: u8, rm: u8) -> usize {
    push_word(code, encode_ldr_uxtw_base(rt, rm));
    4
}

/// Emits a zero-instruction `Uxtw4GiB` 64-bit store `str Xt, [x26, Wm, uxtw]` (4 bytes).
pub fn emit_uxtw_store<A: Allocator>(code: &mut Vec<u8, A>, rt: u8, rm: u8) -> usize {
    push_word(code, encode_str_uxtw_base(rt, rm));
    4
}

/// Emits a Monocle `AndMaskPht` 64-bit masked load (`and; ldr`, 8 bytes).
pub fn emit_and_mask_pht_load<A: Allocator>(
    code: &mut Vec<u8, A>,
    rt: u8,
    masked_reg: u8,
    idx_reg: u8,
) -> usize {
    let [and_w, ldr_w] = encode_and_mask_pht_load(rt, masked_reg, idx_reg);
    push_word(code, and_w);
    push_word(code, ldr_w);
    8
}

/// Emits a Monocle `AndMaskPht` 64-bit masked store (`and; str`, 8 bytes).
pub fn emit_and_mask_pht_store<A: Allocator>(
    code: &mut Vec<u8, A>,
    rt: u8,
    masked_reg: u8,
    idx_reg: u8,
) -> usize {
    let [and_w, str_w] = encode_and_mask_pht_store(rt, masked_reg, idx_reg);
    push_word(code, and_w);
    push_word(code, str_w);
    8
}

enum TenantAccess {
    Load(u8),
    Store(u8),
}

fn emit_tenant_access<A: Allocator>(
    code: &mut Vec<u8, A>,
    mode: SpectreMitigationMode,
    access: TenantAccess,
    masked_reg: u8,
    idx_reg: u8,
    oob_trap_rel_words: i32,
) -> usize {
    match mode {
        SpectreMitigationMode::Uxtw4GiB => match access {
            TenantAccess::Load(rt) => emit_uxtw_load(code, rt, idx_reg),
            TenantAccess::Store(rt) => emit_uxtw_store(code, rt, idx_reg),
        },
        SpectreMitigationMode::AndMaskPht => match access {
            TenantAccess::Load(rt) => emit_and_mask_pht_load(code, rt, masked_reg, idx_reg),
            TenantAccess::Store(rt) => emit_and_mask_pht_store(code, rt, masked_reg, idx_reg),
        },
        SpectreMitigationMode::CselSlh => {
            // `CselSlh` clamps the index in place in `masked_reg` and ignores `idx_reg`.
            push_word(code, encode_cmp_slice_len(masked_reg));
            push_word(code, encode_b_cond(COND_HS, oob_trap_rel_words));
            push_word(code, encode_csel_x(masked_reg, masked_reg, 31, COND_LO));
            push_word(code, CSDB);
            let word = match access {
                TenantAccess::Load(rt) => encode_ldr_reg64_base(rt, masked_reg),
                TenantAccess::Store(rt) => encode_str_reg64_base(rt, masked_reg),
            };
            push_word(code, word);
            20
        }
    }
}

/// Emits a hardened 64-bit tenant slice load under `mode`.
///
/// - [`SpectreMitigationMode::Uxtw4GiB`]: 4 bytes (`ldr Xt, [x26, W<idx_reg>, uxtw]`).
/// - [`SpectreMitigationMode::AndMaskPht`]: 8 bytes (`and X<masked_reg>, X<idx_reg>, x25; ldr`).
/// - [`SpectreMitigationMode::CselSlh`]: 20 bytes (`cmp X<masked_reg>, x24; b.hs #oob; csel; csdb; ldr`).
pub fn emit_tenant_load<A: Allocator>(
    code: &mut Vec<u8, A>,
    mode: SpectreMitigationMode,
    rt: u8,
    masked_reg: u8,
    idx_reg: u8,
    oob_trap_rel_words: i32,
) -> usize {
    emit_tenant_access(code, mode, TenantAccess::Load(rt), masked_reg, idx_reg, oob_trap_rel_words)
}

/// Emits a hardened 64-bit tenant slice store under `mode`.
///
/// - [`SpectreMitigationMode::Uxtw4GiB`]: 4 bytes (`str Xt, [x26, W<idx_reg>, uxtw]`).
/// - [`SpectreMitigationMode::AndMaskPht`]: 8 bytes (`and X<masked_reg>, X<idx_reg>, x25; str`).
/// - [`SpectreMitigationMode::CselSlh`]: 20 bytes (`cmp X<masked_reg>, x24; b.hs #oob; csel; csdb; str`).
pub fn emit_tenant_store<A: Allocator>(
    code: &mut Vec<u8, A>,
    mode: SpectreMitigationMode,
    rt: u8,
    masked_reg: u8,
    idx_reg: u8,
    oob_trap_rel_words: i32,
) -> usize {
    emit_tenant_access(code, mode, TenantAccess::Store(rt), masked_reg, idx_reg, oob_trap_rel_words)
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;

    use super::*;

    fn decode_words(bytes: &[u8]) -> blaze_own::Vec<u32, TestHeap> {
        assert_eq!(bytes.len() % 4, 0);
        let mut out = blaze_own::Vec::with_capacity_in(bytes.len() / 4, TestHeap);
        for chunk in bytes.chunks_exact(4) {
            out.push(u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]));
        }
        out
    }

    #[test]
    fn aarch64_spectre_instruction_encodings_match_arm_arm_bit_for_bit() {
        // Exact ARMv8 Architecture Reference Manual encodings:
        // HINT #imm7 is `0xD503_201F | (imm7 << 5)` where imm7 = (CRm:op2).
        assert_eq!(CSDB, 0xD503_201F | (20 << 5));
        assert_eq!(CSDB, 0xD503_229F);

        assert_eq!(BTI_C, 0xD503_201F | (34 << 5));
        assert_eq!(BTI_C, 0xD503_245F);
        assert_eq!(BTI_J, 0xD503_201F | (36 << 5));
        assert_eq!(BTI_JC, 0xD503_201F | (38 << 5));

        // SB (Speculation Barrier): 0xD503_30FF.
        assert_eq!(SB, 0xD503_30FF);

        // MSR SSBS, #0 / #1 (PSTATE.SSBS immediate, op1=3, op2=1):
        assert_eq!(MSR_SSBS_0, 0xD503_403F);
        assert_eq!(MSR_SSBS_1, 0xD503_413F);
        // Regression guard: 0xD500_40BF / 0xD500_41BF are privileged `MSR SPSel, #0/#1`, not SSBS.
        assert!(MSR_SSBS_0 != 0xD500_40BF, "0xD500_40BF is privileged MSR SPSel, #0");
        assert!(MSR_SSBS_1 != 0xD500_41BF, "0xD500_41BF is privileged MSR SPSel, #1");

        // CSEL x0, x1, xzr, lo (cond = 3): `0x9A9F_3020`.
        assert_eq!(encode_csel_x(0, 1, 31, 3), 0x9A9F_3020);
    }

    #[test]
    fn spectre_policy_off_is_zero_overhead_and_slh_strict_emit_exact_sequences() {
        // 1. SpectrePolicy::Off emits 0 barrier bytes everywhere.
        let mut off_buf = Vec::new_in(TestHeap);
        assert_eq!(emit_indirect_target_pad(&mut off_buf, SpectrePolicy::Off), 0);
        assert_eq!(emit_tenant_entry_barrier(&mut off_buf, SpectrePolicy::Off), 0);
        assert_eq!(emit_csdb_if_enabled(&mut off_buf, SpectrePolicy::Off), 0);
        assert_eq!(emit_tenant_exit_barrier(&mut off_buf, SpectrePolicy::Off), 0);
        assert!(off_buf.is_empty(), "SpectrePolicy::Off must emit 0 bytes");

        // 2. SpectrePolicy::Slh emits BTI c + SB at entry, CSEL + CSDB on clamp, 0 SSBS on exit.
        let mut slh_buf = Vec::new_in(TestHeap);
        assert_eq!(emit_tenant_entry_barrier(&mut slh_buf, SpectrePolicy::Slh), 8);
        assert_eq!(emit_slh_csel_barrier(&mut slh_buf, SpectrePolicy::Slh, 0, 1, 31, 3), 8);
        assert_eq!(emit_tenant_exit_barrier(&mut slh_buf, SpectrePolicy::Slh), 0);
        assert_eq!(
            decode_words(&slh_buf).as_slice(),
            &[BTI_C, SB, encode_csel_x(0, 1, 31, 3), CSDB]
        );

        // 3. SpectrePolicy::Strict emits BTI c + MSR SSBS #0 + SB at entry, CSEL + CSDB on clamp,
        //    and MSR SSBS #1 + SB at exit.
        let mut strict_buf = Vec::new_in(TestHeap);
        assert_eq!(emit_tenant_entry_barrier(&mut strict_buf, SpectrePolicy::Strict), 12);
        assert_eq!(emit_slh_csel_barrier(&mut strict_buf, SpectrePolicy::Strict, 2, 3, 31, 3), 8);
        assert_eq!(emit_tenant_exit_barrier(&mut strict_buf, SpectrePolicy::Strict), 8);
        assert_eq!(
            decode_words(&strict_buf).as_slice(),
            &[BTI_C, MSR_SSBS_0, SB, encode_csel_x(2, 3, 31, 3), CSDB, MSR_SSBS_1, SB]
        );
    }

    #[test]
    #[cfg(feature = "sfi")]
    fn uxtw_4gib_and_monocle_and_mask_pht_cross_check_against_sfi_verifier() {
        use blaze_sfi_verify::{
            SfiVerifyError, SfiVerifyPolicy,
            constants_gen::{AARCH64_RET, SLICE_BASE_REG, SLICE_LEN_REG, SLICE_MASK_REG},
            verify_aarch64_blob,
        };

        // 0. Pinned ABI registers match Lean-4 generated constants bit-for-bit.
        assert_eq!(SFI_SLICE_BASE_REG, SLICE_BASE_REG);
        assert_eq!(SFI_SLICE_MASK_REG, SLICE_MASK_REG);
        assert_eq!(SFI_SLICE_LEN_REG, SLICE_LEN_REG);
        assert_eq!(SpectreMitigationMode::CselSlh.mask_instruction_count(), 4);
        assert_eq!(SpectreMitigationMode::AndMaskPht.mask_instruction_count(), 1);
        assert_eq!(SpectreMitigationMode::Uxtw4GiB.mask_instruction_count(), 0);
        assert!(SpectreMitigationMode::AndMaskPht.requires_power_of_two_slice());
        assert!(SpectreMitigationMode::Uxtw4GiB.requires_4gib_guard_region());

        // 1. LFI `Uxtw4GiB`: 0 extra mask instructions; all widths + `ldur`/`stur` pass verifier.
        let mut uxtw_buf = Vec::new_in(TestHeap);
        assert_eq!(
            emit_tenant_load(&mut uxtw_buf, SpectreMitigationMode::Uxtw4GiB, 1, 0, 0, 0),
            4
        );
        assert_eq!(
            emit_tenant_store(&mut uxtw_buf, SpectreMitigationMode::Uxtw4GiB, 1, 2, 2, 0),
            4
        );
        push_word(&mut uxtw_buf, encode_ldr_uxtw_base_sized(UxtwAccessWidth::B8, 3, 0));
        push_word(&mut uxtw_buf, encode_str_uxtw_base_sized(UxtwAccessWidth::B8, 3, 0));
        push_word(&mut uxtw_buf, encode_ldr_uxtw_base_sized(UxtwAccessWidth::B16, 4, 0));
        push_word(&mut uxtw_buf, encode_str_uxtw_base_sized(UxtwAccessWidth::B16, 4, 0));
        push_word(&mut uxtw_buf, encode_ldr_uxtw_base_sized(UxtwAccessWidth::B32, 5, 0));
        push_word(&mut uxtw_buf, encode_str_uxtw_base_sized(UxtwAccessWidth::B32, 5, 0));
        push_word(&mut uxtw_buf, encode_ldur_base(6, 16));
        push_word(&mut uxtw_buf, encode_stur_base(6, 24));
        push_word(&mut uxtw_buf, AARCH64_RET);
        let uxtw_words = decode_words(&uxtw_buf);
        assert_eq!(uxtw_words[0], encode_ldr_uxtw_base(1, 0));
        assert_eq!(uxtw_words[0], 0xF860_4B41);
        assert_eq!(uxtw_words[1], encode_str_uxtw_base(1, 2));
        assert_eq!(uxtw_words[1], 0xF822_4B41);
        let uxtw_proof = match verify_aarch64_blob(uxtw_words.as_slice(), SfiVerifyPolicy::Uxtw4GiB)
        {
            Ok(p) => p,
            Err(e) => panic!("emitted Uxtw4GiB sequence rejected by verifier: {}", e.reason()),
        };
        assert_eq!(uxtw_proof.tenant_mem_count(), 10);

        // Negative control: setting `S = 1` (bit 12) on emitted `uxtw` load MUST be rejected.
        let mut scaled_uxtw = [encode_ldr_uxtw_base(1, 0) | (1 << 12), AARCH64_RET];
        assert!(matches!(
            verify_aarch64_blob(&scaled_uxtw, SfiVerifyPolicy::Uxtw4GiB),
            Err(SfiVerifyError::InvalidUxtwExtension { index: 0, scaled: true, .. })
        ));
        // Negative control: flipping `option` from `UXTW` (`0b010`) to `SXTW` (`0b110`, bit 15) MUST be rejected.
        scaled_uxtw[0] = encode_ldr_uxtw_base(1, 0) | (1 << 15);
        assert!(matches!(
            verify_aarch64_blob(&scaled_uxtw, SfiVerifyPolicy::Uxtw4GiB),
            Err(SfiVerifyError::InvalidUxtwExtension { index: 0, option: 0b110, scaled: false, .. })
        ));

        // 2. Monocle `AndMaskPht`: 1-word data-flow `and` before `[x26, rm]` passes verifier without SLH.
        let mut monocle_buf = Vec::new_in(TestHeap);
        assert_eq!(
            emit_tenant_load(&mut monocle_buf, SpectreMitigationMode::AndMaskPht, 1, 0, 0, 0),
            8
        );
        assert_eq!(
            emit_tenant_store(&mut monocle_buf, SpectreMitigationMode::AndMaskPht, 1, 2, 3, 0),
            8
        );
        push_word(&mut monocle_buf, AARCH64_RET);
        let monocle_words = decode_words(&monocle_buf);
        assert_eq!(&monocle_words[0..2], encode_and_mask_pht_load(1, 0, 0).as_slice());
        assert_eq!(&monocle_words[2..4], encode_and_mask_pht_store(1, 2, 3).as_slice());
        assert!(
            monocle_words.iter().all(|&w| w != CSDB),
            "Monocle AndMaskPht must not require CSDB"
        );
        let monocle_proof =
            match verify_aarch64_blob(monocle_words.as_slice(), SfiVerifyPolicy::AndMaskPht) {
                Ok(p) => p,
                Err(e) => {
                    panic!("emitted AndMaskPht sequence rejected by verifier: {}", e.reason())
                }
            };
        assert_eq!(monocle_proof.tenant_mem_count(), 2);

        // Negative control: dropping the `and` mask leaves unmasked `ldr [x26, x0]` -> rejected!
        let unmasked = [encode_ldr_reg64_base(1, 0), AARCH64_RET];
        assert!(matches!(
            verify_aarch64_blob(&unmasked, SfiVerifyPolicy::AndMaskPht),
            Err(SfiVerifyError::UnprotectedTenantMemory { index: 0, offset_reg: 0, .. })
        ));

        // 3. `CselSlh`: 4-word `cmp; b.hs; csel; csdb` + `ldr` passes `SfiVerifyPolicy::Slh`.
        let mut slh_buf = Vec::new_in(TestHeap);
        push_word(&mut slh_buf, BTI_C); // 0: bti c
        // 1..=5: cmp x0, x24; b.hs +5 (-> 7: brk); csel x0, x0, xzr, lo; csdb; ldr x1, [x26, x0]
        assert_eq!(
            emit_tenant_load(&mut slh_buf, SpectreMitigationMode::CselSlh, 1, 0, 0, 5),
            20
        );
        push_word(&mut slh_buf, AARCH64_RET); // 6: ret x30
        push_word(&mut slh_buf, 0xD420_0000 | (0xFE12u32 << 5)); // 7: brk #0xfe12
        let slh_words = decode_words(&slh_buf);
        let slh_proof = match verify_aarch64_blob(slh_words.as_slice(), SfiVerifyPolicy::Slh) {
            Ok(p) => p,
            Err(e) => panic!("emitted CselSlh sequence rejected by verifier: {}", e.reason()),
        };
        assert_eq!(slh_proof.tenant_mem_count(), 1);
    }
}
