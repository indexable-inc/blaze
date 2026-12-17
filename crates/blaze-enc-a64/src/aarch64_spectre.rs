//! AArch64 Spectre mitigation encoders. The emitter selects the policy.
//!
//! Provides SOTA low-overhead tenant memory isolation & Spectre-PHT mitigation encoders
//! ([`SpectreMitigationMode`]):
//! - [`SpectreMitigationMode::CselSlh`]: 4-word `cmp; b.hs; csel; csdb` SLH bounds clamping.
//! - [`SpectreMitigationMode::AndMaskPht`]: Monocle (ASIA CCS '25) 1-word data-flow
//!   `and rm, rn, x25` masking immediately before `[x26, rm]` (power-of-2 slices).
//! - [`SpectreMitigationMode::Uxtw4GiB`]: LFI / LFI-XL (ASPLOS '24) zero-instruction
//!   `ldr/str [x26, wN, uxtw]` (`S = 0`) 4 GiB hardware-guarded register-offset addressing.

use blaze_own::{Alloc, cap};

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

// Match the SFI verifier's writable registers. x23 holds the hostcall table,
// x24..x26 the slice state, x27 fuel and x30 the return address. Register 31
// is XZR here, legal as a load sink or UXTW offset but never a mask scratch.
#[inline]
const fn tenant_reg(reg: u8) -> bool {
    matches!(reg, 0..=22 | 28 | 29 | 31)
}

/// Encodes an unscaled LFI `Uxtw4GiB` register-offset load `ldr{b,h,,} Rt, [x26, Wm, uxtw]`
/// (`Rn = x26`, `option = 0b010` (`UXTW`), `S = 0`).
///
/// Hardware zero-extension of `Wm` guarantees `x26 + zero_extend_32(Wm) ∈ [x26, x26 + 4 GiB)`
/// with zero preceding mask instructions.
#[inline]
pub const fn encode_ldr_uxtw_base_sized(width: UxtwAccessWidth, rt: u8, rm: u8) -> u32 {
    assert!(tenant_reg(rt) && tenant_reg(rm));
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
    assert!(rt < 32 && tenant_reg(rm));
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
    assert!(tenant_reg(rt));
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
    assert!(tenant_reg(rd) && rd != 31 && rn < 32);
    0x8A00_0000
        | (u32_of(SFI_SLICE_MASK_REG) << 16)
        | (u32_of(rn) << 5)
        | u32_of(rd)
}

/// Encodes a 64-bit tenant slice register-offset load `ldr Xt, [x26, Xm]` (`option = 0b011` LSL, `S = 0`).
#[inline]
pub const fn encode_ldr_reg64_base(rt: u8, rm: u8) -> u32 {
    assert!(tenant_reg(rt) && tenant_reg(rm) && rm != 31);
    0xF860_6800
        | (u32_of(rm) << 16)
        | (u32_of(SFI_SLICE_BASE_REG) << 5)
        | u32_of(rt)
}

/// Encodes a 64-bit tenant slice register-offset store `str Xt, [x26, Xm]` (`option = 0b011` LSL, `S = 0`).
#[inline]
pub const fn encode_str_reg64_base(rt: u8, rm: u8) -> u32 {
    assert!(rt < 32 && tenant_reg(rm) && rm != 31);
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
    assert!(rt != masked_reg, "AND would overwrite the store value");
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
pub fn push_word(code: &mut cap::Vec<u8>, word: u32) using alloc: Alloc<'_> {
    code.extend_from_slice(&word.to_le_bytes());
}

/// Emits a zero-instruction `Uxtw4GiB` 64-bit load `ldr Xt, [x26, Wm, uxtw]` (4 bytes).
pub fn emit_uxtw_load(code: &mut cap::Vec<u8>, rt: u8, rm: u8) -> usize using alloc: Alloc<'_> {
    push_word(code, encode_ldr_uxtw_base(rt, rm));
    4
}

/// Emits a zero-instruction `Uxtw4GiB` 64-bit store `str Xt, [x26, Wm, uxtw]` (4 bytes).
pub fn emit_uxtw_store(code: &mut cap::Vec<u8>, rt: u8, rm: u8) -> usize using alloc: Alloc<'_> {
    push_word(code, encode_str_uxtw_base(rt, rm));
    4
}

/// Emits a Monocle `AndMaskPht` 64-bit masked load (`and; ldr`, 8 bytes).
pub fn emit_and_mask_pht_load(
    code: &mut cap::Vec<u8>,
    rt: u8,
    masked_reg: u8,
    idx_reg: u8,
) -> usize using alloc: Alloc<'_> {
    let [and_w, ldr_w] = encode_and_mask_pht_load(rt, masked_reg, idx_reg);
    push_word(code, and_w);
    push_word(code, ldr_w);
    8
}

/// Emits a Monocle `AndMaskPht` 64-bit masked store (`and; str`, 8 bytes).
pub fn emit_and_mask_pht_store(
    code: &mut cap::Vec<u8>,
    rt: u8,
    masked_reg: u8,
    idx_reg: u8,
) -> usize using alloc: Alloc<'_> {
    let [and_w, str_w] = encode_and_mask_pht_store(rt, masked_reg, idx_reg);
    push_word(code, and_w);
    push_word(code, str_w);
    8
}

enum TenantAccess {
    Load(u8),
    Store(u8),
}

fn emit_tenant_access(
    code: &mut cap::Vec<u8>,
    mode: SpectreMitigationMode,
    access: TenantAccess,
    masked_reg: u8,
    idx_reg: u8,
    oob_trap_rel_words: i32,
) -> usize using alloc: Alloc<'_> {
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
            let word = match access {
                TenantAccess::Load(rt) => encode_ldr_reg64_base(rt, masked_reg),
                TenantAccess::Store(rt) => encode_str_reg64_base(rt, masked_reg),
            };
            let branch = encode_b_cond(COND_HS, oob_trap_rel_words);
            push_word(code, encode_cmp_slice_len(masked_reg));
            push_word(code, branch);
            push_word(code, encode_csel_x(masked_reg, masked_reg, 31, COND_LO));
            push_word(code, CSDB);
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
pub fn emit_tenant_load(
    code: &mut cap::Vec<u8>,
    mode: SpectreMitigationMode,
    rt: u8,
    masked_reg: u8,
    idx_reg: u8,
    oob_trap_rel_words: i32,
) -> usize using alloc: Alloc<'_> {
    emit_tenant_access(code, mode, TenantAccess::Load(rt), masked_reg, idx_reg, oob_trap_rel_words)
}

/// Emits a hardened 64-bit tenant slice store under `mode`.
///
/// - [`SpectreMitigationMode::Uxtw4GiB`]: 4 bytes (`str Xt, [x26, W<idx_reg>, uxtw]`).
/// - [`SpectreMitigationMode::AndMaskPht`]: 8 bytes (`and X<masked_reg>, X<idx_reg>, x25; str`).
/// - [`SpectreMitigationMode::CselSlh`]: 20 bytes (`cmp X<masked_reg>, x24; b.hs #oob; csel; csdb; str`).
pub fn emit_tenant_store(
    code: &mut cap::Vec<u8>,
    mode: SpectreMitigationMode,
    rt: u8,
    masked_reg: u8,
    idx_reg: u8,
    oob_trap_rel_words: i32,
) -> usize using alloc: Alloc<'_> {
    emit_tenant_access(code, mode, TenantAccess::Store(rt), masked_reg, idx_reg, oob_trap_rel_words)
}

#[cfg(test)]
mod tests {
    use super::{
        SFI_SLICE_BASE_REG, encode_and_mask_pht_load, encode_and_mask_pht_store,
        encode_ldr_uxtw_base, tenant_reg,
    };

    #[test]
    fn tenant_registers_exclude_pinned_state_and_keep_zero_offsets() {
        for reg in 0..=u8::MAX {
            assert_eq!(tenant_reg(reg), reg < 32 && !matches!(reg, 23..=27 | 30));
        }
        assert_eq!(encode_ldr_uxtw_base(1, 31), 0xf87f_4b41);
        assert_eq!(encode_and_mask_pht_load(1, 1, 0), [0x8a19_0001, 0xf861_6b41]);
    }

    #[test]
    #[should_panic]
    fn tenant_load_cannot_replace_slice_base() {
        encode_ldr_uxtw_base(SFI_SLICE_BASE_REG, 0);
    }

    #[test]
    #[should_panic]
    fn masked_access_cannot_discard_offset() {
        encode_and_mask_pht_load(1, 31, 0);
    }

    #[test]
    #[should_panic]
    fn masked_store_cannot_replace_fuel() {
        encode_and_mask_pht_store(0, 27, 1);
    }

    #[test]
    #[should_panic]
    fn masked_store_cannot_destroy_its_source() {
        encode_and_mask_pht_store(1, 1, 0);
    }
}
