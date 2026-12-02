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

/// Encodes a 64-bit ARM64 `CSEL Xd, Xn, Xm, cond` instruction (`sf=1`, ARM ARM C6.2.68).
///
/// `rd`, `rn`, `rm` are general-purpose register indices `0..=31` (`31 == xzr`), and `cond` is a
/// 4-bit ARM64 condition code (`0..=15`, e.g., `0b0011` = `LO` / unsigned `<`).
#[inline]
pub const fn encode_csel_x(rd: u8, rn: u8, rm: u8, cond: u8) -> u32 {
    0x9A80_0000
        | (((rm as u32) & 0x1f) << 16)
        | (((cond as u32) & 0x0f) << 12)
        | (((rn as u32) & 0x1f) << 5)
        | ((rd as u32) & 0x1f)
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
}
