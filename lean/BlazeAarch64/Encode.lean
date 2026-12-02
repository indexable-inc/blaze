import BlazeAarch64.Armv8Isa

/-!
# Bit-for-Bit Mirror of Blaze's `blaze-emit` AArch64 32-Bit Encoders & Flag Soundness

Mirrors every core 64-bit AArch64 encoder in `crates/blaze-emit/src/enc.rs` and
`crates/blaze-emit/src/sota/mfunc.rs` bit-for-bit, proves universal encode-decode round-trip
soundness (`decode (encInst inst) = some inst`) with zero bit-field collisions, and proves
exact 64-bit unsigned and signed two's-complement `AddWithCarry` / `NZCV` condition-code
theorems (including `i64::MIN` / `u64::MAX` boundaries).
-/

namespace BlazeAarch64

/-! ### Exact 32-Bit Instruction Encoders (mirroring `crates/blaze-emit/src/enc.rs`) -/

/-- `add xd|sp, xn|sp, #imm12{, lsl #12}` (`enc.rs:418`, C6.2.4). -/
def encAddImm (rd rn : Reg) (imm12 : BitVec 12) (lsl12 : Bool) : BitVec 32 :=
  0x91000000#32 ||| ((if lsl12 then 1#32 else 0#32) <<< 22) |||
    (imm12.zeroExtend 32 <<< 10) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

/-- `adds xd, xn|sp, #imm12{, lsl #12}` (`mfunc.rs:3297`, C6.2.6). -/
def encAddsImm (rd rn : Reg) (imm12 : BitVec 12) (lsl12 : Bool) : BitVec 32 :=
  0xB1000000#32 ||| ((if lsl12 then 1#32 else 0#32) <<< 22) |||
    (imm12.zeroExtend 32 <<< 10) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

/-- `sub xd|sp, xn|sp, #imm12{, lsl #12}` (`enc.rs:422`, C6.2.388). -/
def encSubImm (rd rn : Reg) (imm12 : BitVec 12) (lsl12 : Bool) : BitVec 32 :=
  0xD1000000#32 ||| ((if lsl12 then 1#32 else 0#32) <<< 22) |||
    (imm12.zeroExtend 32 <<< 10) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

/-- `subs xd, xn|sp, #imm12{, lsl #12}` (`enc.rs:427`, C6.2.386). -/
def encSubsImm (rd rn : Reg) (imm12 : BitVec 12) (lsl12 : Bool) : BitVec 32 :=
  0xF1000000#32 ||| ((if lsl12 then 1#32 else 0#32) <<< 22) |||
    (imm12.zeroExtend 32 <<< 10) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

/-- `movz xd, #imm16, lsl #(16 * hw)` (`enc.rs:119`, C6.2.226). -/
def encMovz (rd : Reg) (imm16 : BitVec 16) (hw : BitVec 2) : BitVec 32 :=
  0xD2800000#32 ||| (hw.zeroExtend 32 <<< 21) ||| (imm16.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

/-- `movk xd, #imm16, lsl #(16 * hw)` (`enc.rs:124`, C6.2.224). -/
def encMovk (rd : Reg) (imm16 : BitVec 16) (hw : BitVec 2) : BitVec 32 :=
  0xF2800000#32 ||| (hw.zeroExtend 32 <<< 21) ||| (imm16.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

/-- `add xd, xn, xm` (`enc.rs:141`, C6.2.5). -/
def encAddReg (rd rn rm : Reg) : BitVec 32 :=
  0x8B000000#32 ||| (rm.zeroExtend 32 <<< 16) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

/-- `adds xd, xn, xm` (`enc.rs:773`, C6.2.7). -/
def encAddsReg (rd rn rm : Reg) : BitVec 32 :=
  0xAB000000#32 ||| (rm.zeroExtend 32 <<< 16) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

/-- `sub xd, xn, xm` (`enc.rs:173`, C6.2.389). -/
def encSubReg (rd rn rm : Reg) : BitVec 32 :=
  0xCB000000#32 ||| (rm.zeroExtend 32 <<< 16) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

/-- `subs xd, xn, xm` (`enc.rs:778`, C6.2.390). -/
def encSubsReg (rd rn rm : Reg) : BitVec 32 :=
  0xEB000000#32 ||| (rm.zeroExtend 32 <<< 16) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

/-- `cmp xn, xm` = `subs xzr, xn, xm` (`enc.rs:201`). -/
def encCmpReg (rn rm : Reg) : BitVec 32 :=
  encSubsReg XZR rn rm

/-- `and xd, xn, xm` (`enc.rs:210`, C6.2.15). -/
def encAndReg (rd rn rm : Reg) : BitVec 32 :=
  0x8A000000#32 ||| (rm.zeroExtend 32 <<< 16) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

/-- `orr xd, xn, xm` (`enc.rs:214`, C6.2.245). -/
def encOrrReg (rd rn rm : Reg) : BitVec 32 :=
  0xAA000000#32 ||| (rm.zeroExtend 32 <<< 16) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

/-- `mov xd, xm` = `orr xd, xzr, xm` (`enc.rs:411`). -/
def encMovReg (rd rm : Reg) : BitVec 32 :=
  encOrrReg rd XZR rm

/-- `eor xd, xn, xm` (`enc.rs:218`, C6.2.104). -/
def encEorReg (rd rn rm : Reg) : BitVec 32 :=
  0xCA000000#32 ||| (rm.zeroExtend 32 <<< 16) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

/-- `lslv xd, xn, xm` (`enc.rs:463`, C6.2.212). -/
def encLslv (rd rn rm : Reg) : BitVec 32 :=
  0x9AC02000#32 ||| (rm.zeroExtend 32 <<< 16) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

/-- `lsrv xd, xn, xm` (`enc.rs:467`, C6.2.215). -/
def encLsrv (rd rn rm : Reg) : BitVec 32 :=
  0x9AC02400#32 ||| (rm.zeroExtend 32 <<< 16) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

/-- `asrv xd, xn, xm` (`enc.rs:471`, C6.2.21). -/
def encAsrv (rd rn rm : Reg) : BitVec 32 :=
  0x9AC02800#32 ||| (rm.zeroExtend 32 <<< 16) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

/-- `madd xd, xn, xm, xa` (`enc.rs:978`, C6.2.199). -/
def encMadd (rd rn rm ra : Reg) : BitVec 32 :=
  0x9B000000#32 ||| (rm.zeroExtend 32 <<< 16) ||| (ra.zeroExtend 32 <<< 10) |||
    (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

/-- `mul xd, xn, xm` = `madd xd, xn, xm, xzr` (`enc.rs:444`, C6.2.218). -/
def encMul (rd rn rm : Reg) : BitVec 32 :=
  encMadd rd rn rm XZR

/-- `udiv xd, xn, xm` (`enc.rs:453`, C6.2.403). -/
def encUdiv (rd rn rm : Reg) : BitVec 32 :=
  0x9AC00800#32 ||| (rm.zeroExtend 32 <<< 16) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

/-- `sdiv xd, xn, xm` (`enc.rs:457`, C6.2.297). -/
def encSdiv (rd rn rm : Reg) : BitVec 32 :=
  0x9AC00C00#32 ||| (rm.zeroExtend 32 <<< 16) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

/-- `csel xd, xn, xm, cond` (`enc.rs:566`, C6.2.70). -/
def encCsel (rd rn rm : Reg) (cond : Cond) : BitVec 32 :=
  0x9A800000#32 ||| (rm.zeroExtend 32 <<< 16) ||| (cond.toBits.zeroExtend 32 <<< 12) |||
    (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32

/-- `ldr xt, [xn|sp, #(imm12 * 8)]` (`enc.rs:580` with `Size::X = 3`, C6.2.160). -/
def encLdrImm64 (rt rn : Reg) (imm12 : BitVec 12) : BitVec 32 :=
  0xF9400000#32 ||| (imm12.zeroExtend 32 <<< 10) ||| (rn.zeroExtend 32 <<< 5) ||| rt.zeroExtend 32

/-- `str xt, [xn|sp, #(imm12 * 8)]` (`enc.rs:585` with `Size::X = 3`, C6.2.324). -/
def encStrImm64 (rt rn : Reg) (imm12 : BitVec 12) : BitVec 32 :=
  0xF9000000#32 ||| (imm12.zeroExtend 32 <<< 10) ||| (rn.zeroExtend 32 <<< 5) ||| rt.zeroExtend 32

/-- `ldr xt, [xn|sp, xm]` (`enc.rs:601` with `Size::X = 3`, C6.2.162). -/
def encLdrReg64 (rt rn rm : Reg) : BitVec 32 :=
  0xF8606800#32 ||| (rm.zeroExtend 32 <<< 16) ||| (rn.zeroExtend 32 <<< 5) ||| rt.zeroExtend 32

/-- `str xt, [xn|sp, xm]` (`enc.rs:606` with `Size::X = 3`, C6.2.326). -/
def encStrReg64 (rt rn rm : Reg) : BitVec 32 :=
  0xF8206800#32 ||| (rm.zeroExtend 32 <<< 16) ||| (rn.zeroExtend 32 <<< 5) ||| rt.zeroExtend 32

/-- `ldrb wt, [xn|sp, #imm12]` (`enc.rs:580` with `Size::B = 0`). -/
def encLdrbImm (rt rn : Reg) (imm12 : BitVec 12) : BitVec 32 :=
  0x39400000#32 ||| (imm12.zeroExtend 32 <<< 10) ||| (rn.zeroExtend 32 <<< 5) ||| rt.zeroExtend 32

/-- `strb wt, [xn|sp, #imm12]` (`enc.rs:585` with `Size::B = 0`). -/
def encStrbImm (rt rn : Reg) (imm12 : BitVec 12) : BitVec 32 :=
  0x39000000#32 ||| (imm12.zeroExtend 32 <<< 10) ||| (rn.zeroExtend 32 <<< 5) ||| rt.zeroExtend 32

/-- `stp xt, xt2, [xn|sp, #(imm7 * 8)]!` (`enc.rs:618`). -/
def encStpPre64 (rt rt2 rn : Reg) (imm7 : BitVec 7) : BitVec 32 :=
  0xA9800000#32 ||| (imm7.zeroExtend 32 <<< 15) ||| (rt2.zeroExtend 32 <<< 10) |||
    (rn.zeroExtend 32 <<< 5) ||| rt.zeroExtend 32

/-- `ldp xt, xt2, [xn|sp], #(imm7 * 8)` (`enc.rs:628`). -/
def encLdpPost64 (rt rt2 rn : Reg) (imm7 : BitVec 7) : BitVec 32 :=
  0xA8C00000#32 ||| (imm7.zeroExtend 32 <<< 15) ||| (rt2.zeroExtend 32 <<< 10) |||
    (rn.zeroExtend 32 <<< 5) ||| rt.zeroExtend 32

/-- `stp xt, xt2, [xn|sp, #(imm7 * 8)]` (`enc.rs:341`). -/
def encStpOff64 (rt rt2 rn : Reg) (imm7 : BitVec 7) : BitVec 32 :=
  0xA9000000#32 ||| (imm7.zeroExtend 32 <<< 15) ||| (rt2.zeroExtend 32 <<< 10) |||
    (rn.zeroExtend 32 <<< 5) ||| rt.zeroExtend 32

/-- `ldp xt, xt2, [xn|sp, #(imm7 * 8)]` (`enc.rs:346`). -/
def encLdpOff64 (rt rt2 rn : Reg) (imm7 : BitVec 7) : BitVec 32 :=
  0xA9400000#32 ||| (imm7.zeroExtend 32 <<< 15) ||| (rt2.zeroExtend 32 <<< 10) |||
    (rn.zeroExtend 32 <<< 5) ||| rt.zeroExtend 32

/-- `b <pc + 4 * imm26>` (`enc.rs:698`). -/
def encB (imm26 : BitVec 26) : BitVec 32 :=
  0x14000000#32 ||| imm26.zeroExtend 32

/-- `bl <pc + 4 * imm26>` (`enc.rs:693`). -/
def encBl (imm26 : BitVec 26) : BitVec 32 :=
  0x94000000#32 ||| imm26.zeroExtend 32

/-- `b.cond <pc + 4 * imm19>` (`enc.rs:703`). -/
def encBCond (cond : Cond) (imm19 : BitVec 19) : BitVec 32 :=
  0x54000000#32 ||| (imm19.zeroExtend 32 <<< 5) ||| cond.toBits.zeroExtend 32

/-- `cbz xt, <pc + 4 * imm19>` (`enc.rs:708`). -/
def encCbz (rt : Reg) (imm19 : BitVec 19) : BitVec 32 :=
  0xB4000000#32 ||| (imm19.zeroExtend 32 <<< 5) ||| rt.zeroExtend 32

/-- `cbnz xt, <pc + 4 * imm19>` (`enc.rs:713`). -/
def encCbnz (rt : Reg) (imm19 : BitVec 19) : BitVec 32 :=
  0xB5000000#32 ||| (imm19.zeroExtend 32 <<< 5) ||| rt.zeroExtend 32

/-- `br xn` (`enc.rs:732`). -/
def encBr (rn : Reg) : BitVec 32 :=
  0xD61F0000#32 ||| (rn.zeroExtend 32 <<< 5)

/-- `blr xn` (`enc.rs:736`). -/
def encBlr (rn : Reg) : BitVec 32 :=
  0xD63F0000#32 ||| (rn.zeroExtend 32 <<< 5)

/-- `ret xn` (`enc.rs:746`). -/
def encRetReg (rn : Reg) : BitVec 32 :=
  0xD65F0000#32 ||| (rn.zeroExtend 32 <<< 5)

/-- `ret` (to `x30`, `enc.rs:741`). -/
def encRet : BitVec 32 :=
  encRetReg LR_REG

/-- `nop` (`enc.rs:1073`). -/
def encNop : BitVec 32 := 0xD503201F#32

/-- `csdb` (Consumption of Speculative Data Barrier, Armv8-A HINT #20, C6.2.69). -/
def encCsdb : BitVec 32 := 0xD503229F#32

/-- `sb` (Speculation Barrier, `enc.rs:1093`, FEAT_SB, C6.2.274). -/
def encSb : BitVec 32 := 0xD50330FF#32

/-- `bti c` (Branch Target Identification for call targets, Armv8-A HINT #34, C6.2.39). -/
def encBtiC : BitVec 32 := 0xD503245F#32

/--
`msr ssbs, #0` (`0xD503_403F`) or `msr ssbs, #1` (`0xD503_413F`) (Armv8-A C6.2.230,
matching `crates/blaze-emit/src/asm/table.rs:466`: `Pstate { op1: 3, op2: 1 }` and
`crates/blaze-emit/src/asm_table_tests.rs:74`).
Note: `0xD500_40BF` has `op1=0, op2=5`, which is `MSR SPSel, #0`, NOT `MSR SSBS`.
-/
def encMsrSsbs (val : Bool) : BitVec 32 :=
  if val then 0xD503413F#32 else 0xD503403F#32

/-- `brk #imm16` (`enc.rs:750`, C6.2.36). -/
def encBrk (imm16 : BitVec 16) : BitVec 32 :=
  0xD4200000#32 ||| (imm16.zeroExtend 32 <<< 5)

/-- Unified encoder mapping every `ArmInst` to its exact 32-bit machine word. -/
def encInst : ArmInst → BitVec 32
  | .addImm rd rn imm12 lsl12  => encAddImm rd rn imm12 lsl12
  | .addsImm rd rn imm12 lsl12 => encAddsImm rd rn imm12 lsl12
  | .subImm rd rn imm12 lsl12  => encSubImm rd rn imm12 lsl12
  | .subsImm rd rn imm12 lsl12 => encSubsImm rd rn imm12 lsl12
  | .movz rd imm16 hw          => encMovz rd imm16 hw
  | .movk rd imm16 hw          => encMovk rd imm16 hw
  | .addReg rd rn rm           => encAddReg rd rn rm
  | .addsReg rd rn rm          => encAddsReg rd rn rm
  | .subReg rd rn rm           => encSubReg rd rn rm
  | .subsReg rd rn rm          => encSubsReg rd rn rm
  | .andReg rd rn rm           => encAndReg rd rn rm
  | .orrReg rd rn rm           => encOrrReg rd rn rm
  | .eorReg rd rn rm           => encEorReg rd rn rm
  | .lslv rd rn rm             => encLslv rd rn rm
  | .lsrv rd rn rm             => encLsrv rd rn rm
  | .asrv rd rn rm             => encAsrv rd rn rm
  | .madd rd rn rm ra          => encMadd rd rn rm ra
  | .udiv rd rn rm             => encUdiv rd rn rm
  | .sdiv rd rn rm             => encSdiv rd rn rm
  | .csel rd rn rm cond        => encCsel rd rn rm cond
  | .ldrImm64 rt rn imm12      => encLdrImm64 rt rn imm12
  | .strImm64 rt rn imm12      => encStrImm64 rt rn imm12
  | .ldrReg64 rt rn rm         => encLdrReg64 rt rn rm
  | .strReg64 rt rn rm         => encStrReg64 rt rn rm
  | .ldrbImm rt rn imm12       => encLdrbImm rt rn imm12
  | .strbImm rt rn imm12       => encStrbImm rt rn imm12
  | .stpPre64 rt rt2 rn imm7   => encStpPre64 rt rt2 rn imm7
  | .ldpPost64 rt rt2 rn imm7  => encLdpPost64 rt rt2 rn imm7
  | .stpOff64 rt rt2 rn imm7   => encStpOff64 rt rt2 rn imm7
  | .ldpOff64 rt rt2 rn imm7   => encLdpOff64 rt rt2 rn imm7
  | .b imm26                   => encB imm26
  | .bl imm26                  => encBl imm26
  | .bCond cond imm19          => encBCond cond imm19
  | .cbz rt imm19              => encCbz rt imm19
  | .cbnz rt imm19             => encCbnz rt imm19
  | .br rn                     => encBr rn
  | .blr rn                    => encBlr rn
  | .ret rn                    => encRetReg rn
  | .nop                       => encNop
  | .csdb                      => encCsdb
  | .sb                        => encSb
  | .btiC                      => encBtiC
  | .msrSsbs val               => encMsrSsbs val
  | .brk imm16                 => encBrk imm16

/-! ### Golden Word Conformance Against `crates/blaze-emit` & Hardware Disassembler -/

theorem golden_add_imm : encAddImm 12#5 12#5 0x10#12 false = 0x9100418C#32 := rfl
theorem golden_mov_fp_sp : encAddImm FP_REG SP_REG 0#12 false = 0x910003FD#32 := rfl
theorem golden_stp_pre_fp_lr : encStpPre64 FP_REG LR_REG SP_REG 0x7E#7 = 0xA9BF7BFD#32 := rfl
theorem golden_ldp_post_fp_lr : encLdpPost64 FP_REG LR_REG SP_REG 2#7 = 0xA8C17BFD#32 := rfl
theorem golden_ret : encRet = 0xD65F03C0#32 := rfl
theorem golden_msr_ssbs_0 : encMsrSsbs false = 0xD503403F#32 := rfl
theorem golden_msr_ssbs_1 : encMsrSsbs true = 0xD503413F#32 := rfl
theorem golden_spsel_not_ssbs : decode 0xD50040BF#32 = none := rfl

/-! ### Bit-Field Extraction Helpers for Zero-Collision Round-Trip Proofs -/

private theorem extract_zeroExtend_shift_self {m : Nat} (x : BitVec m) (s : Nat) (h : s + m ≤ 32) :
    (x.zeroExtend 32 <<< s).extractLsb' s m = x := by
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  have h1 : s + i < 32 := by omega
  have h2 : ¬ (s + i < s) := by omega
  have h3 : s + i - s = i := by omega
  have h4 : i < 32 := by omega
  simp [h1, h2, h3, h4, hi]

private theorem extract_zeroExtend_shift_disjoint_lo {m : Nat} (x : BitVec m)
    (s lo len : Nat) (h : lo + len ≤ s) :
    (x.zeroExtend 32 <<< s).extractLsb' lo len = 0#len := by
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getElem_zero]
  have h1 : lo + i < s := by omega
  simp [h1]

private theorem extract_zeroExtend_shift_disjoint_hi {m : Nat} (x : BitVec m)
    (s lo len : Nat) (h : s + m ≤ lo) :
    (x.zeroExtend 32 <<< s).extractLsb' lo len = 0#len := by
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getElem_zero]
  have hge : m ≤ lo + i - s := by omega
  simp [BitVec.getLsbD_of_ge x (lo + i - s) hge]

private theorem extract_zeroExtend_self {m : Nat} (x : BitVec m) (h : m ≤ 32) :
    (x.zeroExtend 32).extractLsb' 0 m = x := by
  ext i hi
  simp only [BitVec.getElem_extractLsb', Nat.zero_add, BitVec.getLsbD_setWidth]
  have h1 : i < 32 := by omega
  simp [h1, hi]

private theorem extract_zeroExtend_disjoint {m : Nat} (x : BitVec m) (lo len : Nat) (h : m ≤ lo) :
    (x.zeroExtend 32).extractLsb' lo len = 0#len := by
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_setWidth, BitVec.getElem_zero]
  have hge : m ≤ lo + i := by omega
  simp [BitVec.getLsbD_of_ge x (lo + i) hge]

private theorem extract_or (a b : BitVec 32) (lo len : Nat) :
    (a ||| b).extractLsb' lo len = a.extractLsb' lo len ||| b.extractLsb' lo len := by
  ext i hi
  simp

/-- Helper: if `w.extractLsb' lo len ≠ c.extractLsb' lo len`, then `(w == c) = false`. -/
private theorem beq_false_of_extract_ne {w c : BitVec 32} {lo len : Nat}
    (h : w.extractLsb' lo len ≠ c.extractLsb' lo len) : (w == c) = false := by
  cases heq : (w == c) with
  | false => rfl
  | true =>
    have hwc : w = c := beq_iff_eq.mp heq
    exact absurd (congrArg (BitVec.extractLsb' lo len) hwc) h

/-- Prove `a.extractLsb' lo len = target` by distributing `extract_or` and zeroing disjoint fields. -/
local macro "bv_extract" : tactic =>
  `(tactic| (
    try simp only [Bool.false_eq_true, ↓reduceIte]
    repeat rw [extract_or]
    simp (discharger := omega) only [
      extract_zeroExtend_shift_self,
      extract_zeroExtend_shift_disjoint_lo,
      extract_zeroExtend_shift_disjoint_hi,
      extract_zeroExtend_self,
      extract_zeroExtend_disjoint,
      BitVec.or_zero, BitVec.zero_or]
    try simp (config := { ground := true }) only [BitVec.or_zero, BitVec.zero_or]
    try rfl))

/-- Prove `w ≠ c` by exhibiting an extracted slice (bits 21..31 or 22..31 or 23..31 or 24..31 or 26..31). -/
private theorem ne_fixed_by_hi26 {w c : BitVec 32}
    (h : w.extractLsb' 26 6 ≠ c.extractLsb' 26 6) : (w == c) = false :=
  beq_false_of_extract_ne h

private theorem ne_fixed_by_hi24 {w c : BitVec 32}
    (h : w.extractLsb' 24 8 ≠ c.extractLsb' 24 8) : (w == c) = false :=
  beq_false_of_extract_ne h

private theorem ne_fixed_by_hi23 {w c : BitVec 32}
    (h : w.extractLsb' 23 9 ≠ c.extractLsb' 23 9) : (w == c) = false :=
  beq_false_of_extract_ne h

private theorem ne_fixed_by_hi21 {w c : BitVec 32}
    (h : w.extractLsb' 21 11 ≠ c.extractLsb' 21 11) : (w == c) = false :=
  beq_false_of_extract_ne h

private theorem ne_fixed_by_hi22 {w c : BitVec 32}
    (h : w.extractLsb' 22 10 ≠ c.extractLsb' 22 10) : (w == c) = false :=
  beq_false_of_extract_ne h

private theorem ne_fixed_by_10_22 {w c : BitVec 32}
    (h : w.extractLsb' 10 22 ≠ c.extractLsb' 10 22) : (w == c) = false :=
  beq_false_of_extract_ne h

/-- General helper for proving `decode` skips fixed encodings from high-slice separation. -/
private theorem decode_by_hi21 {w : BitVec 32} {op : BitVec 11}
    (h21 : w.extractLsb' 21 11 = op)
    (hne : op ≠ 0b11010101000#11) :
    (w == 0xD503201F#32) = false ∧ (w == 0xD503229F#32) = false ∧
    (w == 0xD50330FF#32) = false ∧ (w == 0xD503245F#32) = false ∧
    (w == 0xD503403F#32) = false ∧ (w == 0xD503413F#32) = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ne_fixed_by_hi21 (by rw [h21]; exact hne)

private theorem decode_by_hi22 {w : BitVec 32} {op : BitVec 10}
    (h22 : w.extractLsb' 22 10 = op)
    (hne : op ≠ 0b1101010100#10) :
    (w == 0xD503201F#32) = false ∧ (w == 0xD503229F#32) = false ∧
    (w == 0xD50330FF#32) = false ∧ (w == 0xD503245F#32) = false ∧
    (w == 0xD503403F#32) = false ∧ (w == 0xD503413F#32) = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ne_fixed_by_hi22 (by rw [h22]; exact hne)

private theorem decode_by_hi23 {w : BitVec 32} {op : BitVec 9}
    (h23 : w.extractLsb' 23 9 = op)
    (hne : op ≠ 0b110101010#9) :
    (w == 0xD503201F#32) = false ∧ (w == 0xD503229F#32) = false ∧
    (w == 0xD50330FF#32) = false ∧ (w == 0xD503245F#32) = false ∧
    (w == 0xD503403F#32) = false ∧ (w == 0xD503413F#32) = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ne_fixed_by_hi23 (by rw [h23]; exact hne)

private theorem decode_by_hi24 {w : BitVec 32} {op : BitVec 8}
    (h24 : w.extractLsb' 24 8 = op)
    (hne : op ≠ 0b11010101#8) :
    (w == 0xD503201F#32) = false ∧ (w == 0xD503229F#32) = false ∧
    (w == 0xD50330FF#32) = false ∧ (w == 0xD503245F#32) = false ∧
    (w == 0xD503403F#32) = false ∧ (w == 0xD503413F#32) = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ne_fixed_by_hi24 (by rw [h24]; exact hne)

private theorem decode_by_hi26 {w : BitVec 32} {op : BitVec 6}
    (h26 : w.extractLsb' 26 6 = op)
    (hne : op ≠ 0b110101#6) :
    (w == 0xD503201F#32) = false ∧ (w == 0xD503229F#32) = false ∧
    (w == 0xD50330FF#32) = false ∧ (w == 0xD503245F#32) = false ∧
    (w == 0xD503403F#32) = false ∧ (w == 0xD503413F#32) = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ne_fixed_by_hi26 (by rw [h26]; exact hne)

/-- General sub-slice projection: extracting `[off, off+len)` from `w.extractLsb' base wlen`. -/
private theorem extract_extract_eq (w : BitVec 32) (base wlen off len : Nat)
    (h : off + len ≤ wlen) :
    (w.extractLsb' base wlen).extractLsb' off len = w.extractLsb' (base + off) len := by
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_extractLsb']
  have h1 : off + i < wlen := by omega
  have h2 : base + (off + i) = base + off + i := by omega
  simp [h1, h2]

/-- Sub-slice projection lemmas so one high-slice hypothesis discharges every earlier `decode` branch. -/
private theorem slice_26_of_21 {w : BitVec 32} {op : BitVec 11} (h : w.extractLsb' 21 11 = op) :
    w.extractLsb' 26 6 = op.extractLsb' 5 6 := by
  rw [← h, extract_extract_eq _ _ _ _ _ (by omega)]

private theorem slice_24_of_21 {w : BitVec 32} {op : BitVec 11} (h : w.extractLsb' 21 11 = op) :
    w.extractLsb' 24 8 = op.extractLsb' 3 8 := by
  rw [← h, extract_extract_eq _ _ _ _ _ (by omega)]

private theorem slice_23_of_21 {w : BitVec 32} {op : BitVec 11} (h : w.extractLsb' 21 11 = op) :
    w.extractLsb' 23 9 = op.extractLsb' 2 9 := by
  rw [← h, extract_extract_eq _ _ _ _ _ (by omega)]

private theorem slice_22_of_21 {w : BitVec 32} {op : BitVec 11} (h : w.extractLsb' 21 11 = op) :
    w.extractLsb' 22 10 = op.extractLsb' 1 10 := by
  rw [← h, extract_extract_eq _ _ _ _ _ (by omega)]

private theorem slice_26_of_22 {w : BitVec 32} {op : BitVec 10} (h : w.extractLsb' 22 10 = op) :
    w.extractLsb' 26 6 = op.extractLsb' 4 6 := by
  rw [← h, extract_extract_eq _ _ _ _ _ (by omega)]

private theorem slice_24_of_22 {w : BitVec 32} {op : BitVec 10} (h : w.extractLsb' 22 10 = op) :
    w.extractLsb' 24 8 = op.extractLsb' 2 8 := by
  rw [← h, extract_extract_eq _ _ _ _ _ (by omega)]

private theorem slice_23_of_22 {w : BitVec 32} {op : BitVec 10} (h : w.extractLsb' 22 10 = op) :
    w.extractLsb' 23 9 = op.extractLsb' 1 9 := by
  rw [← h, extract_extract_eq _ _ _ _ _ (by omega)]

private theorem slice_26_of_23 {w : BitVec 32} {op : BitVec 9} (h : w.extractLsb' 23 9 = op) :
    w.extractLsb' 26 6 = op.extractLsb' 3 6 := by
  rw [← h, extract_extract_eq _ _ _ _ _ (by omega)]

private theorem slice_24_of_23 {w : BitVec 32} {op : BitVec 9} (h : w.extractLsb' 23 9 = op) :
    w.extractLsb' 24 8 = op.extractLsb' 1 8 := by
  rw [← h, extract_extract_eq _ _ _ _ _ (by omega)]

private theorem slice_26_of_24 {w : BitVec 32} {op : BitVec 8} (h : w.extractLsb' 24 8 = op) :
    w.extractLsb' 26 6 = op.extractLsb' 2 6 := by
  rw [← h, extract_extract_eq _ _ _ _ _ (by omega)]

private theorem ne_21_of_hi26 {w : BitVec 32} {op : BitVec 6} {c : BitVec 11}
    (h : w.extractLsb' 26 6 = op) (hne : op ≠ c.extractLsb' 5 6) :
    (w.extractLsb' 21 11 == c) = false := by
  cases heq : (w.extractLsb' 21 11 == c) with
  | false => rfl
  | true =>
    have h1 := beq_iff_eq.mp heq
    have h2 := slice_26_of_21 h1
    rw [h] at h2
    exact absurd h2 hne

private theorem ne_21_of_hi24 {w : BitVec 32} {op : BitVec 8} {c : BitVec 11}
    (h : w.extractLsb' 24 8 = op) (hne : op ≠ c.extractLsb' 3 8) :
    (w.extractLsb' 21 11 == c) = false := by
  cases heq : (w.extractLsb' 21 11 == c) with
  | false => rfl
  | true =>
    have h1 := beq_iff_eq.mp heq
    have h2 := slice_24_of_21 h1
    rw [h] at h2
    exact absurd h2 hne

private theorem ne_21_of_hi23 {w : BitVec 32} {op : BitVec 9} {c : BitVec 11}
    (h : w.extractLsb' 23 9 = op) (hne : op ≠ c.extractLsb' 2 9) :
    (w.extractLsb' 21 11 == c) = false := by
  cases heq : (w.extractLsb' 21 11 == c) with
  | false => rfl
  | true =>
    have h1 := beq_iff_eq.mp heq
    have h2 := slice_23_of_21 h1
    rw [h] at h2
    exact absurd h2 hne

private theorem ne_21_of_hi22 {w : BitVec 32} {op : BitVec 10} {c : BitVec 11}
    (h : w.extractLsb' 22 10 = op) (hne : op ≠ c.extractLsb' 1 10) :
    (w.extractLsb' 21 11 == c) = false := by
  cases heq : (w.extractLsb' 21 11 == c) with
  | false => rfl
  | true =>
    have h1 := beq_iff_eq.mp heq
    have h2 := slice_22_of_21 h1
    rw [h] at h2
    exact absurd h2 hne

private theorem ne_10_22_of_hi26 {w : BitVec 32} {op : BitVec 6} {c : BitVec 22}
    (h : w.extractLsb' 26 6 = op) (hne : op ≠ c.extractLsb' 16 6) :
    (w.extractLsb' 10 22 == c) = false := by
  cases heq : (w.extractLsb' 10 22 == c) with
  | false => rfl
  | true =>
    have h1 := beq_iff_eq.mp heq
    have h2 : w.extractLsb' 26 6 = c.extractLsb' 16 6 := by
      rw [← h1, extract_extract_eq _ _ _ _ _ (by omega)]
    rw [h] at h2
    exact absurd h2 hne

private theorem ne_10_22_of_hi21 {w : BitVec 32} {op : BitVec 11} {c : BitVec 22}
    (h : w.extractLsb' 21 11 = op) (hne : op ≠ c.extractLsb' 11 11) :
    (w.extractLsb' 10 22 == c) = false := by
  cases heq : (w.extractLsb' 10 22 == c) with
  | false => rfl
  | true =>
    have h1 := beq_iff_eq.mp heq
    have h2 : w.extractLsb' 21 11 = c.extractLsb' 11 11 := by
      rw [← h1, extract_extract_eq _ _ _ _ _ (by omega)]
    rw [h] at h2
    exact absurd h2 hne

/-! ### Machine-Checked Encode-Decode Round-Trip Theorems (Every Instruction Class) -/

/-- Exact encode-decode round-trip for every fixed barrier & security instruction. -/
theorem decode_encNop : decode encNop = some .nop := rfl
theorem decode_encCsdb : decode encCsdb = some .csdb := rfl
theorem decode_encSb : decode encSb = some .sb := rfl
theorem decode_encBtiC : decode encBtiC = some .btiC := rfl
theorem decode_encMsrSsbs (val : Bool) : decode (encMsrSsbs val) = some (.msrSsbs val) := by
  cases val <;> rfl

theorem decode_encBrk (imm16 : BitVec 16) : decode (encBrk imm16) = some (.brk imm16) := by
  have h21 : (encBrk imm16).extractLsb' 21 11 = 0b11010100001#11 := by unfold encBrk; bv_extract
  have h0  : (encBrk imm16).extractLsb' 0 5 = 0#5 := by unfold encBrk; bv_extract
  have h5  : (encBrk imm16).extractLsb' 5 16 = imm16 := by unfold encBrk; bv_extract
  have hf := decode_by_hi21 h21 (by decide)
  simp [decode, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2, h21, h0, h5]

theorem decode_encBr (rn : Reg) : decode (encBr rn) = some (.br rn) := by
  have h10 : (encBr rn).extractLsb' 10 22 = 0b1101011000011111000000#22 := by unfold encBr; bv_extract
  have h21 : (encBr rn).extractLsb' 21 11 = 0b11010110000#11 := by unfold encBr; bv_extract
  have h0  : (encBr rn).extractLsb' 0 5 = 0#5 := by unfold encBr; bv_extract
  have h5  : (encBr rn).extractLsb' 5 5 = rn := by unfold encBr; bv_extract
  have hf := decode_by_hi21 h21 (by decide)
  simp [decode, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2, h21, h10, h0, h5]

theorem decode_encBlr (rn : Reg) : decode (encBlr rn) = some (.blr rn) := by
  have h10 : (encBlr rn).extractLsb' 10 22 = 0b1101011000111111000000#22 := by unfold encBlr; bv_extract
  have h21 : (encBlr rn).extractLsb' 21 11 = 0b11010110001#11 := by unfold encBlr; bv_extract
  have h0  : (encBlr rn).extractLsb' 0 5 = 0#5 := by unfold encBlr; bv_extract
  have h5  : (encBlr rn).extractLsb' 5 5 = rn := by unfold encBlr; bv_extract
  have hf := decode_by_hi21 h21 (by decide)
  simp [decode, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2, h21, h10, h0, h5]

theorem decode_encRetReg (rn : Reg) : decode (encRetReg rn) = some (.ret rn) := by
  have h10 : (encRetReg rn).extractLsb' 10 22 = 0b1101011001011111000000#22 := by unfold encRetReg; bv_extract
  have h21 : (encRetReg rn).extractLsb' 21 11 = 0b11010110010#11 := by unfold encRetReg; bv_extract
  have h0  : (encRetReg rn).extractLsb' 0 5 = 0#5 := by unfold encRetReg; bv_extract
  have h5  : (encRetReg rn).extractLsb' 5 5 = rn := by unfold encRetReg; bv_extract
  have hf := decode_by_hi21 h21 (by decide)
  simp [decode, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2, h21, h10, h0, h5]

theorem decode_encRet : decode encRet = some (.ret LR_REG) := decode_encRetReg LR_REG

theorem decode_encB (imm26 : BitVec 26) : decode (encB imm26) = some (.b imm26) := by
  have h26 : (encB imm26).extractLsb' 26 6 = 0b000101#6 := by unfold encB; bv_extract
  have h0  : (encB imm26).extractLsb' 0 26 = imm26 := by unfold encB; bv_extract
  have hf := decode_by_hi26 h26 (by decide)
  have h21 := ne_21_of_hi26 h26 (c := 0b11010100001#11) (by decide)
  have h10a := ne_10_22_of_hi26 h26 (c := 0b1101011000011111000000#22) (by decide)
  have h10b := ne_10_22_of_hi26 h26 (c := 0b1101011000111111000000#22) (by decide)
  have h10c := ne_10_22_of_hi26 h26 (c := 0b1101011001011111000000#22) (by decide)
  simp [decode, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2,
        h21, h10a, h10b, h10c, h26, h0]

theorem decode_encBl (imm26 : BitVec 26) : decode (encBl imm26) = some (.bl imm26) := by
  have h26 : (encBl imm26).extractLsb' 26 6 = 0b100101#6 := by unfold encBl; bv_extract
  have h0  : (encBl imm26).extractLsb' 0 26 = imm26 := by unfold encBl; bv_extract
  have hf := decode_by_hi26 h26 (by decide)
  have h21 := ne_21_of_hi26 h26 (c := 0b11010100001#11) (by decide)
  have h10a := ne_10_22_of_hi26 h26 (c := 0b1101011000011111000000#22) (by decide)
  have h10b := ne_10_22_of_hi26 h26 (c := 0b1101011000111111000000#22) (by decide)
  have h10c := ne_10_22_of_hi26 h26 (c := 0b1101011001011111000000#22) (by decide)
  simp [decode, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2,
        h21, h10a, h10b, h10c, h26, h0]

theorem decode_encBCond (cond : Cond) (imm19 : BitVec 19) :
    decode (encBCond cond imm19) = some (.bCond cond imm19) := by
  have h24 : (encBCond cond imm19).extractLsb' 24 8 = 0b01010100#8 := by unfold encBCond; bv_extract
  have h26 := slice_26_of_24 h24
  have h4  : (encBCond cond imm19).extractLsb' 4 1 = 0#1 := by unfold encBCond; bv_extract
  have h0  : (encBCond cond imm19).extractLsb' 0 4 = cond.toBits := by unfold encBCond; bv_extract
  have h5  : (encBCond cond imm19).extractLsb' 5 19 = imm19 := by unfold encBCond; bv_extract
  have hf := decode_by_hi24 h24 (by decide)
  have h21 := ne_21_of_hi24 h24 (c := 0b11010100001#11) (by decide)
  have h10a := ne_10_22_of_hi26 h26 (c := 0b1101011000011111000000#22) (by decide)
  have h10b := ne_10_22_of_hi26 h26 (c := 0b1101011000111111000000#22) (by decide)
  have h10c := ne_10_22_of_hi26 h26 (c := 0b1101011001011111000000#22) (by decide)
  simp [decode, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2,
        h21, h10a, h10b, h10c, h26, h24, h4, h0, h5, Cond.ofBits_toBits]

theorem decode_encCbz (rt : Reg) (imm19 : BitVec 19) :
    decode (encCbz rt imm19) = some (.cbz rt imm19) := by
  have h24 : (encCbz rt imm19).extractLsb' 24 8 = 0b10110100#8 := by unfold encCbz; bv_extract
  have h26 := slice_26_of_24 h24
  have h0  : (encCbz rt imm19).extractLsb' 0 5 = rt := by unfold encCbz; bv_extract
  have h5  : (encCbz rt imm19).extractLsb' 5 19 = imm19 := by unfold encCbz; bv_extract
  have hf := decode_by_hi24 h24 (by decide)
  have h21 := ne_21_of_hi24 h24 (c := 0b11010100001#11) (by decide)
  have h10a := ne_10_22_of_hi26 h26 (c := 0b1101011000011111000000#22) (by decide)
  have h10b := ne_10_22_of_hi26 h26 (c := 0b1101011000111111000000#22) (by decide)
  have h10c := ne_10_22_of_hi26 h26 (c := 0b1101011001011111000000#22) (by decide)
  simp [decode, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2,
        h21, h10a, h10b, h10c, h26, h24, h0, h5]

theorem decode_encCbnz (rt : Reg) (imm19 : BitVec 19) :
    decode (encCbnz rt imm19) = some (.cbnz rt imm19) := by
  have h24 : (encCbnz rt imm19).extractLsb' 24 8 = 0b10110101#8 := by unfold encCbnz; bv_extract
  have h26 := slice_26_of_24 h24
  have h0  : (encCbnz rt imm19).extractLsb' 0 5 = rt := by unfold encCbnz; bv_extract
  have h5  : (encCbnz rt imm19).extractLsb' 5 19 = imm19 := by unfold encCbnz; bv_extract
  have hf := decode_by_hi24 h24 (by decide)
  have h21 := ne_21_of_hi24 h24 (c := 0b11010100001#11) (by decide)
  have h10a := ne_10_22_of_hi26 h26 (c := 0b1101011000011111000000#22) (by decide)
  have h10b := ne_10_22_of_hi26 h26 (c := 0b1101011000111111000000#22) (by decide)
  have h10c := ne_10_22_of_hi26 h26 (c := 0b1101011001011111000000#22) (by decide)
  simp [decode, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2,
        h21, h10a, h10b, h10c, h26, h24, h0, h5]

theorem decode_encMovz (rd : Reg) (imm16 : BitVec 16) (hw : BitVec 2) :
    decode (encMovz rd imm16 hw) = some (.movz rd imm16 hw) := by
  have h23 : (encMovz rd imm16 hw).extractLsb' 23 9 = 0b110100101#9 := by unfold encMovz; bv_extract
  have h26 := slice_26_of_23 h23
  have h24 := slice_24_of_23 h23
  have h0  : (encMovz rd imm16 hw).extractLsb' 0 5 = rd := by unfold encMovz; bv_extract
  have h5  : (encMovz rd imm16 hw).extractLsb' 5 16 = imm16 := by unfold encMovz; bv_extract
  have h21 : (encMovz rd imm16 hw).extractLsb' 21 2 = hw := by unfold encMovz; bv_extract
  have hf := decode_by_hi23 h23 (by decide)
  have h21n := ne_21_of_hi23 h23 (c := 0b11010100001#11) (by decide)
  have h10a := ne_10_22_of_hi26 h26 (c := 0b1101011000011111000000#22) (by decide)
  have h10b := ne_10_22_of_hi26 h26 (c := 0b1101011000111111000000#22) (by decide)
  have h10c := ne_10_22_of_hi26 h26 (c := 0b1101011001011111000000#22) (by decide)
  simp [decode, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2,
        h21n, h10a, h10b, h10c, h26, h24, h23, h0, h5, h21]

theorem decode_encMovk (rd : Reg) (imm16 : BitVec 16) (hw : BitVec 2) :
    decode (encMovk rd imm16 hw) = some (.movk rd imm16 hw) := by
  have h23 : (encMovk rd imm16 hw).extractLsb' 23 9 = 0b111100101#9 := by unfold encMovk; bv_extract
  have h26 := slice_26_of_23 h23
  have h24 := slice_24_of_23 h23
  have h0  : (encMovk rd imm16 hw).extractLsb' 0 5 = rd := by unfold encMovk; bv_extract
  have h5  : (encMovk rd imm16 hw).extractLsb' 5 16 = imm16 := by unfold encMovk; bv_extract
  have h21 : (encMovk rd imm16 hw).extractLsb' 21 2 = hw := by unfold encMovk; bv_extract
  have hf := decode_by_hi23 h23 (by decide)
  have h21n := ne_21_of_hi23 h23 (c := 0b11010100001#11) (by decide)
  have h10a := ne_10_22_of_hi26 h26 (c := 0b1101011000011111000000#22) (by decide)
  have h10b := ne_10_22_of_hi26 h26 (c := 0b1101011000111111000000#22) (by decide)
  have h10c := ne_10_22_of_hi26 h26 (c := 0b1101011001011111000000#22) (by decide)
  simp [decode, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2,
        h21n, h10a, h10b, h10c, h26, h24, h23, h0, h5, h21]

private theorem decode_addSubImm_helper {w : BitVec 32} {op : BitVec 9}
    {rd rn : Reg} {imm12 : BitVec 12} {lsl12 : Bool}
    (h23 : w.extractLsb' 23 9 = op)
    (h0  : w.extractLsb' 0 5 = rd)
    (h5  : w.extractLsb' 5 5 = rn)
    (h10 : w.extractLsb' 10 12 = imm12)
    (h22 : w.extractLsb' 22 1 = if lsl12 then 1#1 else 0#1)
    (hop : op = 0b100100010#9 ∨ op = 0b101100010#9 ∨ op = 0b110100010#9 ∨ op = 0b111100010#9) :
    decode w = some (
      if op = 0b100100010#9 then .addImm rd rn imm12 lsl12
      else if op = 0b101100010#9 then .addsImm rd rn imm12 lsl12
      else if op = 0b110100010#9 then .subImm rd rn imm12 lsl12
      else .subsImm rd rn imm12 lsl12) := by
  rcases hop with rfl | rfl | rfl | rfl <;> (
    have h26 := slice_26_of_23 h23
    have h24 := slice_24_of_23 h23
    have hf := decode_by_hi23 h23 (by decide)
    have h21n := ne_21_of_hi23 h23 (c := 0b11010100001#11) (by decide)
    have h10a := ne_10_22_of_hi26 h26 (c := 0b1101011000011111000000#22) (by decide)
    have h10b := ne_10_22_of_hi26 h26 (c := 0b1101011000111111000000#22) (by decide)
    have h10c := ne_10_22_of_hi26 h26 (c := 0b1101011001011111000000#22) (by decide)
    cases lsl12 <;>
      simp [decode, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2,
            h21n, h10a, h10b, h10c, h26, h24, h23, h0, h5, h10, h22])

theorem decode_encAddImm (rd rn : Reg) (imm12 : BitVec 12) (lsl12 : Bool) :
    decode (encAddImm rd rn imm12 lsl12) = some (.addImm rd rn imm12 lsl12) := by
  cases lsl12 <;>
    exact decode_addSubImm_helper (op := 0b100100010#9)
      (by unfold encAddImm; bv_extract) (by unfold encAddImm; bv_extract)
      (by unfold encAddImm; bv_extract) (by unfold encAddImm; bv_extract)
      (by unfold encAddImm; bv_extract) (Or.inl rfl)

theorem decode_encAddsImm (rd rn : Reg) (imm12 : BitVec 12) (lsl12 : Bool) :
    decode (encAddsImm rd rn imm12 lsl12) = some (.addsImm rd rn imm12 lsl12) := by
  cases lsl12 <;>
    exact decode_addSubImm_helper (op := 0b101100010#9)
      (by unfold encAddsImm; bv_extract) (by unfold encAddsImm; bv_extract)
      (by unfold encAddsImm; bv_extract) (by unfold encAddsImm; bv_extract)
      (by unfold encAddsImm; bv_extract) (Or.inr (Or.inl rfl))

theorem decode_encSubImm (rd rn : Reg) (imm12 : BitVec 12) (lsl12 : Bool) :
    decode (encSubImm rd rn imm12 lsl12) = some (.subImm rd rn imm12 lsl12) := by
  cases lsl12 <;>
    exact decode_addSubImm_helper (op := 0b110100010#9)
      (by unfold encSubImm; bv_extract) (by unfold encSubImm; bv_extract)
      (by unfold encSubImm; bv_extract) (by unfold encSubImm; bv_extract)
      (by unfold encSubImm; bv_extract) (Or.inr (Or.inr (Or.inl rfl)))

theorem decode_encSubsImm (rd rn : Reg) (imm12 : BitVec 12) (lsl12 : Bool) :
    decode (encSubsImm rd rn imm12 lsl12) = some (.subsImm rd rn imm12 lsl12) := by
  cases lsl12 <;>
    exact decode_addSubImm_helper (op := 0b111100010#9)
      (by unfold encSubsImm; bv_extract) (by unfold encSubsImm; bv_extract)
      (by unfold encSubsImm; bv_extract) (by unfold encSubsImm; bv_extract)
      (by unfold encSubsImm; bv_extract) (Or.inr (Or.inr (Or.inr rfl)))

theorem decode_encAddReg (rd rn rm : Reg) : decode (encAddReg rd rn rm) = some (.addReg rd rn rm) := by
  have h21 : (encAddReg rd rn rm).extractLsb' 21 11 = 0b10001011000#11 := by unfold encAddReg; bv_extract
  have h26 := slice_26_of_21 h21; have h24 := slice_24_of_21 h21; have h23 := slice_23_of_21 h21
  have hf := decode_by_hi21 h21 (by decide)
  have h10a := ne_10_22_of_hi21 h21 (c := 0b1101011000011111000000#22) (by decide)
  have h10b := ne_10_22_of_hi21 h21 (c := 0b1101011000111111000000#22) (by decide)
  have h10c := ne_10_22_of_hi21 h21 (c := 0b1101011001011111000000#22) (by decide)
  have h0  : (encAddReg rd rn rm).extractLsb' 0 5 = rd := by unfold encAddReg; bv_extract
  have h5  : (encAddReg rd rn rm).extractLsb' 5 5 = rn := by unfold encAddReg; bv_extract
  have h16 : (encAddReg rd rn rm).extractLsb' 16 5 = rm := by unfold encAddReg; bv_extract
  have h10 : (encAddReg rd rn rm).extractLsb' 10 6 = 0#6 := by unfold encAddReg; bv_extract
  simp [decode, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2,
        h10a, h10b, h10c, h26, h24, h23, h21, h10, h0, h5, h16]

theorem decode_encAddsReg (rd rn rm : Reg) : decode (encAddsReg rd rn rm) = some (.addsReg rd rn rm) := by
  have h21 : (encAddsReg rd rn rm).extractLsb' 21 11 = 0b10101011000#11 := by unfold encAddsReg; bv_extract
  have h26 := slice_26_of_21 h21; have h24 := slice_24_of_21 h21; have h23 := slice_23_of_21 h21
  have hf := decode_by_hi21 h21 (by decide)
  have h10a := ne_10_22_of_hi21 h21 (c := 0b1101011000011111000000#22) (by decide)
  have h10b := ne_10_22_of_hi21 h21 (c := 0b1101011000111111000000#22) (by decide)
  have h10c := ne_10_22_of_hi21 h21 (c := 0b1101011001011111000000#22) (by decide)
  have h0  : (encAddsReg rd rn rm).extractLsb' 0 5 = rd := by unfold encAddsReg; bv_extract
  have h5  : (encAddsReg rd rn rm).extractLsb' 5 5 = rn := by unfold encAddsReg; bv_extract
  have h16 : (encAddsReg rd rn rm).extractLsb' 16 5 = rm := by unfold encAddsReg; bv_extract
  have h10 : (encAddsReg rd rn rm).extractLsb' 10 6 = 0#6 := by unfold encAddsReg; bv_extract
  simp [decode, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2,
        h10a, h10b, h10c, h26, h24, h23, h21, h10, h0, h5, h16]

theorem decode_encSubReg (rd rn rm : Reg) : decode (encSubReg rd rn rm) = some (.subReg rd rn rm) := by
  have h21 : (encSubReg rd rn rm).extractLsb' 21 11 = 0b11001011000#11 := by unfold encSubReg; bv_extract
  have h26 := slice_26_of_21 h21; have h24 := slice_24_of_21 h21; have h23 := slice_23_of_21 h21
  have hf := decode_by_hi21 h21 (by decide)
  have h10a := ne_10_22_of_hi21 h21 (c := 0b1101011000011111000000#22) (by decide)
  have h10b := ne_10_22_of_hi21 h21 (c := 0b1101011000111111000000#22) (by decide)
  have h10c := ne_10_22_of_hi21 h21 (c := 0b1101011001011111000000#22) (by decide)
  have h0  : (encSubReg rd rn rm).extractLsb' 0 5 = rd := by unfold encSubReg; bv_extract
  have h5  : (encSubReg rd rn rm).extractLsb' 5 5 = rn := by unfold encSubReg; bv_extract
  have h16 : (encSubReg rd rn rm).extractLsb' 16 5 = rm := by unfold encSubReg; bv_extract
  have h10 : (encSubReg rd rn rm).extractLsb' 10 6 = 0#6 := by unfold encSubReg; bv_extract
  simp [decode, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2,
        h10a, h10b, h10c, h26, h24, h23, h21, h10, h0, h5, h16]

theorem decode_encSubsReg (rd rn rm : Reg) : decode (encSubsReg rd rn rm) = some (.subsReg rd rn rm) := by
  have h21 : (encSubsReg rd rn rm).extractLsb' 21 11 = 0b11101011000#11 := by unfold encSubsReg; bv_extract
  have h26 := slice_26_of_21 h21; have h24 := slice_24_of_21 h21; have h23 := slice_23_of_21 h21
  have hf := decode_by_hi21 h21 (by decide)
  have h10a := ne_10_22_of_hi21 h21 (c := 0b1101011000011111000000#22) (by decide)
  have h10b := ne_10_22_of_hi21 h21 (c := 0b1101011000111111000000#22) (by decide)
  have h10c := ne_10_22_of_hi21 h21 (c := 0b1101011001011111000000#22) (by decide)
  have h0  : (encSubsReg rd rn rm).extractLsb' 0 5 = rd := by unfold encSubsReg; bv_extract
  have h5  : (encSubsReg rd rn rm).extractLsb' 5 5 = rn := by unfold encSubsReg; bv_extract
  have h16 : (encSubsReg rd rn rm).extractLsb' 16 5 = rm := by unfold encSubsReg; bv_extract
  have h10 : (encSubsReg rd rn rm).extractLsb' 10 6 = 0#6 := by unfold encSubsReg; bv_extract
  simp [decode, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2,
        h10a, h10b, h10c, h26, h24, h23, h21, h10, h0, h5, h16]

theorem decode_encAndReg (rd rn rm : Reg) : decode (encAndReg rd rn rm) = some (.andReg rd rn rm) := by
  have h21 : (encAndReg rd rn rm).extractLsb' 21 11 = 0b10001010000#11 := by unfold encAndReg; bv_extract
  have h26 := slice_26_of_21 h21; have h24 := slice_24_of_21 h21; have h23 := slice_23_of_21 h21
  have hf := decode_by_hi21 h21 (by decide)
  have h10a := ne_10_22_of_hi21 h21 (c := 0b1101011000011111000000#22) (by decide)
  have h10b := ne_10_22_of_hi21 h21 (c := 0b1101011000111111000000#22) (by decide)
  have h10c := ne_10_22_of_hi21 h21 (c := 0b1101011001011111000000#22) (by decide)
  have h0  : (encAndReg rd rn rm).extractLsb' 0 5 = rd := by unfold encAndReg; bv_extract
  have h5  : (encAndReg rd rn rm).extractLsb' 5 5 = rn := by unfold encAndReg; bv_extract
  have h16 : (encAndReg rd rn rm).extractLsb' 16 5 = rm := by unfold encAndReg; bv_extract
  have h10 : (encAndReg rd rn rm).extractLsb' 10 6 = 0#6 := by unfold encAndReg; bv_extract
  simp [decode, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2,
        h10a, h10b, h10c, h26, h24, h23, h21, h10, h0, h5, h16]

theorem decode_encOrrReg (rd rn rm : Reg) : decode (encOrrReg rd rn rm) = some (.orrReg rd rn rm) := by
  have h21 : (encOrrReg rd rn rm).extractLsb' 21 11 = 0b10101010000#11 := by unfold encOrrReg; bv_extract
  have h26 := slice_26_of_21 h21; have h24 := slice_24_of_21 h21; have h23 := slice_23_of_21 h21
  have hf := decode_by_hi21 h21 (by decide)
  have h10a := ne_10_22_of_hi21 h21 (c := 0b1101011000011111000000#22) (by decide)
  have h10b := ne_10_22_of_hi21 h21 (c := 0b1101011000111111000000#22) (by decide)
  have h10c := ne_10_22_of_hi21 h21 (c := 0b1101011001011111000000#22) (by decide)
  have h0  : (encOrrReg rd rn rm).extractLsb' 0 5 = rd := by unfold encOrrReg; bv_extract
  have h5  : (encOrrReg rd rn rm).extractLsb' 5 5 = rn := by unfold encOrrReg; bv_extract
  have h16 : (encOrrReg rd rn rm).extractLsb' 16 5 = rm := by unfold encOrrReg; bv_extract
  have h10 : (encOrrReg rd rn rm).extractLsb' 10 6 = 0#6 := by unfold encOrrReg; bv_extract
  simp [decode, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2,
        h10a, h10b, h10c, h26, h24, h23, h21, h10, h0, h5, h16]

theorem decode_encEorReg (rd rn rm : Reg) : decode (encEorReg rd rn rm) = some (.eorReg rd rn rm) := by
  have h21 : (encEorReg rd rn rm).extractLsb' 21 11 = 0b11001010000#11 := by unfold encEorReg; bv_extract
  have h26 := slice_26_of_21 h21; have h24 := slice_24_of_21 h21; have h23 := slice_23_of_21 h21
  have hf := decode_by_hi21 h21 (by decide)
  have h10a := ne_10_22_of_hi21 h21 (c := 0b1101011000011111000000#22) (by decide)
  have h10b := ne_10_22_of_hi21 h21 (c := 0b1101011000111111000000#22) (by decide)
  have h10c := ne_10_22_of_hi21 h21 (c := 0b1101011001011111000000#22) (by decide)
  have h0  : (encEorReg rd rn rm).extractLsb' 0 5 = rd := by unfold encEorReg; bv_extract
  have h5  : (encEorReg rd rn rm).extractLsb' 5 5 = rn := by unfold encEorReg; bv_extract
  have h16 : (encEorReg rd rn rm).extractLsb' 16 5 = rm := by unfold encEorReg; bv_extract
  have h10 : (encEorReg rd rn rm).extractLsb' 10 6 = 0#6 := by unfold encEorReg; bv_extract
  simp [decode, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2,
        h10a, h10b, h10c, h26, h24, h23, h21, h10, h0, h5, h16]

theorem decode_encUdiv (rd rn rm : Reg) : decode (encUdiv rd rn rm) = some (.udiv rd rn rm) := by
  have h21 : (encUdiv rd rn rm).extractLsb' 21 11 = 0b10011010110#11 := by unfold encUdiv; bv_extract
  have h26 := slice_26_of_21 h21; have h24 := slice_24_of_21 h21; have h23 := slice_23_of_21 h21
  have hf := decode_by_hi21 h21 (by decide)
  have h10a := ne_10_22_of_hi21 h21 (c := 0b1101011000011111000000#22) (by decide)
  have h10b := ne_10_22_of_hi21 h21 (c := 0b1101011000111111000000#22) (by decide)
  have h10c := ne_10_22_of_hi21 h21 (c := 0b1101011001011111000000#22) (by decide)
  have h0  : (encUdiv rd rn rm).extractLsb' 0 5 = rd := by unfold encUdiv; bv_extract
  have h5  : (encUdiv rd rn rm).extractLsb' 5 5 = rn := by unfold encUdiv; bv_extract
  have h16 : (encUdiv rd rn rm).extractLsb' 16 5 = rm := by unfold encUdiv; bv_extract
  have h10 : (encUdiv rd rn rm).extractLsb' 10 6 = 0b000010#6 := by unfold encUdiv; bv_extract
  simp [decode, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2,
        h10a, h10b, h10c, h26, h24, h23, h21, h10, h0, h5, h16]

theorem decode_encSdiv (rd rn rm : Reg) : decode (encSdiv rd rn rm) = some (.sdiv rd rn rm) := by
  have h21 : (encSdiv rd rn rm).extractLsb' 21 11 = 0b10011010110#11 := by unfold encSdiv; bv_extract
  have h26 := slice_26_of_21 h21; have h24 := slice_24_of_21 h21; have h23 := slice_23_of_21 h21
  have hf := decode_by_hi21 h21 (by decide)
  have h10a := ne_10_22_of_hi21 h21 (c := 0b1101011000011111000000#22) (by decide)
  have h10b := ne_10_22_of_hi21 h21 (c := 0b1101011000111111000000#22) (by decide)
  have h10c := ne_10_22_of_hi21 h21 (c := 0b1101011001011111000000#22) (by decide)
  have h0  : (encSdiv rd rn rm).extractLsb' 0 5 = rd := by unfold encSdiv; bv_extract
  have h5  : (encSdiv rd rn rm).extractLsb' 5 5 = rn := by unfold encSdiv; bv_extract
  have h16 : (encSdiv rd rn rm).extractLsb' 16 5 = rm := by unfold encSdiv; bv_extract
  have h10 : (encSdiv rd rn rm).extractLsb' 10 6 = 0b000011#6 := by unfold encSdiv; bv_extract
  simp [decode, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2,
        h10a, h10b, h10c, h26, h24, h23, h21, h10, h0, h5, h16]

theorem decode_encLslv (rd rn rm : Reg) : decode (encLslv rd rn rm) = some (.lslv rd rn rm) := by
  have h21 : (encLslv rd rn rm).extractLsb' 21 11 = 0b10011010110#11 := by unfold encLslv; bv_extract
  have h26 := slice_26_of_21 h21; have h24 := slice_24_of_21 h21; have h23 := slice_23_of_21 h21
  have hf := decode_by_hi21 h21 (by decide)
  have h10a := ne_10_22_of_hi21 h21 (c := 0b1101011000011111000000#22) (by decide)
  have h10b := ne_10_22_of_hi21 h21 (c := 0b1101011000111111000000#22) (by decide)
  have h10c := ne_10_22_of_hi21 h21 (c := 0b1101011001011111000000#22) (by decide)
  have h0  : (encLslv rd rn rm).extractLsb' 0 5 = rd := by unfold encLslv; bv_extract
  have h5  : (encLslv rd rn rm).extractLsb' 5 5 = rn := by unfold encLslv; bv_extract
  have h16 : (encLslv rd rn rm).extractLsb' 16 5 = rm := by unfold encLslv; bv_extract
  have h10 : (encLslv rd rn rm).extractLsb' 10 6 = 0b001000#6 := by unfold encLslv; bv_extract
  simp [decode, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2,
        h10a, h10b, h10c, h26, h24, h23, h21, h10, h0, h5, h16]

theorem decode_encLsrv (rd rn rm : Reg) : decode (encLsrv rd rn rm) = some (.lsrv rd rn rm) := by
  have h21 : (encLsrv rd rn rm).extractLsb' 21 11 = 0b10011010110#11 := by unfold encLsrv; bv_extract
  have h26 := slice_26_of_21 h21; have h24 := slice_24_of_21 h21; have h23 := slice_23_of_21 h21
  have hf := decode_by_hi21 h21 (by decide)
  have h10a := ne_10_22_of_hi21 h21 (c := 0b1101011000011111000000#22) (by decide)
  have h10b := ne_10_22_of_hi21 h21 (c := 0b1101011000111111000000#22) (by decide)
  have h10c := ne_10_22_of_hi21 h21 (c := 0b1101011001011111000000#22) (by decide)
  have h0  : (encLsrv rd rn rm).extractLsb' 0 5 = rd := by unfold encLsrv; bv_extract
  have h5  : (encLsrv rd rn rm).extractLsb' 5 5 = rn := by unfold encLsrv; bv_extract
  have h16 : (encLsrv rd rn rm).extractLsb' 16 5 = rm := by unfold encLsrv; bv_extract
  have h10 : (encLsrv rd rn rm).extractLsb' 10 6 = 0b001001#6 := by unfold encLsrv; bv_extract
  simp [decode, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2,
        h10a, h10b, h10c, h26, h24, h23, h21, h10, h0, h5, h16]

theorem decode_encAsrv (rd rn rm : Reg) : decode (encAsrv rd rn rm) = some (.asrv rd rn rm) := by
  have h21 : (encAsrv rd rn rm).extractLsb' 21 11 = 0b10011010110#11 := by unfold encAsrv; bv_extract
  have h26 := slice_26_of_21 h21; have h24 := slice_24_of_21 h21; have h23 := slice_23_of_21 h21
  have hf := decode_by_hi21 h21 (by decide)
  have h10a := ne_10_22_of_hi21 h21 (c := 0b1101011000011111000000#22) (by decide)
  have h10b := ne_10_22_of_hi21 h21 (c := 0b1101011000111111000000#22) (by decide)
  have h10c := ne_10_22_of_hi21 h21 (c := 0b1101011001011111000000#22) (by decide)
  have h0  : (encAsrv rd rn rm).extractLsb' 0 5 = rd := by unfold encAsrv; bv_extract
  have h5  : (encAsrv rd rn rm).extractLsb' 5 5 = rn := by unfold encAsrv; bv_extract
  have h16 : (encAsrv rd rn rm).extractLsb' 16 5 = rm := by unfold encAsrv; bv_extract
  have h10 : (encAsrv rd rn rm).extractLsb' 10 6 = 0b001010#6 := by unfold encAsrv; bv_extract
  simp [decode, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2,
        h10a, h10b, h10c, h26, h24, h23, h21, h10, h0, h5, h16]

theorem decode_encMadd (rd rn rm ra : Reg) : decode (encMadd rd rn rm ra) = some (.madd rd rn rm ra) := by
  have h21 : (encMadd rd rn rm ra).extractLsb' 21 11 = 0b10011011000#11 := by unfold encMadd; bv_extract
  have h26 := slice_26_of_21 h21; have h24 := slice_24_of_21 h21; have h23 := slice_23_of_21 h21
  have hf := decode_by_hi21 h21 (by decide)
  have h10a := ne_10_22_of_hi21 h21 (c := 0b1101011000011111000000#22) (by decide)
  have h10b := ne_10_22_of_hi21 h21 (c := 0b1101011000111111000000#22) (by decide)
  have h10c := ne_10_22_of_hi21 h21 (c := 0b1101011001011111000000#22) (by decide)
  have h0  : (encMadd rd rn rm ra).extractLsb' 0 5 = rd := by unfold encMadd; bv_extract
  have h5  : (encMadd rd rn rm ra).extractLsb' 5 5 = rn := by unfold encMadd; bv_extract
  have h10 : (encMadd rd rn rm ra).extractLsb' 10 5 = ra := by unfold encMadd; bv_extract
  have h15 : (encMadd rd rn rm ra).extractLsb' 15 1 = 0#1 := by unfold encMadd; bv_extract
  have h16 : (encMadd rd rn rm ra).extractLsb' 16 5 = rm := by unfold encMadd; bv_extract
  simp [decode, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2,
        h10a, h10b, h10c, h26, h24, h23, h21, h15, h0, h5, h10, h16]

theorem decode_encMul (rd rn rm : Reg) : decode (encMul rd rn rm) = some (.madd rd rn rm XZR) :=
  decode_encMadd rd rn rm XZR

theorem decode_encCsel (rd rn rm : Reg) (cond : Cond) :
    decode (encCsel rd rn rm cond) = some (.csel rd rn rm cond) := by
  have h21 : (encCsel rd rn rm cond).extractLsb' 21 11 = 0b10011010100#11 := by unfold encCsel; bv_extract
  have h26 := slice_26_of_21 h21; have h24 := slice_24_of_21 h21; have h23 := slice_23_of_21 h21
  have hf := decode_by_hi21 h21 (by decide)
  have h10a := ne_10_22_of_hi21 h21 (c := 0b1101011000011111000000#22) (by decide)
  have h10b := ne_10_22_of_hi21 h21 (c := 0b1101011000111111000000#22) (by decide)
  have h10c := ne_10_22_of_hi21 h21 (c := 0b1101011001011111000000#22) (by decide)
  have h0  : (encCsel rd rn rm cond).extractLsb' 0 5 = rd := by unfold encCsel; bv_extract
  have h5  : (encCsel rd rn rm cond).extractLsb' 5 5 = rn := by unfold encCsel; bv_extract
  have h10 : (encCsel rd rn rm cond).extractLsb' 10 2 = 0#2 := by unfold encCsel; bv_extract
  have h12 : (encCsel rd rn rm cond).extractLsb' 12 4 = cond.toBits := by unfold encCsel; bv_extract
  have h16 : (encCsel rd rn rm cond).extractLsb' 16 5 = rm := by unfold encCsel; bv_extract
  simp [decode, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2,
        h10a, h10b, h10c, h26, h24, h23, h21, h10, h0, h5, h12, h16, Cond.ofBits_toBits]

theorem decode_encLdrReg64 (rt rn rm : Reg) :
    decode (encLdrReg64 rt rn rm) = some (.ldrReg64 rt rn rm) := by
  have h21 : (encLdrReg64 rt rn rm).extractLsb' 21 11 = 0b11111000011#11 := by unfold encLdrReg64; bv_extract
  have h26 := slice_26_of_21 h21; have h24 := slice_24_of_21 h21; have h23 := slice_23_of_21 h21; have h22 := slice_22_of_21 h21
  have hf := decode_by_hi21 h21 (by decide)
  have h10a := ne_10_22_of_hi21 h21 (c := 0b1101011000011111000000#22) (by decide)
  have h10b := ne_10_22_of_hi21 h21 (c := 0b1101011000111111000000#22) (by decide)
  have h10c := ne_10_22_of_hi21 h21 (c := 0b1101011001011111000000#22) (by decide)
  have h0  : (encLdrReg64 rt rn rm).extractLsb' 0 5 = rt := by unfold encLdrReg64; bv_extract
  have h5  : (encLdrReg64 rt rn rm).extractLsb' 5 5 = rn := by unfold encLdrReg64; bv_extract
  have h16 : (encLdrReg64 rt rn rm).extractLsb' 16 5 = rm := by unfold encLdrReg64; bv_extract
  have h10 : (encLdrReg64 rt rn rm).extractLsb' 10 6 = 0b011010#6 := by unfold encLdrReg64; bv_extract
  simp [decode, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2,
        h10a, h10b, h10c, h26, h24, h23, h22, h21, h10, h0, h5, h16]

theorem decode_encStrReg64 (rt rn rm : Reg) :
    decode (encStrReg64 rt rn rm) = some (.strReg64 rt rn rm) := by
  have h21 : (encStrReg64 rt rn rm).extractLsb' 21 11 = 0b11111000001#11 := by unfold encStrReg64; bv_extract
  have h26 := slice_26_of_21 h21; have h24 := slice_24_of_21 h21; have h23 := slice_23_of_21 h21; have h22 := slice_22_of_21 h21
  have hf := decode_by_hi21 h21 (by decide)
  have h10a := ne_10_22_of_hi21 h21 (c := 0b1101011000011111000000#22) (by decide)
  have h10b := ne_10_22_of_hi21 h21 (c := 0b1101011000111111000000#22) (by decide)
  have h10c := ne_10_22_of_hi21 h21 (c := 0b1101011001011111000000#22) (by decide)
  have h0  : (encStrReg64 rt rn rm).extractLsb' 0 5 = rt := by unfold encStrReg64; bv_extract
  have h5  : (encStrReg64 rt rn rm).extractLsb' 5 5 = rn := by unfold encStrReg64; bv_extract
  have h16 : (encStrReg64 rt rn rm).extractLsb' 16 5 = rm := by unfold encStrReg64; bv_extract
  have h10 : (encStrReg64 rt rn rm).extractLsb' 10 6 = 0b011010#6 := by unfold encStrReg64; bv_extract
  simp [decode, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2,
        h10a, h10b, h10c, h26, h24, h23, h22, h21, h10, h0, h5, h16]

/-- Reusable helper for all 10-bit-opcode load/store immediate & pair instructions. -/
private theorem decode_hi22_prefix {w : BitVec 32} {op : BitVec 10}
    (h22 : w.extractLsb' 22 10 = op)
    (hneF : op ≠ 0b1101010100#10)
    (hne21a : op ≠ 0b1101010000#10)
    (hne21b : op ≠ 0b1000101100#10)
    (hne21c : op ≠ 0b1010101100#10)
    (hne21d : op ≠ 0b1100101100#10)
    (hne21e : op ≠ 0b1110101100#10)
    (hne21f : op ≠ 0b1000101000#10)
    (hne21g : op ≠ 0b1010101000#10)
    (hne21h : op ≠ 0b1100101000#10)
    (hne21i : op ≠ 0b1001101011#10)
    (hne21j : op ≠ 0b1001101100#10)
    (hne21k : op ≠ 0b1001101010#10)
    (hne21l : op ≠ 0b1111100001#10)
    (hne21m : op ≠ 0b1111100000#10)
    (hne26a : op.extractLsb' 4 6 ≠ 0b110101#6) :
    (w == 0xD503201F#32) = false ∧ (w == 0xD503229F#32) = false ∧
    (w == 0xD50330FF#32) = false ∧ (w == 0xD503245F#32) = false ∧
    (w == 0xD503403F#32) = false ∧ (w == 0xD503413F#32) = false ∧
    (w.extractLsb' 21 11 == 0b11010100001#11) = false ∧
    (w.extractLsb' 10 22 == 0b1101011000011111000000#22) = false ∧
    (w.extractLsb' 10 22 == 0b1101011000111111000000#22) = false ∧
    (w.extractLsb' 10 22 == 0b1101011001011111000000#22) = false ∧
    (w.extractLsb' 21 11 == 0b10001011000#11) = false ∧
    (w.extractLsb' 21 11 == 0b10101011000#11) = false ∧
    (w.extractLsb' 21 11 == 0b11001011000#11) = false ∧
    (w.extractLsb' 21 11 == 0b11101011000#11) = false ∧
    (w.extractLsb' 21 11 == 0b10001010000#11) = false ∧
    (w.extractLsb' 21 11 == 0b10101010000#11) = false ∧
    (w.extractLsb' 21 11 == 0b11001010000#11) = false ∧
    (w.extractLsb' 21 11 == 0b10011010110#11) = false ∧
    (w.extractLsb' 21 11 == 0b10011011000#11) = false ∧
    (w.extractLsb' 21 11 == 0b10011010100#11) = false ∧
    (w.extractLsb' 21 11 == 0b11111000011#11) = false ∧
    (w.extractLsb' 21 11 == 0b11111000001#11) = false := by
  have hf := decode_by_hi22 h22 hneF
  have h26 := slice_26_of_22 h22
  exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2,
    ne_21_of_hi22 h22 hne21a,
    ne_10_22_of_hi26 h26 hne26a, ne_10_22_of_hi26 h26 hne26a, ne_10_22_of_hi26 h26 hne26a,
    ne_21_of_hi22 h22 hne21b, ne_21_of_hi22 h22 hne21c, ne_21_of_hi22 h22 hne21d,
    ne_21_of_hi22 h22 hne21e, ne_21_of_hi22 h22 hne21f, ne_21_of_hi22 h22 hne21g,
    ne_21_of_hi22 h22 hne21h, ne_21_of_hi22 h22 hne21i, ne_21_of_hi22 h22 hne21j,
    ne_21_of_hi22 h22 hne21k, ne_21_of_hi22 h22 hne21l, ne_21_of_hi22 h22 hne21m⟩

theorem decode_encLdrImm64 (rt rn : Reg) (imm12 : BitVec 12) :
    decode (encLdrImm64 rt rn imm12) = some (.ldrImm64 rt rn imm12) := by
  have h22 : (encLdrImm64 rt rn imm12).extractLsb' 22 10 = 0b1111100101#10 := by unfold encLdrImm64; bv_extract
  have h26 := slice_26_of_22 h22; have h24 := slice_24_of_22 h22; have h23 := slice_23_of_22 h22
  have hp := decode_hi22_prefix h22 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0  : (encLdrImm64 rt rn imm12).extractLsb' 0 5 = rt := by unfold encLdrImm64; bv_extract
  have h5  : (encLdrImm64 rt rn imm12).extractLsb' 5 5 = rn := by unfold encLdrImm64; bv_extract
  have h10 : (encLdrImm64 rt rn imm12).extractLsb' 10 12 = imm12 := by unfold encLdrImm64; bv_extract
  simp [decode, hp, h26, h24, h23, h22, h0, h5, h10]

theorem decode_encStrImm64 (rt rn : Reg) (imm12 : BitVec 12) :
    decode (encStrImm64 rt rn imm12) = some (.strImm64 rt rn imm12) := by
  have h22 : (encStrImm64 rt rn imm12).extractLsb' 22 10 = 0b1111100100#10 := by unfold encStrImm64; bv_extract
  have h26 := slice_26_of_22 h22; have h24 := slice_24_of_22 h22; have h23 := slice_23_of_22 h22
  have hp := decode_hi22_prefix h22 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0  : (encStrImm64 rt rn imm12).extractLsb' 0 5 = rt := by unfold encStrImm64; bv_extract
  have h5  : (encStrImm64 rt rn imm12).extractLsb' 5 5 = rn := by unfold encStrImm64; bv_extract
  have h10 : (encStrImm64 rt rn imm12).extractLsb' 10 12 = imm12 := by unfold encStrImm64; bv_extract
  simp [decode, hp, h26, h24, h23, h22, h0, h5, h10]

theorem decode_encLdrbImm (rt rn : Reg) (imm12 : BitVec 12) :
    decode (encLdrbImm rt rn imm12) = some (.ldrbImm rt rn imm12) := by
  have h22 : (encLdrbImm rt rn imm12).extractLsb' 22 10 = 0b0011100101#10 := by unfold encLdrbImm; bv_extract
  have h26 := slice_26_of_22 h22; have h24 := slice_24_of_22 h22; have h23 := slice_23_of_22 h22
  have hp := decode_hi22_prefix h22 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0  : (encLdrbImm rt rn imm12).extractLsb' 0 5 = rt := by unfold encLdrbImm; bv_extract
  have h5  : (encLdrbImm rt rn imm12).extractLsb' 5 5 = rn := by unfold encLdrbImm; bv_extract
  have h10 : (encLdrbImm rt rn imm12).extractLsb' 10 12 = imm12 := by unfold encLdrbImm; bv_extract
  simp [decode, hp, h26, h24, h23, h22, h0, h5, h10]

theorem decode_encStrbImm (rt rn : Reg) (imm12 : BitVec 12) :
    decode (encStrbImm rt rn imm12) = some (.strbImm rt rn imm12) := by
  have h22 : (encStrbImm rt rn imm12).extractLsb' 22 10 = 0b0011100100#10 := by unfold encStrbImm; bv_extract
  have h26 := slice_26_of_22 h22; have h24 := slice_24_of_22 h22; have h23 := slice_23_of_22 h22
  have hp := decode_hi22_prefix h22 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0  : (encStrbImm rt rn imm12).extractLsb' 0 5 = rt := by unfold encStrbImm; bv_extract
  have h5  : (encStrbImm rt rn imm12).extractLsb' 5 5 = rn := by unfold encStrbImm; bv_extract
  have h10 : (encStrbImm rt rn imm12).extractLsb' 10 12 = imm12 := by unfold encStrbImm; bv_extract
  simp [decode, hp, h26, h24, h23, h22, h0, h5, h10]

theorem decode_encStpPre64 (rt rt2 rn : Reg) (imm7 : BitVec 7) :
    decode (encStpPre64 rt rt2 rn imm7) = some (.stpPre64 rt rt2 rn imm7) := by
  have h22 : (encStpPre64 rt rt2 rn imm7).extractLsb' 22 10 = 0b1010100110#10 := by unfold encStpPre64; bv_extract
  have h26 := slice_26_of_22 h22; have h24 := slice_24_of_22 h22; have h23 := slice_23_of_22 h22
  have hp := decode_hi22_prefix h22 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0  : (encStpPre64 rt rt2 rn imm7).extractLsb' 0 5 = rt := by unfold encStpPre64; bv_extract
  have h5  : (encStpPre64 rt rt2 rn imm7).extractLsb' 5 5 = rn := by unfold encStpPre64; bv_extract
  have h10 : (encStpPre64 rt rt2 rn imm7).extractLsb' 10 5 = rt2 := by unfold encStpPre64; bv_extract
  have h15 : (encStpPre64 rt rt2 rn imm7).extractLsb' 15 7 = imm7 := by unfold encStpPre64; bv_extract
  simp [decode, hp, h26, h24, h23, h22, h0, h5, h10, h15]

theorem decode_encLdpPost64 (rt rt2 rn : Reg) (imm7 : BitVec 7) :
    decode (encLdpPost64 rt rt2 rn imm7) = some (.ldpPost64 rt rt2 rn imm7) := by
  have h22 : (encLdpPost64 rt rt2 rn imm7).extractLsb' 22 10 = 0b1010100011#10 := by unfold encLdpPost64; bv_extract
  have h26 := slice_26_of_22 h22; have h24 := slice_24_of_22 h22; have h23 := slice_23_of_22 h22
  have hp := decode_hi22_prefix h22 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0  : (encLdpPost64 rt rt2 rn imm7).extractLsb' 0 5 = rt := by unfold encLdpPost64; bv_extract
  have h5  : (encLdpPost64 rt rt2 rn imm7).extractLsb' 5 5 = rn := by unfold encLdpPost64; bv_extract
  have h10 : (encLdpPost64 rt rt2 rn imm7).extractLsb' 10 5 = rt2 := by unfold encLdpPost64; bv_extract
  have h15 : (encLdpPost64 rt rt2 rn imm7).extractLsb' 15 7 = imm7 := by unfold encLdpPost64; bv_extract
  simp [decode, hp, h26, h24, h23, h22, h0, h5, h10, h15]

theorem decode_encStpOff64 (rt rt2 rn : Reg) (imm7 : BitVec 7) :
    decode (encStpOff64 rt rt2 rn imm7) = some (.stpOff64 rt rt2 rn imm7) := by
  have h22 : (encStpOff64 rt rt2 rn imm7).extractLsb' 22 10 = 0b1010100100#10 := by unfold encStpOff64; bv_extract
  have h26 := slice_26_of_22 h22; have h24 := slice_24_of_22 h22; have h23 := slice_23_of_22 h22
  have hp := decode_hi22_prefix h22 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0  : (encStpOff64 rt rt2 rn imm7).extractLsb' 0 5 = rt := by unfold encStpOff64; bv_extract
  have h5  : (encStpOff64 rt rt2 rn imm7).extractLsb' 5 5 = rn := by unfold encStpOff64; bv_extract
  have h10 : (encStpOff64 rt rt2 rn imm7).extractLsb' 10 5 = rt2 := by unfold encStpOff64; bv_extract
  have h15 : (encStpOff64 rt rt2 rn imm7).extractLsb' 15 7 = imm7 := by unfold encStpOff64; bv_extract
  simp [decode, hp, h26, h24, h23, h22, h0, h5, h10, h15]

theorem decode_encLdpOff64 (rt rt2 rn : Reg) (imm7 : BitVec 7) :
    decode (encLdpOff64 rt rt2 rn imm7) = some (.ldpOff64 rt rt2 rn imm7) := by
  have h22 : (encLdpOff64 rt rt2 rn imm7).extractLsb' 22 10 = 0b1010100101#10 := by unfold encLdpOff64; bv_extract
  have h26 := slice_26_of_22 h22; have h24 := slice_24_of_22 h22; have h23 := slice_23_of_22 h22
  have hp := decode_hi22_prefix h22 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h0  : (encLdpOff64 rt rt2 rn imm7).extractLsb' 0 5 = rt := by unfold encLdpOff64; bv_extract
  have h5  : (encLdpOff64 rt rt2 rn imm7).extractLsb' 5 5 = rn := by unfold encLdpOff64; bv_extract
  have h10 : (encLdpOff64 rt rt2 rn imm7).extractLsb' 10 5 = rt2 := by unfold encLdpOff64; bv_extract
  have h15 : (encLdpOff64 rt rt2 rn imm7).extractLsb' 15 7 = imm7 := by unfold encLdpOff64; bv_extract
  simp [decode, hp, h26, h24, h23, h22, h0, h5, h10, h15]

/--
Universal encode-decode round-trip soundness: every core AArch64 instruction emitted by Blaze
encodes to a 32-bit word that decodes uniquely back to the exact same `ArmInst` with zero
bit-packing overlap across all register and immediate ranges.
-/
theorem decode_encInst (inst : ArmInst) : decode (encInst inst) = some inst := by
  cases inst with
  | addImm rd rn imm12 lsl12  => exact decode_encAddImm rd rn imm12 lsl12
  | addsImm rd rn imm12 lsl12 => exact decode_encAddsImm rd rn imm12 lsl12
  | subImm rd rn imm12 lsl12  => exact decode_encSubImm rd rn imm12 lsl12
  | subsImm rd rn imm12 lsl12 => exact decode_encSubsImm rd rn imm12 lsl12
  | movz rd imm16 hw          => exact decode_encMovz rd imm16 hw
  | movk rd imm16 hw          => exact decode_encMovk rd imm16 hw
  | addReg rd rn rm           => exact decode_encAddReg rd rn rm
  | addsReg rd rn rm          => exact decode_encAddsReg rd rn rm
  | subReg rd rn rm           => exact decode_encSubReg rd rn rm
  | subsReg rd rn rm          => exact decode_encSubsReg rd rn rm
  | andReg rd rn rm           => exact decode_encAndReg rd rn rm
  | orrReg rd rn rm           => exact decode_encOrrReg rd rn rm
  | eorReg rd rn rm           => exact decode_encEorReg rd rn rm
  | lslv rd rn rm             => exact decode_encLslv rd rn rm
  | lsrv rd rn rm             => exact decode_encLsrv rd rn rm
  | asrv rd rn rm             => exact decode_encAsrv rd rn rm
  | madd rd rn rm ra          => exact decode_encMadd rd rn rm ra
  | udiv rd rn rm             => exact decode_encUdiv rd rn rm
  | sdiv rd rn rm             => exact decode_encSdiv rd rn rm
  | csel rd rn rm cond        => exact decode_encCsel rd rn rm cond
  | ldrImm64 rt rn imm12      => exact decode_encLdrImm64 rt rn imm12
  | strImm64 rt rn imm12      => exact decode_encStrImm64 rt rn imm12
  | ldrReg64 rt rn rm         => exact decode_encLdrReg64 rt rn rm
  | strReg64 rt rn rm         => exact decode_encStrReg64 rt rn rm
  | ldrbImm rt rn imm12       => exact decode_encLdrbImm rt rn imm12
  | strbImm rt rn imm12       => exact decode_encStrbImm rt rn imm12
  | stpPre64 rt rt2 rn imm7   => exact decode_encStpPre64 rt rt2 rn imm7
  | ldpPost64 rt rt2 rn imm7  => exact decode_encLdpPost64 rt rt2 rn imm7
  | stpOff64 rt rt2 rn imm7   => exact decode_encStpOff64 rt rt2 rn imm7
  | ldpOff64 rt rt2 rn imm7   => exact decode_encLdpOff64 rt rt2 rn imm7
  | b imm26                   => exact decode_encB imm26
  | bl imm26                  => exact decode_encBl imm26
  | bCond cond imm19          => exact decode_encBCond cond imm19
  | cbz rt imm19              => exact decode_encCbz rt imm19
  | cbnz rt imm19             => exact decode_encCbnz rt imm19
  | br rn                     => exact decode_encBr rn
  | blr rn                    => exact decode_encBlr rn
  | ret rn                    => exact decode_encRetReg rn
  | nop                       => exact decode_encNop
  | csdb                      => exact decode_encCsdb
  | sb                        => exact decode_encSb
  | btiC                      => exact decode_encBtiC
  | msrSsbs val               => exact decode_encMsrSsbs val
  | brk imm16                 => exact decode_encBrk imm16

/-! ### Exact `AddWithCarry` & `NZCV` Condition Flag Theorems -/

/-- `AddWithCarry(x, y, false).1 = x + y` in 64-bit modular arithmetic. -/
theorem addWithCarry_false_val (x y : BitVec 64) :
    (addWithCarry x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [addWithCarry, BitVec.toNat_ofNat, BitVec.toNat_add]

/-- `AddWithCarry(x, ~~~y, true).1 = x - y` in 64-bit modular arithmetic. -/
theorem addWithCarry_sub_val (x y : BitVec 64) :
    (addWithCarry x (~~~y) true).1 = x - y := by
  apply BitVec.eq_of_toNat_eq
  have hnot : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := BitVec.toNat_not
  have hy : y.toNat < 2 ^ 64 := y.isLt
  simp only [addWithCarry, ↓reduceIte, BitVec.toNat_ofNat, BitVec.toNat_sub, hnot]
  have hsum : x.toNat + (2 ^ 64 - 1 - y.toNat) + 1 = x.toNat + (2 ^ 64 - y.toNat) := by omega
  rw [hsum, Nat.add_comm (x.toNat) (2 ^ 64 - y.toNat)]

/--
Exact `SUBS` flag specification: `AddWithCarry(x, ~~~y, true)` computes `res = x - y`,
`N = res.msb`, `Z = (x == y)`, `C = (y.toNat ≤ x.toNat)`, and
`V = ((x - y).toInt ≠ x.toInt - y.toInt)`.
-/
theorem subs_sets_nzcv_exact (x y : BitVec 64) :
    (addWithCarry x (~~~y) true).1 = x - y ∧
    (addWithCarry x (~~~y) true).2.n = (x - y).msb ∧
    ((addWithCarry x (~~~y) true).2.z = true ↔ x = y) ∧
    ((addWithCarry x (~~~y) true).2.c = true ↔ y.toNat ≤ x.toNat) ∧
    ((addWithCarry x (~~~y) true).2.v = true ↔ (x - y).toInt ≠ x.toInt - y.toInt) := by
  have hval : (addWithCarry x (~~~y) true).1 = x - y := addWithCarry_sub_val x y
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have hnot_nat : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := BitVec.toNat_not
  have hnot_int : (~~~y).toInt = -y.toInt - 1 := by
    rw [BitVec.toInt_eq_toNat_cond (~~~y), BitVec.toInt_eq_toNat_cond y, hnot_nat]
    split <;> split <;> omega
  have hres : BitVec.ofNat 64 (x.toNat + (~~~y).toNat + 1) = x - y := hval
  refine ⟨hval, ?_, ?_, ?_, ?_⟩
  · simp only [addWithCarry, ↓reduceIte, hres]
  · simp only [addWithCarry, ↓reduceIte, hres, beq_iff_eq]
    constructor
    · intro hsub
      have h0 : (x - y) + y = 0#64 + y := congrArg (· + y) hsub
      rw [BitVec.sub_add_cancel, BitVec.zero_add] at h0
      exact h0
    · intro hxy; subst hxy; simp
  · simp only [addWithCarry, ↓reduceIte, BitVec.toNat_ofNat, bne_iff_ne, ne_eq, hnot_nat]
    have hsum : x.toNat + (2 ^ 64 - 1 - y.toNat) + 1 = x.toNat + (2 ^ 64 - y.toNat) := by omega
    rw [hsum]
    constructor
    · intro hne
      by_cases hle : y.toNat ≤ x.toNat
      · exact hle
      · exfalso
        have hmod : (x.toNat + (2 ^ 64 - y.toNat)) % 2 ^ 64 = x.toNat + (2 ^ 64 - y.toNat) :=
          Nat.mod_eq_of_lt (by omega)
        exact hne hmod
    · intro hge
      have hmod_lt : (x.toNat + (2 ^ 64 - y.toNat)) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by omega)
      omega
  · simp only [addWithCarry, ↓reduceIte, hres, bne_iff_ne, ne_eq, hnot_int]
    have hs : x.toInt + (-y.toInt - 1) + 1 = x.toInt - y.toInt := by omega
    rw [hs]

/-- Unsigned `<`: after `CMP x, y` (`SUBS XZR, x, y`), condition `LO` (`CC`) holds iff `x.toNat < y.toNat`. -/
theorem cmp_lt_unsigned_iff_lo (x y : BitVec 64) :
    Cond.eval .lo (addWithCarry x (~~~y) true).2 = true ↔ x.toNat < y.toNat := by
  have hc := (subs_sets_nzcv_exact x y).2.2.2.1
  simp only [Cond.eval, Bool.not_eq_true']
  cases hfc : (addWithCarry x (~~~y) true).2.c with
  | false =>
    simp only [true_iff]
    by_cases hlt : x.toNat < y.toNat
    · exact hlt
    · exfalso
      have hge : y.toNat ≤ x.toNat := by omega
      have htrue := hc.mpr hge
      rw [hfc] at htrue
      exact Bool.false_ne_true htrue
  | true =>
    constructor
    · intro h; cases h
    · intro hlt
      have hge := hc.mp hfc
      omega

/-- Unsigned `≥`: after `CMP x, y`, condition `HS` (`CS`) holds iff `y.toNat ≤ x.toNat`. -/
theorem cmp_ge_unsigned_iff_hs (x y : BitVec 64) :
    Cond.eval .hs (addWithCarry x (~~~y) true).2 = true ↔ y.toNat ≤ x.toNat :=
  (subs_sets_nzcv_exact x y).2.2.2.1

/-- Equality: after `CMP x, y`, condition `EQ` holds iff `x = y`. -/
theorem cmp_eq_iff_eq (x y : BitVec 64) :
    Cond.eval .eq (addWithCarry x (~~~y) true).2 = true ↔ x = y :=
  (subs_sets_nzcv_exact x y).2.2.1

/-- Helper: `v.msb = true ↔ v.toInt < 0` for any 64-bit vector. -/
private theorem msb_iff_toInt_neg (v : BitVec 64) : v.msb = true ↔ v.toInt < 0 := by
  rw [BitVec.msb_eq_toInt]
  exact decide_eq_true_iff

/-- Exact signed `<`: after `CMP x, y`, condition `LT` (`N != V`) holds iff `x.toInt < y.toInt` (including `i64::MIN`/`i64::MAX`). -/
theorem cmp_lt_signed_iff_lt (x y : BitVec 64) :
    Cond.eval .lt (addWithCarry x (~~~y) true).2 = true ↔ x.toInt < y.toInt := by
  have hspec := subs_sets_nzcv_exact x y
  have hn : (addWithCarry x (~~~y) true).2.n = (x - y).msb := hspec.2.1
  have hv : (addWithCarry x (~~~y) true).2.v = true ↔ (x - y).toInt ≠ x.toInt - y.toInt := hspec.2.2.2.2
  have hxlo : -(2 ^ 63 : Int) ≤ x.toInt := by simpa using (BitVec.le_toInt (x := x))
  have hxhi : x.toInt < 2 ^ 63 := by simpa using (BitVec.toInt_lt (x := x))
  have hylo : -(2 ^ 63 : Int) ≤ y.toInt := by simpa using (BitVec.le_toInt (x := y))
  have hyhi : y.toInt < 2 ^ 63 := by simpa using (BitVec.toInt_lt (x := y))
  have hsub_toInt : (x - y).toInt =
      if x.toInt - y.toInt ≥ 2 ^ 63 then x.toInt - y.toInt - 2 ^ 64
      else if x.toInt - y.toInt < -(2 ^ 63) then x.toInt - y.toInt + 2 ^ 64
      else x.toInt - y.toInt := by
    have hd : (x - y).toInt = (x.toInt - y.toInt).bmod (2 ^ 64) := BitVec.toInt_sub
    rw [hd, Int.bmod_def]
    split <;> split <;> omega
  simp only [Cond.eval, hn, bne_iff_ne, ne_eq]
  have hmsb := msb_iff_toInt_neg (x - y)
  cases hvn : (addWithCarry x (~~~y) true).2.v with
  | false =>
    have hno_ov : (x - y).toInt = x.toInt - y.toInt := by
      by_cases heq : (x - y).toInt = x.toInt - y.toInt
      · exact heq
      · exfalso
        have htrue := hv.mpr heq
        rw [hvn] at htrue
        exact Bool.false_ne_true htrue
    cases hm : (x - y).msb with
    | false =>
      simp only [not_true_eq_false, false_iff]
      have hge0 : ¬ ((x - y).toInt < 0) := by intro h; have := hmsb.mpr h; simp [hm] at this
      omega
    | true =>
      simp only [Bool.true_eq_false, not_false_eq_true, true_iff]
      have hlt0 : (x - y).toInt < 0 := hmsb.mp hm
      omega
  | true =>
    have hov : (x - y).toInt ≠ x.toInt - y.toInt := hv.mp hvn
    cases hm : (x - y).msb with
    | false =>
      simp only [Bool.false_eq_true, not_false_eq_true, true_iff]
      have hge0 : ¬ ((x - y).toInt < 0) := by intro h; have := hmsb.mpr h; simp [hm] at this
      rw [hsub_toInt] at hov hge0
      by_cases h1 : x.toInt - y.toInt ≥ 2 ^ 63
      · simp only [h1, ↓reduceIte] at hge0; omega
      · by_cases h2 : x.toInt - y.toInt < -(2 ^ 63)
        · simp only [h1, h2, ↓reduceIte] at hge0; omega
        · simp only [h1, h2, ↓reduceIte] at hov; exact absurd rfl hov
    | true =>
      simp only [not_true_eq_false, false_iff]
      have hlt0 : (x - y).toInt < 0 := hmsb.mp hm
      rw [hsub_toInt] at hov hlt0
      by_cases h1 : x.toInt - y.toInt ≥ 2 ^ 63
      · simp only [h1, ↓reduceIte] at hlt0; omega
      · by_cases h2 : x.toInt - y.toInt < -(2 ^ 63)
        · simp only [h1, h2, ↓reduceIte] at hlt0; omega
        · simp only [h1, h2, ↓reduceIte] at hov; exact absurd rfl hov

/-- Exact signed `≤`: after `CMP x, y`, condition `LE` (`Z || N != V`) holds iff `x.toInt ≤ y.toInt` (including `i64::MIN`/`i64::MAX`). -/
theorem cmp_le_signed_iff_le (x y : BitVec 64) :
    Cond.eval .le (addWithCarry x (~~~y) true).2 = true ↔ x.toInt ≤ y.toInt := by
  have heq := cmp_eq_iff_eq x y
  have hlt := cmp_lt_signed_iff_lt x y
  simp only [Cond.eval] at heq hlt ⊢
  rw [Bool.or_eq_true, heq, hlt]
  constructor
  · rintro (rfl | h)
    · exact Int.le_refl _
    · exact Int.le_of_lt h
  · intro hle
    by_cases h : x.toInt = y.toInt
    · left; exact BitVec.eq_of_toInt_eq h
    · right; omega

/-- Exact signed `>`: after `CMP x, y`, condition `GT` holds iff `y.toInt < x.toInt`. -/
theorem cmp_gt_signed_iff_gt (x y : BitVec 64) :
    Cond.eval .gt (addWithCarry x (~~~y) true).2 = true ↔ y.toInt < x.toInt := by
  have hle := cmp_le_signed_iff_le x y
  simp only [Cond.eval] at hle ⊢
  cases hz : (addWithCarry x (~~~y) true).2.z <;>
    cases hn : (addWithCarry x (~~~y) true).2.n <;>
    cases hv : (addWithCarry x (~~~y) true).2.v <;>
    simp [hz, hn, hv] at hle ⊢ <;> omega

/-- Exact signed `≥`: after `CMP x, y`, condition `GE` holds iff `y.toInt ≤ x.toInt`. -/
theorem cmp_ge_signed_iff_ge (x y : BitVec 64) :
    Cond.eval .ge (addWithCarry x (~~~y) true).2 = true ↔ y.toInt ≤ x.toInt := by
  have hlt := cmp_lt_signed_iff_lt x y
  simp only [Cond.eval] at hlt ⊢
  cases hn : (addWithCarry x (~~~y) true).2.n <;>
    cases hv : (addWithCarry x (~~~y) true).2.v <;>
    simp [hn, hv] at hlt ⊢ <;> omega

end BlazeAarch64
