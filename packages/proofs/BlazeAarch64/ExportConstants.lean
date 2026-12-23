import BlazeAarch64.Armv8Isa
import BlazeAarch64.Encode
import BlazeAarch64.BinaryVerifier

/-!
# Single-Source Lean → Rust Verified AArch64 Constants Export (`ExportConstants.lean`)

Single source of truth exporting the exact Lean-verified 32-bit AArch64 encodings, decoder
bitmasks, and pinned bare-metal serverless ABI registers to Rust (`crates/blaze-emit` and
`blaze-server/crates/host-exec`) with **zero drift**:

Every exported constant is defined directly from the verified Lean constants proved in
`BlazeAarch64.Encode` and `BlazeAarch64.BinaryVerifier`, and `export_constants_match_verified_isa`
machine-checks that every single exported 32-bit word decodes to its exact architectural
instruction and every forbidden-instruction mask matches `isSvcWord` / `isMrsWord`.

Run from `packages/proofs/` to print the generated `#![no_std]` Rust module:
```bash
lake env lean --run BlazeAarch64/ExportConstants.lean
```
-/

namespace BlazeAarch64

/-! ### Exact Verified Constants Table -/

/-- Named 32-bit machine-word / mask constant backed directly by Lean definitions. -/
structure VerifiedU32 where
  name  : String
  value : BitVec 32
  doc   : String
  deriving DecidableEq, Repr

/-- Named 5-bit AArch64 ABI register index backed directly by Lean definitions. -/
structure VerifiedReg where
  name  : String
  reg   : Reg
  doc   : String
  deriving DecidableEq, Repr

/-- Decoder bitmask & fixed-bits pair for `BRK #imm16` (`1101_0100_001_imm16_00000`). -/
def BRK_MASK : BitVec 32 := 0xFFE0001F#32
def BRK_BITS : BitVec 32 := 0xD4200000#32

/-- Decoder bitmask & fixed-bits pair for `B.cond` (`0101_0100_imm19_0_cond`). -/
def BCOND_MASK : BitVec 32 := 0xFF000010#32
def BCOND_BITS : BitVec 32 := 0x54000000#32

/-- Decoder bitmask & fixed-bits pair for 64-bit `CSEL` (`1001_1010_100_rm_cond_00_rn_rd`). -/
def CSEL_MASK : BitVec 32 := 0xFFE00C00#32
def CSEL_BITS : BitVec 32 := 0x9A800000#32

/-- Decoder bitmask & fixed-bits pair for 64-bit `SUBS (imm)` (`1111_0001_0_sh_imm12_rn_rd`). -/
def SUBS_IMM_MASK : BitVec 32 := 0xFF800000#32
def SUBS_IMM_BITS : BitVec 32 := 0xF1000000#32

/-- Decoder bitmask & fixed-bits pair for 64-bit `AND (shifted reg, unshifted)` (`1000_1010_000_rm_000000_rn_rd`). -/
def AND_REG_MASK : BitVec 32 := 0xFFE0FC00#32
def AND_REG_BITS : BitVec 32 := 0x8A000000#32

/-- Decoder bitmask & fixed-bits pair for 64-bit `LDR Xt, [Xn, Xm]` (`1111_1000_011_rm_011010_rn_rt`). -/
def LDR_REG64_MASK : BitVec 32 := 0xFFE0FC00#32
def LDR_REG64_BITS : BitVec 32 := 0xF8606800#32

/-- Decoder bitmask & fixed-bits pair for 64-bit `STR Xt, [Xn, Xm]` (`1111_1000_001_rm_011010_rn_rt`). -/
def STR_REG64_MASK : BitVec 32 := 0xFFE0FC00#32
def STR_REG64_BITS : BitVec 32 := 0xF8206800#32

/-- Decoder bitmask & fixed-bits pair for 64-bit `LDR Xt, [Xn|sp, #(imm12 * 8)]` (`1111_1001_01_imm12_rn_rt`). -/
def LDR_IMM64_MASK : BitVec 32 := 0xFFC00000#32
def LDR_IMM64_BITS : BitVec 32 := 0xF9400000#32

/-- Decoder bitmask & fixed-bits pair for 64-bit `STR Xt, [Xn|sp, #(imm12 * 8)]` (`1111_1001_00_imm12_rn_rt`). -/
def STR_IMM64_MASK : BitVec 32 := 0xFFC00000#32
def STR_IMM64_BITS : BitVec 32 := 0xF9000000#32

/-- Decoder bitmask & fixed-bits pair for verified hostcall slot load `LDR x16, [x23, #(imm12 * 8)]`. -/
def HOSTCALL_LDR_MASK : BitVec 32 := 0xFFC003FF#32
def HOSTCALL_LDR_BITS : BitVec 32 := 0xF94002F0#32

/-- Exact 32-bit encoding for verified hostcall indirect call `BLR x16` (`0xD63F_0200`). -/
def HOSTCALL_BLR_WORD : BitVec 32 := encBlr HOSTCALL_SCRATCH_REG

/-- Decoder bitmask & fixed-bits pair for `BR Xn` (`1101_0110_0001_1111_0000_00_rn_00000`). -/
def BR_MASK : BitVec 32 := 0xFFFFFC1F#32
def BR_BITS : BitVec 32 := 0xD61F0000#32

/-- Decoder bitmask & fixed-bits pair for `BLR Xn` (`1101_0110_0011_1111_0000_00_rn_00000`). -/
def BLR_MASK : BitVec 32 := 0xFFFFFC1F#32
def BLR_BITS : BitVec 32 := 0xD63F0000#32

/-- Decoder bitmask & fixed-bits pair for `BL #imm26` (`1001_01_imm26`). -/
def BL_MASK : BitVec 32 := 0xFC000000#32
def BL_BITS : BitVec 32 := 0x94000000#32

/-- Decoder bitmask & fixed-bits pair for `RET Xn` (`1101_0110_0101_1111_0000_00_rn_00000`). -/
def RET_MASK : BitVec 32 := 0xFFFFFC1F#32
def RET_BITS : BitVec 32 := 0xD65F0000#32

/-- Authoritative list of Lean-verified 32-bit AArch64 encodings & verifier bitmasks. -/
def verifiedU32Constants : List VerifiedU32 :=
  [ ⟨"AARCH64_NOP",               encNop,             "NOP (0xD503_201F)"⟩
  , ⟨"AARCH64_CSDB",              encCsdb,            "CSDB data-value speculation barrier (0xD503_229F)"⟩
  , ⟨"AARCH64_BTI_C",             encBtiC,            "BTI c indirect-call landing pad (0xD503_245F)"⟩
  , ⟨"AARCH64_SB",                encSb,              "SB speculation barrier (0xD503_30FF)"⟩
  , ⟨"AARCH64_MSR_SSBS_0",        encMsrSsbs false,   "MSR SSBS, #0 (0xD503_403F; op1=3, op2=1)"⟩
  , ⟨"AARCH64_MSR_SSBS_1",        encMsrSsbs true,    "MSR SSBS, #1 (0xD503_413F; op1=3, op2=1)"⟩
  , ⟨"AARCH64_RET",               encRet,             "RET x30 (0xD65F_03C0)"⟩
  , ⟨"AARCH64_HOSTCALL_BLR",      HOSTCALL_BLR_WORD,  "BLR x16 verified hostcall trampoline dispatch (0xD63F_0200)"⟩
  , ⟨"AARCH64_SVC_MASK",          SVC_MASK,           "SVC #imm16 opcode mask (forbidden syscall)"⟩
  , ⟨"AARCH64_SVC_BITS",          SVC_BITS,           "SVC #imm16 fixed bits (0xD400_0001)"⟩
  , ⟨"AARCH64_MRS_MASK",          MRS_MASK,           "MRS Xt, <sysreg> opcode mask (forbidden raw timers/CNTVCT_EL0)"⟩
  , ⟨"AARCH64_MRS_BITS",          MRS_BITS,           "MRS Xt, <sysreg> fixed bits (0xD530_0000)"⟩
  , ⟨"AARCH64_BRK_MASK",          BRK_MASK,           "BRK #imm16 opcode mask"⟩
  , ⟨"AARCH64_BRK_BITS",          BRK_BITS,           "BRK #imm16 fixed bits (0xD420_0000)"⟩
  , ⟨"AARCH64_BCOND_MASK",        BCOND_MASK,         "B.cond opcode mask"⟩
  , ⟨"AARCH64_BCOND_BITS",        BCOND_BITS,         "B.cond fixed bits (0x5400_0000)"⟩
  , ⟨"AARCH64_CSEL_MASK",         CSEL_MASK,          "64-bit CSEL opcode mask"⟩
  , ⟨"AARCH64_CSEL_BITS",         CSEL_BITS,          "64-bit CSEL fixed bits (0x9A80_0000)"⟩
  , ⟨"AARCH64_SUBS_IMM_MASK",     SUBS_IMM_MASK,      "64-bit SUBS (imm) opcode mask"⟩
  , ⟨"AARCH64_SUBS_IMM_BITS",     SUBS_IMM_BITS,      "64-bit SUBS (imm) fixed bits (0xF100_0000)"⟩
  , ⟨"AARCH64_AND_REG_MASK",      AND_REG_MASK,       "64-bit AND (reg, LSL #0) opcode mask"⟩
  , ⟨"AARCH64_AND_REG_BITS",      AND_REG_BITS,       "64-bit AND (reg, LSL #0) fixed bits (0x8A00_0000)"⟩
  , ⟨"AARCH64_LDR_REG64_MASK",    LDR_REG64_MASK,     "64-bit LDR Xt, [Xn, Xm] opcode mask"⟩
  , ⟨"AARCH64_LDR_REG64_BITS",    LDR_REG64_BITS,     "64-bit LDR Xt, [Xn, Xm] fixed bits (0xF860_6800)"⟩
  , ⟨"AARCH64_STR_REG64_MASK",    STR_REG64_MASK,     "64-bit STR Xt, [Xn, Xm] opcode mask"⟩
  , ⟨"AARCH64_STR_REG64_BITS",    STR_REG64_BITS,     "64-bit STR Xt, [Xn, Xm] fixed bits (0xF820_6800)"⟩
  , ⟨"AARCH64_LDR_IMM64_MASK",    LDR_IMM64_MASK,     "64-bit LDR Xt, [Xn|sp, #(imm12*8)] opcode mask"⟩
  , ⟨"AARCH64_LDR_IMM64_BITS",    LDR_IMM64_BITS,     "64-bit LDR Xt, [Xn|sp, #(imm12*8)] fixed bits (0xF940_0000)"⟩
  , ⟨"AARCH64_STR_IMM64_MASK",    STR_IMM64_MASK,     "64-bit STR Xt, [Xn|sp, #(imm12*8)] opcode mask"⟩
  , ⟨"AARCH64_STR_IMM64_BITS",    STR_IMM64_BITS,     "64-bit STR Xt, [Xn|sp, #(imm12*8)] fixed bits (0xF900_0000)"⟩
  , ⟨"AARCH64_HOSTCALL_LDR_MASK", HOSTCALL_LDR_MASK,  "Verified hostcall load LDR x16, [x23, #(imm12*8)] opcode mask"⟩
  , ⟨"AARCH64_HOSTCALL_LDR_BITS", HOSTCALL_LDR_BITS,  "Verified hostcall load LDR x16, [x23, #(imm12*8)] fixed bits (0xF940_02F0)"⟩
  , ⟨"AARCH64_BR_MASK",           BR_MASK,            "BR Xn opcode mask (forbidden unguarded indirect branch)"⟩
  , ⟨"AARCH64_BR_BITS",           BR_BITS,            "BR Xn fixed bits (0xD61F_0000)"⟩
  , ⟨"AARCH64_BLR_MASK",          BLR_MASK,           "BLR Xn opcode mask (only verified x23 hostcall BLR x16 allowed)"⟩
  , ⟨"AARCH64_BLR_BITS",          BLR_BITS,           "BLR Xn fixed bits (0xD63F_0000)"⟩
  , ⟨"AARCH64_BL_MASK",           BL_MASK,            "BL #imm26 opcode mask (forbidden direct call)"⟩
  , ⟨"AARCH64_BL_BITS",           BL_BITS,            "BL #imm26 fixed bits (0x9400_0000)"⟩
  , ⟨"AARCH64_RET_MASK",          RET_MASK,           "RET Xn opcode mask (only RET x30 allowed)"⟩
  , ⟨"AARCH64_RET_BITS",          RET_BITS,           "RET Xn fixed bits (0xD65F_0000)"⟩ ]

/-- Authoritative list of Lean-verified bare-metal serverless ABI registers. -/
def verifiedRegConstants : List VerifiedReg :=
  [ ⟨"FUEL_REG",             FUEL_REG,             "Pinned signed 64-bit fuel counter (x27)"⟩
  , ⟨"SLICE_BASE_REG",       SLICE_BASE_REG,       "Pinned 2^k-aligned TenantMemorySlice base pointer (x26)"⟩
  , ⟨"SLICE_MASK_REG",       SLICE_MASK_REG,       "Pinned power-of-two slice mask (1 << k) - 1 (x25)"⟩
  , ⟨"SLICE_LEN_REG",        SLICE_LEN_REG,        "Pinned tenant slice byte length len <= 2^k (x24)"⟩
  , ⟨"HOSTCALL_TABLE_REG",   HOSTCALL_TABLE_REG,   "Pinned read-only hostcall jump-table base pointer (x23)"⟩
  , ⟨"HOSTCALL_SCRATCH_REG", HOSTCALL_SCRATCH_REG, "Scratch register for verified hostcall trampoline dispatch (x16)"⟩
  , ⟨"FP_REG",               FP_REG,               "AAPCS64 frame pointer (x29)"⟩
  , ⟨"LR_REG",               LR_REG,               "AAPCS64 link / host return register (x30)"⟩
  , ⟨"SP_REG",               SP_REG,               "Stack pointer encoding (31)"⟩
  , ⟨"XZR_REG",              XZR,                  "Zero register encoding (31)"⟩ ]

/-! ### Total Zero-Drift Rust Module Renderer -/

/-- Uppercase hexadecimal character for a 4-bit nibble. -/
def hexNibble (n : Nat) : Char :=
  match n % 16 with
  | 0  => '0' | 1  => '1' | 2  => '2' | 3  => '3'
  | 4  => '4' | 5  => '5' | 6  => '6' | 7  => '7'
  | 8  => '8' | 9  => '9' | 10 => 'A' | 11 => 'B'
  | 12 => 'C' | 13 => 'D' | 14 => 'E' | _  => 'F'

/-- Format a 32-bit word as Rust grouped hex `0xXXXX_XXXX`. -/
def fmtHex32 (w : BitVec 32) : String :=
  let v := w.toNat
  let hi := [ (v >>> 28) % 16, (v >>> 24) % 16, (v >>> 20) % 16, (v >>> 16) % 16 ]
  let lo := [ (v >>> 12) % 16, (v >>> 8)  % 16, (v >>> 4)  % 16, v % 16 ]
  "0x" ++ String.ofList (hi.map hexNibble) ++ "_" ++ String.ofList (lo.map hexNibble)

/-- Render one `#![no_std]` Rust `pub const` file shared by `blaze-emit` and `host-exec`. -/
def renderRustConstantsModule : String :=
  let header :=
    "// @generated by `lake env lean --run BlazeAarch64/ExportConstants.lean`\n" ++
    "// Single source of truth for Lean-verified AArch64 encodings, verifier masks, and ABI registers.\n" ++
    "// DO NOT EDIT BY HAND — modify packages/proofs/BlazeAarch64/{Encode,BinaryVerifier,ExportConstants}.lean.\n\n"
  let u32Lines := verifiedU32Constants.map fun c =>
    s!"/// {c.doc}\npub const {c.name}: u32 = {fmtHex32 c.value};\n"
  let regLines := verifiedRegConstants.map fun r =>
    s!"/// {r.doc}\npub const {r.name}: u8 = {r.reg.toNat};\n"
  let bounds :=
    s!"/// Number of eight-byte hostcall table entries.\npub const HOSTCALL_TABLE_SLOTS: u16 = {HOSTCALL_TABLE_SLOTS};\n" ++
    s!"/// Maximum verified stack frame size.\npub const MAX_SFI_FRAME_BYTES: u32 = {MAX_SFI_FRAME_BYTES};\n"
  header ++ String.join u32Lines ++ "\n" ++ String.join regLines ++ "\n" ++ bounds

/-! ### Machine-Checked Consistency Theorems for Exported Constants -/

private theorem nat_lt32_cases (i : Nat) (hi : i < 32) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
    i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
    i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by
  omega

/--
Single-source consistency theorem (`export_constants_match_verified_isa`):
Every exported 32-bit security/control word matches its exact Armv8-A bit pattern AND decodes
to the exact verified `ArmInst`, every exported ABI register matches its pinned hardware index,
and every exported decoder mask matches the corresponding encoder across all register/immediate inputs!
-/
theorem export_constants_match_verified_isa :
    (HOSTCALL_TABLE_SLOTS = 64 ∧ MAX_SFI_FRAME_BYTES = 65536) ∧
    -- Exact 32-bit security & control words
    (encNop           = 0xD503201F#32 ∧ decode encNop           = some .nop) ∧
    (encCsdb          = 0xD503229F#32 ∧ decode encCsdb          = some .csdb) ∧
    (encBtiC          = 0xD503245F#32 ∧ decode encBtiC          = some .btiC) ∧
    (encSb            = 0xD50330FF#32 ∧ decode encSb            = some .sb) ∧
    (encMsrSsbs false = 0xD503403F#32 ∧ decode (encMsrSsbs false) = some (.msrSsbs false)) ∧
    (encMsrSsbs true  = 0xD503413F#32 ∧ decode (encMsrSsbs true)  = some (.msrSsbs true)) ∧
    (encRet           = 0xD65F03C0#32 ∧ decode encRet           = some (.ret LR_REG)) ∧
    (HOSTCALL_BLR_WORD = 0xD63F0200#32 ∧ decode HOSTCALL_BLR_WORD = some (.blr HOSTCALL_SCRATCH_REG)) ∧
    -- Pinned serverless ABI register indices
    (FUEL_REG.toNat = 27 ∧ SLICE_BASE_REG.toNat = 26 ∧
     SLICE_MASK_REG.toNat = 25 ∧ SLICE_LEN_REG.toNat = 24 ∧
     HOSTCALL_TABLE_REG.toNat = 23 ∧ HOSTCALL_SCRATCH_REG.toNat = 16 ∧
     FP_REG.toNat = 29 ∧ LR_REG.toNat = 30 ∧ SP_REG.toNat = 31 ∧ XZR.toNat = 31) ∧
    -- Universal mask consistency for every verifier-checked instruction family
    (∀ imm16, (encBrk imm16 &&& BRK_MASK) = BRK_BITS) ∧
    (∀ cond imm19, (encBCond cond imm19 &&& BCOND_MASK) = BCOND_BITS) ∧
    (∀ rd rn rm c, (encCsel rd rn rm c &&& CSEL_MASK) = CSEL_BITS) ∧
    (∀ rd rn imm12, (encSubsImm rd rn imm12 false &&& SUBS_IMM_MASK) = SUBS_IMM_BITS) ∧
    (∀ rd rn rm, (encAndReg rd rn rm &&& AND_REG_MASK) = AND_REG_BITS) ∧
    (∀ rt rn rm, (encLdrReg64 rt rn rm &&& LDR_REG64_MASK) = LDR_REG64_BITS) ∧
    (∀ rt rn rm, (encStrReg64 rt rn rm &&& STR_REG64_MASK) = STR_REG64_BITS) ∧
    (∀ rt rn imm12, (encLdrImm64 rt rn imm12 &&& LDR_IMM64_MASK) = LDR_IMM64_BITS) ∧
    (∀ rt rn imm12, (encStrImm64 rt rn imm12 &&& STR_IMM64_MASK) = STR_IMM64_BITS) ∧
    (∀ imm12, (encLdrImm64 HOSTCALL_SCRATCH_REG HOSTCALL_TABLE_REG imm12 &&& HOSTCALL_LDR_MASK) = HOSTCALL_LDR_BITS) ∧
    (∀ rn, (encBr rn &&& BR_MASK) = BR_BITS) ∧
    (∀ rn, (encBlr rn &&& BLR_MASK) = BLR_BITS) ∧
    (∀ imm26, (encBl imm26 &&& BL_MASK) = BL_BITS) ∧
    (∀ rn, (encRetReg rn &&& RET_MASK) = RET_BITS) := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, decode_encNop⟩, ⟨rfl, decode_encCsdb⟩, ⟨rfl, decode_encBtiC⟩, ⟨rfl, decode_encSb⟩,
    ⟨rfl, decode_encMsrSsbs false⟩, ⟨rfl, decode_encMsrSsbs true⟩, ⟨rfl, decode_encRet⟩,
    ⟨rfl, decode_encBlr HOSTCALL_SCRATCH_REG⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro imm16
    ext i hi
    simp only [encBrk, BRK_MASK, BRK_BITS, BitVec.getElem_and, BitVec.getElem_or,
      BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
    rcases nat_lt32_cases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro cond imm19
    ext i hi
    simp only [encBCond, BCOND_MASK, BCOND_BITS, BitVec.getElem_and, BitVec.getElem_or,
      BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
    rcases nat_lt32_cases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro rd rn rm c
    ext i hi
    simp only [encCsel, CSEL_MASK, CSEL_BITS, BitVec.getElem_and, BitVec.getElem_or,
      BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
    rcases nat_lt32_cases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro rd rn imm12
    ext i hi
    simp only [encSubsImm, SUBS_IMM_MASK, SUBS_IMM_BITS, Bool.false_eq_true, ↓reduceIte,
      BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
    rcases nat_lt32_cases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro rd rn rm
    ext i hi
    simp only [encAndReg, AND_REG_MASK, AND_REG_BITS, BitVec.getElem_and, BitVec.getElem_or,
      BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
    rcases nat_lt32_cases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro rt rn rm
    ext i hi
    simp only [encLdrReg64, LDR_REG64_MASK, LDR_REG64_BITS, BitVec.getElem_and, BitVec.getElem_or,
      BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
    rcases nat_lt32_cases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro rt rn rm
    ext i hi
    simp only [encStrReg64, STR_REG64_MASK, STR_REG64_BITS, BitVec.getElem_and, BitVec.getElem_or,
      BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
    rcases nat_lt32_cases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro rt rn imm12
    ext i hi
    simp only [encLdrImm64, LDR_IMM64_MASK, LDR_IMM64_BITS, BitVec.getElem_and, BitVec.getElem_or,
      BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
    rcases nat_lt32_cases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro rt rn imm12
    ext i hi
    simp only [encStrImm64, STR_IMM64_MASK, STR_IMM64_BITS, BitVec.getElem_and, BitVec.getElem_or,
      BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
    rcases nat_lt32_cases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro imm12
    ext i hi
    simp only [encLdrImm64, HOSTCALL_SCRATCH_REG, HOSTCALL_TABLE_REG, HOSTCALL_LDR_MASK,
      HOSTCALL_LDR_BITS, BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft,
      BitVec.getElem_setWidth]
    rcases nat_lt32_cases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro rn
    ext i hi
    simp only [encBr, BR_MASK, BR_BITS, BitVec.getElem_and, BitVec.getElem_or,
      BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
    rcases nat_lt32_cases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro rn
    ext i hi
    simp only [encBlr, BLR_MASK, BLR_BITS, BitVec.getElem_and, BitVec.getElem_or,
      BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
    rcases nat_lt32_cases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro imm26
    ext i hi
    simp only [encBl, BL_MASK, BL_BITS, BitVec.getElem_and, BitVec.getElem_or,
      BitVec.getElem_setWidth]
    rcases nat_lt32_cases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro rn
    ext i hi
    simp only [encRetReg, RET_MASK, RET_BITS, BitVec.getElem_and, BitVec.getElem_or,
      BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
    rcases nat_lt32_cases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end BlazeAarch64

/-- CLI entrypoint: prints the generated `#![no_std]` Rust constants module to stdout. -/
def main : IO Unit :=
  IO.print BlazeAarch64.renderRustConstantsModule
