import BlazeAarch64.Armv8Isa
import BlazeAarch64.SotaRefinement
import BlazeLir.Semantics

/-!
# BlazeSemantics.X86_64 — Formal x86-64 ISA Operational Semantics & Exact Machine-Byte Encoder

Self-contained, zero-dependency, Intel 64 / AMD64 SDM faithful operational semantics and
exact variable-length machine-byte encoder/decoder for 64-bit x86-64 (Linux System V & Windows x64),
unified directly over `BlazeAarch64.Mem` (little-endian byte-addressed memory) and `BlazeLir.IntCond`:

1. **Architectural Machine State (`State`)**:
   - 16×64-bit GPRs (`RAX..R15`, 4-bit hardware encodings `0..15`), `RIP`, `RFLAGS` (`ZF`, `CF`, `SF`, `OF`),
     byte-addressed little-endian data `Mem`, and byte-addressed instruction `CodeMem`.
2. **Core 64-bit x86-64 Instruction Set (`Inst`)**:
   - `MOV` (`movReg`, `movImm64`), `ADD` (`addReg`, `addImm32`), `SUB` (`subReg`, `subImm32`),
     `IMUL` (`imulReg`), `AND`/`OR`/`XOR`/`NOT`/`NEG`, `SHL`/`SHR`/`SAR` (both `CL` and `imm8`),
     `CMP` (`cmpReg`), `CMOVcc` (`cmov`), `LEA` (`lea`), `LOAD64`/`STORE64` (base + signed disp32,
     including `RSP`/`R12` SIB encoding `0x24`), `JMP`/`Jcc`/`CALL`/`RET`, and `NOP`.
3. **Exact Variable-Length x86-64 Machine-Byte Encoder & Streaming Decoder**:
   - `encodeX86` emits genuine `REX.W` / `ModRM` / `SIB` / little-endian immediate bytes.
   - `decodeX86` parses a byte stream prefix with proved exact round-trip theorems
     (`decodeX86_encodeX86`, `decodeX86Seq_encodeX86Seq`) and exact length bounds
     (`encodeX86_length`, `instByteLen_pos`, `instByteLen_le_15`).
4. **Determinism, Sequential Composition & Raw Machine-Byte Fetch-Decode-Execute**:
   - `step_deterministic`, `stepArch_deterministic`, `stepsArch_deterministic`, `stepSeq_append`,
     `step_call_ret_roundtrip`, and `stepSeq_matches_stepsArch` bridging decoded `stepSeq` to raw
     encoded bytes in `CodeMem`.
5. **All 10 `BlazeLir.IntCond ↔ X86_64.Cond` RFLAGS Proofs**:
   - `x86_cmp_cond_matches_intCond` proves all 10 integer comparisons match Intel SDM `CMP`
     (`subFlags`: `CF = borrow`, `ZF`, `SF`, `OF`) bit-for-bit across all `BitVec 64 × BitVec 64`.

Core Lean 4 only — zero `sorry`, zero custom axioms, zero `native_decide`/`bv_decide`.
-/

namespace BlazeSemantics.X86_64

open BlazeAarch64 (load64 store64 store64_load64_same)

/-! ### Registers (`RAX..R15`) -/

/-- 4-bit x86-64 architectural GPR encoding (`0 = RAX .. 15 = R15`). -/
abbrev Reg := BitVec 4

def RAX : Reg := 0#4
def RCX : Reg := 1#4
def RDX : Reg := 2#4
def RBX : Reg := 3#4
def RSP : Reg := 4#4
def RBP : Reg := 5#4
def RSI : Reg := 6#4
def RDI : Reg := 7#4
def R8  : Reg := 8#4
def R9  : Reg := 9#4
def R10 : Reg := 10#4
def R11 : Reg := 11#4
def R12 : Reg := 12#4
def R13 : Reg := 13#4
def R14 : Reg := 14#4
def R15 : Reg := 15#4

/-- Low 3 bits of a 4-bit GPR encoding (for ModRM `reg`/`rm` or opcode `+rd`). -/
def Reg.lo3 (r : Reg) : BitVec 3 := r.extractLsb' 0 3

/-- High bit (bit 3) of a 4-bit GPR encoding (for `REX.R` / `REX.B`). -/
def Reg.hiBit (r : Reg) : Bool := r.msb

/-- Reconstruct a 4-bit GPR encoding from `(REX bit, low 3 bits)`. -/
def Reg.ofParts (hi : Bool) (lo : BitVec 3) : Reg :=
  (if hi then 1#1 else 0#1) ++ lo

theorem Reg.ofParts_hi_lo (r : Reg) : Reg.ofParts r.hiBit r.lo3 = r := by
  unfold Reg.ofParts Reg.hiBit Reg.lo3
  by_cases hm : r.msb
  · simp only [hm, ↓reduceIte]
    ext i hi
    simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
    split
    · simp [BitVec.getLsbD_eq_getElem, hi]
    · have hi3 : i = 3 := by omega
      subst hi3
      simp [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_eq_getElem] at hm
      simp [hm]
  · simp only [hm, Bool.false_eq_true, ↓reduceIte]
    ext i hi
    simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
    split
    · simp [BitVec.getLsbD_eq_getElem, hi]
    · have hi3 : i = 3 := by omega
      subst hi3
      simp [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_eq_getElem] at hm
      simp [hm]

/-! ### Processor Flags (`RFLAGS`) & Condition Codes (`Cond`) -/

/-- x86-64 arithmetic/comparison condition flags (`RFLAGS`: `ZF`, `CF`, `SF`, `OF`). -/
structure RFlags where
  zf : Bool
  cf : Bool
  sf : Bool
  of : Bool
  deriving DecidableEq, Repr

/-- Default cleared `RFLAGS`. -/
def RFlags.zero : RFlags := ⟨false, false, false, false⟩

/-- x86-64 integer comparison condition codes (Intel SDM Vol. 2D Table B-10 `tttn`). -/
inductive Cond where
  | e   -- 0x4: ZF == 1 (equal)
  | ne  -- 0x5: ZF == 0 (not equal)
  | b   -- 0x2: CF == 1 (unsigned <, below)
  | be  -- 0x6: CF == 1 || ZF == 1 (unsigned <=, below or equal)
  | a   -- 0x7: CF == 0 && ZF == 0 (unsigned >, above)
  | ae  -- 0x3: CF == 0 (unsigned >=, above or equal)
  | l   -- 0xC: SF != OF (signed <, less)
  | le  -- 0xE: ZF == 1 || SF != OF (signed <=, less or equal)
  | g   -- 0xF: ZF == 0 && SF == OF (signed >, greater)
  | ge  -- 0xD: SF == OF (signed >=, greater or equal)
  deriving DecidableEq, Repr

/-- Exact 4-bit hardware `cc` nibble (`0F 40+cc` for `CMOVcc`, `0F 80+cc` for `Jcc`). -/
def Cond.toBits : Cond → BitVec 4
  | .e  => 0x4#4
  | .ne => 0x5#4
  | .b  => 0x2#4
  | .be => 0x6#4
  | .a  => 0x7#4
  | .ae => 0x3#4
  | .l  => 0xC#4
  | .le => 0xE#4
  | .g  => 0xF#4
  | .ge => 0xD#4

/-- Decode a 4-bit hardware `cc` nibble into `Cond`. -/
def Cond.ofBits (b : BitVec 4) : Option Cond :=
  match b.toNat with
  | 0x2 => some .b
  | 0x3 => some .ae
  | 0x4 => some .e
  | 0x5 => some .ne
  | 0x6 => some .be
  | 0x7 => some .a
  | 0xC => some .l
  | 0xD => some .ge
  | 0xE => some .le
  | 0xF => some .g
  | _   => none

@[simp] theorem Cond.ofBits_toBits (c : Cond) : Cond.ofBits c.toBits = some c := by
  cases c <;> rfl

/-- Evaluate x86-64 condition code `c` on `RFLAGS` (Intel SDM Vol. 2D Table B-10). -/
def Cond.eval (c : Cond) (f : RFlags) : Bool :=
  match c with
  | .e  => f.zf
  | .ne => !f.zf
  | .b  => f.cf
  | .be => f.cf || f.zf
  | .a  => !f.cf && !f.zf
  | .ae => !f.cf
  | .l  => f.sf != f.of
  | .le => f.zf || (f.sf != f.of)
  | .g  => !f.zf && (f.sf == f.of)
  | .ge => f.sf == f.of

/-- Exact mapping from `BlazeLir.IntCond` to `X86_64.Cond`. -/
def intCondToX86 : BlazeLir.IntCond → Cond
  | .eq  => .e
  | .ne  => .ne
  | .ult => .b
  | .ule => .be
  | .ugt => .a
  | .uge => .ae
  | .slt => .l
  | .sle => .le
  | .sgt => .g
  | .sge => .ge

/-- Exact x86-64 `ADD a, b` flag calculation. -/
def addFlags (a b : BitVec 64) : RFlags :=
  let res := a + b
  ⟨res == 0#64, decide (a.toNat + b.toNat ≥ 2 ^ 64), res.msb, res.toInt != a.toInt + b.toInt⟩

/-- Exact x86-64 `SUB a, b` / `CMP a, b` flag calculation (`CF = 1` iff unsigned borrow `a <u b`). -/
def subFlags (a b : BitVec 64) : RFlags :=
  let res := a - b
  ⟨res == 0#64, decide (a.toNat < b.toNat), res.msb, res.toInt != a.toInt - b.toInt⟩

/-- Exact x86-64 bitwise (`AND`/`OR`/`XOR`) flag calculation (`CF = OF = 0`). -/
def logicFlags (res : BitVec 64) : RFlags :=
  ⟨res == 0#64, false, res.msb, false⟩

/- Shift counts here are already masked to six bits. A zero count preserves
   RFLAGS. For counts above one, OF is architecturally undefined. We choose
   false, so a proof relying on that value does not transfer to hardware. -/
def shlFlags (prior : RFlags) (a : BitVec 64) (amt : Nat) : RFlags :=
  if amt = 0 then prior else
    let res := a <<< amt
    let carry := a.getLsbD (64 - amt)
    ⟨res == 0#64, carry, res.msb, (amt == 1) && (res.msb != carry)⟩

def shrFlags (prior : RFlags) (a : BitVec 64) (amt : Nat) : RFlags :=
  if amt = 0 then prior else
    let res := a >>> amt
    ⟨res == 0#64, a.getLsbD (amt - 1), res.msb, (amt == 1) && a.msb⟩

def sarFlags (prior : RFlags) (a : BitVec 64) (amt : Nat) : RFlags :=
  if amt = 0 then prior else
    let res := BitVec.sshiftRight a amt
    ⟨res == 0#64, a.getLsbD (amt - 1), res.msb, false⟩

/-! ### All 10 `BlazeLir.IntCond ↔ X86_64.Cond` Flag Equivalence Proofs -/

private theorem sub_eq_zero_iff (a b : BitVec 64) : (a - b == 0#64) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : a - b ≠ 0#64 := by intro hz; exact h (by bv_omega)
    simp [beq_false_of_ne h, beq_false_of_ne hne]

private theorem msb_iff_toInt_lt_zero (x : BitVec 64) :
    x.msb = true ↔ x.toInt < 0 := by
  rw [BitVec.toInt_eq_msb_cond]
  cases h : x.msb with
  | false =>
    have hnn : (0 : Int) ≤ (x.toNat : Int) := Int.natCast_nonneg _
    simp
  | true =>
    have hlt : (x.toNat : Int) < (2 ^ 64 : Int) := by exact_mod_cast x.isLt
    simp; omega

private theorem sub_toInt_cases (a b : BitVec 64) :
    ((a - b).toInt = a.toInt - b.toInt ∧ -(2 ^ 63 : Int) ≤ a.toInt - b.toInt ∧ a.toInt - b.toInt < 2 ^ 63) ∨
    ((a - b).toInt = a.toInt - b.toInt - 2 ^ 64 ∧ (2 ^ 63 : Int) ≤ a.toInt - b.toInt) ∨
    ((a - b).toInt = a.toInt - b.toInt + 2 ^ 64 ∧ a.toInt - b.toInt < -(2 ^ 63 : Int)) := by
  have ha := BitVec.le_toInt a
  have ha' := a.toInt_lt
  have hb := BitVec.le_toInt b
  have hb' := b.toInt_lt
  have hsub : (a - b).toInt = (a.toInt - b.toInt).bmod (2 ^ 64) := BitVec.toInt_sub
  have hlt_sub := (a - b).toInt_lt
  have hge_sub := BitVec.le_toInt (a - b)
  have hmod : (a - b).toInt % (2 ^ 64 : Int) = (a.toInt - b.toInt) % (2 ^ 64 : Int) := by
    rw [hsub]; exact Int.bmod_emod
  omega

private theorem subFlags_sf_ne_of_iff_slt (a b : BitVec 64) :
    ((subFlags a b).sf != (subFlags a b).of) = a.slt b := by
  simp only [subFlags, BitVec.slt]
  rcases sub_toInt_cases a b with ⟨heq, hlo, hhi⟩ | ⟨heq, hge⟩ | ⟨heq, hlt⟩
  · have hof : ((a - b).toInt != a.toInt - b.toInt) = false := by simp [heq]
    rw [hof]
    by_cases hsign : a.toInt < b.toInt
    · have hmsb : (a - b).msb = true := (msb_iff_toInt_lt_zero (a - b)).mpr (by omega)
      simp [hmsb, hsign]
    · have hmsb : (a - b).msb = false := by
        cases h : (a - b).msb with
        | false => rfl
        | true =>
          have := (msb_iff_toInt_lt_zero (a - b)).mp h
          omega
      simp [hmsb, hsign]
  · have hof : ((a - b).toInt != a.toInt - b.toInt) = true :=
      bne_iff_ne.mpr (by omega)
    have hmsb : (a - b).msb = true := by
      have ha := a.toInt_lt
      have hb := BitVec.le_toInt b
      exact (msb_iff_toInt_lt_zero (a - b)).mpr (by omega)
    have hnlt : ¬(a.toInt < b.toInt) := by omega
    rw [hof, hmsb]
    simp [hnlt]
  · have hof : ((a - b).toInt != a.toInt - b.toInt) = true :=
      bne_iff_ne.mpr (by omega)
    have hmsb : (a - b).msb = false := by
      have ha := BitVec.le_toInt a
      have hb := b.toInt_lt
      cases h : (a - b).msb with
      | false => rfl
      | true =>
        have := (msb_iff_toInt_lt_zero (a - b)).mp h
        omega
    have hlt' : a.toInt < b.toInt := by omega
    rw [hof, hmsb]
    simp [hlt']

/--
**All 10 Integer Comparisons Match Hardware x86-64 `CMP` `RFLAGS` Bit-for-Bit**:
For EVERY `c : BlazeLir.IntCond` and EVERY `a b : BitVec 64`, evaluating `intCondToX86 c` on
`subFlags a b` equals `BlazeLir.evalIntCond c a b`.
-/
theorem x86_cmp_cond_matches_intCond (c : BlazeLir.IntCond) (a b : BitVec 64) :
    (intCondToX86 c).eval (subFlags a b) = BlazeLir.evalIntCond c a b := by
  cases c with
  | eq =>
    simp [intCondToX86, Cond.eval, subFlags, BlazeLir.evalIntCond, sub_eq_zero_iff]
  | ne =>
    simp only [intCondToX86, Cond.eval, subFlags, BlazeLir.evalIntCond, sub_eq_zero_iff]
    cases h : (a == b) <;> simp [bne, h]
  | ult =>
    simp [intCondToX86, Cond.eval, subFlags, BlazeLir.evalIntCond, BitVec.ult]
  | ule =>
    simp only [intCondToX86, Cond.eval, subFlags, BlazeLir.evalIntCond, sub_eq_zero_iff, BitVec.ule]
    by_cases hlt : a.toNat < b.toNat
    · have hle : a.toNat ≤ b.toNat := by omega
      simp [hlt, hle]
    · by_cases heq : a = b
      · subst heq; simp
      · have hne : a.toNat ≠ b.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
        have hnle : ¬(a.toNat ≤ b.toNat) := by omega
        simp [hlt, beq_false_of_ne heq, hnle]
  | ugt =>
    simp only [intCondToX86, Cond.eval, subFlags, BlazeLir.evalIntCond, sub_eq_zero_iff, BitVec.ult]
    by_cases hlt : a.toNat < b.toNat
    · have hn : ¬(b.toNat < a.toNat) := by omega
      simp [hlt, hn]
    · by_cases heq : a = b
      · subst heq; simp
      · have hne : a.toNat ≠ b.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
        have hgt : b.toNat < a.toNat := by omega
        simp [hlt, beq_false_of_ne heq, hgt]
  | uge =>
    simp only [intCondToX86, Cond.eval, subFlags, BlazeLir.evalIntCond, BitVec.ule]
    by_cases hlt : a.toNat < b.toNat
    · have hn : ¬(b.toNat ≤ a.toNat) := by omega
      simp [hlt, hn]
    · have hge : b.toNat ≤ a.toNat := by omega
      simp [hlt, hge]
  | slt =>
    simp only [intCondToX86, Cond.eval, BlazeLir.evalIntCond]
    exact subFlags_sf_ne_of_iff_slt a b
  | sle =>
    have hlt := subFlags_sf_ne_of_iff_slt a b
    have hzf : (subFlags a b).zf = (a == b) := sub_eq_zero_iff a b
    simp only [intCondToX86, Cond.eval, BlazeLir.evalIntCond, hlt, hzf, BitVec.slt, BitVec.sle]
    by_cases heq : a = b
    · subst heq; simp
    · have hne : a.toInt ≠ b.toInt := fun h => heq (BitVec.eq_of_toInt_eq h)
      by_cases hs : a.toInt < b.toInt
      · have hle : a.toInt ≤ b.toInt := by omega
        simp [beq_false_of_ne heq, hs, hle]
      · have hnle : ¬(a.toInt ≤ b.toInt) := by omega
        simp [beq_false_of_ne heq, hs, hnle]
  | sgt =>
    have hlt := subFlags_sf_ne_of_iff_slt a b
    have hzf : (subFlags a b).zf = (a == b) := sub_eq_zero_iff a b
    have hge : ((subFlags a b).sf == (subFlags a b).of) = !a.slt b := by
      cases hs : (subFlags a b).sf <;> cases ho : (subFlags a b).of <;> simp_all [bne]
    simp only [intCondToX86, Cond.eval, BlazeLir.evalIntCond, hzf, hge, BitVec.slt]
    by_cases heq : a = b
    · subst heq; simp
    · have hne : a.toInt ≠ b.toInt := fun h => heq (BitVec.eq_of_toInt_eq h)
      by_cases hs : a.toInt < b.toInt
      · have hn : ¬(b.toInt < a.toInt) := by omega
        simp [beq_false_of_ne heq, hs, hn]
      · have hgt : b.toInt < a.toInt := by omega
        simp [beq_false_of_ne heq, hs, hgt]
  | sge =>
    have hlt := subFlags_sf_ne_of_iff_slt a b
    have hge : ((subFlags a b).sf == (subFlags a b).of) = !a.slt b := by
      cases hs : (subFlags a b).sf <;> cases ho : (subFlags a b).of <;> simp_all [bne]
    simp only [intCondToX86, Cond.eval, BlazeLir.evalIntCond, hge, BitVec.slt, BitVec.sle]
    by_cases hs : a.toInt < b.toInt
    · have hn : ¬(b.toInt ≤ a.toInt) := by omega
      simp [hs, hn]
    · have hge' : b.toInt ≤ a.toInt := by omega
      simp [hs, hge']

/-! ### Machine State & Memory -/

/-- Byte-addressed little-endian data memory unified with `BlazeAarch64.Mem` & `BlazeSemantics.Air.ByteMem`. -/
abbrev Mem := BlazeAarch64.Mem

/-- Byte-addressed instruction code memory (`RIP → byte`). -/
abbrev CodeMem := BitVec 64 → BitVec 8

/-- Architectural 64-bit x86-64 machine state. -/
structure State where
  regs  : Reg → BitVec 64
  rip   : BitVec 64
  flags : RFlags
  mem   : Mem
  code  : CodeMem

/-- Read GPR `r`. -/
def readReg (s : State) (r : Reg) : BitVec 64 := s.regs r

/-- Write GPR `r` to `v`. -/
def writeReg (s : State) (r : Reg) (v : BitVec 64) : State :=
  { s with regs := fun r' => if r' == r then v else s.regs r' }

@[simp] theorem readReg_writeReg_same (s : State) (r : Reg) (v : BitVec 64) :
    readReg (writeReg s r v) r = v := by
  simp [readReg, writeReg]

theorem readReg_writeReg_other (s : State) (r r' : Reg) (v : BitVec 64) (h : r' ≠ r) :
    readReg (writeReg s r v) r' = readReg s r' := by
  simp [readReg, writeReg, h]

/-! ### Core x86-64 Instruction Set (`Inst`) -/

/--
Core 64-bit x86-64 instructions targeting both Linux System V and Windows x64 ABIs.
Every constructor has an exact Intel SDM `REX.W`/byte encoding in `encodeX86` and exact
prefix-free streaming decode in `decodeX86`.
-/
inductive Inst where
  -- Data movement
  | movReg   (dst src : Reg)
  | movImm64 (dst : Reg) (imm64 : BitVec 64)
  -- 64-bit integer ALU
  | addReg   (dst src : Reg)
  | addImm32 (dst : Reg) (imm32 : BitVec 32)
  | subReg   (dst src : Reg)
  | subImm32 (dst : Reg) (imm32 : BitVec 32)
  | imulReg  (dst src : Reg)
  | andReg   (dst src : Reg)
  | orReg    (dst src : Reg)
  | xorReg   (dst src : Reg)
  | notReg   (dst : Reg)
  | negReg   (dst : Reg)
  -- 64-bit shifts (variable by `CL` and immediate `imm8`, masked mod 64 per Intel SDM)
  | shlCl    (dst : Reg)
  | shrCl    (dst : Reg)
  | sarCl    (dst : Reg)
  | shlImm   (dst : Reg) (imm8 : BitVec 8)
  | shrImm   (dst : Reg) (imm8 : BitVec 8)
  | sarImm   (dst : Reg) (imm8 : BitVec 8)
  -- Compare & conditional move
  | cmpReg   (lhs rhs : Reg)
  | cmov     (cond : Cond) (dst src : Reg)
  -- Effective address & 64-bit memory loads/stores (`[base + sext(disp32)]`)
  | lea      (dst base : Reg) (disp32 : BitVec 32)
  | load64   (dst base : Reg) (disp32 : BitVec 32)
  | store64  (base : Reg) (disp32 : BitVec 32) (src : Reg)
  -- Control flow & no-op
  | jmp      (rel32 : BitVec 32)
  | jcc      (cond : Cond) (rel32 : BitVec 32)
  | call     (rel32 : BitVec 32)
  | ret
  | nop
  deriving DecidableEq, Repr

/-! ### Exact x86-64 Machine-Byte Encoder (`encodeX86`) & Streaming Decoder (`decodeX86`) -/

/-- Encode a `BitVec 32` as 4 little-endian bytes. -/
def le32 (v : BitVec 32) : List (BitVec 8) :=
  [ v.extractLsb' 0 8
  , v.extractLsb' 8 8
  , v.extractLsb' 16 8
  , v.extractLsb' 24 8 ]

/-- Assemble 4 little-endian bytes into a `BitVec 32`. -/
def ofLe32 (b0 b1 b2 b3 : BitVec 8) : BitVec 32 :=
  b3 ++ b2 ++ b1 ++ b0

theorem ofLe32_le32 (v : BitVec 32) :
    ofLe32 (v.extractLsb' 0 8) (v.extractLsb' 8 8) (v.extractLsb' 16 8) (v.extractLsb' 24 8) = v := by
  unfold ofLe32
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  split
  · simp [BitVec.getLsbD_eq_getElem, hi]
  · split
    · have h : 8 + (i - 8) = i := by omega
      simp [BitVec.getLsbD_eq_getElem, hi, h]
    · split
      · have h : 16 + (i - 8 - 8) = i := by omega
        simp [BitVec.getLsbD_eq_getElem, hi, h]
      · have h : 24 + (i - 8 - 8 - 8) = i := by omega
        simp [BitVec.getLsbD_eq_getElem, hi, h]

/-- Encode a `BitVec 64` as 8 little-endian bytes. -/
def le64 (v : BitVec 64) : List (BitVec 8) :=
  [ v.extractLsb' 0 8
  , v.extractLsb' 8 8
  , v.extractLsb' 16 8
  , v.extractLsb' 24 8
  , v.extractLsb' 32 8
  , v.extractLsb' 40 8
  , v.extractLsb' 48 8
  , v.extractLsb' 56 8 ]

/-- Assemble 8 little-endian bytes into a `BitVec 64`. -/
def ofLe64 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) : BitVec 64 :=
  b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0

theorem ofLe64_le64 (v : BitVec 64) :
    ofLe64 (v.extractLsb' 0 8) (v.extractLsb' 8 8) (v.extractLsb' 16 8) (v.extractLsb' 24 8)
           (v.extractLsb' 32 8) (v.extractLsb' 40 8) (v.extractLsb' 48 8) (v.extractLsb' 56 8) = v := by
  unfold ofLe64
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  split
  · simp [BitVec.getLsbD_eq_getElem, hi]
  · split
    · have h : 8 + (i - 8) = i := by omega
      simp [BitVec.getLsbD_eq_getElem, hi, h]
    · split
      · have h : 16 + (i - 8 - 8) = i := by omega
        simp [BitVec.getLsbD_eq_getElem, hi, h]
      · split
        · have h : 24 + (i - 8 - 8 - 8) = i := by omega
          simp [BitVec.getLsbD_eq_getElem, hi, h]
        · split
          · have h : 32 + (i - 8 - 8 - 8 - 8) = i := by omega
            simp [BitVec.getLsbD_eq_getElem, hi, h]
          · split
            · have h : 40 + (i - 8 - 8 - 8 - 8 - 8) = i := by omega
              simp [BitVec.getLsbD_eq_getElem, hi, h]
            · split
              · have h : 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i := by omega
                simp [BitVec.getLsbD_eq_getElem, hi, h]
              · have h : 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i := by omega
                simp [BitVec.getLsbD_eq_getElem, hi, h]

/-- Build a `REX.W` prefix byte (`0100 1 R 0 B`: `0x48`, `0x49`, `0x4C`, or `0x4D`). -/
def rexW (rBit bBit : Bool) : BitVec 8 :=
  0x48#8 ||| (if rBit then 0x04#8 else 0x00#8) ||| (if bBit then 0x01#8 else 0x00#8)

/-- True iff byte `b` is a valid `REX.W` prefix with `REX.X = 0`. -/
def isRexW (b : BitVec 8) : Bool := (b &&& 0xFA#8) == 0x48#8

/-- Extract `REX.R` bit from a REX byte. -/
def rexR (b : BitVec 8) : Bool := (b &&& 0x04#8) != 0#8

/-- Extract `REX.B` bit from a REX byte. -/
def rexB (b : BitVec 8) : Bool := (b &&& 0x01#8) != 0#8

@[simp] theorem isRexW_rexW (r b : Bool) : isRexW (rexW r b) = true := by
  cases r <;> cases b <;> rfl

@[simp] theorem rexR_rexW (r b : Bool) : rexR (rexW r b) = r := by
  cases r <;> cases b <;> rfl

@[simp] theorem rexB_rexW (r b : Bool) : rexB (rexW r b) = b := by
  cases r <;> cases b <;> rfl

/-- Build an x86-64 `ModRM` byte (`mod[7:6] | reg[5:3] | rm[2:0]`). -/
def modrm (mod2 : BitVec 2) (reg3 rm3 : BitVec 3) : BitVec 8 :=
  mod2 ++ reg3 ++ rm3

def modrmMod (b : BitVec 8) : BitVec 2 := b.extractLsb' 6 2
def modrmReg (b : BitVec 8) : BitVec 3 := b.extractLsb' 3 3
def modrmRm  (b : BitVec 8) : BitVec 3 := b.extractLsb' 0 3

@[simp] theorem modrmMod_modrm (m : BitVec 2) (r rm : BitVec 3) :
    modrmMod (modrm m r rm) = m := by
  unfold modrmMod modrm
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have h1 : ¬(6 + i < 3) := by omega
  have h2 : ¬(6 + i - 3 < 3) := by omega
  have h3 : 6 + i - 3 - 3 = i := by omega
  simp [hi, h1, h2, h3]

@[simp] theorem modrmReg_modrm (m : BitVec 2) (r rm : BitVec 3) :
    modrmReg (modrm m r rm) = r := by
  unfold modrmReg modrm
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have h1 : ¬(3 + i < 3) := by omega
  have h3 : 3 + i - 3 = i := by omega
  simp [hi, h1, h3]

@[simp] theorem modrmRm_modrm (m : BitVec 2) (r rm : BitVec 3) :
    modrmRm (modrm m r rm) = rm := by
  unfold modrmRm modrm
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

/-- Encode `[base + disp32]` memory operand bytes (`ModRM(10)` + optional SIB `0x24` for `RSP`/`R12` + `le32 disp32`). -/
def encMemDisp32 (regField base : Reg) (disp32 : BitVec 32) : List (BitVec 8) :=
  let mrm := modrm 0b10#2 regField.lo3 base.lo3
  if base.lo3 == 4#3 then
    mrm :: 0x24#8 :: le32 disp32
  else
    mrm :: le32 disp32

/-- Exact Intel SDM x86-64 machine-byte encoder (`Inst → List (BitVec 8)`). -/
def encodeX86 : Inst → List (BitVec 8)
  | .movReg dst src =>
    [rexW src.hiBit dst.hiBit, 0x89#8, modrm 0b11#2 src.lo3 dst.lo3]
  | .movImm64 dst imm64 =>
    rexW false dst.hiBit :: (0b10111#5 ++ dst.lo3) :: le64 imm64
  | .addReg dst src =>
    [rexW src.hiBit dst.hiBit, 0x01#8, modrm 0b11#2 src.lo3 dst.lo3]
  | .addImm32 dst imm32 =>
    rexW false dst.hiBit :: 0x81#8 :: modrm 0b11#2 0#3 dst.lo3 :: le32 imm32
  | .subReg dst src =>
    [rexW src.hiBit dst.hiBit, 0x29#8, modrm 0b11#2 src.lo3 dst.lo3]
  | .subImm32 dst imm32 =>
    rexW false dst.hiBit :: 0x81#8 :: modrm 0b11#2 5#3 dst.lo3 :: le32 imm32
  | .imulReg dst src =>
    [rexW dst.hiBit src.hiBit, 0x0F#8, 0xAF#8, modrm 0b11#2 dst.lo3 src.lo3]
  | .andReg dst src =>
    [rexW src.hiBit dst.hiBit, 0x21#8, modrm 0b11#2 src.lo3 dst.lo3]
  | .orReg dst src =>
    [rexW src.hiBit dst.hiBit, 0x09#8, modrm 0b11#2 src.lo3 dst.lo3]
  | .xorReg dst src =>
    [rexW src.hiBit dst.hiBit, 0x31#8, modrm 0b11#2 src.lo3 dst.lo3]
  | .notReg dst =>
    [rexW false dst.hiBit, 0xF7#8, modrm 0b11#2 2#3 dst.lo3]
  | .negReg dst =>
    [rexW false dst.hiBit, 0xF7#8, modrm 0b11#2 3#3 dst.lo3]
  | .shlCl dst =>
    [rexW false dst.hiBit, 0xD3#8, modrm 0b11#2 4#3 dst.lo3]
  | .shrCl dst =>
    [rexW false dst.hiBit, 0xD3#8, modrm 0b11#2 5#3 dst.lo3]
  | .sarCl dst =>
    [rexW false dst.hiBit, 0xD3#8, modrm 0b11#2 7#3 dst.lo3]
  | .shlImm dst imm8 =>
    [rexW false dst.hiBit, 0xC1#8, modrm 0b11#2 4#3 dst.lo3, imm8]
  | .shrImm dst imm8 =>
    [rexW false dst.hiBit, 0xC1#8, modrm 0b11#2 5#3 dst.lo3, imm8]
  | .sarImm dst imm8 =>
    [rexW false dst.hiBit, 0xC1#8, modrm 0b11#2 7#3 dst.lo3, imm8]
  | .cmpReg lhs rhs =>
    [rexW rhs.hiBit lhs.hiBit, 0x39#8, modrm 0b11#2 rhs.lo3 lhs.lo3]
  | .cmov cond dst src =>
    [rexW dst.hiBit src.hiBit, 0x0F#8, 0x4#4 ++ cond.toBits, modrm 0b11#2 dst.lo3 src.lo3]
  | .lea dst base disp32 =>
    rexW dst.hiBit base.hiBit :: 0x8D#8 :: encMemDisp32 dst base disp32
  | .load64 dst base disp32 =>
    rexW dst.hiBit base.hiBit :: 0x8B#8 :: encMemDisp32 dst base disp32
  | .store64 base disp32 src =>
    rexW src.hiBit base.hiBit :: 0x89#8 :: encMemDisp32 src base disp32
  | .jmp rel32 =>
    0xE9#8 :: le32 rel32
  | .jcc cond rel32 =>
    0x0F#8 :: (0x8#4 ++ cond.toBits) :: le32 rel32
  | .call rel32 =>
    0xE8#8 :: le32 rel32
  | .ret =>
    [0xC3#8]
  | .nop =>
    [0x90#8]

/-- Encode a sequence of x86-64 instructions into a flat machine-byte stream. -/
def encodeX86Seq (insts : List Inst) : List (BitVec 8) :=
  insts.flatMap encodeX86

/-- Exact encoded byte length of each x86-64 instruction (1..10 bytes, always `≤ 15`). -/
def instByteLen : Inst → Nat
  | .movReg _ _     => 3
  | .movImm64 _ _   => 10
  | .addReg _ _     => 3
  | .addImm32 _ _   => 7
  | .subReg _ _     => 3
  | .subImm32 _ _   => 7
  | .imulReg _ _    => 4
  | .andReg _ _     => 3
  | .orReg _ _      => 3
  | .xorReg _ _     => 3
  | .notReg _       => 3
  | .negReg _       => 3
  | .shlCl _        => 3
  | .shrCl _        => 3
  | .sarCl _        => 3
  | .shlImm _ _     => 4
  | .shrImm _ _     => 4
  | .sarImm _ _     => 4
  | .cmpReg _ _     => 3
  | .cmov _ _ _     => 4
  | .lea _ base _   => if base.lo3 == 4#3 then 8 else 7
  | .load64 _ base _ => if base.lo3 == 4#3 then 8 else 7
  | .store64 base _ _ => if base.lo3 == 4#3 then 8 else 7
  | .jmp _          => 5
  | .jcc _ _        => 6
  | .call _         => 5
  | .ret            => 1
  | .nop            => 1

/-- Exact length theorem: `(encodeX86 inst).length = instByteLen inst`. -/
theorem encodeX86_length (inst : Inst) : (encodeX86 inst).length = instByteLen inst := by
  cases inst <;> simp [encodeX86, instByteLen, encMemDisp32, le32, le64]
  all_goals split <;> rfl

/-- Every x86-64 instruction encodes to at least 1 byte. -/
theorem instByteLen_pos (inst : Inst) : 0 < instByteLen inst := by
  cases inst <;> simp [instByteLen]
  all_goals split <;> omega

/-- Every x86-64 instruction respects Intel SDM's 15-byte maximum instruction length. -/
theorem instByteLen_le_15 (inst : Inst) : instByteLen inst ≤ 15 := by
  cases inst <;> simp [instByteLen]
  all_goals split <;> omega

/-- Decode `[base + disp32]` operand bytes (optional SIB `0x24` for `rm = 4` + 4-byte `disp32`). -/
def decMemDisp32 (rBit bBit : Bool) (mrm : BitVec 8) (tail : List (BitVec 8)) :
    Option (Reg × Reg × BitVec 32 × List (BitVec 8)) :=
  if modrmMod mrm != 0b10#2 then none
  else
    let regVal := Reg.ofParts rBit (modrmReg mrm)
    let baseVal := Reg.ofParts bBit (modrmRm mrm)
    if modrmRm mrm == 4#3 then
      match tail with
      | sib :: b0 :: b1 :: b2 :: b3 :: rest =>
        if sib == 0x24#8 then some (regVal, baseVal, ofLe32 b0 b1 b2 b3, rest) else none
      | _ => none
    else
      match tail with
      | b0 :: b1 :: b2 :: b3 :: rest =>
        some (regVal, baseVal, ofLe32 b0 b1 b2 b3, rest)
      | _ => none

private theorem decMemDisp32_encMemDisp32 (regField base : Reg) (disp32 : BitVec 32)
    (rest : List (BitVec 8)) :
    match encMemDisp32 regField base disp32 ++ rest with
    | mrm :: tail => decMemDisp32 regField.hiBit base.hiBit mrm tail = some (regField, base, disp32, rest)
    | [] => False := by
  unfold encMemDisp32
  by_cases h4 : base.lo3 == 4#3
  · simp [h4, le32, decMemDisp32, Reg.ofParts_hi_lo, ofLe32_le32]
  · simp [h4, le32, decMemDisp32, Reg.ofParts_hi_lo, ofLe32_le32]

/-- Exact streaming x86-64 machine-byte decoder (`List (BitVec 8) → Option (Inst × List (BitVec 8))`). -/
def decodeX86 (bytes : List (BitVec 8)) : Option (Inst × List (BitVec 8)) :=
  match bytes with
  | 0x90#8 :: rest => some (.nop, rest)
  | 0xC3#8 :: rest => some (.ret, rest)
  | 0xE9#8 :: b0 :: b1 :: b2 :: b3 :: rest => some (.jmp (ofLe32 b0 b1 b2 b3), rest)
  | 0xE8#8 :: b0 :: b1 :: b2 :: b3 :: rest => some (.call (ofLe32 b0 b1 b2 b3), rest)
  | 0x0F#8 :: op2 :: b0 :: b1 :: b2 :: b3 :: rest =>
    if op2.extractLsb' 4 4 == 0x8#4 then
      match Cond.ofBits (op2.extractLsb' 0 4) with
      | some c => some (.jcc c (ofLe32 b0 b1 b2 b3), rest)
      | none => none
    else none
  | rex :: op :: tail =>
    if !isRexW rex then none
    else
      let rBit := rexR rex
      let bBit := rexB rex
      if op == 0x01#8 then
        match tail with
        | mrm :: rest =>
          if modrmMod mrm == 0b11#2 then
            some (.addReg (Reg.ofParts bBit (modrmRm mrm)) (Reg.ofParts rBit (modrmReg mrm)), rest)
          else none
        | _ => none
      else if op == 0x09#8 then
        match tail with
        | mrm :: rest =>
          if modrmMod mrm == 0b11#2 then
            some (.orReg (Reg.ofParts bBit (modrmRm mrm)) (Reg.ofParts rBit (modrmReg mrm)), rest)
          else none
        | _ => none
      else if op == 0x21#8 then
        match tail with
        | mrm :: rest =>
          if modrmMod mrm == 0b11#2 then
            some (.andReg (Reg.ofParts bBit (modrmRm mrm)) (Reg.ofParts rBit (modrmReg mrm)), rest)
          else none
        | _ => none
      else if op == 0x29#8 then
        match tail with
        | mrm :: rest =>
          if modrmMod mrm == 0b11#2 then
            some (.subReg (Reg.ofParts bBit (modrmRm mrm)) (Reg.ofParts rBit (modrmReg mrm)), rest)
          else none
        | _ => none
      else if op == 0x31#8 then
        match tail with
        | mrm :: rest =>
          if modrmMod mrm == 0b11#2 then
            some (.xorReg (Reg.ofParts bBit (modrmRm mrm)) (Reg.ofParts rBit (modrmReg mrm)), rest)
          else none
        | _ => none
      else if op == 0x39#8 then
        match tail with
        | mrm :: rest =>
          if modrmMod mrm == 0b11#2 then
            some (.cmpReg (Reg.ofParts bBit (modrmRm mrm)) (Reg.ofParts rBit (modrmReg mrm)), rest)
          else none
        | _ => none
      else if op == 0x81#8 then
        match tail with
        | mrm :: b0 :: b1 :: b2 :: b3 :: rest =>
          if !rBit && modrmMod mrm == 0b11#2 then
            let dst := Reg.ofParts bBit (modrmRm mrm)
            let imm := ofLe32 b0 b1 b2 b3
            if modrmReg mrm == 0#3 then some (.addImm32 dst imm, rest)
            else if modrmReg mrm == 5#3 then some (.subImm32 dst imm, rest)
            else none
          else none
        | _ => none
      else if op == 0x89#8 then
        match tail with
        | mrm :: rest =>
          if modrmMod mrm == 0b11#2 then
            some (.movReg (Reg.ofParts bBit (modrmRm mrm)) (Reg.ofParts rBit (modrmReg mrm)), rest)
          else
            match decMemDisp32 rBit bBit mrm rest with
            | some (src, base, disp, rest') => some (.store64 base disp src, rest')
            | none => none
        | _ => none
      else if op == 0x8B#8 then
        match tail with
        | mrm :: rest =>
          match decMemDisp32 rBit bBit mrm rest with
          | some (dst, base, disp, rest') => some (.load64 dst base disp, rest')
          | none => none
        | _ => none
      else if op == 0x8D#8 then
        match tail with
        | mrm :: rest =>
          match decMemDisp32 rBit bBit mrm rest with
          | some (dst, base, disp, rest') => some (.lea dst base disp, rest')
          | none => none
        | _ => none
      else if op == 0xC1#8 then
        match tail with
        | mrm :: imm8 :: rest =>
          if !rBit && modrmMod mrm == 0b11#2 then
            let dst := Reg.ofParts bBit (modrmRm mrm)
            if modrmReg mrm == 4#3 then some (.shlImm dst imm8, rest)
            else if modrmReg mrm == 5#3 then some (.shrImm dst imm8, rest)
            else if modrmReg mrm == 7#3 then some (.sarImm dst imm8, rest)
            else none
          else none
        | _ => none
      else if op == 0xD3#8 then
        match tail with
        | mrm :: rest =>
          if !rBit && modrmMod mrm == 0b11#2 then
            let dst := Reg.ofParts bBit (modrmRm mrm)
            if modrmReg mrm == 4#3 then some (.shlCl dst, rest)
            else if modrmReg mrm == 5#3 then some (.shrCl dst, rest)
            else if modrmReg mrm == 7#3 then some (.sarCl dst, rest)
            else none
          else none
        | _ => none
      else if op == 0xF7#8 then
        match tail with
        | mrm :: rest =>
          if !rBit && modrmMod mrm == 0b11#2 then
            let dst := Reg.ofParts bBit (modrmRm mrm)
            if modrmReg mrm == 2#3 then some (.notReg dst, rest)
            else if modrmReg mrm == 3#3 then some (.negReg dst, rest)
            else none
          else none
        | _ => none
      else if op == 0x0F#8 then
        match tail with
        | op2 :: mrm :: rest =>
          if modrmMod mrm != 0b11#2 then none
          else
            let dst := Reg.ofParts rBit (modrmReg mrm)
            let src := Reg.ofParts bBit (modrmRm mrm)
            if op2 == 0xAF#8 then some (.imulReg dst src, rest)
            else if op2.extractLsb' 4 4 == 0x4#4 then
              match Cond.ofBits (op2.extractLsb' 0 4) with
              | some c => some (.cmov c dst src, rest)
              | none => none
            else none
        | _ => none
      else if op.extractLsb' 3 5 == 0b10111#5 then
        match tail with
        | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
          if !rBit then
            some (.movImm64 (Reg.ofParts bBit (op.extractLsb' 0 3)) (ofLe64 b0 b1 b2 b3 b4 b5 b6 b7), rest)
          else none
        | _ => none
      else none
  | _ => none

private theorem rexW_ne_nonRex (r b : Bool) :
    rexW r b ≠ 0x90#8 ∧ rexW r b ≠ 0xC3#8 ∧ rexW r b ≠ 0xE9#8 ∧
    rexW r b ≠ 0xE8#8 ∧ rexW r b ≠ 0x0F#8 := by
  cases r <;> cases b <;> decide

private theorem movImm64_op_fields (lo : BitVec 3) :
    let op : BitVec 8 := 0b10111#5 ++ lo
    op.extractLsb' 3 5 = 0b10111#5 ∧ op.extractLsb' 0 3 = lo ∧
    op ≠ 0x01#8 ∧ op ≠ 0x09#8 ∧ op ≠ 0x21#8 ∧ op ≠ 0x29#8 ∧
    op ≠ 0x31#8 ∧ op ≠ 0x39#8 ∧ op ≠ 0x81#8 ∧ op ≠ 0x89#8 ∧
    op ≠ 0x8B#8 ∧ op ≠ 0x8D#8 ∧ op ≠ 0xC1#8 ∧ op ≠ 0xD3#8 ∧
    op ≠ 0xF7#8 ∧ op ≠ 0x0F#8 := by
  have h5 : (0b10111#5 ++ lo).extractLsb' 3 5 = 0b10111#5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    have h1 : ¬(3 + i < 3) := by omega
    have h2 : 3 + i - 3 = i := by omega
    simp [hi, h1, h2]
  have h3 : (0b10111#5 ++ lo).extractLsb' 0 3 = lo := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi]
  refine ⟨h5, h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (intro h; have := congrArg (fun x => x.extractLsb' 3 5) h; rw [h5] at this; exact absurd this (by decide))

private theorem cond_op_fields (hi4 : BitVec 4) (c : Cond) :
    (hi4 ++ c.toBits).extractLsb' 4 4 = hi4 ∧ (hi4 ++ c.toBits).extractLsb' 0 4 = c.toBits := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    have h1 : ¬(4 + i < 4) := by omega
    have h2 : 4 + i - 4 = i := by omega
    simp [hi, h1, h2]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi]

private theorem cmov_op_ne_af (c : Cond) : (0x4#4 ++ c.toBits) ≠ 0xAF#8 := by
  cases c <;> decide

/--
**Exact Streaming Encode-Decode Round-Trip (`decodeX86_encodeX86`)**:
For EVERY `inst : Inst` and EVERY trailing byte stream `rest`, decoding `encodeX86 inst ++ rest`
returns `some (inst, rest)` — proving `encodeX86` is 100% prefix-free and injective!
-/
theorem decodeX86_encodeX86 (inst : Inst) (rest : List (BitVec 8)) :
    decodeX86 (encodeX86 inst ++ rest) = some (inst, rest) := by
  cases inst with
  | nop => rfl
  | ret => rfl
  | jmp rel32 =>
    simp [encodeX86, decodeX86, le32, ofLe32_le32]
  | call rel32 =>
    simp [encodeX86, decodeX86, le32, ofLe32_le32]
  | jcc cond rel32 =>
    have hf := cond_op_fields 0x8#4 cond
    simp [encodeX86, decodeX86, le32, hf.1, hf.2, ofLe32_le32]
  | movReg dst src =>
    have hnr := rexW_ne_nonRex src.hiBit dst.hiBit
    simp [encodeX86, decodeX86, hnr.1, hnr.2.1, hnr.2.2.1, hnr.2.2.2.1, hnr.2.2.2.2, Reg.ofParts_hi_lo]
  | movImm64 dst imm64 =>
    have hnr := rexW_ne_nonRex false dst.hiBit
    have hmf := movImm64_op_fields dst.lo3
    simp only [encodeX86, le64, List.cons_append, List.nil_append]
    unfold decodeX86
    simp [hnr.1, hnr.2.1, hnr.2.2.1, hnr.2.2.2.1, hnr.2.2.2.2,
      hmf.1, hmf.2.1, hmf.2.2.1, hmf.2.2.2.1, hmf.2.2.2.2.1, hmf.2.2.2.2.2.1,
      hmf.2.2.2.2.2.2.1, hmf.2.2.2.2.2.2.2.1, hmf.2.2.2.2.2.2.2.2.1,
      hmf.2.2.2.2.2.2.2.2.2.1, hmf.2.2.2.2.2.2.2.2.2.2.1, hmf.2.2.2.2.2.2.2.2.2.2.2.1,
      hmf.2.2.2.2.2.2.2.2.2.2.2.2.1, hmf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hmf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hmf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      Reg.ofParts_hi_lo, ofLe64_le64]
  | addReg dst src =>
    have hnr := rexW_ne_nonRex src.hiBit dst.hiBit
    simp [encodeX86, decodeX86, hnr.1, hnr.2.1, hnr.2.2.1, hnr.2.2.2.1, hnr.2.2.2.2, Reg.ofParts_hi_lo]
  | addImm32 dst imm32 =>
    have hnr := rexW_ne_nonRex false dst.hiBit
    simp [encodeX86, decodeX86, le32, hnr.1, hnr.2.1, hnr.2.2.1, hnr.2.2.2.1, hnr.2.2.2.2,
      Reg.ofParts_hi_lo, ofLe32_le32]
  | subReg dst src =>
    have hnr := rexW_ne_nonRex src.hiBit dst.hiBit
    simp [encodeX86, decodeX86, hnr.1, hnr.2.1, hnr.2.2.1, hnr.2.2.2.1, hnr.2.2.2.2, Reg.ofParts_hi_lo]
  | subImm32 dst imm32 =>
    have hnr := rexW_ne_nonRex false dst.hiBit
    simp [encodeX86, decodeX86, le32, hnr.1, hnr.2.1, hnr.2.2.1, hnr.2.2.2.1, hnr.2.2.2.2,
      Reg.ofParts_hi_lo, ofLe32_le32]
  | imulReg dst src =>
    have hnr := rexW_ne_nonRex dst.hiBit src.hiBit
    simp [encodeX86, decodeX86, hnr.1, hnr.2.1, hnr.2.2.1, hnr.2.2.2.1, hnr.2.2.2.2, Reg.ofParts_hi_lo]
  | andReg dst src =>
    have hnr := rexW_ne_nonRex src.hiBit dst.hiBit
    simp [encodeX86, decodeX86, hnr.1, hnr.2.1, hnr.2.2.1, hnr.2.2.2.1, hnr.2.2.2.2, Reg.ofParts_hi_lo]
  | orReg dst src =>
    have hnr := rexW_ne_nonRex src.hiBit dst.hiBit
    simp [encodeX86, decodeX86, hnr.1, hnr.2.1, hnr.2.2.1, hnr.2.2.2.1, hnr.2.2.2.2, Reg.ofParts_hi_lo]
  | xorReg dst src =>
    have hnr := rexW_ne_nonRex src.hiBit dst.hiBit
    simp [encodeX86, decodeX86, hnr.1, hnr.2.1, hnr.2.2.1, hnr.2.2.2.1, hnr.2.2.2.2, Reg.ofParts_hi_lo]
  | notReg dst =>
    have hnr := rexW_ne_nonRex false dst.hiBit
    simp [encodeX86, decodeX86, hnr.1, hnr.2.1, hnr.2.2.1, hnr.2.2.2.1, hnr.2.2.2.2, Reg.ofParts_hi_lo]
  | negReg dst =>
    have hnr := rexW_ne_nonRex false dst.hiBit
    simp [encodeX86, decodeX86, hnr.1, hnr.2.1, hnr.2.2.1, hnr.2.2.2.1, hnr.2.2.2.2, Reg.ofParts_hi_lo]
  | shlCl dst =>
    have hnr := rexW_ne_nonRex false dst.hiBit
    simp [encodeX86, decodeX86, hnr.1, hnr.2.1, hnr.2.2.1, hnr.2.2.2.1, hnr.2.2.2.2, Reg.ofParts_hi_lo]
  | shrCl dst =>
    have hnr := rexW_ne_nonRex false dst.hiBit
    simp [encodeX86, decodeX86, hnr.1, hnr.2.1, hnr.2.2.1, hnr.2.2.2.1, hnr.2.2.2.2, Reg.ofParts_hi_lo]
  | sarCl dst =>
    have hnr := rexW_ne_nonRex false dst.hiBit
    simp [encodeX86, decodeX86, hnr.1, hnr.2.1, hnr.2.2.1, hnr.2.2.2.1, hnr.2.2.2.2, Reg.ofParts_hi_lo]
  | shlImm dst imm8 =>
    have hnr := rexW_ne_nonRex false dst.hiBit
    simp [encodeX86, decodeX86, hnr.1, hnr.2.1, hnr.2.2.1, hnr.2.2.2.1, hnr.2.2.2.2, Reg.ofParts_hi_lo]
  | shrImm dst imm8 =>
    have hnr := rexW_ne_nonRex false dst.hiBit
    simp [encodeX86, decodeX86, hnr.1, hnr.2.1, hnr.2.2.1, hnr.2.2.2.1, hnr.2.2.2.2, Reg.ofParts_hi_lo]
  | sarImm dst imm8 =>
    have hnr := rexW_ne_nonRex false dst.hiBit
    simp [encodeX86, decodeX86, hnr.1, hnr.2.1, hnr.2.2.1, hnr.2.2.2.1, hnr.2.2.2.2, Reg.ofParts_hi_lo]
  | cmpReg lhs rhs =>
    have hnr := rexW_ne_nonRex rhs.hiBit lhs.hiBit
    simp [encodeX86, decodeX86, hnr.1, hnr.2.1, hnr.2.2.1, hnr.2.2.2.1, hnr.2.2.2.2, Reg.ofParts_hi_lo]
  | cmov cond dst src =>
    have hnr := rexW_ne_nonRex dst.hiBit src.hiBit
    have hf := cond_op_fields 0x4#4 cond
    have hne := cmov_op_ne_af cond
    simp [encodeX86, decodeX86, hnr.1, hnr.2.1, hnr.2.2.1, hnr.2.2.2.1, hnr.2.2.2.2,
      hf.1, hf.2, hne, Reg.ofParts_hi_lo]
  | lea dst base disp32 =>
    have hnr := rexW_ne_nonRex dst.hiBit base.hiBit
    have hm := decMemDisp32_encMemDisp32 dst base disp32 rest
    unfold encodeX86
    simp only [List.cons_append]
    cases hmem : encMemDisp32 dst base disp32 ++ rest with
    | nil => simp [hmem] at hm
    | cons mrm tail =>
      rw [hmem] at hm
      simp [decodeX86, hnr.1, hnr.2.1, hnr.2.2.1, hnr.2.2.2.1, hnr.2.2.2.2, hm]
  | load64 dst base disp32 =>
    have hnr := rexW_ne_nonRex dst.hiBit base.hiBit
    have hm := decMemDisp32_encMemDisp32 dst base disp32 rest
    unfold encodeX86
    simp only [List.cons_append]
    cases hmem : encMemDisp32 dst base disp32 ++ rest with
    | nil => simp [hmem] at hm
    | cons mrm tail =>
      rw [hmem] at hm
      simp [decodeX86, hnr.1, hnr.2.1, hnr.2.2.1, hnr.2.2.2.1, hnr.2.2.2.2, hm]
  | store64 base disp32 src =>
    have hnr := rexW_ne_nonRex src.hiBit base.hiBit
    have hm := decMemDisp32_encMemDisp32 src base disp32 rest
    unfold encodeX86
    simp only [List.cons_append]
    cases hmem : encMemDisp32 src base disp32 ++ rest with
    | nil => simp [hmem] at hm
    | cons mrm tail =>
      rw [hmem] at hm
      have hmod : modrmMod mrm = 0b10#2 := by
        unfold encMemDisp32 at hmem
        split at hmem <;> simp only [List.cons_append, List.cons.injEq] at hmem <;>
          rw [← hmem.1] <;> exact modrmMod_modrm _ _ _
      simp [decodeX86, hnr.1, hnr.2.1, hnr.2.2.1, hnr.2.2.2.1, hnr.2.2.2.2, hmod, hm]

/-- Exact single-instruction round-trip with empty tail. -/
theorem decodeX86_encodeX86_exact (inst : Inst) :
    decodeX86 (encodeX86 inst) = some (inst, []) := by
  simpa using decodeX86_encodeX86 inst []

/-- Fuel-bounded multi-instruction stream decoder (fuel = byte count guarantees termination). -/
def decodeX86SeqAux : Nat → List (BitVec 8) → Option (List Inst)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bytes =>
    match decodeX86 bytes with
    | none => none
    | some (inst, rest) =>
      match decodeX86SeqAux fuel rest with
      | none => none
      | some insts => some (inst :: insts)

/-- Decode a complete machine-byte sequence into a list of x86-64 instructions. -/
def decodeX86Seq (bytes : List (BitVec 8)) : Option (List Inst) :=
  decodeX86SeqAux bytes.length bytes

private theorem decodeX86SeqAux_encodeX86Seq (insts : List Inst) (fuel : Nat)
    (hfuel : insts.length ≤ fuel) :
    decodeX86SeqAux fuel (encodeX86Seq insts) = some insts := by
  induction insts generalizing fuel with
  | nil => simp [encodeX86Seq, decodeX86SeqAux]
  | cons inst rest ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ f =>
      have hne : encodeX86 inst ++ encodeX86Seq rest ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        rw [List.length_append, encodeX86_length, List.length_nil] at hlen
        have hpos := instByteLen_pos inst
        omega
      cases hcons : encodeX86 inst ++ encodeX86Seq rest with
      | nil => exact absurd hcons hne
      | cons b bs =>
        simp only [encodeX86Seq, List.flatMap_cons]
        change decodeX86SeqAux (f + 1) (encodeX86 inst ++ encodeX86Seq rest) = some (inst :: rest)
        rw [hcons]
        simp only [decodeX86SeqAux]
        rw [← hcons, decodeX86_encodeX86 inst (encodeX86Seq rest)]
        have hrest := ih f (Nat.le_of_succ_le_succ hfuel)
        simp [hrest]

private theorem length_le_encodeX86Seq_length (insts : List Inst) :
    insts.length ≤ (encodeX86Seq insts).length := by
  induction insts with
  | nil => simp [encodeX86Seq]
  | cons inst rest ih =>
    simp only [encodeX86Seq, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [encodeX86_length]
    have hpos := instByteLen_pos inst
    omega

/-- **Exact Multi-Instruction Machine-Byte Round-Trip (`decodeX86Seq_encodeX86Seq`)**. -/
theorem decodeX86Seq_encodeX86Seq (insts : List Inst) :
    decodeX86Seq (encodeX86Seq insts) = some insts :=
  decodeX86SeqAux_encodeX86Seq insts (encodeX86Seq insts).length (length_le_encodeX86Seq_length insts)

/-! ### Exact Operational Semantics (`step`, `stepSeq`, `stepArch`, `stepsArch`) -/

/-- Exact single-instruction x86-64 architectural transition `State → Inst → Option State`. -/
def step (s : State) (inst : Inst) : Option State :=
  let nextRip := s.rip + BitVec.ofNat 64 (instByteLen inst)
  match inst with
  | .movReg dst src =>
    some { writeReg s dst (readReg s src) with rip := nextRip }
  | .movImm64 dst imm64 =>
    some { writeReg s dst imm64 with rip := nextRip }
  | .addReg dst src =>
    let a := readReg s dst
    let b := readReg s src
    some { writeReg s dst (a + b) with rip := nextRip, flags := addFlags a b }
  | .addImm32 dst imm32 =>
    let a := readReg s dst
    let b := imm32.signExtend 64
    some { writeReg s dst (a + b) with rip := nextRip, flags := addFlags a b }
  | .subReg dst src =>
    let a := readReg s dst
    let b := readReg s src
    some { writeReg s dst (a - b) with rip := nextRip, flags := subFlags a b }
  | .subImm32 dst imm32 =>
    let a := readReg s dst
    let b := imm32.signExtend 64
    some { writeReg s dst (a - b) with rip := nextRip, flags := subFlags a b }
  | .imulReg dst src =>
    let a := readReg s dst
    let b := readReg s src
    let res := a * b
    let ov := res.toInt != a.toInt * b.toInt
    some { writeReg s dst res with rip := nextRip, flags := ⟨s.flags.zf, ov, s.flags.sf, ov⟩ }
  | .andReg dst src =>
    let res := readReg s dst &&& readReg s src
    some { writeReg s dst res with rip := nextRip, flags := logicFlags res }
  | .orReg dst src =>
    let res := readReg s dst ||| readReg s src
    some { writeReg s dst res with rip := nextRip, flags := logicFlags res }
  | .xorReg dst src =>
    let res := readReg s dst ^^^ readReg s src
    some { writeReg s dst res with rip := nextRip, flags := logicFlags res }
  | .notReg dst =>
    some { writeReg s dst (~~~(readReg s dst)) with rip := nextRip }
  | .negReg dst =>
    let b := readReg s dst
    some { writeReg s dst (-b) with rip := nextRip, flags := subFlags 0#64 b }
  | .shlCl dst =>
    let amt := (readReg s RCX).toNat % 64
    let res := readReg s dst <<< amt
    some { writeReg s dst res with rip := nextRip, flags := shlFlags s.flags (readReg s dst) amt }
  | .shrCl dst =>
    let amt := (readReg s RCX).toNat % 64
    let res := readReg s dst >>> amt
    some { writeReg s dst res with rip := nextRip, flags := shrFlags s.flags (readReg s dst) amt }
  | .sarCl dst =>
    let amt := (readReg s RCX).toNat % 64
    let res := BitVec.sshiftRight (readReg s dst) amt
    some { writeReg s dst res with rip := nextRip, flags := sarFlags s.flags (readReg s dst) amt }
  | .shlImm dst imm8 =>
    let amt := imm8.toNat % 64
    let res := readReg s dst <<< amt
    some { writeReg s dst res with rip := nextRip, flags := shlFlags s.flags (readReg s dst) amt }
  | .shrImm dst imm8 =>
    let amt := imm8.toNat % 64
    let res := readReg s dst >>> amt
    some { writeReg s dst res with rip := nextRip, flags := shrFlags s.flags (readReg s dst) amt }
  | .sarImm dst imm8 =>
    let amt := imm8.toNat % 64
    let res := BitVec.sshiftRight (readReg s dst) amt
    some { writeReg s dst res with rip := nextRip, flags := sarFlags s.flags (readReg s dst) amt }
  | .cmpReg lhs rhs =>
    some { s with rip := nextRip, flags := subFlags (readReg s lhs) (readReg s rhs) }
  | .cmov cond dst src =>
    let v := if cond.eval s.flags then readReg s src else readReg s dst
    some { writeReg s dst v with rip := nextRip }
  | .lea dst base disp32 =>
    let addr := readReg s base + disp32.signExtend 64
    some { writeReg s dst addr with rip := nextRip }
  | .load64 dst base disp32 =>
    let addr := readReg s base + disp32.signExtend 64
    some { writeReg s dst (load64 s.mem addr) with rip := nextRip }
  | .store64 base disp32 src =>
    let addr := readReg s base + disp32.signExtend 64
    some { s with mem := store64 s.mem addr (readReg s src), rip := nextRip }
  | .jmp rel32 =>
    some { s with rip := nextRip + rel32.signExtend 64 }
  | .jcc cond rel32 =>
    let target := if cond.eval s.flags then nextRip + rel32.signExtend 64 else nextRip
    some { s with rip := target }
  | .call rel32 =>
    let sp' := readReg s RSP - 8#64
    let mem' := store64 s.mem sp' nextRip
    some { writeReg s RSP sp' with mem := mem', rip := nextRip + rel32.signExtend 64 }
  | .ret =>
    let sp := readReg s RSP
    let retAddr := load64 s.mem sp
    some { writeReg s RSP (sp + 8#64) with rip := retAddr }
  | .nop =>
    some { s with rip := nextRip }

/-- Sequential execution of a list of decoded x86-64 instructions. -/
def stepSeq (s : State) : List Inst → Option State
  | [] => some s
  | inst :: rest =>
    match step s inst with
    | none => none
    | some s' => stepSeq s' rest

/-! ### Determinism & Sequential Composition Theorems -/

theorem step_deterministic (s : State) (inst : Inst) (s1 s2 : State)
    (h1 : step s inst = some s1) (h2 : step s inst = some s2) : s1 = s2 := by
  rw [h1] at h2
  exact Option.some.inj h2

@[simp] theorem stepSeq_nil (s : State) : stepSeq s [] = some s := rfl

@[simp] theorem stepSeq_cons (s : State) (inst : Inst) (rest : List Inst) :
    stepSeq s (inst :: rest) = (step s inst).bind (fun s' => stepSeq s' rest) := by
  cases h : step s inst <;> simp [stepSeq, h]

theorem stepSeq_append (s : State) (xs ys : List Inst) :
    stepSeq s (xs ++ ys) = (stepSeq s xs).bind (fun s' => stepSeq s' ys) := by
  induction xs generalizing s with
  | nil => simp [stepSeq]
  | cons inst rest ih =>
    simp only [List.cons_append, stepSeq_cons]
    cases h : step s inst with
    | none => rfl
    | some s' => exact ih s'

/-- `CALL rel32` followed immediately by `RET` restores `RSP` and returns to `s.rip + 5`. -/
theorem step_call_ret_roundtrip (s : State) (rel32 : BitVec 32) :
    ∃ s', stepSeq s [.call rel32, .ret] = some s' ∧
      s'.rip = s.rip + 5#64 ∧
      readReg s' RSP = readReg s RSP := by
  simp only [stepSeq_cons, stepSeq_nil, step, instByteLen, Option.bind_some]
  refine ⟨_, rfl, ?_, ?_⟩
  · simp [readReg, writeReg, store64_load64_same]
  · simp only [readReg, writeReg, beq_self_eq_true, ↓reduceIte]
    bv_omega

/-! ### Raw Machine-Byte Fetch-Decode-Execute (`stepArch`, `stepsArch`) -/

/-- Fetch `n` consecutive bytes from `code` starting at `addr`. -/
def fetchBytes (code : CodeMem) (addr : BitVec 64) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => code addr :: fetchBytes code (addr + 1#64) n

/-- Proposition asserting `code` holds exact bytes `bs` starting at `addr`. -/
def CodeBytesMatch (code : CodeMem) (addr : BitVec 64) : List (BitVec 8) → Prop
  | [] => True
  | b :: rest => code addr = b ∧ CodeBytesMatch code (addr + 1#64) rest

/-- Single architectural fetch-decode-execute step from raw bytes in `s.code` at `s.rip`. -/
def stepArch (s : State) : Option State :=
  match decodeX86 (fetchBytes s.code s.rip 15) with
  | some (inst, _) => step s inst
  | none => none

/-- Execute `n` architectural fetch-decode-execute steps. -/
def stepsArch : Nat → State → Option State
  | 0, s => some s
  | n + 1, s =>
    match stepArch s with
    | none => none
    | some s' => stepsArch n s'

@[simp] theorem stepsArch_zero (s : State) : stepsArch 0 s = some s := rfl

@[simp] theorem stepsArch_succ (n : Nat) (s : State) :
    stepsArch (n + 1) s = (stepArch s).bind (stepsArch n) := by
  cases h : stepArch s <;> simp [stepsArch, h]

theorem stepArch_deterministic (s s1 s2 : State)
    (h1 : stepArch s = some s1) (h2 : stepArch s = some s2) : s1 = s2 := by
  rw [h1] at h2
  exact Option.some.inj h2

theorem stepsArch_deterministic (n : Nat) (s s1 s2 : State)
    (h1 : stepsArch n s = some s1) (h2 : stepsArch n s = some s2) : s1 = s2 := by
  rw [h1] at h2
  exact Option.some.inj h2

/-- `true` iff `inst` is straight-line (advances `RIP` by `instByteLen inst`, preserves `code`). -/
def isStraightLine : Inst → Bool
  | .jmp _ | .jcc _ _ | .call _ | .ret => false
  | _ => true

theorem step_straightLine (s : State) (inst : Inst) (hsl : isStraightLine inst = true) :
    ∃ s', step s inst = some s' ∧
      s'.rip = s.rip + BitVec.ofNat 64 (instByteLen inst) ∧
      s'.code = s.code := by
  cases inst with
  | jmp _ | jcc _ _ | call _ | ret => cases hsl
  | movReg _ _ | movImm64 _ _ | addReg _ _ | addImm32 _ _ | subReg _ _ | subImm32 _ _
  | imulReg _ _ | andReg _ _ | orReg _ _ | xorReg _ _ | notReg _ | negReg _
  | shlCl _ | shrCl _ | sarCl _ | shlImm _ _ | shrImm _ _ | sarImm _ _
  | cmpReg _ _ | cmov _ _ _ | lea _ _ _ | load64 _ _ _ | store64 _ _ _ | nop =>
    dsimp only [step]
    exact ⟨_, rfl, rfl, rfl⟩

private theorem codeBytesMatch_append (code : CodeMem) (addr : BitVec 64)
    (xs ys : List (BitVec 8)) (h : CodeBytesMatch code addr (xs ++ ys)) :
    CodeBytesMatch code addr xs ∧ CodeBytesMatch code (addr + BitVec.ofNat 64 xs.length) ys := by
  induction xs generalizing addr with
  | nil =>
    simp only [List.nil_append, List.length_nil] at h ⊢
    exact ⟨trivial, by simpa using h⟩
  | cons b rest ih =>
    simp only [List.cons_append, CodeBytesMatch, List.length_cons] at h ⊢
    rcases ih (addr + 1#64) h.2 with ⟨hxs, hys⟩
    refine ⟨⟨h.1, hxs⟩, ?_⟩
    have haddr : addr + BitVec.ofNat 64 (rest.length + 1) = (addr + 1#64) + BitVec.ofNat 64 rest.length := by
      have h1 : BitVec.ofNat 64 (rest.length + 1) = 1#64 + BitVec.ofNat 64 rest.length := by
        rw [Nat.add_comm, BitVec.ofNat_add]
      rw [h1, ← BitVec.add_assoc]
    rw [haddr]
    exact hys

private theorem fetchBytes_of_codeBytesMatch (code : CodeMem) (addr : BitVec 64)
    (xs : List (BitVec 8)) (n : Nat) (hlen : xs.length ≤ n)
    (hmatch : CodeBytesMatch code addr xs) :
    ∃ tail, fetchBytes code addr n = xs ++ tail := by
  induction xs generalizing addr n with
  | nil =>
    exact ⟨fetchBytes code addr n, rfl⟩
  | cons b rest ih =>
    cases n with
    | zero => simp at hlen
    | succ m =>
      simp only [CodeBytesMatch] at hmatch
      rcases ih (addr + 1#64) m (by simp at hlen; omega) hmatch.2 with ⟨tail, htail⟩
      exact ⟨tail, by simp [fetchBytes, hmatch.1, htail]⟩

/--
**Raw Machine-Byte Execution Equivalence (`stepSeq_matches_stepsArch`)**:
Executing the raw x86-64 machine bytes `encodeX86Seq insts` loaded at `s.rip` via architectural
fetch-decode-execute (`stepsArch insts.length s`) produces the EXACT same state as `stepSeq s insts`!
-/
theorem stepSeq_matches_stepsArch (insts : List Inst) (s : State)
    (hsl : ∀ i ∈ insts, isStraightLine i = true)
    (hcode : CodeBytesMatch s.code s.rip (encodeX86Seq insts)) :
    stepsArch insts.length s = stepSeq s insts := by
  induction insts generalizing s with
  | nil => rfl
  | cons inst rest ih =>
    simp only [encodeX86Seq, List.flatMap_cons] at hcode
    rcases codeBytesMatch_append s.code s.rip (encodeX86 inst) (encodeX86Seq rest) hcode with
      ⟨hhead, htail⟩
    have hsl0 : isStraightLine inst = true := hsl inst (List.Mem.head rest)
    have hsl_rest : ∀ i ∈ rest, isStraightLine i = true :=
      fun i hi => hsl i (List.Mem.tail inst hi)
    have hle15 : (encodeX86 inst).length ≤ 15 := by
      rw [encodeX86_length]; exact instByteLen_le_15 inst
    rcases fetchBytes_of_codeBytesMatch s.code s.rip (encodeX86 inst) 15 hle15 hhead with
      ⟨tail, hfetch⟩
    rcases step_straightLine s inst hsl0 with ⟨s', hstep, hrip', hcode'⟩
    have harch : stepArch s = some s' := by
      simp only [stepArch, hfetch, decodeX86_encodeX86]
      exact hstep
    simp only [List.length_cons, stepsArch_succ, harch, Option.bind_some, stepSeq_cons, hstep]
    apply ih s' hsl_rest
    rw [hcode', hrip', ← encodeX86_length inst]
    exact htail

/-! ### Exact Single-Instruction Stepping Lemmas (for Certified Translation Validation) -/

theorem step_movReg (s : State) (dst src : Reg) :
    step s (.movReg dst src) =
      some { writeReg s dst (readReg s src) with rip := s.rip + 3#64 } := rfl

theorem step_movImm64 (s : State) (dst : Reg) (imm64 : BitVec 64) :
    step s (.movImm64 dst imm64) =
      some { writeReg s dst imm64 with rip := s.rip + 10#64 } := rfl

theorem step_addReg (s : State) (dst src : Reg) :
    step s (.addReg dst src) =
      some { writeReg s dst (readReg s dst + readReg s src) with
             rip := s.rip + 3#64, flags := addFlags (readReg s dst) (readReg s src) } := rfl

theorem step_addImm32 (s : State) (dst : Reg) (imm32 : BitVec 32) :
    step s (.addImm32 dst imm32) =
      some { writeReg s dst (readReg s dst + imm32.signExtend 64) with
             rip := s.rip + 7#64, flags := addFlags (readReg s dst) (imm32.signExtend 64) } := rfl

theorem step_subReg (s : State) (dst src : Reg) :
    step s (.subReg dst src) =
      some { writeReg s dst (readReg s dst - readReg s src) with
             rip := s.rip + 3#64, flags := subFlags (readReg s dst) (readReg s src) } := rfl

theorem step_subImm32 (s : State) (dst : Reg) (imm32 : BitVec 32) :
    step s (.subImm32 dst imm32) =
      some { writeReg s dst (readReg s dst - imm32.signExtend 64) with
             rip := s.rip + 7#64, flags := subFlags (readReg s dst) (imm32.signExtend 64) } := rfl

theorem step_imulReg (s : State) (dst src : Reg) :
    step s (.imulReg dst src) =
      let a := readReg s dst
      let b := readReg s src
      let res := a * b
      let ov := res.toInt != a.toInt * b.toInt
      some { writeReg s dst res with rip := s.rip + 4#64, flags := ⟨s.flags.zf, ov, s.flags.sf, ov⟩ } := rfl

theorem step_andReg (s : State) (dst src : Reg) :
    step s (.andReg dst src) =
      let res := readReg s dst &&& readReg s src
      some { writeReg s dst res with rip := s.rip + 3#64, flags := logicFlags res } := rfl

theorem step_orReg (s : State) (dst src : Reg) :
    step s (.orReg dst src) =
      let res := readReg s dst ||| readReg s src
      some { writeReg s dst res with rip := s.rip + 3#64, flags := logicFlags res } := rfl

theorem step_xorReg (s : State) (dst src : Reg) :
    step s (.xorReg dst src) =
      let res := readReg s dst ^^^ readReg s src
      some { writeReg s dst res with rip := s.rip + 3#64, flags := logicFlags res } := rfl

theorem step_notReg (s : State) (dst : Reg) :
    step s (.notReg dst) =
      some { writeReg s dst (~~~(readReg s dst)) with rip := s.rip + 3#64 } := rfl

theorem step_negReg (s : State) (dst : Reg) :
    step s (.negReg dst) =
      some { writeReg s dst (-(readReg s dst)) with
             rip := s.rip + 3#64, flags := subFlags 0#64 (readReg s dst) } := rfl

theorem step_shlCl (s : State) (dst : Reg) :
    step s (.shlCl dst) =
      some { writeReg s dst (readReg s dst <<< ((readReg s RCX).toNat % 64)) with rip := s.rip + 3#64,
             flags := shlFlags s.flags (readReg s dst) ((readReg s RCX).toNat % 64) } := rfl

theorem step_shrCl (s : State) (dst : Reg) :
    step s (.shrCl dst) =
      some { writeReg s dst (readReg s dst >>> ((readReg s RCX).toNat % 64)) with rip := s.rip + 3#64,
             flags := shrFlags s.flags (readReg s dst) ((readReg s RCX).toNat % 64) } := rfl

theorem step_sarCl (s : State) (dst : Reg) :
    step s (.sarCl dst) =
      some { writeReg s dst (BitVec.sshiftRight (readReg s dst) ((readReg s RCX).toNat % 64)) with rip := s.rip + 3#64,
             flags := sarFlags s.flags (readReg s dst) ((readReg s RCX).toNat % 64) } := rfl

theorem step_shlImm (s : State) (dst : Reg) (imm8 : BitVec 8) :
    step s (.shlImm dst imm8) =
      some { writeReg s dst (readReg s dst <<< (imm8.toNat % 64)) with rip := s.rip + 4#64,
             flags := shlFlags s.flags (readReg s dst) (imm8.toNat % 64) } := rfl

theorem step_shrImm (s : State) (dst : Reg) (imm8 : BitVec 8) :
    step s (.shrImm dst imm8) =
      some { writeReg s dst (readReg s dst >>> (imm8.toNat % 64)) with rip := s.rip + 4#64,
             flags := shrFlags s.flags (readReg s dst) (imm8.toNat % 64) } := rfl

theorem step_sarImm (s : State) (dst : Reg) (imm8 : BitVec 8) :
    step s (.sarImm dst imm8) =
      some { writeReg s dst (BitVec.sshiftRight (readReg s dst) (imm8.toNat % 64)) with rip := s.rip + 4#64,
             flags := sarFlags s.flags (readReg s dst) (imm8.toNat % 64) } := rfl

theorem step_cmpReg (s : State) (lhs rhs : Reg) :
    step s (.cmpReg lhs rhs) =
      some { s with rip := s.rip + 3#64, flags := subFlags (readReg s lhs) (readReg s rhs) } := rfl

theorem step_cmov (s : State) (cond : Cond) (dst src : Reg) :
    step s (.cmov cond dst src) =
      some { writeReg s dst (if cond.eval s.flags then readReg s src else readReg s dst) with
             rip := s.rip + 4#64 } := rfl

theorem step_lea (s : State) (dst base : Reg) (disp32 : BitVec 32) :
    step s (.lea dst base disp32) =
      some { writeReg s dst (readReg s base + disp32.signExtend 64) with
             rip := s.rip + BitVec.ofNat 64 (instByteLen (.lea dst base disp32)) } := rfl

theorem step_load64 (s : State) (dst base : Reg) (disp32 : BitVec 32) :
    step s (.load64 dst base disp32) =
      some { writeReg s dst (load64 s.mem (readReg s base + disp32.signExtend 64)) with
             rip := s.rip + BitVec.ofNat 64 (instByteLen (.load64 dst base disp32)) } := rfl

theorem step_store64 (s : State) (base : Reg) (disp32 : BitVec 32) (src : Reg) :
    step s (.store64 base disp32 src) =
      some { s with mem := store64 s.mem (readReg s base + disp32.signExtend 64) (readReg s src),
                    rip := s.rip + BitVec.ofNat 64 (instByteLen (.store64 base disp32 src)) } := rfl

/--
Exact 3-instruction x86-64 `MOV rd, rf; CMP ra, rb; CMOVcc rd, rt` branchless select theorem:
when `rd` does not alias `ra`, `rb`, or `rt`, sets `rd` to `rt` if `evalIntCond c a b` else `rf`,
preserving all other GPRs and memory.
-/
theorem stepSeq_mov_cmp_cmov (s : State) (rd ra rb rt rf : Reg) (c : BlazeLir.IntCond)
    (hda : rd ≠ ra) (hdb : rd ≠ rb) (hdt : rd ≠ rt) :
    stepSeq s [.movReg rd rf, .cmpReg ra rb, .cmov (intCondToX86 c) rd rt] =
      some { writeReg s rd (if BlazeLir.evalIntCond c (readReg s ra) (readReg s rb)
                            then readReg s rt else readReg s rf)
             with rip := s.rip + 3#64 + 3#64 + 4#64
                  flags := subFlags (readReg s ra) (readReg s rb) } := by
  simp only [stepSeq_cons, stepSeq_nil, step_movReg, step_cmpReg, step_cmov, Option.bind_some]
  have hra : readReg { writeReg s rd (readReg s rf) with rip := s.rip + 3#64 } ra = readReg s ra :=
    readReg_writeReg_other s rd ra _ hda.symm
  have hrb : readReg { writeReg s rd (readReg s rf) with rip := s.rip + 3#64 } rb = readReg s rb :=
    readReg_writeReg_other s rd rb _ hdb.symm
  have hrt : readReg { writeReg s rd (readReg s rf) with
                       rip := s.rip + 3#64 + 3#64,
                       flags := subFlags (readReg s ra) (readReg s rb) } rt = readReg s rt :=
    readReg_writeReg_other s rd rt _ hdt.symm
  have hrd : readReg { writeReg s rd (readReg s rf) with
                       rip := s.rip + 3#64 + 3#64,
                       flags := subFlags (readReg s ra) (readReg s rb) } rd = readReg s rf :=
    readReg_writeReg_same s rd _
  rw [hra, hrb, hrt, hrd, x86_cmp_cond_matches_intCond c (readReg s ra) (readReg s rb)]
  congr 1
  simp only [writeReg]
  congr 1
  funext r'
  by_cases h : r' = rd <;> simp [h]

end BlazeSemantics.X86_64
