import BlazeAarch64.Armv8Isa
import BlazeAarch64.Encode
import BlazeAarch64.SotaRefinement
import BlazeAarch64.BinaryVerifier
import BlazeLir.Semantics

/-!
# BlazeSemantics.AArch64 — Unified Formal AArch64 ISA Operational Semantics

Canonical bridge extending `BlazeAarch64` (zero ISA duplication!) for end-to-end
optimizer and lowering verification (`BlazeSemantics.TransVal`):

1. **Unified Machine State & Step Semantics**:
   Re-exports `BlazeAarch64.ArmState` (31×64-bit GPRs + `SP` + `PC` + `NZCV` + byte-addressed `Mem`),
   `BlazeAarch64.ArmInst`, `BlazeAarch64.decode`, `BlazeAarch64.encInst`, `BlazeAarch64.execInst`,
   `BlazeAarch64.stepArch`, and `BlazeAarch64.stepsArch`, plus sequential instruction-list execution
   `stepSeq` and architectural pseudo-instructions (`mul`, `cmpReg`, `cmpImm`, `movReg`).
2. **Determinism & Multi-Step Compositionality**:
   `step_deterministic`, `stepArch_deterministic`, `stepsArch_deterministic`, `stepSeq_append`,
   and exact `stepSeq` ↔ `stepsArch` refinement over encoded raw 32-bit machine words.
3. **Byte / 16-bit / 32-bit / 64-bit Little-Endian Memory Round-Trips**:
   `store16_load16_same` and `store32_load32_same` complementing `loadByte_storeByte_same`
   and `store64_load64_same`.
4. **Complete `IntCond ↔ AArch64 Cond` NZCV Flag Bridge**:
   `cmp_cond_matches_intCond` proves all 10 `BlazeLir.IntCond` predicates match hardware
   `CMP`/`SUBS` `NZCV` evaluation bit-for-bit across all `BitVec 64 × BitVec 64`.
5. **Direct SFI Memory-Bounds & Verifier Connection**:
   `masked_offset_in_slice_bounds` and `verified_blob_sfi_memory_bounds` connect directly to
   `BlazeAarch64.verifyAarch64Blob_sound`.

Core Lean 4 only — zero `sorry`, zero custom axioms.
-/

namespace BlazeSemantics.AArch64

open BlazeAarch64

/-! ### Canonical Re-Exports (Single Source of Truth with `BlazeAarch64`) -/

abbrev State := BlazeAarch64.ArmState
abbrev Inst := BlazeAarch64.ArmInst
abbrev Reg := BlazeAarch64.Reg
abbrev Cond := BlazeAarch64.Cond
abbrev Flags := BlazeAarch64.PState
abbrev Mem := BlazeAarch64.Mem

abbrev decode := BlazeAarch64.decode
abbrev encode := BlazeAarch64.encInst

/-- Single-instruction architectural transition `State → Inst → Option State`. -/
def step (s : State) (inst : Inst) : Option State :=
  BlazeAarch64.execInst inst s

/-- Sequential execution of a list of decoded AArch64 instructions. -/
def stepSeq (s : State) : List Inst → Option State
  | [] => some s
  | inst :: rest =>
    match step s inst with
    | none => none
    | some s' => stepSeq s' rest

/-! ### Standard Architectural Pseudo-Instruction Constructors -/

/-- `MUL Xd, Xn, Xm` is the exact Armv8-A alias `MADD Xd, Xn, Xm, XZR`. -/
def Inst.mul (rd rn rm : Reg) : Inst := .madd rd rn rm XZR

/-- `CMP Xn, Xm` is the exact Armv8-A alias `SUBS XZR, Xn, Xm`. -/
def Inst.cmpReg (rn rm : Reg) : Inst := .subsReg XZR rn rm

/-- `CMP Xn, #imm12` is the exact Armv8-A alias `SUBS XZR, Xn, #imm12`. -/
def Inst.cmpImm (rn : Reg) (imm12 : BitVec 12) (lsl12 : Bool := false) : Inst :=
  .subsImm XZR rn imm12 lsl12

/-- `MOV Xd, Xm` is the exact Armv8-A alias `ORR Xd, XZR, Xm`. -/
def Inst.movReg (rd rm : Reg) : Inst := .orrReg rd XZR rm

/-! ### Determinism & Sequential Composition Theorems -/

theorem step_deterministic (s : State) (inst : Inst) (s1 s2 : State)
    (h1 : step s inst = some s1) (h2 : step s inst = some s2) : s1 = s2 := by
  rw [h1] at h2
  exact Option.some.inj h2

theorem stepArch_deterministic (s s1 s2 : State)
    (h1 : stepArch s = some s1) (h2 : stepArch s = some s2) : s1 = s2 := by
  rw [h1] at h2
  exact Option.some.inj h2

theorem stepsArch_deterministic (n : Nat) (s s1 s2 : State)
    (h1 : stepsArch n s = some s1) (h2 : stepsArch n s = some s2) : s1 = s2 := by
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

theorem decode_encode (inst : Inst) : decode (encode inst) = some inst :=
  BlazeAarch64.decode_encInst inst

/-- `true` iff `inst` is a straight-line (non-branching, non-trapping) instruction. -/
def isStraightLine : Inst → Bool
  | .b _ | .bl _ | .bCond _ _ | .cbz _ _ | .cbnz _ _ | .br _ | .blr _ | .ret _ | .brk _ => false
  | _ => true

/-- Any straight-line instruction steps to a state with `pc + 4`, unchanged `code`, no trap, and `btiActive = false`. -/
theorem step_straightLine (s : State) (inst : Inst)
    (hsl : isStraightLine inst = true)
    (htrap : s.trapped = none)
    (hbti : s.btiActive = false) :
    ∃ s', step s inst = some s' ∧
      s'.pc = s.pc + 4#64 ∧ s'.code = s.code ∧ s'.trapped = none ∧ s'.btiActive = false := by
  have hwg : ∀ (t : State) r v,
      (writeGpr t r v).code = t.code ∧
      (writeGpr t r v).trapped = t.trapped ∧
      (writeGpr t r v).btiActive = t.btiActive := by
    intro t r v; unfold writeGpr; split <;> simp
  have hwgs : ∀ (t : State) r v,
      (writeGprSp t r v).code = t.code ∧
      (writeGprSp t r v).trapped = t.trapped ∧
      (writeGprSp t r v).btiActive = t.btiActive := by
    intro t r v; unfold writeGprSp; split <;> simp
  cases inst <;>
    simp only [isStraightLine, Bool.false_eq_true] at hsl <;>
    simp only [step, execInst, hbti, Bool.false_eq_true, ↓reduceIte] <;>
    refine ⟨_, rfl, rfl, ?_, ?_, ?_⟩ <;>
    simp [hwg, hwgs, htrap, hbti]

/--
**Raw 32-Bit Machine-Code Equivalence**:
Executing the encoded 32-bit machine words `insts.map encode` loaded at `s.pc` via architectural
fetch-decode-execute (`stepsArch insts.length s`) produces the exact same state as `stepSeq s insts`.
-/
theorem stepSeq_matches_stepsArch (insts : List Inst) (s : State)
    (hsl : ∀ i ∈ insts, isStraightLine i = true)
    (htrap : s.trapped = none)
    (hbti : s.btiActive = false)
    (hcode : CodeMatches s.code s.pc (insts.map encode)) :
    stepsArch insts.length s = stepSeq s insts := by
  induction insts generalizing s with
  | nil => rfl
  | cons inst rest ih =>
    simp only [List.map_cons, CodeMatches] at hcode
    rcases hcode with ⟨hhead, htail⟩
    have hsl0 : isStraightLine inst = true := hsl inst (List.Mem.head rest)
    have hsl_rest : ∀ i ∈ rest, isStraightLine i = true :=
      fun i hi => hsl i (List.Mem.tail inst hi)
    rcases step_straightLine s inst hsl0 htrap hbti with ⟨s', hstep, hpc', hcode', htrap', hbti'⟩
    have harch : stepArch s = some s' := by
      simp only [stepArch, htrap, hhead, decode_encode]
      exact hstep
    simp only [List.length_cons, stepsArch_succ, harch, Option.bind_some, stepSeq_cons, hstep]
    apply ih s' hsl_rest htrap' hbti'
    rw [hcode', hpc']
    exact htail

/-! ### Little-Endian 16-Bit & 32-Bit Memory Round-Trips -/

private theorem add_off_ne (a j k : BitVec 64) (h : j ≠ k) : a + j ≠ a + k := by
  intro heq
  apply h
  have h1 : (a + j) - a = (a + k) - a := congrArg (· - a) heq
  simpa using h1

private theorem storeByte_eq (m : Mem) (a : BitVec 64) (b : BitVec 8) :
    storeByte m a b a = b := by
  simp [storeByte]

private theorem storeByte_ne (m : Mem) (a a' : BitVec 64) (b : BitVec 8) (h : a' ≠ a) :
    storeByte m a b a' = m a' := by
  simp [storeByte, h]

/-- 16-bit little-endian memory round-trip: `load16 (store16 m a v) a = v`. -/
theorem store16_load16_same (m : Mem) (a : BitVec 64) (v : BitVec 16) :
    load16 (store16 m a v) a = v := by
  have h01 : a ≠ a + 1#64 := by
    intro h
    exact add_off_ne a 0#64 1#64 (by decide) (by rw [BitVec.add_zero]; exact h)
  simp only [load16, store16, storeByte_eq, storeByte_ne _ _ _ _ h01]
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  split
  · simp [BitVec.getLsbD_eq_getElem, hi]
  · have h : 8 + (i - 8) = i := by omega
    simp [BitVec.getLsbD_eq_getElem, hi, h]

/-- 32-bit little-endian memory round-trip: `load32 (store32 m a v) a = v`. -/
theorem store32_load32_same (m : Mem) (a : BitVec 64) (v : BitVec 32) :
    load32 (store32 m a v) a = v := by
  have h01 : a ≠ a + 1#64 := by
    intro h
    exact add_off_ne a 0#64 1#64 (by decide) (by rw [BitVec.add_zero]; exact h)
  have h02 : a ≠ a + 2#64 := by
    intro h
    exact add_off_ne a 0#64 2#64 (by decide) (by rw [BitVec.add_zero]; exact h)
  have h03 : a ≠ a + 3#64 := by
    intro h
    exact add_off_ne a 0#64 3#64 (by decide) (by rw [BitVec.add_zero]; exact h)
  have h12 : a + 1#64 ≠ a + 2#64 := add_off_ne a 1#64 2#64 (by decide)
  have h13 : a + 1#64 ≠ a + 3#64 := add_off_ne a 1#64 3#64 (by decide)
  have h23 : a + 2#64 ≠ a + 3#64 := add_off_ne a 2#64 3#64 (by decide)
  simp only [load32, store32,
    storeByte_eq,
    storeByte_ne _ _ _ _ h03, storeByte_ne _ _ _ _ h02, storeByte_ne _ _ _ _ h01,
    storeByte_ne _ _ _ _ h13, storeByte_ne _ _ _ _ h12,
    storeByte_ne _ _ _ _ h23]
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

/-! ### Exact `BlazeLir.IntCond ↔ AArch64.Cond` Hardware Flag Bridge -/

/-- Exact mapping from Blaze AIR/LIR integer comparison predicates to AArch64 `Cond`. -/
def intCondToArm : BlazeLir.IntCond → Cond
  | .eq  => .eq
  | .ne  => .ne
  | .ult => .lo
  | .ule => .ls
  | .ugt => .hi
  | .uge => .hs
  | .slt => .lt
  | .sle => .le
  | .sgt => .gt
  | .sge => .ge

/-- Helper: unsigned `x ≤ y` iff `!(y < x)` on `BitVec 64`. -/
private theorem ule_iff_not_ult_swap (x y : BitVec 64) :
    x.ule y = !(y.ult x) := by
  simp only [BitVec.ule, BitVec.ult]
  cases h : decide (y.toNat < x.toNat) <;> simp_all <;> omega

/-- Helper: unsigned `y < x` iff `x ≥ y ∧ x ≠ y`. -/
private theorem ult_swap_iff_uge_and_ne (x y : BitVec 64) :
    y.ult x = (x.toNat ≥ y.toNat && x != y) := by
  by_cases h : y.toNat < x.toNat
  · have hge : x.toNat ≥ y.toNat := by omega
    have hne : x ≠ y := by intro heq; subst heq; omega
    simp [BitVec.ult, h, hge, hne]
  · by_cases hge : x.toNat ≥ y.toNat
    · have heq : x = y := BitVec.eq_of_toNat_eq (by omega)
      simp [BitVec.ult, heq]
    · simp [BitVec.ult, h, hge]

/--
**All 10 Integer Comparisons Match Hardware `CMP`/`SUBS` `NZCV` Flags Bit-for-Bit**:
For EVERY `c : BlazeLir.IntCond` and EVERY `x y : BitVec 64`, evaluating `intCondToArm c`
on the `NZCV` flags computed by `CMP Xn, Xm` (`addWithCarry x (~~~y) true`) equals
`BlazeLir.evalIntCond c x y`.
-/
theorem cmp_cond_matches_intCond (c : BlazeLir.IntCond) (x y : BitVec 64) :
    (intCondToArm c).eval (addWithCarry x (~~~y) true).2 = BlazeLir.evalIntCond c x y := by
  cases c with
  | eq =>
    have h := cmp_eq_iff_eq x y
    simp only [intCondToArm, BlazeLir.evalIntCond]
    cases hev : Cond.eval .eq (addWithCarry x (~~~y) true).2 with
    | true =>
      have hxy := h.mp hev
      simp [hxy]
    | false =>
      have hne : x ≠ y := fun hxy => by
        have := h.mpr hxy; rw [hev] at this; cases this
      simp [beq_false_of_ne hne]
  | ne =>
    have h := cmp_eq_iff_eq x y
    simp only [intCondToArm, Cond.eval, BlazeLir.evalIntCond]
    cases hz : (addWithCarry x (~~~y) true).2.z with
    | true =>
      have hxy : x = y := h.mp hz
      simp [hxy]
    | false =>
      have hne : x ≠ y := fun hxy => by
        have : (addWithCarry x (~~~y) true).2.z = true := h.mpr hxy
        rw [hz] at this; cases this
      simp [bne_iff_ne, hne]
  | ult =>
    have h := cmp_lt_unsigned_iff_lo x y
    simp only [intCondToArm, BlazeLir.evalIntCond, BitVec.ult]
    cases hev : Cond.eval .lo (addWithCarry x (~~~y) true).2 with
    | true =>
      have hlt := h.mp hev
      simp [hlt]
    | false =>
      have hge : ¬(x.toNat < y.toNat) := fun hlt => by
        have := h.mpr hlt; rw [hev] at this; cases this
      simp [hge]
  | uge =>
    have h := cmp_ge_unsigned_iff_hs x y
    simp only [intCondToArm, BlazeLir.evalIntCond, BitVec.ule]
    cases hev : Cond.eval .hs (addWithCarry x (~~~y) true).2 with
    | true =>
      have hge := h.mp hev
      simp [hge]
    | false =>
      have hlt : ¬(y.toNat ≤ x.toNat) := fun hge => by
        have := h.mpr hge; rw [hev] at this; cases this
      simp [hlt]
  | ugt =>
    have hhs := cmp_ge_unsigned_iff_hs x y
    have heq := cmp_eq_iff_eq x y
    simp only [intCondToArm, Cond.eval, BlazeLir.evalIntCond]
    rw [ult_swap_iff_uge_and_ne]
    cases hc : (addWithCarry x (~~~y) true).2.c with
    | true =>
      have hge : y.toNat ≤ x.toNat := hhs.mp hc
      cases hz : (addWithCarry x (~~~y) true).2.z with
      | true =>
        have hxy : x = y := heq.mp hz
        simp [hxy]
      | false =>
        have hne : x ≠ y := fun hxy => by
          have : (addWithCarry x (~~~y) true).2.z = true := heq.mpr hxy
          rw [hz] at this; cases this
        simp [hge, bne_iff_ne, hne]
    | false =>
      have hnge : ¬(y.toNat ≤ x.toNat) := fun hge => by
        have : (addWithCarry x (~~~y) true).2.c = true := hhs.mpr hge
        rw [hc] at this; cases this
      have hnge' : ¬(x.toNat ≥ y.toNat) := hnge
      simp [hnge']
  | ule =>
    have hhs := cmp_ge_unsigned_iff_hs x y
    have heq := cmp_eq_iff_eq x y
    simp only [intCondToArm, Cond.eval, BlazeLir.evalIntCond]
    rw [ule_iff_not_ult_swap, ult_swap_iff_uge_and_ne]
    cases hc : (addWithCarry x (~~~y) true).2.c with
    | true =>
      have hge : y.toNat ≤ x.toNat := hhs.mp hc
      cases hz : (addWithCarry x (~~~y) true).2.z with
      | true =>
        have hxy : x = y := heq.mp hz
        simp [hxy]
      | false =>
        have hne : x ≠ y := fun hxy => by
          have : (addWithCarry x (~~~y) true).2.z = true := heq.mpr hxy
          rw [hz] at this; cases this
        simp [hge, bne_iff_ne, hne]
    | false =>
      have hnge : ¬(y.toNat ≤ x.toNat) := fun hge => by
        have : (addWithCarry x (~~~y) true).2.c = true := hhs.mpr hge
        rw [hc] at this; cases this
      have hnge' : ¬(x.toNat ≥ y.toNat) := hnge
      simp [hnge']
  | slt =>
    have h := cmp_lt_signed_iff_lt x y
    simp only [intCondToArm, BlazeLir.evalIntCond, BitVec.slt]
    cases hev : Cond.eval .lt (addWithCarry x (~~~y) true).2 with
    | true =>
      have hlt := h.mp hev
      simp [hlt]
    | false =>
      have hge : ¬(x.toInt < y.toInt) := fun hlt => by
        have := h.mpr hlt; rw [hev] at this; cases this
      simp [hge]
  | sle =>
    have h := cmp_le_signed_iff_le x y
    simp only [intCondToArm, BlazeLir.evalIntCond, BitVec.sle]
    cases hev : Cond.eval .le (addWithCarry x (~~~y) true).2 with
    | true =>
      have hle := h.mp hev
      simp [hle]
    | false =>
      have hgt : ¬(x.toInt ≤ y.toInt) := fun hle => by
        have := h.mpr hle; rw [hev] at this; cases this
      simp [hgt]
  | sgt =>
    have h := cmp_gt_signed_iff_gt x y
    simp only [intCondToArm, BlazeLir.evalIntCond, BitVec.slt]
    cases hev : Cond.eval .gt (addWithCarry x (~~~y) true).2 with
    | true =>
      have hgt := h.mp hev
      simp [hgt]
    | false =>
      have hle : ¬(y.toInt < x.toInt) := fun hgt => by
        have := h.mpr hgt; rw [hev] at this; cases this
      simp [hle]
  | sge =>
    have h := cmp_ge_signed_iff_ge x y
    simp only [intCondToArm, BlazeLir.evalIntCond, BitVec.sle]
    cases hev : Cond.eval .ge (addWithCarry x (~~~y) true).2 with
    | true =>
      have hge := h.mp hev
      simp [hge]
    | false =>
      have hlt : ¬(y.toInt ≤ x.toInt) := fun hge => by
        have := h.mpr hge; rw [hev] at this; cases this
      simp [hlt]

/-! ### Exact Single-Instruction Stepping Lemmas (for Translation Validation) -/

theorem step_addReg (s : State) (rd rn rm : Reg) (hbti : s.btiActive = false) :
    step s (.addReg rd rn rm) =
      some { writeGpr s rd (readGpr s rn + readGpr s rm) with pc := s.pc + 4#64 } := by
  simp [step, execInst, hbti, addWithCarry_false_val]

theorem step_addImm (s : State) (rd rn : Reg) (imm12 : BitVec 12) (lsl12 : Bool)
    (hbti : s.btiActive = false) (hrd : rd ≠ XZR) (hrn : rn ≠ XZR) :
    step s (.addImm rd rn imm12 lsl12) =
      some { writeGpr s rd (readGpr s rn + aluImm64 imm12 lsl12) with pc := s.pc + 4#64 } := by
  have hsp_rd : rd ≠ SP_REG := hrd
  have hsp_rn : rn ≠ SP_REG := hrn
  simp [step, execInst, hbti, addWithCarry_false_val, readGprSp, readGpr, writeGprSp, writeGpr,
    hsp_rd, hsp_rn, hrd, hrn]

theorem step_subReg (s : State) (rd rn rm : Reg) (hbti : s.btiActive = false) :
    step s (.subReg rd rn rm) =
      some { writeGpr s rd (readGpr s rn - readGpr s rm) with pc := s.pc + 4#64 } := by
  simp [step, execInst, hbti, addWithCarry_sub_val]

theorem step_subImm (s : State) (rd rn : Reg) (imm12 : BitVec 12) (lsl12 : Bool)
    (hbti : s.btiActive = false) (hrd : rd ≠ XZR) (hrn : rn ≠ XZR) :
    step s (.subImm rd rn imm12 lsl12) =
      some { writeGpr s rd (readGpr s rn - aluImm64 imm12 lsl12) with pc := s.pc + 4#64 } := by
  have hsp_rd : rd ≠ SP_REG := hrd
  have hsp_rn : rn ≠ SP_REG := hrn
  simp [step, execInst, hbti, addWithCarry_sub_val, readGprSp, readGpr, writeGprSp, writeGpr,
    hsp_rd, hsp_rn, hrd, hrn]

theorem step_mul (s : State) (rd rn rm : Reg) (hbti : s.btiActive = false) :
    step s (Inst.mul rd rn rm) =
      some { writeGpr s rd (readGpr s rn * readGpr s rm) with pc := s.pc + 4#64 } := by
  simp [step, Inst.mul, execInst, hbti, readGpr_xzr]

theorem step_andReg (s : State) (rd rn rm : Reg) (hbti : s.btiActive = false) :
    step s (.andReg rd rn rm) =
      some { writeGpr s rd (readGpr s rn &&& readGpr s rm) with pc := s.pc + 4#64 } := by
  simp [step, execInst, hbti]

theorem step_orrReg (s : State) (rd rn rm : Reg) (hbti : s.btiActive = false) :
    step s (.orrReg rd rn rm) =
      some { writeGpr s rd (readGpr s rn ||| readGpr s rm) with pc := s.pc + 4#64 } := by
  simp [step, execInst, hbti]

theorem step_eorReg (s : State) (rd rn rm : Reg) (hbti : s.btiActive = false) :
    step s (.eorReg rd rn rm) =
      some { writeGpr s rd (readGpr s rn ^^^ readGpr s rm) with pc := s.pc + 4#64 } := by
  simp [step, execInst, hbti]

theorem step_movReg (s : State) (rd rm : Reg) (hbti : s.btiActive = false) :
    step s (Inst.movReg rd rm) =
      some { writeGpr s rd (readGpr s rm) with pc := s.pc + 4#64 } := by
  simp [step, Inst.movReg, execInst, hbti, readGpr_xzr]

theorem step_lslv (s : State) (rd rn rm : Reg) (hbti : s.btiActive = false) :
    step s (.lslv rd rn rm) =
      some { writeGpr s rd (readGpr s rn <<< ((readGpr s rm).toNat % 64)) with pc := s.pc + 4#64 } := by
  simp [step, execInst, hbti]

theorem step_lsrv (s : State) (rd rn rm : Reg) (hbti : s.btiActive = false) :
    step s (.lsrv rd rn rm) =
      some { writeGpr s rd (readGpr s rn >>> ((readGpr s rm).toNat % 64)) with pc := s.pc + 4#64 } := by
  simp [step, execInst, hbti]

theorem step_asrv (s : State) (rd rn rm : Reg) (hbti : s.btiActive = false) :
    step s (.asrv rd rn rm) =
      some { writeGpr s rd (BitVec.sshiftRight (readGpr s rn) ((readGpr s rm).toNat % 64)) with pc := s.pc + 4#64 } := by
  simp [step, execInst, hbti]

theorem step_udiv (s : State) (rd rn rm : Reg) (hbti : s.btiActive = false) :
    step s (.udiv rd rn rm) =
      some { writeGpr s rd (armUdiv64 (readGpr s rn) (readGpr s rm)) with pc := s.pc + 4#64 } := by
  simp [step, execInst, hbti]

theorem step_movz (s : State) (rd : Reg) (imm16 : BitVec 16) (hw : BitVec 2)
    (hbti : s.btiActive = false) :
    step s (.movz rd imm16 hw) =
      some { writeGpr s rd (imm16.zeroExtend 64 <<< (hw.toNat * 16)) with pc := s.pc + 4#64 } := by
  simp [step, execInst, hbti]

theorem step_cmpReg (s : State) (rn rm : Reg) (hbti : s.btiActive = false) :
    step s (Inst.cmpReg rn rm) =
      some { s with pc := s.pc + 4#64, nzcv := (addWithCarry (readGpr s rn) (~~~(readGpr s rm)) true).2 } := by
  simp [step, Inst.cmpReg, execInst, hbti, writeGpr_xzr]

theorem step_csel (s : State) (rd rn rm : Reg) (cond : Cond) (hbti : s.btiActive = false) :
    step s (.csel rd rn rm cond) =
      some { writeGpr s rd (if cond.eval s.nzcv then readGpr s rn else readGpr s rm) with pc := s.pc + 4#64 } := by
  simp [step, execInst, hbti]

theorem step_ldrImm64_zero (s : State) (rt rn : Reg) (hbti : s.btiActive = false) (hrn : rn ≠ XZR) :
    step s (.ldrImm64 rt rn 0#12) =
      some { writeGpr s rt (load64 s.mem (readGpr s rn)) with pc := s.pc + 4#64 } := by
  have hsp : rn ≠ SP_REG := hrn
  simp [step, execInst, hbti, readGprSp, readGpr, hsp, hrn]

theorem step_strImm64_zero (s : State) (rt rn : Reg) (hbti : s.btiActive = false) (hrn : rn ≠ XZR) :
    step s (.strImm64 rt rn 0#12) =
      some { s with mem := store64 s.mem (readGpr s rn) (readGpr s rt), pc := s.pc + 4#64 } := by
  have hsp : rn ≠ SP_REG := hrn
  simp [step, execInst, hbti, readGprSp, readGpr, hsp, hrn]

/--
Exact 2-instruction `CMP` + `CSEL` semantics: sets `rd` to `rt` if `evalIntCond c a b` else `rf`,
preserving all other GPRs and memory.
-/
theorem stepSeq_cmp_csel (s : State) (rd ra rb rt rf : Reg) (c : BlazeLir.IntCond)
    (hbti : s.btiActive = false) :
    stepSeq s [Inst.cmpReg ra rb, .csel rd rt rf (intCondToArm c)] =
      some { writeGpr s rd (if BlazeLir.evalIntCond c (readGpr s ra) (readGpr s rb)
                            then readGpr s rt else readGpr s rf)
             with pc := s.pc + 4#64 + 4#64
                  nzcv := (addWithCarry (readGpr s ra) (~~~(readGpr s rb)) true).2 } := by
  rw [stepSeq_cons, step_cmpReg s ra rb hbti]
  simp only [Option.bind_some, stepSeq_cons, stepSeq_nil]
  let s1 : State := { s with pc := s.pc + 4#64, nzcv := (addWithCarry (readGpr s ra) (~~~(readGpr s rb)) true).2 }
  have hbti1 : s1.btiActive = false := hbti
  rw [step_csel s1 rd rt rf (intCondToArm c) hbti1]
  simp only [Option.bind_some]
  have hr1 : readGpr s1 rt = readGpr s rt := rfl
  have hr2 : readGpr s1 rf = readGpr s rf := rfl
  rw [hr1, hr2, show s1.nzcv = (addWithCarry (readGpr s ra) (~~~(readGpr s rb)) true).2 from rfl,
      cmp_cond_matches_intCond c (readGpr s ra) (readGpr s rb)]
  unfold writeGpr
  by_cases hrd : rd == XZR <;> simp [s1, hrd]

/-! ### SFI Memory-Bounds & `BlazeAarch64.BinaryVerifier` Bridge Theorems -/

/--
Power-of-two SFI bitmask containment: for ANY untrusted 64-bit offset `off`, masking with
`(1 <<< k) - 1` (`k < 64`) and adding to `base` (with `base + 2^k ≤ 2^64`) stays strictly
within `[base, base + 2^k)`.
-/
theorem masked_offset_in_slice_bounds (base off : BitVec 64) (k : Nat)
    (hk : k < 64) (hbound : base.toNat + 2 ^ k ≤ 2 ^ 64) :
    let mask : BitVec 64 := ((1#64 : BitVec 64) <<< k) - 1#64
    let addr : BitVec 64 := base + (off &&& mask)
    base.toNat ≤ addr.toNat ∧ addr.toNat < base.toNat + 2 ^ k := by
  intro mask addr
  have hpow_lt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hk
  have hpow_pos : 0 < 2 ^ k := Nat.pow_pos (by omega)
  have hshift : ((1#64 : BitVec 64) <<< k).toNat = 2 ^ k := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64), Nat.one_mul, Nat.mod_eq_of_lt hpow_lt]
  have hmask_nat : mask.toNat = 2 ^ k - 1 := by
    show (((1#64 : BitVec 64) <<< k) - 1#64).toNat = 2 ^ k - 1
    rw [BitVec.toNat_sub, hshift]
    simp only [BitVec.toNat_ofNat]
    have h1 : 1 % 2 ^ 64 = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have heq : 2 ^ 64 - 1 + 2 ^ k = 2 ^ 64 + (2 ^ k - 1) := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hand_lt : (off &&& mask).toNat < 2 ^ k := by
    rw [BitVec.toNat_and]
    have hle : off.toNat &&& mask.toNat ≤ mask.toNat := Nat.and_le_right
    omega
  have haddr_nat : addr.toNat = base.toNat + (off &&& mask).toNat := by
    show (base + (off &&& mask)).toNat = base.toNat + (off &&& mask).toNat
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

/--
**SFI Memory-Bounds & Safety Bridge to `BlazeAarch64.BinaryVerifier`**:
Any AArch64 machine-code blob accepted by `verifyAarch64Blob` guarantees:
1. Every traced address lies in the tenant slice, bounded stack, or hostcall table.
2. No `SVC` or `MRS` executes. The stack pointer stays in bounds and each hostcall
   targets a valid table slot.
3. Architectural execution terminates in bounded steps.
-/
theorem verified_blob_sfi_memory_bounds
    (words : List (BitVec 32)) (policy : VerifyPolicy) (hostcalls : HostcallTable)
    (basePc hostRetPc hostcallBase base mask len : BitVec 64) (k : Nat)
    (hk : k < 64)
    (hmask : mask = ((1#64 : BitVec 64) <<< k) - 1#64)
    (hbound : base.toNat + 2 ^ k ≤ 2 ^ 64)
    (hlen_pos : 0 < len.toNat) (hlen_le : len.toNat ≤ 2 ^ k)
    (hretOut : ∀ j, j < words.length → hostRetPc ≠ basePc + BitVec.ofNat 64 (4 * j))
    (hhostcallOut : ∀ (slot : BitVec 12) (j : Nat), j < words.length →
      hostcalls slot ≠ basePc + BitVec.ofNat 64 (4 * j))
    (hv : verifyAarch64Blob words policy = true)
    (s0 : State)
    (hsp0 : MAX_SFI_FRAME_BYTES ≤ s0.sp.toNat)
    (hhcBound : hostcallBase.toNat + 8 * HOSTCALL_TABLE_SLOTS ≤ 2 ^ 64)
    (hcode0 : s0.code = loadCode basePc words)
    (hpc0 : s0.pc = basePc)
    (hhcBase0 : readGpr s0 HOSTCALL_TABLE_REG = hostcallBase)
    (hbase0 : readGpr s0 SLICE_BASE_REG = base)
    (hmask0 : readGpr s0 SLICE_MASK_REG = mask)
    (hlen0 : readGpr s0 SLICE_LEN_REG = len)
    (hlr0 : readGpr s0 LR_REG = hostRetPc)
    (hfuel0 : 0 ≤ (readGpr s0 FUEL_REG).toInt) :
    (∀ (mispredicts : List Bool) (stEnd : VeriSpecState),
      stepsVeriSpec hostcalls mispredicts ⟨s0, false, false, [], [], []⟩ = some stEnd →
        (∀ addr, addr ∈ stEnd.memTrace → VerifiedAddr base hostcallBase k s0.sp.toNat addr) ∧
        (∀ w, w ∈ stEnd.execWords → isSvcWord w = false ∧ isMrsWord w = false) ∧
        (s0.sp.toNat - MAX_SFI_FRAME_BYTES ≤ stEnd.arch.sp.toNat ∧ stEnd.arch.sp.toNat ≤ s0.sp.toNat) ∧
        (∀ tgt, tgt ∈ stEnd.hostcallTrace →
          ∃ slot : BitVec 12, slot.toNat < HOSTCALL_TABLE_SLOTS ∧ tgt = hostcalls slot)) ∧
    (∃ steps sEnd,
      steps ≤ (readGpr s0 FUEL_REG).toInt.toNat * (words.length + 2) + words.length + 2 ∧
      stepsVeriArch hostcalls steps s0 = some sEnd ∧
      stepVeriArch hostcalls sEnd = none) := by
  have hsound := verifyAarch64Blob_sound words policy hostcalls basePc hostRetPc hostcallBase
    base mask len k hk hmask hbound hlen_pos hlen_le hretOut hhostcallOut hv
    s0 hsp0 hhcBound hcode0 hpc0 hhcBase0 hbase0 hmask0 hlen0 hlr0 hfuel0
  obtain ⟨_, hspec, _, hterm⟩ := hsound
  refine ⟨fun ms stEnd hrun => ?_, hterm⟩
  obtain ⟨hexec, hmem, hsp, hcalls, _⟩ := hspec ms stEnd hrun
  exact ⟨hmem, fun w hw => ⟨(hexec w hw).1, (hexec w hw).2.1⟩, hsp, hcalls⟩

end BlazeSemantics.AArch64
