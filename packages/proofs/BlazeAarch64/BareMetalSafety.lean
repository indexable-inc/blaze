import BlazeAarch64.Armv8Isa
import BlazeAarch64.Encode
import BlazeAarch64.SotaRefinement

/-!
# Bare-Metal AArch64 Security & Termination Proofs

Machine-checked zero-`sorry` proofs over raw emitted 32-bit AArch64 machine words (`BitVec 32`)
establishing Blaze's serverless bare-metal isolation guarantees:

1. **`aarch64_fuel_terminates`**: A loop with the two-word fuel check and a total,
   fuel-nonincreasing body exits or traps in at most `initial_fuel + 1` header visits.
2. **`aarch64_slh_speculative_slice_isolation`**: Under explicit adversarial speculative
   execution (`stepSpec` where a mispredicted `B.HS` falls through despite `idx ≥ len`), the
   exact 5-word sequence `[CMP, B.HS, CSEL LO, CSDB, LDR]` ALWAYS issues memory addresses
   strictly inside `[base, base + len)` — BOTH architecturally and speculatively.
3. **`aarch64_slice_mask_containment`**: Power-of-two `TenantMemorySlice` bitmasking
   `base + (off &&& (2^k - 1))` emitted as `[AND, ADD]` is strictly contained in `[base, base + 2^k)`
   for EVERY 64-bit untrusted offset `off : BitVec 64`.
4. **`aarch64_end_to_end_witness`** (and `aarch64_fuel_trap_witness`): Concrete non-vacuity
   witnesses stepping raw emitted `BitVec 32` words through `BTI c`, `MSR SSBS, #0`, fuel check,
   SLH bounds check + `CSDB` + `LDR`, and `RET` (or `BRK` trap).
-/

namespace BlazeAarch64

/-! ### Theorem 1: Bare-Metal AArch64 Fuel Termination (`aarch64_fuel_terminates_trace`) -/

/-- Exact 2-word serverless fuel check emitted at function entries and loop backedges. -/
def emitFuelCheck (weight : BitVec 12) (trapOff : BitVec 19) : List (BitVec 32) :=
  [ encSubsImm X27 X27 weight false
  , encBCond .le trapOff ]

private theorem x27_ne_xzr : X27 ≠ XZR := by decide

private theorem readGprSp_eq_readGpr (s : ArmState) (r : Reg) (h : r ≠ XZR) :
    readGprSp s r = readGpr s r := by
  have hsp : r ≠ SP_REG := h
  simp [readGprSp, readGpr, beq_false_of_ne hsp, beq_false_of_ne h]

private theorem aluImm64_false_toInt (w : BitVec 12) :
    (aluImm64 w false).toInt = (w.toNat : Int) := by
  have hlt : w.toNat < 2 ^ 12 := w.isLt
  have hnat : (aluImm64 w false).toNat = w.toNat := by
    simp only [aluImm64, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toInt_eq_toNat_cond, hnat]
  have hhalf : 2 * w.toNat < 2 ^ 64 := by omega
  simp [hhalf]

/--
Exact single-iteration semantics of the 2-word fuel check `[SUBS x27, x27, #weight; B.LE trap]`:
- If `fuel ≤ weight`, branches to `trapPc = s.pc + 4 + branchOff19 trapOff`.
- If `fuel > weight`, falls through to `s.pc + 8` with `x27` strictly decreased by `weight`
  and remaining strictly positive (`0 < newFuel < oldFuel`).
-/
theorem fuel_check_step (s : ArmState) (weight : BitVec 12) (trapOff : BitVec 19)
    (hw : 1 ≤ weight.toNat)
    (htrap : s.trapped = none)
    (hbti : s.btiActive = false)
    (hnonneg : 0 ≤ (readGpr s X27).toInt)
    (hcode : CodeMatches s.code s.pc (emitFuelCheck weight trapOff)) :
    let fuel := readGpr s X27
    if fuel.toInt ≤ (weight.toNat : Int) then
      ∃ sT, stepsArch 2 s = some sT ∧
        sT.pc = s.pc + 4#64 + branchOff19 trapOff ∧
        sT.trapped = none ∧ sT.btiActive = false ∧ sT.code = s.code
    else
      ∃ sF, stepsArch 2 s = some sF ∧
        sF.pc = s.pc + 8#64 ∧
        sF.trapped = none ∧ sF.btiActive = false ∧ sF.code = s.code ∧
        0 < (readGpr sF X27).toInt ∧
        (readGpr sF X27).toInt = fuel.toInt - (weight.toNat : Int) := by
  rcases hcode with ⟨hc0, hc1, _⟩
  let fuel := readGpr s X27
  let w64 := aluImm64 weight false
  have hw_int : w64.toInt = (weight.toNat : Int) := aluImm64_false_toInt weight
  have hsp27 : readGprSp s X27 = fuel := readGprSp_eq_readGpr s X27 x27_ne_xzr
  have hpc8 : s.pc + 4#64 + 4#64 = s.pc + 8#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  let res := (addWithCarry fuel (~~~w64) true).1
  let flags := (addWithCarry fuel (~~~w64) true).2
  let s1 : ArmState := { writeGpr s X27 res with pc := s.pc + 4#64, nzcv := flags }
  have hstep0 : stepArch s = some s1 := by
    simp only [stepArch, htrap, hbti, hc0, decode_encSubsImm, execInst, Bool.false_eq_true,
      ↓reduceIte, hsp27, s1, res, flags, w64, fuel]
  have hs1_t : s1.trapped = none := by simp [s1, writeGpr, beq_false_of_ne x27_ne_xzr, htrap]
  have hs1_b : s1.btiActive = false := by simp [s1, writeGpr, beq_false_of_ne x27_ne_xzr, hbti]
  have hs1_c : s1.code (s.pc + 4#64) = some (encBCond .le trapOff) := by
    simpa [s1, writeGpr, beq_false_of_ne x27_ne_xzr] using hc1
  have hs1_code : s1.code = s.code := by simp [s1, writeGpr, beq_false_of_ne x27_ne_xzr]
  have hle_iff : Cond.eval .le flags = true ↔ fuel.toInt ≤ (weight.toNat : Int) := by
    rw [← hw_int]
    exact cmp_le_signed_iff_le fuel w64
  have hres_eq : res = fuel - w64 := addWithCarry_sub_val fuel w64
  dsimp only
  split
  · rename_i hle
    have hle' : fuel.toInt ≤ (weight.toNat : Int) := hle
    have hcond : Cond.eval .le flags = true := hle_iff.mpr hle'
    let sT : ArmState := { s1 with pc := s.pc + 4#64 + branchOff19 trapOff }
    have hstep1 : stepArch s1 = some sT := by
      have hpc1 : s1.pc = s.pc + 4#64 := rfl
      have hnz1 : s1.nzcv = flags := rfl
      simp only [stepArch, hs1_t, hpc1, hs1_c, decode_encBCond, execInst,
        hs1_b, Bool.false_eq_true, ↓reduceIte, hnz1, hcond, sT]
    refine ⟨sT, ?_, rfl, hs1_t, hs1_b, hs1_code⟩
    simp only [stepsArch, hstep0, hstep1]
  · rename_i hgt
    have hgt' : ¬ (fuel.toInt ≤ (weight.toNat : Int)) := hgt
    have hnonneg' : 0 ≤ fuel.toInt := hnonneg
    have hcond : Cond.eval .le flags = false := by
      cases hc : Cond.eval .le flags with
      | false => rfl
      | true => exact absurd (hle_iff.mp hc) hgt'
    let sF : ArmState := { s1 with pc := s.pc + 8#64 }
    have hstep1 : stepArch s1 = some sF := by
      have hpc1 : s1.pc = s.pc + 4#64 := rfl
      have hnz1 : s1.nzcv = flags := rfl
      simp only [stepArch, hs1_t, hpc1, hs1_c, decode_encBCond, execInst,
        hs1_b, Bool.false_eq_true, ↓reduceIte, hnz1, hcond, hpc8, sF]
    have hfuel_read : readGpr sF X27 = fuel - w64 := by
      rw [← hres_eq]
      change readGpr (writeGpr s X27 res) X27 = res
      exact readGpr_writeGpr_same s X27 res x27_ne_xzr
    have hfuel_lt : fuel.toInt < 2 ^ 63 := by simpa using (BitVec.toInt_lt (x := fuel))
    have hw_lt : weight.toNat < 2 ^ 12 := weight.isLt
    have hsub_int : (fuel - w64).toInt = fuel.toInt - (weight.toNat : Int) := by
      have hd : (fuel - w64).toInt = (fuel.toInt - w64.toInt).bmod (2 ^ 64) := BitVec.toInt_sub
      rw [hd, hw_int, Int.bmod_def]
      have hmod : (fuel.toInt - (weight.toNat : Int)) % ((2 ^ 64 : Nat) : Int) =
          fuel.toInt - (weight.toNat : Int) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hmod]
      split <;> omega
    refine ⟨sF, ?_, rfl, hs1_t, hs1_b, hs1_code, ?_, ?_⟩
    · simp only [stepsArch, hstep0, hstep1]
    · rw [hfuel_read, hsub_int]; omega
    · rw [hfuel_read, hsub_int]

/-- Outcome of running a fuel-metered loop body from fallthrough `headerPc + 8`. -/
inductive LoopBodyResult where
  | exited (sOut : ArmState)
  | backedge (sHead : ArmState)

/-- A trace counts header visits. The machine executes the check and trap, while
    the supplied total function summarizes execution of the body on fallthrough. -/
inductive FuelLoopRun (weight : BitVec 12) (bodyStep : ArmState → LoopBodyResult) :
    ArmState → Nat → ArmState → Prop where
  | trap {s t out : ArmState} :
      (readGpr s X27).toInt ≤ (weight.toNat : Int) →
      stepsArch 2 s = some t → stepArch t = some out →
      (∃ imm, out.trapped = some imm) → FuelLoopRun weight bodyStep s 1 out
  | exited {s f out : ArmState} :
      ¬ ((readGpr s X27).toInt ≤ (weight.toNat : Int)) →
      stepsArch 2 s = some f → bodyStep f = .exited out →
      FuelLoopRun weight bodyStep s 1 out
  | backedge {s f next out : ArmState} {n : Nat} :
      ¬ ((readGpr s X27).toInt ≤ (weight.toNat : Int)) →
      stepsArch 2 s = some f → bodyStep f = .backedge next →
      FuelLoopRun weight bodyStep next n out → FuelLoopRun weight bodyStep s (n + 1) out

/--
Bare-Metal AArch64 Fuel Termination (`aarch64_fuel_terminates_trace`):
For a header `[SUBS x27, x27, #weight; B.LE trap]` with trap block `BRK #trapImm`,
the trace reaches an exit or trap within the fuel bound plus one header visit.
The body must return an exit or a backedge satisfying `hbody` on every fallthrough.
-/
theorem aarch64_fuel_terminates_trace
    (headerPc : BitVec 64) (weight : BitVec 12) (trapOff : BitVec 19) (trapImm : BitVec 16)
    (hw : 1 ≤ weight.toNat)
    (bodyStep : ArmState → LoopBodyResult)
    (hbody : ∀ sF, sF.pc = headerPc + 8#64 → sF.trapped = none → sF.btiActive = false →
      0 < (readGpr sF X27).toInt →
      match bodyStep sF with
      | .exited _ => True
      | .backedge sNext =>
        sNext.pc = headerPc ∧ sNext.trapped = none ∧ sNext.btiActive = false ∧
        sNext.code = sF.code ∧
        0 ≤ (readGpr sNext X27).toInt ∧
        (readGpr sNext X27).toInt ≤ (readGpr sF X27).toInt) :
    ∀ (bound : Nat) (s0 : ArmState),
      s0.pc = headerPc →
      s0.trapped = none →
      s0.btiActive = false →
      0 ≤ (readGpr s0 X27).toInt →
      (readGpr s0 X27).toInt.toNat ≤ bound →
      CodeMatches s0.code headerPc (emitFuelCheck weight trapOff) →
      s0.code (headerPc + 4#64 + branchOff19 trapOff) = some (encBrk trapImm) →
      ∃ (iters : Nat) (sEnd : ArmState),
        iters ≤ bound + 1 ∧
        FuelLoopRun weight bodyStep s0 iters sEnd ∧
        (sEnd.trapped = some trapImm ∨
         ∃ sF, bodyStep sF = .exited sEnd) := by
  intro bound
  induction bound with
  | zero =>
    intro s0 hpc htrap hbti hnn hle hcode htrapCode
    have hfuel0 : (readGpr s0 X27).toInt ≤ (weight.toNat : Int) := by omega
    have hchk := fuel_check_step s0 weight trapOff hw htrap hbti hnn (hpc ▸ hcode)
    dsimp only at hchk
    simp only [hfuel0, ↓reduceIte] at hchk
    rcases hchk with ⟨sT, hsteps, hpcT, htrapT, hbtiT, hcodeT⟩
    let sTrapped : ArmState := { sT with trapped := some trapImm }
    have hbrk : stepArch sT = some sTrapped := by
      simp only [stepArch, htrapT, hcodeT, hpcT, hpc, htrapCode, decode_encBrk, execInst,
        hbtiT, Bool.false_eq_true, ↓reduceIte, sTrapped]
    exact ⟨1, sTrapped, Nat.le_refl 1, .trap hfuel0 hsteps hbrk ⟨trapImm, rfl⟩, Or.inl rfl⟩
  | succ k ih =>
    intro s0 hpc htrap hbti hnn hle hcode htrapCode
    have hchk := fuel_check_step s0 weight trapOff hw htrap hbti hnn (hpc ▸ hcode)
    dsimp only at hchk
    by_cases hlow : (readGpr s0 X27).toInt ≤ (weight.toNat : Int)
    · simp only [hlow, ↓reduceIte] at hchk
      rcases hchk with ⟨sT, hsteps, hpcT, htrapT, hbtiT, hcodeT⟩
      let sTrapped : ArmState := { sT with trapped := some trapImm }
      have hbrk : stepArch sT = some sTrapped := by
        simp only [stepArch, htrapT, hcodeT, hpcT, hpc, htrapCode, decode_encBrk, execInst,
          hbtiT, Bool.false_eq_true, ↓reduceIte, sTrapped]
      exact ⟨1, sTrapped, by omega, .trap hlow hsteps hbrk ⟨trapImm, rfl⟩, Or.inl rfl⟩
    · simp only [hlow, ↓reduceIte] at hchk
      rcases hchk with ⟨sF, hsteps, hpcF, htrapF, hbtiF, hcodeF, hposF, hdecF⟩
      have hb := hbody sF (hpc ▸ hpcF) htrapF hbtiF hposF
      cases hres : bodyStep sF with
      | exited sOut =>
        exact ⟨1, sOut, by omega, .exited hlow hsteps hres, Or.inr ⟨sF, hres⟩⟩
      | backedge sNext =>
        rw [hres] at hb
        rcases hb with ⟨hpcN, htrapN, hbtiN, hcodeN, hnnN, hleN⟩
        have hdrop : (readGpr sNext X27).toInt.toNat ≤ k := by omega
        have hcodeN' : CodeMatches sNext.code headerPc (emitFuelCheck weight trapOff) := by
          rw [hcodeN, hcodeF]; exact hcode
        have htrapCodeN' : sNext.code (headerPc + 4#64 + branchOff19 trapOff) = some (encBrk trapImm) := by
          rw [hcodeN, hcodeF]; exact htrapCode
        obtain ⟨iters, sEnd, hiters, hrun, hend⟩ := ih sNext hpcN htrapN hbtiN hnnN hdrop hcodeN' htrapCodeN'
        exact ⟨iters + 1, sEnd, by omega, .backedge hlow hsteps hres hrun, hend⟩

/-- The termination bound and outcome follow by forgetting the execution trace. -/
theorem aarch64_fuel_terminates
    (headerPc : BitVec 64) (weight : BitVec 12) (trapOff : BitVec 19) (trapImm : BitVec 16)
    (hw : 1 ≤ weight.toNat)
    (bodyStep : ArmState → LoopBodyResult)
    (hbody : ∀ sF, sF.pc = headerPc + 8#64 → sF.trapped = none → sF.btiActive = false →
      0 < (readGpr sF X27).toInt →
      match bodyStep sF with
      | .exited _ => True
      | .backedge sNext =>
        sNext.pc = headerPc ∧ sNext.trapped = none ∧ sNext.btiActive = false ∧
        sNext.code = sF.code ∧
        0 ≤ (readGpr sNext X27).toInt ∧
        (readGpr sNext X27).toInt ≤ (readGpr sF X27).toInt) :
    ∀ (bound : Nat) (s0 : ArmState),
      s0.pc = headerPc →
      s0.trapped = none →
      s0.btiActive = false →
      0 ≤ (readGpr s0 X27).toInt →
      (readGpr s0 X27).toInt.toNat ≤ bound →
      CodeMatches s0.code headerPc (emitFuelCheck weight trapOff) →
      s0.code (headerPc + 4#64 + branchOff19 trapOff) = some (encBrk trapImm) →
      ∃ (iters : Nat) (sEnd : ArmState),
        iters ≤ bound + 1 ∧
        (sEnd.trapped = some trapImm ∨
         ∃ sF, bodyStep sF = .exited sEnd) := fun bound s0 hpc ht hb hn hf hc htrap => by
  obtain ⟨iters, sEnd, hle, _, hres⟩ := aarch64_fuel_terminates_trace headerPc weight trapOff trapImm hw bodyStep hbody bound s0 hpc ht hb hn hf hc htrap
  exact ⟨iters, sEnd, hle, hres⟩

/-! ### Theorem 2: Bare-Metal AArch64 Spectre v1 SLH + Contiguous Slice Isolation -/

/--
Exact 5-word Spectre v1 Speculative Load Hardening (SLH) bounds-checked load emitted on bare AArch64:
```
  cmp  idx, len
  b.hs trapOff
  csel idx, idx, xzr, lo
  csdb
  ldr  dst, [base, idx]
```
-/
def emitSlhLoad64 (dst base idx len : Reg) (trapOff : BitVec 19) : List (BitVec 32) :=
  [ encCmpReg idx len
  , encBCond .hs trapOff
  , encCsel idx idx XZR .lo
  , encCsdb
  , encLdrReg64 dst base idx ]

/--
Adversarial Speculative Execution State for Spectre v1 Verification:
Tracks architectural state `arch`, whether the CPU is currently on a mispredicted branch path
(`speculating`), whether a `CSDB` data-value speculation barrier has resolved pending `CSEL`
dependencies (`csdbSynced`), and the complete `trace` of memory load addresses issued to memory/cache.
-/
structure SpecState where
  arch        : ArmState
  speculating : Bool
  csdbSynced  : Bool
  trace       : List (BitVec 64)

/--
Single-step adversarial speculative semantics (`stepSpec`):
- On `B.cond`: if `mispredict = true`, the adversary forces fallthrough (`pc + 4`) even when the
  branch condition holds (modeling Spectre v1 branch-predictor mis-training!).
- On `CSEL`: computes exact architectural conditional select.
- On `CSDB`: sets `csdbSynced := true`, serializing data-dependent speculation of prior `CSEL`
  outputs before any subsequent load address calculation (Armv8-A `CSDB` guarantee).
- On `LDR (register)`: records effective load address `readGprSp rn + readGpr rm` in `trace` and
  executes the architectural load.
-/
def stepSpec (mispredict : Bool) (st : SpecState) : Option SpecState :=
  match st.arch.trapped with
  | some _ => none
  | none =>
    match st.arch.code st.arch.pc with
    | none => none
    | some word =>
      match decode word with
      | none => none
      | some inst =>
        if st.arch.btiActive then
          match inst with
          | .btiC => some { st with arch := { st.arch with pc := st.arch.pc + 4#64, btiActive := false } }
          | _ => none
        else
          match inst with
          | .bCond cond imm19 =>
            let taken := cond.eval st.arch.nzcv
            if mispredict && taken then
              -- Adversarial Spectre v1 misprediction: falls through despite `taken = true`!
              some { st with
                arch := { st.arch with pc := st.arch.pc + 4#64 },
                speculating := true,
                csdbSynced := false }
            else
              let tgt := if taken then st.arch.pc + branchOff19 imm19 else st.arch.pc + 4#64
              some { st with arch := { st.arch with pc := tgt } }
          | .csdb =>
            some { st with
              arch := { st.arch with pc := st.arch.pc + 4#64 },
              csdbSynced := true }
          | .ldrReg64 rt rn rm =>
            let addr := readGprSp st.arch rn + readGpr st.arch rm
            let arch' := { writeGpr st.arch rt (load64 st.arch.mem addr) with pc := st.arch.pc + 4#64 }
            some { st with arch := arch', trace := st.trace ++ [addr] }
          | other =>
            match execInst other st.arch with
            | none => none
            | some arch' => some { st with arch := arch' }

/-- Run `n` adversarial speculative steps using per-step branch-misprediction directives. -/
def stepsSpec : List Bool → SpecState → Option SpecState
  | [], st => some st
  | m :: ms, st =>
    match stepSpec m st with
    | none => none
    | some st' => stepsSpec ms st'

/--
Bare-Metal AArch64 Spectre v1 SLH + Contiguous Slice Isolation (`aarch64_slh_speculative_slice_isolation`):
For the exact 5-word emitted SLH load sequence `[CMP, B.HS, CSEL LO, CSDB, LDR]`, under ANY
untrusted 64-bit index `idxVal : BitVec 64` and BOTH architectural execution (`mispredict = false`)
and adversarial branch misprediction (`mispredict = true`, forcing fallthrough on `idxVal ≥ lenVal`):
- Every memory address `addr` issued to cache/memory (`addr ∈ stEnd.trace`) satisfies
  `baseAddr.toNat ≤ addr.toNat ∧ addr.toNat < baseAddr.toNat + lenVal.toNat`!
- Under architectural OOB (`idxVal ≥ lenVal`, `mispredict = false`), control jumps to `trapOff`
  with ZERO memory accesses (`trace = []`).
- Under adversarial speculative OOB (`idxVal ≥ lenVal`, `mispredict = true`), `CSEL LO` clamps
  `idx := 0#64` and `CSDB` synchronizes speculation (`csdbSynced = true`), so `LDR` issues only
  `addr = baseAddr ∈ [baseAddr, baseAddr + lenVal)`!
-/
theorem aarch64_slh_speculative_slice_isolation
    (st0 : SpecState) (dst base idx len : Reg) (trapOff : BitVec 19) (mispredict : Bool)
    (hidx : idx ≠ XZR) (hbase : base ≠ XZR) (hidx_base : idx ≠ base)
    (htrap : st0.arch.trapped = none)
    (hbti : st0.arch.btiActive = false)
    (htrace0 : st0.trace = [])
    (hlen_pos : 0 < (readGpr st0.arch len).toNat)
    (hno_wrap : (readGpr st0.arch base).toNat + (readGpr st0.arch len).toNat < 2 ^ 64)
    (hcode : CodeMatches st0.arch.code st0.arch.pc (emitSlhLoad64 dst base idx len trapOff)) :
    if !mispredict && decide ((readGpr st0.arch len).toNat ≤ (readGpr st0.arch idx).toNat) then
      ∃ stT, stepsSpec [false, false] st0 = some stT ∧
        stT.arch.pc = st0.arch.pc + 4#64 + branchOff19 trapOff ∧
        stT.trace = []
    else
      ∃ stEnd, stepsSpec [false, mispredict, false, false, false] st0 = some stEnd ∧
        stEnd.csdbSynced = true ∧
        ∀ addr, addr ∈ stEnd.trace →
          (readGpr st0.arch base).toNat ≤ addr.toNat ∧
          addr.toNat < (readGpr st0.arch base).toNat + (readGpr st0.arch len).toNat := by
  rcases hcode with ⟨hc0, hc1, hc2, hc3, hc4, _⟩
  let baseAddr := readGpr st0.arch base
  let lenVal := readGpr st0.arch len
  let idxVal := readGpr st0.arch idx
  have hlen_pos' : 0 < lenVal.toNat := hlen_pos
  have hno_wrap' : baseAddr.toNat + lenVal.toNat < 2 ^ 64 := hno_wrap
  let flags := (addWithCarry idxVal (~~~lenVal) true).2
  have hcmp_dec : decode (encCmpReg idx len) = some (.subsReg XZR idx len) :=
    decode_encSubsReg XZR idx len
  have hhs_iff : Cond.eval .hs flags = true ↔ lenVal.toNat ≤ idxVal.toNat :=
    cmp_ge_unsigned_iff_hs idxVal lenVal
  have hlo_iff : Cond.eval .lo flags = true ↔ idxVal.toNat < lenVal.toNat :=
    cmp_lt_unsigned_iff_lo idxVal lenVal
  -- Step 1: `cmp idx, len` (`subs xzr, idx, len`)
  let a1 : ArmState := { st0.arch with pc := st0.arch.pc + 4#64, nzcv := flags }
  let st1 : SpecState := { st0 with arch := a1 }
  have hstep1 : stepSpec false st0 = some st1 := by
    simp only [stepSpec, htrap, hbti, hc0, hcmp_dec, Bool.false_eq_true, ↓reduceIte,
      execInst, writeGpr_xzr, st1, a1, flags, idxVal, lenVal]
  change if !mispredict && decide (lenVal.toNat ≤ idxVal.toNat) then _ else _
  by_cases hoob : lenVal.toNat ≤ idxVal.toNat
  · -- Out-of-bounds case: `idxVal ≥ lenVal` → `HS = true`, `LO = false`
    have hhs : Cond.eval .hs flags = true := hhs_iff.mpr hoob
    have hlo : Cond.eval .lo flags = false := by
      cases hc : Cond.eval .lo flags with
      | false => rfl
      | true => have := hlo_iff.mp hc; omega
    cases mispredict with
    | false =>
      -- Architectural OOB: `b.hs` taken, zero loads!
      simp only [Bool.not_false, Bool.true_and, decide_eq_true hoob, ↓reduceIte]
      let stT : SpecState := { st1 with arch := { a1 with pc := st0.arch.pc + 4#64 + branchOff19 trapOff } }
      have hstep2 : stepSpec false st1 = some stT := by
        simp only [stepSpec, st1, a1, htrap, hbti, hc1, decode_encBCond, Bool.false_eq_true,
          ↓reduceIte, Bool.false_and, hhs, stT]
      refine ⟨stT, ?_, rfl, htrace0⟩
      simp only [stepsSpec, hstep1, hstep2]
    | true =>
      -- Adversarial Spectre v1 misprediction: `b.hs` falls through despite `HS = true`!
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      let a2 : ArmState := { a1 with pc := st0.arch.pc + 4#64 + 4#64 }
      let st2 : SpecState := { st1 with arch := a2, speculating := true, csdbSynced := false }
      have hstep2 : stepSpec true st1 = some st2 := by
        simp only [stepSpec, st1, a1, htrap, hbti, hc1, decode_encBCond, Bool.false_eq_true,
          ↓reduceIte, hhs, Bool.and_self, st2, a2]
      -- Step 3: `csel idx, idx, xzr, lo` sets `idx := 0#64` because `LO = false`!
      let a3 : ArmState := { writeGpr a2 idx 0#64 with pc := st0.arch.pc + 4#64 + 4#64 + 4#64 }
      let st3 : SpecState := { st2 with arch := a3 }
      have hstep3 : stepSpec false st2 = some st3 := by
        simp only [stepSpec, st2, a2, a1, htrap, hbti, hc2, decode_encCsel, Bool.false_eq_true,
          ↓reduceIte, execInst, hlo, readGpr_xzr, st3, a3]
      -- Step 4: `csdb` sets `csdbSynced := true`
      let a4 : ArmState := { a3 with pc := st0.arch.pc + 4#64 + 4#64 + 4#64 + 4#64 }
      let st4 : SpecState := { st3 with arch := a4, csdbSynced := true }
      have ha3_trap : a3.trapped = none := by simp [a3, a2, a1, writeGpr, beq_false_of_ne hidx, htrap]
      have ha3_bti : a3.btiActive = false := by simp [a3, a2, a1, writeGpr, beq_false_of_ne hidx, hbti]
      have ha3_code : a3.code = st0.arch.code := by simp [a3, a2, a1, writeGpr, beq_false_of_ne hidx]
      have hstep4 : stepSpec false st3 = some st4 := by
        have hpc3 : a3.pc = st0.arch.pc + 4#64 + 4#64 + 4#64 := rfl
        simp only [stepSpec, st3, ha3_trap, ha3_code, hpc3, hc3, decode_encCsdb,
          ha3_bti, Bool.false_eq_true, ↓reduceIte, st4, a4]
      -- Step 5: `ldr dst, [base, idx]` computes effective address `baseAddr + 0#64 = baseAddr`!
      have ha4_idx : readGpr a4 idx = 0#64 := by
        change readGpr (writeGpr a2 idx 0#64) idx = 0#64
        exact readGpr_writeGpr_same a2 idx 0#64 hidx
      have ha4_base : readGprSp a4 base = baseAddr := by
        rw [readGprSp_eq_readGpr a4 base hbase]
        change readGpr (writeGpr a2 idx 0#64) base = baseAddr
        rw [readGpr_writeGpr_other a2 idx base 0#64 hidx_base.symm]
        rfl
      let a5 : ArmState := { writeGpr a4 dst (load64 a4.mem baseAddr) with
                             pc := st0.arch.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 }
      let st5 : SpecState := { st4 with arch := a5, trace := [baseAddr] }
      have hstep5 : stepSpec false st4 = some st5 := by
        have hpc4 : a4.pc = st0.arch.pc + 4#64 + 4#64 + 4#64 + 4#64 := rfl
        have ht4 : a4.trapped = none := ha3_trap
        have hb4 : a4.btiActive = false := ha3_bti
        have hc4' : a4.code = st0.arch.code := ha3_code
        simp only [stepSpec, st4, ht4, hc4', hpc4, hc4, decode_encLdrReg64,
          hb4, Bool.false_eq_true, ↓reduceIte, ha4_base, ha4_idx, BitVec.add_zero,
          st5, st3, st2, st1, htrace0, List.nil_append, a5]
      refine ⟨st5, ?_, rfl, ?_⟩
      · simp only [stepsSpec, hstep1, hstep2, hstep3, hstep4, hstep5]
      · intro addr hmem
        simp only [st5, List.mem_singleton] at hmem
        subst hmem
        change baseAddr.toNat ≤ baseAddr.toNat ∧ baseAddr.toNat < baseAddr.toNat + lenVal.toNat
        exact ⟨Nat.le_refl _, by omega⟩
  · -- In-bounds case: `idxVal < lenVal` → `HS = false`, `LO = true`
    have hin : idxVal.toNat < lenVal.toNat := by omega
    have hhs : Cond.eval .hs flags = false := by
      cases hc : Cond.eval .hs flags with
      | false => rfl
      | true => exact absurd (hhs_iff.mp hc) hoob
    have hlo : Cond.eval .lo flags = true := hlo_iff.mpr hin
    have hcond_if : (!mispredict && decide (lenVal.toNat ≤ idxVal.toNat)) = false := by
      simp [hoob]
    simp only [hcond_if, Bool.false_eq_true, ↓reduceIte]
    -- Step 2: `b.hs` not taken (for BOTH `mispredict = false` and `mispredict = true` since `HS = false`)
    let a2 : ArmState := { a1 with pc := st0.arch.pc + 4#64 + 4#64 }
    let st2 : SpecState := { st1 with arch := a2 }
    have hstep2 : stepSpec mispredict st1 = some st2 := by
      simp only [stepSpec, st1, a1, htrap, hbti, hc1, decode_encBCond, Bool.false_eq_true,
        ↓reduceIte, hhs, Bool.and_false, st2, a2]
    -- Step 3: `csel idx, idx, xzr, lo` preserves `idx := idxVal` since `LO = true`
    let a3 : ArmState := { writeGpr a2 idx idxVal with pc := st0.arch.pc + 4#64 + 4#64 + 4#64 }
    let st3 : SpecState := { st2 with arch := a3 }
    have hstep3 : stepSpec false st2 = some st3 := by
      simp only [stepSpec, st2, a2, a1, htrap, hbti, hc2, decode_encCsel, Bool.false_eq_true,
        ↓reduceIte, execInst, hlo, st3, a3]
      rfl
    -- Step 4: `csdb` sets `csdbSynced := true`
    let a4 : ArmState := { a3 with pc := st0.arch.pc + 4#64 + 4#64 + 4#64 + 4#64 }
    let st4 : SpecState := { st3 with arch := a4, csdbSynced := true }
    have ha3_trap : a3.trapped = none := by simp [a3, a2, a1, writeGpr, beq_false_of_ne hidx, htrap]
    have ha3_bti : a3.btiActive = false := by simp [a3, a2, a1, writeGpr, beq_false_of_ne hidx, hbti]
    have ha3_code : a3.code = st0.arch.code := by simp [a3, a2, a1, writeGpr, beq_false_of_ne hidx]
    have hstep4 : stepSpec false st3 = some st4 := by
      have hpc3 : a3.pc = st0.arch.pc + 4#64 + 4#64 + 4#64 := rfl
      simp only [stepSpec, st3, ha3_trap, ha3_code, hpc3, hc3, decode_encCsdb,
        ha3_bti, Bool.false_eq_true, ↓reduceIte, st4, a4]
    -- Step 5: `ldr dst, [base, idx]` computes effective address `baseAddr + idxVal`
    have ha4_idx : readGpr a4 idx = idxVal := by
      change readGpr (writeGpr a2 idx idxVal) idx = idxVal
      exact readGpr_writeGpr_same a2 idx idxVal hidx
    have ha4_base : readGprSp a4 base = baseAddr := by
      rw [readGprSp_eq_readGpr a4 base hbase]
      change readGpr (writeGpr a2 idx idxVal) base = baseAddr
      rw [readGpr_writeGpr_other a2 idx base idxVal hidx_base.symm]
      rfl
    let effAddr := baseAddr + idxVal
    let a5 : ArmState := { writeGpr a4 dst (load64 a4.mem effAddr) with
                           pc := st0.arch.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 }
    let st5 : SpecState := { st4 with arch := a5, trace := [effAddr] }
    have hstep5 : stepSpec false st4 = some st5 := by
      have hpc4 : a4.pc = st0.arch.pc + 4#64 + 4#64 + 4#64 + 4#64 := rfl
      have ht4 : a4.trapped = none := ha3_trap
      have hb4 : a4.btiActive = false := ha3_bti
      have hc4' : a4.code = st0.arch.code := ha3_code
      simp only [stepSpec, st4, ht4, hc4', hpc4, hc4, decode_encLdrReg64,
        hb4, Bool.false_eq_true, ↓reduceIte, ha4_base, ha4_idx,
        st5, st3, st2, st1, htrace0, List.nil_append, a5, effAddr]
    refine ⟨st5, ?_, rfl, ?_⟩
    · simp only [stepsSpec, hstep1, hstep2, hstep3, hstep4, hstep5]
    · intro addr hmem
      simp only [st5, List.mem_singleton] at hmem
      subst hmem
      change baseAddr.toNat ≤ (baseAddr + idxVal).toNat ∧
        (baseAddr + idxVal).toNat < baseAddr.toNat + lenVal.toNat
      have hadd_nat : (baseAddr + idxVal).toNat = baseAddr.toNat + idxVal.toNat := by
        rw [BitVec.toNat_add]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hadd_nat]
      omega

/-! ### Theorem 3: Power-of-Two `TenantMemorySlice` Bitmask Containment -/

/-- Exact 2-word AArch64 power-of-two slice masking sequence (`and masked, off, mask; add addr, base, masked`). -/
def emitSliceMaskAddr (addrReg maskedReg baseReg offReg maskReg : Reg) : List (BitVec 32) :=
  [ encAndReg maskedReg offReg maskReg
  , encAddReg addrReg baseReg maskedReg ]

private theorem toNat_one_shl64 (k : Nat) (hk : k < 64) :
    ((1#64 : BitVec 64) <<< k).toNat = 2 ^ k := by
  have hlt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hk
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, h1, Nat.one_mul, Nat.mod_eq_of_lt hlt]

private theorem toNat_mask_pow2 (k : Nat) (hk : k < 64) :
    (((1#64 : BitVec 64) <<< k) - 1#64).toNat = 2 ^ k - 1 := by
  have hshl := toNat_one_shl64 k hk
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hlt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hk
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [BitVec.toNat_sub, hshl, h1]
  omega

private theorem nat_and_pow2_sub_one_lt (x k : Nat) :
    (x &&& (2 ^ k - 1)) < 2 ^ k := by
  have heq : x % 2 ^ k = x &&& (2 ^ k - 1) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_comm]
  rw [← heq]
  exact Nat.mod_lt x (Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.one_le_pow k 2 (by omega))))

/--
Power-of-Two `TenantMemorySlice` Bitmask Containment (`aarch64_slice_mask_containment`):
For any `k < 64`, `mask = (1#64 <<< k) - 1#64`, any `2^k`-aligned base address `base` with
`base.toNat + 2^k ≤ 2^64`, and EVERY 64-bit untrusted offset `off : BitVec 64`:
1. `base + (off &&& mask)` is strictly contained inside `[base, base + 2^k)`.
2. Executing the exact emitted 2-word AArch64 sequence `[AND masked, off, mask; ADD addr, base, masked]`
   via `stepsArch 2` produces an effective address strictly inside `[base, base + 2^k)` —
   zero cross-tenant memory access on bare AArch64!
-/
theorem aarch64_slice_mask_containment
    (s : ArmState) (addrReg maskedReg baseReg offReg maskReg : Reg) (k : Nat)
    (hk : k < 64)
    (haddr : addrReg ≠ XZR) (hmasked : maskedReg ≠ XZR) (hbase_ne : baseReg ≠ maskedReg)
    (htrap : s.trapped = none) (hbti : s.btiActive = false)
    (hmask : readGpr s maskReg = ((1#64 : BitVec 64) <<< k) - 1#64)
    (halign : (readGpr s baseReg).toNat % 2 ^ k = 0)
    (hbound : (readGpr s baseReg).toNat + 2 ^ k ≤ 2 ^ 64)
    (hcode : CodeMatches s.code s.pc (emitSliceMaskAddr addrReg maskedReg baseReg offReg maskReg)) :
    ((readGpr s baseReg).toNat ≤ (readGpr s baseReg + (readGpr s offReg &&& (((1#64 : BitVec 64) <<< k) - 1#64))).toNat ∧
     (readGpr s baseReg + (readGpr s offReg &&& (((1#64 : BitVec 64) <<< k) - 1#64))).toNat < (readGpr s baseReg).toNat + 2 ^ k) ∧
    ∃ s', stepsArch 2 s = some s' ∧
      readGpr s' addrReg = readGpr s baseReg + (readGpr s offReg &&& (((1#64 : BitVec 64) <<< k) - 1#64)) ∧
      (readGpr s baseReg).toNat ≤ (readGpr s' addrReg).toNat ∧
      (readGpr s' addrReg).toNat < (readGpr s baseReg).toNat + 2 ^ k := by
  rcases hcode with ⟨hc0, hc1, _⟩
  let base := readGpr s baseReg
  let off := readGpr s offReg
  let mask : BitVec 64 := ((1#64 : BitVec 64) <<< k) - 1#64
  have hbound' : base.toNat + 2 ^ k ≤ 2 ^ 64 := hbound
  have hmasked_lt : (off &&& mask).toNat < 2 ^ k := by
    rw [BitVec.toNat_and, toNat_mask_pow2 k hk]
    exact nat_and_pow2_sub_one_lt off.toNat k
  have hsum_lt : base.toNat + (off &&& mask).toNat < 2 ^ 64 := by omega
  have hadd_nat : (base + (off &&& mask)).toNat = base.toNat + (off &&& mask).toNat := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt hsum_lt
  have hcontain : base.toNat ≤ (base + (off &&& mask)).toNat ∧
                  (base + (off &&& mask)).toNat < base.toNat + 2 ^ k := by
    rw [hadd_nat]
    exact ⟨Nat.le_add_right _ _, by omega⟩
  -- Execute the 2 raw AArch64 words `[AND, ADD]`
  let s1 : ArmState := { writeGpr s maskedReg (off &&& mask) with pc := s.pc + 4#64 }
  have hstep0 : stepArch s = some s1 := by
    simp only [stepArch, htrap, hbti, hc0, decode_encAndReg, execInst, Bool.false_eq_true,
      ↓reduceIte, hmask, s1, off, mask]
  have hs1_t : s1.trapped = none := by simp [s1, writeGpr, beq_false_of_ne hmasked, htrap]
  have hs1_b : s1.btiActive = false := by simp [s1, writeGpr, beq_false_of_ne hmasked, hbti]
  have hs1_c : s1.code = s.code := by simp [s1, writeGpr, beq_false_of_ne hmasked]
  have hs1_base : readGpr s1 baseReg = base := by
    change readGpr (writeGpr s maskedReg (off &&& mask)) baseReg = base
    exact readGpr_writeGpr_other s maskedReg baseReg (off &&& mask) hbase_ne
  have hs1_masked : readGpr s1 maskedReg = off &&& mask := by
    change readGpr (writeGpr s maskedReg (off &&& mask)) maskedReg = off &&& mask
    exact readGpr_writeGpr_same s maskedReg (off &&& mask) hmasked
  let s2 : ArmState := { writeGpr s1 addrReg (base + (off &&& mask)) with pc := s.pc + 4#64 + 4#64 }
  have hstep1 : stepArch s1 = some s2 := by
    have hpc1 : s1.pc = s.pc + 4#64 := rfl
    simp only [stepArch, hs1_t, hs1_c, hpc1, hc1, decode_encAddReg, execInst,
      hs1_b, Bool.false_eq_true, ↓reduceIte, hs1_base, hs1_masked,
      addWithCarry_false_val, s2]
  have hread_addr : readGpr s2 addrReg = base + (off &&& mask) := by
    change readGpr (writeGpr s1 addrReg (base + (off &&& mask))) addrReg = base + (off &&& mask)
    exact readGpr_writeGpr_same s1 addrReg (base + (off &&& mask)) haddr
  have _ := halign
  refine ⟨hcontain, s2, ?_, hread_addr, hread_addr ▸ hcontain.1, hread_addr ▸ hcontain.2⟩
  simp only [stepsArch, hstep0, hstep1]

/-! ### Theorem 4: Concrete End-to-End Non-Vacuity Witnesses -/

/--
Complete hardened bare-metal tenant snippet (11 raw 32-bit AArch64 machine words):
- Word 0  (`+0x00`): `bti c`                  (`0xD503_245F`)
- Word 1  (`+0x04`): `msr ssbs, #0`           (`0xD503_403F`)
- Word 2  (`+0x08`): `subs x27, x27, #1`      (fuel decrement)
- Word 3  (`+0x0C`): `b.le +7`                (trap at word 10 if fuel ≤ 1)
- Word 4  (`+0x10`): `cmp x1, x2`             (bounds check `idx < len`)
- Word 5  (`+0x14`): `b.hs +5`                (trap at word 10 if `idx ≥ len`)
- Word 6  (`+0x18`): `csel x1, x1, xzr, lo`   (Spectre v1 SLH clamp)
- Word 7  (`+0x1C`): `csdb`                   (`0xD503_229F`, speculation barrier)
- Word 8  (`+0x20`): `ldr x0, [x3, x1]`       (64-bit tenant slice load)
- Word 9  (`+0x24`): `ret`                    (`0xD65F_03C0`, return to `x30`)
- Word 10 (`+0x28`): `brk #0x0BAD`            (fuel / OOB trap)
-/
def tenantHardenedSnippet : List (BitVec 32) :=
  [ encBtiC
  , encMsrSsbs false
  , encSubsImm X27 X27 1#12 false
  , encBCond .le 7#19
  , encCmpReg 1#5 2#5
  , encBCond .hs 5#19
  , encCsel 1#5 1#5 XZR .lo
  , encCsdb
  , encLdrReg64 0#5 3#5 1#5
  , encRet
  , encBrk 0x0BAD#16 ]

/-- Initial concrete machine state for the hardened tenant witness (`fuel = 10`, `idx = 8`, `len = 64`). -/
def tenantWitnessInit (fuel : BitVec 64) (idx : BitVec 64) : ArmState :=
  { regs := fun r =>
      if r == X27 then fuel
      else if r == 1#5 then idx
      else if r == 2#5 then 64#64
      else if r == 3#5 then 0x10000#64
      else if r == LR_REG then 0x20000#64
      else 0#64
  , sp := 0x80000#64
  , pc := 0x1000#64
  , nzcv := PState.zero
  , mem := store64 (fun _ => 0#8) 0x10008#64 0xDEADBEEFCAFEBABE#64
  , code := loadCode 0x1000#64 tenantHardenedSnippet
  , ssbs := true
  , btiActive := true
  , trapped := none }

private theorem tenant_fetch0 : loadCode 0x1000#64 tenantHardenedSnippet 0x1000#64 = some encBtiC := rfl
private theorem tenant_fetch1 : loadCode 0x1000#64 tenantHardenedSnippet 0x1004#64 = some (encMsrSsbs false) := rfl
private theorem tenant_fetch2 : loadCode 0x1000#64 tenantHardenedSnippet 0x1008#64 = some (encSubsImm X27 X27 1#12 false) := rfl
private theorem tenant_fetch3 : loadCode 0x1000#64 tenantHardenedSnippet 0x100C#64 = some (encBCond .le 7#19) := rfl
private theorem tenant_fetch4 : loadCode 0x1000#64 tenantHardenedSnippet 0x1010#64 = some (encCmpReg 1#5 2#5) := rfl
private theorem tenant_fetch5 : loadCode 0x1000#64 tenantHardenedSnippet 0x1014#64 = some (encBCond .hs 5#19) := rfl
private theorem tenant_fetch6 : loadCode 0x1000#64 tenantHardenedSnippet 0x1018#64 = some (encCsel 1#5 1#5 XZR .lo) := rfl
private theorem tenant_fetch7 : loadCode 0x1000#64 tenantHardenedSnippet 0x101C#64 = some encCsdb := rfl
private theorem tenant_fetch8 : loadCode 0x1000#64 tenantHardenedSnippet 0x1020#64 = some (encLdrReg64 0#5 3#5 1#5) := rfl
private theorem tenant_fetch9 : loadCode 0x1000#64 tenantHardenedSnippet 0x1024#64 = some encRet := rfl
private theorem tenant_fetch10 : loadCode 0x1000#64 tenantHardenedSnippet 0x1028#64 = some (encBrk 0x0BAD#16) := rfl

private theorem witness_load_val :
    load64 (store64 (fun _ => 0#8) 0x10008#64 0xDEADBEEFCAFEBABE#64) 0x10008#64 =
      0xDEADBEEFCAFEBABE#64 :=
  store64_load64_same (fun _ => 0#8) 0x10008#64 0xDEADBEEFCAFEBABE#64

/--
Non-Vacuity Witness (`aarch64_end_to_end_witness`):
Stepping the raw emitted `BitVec 32` words of `tenantHardenedSnippet` for 10 architectural steps
from `BTI c` through `MSR SSBS, #0`, fuel check, SLH bounds check, `CSDB`, `LDR`, and `RET`
returns cleanly to `LR = 0x20000` with `x0 = 0xDEADBEEF_CAFEBABE`, `x27 = 9`, `ssbs = false`,
`btiActive = false`, and `trapped = none`.
-/
theorem aarch64_end_to_end_witness :
    ∃ sRet,
      stepsArch 10 (tenantWitnessInit 10#64 8#64) = some sRet ∧
      sRet.pc = 0x20000#64 ∧
      readGpr sRet 0#5 = 0xDEADBEEFCAFEBABE#64 ∧
      readGpr sRet X27 = 9#64 ∧
      sRet.btiActive = false ∧
      sRet.ssbs = false ∧
      sRet.trapped = none := by
  let s0 := tenantWitnessInit 10#64 8#64
  let s1 : ArmState := { s0 with pc := 0x1004#64, btiActive := false }
  let s2 : ArmState := { s1 with pc := 0x1008#64, ssbs := false }
  let f1 := (addWithCarry 10#64 (~~~1#64) true).2
  let s3 : ArmState := { writeGpr s2 X27 9#64 with pc := 0x100C#64, nzcv := f1 }
  let s4 : ArmState := { s3 with pc := 0x1010#64 }
  let f2 := (addWithCarry 8#64 (~~~64#64) true).2
  let s5 : ArmState := { s4 with pc := 0x1014#64, nzcv := f2 }
  let s6 : ArmState := { s5 with pc := 0x1018#64 }
  let s7 : ArmState := { writeGpr s6 1#5 8#64 with pc := 0x101C#64 }
  let s8 : ArmState := { s7 with pc := 0x1020#64 }
  let s9 : ArmState := { writeGpr s8 0#5 0xDEADBEEFCAFEBABE#64 with pc := 0x1024#64 }
  let s10 : ArmState := { s9 with pc := 0x20000#64 }
  have h1 : stepArch s0 = some s1 := by
    simp only [stepArch, s0, tenantWitnessInit, tenant_fetch0, decode_encBtiC, execInst, s1]
    rfl
  have h2 : stepArch s1 = some s2 := by
    simp only [stepArch, s1, s0, tenantWitnessInit, tenant_fetch1, decode_encMsrSsbs, execInst, s2]
    rfl
  have h3 : stepArch s2 = some s3 := by
    have himm : aluImm64 1#12 false = 1#64 := rfl
    simp only [stepArch, s2, s1, s0, tenantWitnessInit, tenant_fetch2, decode_encSubsImm, execInst,
      Bool.false_eq_true, ↓reduceIte, himm, s3, f1]
    rfl
  have h4 : stepArch s3 = some s4 := by
    have hle : Cond.eval .le f1 = false := rfl
    have ht : s3.trapped = none := rfl
    have hb : s3.btiActive = false := rfl
    have hc : s3.code s3.pc = some (encBCond .le 7#19) := tenant_fetch3
    simp only [stepArch, ht, hc, decode_encBCond, execInst, hb, Bool.false_eq_true, ↓reduceIte]
    have hnz : s3.nzcv = f1 := rfl
    rw [hnz, hle]
    rfl
  have h5 : stepArch s4 = some s5 := by
    have ht : s4.trapped = none := rfl
    have hb : s4.btiActive = false := rfl
    have hc : s4.code s4.pc = some (encCmpReg 1#5 2#5) := tenant_fetch4
    have hd : decode (encCmpReg 1#5 2#5) = some (.subsReg XZR 1#5 2#5) := decode_encSubsReg XZR 1#5 2#5
    have hr1 : readGpr s4 1#5 = 8#64 := rfl
    have hr2 : readGpr s4 2#5 = 64#64 := rfl
    simp only [stepArch, ht, hc, hd, execInst, hb, Bool.false_eq_true, ↓reduceIte, hr1, hr2,
      writeGpr_xzr]
    rfl
  have h6 : stepArch s5 = some s6 := by
    have hhs : Cond.eval .hs f2 = false := rfl
    have ht : s5.trapped = none := rfl
    have hb : s5.btiActive = false := rfl
    have hc : s5.code s5.pc = some (encBCond .hs 5#19) := tenant_fetch5
    simp only [stepArch, ht, hc, decode_encBCond, execInst, hb, Bool.false_eq_true, ↓reduceIte]
    have hnz : s5.nzcv = f2 := rfl
    rw [hnz, hhs]
    rfl
  have h7 : stepArch s6 = some s7 := by
    have hlo : Cond.eval .lo f2 = true := rfl
    have ht : s6.trapped = none := rfl
    have hb : s6.btiActive = false := rfl
    have hc : s6.code s6.pc = some (encCsel 1#5 1#5 XZR .lo) := tenant_fetch6
    have hr1 : readGpr s6 1#5 = 8#64 := rfl
    simp only [stepArch, ht, hc, decode_encCsel, execInst, hb, Bool.false_eq_true, ↓reduceIte]
    have hnz : s6.nzcv = f2 := rfl
    rw [hnz, hlo, hr1]
    rfl
  have h8 : stepArch s7 = some s8 := by
    have ht : s7.trapped = none := rfl
    have hb : s7.btiActive = false := rfl
    have hc : s7.code s7.pc = some encCsdb := tenant_fetch7
    simp only [stepArch, ht, hc, decode_encCsdb, execInst, hb, Bool.false_eq_true, ↓reduceIte]
    rfl
  have h9 : stepArch s8 = some s9 := by
    have ht : s8.trapped = none := rfl
    have hb : s8.btiActive = false := rfl
    have hc : s8.code s8.pc = some (encLdrReg64 0#5 3#5 1#5) := tenant_fetch8
    have hr3 : readGprSp s8 3#5 = 0x10000#64 := rfl
    have hr1 : readGpr s8 1#5 = 8#64 := rfl
    have haddr : (0x10000#64 : BitVec 64) + 8#64 = 0x10008#64 := rfl
    have hm : s8.mem = store64 (fun _ => 0#8) 0x10008#64 0xDEADBEEFCAFEBABE#64 := rfl
    simp only [stepArch, ht, hc, decode_encLdrReg64, execInst, hb, Bool.false_eq_true, ↓reduceIte,
      hr3, hr1, haddr, hm, witness_load_val]
    rfl
  have h10 : stepArch s9 = some s10 := by
    have ht : s9.trapped = none := rfl
    have hb : s9.btiActive = false := rfl
    have hc : s9.code s9.pc = some encRet := tenant_fetch9
    have hlr : readGpr s9 LR_REG = 0x20000#64 := rfl
    simp only [stepArch, ht, hc, decode_encRet, execInst, hb, Bool.false_eq_true, ↓reduceIte, hlr]
    rfl
  refine ⟨s10, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change stepsArch 10 s0 = some s10
  simp only [stepsArch, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

/--
Non-Vacuity Trap Witness (`aarch64_fuel_trap_witness`):
Running the exact same raw `BitVec 32` machine code `tenantHardenedSnippet` with exhausted fuel
(`x27 = 1`) executes `BTI c`, `MSR SSBS, #0`, `SUBS x27, x27, #1`, takes `B.LE +7`, and halts
in `BRK #0x0BAD` at step 5!
-/
theorem aarch64_fuel_trap_witness :
    ∃ sTrapped,
      stepsArch 5 (tenantWitnessInit 1#64 8#64) = some sTrapped ∧
      sTrapped.trapped = some 0x0BAD#16 ∧
      readGpr sTrapped X27 = 0#64 ∧
      sTrapped.ssbs = false := by
  let s0 := tenantWitnessInit 1#64 8#64
  let s1 : ArmState := { s0 with pc := 0x1004#64, btiActive := false }
  let s2 : ArmState := { s1 with pc := 0x1008#64, ssbs := false }
  let f1 := (addWithCarry 1#64 (~~~1#64) true).2
  let s3 : ArmState := { writeGpr s2 X27 0#64 with pc := 0x100C#64, nzcv := f1 }
  let s4 : ArmState := { s3 with pc := 0x1028#64 }
  let s5 : ArmState := { s4 with trapped := some 0x0BAD#16 }
  have h1 : stepArch s0 = some s1 := by
    simp only [stepArch, s0, tenantWitnessInit, tenant_fetch0, decode_encBtiC, execInst, s1]
    rfl
  have h2 : stepArch s1 = some s2 := by
    simp only [stepArch, s1, s0, tenantWitnessInit, tenant_fetch1, decode_encMsrSsbs, execInst, s2]
    rfl
  have h3 : stepArch s2 = some s3 := by
    have himm : aluImm64 1#12 false = 1#64 := rfl
    simp only [stepArch, s2, s1, s0, tenantWitnessInit, tenant_fetch2, decode_encSubsImm, execInst,
      Bool.false_eq_true, ↓reduceIte, himm, s3, f1]
    rfl
  have h4 : stepArch s3 = some s4 := by
    have hle : Cond.eval .le f1 = true := rfl
    have ht : s3.trapped = none := rfl
    have hb : s3.btiActive = false := rfl
    have hc : s3.code s3.pc = some (encBCond .le 7#19) := tenant_fetch3
    simp only [stepArch, ht, hc, decode_encBCond, execInst, hb, Bool.false_eq_true, ↓reduceIte]
    have hnz : s3.nzcv = f1 := rfl
    rw [hnz, hle]
    rfl
  have h5 : stepArch s4 = some s5 := by
    have ht : s4.trapped = none := rfl
    have hb : s4.btiActive = false := rfl
    have hc : s4.code s4.pc = some (encBrk 0x0BAD#16) := tenant_fetch10
    simp only [stepArch, ht, hc, decode_encBrk, execInst, hb, Bool.false_eq_true, ↓reduceIte]
    rfl
  refine ⟨s5, ?_, rfl, rfl, rfl⟩
  change stepsArch 5 s0 = some s5
  simp only [stepsArch, h1, h2, h3, h4, h5]

end BlazeAarch64
