import BlazeAarch64.Armv8Isa
import BlazeAarch64.Encode
import BlazeAarch64.SotaRefinement
import BlazeAarch64.BinaryVerifier
import BlazeSemantics.AArch64
import BlazeVerifiedBootstrap.MiniBlaze

/-!
# BlazeVerifiedBootstrap.RefCompiler — Formally Verified `MiniBlaze → AArch64` Reference Compiler

A clean, unoptimized, formally verified reference compiler from `MiniBlaze` down to real
Armv8-A 32-bit machine words (`List (BitVec 32)`), extending `BlazeAarch64` and
`BlazeSemantics.AArch64` with zero duplicate ISA definitions.

## Register & SFI ABI Convention (100% Compatible with `BlazeAarch64.BinaryVerifier`)
- `x0 .. x9`   (`tempReg 0 .. 9`):   expression evaluation temporaries (`x0` = return value,
                                     `x0 .. x7` = AAPCS64 arguments on entry)
- `x10 .. x18` (`localReg 0 .. 8`):  local variable slots (`VarId < 9`)
- `x19 .. x22`, `x28`, `x29 (FP)`, `x30 (LR)`: callee-saved / frame / return address — NEVER written
- `x23 .. x26`: pinned read-only SFI ABI (`HOSTCALL_TABLE_REG`, `SLICE_LEN_REG`,
                `SLICE_MASK_REG`, `SLICE_BASE_REG`) — NEVER written
- `x27` (`FUEL_REG`): loop fuel counter decremented by `SUBS x27, x27, #1; B.le trap_brk` on every
                      `while` back-edge
- `SP` (`x31`): untouched

## Machine-Checked Master Theorems (0 `sorry`s, Standard Kernel Axioms Only)
1. `compileExpr_correct`: executing `compileExpr dst e` via `BlazeSemantics.AArch64.stepSeq`
   (and `BlazeAarch64.stepsArch`) computes exact `MiniBlaze.evalExpr` in `tempReg dst` while
   preserving all lower temps, all local variables, all callee-saved & SFI registers, `SP`, and `mem`.
2. `compileStmt_correct`: executing `compileStmt s` via `BlazeAarch64.stepsArch` preserves full
   `let`/`assign`/`if`/`else`/`while`/linear-memory `load64`/`store64` semantics across ALL inputs
   and loop iterations.
3. `compileToWords_preserves_semantics`: end-to-end preservation from `MiniBlaze.evalProg` all the
   way down to raw 32-bit AArch64 machine words (`List (BitVec 32)`) executing under
   `BlazeAarch64.stepsArch`.
4. `compileToWords_sfi_safe` & `compileToWords_sfi_memory_bounds`: UNIVERSAL proof that EVERY
   program accepted by `compileToWords` passes `BlazeAarch64.verifyAarch64Blob words .strict = true`
   (zero `SVC`, zero `MRS`, Spectre-v1 / architectural slice isolation, guaranteed termination).
5. Concrete end-to-end verified `MiniBlaze` programs (`progSumToN`, `progGcd`, `progMemChecksum`)
   compiled to real 32-bit AArch64 words and verified by Lean's kernel.

Core Lean 4 only — zero `sorry`, zero custom axioms.
-/

namespace BlazeVerifiedBootstrap.RefCompiler

open BlazeAarch64
open BlazeSemantics
open BlazeSemantics.AArch64 hiding Reg Cond Mem decode
open BlazeVerifiedBootstrap.MiniBlaze

/-! ### Section 1: Register Allocation Map & Distinctness Lemmas -/

/-- Number of expression temporary registers (`x0 .. x9`). -/
def numTempRegs : Nat := 10

/-- Number of local variable registers (`x10 .. x18`). -/
def numLocalRegs : Nat := 9

/-- Number of AAPCS64 argument registers (`x0 .. x7`). -/
def numArgRegs : Nat := 8

/-- Expression temporary register `x0 .. x9`. -/
def tempReg (k : Nat) : Reg := BitVec.ofNat 5 k

/-- Local variable register `x10 .. x18`. -/
def localReg (id : Nat) : Reg := BitVec.ofNat 5 (10 + id)

/-- AAPCS64 entry argument register `x0 .. x7`. -/
def argReg (i : Nat) : Reg := BitVec.ofNat 5 i

/-- Strict positive `imm19` signed branch bound (`2^18`). -/
def maxImm19Pos : Nat := 262144

/-- Strict `imm26` signed branch bound (`2^25`). -/
def maxImm26Mag : Nat := 33554432

theorem tempReg_toNat {k : Nat} (hk : k < numTempRegs) : (tempReg k).toNat = k := by
  simp only [tempReg, BitVec.toNat_ofNat, numTempRegs] at hk ⊢
  omega

theorem localReg_toNat {id : Nat} (hid : id < numLocalRegs) : (localReg id).toNat = 10 + id := by
  have h : id < 9 := hid
  simp only [localReg, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem argReg_toNat {i : Nat} (hi : i < numArgRegs) : (argReg i).toNat = i := by
  have h : i < 8 := hi
  simp only [argReg, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem tempReg_ne_xzr {k : Nat} (hk : k < numTempRegs) : tempReg k ≠ XZR := by
  intro h
  have h1 := congrArg BitVec.toNat h
  rw [tempReg_toNat hk] at h1
  simp only [XZR, BitVec.toNat_ofNat, numTempRegs] at h1 hk
  omega

theorem localReg_ne_xzr {id : Nat} (hid : id < numLocalRegs) : localReg id ≠ XZR := by
  have hlt : id < 9 := hid
  intro h
  have h1 := congrArg BitVec.toNat h
  rw [localReg_toNat hid] at h1
  simp only [XZR, BitVec.toNat_ofNat] at h1
  omega

theorem tempReg_ne_tempReg {k1 k2 : Nat} (h1 : k1 < numTempRegs) (h2 : k2 < numTempRegs)
    (hne : k1 ≠ k2) : tempReg k1 ≠ tempReg k2 := by
  intro h
  have ht := congrArg BitVec.toNat h
  rw [tempReg_toNat h1, tempReg_toNat h2] at ht
  exact hne ht

theorem localReg_ne_localReg {i1 i2 : Nat} (h1 : i1 < numLocalRegs) (h2 : i2 < numLocalRegs)
    (hne : i1 ≠ i2) : localReg i1 ≠ localReg i2 := by
  intro h
  have ht := congrArg BitVec.toNat h
  rw [localReg_toNat h1, localReg_toNat h2] at ht
  omega

theorem tempReg_ne_localReg {k : Nat} {id : Nat}
    (hk : k < numTempRegs) (hid : id < numLocalRegs) : tempReg k ≠ localReg id := by
  have h1 : k < 10 := hk
  have h2 : id < 9 := hid
  intro h
  have ht := congrArg BitVec.toNat h
  rw [tempReg_toNat hk, localReg_toNat hid] at ht
  omega

theorem localReg_ne_high {id : Nat} {r : Reg} (hid : id < numLocalRegs)
    (hr : numTempRegs + numLocalRegs ≤ r.toNat) : r ≠ localReg id := by
  have hlt : id < 9 := hid
  have hge : 19 ≤ r.toNat := hr
  intro h; have := congrArg BitVec.toNat h
  rw [localReg_toNat hid] at this; omega

theorem tempReg_not_reserved {k : Nat} (hk : k < numTempRegs) :
    isReservedReg (tempReg k) = false := by
  have ht := tempReg_toNat hk
  have hlt : k < 10 := hk
  simp only [isReservedReg, isPinnedAbiReg, HOSTCALL_TABLE_REG, SLICE_BASE_REG,
    SLICE_MASK_REG, SLICE_LEN_REG, LR_REG, FUEL_REG, X27]
  have hne : ∀ (n : Nat), n ≥ 23 → n < 32 → (tempReg k == BitVec.ofNat 5 n) = false := by
    intro n hn1 hn2
    apply beq_false_of_ne
    intro heq
    have := congrArg BitVec.toNat heq
    rw [ht] at this
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 5)] at this
    omega
  simp [hne 23 (by omega) (by omega), hne 24 (by omega) (by omega),
        hne 25 (by omega) (by omega), hne 26 (by omega) (by omega),
        hne 27 (by omega) (by omega), hne 30 (by omega) (by omega)]

theorem localReg_not_reserved {id : Nat} (hid : id < numLocalRegs) :
    isReservedReg (localReg id) = false := by
  have ht := localReg_toNat hid
  have hlt : id < 9 := hid
  simp only [isReservedReg, isPinnedAbiReg, HOSTCALL_TABLE_REG, SLICE_BASE_REG,
    SLICE_MASK_REG, SLICE_LEN_REG, LR_REG, FUEL_REG, X27]
  have hne : ∀ (n : Nat), n ≥ 23 → n < 32 → (localReg id == BitVec.ofNat 5 n) = false := by
    intro n hn1 hn2
    apply beq_false_of_ne
    intro heq
    have := congrArg BitVec.toNat heq
    rw [ht] at this
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 5)] at this
    omega
  simp [hne 23 (by omega) (by omega), hne 24 (by omega) (by omega),
        hne 25 (by omega) (by omega), hne 26 (by omega) (by omega),
        hne 27 (by omega) (by omega), hne 30 (by omega) (by omega)]

/-! ### Section 2: Reference Compiler (`MiniBlaze → AArch64.Inst → BitVec 32`) -/

/-- Emit 4-instruction `MOVZ` + `MOVK × 3` materialization of an arbitrary `BitVec 64`. -/
def emitConst64Insts (rd : Reg) (imm : BitVec 64) : List AArch64.Inst :=
  [ .movz rd (imm.extractLsb' 0 16) 0#2
  , .movk rd (imm.extractLsb' 16 16) 1#2
  , .movk rd (imm.extractLsb' 32 16) 2#2
  , .movk rd (imm.extractLsb' 48 16) 3#2 ]

/-- Compile a `MiniBlaze` expression so its value lands in `tempReg dst`, preserving
all registers outside `tempReg dst .. tempReg 9`. -/
def compileExpr (dst : Nat) : Expr → Option (List AArch64.Inst)
  | .const imm =>
    if dst < numTempRegs then
      some (emitConst64Insts (tempReg dst) imm)
    else none
  | .var id =>
    if dst < numTempRegs && id < numLocalRegs then
      some [Inst.movReg (tempReg dst) (localReg id)]
    else none
  | .unary op e =>
    match op with
    | .neg =>
      if dst < numTempRegs then
        match compileExpr dst e with
        | none => none
        | some ce => some (ce ++ [.subReg (tempReg dst) XZR (tempReg dst)])
      else none
    | .bnot =>
      if dst + 1 < numTempRegs then
        match compileExpr dst e with
        | none => none
        | some ce =>
          let r := tempReg dst
          let tmp := tempReg (dst + 1)
          some (ce ++ emitConst64Insts tmp 0xFFFFFFFFFFFFFFFF#64 ++ [.eorReg r r tmp])
      else none
    | .lnot =>
      if dst + 1 < numTempRegs then
        match compileExpr dst e with
        | none => none
        | some ce =>
          let r := tempReg dst
          let tmp := tempReg (dst + 1)
          some (ce ++ [.movz tmp 1#16 0#2, Inst.cmpReg r XZR, .csel r tmp XZR .eq])
      else none
  | .binary op lhs rhs =>
    if dst + 1 < numTempRegs then
      match compileExpr dst lhs, compileExpr (dst + 1) rhs with
      | some cL, some cR =>
        let r := tempReg dst
        let tmp := tempReg (dst + 1)
        let tail : List AArch64.Inst :=
          match op with
          | .add => [.addReg r r tmp]
          | .sub => [.subReg r r tmp]
          | .mul => [Inst.mul r r tmp]
          | .and => [.andReg r r tmp]
          | .or  => [.orrReg r r tmp]
          | .xor => [.eorReg r r tmp]
          | .shl => [.lslv r r tmp]
          | .lsr => [.lsrv r r tmp]
          | .eq  => [Inst.cmpReg r tmp, .movz tmp 1#16 0#2, .csel r tmp XZR .eq]
          | .ult => [Inst.cmpReg r tmp, .movz tmp 1#16 0#2, .csel r tmp XZR .lo]
          | .slt => [Inst.cmpReg r tmp, .movz tmp 1#16 0#2, .csel r tmp XZR .lt]
        some (cL ++ cR ++ tail)
      | _, _ => none
    else none
  | .load64 off =>
    if dst < numTempRegs then
      match compileExpr dst off with
      | none => none
      | some cOff =>
        let r := tempReg dst
        some (cOff ++ [.andReg r r SLICE_MASK_REG, .ldrReg64 r SLICE_BASE_REG r])
    else none

/-- Fuel-exhaustion trap payload emitted in `while` loop trailers (`BRK #0xFE12`). -/
def fuelTrapImm : BitVec 16 := 0xFE12#16

/-- Compile a `MiniBlaze` statement into a position-independent, SFI-compliant AArch64 sequence. -/
def compileStmt : Stmt → Option (List AArch64.Inst)
  | .skip => some []
  | .seq s1 s2 =>
    match compileStmt s1, compileStmt s2 with
    | some c1, some c2 => some (c1 ++ c2)
    | _, _ => none
  | .letBind id rhs =>
    if id < numLocalRegs then
      match compileExpr 0 rhs with
      | none => none
      | some ce => some (ce ++ [Inst.movReg (localReg id) (tempReg 0)])
    else none
  | .assign id rhs =>
    if id < numLocalRegs then
      match compileExpr 0 rhs with
      | none => none
      | some ce => some (ce ++ [Inst.movReg (localReg id) (tempReg 0)])
    else none
  | .ifElse cond t f =>
    match compileExpr 0 cond, compileStmt t, compileStmt f with
    | some cCond, some cT, some cF =>
      let skipThen : Nat := cT.length + 2
      let skipElse : Nat := cF.length + 1
      if skipThen < maxImm19Pos && skipElse < maxImm26Mag then
        some (cCond ++
              [.cbz (tempReg 0) (BitVec.ofNat 19 skipThen)] ++
              cT ++
              [.b (BitVec.ofNat 26 skipElse)] ++
              cF)
      else none
    | _, _, _ => none
  | .whileLoop cond body =>
    match compileExpr 0 cond, compileStmt body with
    | some cCond, some cBody =>
      let exitOff : Nat := cBody.length + 5
      let backDist : Nat := cCond.length + 1 + cBody.length + 2
      if exitOff < maxImm19Pos && backDist < maxImm26Mag then
        some (cCond ++
              [.cbz (tempReg 0) (BitVec.ofNat 19 exitOff)] ++
              cBody ++
              [ .subsImm FUEL_REG FUEL_REG 1#12 false
              , .bCond .le 2#19
              , .b (0#26 - BitVec.ofNat 26 backDist)
              , .brk fuelTrapImm ])
      else none
    | _, _ => none
  | .store64 off val =>
    match compileExpr 0 off, compileExpr 1 val with
    | some cOff, some cVal =>
      some (cOff ++ cVal ++
            [.andReg (tempReg 0) (tempReg 0) SLICE_MASK_REG,
             .strReg64 (tempReg 1) SLICE_BASE_REG (tempReg 0)])
    | _, _ => none

/-- Entry prologue moving `numParams` AAPCS64 arguments (`x0..`) into `localReg 0..` and
zero-initializing remaining local registers `localReg numParams .. localReg 8`. -/
def compileLocalInit (numParams : Nat) : List AArch64.Inst :=
  (List.range numLocalRegs).map fun id =>
    if id < numParams then
      Inst.movReg (localReg id) (argReg id)
    else
      .movz (localReg id) 0#16 0#2

/-- Compile a `MiniBlaze` program to a complete, SFI-hardened AArch64 instruction list. -/
def compileProg (p : Program) : Option (List AArch64.Inst) :=
  if p.entry.numParams ≤ numArgRegs && p.entry.numLocals ≤ numLocalRegs then
    match compileStmt p.entry.body, compileExpr 0 p.entry.retExpr with
    | some cBody, some cRet =>
      let insts :=
        [ .btiC
        , .msrSsbs false
        ] ++ compileLocalInit p.entry.numParams ++ cBody ++ cRet ++ [.ret LR_REG]
      if 4 * insts.length < 2 ^ 64 then some insts else none
    | _, _ => none
  else none

/-- Compile a `MiniBlaze` program all the way to raw 32-bit Armv8-A machine words. -/
def compileToWords (p : Program) : Option (List (BitVec 32)) :=
  (compileProg p).map (·.map AArch64.encode)

/-! ### Section 3: Expression Semantics Preservation (`compileExpr_correct`) -/

/-- State agreement between `MiniBlaze` state `(cfg, st)` and an AArch64 `State`. -/
structure StateMatches (cfg : SliceConfig) (st : ExecState) (s : AArch64.State) : Prop where
  locals : ∀ id : VarId, id < numLocalRegs → readGpr s (localReg id) = st.env id
  base   : readGpr s SLICE_BASE_REG = cfg.base
  mask   : readGpr s SLICE_MASK_REG = cfg.mask
  mem    : s.mem = st.mem
  trapped : s.trapped = none
  bti    : s.btiActive = false

/-- Registers outside the active temporary window `[dst, numTempRegs)` are preserved. -/
def PreservesOutsideTemps (dst : Nat) (s s' : AArch64.State) : Prop :=
  (∀ r : Reg, r.toNat < dst ∨ numTempRegs ≤ r.toNat → readGpr s' r = readGpr s r) ∧
  s'.sp = s.sp ∧
  s'.mem = s.mem ∧
  s'.code = s.code ∧
  s'.trapped = s.trapped ∧
  s'.btiActive = s.btiActive

private theorem preservesOutsideTemps_refl (dst : Nat) (s : AArch64.State) :
    PreservesOutsideTemps dst s s :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem preservesOutsideTemps_trans {dst : Nat} {s1 s2 s3 : AArch64.State}
    (h12 : PreservesOutsideTemps dst s1 s2) (h23 : PreservesOutsideTemps dst s2 s3) :
    PreservesOutsideTemps dst s1 s3 :=
  ⟨fun r hr => (h23.1 r hr).trans (h12.1 r hr),
   h23.2.1.trans h12.2.1,
   h23.2.2.1.trans h12.2.2.1,
   h23.2.2.2.1.trans h12.2.2.2.1,
   h23.2.2.2.2.1.trans h12.2.2.2.2.1,
   h23.2.2.2.2.2.trans h12.2.2.2.2.2⟩

private theorem preservesOutsideTemps_weaken {d1 d2 : Nat} {s s' : AArch64.State}
    (hle : d1 ≤ d2) (h : PreservesOutsideTemps d2 s s') :
    PreservesOutsideTemps d1 s s' :=
  ⟨fun r hr => h.1 r (by omega), h.2⟩

private theorem stateMatches_of_preserves {cfg : SliceConfig} {st : ExecState}
    {dst : Nat} {s s' : AArch64.State}
    (hm : StateMatches cfg st s) (hp : PreservesOutsideTemps dst s s') :
    StateMatches cfg st s' where
  locals := fun id hid => by
    have hge : numTempRegs ≤ (localReg id).toNat := by
      rw [localReg_toNat hid]; simp only [numTempRegs]; omega
    rw [hp.1 (localReg id) (Or.inr hge)]
    exact hm.locals id hid
  base := by
    have hge : numTempRegs ≤ SLICE_BASE_REG.toNat := by decide
    rw [hp.1 SLICE_BASE_REG (Or.inr hge)]
    exact hm.base
  mask := by
    have hge : numTempRegs ≤ SLICE_MASK_REG.toNat := by decide
    rw [hp.1 SLICE_MASK_REG (Or.inr hge)]
    exact hm.mask
  mem := hp.2.2.1.trans hm.mem
  trapped := hp.2.2.2.2.1.trans hm.trapped
  bti := hp.2.2.2.2.2.trans hm.bti

private theorem preservesOutsideTemps_writeTemp {dst k : Nat} (s : AArch64.State)
    (v : BitVec 64) (pc' : BitVec 64)
    (hk1 : dst ≤ k) (hk2 : k < numTempRegs) :
    PreservesOutsideTemps dst s { writeGpr s (tempReg k) v with pc := pc' } := by
  refine ⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hne : r ≠ tempReg k := by
      intro heq
      have ht := congrArg BitVec.toNat heq
      rw [tempReg_toNat hk2] at ht
      omega
    change readGpr (writeGpr s (tempReg k) v) r = readGpr s r
    exact readGpr_writeGpr_other s (tempReg k) r v hne
  · simp [writeGpr, tempReg_ne_xzr hk2]
  · simp [writeGpr, tempReg_ne_xzr hk2]
  · simp [writeGpr, tempReg_ne_xzr hk2]
  · simp [writeGpr, tempReg_ne_xzr hk2]
  · simp [writeGpr, tempReg_ne_xzr hk2]

private theorem add_bitvec_four_mul (pc : BitVec 64) (m n : Nat) :
    pc + BitVec.ofNat 64 (4 * m) + BitVec.ofNat 64 (4 * n) =
    pc + BitVec.ofNat 64 (4 * (m + n)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.add_mod_mod, Nat.mod_add_mod]
  congr 1; omega

private theorem add_bitvec_four_step1 (pc : BitVec 64) (m : Nat) :
    pc + BitVec.ofNat 64 (4 * m) + 4#64 = pc + BitVec.ofNat 64 (4 * (m + 1)) :=
  add_bitvec_four_mul pc m 1

private theorem add_bitvec_four_step2 (pc : BitVec 64) (m : Nat) :
    pc + BitVec.ofNat 64 (4 * m) + 4#64 + 4#64 = pc + BitVec.ofNat 64 (4 * (m + 2)) := by
  rw [add_bitvec_four_step1, add_bitvec_four_step1]

private theorem add_bitvec_four_step3 (pc : BitVec 64) (m : Nat) :
    pc + BitVec.ofNat 64 (4 * m) + 4#64 + 4#64 + 4#64 = pc + BitVec.ofNat 64 (4 * (m + 3)) := by
  rw [add_bitvec_four_step2, add_bitvec_four_step1]

/-- Every instruction emitted by `emitConst64Insts` is straight-line. -/
theorem emitConst64Insts_straightLine (rd : Reg) (imm : BitVec 64) :
    ∀ i ∈ emitConst64Insts rd imm, isStraightLine i = true := by
  intro i hi
  simp only [emitConst64Insts, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> rfl

/-- Every instruction emitted by `compileExpr` is straight-line (zero branches/traps). -/
theorem compileExpr_straightLine (dst : Nat) (e : Expr) (insts : List AArch64.Inst)
    (hc : compileExpr dst e = some insts) :
    ∀ i ∈ insts, isStraightLine i = true := by
  induction e generalizing dst insts with
  | const imm =>
    simp only [compileExpr] at hc
    split at hc
    · simp only [Option.some.injEq] at hc; rw [← hc]
      exact emitConst64Insts_straightLine _ _
    · cases hc
  | var id =>
    simp only [compileExpr] at hc
    split at hc
    · simp only [Option.some.injEq] at hc; rw [← hc]
      intro i hi; simp only [List.mem_singleton] at hi; rw [hi]; rfl
    · cases hc
  | unary op e ih =>
    cases op with
    | neg =>
      simp only [compileExpr] at hc
      split at hc
      · cases hce : compileExpr dst e with
        | none => simp [hce] at hc
        | some ce =>
          simp only [hce, Option.some.injEq] at hc; rw [← hc]
          intro i hi
          rcases List.mem_append.mp hi with h1 | h2
          · exact ih dst ce hce i h1
          · simp only [List.mem_singleton] at h2; rw [h2]; rfl
      · cases hc
    | bnot =>
      simp only [compileExpr] at hc
      split at hc
      · cases hce : compileExpr dst e with
        | none => simp [hce] at hc
        | some ce =>
          simp only [hce, Option.some.injEq] at hc; rw [← hc]
          intro i hi
          rcases List.mem_append.mp hi with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact ih dst ce hce i h1
            · exact emitConst64Insts_straightLine _ _ i h2
          · simp only [List.mem_singleton] at h3; rw [h3]; rfl
      · cases hc
    | lnot =>
      simp only [compileExpr] at hc
      split at hc
      · cases hce : compileExpr dst e with
        | none => simp [hce] at hc
        | some ce =>
          simp only [hce, Option.some.injEq] at hc; rw [← hc]
          intro i hi
          rcases List.mem_append.mp hi with h1 | h2
          · exact ih dst ce hce i h1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with rfl | rfl | rfl <;> rfl
      · cases hc
  | binary op lhs rhs ihl ihr =>
    simp only [compileExpr] at hc
    split at hc
    · cases hL : compileExpr dst lhs with
      | none => simp [hL] at hc
      | some cL =>
        cases hR : compileExpr (dst + 1) rhs with
        | none => simp [hL, hR] at hc
        | some cR =>
          simp only [hL, hR, Option.some.injEq] at hc; rw [← hc]
          intro i hi
          rcases List.mem_append.mp hi with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact ihl dst cL hL i h1
            · exact ihr (dst + 1) cR hR i h2
          · cases op <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
            all_goals try (rw [h3]; rfl)
            all_goals (rcases h3 with rfl | rfl | rfl <;> rfl)
    · cases hc
  | load64 off ih =>
    simp only [compileExpr] at hc
    split at hc
    · cases hOff : compileExpr dst off with
      | none => simp [hOff] at hc
      | some cOff =>
        simp only [hOff, Option.some.injEq] at hc; rw [← hc]
        intro i hi
        rcases List.mem_append.mp hi with h1 | h2
        · exact ih dst cOff hOff i h1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl <;> rfl
    · cases hc

private theorem mask16_bit_local (k : Nat) (hk : k < 16) :
    (0xFFFF#64 : BitVec 64)[k]'(by omega) = true := by
  have hlsb : (0xFFFF#64 : BitVec 64).getLsbD k = true := by
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
    | _ + 16 => omega
  rwa [BitVec.getLsbD_eq_getElem (by omega)] at hlsb

private theorem movz_movk_lanes_exact (imm : BitVec 64) :
    let v0 : BitVec 64 := (imm.extractLsb' 0 16).zeroExtend 64 <<< 0
    let v1 := movkUpdate v0 (imm.extractLsb' 16 16) 1#2
    let v2 := movkUpdate v1 (imm.extractLsb' 32 16) 2#2
    movkUpdate v2 (imm.extractLsb' 48 16) 3#2 = imm := by
  dsimp only [movkUpdate]
  ext i hi
  have hhw1 : (1#2 : BitVec 2).toNat * 16 = 16 := rfl
  have hhw2 : (2#2 : BitVec 2).toNat * 16 = 32 := rfl
  have hhw3 : (3#2 : BitVec 2).toNat * 16 = 48 := rfl
  rw [hhw1, hhw2, hhw3]
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_shiftLeft]
  by_cases h48 : i < 48
  · by_cases h32 : i < 32
    · by_cases h16 : i < 16
      · simp [h48, h32, h16, BitVec.getLsbD_eq_getElem, hi]
      · have h16' : i - 16 < 16 := by omega
        have hm := mask16_bit_local (i - 16) h16'
        have hidx : 16 + (i - 16) = i := by omega
        simp [h48, h32, h16, h16', hm, BitVec.getLsbD_eq_getElem, hi, hidx]
    · have h32' : i - 32 < 16 := by omega
      have hm := mask16_bit_local (i - 32) h32'
      have hidx : 32 + (i - 32) = i := by omega
      simp [h48, h32, h32', hm, BitVec.getLsbD_eq_getElem, hi, hidx]
  · have h48' : i - 48 < 16 := by omega
    have hm := mask16_bit_local (i - 48) h48'
    have hidx : 48 + (i - 48) = i := by omega
    simp [h48, h48', hm, BitVec.getLsbD_eq_getElem, hi, hidx]

/-- Exact 4-instruction `stepSeq` evaluation of `emitConst64Insts rd imm`. -/
theorem stepSeq_emitConst64Insts (s : AArch64.State) (rd : Reg) (imm : BitVec 64)
    (hrd : rd ≠ XZR) (hbti : s.btiActive = false) :
    stepSeq s (emitConst64Insts rd imm) =
      some { writeGpr s rd imm with pc := s.pc + 16#64 } := by
  have hstep_movk : ∀ (v : BitVec 64) (p : BitVec 64) (imm16 : BitVec 16) (hw : BitVec 2),
      step { writeGpr s rd v with pc := p } (.movk rd imm16 hw) =
        some { writeGpr s rd (movkUpdate v imm16 hw) with pc := p + 4#64 } := by
    intro v p imm16 hw
    have hbti' : (writeGpr s rd v).btiActive = false := by
      simp [writeGpr, beq_false_of_ne hrd, hbti]
    have hread : readGpr { writeGpr s rd v with pc := p, btiActive := false } rd = v :=
      readGpr_writeGpr_same s rd v hrd
    simp only [step, execInst, hbti', Bool.false_eq_true, ↓reduceIte]
    rw [hread]
    congr 1
    simp only [writeGpr, beq_false_of_ne hrd, Bool.false_eq_true, ↓reduceIte]
    cases s
    simp only [ArmState.mk.injEq, and_true, true_and]
    refine ⟨by funext r; by_cases hr : r = rd <;> simp [hr], hbti.symm⟩
  unfold emitConst64Insts
  rw [stepSeq_cons, step_movz s rd (imm.extractLsb' 0 16) 0#2 hbti, Option.bind_some,
      stepSeq_cons, hstep_movk, Option.bind_some,
      stepSeq_cons, hstep_movk, Option.bind_some,
      stepSeq_cons, hstep_movk, Option.bind_some, stepSeq_nil]
  have hlanes : movkUpdate (movkUpdate (movkUpdate
      ((imm.extractLsb' 0 16).zeroExtend 64 <<< ((0#2 : BitVec 2).toNat * 16))
      (imm.extractLsb' 16 16) 1#2) (imm.extractLsb' 32 16) 2#2) (imm.extractLsb' 48 16) 3#2 = imm :=
    movz_movk_lanes_exact imm
  have hpc16 : s.pc + 4#64 + 4#64 + 4#64 + 4#64 = s.pc + 16#64 := by
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [hlanes, hpc16]

private theorem bv64_xor_allOnes (x : BitVec 64) : x ^^^ 0xFFFFFFFFFFFFFFFF#64 = ~~~x := by
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_not]
  have h1 : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64)[i]'hi = true := by
    have hlsb : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).getLsbD i = true := by
      have : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64) = ~~~(0#64 : BitVec 64) := by decide
      rw [this, BitVec.getLsbD_not]
      simp [hi]
    rwa [BitVec.getLsbD_eq_getElem hi] at hlsb
  rw [h1]
  cases x[i]'hi <;> rfl

/--
**Master Theorem 1 (`compileExpr_correct`)**:
Executing the AArch64 instruction sequence emitted by `compileExpr dst e` via
`BlazeSemantics.AArch64.stepSeq` produces the EXACT `BitVec 64` result of `MiniBlaze.evalExpr`
in `tempReg dst`, advances `pc` by `4 * insts.length`, and preserves all lower temporaries,
all local variables, all callee-saved & pinned SFI registers, `SP`, `mem`, and `code`.
-/
theorem compileExpr_correct (cfg : SliceConfig) (st : ExecState) (e : Expr)
    (dst : Nat) (insts : List AArch64.Inst) (s : AArch64.State)
    (hc : compileExpr dst e = some insts)
    (hm : StateMatches cfg st s) :
    ∃ s', stepSeq s insts = some s' ∧
      readGpr s' (tempReg dst) = evalExpr cfg st e ∧
      s'.pc = s.pc + BitVec.ofNat 64 (4 * insts.length) ∧
      PreservesOutsideTemps dst s s' := by
  induction e generalizing dst insts s with
  | const imm =>
    simp only [compileExpr] at hc
    split at hc
    · rename_i hdst
      simp only [Option.some.injEq] at hc; rw [← hc]
      refine ⟨{ writeGpr s (tempReg dst) imm with pc := s.pc + 16#64 },
        stepSeq_emitConst64Insts s (tempReg dst) imm (tempReg_ne_xzr hdst) hm.bti,
        ?_, rfl, ?_⟩
      · exact readGpr_writeGpr_same s (tempReg dst) imm (tempReg_ne_xzr hdst)
      · exact preservesOutsideTemps_writeTemp s imm (s.pc + 16#64) (Nat.le_refl dst) hdst
    · cases hc
  | var id =>
    simp only [compileExpr] at hc
    split at hc
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨hdst, hid⟩
      simp only [Option.some.injEq] at hc; rw [← hc]
      refine ⟨{ writeGpr s (tempReg dst) (readGpr s (localReg id)) with pc := s.pc + 4#64 },
        ?_, ?_, rfl, ?_⟩
      · simp [stepSeq_cons, step_movReg s (tempReg dst) (localReg id) hm.bti]
      · rw [show readGpr { writeGpr s (tempReg dst) (readGpr s (localReg id)) with pc := s.pc + 4#64 }
              (tempReg dst) = readGpr (writeGpr s (tempReg dst) (readGpr s (localReg id))) (tempReg dst) from rfl]
        rw [readGpr_writeGpr_same s (tempReg dst) _ (tempReg_ne_xzr hdst)]
        exact hm.locals id hid
      · exact preservesOutsideTemps_writeTemp s _ (s.pc + 4#64) (Nat.le_refl dst) hdst
    · cases hc
  | unary op e ih =>
    cases op with
    | neg =>
      simp only [compileExpr] at hc
      split at hc
      · rename_i hdst
        cases hce : compileExpr dst e with
        | none => simp [hce] at hc
        | some ce =>
          simp only [hce, Option.some.injEq] at hc; rw [← hc]
          rcases ih dst ce s hce hm with ⟨s1, hseq1, hval1, hpc1, hpres1⟩
          have hm1 := stateMatches_of_preserves hm hpres1
          let r := tempReg dst
          let s2 := { writeGpr s1 r (0#64 - readGpr s1 r) with pc := s1.pc + 4#64 }
          refine ⟨s2, ?_, ?_, ?_, ?_⟩
          · rw [stepSeq_append, hseq1, Option.bind_some, stepSeq_cons,
                step_subReg s1 r XZR r hm1.bti, readGpr_xzr]
            rfl
          · change readGpr (writeGpr s1 r (0#64 - readGpr s1 r)) r = evalUnOp .neg (evalExpr cfg st e)
            rw [readGpr_writeGpr_same s1 r _ (tempReg_ne_xzr hdst), hval1]
            rfl
          · change s1.pc + 4#64 = s.pc + BitVec.ofNat 64 (4 * (ce ++ ([.subReg r XZR r] : List AArch64.Inst)).length)
            rw [hpc1, List.length_append, List.length_singleton]
            exact add_bitvec_four_mul s.pc ce.length 1
          · exact preservesOutsideTemps_trans hpres1
              (preservesOutsideTemps_writeTemp s1 _ (s1.pc + 4#64) (Nat.le_refl dst) hdst)
      · cases hc
    | bnot =>
      simp only [compileExpr] at hc
      split at hc
      · rename_i hdst1
        have hdst : dst < numTempRegs := by omega
        cases hce : compileExpr dst e with
        | none => simp [hce] at hc
        | some ce =>
          simp only [hce, Option.some.injEq] at hc; rw [← hc]
          rcases ih dst ce s hce hm with ⟨s1, hseq1, hval1, hpc1, hpres1⟩
          have hm1 := stateMatches_of_preserves hm hpres1
          let r := tempReg dst
          let tmp := tempReg (dst + 1)
          let s2 := { writeGpr s1 tmp 0xFFFFFFFFFFFFFFFF#64 with pc := s1.pc + 16#64 }
          have hpres12 : PreservesOutsideTemps dst s1 s2 :=
            preservesOutsideTemps_writeTemp s1 _ (s1.pc + 16#64) (by omega) hdst1
          have hm2 := stateMatches_of_preserves hm1 hpres12
          let s3 := { writeGpr s2 r (readGpr s2 r ^^^ readGpr s2 tmp) with pc := s2.pc + 4#64 }
          refine ⟨s3, ?_, ?_, ?_, ?_⟩
          · rw [stepSeq_append, stepSeq_append, hseq1, Option.bind_some,
                stepSeq_emitConst64Insts s1 tmp 0xFFFFFFFFFFFFFFFF#64 (tempReg_ne_xzr hdst1) hm1.bti,
                Option.bind_some, stepSeq_cons, step_eorReg s2 r r tmp hm2.bti]
            rfl
          · have hr2 : readGpr s2 r = readGpr s1 r :=
              readGpr_writeGpr_other s1 tmp r _ (tempReg_ne_tempReg hdst hdst1 (by omega))
            have htmp2 : readGpr s2 tmp = 0xFFFFFFFFFFFFFFFF#64 :=
              readGpr_writeGpr_same s1 tmp _ (tempReg_ne_xzr hdst1)
            change readGpr (writeGpr s2 r (readGpr s2 r ^^^ readGpr s2 tmp)) r =
              evalUnOp .bnot (evalExpr cfg st e)
            rw [readGpr_writeGpr_same s2 r _ (tempReg_ne_xzr hdst), hr2, htmp2, hval1]
            exact bv64_xor_allOnes (evalExpr cfg st e)
          · change s1.pc + 16#64 + 4#64 =
              s.pc + BitVec.ofNat 64 (4 * ((ce ++ emitConst64Insts tmp 0xFFFFFFFFFFFFFFFF#64) ++ ([.eorReg r r tmp] : List AArch64.Inst)).length)
            rw [hpc1, List.length_append, List.length_append, List.length_singleton]
            have h4 : (emitConst64Insts tmp 0xFFFFFFFFFFFFFFFF#64).length = 4 := rfl
            rw [h4]
            rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 (4 * 4) from rfl,
                show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) from rfl,
                add_bitvec_four_mul s.pc ce.length 4,
                add_bitvec_four_mul s.pc (ce.length + 4) 1]
          · exact preservesOutsideTemps_trans (preservesOutsideTemps_trans hpres1 hpres12)
              (preservesOutsideTemps_writeTemp s2 _ (s2.pc + 4#64) (Nat.le_refl dst) hdst)
      · cases hc
    | lnot =>
      simp only [compileExpr] at hc
      split at hc
      · rename_i hdst1
        have hdst : dst < numTempRegs := by omega
        cases hce : compileExpr dst e with
        | none => simp [hce] at hc
        | some ce =>
          simp only [hce, Option.some.injEq] at hc; rw [← hc]
          rcases ih dst ce s hce hm with ⟨s1, hseq1, hval1, hpc1, hpres1⟩
          have hm1 := stateMatches_of_preserves hm hpres1
          let r := tempReg dst
          let tmp := tempReg (dst + 1)
          let s2 := { writeGpr s1 tmp 1#64 with pc := s1.pc + 4#64 }
          have hpres12 : PreservesOutsideTemps dst s1 s2 :=
            preservesOutsideTemps_writeTemp s1 1#64 (s1.pc + 4#64) (by omega) hdst1
          have hm2 := stateMatches_of_preserves hm1 hpres12
          let fl := (addWithCarry (readGpr s2 r) (~~~(readGpr s2 XZR)) true).2
          let s3 := { s2 with pc := s2.pc + 4#64, nzcv := fl }
          let resVal := if Cond.eval .eq fl then readGpr s3 tmp else readGpr s3 XZR
          let s4 := { writeGpr s3 r resVal with pc := s3.pc + 4#64 }
          refine ⟨s4, ?_, ?_, ?_, ?_⟩
          · rw [stepSeq_append, hseq1, Option.bind_some, stepSeq_cons,
                step_movz s1 tmp 1#16 0#2 hm1.bti]
            have h1val : (1#16 : BitVec 16).zeroExtend 64 <<< ((0#2 : BitVec 2).toNat * 16) = 1#64 := rfl
            rw [h1val, Option.bind_some, stepSeq_cons, step_cmpReg s2 r XZR hm2.bti,
                Option.bind_some, stepSeq_cons, step_csel s3 r tmp XZR .eq hm2.bti]
            rfl
          · have hr2 : readGpr s2 r = readGpr s1 r :=
              readGpr_writeGpr_other s1 tmp r _ (tempReg_ne_tempReg hdst hdst1 (by omega))
            have htmp2 : readGpr s2 tmp = 1#64 :=
              readGpr_writeGpr_same s1 tmp _ (tempReg_ne_xzr hdst1)
            have hcond : Cond.eval .eq fl = (readGpr s2 r == 0#64) := by
              have hfl : fl = (addWithCarry (readGpr s2 r) (~~~0#64) true).2 := by
                simp only [fl, readGpr_xzr]
              rw [hfl]
              exact cmp_cond_matches_intCond .eq (readGpr s2 r) 0#64
            change readGpr (writeGpr s3 r resVal) r = evalUnOp .lnot (evalExpr cfg st e)
            rw [readGpr_writeGpr_same s3 r _ (tempReg_ne_xzr hdst)]
            simp only [resVal, hcond, readGpr_xzr, evalUnOp]
            change (if readGpr s2 r == 0#64 then readGpr s2 tmp else 0#64) =
              if evalExpr cfg st e == 0#64 then 1#64 else 0#64
            rw [hr2, htmp2, hval1]
          · change s1.pc + 4#64 + 4#64 + 4#64 =
              s.pc + BitVec.ofNat 64 (4 * (ce ++ [.movz tmp 1#16 0#2, Inst.cmpReg r XZR, .csel r tmp XZR .eq]).length)
            rw [hpc1, List.length_append]
            have h3 : ([.movz tmp 1#16 0#2, Inst.cmpReg r XZR, .csel r tmp XZR .eq] : List AArch64.Inst).length = 3 := rfl
            rw [h3]
            exact add_bitvec_four_step3 s.pc ce.length
          · have hpres23 : PreservesOutsideTemps dst s2 s3 := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
            exact preservesOutsideTemps_trans
              (preservesOutsideTemps_trans (preservesOutsideTemps_trans hpres1 hpres12) hpres23)
              (preservesOutsideTemps_writeTemp s3 _ (s3.pc + 4#64) (Nat.le_refl dst) hdst)
      · cases hc
  | binary op lhs rhs ihl ihr =>
    simp only [compileExpr] at hc
    split at hc
    · rename_i hdst1
      have hdst : dst < numTempRegs := by omega
      cases hL : compileExpr dst lhs with
      | none => simp [hL] at hc
      | some cL =>
        cases hR : compileExpr (dst + 1) rhs with
        | none => simp [hL, hR] at hc
        | some cR =>
          simp only [hL, hR, Option.some.injEq] at hc; rw [← hc]
          rcases ihl dst cL s hL hm with ⟨s1, hseq1, hval1, hpc1, hpres1⟩
          have hm1 := stateMatches_of_preserves hm hpres1
          rcases ihr (dst + 1) cR s1 hR hm1 with ⟨s2, hseq2, hval2, hpc2, hpres2⟩
          have hpres12 : PreservesOutsideTemps dst s s2 :=
            preservesOutsideTemps_trans hpres1 (preservesOutsideTemps_weaken (by omega) hpres2)
          have hm2 := stateMatches_of_preserves hm hpres12
          let r := tempReg dst
          let tmp := tempReg (dst + 1)
          have hr2 : readGpr s2 r = evalExpr cfg st lhs := by
            have hlt : r.toNat < dst + 1 := by rw [tempReg_toNat hdst]; omega
            rw [hpres2.1 r (Or.inl hlt), hval1]
          have htmp2 : readGpr s2 tmp = evalExpr cfg st rhs := hval2
          have hpc12 : s2.pc = s.pc + BitVec.ofNat 64 (4 * (cL.length + cR.length)) := by
            rw [hpc2, hpc1, add_bitvec_four_mul]
          -- Helper to discharge all 11 binary operators cleanly
          let binTail (bop : BinOp) : List AArch64.Inst :=
            match bop with
            | .add => [.addReg r r tmp]
            | .sub => [.subReg r r tmp]
            | .mul => [Inst.mul r r tmp]
            | .and => [.andReg r r tmp]
            | .or  => [.orrReg r r tmp]
            | .xor => [.eorReg r r tmp]
            | .shl => [.lslv r r tmp]
            | .lsr => [.lsrv r r tmp]
            | .eq  => [Inst.cmpReg r tmp, .movz tmp 1#16 0#2, .csel r tmp XZR .eq]
            | .ult => [Inst.cmpReg r tmp, .movz tmp 1#16 0#2, .csel r tmp XZR .lo]
            | .slt => [Inst.cmpReg r tmp, .movz tmp 1#16 0#2, .csel r tmp XZR .lt]
          have hbin : ∃ s3, stepSeq s2 (binTail op) = some s3 ∧
              readGpr s3 r = evalBinOp op (evalExpr cfg st lhs) (evalExpr cfg st rhs) ∧
              s3.pc = s2.pc + BitVec.ofNat 64 (4 * (binTail op).length) ∧
              PreservesOutsideTemps dst s2 s3 := by
            have hcmp_case : ∀ (cond : Cond) (ic : BlazeLir.IntCond),
                intCondToArm ic = cond →
                ∃ s3, stepSeq s2 [Inst.cmpReg r tmp, .movz tmp 1#16 0#2, .csel r tmp XZR cond] = some s3 ∧
                  readGpr s3 r = (if BlazeLir.evalIntCond ic (evalExpr cfg st lhs) (evalExpr cfg st rhs) then 1#64 else 0#64) ∧
                  s3.pc = s2.pc + BitVec.ofNat 64 (4 * 3) ∧
                  PreservesOutsideTemps dst s2 s3 := by
              intro cond ic hci
              let fl := (addWithCarry (readGpr s2 r) (~~~(readGpr s2 tmp)) true).2
              let s3 := { s2 with pc := s2.pc + 4#64, nzcv := fl }
              let s4 := { writeGpr s3 tmp 1#64 with pc := s3.pc + 4#64 }
              let resVal := if cond.eval fl then readGpr s4 tmp else readGpr s4 XZR
              let s5 := { writeGpr s4 r resVal with pc := s4.pc + 4#64 }
              refine ⟨s5, ?_, ?_, ?_, ?_⟩
              · rw [stepSeq_cons, step_cmpReg s2 r tmp hm2.bti, Option.bind_some,
                    stepSeq_cons, step_movz s3 tmp 1#16 0#2 hm2.bti]
                have h1v : (1#16 : BitVec 16).zeroExtend 64 <<< ((0#2 : BitVec 2).toNat * 16) = 1#64 := rfl
                have htmp_ne : (tmp == XZR) = false := beq_false_of_ne (tempReg_ne_xzr hdst1)
                have hbti4 : s4.btiActive = false := by
                  show (writeGpr s3 tmp 1#64).btiActive = false
                  simp [writeGpr, htmp_ne, s3, hm2.bti]
                have hnz4 : s4.nzcv = fl := by
                  show (writeGpr s3 tmp 1#64).nzcv = fl
                  simp [writeGpr, htmp_ne, s3]
                rw [h1v, Option.bind_some, stepSeq_cons, step_csel s4 r tmp XZR cond hbti4, hnz4]
                rfl
              · have hcond_match : cond.eval fl = BlazeLir.evalIntCond ic (readGpr s2 r) (readGpr s2 tmp) := by
                  have hcm := cmp_cond_matches_intCond ic (readGpr s2 r) (readGpr s2 tmp)
                  rw [hci] at hcm; exact hcm
                have htmp4 : readGpr s4 tmp = 1#64 :=
                  readGpr_writeGpr_same s3 tmp 1#64 (tempReg_ne_xzr hdst1)
                change readGpr (writeGpr s4 r resVal) r = _
                rw [readGpr_writeGpr_same s4 r _ (tempReg_ne_xzr hdst)]
                simp only [resVal, hcond_match, htmp4, readGpr_xzr, hr2, htmp2]
              · change s2.pc + 4#64 + 4#64 + 4#64 = s2.pc + 12#64
                rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
              · have hp23 : PreservesOutsideTemps dst s2 s3 := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
                have hp34 : PreservesOutsideTemps dst s3 s4 :=
                  preservesOutsideTemps_writeTemp s3 1#64 (s3.pc + 4#64) (by omega) hdst1
                have hp45 : PreservesOutsideTemps dst s4 s5 :=
                  preservesOutsideTemps_writeTemp s4 resVal (s4.pc + 4#64) (Nat.le_refl dst) hdst
                exact preservesOutsideTemps_trans (preservesOutsideTemps_trans hp23 hp34) hp45
            cases op with
            | add =>
              refine ⟨{ writeGpr s2 r (readGpr s2 r + readGpr s2 tmp) with pc := s2.pc + 4#64 },
                by simp [binTail, stepSeq_cons, stepSeq_nil, step_addReg s2 r r tmp hm2.bti], ?_, rfl,
                preservesOutsideTemps_writeTemp s2 _ (s2.pc + 4#64) (Nat.le_refl dst) hdst⟩
              change readGpr (writeGpr s2 r _) r = _; rw [readGpr_writeGpr_same _ _ _ (tempReg_ne_xzr hdst), hr2, htmp2]; rfl
            | sub =>
              refine ⟨{ writeGpr s2 r (readGpr s2 r - readGpr s2 tmp) with pc := s2.pc + 4#64 },
                by simp [binTail, stepSeq_cons, stepSeq_nil, step_subReg s2 r r tmp hm2.bti], ?_, rfl,
                preservesOutsideTemps_writeTemp s2 _ (s2.pc + 4#64) (Nat.le_refl dst) hdst⟩
              change readGpr (writeGpr s2 r _) r = _; rw [readGpr_writeGpr_same _ _ _ (tempReg_ne_xzr hdst), hr2, htmp2]; rfl
            | mul =>
              refine ⟨{ writeGpr s2 r (readGpr s2 r * readGpr s2 tmp) with pc := s2.pc + 4#64 },
                by simp [binTail, stepSeq_cons, stepSeq_nil, step_mul s2 r r tmp hm2.bti], ?_, rfl,
                preservesOutsideTemps_writeTemp s2 _ (s2.pc + 4#64) (Nat.le_refl dst) hdst⟩
              change readGpr (writeGpr s2 r _) r = _; rw [readGpr_writeGpr_same _ _ _ (tempReg_ne_xzr hdst), hr2, htmp2]; rfl
            | and =>
              refine ⟨{ writeGpr s2 r (readGpr s2 r &&& readGpr s2 tmp) with pc := s2.pc + 4#64 },
                by simp [binTail, stepSeq_cons, stepSeq_nil, step_andReg s2 r r tmp hm2.bti], ?_, rfl,
                preservesOutsideTemps_writeTemp s2 _ (s2.pc + 4#64) (Nat.le_refl dst) hdst⟩
              change readGpr (writeGpr s2 r _) r = _; rw [readGpr_writeGpr_same _ _ _ (tempReg_ne_xzr hdst), hr2, htmp2]; rfl
            | or =>
              refine ⟨{ writeGpr s2 r (readGpr s2 r ||| readGpr s2 tmp) with pc := s2.pc + 4#64 },
                by simp [binTail, stepSeq_cons, stepSeq_nil, step_orrReg s2 r r tmp hm2.bti], ?_, rfl,
                preservesOutsideTemps_writeTemp s2 _ (s2.pc + 4#64) (Nat.le_refl dst) hdst⟩
              change readGpr (writeGpr s2 r _) r = _; rw [readGpr_writeGpr_same _ _ _ (tempReg_ne_xzr hdst), hr2, htmp2]; rfl
            | xor =>
              refine ⟨{ writeGpr s2 r (readGpr s2 r ^^^ readGpr s2 tmp) with pc := s2.pc + 4#64 },
                by simp [binTail, stepSeq_cons, stepSeq_nil, step_eorReg s2 r r tmp hm2.bti], ?_, rfl,
                preservesOutsideTemps_writeTemp s2 _ (s2.pc + 4#64) (Nat.le_refl dst) hdst⟩
              change readGpr (writeGpr s2 r _) r = _; rw [readGpr_writeGpr_same _ _ _ (tempReg_ne_xzr hdst), hr2, htmp2]; rfl
            | shl =>
              refine ⟨{ writeGpr s2 r (readGpr s2 r <<< ((readGpr s2 tmp).toNat % 64)) with pc := s2.pc + 4#64 },
                by simp [binTail, stepSeq_cons, stepSeq_nil, step_lslv s2 r r tmp hm2.bti], ?_, rfl,
                preservesOutsideTemps_writeTemp s2 _ (s2.pc + 4#64) (Nat.le_refl dst) hdst⟩
              change readGpr (writeGpr s2 r _) r = _; rw [readGpr_writeGpr_same _ _ _ (tempReg_ne_xzr hdst), hr2, htmp2]; rfl
            | lsr =>
              refine ⟨{ writeGpr s2 r (readGpr s2 r >>> ((readGpr s2 tmp).toNat % 64)) with pc := s2.pc + 4#64 },
                by simp [binTail, stepSeq_cons, stepSeq_nil, step_lsrv s2 r r tmp hm2.bti], ?_, rfl,
                preservesOutsideTemps_writeTemp s2 _ (s2.pc + 4#64) (Nat.le_refl dst) hdst⟩
              change readGpr (writeGpr s2 r _) r = _; rw [readGpr_writeGpr_same _ _ _ (tempReg_ne_xzr hdst), hr2, htmp2]; rfl
            | eq => exact hcmp_case .eq .eq rfl
            | ult => exact hcmp_case .lo .ult rfl
            | slt => exact hcmp_case .lt .slt rfl
          rcases hbin with ⟨s3, hseq3, hval3, hpc3, hpres3⟩
          refine ⟨s3, ?_, hval3, ?_, preservesOutsideTemps_trans hpres12 hpres3⟩
          · rw [stepSeq_append, stepSeq_append, hseq1, Option.bind_some, hseq2, Option.bind_some]
            exact hseq3
          · rw [hpc3, hpc12, add_bitvec_four_mul]
            simp only [List.length_append, binTail]
            cases op <;> rfl
    · cases hc
  | load64 off ih =>
    simp only [compileExpr] at hc
    split at hc
    · rename_i hdst
      cases hOff : compileExpr dst off with
      | none => simp [hOff] at hc
      | some cOff =>
        simp only [hOff, Option.some.injEq] at hc; rw [← hc]
        rcases ih dst cOff s hOff hm with ⟨s1, hseq1, hval1, hpc1, hpres1⟩
        have hm1 := stateMatches_of_preserves hm hpres1
        let r := tempReg dst
        let s2 := { writeGpr s1 r (readGpr s1 r &&& readGpr s1 SLICE_MASK_REG) with pc := s1.pc + 4#64 }
        have hpres12 : PreservesOutsideTemps dst s1 s2 :=
          preservesOutsideTemps_writeTemp s1 _ (s1.pc + 4#64) (Nat.le_refl dst) hdst
        have hm2 := stateMatches_of_preserves hm1 hpres12
        let addr := readGprSp s2 SLICE_BASE_REG + readGpr s2 r
        let s3 := { writeGpr s2 r (load64 s2.mem addr) with pc := s2.pc + 4#64 }
        refine ⟨s3, ?_, ?_, ?_, ?_⟩
        · rw [stepSeq_append, hseq1, Option.bind_some, stepSeq_cons,
              step_andReg s1 r r SLICE_MASK_REG hm1.bti, Option.bind_some, stepSeq_cons]
          have hstep_ldr : step s2 (.ldrReg64 r SLICE_BASE_REG r) = some s3 := by
            simp [step, execInst, hm2.bti, s3, addr]
          rw [hstep_ldr, Option.bind_some, stepSeq_nil]
        · have hbase_sp : readGprSp s2 SLICE_BASE_REG = cfg.base := by
            have hne : SLICE_BASE_REG ≠ SP_REG := by decide
            have h1 : readGprSp s2 SLICE_BASE_REG = readGpr s2 SLICE_BASE_REG := by
              simp [readGprSp, readGpr, hne, show SLICE_BASE_REG ≠ XZR from hne]
            rw [h1, hm2.base]
          have hr2 : readGpr s2 r = evalExpr cfg st off &&& cfg.mask := by
            change readGpr (writeGpr s1 r (readGpr s1 r &&& readGpr s1 SLICE_MASK_REG)) r = _
            rw [readGpr_writeGpr_same s1 r _ (tempReg_ne_xzr hdst), hval1, hm1.mask]
          change readGpr (writeGpr s2 r (load64 s2.mem addr)) r =
            load64 st.mem (sliceAddr cfg (evalExpr cfg st off))
          rw [readGpr_writeGpr_same s2 r _ (tempReg_ne_xzr hdst)]
          simp only [addr, hbase_sp, hr2, hm2.mem, sliceAddr]
        · change s1.pc + 4#64 + 4#64 =
            s.pc + BitVec.ofNat 64 (4 * (cOff ++ ([.andReg r r SLICE_MASK_REG, .ldrReg64 r SLICE_BASE_REG r] : List AArch64.Inst)).length)
          rw [hpc1, List.length_append]
          have h2 : ([.andReg r r SLICE_MASK_REG, .ldrReg64 r SLICE_BASE_REG r] : List AArch64.Inst).length = 2 := rfl
          rw [h2]
          exact add_bitvec_four_step2 s.pc cOff.length
        · exact preservesOutsideTemps_trans (preservesOutsideTemps_trans hpres1 hpres12)
            (preservesOutsideTemps_writeTemp s2 _ (s2.pc + 4#64) (Nat.le_refl dst) hdst)
    · cases hc

/-! ### Section 4: Branch Arithmetic & Statement Semantics Preservation (`compileStmt_correct`) -/

/-- Callee-saved, pinned SFI ABI, stack pointer, and code invariants preserved by statements. -/
def PreservesStmtFrame (s s' : AArch64.State) : Prop :=
  (∀ r : Reg, numTempRegs + numLocalRegs ≤ r.toNat → r ≠ FUEL_REG → readGpr s' r = readGpr s r) ∧
  s'.sp = s.sp ∧
  s'.code = s.code ∧
  s'.trapped = s.trapped ∧
  s'.btiActive = s.btiActive

private theorem preservesStmtFrame_refl (s : AArch64.State) : PreservesStmtFrame s s :=
  ⟨fun _ _ _ => rfl, rfl, rfl, rfl, rfl⟩

private theorem preservesStmtFrame_trans {s1 s2 s3 : AArch64.State}
    (h12 : PreservesStmtFrame s1 s2) (h23 : PreservesStmtFrame s2 s3) :
    PreservesStmtFrame s1 s3 :=
  ⟨fun r hr hf => (h23.1 r hr hf).trans (h12.1 r hr hf),
   h23.2.1.trans h12.2.1,
   h23.2.2.1.trans h12.2.2.1,
   h23.2.2.2.1.trans h12.2.2.2.1,
   h23.2.2.2.2.trans h12.2.2.2.2⟩

private theorem preservesStmtFrame_of_temps {dst : Nat} {s s' : AArch64.State}
    (hp : PreservesOutsideTemps dst s s') : PreservesStmtFrame s s' :=
  ⟨fun r hr _ => hp.1 r (Or.inr (by simp only [numTempRegs, numLocalRegs] at hr ⊢; omega)),
   hp.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩

private theorem branchOff19_ofNat {k : Nat} (hk : k < maxImm19Pos) :
    branchOff19 (BitVec.ofNat 19 k) = BitVec.ofNat 64 (4 * k) := by
  unfold branchOff19
  have hlt19 : k < 2 ^ 18 := hk
  have h1 : (BitVec.ofNat 19 k).signExtend 64 = BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toInt_eq
    have hi19 : (BitVec.ofNat 19 k).toInt = (k : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 19)]; split <;> omega
    have hi64 : (BitVec.ofNat 64 k).toInt = (k : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]; split <;> omega
    rw [BitVec.toInt_signExtend, hi19, hi64]
    have hmin : min 64 19 = 19 := rfl
    rw [hmin]
    simp only [Int.bmod]
    have hmod : (k : Int) % ((2 ^ 19 : Nat) : Int) = (k : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    split <;> omega
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  congr 1; omega

private theorem branchOff26_ofNat {k : Nat} (hk : k < maxImm26Mag) :
    branchOff26 (BitVec.ofNat 26 k) = BitVec.ofNat 64 (4 * k) := by
  unfold branchOff26
  have hlt26 : k < 2 ^ 25 := hk
  have h1 : (BitVec.ofNat 26 k).signExtend 64 = BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toInt_eq
    have hi26 : (BitVec.ofNat 26 k).toInt = (k : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 26)]; split <;> omega
    have hi64 : (BitVec.ofNat 64 k).toInt = (k : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]; split <;> omega
    rw [BitVec.toInt_signExtend, hi26, hi64]
    have hmin : min 64 26 = 26 := rfl
    rw [hmin]
    simp only [Int.bmod]
    have hmod : (k : Int) % ((2 ^ 26 : Nat) : Int) = (k : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    split <;> omega
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  congr 1; omega

private theorem branchOff26_neg {k : Nat} (hk : k < maxImm26Mag) :
    branchOff26 (0#26 - BitVec.ofNat 26 k) = 0#64 - BitVec.ofNat 64 (4 * k) := by
  unfold branchOff26
  have hse : (0#26 - BitVec.ofNat 26 k).signExtend 64 = 0#64 - BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toInt_eq
    by_cases hk0 : k = 0
    · subst hk0; decide
    · have hpos : 1 ≤ k := by omega
      have hlt : k < 2 ^ 25 := hk
      have h1 : (0#26 - BitVec.ofNat 26 k).toInt = -(k : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]
        have hnat : (0#26 - BitVec.ofNat 26 k).toNat = 2 ^ 26 - k := by
          rw [BitVec.toNat_sub]
          simp only [BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 26)]
          have : 0 % 2 ^ 26 = 0 := rfl
          rw [this]
          omega
        rw [hnat]
        split <;> omega
      have h2 : (0#64 - BitVec.ofNat 64 k).toInt = -(k : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]
        have hnat : (0#64 - BitVec.ofNat 64 k).toNat = 2 ^ 64 - k := by
          rw [BitVec.toNat_sub]
          simp only [BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
          have : 0 % 2 ^ 64 = 0 := rfl
          rw [this]
          omega
        rw [hnat]
        split <;> omega
      rw [BitVec.toInt_signExtend, h1, h2]
      have hmin : min 64 26 = 26 := rfl
      rw [hmin]
      simp only [Int.bmod]
      have hmod : (-(k : Int)) % ((2 ^ 26 : Nat) : Int) = ((2 ^ 26 : Nat) : Int) - k := by omega
      rw [hmod]
      split <;> omega
  rw [hse]
  apply BitVec.eq_of_toNat_eq
  by_cases hk0 : k = 0
  · subst hk0; decide
  · have hlt : k < 2 ^ 25 := hk
    have hsub1 : (0#64 - BitVec.ofNat 64 k).toNat = 2 ^ 64 - k := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]; omega
    have hsub4 : (0#64 - BitVec.ofNat 64 (4 * k)).toNat = 2 ^ 64 - 4 * k := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 64)]; omega
    rw [BitVec.toNat_shiftLeft, hsub1, hsub4, Nat.shiftLeft_eq]
    have heq : (2 ^ 64 - k) * 2 ^ 2 = 3 * 2 ^ 64 + (2 ^ 64 - 4 * k) := by omega
    rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]

private theorem fuel_subs_one_toInt (x : BitVec 64) (hx : 2 ≤ x.toInt) :
    (x - 1#64).toInt = x.toInt - 1 := by
  have hxlt : x.toInt < 2 ^ 63 := BitVec.toInt_lt
  have hx_cond : x.toInt = if 2 * x.toNat < 2 ^ 64 then (x.toNat : Int) else (x.toNat : Int) - 2 ^ 64 :=
    BitVec.toInt_eq_toNat_cond x
  have hnat_lt : x.toNat < 2 ^ 63 := by
    rw [hx_cond] at hx; split at hx <;> omega
  have hnat_ge : 2 ≤ x.toNat := by
    rw [hx_cond] at hx; split at hx <;> omega
  have hx_eq : x.toInt = (x.toNat : Int) := by
    rw [hx_cond, ite_eq_left_iff.mpr (fun h => absurd (by omega) h)]
  have hsub : (x - 1#64).toNat = x.toNat - 1 := by
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    have h1 : 1 % 2 ^ 64 = 1 := rfl
    rw [h1]
    have : 2 ^ 64 - 1 + x.toNat = 2 ^ 64 + (x.toNat - 1) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toInt_eq_toNat_cond, hsub, hx_eq]
  split <;> omega

/--
**Master Theorem 2 (`compileStmt_correct`)**:
For EVERY `MiniBlaze` statement `stmt` compiled to `insts`, EVERY terminating execution
`evalStmt cfg fuel st stmt = some st'`, and EVERY AArch64 state `s` matching `(cfg, st)` with
`CodeMatches s.code s.pc (insts.map encode)` and sufficient loop fuel
`(execBackEdges cfg fuel st stmt : Int) + 1 ≤ (readGpr s FUEL_REG).toInt`:
there exists a step count `steps : Nat` and final architectural state `s'` such that
`stepsArch steps s = some s'`, landing at `s.pc + 4 * insts.length`, matching `(cfg, st')`,
decrementing `FUEL_REG` by exactly `execBackEdges`, and preserving all callee-saved / SFI regs
and `SP`.
-/
theorem compileStmt_correct (cfg : SliceConfig) (fuel : Nat) (st : ExecState) (stmt : Stmt)
    (st' : ExecState) (insts : List AArch64.Inst) (s : AArch64.State)
    (heval : evalStmt cfg fuel st stmt = some st')
    (hc : compileStmt stmt = some insts)
    (hm : StateMatches cfg st s)
    (hcode : CodeMatches s.code s.pc (insts.map AArch64.encode))
    (hfuel : (execBackEdges cfg fuel st stmt : Int) + 1 ≤ (readGpr s FUEL_REG).toInt) :
    ∃ steps s', stepsArch steps s = some s' ∧
      StateMatches cfg st' s' ∧
      s'.pc = s.pc + BitVec.ofNat 64 (4 * insts.length) ∧
      (readGpr s' FUEL_REG).toInt =
        (readGpr s FUEL_REG).toInt - (execBackEdges cfg fuel st stmt : Int) ∧
      PreservesStmtFrame s s' := by
  induction fuel generalizing st stmt st' insts s with
  | zero => simp [evalStmt] at heval
  | succ k ih =>
    cases stmt with
    | skip =>
      simp only [evalStmt, Option.some.injEq] at heval
      simp only [compileStmt, Option.some.injEq] at hc
      rw [← heval, ← hc]
      refine ⟨0, s, rfl, hm, by simp, by simp [execBackEdges], preservesStmtFrame_refl s⟩
    | seq s1 s2 =>
      simp only [evalStmt] at heval
      cases h1 : evalStmt cfg k st s1 with
      | none => rw [h1] at heval; cases heval
      | some st1 =>
        rw [h1] at heval
        simp only [compileStmt] at hc
        cases hc1 : compileStmt s1 with
        | none => simp [hc1] at hc
        | some c1 =>
          cases hc2 : compileStmt s2 with
          | none => simp [hc1, hc2] at hc
          | some c2 =>
            simp only [hc1, hc2, Option.some.injEq] at hc; rw [← hc] at hcode ⊢
            rw [List.map_append, codeMatches_append, List.length_map] at hcode
            rcases hcode with ⟨hcode1, hcode2⟩
            simp only [execBackEdges, h1] at hfuel ⊢
            have hf1 : (execBackEdges cfg k st s1 : Int) + 1 ≤ (readGpr s FUEL_REG).toInt := by omega
            rcases ih st s1 st1 c1 s h1 hc1 hm hcode1 hf1 with
              ⟨n1, s1', hrun1, hm1, hpc1, hfuel1, hframe1⟩
            have hcode2' : CodeMatches s1'.code s1'.pc (c2.map AArch64.encode) := by
              rw [hframe1.2.2.1, hpc1]; exact hcode2
            have hf2 : (execBackEdges cfg k st1 s2 : Int) + 1 ≤ (readGpr s1' FUEL_REG).toInt := by omega
            rcases ih st1 s2 st' c2 s1' heval hc2 hm1 hcode2' hf2 with
              ⟨n2, s2', hrun2, hm2, hpc2, hfuel2, hframe2⟩
            refine ⟨n1 + n2, s2', ?_, hm2, ?_, ?_, preservesStmtFrame_trans hframe1 hframe2⟩
            · rw [stepsArch_add, hrun1, Option.bind_some]; exact hrun2
            · rw [hpc2, hpc1, List.length_append, add_bitvec_four_mul]
            · omega
    | letBind id rhs | assign id rhs =>
      simp only [evalStmt, Option.some.injEq] at heval
      simp only [compileStmt] at hc
      split at hc
      · rename_i hid
        cases hce : compileExpr 0 rhs with
        | none => simp [hce] at hc
        | some ce =>
          simp only [hce, Option.some.injEq] at hc; rw [← hc] at hcode ⊢
          rw [List.map_append, codeMatches_append, List.length_map] at hcode
          rcases hcode with ⟨hcodeE, hcodeM⟩
          rcases compileExpr_correct cfg st rhs 0 ce s hce hm with ⟨s1, hseq1, hval1, hpc1, hpres1⟩
          have hm1 := stateMatches_of_preserves hm hpres1
          have harch1 : stepsArch ce.length s = some s1 := by
            rw [stepSeq_matches_stepsArch ce s (compileExpr_straightLine 0 rhs ce hce) hm.trapped hm.bti hcodeE]
            exact hseq1
          simp only [List.map_cons, List.map_nil, CodeMatches] at hcodeM
          have hmov_code : s1.code s1.pc = some (AArch64.encode (Inst.movReg (localReg id) (tempReg 0))) := by
            rw [hpres1.2.2.2.1, hpc1]; exact hcodeM.1
          let s2 := { writeGpr s1 (localReg id) (readGpr s1 (tempReg 0)) with pc := s1.pc + 4#64 }
          have harch2 : stepArch s1 = some s2 := by
            simp only [stepArch, hm1.trapped, hmov_code, decode_encode]
            exact step_movReg s1 (localReg id) (tempReg 0) hm1.bti
          have hne_lr : localReg id ≠ XZR := localReg_ne_xzr hid
          have hframe12 : PreservesStmtFrame s1 s2 := by
            refine ⟨fun r hr _ => ?_, ?_, ?_, ?_, ?_⟩
            · exact readGpr_writeGpr_other s1 (localReg id) r _ (localReg_ne_high hid hr)
            · simp [s2, writeGpr, hne_lr]
            · simp [s2, writeGpr, hne_lr]
            · simp [s2, writeGpr, hne_lr]
            · simp [s2, writeGpr, hne_lr]
          have hm2 : StateMatches cfg st' s2 := by
            rw [← heval]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro j hj
              by_cases hjeq : j = id
              · subst hjeq
                change readGpr (writeGpr s1 (localReg j) (readGpr s1 (tempReg 0))) (localReg j) = _
                rw [readGpr_writeGpr_same s1 (localReg j) _ hne_lr, hval1]
                simp [Env.update]
              · change readGpr (writeGpr s1 (localReg id) _) (localReg j) = _
                rw [readGpr_writeGpr_other s1 (localReg id) (localReg j) _
                    (localReg_ne_localReg hj hid hjeq)]
                simp [Env.update, beq_false_of_ne hjeq, hm1.locals j hj]
            · rw [hframe12.1 SLICE_BASE_REG (by decide) (by decide)]; exact hm1.base
            · rw [hframe12.1 SLICE_MASK_REG (by decide) (by decide)]; exact hm1.mask
            · simp [s2, writeGpr, hne_lr, hm1.mem]
            · rw [hframe12.2.2.2.1]; exact hm1.trapped
            · rw [hframe12.2.2.2.2]; exact hm1.bti
          have hfuel_eq : readGpr s2 FUEL_REG = readGpr s FUEL_REG := by
            have hne_f : FUEL_REG ≠ localReg id := localReg_ne_high hid (by decide)
            have h1 := readGpr_writeGpr_other s1 (localReg id) FUEL_REG (readGpr s1 (tempReg 0)) hne_f
            have h2 := hpres1.1 FUEL_REG (Or.inr (by decide))
            exact h1.trans h2
          refine ⟨ce.length + 1, s2, ?_, hm2, ?_, ?_,
            preservesStmtFrame_trans (preservesStmtFrame_of_temps hpres1) hframe12⟩
          · rw [stepsArch_add, harch1, Option.bind_some, stepsArch_succ, harch2, Option.bind_some]; rfl
          · change s1.pc + 4#64 = _
            rw [hpc1, List.length_append, List.length_singleton,
                show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) from rfl, add_bitvec_four_mul]
          · simp [execBackEdges, hfuel_eq]
      · cases hc
    | store64 off val =>
      simp only [evalStmt, Option.some.injEq] at heval
      simp only [compileStmt] at hc
      cases hOff : compileExpr 0 off with
      | none => simp [hOff] at hc
      | some cOff =>
        cases hVal : compileExpr 1 val with
        | none => simp [hOff, hVal] at hc
        | some cVal =>
          simp only [hOff, hVal, Option.some.injEq] at hc; rw [← hc] at hcode ⊢
          let tail : List AArch64.Inst :=
            [.andReg (tempReg 0) (tempReg 0) SLICE_MASK_REG,
             .strReg64 (tempReg 1) SLICE_BASE_REG (tempReg 0)]
          have hsl_all : ∀ i ∈ (cOff ++ cVal) ++ tail, isStraightLine i = true := by
            intro i hi
            rcases List.mem_append.mp hi with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · exact compileExpr_straightLine 0 off cOff hOff i h1
              · exact compileExpr_straightLine 1 val cVal hVal i h2
            · simp only [tail, List.mem_cons, List.not_mem_nil, or_false] at h3
              rcases h3 with rfl | rfl <;> rfl
          rcases compileExpr_correct cfg st off 0 cOff s hOff hm with ⟨s1, hseq1, hval1, hpc1, hpres1⟩
          have hm1 := stateMatches_of_preserves hm hpres1
          rcases compileExpr_correct cfg st val 1 cVal s1 hVal hm1 with ⟨s2, hseq2, hval2, hpc2, hpres2⟩
          have hpres12 : PreservesOutsideTemps 0 s s2 :=
            preservesOutsideTemps_trans hpres1 (preservesOutsideTemps_weaken (by omega) hpres2)
          have hm2 := stateMatches_of_preserves hm hpres12
          have hr0_2 : readGpr s2 (tempReg 0) = evalExpr cfg st off := by
            rw [hpres2.1 (tempReg 0) (Or.inl (by decide)), hval1]
          let s3 := { writeGpr s2 (tempReg 0) (readGpr s2 (tempReg 0) &&& readGpr s2 SLICE_MASK_REG)
                      with pc := s2.pc + 4#64 }
          have hpres23 : PreservesOutsideTemps 0 s2 s3 :=
            preservesOutsideTemps_writeTemp s2 _ (s2.pc + 4#64) (by omega) (by decide)
          have hm3 := stateMatches_of_preserves hm2 hpres23
          let addr := readGprSp s3 SLICE_BASE_REG + readGpr s3 (tempReg 0)
          let s4 := { s3 with mem := store64 s3.mem addr (readGpr s3 (tempReg 1)), pc := s3.pc + 4#64 }
          have hseq_all : stepSeq s ((cOff ++ cVal) ++ tail) = some s4 := by
            rw [stepSeq_append, stepSeq_append, hseq1, Option.bind_some, hseq2, Option.bind_some]
            simp only [tail, stepSeq_cons, step_andReg s2 (tempReg 0) (tempReg 0) SLICE_MASK_REG hm2.bti,
                       Option.bind_some]
            have hstep_str : step s3 (.strReg64 (tempReg 1) SLICE_BASE_REG (tempReg 0)) = some s4 := by
              simp [step, execInst, hm3.bti, s4, addr]
            rw [hstep_str, Option.bind_some, stepSeq_nil]
          have harch := stepSeq_matches_stepsArch ((cOff ++ cVal) ++ tail) s hsl_all hm.trapped hm.bti hcode
          rw [hseq_all] at harch
          have hbase_sp : readGprSp s3 SLICE_BASE_REG = cfg.base := by
            have hne : SLICE_BASE_REG ≠ SP_REG := by decide
            have h1 : readGprSp s3 SLICE_BASE_REG = readGpr s3 SLICE_BASE_REG := by
              simp [readGprSp, readGpr, hne, show SLICE_BASE_REG ≠ XZR from hne]
            rw [h1, hm3.base]
          have hr0_3 : readGpr s3 (tempReg 0) = evalExpr cfg st off &&& cfg.mask := by
            have h0ne : tempReg 0 ≠ XZR := tempReg_ne_xzr (by decide)
            have hstep : readGpr s3 (tempReg 0) = readGpr (writeGpr s2 (tempReg 0) (readGpr s2 (tempReg 0) &&& readGpr s2 SLICE_MASK_REG)) (tempReg 0) := rfl
            rw [hstep, readGpr_writeGpr_same s2 (tempReg 0) (readGpr s2 (tempReg 0) &&& readGpr s2 SLICE_MASK_REG) h0ne, hr0_2, hm2.mask]
          have hr1_3 : readGpr s3 (tempReg 1) = evalExpr cfg st val := by
            change readGpr (writeGpr s2 (tempReg 0) (readGpr s2 (tempReg 0) &&& readGpr s2 SLICE_MASK_REG)) (tempReg 1) = _
            rw [readGpr_writeGpr_other s2 (tempReg 0) (tempReg 1) (readGpr s2 (tempReg 0) &&& readGpr s2 SLICE_MASK_REG) (tempReg_ne_tempReg (by decide) (by decide) (by decide))]
            exact hval2
          have hpres03 : PreservesOutsideTemps 0 s s3 := preservesOutsideTemps_trans hpres12 hpres23
          have hm4 : StateMatches cfg st' s4 := by
            rw [← heval]
            refine ⟨hm3.locals, hm3.base, hm3.mask, ?_, hm3.trapped, hm3.bti⟩
            simp only [s4, addr, hbase_sp, hr0_3, hr1_3, hm3.mem, sliceAddr]
          have hframe : PreservesStmtFrame s s4 := by
            have hf3 := preservesStmtFrame_of_temps hpres03
            exact ⟨hf3.1, hf3.2.1, hf3.2.2.1, hf3.2.2.2.1, hf3.2.2.2.2⟩
          refine ⟨((cOff ++ cVal) ++ tail).length, s4, harch, hm4, ?_, ?_, hframe⟩
          · change s2.pc + 4#64 + 4#64 = _
            rw [hpc2, hpc1, List.length_append, List.length_append]
            have ht2 : tail.length = 2 := rfl
            rw [ht2, add_bitvec_four_mul s.pc cOff.length cVal.length]
            exact add_bitvec_four_step2 s.pc (cOff.length + cVal.length)
          · have hfq : readGpr s4 FUEL_REG = readGpr s FUEL_REG :=
              hpres03.1 FUEL_REG (Or.inr (by decide))
            simp [execBackEdges, hfq]
    | ifElse cond t f =>
      simp only [evalStmt] at heval
      simp only [compileStmt] at hc
      cases hC : compileExpr 0 cond with
      | none => simp [hC] at hc
      | some cC =>
        cases hT : compileStmt t with
        | none => simp [hC, hT] at hc
        | some cT =>
          cases hF : compileStmt f with
          | none => simp [hC, hT, hF] at hc
          | some cF =>
            simp only [hC, hT, hF] at hc
            split at hc
            · rename_i hbounds
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
              rcases hbounds with ⟨hskipT, hskipF⟩
              simp only [Option.some.injEq] at hc; rw [← hc] at hcode ⊢
              -- Split CodeMatches into the 5 pieces: cC, cbz, cT, b, cF
              have hcm := hcode
              rw [List.map_append, codeMatches_append, List.length_map] at hcm
              rcases hcm with ⟨hcm1234, hcmF⟩
              rw [List.map_append, codeMatches_append, List.length_map] at hcm1234
              rcases hcm1234 with ⟨hcm123, hcmB⟩
              rw [List.map_append, codeMatches_append, List.length_map] at hcm123
              rcases hcm123 with ⟨hcm12, hcmT⟩
              rw [List.map_append, codeMatches_append, List.length_map] at hcm12
              rcases hcm12 with ⟨hcmC, hcmCbz⟩
              -- Evaluate condition into x0
              rcases compileExpr_correct cfg st cond 0 cC s hC hm with ⟨s1, hseq1, hval1, hpc1, hpres1⟩
              have hm1 := stateMatches_of_preserves hm hpres1
              have harch1 : stepsArch cC.length s = some s1 := by
                rw [stepSeq_matches_stepsArch cC s (compileExpr_straightLine 0 cond cC hC) hm.trapped hm.bti hcmC]
                exact hseq1
              have hfuel1_eq : readGpr s1 FUEL_REG = readGpr s FUEL_REG :=
                hpres1.1 FUEL_REG (Or.inr (by decide))
              simp only [List.map_cons, List.map_nil, CodeMatches] at hcmCbz hcmB
              have hcbz_code : s1.code s1.pc = some (AArch64.encode (.cbz (tempReg 0) (BitVec.ofNat 19 (cT.length + 2)))) := by
                rw [hpres1.2.2.2.1, hpc1]; exact hcmCbz.1
              by_cases hcond : evalExpr cfg st cond != 0#64
              · -- True branch: cbz NOT taken, run cT, execute `b +(cF.length + 1)`
                simp only [hcond, ↓reduceIte] at heval
                simp only [execBackEdges, hcond, ↓reduceIte] at hfuel ⊢
                have hzero_f : (readGpr s1 (tempReg 0) == 0#64) = false := by
                  rw [hval1]; simp only [bne_iff_ne, ne_eq] at hcond; exact beq_false_of_ne hcond
                let s2 := { s1 with pc := s1.pc + 4#64 }
                have hcbz_step : stepArch s1 = some s2 := by
                  simp [stepArch, hm1.trapped, hcbz_code, decode_encode, execInst, hm1.bti, hzero_f, s2]
                have hpc2 : s2.pc = s.pc + BitVec.ofNat 64 (4 * (cC.length + 1)) := by
                  change s1.pc + 4#64 = _
                  rw [hpc1, show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) from rfl, add_bitvec_four_mul]
                have hcmT' : CodeMatches s2.code s2.pc (cT.map AArch64.encode) := by
                  change CodeMatches s1.code s2.pc _
                  rw [hpres1.2.2.2.1, hpc2]
                  simpa [List.length_append] using hcmT
                have hm2 : StateMatches cfg st s2 := ⟨hm1.locals, hm1.base, hm1.mask, hm1.mem, hm1.trapped, hm1.bti⟩
                have hfuel2_eq : readGpr s2 FUEL_REG = readGpr s FUEL_REG := hfuel1_eq
                have hfuel2 : (execBackEdges cfg k st t : Int) + 1 ≤ (readGpr s2 FUEL_REG).toInt := by
                  rw [hfuel2_eq]; exact hfuel
                rcases ih st t st' cT s2 heval hT hm2 hcmT' hfuel2 with
                  ⟨nT, s3, hrunT, hm3, hpc3, hfuel3, hframeT⟩
                have hpc3_eq : s3.pc = s.pc + BitVec.ofNat 64 (4 * ((cC ++ ([.cbz (tempReg 0) (BitVec.ofNat 19 (cT.length + 2))] : List AArch64.Inst)) ++ cT).length) := by
                  rw [hpc3, hpc2, add_bitvec_four_mul, List.length_append, List.length_append, List.length_singleton]
                have hb_code : s3.code s3.pc = some (AArch64.encode (.b (BitVec.ofNat 26 (cF.length + 1)))) := by
                  rw [hframeT.2.2.1, show s2.code = s.code from hpres1.2.2.2.1, hpc3_eq]
                  exact hcmB.1
                let s4 := { s3 with pc := s3.pc + branchOff26 (BitVec.ofNat 26 (cF.length + 1)) }
                have hb_step : stepArch s3 = some s4 := by
                  simp [stepArch, hm3.trapped, hb_code, decode_encode, execInst, hm3.bti, s4]
                refine ⟨cC.length + 1 + nT + 1, s4, ?_,
                  ⟨hm3.locals, hm3.base, hm3.mask, hm3.mem, hm3.trapped, hm3.bti⟩, ?_, ?_, ?_⟩
                · rw [stepsArch_add, stepsArch_add, stepsArch_add, harch1, Option.bind_some,
                      stepsArch_succ, hcbz_step, Option.bind_some, stepsArch_zero, Option.bind_some,
                      hrunT, Option.bind_some, stepsArch_succ, hb_step, Option.bind_some]; rfl
                · change s3.pc + branchOff26 (BitVec.ofNat 26 (cF.length + 1)) = _
                  rw [branchOff26_ofNat hskipF, hpc3_eq, add_bitvec_four_mul]
                  simp only [List.length_append, List.length_singleton]
                  congr 1; congr 1; omega
                · have hs4f : readGpr s4 FUEL_REG = readGpr s3 FUEL_REG := rfl
                  rw [hs4f, hfuel3, hfuel2_eq]
                · exact preservesStmtFrame_trans (preservesStmtFrame_of_temps hpres1) hframeT
              · -- False branch: cbz TAKEN, jump directly to cF
                rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)] at heval
                have hbe_eq : execBackEdges cfg (k + 1) st (.ifElse cond t f) = execBackEdges cfg k st f := by
                  simp only [execBackEdges]
                  exact ite_eq_right_iff.mpr (fun h => absurd h hcond)
                rw [hbe_eq] at hfuel ⊢
                have hzero_t : (readGpr s1 (tempReg 0) == 0#64) = true := by
                  rw [hval1]
                  have heq0 : evalExpr cfg st cond = 0#64 :=
                    Decidable.byContradiction fun hne => hcond (bne_iff_ne.mpr hne)
                  exact beq_iff_eq.mpr heq0
                let s2 := { s1 with pc := s1.pc + branchOff19 (BitVec.ofNat 19 (cT.length + 2)) }
                have hcbz_step : stepArch s1 = some s2 := by
                  simp [stepArch, hm1.trapped, hcbz_code, decode_encode, execInst, hm1.bti, hzero_t, s2]
                have hpc2 : s2.pc = s.pc + BitVec.ofNat 64 (4 * (((cC ++ ([.cbz (tempReg 0) (BitVec.ofNat 19 (cT.length + 2))] : List AArch64.Inst)) ++ cT) ++ ([.b (BitVec.ofNat 26 (cF.length + 1))] : List AArch64.Inst)).length) := by
                  change s1.pc + branchOff19 (BitVec.ofNat 19 (cT.length + 2)) = _
                  rw [branchOff19_ofNat hskipT, hpc1, add_bitvec_four_mul]
                  simp only [List.length_append, List.length_singleton]
                  congr 1; congr 1; omega
                have hcmF' : CodeMatches s2.code s2.pc (cF.map AArch64.encode) := by
                  change CodeMatches s1.code s2.pc _
                  rw [hpres1.2.2.2.1, hpc2]; exact hcmF
                have hm2 : StateMatches cfg st s2 := ⟨hm1.locals, hm1.base, hm1.mask, hm1.mem, hm1.trapped, hm1.bti⟩
                have hfuel2_eq : readGpr s2 FUEL_REG = readGpr s FUEL_REG := hfuel1_eq
                have hfuel2 : (execBackEdges cfg k st f : Int) + 1 ≤ (readGpr s2 FUEL_REG).toInt := by
                  rw [hfuel2_eq]; exact hfuel
                rcases ih st f st' cF s2 heval hF hm2 hcmF' hfuel2 with
                  ⟨nF, s3, hrunF, hm3, hpc3, hfuel3, hframeF⟩
                refine ⟨cC.length + 1 + nF, s3, ?_, hm3, ?_, ?_,
                  preservesStmtFrame_trans (preservesStmtFrame_of_temps hpres1) hframeF⟩
                · rw [stepsArch_add, stepsArch_add, harch1, Option.bind_some,
                      stepsArch_succ, hcbz_step, Option.bind_some, stepsArch_zero, Option.bind_some]
                  exact hrunF
                · rw [hpc3, hpc2, add_bitvec_four_mul]
                  simp only [List.length_append, List.length_singleton]
                · rw [hfuel3, hfuel2_eq]
            · cases hc
    | whileLoop cond body =>
      simp only [evalStmt] at heval
      have hc_orig := hc
      simp only [compileStmt] at hc
      cases hC : compileExpr 0 cond with
      | none => simp [hC] at hc
      | some cC =>
        cases hB : compileStmt body with
        | none => simp [hC, hB] at hc
        | some cB =>
          simp only [hC, hB] at hc
          split at hc
          · rename_i hbounds
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
            rcases hbounds with ⟨hexit, hback⟩
            simp only [Option.some.injEq] at hc
            let exitOff : Nat := cB.length + 5
            let backDist : Nat := cC.length + 1 + cB.length + 2
            let trailer : List AArch64.Inst :=
              [ .subsImm FUEL_REG FUEL_REG 1#12 false
              , .bCond .le 2#19
              , .b (0#26 - BitVec.ofNat 26 backDist)
              , .brk fuelTrapImm ]
            have hinsts : insts = ((cC ++ [.cbz (tempReg 0) (BitVec.ofNat 19 exitOff)]) ++ cB) ++ trailer := hc.symm
            have hcm_orig := hcode
            rw [hinsts] at hcode ⊢
            rw [List.map_append, codeMatches_append, List.length_map] at hcode
            rcases hcode with ⟨hcm123, hcmTr⟩
            rw [List.map_append, codeMatches_append, List.length_map] at hcm123
            rcases hcm123 with ⟨hcm12, hcmB⟩
            rw [List.map_append, codeMatches_append, List.length_map] at hcm12
            rcases hcm12 with ⟨hcmC, hcmCbz⟩
            rcases compileExpr_correct cfg st cond 0 cC s hC hm with ⟨s1, hseq1, hval1, hpc1, hpres1⟩
            have hm1 := stateMatches_of_preserves hm hpres1
            have harch1 : stepsArch cC.length s = some s1 := by
              rw [stepSeq_matches_stepsArch cC s (compileExpr_straightLine 0 cond cC hC) hm.trapped hm.bti hcmC]
              exact hseq1
            have hfuel1_eq : readGpr s1 FUEL_REG = readGpr s FUEL_REG :=
              hpres1.1 FUEL_REG (Or.inr (by decide))
            simp only [List.map_cons, List.map_nil, CodeMatches] at hcmCbz
            have hcbz_code : s1.code s1.pc = some (AArch64.encode (.cbz (tempReg 0) (BitVec.ofNat 19 exitOff))) := by
              rw [hpres1.2.2.2.1, hpc1]; exact hcmCbz.1
            by_cases hcond : evalExpr cfg st cond != 0#64
            · -- Loop condition TRUE: run body, fuel-check, jump back to header, recurse!
              simp only [hcond, ↓reduceIte] at heval
              cases hb : evalStmt cfg k st body with
              | none => rw [hb] at heval; cases heval
              | some st1 =>
                rw [hb] at heval
                simp only [execBackEdges, hcond, ↓reduceIte, hb] at hfuel ⊢
                have hzero_f : (readGpr s1 (tempReg 0) == 0#64) = false := by
                  rw [hval1]; simp only [bne_iff_ne, ne_eq] at hcond; exact beq_false_of_ne hcond
                let s2 := { s1 with pc := s1.pc + 4#64 }
                have hcbz_step : stepArch s1 = some s2 := by
                  simp [stepArch, hm1.trapped, hcbz_code, decode_encode, execInst, hm1.bti, hzero_f, s2]
                have hpc2 : s2.pc = s.pc + BitVec.ofNat 64 (4 * (cC.length + 1)) := by
                  change s1.pc + 4#64 = _
                  rw [hpc1, show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) from rfl, add_bitvec_four_mul]
                have hcmB' : CodeMatches s2.code s2.pc (cB.map AArch64.encode) := by
                  change CodeMatches s1.code s2.pc _
                  rw [hpres1.2.2.2.1, hpc2]
                  simpa [List.length_append] using hcmB
                have hm2 : StateMatches cfg st s2 := ⟨hm1.locals, hm1.base, hm1.mask, hm1.mem, hm1.trapped, hm1.bti⟩
                have hfuel_b : (execBackEdges cfg k st body : Int) + 1 ≤ (readGpr s2 FUEL_REG).toInt := by
                  have : readGpr s2 FUEL_REG = readGpr s FUEL_REG := hfuel1_eq
                  rw [this]; omega
                rcases ih st body st1 cB s2 hb hB hm2 hcmB' hfuel_b with
                  ⟨nB, s3, hrunB, hm3, hpc3, hfuel3, hframeB⟩
                -- Now execute the 3-instruction back-edge trailer: SUBS x27, #1; B.le +2; B -backDist
                have hpc3_eq : s3.pc = s.pc + BitVec.ofNat 64 (4 * ((cC ++ ([.cbz (tempReg 0) (BitVec.ofNat 19 exitOff)] : List AArch64.Inst)) ++ cB).length) := by
                  rw [hpc3, hpc2, add_bitvec_four_mul, List.length_append, List.length_append, List.length_singleton]
                simp only [trailer, List.map_cons, List.map_nil, CodeMatches] at hcmTr
                rcases hcmTr with ⟨htr0, htr1, htr2, _, _⟩
                have hsubs_code : s3.code s3.pc = some (AArch64.encode (.subsImm FUEL_REG FUEL_REG 1#12 false)) := by
                  rw [hframeB.2.2.1, show s2.code = s.code from hpres1.2.2.2.1, hpc3_eq]; exact htr0
                have hfuel2_eq : readGpr s2 FUEL_REG = readGpr s FUEL_REG := hfuel1_eq
                have hfuel3' : (readGpr s3 FUEL_REG).toInt =
                    (readGpr s FUEL_REG).toInt - (execBackEdges cfg k st body : Int) := by
                  rw [hfuel3, hfuel2_eq]
                have hfuel3_ge2 : 2 ≤ (readGpr s3 FUEL_REG).toInt := by omega
                have hfr_ne : FUEL_REG ≠ SP_REG := by decide
                have hfr_sp : readGprSp s3 FUEL_REG = readGpr s3 FUEL_REG := by
                  simp [readGprSp, readGpr, hfr_ne, show FUEL_REG ≠ XZR from hfr_ne]
                have himm1 : aluImm64 1#12 false = 1#64 := rfl
                let subRes := addWithCarry (readGpr s3 FUEL_REG) (~~~1#64) true
                let s4 := { writeGpr s3 FUEL_REG subRes.1 with pc := s3.pc + 4#64, nzcv := subRes.2 }
                have hsubs_step : stepArch s3 = some s4 := by
                  simp only [stepArch, hm3.trapped, hsubs_code, decode_encode, execInst, hm3.bti,
                             Bool.false_eq_true, ↓reduceIte, hfr_sp, himm1]
                  rfl
                have hble_not_taken : Cond.eval .le subRes.2 = false := by
                  cases hcv : Cond.eval .le subRes.2 with
                  | false => rfl
                  | true =>
                    have hle := (cmp_le_signed_iff_le (readGpr s3 FUEL_REG) 1#64).mp hcv
                    have h1i : (1#64 : BitVec 64).toInt = 1 := rfl
                    omega
                have hfr_xzr : (FUEL_REG == XZR) = false := by decide
                have hble_code : s4.code s4.pc = some (AArch64.encode (.bCond .le 2#19)) := by
                  have h4c : s4.code = s.code := by
                    show (writeGpr s3 FUEL_REG subRes.1).code = s.code
                    simp [writeGpr, hfr_xzr, hframeB.2.2.1, show s2.code = s.code from hpres1.2.2.2.1]
                  rw [h4c]; change s.code (s3.pc + 4#64) = _; rw [hpc3_eq]; exact htr1
                have h4_trap : s4.trapped = none := by
                  show (writeGpr s3 FUEL_REG subRes.1).trapped = none
                  simp [writeGpr, hfr_xzr, hm3.trapped]
                have h4_bti : s4.btiActive = false := by
                  show (writeGpr s3 FUEL_REG subRes.1).btiActive = false
                  simp [writeGpr, hfr_xzr, hm3.bti]
                let s5 := { s4 with pc := s4.pc + 4#64 }
                have hble_step : stepArch s4 = some s5 := by
                  have h4nz : s4.nzcv = subRes.2 := rfl
                  simp [stepArch, h4_trap, hble_code, decode_encode, execInst, h4_bti, h4nz, hble_not_taken, s5]
                have hb_code : s5.code s5.pc = some (AArch64.encode (.b (0#26 - BitVec.ofNat 26 backDist))) := by
                  have h5c : s5.code = s.code := by
                    show (writeGpr s3 FUEL_REG subRes.1).code = s.code
                    simp [writeGpr, hfr_xzr, hframeB.2.2.1, show s2.code = s.code from hpres1.2.2.2.1]
                  rw [h5c]; change s.code (s3.pc + 4#64 + 4#64) = _; rw [hpc3_eq]; exact htr2
                let s6 := { s5 with pc := s5.pc + branchOff26 (0#26 - BitVec.ofNat 26 backDist) }
                have hb_step : stepArch s5 = some s6 := by
                  unfold stepArch
                  rw [show s5.trapped = none from h4_trap]
                  dsimp only
                  rw [hb_code]
                  dsimp only
                  rw [BlazeAarch64.decode_encInst]
                  dsimp only
                  unfold execInst
                  rw [ite_eq_right_iff.mpr (fun h => by rw [show s5.btiActive = false from h4_bti] at h; cases h)]
                have hpc6 : s6.pc = s.pc := by
                  change s3.pc + 4#64 + 4#64 + branchOff26 (0#26 - BitVec.ofNat 26 backDist) = s.pc
                  rw [branchOff26_neg hback, hpc3_eq, add_bitvec_four_step2]
                  have hlen_back : ((cC ++ ([.cbz (tempReg 0) (BitVec.ofNat 19 exitOff)] : List AArch64.Inst)) ++ cB).length + 2 = backDist := by
                    simp only [List.length_append, List.length_singleton, backDist]
                  have hcancel : ∀ (a b : BitVec 64), a + b + (0#64 - b) = a := by
                    intro a b
                    rw [BitVec.add_assoc, BitVec.add_comm b (0#64 - b), BitVec.sub_add_cancel, BitVec.add_zero]
                  rw [hlen_back]
                  exact hcancel s.pc (BitVec.ofNat 64 (4 * backDist))
                -- Show StateMatches and fuel decrement for s6, then invoke IH for next iteration!
                have hframe36 : PreservesStmtFrame s3 s6 := by
                  refine ⟨fun r _ hnf => ?_, ?_, ?_, ?_, ?_⟩
                  · change readGpr (writeGpr s3 FUEL_REG subRes.1) r = readGpr s3 r
                    exact readGpr_writeGpr_other s3 FUEL_REG r _ hnf
                  · simp [s6, s5, s4, writeGpr, hfr_xzr]
                  · simp [s6, s5, s4, writeGpr, hfr_xzr]
                  · simp [s6, s5, s4, writeGpr, hfr_xzr]
                  · simp [s6, s5, s4, writeGpr, hfr_xzr]
                have hm6 : StateMatches cfg st1 s6 := by
                  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
                  · intro id hid
                    have hne : localReg id ≠ FUEL_REG := (localReg_ne_high hid (by decide)).symm
                    change readGpr (writeGpr s3 FUEL_REG subRes.1) (localReg id) = _
                    rw [readGpr_writeGpr_other s3 FUEL_REG (localReg id) _ hne]
                    exact hm3.locals id hid
                  · rw [hframe36.1 SLICE_BASE_REG (by decide) (by decide)]; exact hm3.base
                  · rw [hframe36.1 SLICE_MASK_REG (by decide) (by decide)]; exact hm3.mask
                  · simp [s6, s5, s4, writeGpr, hfr_xzr, hm3.mem]
                  · exact h4_trap
                  · exact h4_bti
                have hfuel6_val : (readGpr s6 FUEL_REG).toInt = (readGpr s3 FUEL_REG).toInt - 1 := by
                  change (readGpr (writeGpr s3 FUEL_REG subRes.1) FUEL_REG).toInt = _
                  rw [readGpr_writeGpr_same s3 FUEL_REG _ (show FUEL_REG ≠ XZR from hfr_ne)]
                  have hsubv : subRes.1 = readGpr s3 FUEL_REG - 1#64 := addWithCarry_sub_val _ _
                  rw [hsubv]
                  exact fuel_subs_one_toInt (readGpr s3 FUEL_REG) hfuel3_ge2
                have hfuel6_ge : (execBackEdges cfg k st1 (.whileLoop cond body) : Int) + 1 ≤ (readGpr s6 FUEL_REG).toInt := by
                  omega
                have hcm_rec : CodeMatches s6.code s6.pc (insts.map AArch64.encode) := by
                  rw [hframe36.2.2.1, hframeB.2.2.1, show s2.code = s.code from hpres1.2.2.2.1, hpc6]
                  exact hcm_orig
                rcases ih st1 (.whileLoop cond body) st' insts s6 heval hc_orig hm6 hcm_rec hfuel6_ge with
                  ⟨nRest, sEnd, hrunRest, hmEnd, hpcEnd, hfuelEnd, hframeRest⟩
                refine ⟨cC.length + 1 + nB + 3 + nRest, sEnd, ?_, hmEnd, ?_, ?_, ?_⟩
                · rw [stepsArch_add, stepsArch_add, stepsArch_add, stepsArch_add,
                      harch1, Option.bind_some,
                      stepsArch_succ, hcbz_step, Option.bind_some, stepsArch_zero, Option.bind_some,
                      hrunB, Option.bind_some,
                      stepsArch_succ, hsubs_step, Option.bind_some,
                      stepsArch_succ, hble_step, Option.bind_some,
                      stepsArch_succ, hb_step, Option.bind_some, stepsArch_zero, Option.bind_some]
                  exact hrunRest
                · rw [hpcEnd, hpc6, hinsts]
                · omega
                · exact preservesStmtFrame_trans
                    (preservesStmtFrame_trans
                      (preservesStmtFrame_trans (preservesStmtFrame_of_temps hpres1) hframeB)
                      hframe36)
                    hframeRest
            · -- Loop condition FALSE: cbz TAKEN, jump directly to loop_exit!
              rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)] at heval
              simp only [Option.some.injEq] at heval
              have hbe_eq : execBackEdges cfg (k + 1) st (.whileLoop cond body) = 0 := by
                simp only [execBackEdges]
                exact ite_eq_right_iff.mpr (fun h => absurd h hcond)
              rw [hbe_eq] at hfuel ⊢
              have hzero_t : (readGpr s1 (tempReg 0) == 0#64) = true := by
                rw [hval1]
                have heq0 : evalExpr cfg st cond = 0#64 :=
                  Decidable.byContradiction fun hne => hcond (bne_iff_ne.mpr hne)
                exact beq_iff_eq.mpr heq0
              let s2 := { s1 with pc := s1.pc + branchOff19 (BitVec.ofNat 19 exitOff) }
              have hcbz_step : stepArch s1 = some s2 := by
                simp [stepArch, hm1.trapped, hcbz_code, decode_encode, execInst, hm1.bti, hzero_t, s2]
              refine ⟨cC.length + 1, s2, ?_, ?_, ?_, ?_, preservesStmtFrame_of_temps hpres1⟩
              · rw [stepsArch_add, harch1, Option.bind_some, stepsArch_succ, hcbz_step, Option.bind_some]; rfl
              · rw [← heval]; exact ⟨hm1.locals, hm1.base, hm1.mask, hm1.mem, hm1.trapped, hm1.bti⟩
              · change s1.pc + branchOff19 (BitVec.ofNat 19 exitOff) = _
                rw [branchOff19_ofNat hexit, hpc1, add_bitvec_four_mul]
                simp only [List.length_append, trailer, List.length_cons, List.length_nil]
                congr 1; congr 1; omega
              · have hs2f : readGpr s2 FUEL_REG = readGpr s FUEL_REG := hfuel1_eq
                rw [hs2f]
                exact (Int.sub_zero _).symm
          · cases hc

/-! ### Section 5: End-to-End Raw 32-Bit Word Preservation (`compileToWords_preserves_semantics`) -/

private theorem compileLocalInit_straightLine (numParams : Nat) :
    ∀ i ∈ compileLocalInit numParams, isStraightLine i = true := by
  intro i hi
  simp only [compileLocalInit, List.mem_map, List.mem_range] at hi
  rcases hi with ⟨id, _, rfl⟩
  split <;> rfl

private theorem stepSeq_compileLocalInit (numParams : Nat) (hnp : numParams ≤ numArgRegs)
    (args : List (BitVec 64)) (s : AArch64.State)
    (hargs : ∀ i, i < numParams → readGpr s (argReg i) = args.getD i 0#64)
    (hargsLen : args.length ≤ numParams)
    (hbti : s.btiActive = false) :
    ∃ s', stepSeq s (compileLocalInit numParams) = some s' ∧
      (∀ id, id < numLocalRegs → readGpr s' (localReg id) = initialEnv args id) ∧
      (∀ r : Reg, numTempRegs + numLocalRegs ≤ r.toNat → readGpr s' r = readGpr s r) ∧
      s'.pc = s.pc + BitVec.ofNat 64 (4 * (compileLocalInit numParams).length) ∧
      s'.sp = s.sp ∧ s'.mem = s.mem ∧ s'.code = s.code ∧ s'.trapped = s.trapped ∧ s'.btiActive = false := by
  suffices h : ∀ (n : Nat), n ≤ numLocalRegs →
      ∃ s', stepSeq s ((List.range n).map fun id =>
          if id < numParams then Inst.movReg (localReg id) (argReg id)
          else .movz (localReg id) 0#16 0#2) = some s' ∧
        (∀ id, id < n → readGpr s' (localReg id) = initialEnv args id) ∧
        (∀ i, i < numParams → readGpr s' (argReg i) = readGpr s (argReg i)) ∧
        (∀ r : Reg, numTempRegs + numLocalRegs ≤ r.toNat → readGpr s' r = readGpr s r) ∧
        s'.pc = s.pc + BitVec.ofNat 64 (4 * n) ∧
        s'.sp = s.sp ∧ s'.mem = s.mem ∧ s'.code = s.code ∧ s'.trapped = s.trapped ∧ s'.btiActive = false by
    rcases h numLocalRegs (Nat.le_refl _) with ⟨s', hseq, hloc, _, hhi, hpc, hsp, hmem, hcode, htrap, hbti'⟩
    refine ⟨s', hseq, hloc, hhi, ?_, hsp, hmem, hcode, htrap, hbti'⟩
    simpa [compileLocalInit, List.length_map, List.length_range] using hpc
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨s, rfl, fun _ h => by omega, fun _ _ => rfl, fun _ _ => rfl, by simp, rfl, rfl, rfl, rfl, hbti⟩
  | succ m ihm =>
    intro hmle
    rcases ihm (by omega) with ⟨s1, hseq1, hloc1, harg1, hhi1, hpc1, hsp1, hmem1, hcode1, htrap1, hbti1⟩
    rw [List.range_succ, List.map_append, List.map_singleton]
    have hmlt : m < numLocalRegs := by omega
    have hne_xzr : localReg m ≠ XZR := localReg_ne_xzr hmlt
    by_cases hmp : m < numParams
    · let s2 := { writeGpr s1 (localReg m) (readGpr s1 (argReg m)) with pc := s1.pc + 4#64 }
      refine ⟨s2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [stepSeq_append, hseq1, Option.bind_some, stepSeq_cons, ite_eq_left_iff.mpr (fun h => absurd hmp h),
            step_movReg s1 (localReg m) (argReg m) hbti1]; rfl
      · intro id hid
        by_cases heq : id = m
        · subst heq
          change readGpr (writeGpr s1 (localReg id) (readGpr s1 (argReg id))) (localReg id) = _
          rw [readGpr_writeGpr_same s1 (localReg id) _ hne_xzr, harg1 id hmp, hargs id hmp]
          rfl
        · change readGpr (writeGpr s1 (localReg m) _) (localReg id) = _
          rw [readGpr_writeGpr_other s1 (localReg m) (localReg id) _
              (localReg_ne_localReg (by omega) hmlt heq)]
          exact hloc1 id (by omega)
      · intro i hi
        have hne : argReg i ≠ localReg m := by
          have hi8 : i < 8 := by unfold numArgRegs at hnp; omega
          have hm9 : m < 9 := hmlt
          intro h; have := congrArg BitVec.toNat h
          rw [argReg_toNat hi8, localReg_toNat hmlt] at this; omega
        change readGpr (writeGpr s1 (localReg m) _) (argReg i) = _
        rw [readGpr_writeGpr_other s1 (localReg m) (argReg i) _ hne, harg1 i hi]
      · intro r hr
        have hne : r ≠ localReg m := by
          intro h; have := congrArg BitVec.toNat h
          rw [localReg_toNat hmlt] at this
          simp only [numTempRegs, numLocalRegs] at hr hmlt; omega
        change readGpr (writeGpr s1 (localReg m) _) r = _
        rw [readGpr_writeGpr_other s1 (localReg m) r _ hne, hhi1 r hr]
      · change s1.pc + 4#64 = _
        rw [hpc1, show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) from rfl, add_bitvec_four_mul]
      · simp [s2, writeGpr, hne_xzr, hsp1]
      · simp [s2, writeGpr, hne_xzr, hmem1]
      · simp [s2, writeGpr, hne_xzr, hcode1]
      · simp [s2, writeGpr, hne_xzr, htrap1]
      · simp [s2, writeGpr, hne_xzr, hbti1]
    · let s2 := { writeGpr s1 (localReg m) 0#64 with pc := s1.pc + 4#64 }
      refine ⟨s2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [stepSeq_append, hseq1, Option.bind_some, stepSeq_cons, ite_eq_right_iff.mpr (fun h => absurd h hmp),
            step_movz s1 (localReg m) 0#16 0#2 hbti1]
        have h0v : (0#16 : BitVec 16).zeroExtend 64 <<< ((0#2 : BitVec 2).toNat * 16) = 0#64 := rfl
        rw [h0v]; rfl
      · intro id hid
        by_cases heq : id = m
        · subst heq
          change readGpr (writeGpr s1 (localReg id) 0#64) (localReg id) = initialEnv args id
          rw [readGpr_writeGpr_same s1 (localReg id) 0#64 hne_xzr]
          simp only [initialEnv, List.getD_eq_getElem?_getD]
          have hnone : args[id]? = none := List.getElem?_eq_none (by omega)
          rw [hnone]; rfl
        · change readGpr (writeGpr s1 (localReg m) 0#64) (localReg id) = _
          rw [readGpr_writeGpr_other s1 (localReg m) (localReg id) 0#64
              (localReg_ne_localReg (by omega) hmlt heq)]
          exact hloc1 id (by omega)
      · intro i hi
        have hne : argReg i ≠ localReg m := by
          have hi8 : i < 8 := by unfold numArgRegs at hnp; omega
          have hm9 : m < 9 := hmlt
          intro h; have := congrArg BitVec.toNat h
          rw [argReg_toNat hi8, localReg_toNat hmlt] at this; omega
        change readGpr (writeGpr s1 (localReg m) 0#64) (argReg i) = _
        rw [readGpr_writeGpr_other s1 (localReg m) (argReg i) 0#64 hne, harg1 i hi]
      · intro r hr
        have hne : r ≠ localReg m := by
          intro h; have := congrArg BitVec.toNat h
          rw [localReg_toNat hmlt] at this
          simp only [numTempRegs, numLocalRegs] at hr hmlt; omega
        change readGpr (writeGpr s1 (localReg m) 0#64) r = _
        rw [readGpr_writeGpr_other s1 (localReg m) r 0#64 hne, hhi1 r hr]
      · change s1.pc + 4#64 = _
        rw [hpc1, show (4#64 : BitVec 64) = BitVec.ofNat 64 (4 * 1) from rfl, add_bitvec_four_mul]
      · simp [s2, writeGpr, hne_xzr, hsp1]
      · simp [s2, writeGpr, hne_xzr, hmem1]
      · simp [s2, writeGpr, hne_xzr, hcode1]
      · simp [s2, writeGpr, hne_xzr, htrap1]
      · simp [s2, writeGpr, hne_xzr, hbti1]

/--
**Master Theorem 3 (`compileToWords_preserves_semantics`)**:
End-to-end compiler correctness down to **raw 32-bit Armv8-A machine words** executing under
`BlazeAarch64.stepsArch`:
If `compileToWords p = some words` and `evalProg cfg fuel mem0 args p = some (retVal, memEnd)`,
then starting from ANY AArch64 machine state `s0` with `words` loaded at `s0.pc`, arguments
`args` in AAPCS64 `x0..`, slice config in `x26`/`x25`, memory `mem0`, and sufficient loop fuel
in `x27`, architectural execution `BlazeAarch64.stepsArch steps s0 = some sEnd` returns to
`readGpr s0 LR_REG` with:
- `readGpr sEnd (0#5) = retVal` (exact 64-bit return value in `X0`),
- `sEnd.mem = memEnd` (bit-for-bit identical byte memory), and
- all callee-saved & pinned SFI ABI registers (`x19..x26, x28..x30`) and `SP` preserved!
-/
theorem compileToWords_preserves_semantics
    (cfg : SliceConfig) (fuel : Nat) (mem0 : BlazeAarch64.Mem)
    (args : List (BitVec 64)) (p : Program) (words : List (BitVec 32))
    (retVal : BitVec 64) (memEnd : BlazeAarch64.Mem)
    (hc : compileToWords p = some words)
    (heval : evalProg cfg fuel mem0 args p = some (retVal, memEnd))
    (hargsLen : args.length ≤ p.entry.numParams)
    (s0 : AArch64.State)
    (hcode0 : CodeMatches s0.code s0.pc words)
    (hargs0 : ∀ i, i < p.entry.numParams → readGpr s0 (argReg i) = args.getD i 0#64)
    (hbase0 : readGpr s0 SLICE_BASE_REG = cfg.base)
    (hmask0 : readGpr s0 SLICE_MASK_REG = cfg.mask)
    (hmem0 : s0.mem = mem0)
    (htrap0 : s0.trapped = none)
    (hfuel0 : (execBackEdges cfg fuel ⟨initialEnv args, mem0⟩ p.entry.body : Int) + 1 ≤
              (readGpr s0 FUEL_REG).toInt) :
    ∃ steps sEnd,
      BlazeAarch64.stepsArch steps s0 = some sEnd ∧
      readGpr sEnd (0#5) = retVal ∧
      sEnd.mem = memEnd ∧
      sEnd.pc = readGpr s0 LR_REG ∧
      sEnd.sp = s0.sp ∧
      (∀ r : Reg, numTempRegs + numLocalRegs ≤ r.toNat → r ≠ FUEL_REG →
        readGpr sEnd r = readGpr s0 r) := by
  simp only [compileToWords, Option.map_eq_some_iff] at hc
  rcases hc with ⟨insts, hprog, rfl⟩
  simp only [compileProg] at hprog
  split at hprog
  · rename_i hparams
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hparams
    cases hBody : compileStmt p.entry.body with
    | none => simp [hBody] at hprog
    | some cBody =>
      cases hRet : compileExpr 0 p.entry.retExpr with
      | none => simp [hBody, hRet] at hprog
      | some cRet =>
        simp only [hBody, hRet] at hprog
        split at hprog
        · simp only [Option.some.injEq] at hprog
          rw [← hprog] at hcode0
          -- Unpack evalProg
          simp only [evalProg, evalFunc] at heval
          cases hst : evalStmt cfg fuel ⟨initialEnv args, mem0⟩ p.entry.body with
          | none => rw [hst] at heval; cases heval
          | some st1 =>
            rw [hst] at heval
            simp only [Option.some.injEq, Prod.mk.injEq] at heval
            rcases heval with ⟨rfl, rfl⟩
            -- Split CodeMatches into: [.btiC, .msrSsbs false], init, cBody, cRet, [.ret LR_REG]
            rw [List.map_append, codeMatches_append, List.length_map] at hcode0
            rcases hcode0 with ⟨hcm1234, hcmRetInst⟩
            rw [List.map_append, codeMatches_append, List.length_map] at hcm1234
            rcases hcm1234 with ⟨hcm123, hcmRet⟩
            rw [List.map_append, codeMatches_append, List.length_map] at hcm123
            rcases hcm123 with ⟨hcm12, hcmBody⟩
            rw [List.map_append, codeMatches_append, List.length_map] at hcm12
            rcases hcm12 with ⟨hcmEntry, hcmInit⟩
            -- Step 1: BTI c (clears btiActive whether true or false!) + MSR SSBS, #0
            simp only [List.map_cons, List.map_nil, CodeMatches] at hcmEntry
            rcases hcmEntry with ⟨hbti_w, hssbs_w, _⟩
            let s1 := { s0 with pc := s0.pc + 4#64, btiActive := false }
            have hstep1 : stepArch s0 = some s1 := by
              cases hb : s0.btiActive <;>
                simp [stepArch, htrap0, hbti_w, decode_encode, execInst, hb, s1]
            let s2 := { s1 with pc := s1.pc + 4#64, ssbs := false }
            have hstep2 : stepArch s1 = some s2 := by
              simp [stepArch, htrap0, hssbs_w, decode_encode, execInst, s1, s2]
            have hpc2 : s2.pc = s0.pc + BitVec.ofNat 64 (4 * 2) := by
              change s0.pc + 4#64 + 4#64 = _
              rw [BitVec.add_assoc]; rfl
            -- Step 2: compileLocalInit
            rcases stepSeq_compileLocalInit p.entry.numParams hparams.1 args s2 hargs0 hargsLen rfl with
              ⟨s3, hseq3, hloc3, hhi3, hpc3, hsp3, hmem3, hcode3, htrap3, hbti3⟩
            have hcmInit' : CodeMatches s2.code s2.pc ((compileLocalInit p.entry.numParams).map AArch64.encode) := by
              change CodeMatches s0.code s2.pc _
              rw [hpc2]; exact hcmInit
            have harch3 : stepsArch (compileLocalInit p.entry.numParams).length s2 = some s3 := by
              rw [stepSeq_matches_stepsArch _ s2 (compileLocalInit_straightLine _) htrap0 rfl hcmInit']
              exact hseq3
            let entryInsts : List AArch64.Inst := [.btiC, .msrSsbs false]
            have hpc3_eq : s3.pc = s0.pc + BitVec.ofNat 64 (4 * (entryInsts ++ compileLocalInit p.entry.numParams).length) := by
              rw [hpc3, hpc2, add_bitvec_four_mul]
              simp only [entryInsts, List.length_append, List.length_cons, List.length_nil]
            -- Step 3: compileStmt body
            have hm3 : StateMatches cfg ⟨initialEnv args, mem0⟩ s3 :=
              ⟨hloc3,
               (hhi3 SLICE_BASE_REG (by decide)).trans hbase0,
               (hhi3 SLICE_MASK_REG (by decide)).trans hmask0,
               hmem3.trans hmem0,
               htrap3.trans htrap0,
               hbti3⟩
            have hcmBody' : CodeMatches s3.code s3.pc (cBody.map AArch64.encode) := by
              rw [hcode3, hpc3_eq]; exact hcmBody
            have hfuel3 : (execBackEdges cfg fuel ⟨initialEnv args, mem0⟩ p.entry.body : Int) + 1 ≤
                (readGpr s3 FUEL_REG).toInt := by
              rw [hhi3 FUEL_REG (by decide)]; exact hfuel0
            rcases compileStmt_correct cfg fuel ⟨initialEnv args, mem0⟩ p.entry.body st1 cBody s3
              hst hBody hm3 hcmBody' hfuel3 with
              ⟨nBody, s4, hrunBody, hm4, hpc4, _, hframe4⟩
            have hpc4_eq : s4.pc = s0.pc + BitVec.ofNat 64 (4 * ((entryInsts ++ compileLocalInit p.entry.numParams) ++ cBody).length) := by
              rw [hpc4, hpc3_eq, add_bitvec_four_mul]
              simp only [List.length_append]
            -- Step 4: compileExpr 0 retExpr
            rcases compileExpr_correct cfg st1 p.entry.retExpr 0 cRet s4 hRet hm4 with
              ⟨s5, hseq5, hval5, hpc5, hpres5⟩
            have hcmRet' : CodeMatches s4.code s4.pc (cRet.map AArch64.encode) := by
              rw [hframe4.2.2.1, hcode3, hpc4_eq]; exact hcmRet
            have harch5 : stepsArch cRet.length s4 = some s5 := by
              rw [stepSeq_matches_stepsArch cRet s4 (compileExpr_straightLine 0 p.entry.retExpr cRet hRet) hm4.trapped hm4.bti hcmRet']
              exact hseq5
            have hpc5_eq : s5.pc = s0.pc + BitVec.ofNat 64 (4 * (((entryInsts ++ compileLocalInit p.entry.numParams) ++ cBody) ++ cRet).length) := by
              rw [hpc5, hpc4_eq, add_bitvec_four_mul]
              simp only [List.length_append]
            -- Step 5: RET LR_REG
            simp only [List.map_cons, List.map_nil, CodeMatches] at hcmRetInst
            have hret_code : s5.code s5.pc = some (AArch64.encode (.ret LR_REG)) := by
              rw [hpres5.2.2.2.1, hframe4.2.2.1, hcode3, hpc5_eq]; exact hcmRetInst.1
            have hm5 := stateMatches_of_preserves hm4 hpres5
            let s6 := { s5 with pc := readGpr s5 LR_REG }
            have hstep6 : stepArch s5 = some s6 := by
              simp [stepArch, hm5.trapped, hret_code, decode_encode, execInst, hm5.bti, s6]
            have hframe05 : ∀ r : Reg, numTempRegs + numLocalRegs ≤ r.toNat → r ≠ FUEL_REG →
                readGpr s5 r = readGpr s0 r := by
              intro r hr hnf
              have h54 := hpres5.1 r (Or.inr (by simp only [numTempRegs, numLocalRegs] at hr ⊢; omega))
              have h43 := hframe4.1 r hr hnf
              have h30 := hhi3 r hr
              exact h54.trans (h43.trans h30)
            refine ⟨2 + (compileLocalInit p.entry.numParams).length + nBody + cRet.length + 1, s6,
              ?_, hval5, hm5.mem, ?_, ?_, hframe05⟩
            · rw [stepsArch_add, stepsArch_add, stepsArch_add, stepsArch_add,
                  stepsArch_succ, hstep1, Option.bind_some,
                  stepsArch_succ, hstep2, Option.bind_some, stepsArch_zero, Option.bind_some,
                  harch3, Option.bind_some, hrunBody, Option.bind_some,
                  harch5, Option.bind_some, stepsArch_succ, hstep6, Option.bind_some]; rfl
            · exact hframe05 LR_REG (by decide) (by decide)
            · exact hpres5.2.1.trans (hframe4.2.1.trans hsp3)
        · cases hprog
  · cases hprog

/-! ### Section 6: Universal SFI Binary Safety (`compileToWords_sfi_safe`) -/

private theorem extract_of_mask_eq (w mask bits : BitVec 32)
    (h : (w &&& mask) = bits) (start len : Nat)
    (hmask : mask.extractLsb' start len = BitVec.allOnes len) :
    w.extractLsb' start len = bits.extractLsb' start len := by
  ext i hi
  have h1 := congrArg (fun bv : BitVec 32 => bv.getLsbD (start + i)) h
  have h2 := congrArg (fun bv : BitVec len => bv.getLsbD i) hmask
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
             BitVec.getLsbD_allOnes] at h2
  simp only [BitVec.getLsbD_and, h2, Bool.and_true] at h1
  simp only [BitVec.getElem_extractLsb']
  exact h1

/-- Any `SVC` raw 32-bit word fails `BlazeAarch64.decode` (`decode w = none`). -/
theorem decode_eq_none_of_isSvcWord (w : BitVec 32) (h : isSvcWord w = true) :
    decode w = none := by
  simp only [isSvcWord, beq_iff_eq] at h
  have h21 : w.extractLsb' 21 11 = 0b11010100000#11 :=
    extract_of_mask_eq w SVC_MASK SVC_BITS h 21 11 (by decide)
  have h22 : w.extractLsb' 22 10 = 0b1101010000#10 :=
    extract_of_mask_eq w SVC_MASK SVC_BITS h 22 10 (by decide)
  have h23 : w.extractLsb' 23 9 = 0b110101000#9 :=
    extract_of_mask_eq w SVC_MASK SVC_BITS h 23 9 (by decide)
  have h24 : w.extractLsb' 24 8 = 0b11010100#8 :=
    extract_of_mask_eq w SVC_MASK SVC_BITS h 24 8 (by decide)
  have h26 : w.extractLsb' 26 6 = 0b110101#6 :=
    extract_of_mask_eq w SVC_MASK SVC_BITS h 26 6 (by decide)
  have h0 : w.extractLsb' 0 5 = 0b00001#5 :=
    extract_of_mask_eq w SVC_MASK SVC_BITS h 0 5 (by decide)
  have hne : ∀ (c : BitVec 32), c.extractLsb' 21 11 ≠ 0b11010100000#11 → (w == c) = false := by
    intro c hc; apply beq_false_of_ne; intro heq; subst heq; exact hc h21
  simp [decode, h21, h22, h23, h24, h26, h0,
        hne 0xD503201F#32 (by decide), hne 0xD503229F#32 (by decide),
        hne 0xD50330FF#32 (by decide), hne 0xD503245F#32 (by decide),
        hne 0xD503403F#32 (by decide), hne 0xD503413F#32 (by decide)]

/-- Any `MRS` raw 32-bit word fails `BlazeAarch64.decode` (`decode w = none`). -/
theorem decode_eq_none_of_isMrsWord (w : BitVec 32) (h : isMrsWord w = true) :
    decode w = none := by
  simp only [isMrsWord, beq_iff_eq] at h
  have h20 : w.extractLsb' 20 12 = 0xD53#12 :=
    extract_of_mask_eq w MRS_MASK MRS_BITS h 20 12 (by decide)
  have h21 : w.extractLsb' 21 11 = 0b11010101001#11 :=
    extract_of_mask_eq w MRS_MASK MRS_BITS h 21 11 (by decide)
  have h22 : w.extractLsb' 22 10 = 0b1101010100#10 :=
    extract_of_mask_eq w MRS_MASK MRS_BITS h 22 10 (by decide)
  have h23 : w.extractLsb' 23 9 = 0b110101010#9 :=
    extract_of_mask_eq w MRS_MASK MRS_BITS h 23 9 (by decide)
  have h24 : w.extractLsb' 24 8 = 0b11010101#8 :=
    extract_of_mask_eq w MRS_MASK MRS_BITS h 24 8 (by decide)
  have h26 : w.extractLsb' 26 6 = 0b110101#6 :=
    extract_of_mask_eq w MRS_MASK MRS_BITS h 26 6 (by decide)
  have hne : ∀ (c : BitVec 32), c.extractLsb' 20 12 ≠ 0xD53#12 → (w == c) = false := by
    intro c hc; apply beq_false_of_ne; intro heq; subst heq; exact hc h20
  have h10 : w.extractLsb' 10 22 ≠ 0b1101011000011111000000#22 ∧
             w.extractLsb' 10 22 ≠ 0b1101011000111111000000#22 ∧
             w.extractLsb' 10 22 ≠ 0b1101011001011111000000#22 := by
    refine ⟨?_, ?_, ?_⟩ <;> (
      intro heq
      have hsub := congrArg (fun bv : BitVec 22 => bv.extractLsb' 10 12) heq
      have hcomp : (w.extractLsb' 10 22).extractLsb' 10 12 = w.extractLsb' 20 12 := by
        ext i hi
        simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_extractLsb']
        have hlt : 10 + i < 22 := by omega
        have hsum : 10 + (10 + i) = 20 + i := by omega
        simp [hlt, hsum]
      rw [hcomp, h20] at hsub
      exact absurd hsub (by decide))
  simp [decode, h21, h22, h23, h24, h26, h10.1, h10.2.1, h10.2.2,
        hne 0xD503201F#32 (by decide), hne 0xD503229F#32 (by decide),
        hne 0xD50330FF#32 (by decide), hne 0xD503245F#32 (by decide),
        hne 0xD503403F#32 (by decide), hne 0xD503413F#32 (by decide)]

/-- Every `BlazeAarch64.ArmInst` encodes to a non-`SVC`, non-`MRS` word. -/
theorem isSvcWord_encInst (inst : AArch64.Inst) : isSvcWord (AArch64.encode inst) = false := by
  cases h : isSvcWord (AArch64.encode inst) with
  | false => rfl
  | true =>
    have hnone := decode_eq_none_of_isSvcWord (AArch64.encode inst) h
    have hdec : decode (AArch64.encode inst) = some inst := BlazeAarch64.decode_encInst inst
    rw [hdec] at hnone; cases hnone

theorem isMrsWord_encInst (inst : AArch64.Inst) : isMrsWord (AArch64.encode inst) = false := by
  cases h : isMrsWord (AArch64.encode inst) with
  | false => rfl
  | true =>
    have hnone := decode_eq_none_of_isMrsWord (AArch64.encode inst) h
    have hdec : decode (AArch64.encode inst) = some inst := BlazeAarch64.decode_encInst inst
    rw [hdec] at hnone; cases hnone

/-- An instruction that can never be an interior of any fuel/SLH/mask guard. -/
def NotGuardStart : AArch64.Inst → Prop
  | .bCond _ _ => False
  | .b imm26 => 0 < imm26.toInt
  | .cbz _ imm19 => 0 < imm19.toInt
  | .cbnz _ imm19 => 0 < imm19.toInt
  | .ldrReg64 _ _ _ => False
  | .strReg64 _ _ _ => False
  | .blr _ => False
  | _ => True

/-- Local structural SFI safety invariant for a compiled instruction block `insts`. -/
structure SafeBlock (insts : List AArch64.Inst) : Prop where
  noForbidden : ∀ inst ∈ insts,
    (match inst with | .br _ | .bl _ | .blr _ | .csdb => False | .ret rn => rn = LR_REG | _ => True)
  -- Compiled blocks need no stack frame, including at branch targets.
  stackOrSliceMem : ∀ inst ∈ insts,
    (isStackOnlyMem inst && frameOpOK 0 inst && (frameNext 0 inst == 0)) = true
  noPinnedWrite : ∀ inst ∈ insts, (writtenGprs inst).any isPinnedAbiReg = false
  fuelChecked : ∀ i (hi : i < insts.length),
    (writtenGprs insts[i]).any (· == FUEL_REG) = true →
    insts[i] = .subsImm FUEL_REG FUEL_REG 1#12 false ∧
    i + 3 < insts.length ∧
    insts[i + 1]? = some (.bCond .le 2#19) ∧
    insts[i + 3]? = some (.brk fuelTrapImm)
  tenantMemMasked : ∀ i (hi : i < insts.length) rm,
    tenantMemOffReg insts[i] = some rm →
    rm ≠ XZR ∧ isReservedReg rm = false ∧
    1 ≤ i ∧ insts[i - 1]? = some (.andReg rm rm SLICE_MASK_REG)
  branchTargets : ∀ i (hi : i < insts.length) delta,
    branchDelta insts[i] = some delta →
    let tgt : Int := (i : Int) + delta
    0 ≤ tgt ∧ tgt ≤ (insts.length : Int) ∧
    (tgt < (insts.length : Int) →
      ∃ instT, insts[tgt.toNat]? = some instT ∧ NotGuardStart instT) ∧
    (delta ≤ 0 →
      2 ≤ i ∧
      insts[i - 2]? = some (.subsImm FUEL_REG FUEL_REG 1#12 false) ∧
      insts[i - 1]? = some (.bCond .le 2#19) ∧
      i + 1 < insts.length ∧
      insts[i + 1]? = some (.brk fuelTrapImm))
  entrySafe : ∀ inst0, insts[0]? = some inst0 → NotGuardStart inst0

private theorem safeBlock_empty : SafeBlock [] where
  noForbidden := fun _ h => by cases h
  stackOrSliceMem := fun _ h => by cases h
  noPinnedWrite := fun _ h => by cases h
  fuelChecked := fun _ h => by simp at h
  tenantMemMasked := fun _ h => by simp at h
  branchTargets := fun _ h => by simp at h
  entrySafe := fun _ h => by simp at h

private theorem getElem?_append_left_of_lt {α : Type} {xs ys : List α} {i : Nat}
    (h : i < xs.length) : (xs ++ ys)[i]? = xs[i]? :=
  List.getElem?_append_left h

private theorem getElem?_append_right_of_ge {α : Type} {xs ys : List α} {i : Nat}
    (h : xs.length ≤ i) : (xs ++ ys)[i]? = ys[i - xs.length]? :=
  List.getElem?_append_right h

private theorem safeBlock_append {xs ys : List AArch64.Inst}
    (hx : SafeBlock xs) (hy : SafeBlock ys) : SafeBlock (xs ++ ys) where
  noForbidden := fun inst hi => by
    rcases List.mem_append.mp hi with h1 | h2
    · exact hx.noForbidden inst h1
    · exact hy.noForbidden inst h2
  stackOrSliceMem := fun inst hi => by
    rcases List.mem_append.mp hi with h1 | h2
    · exact hx.stackOrSliceMem inst h1
    · exact hy.stackOrSliceMem inst h2
  noPinnedWrite := fun inst hi => by
    rcases List.mem_append.mp hi with h1 | h2
    · exact hx.noPinnedWrite inst h1
    · exact hy.noPinnedWrite inst h2
  fuelChecked := fun i hi hw => by
    by_cases hlt : i < xs.length
    · rw [List.getElem_append_left hlt] at hw ⊢
      rcases hx.fuelChecked i hlt hw with ⟨heq, h3, h1, h3'⟩
      refine ⟨heq, by simp; omega, ?_, ?_⟩
      · rw [getElem?_append_left_of_lt (by omega)]; exact h1
      · rw [getElem?_append_left_of_lt h3]; exact h3'
    · have hge : xs.length ≤ i := by omega
      have hj : i - xs.length < ys.length := by simp at hi; omega
      rw [List.getElem_append_right hge] at hw ⊢
      rcases hy.fuelChecked (i - xs.length) hj hw with ⟨heq, h3, h1, h3'⟩
      refine ⟨heq, by simp; omega, ?_, ?_⟩
      · rw [getElem?_append_right_of_ge (by omega), show i + 1 - xs.length = i - xs.length + 1 by omega]; exact h1
      · rw [getElem?_append_right_of_ge (by omega), show i + 3 - xs.length = i - xs.length + 3 by omega]; exact h3'
  tenantMemMasked := fun i hi rm htm => by
    by_cases hlt : i < xs.length
    · rw [List.getElem_append_left hlt] at htm
      rcases hx.tenantMemMasked i hlt rm htm with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, by rw [getElem?_append_left_of_lt (by omega)]; exact h4⟩
    · have hge : xs.length ≤ i := by omega
      have hj : i - xs.length < ys.length := by simp at hi; omega
      rw [List.getElem_append_right hge] at htm
      rcases hy.tenantMemMasked (i - xs.length) hj rm htm with ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, by omega, ?_⟩
      rw [getElem?_append_right_of_ge (by omega), show i - 1 - xs.length = i - xs.length - 1 by omega]
      exact h4
  branchTargets := fun i hi delta hbd => by
    by_cases hlt : i < xs.length
    · rw [List.getElem_append_left hlt] at hbd
      rcases hx.branchTargets i hlt delta hbd with ⟨h0, hle, hng, hback⟩
      refine ⟨h0, by simp; omega, ?_, ?_⟩
      · intro hlt_all
        by_cases hlt_x : (i : Int) + delta < (xs.length : Int)
        · rcases hng hlt_x with ⟨instT, hget, hns⟩
          exact ⟨instT, by rw [getElem?_append_left_of_lt (by omega)]; exact hget, hns⟩
        · have heq_x : ((i : Int) + delta).toNat = xs.length := by omega
          rw [heq_x, getElem?_append_right_of_ge (Nat.le_refl _), Nat.sub_self]
          have hyl : 0 < ys.length := by simp at hlt_all; omega
          exact ⟨ys[0], List.getElem?_eq_getElem hyl, hy.entrySafe ys[0] (List.getElem?_eq_getElem hyl)⟩
      · intro hle0
        rcases hback hle0 with ⟨h2, hm2, hm1, hp1, hp1'⟩
        refine ⟨h2, ?_, ?_, by simp; omega, ?_⟩
        · rw [getElem?_append_left_of_lt (by omega)]; exact hm2
        · rw [getElem?_append_left_of_lt (by omega)]; exact hm1
        · rw [getElem?_append_left_of_lt hp1]; exact hp1'
    · have hge : xs.length ≤ i := by omega
      have hj : i - xs.length < ys.length := by simp at hi; omega
      rw [List.getElem_append_right hge] at hbd
      rcases hy.branchTargets (i - xs.length) hj delta hbd with ⟨h0, hle, hng, hback⟩
      have hshift : (i : Int) + delta = (xs.length : Int) + (((i - xs.length : Nat) : Int) + delta) := by omega
      refine ⟨by omega, by simp; omega, ?_, ?_⟩
      · intro hlt_all
        have hlt_y : ((i - xs.length : Nat) : Int) + delta < (ys.length : Int) := by simp at hlt_all; omega
        rcases hng hlt_y with ⟨instT, hget, hns⟩
        refine ⟨instT, ?_, hns⟩
        rw [getElem?_append_right_of_ge (by omega)]
        have hidx : ((i : Int) + delta).toNat - xs.length = (((i - xs.length : Nat) : Int) + delta).toNat := by omega
        rw [hidx]; exact hget
      · intro hle0
        rcases hback hle0 with ⟨h2, hm2, hm1, hp1, hp1'⟩
        refine ⟨by omega, ?_, ?_, by simp; omega, ?_⟩
        · rw [getElem?_append_right_of_ge (by omega), show i - 2 - xs.length = i - xs.length - 2 by omega]; exact hm2
        · rw [getElem?_append_right_of_ge (by omega), show i - 1 - xs.length = i - xs.length - 1 by omega]; exact hm1
        · rw [getElem?_append_right_of_ge (by omega), show i + 1 - xs.length = i - xs.length + 1 by omega]; exact hp1'
  entrySafe := fun inst0 h0 => by
    cases xs with
    | nil => exact hy.entrySafe inst0 h0
    | cons x rest => exact hx.entrySafe inst0 h0

private theorem reg_not_pinned_and_not_fuel {r : Reg} (h : isReservedReg r = false) :
    isPinnedAbiReg r = false ∧ (r == FUEL_REG) = false := by
  simp only [isReservedReg, Bool.or_eq_false_iff] at h
  exact h

private theorem safeBlock_single_alu (inst : AArch64.Inst)
    (hnf : match inst with | .br _ | .bl _ | .blr _ | .csdb => False | .ret rn => rn = LR_REG | _ => True)
    (hmem : (isStackOnlyMem inst && frameOpOK 0 inst && (frameNext 0 inst == 0)) = true)
    (hpin : (writtenGprs inst).any isPinnedAbiReg = false)
    (hfuel : (writtenGprs inst).any (· == FUEL_REG) = false)
    (htm : tenantMemOffReg inst = none)
    (hbr : branchDelta inst = none)
    (hns : NotGuardStart inst) : SafeBlock [inst] where
  noForbidden := fun i hi => by simp only [List.mem_singleton] at hi; rw [hi]; exact hnf
  stackOrSliceMem := fun i hi => by simp only [List.mem_singleton] at hi; rw [hi]; exact hmem
  noPinnedWrite := fun i hi => by simp only [List.mem_singleton] at hi; rw [hi]; exact hpin
  fuelChecked := fun i hi hw => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simp [hfuel] at hw
  tenantMemMasked := fun i hi rm ht => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simp [htm] at ht
  branchTargets := fun i hi d hb => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simp [hbr] at hb
  entrySafe := fun i0 h0 => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h0; rw [← h0]; exact hns

private theorem safeBlock_emitConst64Insts {k : Nat} (hk : k < numTempRegs) (imm : BitVec 64) :
    SafeBlock (emitConst64Insts (tempReg k) imm) := by
  have hr := reg_not_pinned_and_not_fuel (tempReg_not_reserved hk)
  have h1 : SafeBlock [.movz (tempReg k) (imm.extractLsb' 0 16) 0#2] :=
    safeBlock_single_alu _ trivial rfl (by simp [writtenGprs, hr.1]) (by simp [writtenGprs, hr.2]) rfl rfl trivial
  have h2 : SafeBlock [.movk (tempReg k) (imm.extractLsb' 16 16) 1#2] :=
    safeBlock_single_alu _ trivial rfl (by simp [writtenGprs, hr.1]) (by simp [writtenGprs, hr.2]) rfl rfl trivial
  have h3 : SafeBlock [.movk (tempReg k) (imm.extractLsb' 32 16) 2#2] :=
    safeBlock_single_alu _ trivial rfl (by simp [writtenGprs, hr.1]) (by simp [writtenGprs, hr.2]) rfl rfl trivial
  have h4 : SafeBlock [.movk (tempReg k) (imm.extractLsb' 48 16) 3#2] :=
    safeBlock_single_alu _ trivial rfl (by simp [writtenGprs, hr.1]) (by simp [writtenGprs, hr.2]) rfl rfl trivial
  exact safeBlock_append h1 (safeBlock_append h2 (safeBlock_append h3 h4))

private theorem safeBlock_maskLoad {k : Nat} (hk : k < numTempRegs) :
    SafeBlock [.andReg (tempReg k) (tempReg k) SLICE_MASK_REG,
               .ldrReg64 (tempReg k) SLICE_BASE_REG (tempReg k)] := by
  have hr := reg_not_pinned_and_not_fuel (tempReg_not_reserved hk)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro inst hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> trivial
  · intro inst hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · intro inst hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> simp [writtenGprs, hr.1]
  · intro i hi hw
    match i, hi with
    | 0, _ => simp [writtenGprs, hr.2] at hw
    | 1, _ => simp [writtenGprs, hr.2] at hw
    | _ + 2, hi => exfalso; simp at hi; omega
  · intro i hi rm htm
    match i, hi with
    | 0, _ => simp [tenantMemOffReg] at htm
    | 1, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, tenantMemOffReg,
                 beq_self_eq_true, ↓reduceIte, Option.some.injEq] at htm
      rw [← htm]
      exact ⟨tempReg_ne_xzr hk, tempReg_not_reserved hk, by omega, rfl⟩
    | _ + 2, hi => exfalso; simp at hi; omega
  · intro i hi d hbd
    match i, hi with
    | 0, _ | 1, _ => simp [branchDelta] at hbd
    | _ + 2, hi => exfalso; simp at hi; omega
  · intro inst0 h0; simp only [List.getElem?_cons_zero, Option.some.injEq] at h0; rw [← h0]; trivial

private theorem safeBlock_maskStore :
    SafeBlock [.andReg (tempReg 0) (tempReg 0) SLICE_MASK_REG,
               .strReg64 (tempReg 1) SLICE_BASE_REG (tempReg 0)] := by
  have hr := reg_not_pinned_and_not_fuel (tempReg_not_reserved (k := 0) (by decide))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro inst hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> trivial
  · intro inst hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · intro inst hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> simp [writtenGprs, hr.1]
  · intro i hi hw
    match i, hi with
    | 0, _ | 1, _ => simp [writtenGprs, hr.2] at hw
    | _ + 2, hi => exfalso; simp at hi; omega
  · intro i hi rm htm
    match i, hi with
    | 0, _ => simp [tenantMemOffReg] at htm
    | 1, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, tenantMemOffReg,
                 beq_self_eq_true, ↓reduceIte, Option.some.injEq] at htm
      rw [← htm]
      exact ⟨tempReg_ne_xzr (by decide), tempReg_not_reserved (by decide), by omega, rfl⟩
    | _ + 2, hi => exfalso; simp at hi; omega
  · intro i hi d hbd
    match i, hi with
    | 0, _ | 1, _ => simp [branchDelta] at hbd
    | _ + 2, hi => exfalso; simp at hi; omega
  · intro inst0 h0; simp only [List.getElem?_cons_zero, Option.some.injEq] at h0; rw [← h0]; trivial

private theorem compileExpr_nonempty (dst : Nat) (e : Expr) (insts : List AArch64.Inst)
    (hc : compileExpr dst e = some insts) : 0 < insts.length := by
  induction e generalizing dst insts with
  | const _ =>
    simp only [compileExpr] at hc; split at hc
    · simp only [Option.some.injEq] at hc; rw [← hc]; simp [emitConst64Insts]
    · cases hc
  | var _ =>
    simp only [compileExpr] at hc; split at hc
    · simp only [Option.some.injEq] at hc; rw [← hc]; simp
    · cases hc
  | unary op e _ =>
    cases op <;> (simp only [compileExpr] at hc; split at hc; case isFalse => cases hc)
    all_goals (cases hce : compileExpr dst e with
      | none => simp [hce] at hc
      | some ce => simp only [hce, Option.some.injEq] at hc; rw [← hc]; simp [emitConst64Insts])
  | binary op l r _ _ =>
    simp only [compileExpr] at hc; split at hc; case isFalse => cases hc
    cases hL : compileExpr dst l with
    | none => simp [hL] at hc
    | some cL =>
      cases hR : compileExpr (dst + 1) r with
      | none => simp [hL, hR] at hc
      | some cR =>
        simp only [hL, hR, Option.some.injEq] at hc; rw [← hc]
        cases op <;> simp <;> omega
  | load64 off _ =>
    simp only [compileExpr] at hc; split at hc; case isFalse => cases hc
    cases hO : compileExpr dst off with
    | none => simp [hO] at hc
    | some cO => simp only [hO, Option.some.injEq] at hc; rw [← hc]; simp

private theorem compileExpr_safeBlock (dst : Nat) (e : Expr) (insts : List AArch64.Inst)
    (hc : compileExpr dst e = some insts) : SafeBlock insts := by
  induction e generalizing dst insts with
  | const imm =>
    simp only [compileExpr] at hc; split at hc
    · rename_i hdst; simp only [Option.some.injEq] at hc; rw [← hc]
      exact safeBlock_emitConst64Insts hdst imm
    · cases hc
  | var id =>
    simp only [compileExpr] at hc; split at hc
    · rename_i hcond; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      simp only [Option.some.injEq] at hc; rw [← hc]
      have hr := reg_not_pinned_and_not_fuel (tempReg_not_reserved hcond.1)
      exact safeBlock_single_alu _ trivial rfl (by simp [Inst.movReg, writtenGprs, hr.1])
        (by simp [Inst.movReg, writtenGprs, hr.2]) rfl rfl trivial
    · cases hc
  | unary op e ih =>
    cases op with
    | neg =>
      simp only [compileExpr] at hc; split at hc; case isFalse => cases hc
      rename_i hdst
      cases hce : compileExpr dst e with
      | none => simp [hce] at hc
      | some ce =>
        simp only [hce, Option.some.injEq] at hc; rw [← hc]
        have hr := reg_not_pinned_and_not_fuel (tempReg_not_reserved hdst)
        exact safeBlock_append (ih dst ce hce)
          (safeBlock_single_alu _ trivial rfl (by simp [writtenGprs, hr.1])
            (by simp [writtenGprs, hr.2]) rfl rfl trivial)
    | bnot =>
      simp only [compileExpr] at hc; split at hc; case isFalse => cases hc
      rename_i hdst1
      have hdst : dst < numTempRegs := by omega
      cases hce : compileExpr dst e with
      | none => simp [hce] at hc
      | some ce =>
        simp only [hce, Option.some.injEq] at hc; rw [← hc]
        have hr := reg_not_pinned_and_not_fuel (tempReg_not_reserved hdst)
        exact safeBlock_append
          (safeBlock_append (ih dst ce hce) (safeBlock_emitConst64Insts hdst1 _))
          (safeBlock_single_alu _ trivial rfl (by simp [writtenGprs, hr.1])
            (by simp [writtenGprs, hr.2]) rfl rfl trivial)
    | lnot =>
      simp only [compileExpr] at hc; split at hc; case isFalse => cases hc
      rename_i hdst1
      have hdst : dst < numTempRegs := by omega
      cases hce : compileExpr dst e with
      | none => simp [hce] at hc
      | some ce =>
        simp only [hce, Option.some.injEq] at hc; rw [← hc]
        have hr := reg_not_pinned_and_not_fuel (tempReg_not_reserved hdst)
        have ht := reg_not_pinned_and_not_fuel (tempReg_not_reserved hdst1)
        exact safeBlock_append (ih dst ce hce)
          (safeBlock_append
            (safeBlock_single_alu (.movz (tempReg (dst + 1)) 1#16 0#2) trivial rfl
              (by simp [writtenGprs, ht.1]) (by simp [writtenGprs, ht.2]) rfl rfl trivial)
            (safeBlock_append
              (safeBlock_single_alu (Inst.cmpReg (tempReg dst) XZR) trivial rfl rfl rfl rfl rfl trivial)
              (safeBlock_single_alu (.csel (tempReg dst) (tempReg (dst + 1)) XZR .eq) trivial rfl
                (by simp [writtenGprs, hr.1]) (by simp [writtenGprs, hr.2]) rfl rfl trivial)))
  | binary op lhs rhs ihl ihr =>
    simp only [compileExpr] at hc; split at hc; case isFalse => cases hc
    rename_i hdst1
    have hdst : dst < numTempRegs := by omega
    cases hL : compileExpr dst lhs with
    | none => simp [hL] at hc
    | some cL =>
      cases hR : compileExpr (dst + 1) rhs with
      | none => simp [hL, hR] at hc
      | some cR =>
        simp only [hL, hR, Option.some.injEq] at hc; rw [← hc]
        have hr := reg_not_pinned_and_not_fuel (tempReg_not_reserved hdst)
        have ht := reg_not_pinned_and_not_fuel (tempReg_not_reserved hdst1)
        apply safeBlock_append (safeBlock_append (ihl dst cL hL) (ihr (dst + 1) cR hR))
        cases op with
        | add | sub | mul | and | or | xor | shl | lsr =>
          exact safeBlock_single_alu _ trivial rfl
            (by simp [Inst.mul, writtenGprs, hr.1])
            (by simp [Inst.mul, writtenGprs, hr.2]) rfl rfl trivial
        | eq =>
          exact safeBlock_append
            (safeBlock_single_alu (Inst.cmpReg (tempReg dst) (tempReg (dst + 1))) trivial rfl rfl rfl rfl rfl trivial)
            (safeBlock_append
              (safeBlock_single_alu (.movz (tempReg (dst + 1)) 1#16 0#2) trivial rfl
                (by simp [writtenGprs, ht.1]) (by simp [writtenGprs, ht.2]) rfl rfl trivial)
              (safeBlock_single_alu (.csel (tempReg dst) (tempReg (dst + 1)) XZR .eq) trivial rfl
                (by simp [writtenGprs, hr.1]) (by simp [writtenGprs, hr.2]) rfl rfl trivial))
        | ult =>
          exact safeBlock_append
            (safeBlock_single_alu (Inst.cmpReg (tempReg dst) (tempReg (dst + 1))) trivial rfl rfl rfl rfl rfl trivial)
            (safeBlock_append
              (safeBlock_single_alu (.movz (tempReg (dst + 1)) 1#16 0#2) trivial rfl
                (by simp [writtenGprs, ht.1]) (by simp [writtenGprs, ht.2]) rfl rfl trivial)
              (safeBlock_single_alu (.csel (tempReg dst) (tempReg (dst + 1)) XZR .lo) trivial rfl
                (by simp [writtenGprs, hr.1]) (by simp [writtenGprs, hr.2]) rfl rfl trivial))
        | slt =>
          exact safeBlock_append
            (safeBlock_single_alu (Inst.cmpReg (tempReg dst) (tempReg (dst + 1))) trivial rfl rfl rfl rfl rfl trivial)
            (safeBlock_append
              (safeBlock_single_alu (.movz (tempReg (dst + 1)) 1#16 0#2) trivial rfl
                (by simp [writtenGprs, ht.1]) (by simp [writtenGprs, ht.2]) rfl rfl trivial)
              (safeBlock_single_alu (.csel (tempReg dst) (tempReg (dst + 1)) XZR .lt) trivial rfl
                (by simp [writtenGprs, hr.1]) (by simp [writtenGprs, hr.2]) rfl rfl trivial))
  | load64 off ih =>
    simp only [compileExpr] at hc; split at hc; case isFalse => cases hc
    rename_i hdst
    cases hO : compileExpr dst off with
    | none => simp [hO] at hc
    | some cO =>
      simp only [hO, Option.some.injEq] at hc; rw [← hc]
      exact safeBlock_append (ih dst cO hO) (safeBlock_maskLoad hdst)

private theorem toInt_ofNat19_pos {k : Nat} (h1 : 0 < k) (h2 : k < maxImm19Pos) :
    (BitVec.ofNat 19 k).toInt = (k : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  unfold maxImm19Pos at h2
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 19)]
  split <;> omega

private theorem toInt_ofNat26_pos {k : Nat} (h1 : 0 < k) (h2 : k < maxImm26Mag) :
    (BitVec.ofNat 26 k).toInt = (k : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  unfold maxImm26Mag at h2
  rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 26)]
  split <;> omega

private theorem toInt_neg26 {k : Nat} (h1 : 1 ≤ k) (h2 : k < maxImm26Mag) :
    (0#26 - BitVec.ofNat 26 k).toInt = -(k : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  unfold maxImm26Mag at h2
  have hnat : (0#26 - BitVec.ofNat 26 k).toNat = 2 ^ 26 - k := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 26)]; omega
  rw [hnat]
  split <;> omega

private theorem compileStmt_safeBlock (stmt : Stmt) (insts : List AArch64.Inst)
    (hc : compileStmt stmt = some insts) : SafeBlock insts := by
  induction stmt generalizing insts with
  | skip =>
    simp only [compileStmt, Option.some.injEq] at hc; rw [← hc]; exact safeBlock_empty
  | seq s1 s2 ih1 ih2 =>
    simp only [compileStmt] at hc
    cases h1 : compileStmt s1 with
    | none => simp [h1] at hc
    | some c1 =>
      cases h2 : compileStmt s2 with
      | none => simp [h1, h2] at hc
      | some c2 =>
        simp only [h1, h2, Option.some.injEq] at hc; rw [← hc]
        exact safeBlock_append (ih1 c1 h1) (ih2 c2 h2)
  | letBind id rhs | assign id rhs =>
    simp only [compileStmt] at hc; split at hc; case isFalse => cases hc
    rename_i hid
    cases hce : compileExpr 0 rhs with
    | none => simp [hce] at hc
    | some ce =>
      simp only [hce, Option.some.injEq] at hc; rw [← hc]
      have hr := reg_not_pinned_and_not_fuel (localReg_not_reserved hid)
      exact safeBlock_append (compileExpr_safeBlock 0 rhs ce hce)
        (safeBlock_single_alu _ trivial rfl
          (by simp [Inst.movReg, writtenGprs, hr.1])
          (by simp [Inst.movReg, writtenGprs, hr.2]) rfl rfl trivial)
  | store64 off val =>
    simp only [compileStmt] at hc
    cases hO : compileExpr 0 off with
    | none => simp [hO] at hc
    | some cO =>
      cases hV : compileExpr 1 val with
      | none => simp [hO, hV] at hc
      | some cV =>
        simp only [hO, hV, Option.some.injEq] at hc; rw [← hc]
        exact safeBlock_append
          (safeBlock_append (compileExpr_safeBlock 0 off cO hO) (compileExpr_safeBlock 1 val cV hV))
          safeBlock_maskStore
  | ifElse cond t f iht ihf =>
    simp only [compileStmt] at hc
    cases hC : compileExpr 0 cond with
    | none => simp [hC] at hc
    | some cC =>
      cases hT : compileStmt t with
      | none => simp [hC, hT] at hc
      | some cT =>
        cases hF : compileStmt f with
        | none => simp [hC, hT, hF] at hc
        | some cF =>
          simp only [hC, hT, hF] at hc
          split at hc; case isFalse => cases hc
          rename_i hbounds
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
          rcases hbounds with ⟨hskipT, hskipF⟩
          simp only [Option.some.injEq] at hc; rw [← hc]
          have hSC := compileExpr_safeBlock 0 cond cC hC
          have hST := iht cT hT
          have hSF := ihf cF hF
          -- Show `[cbz +(cT.length + 2)] ++ cT ++ [b +(cF.length + 1)] ++ cF` is a SafeBlock!
          -- First build `mid := [b +(cF.length + 1)] ++ cF`
          have hB_int : (BitVec.ofNat 26 (cF.length + 1)).toInt = (cF.length + 1 : Int) :=
            toInt_ofNat26_pos (by omega) hskipF
          have hCbz_int : (BitVec.ofNat 19 (cT.length + 2)).toInt = (cT.length + 2 : Int) :=
            toInt_ofNat19_pos (by omega) hskipT
          have hB_mid : SafeBlock ([.b (BitVec.ofNat 26 (cF.length + 1))] ++ cF) := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro i hi; simp only [List.cons_append, List.nil_append, List.mem_cons] at hi
              rcases hi with rfl | h2
              · trivial
              · exact hSF.noForbidden i h2
            · intro i hi; simp only [List.cons_append, List.nil_append, List.mem_cons] at hi
              rcases hi with rfl | h2
              · rfl
              · exact hSF.stackOrSliceMem i h2
            · intro i hi; simp only [List.cons_append, List.nil_append, List.mem_cons] at hi
              rcases hi with rfl | h2
              · rfl
              · exact hSF.noPinnedWrite i h2
            · intro i hi hw
              cases i with
              | zero => simp [writtenGprs] at hw
              | succ j =>
                simp only [List.cons_append, List.nil_append, List.getElem_cons_succ] at hw ⊢
                rcases hSF.fuelChecked j (by simp at hi; omega) hw with ⟨heq, h3, h1, h3'⟩
                exact ⟨heq, by simp; omega, h1, h3'⟩
            · intro i hi rm htm
              cases i with
              | zero => simp [tenantMemOffReg] at htm
              | succ j =>
                simp only [List.cons_append, List.nil_append, List.getElem_cons_succ] at htm
                rcases hSF.tenantMemMasked j (by simp at hi; omega) rm htm with ⟨h1, h2, h3, h4⟩
                refine ⟨h1, h2, by omega, ?_⟩
                cases j with | zero => omega | succ j' => exact h4
            · intro i hi d hbd
              cases i with
              | zero =>
                simp only [List.cons_append, List.nil_append, List.getElem_cons_zero, branchDelta,
                           Option.some.injEq] at hbd
                rw [← hbd, hB_int]
                refine ⟨by omega, by simp, ?_, fun hle => by omega⟩
                intro hlt; exfalso; simp at hlt
              | succ j =>
                simp only [List.cons_append, List.nil_append, List.getElem_cons_succ] at hbd
                rcases hSF.branchTargets j (by simp at hi; omega) d hbd with ⟨h0, hle, hng, hback⟩
                refine ⟨by omega, by simp; omega, ?_, ?_⟩
                · intro hlt
                  rcases hng (by simp at hlt; omega) with ⟨instT, hget, hns⟩
                  have hnat : (((j + 1 : Nat) : Int) + d).toNat = ((j : Int) + d).toNat + 1 := by omega
                  rw [hnat]; exact ⟨instT, hget, hns⟩
                · intro hle0
                  rcases hback hle0 with ⟨h2, hm2, hm1, hp1, hp1'⟩
                  have hj2 : j + 1 - 2 = j - 2 + 1 := by omega
                  have hj1 : j + 1 - 1 = j - 1 + 1 := by omega
                  refine ⟨by omega, ?_, ?_, by simp; omega, hp1'⟩
                  · rw [hj2]; exact hm2
                  · rw [hj1]; exact hm1
            · intro i0 h0
              simp only [List.cons_append, List.nil_append, List.getElem?_cons_zero, Option.some.injEq] at h0
              rw [← h0]; simp only [NotGuardStart, hB_int]; omega
          -- Now build `tail := [.cbz ...] ++ (cT ++ ([.b ...] ++ cF))`
          let tcf := cT ++ ([.b (BitVec.ofNat 26 (cF.length + 1))] ++ cF)
          have hTCF : SafeBlock tcf := safeBlock_append hST hB_mid
          have htcf_len : tcf.length = cT.length + 1 + cF.length := by simp [tcf]; omega
          have hTail : SafeBlock ([.cbz (tempReg 0) (BitVec.ofNat 19 (cT.length + 2))] ++ tcf) := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro i hi; simp only [List.cons_append, List.nil_append, List.mem_cons] at hi
              rcases hi with rfl | h2
              · trivial
              · exact hTCF.noForbidden i h2
            · intro i hi; simp only [List.cons_append, List.nil_append, List.mem_cons] at hi
              rcases hi with rfl | h2
              · rfl
              · exact hTCF.stackOrSliceMem i h2
            · intro i hi; simp only [List.cons_append, List.nil_append, List.mem_cons] at hi
              rcases hi with rfl | h2
              · rfl
              · exact hTCF.noPinnedWrite i h2
            · intro i hi hw
              cases i with
              | zero => simp [writtenGprs] at hw
              | succ j =>
                simp only [List.cons_append, List.nil_append, List.getElem_cons_succ] at hw ⊢
                have hjl : j < tcf.length := by simp only [List.cons_append, List.nil_append, List.length_cons] at hi; omega
                rcases hTCF.fuelChecked j hjl hw with ⟨heq, h3, h1, h3'⟩
                exact ⟨heq, by simp only [List.length_cons]; omega, h1, h3'⟩
            · intro i hi rm htm
              cases i with
              | zero => simp [tenantMemOffReg] at htm
              | succ j =>
                simp only [List.cons_append, List.nil_append, List.getElem_cons_succ] at htm
                have hjl : j < tcf.length := by simp only [List.cons_append, List.nil_append, List.length_cons] at hi; omega
                rcases hTCF.tenantMemMasked j hjl rm htm with ⟨h1, h2, h3, h4⟩
                refine ⟨h1, h2, by omega, ?_⟩
                cases j with | zero => omega | succ j' => exact h4
            · intro i hi d hbd
              cases i with
              | zero =>
                simp only [List.cons_append, List.nil_append, List.getElem_cons_zero, branchDelta,
                           Option.some.injEq] at hbd
                rw [← hbd, hCbz_int]
                refine ⟨by omega, by simp only [List.cons_append, List.nil_append, List.length_cons, htcf_len]; omega, ?_, fun hle => by omega⟩
                intro hlt
                have hnat : (((0 : Nat) : Int) + (cT.length + 2 : Int)).toNat = cT.length + 2 := by omega
                rw [hnat]
                simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, tcf]
                rw [getElem?_append_right_of_ge (by omega : cT.length ≤ cT.length + 1),
                    show cT.length + 1 - cT.length = 1 by omega]
                simp only [List.getElem?_cons_succ]
                have hfl : 0 < cF.length := by simp only [List.cons_append, List.nil_append, List.length_cons, htcf_len] at hlt; omega
                exact ⟨cF[0], List.getElem?_eq_getElem hfl, hSF.entrySafe cF[0] (List.getElem?_eq_getElem hfl)⟩
              | succ j =>
                simp only [List.cons_append, List.nil_append, List.getElem_cons_succ] at hbd
                have hjl : j < tcf.length := by simp only [List.cons_append, List.nil_append, List.length_cons] at hi; omega
                rcases hTCF.branchTargets j hjl d hbd with ⟨h0, hle, hng, hback⟩
                refine ⟨by omega, by simp only [List.cons_append, List.nil_append, List.length_cons]; omega, ?_, ?_⟩
                · intro hlt
                  have hlt' : (j : Int) + d < (tcf.length : Int) := by
                    simp only [List.cons_append, List.nil_append, List.length_cons] at hlt; omega
                  rcases hng hlt' with ⟨instT, hget, hns⟩
                  have hnat : (((j + 1 : Nat) : Int) + d).toNat = ((j : Int) + d).toNat + 1 := by omega
                  rw [hnat]; exact ⟨instT, hget, hns⟩
                · intro hle0
                  rcases hback hle0 with ⟨h2, hm2, hm1, hp1, hp1'⟩
                  have hj2 : j + 1 - 2 = j - 2 + 1 := by omega
                  have hj1 : j + 1 - 1 = j - 1 + 1 := by omega
                  refine ⟨by omega, ?_, ?_, by simp only [List.cons_append, List.nil_append, List.length_cons]; omega, hp1'⟩
                  · rw [hj2]; exact hm2
                  · rw [hj1]; exact hm1
            · intro i0 h0
              simp only [List.cons_append, List.nil_append, List.getElem?_cons_zero, Option.some.injEq] at h0
              rw [← h0]; simp only [NotGuardStart, hCbz_int]; omega
          have hassoc : (((cC ++ [.cbz (tempReg 0) (BitVec.ofNat 19 (cT.length + 2))]) ++ cT) ++
              [.b (BitVec.ofNat 26 (cF.length + 1))]) ++ cF =
              cC ++ ([.cbz (tempReg 0) (BitVec.ofNat 19 (cT.length + 2))] ++ tcf) := by
            simp [tcf, List.append_assoc]
          rw [hassoc]
          exact safeBlock_append hSC hTail
  | whileLoop cond body ihb =>
    simp only [compileStmt] at hc
    cases hC : compileExpr 0 cond with
    | none => simp [hC] at hc
    | some cC =>
      cases hB : compileStmt body with
      | none => simp [hC, hB] at hc
      | some cB =>
        simp only [hC, hB] at hc
        split at hc; case isFalse => cases hc
        rename_i hbounds
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
        rcases hbounds with ⟨hexit, hback⟩
        simp only [Option.some.injEq] at hc; rw [← hc]
        have hSC := compileExpr_safeBlock 0 cond cC hC
        have hSB := ihb cB hB
        have hcC_pos := compileExpr_nonempty 0 cond cC hC
        let exitOff : Nat := cB.length + 5
        let backDist : Nat := cC.length + 1 + cB.length + 2
        let trailer : List AArch64.Inst :=
          [ .subsImm FUEL_REG FUEL_REG 1#12 false
          , .bCond .le 2#19
          , .b (0#26 - BitVec.ofNat 26 backDist)
          , .brk fuelTrapImm ]
        let full := ((cC ++ [.cbz (tempReg 0) (BitVec.ofNat 19 exitOff)]) ++ cB) ++ trailer
        have hExit_int : (BitVec.ofNat 19 exitOff).toInt = (exitOff : Int) :=
          toInt_ofNat19_pos (by omega) hexit
        have hBack_int : (0#26 - BitVec.ofNat 26 backDist).toInt = -(backDist : Int) :=
          toInt_neg26 (by omega) hback
        have hlen_full : full.length = cC.length + 1 + cB.length + 4 := by
          simp [full, trailer]; omega
        -- Prove SafeBlock full directly by splitting on the 4 regions: cC, cbz, cB, trailer!
        change SafeBlock full
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro inst hi
          simp only [full, List.mem_append, trailer, List.mem_cons,
                     List.not_mem_nil, or_false] at hi
          rcases hi with ((h1 | rfl) | h2) | (rfl | rfl | rfl | rfl)
          · exact hSC.noForbidden inst h1
          · trivial
          · exact hSB.noForbidden inst h2
          · trivial
          · trivial
          · trivial
          · trivial
        · intro inst hi
          simp only [full, List.mem_append, trailer, List.mem_cons,
                     List.not_mem_nil, or_false] at hi
          rcases hi with ((h1 | rfl) | h2) | (rfl | rfl | rfl | rfl)
          · exact hSC.stackOrSliceMem inst h1
          · rfl
          · exact hSB.stackOrSliceMem inst h2
          · rfl
          · rfl
          · rfl
          · rfl
        · intro inst hi
          simp only [full, List.mem_append, trailer, List.mem_cons,
                     List.not_mem_nil, or_false] at hi
          rcases hi with ((h1 | rfl) | h2) | (rfl | rfl | rfl | rfl)
          · exact hSC.noPinnedWrite inst h1
          · rfl
          · exact hSB.noPinnedWrite inst h2
          · decide
          · rfl
          · rfl
          · rfl
        · -- fuelChecked
          intro i hi hw
          by_cases h1 : i < cC.length
          · have hget : full[i] = cC[i] := by
              simp only [full]; rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
            rw [hget] at hw ⊢
            rcases hSC.fuelChecked i h1 hw with ⟨heq, h3, hm1, hm3⟩
            refine ⟨heq, by omega, ?_, ?_⟩
            · simp only [full]; rw [getElem?_append_left_of_lt (by simp; omega),
                getElem?_append_left_of_lt (by simp; omega), getElem?_append_left_of_lt (by omega)]; exact hm1
            · simp only [full]; rw [getElem?_append_left_of_lt (by simp; omega),
                getElem?_append_left_of_lt (by simp; omega), getElem?_append_left_of_lt h3]; exact hm3
          · by_cases h2 : i = cC.length
            · subst h2
              have hget : full[cC.length] = .cbz (tempReg 0) (BitVec.ofNat 19 exitOff) := by
                simp only [full]; rw [List.getElem_append_left (by simp),
                  List.getElem_append_left (by simp), List.getElem_append_right (Nat.le_refl _)]
                simp
              rw [hget] at hw; simp [writtenGprs] at hw
            · by_cases h3 : i < cC.length + 1 + cB.length
              · have hj : i - (cC.length + 1) < cB.length := by omega
                have hget : full[i] = cB[i - (cC.length + 1)] := by
                  simp only [full]; rw [List.getElem_append_left (by simp; omega),
                    List.getElem_append_right (by simp; omega)]
                  simp
                rw [hget] at hw ⊢
                rcases hSB.fuelChecked (i - (cC.length + 1)) hj hw with ⟨heq, h3b, hm1, hm3⟩
                refine ⟨heq, by omega, ?_, ?_⟩
                · simp only [full]; rw [getElem?_append_left_of_lt (by simp; omega),
                    getElem?_append_right_of_ge (by simp; omega)]
                  simpa [show i + 1 - (cC.length + 1) = i - (cC.length + 1) + 1 by omega] using hm1
                · simp only [full]; rw [getElem?_append_left_of_lt (by simp; omega),
                    getElem?_append_right_of_ge (by simp; omega)]
                  simpa [show i + 3 - (cC.length + 1) = i - (cC.length + 1) + 3 by omega] using hm3
              · -- In trailer!
                have htr_idx : i - (cC.length + 1 + cB.length) < trailer.length := by simp [trailer]; omega
                have hget : full[i] = trailer[i - (cC.length + 1 + cB.length)] := by
                  simp only [full]; rw [List.getElem_append_right (by simp; omega)]
                  congr 1; simp [List.length_append]; omega
                rw [hget] at hw ⊢
                have hcases : i = cC.length + 1 + cB.length ∨ i = cC.length + 1 + cB.length + 1 ∨
                              i = cC.length + 1 + cB.length + 2 ∨ i = cC.length + 1 + cB.length + 3 := by omega
                rcases hcases with rfl | rfl | rfl | rfl
                · refine ⟨by simp [trailer], by omega, ?_, ?_⟩
                  · simp only [full]; rw [getElem?_append_right_of_ge (by simp; omega)]
                    have hk : cC.length + 1 + cB.length + 1 - ((cC ++ ([.cbz (tempReg 0) (BitVec.ofNat 19 exitOff)] : List AArch64.Inst)) ++ cB).length = 1 := by simp; omega
                    rw [hk]; rfl
                  · simp only [full]; rw [getElem?_append_right_of_ge (by simp; omega)]
                    have hk : cC.length + 1 + cB.length + 3 - ((cC ++ ([.cbz (tempReg 0) (BitVec.ofNat 19 exitOff)] : List AArch64.Inst)) ++ cB).length = 3 := by simp; omega
                    rw [hk]; rfl
                · simp [trailer, writtenGprs] at hw
                · simp [trailer, writtenGprs] at hw
                · simp [trailer, writtenGprs] at hw
        · -- tenantMemMasked
          intro i hi rm htm
          by_cases h1 : i < cC.length
          · have hget : full[i] = cC[i] := by
              simp only [full]; rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
            rw [hget] at htm
            rcases hSC.tenantMemMasked i h1 rm htm with ⟨a, b, c, d⟩
            refine ⟨a, b, c, ?_⟩
            simp only [full]; rw [getElem?_append_left_of_lt (by simp; omega),
              getElem?_append_left_of_lt (by simp; omega), getElem?_append_left_of_lt (by omega)]; exact d
          · by_cases h2 : i = cC.length
            · subst h2
              have hget : full[cC.length] = .cbz (tempReg 0) (BitVec.ofNat 19 exitOff) := by
                simp only [full]; rw [List.getElem_append_left (by simp),
                  List.getElem_append_left (by simp), List.getElem_append_right (Nat.le_refl _)]; simp
              rw [hget] at htm; simp [tenantMemOffReg] at htm
            · by_cases h3 : i < cC.length + 1 + cB.length
              · have hj : i - (cC.length + 1) < cB.length := by omega
                have hget : full[i] = cB[i - (cC.length + 1)] := by
                  simp only [full]; rw [List.getElem_append_left (by simp; omega),
                    List.getElem_append_right (by simp; omega)]; simp
                rw [hget] at htm
                rcases hSB.tenantMemMasked (i - (cC.length + 1)) hj rm htm with ⟨a, b, c, d⟩
                refine ⟨a, b, by omega, ?_⟩
                simp only [full]; rw [getElem?_append_left_of_lt (by simp; omega),
                  getElem?_append_right_of_ge (by simp; omega)]
                simpa [show i - 1 - (cC.length + 1) = i - (cC.length + 1) - 1 by omega] using d
              · have htr_idx : i - (cC.length + 1 + cB.length) < trailer.length := by simp [trailer]; omega
                have hcases : i = cC.length + 1 + cB.length ∨ i = cC.length + 1 + cB.length + 1 ∨
                              i = cC.length + 1 + cB.length + 2 ∨ i = cC.length + 1 + cB.length + 3 := by omega
                have hget : full[i] = trailer[i - (cC.length + 1 + cB.length)] := by
                  simp only [full]; rw [List.getElem_append_right (by simp; omega)]
                  congr 1; simp [List.length_append]; omega
                rw [hget] at htm
                rcases hcases with rfl | rfl | rfl | rfl <;> simp [trailer, tenantMemOffReg] at htm
        · -- branchTargets
          intro i hi d hbd
          by_cases h1 : i < cC.length
          · -- cC is straight-line, so branchDelta = none!
            have hget : full[i] = cC[i] := by
              simp only [full]; rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
            rw [hget] at hbd
            have hsl := compileExpr_straightLine 0 cond cC hC cC[i] (List.getElem_mem h1)
            cases hci : cC[i] <;> simp [hci, isStraightLine, branchDelta] at hsl hbd
          · by_cases h2 : i = cC.length
            · -- cbz x0, +exitOff -> lands at full.length!
              subst h2
              have hget : full[cC.length] = .cbz (tempReg 0) (BitVec.ofNat 19 exitOff) := by
                simp only [full]; rw [List.getElem_append_left (by simp),
                  List.getElem_append_left (by simp), List.getElem_append_right (Nat.le_refl _)]; simp
              rw [hget] at hbd
              simp only [branchDelta, Option.some.injEq] at hbd
              rw [← hbd, hExit_int]
              refine ⟨by omega, by omega, fun hlt => by omega, fun hle => by omega⟩
            · by_cases h3 : i < cC.length + 1 + cB.length
              · -- Branch inside cB! Target lands in [0, cB.length] relative to cB, i.e. [cC.length+1, cC.length+1+cB.length].
                -- If it lands at cB.length, that is `trailer[0] = .subsImm FUEL_REG ...` which satisfies `NotGuardStart`!
                have hj : i - (cC.length + 1) < cB.length := by omega
                have hget : full[i] = cB[i - (cC.length + 1)] := by
                  simp only [full]; rw [List.getElem_append_left (by simp; omega),
                    List.getElem_append_right (by simp; omega)]; simp
                rw [hget] at hbd
                rcases hSB.branchTargets (i - (cC.length + 1)) hj d hbd with ⟨h0, hle, hng, hbk⟩
                refine ⟨by omega, by omega, ?_, ?_⟩
                · intro _
                  by_cases hlt_b : ((i - (cC.length + 1) : Nat) : Int) + d < (cB.length : Int)
                  · rcases hng hlt_b with ⟨instT, hgetT, hnsT⟩
                    refine ⟨instT, ?_, hnsT⟩
                    simp only [full]; rw [getElem?_append_left_of_lt (by simp; omega),
                      getElem?_append_right_of_ge (by simp; omega)]
                    have hidx : ((i : Int) + d).toNat - (cC.length + 1) = (((i - (cC.length + 1) : Nat) : Int) + d).toNat := by omega
                    simpa [hidx] using hgetT
                  · -- Lands right at `cC.length + 1 + cB.length` = `trailer[0] = .subsImm`!
                    have heq_end : ((i : Int) + d).toNat = cC.length + 1 + cB.length := by omega
                    rw [heq_end]
                    refine ⟨.subsImm FUEL_REG FUEL_REG 1#12 false, ?_, trivial⟩
                    simp only [full]; rw [getElem?_append_right_of_ge (by simp; omega)]
                    have hk : cC.length + 1 + cB.length - ((cC ++ ([.cbz (tempReg 0) (BitVec.ofNat 19 exitOff)] : List AArch64.Inst)) ++ cB).length = 0 := by simp; omega
                    rw [hk]; rfl
                · intro hle0
                  rcases hbk hle0 with ⟨hb2, hm2, hm1, hp1, hp1'⟩
                  refine ⟨by omega, ?_, ?_, by omega, ?_⟩
                  · simp only [full]; rw [getElem?_append_left_of_lt (by simp; omega),
                      getElem?_append_right_of_ge (by simp; omega)]
                    simpa [show i - 2 - (cC.length + 1) = i - (cC.length + 1) - 2 by omega] using hm2
                  · simp only [full]; rw [getElem?_append_left_of_lt (by simp; omega),
                      getElem?_append_right_of_ge (by simp; omega)]
                    simpa [show i - 1 - (cC.length + 1) = i - (cC.length + 1) - 1 by omega] using hm1
                  · simp only [full]; rw [getElem?_append_left_of_lt (by simp; omega),
                      getElem?_append_right_of_ge (by simp; omega)]
                    simpa [show i + 1 - (cC.length + 1) = i - (cC.length + 1) + 1 by omega] using hp1'
              · -- In trailer!
                have htr_idx : i - (cC.length + 1 + cB.length) < trailer.length := by simp [trailer]; omega
                have hget : full[i] = trailer[i - (cC.length + 1 + cB.length)] := by
                  simp only [full]; rw [List.getElem_append_right (by simp; omega)]
                  congr 1; simp [List.length_append]; omega
                rw [hget] at hbd
                have hcases : i = cC.length + 1 + cB.length ∨ i = cC.length + 1 + cB.length + 1 ∨
                              i = cC.length + 1 + cB.length + 2 ∨ i = cC.length + 1 + cB.length + 3 := by omega
                rcases hcases with rfl | rfl | rfl | rfl
                · simp [trailer, branchDelta] at hbd
                · -- bCond .le +2 -> lands on `.brk fuelTrapImm` at `cC.length + 1 + cB.length + 3`!
                  have hsub1 : cC.length + 1 + cB.length + 1 - (cC.length + 1 + cB.length) = 1 := by omega
                  simp only [hsub1, trailer, List.getElem_cons_succ, List.getElem_cons_zero,
                             branchDelta, Option.some.injEq] at hbd
                  have h2i : (2#19 : BitVec 19).toInt = 2 := by decide
                  rw [← hbd, h2i]
                  refine ⟨by omega, by omega, ?_, fun hle => by omega⟩
                  intro _
                  have heq3 : (((cC.length + 1 + cB.length + 1 : Nat) : Int) + 2).toNat = cC.length + 1 + cB.length + 3 := by omega
                  rw [heq3]
                  refine ⟨.brk fuelTrapImm, ?_, trivial⟩
                  simp only [full]; rw [getElem?_append_right_of_ge (by simp; omega)]
                  have hk : cC.length + 1 + cB.length + 3 - ((cC ++ ([.cbz (tempReg 0) (BitVec.ofNat 19 exitOff)] : List AArch64.Inst)) ++ cB).length = 3 := by simp; omega
                  rw [hk]; rfl
                · -- b (-backDist) -> lands at index `0` (`cC[0]`, NotGuardStart)!
                  have hsub2 : cC.length + 1 + cB.length + 2 - (cC.length + 1 + cB.length) = 2 := by omega
                  simp only [hsub2, trailer, List.getElem_cons_succ, List.getElem_cons_zero,
                             branchDelta, Option.some.injEq] at hbd
                  rw [← hbd, hBack_int]
                  have htgt0 : ((cC.length + 1 + cB.length + 2 : Nat) : Int) + -(backDist : Int) = 0 := by
                    simp only [backDist]; omega
                  rw [htgt0]
                  refine ⟨by omega, by omega, ?_, ?_⟩
                  · intro _
                    refine ⟨cC[0], ?_, hSC.entrySafe cC[0] (List.getElem?_eq_getElem hcC_pos)⟩
                    have h0n : (0 : Int).toNat = 0 := rfl
                    rw [h0n]
                    simp only [full]
                    rw [getElem?_append_left_of_lt (by simp; omega),
                        getElem?_append_left_of_lt (by simp),
                        getElem?_append_left_of_lt hcC_pos]
                    exact List.getElem?_eq_getElem hcC_pos
                  · intro _
                    refine ⟨by omega, ?_, ?_, by omega, ?_⟩
                    · simp only [full]; rw [getElem?_append_right_of_ge (by simp; omega)]
                      have hk : cC.length + 1 + cB.length + 2 - 2 - ((cC ++ ([.cbz (tempReg 0) (BitVec.ofNat 19 exitOff)] : List AArch64.Inst)) ++ cB).length = 0 := by
                        simp; omega
                      rw [hk]; rfl
                    · simp only [full]; rw [getElem?_append_right_of_ge (by simp; omega)]
                      have hk : cC.length + 1 + cB.length + 2 - 1 - ((cC ++ ([.cbz (tempReg 0) (BitVec.ofNat 19 exitOff)] : List AArch64.Inst)) ++ cB).length = 1 := by
                        simp; omega
                      rw [hk]; rfl
                    · simp only [full]; rw [getElem?_append_right_of_ge (by simp; omega)]
                      have hk : cC.length + 1 + cB.length + 2 + 1 - ((cC ++ ([.cbz (tempReg 0) (BitVec.ofNat 19 exitOff)] : List AArch64.Inst)) ++ cB).length = 3 := by
                        simp; omega
                      rw [hk]; rfl
                · have hsub3 : cC.length + 1 + cB.length + 3 - (cC.length + 1 + cB.length) = 3 := by omega
                  simp [hsub3, trailer, branchDelta] at hbd
        · -- entrySafe
          intro inst0 h0
          simp only [full] at h0
          rw [getElem?_append_left_of_lt (by simp; omega),
              getElem?_append_left_of_lt (by simp),
              getElem?_append_left_of_lt hcC_pos] at h0
          exact hSC.entrySafe inst0 h0

private theorem compileLocalInit_safeBlock (numParams : Nat) :
    SafeBlock (compileLocalInit numParams) := by
  suffices h : ∀ (n : Nat), n ≤ numLocalRegs →
      SafeBlock ((List.range n).map fun id =>
        if id < numParams then Inst.movReg (localReg id) (argReg id)
        else .movz (localReg id) 0#16 0#2) from h numLocalRegs (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro _; exact safeBlock_empty
  | succ m ihm =>
    intro hm
    rw [List.range_succ, List.map_append, List.map_singleton]
    apply safeBlock_append (ihm (by omega))
    have hr := reg_not_pinned_and_not_fuel (localReg_not_reserved (by omega : m < numLocalRegs))
    split
    · exact safeBlock_single_alu _ trivial rfl (by simp [Inst.movReg, writtenGprs, hr.1])
        (by simp [Inst.movReg, writtenGprs, hr.2]) rfl rfl trivial
    · exact safeBlock_single_alu _ trivial rfl (by simp [writtenGprs, hr.1])
        (by simp [writtenGprs, hr.2]) rfl rfl trivial

/-- The reference compiler never allocates a stack frame, even across a return. -/
private theorem safeBlock_layout (insts : List AArch64.Inst) (hs : SafeBlock insts) :
    let words := insts.map AArch64.encode
    (frameLayout words).prologueEnd = 0 ∧ (frameLayout words).bytes = 0 ∧
      ∀ i, (frameLayout words).depth i = 0 := by
  let words := insts.map AArch64.encode
  have hzero : ∀ w ∈ words, ∃ inst, decode w = some inst ∧ frameNext 0 inst = 0 := by
    intro w hw
    obtain ⟨inst, hi, rfl⟩ := List.mem_map.mp hw
    exact ⟨inst, decode_encInst inst, eq_of_beq (Bool.and_eq_true_iff.mp (hs.stackOrSliceMem inst hi)).2⟩
  have halloc : (frameLayout words).prologueEnd = 0 ∧ (frameLayout words).bytes = 0 := by
    unfold frameLayout
    dsimp only
    apply List.foldlRecOn words.zipIdx _ (motive := fun p : Nat × Nat => p.1 = 0 ∧ p.2 = 0)
    · exact ⟨rfl, rfl⟩
    · intro p hp wi hwi
      obtain ⟨inst, hd, hn⟩ := hzero wi.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hwi))
      simp [hd, hn, hp]
  refine ⟨halloc.1, halloc.2, ?_⟩
  intro i
  simp only [FrameLayout.depth, frameLayout, List.getElem?_toArray, List.getElem?_scanl]
  split
  · simp only [Option.getD_some]
    apply List.foldlRecOn (words.take i) _ (motive := fun d => d = 0)
    · rfl
    · intro d hd w hw
      subst d
      obtain ⟨inst, hdec, hn⟩ := hzero w (List.mem_of_mem_take hw)
      conv => lhs; whnf
      rw [hdec]
      split
      · exact halloc.2
      · rename_i he
        rw [← Option.some.inj he]
        exact hn
      · rfl
  · rfl

private theorem safeBlock_verify (insts : List AArch64.Inst) (hs : SafeBlock insts)
    (policy : VerifyPolicy) :
    let words := insts.map AArch64.encode
    0 < words.length → 4 * words.length < 2 ^ 64 → checkEntryPolicy words policy = true →
      checkAllIndices words words.length = true → verifyAarch64Blob words policy = true := by
  dsimp only
  intro hpos hlen hentry hcheck
  obtain ⟨hp, hb, hd⟩ := safeBlock_layout insts hs
  simp only [verifyAarch64Blob, hpos, hlen, decide_true, hentry, hcheck, Bool.true_and, Bool.and_true]
  -- Reduce the verifier’s frame checks at zero depth, including both sides of every edge.
  apply Bool.and_eq_true_iff.mpr
  refine ⟨?_, List.all_eq_true.mpr ?_⟩
  · simp [hb, hd]
  intro i hi
  have hi' : i < insts.length := by simpa using hi
  have hm := hs.stackOrSliceMem insts[i] (List.getElem_mem hi')
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  have hdec : (insts.map AArch64.encode).toArray[i]?.bind decode = some insts[i] := by
    simp [List.getElem?_eq_getElem hi', decode_encInst]
  conv => lhs; whnf
  simp only [hdec, hd, hb, hm.1.2, hm.2, Nat.le_refl, decide_true, Bool.true_and, ite_self]
  conv => lhs; whnf
  split
  · split <;> simp [hp, hb, hd]
  · simp [hp, hb, hd, FrameLayout.inEpilogue]

private theorem checkAllIndices_of_forall (words : List (BitVec 32))
    (h : ∀ i, i < words.length → checkInstAt words i = true) :
    checkAllIndices words words.length = true := by
  suffices hk : ∀ k, k ≤ words.length → checkAllIndices words k = true from hk words.length (Nat.le_refl _)
  intro k
  induction k with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    simp only [checkAllIndices, Bool.and_eq_true]
    exact ⟨h m (by omega), ih (by omega)⟩

private theorem safeBlock_to_checkInstAt (insts : List AArch64.Inst) (hs : SafeBlock insts)
    (hnoEndBranch : ∀ i (hi : i < insts.length) delta,
      branchDelta insts[i] = some delta → (i : Int) + delta < (insts.length : Int)) :
    ∀ i, i < (insts.map AArch64.encode).length → checkInstAt (insts.map AArch64.encode) i = true := by
  let words := insts.map AArch64.encode
  have hdec_at : ∀ (j : Nat), words[j]? = (insts[j]?).map AArch64.encode := fun _ => List.getElem?_map
  have hno_csdb : ∀ (j : Nat), (words[j]?).bind decode ≠ some .csdb := by
    intro j h
    rw [hdec_at j] at h
    cases hj : insts[j]? with
    | none => simp [hj] at h
    | some inst =>
      simp only [hj, Option.map_some, Option.bind_some, decode_encode, Option.some.injEq] at h
      have hmem := List.mem_of_getElem? hj
      have hnf := hs.noForbidden inst hmem
      rw [h] at hnf; exact hnf
  have hno_slh : ∀ j rm, isSlhGuardedAt words j rm = false := by
    intro j rm
    unfold isSlhGuardedAt
    split
    · split
      · rename_i w0 w1 w2 w3 _ _ _ hw3
        split
        · rename_i _ _ _ _ _ _ _ _ _ _ _ _ _ hd3
          exfalso
          exact hno_csdb (j - 1) (by simp [hw3, hd3])
        · rfl
      · rfl
    · rfl
  have hno_blr : ∀ j, isVerifiedHostcallBlrAt words j = false := by
    intro j
    unfold isVerifiedHostcallBlrAt isHostcallTrampolineStart
    cases hle : decide (1 ≤ j)
    · rfl
    · simp only [Bool.true_and]
      split
      · rename_i w0 w1 _ hw1
        split
        · rename_i _ _ _ _ _ hd1
          exfalso
          rw [hdec_at (j - 1 + 1)] at hw1
          cases hj : insts[j - 1 + 1]? with
          | none => simp [hj] at hw1
          | some inst =>
            simp only [hj, Option.map_some, Option.some.injEq] at hw1
            rw [← hw1, BlazeAarch64.decode_encInst, Option.some.injEq] at hd1
            have hnf := hs.noForbidden inst (List.mem_of_getElem? hj)
            rw [hd1] at hnf; exact hnf
        · rfl
      · rfl
  have hfuel_start : ∀ j,
      insts[j]? = some (.subsImm FUEL_REG FUEL_REG 1#12 false) →
      insts[j + 1]? = some (.bCond .le 2#19) →
      j + 3 < insts.length →
      insts[j + 3]? = some (.brk fuelTrapImm) →
      isFuelCheckStart words j = true := by
    intro j hj0 hj1 hj3len hj3
    unfold isFuelCheckStart isFuelTrapBranchAt
    rw [hdec_at j, hj0, hdec_at (j + 1), hj1]
    simp only [Option.map_some, decode_encode, isFuelDecInst, beq_self_eq_true, Bool.true_and]
    have h1 : (1#12 : BitVec 12).toNat = 1 := rfl
    have h2 : (2#19 : BitVec 19).toInt = 2 := by decide
    have hbounds : (0 ≤ ((j + 1 : Nat) : Int) + 2) ∧ (((j + 1 : Nat) : Int) + 2 < (words.length : Int)) := by
      simp only [words, List.length_map]; omega
    have htoNat : (((j + 1 : Nat) : Int) + 2).toNat = j + 3 := by omega
    simp only [h1, h2, hbounds.1, hbounds.2, decide_true, Bool.and_self, ↓reduceIte, htoNat,
               hdec_at (j + 3), hj3, Option.map_some, decode_encode]
    decide
  have hnot_gi : ∀ j instT, insts[j]? = some instT → NotGuardStart instT →
      isGuardInterior words j = false := by
    intro j instT hj hns
    unfold isGuardInterior
    have hbytes : (frameLayout words).bytes = 0 := (safeBlock_layout insts hs).2.1
    have hepi : (frameLayout words).inEpilogue j = false := by
      simp [FrameLayout.inEpilogue, hbytes]
    have hd1 : (1 ≤ j && isFuelCheckStart words (j - 1)) = false := by
      cases h1 : decide (1 ≤ j)
      · rfl
      · simp only [Bool.true_and, isFuelCheckStart]
        cases hw : words[j - 1]? with
        | none => rfl
        | some w =>
          cases hd : decode w with
          | none => simp [hd]
          | some inst0 =>
            simp only [hd]
            have htrap : isFuelTrapBranchAt words (j - 1 + 1) = false := by
              have hjj : j - 1 + 1 = j := by simp only [decide_eq_true_eq] at h1; omega
              rw [hjj]; unfold isFuelTrapBranchAt
              rw [hdec_at j, hj]; simp only [Option.map_some, decode_encode]
              cases instT <;> simp [NotGuardStart] at hns ⊢
            simp [htrap]
    have hd2 : isBackwardBranchAt words j = false := by
      unfold isBackwardBranchAt
      rw [hdec_at j, hj]; simp only [Option.map_some, decode_encode]
      cases instT <;> simp [NotGuardStart, branchDelta] at hns ⊢ <;> omega
    have hd3 : isVerifiedHostcallBlrAt words j = false := hno_blr j
    have hd4_step : (match words[j]? with
        | some w => match decode w with | some inst => (tenantMemOffReg inst).isSome | none => false
        | none => false) = false := by
      rw [hdec_at j, hj]; simp only [Option.map_some, decode_encode]
      cases instT <;> simp [NotGuardStart, tenantMemOffReg] at hns ⊢
    rw [hepi, hd1, hd2, hd3]
    simp only [Bool.or_eq_false_iff, Bool.false_or]
    have hkill_slh : ∀ (k : Nat),
        (match words[j + k]? with
         | some w => match decode w with
           | some inst => match tenantMemOffReg inst with
             | some rm => isSlhGuardedAt words (j + k) rm | none => false
           | none => false
         | none => false) = false := by
      intro k
      split
      · split
        · split
          · exact hno_slh (j + k) _
          · rfl
        · rfl
      · rfl
    refine ⟨⟨⟨?_, hkill_slh 1⟩, hkill_slh 2⟩, hkill_slh 3⟩
    exact hd4_step
  -- Now prove `checkInstAt words i = true` for every `i < words.length`!
  intro i hi
  change checkInstAt words i = true
  have hi' : i < insts.length := by simpa [words] using hi
  let inst := insts[i]
  have hwi : words[i]? = some (AArch64.encode inst) := by
    rw [hdec_at i, List.getElem?_eq_getElem hi']; rfl
  have hmem_i : inst ∈ insts := List.getElem_mem hi'
  have hforb : isForbiddenInstAt words i inst = false := by
    have hnf := hs.noForbidden inst hmem_i
    cases hinst : inst <;> rw [hinst] at hnf <;> simp_all [isForbiddenInstAt]
  have hallow : isAllowedMemAt words i inst = true := by
    have hmem := hs.stackOrSliceMem inst hmem_i
    simp only [Bool.and_eq_true] at hmem
    simp [isAllowedMemAt, hmem.1.1]
  have hpin : (writtenGprs inst).any isPinnedAbiReg = false := hs.noPinnedWrite inst hmem_i
  have hfuel_ok : !((writtenGprs inst).any (· == FUEL_REG) && !isFuelCheckStart words i) = true := by
    cases hwf : (writtenGprs inst).any (· == FUEL_REG) with
    | false => rfl
    | true =>
      rcases hs.fuelChecked i hi' hwf with ⟨heq, h3, h1, h3'⟩
      have hj0 : insts[i]? = some (.subsImm FUEL_REG FUEL_REG 1#12 false) := by
        rw [List.getElem?_eq_getElem hi']; exact congrArg some heq
      have hfc := hfuel_start i hj0 h1 h3 h3'
      simp [hfc]
  have htm_ok : isVerifiedTenantMemAt words i = true := by
    unfold isVerifiedTenantMemAt
    rw [hwi]; simp only [decode_encode]
    cases htm : tenantMemOffReg inst with
    | none => rfl
    | some rm =>
      rcases hs.tenantMemMasked i hi' rm htm with ⟨hne, hres, hge1, hprev⟩
      have hmg : isMaskGuardedAt words i rm = true := by
        unfold isMaskGuardedAt
        rw [ite_eq_left_iff.mpr (fun h => absurd hge1 h), hdec_at (i - 1), hprev]
        simp only [Option.map_some, decode_encode]
        change (rm == rm && (rm == SLICE_MASK_REG || SLICE_MASK_REG == SLICE_MASK_REG)) = true
        simp
      simp [bne_iff_ne, hne, hres, hmg]
  unfold checkInstAt
  rw [hwi]; dsimp only
  rw [isSvcWord_encInst, isMrsWord_encInst, BlazeAarch64.decode_encInst]
  dsimp only
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, hforb, hallow, Bool.not_true, hpin,
             Bool.false_and, htm_ok]
  have hfuel_if : ((writtenGprs inst).any (· == FUEL_REG) && !isFuelCheckStart words i) = false := by
    cases h : ((writtenGprs inst).any (· == FUEL_REG) && !isFuelCheckStart words i)
    · rfl
    · rw [h] at hfuel_ok; cases hfuel_ok
  rw [hfuel_if]; simp only [Bool.false_eq_true, ↓reduceIte]
  cases hbd : branchDelta inst with
  | none => rfl
  | some delta =>
    rcases hs.branchTargets i hi' delta hbd with ⟨h0, _, hng, hbk⟩
    have hlt_len : (i : Int) + delta < (insts.length : Int) := hnoEndBranch i hi' delta hbd
    have hlt_w : (i : Int) + delta < (words.length : Int) := by simpa [words] using hlt_len
    rcases hng hlt_len with ⟨instT, hgetT, hnsT⟩
    have hgi_f : isGuardInterior words ((i : Int) + delta).toNat = false :=
      hnot_gi ((i : Int) + delta).toNat instT hgetT hnsT
    simp only [h0, hlt_w, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true,
               ↓reduceIte, hgi_f]
    by_cases hle0 : delta ≤ 0
    · simp only [hle0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      rcases hbk hle0 with ⟨h2, hm2, hm1, hp1, hp1'⟩
      refine ⟨h2, ?_⟩
      apply hfuel_start (i - 2) hm2
      · rw [show i - 2 + 1 = i - 1 by omega]; exact hm1
      · omega
      · rw [show i - 2 + 3 = i + 1 by omega]; exact hp1'
    · simp [hle0]

/--
**Master Theorem 4 (`compileToWords_sfi_safe`)**:
UNIVERSAL SFI Binary Verification Theorem:
For EVERY `MiniBlaze` program `p` compiled to raw 32-bit AArch64 words `words`
(`compileToWords p = some words`), `BlazeAarch64.verifyAarch64Blob words .strict = true` holds!
-/
theorem compileToWords_sfi_safe (p : Program) (words : List (BitVec 32))
    (hc : compileToWords p = some words) :
    BlazeAarch64.verifyAarch64Blob words .strict = true := by
  simp only [compileToWords, Option.map_eq_some_iff] at hc
  rcases hc with ⟨insts, hprog, rfl⟩
  simp only [compileProg] at hprog
  split at hprog; case isFalse => cases hprog
  cases hBody : compileStmt p.entry.body with
  | none => simp [hBody] at hprog
  | some cBody =>
    cases hRet : compileExpr 0 p.entry.retExpr with
    | none => simp [hBody, hRet] at hprog
    | some cRet =>
      simp only [hBody, hRet] at hprog
      split at hprog; case isFalse => cases hprog
      rename_i hlen64
      simp only [Option.some.injEq] at hprog
      rw [← hprog]
      let entry : List AArch64.Inst := [.btiC, .msrSsbs false]
      let pfx := ((entry ++ compileLocalInit p.entry.numParams) ++ cBody) ++ cRet
      let full := pfx ++ [.ret LR_REG]
      have hSB_entry : SafeBlock entry :=
        safeBlock_append
          (safeBlock_single_alu .btiC trivial rfl rfl rfl rfl rfl trivial)
          (safeBlock_single_alu (.msrSsbs false) trivial rfl rfl rfl rfl rfl trivial)
      have hSB_init : SafeBlock (compileLocalInit p.entry.numParams) :=
        compileLocalInit_safeBlock p.entry.numParams
      have hSB_body : SafeBlock cBody := compileStmt_safeBlock p.entry.body cBody hBody
      have hSB_ret : SafeBlock cRet := compileExpr_safeBlock 0 p.entry.retExpr cRet hRet
      have hSB_retInst : SafeBlock [.ret LR_REG] :=
        safeBlock_single_alu (.ret LR_REG) rfl rfl rfl rfl rfl rfl trivial
      have hSB_pfx : SafeBlock pfx :=
        safeBlock_append (safeBlock_append (safeBlock_append hSB_entry hSB_init) hSB_body) hSB_ret
      have hSB_full : SafeBlock full := safeBlock_append hSB_pfx hSB_retInst
      have hnoEnd : ∀ i (hi : i < full.length) delta,
          branchDelta full[i] = some delta → (i : Int) + delta < (full.length : Int) := by
        intro i hi delta hbd
        by_cases hlt : i < pfx.length
        · have hget : full[i] = pfx[i] := List.getElem_append_left hlt
          rw [hget] at hbd
          have hle := (hSB_pfx.branchTargets i hlt delta hbd).2.1
          simp only [full, List.length_append, List.length_singleton]; omega
        · have heq : i = pfx.length := by simp only [full, List.length_append, List.length_singleton] at hi; omega
          subst heq
          have hget : full[pfx.length] = .ret LR_REG := by
            simp only [full]; rw [List.getElem_append_right (Nat.le_refl _)]; simp
          rw [hget] at hbd; simp [branchDelta] at hbd
      have hpos : 0 < (full.map AArch64.encode).length := by
        simp [full, pfx, entry]
      have hlen_w : 4 * (full.map AArch64.encode).length < 2 ^ 64 := by
        simpa [full, pfx, entry, List.length_map] using hlen64
      have hentry_pol : checkEntryPolicy (full.map AArch64.encode) .strict = true := by
        simp [full, pfx, entry, checkEntryPolicy, decode_encode]
      exact safeBlock_verify full hSB_full .strict hpos hlen_w hentry_pol
        (checkAllIndices_of_forall (full.map AArch64.encode)
          (safeBlock_to_checkInstAt full hSB_full hnoEnd))

/--
Combining `compileToWords_sfi_safe` with `verified_blob_sfi_memory_bounds` guarantees
that every address traced by a compiled program lies in the tenant slice, bounded
stack, or hostcall table. No `SVC` or `MRS` executes. The stack pointer stays in
bounds and each hostcall targets a valid table slot. Architectural execution
terminates in bounded steps.
-/
theorem compileToWords_sfi_memory_bounds
    (p : Program) (words : List (BitVec 32)) (hostcalls : HostcallTable)
    (basePc hostRetPc hostcallBase base mask len : BitVec 64) (k : Nat)
    (hc : compileToWords p = some words)
    (hk : k < 64)
    (hmask : mask = ((1#64 : BitVec 64) <<< k) - 1#64)
    (hbound : base.toNat + 2 ^ k ≤ 2 ^ 64)
    (hlen_pos : 0 < len.toNat) (hlen_le : len.toNat ≤ 2 ^ k)
    (hretOut : ∀ j, j < words.length → hostRetPc ≠ basePc + BitVec.ofNat 64 (4 * j))
    (hhostcallOut : ∀ (slot : BitVec 12) (j : Nat), j < words.length →
      hostcalls slot ≠ basePc + BitVec.ofNat 64 (4 * j))
    (s0 : AArch64.State)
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
      stepVeriArch hostcalls sEnd = none) :=
  verified_blob_sfi_memory_bounds words .strict hostcalls basePc hostRetPc hostcallBase
    base mask len k hk hmask hbound hlen_pos hlen_le hretOut hhostcallOut
    (compileToWords_sfi_safe p words hc)
    s0 hsp0 hhcBound hcode0 hpc0 hhcBase0 hbase0 hmask0 hlen0 hlr0 hfuel0

/-! ### Section 7: Concrete End-to-End Verified `MiniBlaze` Programs -/

/-- Default 4 KiB bounded linear-memory slice (`base = 0x10000`, `mask = 0xFFF = 2^12 - 1`). -/
def demoSlice : SliceConfig := ⟨0x10000#64, 0xFFF#64⟩

/-- Zero-initialized flat byte memory for concrete verification witnesses. -/
def zeroMem : BlazeAarch64.Mem := fun _ => 0#8

/--
**Concrete Program 1 (`progSumToN`)**: Iterative sum `1 + 2 + ... + N`.
```
fn sum_to_n(n: u64) -> u64 {
    let sum = 0;
    let i = 1;
    while !(n < i) {
        sum = sum + i;
        i = i + 1;
    }
    return sum;
}
```
-/
def progSumToN : Program where
  entry := {
    name := "sum_to_n"
    numParams := 1   -- v0 = n
    numLocals := 3   -- v0 = n, v1 = sum, v2 = i
    body :=
      .seq (.letBind 1 (.const 0#64))
      (.seq (.letBind 2 (.const 1#64))
        (.whileLoop (.unary .lnot (.binary .ult (.var 0) (.var 2)))
          (.seq (.assign 1 (.binary .add (.var 1) (.var 2)))
                (.assign 2 (.binary .add (.var 2) (.const 1#64))))))
    retExpr := .var 1
  }

/--
**Concrete Program 2 (`progGcd`)**: Euclidean subtraction GCD (`while (a != b) if (b < a) a -= b else b -= a`).
Exercises `while`, `if`/`else`, `sub`, `ult`, `eq`, and `lnot`.
-/
def progGcd : Program where
  entry := {
    name := "gcd"
    numParams := 2   -- v0 = a, v1 = b
    numLocals := 2
    body :=
      .whileLoop (.unary .lnot (.binary .eq (.var 0) (.var 1)))
        (.ifElse (.binary .ult (.var 1) (.var 0))
          (.assign 0 (.binary .sub (.var 0) (.var 1)))
          (.assign 1 (.binary .sub (.var 1) (.var 0))))
    retExpr := .var 0
  }

/--
**Concrete Program 3 (`progMemChecksum`)**: Linear-memory array initialization + XOR/add checksum
over `count` 64-bit elements stored in the bounded slice, writing the final checksum to offset `64`
and returning `load64(64)`. Exercises `load64`, `store64`, `while`, `shl`, `xor`, `add`, `mul`.
-/
def progMemChecksum : Program where
  entry := {
    name := "mem_checksum"
    numParams := 1   -- v0 = count
    numLocals := 4   -- v0 = count, v1 = i, v2 = acc, v3 = word
    body :=
      -- First write `mem[i * 8] = (i + 1) * 7` for `i = 0 .. count - 1`, then sum/xor them into `mem[64]`
      .seq (.letBind 1 (.const 0#64))
      (.seq (.whileLoop (.binary .ult (.var 1) (.var 0))
        (.seq (.store64 (.binary .shl (.var 1) (.const 3#64))
                        (.binary .mul (.binary .add (.var 1) (.const 1#64)) (.const 7#64)))
              (.assign 1 (.binary .add (.var 1) (.const 1#64)))))
      (.seq (.letBind 2 (.const 0#64))
      (.seq (.assign 1 (.const 0#64))
      (.seq (.whileLoop (.binary .ult (.var 1) (.var 0))
        (.seq (.letBind 3 (.load64 (.binary .shl (.var 1) (.const 3#64))))
        (.seq (.assign 2 (.binary .add (.binary .xor (.var 2) (.var 3)) (.var 3)))
              (.assign 1 (.binary .add (.var 1) (.const 1#64))))))
        (.store64 (.const 64#64) (.var 2))))))
    retExpr := .load64 (.const 64#64)
  }

/-- Compiled raw 32-bit AArch64 machine words for `progSumToN`. -/
def sumToNWords : List (BitVec 32) := (compileToWords progSumToN).getD []

/-- Compiled raw 32-bit AArch64 machine words for `progGcd`. -/
def gcdWords : List (BitVec 32) := (compileToWords progGcd).getD []

/-- Compiled raw 32-bit AArch64 machine words for `progMemChecksum`. -/
def memChecksumWords : List (BitVec 32) := (compileToWords progMemChecksum).getD []

theorem progSumToN_compiles : compileToWords progSumToN = some sumToNWords := by decide
theorem progGcd_compiles : compileToWords progGcd = some gcdWords := by decide
theorem progMemChecksum_compiles : compileToWords progMemChecksum = some memChecksumWords := by decide

/-- All 3 compiled programs pass strict zero-TCB SFI binary verification (`verifyAarch64Blob .strict`). -/
theorem progSumToN_sfi_verified : verifyAarch64Blob sumToNWords .strict = true :=
  compileToWords_sfi_safe progSumToN sumToNWords progSumToN_compiles

theorem progGcd_sfi_verified : verifyAarch64Blob gcdWords .strict = true :=
  compileToWords_sfi_safe progGcd gcdWords progGcd_compiles

theorem progMemChecksum_sfi_verified : verifyAarch64Blob memChecksumWords .strict = true :=
  compileToWords_sfi_safe progMemChecksum memChecksumWords progMemChecksum_compiles

/-- Concrete source-level evaluation witnesses (`sum(1..10) = 55`, `gcd(48, 18) = 6`, `mem_checksum(4)`). -/
theorem progSumToN_eval_10 :
    (evalProg demoSlice 30 zeroMem [10#64] progSumToN).map Prod.fst = some 55#64 := by
  decide

theorem progGcd_eval_48_18 :
    (evalProg demoSlice 30 zeroMem [48#64, 18#64] progGcd).map Prod.fst = some 6#64 := by
  decide

theorem progMemChecksum_eval_4 :
    (evalProg demoSlice 30 zeroMem [4#64] progMemChecksum).map Prod.fst = some 72#64 := by
  decide

/--
**Concrete End-to-End Raw-AArch64 Machine-Code Witness (`progSumToN`)**:
Executing the compiled raw 32-bit AArch64 words `sumToNWords` via `BlazeAarch64.stepsArch`
on `n = 10` returns `X0 = 55#64` and preserves `LR`, `SP`, and all callee-saved / SFI registers!
-/
theorem progSumToN_aarch64_e2e_10 (s0 : AArch64.State)
    (hcode0 : CodeMatches s0.code s0.pc sumToNWords)
    (harg0 : readGpr s0 (0#5) = 10#64)
    (hbase0 : readGpr s0 SLICE_BASE_REG = demoSlice.base)
    (hmask0 : readGpr s0 SLICE_MASK_REG = demoSlice.mask)
    (hmem0 : s0.mem = zeroMem)
    (htrap0 : s0.trapped = none)
    (hfuel0 : 11 ≤ (readGpr s0 FUEL_REG).toInt) :
    ∃ steps sEnd,
      BlazeAarch64.stepsArch steps s0 = some sEnd ∧
      readGpr sEnd (0#5) = 55#64 ∧
      sEnd.pc = readGpr s0 LR_REG ∧
      sEnd.sp = s0.sp := by
  cases h : evalProg demoSlice 30 zeroMem [10#64] progSumToN with
  | none =>
    have h0 := progSumToN_eval_10
    simp [h] at h0
  | some p =>
    rcases p with ⟨v, m⟩
    have hv : v = 55#64 := by
      have h0 := progSumToN_eval_10
      simpa [h] using h0
    subst hv
    have hbe : execBackEdges demoSlice 30 ⟨initialEnv [10#64], zeroMem⟩ progSumToN.entry.body = 10 := by
      decide
    rcases compileToWords_preserves_semantics demoSlice 30 zeroMem [10#64] progSumToN sumToNWords
      55#64 m progSumToN_compiles h (by decide) s0 hcode0
      (fun i hi => by
        have hi0 : i = 0 := by
          have : i < 1 := hi
          omega
        subst hi0; exact harg0)
      hbase0 hmask0 hmem0 htrap0 (by rw [hbe]; omega) with
      ⟨steps, sEnd, hrun, hret, _, hpc, hsp, _⟩
    exact ⟨steps, sEnd, hrun, hret, hpc, hsp⟩

/--
**Concrete End-to-End Raw-AArch64 Machine-Code Witness (`progGcd`)**:
Executing the compiled raw 32-bit AArch64 words `gcdWords` via `BlazeAarch64.stepsArch`
on `(48, 18)` returns `X0 = 6#64` and preserves `LR` and `SP`!
-/
theorem progGcd_aarch64_e2e_48_18 (s0 : AArch64.State)
    (hcode0 : CodeMatches s0.code s0.pc gcdWords)
    (harg0 : readGpr s0 (0#5) = 48#64)
    (harg1 : readGpr s0 (1#5) = 18#64)
    (hbase0 : readGpr s0 SLICE_BASE_REG = demoSlice.base)
    (hmask0 : readGpr s0 SLICE_MASK_REG = demoSlice.mask)
    (hmem0 : s0.mem = zeroMem)
    (htrap0 : s0.trapped = none)
    (hfuel0 : 5 ≤ (readGpr s0 FUEL_REG).toInt) :
    ∃ steps sEnd,
      BlazeAarch64.stepsArch steps s0 = some sEnd ∧
      readGpr sEnd (0#5) = 6#64 ∧
      sEnd.pc = readGpr s0 LR_REG ∧
      sEnd.sp = s0.sp := by
  cases h : evalProg demoSlice 30 zeroMem [48#64, 18#64] progGcd with
  | none =>
    have h0 := progGcd_eval_48_18
    simp [h] at h0
  | some p =>
    rcases p with ⟨v, m⟩
    have hv : v = 6#64 := by
      have h0 := progGcd_eval_48_18
      simpa [h] using h0
    subst hv
    have hbe : execBackEdges demoSlice 30 ⟨initialEnv [48#64, 18#64], zeroMem⟩ progGcd.entry.body = 4 := by
      decide
    rcases compileToWords_preserves_semantics demoSlice 30 zeroMem [48#64, 18#64] progGcd gcdWords
      6#64 m progGcd_compiles h (by decide) s0 hcode0
      (fun i hi => by
        have hlt2 : i < 2 := hi
        have hcases : i = 0 ∨ i = 1 := by omega
        rcases hcases with rfl | rfl
        · exact harg0
        · exact harg1)
      hbase0 hmask0 hmem0 htrap0 (by rw [hbe]; omega) with
      ⟨steps, sEnd, hrun, hret, _, hpc, hsp, _⟩
    exact ⟨steps, sEnd, hrun, hret, hpc, hsp⟩

/--
**Concrete End-to-End Raw-AArch64 Machine-Code Witness (`progMemChecksum`)**:
Executing the compiled raw 32-bit AArch64 words `memChecksumWords` via `BlazeAarch64.stepsArch`
on `count = 4` populates linear memory `[0x10000 .. 0x10020)`, writes the checksum to `0x10040`,
and returns `X0 = 72#64` (and `load64 sEnd.mem 0x10040 = 72#64`)!
-/
theorem progMemChecksum_aarch64_e2e_4 (s0 : AArch64.State)
    (hcode0 : CodeMatches s0.code s0.pc memChecksumWords)
    (harg0 : readGpr s0 (0#5) = 4#64)
    (hbase0 : readGpr s0 SLICE_BASE_REG = demoSlice.base)
    (hmask0 : readGpr s0 SLICE_MASK_REG = demoSlice.mask)
    (hmem0 : s0.mem = zeroMem)
    (htrap0 : s0.trapped = none)
    (hfuel0 : 9 ≤ (readGpr s0 FUEL_REG).toInt) :
    ∃ steps sEnd,
      BlazeAarch64.stepsArch steps s0 = some sEnd ∧
      readGpr sEnd (0#5) = 72#64 ∧
      load64 sEnd.mem (demoSlice.base + 64#64) = 72#64 ∧
      sEnd.pc = readGpr s0 LR_REG ∧
      sEnd.sp = s0.sp := by
  cases h : evalProg demoSlice 30 zeroMem [4#64] progMemChecksum with
  | none =>
    have h0 := progMemChecksum_eval_4
    simp [h] at h0
  | some p =>
    rcases p with ⟨v, m⟩
    have hv : v = 72#64 := by
      have h0 := progMemChecksum_eval_4
      simpa [h] using h0
    subst hv
    have hm64 : load64 m (demoSlice.base + 64#64) = 72#64 := by
      have hcheck : (evalProg demoSlice 30 zeroMem [4#64] progMemChecksum).map
          (fun res => load64 res.2 (demoSlice.base + 64#64)) = some 72#64 := by decide
      simpa [h] using hcheck
    have hbe : execBackEdges demoSlice 30 ⟨initialEnv [4#64], zeroMem⟩ progMemChecksum.entry.body = 8 := by
      decide
    rcases compileToWords_preserves_semantics demoSlice 30 zeroMem [4#64] progMemChecksum memChecksumWords
      72#64 m progMemChecksum_compiles h (by decide) s0 hcode0
      (fun i hi => by
        have hi0 : i = 0 := by
          have : i < 1 := hi
          omega
        subst hi0; exact harg0)
      hbase0 hmask0 hmem0 htrap0 (by rw [hbe]; omega) with
      ⟨steps, sEnd, hrun, hret, hmemEnd, hpc, hsp, _⟩
    exact ⟨steps, sEnd, hrun, hret, by rw [hmemEnd]; exact hm64, hpc, hsp⟩

end BlazeVerifiedBootstrap.RefCompiler
