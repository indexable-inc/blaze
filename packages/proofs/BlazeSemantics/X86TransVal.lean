import BlazeSemantics.X86_64
import BlazeSemantics.Air
import BlazeSemantics.RewriteVerify
import BlazeSemantics.TransVal

/-!
# BlazeSemantics.X86TransVal — Zero-TCB Certified AIR → x86-64 Translation Validator

Extends Blaze's Lean 4 verified translation-validation stack from AArch64 (`TransVal.lean`)
to 64-bit x86-64 (both Linux System V and Windows x64 ABIs) with zero TCB:

1. **Certified AIR → x86-64 Lowering Validator (`validateX86Lowering`)**:
   - Concrete computable checker validating that a variable-length x86-64 instruction sequence
     (`List X86_64.Inst`) and register map (`X86RegMap`) refine a Blaze `AirBlock` down to exact
     `X86_64.stepSeq` and raw encoded x86-64 machine bytes (`X86_64.encodeX86Seq` + `X86_64.stepsArch`).
   - Supports both two-address in-place x86-64 lowering (`OP rd, ry`) and non-destructive
     `MOV rd, rx; OP rd, ry` lowering, plus `LEA [base + disp32]`, `MOVABS` 64-bit constants,
     `LOAD64`/`STORE64` with `disp32`, immediate & `CL` shifts, `NOT`/`NEG`, and branchless
     `MOV + CMP + CMOVcc` across all 10 `IntCond` predicates.
   - Soundness theorems: `validateX86Lowering_sound`, `validatePassAndX86Lowering_sound`,
     `validatePassChainAndX86Lowering_sound`, and `validateX86Lowering_raw_bytes_sound`.
2. **Concrete Machine-Checked End-to-End Proofs (by `decide`!)**:
   - **Linux System V x86-64 ABI** (`RDI`, `RSI` → `RAX`): validates multi-stage AIR optimization
     (`(v0 * 8) + 0` → `v0 << 3`, `add_nuw` → `add`, `sub`, `select (ult)`) all the way down to
     exact raw x86-64 machine bytes (`example_x86_sysv_e2e_verified`, `example_x86_sysv_raw_bytes_verified`).
   - **Windows x64 ABI** (`RCX`, `RDX` → `RAX`): validates `LEA`, `IMUL`, `LOAD64`/`STORE64`
     with `disp32`, and signed `CMOVG` down to exact raw x86-64 machine bytes
     (`example_x86_win64_raw_bytes_verified`).
3. **Declarative Verified x86-64 ISel Table (`verifiedX86IselRules`, `renderBlazeX86IselTable`)**:
   - Exports all 26 certified AIR → x86-64 instruction-selection patterns as deterministic
     `#![no_std]` Blaze/Rust comptime data.

Core Lean 4 only — zero `sorry`, zero custom axioms, zero `native_decide`/`bv_decide`.
-/

namespace BlazeSemantics.X86TransVal

open BlazeLir
open BlazeAarch64 (load64 store64)
open BlazeSemantics.X86_64
open BlazeSemantics.Air
open BlazeSemantics.TransVal

/-! ### Part 1: Register Allocation Map & State Correspondence -/

/-- Register allocation map assigning each AIR SSA `ValId` to an x86-64 GPR (`RAX..R15`). -/
abbrev X86RegMap := ValId → X86_64.Reg

/-- State correspondence between AIR (`AirState`) and x86-64 (`X86_64.State`) on live SSA values. -/
def X86RegsAgree (rm : X86RegMap) (live : List ValId) (airSt : AirState) (x86St : X86_64.State) : Prop :=
  x86St.mem = airSt.mem ∧
  ∀ v ∈ live, readReg x86St (rm v) = airSt.env v

/-- Check that writing `rm dst` does not clobber any other live SSA value. -/
def x86NoClobber (rm : X86RegMap) (dst : ValId) (live : List ValId) : Bool :=
  live.all (fun v => v == dst || rm v != rm dst)

private theorem mem_of_contains {α : Type} [DecidableEq α] {xs : List α} {x : α}
    (h : xs.contains x = true) : x ∈ xs :=
  List.contains_iff_mem.mp h

private theorem readReg_writeReg_rip_other (s : X86_64.State) (r r' : X86_64.Reg)
    (v rip' : BitVec 64) (h : r' ≠ r) :
    readReg { writeReg s r v with rip := rip' } r' = readReg s r' :=
  readReg_writeReg_other s r r' v h

private theorem writeReg_writeReg_same (s : X86_64.State) (r : X86_64.Reg) (v1 v2 : BitVec 64)
    (rip1 rip2 : BitVec 64) (f1 f2 : X86_64.RFlags) :
    { writeReg { writeReg s r v1 with rip := rip1, flags := f1 } r v2 with rip := rip2, flags := f2 } =
    { writeReg s r v2 with rip := rip2, flags := f2 } := by
  simp only [writeReg]
  congr 1
  funext r'
  by_cases h : r' = r <;> simp [h]

private theorem x86RegsAgree_writeReg (rm : X86RegMap) (live : List ValId) (dst : ValId)
    (val : BitVec 64) (airSt : AirState) (x86St : X86_64.State)
    (rip' : BitVec 64) (flags' : RFlags)
    (hagree : X86RegsAgree rm live airSt x86St)
    (hnc : x86NoClobber rm dst live = true) :
    X86RegsAgree rm (dst :: live) (airSt.set dst val)
      { writeReg x86St (rm dst) val with rip := rip', flags := flags' } := by
  rcases hagree with ⟨hmem, hlive⟩
  simp only [x86NoClobber, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hnc
  refine ⟨hmem, ?_⟩
  intro v hv
  change readReg (writeReg x86St (rm dst) val) (rm v) = (airSt.set dst val).env v
  cases hv with
  | head =>
    rw [readReg_writeReg_same, AirState.set_same]
  | tail _ hv' =>
    rcases hnc v hv' with rfl | hne_reg
    · rw [readReg_writeReg_same, AirState.set_same]
    · have hne_val : v ≠ dst := fun heq => hne_reg (congrArg rm heq)
      rw [readReg_writeReg_other x86St (rm dst) (rm v) val hne_reg,
          hlive v hv', AirState.set_other airSt dst v val hne_val]

private theorem x86RegsAgree_writeReg_rip (rm : X86RegMap) (live : List ValId) (dst : ValId)
    (val : BitVec 64) (airSt : AirState) (x86St : X86_64.State) (rip' : BitVec 64)
    (hagree : X86RegsAgree rm live airSt x86St)
    (hnc : x86NoClobber rm dst live = true) :
    X86RegsAgree rm (dst :: live) (airSt.set dst val)
      { writeReg x86St (rm dst) val with rip := rip' } :=
  x86RegsAgree_writeReg rm live dst val airSt x86St rip' x86St.flags hagree hnc

/-! ### Part 2: Computable AIR → x86-64 Lowering Validator -/

/--
Computable single-instruction AIR → x86-64 lowering matcher.
Consumes the prefix of `asm` implementing `inst`, verifying register liveness, two-address
anti-aliasing (`rd != ry` before `MOV rd, rx; OP rd, ry`), and non-clobbering (`x86NoClobber`),
returning the updated `(live', asmRest)` on success.
-/
def matchX86InstLowering (rm : X86RegMap) (live : List ValId) (inst : AirInst)
    (asm : List X86_64.Inst) : Option (List ValId × List X86_64.Inst) :=
  match inst with
  | .assume _ => some (live, asm)
  | .load64 dst (.var base) =>
    match asm with
    | .load64 rd rb disp :: rest =>
      if live.contains base && x86NoClobber rm dst live &&
         rd == rm dst && rb == rm base && disp == 0#32
      then some (dst :: live, rest)
      else none
    | _ => none
  | .load64 dst (.binop .add (.var base) (.const off)) =>
    match asm with
    | .load64 rd rb disp :: rest =>
      if live.contains base && x86NoClobber rm dst live &&
         rd == rm dst && rb == rm base && disp.signExtend 64 == off
      then some (dst :: live, rest)
      else none
    | _ => none
  | .store64 (.var base) (.var val) =>
    match asm with
    | .store64 rb disp rs :: rest =>
      if live.contains base && live.contains val &&
         rb == rm base && rs == rm val && disp == 0#32
      then some (live, rest)
      else none
    | _ => none
  | .store64 (.binop .add (.var base) (.const off)) (.var val) =>
    match asm with
    | .store64 rb disp rs :: rest =>
      if live.contains base && live.contains val &&
         rb == rm base && rs == rm val && disp.signExtend 64 == off
      then some (live, rest)
      else none
    | _ => none
  | .assign dst rhs =>
    match rhs, asm with
    -- Move register
    | .var x, .movReg rd rx :: rest =>
      if live.contains x && x86NoClobber rm dst live && rd == rm dst && rx == rm x
      then some (dst :: live, rest)
      else none
    -- 64-bit constant
    | .const v, .movImm64 rd imm :: rest =>
      if x86NoClobber rm dst live && rd == rm dst && imm == v
      then some (dst :: live, rest)
      else none
    -- Unary NOT (in-place or MOV + NOT)
    | .unop .not (.var x), .notReg rd :: rest =>
      if live.contains x && x86NoClobber rm dst live && rd == rm dst && rm dst == rm x
      then some (dst :: live, rest)
      else none
    | .unop .not (.var x), .movReg rd1 rx :: .notReg rd2 :: rest =>
      if live.contains x && x86NoClobber rm dst live &&
         rd1 == rm dst && rx == rm x && rd2 == rm dst
      then some (dst :: live, rest)
      else none
    -- Unary NEG (in-place or MOV + NEG)
    | .unop .neg (.var x), .negReg rd :: rest =>
      if live.contains x && x86NoClobber rm dst live && rd == rm dst && rm dst == rm x
      then some (dst :: live, rest)
      else none
    | .unop .neg (.var x), .movReg rd1 rx :: .negReg rd2 :: rest =>
      if live.contains x && x86NoClobber rm dst live &&
         rd1 == rm dst && rx == rm x && rd2 == rm dst
      then some (dst :: live, rest)
      else none
    -- ADD reg-reg (in-place or MOV + ADD)
    | .binop .add (.var x) (.var y), .addReg rd ry :: rest =>
      if live.contains x && live.contains y && x86NoClobber rm dst live &&
         rd == rm dst && rm dst == rm x && ry == rm y
      then some (dst :: live, rest)
      else none
    | .binop .add (.var x) (.var y), .movReg rd1 rx :: .addReg rd2 ry :: rest =>
      if live.contains x && live.contains y && x86NoClobber rm dst live &&
         rd1 == rm dst && rx == rm x && rd2 == rm dst && ry == rm y && rm dst != rm y
      then some (dst :: live, rest)
      else none
    -- ADD imm32 via LEA (3-address non-destructive!), in-place ADD imm32, or MOV + ADD imm32
    | .binop .add (.var x) (.const c), .lea rd rb disp :: rest =>
      if live.contains x && x86NoClobber rm dst live &&
         rd == rm dst && rb == rm x && disp.signExtend 64 == c
      then some (dst :: live, rest)
      else none
    | .binop .add (.var x) (.const c), .addImm32 rd imm :: rest =>
      if live.contains x && x86NoClobber rm dst live &&
         rd == rm dst && rm dst == rm x && imm.signExtend 64 == c
      then some (dst :: live, rest)
      else none
    | .binop .add (.var x) (.const c), .movReg rd1 rx :: .addImm32 rd2 imm :: rest =>
      if live.contains x && x86NoClobber rm dst live &&
         rd1 == rm dst && rx == rm x && rd2 == rm dst && imm.signExtend 64 == c
      then some (dst :: live, rest)
      else none
    -- ADD_NUW reg-reg (in-place or MOV + ADD)
    | .binop .addNuw (.var x) (.var y), .addReg rd ry :: rest =>
      if live.contains x && live.contains y && x86NoClobber rm dst live &&
         rd == rm dst && rm dst == rm x && ry == rm y
      then some (dst :: live, rest)
      else none
    | .binop .addNuw (.var x) (.var y), .movReg rd1 rx :: .addReg rd2 ry :: rest =>
      if live.contains x && live.contains y && x86NoClobber rm dst live &&
         rd1 == rm dst && rx == rm x && rd2 == rm dst && ry == rm y && rm dst != rm y
      then some (dst :: live, rest)
      else none
    -- SUB reg-reg (in-place or MOV + SUB)
    | .binop .sub (.var x) (.var y), .subReg rd ry :: rest =>
      if live.contains x && live.contains y && x86NoClobber rm dst live &&
         rd == rm dst && rm dst == rm x && ry == rm y
      then some (dst :: live, rest)
      else none
    | .binop .sub (.var x) (.var y), .movReg rd1 rx :: .subReg rd2 ry :: rest =>
      if live.contains x && live.contains y && x86NoClobber rm dst live &&
         rd1 == rm dst && rx == rm x && rd2 == rm dst && ry == rm y && rm dst != rm y
      then some (dst :: live, rest)
      else none
    -- SUB imm32 (in-place or MOV + SUB imm32)
    | .binop .sub (.var x) (.const c), .subImm32 rd imm :: rest =>
      if live.contains x && x86NoClobber rm dst live &&
         rd == rm dst && rm dst == rm x && imm.signExtend 64 == c
      then some (dst :: live, rest)
      else none
    | .binop .sub (.var x) (.const c), .movReg rd1 rx :: .subImm32 rd2 imm :: rest =>
      if live.contains x && x86NoClobber rm dst live &&
         rd1 == rm dst && rx == rm x && rd2 == rm dst && imm.signExtend 64 == c
      then some (dst :: live, rest)
      else none
    -- IMUL reg-reg (in-place or MOV + IMUL)
    | .binop .mul (.var x) (.var y), .imulReg rd ry :: rest =>
      if live.contains x && live.contains y && x86NoClobber rm dst live &&
         rd == rm dst && rm dst == rm x && ry == rm y
      then some (dst :: live, rest)
      else none
    | .binop .mul (.var x) (.var y), .movReg rd1 rx :: .imulReg rd2 ry :: rest =>
      if live.contains x && live.contains y && x86NoClobber rm dst live &&
         rd1 == rm dst && rx == rm x && rd2 == rm dst && ry == rm y && rm dst != rm y
      then some (dst :: live, rest)
      else none
    -- AND reg-reg (in-place or MOV + AND)
    | .binop .and (.var x) (.var y), .andReg rd ry :: rest =>
      if live.contains x && live.contains y && x86NoClobber rm dst live &&
         rd == rm dst && rm dst == rm x && ry == rm y
      then some (dst :: live, rest)
      else none
    | .binop .and (.var x) (.var y), .movReg rd1 rx :: .andReg rd2 ry :: rest =>
      if live.contains x && live.contains y && x86NoClobber rm dst live &&
         rd1 == rm dst && rx == rm x && rd2 == rm dst && ry == rm y && rm dst != rm y
      then some (dst :: live, rest)
      else none
    -- OR reg-reg (in-place or MOV + OR)
    | .binop .or (.var x) (.var y), .orReg rd ry :: rest =>
      if live.contains x && live.contains y && x86NoClobber rm dst live &&
         rd == rm dst && rm dst == rm x && ry == rm y
      then some (dst :: live, rest)
      else none
    | .binop .or (.var x) (.var y), .movReg rd1 rx :: .orReg rd2 ry :: rest =>
      if live.contains x && live.contains y && x86NoClobber rm dst live &&
         rd1 == rm dst && rx == rm x && rd2 == rm dst && ry == rm y && rm dst != rm y
      then some (dst :: live, rest)
      else none
    -- XOR reg-reg (in-place or MOV + XOR)
    | .binop .xor (.var x) (.var y), .xorReg rd ry :: rest =>
      if live.contains x && live.contains y && x86NoClobber rm dst live &&
         rd == rm dst && rm dst == rm x && ry == rm y
      then some (dst :: live, rest)
      else none
    | .binop .xor (.var x) (.var y), .movReg rd1 rx :: .xorReg rd2 ry :: rest =>
      if live.contains x && live.contains y && x86NoClobber rm dst live &&
         rd1 == rm dst && rx == rm x && rd2 == rm dst && ry == rm y && rm dst != rm y
      then some (dst :: live, rest)
      else none
    -- SHL imm8 (in-place or MOV + SHL imm8)
    | .binop .shl (.var x) (.const c), .shlImm rd imm8 :: rest =>
      if live.contains x && x86NoClobber rm dst live &&
         rd == rm dst && rm dst == rm x && imm8.toNat % 64 == c.toNat % 64
      then some (dst :: live, rest)
      else none
    | .binop .shl (.var x) (.const c), .movReg rd1 rx :: .shlImm rd2 imm8 :: rest =>
      if live.contains x && x86NoClobber rm dst live &&
         rd1 == rm dst && rx == rm x && rd2 == rm dst && imm8.toNat % 64 == c.toNat % 64
      then some (dst :: live, rest)
      else none
    -- SHR imm8 (in-place or MOV + SHR imm8)
    | .binop .lshr (.var x) (.const c), .shrImm rd imm8 :: rest =>
      if live.contains x && x86NoClobber rm dst live &&
         rd == rm dst && rm dst == rm x && imm8.toNat % 64 == c.toNat % 64
      then some (dst :: live, rest)
      else none
    | .binop .lshr (.var x) (.const c), .movReg rd1 rx :: .shrImm rd2 imm8 :: rest =>
      if live.contains x && x86NoClobber rm dst live &&
         rd1 == rm dst && rx == rm x && rd2 == rm dst && imm8.toNat % 64 == c.toNat % 64
      then some (dst :: live, rest)
      else none
    -- SAR imm8 (in-place or MOV + SAR imm8)
    | .binop .ashr (.var x) (.const c), .sarImm rd imm8 :: rest =>
      if live.contains x && x86NoClobber rm dst live &&
         rd == rm dst && rm dst == rm x && imm8.toNat % 64 == c.toNat % 64
      then some (dst :: live, rest)
      else none
    | .binop .ashr (.var x) (.const c), .movReg rd1 rx :: .sarImm rd2 imm8 :: rest =>
      if live.contains x && x86NoClobber rm dst live &&
         rd1 == rm dst && rx == rm x && rd2 == rm dst && imm8.toNat % 64 == c.toNat % 64
      then some (dst :: live, rest)
      else none
    -- SHL by CL (in-place or MOV + SHL CL)
    | .binop .shl (.var x) (.var y), .shlCl rd :: rest =>
      if live.contains x && live.contains y && x86NoClobber rm dst live &&
         rd == rm dst && rm dst == rm x && rm y == RCX
      then some (dst :: live, rest)
      else none
    | .binop .shl (.var x) (.var y), .movReg rd1 rx :: .shlCl rd2 :: rest =>
      if live.contains x && live.contains y && x86NoClobber rm dst live &&
         rd1 == rm dst && rx == rm x && rd2 == rm dst && rm y == RCX && rm dst != RCX
      then some (dst :: live, rest)
      else none
    -- SHR by CL (in-place or MOV + SHR CL)
    | .binop .lshr (.var x) (.var y), .shrCl rd :: rest =>
      if live.contains x && live.contains y && x86NoClobber rm dst live &&
         rd == rm dst && rm dst == rm x && rm y == RCX
      then some (dst :: live, rest)
      else none
    | .binop .lshr (.var x) (.var y), .movReg rd1 rx :: .shrCl rd2 :: rest =>
      if live.contains x && live.contains y && x86NoClobber rm dst live &&
         rd1 == rm dst && rx == rm x && rd2 == rm dst && rm y == RCX && rm dst != RCX
      then some (dst :: live, rest)
      else none
    -- SAR by CL (in-place or MOV + SAR CL)
    | .binop .ashr (.var x) (.var y), .sarCl rd :: rest =>
      if live.contains x && live.contains y && x86NoClobber rm dst live &&
         rd == rm dst && rm dst == rm x && rm y == RCX
      then some (dst :: live, rest)
      else none
    | .binop .ashr (.var x) (.var y), .movReg rd1 rx :: .sarCl rd2 :: rest =>
      if live.contains x && live.contains y && x86NoClobber rm dst live &&
         rd1 == rm dst && rx == rm x && rd2 == rm dst && rm y == RCX && rm dst != RCX
      then some (dst :: live, rest)
      else none
    -- Branchless SELECT via MOV rd, rf; CMP ra, rb; CMOVcc rd, rt
    | .select (.cmp c (.var a) (.var b)) (.var t) (.var f),
      .movReg rd1 rf :: .cmpReg ra rb :: .cmov cond rd2 rt :: rest =>
      if live.contains a && live.contains b && live.contains t && live.contains f &&
         x86NoClobber rm dst live &&
         rd1 == rm dst && rf == rm f &&
         ra == rm a && rb == rm b &&
         cond == intCondToX86 c && rd2 == rm dst && rt == rm t &&
         rm dst != rm a && rm dst != rm b && rm dst != rm t
      then some (dst :: live, rest)
      else none
    | _, _ => none
  | _ => none

/-- Match a full list of AIR instructions against an x86-64 instruction list. -/
def matchX86InstsLowering (rm : X86RegMap) :
    List ValId → List AirInst → List X86_64.Inst → Option (List ValId)
  | live, [], [] => some live
  | live, inst :: rest, asm =>
    match matchX86InstLowering rm live inst asm with
    | none => none
    | some (live', asm') => matchX86InstsLowering rm live' rest asm'
  | _, [], _ :: _ => none

/--
**Computable AIR → x86-64 Lowering Translation Validator (`validateX86Lowering`)**.
Returns `true` iff `asm` is a formally certified x86-64 lowering of `air` under register map
`rm`, returning in `retReg` (e.g. `RAX` on both Linux System V and Windows x64), starting from
live inputs `liveIn`.
-/
def validateX86Lowering (air : AirBlock) (asm : List X86_64.Inst) (rm : X86RegMap)
    (retReg : X86_64.Reg) (liveIn : List ValId) : Bool :=
  match matchX86InstsLowering rm liveIn air.insts asm with
  | none => false
  | some liveOut =>
    match air.term with
    | .ret (.var r) => liveOut.contains r && rm r == retReg
    | _ => false

/--
**x86-64 Lowering Refinement Specification (`X86LoweringRefines`)**:
Whenever `air` terminates cleanly with `.ok (retVal, airMem')` from an initial `airSt`
agreeing with `x86St` on `liveIn`, stepping `x86St` through `asm` via `X86_64.stepSeq`
succeeds and leaves `retVal` in `retReg` and exact `airMem'` in memory.
-/
def X86LoweringRefines (air : AirBlock) (asm : List X86_64.Inst) (rm : X86RegMap)
    (retReg : X86_64.Reg) (liveIn : List ValId) : Prop :=
  ∀ (airSt : AirState) (x86St : X86_64.State),
    X86RegsAgree rm liveIn airSt x86St →
    ∀ (retVal : BitVec 64) (airMem' : ByteMem),
      execAirBlock air airSt = .ok (retVal, airMem') →
      ∃ x86St', X86_64.stepSeq x86St asm = some x86St' ∧
        readReg x86St' retReg = retVal ∧
        x86St'.mem = airMem'

/-! ### Part 3: Soundness Proof of `validateX86Lowering` (Zero `sorry`!) -/

private theorem matchX86InstLowering_sound
    (rm : X86RegMap) (live live' : List ValId) (inst : AirInst) (asm asm' : List X86_64.Inst)
    (hm : matchX86InstLowering rm live inst asm = some (live', asm')) :
    ∃ consumed, asm = consumed ++ asm' ∧
      ∀ (airSt airSt' : AirState) (x86St : X86_64.State),
        X86RegsAgree rm live airSt x86St →
        execAirInst airSt inst = .ok airSt' →
        ∃ x86St', X86_64.stepSeq x86St consumed = some x86St' ∧
          X86RegsAgree rm live' airSt' x86St' := by
  cases inst with
  | checkedBounds _ _ => simp [matchX86InstLowering] at hm
  | assume cond =>
    simp only [matchX86InstLowering, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    refine ⟨[], rfl, ?_⟩
    intro airSt airSt' x86St hagree hexec
    simp only [execAirInst] at hexec
    cases hc : evalExpr airSt.env cond with
    | ub => simp [hc] at hexec
    | trap => simp [hc] at hexec
    | ok vc =>
      simp only [hc, Outcome.bind_ok] at hexec
      split at hexec
      · cases hexec
      · cases hexec
        exact ⟨x86St, rfl, hagree⟩
  | load64 dst addr =>
    cases addr with
    | var base =>
      cases asm with
      | nil => simp [matchX86InstLowering] at hm
      | cons a rest =>
        cases a with
        | load64 rd rb disp =>
          simp only [matchX86InstLowering] at hm
          split at hm
          · rename_i hcond
            simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            rcases hcond with ⟨⟨⟨⟨hbase, hnc⟩, hrd⟩, hrb⟩, hdisp⟩
            subst hrd; subst hrb; subst hdisp
            refine ⟨[.load64 (rm dst) (rm base) 0#32], rfl, ?_⟩
            intro airSt airSt' x86St hagree hexec
            simp only [execAirInst, evalExpr, Outcome.bind_ok, Outcome.ok.injEq] at hexec
            subst hexec
            have hstep := step_load64 x86St (rm dst) (rm base) 0#32
            have hzero : (0#32 : BitVec 32).signExtend 64 = 0#64 := rfl
            rw [hzero, BitVec.add_zero, hagree.2 base (mem_of_contains hbase), hagree.1] at hstep
            exact ⟨_, by rw [stepSeq_cons, hstep]; rfl,
              x86RegsAgree_writeReg_rip rm live dst (load64 airSt.mem (airSt.env base))
                airSt x86St _ hagree hnc⟩
          · cases hm
        | _ => simp [matchX86InstLowering] at hm
    | binop op l r =>
      cases op with
      | add =>
        cases l with
        | var base =>
          cases r with
          | const off =>
            cases asm with
            | nil => simp [matchX86InstLowering] at hm
            | cons a rest =>
              cases a with
              | load64 rd rb disp =>
                simp only [matchX86InstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨hbase, hnc⟩, hrd⟩, hrb⟩, hdisp⟩
                  subst hrd; subst hrb; subst hdisp
                  refine ⟨[.load64 (rm dst) (rm base) disp], rfl, ?_⟩
                  intro airSt airSt' x86St hagree hexec
                  simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                  subst hexec
                  have hstep := step_load64 x86St (rm dst) (rm base) disp
                  rw [hagree.2 base (mem_of_contains hbase), hagree.1] at hstep
                  exact ⟨_, by rw [stepSeq_cons, hstep]; rfl,
                    x86RegsAgree_writeReg_rip rm live dst
                      (load64 airSt.mem (airSt.env base + disp.signExtend 64))
                      airSt x86St _ hagree hnc⟩
                · cases hm
              | _ => simp [matchX86InstLowering] at hm
          | _ => simp [matchX86InstLowering] at hm
        | _ => simp [matchX86InstLowering] at hm
      | _ => simp [matchX86InstLowering] at hm
    | _ => simp [matchX86InstLowering] at hm
  | store64 addr val =>
    cases val with
    | var v =>
      cases addr with
      | var base =>
        cases asm with
        | nil => simp [matchX86InstLowering] at hm
        | cons a rest =>
          cases a with
          | store64 rb disp rs =>
            simp only [matchX86InstLowering] at hm
            split at hm
            · rename_i hcond
              simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              rcases hcond with ⟨⟨⟨⟨hbase, hval⟩, hrb⟩, hrs⟩, hdisp⟩
              subst hrb; subst hrs; subst hdisp
              refine ⟨[.store64 (rm base) 0#32 (rm v)], rfl, ?_⟩
              intro airSt airSt' x86St hagree hexec
              simp only [execAirInst, evalExpr, Outcome.bind_ok, Outcome.ok.injEq] at hexec
              subst hexec
              have hstep := step_store64 x86St (rm base) 0#32 (rm v)
              have hzero : (0#32 : BitVec 32).signExtend 64 = 0#64 := rfl
              rw [hzero, BitVec.add_zero, hagree.2 base (mem_of_contains hbase),
                  hagree.2 v (mem_of_contains hval), hagree.1] at hstep
              refine ⟨_, by rw [stepSeq_cons, hstep]; rfl, ?_⟩
              exact ⟨rfl, hagree.2⟩
            · cases hm
          | _ => simp [matchX86InstLowering] at hm
      | binop op l r =>
        cases op with
        | add =>
          cases l with
          | var base =>
            cases r with
            | const off =>
              cases asm with
              | nil => simp [matchX86InstLowering] at hm
              | cons a rest =>
                cases a with
                | store64 rb disp rs =>
                  simp only [matchX86InstLowering] at hm
                  split at hm
                  · rename_i hcond
                    simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                    rcases hcond with ⟨⟨⟨⟨hbase, hval⟩, hrb⟩, hrs⟩, hdisp⟩
                    subst hrb; subst hrs; subst hdisp
                    refine ⟨[.store64 (rm base) disp (rm v)], rfl, ?_⟩
                    intro airSt airSt' x86St hagree hexec
                    simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                    subst hexec
                    have hstep := step_store64 x86St (rm base) disp (rm v)
                    rw [hagree.2 base (mem_of_contains hbase),
                        hagree.2 v (mem_of_contains hval), hagree.1] at hstep
                    refine ⟨_, by rw [stepSeq_cons, hstep]; rfl, ?_⟩
                    exact ⟨rfl, hagree.2⟩
                  · cases hm
                | _ => simp [matchX86InstLowering] at hm
            | _ => simp [matchX86InstLowering] at hm
          | _ => simp [matchX86InstLowering] at hm
        | _ => simp [matchX86InstLowering] at hm
      | _ => simp [matchX86InstLowering] at hm
    | _ => simp [matchX86InstLowering] at hm
  | assign dst rhs =>
    cases rhs with
    | var x =>
      cases asm with
      | nil => simp [matchX86InstLowering] at hm
      | cons a rest =>
        cases a with
        | movReg rd rx =>
          simp only [matchX86InstLowering] at hm
          split at hm
          · rename_i hcond
            simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            rcases hcond with ⟨⟨⟨hx, hnc⟩, hrd⟩, hrx⟩
            subst hrd; subst hrx
            refine ⟨[.movReg (rm dst) (rm x)], rfl, ?_⟩
            intro airSt airSt' x86St hagree hexec
            simp only [execAirInst, evalExpr, Outcome.bind_ok, Outcome.ok.injEq] at hexec
            subst hexec
            have hstep := step_movReg x86St (rm dst) (rm x)
            rw [hagree.2 x (mem_of_contains hx)] at hstep
            exact ⟨_, by rw [stepSeq_cons, hstep]; rfl,
              x86RegsAgree_writeReg_rip rm live dst (airSt.env x) airSt x86St _ hagree hnc⟩
          · cases hm
        | _ => simp [matchX86InstLowering] at hm
    | const v =>
      cases asm with
      | nil => simp [matchX86InstLowering] at hm
      | cons a rest =>
        cases a with
        | movImm64 rd imm =>
          simp only [matchX86InstLowering] at hm
          split at hm
          · rename_i hcond
            simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            rcases hcond with ⟨⟨hnc, hrd⟩, himm⟩
            subst hrd; subst himm
            refine ⟨[.movImm64 (rm dst) imm], rfl, ?_⟩
            intro airSt airSt' x86St hagree hexec
            simp only [execAirInst, evalExpr, Outcome.bind_ok, Outcome.ok.injEq] at hexec
            subst hexec
            exact ⟨_, by rw [stepSeq_cons, step_movImm64]; rfl,
              x86RegsAgree_writeReg_rip rm live dst imm airSt x86St _ hagree hnc⟩
          · cases hm
        | _ => simp [matchX86InstLowering] at hm
    | cmp _ _ _ | assume _ _ => simp [matchX86InstLowering] at hm
    | unop op arg =>
      cases arg with
      | var x =>
        cases op with
        | zext _ | trunc _ => simp [matchX86InstLowering] at hm
        | not =>
          cases asm with
          | nil => simp [matchX86InstLowering] at hm
          | cons i1 rest1 =>
            cases i1 with
            | notReg rd =>
              simp only [matchX86InstLowering] at hm
              split at hm
              · rename_i hcond
                simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                rcases hcond with ⟨⟨⟨hx, hnc⟩, hrd⟩, hdx⟩
                subst hrd
                refine ⟨[.notReg (rm dst)], rfl, ?_⟩
                intro airSt airSt' x86St hagree hexec
                simp only [execAirInst, evalExpr, evalUnOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                subst hexec
                have hstep := step_notReg x86St (rm dst)
                rw [hdx, hagree.2 x (mem_of_contains hx)] at hstep
                rw [← hdx] at hstep
                exact ⟨_, by rw [stepSeq_cons, hstep]; rfl,
                  x86RegsAgree_writeReg_rip rm live dst (~~~airSt.env x) airSt x86St _ hagree hnc⟩
              · cases hm
            | movReg rd1 rx =>
              cases rest1 with
              | nil => simp [matchX86InstLowering] at hm
              | cons i2 rest =>
                cases i2 with
                | notReg rd2 =>
                  simp only [matchX86InstLowering] at hm
                  split at hm
                  · rename_i hcond
                    simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                    rcases hcond with ⟨⟨⟨⟨hx, hnc⟩, hrd1⟩, hrx⟩, hrd2⟩
                    subst hrd1; subst hrx; subst hrd2
                    refine ⟨[.movReg (rm dst) (rm x), .notReg (rm dst)], rfl, ?_⟩
                    intro airSt airSt' x86St hagree hexec
                    simp only [execAirInst, evalExpr, evalUnOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                    subst hexec
                    have hseq : stepSeq x86St [.movReg (rm dst) (rm x), .notReg (rm dst)] =
                        some { writeReg x86St (rm dst) (~~~airSt.env x) with
                               rip := x86St.rip + 3#64 + 3#64, flags := x86St.flags } := by
                      simp only [stepSeq_cons, stepSeq_nil, step_movReg, step_notReg, Option.bind_some]
                      rw [hagree.2 x (mem_of_contains hx)]
                      have hr : readReg { writeReg x86St (rm dst) (airSt.env x) with rip := x86St.rip + 3#64 } (rm dst) = airSt.env x :=
                        readReg_writeReg_same x86St (rm dst) _
                      rw [hr]
                      congr 1
                      exact writeReg_writeReg_same x86St (rm dst) _ _ _ _ x86St.flags x86St.flags
                    exact ⟨_, hseq,
                      x86RegsAgree_writeReg rm live dst (~~~airSt.env x) airSt x86St _ _ hagree hnc⟩
                  · cases hm
                | _ => simp [matchX86InstLowering] at hm
            | _ => simp [matchX86InstLowering] at hm
        | neg =>
          cases asm with
          | nil => simp [matchX86InstLowering] at hm
          | cons i1 rest1 =>
            cases i1 with
            | negReg rd =>
              simp only [matchX86InstLowering] at hm
              split at hm
              · rename_i hcond
                simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                rcases hcond with ⟨⟨⟨hx, hnc⟩, hrd⟩, hdx⟩
                subst hrd
                refine ⟨[.negReg (rm dst)], rfl, ?_⟩
                intro airSt airSt' x86St hagree hexec
                simp only [execAirInst, evalExpr, evalUnOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                subst hexec
                have hstep := step_negReg x86St (rm dst)
                rw [hdx, hagree.2 x (mem_of_contains hx)] at hstep
                rw [← hdx] at hstep
                exact ⟨_, by rw [stepSeq_cons, hstep]; rfl,
                  x86RegsAgree_writeReg rm live dst (-airSt.env x) airSt x86St _ _ hagree hnc⟩
              · cases hm
            | movReg rd1 rx =>
              cases rest1 with
              | nil => simp [matchX86InstLowering] at hm
              | cons i2 rest =>
                cases i2 with
                | negReg rd2 =>
                  simp only [matchX86InstLowering] at hm
                  split at hm
                  · rename_i hcond
                    simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                    rcases hcond with ⟨⟨⟨⟨hx, hnc⟩, hrd1⟩, hrx⟩, hrd2⟩
                    subst hrd1; subst hrx; subst hrd2
                    refine ⟨[.movReg (rm dst) (rm x), .negReg (rm dst)], rfl, ?_⟩
                    intro airSt airSt' x86St hagree hexec
                    simp only [execAirInst, evalExpr, evalUnOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                    subst hexec
                    have hseq : stepSeq x86St [.movReg (rm dst) (rm x), .negReg (rm dst)] =
                        some { writeReg x86St (rm dst) (-airSt.env x) with
                               rip := x86St.rip + 3#64 + 3#64, flags := subFlags 0#64 (airSt.env x) } := by
                      simp only [stepSeq_cons, stepSeq_nil, step_movReg, step_negReg, Option.bind_some]
                      rw [hagree.2 x (mem_of_contains hx)]
                      have hr : readReg { writeReg x86St (rm dst) (airSt.env x) with rip := x86St.rip + 3#64 } (rm dst) = airSt.env x :=
                        readReg_writeReg_same x86St (rm dst) _
                      rw [hr]
                      congr 1
                      exact writeReg_writeReg_same x86St (rm dst) _ _ _ _ x86St.flags _
                    exact ⟨_, hseq,
                      x86RegsAgree_writeReg rm live dst (-airSt.env x) airSt x86St _ _ hagree hnc⟩
                  · cases hm
                | _ => simp [matchX86InstLowering] at hm
            | _ => simp [matchX86InstLowering] at hm
      | _ => simp [matchX86InstLowering] at hm
    | select cond tVal fVal =>
      cases cond with
      | cmp c aExpr bExpr =>
        cases aExpr with
        | var a =>
          cases bExpr with
          | var b =>
            cases tVal with
            | var t =>
              cases fVal with
              | var f =>
                cases asm with
                | nil => simp [matchX86InstLowering] at hm
                | cons i1 rest1 =>
                  cases i1 with
                  | movReg rd1 rf =>
                    cases rest1 with
                    | nil => simp [matchX86InstLowering] at hm
                    | cons i2 rest2 =>
                      cases i2 with
                      | cmpReg ra rb =>
                        cases rest2 with
                        | nil => simp [matchX86InstLowering] at hm
                        | cons i3 rest =>
                          cases i3 with
                          | cmov condX rd2 rt =>
                            simp only [matchX86InstLowering] at hm
                            split at hm
                            · rename_i hcond
                              simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
                              rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, ht⟩, hf⟩, hnc⟩, hrd1⟩, hrf⟩, hra⟩, hrb⟩, hcx⟩, hrd2⟩, hrt⟩, hda⟩, hdb⟩, hdt⟩
                              subst hrd1; subst hrf; subst hra; subst hrb; subst hcx; subst hrd2; subst hrt
                              refine ⟨[.movReg (rm dst) (rm f), .cmpReg (rm a) (rm b), .cmov (intCondToX86 c) (rm dst) (rm t)], rfl, ?_⟩
                              intro airSt airSt' x86St hagree hexec
                              simp only [execAirInst, evalExpr, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                              subst hexec
                              have hseq := stepSeq_mov_cmp_cmov x86St (rm dst) (rm a) (rm b) (rm t) (rm f) c hda hdb hdt
                              rw [hagree.2 a (mem_of_contains ha),
                                  hagree.2 b (mem_of_contains hb),
                                  hagree.2 t (mem_of_contains ht),
                                  hagree.2 f (mem_of_contains hf)] at hseq
                              have hite :
                                  (if (if evalIntCond c (airSt.env a) (airSt.env b) then 1#64 else 0#64) != 0#64
                                   then airSt.env t else airSt.env f) =
                                  (if evalIntCond c (airSt.env a) (airSt.env b)
                                   then airSt.env t else airSt.env f) := by
                                cases evalIntCond c (airSt.env a) (airSt.env b) <;> rfl
                              rw [hite]
                              exact ⟨_, hseq,
                                x86RegsAgree_writeReg rm live dst
                                  (if evalIntCond c (airSt.env a) (airSt.env b) then airSt.env t else airSt.env f)
                                  airSt x86St _ _ hagree hnc⟩
                            · cases hm
                          | _ => simp [matchX86InstLowering] at hm
                      | _ => simp [matchX86InstLowering] at hm
                  | _ => simp [matchX86InstLowering] at hm
              | _ => simp [matchX86InstLowering] at hm
            | _ => simp [matchX86InstLowering] at hm
          | _ => simp [matchX86InstLowering] at hm
        | _ => simp [matchX86InstLowering] at hm
      | _ => simp [matchX86InstLowering] at hm
    | binop op l r =>
      cases l with
      | var x =>
        cases op with
        | add =>
          cases r with
          | var y =>
            cases asm with
            | nil => simp [matchX86InstLowering] at hm
            | cons i1 rest1 =>
              cases i1 with
              | addReg rd ry =>
                simp only [matchX86InstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd⟩, hdx⟩, hry⟩
                  subst hrd; subst hry
                  refine ⟨[.addReg (rm dst) (rm y)], rfl, ?_⟩
                  intro airSt airSt' x86St hagree hexec
                  simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                  subst hexec
                  have hstep := step_addReg x86St (rm dst) (rm y)
                  have hrx : readReg x86St (rm dst) = airSt.env x := by rw [hdx]; exact hagree.2 x (mem_of_contains hx)
                  rw [hrx, hagree.2 y (mem_of_contains hy)] at hstep
                  exact ⟨_, by rw [stepSeq_cons, hstep]; rfl,
                    x86RegsAgree_writeReg rm live dst (airSt.env x + airSt.env y) airSt x86St _ _ hagree hnc⟩
                · cases hm
              | movReg rd1 rx =>
                cases rest1 with
                | nil => simp [matchX86InstLowering] at hm
                | cons i2 rest =>
                  cases i2 with
                  | addReg rd2 ry =>
                    simp only [matchX86InstLowering] at hm
                    split at hm
                    · rename_i hcond
                      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
                      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd1⟩, hrx⟩, hrd2⟩, hry⟩, hdy⟩
                      subst hrd1; subst hrx; subst hrd2; subst hry
                      refine ⟨[.movReg (rm dst) (rm x), .addReg (rm dst) (rm y)], rfl, ?_⟩
                      intro airSt airSt' x86St hagree hexec
                      simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                      subst hexec
                      have hseq : stepSeq x86St [.movReg (rm dst) (rm x), .addReg (rm dst) (rm y)] =
                          some { writeReg x86St (rm dst) (airSt.env x + airSt.env y) with
                                 rip := x86St.rip + 3#64 + 3#64, flags := addFlags (airSt.env x) (airSt.env y) } := by
                        simp only [stepSeq_cons, stepSeq_nil, step_movReg, step_addReg, Option.bind_some]
                        rw [hagree.2 x (mem_of_contains hx)]
                        have h1 : readReg { writeReg x86St (rm dst) (airSt.env x) with rip := x86St.rip + 3#64 } (rm dst) = airSt.env x :=
                          readReg_writeReg_same x86St (rm dst) _
                        have h2 : readReg { writeReg x86St (rm dst) (airSt.env x) with rip := x86St.rip + 3#64 } (rm y) = airSt.env y := by
                          rw [readReg_writeReg_rip_other x86St (rm dst) (rm y) _ _ hdy.symm, hagree.2 y (mem_of_contains hy)]
                        rw [h1, h2]
                        congr 1
                        exact writeReg_writeReg_same x86St (rm dst) _ _ _ _ x86St.flags _
                      exact ⟨_, hseq,
                        x86RegsAgree_writeReg rm live dst (airSt.env x + airSt.env y) airSt x86St _ _ hagree hnc⟩
                    · cases hm
                  | _ => simp [matchX86InstLowering] at hm
              | _ => simp [matchX86InstLowering] at hm
          | const c =>
            cases asm with
            | nil => simp [matchX86InstLowering] at hm
            | cons i1 rest1 =>
              cases i1 with
              | lea rd rb disp =>
                simp only [matchX86InstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨hx, hnc⟩, hrd⟩, hrb⟩, hdisp⟩
                  subst hrd; subst hrb; subst hdisp
                  refine ⟨[.lea (rm dst) (rm x) disp], rfl, ?_⟩
                  intro airSt airSt' x86St hagree hexec
                  simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                  subst hexec
                  have hstep := step_lea x86St (rm dst) (rm x) disp
                  rw [hagree.2 x (mem_of_contains hx)] at hstep
                  exact ⟨_, by rw [stepSeq_cons, hstep]; rfl,
                    x86RegsAgree_writeReg_rip rm live dst (airSt.env x + disp.signExtend 64) airSt x86St _ hagree hnc⟩
                · cases hm
              | addImm32 rd imm =>
                simp only [matchX86InstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨hx, hnc⟩, hrd⟩, hdx⟩, himm⟩
                  subst hrd; subst himm
                  refine ⟨[.addImm32 (rm dst) imm], rfl, ?_⟩
                  intro airSt airSt' x86St hagree hexec
                  simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                  subst hexec
                  have hstep := step_addImm32 x86St (rm dst) imm
                  have hrx : readReg x86St (rm dst) = airSt.env x := by rw [hdx]; exact hagree.2 x (mem_of_contains hx)
                  rw [hrx] at hstep
                  exact ⟨_, by rw [stepSeq_cons, hstep]; rfl,
                    x86RegsAgree_writeReg rm live dst (airSt.env x + imm.signExtend 64) airSt x86St _ _ hagree hnc⟩
                · cases hm
              | movReg rd1 rx =>
                cases rest1 with
                | nil => simp [matchX86InstLowering] at hm
                | cons i2 rest =>
                  cases i2 with
                  | addImm32 rd2 imm =>
                    simp only [matchX86InstLowering] at hm
                    split at hm
                    · rename_i hcond
                      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                      rcases hcond with ⟨⟨⟨⟨⟨hx, hnc⟩, hrd1⟩, hrx⟩, hrd2⟩, himm⟩
                      subst hrd1; subst hrx; subst hrd2; subst himm
                      refine ⟨[.movReg (rm dst) (rm x), .addImm32 (rm dst) imm], rfl, ?_⟩
                      intro airSt airSt' x86St hagree hexec
                      simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                      subst hexec
                      have hseq : stepSeq x86St [.movReg (rm dst) (rm x), .addImm32 (rm dst) imm] =
                          some { writeReg x86St (rm dst) (airSt.env x + imm.signExtend 64) with
                                 rip := x86St.rip + 3#64 + 7#64, flags := addFlags (airSt.env x) (imm.signExtend 64) } := by
                        simp only [stepSeq_cons, stepSeq_nil, step_movReg, step_addImm32, Option.bind_some]
                        rw [hagree.2 x (mem_of_contains hx)]
                        have h1 : readReg { writeReg x86St (rm dst) (airSt.env x) with rip := x86St.rip + 3#64 } (rm dst) = airSt.env x :=
                          readReg_writeReg_same x86St (rm dst) _
                        rw [h1]
                        congr 1
                        exact writeReg_writeReg_same x86St (rm dst) _ _ _ _ x86St.flags _
                      exact ⟨_, hseq,
                        x86RegsAgree_writeReg rm live dst (airSt.env x + imm.signExtend 64) airSt x86St _ _ hagree hnc⟩
                    · cases hm
                  | _ => simp [matchX86InstLowering] at hm
              | _ => simp [matchX86InstLowering] at hm
          | _ => simp [matchX86InstLowering] at hm
        | addNuw =>
          cases r with
          | var y =>
            cases asm with
            | nil => simp [matchX86InstLowering] at hm
            | cons i1 rest1 =>
              cases i1 with
              | addReg rd ry =>
                simp only [matchX86InstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd⟩, hdx⟩, hry⟩
                  subst hrd; subst hry
                  refine ⟨[.addReg (rm dst) (rm y)], rfl, ?_⟩
                  intro airSt airSt' x86St hagree hexec
                  simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok] at hexec
                  split at hexec
                  · simp only [Outcome.bind_ok, Outcome.ok.injEq] at hexec; subst hexec
                    have hstep := step_addReg x86St (rm dst) (rm y)
                    have hrx : readReg x86St (rm dst) = airSt.env x := by rw [hdx]; exact hagree.2 x (mem_of_contains hx)
                    rw [hrx, hagree.2 y (mem_of_contains hy)] at hstep
                    exact ⟨_, by rw [stepSeq_cons, hstep]; rfl,
                      x86RegsAgree_writeReg rm live dst (airSt.env x + airSt.env y) airSt x86St _ _ hagree hnc⟩
                  · cases hexec
                · cases hm
              | movReg rd1 rx =>
                cases rest1 with
                | nil => simp [matchX86InstLowering] at hm
                | cons i2 rest =>
                  cases i2 with
                  | addReg rd2 ry =>
                    simp only [matchX86InstLowering] at hm
                    split at hm
                    · rename_i hcond
                      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
                      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd1⟩, hrx⟩, hrd2⟩, hry⟩, hdy⟩
                      subst hrd1; subst hrx; subst hrd2; subst hry
                      refine ⟨[.movReg (rm dst) (rm x), .addReg (rm dst) (rm y)], rfl, ?_⟩
                      intro airSt airSt' x86St hagree hexec
                      simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok] at hexec
                      split at hexec
                      · simp only [Outcome.bind_ok, Outcome.ok.injEq] at hexec; subst hexec
                        have hseq : stepSeq x86St [.movReg (rm dst) (rm x), .addReg (rm dst) (rm y)] =
                            some { writeReg x86St (rm dst) (airSt.env x + airSt.env y) with
                                   rip := x86St.rip + 3#64 + 3#64, flags := addFlags (airSt.env x) (airSt.env y) } := by
                          simp only [stepSeq_cons, stepSeq_nil, step_movReg, step_addReg, Option.bind_some]
                          rw [hagree.2 x (mem_of_contains hx)]
                          have h1 : readReg { writeReg x86St (rm dst) (airSt.env x) with rip := x86St.rip + 3#64 } (rm dst) = airSt.env x :=
                            readReg_writeReg_same x86St (rm dst) _
                          have h2 : readReg { writeReg x86St (rm dst) (airSt.env x) with rip := x86St.rip + 3#64 } (rm y) = airSt.env y := by
                            rw [readReg_writeReg_rip_other x86St (rm dst) (rm y) _ _ hdy.symm, hagree.2 y (mem_of_contains hy)]
                          rw [h1, h2]
                          congr 1
                          exact writeReg_writeReg_same x86St (rm dst) _ _ _ _ x86St.flags _
                        exact ⟨_, hseq,
                          x86RegsAgree_writeReg rm live dst (airSt.env x + airSt.env y) airSt x86St _ _ hagree hnc⟩
                      · cases hexec
                    · cases hm
                  | _ => simp [matchX86InstLowering] at hm
              | _ => simp [matchX86InstLowering] at hm
          | _ => simp [matchX86InstLowering] at hm
        | sub =>
          cases r with
          | var y =>
            cases asm with
            | nil => simp [matchX86InstLowering] at hm
            | cons i1 rest1 =>
              cases i1 with
              | subReg rd ry =>
                simp only [matchX86InstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd⟩, hdx⟩, hry⟩
                  subst hrd; subst hry
                  refine ⟨[.subReg (rm dst) (rm y)], rfl, ?_⟩
                  intro airSt airSt' x86St hagree hexec
                  simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                  subst hexec
                  have hstep := step_subReg x86St (rm dst) (rm y)
                  have hrx : readReg x86St (rm dst) = airSt.env x := by rw [hdx]; exact hagree.2 x (mem_of_contains hx)
                  rw [hrx, hagree.2 y (mem_of_contains hy)] at hstep
                  exact ⟨_, by rw [stepSeq_cons, hstep]; rfl,
                    x86RegsAgree_writeReg rm live dst (airSt.env x - airSt.env y) airSt x86St _ _ hagree hnc⟩
                · cases hm
              | movReg rd1 rx =>
                cases rest1 with
                | nil => simp [matchX86InstLowering] at hm
                | cons i2 rest =>
                  cases i2 with
                  | subReg rd2 ry =>
                    simp only [matchX86InstLowering] at hm
                    split at hm
                    · rename_i hcond
                      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
                      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd1⟩, hrx⟩, hrd2⟩, hry⟩, hdy⟩
                      subst hrd1; subst hrx; subst hrd2; subst hry
                      refine ⟨[.movReg (rm dst) (rm x), .subReg (rm dst) (rm y)], rfl, ?_⟩
                      intro airSt airSt' x86St hagree hexec
                      simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                      subst hexec
                      have hseq : stepSeq x86St [.movReg (rm dst) (rm x), .subReg (rm dst) (rm y)] =
                          some { writeReg x86St (rm dst) (airSt.env x - airSt.env y) with
                                 rip := x86St.rip + 3#64 + 3#64, flags := subFlags (airSt.env x) (airSt.env y) } := by
                        simp only [stepSeq_cons, stepSeq_nil, step_movReg, step_subReg, Option.bind_some]
                        rw [hagree.2 x (mem_of_contains hx)]
                        have h1 : readReg { writeReg x86St (rm dst) (airSt.env x) with rip := x86St.rip + 3#64 } (rm dst) = airSt.env x :=
                          readReg_writeReg_same x86St (rm dst) _
                        have h2 : readReg { writeReg x86St (rm dst) (airSt.env x) with rip := x86St.rip + 3#64 } (rm y) = airSt.env y := by
                          rw [readReg_writeReg_rip_other x86St (rm dst) (rm y) _ _ hdy.symm, hagree.2 y (mem_of_contains hy)]
                        rw [h1, h2]
                        congr 1
                        exact writeReg_writeReg_same x86St (rm dst) _ _ _ _ x86St.flags _
                      exact ⟨_, hseq,
                        x86RegsAgree_writeReg rm live dst (airSt.env x - airSt.env y) airSt x86St _ _ hagree hnc⟩
                    · cases hm
                  | _ => simp [matchX86InstLowering] at hm
              | _ => simp [matchX86InstLowering] at hm
          | const c =>
            cases asm with
            | nil => simp [matchX86InstLowering] at hm
            | cons i1 rest1 =>
              cases i1 with
              | subImm32 rd imm =>
                simp only [matchX86InstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨hx, hnc⟩, hrd⟩, hdx⟩, himm⟩
                  subst hrd; subst himm
                  refine ⟨[.subImm32 (rm dst) imm], rfl, ?_⟩
                  intro airSt airSt' x86St hagree hexec
                  simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                  subst hexec
                  have hstep := step_subImm32 x86St (rm dst) imm
                  have hrx : readReg x86St (rm dst) = airSt.env x := by rw [hdx]; exact hagree.2 x (mem_of_contains hx)
                  rw [hrx] at hstep
                  exact ⟨_, by rw [stepSeq_cons, hstep]; rfl,
                    x86RegsAgree_writeReg rm live dst (airSt.env x - imm.signExtend 64) airSt x86St _ _ hagree hnc⟩
                · cases hm
              | movReg rd1 rx =>
                cases rest1 with
                | nil => simp [matchX86InstLowering] at hm
                | cons i2 rest =>
                  cases i2 with
                  | subImm32 rd2 imm =>
                    simp only [matchX86InstLowering] at hm
                    split at hm
                    · rename_i hcond
                      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                      rcases hcond with ⟨⟨⟨⟨⟨hx, hnc⟩, hrd1⟩, hrx⟩, hrd2⟩, himm⟩
                      subst hrd1; subst hrx; subst hrd2; subst himm
                      refine ⟨[.movReg (rm dst) (rm x), .subImm32 (rm dst) imm], rfl, ?_⟩
                      intro airSt airSt' x86St hagree hexec
                      simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                      subst hexec
                      have hseq : stepSeq x86St [.movReg (rm dst) (rm x), .subImm32 (rm dst) imm] =
                          some { writeReg x86St (rm dst) (airSt.env x - imm.signExtend 64) with
                                 rip := x86St.rip + 3#64 + 7#64, flags := subFlags (airSt.env x) (imm.signExtend 64) } := by
                        simp only [stepSeq_cons, stepSeq_nil, step_movReg, step_subImm32, Option.bind_some]
                        rw [hagree.2 x (mem_of_contains hx)]
                        have h1 : readReg { writeReg x86St (rm dst) (airSt.env x) with rip := x86St.rip + 3#64 } (rm dst) = airSt.env x :=
                          readReg_writeReg_same x86St (rm dst) _
                        rw [h1]
                        congr 1
                        exact writeReg_writeReg_same x86St (rm dst) _ _ _ _ x86St.flags _
                      exact ⟨_, hseq,
                        x86RegsAgree_writeReg rm live dst (airSt.env x - imm.signExtend 64) airSt x86St _ _ hagree hnc⟩
                    · cases hm
                  | _ => simp [matchX86InstLowering] at hm
              | _ => simp [matchX86InstLowering] at hm
          | _ => simp [matchX86InstLowering] at hm
        | mul =>
          cases r with
          | var y =>
            cases asm with
            | nil => simp [matchX86InstLowering] at hm
            | cons i1 rest1 =>
              cases i1 with
              | imulReg rd ry =>
                simp only [matchX86InstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd⟩, hdx⟩, hry⟩
                  subst hrd; subst hry
                  refine ⟨[.imulReg (rm dst) (rm y)], rfl, ?_⟩
                  intro airSt airSt' x86St hagree hexec
                  simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                  subst hexec
                  have hstep := step_imulReg x86St (rm dst) (rm y)
                  have hrx : readReg x86St (rm dst) = airSt.env x := by rw [hdx]; exact hagree.2 x (mem_of_contains hx)
                  rw [hrx, hagree.2 y (mem_of_contains hy)] at hstep
                  exact ⟨_, by rw [stepSeq_cons, hstep]; rfl,
                    x86RegsAgree_writeReg rm live dst (airSt.env x * airSt.env y) airSt x86St _ _ hagree hnc⟩
                · cases hm
              | movReg rd1 rx =>
                cases rest1 with
                | nil => simp [matchX86InstLowering] at hm
                | cons i2 rest =>
                  cases i2 with
                  | imulReg rd2 ry =>
                    simp only [matchX86InstLowering] at hm
                    split at hm
                    · rename_i hcond
                      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
                      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd1⟩, hrx⟩, hrd2⟩, hry⟩, hdy⟩
                      subst hrd1; subst hrx; subst hrd2; subst hry
                      refine ⟨[.movReg (rm dst) (rm x), .imulReg (rm dst) (rm y)], rfl, ?_⟩
                      intro airSt airSt' x86St hagree hexec
                      simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                      subst hexec
                      let ov := (airSt.env x * airSt.env y).toInt != (airSt.env x).toInt * (airSt.env y).toInt
                      have hseq : stepSeq x86St [.movReg (rm dst) (rm x), .imulReg (rm dst) (rm y)] =
                          some { writeReg x86St (rm dst) (airSt.env x * airSt.env y) with
                                 rip := x86St.rip + 3#64 + 4#64, flags := ⟨x86St.flags.zf, ov, x86St.flags.sf, ov⟩ } := by
                        simp only [stepSeq_cons, stepSeq_nil, step_movReg, step_imulReg, Option.bind_some]
                        rw [hagree.2 x (mem_of_contains hx)]
                        have h1 : readReg { writeReg x86St (rm dst) (airSt.env x) with rip := x86St.rip + 3#64 } (rm dst) = airSt.env x :=
                          readReg_writeReg_same x86St (rm dst) _
                        have h2 : readReg { writeReg x86St (rm dst) (airSt.env x) with rip := x86St.rip + 3#64 } (rm y) = airSt.env y := by
                          rw [readReg_writeReg_rip_other x86St (rm dst) (rm y) _ _ hdy.symm, hagree.2 y (mem_of_contains hy)]
                        rw [h1, h2]
                        congr 1
                        exact writeReg_writeReg_same x86St (rm dst) _ _ _ _ x86St.flags _
                      exact ⟨_, hseq,
                        x86RegsAgree_writeReg rm live dst (airSt.env x * airSt.env y) airSt x86St _ _ hagree hnc⟩
                    · cases hm
                  | _ => simp [matchX86InstLowering] at hm
              | _ => simp [matchX86InstLowering] at hm
          | _ => simp [matchX86InstLowering] at hm
        | and =>
          cases r with
          | var y =>
            cases asm with
            | nil => simp [matchX86InstLowering] at hm
            | cons i1 rest1 =>
              cases i1 with
              | andReg rd ry =>
                simp only [matchX86InstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd⟩, hdx⟩, hry⟩
                  subst hrd; subst hry
                  refine ⟨[.andReg (rm dst) (rm y)], rfl, ?_⟩
                  intro airSt airSt' x86St hagree hexec
                  simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                  subst hexec
                  have hstep := step_andReg x86St (rm dst) (rm y)
                  have hrx : readReg x86St (rm dst) = airSt.env x := by rw [hdx]; exact hagree.2 x (mem_of_contains hx)
                  rw [hrx, hagree.2 y (mem_of_contains hy)] at hstep
                  exact ⟨_, by rw [stepSeq_cons, hstep]; rfl,
                    x86RegsAgree_writeReg rm live dst (airSt.env x &&& airSt.env y) airSt x86St _ _ hagree hnc⟩
                · cases hm
              | movReg rd1 rx =>
                cases rest1 with
                | nil => simp [matchX86InstLowering] at hm
                | cons i2 rest =>
                  cases i2 with
                  | andReg rd2 ry =>
                    simp only [matchX86InstLowering] at hm
                    split at hm
                    · rename_i hcond
                      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
                      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd1⟩, hrx⟩, hrd2⟩, hry⟩, hdy⟩
                      subst hrd1; subst hrx; subst hrd2; subst hry
                      refine ⟨[.movReg (rm dst) (rm x), .andReg (rm dst) (rm y)], rfl, ?_⟩
                      intro airSt airSt' x86St hagree hexec
                      simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                      subst hexec
                      have hseq : stepSeq x86St [.movReg (rm dst) (rm x), .andReg (rm dst) (rm y)] =
                          some { writeReg x86St (rm dst) (airSt.env x &&& airSt.env y) with
                                 rip := x86St.rip + 3#64 + 3#64, flags := logicFlags (airSt.env x &&& airSt.env y) } := by
                        simp only [stepSeq_cons, stepSeq_nil, step_movReg, step_andReg, Option.bind_some]
                        rw [hagree.2 x (mem_of_contains hx)]
                        have h1 : readReg { writeReg x86St (rm dst) (airSt.env x) with rip := x86St.rip + 3#64 } (rm dst) = airSt.env x :=
                          readReg_writeReg_same x86St (rm dst) _
                        have h2 : readReg { writeReg x86St (rm dst) (airSt.env x) with rip := x86St.rip + 3#64 } (rm y) = airSt.env y := by
                          rw [readReg_writeReg_rip_other x86St (rm dst) (rm y) _ _ hdy.symm, hagree.2 y (mem_of_contains hy)]
                        rw [h1, h2]
                        congr 1
                        exact writeReg_writeReg_same x86St (rm dst) _ _ _ _ x86St.flags _
                      exact ⟨_, hseq,
                        x86RegsAgree_writeReg rm live dst (airSt.env x &&& airSt.env y) airSt x86St _ _ hagree hnc⟩
                    · cases hm
                  | _ => simp [matchX86InstLowering] at hm
              | _ => simp [matchX86InstLowering] at hm
          | _ => simp [matchX86InstLowering] at hm
        | or =>
          cases r with
          | var y =>
            cases asm with
            | nil => simp [matchX86InstLowering] at hm
            | cons i1 rest1 =>
              cases i1 with
              | orReg rd ry =>
                simp only [matchX86InstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd⟩, hdx⟩, hry⟩
                  subst hrd; subst hry
                  refine ⟨[.orReg (rm dst) (rm y)], rfl, ?_⟩
                  intro airSt airSt' x86St hagree hexec
                  simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                  subst hexec
                  have hstep := step_orReg x86St (rm dst) (rm y)
                  have hrx : readReg x86St (rm dst) = airSt.env x := by rw [hdx]; exact hagree.2 x (mem_of_contains hx)
                  rw [hrx, hagree.2 y (mem_of_contains hy)] at hstep
                  exact ⟨_, by rw [stepSeq_cons, hstep]; rfl,
                    x86RegsAgree_writeReg rm live dst (airSt.env x ||| airSt.env y) airSt x86St _ _ hagree hnc⟩
                · cases hm
              | movReg rd1 rx =>
                cases rest1 with
                | nil => simp [matchX86InstLowering] at hm
                | cons i2 rest =>
                  cases i2 with
                  | orReg rd2 ry =>
                    simp only [matchX86InstLowering] at hm
                    split at hm
                    · rename_i hcond
                      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
                      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd1⟩, hrx⟩, hrd2⟩, hry⟩, hdy⟩
                      subst hrd1; subst hrx; subst hrd2; subst hry
                      refine ⟨[.movReg (rm dst) (rm x), .orReg (rm dst) (rm y)], rfl, ?_⟩
                      intro airSt airSt' x86St hagree hexec
                      simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                      subst hexec
                      have hseq : stepSeq x86St [.movReg (rm dst) (rm x), .orReg (rm dst) (rm y)] =
                          some { writeReg x86St (rm dst) (airSt.env x ||| airSt.env y) with
                                 rip := x86St.rip + 3#64 + 3#64, flags := logicFlags (airSt.env x ||| airSt.env y) } := by
                        simp only [stepSeq_cons, stepSeq_nil, step_movReg, step_orReg, Option.bind_some]
                        rw [hagree.2 x (mem_of_contains hx)]
                        have h1 : readReg { writeReg x86St (rm dst) (airSt.env x) with rip := x86St.rip + 3#64 } (rm dst) = airSt.env x :=
                          readReg_writeReg_same x86St (rm dst) _
                        have h2 : readReg { writeReg x86St (rm dst) (airSt.env x) with rip := x86St.rip + 3#64 } (rm y) = airSt.env y := by
                          rw [readReg_writeReg_rip_other x86St (rm dst) (rm y) _ _ hdy.symm, hagree.2 y (mem_of_contains hy)]
                        rw [h1, h2]
                        congr 1
                        exact writeReg_writeReg_same x86St (rm dst) _ _ _ _ x86St.flags _
                      exact ⟨_, hseq,
                        x86RegsAgree_writeReg rm live dst (airSt.env x ||| airSt.env y) airSt x86St _ _ hagree hnc⟩
                    · cases hm
                  | _ => simp [matchX86InstLowering] at hm
              | _ => simp [matchX86InstLowering] at hm
          | _ => simp [matchX86InstLowering] at hm
        | xor =>
          cases r with
          | var y =>
            cases asm with
            | nil => simp [matchX86InstLowering] at hm
            | cons i1 rest1 =>
              cases i1 with
              | xorReg rd ry =>
                simp only [matchX86InstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd⟩, hdx⟩, hry⟩
                  subst hrd; subst hry
                  refine ⟨[.xorReg (rm dst) (rm y)], rfl, ?_⟩
                  intro airSt airSt' x86St hagree hexec
                  simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                  subst hexec
                  have hstep := step_xorReg x86St (rm dst) (rm y)
                  have hrx : readReg x86St (rm dst) = airSt.env x := by rw [hdx]; exact hagree.2 x (mem_of_contains hx)
                  rw [hrx, hagree.2 y (mem_of_contains hy)] at hstep
                  exact ⟨_, by rw [stepSeq_cons, hstep]; rfl,
                    x86RegsAgree_writeReg rm live dst (airSt.env x ^^^ airSt.env y) airSt x86St _ _ hagree hnc⟩
                · cases hm
              | movReg rd1 rx =>
                cases rest1 with
                | nil => simp [matchX86InstLowering] at hm
                | cons i2 rest =>
                  cases i2 with
                  | xorReg rd2 ry =>
                    simp only [matchX86InstLowering] at hm
                    split at hm
                    · rename_i hcond
                      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
                      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd1⟩, hrx⟩, hrd2⟩, hry⟩, hdy⟩
                      subst hrd1; subst hrx; subst hrd2; subst hry
                      refine ⟨[.movReg (rm dst) (rm x), .xorReg (rm dst) (rm y)], rfl, ?_⟩
                      intro airSt airSt' x86St hagree hexec
                      simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                      subst hexec
                      have hseq : stepSeq x86St [.movReg (rm dst) (rm x), .xorReg (rm dst) (rm y)] =
                          some { writeReg x86St (rm dst) (airSt.env x ^^^ airSt.env y) with
                                 rip := x86St.rip + 3#64 + 3#64, flags := logicFlags (airSt.env x ^^^ airSt.env y) } := by
                        simp only [stepSeq_cons, stepSeq_nil, step_movReg, step_xorReg, Option.bind_some]
                        rw [hagree.2 x (mem_of_contains hx)]
                        have h1 : readReg { writeReg x86St (rm dst) (airSt.env x) with rip := x86St.rip + 3#64 } (rm dst) = airSt.env x :=
                          readReg_writeReg_same x86St (rm dst) _
                        have h2 : readReg { writeReg x86St (rm dst) (airSt.env x) with rip := x86St.rip + 3#64 } (rm y) = airSt.env y := by
                          rw [readReg_writeReg_rip_other x86St (rm dst) (rm y) _ _ hdy.symm, hagree.2 y (mem_of_contains hy)]
                        rw [h1, h2]
                        congr 1
                        exact writeReg_writeReg_same x86St (rm dst) _ _ _ _ x86St.flags _
                      exact ⟨_, hseq,
                        x86RegsAgree_writeReg rm live dst (airSt.env x ^^^ airSt.env y) airSt x86St _ _ hagree hnc⟩
                    · cases hm
                  | _ => simp [matchX86InstLowering] at hm
              | _ => simp [matchX86InstLowering] at hm
          | _ => simp [matchX86InstLowering] at hm
        | shl =>
          cases r with
          | const c =>
            cases asm with
            | nil => simp [matchX86InstLowering] at hm
            | cons i1 rest1 =>
              cases i1 with
              | shlImm rd imm8 =>
                simp only [matchX86InstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨hx, hnc⟩, hrd⟩, hdx⟩, hamt⟩
                  subst hrd
                  refine ⟨[.shlImm (rm dst) imm8], rfl, ?_⟩
                  intro airSt airSt' x86St hagree hexec
                  simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                  subst hexec
                  have hstep := step_shlImm x86St (rm dst) imm8
                  have hrx : readReg x86St (rm dst) = airSt.env x := by rw [hdx]; exact hagree.2 x (mem_of_contains hx)
                  rw [hrx, hamt] at hstep
                  exact ⟨_, by rw [stepSeq_cons, hstep]; rfl,
                    x86RegsAgree_writeReg rm live dst (airSt.env x <<< (c.toNat % 64)) airSt x86St _ _ hagree hnc⟩
                · cases hm
              | movReg rd1 rx =>
                cases rest1 with
                | nil => simp [matchX86InstLowering] at hm
                | cons i2 rest =>
                  cases i2 with
                  | shlImm rd2 imm8 =>
                    simp only [matchX86InstLowering] at hm
                    split at hm
                    · rename_i hcond
                      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                      rcases hcond with ⟨⟨⟨⟨⟨hx, hnc⟩, hrd1⟩, hrx⟩, hrd2⟩, hamt⟩
                      subst hrd1; subst hrx; subst hrd2
                      refine ⟨[.movReg (rm dst) (rm x), .shlImm (rm dst) imm8], rfl, ?_⟩
                      intro airSt airSt' x86St hagree hexec
                      simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                      subst hexec
                      have hseq : stepSeq x86St [.movReg (rm dst) (rm x), .shlImm (rm dst) imm8] =
                          some { writeReg x86St (rm dst) (airSt.env x <<< (c.toNat % 64)) with
                                 rip := x86St.rip + 3#64 + 4#64,
                                 flags := shlFlags x86St.flags (airSt.env x) (c.toNat % 64) } := by
                        simp only [stepSeq_cons, stepSeq_nil, step_movReg, step_shlImm, Option.bind_some]
                        rw [hagree.2 x (mem_of_contains hx)]
                        have h1 : readReg { writeReg x86St (rm dst) (airSt.env x) with rip := x86St.rip + 3#64 } (rm dst) = airSt.env x :=
                          readReg_writeReg_same x86St (rm dst) _
                        rw [h1, hamt]
                        congr 1
                        exact writeReg_writeReg_same x86St (rm dst) _ _ _ _ x86St.flags _
                      exact ⟨_, hseq,
                        x86RegsAgree_writeReg rm live dst (airSt.env x <<< (c.toNat % 64)) airSt x86St _ _ hagree hnc⟩
                    · cases hm
                  | _ => simp [matchX86InstLowering] at hm
              | _ => simp [matchX86InstLowering] at hm
          | var y =>
            cases asm with
            | nil => simp [matchX86InstLowering] at hm
            | cons i1 rest1 =>
              cases i1 with
              | shlCl rd =>
                simp only [matchX86InstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd⟩, hdx⟩, hyc⟩
                  subst hrd
                  refine ⟨[.shlCl (rm dst)], rfl, ?_⟩
                  intro airSt airSt' x86St hagree hexec
                  simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                  subst hexec
                  have hstep := step_shlCl x86St (rm dst)
                  have hrx : readReg x86St (rm dst) = airSt.env x := by rw [hdx]; exact hagree.2 x (mem_of_contains hx)
                  have hrcx : readReg x86St RCX = airSt.env y := by rw [← hyc]; exact hagree.2 y (mem_of_contains hy)
                  rw [hrx, hrcx] at hstep
                  exact ⟨_, by rw [stepSeq_cons, hstep]; rfl,
                    x86RegsAgree_writeReg rm live dst (airSt.env x <<< ((airSt.env y).toNat % 64)) airSt x86St _ _ hagree hnc⟩
                · cases hm
              | movReg rd1 rx =>
                cases rest1 with
                | nil => simp [matchX86InstLowering] at hm
                | cons i2 rest =>
                  cases i2 with
                  | shlCl rd2 =>
                    simp only [matchX86InstLowering] at hm
                    split at hm
                    · rename_i hcond
                      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
                      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd1⟩, hrx⟩, hrd2⟩, hyc⟩, hdc⟩
                      subst hrd1; subst hrx; subst hrd2
                      refine ⟨[.movReg (rm dst) (rm x), .shlCl (rm dst)], rfl, ?_⟩
                      intro airSt airSt' x86St hagree hexec
                      simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                      subst hexec
                      have hseq : stepSeq x86St [.movReg (rm dst) (rm x), .shlCl (rm dst)] =
                          some { writeReg x86St (rm dst) (airSt.env x <<< ((airSt.env y).toNat % 64)) with
                                 rip := x86St.rip + 3#64 + 3#64,
                                 flags := shlFlags x86St.flags (airSt.env x) ((airSt.env y).toNat % 64) } := by
                        simp only [stepSeq_cons, stepSeq_nil, step_movReg, step_shlCl, Option.bind_some]
                        rw [hagree.2 x (mem_of_contains hx)]
                        have h1 : readReg { writeReg x86St (rm dst) (airSt.env x) with rip := x86St.rip + 3#64 } (rm dst) = airSt.env x :=
                          readReg_writeReg_same x86St (rm dst) _
                        have h2 : readReg { writeReg x86St (rm dst) (airSt.env x) with rip := x86St.rip + 3#64 } RCX = airSt.env y := by
                          rw [readReg_writeReg_rip_other x86St (rm dst) RCX _ _ hdc.symm, ← hyc, hagree.2 y (mem_of_contains hy)]
                        rw [h1, h2]
                        congr 1
                        exact writeReg_writeReg_same x86St (rm dst) _ _ _ _ x86St.flags _
                      exact ⟨_, hseq,
                        x86RegsAgree_writeReg rm live dst (airSt.env x <<< ((airSt.env y).toNat % 64)) airSt x86St _ _ hagree hnc⟩
                    · cases hm
                  | _ => simp [matchX86InstLowering] at hm
              | _ => simp [matchX86InstLowering] at hm
          | _ => simp [matchX86InstLowering] at hm
        | lshr =>
          cases r with
          | const c =>
            cases asm with
            | nil => simp [matchX86InstLowering] at hm
            | cons i1 rest1 =>
              cases i1 with
              | shrImm rd imm8 =>
                simp only [matchX86InstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨hx, hnc⟩, hrd⟩, hdx⟩, hamt⟩
                  subst hrd
                  refine ⟨[.shrImm (rm dst) imm8], rfl, ?_⟩
                  intro airSt airSt' x86St hagree hexec
                  simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                  subst hexec
                  have hstep := step_shrImm x86St (rm dst) imm8
                  have hrx : readReg x86St (rm dst) = airSt.env x := by rw [hdx]; exact hagree.2 x (mem_of_contains hx)
                  rw [hrx, hamt] at hstep
                  exact ⟨_, by rw [stepSeq_cons, hstep]; rfl,
                    x86RegsAgree_writeReg rm live dst (airSt.env x >>> (c.toNat % 64)) airSt x86St _ _ hagree hnc⟩
                · cases hm
              | movReg rd1 rx =>
                cases rest1 with
                | nil => simp [matchX86InstLowering] at hm
                | cons i2 rest =>
                  cases i2 with
                  | shrImm rd2 imm8 =>
                    simp only [matchX86InstLowering] at hm
                    split at hm
                    · rename_i hcond
                      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                      rcases hcond with ⟨⟨⟨⟨⟨hx, hnc⟩, hrd1⟩, hrx⟩, hrd2⟩, hamt⟩
                      subst hrd1; subst hrx; subst hrd2
                      refine ⟨[.movReg (rm dst) (rm x), .shrImm (rm dst) imm8], rfl, ?_⟩
                      intro airSt airSt' x86St hagree hexec
                      simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                      subst hexec
                      have hseq : stepSeq x86St [.movReg (rm dst) (rm x), .shrImm (rm dst) imm8] =
                          some { writeReg x86St (rm dst) (airSt.env x >>> (c.toNat % 64)) with
                                 rip := x86St.rip + 3#64 + 4#64,
                                 flags := shrFlags x86St.flags (airSt.env x) (c.toNat % 64) } := by
                        simp only [stepSeq_cons, stepSeq_nil, step_movReg, step_shrImm, Option.bind_some]
                        rw [hagree.2 x (mem_of_contains hx)]
                        have h1 : readReg { writeReg x86St (rm dst) (airSt.env x) with rip := x86St.rip + 3#64 } (rm dst) = airSt.env x :=
                          readReg_writeReg_same x86St (rm dst) _
                        rw [h1, hamt]
                        congr 1
                        exact writeReg_writeReg_same x86St (rm dst) _ _ _ _ x86St.flags _
                      exact ⟨_, hseq,
                        x86RegsAgree_writeReg rm live dst (airSt.env x >>> (c.toNat % 64)) airSt x86St _ _ hagree hnc⟩
                    · cases hm
                  | _ => simp [matchX86InstLowering] at hm
              | _ => simp [matchX86InstLowering] at hm
          | var y =>
            cases asm with
            | nil => simp [matchX86InstLowering] at hm
            | cons i1 rest1 =>
              cases i1 with
              | shrCl rd =>
                simp only [matchX86InstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd⟩, hdx⟩, hyc⟩
                  subst hrd
                  refine ⟨[.shrCl (rm dst)], rfl, ?_⟩
                  intro airSt airSt' x86St hagree hexec
                  simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                  subst hexec
                  have hstep := step_shrCl x86St (rm dst)
                  have hrx : readReg x86St (rm dst) = airSt.env x := by rw [hdx]; exact hagree.2 x (mem_of_contains hx)
                  have hrcx : readReg x86St RCX = airSt.env y := by rw [← hyc]; exact hagree.2 y (mem_of_contains hy)
                  rw [hrx, hrcx] at hstep
                  exact ⟨_, by rw [stepSeq_cons, hstep]; rfl,
                    x86RegsAgree_writeReg rm live dst (airSt.env x >>> ((airSt.env y).toNat % 64)) airSt x86St _ _ hagree hnc⟩
                · cases hm
              | movReg rd1 rx =>
                cases rest1 with
                | nil => simp [matchX86InstLowering] at hm
                | cons i2 rest =>
                  cases i2 with
                  | shrCl rd2 =>
                    simp only [matchX86InstLowering] at hm
                    split at hm
                    · rename_i hcond
                      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
                      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd1⟩, hrx⟩, hrd2⟩, hyc⟩, hdc⟩
                      subst hrd1; subst hrx; subst hrd2
                      refine ⟨[.movReg (rm dst) (rm x), .shrCl (rm dst)], rfl, ?_⟩
                      intro airSt airSt' x86St hagree hexec
                      simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                      subst hexec
                      have hseq : stepSeq x86St [.movReg (rm dst) (rm x), .shrCl (rm dst)] =
                          some { writeReg x86St (rm dst) (airSt.env x >>> ((airSt.env y).toNat % 64)) with
                                 rip := x86St.rip + 3#64 + 3#64,
                                 flags := shrFlags x86St.flags (airSt.env x) ((airSt.env y).toNat % 64) } := by
                        simp only [stepSeq_cons, stepSeq_nil, step_movReg, step_shrCl, Option.bind_some]
                        rw [hagree.2 x (mem_of_contains hx)]
                        have h1 : readReg { writeReg x86St (rm dst) (airSt.env x) with rip := x86St.rip + 3#64 } (rm dst) = airSt.env x :=
                          readReg_writeReg_same x86St (rm dst) _
                        have h2 : readReg { writeReg x86St (rm dst) (airSt.env x) with rip := x86St.rip + 3#64 } RCX = airSt.env y := by
                          rw [readReg_writeReg_rip_other x86St (rm dst) RCX _ _ hdc.symm, ← hyc, hagree.2 y (mem_of_contains hy)]
                        rw [h1, h2]
                        congr 1
                        exact writeReg_writeReg_same x86St (rm dst) _ _ _ _ x86St.flags _
                      exact ⟨_, hseq,
                        x86RegsAgree_writeReg rm live dst (airSt.env x >>> ((airSt.env y).toNat % 64)) airSt x86St _ _ hagree hnc⟩
                    · cases hm
                  | _ => simp [matchX86InstLowering] at hm
              | _ => simp [matchX86InstLowering] at hm
          | _ => simp [matchX86InstLowering] at hm
        | ashr =>
          cases r with
          | const c =>
            cases asm with
            | nil => simp [matchX86InstLowering] at hm
            | cons i1 rest1 =>
              cases i1 with
              | sarImm rd imm8 =>
                simp only [matchX86InstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨hx, hnc⟩, hrd⟩, hdx⟩, hamt⟩
                  subst hrd
                  refine ⟨[.sarImm (rm dst) imm8], rfl, ?_⟩
                  intro airSt airSt' x86St hagree hexec
                  simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                  subst hexec
                  have hstep := step_sarImm x86St (rm dst) imm8
                  have hrx : readReg x86St (rm dst) = airSt.env x := by rw [hdx]; exact hagree.2 x (mem_of_contains hx)
                  rw [hrx, hamt] at hstep
                  exact ⟨_, by rw [stepSeq_cons, hstep]; rfl,
                    x86RegsAgree_writeReg rm live dst (BitVec.sshiftRight (airSt.env x) (c.toNat % 64)) airSt x86St _ _ hagree hnc⟩
                · cases hm
              | movReg rd1 rx =>
                cases rest1 with
                | nil => simp [matchX86InstLowering] at hm
                | cons i2 rest =>
                  cases i2 with
                  | sarImm rd2 imm8 =>
                    simp only [matchX86InstLowering] at hm
                    split at hm
                    · rename_i hcond
                      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                      rcases hcond with ⟨⟨⟨⟨⟨hx, hnc⟩, hrd1⟩, hrx⟩, hrd2⟩, hamt⟩
                      subst hrd1; subst hrx; subst hrd2
                      refine ⟨[.movReg (rm dst) (rm x), .sarImm (rm dst) imm8], rfl, ?_⟩
                      intro airSt airSt' x86St hagree hexec
                      simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                      subst hexec
                      have hseq : stepSeq x86St [.movReg (rm dst) (rm x), .sarImm (rm dst) imm8] =
                          some { writeReg x86St (rm dst) (BitVec.sshiftRight (airSt.env x) (c.toNat % 64)) with
                                 rip := x86St.rip + 3#64 + 4#64,
                                 flags := sarFlags x86St.flags (airSt.env x) (c.toNat % 64) } := by
                        simp only [stepSeq_cons, stepSeq_nil, step_movReg, step_sarImm, Option.bind_some]
                        rw [hagree.2 x (mem_of_contains hx)]
                        have h1 : readReg { writeReg x86St (rm dst) (airSt.env x) with rip := x86St.rip + 3#64 } (rm dst) = airSt.env x :=
                          readReg_writeReg_same x86St (rm dst) _
                        rw [h1, hamt]
                        congr 1
                        exact writeReg_writeReg_same x86St (rm dst) _ _ _ _ x86St.flags _
                      exact ⟨_, hseq,
                        x86RegsAgree_writeReg rm live dst (BitVec.sshiftRight (airSt.env x) (c.toNat % 64)) airSt x86St _ _ hagree hnc⟩
                    · cases hm
                  | _ => simp [matchX86InstLowering] at hm
              | _ => simp [matchX86InstLowering] at hm
          | var y =>
            cases asm with
            | nil => simp [matchX86InstLowering] at hm
            | cons i1 rest1 =>
              cases i1 with
              | sarCl rd =>
                simp only [matchX86InstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd⟩, hdx⟩, hyc⟩
                  subst hrd
                  refine ⟨[.sarCl (rm dst)], rfl, ?_⟩
                  intro airSt airSt' x86St hagree hexec
                  simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                  subst hexec
                  have hstep := step_sarCl x86St (rm dst)
                  have hrx : readReg x86St (rm dst) = airSt.env x := by rw [hdx]; exact hagree.2 x (mem_of_contains hx)
                  have hrcx : readReg x86St RCX = airSt.env y := by rw [← hyc]; exact hagree.2 y (mem_of_contains hy)
                  rw [hrx, hrcx] at hstep
                  exact ⟨_, by rw [stepSeq_cons, hstep]; rfl,
                    x86RegsAgree_writeReg rm live dst (BitVec.sshiftRight (airSt.env x) ((airSt.env y).toNat % 64)) airSt x86St _ _ hagree hnc⟩
                · cases hm
              | movReg rd1 rx =>
                cases rest1 with
                | nil => simp [matchX86InstLowering] at hm
                | cons i2 rest =>
                  cases i2 with
                  | sarCl rd2 =>
                    simp only [matchX86InstLowering] at hm
                    split at hm
                    · rename_i hcond
                      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
                      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd1⟩, hrx⟩, hrd2⟩, hyc⟩, hdc⟩
                      subst hrd1; subst hrx; subst hrd2
                      refine ⟨[.movReg (rm dst) (rm x), .sarCl (rm dst)], rfl, ?_⟩
                      intro airSt airSt' x86St hagree hexec
                      simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                      subst hexec
                      have hseq : stepSeq x86St [.movReg (rm dst) (rm x), .sarCl (rm dst)] =
                          some { writeReg x86St (rm dst) (BitVec.sshiftRight (airSt.env x) ((airSt.env y).toNat % 64)) with
                                 rip := x86St.rip + 3#64 + 3#64,
                                 flags := sarFlags x86St.flags (airSt.env x) ((airSt.env y).toNat % 64) } := by
                        simp only [stepSeq_cons, stepSeq_nil, step_movReg, step_sarCl, Option.bind_some]
                        rw [hagree.2 x (mem_of_contains hx)]
                        have h1 : readReg { writeReg x86St (rm dst) (airSt.env x) with rip := x86St.rip + 3#64 } (rm dst) = airSt.env x :=
                          readReg_writeReg_same x86St (rm dst) _
                        have h2 : readReg { writeReg x86St (rm dst) (airSt.env x) with rip := x86St.rip + 3#64 } RCX = airSt.env y := by
                          rw [readReg_writeReg_rip_other x86St (rm dst) RCX _ _ hdc.symm, ← hyc, hagree.2 y (mem_of_contains hy)]
                        rw [h1, h2]
                        congr 1
                        exact writeReg_writeReg_same x86St (rm dst) _ _ _ _ x86St.flags _
                      exact ⟨_, hseq,
                        x86RegsAgree_writeReg rm live dst (BitVec.sshiftRight (airSt.env x) ((airSt.env y).toNat % 64)) airSt x86St _ _ hagree hnc⟩
                    · cases hm
                  | _ => simp [matchX86InstLowering] at hm
              | _ => simp [matchX86InstLowering] at hm
          | _ => simp [matchX86InstLowering] at hm
        | udiv | urem | subNuw => simp [matchX86InstLowering] at hm
      | _ => simp [matchX86InstLowering] at hm

private theorem matchX86InstsLowering_sound
    (rm : X86RegMap) (live liveOut : List ValId) (insts : List AirInst) (asm : List X86_64.Inst)
    (hm : matchX86InstsLowering rm live insts asm = some liveOut) :
    ∀ (airSt airSt' : AirState) (x86St : X86_64.State),
      X86RegsAgree rm live airSt x86St →
      execAirInsts airSt insts = .ok airSt' →
      ∃ x86St', X86_64.stepSeq x86St asm = some x86St' ∧
        X86RegsAgree rm liveOut airSt' x86St' := by
  induction insts generalizing live asm with
  | nil =>
    cases asm with
    | nil =>
      simp only [matchX86InstsLowering, Option.some.injEq] at hm
      subst hm
      intro airSt airSt' x86St hagree hexec
      simp only [execAirInsts_nil, Outcome.ok.injEq] at hexec
      subst hexec
      exact ⟨x86St, rfl, hagree⟩
    | cons _ _ => simp [matchX86InstsLowering] at hm
  | cons inst rest ih =>
    simp only [matchX86InstsLowering] at hm
    cases h1 : matchX86InstLowering rm live inst asm with
    | none => simp [h1] at hm
    | some p =>
      rcases p with ⟨liveMid, asmRest⟩
      simp only [h1] at hm
      rcases matchX86InstLowering_sound rm live liveMid inst asm asmRest h1 with
        ⟨consumed, hasm, hstep1⟩
      intro airSt airSt' x86St hagree hexec
      simp only [execAirInsts_cons] at hexec
      cases hi : execAirInst airSt inst with
      | ub => simp [hi] at hexec
      | trap => simp [hi] at hexec
      | ok airMid =>
        simp only [hi, Outcome.bind_ok] at hexec
        rcases hstep1 airSt airMid x86St hagree hi with ⟨x86Mid, hseq1, hagreeMid⟩
        rcases ih liveMid asmRest hm airMid airSt' x86Mid hagreeMid hexec with
          ⟨x86End, hseq2, hagreeEnd⟩
        refine ⟨x86End, ?_, hagreeEnd⟩
        rw [hasm, X86_64.stepSeq_append, hseq1]
        exact hseq2

/--
**Master x86-64 Lowering Soundness Theorem (`validateX86Lowering_sound`)**:
If the executable validator `validateX86Lowering air asm rm retReg liveIn = true`, then
executing `asm` via `X86_64.stepSeq` refines `air` for EVERY initial state agreeing on `liveIn`.
-/
theorem validateX86Lowering_sound
    (air : AirBlock) (asm : List X86_64.Inst) (rm : X86RegMap)
    (retReg : X86_64.Reg) (liveIn : List ValId)
    (hval : validateX86Lowering air asm rm retReg liveIn = true) :
    X86LoweringRefines air asm rm retReg liveIn := by
  unfold validateX86Lowering at hval
  cases hm : matchX86InstsLowering rm liveIn air.insts asm with
  | none => simp [hm] at hval
  | some liveOut =>
    simp only [hm] at hval
    cases hterm : air.term with
    | jmp _ | br _ _ _ => simp [hterm] at hval
    | ret val =>
      cases val with
      | var r =>
        simp only [hterm, Bool.and_eq_true, beq_iff_eq] at hval
        rcases hval with ⟨hr_live, hrm_ret⟩
        intro airSt x86St hagree retVal airMem' hblk
        simp only [execAirBlock, hterm] at hblk
        cases hinsts : execAirInsts airSt air.insts with
        | ub => simp [hinsts] at hblk
        | trap => simp [hinsts] at hblk
        | ok airEnd =>
          simp only [hinsts, Outcome.bind_ok, evalExpr, Outcome.ok.injEq, Prod.mk.injEq] at hblk
          rcases hblk with ⟨rfl, rfl⟩
          rcases matchX86InstsLowering_sound rm liveIn liveOut air.insts asm hm
            airSt airEnd x86St hagree hinsts with ⟨x86End, hseq, hagreeEnd⟩
          refine ⟨x86End, hseq, ?_, hagreeEnd.1⟩
          rw [← hrm_ret]
          exact hagreeEnd.2 r (mem_of_contains hr_live)
      | _ => simp [hterm] at hval

/--
**End-to-End Pass + x86-64 Lowering Composition (`validatePassAndX86Lowering_sound`)**:
Composing a certified AIR → AIR pass with a certified AIR → x86-64 lowering proves the emitted
x86-64 instruction sequence refines the ORIGINAL unoptimized AIR block!
-/
theorem validatePassAndX86Lowering_sound
    (before after : AirBlock) (asm : List X86_64.Inst) (rm : X86RegMap)
    (retReg : X86_64.Reg) (liveIn : List ValId)
    (hpass : validateAirPass before after = true)
    (hlow : validateX86Lowering after asm rm retReg liveIn = true) :
    X86LoweringRefines before asm rm retReg liveIn := by
  have href := validateAirPass_sound before after hpass
  have hlo := validateX86Lowering_sound after asm rm retReg liveIn hlow
  intro airSt x86St hagree retVal airMem' hblk
  have hafter : execAirBlock after airSt = .ok (retVal, airMem') := by
    have hne : execAirBlock before airSt ≠ .ub := by rw [hblk]; intro h; cases h
    rw [href airSt hne, hblk]
  exact hlo airSt x86St hagree retVal airMem' hafter

/-- Multi-stage AIR optimization chain + x86-64 lowering end-to-end soundness. -/
theorem validatePassChainAndX86Lowering_sound
    (before : AirBlock) (mids : List AirBlock) (after : AirBlock)
    (asm : List X86_64.Inst) (rm : X86RegMap)
    (retReg : X86_64.Reg) (liveIn : List ValId)
    (hchain : validateAirPassChain before mids after = true)
    (hlow : validateX86Lowering after asm rm retReg liveIn = true) :
    X86LoweringRefines before asm rm retReg liveIn := by
  have href := validateAirPassChain_sound before mids after hchain
  have hlo := validateX86Lowering_sound after asm rm retReg liveIn hlow
  intro airSt x86St hagree retVal airMem' hblk
  have hafter : execAirBlock after airSt = .ok (retVal, airMem') := by
    have hne : execAirBlock before airSt ≠ .ub := by rw [hblk]; intro h; cases h
    rw [href airSt hne, hblk]
  exact hlo airSt x86St hagree retVal airMem' hafter

/--
**Raw Machine-Byte End-to-End Lowering Theorem (`validateX86Lowering_raw_bytes_sound`)**:
Bridges `validateX86Lowering` all the way down to raw encoded x86-64 machine bytes
(`encodeX86Seq asm`) executed via architectural fetch-decode-execute (`X86_64.stepsArch`)!
-/
theorem validateX86Lowering_raw_bytes_sound
    (air : AirBlock) (asm : List X86_64.Inst) (rm : X86RegMap)
    (retReg : X86_64.Reg) (liveIn : List ValId)
    (hsl : asm.all X86_64.isStraightLine = true)
    (hval : validateX86Lowering air asm rm retReg liveIn = true) :
    ∀ (airSt : AirState) (x86St : X86_64.State),
      X86RegsAgree rm liveIn airSt x86St →
      CodeBytesMatch x86St.code x86St.rip (encodeX86Seq asm) →
      ∀ (retVal : BitVec 64) (airMem' : ByteMem),
        execAirBlock air airSt = .ok (retVal, airMem') →
        ∃ x86St', X86_64.stepsArch asm.length x86St = some x86St' ∧
          readReg x86St' retReg = retVal ∧
          x86St'.mem = airMem' := by
  have hlo := validateX86Lowering_sound air asm rm retReg liveIn hval
  have hsl' : ∀ i ∈ asm, X86_64.isStraightLine i = true := List.all_eq_true.mp hsl
  intro airSt x86St hagree hcode retVal airMem' hblk
  rcases hlo airSt x86St hagree retVal airMem' hblk with ⟨x86St', hseq, hret, hmem⟩
  refine ⟨x86St', ?_, hret, hmem⟩
  rw [X86_64.stepSeq_matches_stepsArch asm x86St hsl' hcode]
  exact hseq

/-! ### Part 4: Concrete Machine-Checked End-to-End Proofs (Linux SysV & Windows x64, by `decide`!) -/

/-- Linux System V x86-64 ABI register map (`v0→RDI, v1→RSI, v2→R8, v3→R9, v4→R10, v5→RAX`). -/
def exampleSysVRegMap : X86RegMap
  | 0 => RDI
  | 1 => RSI
  | 2 => R8
  | 3 => R9
  | 4 => R10
  | 5 => RAX
  | _ => R11

/-- Concrete 9-instruction Linux SysV x86-64 lowering of `exampleAirAfter` (`SHL imm8`, `ADD`, `SUB`, `CMP`, `CMOVB`). -/
def exampleSysVAsm : List X86_64.Inst :=
  [ .movReg R8 RDI
  , .shlImm R8 3#8
  , .movReg R9 R8
  , .addReg R9 RSI
  , .movReg R10 R9
  , .subReg R10 RDI
  , .movReg RAX R10
  , .cmpReg R10 RSI
  , .cmov .b RAX R9 ]

/-- Exact byte length of `exampleSysVAsm` (`3+4+3+3+3+3+3+3+4 = 29` bytes of genuine x86-64 machine code). -/
theorem exampleSysVAsm_byte_len : (encodeX86Seq exampleSysVAsm).length = 29 := by decide

/-- **End-to-End Linux SysV x86-64 Theorem**: `exampleSysVAsm` refines unoptimized `exampleAirBefore`! -/
theorem example_x86_sysv_e2e_verified :
    X86LoweringRefines exampleAirBefore exampleSysVAsm exampleSysVRegMap RAX [0, 1] :=
  validatePassChainAndX86Lowering_sound exampleAirBefore [exampleAirMid] exampleAirAfter
    exampleSysVAsm exampleSysVRegMap RAX [0, 1]
    (by decide) (by decide)

/--
**End-to-End Raw x86-64 Machine-Byte Theorem (Linux SysV)**:
Executing the 29 raw encoded x86-64 bytes `encodeX86Seq exampleSysVAsm` via `X86_64.stepsArch 9`
refines unoptimized `exampleAirBefore` for ALL `2^128` pairs of 64-bit inputs `(RDI, RSI)`!
-/
theorem example_x86_sysv_raw_bytes_verified :
    ∀ (airSt : AirState) (x86St : X86_64.State),
      X86RegsAgree exampleSysVRegMap [0, 1] airSt x86St →
      CodeBytesMatch x86St.code x86St.rip (encodeX86Seq exampleSysVAsm) →
      ∀ (retVal : BitVec 64) (airMem' : ByteMem),
        execAirBlock exampleAirBefore airSt = .ok (retVal, airMem') →
        ∃ x86St', X86_64.stepsArch 9 x86St = some x86St' ∧
          readReg x86St' RAX = retVal ∧
          x86St'.mem = airMem' := by
  have href := validateAirPassChain_sound exampleAirBefore [exampleAirMid] exampleAirAfter (by decide)
  have hraw := validateX86Lowering_raw_bytes_sound exampleAirAfter exampleSysVAsm exampleSysVRegMap RAX [0, 1]
    (by decide) (by decide)
  intro airSt x86St hagree hcode retVal airMem' hblk
  have hafter : execAirBlock exampleAirAfter airSt = .ok (retVal, airMem') := by
    have hne : execAirBlock exampleAirBefore airSt ≠ .ub := by rw [hblk]; intro h; cases h
    rw [href airSt hne, hblk]
  exact hraw airSt x86St hagree hcode retVal airMem' hafter

/--
Windows x64 ABI example AIR block (args in `RCX` = `v0`, `RDX` = `v1`, return in `RAX` = `v5`):
- `v2 := load64 (v0 + 16)`        (displaced memory load)
- `v3 := v2 + 8`                  (3-address `LEA`)
- `v4 := v3 * v1`                 (`IMUL`)
- `store64 (v0 + 24) v4`          (displaced memory store)
- `v5 := select (v4 >s v2) v4 v3` (signed `CMP` + `CMOVG`)
- `ret v5`
-/
def exampleWin64Air : AirBlock :=
  { insts :=
      [ .load64 2 (.binop .add (.var 0) (.const 16#64))
      , .assign 3 (.binop .add (.var 2) (.const 8#64))
      , .assign 4 (.binop .mul (.var 3) (.var 1))
      , .store64 (.binop .add (.var 0) (.const 24#64)) (.var 4)
      , .assign 5 (.select (.cmp .sgt (.var 4) (.var 2)) (.var 4) (.var 3)) ]
  , term := .ret (.var 5) }

/-- Windows x64 ABI register map (`v0→RCX, v1→RDX, v2→R8, v3→R9, v4→R10, v5→RAX`). -/
def exampleWin64RegMap : X86RegMap
  | 0 => RCX
  | 1 => RDX
  | 2 => R8
  | 3 => R9
  | 4 => R10
  | 5 => RAX
  | _ => R11

/-- Concrete 8-instruction Windows x64 lowering (`LOAD64`, `LEA`, `MOV`, `IMUL`, `STORE64`, `MOV`, `CMP`, `CMOVG`). -/
def exampleWin64Asm : List X86_64.Inst :=
  [ .load64 R8 RCX 16#32
  , .lea R9 R8 8#32
  , .movReg R10 R9
  , .imulReg R10 RDX
  , .store64 RCX 24#32 R10
  , .movReg RAX R9
  , .cmpReg R10 R8
  , .cmov .g RAX R10 ]

/-- Exact byte length of `exampleWin64Asm` (`7+7+3+4+7+3+3+4 = 38` bytes). -/
theorem exampleWin64Asm_byte_len : (encodeX86Seq exampleWin64Asm).length = 38 := by decide

/--
**End-to-End Raw x86-64 Machine-Byte Theorem (Windows x64 ABI)**:
Executing the 38 raw encoded x86-64 bytes `encodeX86Seq exampleWin64Asm` via `X86_64.stepsArch 8`
refines `exampleWin64Air` (including memory loads, stores, `LEA`, `IMUL`, and signed `CMOVG`)
for ALL `2^128` pairs of inputs `(RCX, RDX)` and EVERY initial memory!
-/
theorem example_x86_win64_raw_bytes_verified :
    ∀ (airSt : AirState) (x86St : X86_64.State),
      X86RegsAgree exampleWin64RegMap [0, 1] airSt x86St →
      CodeBytesMatch x86St.code x86St.rip (encodeX86Seq exampleWin64Asm) →
      ∀ (retVal : BitVec 64) (airMem' : ByteMem),
        execAirBlock exampleWin64Air airSt = .ok (retVal, airMem') →
        ∃ x86St', X86_64.stepsArch 8 x86St = some x86St' ∧
          readReg x86St' RAX = retVal ∧
          x86St'.mem = airMem' :=
  validateX86Lowering_raw_bytes_sound exampleWin64Air exampleWin64Asm exampleWin64RegMap RAX [0, 1]
    (by decide) (by decide)

/-! ### Part 5: Declarative Verified x86-64 ISel Rule Table & Comptime Exporter -/

/-- Declarative entry describing a Lean-verified AIR → x86-64 instruction selection pattern. -/
structure VerifiedX86IselRule where
  name       : String
  airPattern : String
  x86Emit    : String
  maxBytes   : Nat
  proofRef   : String
  deriving DecidableEq, Repr

/-- Authoritative 26-rule AIR → x86-64 ISel table certified by `validateX86Lowering_sound`. -/
def verifiedX86IselRules : List VerifiedX86IselRule :=
  [ ⟨"mov_reg",         "assign dst (var x)",                     "MOV rd, rx",                        3,  "BlazeSemantics.X86TransVal.validateX86Lowering_sound"⟩
  , ⟨"const_i64",       "assign dst (const imm64)",               "MOVABS rd, imm64",                  10, "BlazeSemantics.X86TransVal.validateX86Lowering_sound"⟩
  , ⟨"not_reg",         "assign dst (not x)",                     "MOV rd, rx; NOT rd",                6,  "BlazeSemantics.X86TransVal.validateX86Lowering_sound"⟩
  , ⟨"neg_reg",         "assign dst (neg x)",                     "MOV rd, rx; NEG rd",                6,  "BlazeSemantics.X86TransVal.validateX86Lowering_sound"⟩
  , ⟨"add_reg",         "assign dst (add x y)",                   "MOV rd, rx; ADD rd, ry",            6,  "BlazeSemantics.X86TransVal.validateX86Lowering_sound"⟩
  , ⟨"add_imm32_lea",   "assign dst (add x imm32)",               "LEA rd, [rx + disp32]",             8,  "BlazeSemantics.X86TransVal.validateX86Lowering_sound"⟩
  , ⟨"add_imm32",       "assign dst (add x imm32)",               "MOV rd, rx; ADD rd, imm32",         10, "BlazeSemantics.X86TransVal.validateX86Lowering_sound"⟩
  , ⟨"add_nuw_reg",     "assign dst (add_nuw x y)",               "MOV rd, rx; ADD rd, ry",            6,  "BlazeSemantics.X86TransVal.validateX86Lowering_sound"⟩
  , ⟨"sub_reg",         "assign dst (sub x y)",                   "MOV rd, rx; SUB rd, ry",            6,  "BlazeSemantics.X86TransVal.validateX86Lowering_sound"⟩
  , ⟨"sub_imm32",       "assign dst (sub x imm32)",               "MOV rd, rx; SUB rd, imm32",         10, "BlazeSemantics.X86TransVal.validateX86Lowering_sound"⟩
  , ⟨"imul_reg",        "assign dst (mul x y)",                   "MOV rd, rx; IMUL rd, ry",           7,  "BlazeSemantics.X86TransVal.validateX86Lowering_sound"⟩
  , ⟨"and_reg",         "assign dst (and x y)",                   "MOV rd, rx; AND rd, ry",            6,  "BlazeSemantics.X86TransVal.validateX86Lowering_sound"⟩
  , ⟨"or_reg",          "assign dst (or x y)",                    "MOV rd, rx; OR rd, ry",             6,  "BlazeSemantics.X86TransVal.validateX86Lowering_sound"⟩
  , ⟨"xor_reg",         "assign dst (xor x y)",                   "MOV rd, rx; XOR rd, ry",            6,  "BlazeSemantics.X86TransVal.validateX86Lowering_sound"⟩
  , ⟨"shl_imm8",        "assign dst (shl x imm8)",                "MOV rd, rx; SHL rd, imm8",          7,  "BlazeSemantics.X86TransVal.validateX86Lowering_sound"⟩
  , ⟨"shr_imm8",        "assign dst (lshr x imm8)",               "MOV rd, rx; SHR rd, imm8",          7,  "BlazeSemantics.X86TransVal.validateX86Lowering_sound"⟩
  , ⟨"sar_imm8",        "assign dst (ashr x imm8)",               "MOV rd, rx; SAR rd, imm8",          7,  "BlazeSemantics.X86TransVal.validateX86Lowering_sound"⟩
  , ⟨"shl_cl",          "assign dst (shl x y[RCX])",              "MOV rd, rx; SHL rd, CL",            6,  "BlazeSemantics.X86TransVal.validateX86Lowering_sound"⟩
  , ⟨"shr_cl",          "assign dst (lshr x y[RCX])",             "MOV rd, rx; SHR rd, CL",            6,  "BlazeSemantics.X86TransVal.validateX86Lowering_sound"⟩
  , ⟨"sar_cl",          "assign dst (ashr x y[RCX])",             "MOV rd, rx; SAR rd, CL",            6,  "BlazeSemantics.X86TransVal.validateX86Lowering_sound"⟩
  , ⟨"cmp_cmov",        "assign dst (select (cmp c a b) t f)",    "MOV rd, rf; CMP ra, rb; CMOVcc rd, rt", 10, "BlazeSemantics.X86TransVal.validateX86Lowering_sound"⟩
  , ⟨"load64_base",     "load64 dst base",                        "MOV rd, [rbase + 0]",               8,  "BlazeSemantics.X86TransVal.validateX86Lowering_sound"⟩
  , ⟨"load64_disp32",   "load64 dst (add base disp32)",           "MOV rd, [rbase + disp32]",          8,  "BlazeSemantics.X86TransVal.validateX86Lowering_sound"⟩
  , ⟨"store64_base",    "store64 base val",                       "MOV [rbase + 0], rval",             8,  "BlazeSemantics.X86TransVal.validateX86Lowering_sound"⟩
  , ⟨"store64_disp32",  "store64 (add base disp32) val",          "MOV [rbase + disp32], rval",        8,  "BlazeSemantics.X86TransVal.validateX86Lowering_sound"⟩
  , ⟨"assume_erase",    "assume cond",                            "<erased (0 bytes)>",                0,  "BlazeSemantics.X86TransVal.validateX86Lowering_sound"⟩
  ]

theorem verifiedX86IselRules_count : verifiedX86IselRules.length = 26 := rfl

theorem verifiedX86IselRules_names_unique :
    (verifiedX86IselRules.map (·.name)).Nodup := by
  decide

/-- Deterministic `#![no_std]` Blaze/Rust comptime exporter for verified AIR → x86-64 ISel rules. -/
def renderBlazeX86IselTable (rules : List VerifiedX86IselRule := verifiedX86IselRules) : String :=
  let header :=
    [ "// @generated from packages/proofs/BlazeSemantics/X86TransVal.lean (zero-TCB Lean 4 verified)"
    , "// DO NOT EDIT BY HAND — modify packages/proofs/BlazeSemantics/X86TransVal.lean."
    , ""
    , "#[derive(Clone, Copy, Debug, PartialEq, Eq)]"
    , "pub struct VerifiedX86IselSpec {"
    , "    pub name: &'static str,"
    , "    pub air_pattern: &'static str,"
    , "    pub x86_emit: &'static str,"
    , "    pub max_bytes: u8,"
    , "    pub lean_proof: &'static str,"
    , "}"
    , ""
    , "pub const VERIFIED_X86_64_ISEL_RULES: &[VerifiedX86IselSpec] = &[" ]
  let entries := rules.map fun r =>
    s!"    VerifiedX86IselSpec \{ name: \"{r.name}\", air_pattern: \"{r.airPattern}\", x86_emit: \"{r.x86Emit}\", max_bytes: {r.maxBytes}, lean_proof: \"{r.proofRef}\" },"
  String.intercalate "\n" (header ++ entries ++ ["];"]) ++ "\n"

end BlazeSemantics.X86TransVal
