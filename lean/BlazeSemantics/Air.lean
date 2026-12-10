import BlazeLir.Semantics
import BlazeAarch64.Armv8Isa

/-!
# BlazeSemantics.Air — Formal Blaze AIR IR Operational Semantics

Machine-checked operational semantics for Blaze's SSA-based AIR IR (`crates/blaze-air`),
unified directly over `BlazeLir.Outcome`, `BlazeLir.Refines`, `BlazeLir.IntCond`, and
`BlazeAarch64.Mem` (little-endian byte-addressed 64-bit memory):

1. **Values, Widths & Poison/UB Semantics**:
   - `Width` (`w8`, `w16`, `w32`, `w64`) with exact mask/truncation semantics.
   - `AirVal` (`bits (v : BitVec 64) | poison`) and `BlazeLir.Outcome` (`ok`, `trap`, `ub`).
   - Exact Alive2 refinement `AirRefines`: if `src ≠ .ub`, then `dst = src` (identical value
     and observable memory, or identical deterministic trap).
2. **Pure Expressions (`AirExpr`)**:
   - Variables, 64-bit constants, unary ops (`not`, `neg`, `zext`, `trunc`), binary ops
     (`add`, `sub`, `mul`, `udiv`, `urem`, `and`, `or`, `xor`, `shl`, `lshr`, `ashr`,
     `addNuw`, `subNuw`), all 10 integer comparisons (`cmp`), `select`, and `assume`.
3. **Basic Blocks & Fuel-Bounded CFG Execution**:
   - `AirInst` (`assign`, `load64`, `store64`, `assume`, `checkedBounds`), `AirTerm`
     (`ret`, `jmp`, `br`), `AirBlock`, `AirCfg`, `execAirBlock`, and `runAirCfg`.
   - Proved determinism (`runAirCfg_deterministic`), fuel monotonicity (`runAirCfg_mono`),
     and sequential block/instruction composition lemmas.

Core Lean 4 only — zero `sorry`, zero custom axioms.
-/

namespace BlazeSemantics.Air

open BlazeLir
open BlazeAarch64 (load64 store64)

/-- Byte-addressed 64-bit memory unified with `BlazeAarch64.Mem`. -/
abbrev ByteMem := BlazeAarch64.Mem

/-! ### Identifiers, Typed Widths, and Values -/

/-- SSA value identifier. -/
abbrev ValId := Nat

/-- Basic block identifier in a CFG. -/
abbrev BlockId := Nat

/-- Supported integer widths in Blaze AIR. -/
inductive Width where
  | w8
  | w16
  | w32
  | w64
  deriving DecidableEq, Repr

/-- Bitmask corresponding to an AIR integer width. -/
def Width.mask : Width → BitVec 64
  | .w8  => 0xFF#64
  | .w16 => 0xFFFF#64
  | .w32 => 0xFFFFFFFF#64
  | .w64 => 0xFFFFFFFFFFFFFFFF#64

/-- SSA runtime value with explicit poison representation for checked/UB-producing ops. -/
inductive AirVal where
  | bits (v : BitVec 64)
  | poison
  deriving DecidableEq, Repr

/-- Convert an `AirVal` into an `Outcome (BitVec 64)` at a UB-observing boundary. -/
def AirVal.toOutcome : AirVal → Outcome (BitVec 64)
  | .bits v => .ok v
  | .poison => .ub

/-! ### Pure AIR Expressions -/

/-- Unary AIR expression operators. -/
inductive UnOp where
  | not
  | neg
  | zext (w : Width)
  | trunc (w : Width)
  deriving DecidableEq, Repr

/-- Binary AIR expression operators (wrapping, bitwise, shifts, division, and `nuw` overflow-checked). -/
inductive BinOp where
  | add
  | sub
  | mul
  | udiv
  | urem
  | and
  | or
  | xor
  | shl
  | lshr
  | ashr
  | addNuw
  | subNuw
  deriving DecidableEq, Repr

/-- Pure AIR SSA expression AST. -/
inductive AirExpr where
  | var (id : ValId)
  | const (v : BitVec 64)
  | unop (op : UnOp) (x : AirExpr)
  | binop (op : BinOp) (lhs rhs : AirExpr)
  | cmp (c : IntCond) (lhs rhs : AirExpr)
  | select (cond tVal fVal : AirExpr)
  | assume (cond body : AirExpr)
  deriving DecidableEq, Repr

/-- Evaluate a unary operator on a 64-bit bitvector. -/
def evalUnOp (op : UnOp) (x : BitVec 64) : BitVec 64 :=
  match op with
  | .not     => ~~~x
  | .neg     => -x
  | .zext w  => x &&& w.mask
  | .trunc w => x &&& w.mask

/--
Evaluate a binary operator on 64-bit bitvectors with Alive2 poison/UB semantics:
- `udiv`/`urem` with divisor `0` yields `.ub`.
- `addNuw` yields `.ub` on unsigned 64-bit overflow (`a.toNat + b.toNat ≥ 2^64`).
- `subNuw` yields `.ub` on unsigned 64-bit underflow (`a.toNat < b.toNat`).
- `shl`/`lshr`/`ashr` mask the shift amount modulo 64 (matching AArch64 `LSLV`/`LSRV`/`ASRV`).
-/
def evalBinOp (op : BinOp) (a b : BitVec 64) : Outcome (BitVec 64) :=
  match op with
  | .add    => .ok (a + b)
  | .sub    => .ok (a - b)
  | .mul    => .ok (a * b)
  | .udiv   => if b == 0#64 then .ub else .ok (a / b)
  | .urem   => if b == 0#64 then .ub else .ok (a % b)
  | .and    => .ok (a &&& b)
  | .or     => .ok (a ||| b)
  | .xor    => .ok (a ^^^ b)
  | .shl    => .ok (a <<< (b.toNat % 64))
  | .lshr   => .ok (a >>> (b.toNat % 64))
  | .ashr   => .ok (BitVec.sshiftRight a (b.toNat % 64))
  | .addNuw => if a.toNat + b.toNat < 2 ^ 64 then .ok (a + b) else .ub
  | .subNuw => if b.toNat ≤ a.toNat then .ok (a - b) else .ub

/-- Monadic bind on `Outcome` propagating `.trap` and `.ub`. -/
def Outcome.bind {α β : Type} (x : Outcome α) (f : α → Outcome β) : Outcome β :=
  match x with
  | .ok v => f v
  | .trap => .trap
  | .ub   => .ub

@[simp] theorem Outcome.bind_ok {α β : Type} (v : α) (f : α → Outcome β) :
    Outcome.bind (.ok v) f = f v := rfl

@[simp] theorem Outcome.bind_trap {α β : Type} (f : α → Outcome β) :
    Outcome.bind .trap f = .trap := rfl

@[simp] theorem Outcome.bind_ub {α β : Type} (f : α → Outcome β) :
    Outcome.bind .ub f = .ub := rfl

/-- Evaluate a pure `AirExpr` in an SSA environment `env : ValId → BitVec 64`. -/
def evalExpr (env : ValId → BitVec 64) : AirExpr → Outcome (BitVec 64)
  | .var id => .ok (env id)
  | .const v => .ok v
  | .unop op x =>
    Outcome.bind (evalExpr env x) (fun vx => .ok (evalUnOp op vx))
  | .binop op lhs rhs =>
    Outcome.bind (evalExpr env lhs) fun vl =>
      Outcome.bind (evalExpr env rhs) fun vr =>
        evalBinOp op vl vr
  | .cmp c lhs rhs =>
    Outcome.bind (evalExpr env lhs) fun vl =>
      Outcome.bind (evalExpr env rhs) fun vr =>
        .ok (if evalIntCond c vl vr then 1#64 else 0#64)
  | .select cond tVal fVal =>
    Outcome.bind (evalExpr env cond) fun vc =>
      Outcome.bind (evalExpr env tVal) fun vt =>
        Outcome.bind (evalExpr env fVal) fun vf =>
          .ok (if vc != 0#64 then vt else vf)
  | .assume cond body =>
    Outcome.bind (evalExpr env cond) fun vc =>
      if vc == 0#64 then .ub else evalExpr env body

/-- Exact Alive2 expression refinement across all SSA environments. -/
def ExprRefines (src dst : AirExpr) : Prop :=
  ∀ env, Refines (evalExpr env src) (evalExpr env dst)

theorem exprRefines_refl (e : AirExpr) : ExprRefines e e :=
  fun _ => refines_refl _

theorem exprRefines_trans {e1 e2 e3 : AirExpr}
    (h12 : ExprRefines e1 e2) (h23 : ExprRefines e2 e3) : ExprRefines e1 e3 :=
  fun env => refines_trans (h12 env) (h23 env)

/-- Congruence: `Outcome.bind` preserves `Refines` in both arguments. -/
theorem refines_bind {α β : Type} {x x' : Outcome α} {f f' : α → Outcome β}
    (hx : Refines x x') (hf : ∀ a, Refines (f a) (f' a)) :
    Refines (Outcome.bind x f) (Outcome.bind x' f') := by
  intro hne
  cases x with
  | ub => exact absurd rfl hne
  | trap =>
    have hx' : x' = .trap := hx (by intro h; cases h)
    rw [hx']; rfl
  | ok a =>
    have hx' : x' = .ok a := hx (by intro h; cases h)
    rw [hx']
    exact hf a hne

theorem exprRefines_unop (op : UnOp) {x x' : AirExpr} (hx : ExprRefines x x') :
    ExprRefines (.unop op x) (.unop op x') := by
  intro env
  exact refines_bind (hx env) (fun _ => refines_refl _)

theorem exprRefines_binop (op : BinOp) {l l' r r' : AirExpr}
    (hl : ExprRefines l l') (hr : ExprRefines r r') :
    ExprRefines (.binop op l r) (.binop op l' r') := by
  intro env
  exact refines_bind (hl env) (fun _ => refines_bind (hr env) (fun _ => refines_refl _))

theorem exprRefines_cmp (c : IntCond) {l l' r r' : AirExpr}
    (hl : ExprRefines l l') (hr : ExprRefines r r') :
    ExprRefines (.cmp c l r) (.cmp c l' r') := by
  intro env
  exact refines_bind (hl env) (fun _ => refines_bind (hr env) (fun _ => refines_refl _))

theorem exprRefines_select {c c' t t' f f' : AirExpr}
    (hc : ExprRefines c c') (ht : ExprRefines t t') (hf : ExprRefines f f') :
    ExprRefines (.select c t f) (.select c' t' f') := by
  intro env
  exact refines_bind (hc env) fun _ =>
    refines_bind (ht env) fun _ =>
      refines_bind (hf env) fun _ => refines_refl _

theorem exprRefines_assume {c c' b b' : AirExpr}
    (hc : ExprRefines c c') (hb : ExprRefines b b') :
    ExprRefines (.assume c b) (.assume c' b') := by
  intro env
  refine refines_bind (hc env) fun vc => ?_
  by_cases h0 : vc == 0#64
  · simp [h0]; exact refines_refl _
  · simp [h0]; exact hb env

/-! ### SSA Basic Blocks & Fuel-Bounded CFG Execution -/

/-- SSA environment paired with flat little-endian byte-addressed memory. -/
structure AirState where
  env : ValId → BitVec 64
  mem : ByteMem

/-- Update an SSA variable binding in `AirState`. -/
def AirState.set (st : AirState) (id : ValId) (v : BitVec 64) : AirState :=
  { st with env := fun k => if k == id then v else st.env k }

@[simp] theorem AirState.set_same (st : AirState) (id : ValId) (v : BitVec 64) :
    (st.set id v).env id = v := by
  simp [AirState.set]

theorem AirState.set_other (st : AirState) (id k : ValId) (v : BitVec 64) (h : k ≠ id) :
    (st.set id v).env k = st.env k := by
  simp [AirState.set, h]

/-- Observable AIR execution result: return value paired with final observable memory. -/
abbrev AirResult := Outcome (BitVec 64 × ByteMem)

/-- Standard Alive2 refinement over `AirResult`: if `src` is not UB, `dst` returns the
    exact same value and observable memory (or traps identically). -/
def AirRefines (src dst : AirResult) : Prop :=
  Refines src dst

theorem airRefines_refl (r : AirResult) : AirRefines r r := refines_refl r

theorem airRefines_trans {a b c : AirResult}
    (hab : AirRefines a b) (hbc : AirRefines b c) : AirRefines a c :=
  refines_trans hab hbc

theorem airRefines_of_ub (dst : AirResult) : AirRefines .ub dst :=
  refines_of_ub dst

/-- Single AIR basic-block instruction. -/
inductive AirInst where
  | assign (dst : ValId) (rhs : AirExpr)
  | load64 (dst : ValId) (addr : AirExpr)
  | store64 (addr val : AirExpr)
  | assume (cond : AirExpr)
  | checkedBounds (idx len : AirExpr)
  deriving DecidableEq, Repr

/-- Basic-block terminator. -/
inductive AirTerm where
  | ret (val : AirExpr)
  | jmp (target : BlockId)
  | br (cond : AirExpr) (tBlock fBlock : BlockId)
  deriving DecidableEq, Repr

/-- An AIR basic block: straight-line instructions followed by a terminator. -/
structure AirBlock where
  insts : List AirInst
  term  : AirTerm
  deriving DecidableEq, Repr

/-- Control-flow graph mapping block IDs to basic blocks. -/
abbrev AirCfg := BlockId → Option AirBlock

/-- Execute a single AIR instruction on `AirState`. -/
def execAirInst (st : AirState) : AirInst → Outcome AirState
  | .assign dst rhs =>
    Outcome.bind (evalExpr st.env rhs) fun v => .ok (st.set dst v)
  | .load64 dst addr =>
    Outcome.bind (evalExpr st.env addr) fun a => .ok (st.set dst (load64 st.mem a))
  | .store64 addr val =>
    Outcome.bind (evalExpr st.env addr) fun a =>
      Outcome.bind (evalExpr st.env val) fun v =>
        .ok { st with mem := store64 st.mem a v }
  | .assume cond =>
    Outcome.bind (evalExpr st.env cond) fun c =>
      if c == 0#64 then .ub else .ok st
  | .checkedBounds idx len =>
    Outcome.bind (evalExpr st.env idx) fun vi =>
      Outcome.bind (evalExpr st.env len) fun vl =>
        if vi.ult vl then .ok st else .trap

/-- Execute a list of AIR instructions sequentially. -/
def execAirInsts (st : AirState) : List AirInst → Outcome AirState
  | [] => .ok st
  | inst :: rest =>
    Outcome.bind (execAirInst st inst) fun st' => execAirInsts st' rest

@[simp] theorem execAirInsts_nil (st : AirState) : execAirInsts st [] = .ok st := rfl

@[simp] theorem execAirInsts_cons (st : AirState) (inst : AirInst) (rest : List AirInst) :
    execAirInsts st (inst :: rest) =
      Outcome.bind (execAirInst st inst) (fun st' => execAirInsts st' rest) := rfl

theorem execAirInsts_append (st : AirState) (xs ys : List AirInst) :
    execAirInsts st (xs ++ ys) =
      Outcome.bind (execAirInsts st xs) (fun st' => execAirInsts st' ys) := by
  induction xs generalizing st with
  | nil => simp [execAirInsts]
  | cons inst rest ih =>
    simp only [List.cons_append, execAirInsts_cons]
    cases h : execAirInst st inst with
    | ub => rfl
    | trap => rfl
    | ok st' => exact ih st'

/-- Execute a standalone returning basic block (`ret` returns value + memory; branches trap). -/
def execAirBlock (b : AirBlock) (st : AirState) : AirResult :=
  Outcome.bind (execAirInsts st b.insts) fun st' =>
    match b.term with
    | .ret val =>
      Outcome.bind (evalExpr st'.env val) fun v => .ok (v, st'.mem)
    | .jmp _ => .trap
    | .br _ _ _ => .trap

/-- Block-level Alive2 refinement: for every initial state `st`, `after` refines `before`. -/
def BlockRefines (before after : AirBlock) : Prop :=
  ∀ st, AirRefines (execAirBlock before st) (execAirBlock after st)

theorem blockRefines_refl (b : AirBlock) : BlockRefines b b :=
  fun _ => airRefines_refl _

theorem blockRefines_trans {b1 b2 b3 : AirBlock}
    (h12 : BlockRefines b1 b2) (h23 : BlockRefines b2 b3) : BlockRefines b1 b3 :=
  fun st => airRefines_trans (h12 st) (h23 st)

/--
Fuel-bounded CFG execution:
- Returns `none` if fuel runs out before reaching a `ret` / `trap` / `ub`.
- Returns `some res` once execution terminates with observable result `res : AirResult`.
-/
def runAirCfg : Nat → AirCfg → BlockId → AirState → Option AirResult
  | 0, _, _, _ => none
  | fuel + 1, cfg, bb, st =>
    match cfg bb with
    | none => some .ub
    | some blk =>
      match execAirInsts st blk.insts with
      | .ub => some .ub
      | .trap => some .trap
      | .ok st' =>
        match blk.term with
        | .ret val =>
          some (Outcome.bind (evalExpr st'.env val) fun v => .ok (v, st'.mem))
        | .jmp tgt =>
          runAirCfg fuel cfg tgt st'
        | .br cond tBlock fBlock =>
          match evalExpr st'.env cond with
          | .ub => some .ub
          | .trap => some .trap
          | .ok vc =>
            let tgt := if vc != 0#64 then tBlock else fBlock
            runAirCfg fuel cfg tgt st'

/-- Determinism of CFG execution. -/
theorem runAirCfg_deterministic (fuel : Nat) (cfg : AirCfg) (bb : BlockId) (st : AirState)
    (r1 r2 : AirResult)
    (h1 : runAirCfg fuel cfg bb st = some r1)
    (h2 : runAirCfg fuel cfg bb st = some r2) : r1 = r2 := by
  rw [h1] at h2
  exact Option.some.inj h2

/-- Fuel monotonicity: if a CFG terminates with `fuel` steps, adding more fuel gives the exact same result. -/
theorem runAirCfg_mono (fuel extra : Nat) (cfg : AirCfg) (bb : BlockId) (st : AirState)
    (res : AirResult)
    (h : runAirCfg fuel cfg bb st = some res) :
    runAirCfg (fuel + extra) cfg bb st = some res := by
  induction fuel generalizing bb st with
  | zero => simp [runAirCfg] at h
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [runAirCfg] at h ⊢
    cases hblk : cfg bb with
    | none => simp [hblk] at h ⊢; exact h
    | some blk =>
      simp only [hblk] at h ⊢
      cases hinst : execAirInsts st blk.insts with
      | ub => simp [hinst] at h ⊢; exact h
      | trap => simp [hinst] at h ⊢; exact h
      | ok st' =>
        simp only [hinst] at h ⊢
        cases hterm : blk.term with
        | ret val => simp [hterm] at h ⊢; exact h
        | jmp tgt =>
          simp only [hterm] at h ⊢
          exact ih tgt st' h
        | br cond tBlock fBlock =>
          simp only [hterm] at h ⊢
          cases hc : evalExpr st'.env cond with
          | ub => simp [hc] at h ⊢; exact h
          | trap => simp [hc] at h ⊢; exact h
          | ok vc =>
            simp only [hc] at h ⊢
            exact ih (if vc != 0#64 then tBlock else fBlock) st' h

end BlazeSemantics.Air
