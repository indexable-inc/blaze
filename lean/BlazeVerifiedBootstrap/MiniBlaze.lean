import BlazeAarch64.Armv8Isa
import BlazeSemantics.AArch64

/-!
# BlazeVerifiedBootstrap.MiniBlaze — Formal Core-Blaze Source Language

Defines an executable core subset of Blaze (`MiniBlaze`) with:
- 64-bit bitvector constants (`BitVec 64`) and local variables (`VarId`),
- Unary (`neg`, `bnot`, `lnot`) and binary (`add`, `sub`, `mul`, `and`, `or`, `xor`, `shl`, `lsr`,
  `eq`, `ult`, `slt`) operations,
- Bounded-slice linear memory `load64` (expression) and `store64` (statement), sharing
  `BlazeAarch64.Mem` / `load64` / `store64` directly with zero duplicate memory model,
- Structured statements (`skip`, `seq`, `letBind`, `assign`, `ifElse`, `whileLoop`, `store64`),
  functions (`Func`), and programs (`Program`),
- Fuel-bounded deterministic operational semantics (`evalExpr`, `evalStmt`, `evalFunc`, `evalProg`),
- Determinism (`evalStmt_deterministic`, `evalProg_deterministic`), fuel monotonicity
  (`evalStmt_mono`, `evalProg_mono`), exact loop back-edge counting (`execBackEdges`), and
  bounded-slice address containment (`sliceAddr_in_bounds`).

Core Lean 4 only — zero `sorry`, zero custom axioms.
-/

namespace BlazeVerifiedBootstrap.MiniBlaze

open BlazeAarch64

/-- Local variable slot identifier (`0, 1, 2, ...`). -/
abbrev VarId := Nat

/-- Unary 64-bit bitvector operators. -/
inductive UnOp where
  | neg   -- Two's-complement negation (`0 - x`)
  | bnot  -- Bitwise complement (`~~~x`)
  | lnot  -- Logical negation (`if x == 0 then 1 else 0`)
  deriving DecidableEq, Repr

/-- Binary 64-bit bitvector arithmetic, bitwise, shift, and comparison operators. -/
inductive BinOp where
  | add   -- Wrapping 64-bit addition
  | sub   -- Wrapping 64-bit subtraction
  | mul   -- Wrapping 64-bit multiplication
  | and   -- Bitwise AND
  | or    -- Bitwise OR
  | xor   -- Bitwise XOR
  | shl   -- Logical shift left (shift amount mod 64, matching AArch64 `LSLV`)
  | lsr   -- Logical shift right (shift amount mod 64, matching AArch64 `LSRV`)
  | eq    -- Equality (`if x == y then 1 else 0`)
  | ult   -- Unsigned less-than (`if x.ult y then 1 else 0`)
  | slt   -- Signed less-than (`if x.slt y then 1 else 0`)
  deriving DecidableEq, Repr

/-- Core-Blaze expressions evaluating to a 64-bit bitvector. -/
inductive Expr where
  | const  (val : BitVec 64)
  | var    (id : VarId)
  | unary  (op : UnOp) (e : Expr)
  | binary (op : BinOp) (lhs rhs : Expr)
  | load64 (off : Expr)
  deriving DecidableEq, Repr

/-- Core-Blaze structured statements. -/
inductive Stmt where
  | skip
  | seq       (s1 s2 : Stmt)
  | letBind   (id : VarId) (rhs : Expr)
  | assign    (id : VarId) (rhs : Expr)
  | ifElse    (cond : Expr) (thenBranch elseBranch : Stmt)
  | whileLoop (cond : Expr) (body : Stmt)
  | store64   (off val : Expr)
  deriving DecidableEq, Repr

/-- A `MiniBlaze` function with parameter count, local count, body statement, and return expression. -/
structure Func where
  name      : String
  numParams : Nat
  numLocals : Nat
  body      : Stmt
  retExpr   : Expr
  deriving DecidableEq, Repr

/-- A `MiniBlaze` program with a single entry function. -/
structure Program where
  entry : Func
  deriving DecidableEq, Repr

/-! ### Bounded Linear-Memory Slice Configuration & Execution State -/

/-- Bounded power-of-two linear-memory slice configuration matching Blaze's `x26`/`x25` ABI. -/
structure SliceConfig where
  base : BitVec 64
  mask : BitVec 64
  deriving DecidableEq, Repr

/-- Compute the masked linear-memory address `cfg.base + (off &&& cfg.mask)`. -/
def sliceAddr (cfg : SliceConfig) (off : BitVec 64) : BitVec 64 :=
  cfg.base + (off &&& cfg.mask)

/-- Local variable environment mapping `VarId → BitVec 64`. -/
abbrev Env := VarId → BitVec 64

/-- Pointwise environment update. -/
def Env.update (env : Env) (x : VarId) (v : BitVec 64) : Env :=
  fun y => if y == x then v else env y

/-- Initial local environment populated from `args` (unpassed slots default to `0#64`). -/
def initialEnv (args : List (BitVec 64)) : Env :=
  fun i => args.getD i 0#64

/-- Combined source-language execution state: local environment + shared AArch64 byte memory. -/
structure ExecState where
  env : Env
  mem : BlazeAarch64.Mem

/-! ### Deterministic Operational Semantics -/

/-- Evaluate a unary 64-bit operator. -/
def evalUnOp (op : UnOp) (x : BitVec 64) : BitVec 64 :=
  match op with
  | .neg  => 0#64 - x
  | .bnot => ~~~x
  | .lnot => if x == 0#64 then 1#64 else 0#64

/-- Evaluate a binary 64-bit operator. -/
def evalBinOp (op : BinOp) (x y : BitVec 64) : BitVec 64 :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .and => x &&& y
  | .or  => x ||| y
  | .xor => x ^^^ y
  | .shl => x <<< (y.toNat % 64)
  | .lsr => x >>> (y.toNat % 64)
  | .eq  => if x == y then 1#64 else 0#64
  | .ult => if x.ult y then 1#64 else 0#64
  | .slt => if x.slt y then 1#64 else 0#64

/-- Total structural evaluation of a `MiniBlaze` expression. -/
def evalExpr (cfg : SliceConfig) (st : ExecState) : Expr → BitVec 64
  | .const v => v
  | .var id => st.env id
  | .unary op e => evalUnOp op (evalExpr cfg st e)
  | .binary op l r => evalBinOp op (evalExpr cfg st l) (evalExpr cfg st r)
  | .load64 off => BlazeAarch64.load64 st.mem (sliceAddr cfg (evalExpr cfg st off))

/-- Fuel-bounded deterministic operational semantics for `MiniBlaze` statements. -/
def evalStmt (cfg : SliceConfig) : Nat → ExecState → Stmt → Option ExecState
  | 0, _, _ => none
  | fuel + 1, st, stmt =>
    match stmt with
    | .skip => some st
    | .seq s1 s2 =>
      match evalStmt cfg fuel st s1 with
      | none => none
      | some st1 => evalStmt cfg fuel st1 s2
    | .letBind id rhs =>
      some { st with env := st.env.update id (evalExpr cfg st rhs) }
    | .assign id rhs =>
      some { st with env := st.env.update id (evalExpr cfg st rhs) }
    | .ifElse cond t f =>
      if evalExpr cfg st cond != 0#64 then
        evalStmt cfg fuel st t
      else
        evalStmt cfg fuel st f
    | .whileLoop cond body =>
      if evalExpr cfg st cond != 0#64 then
        match evalStmt cfg fuel st body with
        | none => none
        | some st1 => evalStmt cfg fuel st1 (.whileLoop cond body)
      else
        some st
    | .store64 off val =>
      let addr := sliceAddr cfg (evalExpr cfg st off)
      let v := evalExpr cfg st val
      some { st with mem := BlazeAarch64.store64 st.mem addr v }

/-- Exact count of `while` back-edges executed by `evalStmt` on a terminating trace. -/
def execBackEdges (cfg : SliceConfig) : Nat → ExecState → Stmt → Nat
  | 0, _, _ => 0
  | fuel + 1, st, stmt =>
    match stmt with
    | .skip => 0
    | .letBind _ _ => 0
    | .assign _ _ => 0
    | .store64 _ _ => 0
    | .seq s1 s2 =>
      match evalStmt cfg fuel st s1 with
      | none => 0
      | some st1 => execBackEdges cfg fuel st s1 + execBackEdges cfg fuel st1 s2
    | .ifElse cond t f =>
      if evalExpr cfg st cond != 0#64 then
        execBackEdges cfg fuel st t
      else
        execBackEdges cfg fuel st f
    | .whileLoop cond body =>
      if evalExpr cfg st cond != 0#64 then
        match evalStmt cfg fuel st body with
        | none => 0
        | some st1 =>
          execBackEdges cfg fuel st body + 1 + execBackEdges cfg fuel st1 (.whileLoop cond body)
      else
        0

/-- Evaluate a `MiniBlaze` function with argument list `args` and initial byte memory `mem`. -/
def evalFunc (cfg : SliceConfig) (fuel : Nat) (mem : BlazeAarch64.Mem)
    (args : List (BitVec 64)) (fn : Func) : Option (BitVec 64 × BlazeAarch64.Mem) :=
  match evalStmt cfg fuel ⟨initialEnv args, mem⟩ fn.body with
  | none => none
  | some st' => some (evalExpr cfg st' fn.retExpr, st'.mem)

/-- Evaluate a `MiniBlaze` program's entry function. -/
def evalProg (cfg : SliceConfig) (fuel : Nat) (mem : BlazeAarch64.Mem)
    (args : List (BitVec 64)) (p : Program) : Option (BitVec 64 × BlazeAarch64.Mem) :=
  evalFunc cfg fuel mem args p.entry

/-! ### Determinism, Fuel Monotonicity & Slice-Bounds Theorems -/

/-- Expression evaluation is deterministic. -/
theorem evalExpr_deterministic (cfg : SliceConfig) (st : ExecState) (e : Expr) (v1 v2 : BitVec 64)
    (h1 : evalExpr cfg st e = v1) (h2 : evalExpr cfg st e = v2) : v1 = v2 := by
  rw [← h1, h2]

/-- Statement evaluation is deterministic. -/
theorem evalStmt_deterministic (cfg : SliceConfig) (fuel : Nat) (st : ExecState) (s : Stmt)
    (st1 st2 : ExecState)
    (h1 : evalStmt cfg fuel st s = some st1) (h2 : evalStmt cfg fuel st s = some st2) :
    st1 = st2 := by
  rw [h1] at h2
  exact Option.some.inj h2

/-- Program evaluation is deterministic. -/
theorem evalProg_deterministic (cfg : SliceConfig) (fuel : Nat) (mem : BlazeAarch64.Mem)
    (args : List (BitVec 64)) (p : Program) (r1 r2 : BitVec 64 × BlazeAarch64.Mem)
    (h1 : evalProg cfg fuel mem args p = some r1) (h2 : evalProg cfg fuel mem args p = some r2) :
    r1 = r2 := by
  rw [h1] at h2
  exact Option.some.inj h2

/-- Fuel monotonicity for statements: if `evalStmt` succeeds with `f1`, it yields the exact same
state for any `f2 ≥ f1`. -/
theorem evalStmt_mono (cfg : SliceConfig) (f1 f2 : Nat) (hle : f1 ≤ f2)
    (st : ExecState) (s : Stmt) (st' : ExecState)
    (h : evalStmt cfg f1 st s = some st') :
    evalStmt cfg f2 st s = some st' := by
  induction f1 generalizing f2 st s st' with
  | zero =>
    simp [evalStmt] at h
  | succ k ih =>
    cases f2 with
    | zero => omega
    | succ m =>
      have hkm : k ≤ m := by omega
      cases s with
      | skip =>
        simpa [evalStmt] using h
      | letBind id rhs =>
        simpa [evalStmt] using h
      | assign id rhs =>
        simpa [evalStmt] using h
      | store64 off val =>
        simpa [evalStmt] using h
      | seq s1 s2 =>
        simp only [evalStmt] at h ⊢
        cases h1 : evalStmt cfg k st s1 with
        | none => rw [h1] at h; cases h
        | some st1 =>
          rw [h1] at h
          have h1' := ih m hkm st s1 st1 h1
          rw [h1']
          exact ih m hkm st1 s2 st' h
      | ifElse cond t f =>
        simp only [evalStmt] at h ⊢
        split at h
        · rename_i hc
          simp only [hc, ↓reduceIte]
          exact ih m hkm st t st' h
        · rename_i hc
          simp only [hc]
          exact ih m hkm st f st' h
      | whileLoop cond body =>
        simp only [evalStmt] at h ⊢
        split at h
        · rename_i hc
          simp only [hc, ↓reduceIte]
          cases hb : evalStmt cfg k st body with
          | none => rw [hb] at h; cases h
          | some st1 =>
            rw [hb] at h
            have hb' := ih m hkm st body st1 hb
            rw [hb']
            exact ih m hkm st1 (.whileLoop cond body) st' h
        · rename_i hc
          simp only [hc]
          exact h

/-- Fuel monotonicity for programs. -/
theorem evalProg_mono (cfg : SliceConfig) (f1 f2 : Nat) (hle : f1 ≤ f2)
    (mem : BlazeAarch64.Mem) (args : List (BitVec 64)) (p : Program)
    (res : BitVec 64 × BlazeAarch64.Mem)
    (h : evalProg cfg f1 mem args p = some res) :
    evalProg cfg f2 mem args p = some res := by
  simp only [evalProg, evalFunc] at h ⊢
  cases hs : evalStmt cfg f1 ⟨initialEnv args, mem⟩ p.entry.body with
  | none => rw [hs] at h; cases h
  | some st' =>
    rw [hs] at h
    rw [evalStmt_mono cfg f1 f2 hle _ _ st' hs]
    exact h

/-- Every `MiniBlaze` `load64`/`store64` address stays strictly within `[base, base + 2^k)`. -/
theorem sliceAddr_in_bounds (cfg : SliceConfig) (off : BitVec 64) (k : Nat)
    (hk : k < 64)
    (hmask : cfg.mask = ((1#64 : BitVec 64) <<< k) - 1#64)
    (hbound : cfg.base.toNat + 2 ^ k ≤ 2 ^ 64) :
    cfg.base.toNat ≤ (sliceAddr cfg off).toNat ∧
    (sliceAddr cfg off).toNat < cfg.base.toNat + 2 ^ k := by
  unfold sliceAddr
  rw [hmask]
  exact BlazeSemantics.AArch64.masked_offset_in_slice_bounds cfg.base off k hk hbound

/-- Convenience: `evalStmt` preserves `execBackEdges` under fuel monotonicity. -/
theorem execBackEdges_mono (cfg : SliceConfig) (f1 f2 : Nat) (hle : f1 ≤ f2)
    (st : ExecState) (s : Stmt) (st' : ExecState)
    (h : evalStmt cfg f1 st s = some st') :
    execBackEdges cfg f2 st s = execBackEdges cfg f1 st s := by
  induction f1 generalizing f2 st s st' with
  | zero => simp [evalStmt] at h
  | succ k ih =>
    cases f2 with
    | zero => omega
    | succ m =>
      have hkm : k ≤ m := by omega
      cases s with
      | skip | letBind _ _ | assign _ _ | store64 _ _ => rfl
      | seq s1 s2 =>
        simp only [evalStmt] at h
        cases h1 : evalStmt cfg k st s1 with
        | none => rw [h1] at h; cases h
        | some st1 =>
          rw [h1] at h
          have h1' := evalStmt_mono cfg k m hkm st s1 st1 h1
          simp only [execBackEdges, h1, h1']
          rw [ih m hkm st s1 st1 h1, ih m hkm st1 s2 st' h]
      | ifElse cond t f =>
        simp only [evalStmt] at h
        simp only [execBackEdges]
        split at h
        · rename_i hc
          simp only [hc, ↓reduceIte]
          exact ih m hkm st t st' h
        · rename_i hc
          simp only [hc]
          exact ih m hkm st f st' h
      | whileLoop cond body =>
        simp only [evalStmt] at h
        simp only [execBackEdges]
        split at h
        · rename_i hc
          simp only [hc, ↓reduceIte]
          cases hb : evalStmt cfg k st body with
          | none => rw [hb] at h; cases h
          | some st1 =>
            rw [hb] at h
            have hb' := evalStmt_mono cfg k m hkm st body st1 hb
            simp only [hb']
            rw [ih m hkm st body st1 hb, ih m hkm st1 (.whileLoop cond body) st' h]
        · rename_i hc
          simp [hc]

end BlazeVerifiedBootstrap.MiniBlaze
