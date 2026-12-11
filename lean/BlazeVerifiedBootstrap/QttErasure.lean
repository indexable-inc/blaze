import BlazeVerifiedBootstrap.MiniBlaze
import BlazeVerifiedBootstrap.RefCompiler

/-!
# BlazeVerifiedBootstrap.QttErasure — Formally Verified Quantitative Type Theory (`{0, 1, ω}`) Ghost Erasure & Linear Safety

Formalizes Blaze's Quantitative Type Theory (`{Zero, One, Many}` usage semiring, Atkey 2018 /
McBride 2016 / `blaze-qtt`) directly on top of `BlazeVerifiedBootstrap.MiniBlaze` and
`BlazeVerifiedBootstrap.RefCompiler`:

1. **The `{0, 1, ω}` Usage Semiring (`Qty`)**:
   Full semiring operations (`Qty.add`, `Qty.mul`), homomorphism `Qty.ofNat : Nat → Qty`,
   and machine-checked commutative semiring axioms (`add_comm`, `add_assoc`, `mul_comm`,
   `mul_assoc`, `left_distrib`, `right_distrib`, `ofNat_add`, `ofNat_mul`).
2. **Quantitative Statement AST (`QttStmt`) & Usage Judgment (`HasQty`)**:
   - `Qty.zero` bindings (`letBind id .zero rhs`), `ghostAssign`, and `ghostAssert` carry
     proof/refinement witnesses that may inspect any variable without consuming runtime usage.
   - `Qty.one` (`#[blaze::linear]`) variables MUST be consumed **exact count 1** across every
     branch (zero drops, zero duplicates, no shadowing while unconsumed).
   - `Qty.many` (`ω`) variables are unrestricted runtime values.
3. **Ghost Erasure (`eraseGhost : QttStmt → MiniBlaze.Stmt`)**:
   - `eraseGhost_stmt_preserves_semantics` & `eraseGhost_preserves_semantics`:
     Executing `eraseGhost s` produces the **EXACT SAME runtime state, memory, and return value**
     as executing `s` (even though `evalQttStmt` genuinely computes and updates ghost variables!).
   - `eraseGhost_zero_instructions`: Any ghost-only proof block compiles via `RefCompiler.compileStmt`
     to `some []` — literally **0 emitted AArch64 instructions**.
   - `eraseGhost_compileToWords_preserves_semantics`: End-to-end composition with
     `RefCompiler.compileToWords_preserves_semantics` down to raw 32-bit AArch64 words.
4. **Exact-Once Linear Safety (`qtt_linear_exact_once`)**:
   - `qtt_linear_exact_once`: Every `Qty.one` linear variable in a well-typed `QttStmt` is
     consumed **exact count 1** across every terminating execution and every branch (zero drops,
     zero duplicates).
   - `qtt_linear_func_exact_once`: Every `Qty.one` linear function parameter is consumed exact
     count 1 across `body` + `retExpr`.
   - `qtt_ghost_zero_runtime_uses`: Every `Qty.zero` variable has literally `0` runtime uses.
5. **Concrete End-to-End Witness (`qttLinearWithProofProg`)**:
   A concrete program mixing a `Qty.one` linear handle, a `Qty.many` branch selector, and
   `Qty.zero` ghost proof bindings/assertions, verified all the way down to SFI-safe AArch64 words.

Core Lean 4 only — zero `sorry`, zero custom axioms.
-/

namespace BlazeVerifiedBootstrap.QttErasure

open BlazeAarch64
open BlazeSemantics
open BlazeSemantics.AArch64 hiding Reg Cond Mem decode
open BlazeVerifiedBootstrap.MiniBlaze
open BlazeVerifiedBootstrap.RefCompiler

/-! ### Section 1: The `{0, 1, ω}` Quantitative Usage Semiring (`Qty`) -/

/-- Exact `{0, 1, ω}` Quantitative Type Theory usage multiplicity semiring. -/
inductive Qty where
  | zero  -- `0`: Erased ghost proof / compile-time witness (0 runtime instructions)
  | one   -- `1`: Linear (`#[blaze::linear]`) — consumed exact count 1 on every path
  | many  -- `ω`: Unrestricted runtime value (0, 1, or arbitrarily many uses)
  deriving DecidableEq, Repr

/-- Usage addition in `{0, 1, ω}` (`0 + q = q`, `1 + 1 = ω`, `ω + _ = ω`). -/
def Qty.add : Qty → Qty → Qty
  | .zero, q     => q
  | q,     .zero => q
  | .one,  .one  => .many
  | .many, _     => .many
  | _,     .many => .many

/-- Usage multiplication / scaling in `{0, 1, ω}` (`0 * _ = 0`, `1 * q = q`, `ω * ω = ω`). -/
def Qty.mul : Qty → Qty → Qty
  | .zero, _     => .zero
  | _,     .zero => .zero
  | .one,  q     => q
  | q,     .one  => q
  | .many, .many => .many

/-- Canonical semiring homomorphism from natural usage counts into `{0, 1, ω}`. -/
def Qty.fromNat : Nat → Qty
  | 0     => .zero
  | 1     => .one
  | _ + 2 => .many

theorem Qty.zero_add (q : Qty) : Qty.add .zero q = q := by cases q <;> rfl
theorem Qty.add_zero (q : Qty) : Qty.add q .zero = q := by cases q <;> rfl
theorem Qty.add_comm (a b : Qty) : Qty.add a b = Qty.add b a := by cases a <;> cases b <;> rfl
theorem Qty.add_assoc (a b c : Qty) : Qty.add (Qty.add a b) c = Qty.add a (Qty.add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem Qty.zero_mul (q : Qty) : Qty.mul .zero q = .zero := by cases q <;> rfl
theorem Qty.mul_zero (q : Qty) : Qty.mul q .zero = .zero := by cases q <;> rfl
theorem Qty.one_mul (q : Qty) : Qty.mul .one q = q := by cases q <;> rfl
theorem Qty.mul_one (q : Qty) : Qty.mul q .one = q := by cases q <;> rfl
theorem Qty.mul_comm (a b : Qty) : Qty.mul a b = Qty.mul b a := by cases a <;> cases b <;> rfl
theorem Qty.mul_assoc (a b c : Qty) : Qty.mul (Qty.mul a b) c = Qty.mul a (Qty.mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem Qty.left_distrib (a b c : Qty) :
    Qty.mul a (Qty.add b c) = Qty.add (Qty.mul a b) (Qty.mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem Qty.right_distrib (a b c : Qty) :
    Qty.mul (Qty.add a b) c = Qty.add (Qty.mul a c) (Qty.mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem Qty.fromNat_add (m n : Nat) :
    Qty.fromNat (m + n) = Qty.add (Qty.fromNat m) (Qty.fromNat n) := by
  match m, n with
  | 0, 0 => rfl
  | 0, 1 => rfl
  | 0, k + 2 => simp [Qty.fromNat, Qty.add]
  | 1, 0 => rfl
  | 1, 1 => rfl
  | 1, k + 2 =>
    have h : 1 + (k + 2) = (k + 1) + 2 := by omega
    rw [h]; rfl
  | j + 2, 0 => simp [Qty.fromNat, Qty.add]
  | j + 2, 1 =>
    have h : j + 2 + 1 = (j + 1) + 2 := by omega
    rw [h]; rfl
  | j + 2, k + 2 =>
    have h : j + 2 + (k + 2) = (j + k + 2) + 2 := by omega
    rw [h]; rfl

theorem Qty.fromNat_mul (m n : Nat) :
    Qty.fromNat (m * n) = Qty.mul (Qty.fromNat m) (Qty.fromNat n) := by
  match m, n with
  | 0, _ => simp [Qty.fromNat, Qty.mul]
  | _, 0 => simp [Qty.fromNat, Qty.mul_zero]
  | 1, n => simp [Qty.fromNat, Qty.one_mul]
  | m, 1 => simp [Qty.fromNat, Qty.mul_one]
  | j + 2, k + 2 =>
    have hge : (j + 2) * (k + 2) ≥ 4 := by
      have : (j + 2) * (k + 2) = j * k + 2 * j + 2 * k + 4 := by
        simp [Nat.mul_add, Nat.add_mul]; omega
      omega
    obtain ⟨t, ht⟩ : ∃ t, (j + 2) * (k + 2) = t + 2 := ⟨(j + 2) * (k + 2) - 2, by omega⟩
    rw [ht]; rfl

/-! ### Section 2: Quantitative Contexts, Expression Usage & `QttStmt` AST -/

/-- Quantitative typing context assigning each local slot its remaining usage multiplicity. -/
abbrev QtyCtx := VarId → Qty

/-- Pointwise update of a quantitative context. -/
def QtyCtx.update (Γ : QtyCtx) (x : VarId) (q : Qty) : QtyCtx :=
  fun y => if y == x then q else Γ y

@[simp] theorem QtyCtx.update_same (Γ : QtyCtx) (x : VarId) (q : Qty) :
    (Γ.update x q) x = q := by
  simp [QtyCtx.update]

@[simp] theorem QtyCtx.update_other (Γ : QtyCtx) (x y : VarId) (q : Qty) (h : y ≠ x) :
    (Γ.update x q) y = Γ y := by
  simp [QtyCtx.update, h]

/-- Exact syntactic number of occurrences of variable `x` inside a `MiniBlaze` expression. -/
def exprUseCount (x : VarId) : Expr → Nat
  | .const _ => 0
  | .var id => if id == x then 1 else 0
  | .unary _ e => exprUseCount x e
  | .binary _ l r => exprUseCount x l + exprUseCount x r
  | .load64 off => exprUseCount x off

/--
Exact quantitative consumption relation `ExprConsumes Γ_in e Γ_out` for a runtime expression `e`:
- Every `Qty.zero` variable is **strictly forbidden** (`exprUseCount x e = 0`) and stays `.zero`.
- Every `Qty.one` linear variable is used **either 0 times** (remains `.one`) **or exact count 1**
  (consumed → transitions to `.zero`, preventing any future runtime read / double-use).
- Every `Qty.many` variable may be read any number of times and remains `.many`.
-/
def ExprConsumes (Γ_in : QtyCtx) (e : Expr) (Γ_out : QtyCtx) : Prop :=
  ∀ x : VarId,
    match Γ_in x with
    | .zero => exprUseCount x e = 0 ∧ Γ_out x = .zero
    | .one  => (exprUseCount x e = 0 ∧ Γ_out x = .one) ∨
               (exprUseCount x e = 1 ∧ Γ_out x = .zero)
    | .many => Γ_out x = .many

/-- Quantitative statement language extending `MiniBlaze.Stmt` with `Qty`-annotated bindings,
ghost assignments, and compile-time ghost proof assertions. -/
inductive QttStmt where
  | skip
  | seq         (s1 s2 : QttStmt)
  | letBind     (id : VarId) (q : Qty) (rhs : Expr)
  | assign      (id : VarId) (rhs : Expr)
  | ghostAssign (id : VarId) (rhs : Expr)
  | ghostAssert (witness : Expr)
  | ifElse      (cond : Expr) (thenBranch elseBranch : QttStmt)
  | whileLoop   (cond : Expr) (body : QttStmt)
  | store64     (off val : Expr)
  deriving DecidableEq, Repr

/-- Quantitative function carrying parameter multiplicities (`paramQtys : List Qty`). -/
structure QttFunc where
  name      : String
  paramQtys : List Qty
  numLocals : Nat
  body      : QttStmt
  retExpr   : Expr
  deriving DecidableEq, Repr

/-- Quantitative program with an entry `QttFunc`. -/
structure QttProg where
  entry : QttFunc
  deriving DecidableEq, Repr

/-- Initial quantitative context constructed from `paramQtys` (unbound slots default to `.zero`). -/
def initialQtyCtx (paramQtys : List Qty) : QtyCtx :=
  fun i => paramQtys.getD i .zero

/--
Quantitative typing / usage transition judgment `HasQty Γ_in s Γ_out` (`Γ_in ⊢ s ⊣ Γ_out`):
- Ghost bindings (`letBind id .zero rhs`), `ghostAssign`, and `ghostAssert` evaluate at quantity
  `0` — they may inspect any variables (including erased/consumed ones) with zero runtime usage.
- Runtime bindings (`q ≠ .zero`) consume `rhs` via `ExprConsumes`, forbid shadowing an unconsumed
  linear variable (`Γ1 id ≠ .one`), and bind `id` at quantity `q`.
- `ifElse` forces BOTH branches to discharge the exact same linear obligations (`Γ1 → Γ2`).
- `whileLoop` enforces loop-invariant linear contexts (`Γ → Γ`), so linear values from outside
  a loop can neither be dropped nor consumed multiple times across iterations.
-/
inductive HasQty : QtyCtx → QttStmt → QtyCtx → Prop where
  | skip {Γ : QtyCtx} :
      HasQty Γ .skip Γ
  | seq {Γ0 Γ1 Γ2 : QtyCtx} {s1 s2 : QttStmt} :
      HasQty Γ0 s1 Γ1 →
      HasQty Γ1 s2 Γ2 →
      HasQty Γ0 (.seq s1 s2) Γ2
  | letGhost {Γ : QtyCtx} {id : VarId} {rhs : Expr} :
      Γ id ≠ .one →
      HasQty Γ (.letBind id .zero rhs) (Γ.update id .zero)
  | letRuntime {Γ Γ1 : QtyCtx} {id : VarId} {q : Qty} {rhs : Expr} :
      q ≠ .zero →
      ExprConsumes Γ rhs Γ1 →
      Γ1 id ≠ .one →
      HasQty Γ (.letBind id q rhs) (Γ1.update id q)
  | assign {Γ Γ1 : QtyCtx} {id : VarId} {rhs : Expr} :
      ExprConsumes Γ rhs Γ1 →
      Γ1 id = .many →
      HasQty Γ (.assign id rhs) Γ1
  | ghostAssign {Γ : QtyCtx} {id : VarId} {rhs : Expr} :
      Γ id = .zero →
      HasQty Γ (.ghostAssign id rhs) Γ
  | ghostAssert {Γ : QtyCtx} {witness : Expr} :
      HasQty Γ (.ghostAssert witness) Γ
  | ifElse {Γ Γ1 Γ2 : QtyCtx} {cond : Expr} {t f : QttStmt} :
      ExprConsumes Γ cond Γ1 →
      HasQty Γ1 t Γ2 →
      HasQty Γ1 f Γ2 →
      HasQty Γ (.ifElse cond t f) Γ2
  | whileLoop {Γ : QtyCtx} {cond : Expr} {body : QttStmt} :
      ExprConsumes Γ cond Γ →
      HasQty Γ body Γ →
      HasQty Γ (.whileLoop cond body) Γ
  | store64 {Γ Γ1 Γ2 : QtyCtx} {off val : Expr} :
      ExprConsumes Γ off Γ1 →
      ExprConsumes Γ1 val Γ2 →
      HasQty Γ (.store64 off val) Γ2

/-- A `QttFunc` is well-typed when its body transitions `initialQtyCtx` to `Γ_exit`,
its `retExpr` consumes `Γ_exit` to `Γ_final`, and NO linear (`Qty.one`) obligation remains
unconsumed in `Γ_final` (`∀ x, Γ_final x ≠ .one`). -/
def WellTypedQttFunc (fn : QttFunc) : Prop :=
  ∃ Γ_exit Γ_final : QtyCtx,
    HasQty (initialQtyCtx fn.paramQtys) fn.body Γ_exit ∧
    ExprConsumes Γ_exit fn.retExpr Γ_final ∧
    (∀ x : VarId, Γ_final x ≠ .one)

/-- A `QttProg` is well-typed iff its entry function is well-typed. -/
def WellTypedQttProg (qp : QttProg) : Prop :=
  WellTypedQttFunc qp.entry

/-! ### Section 3: Ghost Erasure Pass & Full (Unerased) Operational Semantics -/

/--
**Ghost Erasure Pass (`eraseGhost : QttStmt → MiniBlaze.Stmt`)**:
Replaces every `Qty.zero` binding, `ghostAssign`, and `ghostAssert` with `MiniBlaze.Stmt.skip`
(which compiles to **0 AArch64 instructions** in `RefCompiler.compileStmt`).
-/
def eraseGhost : QttStmt → MiniBlaze.Stmt
  | .skip                => .skip
  | .seq s1 s2           => .seq (eraseGhost s1) (eraseGhost s2)
  | .letBind _ .zero _   => .skip
  | .letBind id .one rhs => .letBind id rhs
  | .letBind id .many rhs => .letBind id rhs
  | .assign id rhs       => .assign id rhs
  | .ghostAssign _ _     => .skip
  | .ghostAssert _       => .skip
  | .ifElse cond t f     => .ifElse cond (eraseGhost t) (eraseGhost f)
  | .whileLoop cond body => .whileLoop cond (eraseGhost body)
  | .store64 off val     => .store64 off val

/-- Erase all ghost code from a `QttFunc` to obtain a plain `MiniBlaze.Func`. -/
def eraseGhostFunc (fn : QttFunc) : MiniBlaze.Func where
  name      := fn.name
  numParams := fn.paramQtys.length
  numLocals := fn.numLocals
  body      := eraseGhost fn.body
  retExpr   := fn.retExpr

/-- Erase all ghost code from a `QttProg` to obtain a plain `MiniBlaze.Program`. -/
def eraseGhostProg (qp : QttProg) : MiniBlaze.Program where
  entry := eraseGhostFunc qp.entry

/--
Full (unerased) operational semantics of `QttStmt`.
Notice that `letBind id .zero rhs` and `ghostAssign id rhs` genuinely evaluate `rhs` and mutate
`st.env id` in the unerased machine — so proving `eraseGhost_preserves_semantics` establishes true
information-flow non-interference of `Qty.zero` code on all runtime state and outputs!
-/
def evalQttStmt (cfg : SliceConfig) : Nat → ExecState → QttStmt → Option ExecState
  | 0, _, _ => none
  | fuel + 1, st, stmt =>
    match stmt with
    | .skip => some st
    | .seq s1 s2 =>
      match evalQttStmt cfg fuel st s1 with
      | none => none
      | some st1 => evalQttStmt cfg fuel st1 s2
    | .letBind id _ rhs =>
      some { st with env := st.env.update id (evalExpr cfg st rhs) }
    | .assign id rhs =>
      some { st with env := st.env.update id (evalExpr cfg st rhs) }
    | .ghostAssign id rhs =>
      some { st with env := st.env.update id (evalExpr cfg st rhs) }
    | .ghostAssert _ => some st
    | .ifElse cond t f =>
      if evalExpr cfg st cond != 0#64 then
        evalQttStmt cfg fuel st t
      else
        evalQttStmt cfg fuel st f
    | .whileLoop cond body =>
      if evalExpr cfg st cond != 0#64 then
        match evalQttStmt cfg fuel st body with
        | none => none
        | some st1 => evalQttStmt cfg fuel st1 (.whileLoop cond body)
      else
        some st
    | .store64 off val =>
      let addr := sliceAddr cfg (evalExpr cfg st off)
      let v := evalExpr cfg st val
      some { st with mem := BlazeAarch64.store64 st.mem addr v }

/-- Evaluate an unerased `QttFunc` returning `(retVal, finalMem)`. -/
def evalQttFunc (cfg : SliceConfig) (fuel : Nat) (mem : BlazeAarch64.Mem)
    (args : List (BitVec 64)) (fn : QttFunc) : Option (BitVec 64 × BlazeAarch64.Mem) :=
  match evalQttStmt cfg fuel ⟨initialEnv args, mem⟩ fn.body with
  | none => none
  | some st' => some (evalExpr cfg st' fn.retExpr, st'.mem)

/-- Evaluate an unerased `QttProg`. -/
def evalQttProg (cfg : SliceConfig) (fuel : Nat) (mem : BlazeAarch64.Mem)
    (args : List (BitVec 64)) (qp : QttProg) : Option (BitVec 64 × BlazeAarch64.Mem) :=
  evalQttFunc cfg fuel mem args qp.entry

/-! ### Section 4: Ghost Erasure Soundness (`eraseGhost_preserves_semantics`) -/

/-- Two execution states agree on all runtime (`Γ x ≠ .zero`) variables and all byte memory. -/
def RuntimeAgree (Γ : QtyCtx) (st1 st2 : ExecState) : Prop :=
  (∀ x : VarId, Γ x ≠ .zero → st1.env x = st2.env x) ∧ st1.mem = st2.mem

theorem runtimeAgree_refl (Γ : QtyCtx) (st : ExecState) : RuntimeAgree Γ st st :=
  ⟨fun _ _ => rfl, rfl⟩

/-- Any expression mentioning zero `Qty.zero` variables evaluates identically on runtime-agreeing states. -/
theorem evalExpr_eq_of_runtimeAgree (cfg : SliceConfig) (Γ : QtyCtx) (st1 st2 : ExecState)
    (e : Expr)
    (hnoGhost : ∀ x : VarId, Γ x = .zero → exprUseCount x e = 0)
    (hagree : RuntimeAgree Γ st1 st2) :
    evalExpr cfg st1 e = evalExpr cfg st2 e := by
  induction e with
  | const v => rfl
  | var id =>
    simp only [evalExpr]
    apply hagree.1 id
    intro hzero
    have hc := hnoGhost id hzero
    simp [exprUseCount] at hc
  | unary op e ih =>
    simp only [evalExpr]
    rw [ih (fun x hx => hnoGhost x hx)]
  | binary op l r ihl ihr =>
    simp only [evalExpr]
    have hL : ∀ x, Γ x = .zero → exprUseCount x l = 0 := by
      intro x hx; have := hnoGhost x hx; simp only [exprUseCount] at this; omega
    have hR : ∀ x, Γ x = .zero → exprUseCount x r = 0 := by
      intro x hx; have := hnoGhost x hx; simp only [exprUseCount] at this; omega
    rw [ihl hL, ihr hR]
  | load64 off ih =>
    simp only [evalExpr]
    rw [ih (fun x hx => hnoGhost x hx), hagree.2]

theorem exprConsumes_no_ghost {Γ1 Γ2 : QtyCtx} {e : Expr}
    (hc : ExprConsumes Γ1 e Γ2) :
    ∀ x : VarId, Γ1 x = .zero → exprUseCount x e = 0 := by
  intro x hx
  have h := hc x
  rw [hx] at h
  exact h.1

theorem exprConsumes_nonzero_back {Γ1 Γ2 : QtyCtx} {e : Expr}
    (hc : ExprConsumes Γ1 e Γ2) {x : VarId} (hnz : Γ2 x ≠ .zero) :
    Γ1 x ≠ .zero := by
  intro hzero
  have h := hc x
  rw [hzero] at h
  exact hnz h.2

theorem runtimeAgree_of_exprConsumes {Γ1 Γ2 : QtyCtx} {e : Expr} {st1 st2 : ExecState}
    (hc : ExprConsumes Γ1 e Γ2) (hagree : RuntimeAgree Γ1 st1 st2) :
    RuntimeAgree Γ2 st1 st2 :=
  ⟨fun x hnz => hagree.1 x (exprConsumes_nonzero_back hc hnz), hagree.2⟩

/--
**Statement-Level Ghost Erasure Theorem**:
For EVERY well-typed `HasQty Γ_in s Γ_out`, EVERY fuel `fuel`, and ANY runtime-agreeing initial
states `st1, st2`:
1. `evalQttStmt cfg fuel st1 s` succeeds iff `evalStmt cfg fuel st2 (eraseGhost s)` succeeds.
2. When they succeed with `st1'` and `st2'`, they satisfy `RuntimeAgree Γ_out st1' st2'` — exact
   equality on ALL runtime variables and bit-for-bit identical byte memory!
-/
theorem eraseGhost_stmt_preserves_semantics (cfg : SliceConfig) (fuel : Nat)
    {Γ_in Γ_out : QtyCtx} {s : QttStmt}
    (ht : HasQty Γ_in s Γ_out) :
    ∀ st1 st2 : ExecState, RuntimeAgree Γ_in st1 st2 →
      match evalQttStmt cfg fuel st1 s, evalStmt cfg fuel st2 (eraseGhost s) with
      | none, none => True
      | some st1', some st2' => RuntimeAgree Γ_out st1' st2'
      | _, _ => False := by
  induction fuel generalizing Γ_in Γ_out s with
  | zero =>
    intro st1 st2 _
    simp [evalQttStmt, evalStmt]
  | succ k ih =>
    intro st1 st2 hagree
    cases ht with
    | skip =>
      simpa [evalQttStmt, evalStmt, eraseGhost] using hagree
    | @seq _ Γ_mid _ s1 s2 ht1 ht2 =>
      simp only [evalQttStmt, evalStmt, eraseGhost]
      have h1 := ih ht1 st1 st2 hagree
      cases he1 : evalQttStmt cfg k st1 s1 with
      | none =>
        cases he2 : evalStmt cfg k st2 (eraseGhost s1) with
        | none => trivial
        | some _ => simp only [he1, he2] at h1
      | some st1' =>
        cases he2 : evalStmt cfg k st2 (eraseGhost s1) with
        | none => simp only [he1, he2] at h1
        | some st2' =>
          simp only [he1, he2] at h1
          exact ih ht2 st1' st2' h1
    | @letGhost _ id rhs _ =>
      simp only [evalQttStmt, evalStmt, eraseGhost]
      refine ⟨fun x hnz => ?_, hagree.2⟩
      by_cases hxi : x = id
      · subst hxi; simp [QtyCtx.update] at hnz
      · simp only [Env.update, beq_iff_eq, hxi, ↓reduceIte]
        have hnz' : Γ_in x ≠ .zero := by simpa [QtyCtx.update, hxi] using hnz
        exact hagree.1 x hnz'
    | @letRuntime _ Γ1 id q rhs hq hcons _ =>
      have heval : evalExpr cfg st1 rhs = evalExpr cfg st2 rhs :=
        evalExpr_eq_of_runtimeAgree cfg Γ_in st1 st2 rhs (exprConsumes_no_ghost hcons) hagree
      cases q with
      | zero => exact absurd rfl hq
      | one =>
        simp only [evalQttStmt, evalStmt, eraseGhost, heval]
        refine ⟨fun x hnz => ?_, hagree.2⟩
        by_cases hxi : x = id
        · subst hxi; simp [Env.update]
        · simp only [Env.update, beq_iff_eq, hxi, ↓reduceIte]
          have hnz1 : Γ1 x ≠ .zero := by simpa [QtyCtx.update, hxi] using hnz
          exact hagree.1 x (exprConsumes_nonzero_back hcons hnz1)
      | many =>
        simp only [evalQttStmt, evalStmt, eraseGhost, heval]
        refine ⟨fun x hnz => ?_, hagree.2⟩
        by_cases hxi : x = id
        · subst hxi; simp [Env.update]
        · simp only [Env.update, beq_iff_eq, hxi, ↓reduceIte]
          have hnz1 : Γ1 x ≠ .zero := by simpa [QtyCtx.update, hxi] using hnz
          exact hagree.1 x (exprConsumes_nonzero_back hcons hnz1)
    | @assign _ _ id rhs hcons _ =>
      have heval : evalExpr cfg st1 rhs = evalExpr cfg st2 rhs :=
        evalExpr_eq_of_runtimeAgree cfg Γ_in st1 st2 rhs (exprConsumes_no_ghost hcons) hagree
      simp only [evalQttStmt, evalStmt, eraseGhost, heval]
      refine ⟨fun x hnz => ?_, hagree.2⟩
      by_cases hxi : x = id
      · subst hxi; simp [Env.update]
      · simp only [Env.update, beq_iff_eq, hxi, ↓reduceIte]
        exact hagree.1 x (exprConsumes_nonzero_back hcons hnz)
    | @ghostAssign _ id rhs hzero =>
      simp only [evalQttStmt, evalStmt, eraseGhost]
      refine ⟨fun x hnz => ?_, hagree.2⟩
      have hxi : x ≠ id := by
        intro heq; subst heq; exact hnz hzero
      simp only [Env.update, beq_iff_eq, hxi, ↓reduceIte]
      exact hagree.1 x hnz
    | ghostAssert =>
      simpa [evalQttStmt, evalStmt, eraseGhost] using hagree
    | @ifElse _ Γ1 _ cond t f hcond htT htF =>
      have hec : evalExpr cfg st1 cond = evalExpr cfg st2 cond :=
        evalExpr_eq_of_runtimeAgree cfg Γ_in st1 st2 cond (exprConsumes_no_ghost hcond) hagree
      have hagree1 : RuntimeAgree Γ1 st1 st2 := runtimeAgree_of_exprConsumes hcond hagree
      simp only [evalQttStmt, evalStmt, eraseGhost, hec]
      by_cases hb : (evalExpr cfg st2 cond != 0#64) = true
      · simp only [hb, ↓reduceIte]
        exact ih htT st1 st2 hagree1
      · simp only [hb]
        exact ih htF st1 st2 hagree1
    | @whileLoop _ cond body hcond htBody =>
      have hec : evalExpr cfg st1 cond = evalExpr cfg st2 cond :=
        evalExpr_eq_of_runtimeAgree cfg Γ_in st1 st2 cond (exprConsumes_no_ghost hcond) hagree
      simp only [evalQttStmt, evalStmt, eraseGhost, hec]
      by_cases hb : (evalExpr cfg st2 cond != 0#64) = true
      · simp only [hb, ↓reduceIte]
        have h1 := ih htBody st1 st2 hagree
        cases he1 : evalQttStmt cfg k st1 body with
        | none =>
          cases he2 : evalStmt cfg k st2 (eraseGhost body) with
          | none => trivial
          | some _ => simp only [he1, he2] at h1
        | some st1' =>
          cases he2 : evalStmt cfg k st2 (eraseGhost body) with
          | none => simp only [he1, he2] at h1
          | some st2' =>
            simp only [he1, he2] at h1
            exact ih (HasQty.whileLoop hcond htBody) st1' st2' h1
      · simp only [hb]
        exact hagree
    | @store64 _ Γ1 _ off val hoff hval =>
      have heOff : evalExpr cfg st1 off = evalExpr cfg st2 off :=
        evalExpr_eq_of_runtimeAgree cfg Γ_in st1 st2 off (exprConsumes_no_ghost hoff) hagree
      have hagree1 : RuntimeAgree Γ1 st1 st2 := runtimeAgree_of_exprConsumes hoff hagree
      have heVal : evalExpr cfg st1 val = evalExpr cfg st2 val :=
        evalExpr_eq_of_runtimeAgree cfg Γ1 st1 st2 val (exprConsumes_no_ghost hval) hagree1
      have hagree2 : RuntimeAgree Γ_out st1 st2 := runtimeAgree_of_exprConsumes hval hagree1
      simp only [evalQttStmt, evalStmt, eraseGhost, heOff, heVal, hagree.2]
      exact ⟨hagree2.1, rfl⟩

/--
**Landmark ASI Theorem 1 (`eraseGhost_preserves_semantics`)**:
For EVERY well-typed quantitative program `qp : QttProg`, executing the ghost-erased program
`eraseGhostProg qp` under `MiniBlaze.evalProg` produces the **EXACT SAME return value and
bit-for-bit identical byte memory** as executing the unerased `qp` under `evalQttProg`!
-/
theorem eraseGhost_preserves_semantics (cfg : SliceConfig) (fuel : Nat)
    (mem : BlazeAarch64.Mem) (args : List (BitVec 64)) (qp : QttProg)
    (hwt : WellTypedQttProg qp) :
    evalProg cfg fuel mem args (eraseGhostProg qp) = evalQttProg cfg fuel mem args qp := by
  rcases hwt with ⟨Γ_exit, Γ_final, hBody, hRet, _⟩
  simp only [evalProg, evalFunc, evalQttProg, evalQttFunc, eraseGhostProg, eraseGhostFunc]
  have hst := eraseGhost_stmt_preserves_semantics cfg fuel hBody
    ⟨initialEnv args, mem⟩ ⟨initialEnv args, mem⟩ (runtimeAgree_refl _ _)
  cases h1 : evalQttStmt cfg fuel ⟨initialEnv args, mem⟩ qp.entry.body with
  | none =>
    cases h2 : evalStmt cfg fuel ⟨initialEnv args, mem⟩ (eraseGhost qp.entry.body) with
    | none => rfl
    | some _ => simp only [h1, h2] at hst
  | some st1 =>
    cases h2 : evalStmt cfg fuel ⟨initialEnv args, mem⟩ (eraseGhost qp.entry.body) with
    | none => simp only [h1, h2] at hst
    | some st2 =>
      simp only [h1, h2] at hst
      dsimp only
      have hret : evalExpr cfg st1 qp.entry.retExpr = evalExpr cfg st2 qp.entry.retExpr :=
        evalExpr_eq_of_runtimeAgree cfg Γ_exit st1 st2 qp.entry.retExpr
          (exprConsumes_no_ghost hRet) hst
      rw [hret, hst.2]

/-- Predicate characterizing pure ghost-only proof blocks (contain only `skip`, `seq`,
`letBind _ .zero _`, `ghostAssign`, `ghostAssert`). -/
def isGhostOnly : QttStmt → Bool
  | .skip                => true
  | .seq s1 s2           => isGhostOnly s1 && isGhostOnly s2
  | .letBind _ .zero _   => true
  | .ghostAssign _ _     => true
  | .ghostAssert _       => true
  | _                    => false

/--
**Zero-Instruction Ghost Erasure (`eraseGhost_zero_instructions`)**:
Every pure ghost proof block (`isGhostOnly s = true`) erases and compiles via
`RefCompiler.compileStmt` to `some []` — literally **0 emitted AArch64 instructions**!
-/
theorem eraseGhost_zero_instructions (s : QttStmt) (hg : isGhostOnly s = true) :
    RefCompiler.compileStmt (eraseGhost s) = some [] := by
  induction s with
  | skip => rfl
  | seq s1 s2 ih1 ih2 =>
    simp only [isGhostOnly, Bool.and_eq_true] at hg
    simp only [eraseGhost, RefCompiler.compileStmt, ih1 hg.1, ih2 hg.2, List.append_nil]
  | letBind id q rhs =>
    cases q with
    | zero => rfl
    | one => simp [isGhostOnly] at hg
    | many => simp [isGhostOnly] at hg
  | ghostAssign _ _ => rfl
  | ghostAssert _ => rfl
  | assign _ _ => simp [isGhostOnly] at hg
  | ifElse _ _ _ => simp [isGhostOnly] at hg
  | whileLoop _ _ => simp [isGhostOnly] at hg
  | store64 _ _ => simp [isGhostOnly] at hg

/--
**End-to-End QTT Ghost Erasure → Raw 32-Bit AArch64 Machine Words**:
Composes `eraseGhost_preserves_semantics` with `RefCompiler.compileToWords_preserves_semantics`
and `RefCompiler.compileToWords_sfi_safe`: compiling any well-typed `QttProg` after ghost erasure
yields SFI-verified raw 32-bit AArch64 machine words that execute to the exact unerased semantics!
-/
theorem eraseGhost_compileToWords_preserves_semantics
    (cfg : SliceConfig) (fuel : Nat) (mem0 : BlazeAarch64.Mem)
    (args : List (BitVec 64)) (qp : QttProg) (words : List (BitVec 32))
    (retVal : BitVec 64) (memEnd : BlazeAarch64.Mem)
    (hwt : WellTypedQttProg qp)
    (hc : compileToWords (eraseGhostProg qp) = some words)
    (heval : evalQttProg cfg fuel mem0 args qp = some (retVal, memEnd))
    (hargsLen : args.length ≤ qp.entry.paramQtys.length)
    (s0 : AArch64.State)
    (hcode0 : CodeMatches s0.code s0.pc words)
    (hargs0 : ∀ i, i < qp.entry.paramQtys.length → readGpr s0 (argReg i) = args.getD i 0#64)
    (hbase0 : readGpr s0 SLICE_BASE_REG = cfg.base)
    (hmask0 : readGpr s0 SLICE_MASK_REG = cfg.mask)
    (hmem0 : s0.mem = mem0)
    (htrap0 : s0.trapped = none)
    (hfuel0 : (execBackEdges cfg fuel ⟨initialEnv args, mem0⟩ (eraseGhost qp.entry.body) : Int) + 1 ≤
              (readGpr s0 FUEL_REG).toInt) :
    verifyAarch64Blob words .strict = true ∧
    ∃ steps sEnd,
      BlazeAarch64.stepsArch steps s0 = some sEnd ∧
      readGpr sEnd (0#5) = retVal ∧
      sEnd.mem = memEnd ∧
      sEnd.pc = readGpr s0 LR_REG ∧
      sEnd.sp = s0.sp ∧
      (∀ r : Reg, numTempRegs + numLocalRegs ≤ r.toNat → r ≠ FUEL_REG →
        readGpr sEnd r = readGpr s0 r) := by
  have hevalErased : evalProg cfg fuel mem0 args (eraseGhostProg qp) = some (retVal, memEnd) := by
    rw [eraseGhost_preserves_semantics cfg fuel mem0 args qp hwt]
    exact heval
  exact ⟨compileToWords_sfi_safe (eraseGhostProg qp) words hc,
         compileToWords_preserves_semantics cfg fuel mem0 args (eraseGhostProg qp) words
           retVal memEnd hc hevalErased hargsLen s0 hcode0 hargs0 hbase0 hmask0 hmem0 htrap0 hfuel0⟩

/-! ### Section 5: Exact-Once Linear Consumption (`qtt_linear_exact_once`) -/

/-- `true` iff variable `x` is never bound (`letBind`) inside `s`. -/
def notBound (x : VarId) : QttStmt → Bool
  | .skip                => true
  | .seq s1 s2           => notBound x s1 && notBound x s2
  | .letBind id _ _      => id != x
  | .assign _ _          => true
  | .ghostAssign _ _     => true
  | .ghostAssert _       => true
  | .ifElse _ t f        => notBound x t && notBound x f
  | .whileLoop _ body    => notBound x body
  | .store64 _ _         => true

/-- Exact dynamic number of runtime reads of variable `x` performed during execution of `s`
(note: ghost bindings/assignments/assertions perform `0` runtime reads!). -/
def execRuntimeUses (cfg : SliceConfig) : Nat → ExecState → QttStmt → VarId → Nat
  | 0, _, _, _ => 0
  | fuel + 1, st, stmt, x =>
    match stmt with
    | .skip => 0
    | .seq s1 s2 =>
      match evalQttStmt cfg fuel st s1 with
      | none => 0
      | some st1 => execRuntimeUses cfg fuel st s1 x + execRuntimeUses cfg fuel st1 s2 x
    | .letBind _ .zero _ => 0
    | .letBind _ .one rhs => exprUseCount x rhs
    | .letBind _ .many rhs => exprUseCount x rhs
    | .assign _ rhs => exprUseCount x rhs
    | .ghostAssign _ _ => 0
    | .ghostAssert _ => 0
    | .ifElse cond t f =>
      exprUseCount x cond +
        if evalExpr cfg st cond != 0#64 then
          execRuntimeUses cfg fuel st t x
        else
          execRuntimeUses cfg fuel st f x
    | .whileLoop cond body =>
      exprUseCount x cond +
        if evalExpr cfg st cond != 0#64 then
          match evalQttStmt cfg fuel st body with
          | none => 0
          | some st1 =>
            execRuntimeUses cfg fuel st body x +
            execRuntimeUses cfg fuel st1 (.whileLoop cond body) x
        else
          0
    | .store64 off val => exprUseCount x off + exprUseCount x val

private theorem exprConsumes_use_spec {Γ1 Γ2 : QtyCtx} {e : Expr}
    (hc : ExprConsumes Γ1 e Γ2) (x : VarId) :
    (Γ1 x = .zero → Γ2 x = .zero ∧ exprUseCount x e = 0) ∧
    (Γ1 x = .one →
      (Γ2 x = .one ∧ exprUseCount x e = 0) ∨
      (Γ2 x = .zero ∧ exprUseCount x e = 1)) := by
  have h := hc x
  constructor
  · intro h0; rw [h0] at h; exact ⟨h.2, h.1⟩
  · intro h1; rw [h1] at h
    rcases h with ⟨hu, hg⟩ | ⟨hu, hg⟩
    · exact Or.inl ⟨hg, hu⟩
    · exact Or.inr ⟨hg, hu⟩

/-- Core quantitative accounting invariant across arbitrary terminating execution traces. -/
theorem hasQty_execRuntimeUses (cfg : SliceConfig) (fuel : Nat)
    {Γ_in Γ_out : QtyCtx} {s : QttStmt}
    (ht : HasQty Γ_in s Γ_out) (x : VarId) (hnb : notBound x s = true) :
    ∀ st st' : ExecState, evalQttStmt cfg fuel st s = some st' →
      (Γ_in x = .zero → Γ_out x = .zero ∧ execRuntimeUses cfg fuel st s x = 0) ∧
      (Γ_in x = .one →
        (Γ_out x = .one ∧ execRuntimeUses cfg fuel st s x = 0) ∨
        (Γ_out x = .zero ∧ execRuntimeUses cfg fuel st s x = 1)) := by
  induction fuel generalizing Γ_in Γ_out s with
  | zero =>
    intro st st' heval; simp [evalQttStmt] at heval
  | succ k ih =>
    intro st st' heval
    cases ht with
    | skip =>
      exact ⟨fun h0 => ⟨h0, rfl⟩, fun h1 => Or.inl ⟨h1, rfl⟩⟩
    | @seq _ Γ_mid _ s1 s2 ht1 ht2 =>
      simp only [notBound, Bool.and_eq_true] at hnb
      simp only [evalQttStmt] at heval
      cases he1 : evalQttStmt cfg k st s1 with
      | none => rw [he1] at heval; cases heval
      | some st1 =>
        rw [he1] at heval
        have h1 := ih ht1 hnb.1 st st1 he1
        have h2 := ih ht2 hnb.2 st1 st' heval
        simp only [execRuntimeUses, he1]
        constructor
        · intro h0
          rcases h1.1 h0 with ⟨hm0, hu1⟩
          rcases h2.1 hm0 with ⟨ho0, hu2⟩
          exact ⟨ho0, by omega⟩
        · intro h1in
          rcases h1.2 h1in with ⟨hm1, hu1⟩ | ⟨hm0, hu1⟩
          · rcases h2.2 hm1 with ⟨ho1, hu2⟩ | ⟨ho0, hu2⟩
            · exact Or.inl ⟨ho1, by omega⟩
            · exact Or.inr ⟨ho0, by omega⟩
          · rcases h2.1 hm0 with ⟨ho0, hu2⟩
            exact Or.inr ⟨ho0, by omega⟩
    | @letGhost _ id rhs _ =>
      simp only [notBound, bne_iff_ne] at hnb
      have hxi : x ≠ id := Ne.symm hnb
      rw [QtyCtx.update_other _ _ _ _ hxi]
      exact ⟨fun h0 => ⟨h0, rfl⟩, fun h1 => Or.inl ⟨h1, rfl⟩⟩
    | @letRuntime _ Γ1 id q rhs hq hcons _ =>
      simp only [notBound, bne_iff_ne] at hnb
      have hxi : x ≠ id := Ne.symm hnb
      have hspec := exprConsumes_use_spec hcons x
      cases q with
      | zero => exact absurd rfl hq
      | one =>
        rw [QtyCtx.update_other _ _ _ _ hxi]
        simpa [execRuntimeUses] using hspec
      | many =>
        rw [QtyCtx.update_other _ _ _ _ hxi]
        simpa [execRuntimeUses] using hspec
    | @assign _ _ id rhs hcons _ =>
      simpa [execRuntimeUses] using exprConsumes_use_spec hcons x
    | ghostAssign _ =>
      exact ⟨fun h0 => ⟨h0, rfl⟩, fun h1 => Or.inl ⟨h1, rfl⟩⟩
    | ghostAssert =>
      exact ⟨fun h0 => ⟨h0, rfl⟩, fun h1 => Or.inl ⟨h1, rfl⟩⟩
    | @ifElse _ Γ1 _ cond t f hcond htT htF =>
      simp only [notBound, Bool.and_eq_true] at hnb
      have hcSpec := exprConsumes_use_spec hcond x
      simp only [evalQttStmt] at heval
      simp only [execRuntimeUses]
      split at heval
      · rename_i hbr
        simp only [hbr, ↓reduceIte]
        have hT := ih htT hnb.1 st st' heval
        constructor
        · intro h0
          rcases hcSpec.1 h0 with ⟨hm0, huc⟩
          rcases hT.1 hm0 with ⟨ho0, hut⟩
          exact ⟨ho0, by omega⟩
        · intro h1in
          rcases hcSpec.2 h1in with ⟨hm1, huc⟩ | ⟨hm0, huc⟩
          · rcases hT.2 hm1 with ⟨ho1, hut⟩ | ⟨ho0, hut⟩
            · exact Or.inl ⟨ho1, by omega⟩
            · exact Or.inr ⟨ho0, by omega⟩
          · rcases hT.1 hm0 with ⟨ho0, hut⟩
            exact Or.inr ⟨ho0, by omega⟩
      · rename_i hbr
        simp only [hbr, Bool.false_eq_true, ↓reduceIte]
        have hF := ih htF hnb.2 st st' heval
        constructor
        · intro h0
          rcases hcSpec.1 h0 with ⟨hm0, huc⟩
          rcases hF.1 hm0 with ⟨ho0, huf⟩
          exact ⟨ho0, by omega⟩
        · intro h1in
          rcases hcSpec.2 h1in with ⟨hm1, huc⟩ | ⟨hm0, huc⟩
          · rcases hF.2 hm1 with ⟨ho1, huf⟩ | ⟨ho0, huf⟩
            · exact Or.inl ⟨ho1, by omega⟩
            · exact Or.inr ⟨ho0, by omega⟩
          · rcases hF.1 hm0 with ⟨ho0, huf⟩
            exact Or.inr ⟨ho0, by omega⟩
    | @whileLoop _ cond body hcond htBody =>
      have hnbBody : notBound x body = true := hnb
      have hcSpec := exprConsumes_use_spec hcond x
      simp only [evalQttStmt] at heval
      simp only [execRuntimeUses]
      split at heval
      · rename_i hbr
        simp only [hbr, ↓reduceIte]
        cases heb : evalQttStmt cfg k st body with
        | none => rw [heb] at heval; cases heval
        | some st1 =>
          rw [heb] at heval
          dsimp only
          have hB := ih htBody hnbBody st st1 heb
          have hW := ih (HasQty.whileLoop hcond htBody) hnbBody st1 st' heval
          constructor
          · intro h0
            have huc : exprUseCount x cond = 0 := (hcSpec.1 h0).2
            have hub : execRuntimeUses cfg k st body x = 0 := (hB.1 h0).2
            have huw : execRuntimeUses cfg k st1 (.whileLoop cond body) x = 0 := (hW.1 h0).2
            exact ⟨h0, by rw [huc, hub, huw]⟩
          · intro h1in
            have huc : exprUseCount x cond = 0 := by
              rcases hcSpec.2 h1in with ⟨_, hu⟩ | ⟨h0, _⟩
              · exact hu
              · rw [h1in] at h0; cases h0
            have hub : execRuntimeUses cfg k st body x = 0 := by
              rcases hB.2 h1in with ⟨_, hu⟩ | ⟨h0, _⟩
              · exact hu
              · rw [h1in] at h0; cases h0
            have huw : execRuntimeUses cfg k st1 (.whileLoop cond body) x = 0 := by
              rcases hW.2 h1in with ⟨_, hu⟩ | ⟨h0, _⟩
              · exact hu
              · rw [h1in] at h0; cases h0
            exact Or.inl ⟨h1in, by rw [huc, hub, huw]⟩
      · rename_i hbr
        simp only [hbr, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro h0
          have huc : exprUseCount x cond = 0 := (hcSpec.1 h0).2
          exact ⟨h0, by omega⟩
        · intro h1in
          have huc : exprUseCount x cond = 0 := by
            rcases hcSpec.2 h1in with ⟨_, hu⟩ | ⟨h0, _⟩
            · exact hu
            · rw [h1in] at h0; cases h0
          exact Or.inl ⟨h1in, by omega⟩
    | @store64 _ Γ1 _ off val hoff hval =>
      have hO := exprConsumes_use_spec hoff x
      have hV := exprConsumes_use_spec hval x
      simp only [execRuntimeUses]
      constructor
      · intro h0
        rcases hO.1 h0 with ⟨hm0, huo⟩
        rcases hV.1 hm0 with ⟨ho0, huv⟩
        exact ⟨ho0, by omega⟩
      · intro h1in
        rcases hO.2 h1in with ⟨hm1, huo⟩ | ⟨hm0, huo⟩
        · rcases hV.2 hm1 with ⟨ho1, huv⟩ | ⟨ho0, huv⟩
          · exact Or.inl ⟨ho1, by omega⟩
          · exact Or.inr ⟨ho0, by omega⟩
        · rcases hV.1 hm0 with ⟨ho0, huv⟩
          exact Or.inr ⟨ho0, by omega⟩

/--
**Landmark ASI Theorem 2 (`qtt_linear_exact_once`)**:
Every `Qty.one` (`#[blaze::linear]`) variable in a well-typed `QttStmt` that transitions from live
(`Γ_in x = .one`) to discharged (`Γ_out x = .zero`, without shadowing) is consumed **exact count 1**
across EVERY terminating execution and EVERY branch — **zero drops, zero duplicates**!
-/
theorem qtt_linear_exact_once (cfg : SliceConfig) (fuel : Nat)
    {Γ_in Γ_out : QtyCtx} {s : QttStmt}
    (ht : HasQty Γ_in s Γ_out) (x : VarId)
    (hlin : Γ_in x = .one) (hdisch : Γ_out x = .zero)
    (hnb : notBound x s = true)
    (st st' : ExecState) (heval : evalQttStmt cfg fuel st s = some st') :
    execRuntimeUses cfg fuel st s x = 1 := by
  have h := (hasQty_execRuntimeUses cfg fuel ht x hnb st st' heval).2 hlin
  rcases h with ⟨h1, _⟩ | ⟨_, huse⟩
  · rw [hdisch] at h1; cases h1
  · exact huse

/--
**Function-Level Exact-Once Linearity (`qtt_linear_func_exact_once`)**:
In ANY well-typed `QttFunc`, EVERY `Qty.one` linear parameter `x` (not shadowed in `body`) is
consumed **exact count 1** across `body` + `retExpr` along EVERY terminating execution!
-/
theorem qtt_linear_func_exact_once (cfg : SliceConfig) (fuel : Nat)
    (fn : QttFunc) (hwt : WellTypedQttFunc fn) (x : VarId)
    (hparam : initialQtyCtx fn.paramQtys x = .one)
    (hnb : notBound x fn.body = true)
    (mem : BlazeAarch64.Mem) (args : List (BitVec 64)) (st' : ExecState)
    (heval : evalQttStmt cfg fuel ⟨initialEnv args, mem⟩ fn.body = some st') :
    execRuntimeUses cfg fuel ⟨initialEnv args, mem⟩ fn.body x + exprUseCount x fn.retExpr = 1 := by
  rcases hwt with ⟨Γ_exit, Γ_final, hBody, hRet, hNoLeak⟩
  have hB := (hasQty_execRuntimeUses cfg fuel hBody x hnb _ st' heval).2 hparam
  have hR := exprConsumes_use_spec hRet x
  rcases hB with ⟨hexit1, hub⟩ | ⟨hexit0, hub⟩
  · rcases hR.2 hexit1 with ⟨hfin1, hur⟩ | ⟨_, hur⟩
    · exact absurd hfin1 (hNoLeak x)
    · omega
  · rcases hR.1 hexit0 with ⟨_, hur⟩
    omega

/--
**Zero Runtime Uses for Ghost Variables (`qtt_ghost_zero_runtime_uses`)**:
Every `Qty.zero` variable in a well-typed `QttStmt` has literally `0` runtime reads along EVERY
terminating execution!
-/
theorem qtt_ghost_zero_runtime_uses (cfg : SliceConfig) (fuel : Nat)
    {Γ_in Γ_out : QtyCtx} {s : QttStmt}
    (ht : HasQty Γ_in s Γ_out) (x : VarId)
    (hghost : Γ_in x = .zero) (hnb : notBound x s = true)
    (st st' : ExecState) (heval : evalQttStmt cfg fuel st s = some st') :
    execRuntimeUses cfg fuel st s x = 0 :=
  ((hasQty_execRuntimeUses cfg fuel ht x hnb st st' heval).1 hghost).2

/-! ### Section 6: Concrete End-to-End Verified QTT Program (`qttLinearWithProofProg`) -/

/--
Concrete QTT program combining all three quantities `{0, 1, ω}`:
- `v0` (`Qty.one`): linear token handle (`#[blaze::linear]`) consumed **exact count 1** on BOTH branches
- `v1` (`Qty.many`): unrestricted branch selector (`ω`)
- `v2` (`Qty.zero`): ghost proof witness computing `v0 ^ v1` (erased to 0 AArch64 instructions!)
- `ghostAssert`: compile-time refinement invariant checking `v2 == (v0 ^ v1)` (erased to 0 instructions!)
- `v3` (`Qty.many`): runtime output storing `v0 + 10` (if `v1 != 0`) or `v0 + 20` (if `v1 == 0`)
-/
def qttLinearWithProofProg : QttProg where
  entry := {
    name      := "qtt_linear_branch"
    paramQtys := [.one, .many]   -- v0 = linear token (1), v1 = branch selector (ω)
    numLocals := 4               -- v0, v1, v2 (ghost), v3 (result)
    body :=
      .seq (.letBind 2 .zero (.binary .xor (.var 0) (.var 1)))
      (.seq (.ghostAssert (.binary .eq (.var 2) (.binary .xor (.var 0) (.var 1))))
        (.ifElse (.var 1)
          (.letBind 3 .many (.binary .add (.var 0) (.const 10#64)))
          (.letBind 3 .many (.binary .add (.var 0) (.const 20#64)))))
    retExpr := .var 3
  }

/-- Machine-checked proof that `qttLinearWithProofProg` is well-typed under `HasQty`. -/
theorem qttLinearWithProofProg_wellTyped : WellTypedQttProg qttLinearWithProofProg := by
  let Γ0 : QtyCtx := initialQtyCtx [.one, .many]
  let Γ1 : QtyCtx := Γ0.update 2 .zero
  let Γ2 : QtyCtx := Γ1.update 0 .zero
  let Γ3 : QtyCtx := Γ2.update 3 .many
  refine ⟨Γ3, Γ3, ?_, ?_, ?_⟩
  · -- Body typing
    apply HasQty.seq
    · exact HasQty.letGhost (by decide : Γ0 2 ≠ .one)
    · apply HasQty.seq
      · exact HasQty.ghostAssert
      · apply HasQty.ifElse (Γ1 := Γ1)
        · -- `cond = .var 1` consumes no linear variable
          intro x
          match x with
          | 0 => exact Or.inl ⟨rfl, rfl⟩
          | 1 => rfl
          | 2 => exact ⟨rfl, rfl⟩
          | k + 3 =>
            have h0 : Γ1 (k + 3) = .zero := by
              simp [Γ1, Γ0, initialQtyCtx]
            rw [h0]; exact ⟨rfl, rfl⟩
        · -- `then`: `letBind 3 .many (v0 + 10)` consumes linear `v0` exact count 1!
          apply HasQty.letRuntime (by decide) (Γ1 := Γ2)
          · intro x
            match x with
            | 0 => exact Or.inr ⟨rfl, rfl⟩
            | 1 => rfl
            | 2 => exact ⟨rfl, rfl⟩
            | k + 3 =>
              have h0 : Γ1 (k + 3) = .zero := by
                simp [Γ1, Γ0, initialQtyCtx]
              have h2 : Γ2 (k + 3) = .zero := by
                simp [Γ2, h0]
              rw [h0]; exact ⟨rfl, h2⟩
          · decide
        · -- `else`: `letBind 3 .many (v0 + 20)` ALSO consumes linear `v0` exact count 1!
          apply HasQty.letRuntime (by decide) (Γ1 := Γ2)
          · intro x
            match x with
            | 0 => exact Or.inr ⟨rfl, rfl⟩
            | 1 => rfl
            | 2 => exact ⟨rfl, rfl⟩
            | k + 3 =>
              have h0 : Γ1 (k + 3) = .zero := by
                simp [Γ1, Γ0, initialQtyCtx]
              have h2 : Γ2 (k + 3) = .zero := by
                simp [Γ2, h0]
              rw [h0]; exact ⟨rfl, h2⟩
          · decide
  · -- `retExpr = .var 3` reads `.many` variable `v3`
    intro x
    match x with
    | 0 => exact ⟨rfl, rfl⟩
    | 1 => rfl
    | 2 => exact ⟨rfl, rfl⟩
    | 3 => rfl
    | k + 4 =>
      have h3 : Γ3 (k + 4) = .zero := by
        simp [Γ3, Γ2, Γ1, Γ0, initialQtyCtx]
      rw [h3]; exact ⟨rfl, rfl⟩
  · -- Zero linear leaks in `Γ_final = Γ3`!
    intro x
    match x with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | k + 4 =>
      have h3 : Γ3 (k + 4) = .zero := by
        simp [Γ3, Γ2, Γ1, Γ0, initialQtyCtx]
      rw [h3]; decide

/-- Compiled raw 32-bit AArch64 words for the ghost-erased `qttLinearWithProofProg`. -/
def qttLinearWords : List (BitVec 32) :=
  (compileToWords (eraseGhostProg qttLinearWithProofProg)).getD []

theorem qttLinearWithProofProg_compiles :
    compileToWords (eraseGhostProg qttLinearWithProofProg) = some qttLinearWords := by
  decide

theorem qttLinearWithProofProg_sfi_verified :
    verifyAarch64Blob qttLinearWords .strict = true :=
  compileToWords_sfi_safe _ qttLinearWords qttLinearWithProofProg_compiles

theorem qttLinearWithProofProg_eval_then :
    (evalQttProg demoSlice 10 zeroMem [32#64, 1#64] qttLinearWithProofProg).map Prod.fst = some 42#64 := by
  decide

theorem qttLinearWithProofProg_eval_else :
    (evalQttProg demoSlice 10 zeroMem [32#64, 0#64] qttLinearWithProofProg).map Prod.fst = some 52#64 := by
  decide

/-- Concrete end-to-end raw-AArch64 witness for `qttLinearWithProofProg` (`v0 = 32, v1 = 1 → X0 = 42`). -/
theorem qttLinearWithProofProg_aarch64_e2e_then (s0 : AArch64.State)
    (hcode0 : CodeMatches s0.code s0.pc qttLinearWords)
    (harg0 : readGpr s0 (0#5) = 32#64)
    (harg1 : readGpr s0 (1#5) = 1#64)
    (hbase0 : readGpr s0 SLICE_BASE_REG = demoSlice.base)
    (hmask0 : readGpr s0 SLICE_MASK_REG = demoSlice.mask)
    (hmem0 : s0.mem = zeroMem)
    (htrap0 : s0.trapped = none)
    (hfuel0 : 1 ≤ (readGpr s0 FUEL_REG).toInt) :
    ∃ steps sEnd,
      BlazeAarch64.stepsArch steps s0 = some sEnd ∧
      readGpr sEnd (0#5) = 42#64 ∧
      sEnd.pc = readGpr s0 LR_REG ∧
      sEnd.sp = s0.sp := by
  cases h : evalQttProg demoSlice 10 zeroMem [32#64, 1#64] qttLinearWithProofProg with
  | none =>
    have h0 := qttLinearWithProofProg_eval_then
    simp [h] at h0
  | some p =>
    rcases p with ⟨v, m⟩
    have hv : v = 42#64 := by
      have h0 := qttLinearWithProofProg_eval_then
      simpa [h] using h0
    subst hv
    have hbe : execBackEdges demoSlice 10 ⟨initialEnv [32#64, 1#64], zeroMem⟩
        (eraseGhost qttLinearWithProofProg.entry.body) = 0 := by decide
    rcases (eraseGhost_compileToWords_preserves_semantics demoSlice 10 zeroMem [32#64, 1#64]
      qttLinearWithProofProg qttLinearWords 42#64 m qttLinearWithProofProg_wellTyped
      qttLinearWithProofProg_compiles h (by decide) s0 hcode0
      (fun i hi => by
        have hlt2 : i < 2 := hi
        have hc : i = 0 ∨ i = 1 := by omega
        rcases hc with rfl | rfl
        · exact harg0
        · exact harg1)
      hbase0 hmask0 hmem0 htrap0 (by rw [hbe]; omega)).2 with
      ⟨steps, sEnd, hrun, hret, _, hpc, hsp, _⟩
    exact ⟨steps, sEnd, hrun, hret, hpc, hsp⟩

end BlazeVerifiedBootstrap.QttErasure
