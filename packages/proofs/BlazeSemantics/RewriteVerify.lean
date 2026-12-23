import BlazeSemantics.Air

/-!
# BlazeSemantics.RewriteVerify — Alive2-in-Lean Verified Optimizer Rewrites & Declarative Rule Table

Machine-checked peephole and strength-reduction rewrite verifier for Blaze AIR (`packages/lir/src/simplify/rules`):

1. **Declarative Pattern Language (`Pat`, `Precond`, `RewriteRule`)**:
   Every rewrite rule is first-class inspectable data (`name`, `category`, `lhs`, `rhs`, `precond`,
   `costDelta`) paired with its machine-checked soundness proof (`VerifiedRewriteRule`) over ALL
   `2^64` bitvector inputs under Alive2 refinement (`BlazeLir.Refines`).
2. **30 Certified Blaze Optimizer Rules (`verifiedRules`)**:
   Covers algebraic identities, bitwise identities, De Morgan's laws, power-of-two strength
   reductions (`mul`/`udiv`/`urem`), shift/mask folding, redundant `select` elimination,
   `Assume` bounds-check elimination (`i <u n => (i <u n) == 1`), and unsigned overflow (`addNuw`)
   relaxation & folding — proved with pure Lean 4 kernel proofs (zero `sorry`, zero extra axioms).
3. **Compositionality & Contextual Congruence (`compose_sound`)**:
   Chaining any sequence of verified rewrites or e-graph extraction steps, including inside
   arbitrary subexpression contexts, preserves `ExprRefines`.
4. **Deterministic Comptime Exporter (`renderBlzRules`, `renderBlazeComptimeTable`)**:
   Emits `verifiedRules` as a deterministic `.blzrules` table or `#![no_std]` Blaze/Rust
   comptime constant table, giving Blaze's optimizer and future `ix-gpu-verify` synthesis a
   single Lean-verified source of truth.

Core Lean 4 only — zero `sorry`, zero custom axioms.
-/

namespace BlazeSemantics.RewriteVerify

open BlazeLir
open BlazeSemantics.Air

/-! ### Declarative Pattern AST & Side-Conditions -/

/-- Pattern variable index (`?0`, `?1`, `?2`, ...). -/
abbrev PatVar := Nat

/-- Symbolic constant index (`?c0`, `?c1`, ...) for constant-folding & strength-reduction rules. -/
abbrev ConstVar := Nat

/-- Declarative AIR rewrite pattern AST. -/
inductive Pat where
  | pvar (v : PatVar)
  | pconst (c : BitVec 64)
  | pcvar (idx : ConstVar)
  | punop (op : UnOp) (x : Pat)
  | pbinop (op : BinOp) (lhs rhs : Pat)
  | pcmp (c : IntCond) (lhs rhs : Pat)
  | pselect (cond tVal fVal : Pat)
  | passume (cond body : Pat)
  deriving DecidableEq, Repr

/-- Decidable side-condition checked by the optimizer before firing a rule. -/
inductive Precond where
  | none
  | lt64 (cIdx : ConstVar)
  | shiftSumLt64 (c0 c1 : ConstVar)
  | nonzero (cIdx : ConstVar)
  | and (p q : Precond)
  deriving DecidableEq, Repr

/-- Evaluate a `Precond` on a constant environment `cenv : ConstVar → BitVec 64`. -/
def Precond.holds (cenv : ConstVar → BitVec 64) : Precond → Bool
  | .none => true
  | .lt64 i => (cenv i).toNat < 64
  | .shiftSumLt64 i j => (cenv i).toNat + (cenv j).toNat < 64
  | .nonzero i => cenv i != 0#64
  | .and p q => p.holds cenv && q.holds cenv

/-- Evaluate a pattern `Pat` under variable environment `venv` and constant environment `cenv`. -/
def Pat.eval (venv : PatVar → BitVec 64) (cenv : ConstVar → BitVec 64) : Pat → Outcome (BitVec 64)
  | .pvar v => .ok (venv v)
  | .pconst c => .ok c
  | .pcvar i => .ok (cenv i)
  | .punop op x =>
    Outcome.bind (x.eval venv cenv) fun vx => .ok (evalUnOp op vx)
  | .pbinop op lhs rhs =>
    Outcome.bind (lhs.eval venv cenv) fun vl =>
      Outcome.bind (rhs.eval venv cenv) fun vr =>
        evalBinOp op vl vr
  | .pcmp c lhs rhs =>
    Outcome.bind (lhs.eval venv cenv) fun vl =>
      Outcome.bind (rhs.eval venv cenv) fun vr =>
        .ok (if evalIntCond c vl vr then 1#64 else 0#64)
  | .pselect cond tVal fVal =>
    Outcome.bind (cond.eval venv cenv) fun vc =>
      Outcome.bind (tVal.eval venv cenv) fun vt =>
        Outcome.bind (fVal.eval venv cenv) fun vf =>
          .ok (if vc != 0#64 then vt else vf)
  | .passume cond body =>
    Outcome.bind (cond.eval venv cenv) fun vc =>
      if vc == 0#64 then .ub else body.eval venv cenv

/-- Lower a pattern `Pat` into a concrete `AirExpr` given variable & constant environments. -/
def Pat.instantiate (vsub : PatVar → AirExpr) (cenv : ConstVar → BitVec 64) : Pat → AirExpr
  | .pvar v => vsub v
  | .pconst c => .const c
  | .pcvar i => .const (cenv i)
  | .punop op x => .unop op (x.instantiate vsub cenv)
  | .pbinop op l r => .binop op (l.instantiate vsub cenv) (r.instantiate vsub cenv)
  | .pcmp c l r => .cmp c (l.instantiate vsub cenv) (r.instantiate vsub cenv)
  | .pselect c t f =>
    .select (c.instantiate vsub cenv) (t.instantiate vsub cenv) (f.instantiate vsub cenv)
  | .passume c b => .assume (c.instantiate vsub cenv) (b.instantiate vsub cenv)

/--
Bridge lemma: if every substituted variable expression evaluates to `.ok (venv v)` in `env`,
then `evalExpr env (p.instantiate vsub cenv) = p.eval venv cenv`.
-/
theorem Pat.eval_instantiate (p : Pat) (env : ValId → BitVec 64)
    (vsub : PatVar → AirExpr) (venv : PatVar → BitVec 64) (cenv : ConstVar → BitVec 64)
    (hsub : ∀ v, evalExpr env (vsub v) = .ok (venv v)) :
    evalExpr env (p.instantiate vsub cenv) = p.eval venv cenv := by
  induction p with
  | pvar v => exact hsub v
  | pconst c => rfl
  | pcvar i => rfl
  | punop op x ih => simp [Pat.instantiate, Pat.eval, evalExpr, ih]
  | pbinop op l r ihl ihr => simp [Pat.instantiate, Pat.eval, evalExpr, ihl, ihr]
  | pcmp c l r ihl ihr => simp [Pat.instantiate, Pat.eval, evalExpr, ihl, ihr]
  | pselect c t f ihc iht ihf => simp [Pat.instantiate, Pat.eval, evalExpr, ihc, iht, ihf]
  | passume c b ihc ihb => simp [Pat.instantiate, Pat.eval, evalExpr, ihc, ihb]

/-! ### Declarative `RewriteRule` & `VerifiedRewriteRule` -/

/-- A declarative Blaze AIR optimizer rewrite rule. -/
structure RewriteRule where
  name      : String
  category  : String
  lhs       : Pat
  rhs       : Pat
  precond   : Precond := .none
  costDelta : Nat := 1000
  deriving DecidableEq, Repr

/--
**Alive2 Soundness of a `RewriteRule`**:
For EVERY 64-bit variable assignment `venv` and EVERY 64-bit constant assignment `cenv`
satisfying `precond`, the target `rhs` refines the source `lhs` under `BlazeLir.Refines`.
-/
def RewriteRule.Sound (r : RewriteRule) : Prop :=
  ∀ (venv : PatVar → BitVec 64) (cenv : ConstVar → BitVec 64),
    r.precond.holds cenv = true →
    Refines (r.lhs.eval venv cenv) (r.rhs.eval venv cenv)

/-- A rewrite rule bundled with its machine-checked Lean 4 soundness proof. -/
structure VerifiedRewriteRule where
  rule  : RewriteRule
  sound : rule.Sound

/-! ### Bitvector Helper Lemmas (Pure Kernel Proofs, Zero Extra Axioms) -/

private theorem refines_ok {a b : BitVec 64} (h : a = b) :
    Refines (.ok a) (.ok b) := by
  intro _; rw [h]

private theorem pow2_bv64_toNat (k : Nat) (hk : k < 64) :
    ((1#64 : BitVec 64) <<< k).toNat = 2 ^ k := by
  have hlt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hk
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64), Nat.one_mul, Nat.mod_eq_of_lt hlt]

private theorem pow2_bv64_ne_zero (k : Nat) (hk : k < 64) :
    ((1#64 : BitVec 64) <<< k) ≠ 0#64 := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  rw [pow2_bv64_toNat k hk] at h1
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
  simp only [BitVec.toNat_ofNat] at h1
  omega

private theorem bv64_mul_pow2_eq_shl (x : BitVec 64) (k : Nat) (hk : k < 64) :
    x * ((1#64 : BitVec 64) <<< k) = x <<< k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, pow2_bv64_toNat k hk, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

private theorem bv64_udiv_pow2_eq_lshr (x : BitVec 64) (k : Nat) (hk : k < 64) :
    x / ((1#64 : BitVec 64) <<< k) = x >>> k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, pow2_bv64_toNat k hk, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv64_urem_pow2_eq_and (x : BitVec 64) (k : Nat) (hk : k < 64) :
    x % ((1#64 : BitVec 64) <<< k) = x &&& (((1#64 : BitVec 64) <<< k) - 1#64) := by
  have hpow_lt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hk
  have hpow_pos : 0 < 2 ^ k := Nat.pow_pos (by omega)
  have hmask_nat : (((1#64 : BitVec 64) <<< k) - 1#64).toNat = 2 ^ k - 1 := by
    rw [BitVec.toNat_sub, pow2_bv64_toNat k hk]
    simp only [BitVec.toNat_ofNat]
    have h1 : 1 % 2 ^ 64 = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have heq : 2 ^ 64 - 1 + 2 ^ k = 2 ^ 64 + (2 ^ k - 1) := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, pow2_bv64_toNat k hk, BitVec.toNat_and, hmask_nat]
  symm
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat k

private theorem bv64_shl_shl (x : BitVec 64) (a b : Nat) :
    (x <<< a) <<< b = x <<< (a + b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft]
  by_cases h1 : i < b
  · have h2 : i < a + b := by omega
    simp [h1, h2]
  · by_cases h2 : i - b < a
    · have h3 : i < a + b := by omega
      simp [h1, h2, h3]
    · have h3 : ¬(i < a + b) := by omega
      have hsub : i - b - a = i - (a + b) := by omega
      have hlt : i - b < 64 := by omega
      simp [h1, h2, h3, hsub, hi, hlt]

private theorem bv64_lshr_lshr (x : BitVec 64) (a b : Nat) :
    (x >>> a) >>> b = x >>> (a + b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_ushiftRight]
  have hidx : a + (b + i) = a + b + i := by omega
  rw [hidx]

private theorem bv64_shl_mask_redundant (x : BitVec 64) (k : Nat) :
    (x <<< k) &&& ((~~~(0#64)) <<< k) = x <<< k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not,
    BitVec.getLsbD_zero]
  by_cases hik : i < k
  · simp [hik]
  · have hlt : i - k < 64 := by omega
    simp [hik, hi, hlt]

/-! ### 30 Certified Blaze Optimizer Rewrite Rules -/

-- Pattern shorthand helpers
private abbrev pv (n : PatVar) : Pat := .pvar n
private abbrev pc (c : BitVec 64) : Pat := .pconst c
private abbrev pcv (n : ConstVar) : Pat := .pcvar n
private abbrev pnot (x : Pat) : Pat := .punop .not x
private abbrev padd (l r : Pat) : Pat := .pbinop .add l r
private abbrev psub (l r : Pat) : Pat := .pbinop .sub l r
private abbrev pmul (l r : Pat) : Pat := .pbinop .mul l r
private abbrev pudiv (l r : Pat) : Pat := .pbinop .udiv l r
private abbrev purem (l r : Pat) : Pat := .pbinop .urem l r
private abbrev pand (l r : Pat) : Pat := .pbinop .and l r
private abbrev por (l r : Pat) : Pat := .pbinop .or l r
private abbrev pxor (l r : Pat) : Pat := .pbinop .xor l r
private abbrev pshl (l r : Pat) : Pat := .pbinop .shl l r
private abbrev plshr (l r : Pat) : Pat := .pbinop .lshr l r
private abbrev paddNuw (l r : Pat) : Pat := .pbinop .addNuw l r

/-- 1. `x + 0 => x`. -/
def rule_add_zero : RewriteRule :=
  ⟨"add_zero", "algebra", padd (pv 0) (pc 0#64), pv 0, .none, 1000⟩

theorem rule_add_zero_sound : rule_add_zero.Sound := by
  intro venv cenv _
  simp only [rule_add_zero, Pat.eval, Outcome.bind, evalBinOp]
  exact refines_ok (BitVec.add_zero (venv 0))

/-- 2. `x - 0 => x`. -/
def rule_sub_zero : RewriteRule :=
  ⟨"sub_zero", "algebra", psub (pv 0) (pc 0#64), pv 0, .none, 1000⟩

theorem rule_sub_zero_sound : rule_sub_zero.Sound := by
  intro venv cenv _
  simp only [rule_sub_zero, Pat.eval, Outcome.bind, evalBinOp]
  exact refines_ok (BitVec.sub_zero (venv 0))

/-- 3. `x - x => 0`. -/
def rule_sub_self : RewriteRule :=
  ⟨"sub_self", "algebra", psub (pv 0) (pv 0), pc 0#64, .none, 1500⟩

theorem rule_sub_self_sound : rule_sub_self.Sound := by
  intro venv cenv _
  simp only [rule_sub_self, Pat.eval, Outcome.bind, evalBinOp]
  exact refines_ok (BitVec.sub_self (venv 0))

/-- 4. `x * 0 => 0`. -/
def rule_mul_zero : RewriteRule :=
  ⟨"mul_zero", "algebra", pmul (pv 0) (pc 0#64), pc 0#64, .none, 2000⟩

theorem rule_mul_zero_sound : rule_mul_zero.Sound := by
  intro venv cenv _
  simp only [rule_mul_zero, Pat.eval, Outcome.bind, evalBinOp]
  exact refines_ok BitVec.mul_zero

/-- 5. `x * 1 => x`. -/
def rule_mul_one : RewriteRule :=
  ⟨"mul_one", "algebra", pmul (pv 0) (pc 1#64), pv 0, .none, 2000⟩

theorem rule_mul_one_sound : rule_mul_one.Sound := by
  intro venv cenv _
  simp only [rule_mul_one, Pat.eval, Outcome.bind, evalBinOp]
  exact refines_ok (BitVec.mul_one (venv 0))

/-- 6. `(x + c0) + c1 => x + (c0 + c1)`. -/
def rule_add_const_reassoc : RewriteRule :=
  ⟨"add_const_reassoc", "algebra",
    padd (padd (pv 0) (pcv 0)) (pcv 1),
    padd (pv 0) (padd (pcv 0) (pcv 1)), .none, 1500⟩

theorem rule_add_const_reassoc_sound : rule_add_const_reassoc.Sound := by
  intro venv cenv _
  simp only [rule_add_const_reassoc, Pat.eval, Outcome.bind, evalBinOp]
  exact refines_ok (BitVec.add_assoc (venv 0) (cenv 0) (cenv 1))

/-- 7. `(x - c0) - c1 => x - (c0 + c1)`. -/
def rule_sub_const_reassoc : RewriteRule :=
  ⟨"sub_const_reassoc", "algebra",
    psub (psub (pv 0) (pcv 0)) (pcv 1),
    psub (pv 0) (padd (pcv 0) (pcv 1)), .none, 1500⟩

theorem rule_sub_const_reassoc_sound : rule_sub_const_reassoc.Sound := by
  intro venv cenv _
  simp only [rule_sub_const_reassoc, Pat.eval, Outcome.bind, evalBinOp]
  apply refines_ok
  bv_omega

/-- 8. `(x + y) - y => x`. -/
def rule_add_sub_cancel : RewriteRule :=
  ⟨"add_sub_cancel", "algebra", psub (padd (pv 0) (pv 1)) (pv 1), pv 0, .none, 2000⟩

theorem rule_add_sub_cancel_sound : rule_add_sub_cancel.Sound := by
  intro venv cenv _
  simp only [rule_add_sub_cancel, Pat.eval, Outcome.bind, evalBinOp]
  apply refines_ok
  bv_omega

/-- 9. `(x - y) + y => x`. -/
def rule_sub_add_cancel : RewriteRule :=
  ⟨"sub_add_cancel", "algebra", padd (psub (pv 0) (pv 1)) (pv 1), pv 0, .none, 2000⟩

theorem rule_sub_add_cancel_sound : rule_sub_add_cancel.Sound := by
  intro venv cenv _
  simp only [rule_sub_add_cancel, Pat.eval, Outcome.bind, evalBinOp]
  apply refines_ok
  bv_omega

/-- 10. `x ^ x => 0`. -/
def rule_xor_self : RewriteRule :=
  ⟨"xor_self", "bitwise", pxor (pv 0) (pv 0), pc 0#64, .none, 1500⟩

theorem rule_xor_self_sound : rule_xor_self.Sound := by
  intro venv cenv _
  simp only [rule_xor_self, Pat.eval, Outcome.bind, evalBinOp]
  exact refines_ok BitVec.xor_self

/-- 11. `x ^ 0 => x`. -/
def rule_xor_zero : RewriteRule :=
  ⟨"xor_zero", "bitwise", pxor (pv 0) (pc 0#64), pv 0, .none, 1000⟩

theorem rule_xor_zero_sound : rule_xor_zero.Sound := by
  intro venv cenv _
  simp only [rule_xor_zero, Pat.eval, Outcome.bind, evalBinOp]
  exact refines_ok BitVec.xor_zero

/-- 12. `x & x => x`. -/
def rule_and_self : RewriteRule :=
  ⟨"and_self", "bitwise", pand (pv 0) (pv 0), pv 0, .none, 1000⟩

theorem rule_and_self_sound : rule_and_self.Sound := by
  intro venv cenv _
  simp only [rule_and_self, Pat.eval, Outcome.bind, evalBinOp]
  exact refines_ok BitVec.and_self

/-- 13. `x | x => x`. -/
def rule_or_self : RewriteRule :=
  ⟨"or_self", "bitwise", por (pv 0) (pv 0), pv 0, .none, 1000⟩

theorem rule_or_self_sound : rule_or_self.Sound := by
  intro venv cenv _
  simp only [rule_or_self, Pat.eval, Outcome.bind, evalBinOp]
  exact refines_ok BitVec.or_self

/-- 14. `x & 0 => 0`. -/
def rule_and_zero : RewriteRule :=
  ⟨"and_zero", "bitwise", pand (pv 0) (pc 0#64), pc 0#64, .none, 1000⟩

theorem rule_and_zero_sound : rule_and_zero.Sound := by
  intro venv cenv _
  simp only [rule_and_zero, Pat.eval, Outcome.bind, evalBinOp]
  exact refines_ok BitVec.and_zero

/-- 15. `x | ~0 => ~0`. -/
def rule_or_allones : RewriteRule :=
  ⟨"or_allones", "bitwise", por (pv 0) (pnot (pc 0#64)), pnot (pc 0#64), .none, 1000⟩

theorem rule_or_allones_sound : rule_or_allones.Sound := by
  intro venv cenv _
  simp only [rule_or_allones, Pat.eval, Outcome.bind, evalBinOp, evalUnOp]
  apply refines_ok
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi,
    decide_true, Bool.not_false, Bool.and_true, Bool.or_true]

/-- 16. `(x & y) | (x & ~y) => x`. -/
def rule_and_or_not_select : RewriteRule :=
  ⟨"and_or_not_select", "bitwise",
    por (pand (pv 0) (pv 1)) (pand (pv 0) (pnot (pv 1))),
    pv 0, .none, 2500⟩

theorem rule_and_or_not_select_sound : rule_and_or_not_select.Sound := by
  intro venv cenv _
  simp only [rule_and_or_not_select, Pat.eval, Outcome.bind, evalBinOp, evalUnOp]
  apply refines_ok
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases (venv 0).getLsbD i <;> cases (venv 1).getLsbD i <;> rfl

/-- 17. `~(~x & ~y) => x | y` (De Morgan's Law for AND). -/
def rule_demorgan_and : RewriteRule :=
  ⟨"demorgan_and", "bitwise",
    pnot (pand (pnot (pv 0)) (pnot (pv 1))),
    por (pv 0) (pv 1), .none, 3000⟩

theorem rule_demorgan_and_sound : rule_demorgan_and.Sound := by
  intro venv cenv _
  simp only [rule_demorgan_and, Pat.eval, Outcome.bind, evalBinOp, evalUnOp]
  apply refines_ok
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_not, BitVec.getLsbD_and, BitVec.getLsbD_or, hi, decide_true, Bool.true_and]
  cases (venv 0).getLsbD i <;> cases (venv 1).getLsbD i <;> rfl

/-- 18. `~(~x | ~y) => x & y` (De Morgan's Law for OR). -/
def rule_demorgan_or : RewriteRule :=
  ⟨"demorgan_or", "bitwise",
    pnot (por (pnot (pv 0)) (pnot (pv 1))),
    pand (pv 0) (pv 1), .none, 3000⟩

theorem rule_demorgan_or_sound : rule_demorgan_or.Sound := by
  intro venv cenv _
  simp only [rule_demorgan_or, Pat.eval, Outcome.bind, evalBinOp, evalUnOp]
  apply refines_ok
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
  cases (venv 0).getLsbD i <;> cases (venv 1).getLsbD i <;> rfl

/-- 19. `x * (1 << k) => x << k` for `k < 64` (strength reduction). -/
def rule_mul_pow2_to_shl : RewriteRule :=
  ⟨"mul_pow2_to_shl", "strength_reduce",
    pmul (pv 0) (pshl (pc 1#64) (pcv 0)),
    pshl (pv 0) (pcv 0), .lt64 0, 2500⟩

theorem rule_mul_pow2_to_shl_sound : rule_mul_pow2_to_shl.Sound := by
  intro venv cenv hpre
  have hk : (cenv 0).toNat < 64 := by simpa [rule_mul_pow2_to_shl, Precond.holds] using hpre
  simp only [rule_mul_pow2_to_shl, Pat.eval, Outcome.bind, evalBinOp, Nat.mod_eq_of_lt hk]
  exact refines_ok (bv64_mul_pow2_eq_shl (venv 0) (cenv 0).toNat hk)

/-- 20. `x /u (1 << k) => x >>u k` for `k < 64` (strength reduction). -/
def rule_udiv_pow2_to_lshr : RewriteRule :=
  ⟨"udiv_pow2_to_lshr", "strength_reduce",
    pudiv (pv 0) (pshl (pc 1#64) (pcv 0)),
    plshr (pv 0) (pcv 0), .lt64 0, 4000⟩

theorem rule_udiv_pow2_to_lshr_sound : rule_udiv_pow2_to_lshr.Sound := by
  intro venv cenv hpre
  have hk : (cenv 0).toNat < 64 := by simpa [rule_udiv_pow2_to_lshr, Precond.holds] using hpre
  have hne : ((1#64 : BitVec 64) <<< (cenv 0).toNat) ≠ 0#64 := pow2_bv64_ne_zero _ hk
  simp only [rule_udiv_pow2_to_lshr, Pat.eval, Outcome.bind, evalBinOp, Nat.mod_eq_of_lt hk,
    beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  exact refines_ok (bv64_udiv_pow2_eq_lshr (venv 0) (cenv 0).toNat hk)

/-- 21. `x %u (1 << k) => x & ((1 << k) - 1)` for `k < 64` (strength reduction). -/
def rule_urem_pow2_to_and : RewriteRule :=
  ⟨"urem_pow2_to_and", "strength_reduce",
    purem (pv 0) (pshl (pc 1#64) (pcv 0)),
    pand (pv 0) (psub (pshl (pc 1#64) (pcv 0)) (pc 1#64)), .lt64 0, 4000⟩

theorem rule_urem_pow2_to_and_sound : rule_urem_pow2_to_and.Sound := by
  intro venv cenv hpre
  have hk : (cenv 0).toNat < 64 := by simpa [rule_urem_pow2_to_and, Precond.holds] using hpre
  have hne : ((1#64 : BitVec 64) <<< (cenv 0).toNat) ≠ 0#64 := pow2_bv64_ne_zero _ hk
  simp only [rule_urem_pow2_to_and, Pat.eval, Outcome.bind, evalBinOp, Nat.mod_eq_of_lt hk,
    beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  exact refines_ok (bv64_urem_pow2_eq_and (venv 0) (cenv 0).toNat hk)

/-- 22. `(x << c0) << c1 => x << (c0 + c1)` for `c0 + c1 < 64` (shift folding). -/
def rule_shl_shl_fold : RewriteRule :=
  ⟨"shl_shl_fold", "shift",
    pshl (pshl (pv 0) (pcv 0)) (pcv 1),
    pshl (pv 0) (padd (pcv 0) (pcv 1)), .shiftSumLt64 0 1, 2000⟩

theorem rule_shl_shl_fold_sound : rule_shl_shl_fold.Sound := by
  intro venv cenv hpre
  have hsum : (cenv 0).toNat + (cenv 1).toNat < 64 := by
    simpa [rule_shl_shl_fold, Precond.holds] using hpre
  have h0 : (cenv 0).toNat < 64 := by omega
  have h1 : (cenv 1).toNat < 64 := by omega
  have hadd_nat : (cenv 0 + cenv 1).toNat = (cenv 0).toNat + (cenv 1).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  simp only [rule_shl_shl_fold, Pat.eval, Outcome.bind, evalBinOp,
    Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, hadd_nat, Nat.mod_eq_of_lt hsum]
  exact refines_ok (bv64_shl_shl (venv 0) (cenv 0).toNat (cenv 1).toNat)

/-- 23. `(x >>u c0) >>u c1 => x >>u (c0 + c1)` for `c0 + c1 < 64` (shift folding). -/
def rule_lshr_lshr_fold : RewriteRule :=
  ⟨"lshr_lshr_fold", "shift",
    plshr (plshr (pv 0) (pcv 0)) (pcv 1),
    plshr (pv 0) (padd (pcv 0) (pcv 1)), .shiftSumLt64 0 1, 2000⟩

theorem rule_lshr_lshr_fold_sound : rule_lshr_lshr_fold.Sound := by
  intro venv cenv hpre
  have hsum : (cenv 0).toNat + (cenv 1).toNat < 64 := by
    simpa [rule_lshr_lshr_fold, Precond.holds] using hpre
  have h0 : (cenv 0).toNat < 64 := by omega
  have h1 : (cenv 1).toNat < 64 := by omega
  have hadd_nat : (cenv 0 + cenv 1).toNat = (cenv 0).toNat + (cenv 1).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  simp only [rule_lshr_lshr_fold, Pat.eval, Outcome.bind, evalBinOp,
    Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, hadd_nat, Nat.mod_eq_of_lt hsum]
  exact refines_ok (bv64_lshr_lshr (venv 0) (cenv 0).toNat (cenv 1).toNat)

/-- 24. `(x << k) & (~0 << k) => x << k` for `k < 64` (shift-mask folding). -/
def rule_shl_mask_redundant : RewriteRule :=
  ⟨"shl_mask_redundant", "shift",
    pand (pshl (pv 0) (pcv 0)) (pshl (pnot (pc 0#64)) (pcv 0)),
    pshl (pv 0) (pcv 0), .lt64 0, 2000⟩

theorem rule_shl_mask_redundant_sound : rule_shl_mask_redundant.Sound := by
  intro venv cenv hpre
  have hk : (cenv 0).toNat < 64 := by simpa [rule_shl_mask_redundant, Precond.holds] using hpre
  simp only [rule_shl_mask_redundant, Pat.eval, Outcome.bind, evalBinOp, evalUnOp, Nat.mod_eq_of_lt hk]
  exact refines_ok (bv64_shl_mask_redundant (venv 0) (cenv 0).toNat)

/-- 25. `select c x x => x` (redundant select elimination). -/
def rule_select_same_arms : RewriteRule :=
  ⟨"select_same_arms", "select", .pselect (pv 0) (pv 1) (pv 1), pv 1, .none, 2000⟩

theorem rule_select_same_arms_sound : rule_select_same_arms.Sound := by
  intro venv cenv _
  simp only [rule_select_same_arms, Pat.eval, Outcome.bind, ite_self]
  exact refines_refl _

/-- 26. `select 1 x y => x` (constant-true select folding). -/
def rule_select_const_true : RewriteRule :=
  ⟨"select_const_true", "select", .pselect (pc 1#64) (pv 0) (pv 1), pv 0, .none, 2000⟩

theorem rule_select_const_true_sound : rule_select_const_true.Sound := by
  intro venv cenv _
  simp only [rule_select_const_true, Pat.eval, Outcome.bind]
  exact refines_refl _

/-- 27. `select 0 x y => y` (constant-false select folding). -/
def rule_select_const_false : RewriteRule :=
  ⟨"select_const_false", "select", .pselect (pc 0#64) (pv 0) (pv 1), pv 1, .none, 2000⟩

theorem rule_select_const_false_sound : rule_select_const_false.Sound := by
  intro venv cenv _
  simp only [rule_select_const_false, Pat.eval, Outcome.bind]
  exact refines_refl _

/-- 28. `assume (i <u n) (i <u n) => assume (i <u n) 1` (bounds-check elimination!). -/
def rule_assume_bce_elim : RewriteRule :=
  ⟨"assume_bce_elim", "bounds",
    .passume (.pcmp .ult (pv 0) (pv 1)) (.pcmp .ult (pv 0) (pv 1)),
    .passume (.pcmp .ult (pv 0) (pv 1)) (pc 1#64), .none, 3500⟩

theorem rule_assume_bce_elim_sound : rule_assume_bce_elim.Sound := by
  intro venv cenv _
  simp only [rule_assume_bce_elim, Pat.eval, Outcome.bind]
  cases h : evalIntCond .ult (venv 0) (venv 1) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    exact refines_of_ub _
  | true =>
    simp only [↓reduceIte]
    exact refines_refl _

/-- 29. `add_nuw x y => x + y` (unsigned overflow poison relaxation). -/
def rule_add_nuw_drop_flag : RewriteRule :=
  ⟨"add_nuw_drop_flag", "overflow", paddNuw (pv 0) (pv 1), padd (pv 0) (pv 1), .none, 500⟩

theorem rule_add_nuw_drop_flag_sound : rule_add_nuw_drop_flag.Sound := by
  intro venv cenv _
  simp only [rule_add_nuw_drop_flag, Pat.eval, Outcome.bind, evalBinOp]
  by_cases h : (venv 0).toNat + (venv 1).toNat < 2 ^ 64
  · simp [h]; exact refines_refl _
  · simp [h]; exact refines_of_ub _

/-- 30. `add_nuw x 0 => x` (unsigned overflow check folding with zero). -/
def rule_add_nuw_zero : RewriteRule :=
  ⟨"add_nuw_zero", "overflow", paddNuw (pv 0) (pc 0#64), pv 0, .none, 1500⟩

theorem rule_add_nuw_zero_sound : rule_add_nuw_zero.Sound := by
  intro venv cenv _
  have hlt : (venv 0).toNat + (0#64 : BitVec 64).toNat < 2 ^ 64 := by
    have := (venv 0).isLt
    simp only [BitVec.toNat_ofNat]
    omega
  simp only [rule_add_nuw_zero, Pat.eval, Outcome.bind, evalBinOp, hlt, ↓reduceIte]
  exact refines_ok (BitVec.add_zero (venv 0))

/-! ### Uniform Declarative Verified Rule Table -/

/--
**Authoritative Declarative Table of Lean-Verified Blaze AIR Optimizer Rules**.
Every entry carries its declarative `RewriteRule` AST and machine-checked soundness proof
across all `2^64` bitvector inputs.
-/
def verifiedRules : List VerifiedRewriteRule :=
  [ ⟨rule_add_zero,            rule_add_zero_sound⟩
  , ⟨rule_sub_zero,            rule_sub_zero_sound⟩
  , ⟨rule_sub_self,            rule_sub_self_sound⟩
  , ⟨rule_mul_zero,            rule_mul_zero_sound⟩
  , ⟨rule_mul_one,             rule_mul_one_sound⟩
  , ⟨rule_add_const_reassoc,   rule_add_const_reassoc_sound⟩
  , ⟨rule_sub_const_reassoc,   rule_sub_const_reassoc_sound⟩
  , ⟨rule_add_sub_cancel,      rule_add_sub_cancel_sound⟩
  , ⟨rule_sub_add_cancel,      rule_sub_add_cancel_sound⟩
  , ⟨rule_xor_self,            rule_xor_self_sound⟩
  , ⟨rule_xor_zero,            rule_xor_zero_sound⟩
  , ⟨rule_and_self,            rule_and_self_sound⟩
  , ⟨rule_or_self,             rule_or_self_sound⟩
  , ⟨rule_and_zero,            rule_and_zero_sound⟩
  , ⟨rule_or_allones,          rule_or_allones_sound⟩
  , ⟨rule_and_or_not_select,   rule_and_or_not_select_sound⟩
  , ⟨rule_demorgan_and,        rule_demorgan_and_sound⟩
  , ⟨rule_demorgan_or,         rule_demorgan_or_sound⟩
  , ⟨rule_mul_pow2_to_shl,     rule_mul_pow2_to_shl_sound⟩
  , ⟨rule_udiv_pow2_to_lshr,   rule_udiv_pow2_to_lshr_sound⟩
  , ⟨rule_urem_pow2_to_and,    rule_urem_pow2_to_and_sound⟩
  , ⟨rule_shl_shl_fold,        rule_shl_shl_fold_sound⟩
  , ⟨rule_lshr_lshr_fold,      rule_lshr_lshr_fold_sound⟩
  , ⟨rule_shl_mask_redundant,  rule_shl_mask_redundant_sound⟩
  , ⟨rule_select_same_arms,    rule_select_same_arms_sound⟩
  , ⟨rule_select_const_true,   rule_select_const_true_sound⟩
  , ⟨rule_select_const_false,  rule_select_const_false_sound⟩
  , ⟨rule_assume_bce_elim,     rule_assume_bce_elim_sound⟩
  , ⟨rule_add_nuw_drop_flag,   rule_add_nuw_drop_flag_sound⟩
  , ⟨rule_add_nuw_zero,        rule_add_nuw_zero_sound⟩
  ]

/-- Master table soundness theorem: every rule in `verifiedRules` is sound across all `2^64` inputs. -/
theorem verifiedRules_all_sound : ∀ vr ∈ verifiedRules, vr.rule.Sound :=
  fun vr _ => vr.sound

/-- Exact verified rule count check. -/
theorem verifiedRules_count : verifiedRules.length = 30 := rfl

/-! ### Compositionality & Contextual Rewrite Chaining (`compose_sound`) -/

/--
An expression is `Pure` if it always evaluates to `.ok v` in every environment (never traps or UBs).
Used when instantiating pattern variables into arbitrary AIR expressions.
-/
def IsPureExpr (e : AirExpr) : Prop :=
  ∀ env, ∃ v, evalExpr env e = .ok v

/-- Instantiating any sound `RewriteRule` with pure argument expressions preserves `ExprRefines`. -/
theorem RewriteRule.instantiate_sound (r : RewriteRule) (hsound : r.Sound)
    (vsub : PatVar → AirExpr) (cenv : ConstVar → BitVec 64)
    (hpure : ∀ v, IsPureExpr (vsub v))
    (hpre : r.precond.holds cenv = true) :
    ExprRefines (r.lhs.instantiate vsub cenv) (r.rhs.instantiate vsub cenv) := by
  intro env
  let venv : PatVar → BitVec 64 := fun v => Classical.choose (hpure v env)
  have hvenv : ∀ v, evalExpr env (vsub v) = .ok (venv v) := fun v => Classical.choose_spec (hpure v env)
  rw [Pat.eval_instantiate r.lhs env vsub venv cenv hvenv,
      Pat.eval_instantiate r.rhs env vsub venv cenv hvenv]
  exact hsound venv cenv hpre

/-- Single verified rewrite step (either a direct verified rule or a contextual congruence step). -/
inductive VerifiedStep : AirExpr → AirExpr → Prop where
  | rule (vr : VerifiedRewriteRule) (vsub : PatVar → AirExpr) (cenv : ConstVar → BitVec 64)
      (hpure : ∀ v, IsPureExpr (vsub v))
      (hpre : vr.rule.precond.holds cenv = true) :
      VerifiedStep (vr.rule.lhs.instantiate vsub cenv) (vr.rule.rhs.instantiate vsub cenv)
  | unop (op : UnOp) {x x' : AirExpr} (h : VerifiedStep x x') :
      VerifiedStep (.unop op x) (.unop op x')
  | binopL (op : BinOp) {l l' : AirExpr} (r : AirExpr) (h : VerifiedStep l l') :
      VerifiedStep (.binop op l r) (.binop op l' r)
  | binopR (op : BinOp) (l : AirExpr) {r r' : AirExpr} (h : VerifiedStep r r') :
      VerifiedStep (.binop op l r) (.binop op l r')
  | cmpL (c : IntCond) {l l' : AirExpr} (r : AirExpr) (h : VerifiedStep l l') :
      VerifiedStep (.cmp c l r) (.cmp c l' r)
  | cmpR (c : IntCond) (l : AirExpr) {r r' : AirExpr} (h : VerifiedStep r r') :
      VerifiedStep (.cmp c l r) (.cmp c l r')
  | selectC {c c' : AirExpr} (t f : AirExpr) (h : VerifiedStep c c') :
      VerifiedStep (.select c t f) (.select c' t f)
  | selectT (c : AirExpr) {t t' : AirExpr} (f : AirExpr) (h : VerifiedStep t t') :
      VerifiedStep (.select c t f) (.select c t' f)
  | selectF (c t : AirExpr) {f f' : AirExpr} (h : VerifiedStep f f') :
      VerifiedStep (.select c t f) (.select c t f')
  | assumeC {c c' : AirExpr} (b : AirExpr) (h : VerifiedStep c c') :
      VerifiedStep (.assume c b) (.assume c' b)
  | assumeB (c : AirExpr) {b b' : AirExpr} (h : VerifiedStep b b') :
      VerifiedStep (.assume c b) (.assume c b')

theorem verifiedStep_sound {e1 e2 : AirExpr} (h : VerifiedStep e1 e2) :
    ExprRefines e1 e2 := by
  induction h with
  | rule vr vsub cenv hpure hpre => exact vr.rule.instantiate_sound vr.sound vsub cenv hpure hpre
  | unop op _ ih => exact exprRefines_unop op ih
  | binopL op r _ ih => exact exprRefines_binop op ih (exprRefines_refl r)
  | binopR op l _ ih => exact exprRefines_binop op (exprRefines_refl l) ih
  | cmpL c r _ ih => exact exprRefines_cmp c ih (exprRefines_refl r)
  | cmpR c l _ ih => exact exprRefines_cmp c (exprRefines_refl l) ih
  | selectC t f _ ih => exact exprRefines_select ih (exprRefines_refl t) (exprRefines_refl f)
  | selectT c f _ ih => exact exprRefines_select (exprRefines_refl c) ih (exprRefines_refl f)
  | selectF c t _ ih => exact exprRefines_select (exprRefines_refl c) (exprRefines_refl t) ih
  | assumeC b _ ih => exact exprRefines_assume ih (exprRefines_refl b)
  | assumeB c _ ih => exact exprRefines_assume (exprRefines_refl c) ih

/-- Arbitrary-length chain of verified optimizer / e-graph rewrite steps. -/
inductive VerifiedChain : AirExpr → AirExpr → Prop where
  | refl (e : AirExpr) : VerifiedChain e e
  | step {e1 e2 e3 : AirExpr} (h : VerifiedStep e1 e2) (rest : VerifiedChain e2 e3) :
      VerifiedChain e1 e3

/--
**Compositionality Theorem (`compose_sound`)**:
Chaining ANY sequence of verified rewrites / e-graph extraction steps preserves Alive2
expression semantics (`ExprRefines`).
-/
theorem compose_sound {e1 e2 : AirExpr} (h : VerifiedChain e1 e2) :
    ExprRefines e1 e2 := by
  induction h with
  | refl e => exact exprRefines_refl e
  | step hs _ ih => exact exprRefines_trans (verifiedStep_sound hs) ih

/-! ### Deterministic Comptime Exporter (`.blzrules` & `#![no_std]` Blaze Table) -/

private def renderIntCond : IntCond → String
  | .eq  => "eq"
  | .ne  => "ne"
  | .ult => "ult"
  | .ule => "ule"
  | .ugt => "ugt"
  | .uge => "uge"
  | .slt => "slt"
  | .sle => "sle"
  | .sgt => "sgt"
  | .sge => "sge"

private def renderWidth : Width → String
  | .w8  => "8"
  | .w16 => "16"
  | .w32 => "32"
  | .w64 => "64"

private def renderUnOp : UnOp → String
  | .not     => "not"
  | .neg     => "neg"
  | .zext w  => s!"zext{renderWidth w}"
  | .trunc w => s!"trunc{renderWidth w}"

private def renderBinOp : BinOp → String
  | .add    => "add"
  | .sub    => "sub"
  | .mul    => "mul"
  | .udiv   => "udiv"
  | .urem   => "urem"
  | .and    => "and"
  | .or     => "or"
  | .xor    => "xor"
  | .shl    => "shl"
  | .lshr   => "lshr"
  | .ashr   => "ashr"
  | .addNuw => "add_nuw"
  | .subNuw => "sub_nuw"

/-- Deterministic S-expression printer for `Pat` matching `.blzrules` syntax. -/
def Pat.render : Pat → String
  | .pvar v => s!"?{v}"
  | .pconst c => s!"{c.toNat}"
  | .pcvar i => s!"?c{i}"
  | .punop op x => s!"({renderUnOp op} {x.render})"
  | .pbinop op l r => s!"({renderBinOp op} {l.render} {r.render})"
  | .pcmp c l r => s!"(cmp_{renderIntCond c} {l.render} {r.render})"
  | .pselect c t f => s!"(select {c.render} {t.render} {f.render})"
  | .passume c b => s!"(assume {c.render} {b.render})"

/-- Deterministic printer for `Precond`. -/
def Precond.render : Precond → String
  | .none => "none"
  | .lt64 i => s!"lt64(?c{i})"
  | .shiftSumLt64 i j => s!"lt64(?c{i}+?c{j})"
  | .nonzero i => s!"nonzero(?c{i})"
  | .and p q => s!"and({p.render},{q.render})"

/-- Render a single `RewriteRule` as a `.blzrules` line with Lean proof provenance. -/
def RewriteRule.renderBlzRule (r : RewriteRule) : String :=
  s!"rule {r.name} | {r.lhs.render} => {r.rhs.render} | cond={r.precond.render} | delta={r.costDelta} | proof=lean:BlazeSemantics.RewriteVerify.rule_{r.name}_sound"

/-- Render the complete `verifiedRules` table into `.blzrules` format. -/
def renderBlzRules (rules : List VerifiedRewriteRule := verifiedRules) : String :=
  let header :=
    [ "# @generated from packages/proofs/BlazeSemantics/RewriteVerify.lean (zero-TCB Lean 4 verified)"
    , "# Every rule below is machine-checked across all 2^64 bitvector inputs with 0 sorrys."
    , "version 1"
    , "" ]
  let body := rules.map (fun vr => vr.rule.renderBlzRule)
  String.intercalate "\n" (header ++ body) ++ "\n"

/-- Render the complete `verifiedRules` table into a typed `#![no_std]` Blaze/Rust comptime table. -/
def renderBlazeComptimeTable (rules : List VerifiedRewriteRule := verifiedRules) : String :=
  let header :=
    [ "// @generated from packages/proofs/BlazeSemantics/RewriteVerify.lean (zero-TCB Lean 4 verified)"
    , "// DO NOT EDIT BY HAND — modify packages/proofs/BlazeSemantics/RewriteVerify.lean."
    , ""
    , "#[derive(Clone, Copy, Debug, PartialEq, Eq)]"
    , "struct VerifiedRewriteSpec {"
    , "    name: &'static str,"
    , "    category: &'static str,"
    , "    lhs: &'static str,"
    , "    rhs: &'static str,"
    , "    precond: &'static str,"
    , "    cost_delta: u32,"
    , "    lean_proof: &'static str,"
    , "}"
    , ""
    , "const VERIFIED_AIR_REWRITE_RULES: &[VerifiedRewriteSpec] = &[" ]
  let entries := rules.map fun vr =>
    let r := vr.rule
    s!"    VerifiedRewriteSpec \{ name: \"{r.name}\", category: \"{r.category}\", lhs: \"{r.lhs.render}\", rhs: \"{r.rhs.render}\", precond: \"{r.precond.render}\", cost_delta: {r.costDelta}, lean_proof: \"BlazeSemantics.RewriteVerify.rule_{r.name}_sound\" },"
  String.intercalate "\n" (header ++ entries ++ ["];"]) ++ "\n"

/-- Check that every rule name in `verifiedRules` is unique. -/
def hasUniqueNames (names : List String) : Bool :=
  match names with
  | [] => true
  | n :: rest => !rest.contains n && hasUniqueNames rest

theorem verifiedRules_names_unique :
    hasUniqueNames (verifiedRules.map (fun vr => vr.rule.name)) = true := by
  decide

/-! ### Strict Termination Order & Strong Normalization (`verifiedRules_strictly_terminating`) -/

/-- Operator weight for unary ops in the polynomial termination measure. -/
def unOpWeight : UnOp → Nat
  | .not     => 2
  | .neg     => 2
  | .zext _  => 2
  | .trunc _ => 2

/--
Operator weight for binary ops in the polynomial termination measure:
- Wrapping ALU / bitwise / shift ops cost `2`.
- Overflow-checked `addNuw` / `subNuw` cost `4` (strictly orienting flag-relaxation rules).
- `mul` costs `6`; `udiv` / `urem` cost `16` (strictly orienting strength-reduction rules).
-/
def binOpWeight : BinOp → Nat
  | .add    => 2
  | .sub    => 2
  | .and    => 2
  | .or     => 2
  | .xor    => 2
  | .shl    => 2
  | .lshr   => 2
  | .ashr   => 2
  | .addNuw => 4
  | .subNuw => 4
  | .mul    => 6
  | .udiv   => 16
  | .urem   => 16

/--
Asymmetric polynomial termination weight on `Pat` (`2 * l + r + opCost` on binary nodes):
strictly orients left-to-right reassociation (`(x + c0) + c1 => x + (c0 + c1)`),
strength reduction (`x % (1 << k) => x & ((1 << k) - 1)`), flag relaxation, and folding.
-/
def Pat.weight : Pat → Nat
  | .pvar _         => 2
  | .pconst _       => 1
  | .pcvar _        => 1
  | .punop op x     => x.weight + unOpWeight op
  | .pbinop op l r  => 2 * l.weight + r.weight + binOpWeight op
  | .pcmp _ l r     => 2 * l.weight + r.weight + 3
  | .pselect c t f  => c.weight + t.weight + f.weight + 2
  | .passume c b    => c.weight + b.weight + 2

/-- Matching polynomial termination weight on concrete `AirExpr` trees. -/
def airExprWeight : AirExpr → Nat
  | .var _         => 2
  | .const _       => 1
  | .unop op x     => airExprWeight x + unOpWeight op
  | .binop op l r  => 2 * airExprWeight l + airExprWeight r + binOpWeight op
  | .cmp _ l r     => 2 * airExprWeight l + airExprWeight r + 3
  | .select c t f  => airExprWeight c + airExprWeight t + airExprWeight f + 2
  | .assume c b    => airExprWeight c + airExprWeight b + 2

/-- Decidable check that a `RewriteRule` strictly decreases `Pat.weight`. -/
def RewriteRule.isStrictlyDecreasing (r : RewriteRule) : Bool :=
  decide (r.rhs.weight < r.lhs.weight)

/-- Every rule in `verifiedRules` passes the decidable strict termination order check. -/
theorem verifiedRules_strictly_terminating_bool :
    verifiedRules.all (fun vr => vr.rule.isStrictlyDecreasing) = true := by
  decide

/-- Every rule in `verifiedRules` strictly decreases `Pat.weight`. -/
theorem verifiedRules_strictly_terminating :
    ∀ vr ∈ verifiedRules, vr.rule.rhs.weight < vr.rule.lhs.weight := by
  intro vr hmem
  have hall := List.all_eq_true.mp verifiedRules_strictly_terminating_bool vr hmem
  exact of_decide_eq_true hall

/--
**Strong Normalization (Instantiated Termination Theorem)**:
For EVERY rule `vr ∈ verifiedRules`, EVERY argument substitution `vsub : PatVar → AirExpr`,
and EVERY constant assignment `cenv : ConstVar → BitVec 64`, firing the rule strictly
decreases `airExprWeight`. Therefore any rewrite engine applying rules from `verifiedRules`
is guaranteed to terminate in finitely many steps with zero rewrite cycles!
-/
theorem verifiedRules_instantiate_weight_lt :
    ∀ vr ∈ verifiedRules, ∀ (vsub : PatVar → AirExpr) (cenv : ConstVar → BitVec 64),
      airExprWeight (vr.rule.rhs.instantiate vsub cenv) <
        airExprWeight (vr.rule.lhs.instantiate vsub cenv) := by
  intro vr hmem vsub cenv
  simp only [verifiedRules, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Pat.instantiate, airExprWeight, unOpWeight, binOpWeight,
      rule_add_zero, rule_sub_zero, rule_sub_self, rule_mul_zero, rule_mul_one,
      rule_add_const_reassoc, rule_sub_const_reassoc, rule_add_sub_cancel, rule_sub_add_cancel,
      rule_xor_self, rule_xor_zero, rule_and_self, rule_or_self, rule_and_zero, rule_or_allones,
      rule_and_or_not_select, rule_demorgan_and, rule_demorgan_or,
      rule_mul_pow2_to_shl, rule_udiv_pow2_to_lshr, rule_urem_pow2_to_and,
      rule_shl_shl_fold, rule_lshr_lshr_fold, rule_shl_mask_redundant,
      rule_select_same_arms, rule_select_const_true, rule_select_const_false,
      rule_assume_bce_elim, rule_add_nuw_drop_flag, rule_add_nuw_zero] <;>
    omega

/-- Contextual congruence also preserves strict `airExprWeight` decrease. -/
inductive TableStep : AirExpr → AirExpr → Prop where
  | rule (vr : VerifiedRewriteRule) (hmem : vr ∈ verifiedRules)
      (vsub : PatVar → AirExpr) (cenv : ConstVar → BitVec 64)
      (hpure : ∀ v, IsPureExpr (vsub v))
      (hpre : vr.rule.precond.holds cenv = true) :
      TableStep (vr.rule.lhs.instantiate vsub cenv) (vr.rule.rhs.instantiate vsub cenv)
  | unop (op : UnOp) {x x' : AirExpr} (h : TableStep x x') :
      TableStep (.unop op x) (.unop op x')
  | binopL (op : BinOp) {l l' : AirExpr} (r : AirExpr) (h : TableStep l l') :
      TableStep (.binop op l r) (.binop op l' r)
  | binopR (op : BinOp) (l : AirExpr) {r r' : AirExpr} (h : TableStep r r') :
      TableStep (.binop op l r) (.binop op l r')
  | cmpL (c : IntCond) {l l' : AirExpr} (r : AirExpr) (h : TableStep l l') :
      TableStep (.cmp c l r) (.cmp c l' r)
  | cmpR (c : IntCond) (l : AirExpr) {r r' : AirExpr} (h : TableStep r r') :
      TableStep (.cmp c l r) (.cmp c l r')
  | selectC {c c' : AirExpr} (t f : AirExpr) (h : TableStep c c') :
      TableStep (.select c t f) (.select c' t f)
  | selectT (c : AirExpr) {t t' : AirExpr} (f : AirExpr) (h : TableStep t t') :
      TableStep (.select c t f) (.select c t' f)
  | selectF (c t : AirExpr) {f f' : AirExpr} (h : TableStep f f') :
      TableStep (.select c t f) (.select c t f')
  | assumeC {c c' : AirExpr} (b : AirExpr) (h : TableStep c c') :
      TableStep (.assume c b) (.assume c' b)
  | assumeB (c : AirExpr) {b b' : AirExpr} (h : TableStep b b') :
      TableStep (.assume c b) (.assume c b')

theorem tableStep_weight_lt {e1 e2 : AirExpr} (h : TableStep e1 e2) :
    airExprWeight e2 < airExprWeight e1 := by
  induction h with
  | rule vr hmem vsub cenv _ _ => exact verifiedRules_instantiate_weight_lt vr hmem vsub cenv
  | unop _ _ ih => simp only [airExprWeight]; omega
  | binopL _ _ _ ih => simp only [airExprWeight]; omega
  | binopR _ _ _ ih => simp only [airExprWeight]; omega
  | cmpL _ _ _ ih => simp only [airExprWeight]; omega
  | cmpR _ _ _ ih => simp only [airExprWeight]; omega
  | selectC _ _ _ ih => simp only [airExprWeight]; omega
  | selectT _ _ _ ih => simp only [airExprWeight]; omega
  | selectF _ _ _ ih => simp only [airExprWeight]; omega
  | assumeC _ _ ih => simp only [airExprWeight]; omega
  | assumeB _ _ ih => simp only [airExprWeight]; omega

/-- The reverse of `TableStep` is well-founded: NO infinite sequence of rewrites from `verifiedRules` exists. -/
theorem tableStep_wellFounded : WellFounded (fun e2 e1 => TableStep e1 e2) :=
  Subrelation.wf (fun h => tableStep_weight_lt h) (InvImage.wf airExprWeight Nat.lt_wfRel.wf)

end BlazeSemantics.RewriteVerify
