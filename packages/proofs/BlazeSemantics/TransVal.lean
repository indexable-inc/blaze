import BlazeSemantics.AArch64
import BlazeSemantics.Air
import BlazeSemantics.RewriteVerify

/-!
# BlazeSemantics.TransVal — Zero-TCB Certified Translation Validator (AIR → AIR & AIR → AArch64)

Provides Blaze's executable, zero-TCB translation validation engine proved sound in Lean 4:

1. **Certified AIR → AIR Pass Validator (`validateAirPass`, `validateAirPassChain`)**:
   - Concrete computable checker validating instruction-by-instruction Alive2 refinement across
     algebraic, bitwise, De Morgan, power-of-two strength-reduction, shift-folding, `select`,
     `Assume`-BCE, and `addNuw` overflow rules plus structural congruence and `assume` erasure.
   - Soundness theorems: `validateAirExpr_sound`, `validateAirPass_sound`, `validateAirPassChain_sound`.
2. **Certified AIR → AArch64 Lowering Validator (`validateLowering`)**:
   - Concrete computable checker validating that an AArch64 instruction sequence (`List AArch64.Inst`)
     and register assignment (`RegMap`) refine a Blaze `AirBlock` down to exact `AArch64.step`
     (and raw 32-bit encoded words via `BlazeAarch64.stepsArch`).
   - Soundness theorems: `validateLowering_sound`, `validatePassAndLowering_sound`,
     `validatePassChainAndLowering_sound`, and `validateLowering_raw_words_sound`.
3. **Concrete Machine-Checked End-to-End Proofs**:
   - Real multi-stage AIR optimization (`add (mul v0 8) 0` → `shl v0 3`, `add_nuw` → `add`,
     `sub`, `select (cmp .ult ...)` → `CMP` + `CSEL`) validated by `decide` all the way down to
     raw 32-bit AArch64 machine words.
4. **Declarative Verified ISel Rule Table (`verifiedIselRules`, `renderBlazeIselTable`)**:
   - Exports the certified AIR → AArch64 instruction-selection table as deterministic `#![no_std]`
     Blaze/Rust comptime data.

Core Lean 4 only — zero `sorry`, zero custom axioms.
-/

namespace BlazeSemantics.TransVal

open BlazeLir
open BlazeAarch64
open BlazeSemantics.AArch64
open BlazeSemantics.Air
open BlazeSemantics.RewriteVerify

/-! ### Part 1: Certified AIR → AIR Translation Validator -/

/-- Pure expressions (`AirExpr`) never produce `.trap` (only `.ok` or `.ub`). -/
theorem evalExpr_ne_trap (env : ValId → BitVec 64) (e : AirExpr) :
    evalExpr env e ≠ .trap := by
  induction e with
  | var _ | const _ => intro h; cases h
  | unop op x ih =>
    simp only [evalExpr]
    cases hx : evalExpr env x with
    | ub => intro h; cases h
    | trap => exact absurd hx ih
    | ok _ => intro h; cases h
  | binop op l r ihl ihr =>
    simp only [evalExpr]
    cases hl : evalExpr env l with
    | ub => intro h; cases h
    | trap => exact absurd hl ihl
    | ok vl =>
      cases hr : evalExpr env r with
      | ub => intro h; cases h
      | trap => exact absurd hr ihr
      | ok vr =>
        cases op <;> simp [evalBinOp] <;> split <;> intro h <;> cases h
  | cmp c l r ihl ihr =>
    simp only [evalExpr]
    cases hl : evalExpr env l with
    | ub => intro h; cases h
    | trap => exact absurd hl ihl
    | ok _ =>
      cases hr : evalExpr env r with
      | ub => intro h; cases h
      | trap => exact absurd hr ihr
      | ok _ => intro h; cases h
  | select c t f ihc iht ihf =>
    simp only [evalExpr]
    cases hc : evalExpr env c with
    | ub => intro h; cases h
    | trap => exact absurd hc ihc
    | ok _ =>
      cases ht : evalExpr env t with
      | ub => intro h; cases h
      | trap => exact absurd ht iht
      | ok _ =>
        cases hf : evalExpr env f with
        | ub => intro h; cases h
        | trap => exact absurd hf ihf
        | ok _ => intro h; cases h
  | assume c b ihc ihb =>
    simp only [evalExpr]
    cases hc : evalExpr env c with
    | ub => intro h; cases h
    | trap => exact absurd hc ihc
    | ok vc =>
      simp only [Outcome.bind_ok]
      by_cases h0 : vc == 0#64
      · simp [h0]
      · simp [h0]; exact ihb

/-- Computable purity check: `true` guarantees `evalExpr env e` always produces `.ok v`. -/
def isPureExprB : AirExpr → Bool
  | .var _ => true
  | .const _ => true
  | .unop _ x => isPureExprB x
  | .binop op l r =>
    match op with
    | .udiv | .urem | .addNuw | .subNuw => false
    | _ => isPureExprB l && isPureExprB r
  | .cmp _ l r => isPureExprB l && isPureExprB r
  | .select c t f => isPureExprB c && isPureExprB t && isPureExprB f
  | .assume _ _ => false

theorem isPureExprB_sound (e : AirExpr) (h : isPureExprB e = true) : IsPureExpr e := by
  induction e with
  | var id => intro env; exact ⟨env id, rfl⟩
  | const v => intro env; exact ⟨v, rfl⟩
  | unop op x ih =>
    intro env
    rcases ih h env with ⟨vx, hvx⟩
    exact ⟨evalUnOp op vx, by simp [evalExpr, hvx]⟩
  | binop op l r ihl ihr =>
    cases op with
    | udiv | urem | addNuw | subNuw => simp [isPureExprB] at h
    | add =>
      simp only [isPureExprB, Bool.and_eq_true] at h
      intro env; rcases ihl h.1 env with ⟨vl, hvl⟩; rcases ihr h.2 env with ⟨vr, hvr⟩
      exact ⟨vl + vr, by simp [evalExpr, evalBinOp, hvl, hvr]⟩
    | sub =>
      simp only [isPureExprB, Bool.and_eq_true] at h
      intro env; rcases ihl h.1 env with ⟨vl, hvl⟩; rcases ihr h.2 env with ⟨vr, hvr⟩
      exact ⟨vl - vr, by simp [evalExpr, evalBinOp, hvl, hvr]⟩
    | mul =>
      simp only [isPureExprB, Bool.and_eq_true] at h
      intro env; rcases ihl h.1 env with ⟨vl, hvl⟩; rcases ihr h.2 env with ⟨vr, hvr⟩
      exact ⟨vl * vr, by simp [evalExpr, evalBinOp, hvl, hvr]⟩
    | and =>
      simp only [isPureExprB, Bool.and_eq_true] at h
      intro env; rcases ihl h.1 env with ⟨vl, hvl⟩; rcases ihr h.2 env with ⟨vr, hvr⟩
      exact ⟨vl &&& vr, by simp [evalExpr, evalBinOp, hvl, hvr]⟩
    | or =>
      simp only [isPureExprB, Bool.and_eq_true] at h
      intro env; rcases ihl h.1 env with ⟨vl, hvl⟩; rcases ihr h.2 env with ⟨vr, hvr⟩
      exact ⟨vl ||| vr, by simp [evalExpr, evalBinOp, hvl, hvr]⟩
    | xor =>
      simp only [isPureExprB, Bool.and_eq_true] at h
      intro env; rcases ihl h.1 env with ⟨vl, hvl⟩; rcases ihr h.2 env with ⟨vr, hvr⟩
      exact ⟨vl ^^^ vr, by simp [evalExpr, evalBinOp, hvl, hvr]⟩
    | shl =>
      simp only [isPureExprB, Bool.and_eq_true] at h
      intro env; rcases ihl h.1 env with ⟨vl, hvl⟩; rcases ihr h.2 env with ⟨vr, hvr⟩
      exact ⟨vl <<< (vr.toNat % 64), by simp [evalExpr, evalBinOp, hvl, hvr]⟩
    | lshr =>
      simp only [isPureExprB, Bool.and_eq_true] at h
      intro env; rcases ihl h.1 env with ⟨vl, hvl⟩; rcases ihr h.2 env with ⟨vr, hvr⟩
      exact ⟨vl >>> (vr.toNat % 64), by simp [evalExpr, evalBinOp, hvl, hvr]⟩
    | ashr =>
      simp only [isPureExprB, Bool.and_eq_true] at h
      intro env; rcases ihl h.1 env with ⟨vl, hvl⟩; rcases ihr h.2 env with ⟨vr, hvr⟩
      exact ⟨BitVec.sshiftRight vl (vr.toNat % 64), by simp [evalExpr, evalBinOp, hvl, hvr]⟩
  | cmp c l r ihl ihr =>
    simp only [isPureExprB, Bool.and_eq_true] at h
    intro env
    rcases ihl h.1 env with ⟨vl, hvl⟩
    rcases ihr h.2 env with ⟨vr, hvr⟩
    exact ⟨if evalIntCond c vl vr then 1#64 else 0#64, by simp [evalExpr, hvl, hvr]⟩
  | select c t f ihc iht ihf =>
    simp only [isPureExprB, Bool.and_eq_true] at h
    intro env
    rcases ihc h.1.1 env with ⟨vc, hvc⟩
    rcases iht h.1.2 env with ⟨vt, hvt⟩
    rcases ihf h.2 env with ⟨vf, hvf⟩
    exact ⟨if vc != 0#64 then vt else vf, by simp [evalExpr, hvc, hvt, hvf]⟩
  | assume _ _ => simp [isPureExprB] at h

/-- Find exact `k < 64` such that `(1#64 <<< k) == v`, if `v` is a power of two (structural recursion for fast `decide`). -/
def log2Pow2? (v : BitVec 64) : Option Nat :=
  go 64 0
where
  go : Nat → Nat → Option Nat
    | 0, _ => none
    | n + 1, k =>
      if ((1#64 : BitVec 64) <<< k) == v then some k else go n (k + 1)

private theorem log2Pow2?_go_sound (v : BitVec 64) (n k res : Nat)
    (h : log2Pow2?.go v n k = some res) :
    res < k + n ∧ v = (1#64 : BitVec 64) <<< res := by
  induction n generalizing k with
  | zero => cases h
  | succ m ih =>
    unfold log2Pow2?.go at h
    split at h
    · rename_i heq
      have hres : res = k := (Option.some.inj h).symm
      subst hres
      exact ⟨by omega, (beq_iff_eq.mp heq).symm⟩
    · rcases ih (k + 1) h with ⟨hlt, hv⟩
      exact ⟨by omega, hv⟩

theorem log2Pow2?_sound {v : BitVec 64} {k : Nat} (h : log2Pow2? v = some k) :
    k < 64 ∧ v = (1#64 : BitVec 64) <<< k :=
  log2Pow2?_go_sound v 64 0 k h

/-- Check whether a single top-level certified rewrite rule transforms `src` into `dst`. -/
def validateRuleStep (src dst : AirExpr) : Bool :=
  match src, dst with
  -- 1. x + 0 => x
  | .binop .add x (.const c), y => c == 0#64 && x == y
  -- 2, 7, 8. sub with constant RHS
  | .binop .sub x (.const c), y =>
    if c == 0#64 && x == y then true
    else match x, y with
      | .binop .add a b, a' => b == .const c && a == a'
      | .binop .sub a (.const c0), .binop .sub a' (.const csum) =>
        a == a' && csum == c0 + c
      | _, _ => false
  -- 3, 8. sub with general RHS: x - x => 0, (a + b) - b => a
  | .binop .sub x y, d =>
    if x == y && d == .const 0#64 && isPureExprB x then true
    else match x with
      | .binop .add a b => b == y && a == d && isPureExprB y
      | _ => false
  -- 4, 5, 19. mul rules: x * 0 => 0, x * 1 => x, x * 2^k => x << k
  | .binop .mul x (.const c), d =>
    if c == 0#64 && d == .const 0#64 && isPureExprB x then true
    else if c == 1#64 && d == x then true
    else match log2Pow2? c, d with
      | some k, .binop .shl x' (.const ck) => x == x' && ck == BitVec.ofNat 64 k
      | _, _ => false
  -- 20. x /u 2^k => x >>u k
  | .binop .udiv x (.const c), .binop .lshr x' (.const ck) =>
    match log2Pow2? c with
    | some k => x == x' && ck == BitVec.ofNat 64 k
    | none => false
  -- 21. x %u 2^k => x & (2^k - 1)
  | .binop .urem x (.const c), .binop .and x' (.const cm) =>
    match log2Pow2? c with
    | some _ => x == x' && cm == c - 1#64
    | none => false
  -- 10, 11. xor rules: x ^ x => 0, x ^ 0 => x
  | .binop .xor x y, d =>
    (x == y && d == .const 0#64 && isPureExprB x) ||
    (y == .const 0#64 && d == x)
  -- 12, 14. and rules: x & x => x, x & 0 => 0
  | .binop .and x y, d =>
    (x == y && d == x && isPureExprB x) ||
    (y == .const 0#64 && d == .const 0#64 && isPureExprB x)
  -- 13, 15, 16. or rules: x | x => x, x | ~0 => ~0, (x & y) | (x & ~y) => x
  | .binop .or x y, d =>
    if x == y && d == x && isPureExprB x then true
    else if y == .unop .not (.const 0#64) && d == .unop .not (.const 0#64) && isPureExprB x then true
    else match x, y with
      | .binop .and a b, .binop .and a' (.unop .not b') =>
        a == a' && b == b' && d == a && isPureExprB a && isPureExprB b
      | _, _ => false
  -- 17, 18. De Morgan: ~(~x & ~y) => x | y and ~(~x | ~y) => x & y
  | .unop .not (.binop .and (.unop .not x) (.unop .not y)), .binop .or x' y' =>
    x == x' && y == y' && isPureExprB x && isPureExprB y
  | .unop .not (.binop .or (.unop .not x) (.unop .not y)), .binop .and x' y' =>
    x == x' && y == y' && isPureExprB x && isPureExprB y
  -- 22. (x << c0) << c1 => x << (c0 + c1) when c0 + c1 < 64
  | .binop .shl (.binop .shl x (.const c0)) (.const c1), .binop .shl x' (.const csum) =>
    x == x' && c0.toNat + c1.toNat < 64 && csum == c0 + c1 && isPureExprB x
  -- 23. (x >>u c0) >>u c1 => x >>u (c0 + c1) when c0 + c1 < 64
  | .binop .lshr (.binop .lshr x (.const c0)) (.const c1), .binop .lshr x' (.const csum) =>
    x == x' && c0.toNat + c1.toNat < 64 && csum == c0 + c1 && isPureExprB x
  -- 25, 26, 27. select rules
  | .select c t f, d =>
    (t == f && d == t && isPureExprB c && isPureExprB t) ||
    (c == .const 1#64 && d == t && isPureExprB f) ||
    (c == .const 0#64 && d == f && isPureExprB t)
  -- 28. assume (i <u n) (i <u n) => assume (i <u n) 1
  | .assume (.cmp .ult i n) (.cmp .ult i' n'), .assume (.cmp .ult i'' n'') (.const c1) =>
    i == i' && n == n' && i == i'' && n == n'' && c1 == 1#64 && isPureExprB i && isPureExprB n
  -- 29, 30. add_nuw x y => x + y and add_nuw x 0 => x
  | .binop .addNuw x y, d =>
    (d == .binop .add x y) || (y == .const 0#64 && d == x)
  | _, _ => false

/--
Computable recursive AIR expression translation validator:
accepts syntactic equality, any certified rewrite rule step, or structural congruence.
-/
def validateAirExpr (src dst : AirExpr) : Bool :=
  if src == dst then true
  else if validateRuleStep src dst then true
  else match src, dst with
    | .unop op1 x1, .unop op2 x2 => op1 == op2 && validateAirExpr x1 x2
    | .binop op1 l1 r1, .binop op2 l2 r2 =>
      op1 == op2 && validateAirExpr l1 l2 && validateAirExpr r1 r2
    | .cmp c1 l1 r1, .cmp c2 l2 r2 =>
      c1 == c2 && validateAirExpr l1 l2 && validateAirExpr r1 r2
    | .select c1 t1 f1, .select c2 t2 f2 =>
      validateAirExpr c1 c2 && validateAirExpr t1 t2 && validateAirExpr f1 f2
    | .assume c1 b1, .assume c2 b2 =>
      validateAirExpr c1 c2 && validateAirExpr b1 b2
    | _, _ => false

/-- Helper invoking a `RewriteRule.Sound` proof for 1-variable pure expressions. -/
private theorem apply_rule1 (r : RewriteRule) (hs : r.Sound)
    (v0 : AirExpr) (c0 c1 : BitVec 64)
    (hp0 : isPureExprB v0 = true)
    (hpre : r.precond.holds (fun | 0 => c0 | _ => c1) = true) :
    ExprRefines
      (r.lhs.instantiate (fun _ => v0) (fun | 0 => c0 | _ => c1))
      (r.rhs.instantiate (fun _ => v0) (fun | 0 => c0 | _ => c1)) :=
  r.instantiate_sound hs (fun _ => v0) (fun | 0 => c0 | _ => c1)
    (fun _ => isPureExprB_sound v0 hp0) hpre

/-- Helper invoking a `RewriteRule.Sound` proof for 2-variable pure expressions. -/
private theorem apply_rule2 (r : RewriteRule) (hs : r.Sound)
    (v0 v1 : AirExpr) (c0 c1 : BitVec 64)
    (hp0 : isPureExprB v0 = true) (hp1 : isPureExprB v1 = true)
    (hpre : r.precond.holds (fun | 0 => c0 | _ + 1 => c1) = true) :
    ExprRefines
      (r.lhs.instantiate (fun | 0 => v0 | _ + 1 => v1) (fun | 0 => c0 | _ + 1 => c1))
      (r.rhs.instantiate (fun | 0 => v0 | _ + 1 => v1) (fun | 0 => c0 | _ + 1 => c1)) :=
  r.instantiate_sound hs (fun | 0 => v0 | _ + 1 => v1) (fun | 0 => c0 | _ + 1 => c1)
    (fun | 0 => isPureExprB_sound v0 hp0 | _ + 1 => isPureExprB_sound v1 hp1) hpre

/-- Soundness of `validateRuleStep`: every accepted single-step rewrite satisfies `ExprRefines`. -/
theorem validateRuleStep_sound (src dst : AirExpr) (h : validateRuleStep src dst = true) :
    ExprRefines src dst := by
  have hpow_nat : ∀ k : Nat, k < 64 → (BitVec.ofNat 64 k).toNat = k := by
    intro k hk
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  cases src with
  | var _ | const _ | cmp _ _ _ => simp [validateRuleStep] at h
  | unop op x =>
    cases op with
    | neg | zext _ | trunc _ => simp [validateRuleStep] at h
    | not =>
      cases x with
      | binop bop l r =>
        cases bop with
        | and =>
          cases l with
          | unop uop1 a =>
            cases uop1 with
            | not =>
              cases r with
              | unop uop2 b =>
                cases uop2 with
                | not =>
                  cases dst with
                  | binop dop a' b' =>
                    cases dop with
                    | or =>
                      simp only [validateRuleStep, Bool.and_eq_true, beq_iff_eq] at h
                      rcases h with ⟨⟨⟨ha, hb⟩, hpa⟩, hpb⟩
                      subst ha; subst hb
                      exact apply_rule2 rule_demorgan_and rule_demorgan_and_sound a b 0#64 0#64 hpa hpb rfl
                    | _ => simp [validateRuleStep] at h
                  | _ => simp [validateRuleStep] at h
                | _ => simp [validateRuleStep] at h
              | _ => simp [validateRuleStep] at h
            | _ => simp [validateRuleStep] at h
          | _ => simp [validateRuleStep] at h
        | or =>
          cases l with
          | unop uop1 a =>
            cases uop1 with
            | not =>
              cases r with
              | unop uop2 b =>
                cases uop2 with
                | not =>
                  cases dst with
                  | binop dop a' b' =>
                    cases dop with
                    | and =>
                      simp only [validateRuleStep, Bool.and_eq_true, beq_iff_eq] at h
                      rcases h with ⟨⟨⟨ha, hb⟩, hpa⟩, hpb⟩
                      subst ha; subst hb
                      exact apply_rule2 rule_demorgan_or rule_demorgan_or_sound a b 0#64 0#64 hpa hpb rfl
                    | _ => simp [validateRuleStep] at h
                  | _ => simp [validateRuleStep] at h
                | _ => simp [validateRuleStep] at h
              | _ => simp [validateRuleStep] at h
            | _ => simp [validateRuleStep] at h
          | _ => simp [validateRuleStep] at h
        | _ => simp [validateRuleStep] at h
      | _ => simp [validateRuleStep] at h
  | select c t f =>
    simp only [validateRuleStep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (⟨⟨⟨htf, hdt⟩, hpc⟩, hpt⟩ | ⟨⟨hc1, hdt⟩, hpf⟩) | ⟨⟨hc0, hdf⟩, hpt⟩
    · subst htf; rw [hdt]
      intro env
      rcases isPureExprB_sound c hpc env with ⟨vc, hvc⟩
      rcases isPureExprB_sound t hpt env with ⟨vt, hvt⟩
      simp [evalExpr, hvc, hvt]; exact refines_refl _
    · subst hc1; rw [hdt]
      intro env
      rcases isPureExprB_sound f hpf env with ⟨vf, hvf⟩
      simp only [evalExpr, Outcome.bind_ok]
      cases ht : evalExpr env t <;> simp [hvf] <;> exact refines_refl _
    · subst hc0; rw [hdf]
      intro env
      rcases isPureExprB_sound t hpt env with ⟨vt, hvt⟩
      simp only [evalExpr, Outcome.bind_ok]
      cases hf : evalExpr env f <;> simp [hvt] <;> exact refines_refl _
  | assume cond body =>
    cases cond with
    | cmp cc i n =>
      cases cc with
      | ult =>
        cases body with
        | cmp bc i' n' =>
          cases bc with
          | ult =>
            cases dst with
            | assume dc db =>
              cases dc with
              | cmp dcc i'' n'' =>
                cases dcc with
                | ult =>
                  cases db with
                  | const c1 =>
                    simp only [validateRuleStep, Bool.and_eq_true, beq_iff_eq] at h
                    rcases h with ⟨⟨⟨⟨⟨⟨hi1, hn1⟩, hi2⟩, hn2⟩, hc1⟩, hpi⟩, hpn⟩
                    subst hi1; subst hn1; subst hi2; subst hn2; subst hc1
                    exact apply_rule2 rule_assume_bce_elim rule_assume_bce_elim_sound i n 0#64 0#64 hpi hpn rfl
                  | _ => simp [validateRuleStep] at h
                | _ => simp [validateRuleStep] at h
              | _ => simp [validateRuleStep] at h
            | _ => simp [validateRuleStep] at h
          | _ => simp [validateRuleStep] at h
        | _ => simp [validateRuleStep] at h
      | _ => simp [validateRuleStep] at h
    | _ => simp [validateRuleStep] at h
  | binop op l r =>
    cases op with
    | add =>
      cases r with
      | const c =>
        simp only [validateRuleStep, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨hc, hld⟩
        subst hc; subst hld
        intro env
        simp only [evalExpr, Outcome.bind_ok, evalBinOp]
        cases hl : evalExpr env l with
        | ub => exact refines_of_ub _
        | trap => exact refines_refl _
        | ok vl => simp [BitVec.add_zero]; exact refines_refl _
      | _ => simp [validateRuleStep] at h
    | sub =>
      have hsub_gen : ∀ (l' r' : AirExpr),
          (if (l' == r' && dst == AirExpr.const 0#64 && isPureExprB l') = true then true
           else match l' with
             | AirExpr.binop BinOp.add a b => b == r' && a == dst && isPureExprB r'
             | _ => false) = true →
          ExprRefines (.binop .sub l' r') dst := by
        intro l' r' h'
        split at h'
        · rename_i hself
          simp only [Bool.and_eq_true, beq_iff_eq] at hself
          rcases hself with ⟨⟨hlr, hd0⟩, hpl⟩
          subst hlr; rw [hd0]
          intro env
          rcases isPureExprB_sound l' hpl env with ⟨vl, hvl⟩
          simp [evalExpr, evalBinOp, hvl, BitVec.sub_self]; exact refines_refl _
        · cases l' with
          | binop lop a b =>
            cases lop with
            | add =>
              simp only [Bool.and_eq_true, beq_iff_eq] at h'
              rcases h' with ⟨⟨hbr, had⟩, hpr⟩
              subst hbr; rw [← had]
              intro env
              rcases isPureExprB_sound b hpr env with ⟨vr, hvr⟩
              simp only [evalExpr, evalBinOp, hvr, Outcome.bind_ok]
              cases hae : evalExpr env a with
              | ub => exact refines_of_ub _
              | trap => exact refines_refl _
              | ok va =>
                have hcancel : (va + vr) - vr = va := by bv_omega
                simp [hcancel]; exact refines_refl _
            | _ => simp at h'
          | _ => simp at h'
      cases r with
      | const c =>
        simp only [validateRuleStep] at h
        split at h
        · rename_i hzero
          simp only [Bool.and_eq_true, beq_iff_eq] at hzero
          rcases hzero with ⟨hc, hld⟩
          subst hc; rw [← hld]
          intro env
          simp only [evalExpr, Outcome.bind_ok, evalBinOp]
          cases hl : evalExpr env l with
          | ub => exact refines_of_ub _
          | trap => exact refines_refl _
          | ok vl => simp [BitVec.sub_zero]; exact refines_refl _
        · cases l with
          | binop lop a b =>
            cases lop with
            | add =>
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              rcases h with ⟨hb, ha⟩
              subst hb; rw [← ha]
              intro env
              simp only [evalExpr, Outcome.bind_ok, evalBinOp]
              cases hae : evalExpr env a with
              | ub => exact refines_of_ub _
              | trap => exact refines_refl _
              | ok va =>
                have hcancel : (va + c) - c = va := by bv_omega
                simp [hcancel]; exact refines_refl _
            | sub =>
              cases b with
              | const c0 =>
                cases dst with
                | binop dop a' csum_e =>
                  cases dop with
                  | sub =>
                    cases csum_e with
                    | const csum =>
                      simp only [Bool.and_eq_true, beq_iff_eq] at h
                      rcases h with ⟨ha, hcsum⟩
                      subst ha; subst hcsum
                      intro env
                      simp only [evalExpr, Outcome.bind_ok, evalBinOp]
                      cases hae : evalExpr env a with
                      | ub => exact refines_of_ub _
                      | trap => exact refines_refl _
                      | ok va =>
                        have hreassoc : (va - c0) - c = va - (c0 + c) := by bv_omega
                        simp [hreassoc]; exact refines_refl _
                    | _ => simp at h
                  | _ => simp at h
                | _ => simp at h
              | _ => simp at h
            | _ => simp at h
          | _ => simp at h
      | _ =>
        exact hsub_gen l _ (by simpa [validateRuleStep] using h)
    | mul =>
      cases r with
      | const c =>
        simp only [validateRuleStep] at h
        split at h
        · rename_i hz
          simp only [Bool.and_eq_true, beq_iff_eq] at hz
          rcases hz with ⟨⟨hc, hd⟩, hpl⟩
          subst hc; subst hd
          intro env
          rcases isPureExprB_sound l hpl env with ⟨vl, hvl⟩
          simp [evalExpr, evalBinOp, hvl, BitVec.mul_zero]; exact refines_refl _
        · split at h
          · rename_i ho
            simp only [Bool.and_eq_true, beq_iff_eq] at ho
            rcases ho with ⟨hc, hd⟩
            subst hc; rw [hd]
            intro env
            simp only [evalExpr, Outcome.bind_ok, evalBinOp]
            cases hl : evalExpr env l with
            | ub => exact refines_of_ub _
            | trap => exact refines_refl _
            | ok vl => simp [BitVec.mul_one]; exact refines_refl _
          · cases hlog : log2Pow2? c with
            | none => simp [hlog] at h
            | some k =>
              cases dst with
              | binop dop l' ck_e =>
                cases dop with
                | shl =>
                  cases ck_e with
                  | const ck =>
                    simp only [hlog, Bool.and_eq_true, beq_iff_eq] at h
                    rcases h with ⟨hl', hck⟩
                    subst hl'; subst hck
                    rcases log2Pow2?_sound hlog with ⟨hk, hc_eq⟩
                    subst hc_eq
                    intro env
                    simp only [evalExpr, Outcome.bind_ok, evalBinOp, hpow_nat k hk, Nat.mod_eq_of_lt hk]
                    cases hl : evalExpr env l with
                    | ub => exact refines_of_ub _
                    | trap => exact refines_refl _
                    | ok vl =>
                      have hmul := rule_mul_pow2_to_shl_sound (fun _ => vl) (fun _ => BitVec.ofNat 64 k)
                        (by simp [rule_mul_pow2_to_shl, Precond.holds, hpow_nat k hk, hk])
                      simp only [rule_mul_pow2_to_shl, Pat.eval, Outcome.bind, evalBinOp,
                        hpow_nat k hk, Nat.mod_eq_of_lt hk] at hmul
                      exact hmul
                  | _ => simp [hlog] at h
                | _ => simp [hlog] at h
              | _ => simp [hlog] at h
      | _ => simp [validateRuleStep] at h
    | udiv =>
      cases r with
      | const c =>
        cases dst with
        | binop dop l' ck_e =>
          cases dop with
          | lshr =>
            cases ck_e with
            | const ck =>
              simp only [validateRuleStep] at h
              cases hlog : log2Pow2? c with
              | none => simp [hlog] at h
              | some k =>
                simp only [hlog, Bool.and_eq_true, beq_iff_eq] at h
                rcases h with ⟨hl', hck⟩
                subst hl'; subst hck
                rcases log2Pow2?_sound hlog with ⟨hk, hc_eq⟩
                subst hc_eq
                intro env
                simp only [evalExpr, Outcome.bind_ok, evalBinOp, hpow_nat k hk, Nat.mod_eq_of_lt hk]
                cases hl : evalExpr env l with
                | ub => exact refines_of_ub _
                | trap => exact refines_refl _
                | ok vl =>
                  have hudiv := rule_udiv_pow2_to_lshr_sound (fun _ => vl) (fun _ => BitVec.ofNat 64 k)
                    (by simp [rule_udiv_pow2_to_lshr, Precond.holds, hpow_nat k hk, hk])
                  simp only [rule_udiv_pow2_to_lshr, Pat.eval, Outcome.bind, evalBinOp,
                    hpow_nat k hk, Nat.mod_eq_of_lt hk] at hudiv
                  exact hudiv
            | _ => simp [validateRuleStep] at h
          | _ => simp [validateRuleStep] at h
        | _ => simp [validateRuleStep] at h
      | _ => simp [validateRuleStep] at h
    | urem =>
      cases r with
      | const c =>
        cases dst with
        | binop dop l' cm_e =>
          cases dop with
          | and =>
            cases cm_e with
            | const cm =>
              simp only [validateRuleStep] at h
              cases hlog : log2Pow2? c with
              | none => simp [hlog] at h
              | some k =>
                simp only [hlog, Bool.and_eq_true, beq_iff_eq] at h
                rcases h with ⟨hl', hcm⟩
                subst hl'; subst hcm
                rcases log2Pow2?_sound hlog with ⟨hk, hc_eq⟩
                subst hc_eq
                intro env
                simp only [evalExpr, Outcome.bind_ok, evalBinOp]
                cases hl : evalExpr env l with
                | ub => exact refines_of_ub _
                | trap => exact refines_refl _
                | ok vl =>
                  have hurem := rule_urem_pow2_to_and_sound (fun _ => vl) (fun _ => BitVec.ofNat 64 k)
                    (by simp [rule_urem_pow2_to_and, Precond.holds, hpow_nat k hk, hk])
                  simp only [rule_urem_pow2_to_and, Pat.eval, Outcome.bind, evalBinOp,
                    hpow_nat k hk, Nat.mod_eq_of_lt hk] at hurem
                  exact hurem
            | _ => simp [validateRuleStep] at h
          | _ => simp [validateRuleStep] at h
        | _ => simp [validateRuleStep] at h
      | _ => simp [validateRuleStep] at h
    | xor =>
      simp only [validateRuleStep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨hlr, hd0⟩, hpl⟩ | ⟨hr0, hdl⟩
      · subst hlr; subst hd0
        intro env
        rcases isPureExprB_sound l hpl env with ⟨vl, hvl⟩
        simp [evalExpr, evalBinOp, hvl, BitVec.xor_self]; exact refines_refl _
      · subst hr0; rw [hdl]
        intro env
        simp only [evalExpr, Outcome.bind_ok, evalBinOp]
        cases hl : evalExpr env l with
        | ub => exact refines_of_ub _
        | trap => exact refines_refl _
        | ok vl => simp [BitVec.xor_zero]; exact refines_refl _
    | and =>
      simp only [validateRuleStep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨hlr, hdl⟩, hpl⟩ | ⟨⟨hr0, hd0⟩, hpl⟩
      · subst hlr; rw [hdl]
        intro env
        rcases isPureExprB_sound l hpl env with ⟨vl, hvl⟩
        simp [evalExpr, evalBinOp, hvl, BitVec.and_self]; exact refines_refl _
      · subst hr0; rw [hd0]
        intro env
        rcases isPureExprB_sound l hpl env with ⟨vl, hvl⟩
        simp [evalExpr, evalBinOp, hvl, BitVec.and_zero]; exact refines_refl _
    | or =>
      simp only [validateRuleStep] at h
      split at h
      · rename_i hself
        simp only [Bool.and_eq_true, beq_iff_eq] at hself
        rcases hself with ⟨⟨hlr, hdl⟩, hpl⟩
        subst hlr; rw [hdl]
        intro env
        rcases isPureExprB_sound l hpl env with ⟨vl, hvl⟩
        simp [evalExpr, evalBinOp, hvl, BitVec.or_self]; exact refines_refl _
      · split at h
        · rename_i hall
          simp only [Bool.and_eq_true, beq_iff_eq] at hall
          rcases hall with ⟨⟨hr1, hd1⟩, hpl⟩
          subst hr1; subst hd1
          exact apply_rule1 rule_or_allones rule_or_allones_sound l 0#64 0#64 hpl rfl
        · cases l with
          | binop lop1 a b =>
            cases lop1 with
            | and =>
              cases r with
              | binop lop2 a' nb =>
                cases lop2 with
                | and =>
                  cases nb with
                  | unop uop b' =>
                    cases uop with
                    | not =>
                      simp only [Bool.and_eq_true, beq_iff_eq] at h
                      rcases h with ⟨⟨⟨⟨ha, hb⟩, hda⟩, hpa⟩, hpb⟩
                      subst ha; subst hb; rw [hda]
                      exact apply_rule2 rule_and_or_not_select rule_and_or_not_select_sound a b 0#64 0#64 hpa hpb rfl
                    | _ => simp at h
                  | _ => simp at h
                | _ => simp at h
              | _ => simp at h
            | _ => simp at h
          | _ => simp at h
    | shl =>
      cases l with
      | binop lop x c0_e =>
        cases lop with
        | shl =>
          cases c0_e with
          | const c0 =>
            cases r with
            | const c1 =>
              cases dst with
              | binop dop x' csum_e =>
                cases dop with
                | shl =>
                  cases csum_e with
                  | const csum =>
                    simp only [validateRuleStep, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
                    rcases h with ⟨⟨⟨hx, hsum⟩, hcsum⟩, hpx⟩
                    subst hx; subst hcsum
                    exact apply_rule1 rule_shl_shl_fold rule_shl_shl_fold_sound x c0 c1 hpx
                      (by simp [rule_shl_shl_fold, Precond.holds, hsum])
                  | _ => simp [validateRuleStep] at h
                | _ => simp [validateRuleStep] at h
              | _ => simp [validateRuleStep] at h
            | _ => simp [validateRuleStep] at h
          | _ => simp [validateRuleStep] at h
        | _ => simp [validateRuleStep] at h
      | _ => simp [validateRuleStep] at h
    | lshr =>
      cases l with
      | binop lop x c0_e =>
        cases lop with
        | lshr =>
          cases c0_e with
          | const c0 =>
            cases r with
            | const c1 =>
              cases dst with
              | binop dop x' csum_e =>
                cases dop with
                | lshr =>
                  cases csum_e with
                  | const csum =>
                    simp only [validateRuleStep, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
                    rcases h with ⟨⟨⟨hx, hsum⟩, hcsum⟩, hpx⟩
                    subst hx; subst hcsum
                    exact apply_rule1 rule_lshr_lshr_fold rule_lshr_lshr_fold_sound x c0 c1 hpx
                      (by simp [rule_lshr_lshr_fold, Precond.holds, hsum])
                  | _ => simp [validateRuleStep] at h
                | _ => simp [validateRuleStep] at h
              | _ => simp [validateRuleStep] at h
            | _ => simp [validateRuleStep] at h
          | _ => simp [validateRuleStep] at h
        | _ => simp [validateRuleStep] at h
      | _ => simp [validateRuleStep] at h
    | ashr | subNuw => simp [validateRuleStep] at h
    | addNuw =>
      simp only [validateRuleStep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with hdrop | ⟨hr0, hdl⟩
      · subst hdrop
        intro env
        simp only [evalExpr, evalBinOp]
        cases hl : evalExpr env l with
        | ub => exact refines_of_ub _
        | trap => exact refines_refl _
        | ok vl =>
          cases hr : evalExpr env r with
          | ub => exact refines_of_ub _
          | trap => exact refines_refl _
          | ok vr =>
            simp only [Outcome.bind_ok]
            by_cases hov : vl.toNat + vr.toNat < 2 ^ 64
            · simp [hov]; exact refines_refl _
            · simp [hov]; exact refines_of_ub _
      · subst hr0; rw [hdl]
        intro env
        simp only [evalExpr, Outcome.bind_ok, evalBinOp]
        cases hl : evalExpr env l with
        | ub => exact refines_of_ub _
        | trap => exact refines_refl _
        | ok vl =>
          have hlt : vl.toNat < 2 ^ 64 := vl.isLt
          simp [hlt, BitVec.add_zero]; exact refines_refl _

/-- **Soundness of `validateAirExpr`**: every accepted AIR expression pair satisfies `ExprRefines`. -/
theorem validateAirExpr_sound (src dst : AirExpr) (h : validateAirExpr src dst = true) :
    ExprRefines src dst := by
  unfold validateAirExpr at h
  split at h
  · rename_i heq
    have := beq_iff_eq.mp heq
    subst this
    exact exprRefines_refl src
  · split at h
    · rename_i hrule
      exact validateRuleStep_sound src dst hrule
    · cases src <;> cases dst <;> simp only [Bool.and_eq_true, beq_iff_eq] at h <;>
        try exact absurd h (by decide)
      · rcases h with ⟨hop, hx⟩; subst hop
        exact exprRefines_unop _ (validateAirExpr_sound _ _ hx)
      · rcases h with ⟨⟨hop, hl⟩, hr⟩; subst hop
        exact exprRefines_binop _ (validateAirExpr_sound _ _ hl) (validateAirExpr_sound _ _ hr)
      · rcases h with ⟨⟨hc, hl⟩, hr⟩; subst hc
        exact exprRefines_cmp _ (validateAirExpr_sound _ _ hl) (validateAirExpr_sound _ _ hr)
      · rcases h with ⟨⟨hc, ht⟩, hf⟩
        exact exprRefines_select (validateAirExpr_sound _ _ hc)
          (validateAirExpr_sound _ _ ht) (validateAirExpr_sound _ _ hf)
      · rcases h with ⟨hc, hb⟩
        exact exprRefines_assume (validateAirExpr_sound _ _ hc) (validateAirExpr_sound _ _ hb)

/-- Validate instruction-by-instruction AIR refinement. -/
def validateAirInst (i1 i2 : AirInst) : Bool :=
  match i1, i2 with
  | .assign d1 e1, .assign d2 e2 => d1 == d2 && validateAirExpr e1 e2
  | .load64 d1 a1, .load64 d2 a2 => d1 == d2 && validateAirExpr a1 a2
  | .store64 a1 v1, .store64 a2 v2 => validateAirExpr a1 a2 && validateAirExpr v1 v2
  | .assume c1, .assume c2 => validateAirExpr c1 c2
  | .checkedBounds i1 l1, .checkedBounds i2 l2 => validateAirExpr i1 i2 && validateAirExpr l1 l2
  | _, _ => false

/-- Validate instruction list refinement (also permits erasing `.assume` statements). -/
def validateAirInsts : List AirInst → List AirInst → Bool
  | [], [] => true
  | .assume c1 :: r1, l2 =>
    match l2 with
    | .assume c2 :: r2 =>
      (validateAirExpr c1 c2 && validateAirInsts r1 r2) || validateAirInsts r1 (.assume c2 :: r2)
    | _ => validateAirInsts r1 l2
  | i1 :: r1, i2 :: r2 => validateAirInst i1 i2 && validateAirInsts r1 r2
  | _, _ => false

/-- Validate terminator refinement. -/
def validateAirTerm (t1 t2 : AirTerm) : Bool :=
  match t1, t2 with
  | .ret v1, .ret v2 => validateAirExpr v1 v2
  | .jmp b1, .jmp b2 => b1 == b2
  | .br c1 t1 f1, .br c2 t2 f2 => validateAirExpr c1 c2 && t1 == t2 && f1 == f2
  | _, _ => false

/-- **Computable AIR → AIR Pass Validator (`validateAirPass`)**. -/
def validateAirPass (before after : AirBlock) : Bool :=
  validateAirInsts before.insts after.insts && validateAirTerm before.term after.term

private theorem validateAirInst_sound (i1 i2 : AirInst) (h : validateAirInst i1 i2 = true) :
    ∀ st, Refines (execAirInst st i1) (execAirInst st i2) := by
  intro st
  cases i1 <;> cases i2 <;> simp only [validateAirInst, Bool.and_eq_true, beq_iff_eq] at h <;>
    try exact absurd h (by decide)
  · rcases h with ⟨hd, he⟩; subst hd
    exact refines_bind (validateAirExpr_sound _ _ he st.env) (fun _ => refines_refl _)
  · rcases h with ⟨hd, ha⟩; subst hd
    exact refines_bind (validateAirExpr_sound _ _ ha st.env) (fun _ => refines_refl _)
  · rcases h with ⟨ha, hv⟩
    exact refines_bind (validateAirExpr_sound _ _ ha st.env) fun _ =>
      refines_bind (validateAirExpr_sound _ _ hv st.env) (fun _ => refines_refl _)
  · refine refines_bind (validateAirExpr_sound _ _ h st.env) fun vc => ?_
    by_cases h0 : vc == 0#64 <;> simp [h0] <;> exact refines_refl _
  · rcases h with ⟨hi, hl⟩
    exact refines_bind (validateAirExpr_sound _ _ hi st.env) fun _ =>
      refines_bind (validateAirExpr_sound _ _ hl st.env) (fun _ => refines_refl _)

private theorem validateAirInsts_sound (l1 l2 : List AirInst)
    (h : validateAirInsts l1 l2 = true) :
    ∀ st, Refines (execAirInsts st l1) (execAirInsts st l2) := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => intro st; exact refines_refl _
    | cons _ _ => simp [validateAirInsts] at h
  | cons i1 r1 ih =>
    cases i1 with
    | assume c1 =>
      have herase : ∀ (target : List AirInst), validateAirInsts r1 target = true →
          ∀ st, Refines (execAirInsts st (.assume c1 :: r1)) (execAirInsts st target) := by
        intro target hrest st hne
        simp only [execAirInsts_cons, execAirInst] at hne ⊢
        cases hc : evalExpr st.env c1 with
        | ub => simp [hc] at hne
        | trap => exact absurd hc (evalExpr_ne_trap st.env c1)
        | ok vc =>
          by_cases h0 : vc == 0#64
          · simp only [hc, Outcome.bind_ok, h0, ↓reduceIte, Outcome.bind_ub] at hne
            exact absurd rfl hne
          · simp only [hc, Outcome.bind_ok, h0, Bool.false_eq_true, ↓reduceIte] at hne ⊢
            exact ih target hrest st hne
      cases l2 with
      | nil =>
        simp only [validateAirInsts] at h
        exact herase [] h
      | cons i2 r2 =>
        cases i2 with
        | assume c2 =>
          simp only [validateAirInsts, Bool.or_eq_true, Bool.and_eq_true] at h
          rcases h with ⟨hc, hrest⟩ | hskip
          · intro st
            refine refines_bind ?_ (fun st' => ih r2 hrest st')
            refine refines_bind (validateAirExpr_sound c1 c2 hc st.env) fun vc => ?_
            by_cases h0 : vc == 0#64 <;> simp [h0] <;> exact refines_refl _
          · exact herase (.assume c2 :: r2) hskip
        | assign _ _ | load64 _ _ | store64 _ _ | checkedBounds _ _ =>
          simp only [validateAirInsts] at h
          exact herase _ h
    | assign _ _ | load64 _ _ | store64 _ _ | checkedBounds _ _ =>
      cases l2 with
      | nil => simp [validateAirInsts] at h
      | cons i2 r2 =>
        simp only [validateAirInsts, Bool.and_eq_true] at h
        intro st
        exact refines_bind (validateAirInst_sound _ _ h.1 st) (fun st' => ih r2 h.2 st')

/--
**Master Soundness Theorem (`validateAirPass_sound`)**:
If `validateAirPass before after = true`, then `after` refines `before` for EVERY initial
SSA environment and byte-addressed memory state (`BlockRefines before after`).
-/
theorem validateAirPass_sound (before after : AirBlock)
    (h : validateAirPass before after = true) :
    BlockRefines before after := by
  simp only [validateAirPass, Bool.and_eq_true] at h
  intro st
  unfold execAirBlock
  refine refines_bind (validateAirInsts_sound before.insts after.insts h.1 st) fun st' => ?_
  cases ht1 : before.term <;> cases ht2 : after.term <;>
    simp only [ht1, ht2, validateAirTerm] at h <;>
    try exact absurd h.2 (by decide)
  · exact refines_bind (validateAirExpr_sound _ _ h.2 st'.env) (fun _ => refines_refl _)
  · exact refines_refl _
  · exact refines_refl _

/-- Validate a multi-pass optimization chain `[b0, b1, ..., bn]` connecting `before` to `after`. -/
def validateAirPassChain (before : AirBlock) : List AirBlock → AirBlock → Bool
  | [], after => validateAirPass before after
  | mid :: rest, after => validateAirPass before mid && validateAirPassChain mid rest after

/-- Soundness of multi-pass optimization chain validation. -/
theorem validateAirPassChain_sound (before : AirBlock) (mids : List AirBlock) (after : AirBlock)
    (h : validateAirPassChain before mids after = true) :
    BlockRefines before after := by
  induction mids generalizing before with
  | nil => exact validateAirPass_sound before after h
  | cons mid rest ih =>
    simp only [validateAirPassChain, Bool.and_eq_true] at h
    exact blockRefines_trans (validateAirPass_sound before mid h.1) (ih mid h.2)

/-! ### Part 2: Certified AIR → AArch64 Lowering Translation Validator -/

/-- Register allocation map assigning each AIR SSA `ValId` to an AArch64 GPR (`0..30`). -/
abbrev RegMap := ValId → BlazeAarch64.Reg

/-- State correspondence between AIR (`AirState`) and AArch64 (`AArch64.State`) on live SSA values. -/
def RegsAgree (rm : RegMap) (live : List ValId) (airSt : AirState) (armSt : AArch64.State) : Prop :=
  armSt.btiActive = false ∧
  armSt.trapped = none ∧
  armSt.mem = airSt.mem ∧
  ∀ v ∈ live, readGpr armSt (rm v) = airSt.env v

/-- Check that writing `rm dst` is legal (`≠ XZR`) and does not clobber any other live SSA value. -/
def noClobber (rm : RegMap) (dst : ValId) (live : List ValId) : Bool :=
  rm dst != XZR && live.all (fun v => v == dst || rm v != rm dst)

/-- Check that writing a temporary scratch register `tmp` is legal (`≠ XZR`) and preserves all `live` values. -/
def scratchSafe (rm : RegMap) (tmp : BlazeAarch64.Reg) (live : List ValId) : Bool :=
  tmp != XZR && live.all (fun v => rm v != tmp)

private theorem regsAgree_writeGpr (rm : RegMap) (live : List ValId) (dst : ValId) (val : BitVec 64)
    (airSt : AirState) (armSt : AArch64.State) (pc' : BitVec 64) (nzcv' : PState)
    (hagree : RegsAgree rm live airSt armSt)
    (hnc : noClobber rm dst live = true) :
    RegsAgree rm (dst :: live) (airSt.set dst val)
      { writeGpr armSt (rm dst) val with pc := pc', nzcv := nzcv' } := by
  rcases hagree with ⟨hbti, htrap, hmem, hlive⟩
  simp only [noClobber, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq] at hnc
  rcases hnc with ⟨hneq_xzr, hall⟩
  have hwg_fields :
      (writeGpr armSt (rm dst) val).btiActive = false ∧
      (writeGpr armSt (rm dst) val).trapped = none ∧
      (writeGpr armSt (rm dst) val).mem = airSt.mem := by
    unfold writeGpr
    simp [beq_false_of_ne hneq_xzr, hbti, htrap, hmem]
  refine ⟨hwg_fields.1, hwg_fields.2.1, hwg_fields.2.2, ?_⟩
  intro v hv
  have hread_eq :
      readGpr { writeGpr armSt (rm dst) val with pc := pc', nzcv := nzcv' } (rm v) =
      readGpr (writeGpr armSt (rm dst) val) (rm v) := rfl
  rw [hread_eq]
  cases hv with
  | head =>
    rw [readGpr_writeGpr_same armSt (rm dst) val hneq_xzr, AirState.set_same]
  | tail _ hv' =>
    rcases hall v hv' with rfl | hne_reg
    · rw [readGpr_writeGpr_same armSt (rm v) val hneq_xzr, AirState.set_same]
    · have hne_val : v ≠ dst := fun heq => hne_reg (congrArg rm heq)
      rw [readGpr_writeGpr_other armSt (rm dst) (rm v) val hne_reg,
          hlive v hv', AirState.set_other airSt dst v val hne_val]

private theorem regsAgree_writeScratch (rm : RegMap) (live : List ValId)
    (tmp : BlazeAarch64.Reg) (val : BitVec 64)
    (airSt : AirState) (armSt : AArch64.State) (pc' : BitVec 64)
    (hagree : RegsAgree rm live airSt armSt)
    (hsafe : scratchSafe rm tmp live = true) :
    RegsAgree rm live airSt { writeGpr armSt tmp val with pc := pc' } ∧
    readGpr { writeGpr armSt tmp val with pc := pc' } tmp = val := by
  rcases hagree with ⟨hbti, htrap, hmem, hlive⟩
  simp only [scratchSafe, Bool.and_eq_true, bne_iff_ne, List.all_eq_true] at hsafe
  rcases hsafe with ⟨htmp_nz, hall⟩
  have hwg_fields :
      (writeGpr armSt tmp val).btiActive = false ∧
      (writeGpr armSt tmp val).trapped = none ∧
      (writeGpr armSt tmp val).mem = airSt.mem := by
    unfold writeGpr
    simp [beq_false_of_ne htmp_nz, hbti, htrap, hmem]
  refine ⟨⟨hwg_fields.1, hwg_fields.2.1, hwg_fields.2.2, ?_⟩, ?_⟩
  · intro v hv
    have hne : rm v ≠ tmp := hall v hv
    change readGpr (writeGpr armSt tmp val) (rm v) = airSt.env v
    rw [readGpr_writeGpr_other armSt tmp (rm v) val hne, hlive v hv]
  · change readGpr (writeGpr armSt tmp val) tmp = val
    exact readGpr_writeGpr_same armSt tmp val htmp_nz

private theorem writeGpr_nzcv (s : AArch64.State) (r : BlazeAarch64.Reg) (v : BitVec 64) :
    (writeGpr s r v).nzcv = s.nzcv := by
  unfold writeGpr; split <;> rfl

private theorem regsAgree_writeGpr_pc (rm : RegMap) (live : List ValId) (dst : ValId) (val : BitVec 64)
    (airSt : AirState) (armSt : AArch64.State) (pc' : BitVec 64)
    (hagree : RegsAgree rm live airSt armSt)
    (hnc : noClobber rm dst live = true) :
    RegsAgree rm (dst :: live) (airSt.set dst val)
      { writeGpr armSt (rm dst) val with pc := pc' } := by
  have h := regsAgree_writeGpr rm live dst val airSt armSt pc' (writeGpr armSt (rm dst) val).nzcv hagree hnc
  exact h

/--
Computable single-instruction AIR → AArch64 lowering matcher.
Consumes the prefix of `asm` that implements `inst`, verifying register liveness & non-clobbering,
and returns the updated `(live', asmRest)` on success.
-/
def matchInstLowering (rm : RegMap) (live : List ValId) (inst : AirInst)
    (asm : List AArch64.Inst) : Option (List ValId × List AArch64.Inst) :=
  match inst with
  | .assume _ => some (live, asm)
  | .load64 dst (.var base) =>
    match asm with
    | .ldrImm64 rt rn imm12 :: rest =>
      if live.contains base && noClobber rm dst live &&
         rt == rm dst && rn == rm base && rn != XZR && imm12 == 0#12
      then some (dst :: live, rest)
      else none
    | _ => none
  | .store64 (.var base) (.var val) =>
    match asm with
    | .strImm64 rt rn imm12 :: rest =>
      if live.contains base && live.contains val &&
         rt == rm val && rn == rm base && rn != XZR && imm12 == 0#12
      then some (live, rest)
      else none
    | _ => none
  | .assign dst rhs =>
    match rhs, asm with
    | .var x, .orrReg rd rn rm' :: rest =>
      if live.contains x && noClobber rm dst live &&
         rd == rm dst && rn == XZR && rm' == rm x
      then some (dst :: live, rest)
      else none
    | .const v, .movz rd imm16 hw :: rest =>
      if noClobber rm dst live && rd == rm dst && hw == 0#2 && imm16.zeroExtend 64 == v
      then some (dst :: live, rest)
      else none
    | .binop .add (.var x) (.var y), .addReg rd rn rm' :: rest =>
      if live.contains x && live.contains y && noClobber rm dst live &&
         rd == rm dst && rn == rm x && rm' == rm y
      then some (dst :: live, rest)
      else none
    | .binop .add (.var x) (.const c), .addImm rd rn imm12 lsl12 :: rest =>
      if live.contains x && noClobber rm dst live &&
         rd == rm dst && rn == rm x && rn != XZR && aluImm64 imm12 lsl12 == c
      then some (dst :: live, rest)
      else none
    | .binop .addNuw (.var x) (.var y), .addReg rd rn rm' :: rest =>
      if live.contains x && live.contains y && noClobber rm dst live &&
         rd == rm dst && rn == rm x && rm' == rm y
      then some (dst :: live, rest)
      else none
    | .binop .sub (.var x) (.var y), .subReg rd rn rm' :: rest =>
      if live.contains x && live.contains y && noClobber rm dst live &&
         rd == rm dst && rn == rm x && rm' == rm y
      then some (dst :: live, rest)
      else none
    | .binop .sub (.var x) (.const c), .subImm rd rn imm12 lsl12 :: rest =>
      if live.contains x && noClobber rm dst live &&
         rd == rm dst && rn == rm x && rn != XZR && aluImm64 imm12 lsl12 == c
      then some (dst :: live, rest)
      else none
    | .binop .mul (.var x) (.var y), .madd rd rn rm' ra :: rest =>
      if live.contains x && live.contains y && noClobber rm dst live &&
         rd == rm dst && rn == rm x && rm' == rm y && ra == XZR
      then some (dst :: live, rest)
      else none
    | .binop .and (.var x) (.var y), .andReg rd rn rm' :: rest =>
      if live.contains x && live.contains y && noClobber rm dst live &&
         rd == rm dst && rn == rm x && rm' == rm y
      then some (dst :: live, rest)
      else none
    | .binop .or (.var x) (.var y), .orrReg rd rn rm' :: rest =>
      if live.contains x && live.contains y && noClobber rm dst live &&
         rd == rm dst && rn == rm x && rm' == rm y
      then some (dst :: live, rest)
      else none
    | .binop .xor (.var x) (.var y), .eorReg rd rn rm' :: rest =>
      if live.contains x && live.contains y && noClobber rm dst live &&
         rd == rm dst && rn == rm x && rm' == rm y
      then some (dst :: live, rest)
      else none
    | .binop .shl (.var x) (.var y), .lslv rd rn rm' :: rest =>
      if live.contains x && live.contains y && noClobber rm dst live &&
         rd == rm dst && rn == rm x && rm' == rm y
      then some (dst :: live, rest)
      else none
    | .binop .shl (.var x) (.const c), .movz tmp imm16 hw :: .lslv rd rn rm' :: rest =>
      if live.contains x && scratchSafe rm tmp live && noClobber rm dst live &&
         hw == 0#2 && imm16.zeroExtend 64 == c &&
         rd == rm dst && rn == rm x && rm' == tmp
      then some (dst :: live, rest)
      else none
    | .binop .lshr (.var x) (.var y), .lsrv rd rn rm' :: rest =>
      if live.contains x && live.contains y && noClobber rm dst live &&
         rd == rm dst && rn == rm x && rm' == rm y
      then some (dst :: live, rest)
      else none
    | .binop .lshr (.var x) (.const c), .movz tmp imm16 hw :: .lsrv rd rn rm' :: rest =>
      if live.contains x && scratchSafe rm tmp live && noClobber rm dst live &&
         hw == 0#2 && imm16.zeroExtend 64 == c &&
         rd == rm dst && rn == rm x && rm' == tmp
      then some (dst :: live, rest)
      else none
    | .binop .ashr (.var x) (.var y), .asrv rd rn rm' :: rest =>
      if live.contains x && live.contains y && noClobber rm dst live &&
         rd == rm dst && rn == rm x && rm' == rm y
      then some (dst :: live, rest)
      else none
    | .binop .udiv (.var x) (.var y), .udiv rd rn rm' :: rest =>
      if live.contains x && live.contains y && noClobber rm dst live &&
         rd == rm dst && rn == rm x && rm' == rm y
      then some (dst :: live, rest)
      else none
    | .select (.cmp c (.var a) (.var b)) (.var t) (.var f),
      .subsReg rcmp ra rb :: .csel rd rt rf cond :: rest =>
      if live.contains a && live.contains b && live.contains t && live.contains f &&
         noClobber rm dst live &&
         rcmp == XZR && ra == rm a && rb == rm b &&
         rd == rm dst && rt == rm t && rf == rm f && cond == intCondToArm c
      then some (dst :: live, rest)
      else none
    | _, _ => none
  | _ => none

/-- Match a full list of AIR instructions against an AArch64 instruction list. -/
def matchInstsLowering (rm : RegMap) :
    List ValId → List AirInst → List AArch64.Inst → Option (List ValId)
  | live, [], [] => some live
  | live, inst :: rest, asm =>
    match matchInstLowering rm live inst asm with
    | none => none
    | some (live', asm') => matchInstsLowering rm live' rest asm'
  | _, [], _ :: _ => none

/--
**Computable AIR → AArch64 Lowering Translation Validator (`validateLowering`)**.
Returns `true` iff `asm` is a formally certified AArch64 lowering of `air` under register map
`rm`, returning in `retReg`, starting from live inputs `liveIn`.
-/
def validateLowering (air : AirBlock) (asm : List AArch64.Inst) (rm : RegMap)
    (retReg : BlazeAarch64.Reg) (liveIn : List ValId) : Bool :=
  match matchInstsLowering rm liveIn air.insts asm with
  | none => false
  | some liveOut =>
    match air.term with
    | .ret (.var r) => liveOut.contains r && rm r == retReg
    | _ => false

/--
**Lowering Refinement Specification (`LoweringRefines`)**:
Whenever `air` terminates cleanly with `.ok (retVal, airMem')` from an initial `airSt`
agreeing with `armSt` on `liveIn`, stepping `armSt` through `asm` via `AArch64.stepSeq`
succeeds and leaves `retVal` in `retReg` and exact `airMem'` in memory.
-/
def LoweringRefines (air : AirBlock) (asm : List AArch64.Inst) (rm : RegMap)
    (retReg : BlazeAarch64.Reg) (liveIn : List ValId) : Prop :=
  ∀ (airSt : AirState) (armSt : AArch64.State),
    RegsAgree rm liveIn airSt armSt →
    ∀ (retVal : BitVec 64) (airMem' : ByteMem),
      execAirBlock air airSt = .ok (retVal, airMem') →
      ∃ armSt', AArch64.stepSeq armSt asm = some armSt' ∧
        readGpr armSt' retReg = retVal ∧
        armSt'.mem = airMem' ∧
        armSt'.btiActive = false ∧
        armSt'.trapped = none

private theorem mem_of_contains {α : Type} [DecidableEq α] {xs : List α} {x : α}
    (h : xs.contains x = true) : x ∈ xs :=
  List.contains_iff_mem.mp h

private theorem matchInstLowering_sound
    (rm : RegMap) (live live' : List ValId) (inst : AirInst) (asm asm' : List AArch64.Inst)
    (hm : matchInstLowering rm live inst asm = some (live', asm')) :
    ∃ consumed, asm = consumed ++ asm' ∧
      ∀ (airSt airSt' : AirState) (armSt : AArch64.State),
        RegsAgree rm live airSt armSt →
        execAirInst airSt inst = .ok airSt' →
        ∃ armSt', AArch64.stepSeq armSt consumed = some armSt' ∧
          RegsAgree rm live' airSt' armSt' := by
  cases inst with
  | checkedBounds _ _ => simp [matchInstLowering] at hm
  | assume cond =>
    simp only [matchInstLowering, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    refine ⟨[], rfl, ?_⟩
    intro airSt airSt' armSt hagree hexec
    simp only [execAirInst] at hexec
    cases hc : evalExpr airSt.env cond with
    | ub => simp [hc] at hexec
    | trap => simp [hc] at hexec
    | ok vc =>
      simp only [hc, Outcome.bind_ok] at hexec
      split at hexec
      · cases hexec
      · cases hexec
        exact ⟨armSt, rfl, hagree⟩
  | load64 dst addr =>
    cases addr with
    | var base =>
      cases asm with
      | nil => simp [matchInstLowering] at hm
      | cons a rest =>
        cases a with
        | ldrImm64 rt rn imm12 =>
          simp only [matchInstLowering] at hm
          split at hm
          · rename_i hcond
            simp only [Option.some.injEq, Prod.mk.injEq] at hm
            rcases hm with ⟨rfl, rfl⟩
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
            rcases hcond with ⟨⟨⟨⟨⟨hbase, hnc⟩, hrt⟩, hrn⟩, hrn_nz⟩, himm⟩
            subst hrt; subst hrn; subst himm
            refine ⟨[.ldrImm64 (rm dst) (rm base) 0#12], rfl, ?_⟩
            intro airSt airSt' armSt hagree hexec
            simp only [execAirInst, evalExpr, Outcome.bind_ok, Outcome.ok.injEq] at hexec
            subst hexec
            have hb_val : readGpr armSt (rm base) = airSt.env base :=
              hagree.2.2.2 base (mem_of_contains hbase)
            have hstep := step_ldrImm64_zero armSt (rm dst) (rm base) hagree.1 hrn_nz
            rw [hb_val, hagree.2.2.1] at hstep
            refine ⟨_, by rw [stepSeq_cons, hstep]; rfl, ?_⟩
            exact regsAgree_writeGpr rm live dst (load64 airSt.mem (airSt.env base))
              airSt armSt (armSt.pc + 4#64) armSt.nzcv hagree hnc
          · cases hm
        | _ => simp [matchInstLowering] at hm
    | _ => simp [matchInstLowering] at hm
  | store64 addr val =>
    cases addr with
    | var base =>
      cases val with
      | var v =>
        cases asm with
        | nil => simp [matchInstLowering] at hm
        | cons a rest =>
          cases a with
          | strImm64 rt rn imm12 =>
            simp only [matchInstLowering] at hm
            split at hm
            · rename_i hcond
              simp only [Option.some.injEq, Prod.mk.injEq] at hm
              rcases hm with ⟨rfl, rfl⟩
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
              rcases hcond with ⟨⟨⟨⟨⟨hbase, hval⟩, hrt⟩, hrn⟩, hrn_nz⟩, himm⟩
              subst hrt; subst hrn; subst himm
              refine ⟨[.strImm64 (rm v) (rm base) 0#12], rfl, ?_⟩
              intro airSt airSt' armSt hagree hexec
              simp only [execAirInst, evalExpr, Outcome.bind_ok, Outcome.ok.injEq] at hexec
              subst hexec
              have hb_val : readGpr armSt (rm base) = airSt.env base :=
                hagree.2.2.2 base (mem_of_contains hbase)
              have hv_val : readGpr armSt (rm v) = airSt.env v :=
                hagree.2.2.2 v (mem_of_contains hval)
              have hstep := step_strImm64_zero armSt (rm v) (rm base) hagree.1 hrn_nz
              rw [hb_val, hv_val, hagree.2.2.1] at hstep
              refine ⟨_, by rw [stepSeq_cons, hstep]; rfl, ?_⟩
              exact ⟨hagree.1, hagree.2.1, rfl, hagree.2.2.2⟩
            · cases hm
          | _ => simp [matchInstLowering] at hm
      | _ => simp [matchInstLowering] at hm
    | _ => simp [matchInstLowering] at hm
  | assign dst rhs =>
    cases rhs with
    | var x =>
      cases asm with
      | nil => simp [matchInstLowering] at hm
      | cons a rest =>
        cases a with
        | orrReg rd rn rm' =>
          simp only [matchInstLowering] at hm
          split at hm
          · rename_i hcond
            simp only [Option.some.injEq, Prod.mk.injEq] at hm
            rcases hm with ⟨rfl, rfl⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            rcases hcond with ⟨⟨⟨⟨hx, hnc⟩, hrd⟩, hrn⟩, hrm'⟩
            subst hrd; subst hrn; subst hrm'
            refine ⟨[Inst.movReg (rm dst) (rm x)], rfl, ?_⟩
            intro airSt airSt' armSt hagree hexec
            simp only [execAirInst, evalExpr, Outcome.bind_ok, Outcome.ok.injEq] at hexec
            subst hexec
            have hstep := step_movReg armSt (rm dst) (rm x) hagree.1
            rw [hagree.2.2.2 x (mem_of_contains hx)] at hstep
            refine ⟨_, by rw [stepSeq_cons, hstep]; rfl, ?_⟩
            exact regsAgree_writeGpr rm live dst (airSt.env x)
              airSt armSt (armSt.pc + 4#64) armSt.nzcv hagree hnc
          · cases hm
        | _ => simp [matchInstLowering] at hm
    | const v =>
      cases asm with
      | nil => simp [matchInstLowering] at hm
      | cons a rest =>
        cases a with
        | movz rd imm16 hw =>
          simp only [matchInstLowering] at hm
          split at hm
          · rename_i hcond
            simp only [Option.some.injEq, Prod.mk.injEq] at hm
            rcases hm with ⟨rfl, rfl⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            rcases hcond with ⟨⟨⟨hnc, hrd⟩, hhw⟩, himm⟩
            subst hrd; subst hhw; subst himm
            refine ⟨[.movz (rm dst) imm16 0#2], rfl, ?_⟩
            intro airSt airSt' armSt hagree hexec
            simp only [execAirInst, evalExpr, Outcome.bind_ok, Outcome.ok.injEq] at hexec
            subst hexec
            have hstep := step_movz armSt (rm dst) imm16 0#2 hagree.1
            have hsh0 : imm16.zeroExtend 64 <<< ((0#2 : BitVec 2).toNat * 16) = imm16.zeroExtend 64 := by
              simp
            rw [hsh0] at hstep
            refine ⟨_, by rw [stepSeq_cons, hstep]; rfl, ?_⟩
            exact regsAgree_writeGpr rm live dst (imm16.zeroExtend 64)
              airSt armSt (armSt.pc + 4#64) armSt.nzcv hagree hnc
          · cases hm
        | _ => simp [matchInstLowering] at hm
    | unop _ _ | cmp _ _ _ | assume _ _ => simp [matchInstLowering] at hm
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
                | nil => simp [matchInstLowering] at hm
                | cons i1 rest1 =>
                  cases i1 with
                  | subsReg rcmp ra rb =>
                    cases rest1 with
                    | nil => simp [matchInstLowering] at hm
                    | cons i2 rest =>
                      cases i2 with
                      | csel rd rt rf condArm =>
                        simp only [matchInstLowering] at hm
                        split at hm
                        · rename_i hcond
                          simp only [Option.some.injEq, Prod.mk.injEq] at hm
                          rcases hm with ⟨rfl, rfl⟩
                          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                          rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, ht⟩, hf⟩, hnc⟩, hrcmp⟩, hra⟩, hrb⟩, hrd⟩, hrt⟩, hrf⟩, hcarm⟩
                          subst hrcmp; subst hra; subst hrb; subst hrd; subst hrt; subst hrf; subst hcarm
                          refine ⟨[Inst.cmpReg (rm a) (rm b), .csel (rm dst) (rm t) (rm f) (intCondToArm c)], rfl, ?_⟩
                          intro airSt airSt' armSt hagree hexec
                          simp only [execAirInst, evalExpr, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                          subst hexec
                          have hseq := stepSeq_cmp_csel armSt (rm dst) (rm a) (rm b) (rm t) (rm f) c hagree.1
                          rw [hagree.2.2.2 a (mem_of_contains ha),
                              hagree.2.2.2 b (mem_of_contains hb),
                              hagree.2.2.2 t (mem_of_contains ht),
                              hagree.2.2.2 f (mem_of_contains hf)] at hseq
                          have hite :
                              (if (if evalIntCond c (airSt.env a) (airSt.env b) then 1#64 else 0#64) != 0#64
                               then airSt.env t else airSt.env f) =
                              (if evalIntCond c (airSt.env a) (airSt.env b)
                               then airSt.env t else airSt.env f) := by
                            cases evalIntCond c (airSt.env a) (airSt.env b) <;> rfl
                          rw [hite]
                          refine ⟨_, hseq, ?_⟩
                          exact regsAgree_writeGpr rm live dst
                            (if evalIntCond c (airSt.env a) (airSt.env b) then airSt.env t else airSt.env f)
                            airSt armSt (armSt.pc + 4#64 + 4#64)
                            (addWithCarry (airSt.env a) (~~~airSt.env b) true).2 hagree hnc
                        · cases hm
                      | _ => simp [matchInstLowering] at hm
                  | _ => simp [matchInstLowering] at hm
              | _ => simp [matchInstLowering] at hm
            | _ => simp [matchInstLowering] at hm
          | _ => simp [matchInstLowering] at hm
        | _ => simp [matchInstLowering] at hm
      | _ => simp [matchInstLowering] at hm
    | binop op l r =>
      cases l with
      | var x =>
        cases op with
        | add =>
          cases r with
          | var y =>
            cases asm with
            | nil => simp [matchInstLowering] at hm
            | cons a rest =>
              cases a with
              | addReg rd rn rm' =>
                simp only [matchInstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd⟩, hrn⟩, hrm'⟩
                  subst hrd; subst hrn; subst hrm'
                  refine ⟨[.addReg (rm dst) (rm x) (rm y)], rfl, ?_⟩
                  intro airSt airSt' armSt hagree hexec
                  simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                  subst hexec
                  have hstep := step_addReg armSt (rm dst) (rm x) (rm y) hagree.1
                  rw [hagree.2.2.2 x (mem_of_contains hx), hagree.2.2.2 y (mem_of_contains hy)] at hstep
                  exact ⟨_, by rw [stepSeq_cons, hstep]; simp [stepSeq_nil],
                    regsAgree_writeGpr_pc rm live dst (airSt.env x + airSt.env y)
                      airSt armSt (armSt.pc + 4#64) hagree hnc⟩
                · cases hm
              | _ => simp [matchInstLowering] at hm
          | const c =>
            cases asm with
            | nil => simp [matchInstLowering] at hm
            | cons a rest =>
              cases a with
              | addImm rd rn imm12 lsl12 =>
                simp only [matchInstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
                  rcases hcond with ⟨⟨⟨⟨⟨hx, hnc⟩, hrd⟩, hrn⟩, hrn_nz⟩, himm⟩
                  subst hrd; subst hrn; subst himm
                  have hrd_nz : rm dst ≠ XZR := by
                    simp only [noClobber, Bool.and_eq_true, bne_iff_ne] at hnc; exact hnc.1
                  refine ⟨[.addImm (rm dst) (rm x) imm12 lsl12], rfl, ?_⟩
                  intro airSt airSt' armSt hagree hexec
                  simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                  subst hexec
                  have hstep := step_addImm armSt (rm dst) (rm x) imm12 lsl12 hagree.1 hrd_nz hrn_nz
                  rw [hagree.2.2.2 x (mem_of_contains hx)] at hstep
                  exact ⟨_, by rw [stepSeq_cons, hstep]; simp [stepSeq_nil],
                    regsAgree_writeGpr_pc rm live dst (airSt.env x + aluImm64 imm12 lsl12)
                      airSt armSt (armSt.pc + 4#64) hagree hnc⟩
                · cases hm
              | _ => simp [matchInstLowering] at hm
          | _ => simp [matchInstLowering] at hm
        | addNuw =>
          cases r with
          | var y =>
            cases asm with
            | nil => simp [matchInstLowering] at hm
            | cons a rest =>
              cases a with
              | addReg rd rn rm' =>
                simp only [matchInstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd⟩, hrn⟩, hrm'⟩
                  subst hrd; subst hrn; subst hrm'
                  refine ⟨[.addReg (rm dst) (rm x) (rm y)], rfl, ?_⟩
                  intro airSt airSt' armSt hagree hexec
                  simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok] at hexec
                  split at hexec
                  · simp only [Outcome.bind_ok, Outcome.ok.injEq] at hexec
                    subst hexec
                    have hstep := step_addReg armSt (rm dst) (rm x) (rm y) hagree.1
                    rw [hagree.2.2.2 x (mem_of_contains hx), hagree.2.2.2 y (mem_of_contains hy)] at hstep
                    exact ⟨_, by rw [stepSeq_cons, hstep]; simp [stepSeq_nil],
                      regsAgree_writeGpr_pc rm live dst (airSt.env x + airSt.env y)
                        airSt armSt (armSt.pc + 4#64) hagree hnc⟩
                  · cases hexec
                · cases hm
              | _ => simp [matchInstLowering] at hm
          | _ => simp [matchInstLowering] at hm
        | sub =>
          cases r with
          | var y =>
            cases asm with
            | nil => simp [matchInstLowering] at hm
            | cons a rest =>
              cases a with
              | subReg rd rn rm' =>
                simp only [matchInstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd⟩, hrn⟩, hrm'⟩
                  subst hrd; subst hrn; subst hrm'
                  refine ⟨[.subReg (rm dst) (rm x) (rm y)], rfl, ?_⟩
                  intro airSt airSt' armSt hagree hexec
                  simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                  subst hexec
                  have hstep := step_subReg armSt (rm dst) (rm x) (rm y) hagree.1
                  rw [hagree.2.2.2 x (mem_of_contains hx), hagree.2.2.2 y (mem_of_contains hy)] at hstep
                  exact ⟨_, by rw [stepSeq_cons, hstep]; simp [stepSeq_nil],
                    regsAgree_writeGpr_pc rm live dst (airSt.env x - airSt.env y)
                      airSt armSt (armSt.pc + 4#64) hagree hnc⟩
                · cases hm
              | _ => simp [matchInstLowering] at hm
          | const c =>
            cases asm with
            | nil => simp [matchInstLowering] at hm
            | cons a rest =>
              cases a with
              | subImm rd rn imm12 lsl12 =>
                simp only [matchInstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
                  rcases hcond with ⟨⟨⟨⟨⟨hx, hnc⟩, hrd⟩, hrn⟩, hrn_nz⟩, himm⟩
                  subst hrd; subst hrn; subst himm
                  have hrd_nz : rm dst ≠ XZR := by
                    simp only [noClobber, Bool.and_eq_true, bne_iff_ne] at hnc; exact hnc.1
                  refine ⟨[.subImm (rm dst) (rm x) imm12 lsl12], rfl, ?_⟩
                  intro airSt airSt' armSt hagree hexec
                  simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                  subst hexec
                  have hstep := step_subImm armSt (rm dst) (rm x) imm12 lsl12 hagree.1 hrd_nz hrn_nz
                  rw [hagree.2.2.2 x (mem_of_contains hx)] at hstep
                  exact ⟨_, by rw [stepSeq_cons, hstep]; simp [stepSeq_nil],
                    regsAgree_writeGpr_pc rm live dst (airSt.env x - aluImm64 imm12 lsl12)
                      airSt armSt (armSt.pc + 4#64) hagree hnc⟩
                · cases hm
              | _ => simp [matchInstLowering] at hm
          | _ => simp [matchInstLowering] at hm
        | mul =>
          cases r with
          | var y =>
            cases asm with
            | nil => simp [matchInstLowering] at hm
            | cons a rest =>
              cases a with
              | madd rd rn rm' ra =>
                simp only [matchInstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd⟩, hrn⟩, hrm'⟩, hra⟩
                  subst hrd; subst hrn; subst hrm'; subst hra
                  refine ⟨[Inst.mul (rm dst) (rm x) (rm y)], rfl, ?_⟩
                  intro airSt airSt' armSt hagree hexec
                  simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                  subst hexec
                  have hstep := step_mul armSt (rm dst) (rm x) (rm y) hagree.1
                  rw [hagree.2.2.2 x (mem_of_contains hx), hagree.2.2.2 y (mem_of_contains hy)] at hstep
                  exact ⟨_, by rw [stepSeq_cons, hstep]; simp [stepSeq_nil],
                    regsAgree_writeGpr_pc rm live dst (airSt.env x * airSt.env y)
                      airSt armSt (armSt.pc + 4#64) hagree hnc⟩
                · cases hm
              | _ => simp [matchInstLowering] at hm
          | _ => simp [matchInstLowering] at hm
        | and =>
          cases r with
          | var y =>
            cases asm with
            | nil => simp [matchInstLowering] at hm
            | cons a rest =>
              cases a with
              | andReg rd rn rm' =>
                simp only [matchInstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd⟩, hrn⟩, hrm'⟩
                  subst hrd; subst hrn; subst hrm'
                  refine ⟨[.andReg (rm dst) (rm x) (rm y)], rfl, ?_⟩
                  intro airSt airSt' armSt hagree hexec
                  simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                  subst hexec
                  have hstep := step_andReg armSt (rm dst) (rm x) (rm y) hagree.1
                  rw [hagree.2.2.2 x (mem_of_contains hx), hagree.2.2.2 y (mem_of_contains hy)] at hstep
                  exact ⟨_, by rw [stepSeq_cons, hstep]; simp [stepSeq_nil],
                    regsAgree_writeGpr_pc rm live dst (airSt.env x &&& airSt.env y)
                      airSt armSt (armSt.pc + 4#64) hagree hnc⟩
                · cases hm
              | _ => simp [matchInstLowering] at hm
          | _ => simp [matchInstLowering] at hm
        | or =>
          cases r with
          | var y =>
            cases asm with
            | nil => simp [matchInstLowering] at hm
            | cons a rest =>
              cases a with
              | orrReg rd rn rm' =>
                simp only [matchInstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd⟩, hrn⟩, hrm'⟩
                  subst hrd; subst hrn; subst hrm'
                  refine ⟨[.orrReg (rm dst) (rm x) (rm y)], rfl, ?_⟩
                  intro airSt airSt' armSt hagree hexec
                  simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                  subst hexec
                  have hstep := step_orrReg armSt (rm dst) (rm x) (rm y) hagree.1
                  rw [hagree.2.2.2 x (mem_of_contains hx), hagree.2.2.2 y (mem_of_contains hy)] at hstep
                  exact ⟨_, by rw [stepSeq_cons, hstep]; simp [stepSeq_nil],
                    regsAgree_writeGpr_pc rm live dst (airSt.env x ||| airSt.env y)
                      airSt armSt (armSt.pc + 4#64) hagree hnc⟩
                · cases hm
              | _ => simp [matchInstLowering] at hm
          | _ => simp [matchInstLowering] at hm
        | xor =>
          cases r with
          | var y =>
            cases asm with
            | nil => simp [matchInstLowering] at hm
            | cons a rest =>
              cases a with
              | eorReg rd rn rm' =>
                simp only [matchInstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd⟩, hrn⟩, hrm'⟩
                  subst hrd; subst hrn; subst hrm'
                  refine ⟨[.eorReg (rm dst) (rm x) (rm y)], rfl, ?_⟩
                  intro airSt airSt' armSt hagree hexec
                  simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                  subst hexec
                  have hstep := step_eorReg armSt (rm dst) (rm x) (rm y) hagree.1
                  rw [hagree.2.2.2 x (mem_of_contains hx), hagree.2.2.2 y (mem_of_contains hy)] at hstep
                  exact ⟨_, by rw [stepSeq_cons, hstep]; simp [stepSeq_nil],
                    regsAgree_writeGpr_pc rm live dst (airSt.env x ^^^ airSt.env y)
                      airSt armSt (armSt.pc + 4#64) hagree hnc⟩
                · cases hm
              | _ => simp [matchInstLowering] at hm
          | _ => simp [matchInstLowering] at hm
        | shl =>
          cases r with
          | var y =>
            cases asm with
            | nil => simp [matchInstLowering] at hm
            | cons a rest =>
              cases a with
              | lslv rd rn rm' =>
                simp only [matchInstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd⟩, hrn⟩, hrm'⟩
                  subst hrd; subst hrn; subst hrm'
                  refine ⟨[.lslv (rm dst) (rm x) (rm y)], rfl, ?_⟩
                  intro airSt airSt' armSt hagree hexec
                  simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                  subst hexec
                  have hstep := step_lslv armSt (rm dst) (rm x) (rm y) hagree.1
                  rw [hagree.2.2.2 x (mem_of_contains hx), hagree.2.2.2 y (mem_of_contains hy)] at hstep
                  exact ⟨_, by rw [stepSeq_cons, hstep]; simp [stepSeq_nil],
                    regsAgree_writeGpr_pc rm live dst (airSt.env x <<< ((airSt.env y).toNat % 64))
                      airSt armSt (armSt.pc + 4#64) hagree hnc⟩
                · cases hm
              | _ => simp [matchInstLowering] at hm
          | const c =>
            cases asm with
            | nil => simp [matchInstLowering] at hm
            | cons a rest1 =>
              cases a with
              | movz tmp imm16 hw =>
                cases rest1 with
                | nil => simp [matchInstLowering] at hm
                | cons b rest =>
                  cases b with
                  | lslv rd rn rm' =>
                    simp only [matchInstLowering] at hm
                    split at hm
                    · rename_i hcond
                      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hx, hsafe⟩, hnc⟩, hhw⟩, himm⟩, hrd⟩, hrn⟩, hrm'⟩
                      subst hhw; subst himm; subst hrd; subst hrn; rw [hrm']
                      refine ⟨[.movz tmp imm16 0#2, .lslv (rm dst) (rm x) tmp], rfl, ?_⟩
                      intro airSt airSt' armSt hagree hexec
                      simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                      subst hexec
                      have hstep1 := step_movz armSt tmp imm16 0#2 hagree.1
                      have hsh0 : imm16.zeroExtend 64 <<< ((0#2 : BitVec 2).toNat * 16) = imm16.zeroExtend 64 := by simp
                      rw [hsh0] at hstep1
                      let armMid : AArch64.State := { writeGpr armSt tmp (imm16.zeroExtend 64) with pc := armSt.pc + 4#64 }
                      rcases regsAgree_writeScratch rm live tmp (imm16.zeroExtend 64) airSt armSt (armSt.pc + 4#64) hagree hsafe
                        with ⟨hagreeMid, htmpVal⟩
                      have hstep2 := step_lslv armMid (rm dst) (rm x) tmp hagreeMid.1
                      rw [hagreeMid.2.2.2 x (mem_of_contains hx), htmpVal] at hstep2
                      refine ⟨_, by rw [stepSeq_cons, hstep1, Option.bind_some, stepSeq_cons, hstep2]; rfl, ?_⟩
                      exact regsAgree_writeGpr_pc rm live dst
                        (airSt.env x <<< ((imm16.zeroExtend 64).toNat % 64))
                        airSt armMid (armMid.pc + 4#64) hagreeMid hnc
                    · cases hm
                  | _ => simp [matchInstLowering] at hm
              | _ => simp [matchInstLowering] at hm
          | _ => simp [matchInstLowering] at hm
        | lshr =>
          cases r with
          | var y =>
            cases asm with
            | nil => simp [matchInstLowering] at hm
            | cons a rest =>
              cases a with
              | lsrv rd rn rm' =>
                simp only [matchInstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd⟩, hrn⟩, hrm'⟩
                  subst hrd; subst hrn; subst hrm'
                  refine ⟨[.lsrv (rm dst) (rm x) (rm y)], rfl, ?_⟩
                  intro airSt airSt' armSt hagree hexec
                  simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                  subst hexec
                  have hstep := step_lsrv armSt (rm dst) (rm x) (rm y) hagree.1
                  rw [hagree.2.2.2 x (mem_of_contains hx), hagree.2.2.2 y (mem_of_contains hy)] at hstep
                  exact ⟨_, by rw [stepSeq_cons, hstep]; simp [stepSeq_nil],
                    regsAgree_writeGpr_pc rm live dst (airSt.env x >>> ((airSt.env y).toNat % 64))
                      airSt armSt (armSt.pc + 4#64) hagree hnc⟩
                · cases hm
              | _ => simp [matchInstLowering] at hm
          | const c =>
            cases asm with
            | nil => simp [matchInstLowering] at hm
            | cons a rest1 =>
              cases a with
              | movz tmp imm16 hw =>
                cases rest1 with
                | nil => simp [matchInstLowering] at hm
                | cons b rest =>
                  cases b with
                  | lsrv rd rn rm' =>
                    simp only [matchInstLowering] at hm
                    split at hm
                    · rename_i hcond
                      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hx, hsafe⟩, hnc⟩, hhw⟩, himm⟩, hrd⟩, hrn⟩, hrm'⟩
                      subst hhw; subst himm; subst hrd; subst hrn; rw [hrm']
                      refine ⟨[.movz tmp imm16 0#2, .lsrv (rm dst) (rm x) tmp], rfl, ?_⟩
                      intro airSt airSt' armSt hagree hexec
                      simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                      subst hexec
                      have hstep1 := step_movz armSt tmp imm16 0#2 hagree.1
                      have hsh0 : imm16.zeroExtend 64 <<< ((0#2 : BitVec 2).toNat * 16) = imm16.zeroExtend 64 := by simp
                      rw [hsh0] at hstep1
                      let armMid : AArch64.State := { writeGpr armSt tmp (imm16.zeroExtend 64) with pc := armSt.pc + 4#64 }
                      rcases regsAgree_writeScratch rm live tmp (imm16.zeroExtend 64) airSt armSt (armSt.pc + 4#64) hagree hsafe
                        with ⟨hagreeMid, htmpVal⟩
                      have hstep2 := step_lsrv armMid (rm dst) (rm x) tmp hagreeMid.1
                      rw [hagreeMid.2.2.2 x (mem_of_contains hx), htmpVal] at hstep2
                      refine ⟨_, by rw [stepSeq_cons, hstep1, Option.bind_some, stepSeq_cons, hstep2]; rfl, ?_⟩
                      exact regsAgree_writeGpr_pc rm live dst
                        (airSt.env x >>> ((imm16.zeroExtend 64).toNat % 64))
                        airSt armMid (armMid.pc + 4#64) hagreeMid hnc
                    · cases hm
                  | _ => simp [matchInstLowering] at hm
              | _ => simp [matchInstLowering] at hm
          | _ => simp [matchInstLowering] at hm
        | ashr =>
          cases r with
          | var y =>
            cases asm with
            | nil => simp [matchInstLowering] at hm
            | cons a rest =>
              cases a with
              | asrv rd rn rm' =>
                simp only [matchInstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd⟩, hrn⟩, hrm'⟩
                  subst hrd; subst hrn; subst hrm'
                  refine ⟨[.asrv (rm dst) (rm x) (rm y)], rfl, ?_⟩
                  intro airSt airSt' armSt hagree hexec
                  simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                  subst hexec
                  have hstep := step_asrv armSt (rm dst) (rm x) (rm y) hagree.1
                  rw [hagree.2.2.2 x (mem_of_contains hx), hagree.2.2.2 y (mem_of_contains hy)] at hstep
                  exact ⟨_, by rw [stepSeq_cons, hstep]; simp [stepSeq_nil],
                    regsAgree_writeGpr_pc rm live dst
                      (BitVec.sshiftRight (airSt.env x) ((airSt.env y).toNat % 64))
                      airSt armSt (armSt.pc + 4#64) hagree hnc⟩
                · cases hm
              | _ => simp [matchInstLowering] at hm
          | _ => simp [matchInstLowering] at hm
        | udiv =>
          cases r with
          | var y =>
            cases asm with
            | nil => simp [matchInstLowering] at hm
            | cons a rest =>
              cases a with
              | udiv rd rn rm' =>
                simp only [matchInstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hrd⟩, hrn⟩, hrm'⟩
                  subst hrd; subst hrn; subst hrm'
                  refine ⟨[.udiv (rm dst) (rm x) (rm y)], rfl, ?_⟩
                  intro airSt airSt' armSt hagree hexec
                  simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok] at hexec
                  split at hexec
                  · cases hexec
                  · rename_i hnz
                    simp only [Outcome.bind_ok, Outcome.ok.injEq] at hexec
                    subst hexec
                    have hstep := step_udiv armSt (rm dst) (rm x) (rm y) hagree.1
                    rw [hagree.2.2.2 x (mem_of_contains hx), hagree.2.2.2 y (mem_of_contains hy)] at hstep
                    simp only [armUdiv64, hnz] at hstep
                    exact ⟨_, by rw [stepSeq_cons, hstep]; simp [stepSeq_nil],
                      regsAgree_writeGpr_pc rm live dst (airSt.env x / airSt.env y)
                        airSt armSt (armSt.pc + 4#64) hagree hnc⟩
                · cases hm
              | _ => simp [matchInstLowering] at hm
          | _ => simp [matchInstLowering] at hm
        | urem | subNuw => simp [matchInstLowering] at hm
      | _ => simp [matchInstLowering] at hm

private theorem matchInstsLowering_sound
    (rm : RegMap) (live liveOut : List ValId) (insts : List AirInst) (asm : List AArch64.Inst)
    (hm : matchInstsLowering rm live insts asm = some liveOut) :
    ∀ (airSt airSt' : AirState) (armSt : AArch64.State),
      RegsAgree rm live airSt armSt →
      execAirInsts airSt insts = .ok airSt' →
      ∃ armSt', AArch64.stepSeq armSt asm = some armSt' ∧
        RegsAgree rm liveOut airSt' armSt' := by
  induction insts generalizing live asm with
  | nil =>
    cases asm with
    | nil =>
      simp only [matchInstsLowering, Option.some.injEq] at hm
      subst hm
      intro airSt airSt' armSt hagree hexec
      simp only [execAirInsts_nil, Outcome.ok.injEq] at hexec
      subst hexec
      exact ⟨armSt, rfl, hagree⟩
    | cons _ _ => simp [matchInstsLowering] at hm
  | cons inst rest ih =>
    simp only [matchInstsLowering] at hm
    cases h1 : matchInstLowering rm live inst asm with
    | none => simp [h1] at hm
    | some p =>
      rcases p with ⟨liveMid, asmRest⟩
      simp only [h1] at hm
      rcases matchInstLowering_sound rm live liveMid inst asm asmRest h1 with
        ⟨consumed, hasm, hstep1⟩
      intro airSt airSt' armSt hagree hexec
      simp only [execAirInsts_cons] at hexec
      cases hi : execAirInst airSt inst with
      | ub => simp [hi] at hexec
      | trap => simp [hi] at hexec
      | ok airMid =>
        simp only [hi, Outcome.bind_ok] at hexec
        rcases hstep1 airSt airMid armSt hagree hi with ⟨armMid, hseq1, hagreeMid⟩
        rcases ih liveMid asmRest hm airMid airSt' armMid hagreeMid hexec with
          ⟨armEnd, hseq2, hagreeEnd⟩
        refine ⟨armEnd, ?_, hagreeEnd⟩
        rw [hasm, stepSeq_append, hseq1]
        exact hseq2

/--
**Master Lowering Soundness Theorem (`validateLowering_sound`)**:
If the executable validator `validateLowering air asm rm retReg liveIn = true`, then
executing `asm` via `AArch64.stepSeq` refines `air` for EVERY initial state agreeing on `liveIn`.
-/
theorem validateLowering_sound
    (air : AirBlock) (asm : List AArch64.Inst) (rm : RegMap)
    (retReg : BlazeAarch64.Reg) (liveIn : List ValId)
    (hval : validateLowering air asm rm retReg liveIn = true) :
    LoweringRefines air asm rm retReg liveIn := by
  unfold validateLowering at hval
  cases hm : matchInstsLowering rm liveIn air.insts asm with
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
        intro airSt armSt hagree retVal airMem' hblk
        simp only [execAirBlock, hterm] at hblk
        cases hinsts : execAirInsts airSt air.insts with
        | ub => simp [hinsts] at hblk
        | trap => simp [hinsts] at hblk
        | ok airEnd =>
          simp only [hinsts, Outcome.bind_ok, evalExpr, Outcome.ok.injEq, Prod.mk.injEq] at hblk
          rcases hblk with ⟨rfl, rfl⟩
          rcases matchInstsLowering_sound rm liveIn liveOut air.insts asm hm
            airSt airEnd armSt hagree hinsts with ⟨armEnd, hseq, hagreeEnd⟩
          refine ⟨armEnd, hseq, ?_, hagreeEnd.2.2.1, hagreeEnd.1, hagreeEnd.2.1⟩
          rw [← hrm_ret]
          exact hagreeEnd.2.2.2 r (mem_of_contains hr_live)
      | _ => simp [hterm] at hval

/--
**End-to-End Pass + Lowering Composition (`validatePassAndLowering_sound`)**:
Composing a certified AIR → AIR optimization pass with a certified AIR → AArch64 lowering proves
that the emitted AArch64 instruction sequence refines the ORIGINAL unoptimized AIR block!
-/
theorem validatePassAndLowering_sound
    (before after : AirBlock) (asm : List AArch64.Inst) (rm : RegMap)
    (retReg : BlazeAarch64.Reg) (liveIn : List ValId)
    (hpass : validateAirPass before after = true)
    (hlow : validateLowering after asm rm retReg liveIn = true) :
    LoweringRefines before asm rm retReg liveIn := by
  have href := validateAirPass_sound before after hpass
  have hlo := validateLowering_sound after asm rm retReg liveIn hlow
  intro airSt armSt hagree retVal airMem' hblk
  have hafter : execAirBlock after airSt = .ok (retVal, airMem') := by
    have hne : execAirBlock before airSt ≠ .ub := by rw [hblk]; intro h; cases h
    rw [href airSt hne, hblk]
  exact hlo airSt armSt hagree retVal airMem' hafter

/-- Multi-stage AIR optimization chain + AArch64 lowering end-to-end soundness. -/
theorem validatePassChainAndLowering_sound
    (before : AirBlock) (mids : List AirBlock) (after : AirBlock)
    (asm : List AArch64.Inst) (rm : RegMap)
    (retReg : BlazeAarch64.Reg) (liveIn : List ValId)
    (hchain : validateAirPassChain before mids after = true)
    (hlow : validateLowering after asm rm retReg liveIn = true) :
    LoweringRefines before asm rm retReg liveIn := by
  have href := validateAirPassChain_sound before mids after hchain
  have hlo := validateLowering_sound after asm rm retReg liveIn hlow
  intro airSt armSt hagree retVal airMem' hblk
  have hafter : execAirBlock after airSt = .ok (retVal, airMem') := by
    have hne : execAirBlock before airSt ≠ .ub := by rw [hblk]; intro h; cases h
    rw [href airSt hne, hblk]
  exact hlo airSt armSt hagree retVal airMem' hafter

/--
**Raw 32-Bit Machine-Code End-to-End Lowering Theorem (`validateLowering_raw_words_sound`)**:
Bridges `validateLowering` all the way down to raw encoded 32-bit AArch64 machine words
(`asm.map AArch64.encode`) executed via `BlazeAarch64.stepsArch`!
-/
theorem validateLowering_raw_words_sound
    (air : AirBlock) (asm : List AArch64.Inst) (rm : RegMap)
    (retReg : BlazeAarch64.Reg) (liveIn : List ValId)
    (hsl : asm.all AArch64.isStraightLine = true)
    (hval : validateLowering air asm rm retReg liveIn = true) :
    ∀ (airSt : AirState) (armSt : AArch64.State),
      RegsAgree rm liveIn airSt armSt →
      CodeMatches armSt.code armSt.pc (asm.map AArch64.encode) →
      ∀ (retVal : BitVec 64) (airMem' : ByteMem),
        execAirBlock air airSt = .ok (retVal, airMem') →
        ∃ armSt', stepsArch asm.length armSt = some armSt' ∧
          readGpr armSt' retReg = retVal ∧
          armSt'.mem = airMem' := by
  have hlo := validateLowering_sound air asm rm retReg liveIn hval
  have hsl' : ∀ i ∈ asm, AArch64.isStraightLine i = true := List.all_eq_true.mp hsl
  intro airSt armSt hagree hcode retVal airMem' hblk
  rcases hlo airSt armSt hagree retVal airMem' hblk with ⟨armSt', hseq, hret, hmem, _, _⟩
  refine ⟨armSt', ?_, hret, hmem⟩
  rw [stepSeq_matches_stepsArch asm armSt hsl' hagree.2.1 hagree.1 hcode]
  exact hseq

/-! ### Part 3: Concrete Machine-Checked End-to-End Proofs (by `decide`!) -/

/--
Example 1 (Unoptimized AIR block):
- `v2 := (v0 * 8) + 0`       (strength-reducible multiply + redundant `+ 0`)
- `v3 := add_nuw v2 v1`      (overflow-checked add)
- `v4 := v3 - v0`
- `v5 := select (v4 <u v1) v3 v4`
- `ret v5`
-/
def exampleAirBefore : AirBlock :=
  { insts :=
      [ .assign 2 (.binop .add (.binop .mul (.var 0) (.const 8#64)) (.const 0#64))
      , .assign 3 (.binop .addNuw (.var 2) (.var 1))
      , .assign 4 (.binop .sub (.var 3) (.var 0))
      , .assign 5 (.select (.cmp .ult (.var 4) (.var 1)) (.var 3) (.var 4)) ]
  , term := .ret (.var 5) }

/-- Intermediate AIR block after Pass 1 (`add_zero` + `add_nuw_drop_flag`). -/
def exampleAirMid : AirBlock :=
  { insts :=
      [ .assign 2 (.binop .mul (.var 0) (.const 8#64))
      , .assign 3 (.binop .add (.var 2) (.var 1))
      , .assign 4 (.binop .sub (.var 3) (.var 0))
      , .assign 5 (.select (.cmp .ult (.var 4) (.var 1)) (.var 3) (.var 4)) ]
  , term := .ret (.var 5) }

/-- Optimized AIR block after Pass 2 (`mul_pow2_to_shl`: `v0 * 8 => v0 << 3`). -/
def exampleAirAfter : AirBlock :=
  { insts :=
      [ .assign 2 (.binop .shl (.var 0) (.const 3#64))
      , .assign 3 (.binop .add (.var 2) (.var 1))
      , .assign 4 (.binop .sub (.var 3) (.var 0))
      , .assign 5 (.select (.cmp .ult (.var 4) (.var 1)) (.var 3) (.var 4)) ]
  , term := .ret (.var 5) }

/-- Concrete register allocation map (`v0→x0, v1→x1, v2→x2, v3→x3, v4→x4, v5→x5`). -/
def exampleRegMap : RegMap
  | 0 => 0#5
  | 1 => 1#5
  | 2 => 2#5
  | 3 => 3#5
  | 4 => 4#5
  | 5 => 5#5
  | _ => 10#5

/-- Concrete 6-instruction AArch64 lowering (`MOVZ`, `LSLV`, `ADD`, `SUB`, `CMP`, `CSEL`). -/
def exampleAsm : List AArch64.Inst :=
  [ .movz 9#5 3#16 0#2
  , .lslv 2#5 0#5 9#5
  , .addReg 3#5 2#5 1#5
  , .subReg 4#5 3#5 0#5
  , Inst.cmpReg 4#5 1#5
  , .csel 5#5 3#5 4#5 .lo ]

/-- **End-to-End Machine-Checked Theorem**: `exampleAsm` refines unoptimized `exampleAirBefore`! -/
theorem example_e2e_opt_and_lowering_verified :
    LoweringRefines exampleAirBefore exampleAsm exampleRegMap 5#5 [0, 1] :=
  validatePassChainAndLowering_sound exampleAirBefore [exampleAirMid] exampleAirAfter
    exampleAsm exampleRegMap 5#5 [0, 1]
    (by decide) (by decide)

/--
**End-to-End Raw 32-Bit Machine-Word Theorem**:
Executing the 6 raw encoded 32-bit AArch64 words `exampleAsm.map AArch64.encode` via
`BlazeAarch64.stepsArch 6` refines the optimized AIR block `exampleAirAfter` (and therefore
`exampleAirBefore`) for ALL `2^128` pairs of 64-bit inputs `(x0, x1)`!
-/
theorem example_e2e_raw_aarch64_words_verified :
    ∀ (airSt : AirState) (armSt : AArch64.State),
      RegsAgree exampleRegMap [0, 1] airSt armSt →
      CodeMatches armSt.code armSt.pc (exampleAsm.map AArch64.encode) →
      ∀ (retVal : BitVec 64) (airMem' : ByteMem),
        execAirBlock exampleAirBefore airSt = .ok (retVal, airMem') →
        ∃ armSt', stepsArch 6 armSt = some armSt' ∧
          readGpr armSt' 5#5 = retVal ∧
          armSt'.mem = airMem' := by
  have href := validateAirPassChain_sound exampleAirBefore [exampleAirMid] exampleAirAfter (by decide)
  have hraw := validateLowering_raw_words_sound exampleAirAfter exampleAsm exampleRegMap 5#5 [0, 1]
    (by decide) (by decide)
  intro airSt armSt hagree hcode retVal airMem' hblk
  have hafter : execAirBlock exampleAirAfter airSt = .ok (retVal, airMem') := by
    have hne : execAirBlock exampleAirBefore airSt ≠ .ub := by rw [hblk]; intro h; cases h
    rw [href airSt hne, hblk]
  exact hraw airSt armSt hagree hcode retVal airMem' hafter

/-! ### Part 4: Declarative Verified ISel Rule Table & Comptime Exporter -/

/-- Declarative entry describing a Lean-verified AIR → AArch64 instruction selection pattern. -/
structure VerifiedIselRule where
  name        : String
  airPattern  : String
  aarch64Emit : String
  wordCount   : Nat
  proofRef    : String
  deriving DecidableEq, Repr

/-- Authoritative table of AIR → AArch64 instruction selection patterns certified by `validateLowering_sound`. -/
def verifiedIselRules : List VerifiedIselRule :=
  [ ⟨"mov_reg",      "assign dst (var x)",                "ORR Xd, XZR, Xm",              1, "BlazeSemantics.TransVal.validateLowering_sound"⟩
  , ⟨"const_u16",    "assign dst (const imm16)",          "MOVZ Xd, #imm16, LSL #0",      1, "BlazeSemantics.TransVal.validateLowering_sound"⟩
  , ⟨"add_reg",      "assign dst (add x y)",              "ADD Xd, Xn, Xm",               1, "BlazeSemantics.TransVal.validateLowering_sound"⟩
  , ⟨"add_imm12",    "assign dst (add x imm12)",          "ADD Xd, Xn, #imm12",           1, "BlazeSemantics.TransVal.validateLowering_sound"⟩
  , ⟨"add_nuw_reg",  "assign dst (add_nuw x y)",          "ADD Xd, Xn, Xm",               1, "BlazeSemantics.TransVal.validateLowering_sound"⟩
  , ⟨"sub_reg",      "assign dst (sub x y)",              "SUB Xd, Xn, Xm",               1, "BlazeSemantics.TransVal.validateLowering_sound"⟩
  , ⟨"sub_imm12",    "assign dst (sub x imm12)",          "SUB Xd, Xn, #imm12",           1, "BlazeSemantics.TransVal.validateLowering_sound"⟩
  , ⟨"mul_reg",      "assign dst (mul x y)",              "MUL Xd, Xn, Xm (MADD XZR)",    1, "BlazeSemantics.TransVal.validateLowering_sound"⟩
  , ⟨"and_reg",      "assign dst (and x y)",              "AND Xd, Xn, Xm",               1, "BlazeSemantics.TransVal.validateLowering_sound"⟩
  , ⟨"or_reg",       "assign dst (or x y)",               "ORR Xd, Xn, Xm",               1, "BlazeSemantics.TransVal.validateLowering_sound"⟩
  , ⟨"xor_reg",      "assign dst (xor x y)",              "EOR Xd, Xn, Xm",               1, "BlazeSemantics.TransVal.validateLowering_sound"⟩
  , ⟨"shl_reg",      "assign dst (shl x y)",              "LSLV Xd, Xn, Xm",              1, "BlazeSemantics.TransVal.validateLowering_sound"⟩
  , ⟨"shl_const",    "assign dst (shl x imm16)",          "MOVZ Xtmp, #imm; LSLV Xd, Xn, Xtmp", 2, "BlazeSemantics.TransVal.validateLowering_sound"⟩
  , ⟨"lshr_reg",     "assign dst (lshr x y)",             "LSRV Xd, Xn, Xm",              1, "BlazeSemantics.TransVal.validateLowering_sound"⟩
  , ⟨"lshr_const",   "assign dst (lshr x imm16)",         "MOVZ Xtmp, #imm; LSRV Xd, Xn, Xtmp", 2, "BlazeSemantics.TransVal.validateLowering_sound"⟩
  , ⟨"ashr_reg",     "assign dst (ashr x y)",             "ASRV Xd, Xn, Xm",              1, "BlazeSemantics.TransVal.validateLowering_sound"⟩
  , ⟨"udiv_reg",     "assign dst (udiv x y)",             "UDIV Xd, Xn, Xm",              1, "BlazeSemantics.TransVal.validateLowering_sound"⟩
  , ⟨"cmp_csel",     "assign dst (select (cmp c a b) t f)", "CMP Xa, Xb; CSEL Xd, Xt, Xf, c", 2, "BlazeSemantics.TransVal.validateLowering_sound"⟩
  , ⟨"load64_base",  "load64 dst base",                   "LDR Xt, [Xn, #0]",             1, "BlazeSemantics.TransVal.validateLowering_sound"⟩
  , ⟨"store64_base", "store64 base val",                  "STR Xt, [Xn, #0]",             1, "BlazeSemantics.TransVal.validateLowering_sound"⟩
  , ⟨"assume_erase", "assume cond",                       "<erased (0 words)>",           0, "BlazeSemantics.TransVal.validateLowering_sound"⟩
  ]

theorem verifiedIselRules_count : verifiedIselRules.length = 21 := rfl

/-- Deterministic `#![no_std]` Blaze/Rust comptime exporter for verified AIR → AArch64 ISel rules. -/
def renderBlazeIselTable (rules : List VerifiedIselRule := verifiedIselRules) : String :=
  let header :=
    [ "// @generated from packages/proofs/BlazeSemantics/TransVal.lean (zero-TCB Lean 4 verified)"
    , "// DO NOT EDIT BY HAND — modify packages/proofs/BlazeSemantics/TransVal.lean."
    , ""
    , "#[derive(Clone, Copy, Debug, PartialEq, Eq)]"
    , "pub struct VerifiedIselSpec {"
    , "    pub name: &'static str,"
    , "    pub air_pattern: &'static str,"
    , "    pub aarch64_emit: &'static str,"
    , "    pub word_count: u8,"
    , "    pub lean_proof: &'static str,"
    , "}"
    , ""
    , "pub const VERIFIED_AARCH64_ISEL_RULES: &[VerifiedIselSpec] = &[" ]
  let entries := rules.map fun r =>
    s!"    VerifiedIselSpec \{ name: \"{r.name}\", air_pattern: \"{r.airPattern}\", aarch64_emit: \"{r.aarch64Emit}\", word_count: {r.wordCount}, lean_proof: \"{r.proofRef}\" },"
  String.intercalate "\n" (header ++ entries ++ ["];"]) ++ "\n"

end BlazeSemantics.TransVal
