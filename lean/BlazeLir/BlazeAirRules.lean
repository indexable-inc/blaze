import BlazeLir.Semantics

/-!
# BlazeLir.BlazeAirRules — Isolated Zero-TCB Lean 4 Leaf for Declarative E-Graph Rules

Every rule committed in `crates/blaze-lir/src/simplify/rules/rules.blzrules` carries a zero-TCB Lean 4
theorem reference in this isolated leaf module (`proof=lean:BlazeLir.BlazeAirRules.<name>`).
MIR proofs never import this leaf (`docs/plan/decisions.json`).

Architecture:
- Search-time filtering uses fast `QF_BV` SMT (`:rlimit`) + pure-Rust CDCL bit-blasting (`superopt`).
- Production admission into `rules.blzrules` uses **Lean 4 kernel verification** (zero SMT TCB):
  - Width-polymorphic `∀ (w : Nat)` `BitVec w` + Alive2 `Refines (Outcome (BitVec w))` theorems
    proved directly in core Lean 4 (zero Mathlib, complete proofs, standard axioms only).
  - Newly discovered fixed-width rules emitted by `superopt` target `set_option maxHeartbeats <N> in bv_decide`
    plus `∀ w, BitVec w` proof obligations in this isolated leaf.
-/

set_option maxHeartbeats 200000

namespace BlazeLir.BlazeAirRules

open BlazeLir

/-! ### Helper Lemmas over `Nat` and Width-Polymorphic `BitVec w` -/

private theorem refines_ok_of_eq {w : Nat} {a b : BitVec w} (h : a = b) :
    Refines (Outcome.ok a) (Outcome.ok b) := by
  intro _
  rw [h]

private theorem nat_add_eq_or_of_and_zero :
    ∀ a b : Nat, (a &&& b) = 0 → (a ||| b) = a + b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hab
    cases a with
    | zero => simp
    | succ a' =>
      cases b with
      | zero => simp
      | succ b' =>
        have hdiv : ((a' + 1) / 2) &&& ((b' + 1) / 2) = 0 := by
          apply Nat.eq_of_testBit_eq
          intro i
          have hi := congrArg (fun n => n.testBit (i + 1)) hab
          simp only [Nat.testBit_and, Nat.zero_testBit] at hi ⊢
          simpa [Nat.testBit_div_two] using hi
        have hlt : (a' + 1) / 2 < a' + 1 := Nat.div_lt_self (by omega) (by omega)
        have hih := ih ((a' + 1) / 2) hlt ((b' + 1) / 2) hdiv
        have hor_div : ((a' + 1) ||| (b' + 1)) / 2 = ((a' + 1) / 2) ||| ((b' + 1) / 2) := by
          apply Nat.eq_of_testBit_eq
          intro i
          simp [Nat.testBit_div_two, Nat.testBit_or]
        have h0_and : ((a' + 1).testBit 0 && (b' + 1).testBit 0) = false := by
          have h := congrArg (fun n => n.testBit 0) hab
          simpa [Nat.testBit_and, Nat.zero_testBit] using h
        have h0_or : ((a' + 1) ||| (b' + 1)).testBit 0 =
            ((a' + 1).testBit 0 || (b' + 1).testBit 0) := Nat.testBit_or (a' + 1) (b' + 1) 0
        simp only [Nat.testBit_zero] at h0_and h0_or
        have hmod : ((a' + 1) ||| (b' + 1)) % 2 = (a' + 1) % 2 + (b' + 1) % 2 := by
          have hx : (a' + 1) % 2 = 0 ∨ (a' + 1) % 2 = 1 := by omega
          have hy : (b' + 1) % 2 = 0 ∨ (b' + 1) % 2 = 1 := by omega
          have hz : ((a' + 1) ||| (b' + 1)) % 2 = 0 ∨ ((a' + 1) ||| (b' + 1)) % 2 = 1 := by omega
          rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;> simp_all
        have hrecon : ((a' + 1) ||| (b' + 1)) =
            2 * (((a' + 1) ||| (b' + 1)) / 2) + ((a' + 1) ||| (b' + 1)) % 2 :=
          (Nat.div_add_mod _ 2).symm
        have hxrec : a' + 1 = 2 * ((a' + 1) / 2) + (a' + 1) % 2 := (Nat.div_add_mod _ 2).symm
        have hyrec : b' + 1 = 2 * ((b' + 1) / 2) + (b' + 1) % 2 := (Nat.div_add_mod _ 2).symm
        omega

private theorem nat_or_add_and_eq_add :
    ∀ a b : Nat, (a ||| b) + (a &&& b) = a + b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b
    cases a with
    | zero => simp
    | succ a' =>
      cases b with
      | zero => simp
      | succ b' =>
        have hlt : (a' + 1) / 2 < a' + 1 := Nat.div_lt_self (by omega) (by omega)
        have hih := ih ((a' + 1) / 2) hlt ((b' + 1) / 2)
        have hor_div : ((a' + 1) ||| (b' + 1)) / 2 = ((a' + 1) / 2) ||| ((b' + 1) / 2) := by
          apply Nat.eq_of_testBit_eq
          intro i
          simp [Nat.testBit_div_two, Nat.testBit_or]
        have hand_div : ((a' + 1) &&& (b' + 1)) / 2 = ((a' + 1) / 2) &&& ((b' + 1) / 2) := by
          apply Nat.eq_of_testBit_eq
          intro i
          simp [Nat.testBit_div_two, Nat.testBit_and]
        have h0_or : ((a' + 1) ||| (b' + 1)).testBit 0 =
            ((a' + 1).testBit 0 || (b' + 1).testBit 0) := Nat.testBit_or (a' + 1) (b' + 1) 0
        have h0_and : ((a' + 1) &&& (b' + 1)).testBit 0 =
            ((a' + 1).testBit 0 && (b' + 1).testBit 0) := Nat.testBit_and (a' + 1) (b' + 1) 0
        simp only [Nat.testBit_zero] at h0_or h0_and
        have hmod : ((a' + 1) ||| (b' + 1)) % 2 + ((a' + 1) &&& (b' + 1)) % 2 =
            (a' + 1) % 2 + (b' + 1) % 2 := by
          have hx : (a' + 1) % 2 = 0 ∨ (a' + 1) % 2 = 1 := by omega
          have hy : (b' + 1) % 2 = 0 ∨ (b' + 1) % 2 = 1 := by omega
          have ho : ((a' + 1) ||| (b' + 1)) % 2 = 0 ∨ ((a' + 1) ||| (b' + 1)) % 2 = 1 := by omega
          have ha : ((a' + 1) &&& (b' + 1)) % 2 = 0 ∨ ((a' + 1) &&& (b' + 1)) % 2 = 1 := by omega
          rcases hx with hx | hx <;> rcases hy with hy | hy <;>
            rcases ho with ho | ho <;> rcases ha with ha | ha <;>
            simp [hx, hy, ho, ha] at h0_or h0_and ⊢
        have hrec_o : ((a' + 1) ||| (b' + 1)) =
            2 * (((a' + 1) ||| (b' + 1)) / 2) + ((a' + 1) ||| (b' + 1)) % 2 :=
          (Nat.div_add_mod _ 2).symm
        have hrec_a : ((a' + 1) &&& (b' + 1)) =
            2 * (((a' + 1) &&& (b' + 1)) / 2) + ((a' + 1) &&& (b' + 1)) % 2 :=
          (Nat.div_add_mod _ 2).symm
        have hxrec : a' + 1 = 2 * ((a' + 1) / 2) + (a' + 1) % 2 := (Nat.div_add_mod _ 2).symm
        have hyrec : b' + 1 = 2 * ((b' + 1) / 2) + (b' + 1) % 2 := (Nat.div_add_mod _ 2).symm
        omega

private theorem bv_add_eq_or_of_and_zero {w : Nat} (a b : BitVec w) (h : a &&& b = 0#w) :
    a + b = a ||| b := by
  apply BitVec.eq_of_toNat_eq
  have hnat_and : a.toNat &&& b.toNat = 0 := by
    have := congrArg BitVec.toNat h
    simpa [BitVec.toNat_and] using this
  have hor := nat_add_eq_or_of_and_zero a.toNat b.toNat hnat_and
  have hlt : (a ||| b).toNat < 2 ^ w := (a ||| b).isLt
  rw [BitVec.toNat_or] at hlt ⊢
  rw [BitVec.toNat_add, ← hor, Nat.mod_eq_of_lt hlt]

private theorem neg_one_eq_not_zero (w : Nat) :
    (-BitVec.ofNat w 1) = ~~~(0#w) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_not]
  cases w with
  | zero => simp
  | succ k =>
    have hpow : 1 < 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      omega
    have hmod1 : 1 % 2 ^ (k + 1) = 1 := Nat.mod_eq_of_lt hpow
    rw [hmod1, Nat.mod_eq_of_lt (by omega)]
    simp

/-! ### Certified Rules (`crates/blaze-lir/src/simplify/rules/rules.blzrules`) -/

/-- `(x - y) + y = x` for all bit widths `w`. -/
theorem sub_add_cancel {w : Nat} (x y : BitVec w) :
    Refines (Outcome.ok ((x - y) + y)) (Outcome.ok x) := by
  apply refines_ok_of_eq
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub]
  have hx := x.isLt
  have hy := y.isLt
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hsum : 2 ^ w - y.toNat + x.toNat + y.toNat = x.toNat + 2 ^ w := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

private theorem add_sub_cancel_eq {w : Nat} (x y : BitVec w) :
    (x + y) - y = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add]
  have hx := x.isLt
  have hy := y.isLt
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hsum : 2 ^ w - y.toNat + (x.toNat + y.toNat) = x.toNat + 2 ^ w := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

/-- `(x + y) - y = x` for all bit widths `w`. -/
theorem add_sub_cancel {w : Nat} (x y : BitVec w) :
    Refines (Outcome.ok ((x + y) - y)) (Outcome.ok x) :=
  refines_ok_of_eq (add_sub_cancel_eq x y)

private theorem add_and_xor_to_or_eq {w : Nat} (x y : BitVec w) :
    (x &&& y) + (x ^^^ y) = x ||| y := by
  have hdisj : (x &&& y) &&& (x ^^^ y) = 0#w := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_zero]
    cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  have hor : (x &&& y) ||| (x ^^^ y) = x ||| y := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  rw [bv_add_eq_or_of_and_zero _ _ hdisj, hor]

/-- `(x & y) + (x ^ y) = x | y` for all bit widths `w`. -/
theorem add_and_xor_to_or {w : Nat} (x y : BitVec w) :
    Refines (Outcome.ok ((x &&& y) + (x ^^^ y))) (Outcome.ok (x ||| y)) :=
  refines_ok_of_eq (add_and_xor_to_or_eq x y)

/-- `~~x = x` for all bit widths `w`. -/
theorem not_not_elim {w : Nat} (x : BitVec w) :
    Refines (Outcome.ok (~~~(~~~x))) (Outcome.ok x) := by
  apply refines_ok_of_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

/-- `(x ^ y) ^ y = x` for all bit widths `w`. -/
theorem xor_xor_cancel {w : Nat} (x y : BitVec w) :
    Refines (Outcome.ok ((x ^^^ y) ^^^ y)) (Outcome.ok x) := by
  apply refines_ok_of_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

/-- `~(~x & ~y) = x | y` for all bit widths `w`. -/
theorem demorgan_and {w : Nat} (x y : BitVec w) :
    Refines (Outcome.ok (~~~(~~~x &&& ~~~y))) (Outcome.ok (x ||| y)) := by
  apply refines_ok_of_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_not, BitVec.getLsbD_and, BitVec.getLsbD_or, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

/-- `~(~x | ~y) = x & y` for all bit widths `w`. -/
theorem demorgan_or {w : Nat} (x y : BitVec w) :
    Refines (Outcome.ok (~~~(~~~x ||| ~~~y))) (Outcome.ok (x &&& y)) := by
  apply refines_ok_of_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

/-- `(x | y) - (x ^ y) = x & y` for all bit widths `w`. -/
theorem sub_or_xor_to_and {w : Nat} (x y : BitVec w) :
    Refines (Outcome.ok ((x ||| y) - (x ^^^ y))) (Outcome.ok (x &&& y)) := by
  apply refines_ok_of_eq
  rw [← add_and_xor_to_or_eq x y, add_sub_cancel_eq]

/-- `-(-x) = x` for all bit widths `w`. -/
theorem neg_neg_elim {w : Nat} (x : BitVec w) :
    Refines (Outcome.ok (-(-x))) (Outcome.ok x) := by
  apply refines_ok_of_eq
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_neg]
  have hx := x.isLt
  by_cases h0 : x.toNat = 0
  · simp [h0]
  · have hinner : (2 ^ w - x.toNat) % 2 ^ w = 2 ^ w - x.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hinner]
    have houter : 2 ^ w - (2 ^ w - x.toNat) = x.toNat := by omega
    rw [houter, Nat.mod_eq_of_lt hx]

/-- `(x | y) + (x & y) = x + y` for all bit widths `w`. -/
theorem add_or_and_to_add {w : Nat} (x y : BitVec w) :
    Refines (Outcome.ok ((x ||| y) + (x &&& y))) (Outcome.ok (x + y)) := by
  apply refines_ok_of_eq
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_or, BitVec.toNat_and, nat_or_add_and_eq_add]

/-- `x | (x & y) = x` for all bit widths `w`. -/
theorem or_and_absorb {w : Nat} (x y : BitVec w) :
    Refines (Outcome.ok (x ||| (x &&& y))) (Outcome.ok x) := by
  apply refines_ok_of_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

/-- `x & (x | y) = x` for all bit widths `w`. -/
theorem and_or_absorb {w : Nat} (x y : BitVec w) :
    Refines (Outcome.ok (x &&& (x ||| y))) (Outcome.ok x) := by
  apply refines_ok_of_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

/-- `x & (~x) = 0` for all bit widths `w`. -/
theorem and_not_self_zero {w : Nat} (x : BitVec w) :
    Refines (Outcome.ok (x &&& (~~~x))) (Outcome.ok 0#w) := by
  apply refines_ok_of_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> rfl

/-- `x + (-x) = 0` for all bit widths `w`. -/
theorem add_neg_self_zero {w : Nat} (x : BitVec w) :
    Refines (Outcome.ok (x + (-x))) (Outcome.ok 0#w) := by
  apply refines_ok_of_eq
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat]
  have hx := x.isLt
  by_cases h0 : x.toNat = 0
  · simp [h0]
  · have hinner : (2 ^ w - x.toNat) % 2 ^ w = 2 ^ w - x.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hinner]
    have hsum : x.toNat + (2 ^ w - x.toNat) = 2 ^ w := by omega
    rw [hsum, Nat.mod_self, Nat.zero_mod]

/-- `x | (~x & y) = x | y` for all bit widths `w`. -/
theorem or_and_not_absorb {w : Nat} (x y : BitVec w) :
    Refines (Outcome.ok (x ||| ((~~~x) &&& y))) (Outcome.ok (x ||| y)) := by
  apply refines_ok_of_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

/-- `x & (~x | y) = x & y` for all bit widths `w`. -/
theorem and_or_not_elim {w : Nat} (x y : BitVec w) :
    Refines (Outcome.ok (x &&& ((~~~x) ||| y))) (Outcome.ok (x &&& y)) := by
  apply refines_ok_of_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

/-- `x - (x & y) = x & (~y)` for all bit widths `w`. -/
theorem sub_and_to_and_not {w : Nat} (x y : BitVec w) :
    Refines (Outcome.ok (x - (x &&& y))) (Outcome.ok (x &&& (~~~y))) := by
  apply refines_ok_of_eq
  have hdisj : (x &&& ~~~y) &&& (x &&& y) = 0#w := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  have hor : (x &&& ~~~y) ||| (x &&& y) = x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  have hsum : (x &&& ~~~y) + (x &&& y) = x := by
    rw [bv_add_eq_or_of_and_zero _ _ hdisj, hor]
  have hcancel := add_sub_cancel_eq (x &&& ~~~y) (x &&& y)
  rw [hsum] at hcancel
  exact hcancel

/-- `x | (~x) = -1` for all bit widths `w`. -/
theorem or_not_self_allones {w : Nat} (x : BitVec w) :
    Refines (Outcome.ok (x ||| (~~~x))) (Outcome.ok (-BitVec.ofNat w 1)) := by
  apply refines_ok_of_eq
  rw [neg_one_eq_not_zero]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> rfl

/-- `x ^ (~x) = -1` for all bit widths `w`. -/
theorem xor_not_self_allones {w : Nat} (x : BitVec w) :
    Refines (Outcome.ok (x ^^^ (~~~x))) (Outcome.ok (-BitVec.ofNat w 1)) := by
  apply refines_ok_of_eq
  rw [neg_one_eq_not_zero]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> rfl

/-- `(~x) + 1 = -x` for all bit widths `w`. -/
theorem add_not_one_to_neg {w : Nat} (x : BitVec w) :
    Refines (Outcome.ok ((~~~x) + BitVec.ofNat w 1)) (Outcome.ok (-x)) := by
  apply refines_ok_of_eq
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat, BitVec.toNat_neg]
  have hx := x.isLt
  cases w with
  | zero => simp; omega
  | succ k =>
    have hpow : 1 < 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      omega
    have hmod1 : 1 % 2 ^ (k + 1) = 1 := Nat.mod_eq_of_lt hpow
    rw [hmod1]
    have hsum : 2 ^ (k + 1) - 1 - x.toNat + 1 = 2 ^ (k + 1) - x.toNat := by omega
    rw [hsum]

/-- `x - (-y) = x + y` for all bit widths `w`. -/
theorem sub_neg_to_add {w : Nat} (x y : BitVec w) :
    Refines (Outcome.ok (x - (-y))) (Outcome.ok (x + y)) := by
  apply refines_ok_of_eq
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_neg, BitVec.toNat_add]
  have hy := y.isLt
  by_cases h0 : y.toNat = 0
  · simp [h0]
  · have hinner : (2 ^ w - y.toNat) % 2 ^ w = 2 ^ w - y.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hinner]
    have hsum : 2 ^ w - (2 ^ w - y.toNat) + x.toNat = x.toNat + y.toNat := by omega
    rw [hsum]

/-- `x + (-y) = x - y` for all bit widths `w`. -/
theorem add_neg_to_sub {w : Nat} (x y : BitVec w) :
    Refines (Outcome.ok (x + (-y))) (Outcome.ok (x - y)) := by
  apply refines_ok_of_eq
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_sub]
  have hy := y.isLt
  by_cases h0 : y.toNat = 0
  · simp [h0]
  · have hinner : (2 ^ w - y.toNat) % 2 ^ w = 2 ^ w - y.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hinner]
    have hsum : x.toNat + (2 ^ w - y.toNat) = 2 ^ w - y.toNat + x.toNat := by omega
    rw [hsum]

/-- `x ^ (-1) = ~x` for all bit widths `w`. -/
theorem xor_allones_to_not {w : Nat} (x : BitVec w) :
    Refines (Outcome.ok (x ^^^ (-BitVec.ofNat w 1))) (Outcome.ok (~~~x)) := by
  apply refines_ok_of_eq
  rw [neg_one_eq_not_zero]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  cases x.getLsbD i <;> rfl

/-- `0 - x = -x` for all bit widths `w`. -/
theorem sub_zero_to_neg {w : Nat} (x : BitVec w) :
    Refines (Outcome.ok (0#w - x)) (Outcome.ok (-x)) := by
  apply refines_ok_of_eq
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_neg]

end BlazeLir.BlazeAirRules
