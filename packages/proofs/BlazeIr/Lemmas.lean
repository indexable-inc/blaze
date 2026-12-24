import BlazeIr.Meaning

/-!
# What the proofs of the rewrites use

Facts about words of any width, and `rule`, the tactic that proves a line of the table with them. A new rule
that it does not prove needs a new fact here, and its name in the list of `rule`.
-/

namespace BlazeIr

/-- The widths of words: 8, 16, 32 and 64. The proofs use only this. -/
structure Word (w : Nat) : Prop where
  pow : ∃ k, w = 2 ^ k
  least : 8 ≤ w
  most : w ≤ 64

variable {w : Nat}

theorem width_fits : w < 2 ^ w := Nat.lt_two_pow_self

theorem toNat_count (b : BitVec w) : (count b).toNat = b.toNat % w := by
  simp [count, BitVec.toNat_umod, Nat.mod_eq_of_lt width_fits]

theorem shl_count (a b : BitVec w) : a <<< count b = a <<< (b.toNat % w) := by
  rw [BitVec.shiftLeft_eq', toNat_count]
theorem lsr_count (a b : BitVec w) : a >>> count b = a >>> (b.toNat % w) := by
  rw [BitVec.ushiftRight_eq', toNat_count]
theorem asr_count (a b : BitVec w) : a.sshiftRight' (count b) = a.sshiftRight (b.toNat % w) := by
  rw [BitVec.sshiftRight', toNat_count]

/-! ### Counts -/

theorem and_count {a : Nat} (W : Word w) : (a &&& (w - 1)) % w = a % w := by
  obtain ⟨k, rfl⟩ := W.pow
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

/-- A number below the width is not cut. -/
theorem sum_fits {a : Nat} (h : a < w) : a % 2 ^ w = a := Nat.mod_eq_of_lt (Nat.lt_trans h width_fits)
theorem last_fits (W : Word w) : (w - 1) % 2 ^ w = w - 1 := sum_fits (by have := W.least; omega)

theorem shl_twice (x : BitVec w) (a b : Nat) : x <<< a <<< b = x <<< (a + b) := (BitVec.shiftLeft_add ..).symm
theorem lsr_twice (x : BitVec w) (a b : Nat) : x >>> a >>> b = x >>> (a + b) := (BitVec.shiftRight_add ..).symm

theorem asr_twice (x : BitVec w) (a b : Nat) : (x.sshiftRight a).sshiftRight b = x.sshiftRight (a + b) :=
  (BitVec.sshiftRight_add ..).symm

theorem self_add (x : BitVec w) : x + x = x <<< 1 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  congr 1
  omega

/-! ### Products -/

theorem smulh_zero (x : BitVec w) : ((x.signExtend (2 * w) * (0#w).signExtend (2 * w)) >>> w).setWidth w = 0#w := by
  have : (0#w).signExtend (2 * w) = 0#(2 * w) := by simp [BitVec.signExtend_eq_setWidth_of_msb_false]
  simp [this]

theorem umulh_one (x : BitVec w) (W : Word w) : ((x.setWidth (2 * w) * (1#w).setWidth (2 * w)) >>> w).setWidth w = 0#w := by
  have least := W.least
  have fits : x.toNat < 2 ^ (2 * w) := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega))
  have one : 1 < 2 ^ w := Nat.lt_of_le_of_lt W.least width_fits |> Nat.lt_of_le_of_lt (by omega)
  have two : 1 < 2 ^ (2 * w) := Nat.lt_of_lt_of_le one (Nat.pow_le_pow_right (by omega) (by omega))
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt one, Nat.mod_eq_of_lt two, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt x.isLt]

/-- One bit is set. -/
def IsPow2 (a : BitVec w) : Prop := a ≠ 0#w ∧ a = BitVec.twoPow w a.ctz.toNat

theorem no_bits : ∀ {w} (a : BitVec w), a.cpop.toNat = 0 → a.toNat = 0
  | 0, a, _ => by simp [BitVec.eq_nil a]
  | w + 1, a, h => by
    rw [← BitVec.cons_msb_setWidth a, BitVec.toNat_cpop_cons] at h
    have low := no_bits (a.setWidth w) (by omega)
    rw [← BitVec.cons_msb_setWidth a, BitVec.toNat_cons', low]
    cases m : a.msb <;> simp_all

theorem one_bit : ∀ {w} (a : BitVec w), a.cpop.toNat = 1 → ∃ k, k < w ∧ a.toNat = 2 ^ k
  | 0, a, h => by simp [BitVec.eq_nil a] at h
  | w + 1, a, h => by
    rw [← BitVec.cons_msb_setWidth a, BitVec.toNat_cpop_cons] at h
    rw [← BitVec.cons_msb_setWidth a, BitVec.toNat_cons']
    cases m : a.msb
    · obtain ⟨k, lt, e⟩ := one_bit (a.setWidth w) (by simpa [m] using h)
      exact ⟨k, by omega, by simp [e]⟩
    · have low := no_bits (a.setWidth w) (by simpa [m] using h)
      exact ⟨w, by omega, by simp [low, Nat.shiftLeft_eq]⟩

theorem pow2_of_cpop {a : BitVec w} (h : a.cpop.toNat = 1) : IsPow2 a := by
  obtain ⟨k, lt, e⟩ := one_bit a h
  have a_eq : a = BitVec.twoPow w k := BitVec.eq_of_toNat_eq (by rw [e, BitVec.toNat_twoPow_of_lt lt])
  have ne : a ≠ 0#w := by
    intro z; have := Nat.two_pow_pos k; simp [z] at e; omega
  have bit := BitVec.getLsbD_true_ctz_of_ne_zero ne
  have : a.ctz.toNat = k := by
    generalize a.ctz.toNat = c at bit
    rw [a_eq, BitVec.getLsbD_twoPow] at bit
    simp at bit
    exact bit.2.symm
  exact ⟨ne, by rw [this]; exact a_eq⟩

theorem ctz_lt {a : BitVec w} (h : IsPow2 a) : a.ctz.toNat < w := by
  apply Decidable.byContradiction
  intro no
  exact h.1 (by rw [h.2]; exact BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_twoPow, Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega : w ≤ a.ctz.toNat))]))

theorem toNat_pow2 {a : BitVec w} (h : IsPow2 a) : a.toNat = 2 ^ a.ctz.toNat := by
  have := congrArg BitVec.toNat h.2
  rwa [BitVec.toNat_twoPow, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) (ctz_lt h))] at this

theorem mul_pow2 (x : BitVec w) {a : BitVec w} (h : IsPow2 a) : x * a = x <<< (a.ctz.toNat % w) := by
  apply BitVec.eq_of_toNat_eq
  rw [Nat.mod_eq_of_lt (ctz_lt h), BitVec.toNat_mul, BitVec.toNat_shiftLeft, toNat_pow2 h, Nat.shiftLeft_eq]

theorem div_pow2 (x : BitVec w) {a : BitVec w} (h : IsPow2 a) : x / a = x >>> (a.ctz.toNat % w) := by
  apply BitVec.eq_of_toNat_eq
  rw [Nat.mod_eq_of_lt (ctz_lt h), BitVec.toNat_udiv, BitVec.toNat_ushiftRight, toNat_pow2 h, Nat.shiftRight_eq_div_pow]

theorem mod_pow2 (x : BitVec w) {a : BitVec w} (h : IsPow2 a) : x % a = x &&& (a - 1#w) := by
  have one : 1#w ≤ a := by
    rw [BitVec.le_def, toNat_pow2 h]
    exact Nat.le_trans (by simpa using Nat.mod_le 1 (2 ^ w)) Nat.one_le_two_pow
  have small : (1#w).toNat = 1 := by
    have := ctz_lt h
    simp [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega : w ≠ 0))]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_and, BitVec.toNat_sub_of_le one, small, toNat_pow2 h, Nat.and_two_pow_sub_one_eq_mod]

/-! ### Signs -/

theorem slt_zero (x : BitVec w) : x.slt 0#w = x.msb := by simp [BitVec.slt_zero_eq_msb]
theorem sle_not (x y : BitVec w) : x.sle y = !y.slt x := BitVec.sle_eq_not_slt ..

/-- Only copies of the sign are left. -/
theorem asr_all (x : BitVec w) (W : Word w) {n : Nat} (h : w - 1 ≤ n) :
    x.sshiftRight n = if x.msb then BitVec.allOnes w else 0#w := by
  have := W.least
  have last : x.msb = x[w - 1] := by rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_eq_getElem]
  ext i hi
  rw [BitVec.getElem_sshiftRight]
  by_cases top : n + i < w
  · have at_last : n + i = w - 1 := by omega
    simp only [at_last, ← last]
    cases x.msb <;> simp
  · simp only [top, dite_false]
    cases x.msb <;> simp

theorem and_sign (x : BitVec w) (W : Word w) : (x &&& BitVec.intMin w = 0#w) = (x.msb = false) := by
  have := W.least
  have ne : BitVec.twoPow w (w - 1) ≠ 0#w := by
    intro h
    have h := congrArg BitVec.toNat h
    have := Nat.two_pow_pos (w - 1)
    rw [BitVec.toNat_twoPow_of_lt (by omega)] at h
    simp at h
  have e : BitVec.intMin w = BitVec.twoPow w (w - 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_twoPow]
  rw [e, BitVec.and_twoPow, BitVec.msb_eq_getLsbD_last]
  cases x.getLsbD (w - 1) <;> simp [ne]
theorem lt_sign (x : BitVec w) (W : Word w) : (x < BitVec.intMin w) = (x.msb = false) := by
  have := W.least
  have : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by omega) (by omega)
  simp [BitVec.lt_def, BitVec.msb_eq_decide, BitVec.toNat_intMin, Nat.mod_eq_of_lt this]
theorem smax_lt (x : BitVec w) (W : Word w) : (BitVec.intMax w < x) = (x.msb = true) := by
  have := W.least
  have := Nat.two_pow_pos (w - 1)
  simp only [BitVec.lt_def, BitVec.msb_eq_decide, BitVec.toNat_intMax, decide_eq_true_eq, eq_iff_iff]
  omega

theorem ones_msb (W : Word w) : (BitVec.allOnes w).msb = true := by
  have := W.least
  simp [BitVec.msb_allOnes (by omega : 0 < w)]
theorem ones_ne (W : Word w) : BitVec.allOnes w ≠ 0#w := by
  intro h; have := ones_msb W; simp [h] at this
theorem one_ne (W : Word w) : 1#w ≠ 0#w := by
  have := W.least
  intro h; have h := congrArg BitVec.toNat h
  simp [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega : w ≠ 0))] at h

/-! ### Masks and fields -/

theorem and_lt (x : BitVec w) {a b : BitVec w} (h : a.toNat < b.toNat) : x &&& a < b := by
  rw [BitVec.lt_def, BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right h
theorem and_le (x : BitVec w) {a b : BitVec w} (h : a.toNat ≤ b.toNat) : x &&& a ≤ b := by
  rw [BitVec.le_def, BitVec.toNat_and]; exact Nat.le_trans Nat.and_le_right h

theorem low_mask (n : Nat) (x : BitVec w) : (x.setWidth n).setWidth w = x &&& BitVec.ofNat w (2 ^ n - 1) := by
  ext i hi
  rw [BitVec.getElem_and, ← BitVec.getLsbD_eq_getElem (x := BitVec.ofNat w _), BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  simp [hi, Bool.and_comm]
theorem low8_mask (x : BitVec w) : (x.setWidth 8).setWidth w = x &&& 255#w := low_mask 8 x
theorem low16_mask (x : BitVec w) : (x.setWidth 16).setWidth w = x &&& 65535#w := low_mask 16 x
theorem low32_mask (x : BitVec w) : (x.setWidth 32).setWidth w = x &&& 4294967295#w := low_mask 32 x

/-- What fits a field fits a word. -/
theorem half_fits {n : Nat} (h : n < 2 ^ (w / 2)) : n < 2 ^ w :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (Nat.div_le_self ..))

theorem field_cut {n : Nat} (h : n < 2 ^ (w / 2)) : n % 2 ^ w < 2 ^ (w / 2) := by
  rwa [Nat.mod_eq_of_lt (half_fits h)]

/-- A shift drops the bits that the mask clears. -/
theorem lsr_drops (x : BitVec w) {A : BitVec w} {n : Nat} (h : (~~~A) >>> n = 0#w) : (x &&& A) >>> n = x >>> n := by
  have split : x >>> n = (x &&& A) >>> n ||| (x &&& ~~~A) >>> n := by
    rw [← BitVec.ushiftRight_or_distrib]; congr 1; ext i hi; simp; cases x[i] <;> cases A[i] <;> rfl
  rw [split, BitVec.ushiftRight_and_distrib x (~~~A), h]; simp

theorem shl_drops (x : BitVec w) {A : BitVec w} {n : Nat} (h : (~~~A) <<< n = 0#w) : (x &&& A) <<< n = x <<< n := by
  have split : x <<< n = (x &&& A) <<< n ||| (x &&& ~~~A) <<< n := by
    rw [← BitVec.shiftLeft_or_distrib]; congr 1; ext i hi; simp; cases x[i] <;> cases A[i] <;> rfl
  rw [split, BitVec.shiftLeft_and_distrib (x := x) (y := ~~~A), h]; simp

/-- What a mask leaves and what it takes away are the whole. -/
theorem sub_and (x A : BitVec w) : x - (x &&& A) = x &&& ~~~A := by
  have whole : x = (x &&& ~~~A) + (x &&& A) := by
    rw [BitVec.add_eq_or_of_and_eq_zero] <;> ext i hi <;> simp <;> cases x[i] <;> cases A[i] <;> simp
  have := congrArg (· - (x &&& A)) whole
  simpa [BitVec.add_sub_cancel] using this

/-- A field that is taken out and put back where it was. -/
theorem put_back (x B : BitVec w) (n : Nat) : (x >>> n &&& B) <<< n = x &&& B <<< n := by
  ext i hi
  simp only [BitVec.getElem_shiftLeft, BitVec.getElem_and, BitVec.getLsbD_ushiftRight]
  by_cases low : i < n
  · simp [low]
  · simp [low, show n + (i - n) = i by omega, hi]

/-! ### Guards -/

/-- The guards on the numbers that the words stand for. -/
def Guard.says (e : Env w) : Guard → Prop
  | .always => True
  | .«pow2(A)» => IsPow2 e.A
  | .«A+1<W» => e.A.toNat + 1 < w
  | .«A+B<W» => e.A.toNat + e.B.toNat < w
  | .«A,B<W<=A+B» => e.A.toNat < w ∧ e.B.toNat < w ∧ w ≤ e.A.toNat + e.B.toNat
  | .«A+B=W» => e.A.toNat < w ∧ e.B.toNat < w ∧ e.A.toNat + e.B.toNat = w
  | .«A=W-1» => e.A.toNat = w - 1
  | .«A<W» => e.A.toNat < w
  | .«A<=B<W» => e.A.toNat ≤ e.B.toNat ∧ e.B.toNat < w
  | .«A<B» => e.A.toNat < e.B.toNat
  | .«A<=B» => e.A.toNat ≤ e.B.toNat
  | .«A!=0» => e.A ≠ 0#w
  | .«A*B+C<2^(W/2)» => e.A.toNat * e.B.toNat + e.C.toNat < 2 ^ (w / 2)
  | .«A+C<2^(W/2)» => e.A.toNat + e.C.toNat < 2 ^ (w / 2)
  | .«A%W=0» => e.A.toNat % w = 0
  | .«A%W!=0» => ¬ e.A.toNat % w = 0
  | .«A&B=A» => e.A &&& e.B = e.A
  | .«B<W,A>>B=ones>>B» => e.B.toNat < w ∧ (~~~e.A) >>> e.B.toNat = 0#w
  | .«B<W,A<<B=ones<<B» => e.B.toNat < w ∧ (~~~e.A) <<< e.B.toNat = 0#w
  | .nonzero t => (t.eval e).getD 0#w ≠ 0#w

theorem wide_fits {n : Nat} (h : n < 2 ^ (2 * w)) (z : BitVec.ofNat (2 * w) n >>> (w / 2) = 0#(2 * w)) :
    n < 2 ^ (w / 2) := by
  have z := congrArg BitVec.toNat z
  simp [Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow] at z
  exact z

/-- What the compiler tests says that about the numbers. -/
theorem Guard.says_of_holds (W : Word w) {e : Env w} {g : Guard} (h : g.holds e) : g.says e := by
  have least := W.least
  have fits : 2 * w < 2 ^ w := by
    obtain ⟨k, rfl⟩ : ∃ k, w = k + 4 := ⟨w - 4, by omega⟩
    have := @width_fits k; rw [Nat.pow_add]; omega
  have double : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [← Nat.pow_add]; congr 1; omega
  have a := e.A.isLt; have b := e.B.isLt; have c := e.C.isLt
  cases g <;> simp only [Guard.holds, Guard.says, BitVec.lt_def, BitVec.le_def, BitVec.toNat_add] at h ⊢
  case «pow2(A)» => exact pow2_of_cpop h
  case «A+1<W» => omega
  case «A+B<W» => rw [Nat.mod_eq_of_lt (by omega)] at h; exact h.2.2
  case «A,B<W<=A+B» => rw [Nat.mod_eq_of_lt (by omega)] at h; exact h
  case «A+B=W» => rw [Nat.mod_eq_of_lt (by omega)] at h; exact h
  case «A*B+C<2^(W/2)» =>
    refine wide_fits ?_ (by rw [← h]; congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod, Nat.mul_mod])
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ w = m + 1 := ⟨2 ^ w - 1, by omega⟩
    have product := Nat.mul_le_mul (show e.A.toNat ≤ m by omega) (show e.B.toNat ≤ m by omega)
    rw [double, hm, Nat.add_mul, Nat.mul_add]
    omega
  case «A+C<2^(W/2)» =>
    refine wide_fits ?_ (by rw [← h]; congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod])
    have : 2 ^ w * 2 ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_left _ (by omega)
    omega
  all_goals exact h

/-! ### The tactic -/

/-- Proves `∀ w, Word w → r.Holds w` for a line `r` of the table. It unfolds the meaning of both sides, rewrites
with the facts above, and leaves the arithmetic to `grind`. -/
macro "rule" : tactic => `(tactic| (
  intro w W e g v h
  obtain ⟨x, y, z, A, B, C⟩ := e
  have least := W.least; have most := W.most; have fits := @width_fits w; have two : 1 < w := by omega
  have one := one_ne W; have ones := ones_ne W; have top := ones_msb W
  have g := Guard.says_of_holds W g
  simp only [Guard.says] at g
  -- The counts of the guard are below the width.
  try have a_lt : A.toNat < w := by omega
  try have b_lt : B.toNat < w := by omega
  simp only [Term.eval, Leaf.eval, Op.eval, field, flag, lane, Turns, shl_count, lsr_count, asr_count, BitVec.shiftLeft_eq',
    BitVec.ushiftRight_eq', BitVec.sshiftRight', toNat_count, bind, pure,
    Option.bind_some, Option.bind_eq_some_iff, Option.ite_none_left_eq_some, Option.ite_none_right_eq_some,
    Option.some.injEq] at h ⊢
  try simp_all [and_count W, asr_all _ W, asr_twice, sum_fits, last_fits W, and_sign, lt_sign, smax_lt, slt_zero, sle_not, Nat.mod_eq_of_lt, Nat.pos_iff_ne_zero, Nat.mod_lt _ (Nat.zero_lt_of_lt two), shl_twice, lsr_twice, lsr_drops, shl_drops, sub_and, put_back,
    self_add, smulh_zero, umulh_one, mul_pow2, div_pow2, mod_pow2, and_lt, and_le,
    low8_mask, low16_mask, low32_mask,
    half_fits, field_cut, BitVec.add_assoc, or_and_right, and_assoc]
  try grind))

end BlazeIr
