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

theorem umulh_pow2 (x : BitVec w) {a : BitVec w} (W : Word w) (h : IsPow2 a) (ne1 : ¬ a = 1#w) :
    ((x.setWidth (2 * w) * a.setWidth (2 * w)) >>> w).setWidth w =
      x >>> ((BitVec.ofNat w w - a.ctz).toNat % w) := by
  have least := W.least
  have fits := @width_fits w
  have k_lt : a.ctz.toNat < w := ctz_lt h
  have k_pos : 0 < a.ctz.toNat := by
    apply Decidable.byContradiction; intro z
    have hz : a.ctz.toNat = 0 := by omega
    exact ne1 (BitVec.eq_of_toNat_eq (by rw [toNat_pow2 h, hz]; simp [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega : w ≠ 0))]))
  have sub_toNat : (BitVec.ofNat w w - a.ctz).toNat = w - a.ctz.toNat := by
    have le_w : a.ctz ≤ BitVec.ofNat w w := by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]; omega
    rw [BitVec.toNat_sub_of_le le_w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have fits_x : x.toNat < 2 ^ (2 * w) := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega))
  have fits_a : a.toNat < 2 ^ (2 * w) := Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) (by omega))
  have prod_lt : x.toNat * 2 ^ a.ctz.toNat < 2 ^ (2 * w) := by
    have le_pw : 2 ^ a.ctz.toNat ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
    calc x.toNat * 2 ^ a.ctz.toNat < 2 ^ w * 2 ^ w :=
          Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right x.isLt (Nat.two_pow_pos _)) (Nat.mul_le_mul_left _ le_pw)
      _ = 2 ^ (2 * w) := by rw [← Nat.pow_add, Nat.two_mul]
  have div_lt : x.toNat / 2 ^ (w - a.ctz.toNat) < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt
  have split : 2 ^ w = 2 ^ (w - a.ctz.toNat) * 2 ^ a.ctz.toNat := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have inner : x.toNat * 2 ^ a.ctz.toNat / 2 ^ w = x.toNat / 2 ^ (w - a.ctz.toNat) := by
    rw [split, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]
  apply BitVec.eq_of_toNat_eq
  rw [sub_toNat, Nat.mod_eq_of_lt (by omega : w - a.ctz.toNat < w), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt fits_x, Nat.mod_eq_of_lt fits_a]
  rw [toNat_pow2 h, Nat.mod_eq_of_lt prod_lt, inner, Nat.mod_eq_of_lt div_lt]

/-- How a condition says it. -/
theorem pow2_said (a : BitVec w) : (¬ a = 0#w ∧ a &&& a - 1#w = 0#w) = IsPow2 a := by
  have pos (h : ¬ a = 0#w) : a.toNat ≠ 0 := fun z => h (BitVec.eq_of_toNat_eq (by simp [z]))
  apply propext
  constructor
  · intro ⟨ne, h⟩
    have two : 1 < 2 ^ w := by have := a.isLt; have := pos ne; exact Nat.one_lt_two_pow (by rintro rfl; omega)
    have less : (a - 1#w).toNat = a.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, Nat.mod_eq_of_lt two]; have := pos ne; omega)]
      simp [Nat.mod_eq_of_lt two]
    have h := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, less, BitVec.toNat_ofNat, Nat.zero_mod] at h
    obtain ⟨k, e⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (pos ne)).1 h
    have lt : k < w := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (e ▸ a.isLt)
    have a_eq : a = BitVec.twoPow w k := BitVec.eq_of_toNat_eq (by rw [e, BitVec.toNat_twoPow_of_lt lt])
    have bit := BitVec.getLsbD_true_ctz_of_ne_zero ne
    have : a.ctz.toNat = k := by
      generalize a.ctz.toNat = c at bit
      rw [a_eq, BitVec.getLsbD_twoPow] at bit
      simp at bit
      exact bit.2.symm
    exact ⟨ne, by rw [this]; exact a_eq⟩
  · intro h
    exact ⟨h.1, by rw [← mod_pow2 a h]; exact BitVec.eq_of_toNat_eq (by simp)⟩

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

/-- Only the top bit is left, in bit 0. -/
theorem lsr_top (x : BitVec w) (W : Word w) :
    x >>> (w - 1) = if x.msb then 1#w else 0#w := by
  have := W.least
  ext i hi
  rw [BitVec.getElem_ushiftRight]
  by_cases z : i = 0
  · subst z
    rw [Nat.add_zero, ← BitVec.msb_eq_getLsbD_last]
    cases x.msb <;> simp
  · rw [BitVec.getLsbD_of_ge x (w - 1 + i) (by omega)]
    cases x.msb <;> simp [BitVec.getElem_one, z]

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
theorem and_lt_word (x : BitVec w) {a b : BitVec w} (h : a < b) : x &&& a < b := and_lt x h
theorem and_le (x : BitVec w) {a b : BitVec w} (h : a.toNat ≤ b.toNat) : x &&& a ≤ b := by
  rw [BitVec.le_def, BitVec.toNat_and]; exact Nat.le_trans Nat.and_le_right h

/-- A mask that is no greater than `a` leaves nothing above it. -/
theorem not_lt_and (x : BitVec w) {a b : BitVec w} (h : b ≤ a) : (a < x &&& b) = False := by
  simpa using BitVec.not_lt.2 (and_le x h)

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

/-- The bits at or above a power of two vanish exactly when the word is its own remainder. -/
theorem high_zero (x A : BitVec w) {b : BitVec w} (h : IsPow2 b) :
    x &&& (A &&& -b) = 0#w ↔ x &&& A < b := by
  rw [← BitVec.and_assoc, ← BitVec.not_not (b := -b), BitVec.not_neg, ← sub_and, ← mod_pow2 _ h,
    BitVec.sub_eq_iff_eq_add, BitVec.zero_add]
  constructor
  · intro eq
    rw [eq]
    exact BitVec.umod_lt _ ((BitVec.pos_iff_ne_zero b).2 h.1)
  · exact fun lt => (BitVec.umod_eq_of_lt lt).symm

/-- A field that is taken out and put back where it was. -/
theorem put_back (x B : BitVec w) (n : Nat) : (x >>> n &&& B) <<< n = x &&& B <<< n := by
  ext i hi
  simp only [BitVec.getElem_shiftLeft, BitVec.getElem_and]
  by_cases low : i < n
  · simp [low]
  · simp [low, show n + (i - n) = i by omega, hi]

/-! ### Conditions that are terms -/

/-- A comparison that is not 0 holds. -/
theorem flag_holds (W : Word w) (p : Prop) [Decidable p] : ((if p then 1#w else 0#w) = 0#w) = ¬p := by
  by_cases h : p <;> simp [h, one_ne W]

/-- Both hold where `bit_and` of two comparisons is not 0. -/
theorem flag_and (p q : Prop) [Decidable p] [Decidable q] :
    (if p then 1#w else 0#w) &&& (if q then 1#w else 0#w) = if p ∧ q then 1#w else 0#w := by
  by_cases h : p <;> by_cases k : q <;> simp [h, k]

theorem flag_or (p q : Prop) [Decidable p] [Decidable q] :
    (if p then 1#w else 0#w) ||| (if q then 1#w else 0#w) = if p ∨ q then 1#w else 0#w := by
  by_cases h : p <;> by_cases k : q <;> simp [h, k]

theorem toNat_last (a : BitVec w) (W : Word w) : (a &&& BitVec.ofNat w (w - 1)).toNat = a.toNat % w := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, last_fits W]
  obtain ⟨k, rfl⟩ := W.pow
  exact Nat.and_two_pow_sub_one_eq_mod ..

/-- A sum of words is cut at a multiple of the width. -/
theorem count_cut (W : Word w) (n : Nat) : n % 2 ^ w % w = n % w := by
  obtain ⟨k, e⟩ := W.pow
  refine Nat.mod_mod_of_dvd _ ?_
  have : k < w := by rw [e]; exact Nat.lt_two_pow_self
  conv => lhs; rw [e]
  exact Nat.pow_dvd_pow 2 (by omega)

theorem counts_fit (W : Word w) (a b : Nat) : (a % w + b % w) % 2 ^ w = a % w + b % w := by
  have least := W.least
  have := Nat.mod_lt a (show 0 < w by omega); have := Nat.mod_lt b (show 0 < w by omega)
  have : 2 * w < 2 ^ w := by
    obtain ⟨k, rfl⟩ : ∃ k, w = k + 4 := ⟨w - 4, by omega⟩
    have := @width_fits k; rw [Nat.pow_add]; omega
  exact Nat.mod_eq_of_lt (by omega)

/-- The sum of two counts that fits is the count of the sum. -/
theorem sum_count {a b : Nat} (h : a % w + b % w < w) : (a + b) % w = a % w + b % w := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt h]

theorem lt_width (a : BitVec w) : (a < BitVec.ofNat w w) = (a.toNat < w) := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt width_fits]
theorem width_le (a : BitVec w) : (BitVec.ofNat w w ≤ a) = (w ≤ a.toNat) := by
  rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt width_fits]
theorem last_le (W : Word w) (a b : BitVec w) :
    (a &&& BitVec.ofNat w (w - 1) ≤ b &&& BitVec.ofNat w (w - 1)) = (a.toNat % w ≤ b.toNat % w) := by
  rw [BitVec.le_def, toNat_last a W, toNat_last b W]
theorem asr_over (x : BitVec w) (W : Word w) {n : Nat} (h : w ≤ n) :
    x.sshiftRight n = if x.msb then BitVec.allOnes w else 0#w := asr_all x W (by omega)

/-! ### Comparisons of sums, all said as: does the sum fit? -/

theorem add_lt (x y : BitVec w) : (x + y < x) = (2 ^ w ≤ x.toNat + y.toNat) := by
  have := x.isLt; have := y.isLt
  rw [BitVec.lt_def, BitVec.toNat_add, eq_iff_iff]
  by_cases h : x.toNat + y.toNat < 2 ^ w
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
theorem add_lt' (x y : BitVec w) : (y + x < x) = (2 ^ w ≤ x.toNat + y.toNat) := by rw [BitVec.add_comm, add_lt]
theorem le_add (x y : BitVec w) : (x ≤ x + y) = (x.toNat + y.toNat < 2 ^ w) := by
  rw [← BitVec.not_lt, add_lt, Nat.not_le]
theorem not_lt (x y : BitVec w) : (~~~y < x) = (2 ^ w ≤ x.toNat + y.toNat) := by
  have := x.isLt; have := y.isLt
  rw [BitVec.lt_def, BitVec.toNat_not, eq_iff_iff]; omega
theorem le_not (x y : BitVec w) : (x ≤ ~~~y) = (x.toNat + y.toNat < 2 ^ w) := by
  rw [← BitVec.not_lt, not_lt, Nat.not_le]
theorem ne_zero_pos {y : BitVec w} (h : ¬ y = 0#w) : 0 < y.toNat := by
  have : y.toNat ≠ 0 := fun z => h (BitVec.eq_of_toNat_eq (by simpa using z))
  omega
theorem lt_add (x : BitVec w) {y : BitVec w} (h : ¬ y = 0#w) : (x < x + y) = (x.toNat + y.toNat < 2 ^ w) := by
  have := ne_zero_pos h; have := x.isLt; have := y.isLt
  rw [BitVec.lt_def, BitVec.toNat_add, eq_iff_iff]
  by_cases h : x.toNat + y.toNat < 2 ^ w
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
theorem add_le (x : BitVec w) {y : BitVec w} (h : ¬ y = 0#w) : (x + y ≤ x) = (2 ^ w ≤ x.toNat + y.toNat) := by
  rw [← BitVec.not_lt, lt_add x h, Nat.not_lt]
theorem ones_sub (x : BitVec w) : BitVec.allOnes w - x = ~~~x := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_allOnes]; omega), BitVec.toNat_not, BitVec.toNat_allOnes]
theorem lt_sub (x y : BitVec w) : (x < x - y) = (x < y) := by
  have := x.isLt; have := y.isLt
  rw [BitVec.lt_def, BitVec.lt_def, BitVec.toNat_sub, eq_iff_iff]
  by_cases h : x.toNat < y.toNat
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
theorem sub_le (x y : BitVec w) : (x - y ≤ x) = (y ≤ x) := by
  rw [← BitVec.not_lt, lt_sub, BitVec.not_lt]

/-! ### Comparisons of quotients and of high halves -/

theorem div_zero {x y : BitVec w} (h : ¬ y = 0#w) : (x / y = 0#w) = (x < y) := by
  have := ne_zero_pos h
  rw [← BitVec.toNat_inj, BitVec.toNat_udiv, BitVec.lt_def, eq_iff_iff]
  simp [Nat.div_eq_zero_iff]; omega

theorem umulh_eq_zero (x y : BitVec w) :
    (((x.setWidth (2 * w) * y.setWidth (2 * w)) >>> w).setWidth w = 0#w) = (x.toNat * y.toNat < 2 ^ w) := by
  have wide : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [← Nat.pow_add]; congr 1; omega
  have pos := Nat.two_pow_pos w
  have product : x.toNat * y.toNat < 2 ^ w * 2 ^ w := Nat.mul_lt_mul'' x.isLt y.isLt
  have fits : ∀ z : BitVec w, z.toNat % 2 ^ (2 * w) = z.toNat := fun z =>
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le z.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [← BitVec.toNat_inj, eq_iff_iff]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul, fits, BitVec.toNat_ofNat, Nat.zero_mod,
    Nat.shiftRight_eq_div_pow]
  rw [wide, Nat.mod_eq_of_lt product, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul product), Nat.div_eq_zero_iff]
  omega

theorem le_ones_div (x : BitVec w) {y : BitVec w} (h : ¬ y = 0#w) :
    (x ≤ BitVec.allOnes w / y) = (x.toNat * y.toNat < 2 ^ w) := by
  have := ne_zero_pos h; have pos := Nat.two_pow_pos w
  rw [BitVec.le_def, BitVec.toNat_udiv, BitVec.toNat_allOnes, Nat.le_div_iff_mul_le this, eq_iff_iff]; omega
theorem ones_div_lt (x : BitVec w) {y : BitVec w} (h : ¬ y = 0#w) :
    (BitVec.allOnes w / y < x) = (2 ^ w ≤ x.toNat * y.toNat) := by
  rw [← BitVec.not_le, le_ones_div x h, Nat.not_lt]

/-! ### Comparisons of shifts -/

/-- The bits that a shift there and back keeps were not cut. -/
theorem shl_exact {b : BitVec w} {n : Nat} (h : b <<< n >>> n = b) : (b <<< n).toNat = b.toNat * 2 ^ n := by
  have h := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] at h ⊢
  refine Nat.le_antisymm (Nat.mod_le ..) ?_
  calc b.toNat * 2 ^ n = b.toNat * 2 ^ n % 2 ^ w / 2 ^ n * 2 ^ n := by rw [h]
    _ ≤ _ := Nat.div_mul_le_self ..

theorem lsr_lt (x : BitVec w) {b : BitVec w} {n : Nat} (h : b <<< n >>> n = b) : (x >>> n < b) = (x < b <<< n) := by
  rw [BitVec.lt_def, BitVec.lt_def, shl_exact h, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)]

theorem lsr_zero (x : BitVec w) (W : Word w) {n : Nat} (h : n < w) : (x >>> n = 0#w) = (x < 1#w <<< n) := by
  have := W.least
  have small : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  have fits : 2 ^ n < 2 ^ w := Nat.pow_lt_pow_right (by decide) h
  rw [← BitVec.toNat_inj, BitVec.lt_def, eq_iff_iff]
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, small,
    Nat.shiftLeft_eq, Nat.one_mul, Nat.zero_mod, Nat.mod_eq_of_lt fits]
  exact Nat.div_eq_zero_iff_lt (Nat.two_pow_pos n)

/-- The same with a sign. -/
theorem shl_exact_int {b : BitVec w} {n : Nat} (low : n < w) (h : (b <<< n).sshiftRight n = b) :
    (b <<< n).toInt = b.toInt * 2 ^ n := by
  have h := congrArg BitVec.toInt h
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow] at h
  have whole : ((2 ^ n : Nat) : Int) ∣ (b <<< n).toInt := by
    have cut : (2 ^ n : Nat) ∣ (2 ^ w : Nat) := Nat.pow_dvd_pow 2 (by omega)
    have nat : (2 ^ n : Nat) ∣ (b <<< n).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      exact (Nat.dvd_mod_iff cut).2 (Nat.dvd_mul_left ..)
    rw [BitVec.toInt_eq_toNat_cond]
    split
    · exact Int.ofNat_dvd.2 nat
    · exact Int.dvd_sub (Int.ofNat_dvd.2 nat) (Int.ofNat_dvd.2 cut)
  have := Int.ediv_mul_cancel whole
  rw [h] at this
  simpa using this.symm

theorem asr_lt (x : BitVec w) {b : BitVec w} {n : Nat} (low : n < w) (h : (b <<< n).sshiftRight n = b) :
    (x.sshiftRight n).slt b = x.slt (b <<< n) := by
  have pos : (0 : Int) < 2 ^ n := by exact_mod_cast Nat.two_pow_pos n
  rw [BitVec.slt_eq_decide, BitVec.slt_eq_decide, shl_exact_int low h, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  simpa using Int.ediv_lt_iff_lt_mul pos

/-! ### Bits -/

theorem ones_bits (n : Nat) : (BitVec.allOnes w >>> n).toNat = 2 ^ (w - n) - 1 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_allOnes, Nat.shiftRight_eq_div_pow]
  have pos := Nat.two_pow_pos n
  by_cases h : n ≤ w
  · have e : 2 ^ w = 2 ^ (w - n) * 2 ^ n := by rw [← Nat.pow_add]; congr 1; omega
    have one := Nat.two_pow_pos (w - n)
    rw [e]
    refine Nat.div_eq_of_lt_le ?_ ?_
    · rw [Nat.sub_mul]; omega
    · rw [Nat.sub_add_cancel one]
      have := Nat.mul_pos one pos
      omega
  · rw [show w - n = 0 by omega, Nat.div_eq_of_lt]
    have := Nat.pow_lt_pow_right (a := 2) (by omega) (show w < n by omega)
    have := Nat.two_pow_pos w
    omega

/-- A number below 2^(w-n) has no bit from there on. -/
theorem no_high {b : BitVec w} {n i : Nat} (h : b ≤ BitVec.allOnes w >>> n) (high : w - n ≤ i) : b.getLsbD i = false := by
  rw [BitVec.le_def, ones_bits] at h
  have := Nat.two_pow_pos (w - n)
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) high))

/-- Shifts there and back that a mask follows. -/
theorem lsr_and_shl (x b : BitVec w) (n : Nat) : (x <<< n &&& b) >>> n = x &&& b >>> n := by
  ext i hi
  simp only [BitVec.getElem_ushiftRight, BitVec.getElem_and, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
  by_cases top : n + i < w
  · simp [top, show ¬ n + i < n by omega, BitVec.getLsbD_eq_getElem hi]
  · simp [BitVec.getLsbD_of_ge b (n + i) (by omega)]

theorem field_from (x b : BitVec w) {a c : BitVec w} (h : a < c ∧ c.toNat < w) :
    x >>> ((c - a).toNat % w) &&& b >>> (c.toNat % w) = (x <<< (a.toNat % w) &&& b) >>> (c.toNat % w) := by
  obtain ⟨less, fits⟩ := h
  rw [BitVec.lt_def] at less
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (by omega)), Nat.mod_eq_of_lt (by omega : c.toNat - a.toNat < w), Nat.mod_eq_of_lt fits,
    Nat.mod_eq_of_lt (by omega : a.toNat < w)]
  ext i hi
  simp only [BitVec.getElem_ushiftRight, BitVec.getElem_and, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
  by_cases top : c.toNat + i < w
  · simp [top, show ¬ c.toNat + i < a.toNat by omega, show c.toNat + i - a.toNat = c.toNat - a.toNat + i by omega]
  · simp [BitVec.getLsbD_of_ge b (c.toNat + i) (by omega)]

theorem asr_shl_and (x : BitVec w) {b : BitVec w} {n : Nat} (h : b ≤ BitVec.allOnes w >>> n) :
    (x <<< n).sshiftRight n &&& b = x &&& b := by
  ext i hi
  rw [BitVec.getElem_and, BitVec.getElem_and, BitVec.getElem_sshiftRight]
  by_cases top : n + i < w
  · simp [top, show ¬ n + i < n by omega]
  · have := no_high h (show w - n ≤ i by omega)
    rw [BitVec.getLsbD_eq_getElem hi] at this
    simp [this]

theorem shl_asr_shl (x : BitVec w) {n m : Nat} (h : n ≤ m) : (x <<< n).sshiftRight n <<< m = x <<< m := by
  ext i hi
  rw [BitVec.getElem_shiftLeft, BitVec.getElem_shiftLeft]
  by_cases low : i < m
  · simp [low]
  · simp only [low, decide_false, Bool.not_false, Bool.true_and]
    simp [BitVec.getElem_sshiftRight, show n + (i - m) < w by omega, show ¬ n + (i - m) < n by omega]

theorem shl_asr (x : BitVec w) (n : Nat) : x.sshiftRight n <<< n = x &&& BitVec.allOnes w <<< n := by
  ext i hi
  rw [BitVec.getElem_shiftLeft, BitVec.getElem_and, BitVec.getElem_shiftLeft]
  by_cases low : i < n
  · simp [low]
  · simp [low, BitVec.getElem_sshiftRight, show n + (i - n) = i by omega, hi]

theorem neg_one : -1#w = BitVec.allOnes w := BitVec.neg_one_eq_allOnes
theorem zero_sub_one : 0#w - 1#w = BitVec.allOnes w := by rw [BitVec.zero_sub, neg_one]
theorem and_and_not (x a : BitVec w) : x &&& a &&& ~~~a = 0#w := by
  ext i hi; simp

theorem lsr_keeps (x : BitVec w) {b : BitVec w} {n : Nat} (h : b &&& BitVec.allOnes w >>> n = BitVec.allOnes w >>> n) :
    x >>> n &&& b = x >>> n := by
  have : x >>> n = x >>> n &&& BitVec.allOnes w >>> n := by rw [← BitVec.ushiftRight_and_distrib, BitVec.and_allOnes]
  rw [this, BitVec.and_assoc, BitVec.and_comm _ b, h]
theorem shl_keeps (x : BitVec w) {b : BitVec w} {n : Nat} (h : b &&& BitVec.allOnes w <<< n = BitVec.allOnes w <<< n) :
    x <<< n &&& b = x <<< n := by
  have : x <<< n = x <<< n &&& BitVec.allOnes w <<< n := by rw [← BitVec.shiftLeft_and_distrib, BitVec.and_allOnes]
  rw [this, BitVec.and_assoc, BitVec.and_comm _ b, h]
theorem shl_clears (x : BitVec w) {b : BitVec w} {n : Nat} (h : b &&& BitVec.allOnes w <<< n = 0#w) :
    x <<< n &&& b = 0#w := by
  have : x <<< n = x <<< n &&& BitVec.allOnes w <<< n := by rw [← BitVec.shiftLeft_and_distrib, BitVec.and_allOnes]
  rw [this, BitVec.and_assoc, BitVec.and_comm _ b, h, BitVec.and_zero]

theorem or_and_apart (x : BitVec w) {a b : BitVec w} (h : a &&& b = 0#w) : (x ||| a) &&& b = x &&& b := by
  have : (x ||| a) &&& b = (x &&& b) ||| (a &&& b) := by
    ext i hi; simp; cases x[i] <;> cases a[i] <;> cases b[i] <;> rfl
  rw [this, h, BitVec.or_zero]
theorem xor_and_apart (x : BitVec w) {a b : BitVec w} (h : a &&& b = 0#w) : (x ^^^ a) &&& b = x &&& b := by
  have : (x ^^^ a) &&& b = (x &&& b) ^^^ (a &&& b) := by
    ext i hi; simp; cases x[i] <;> cases a[i] <;> cases b[i] <;> rfl
  rw [this, h, BitVec.xor_zero]
/-- Where no bit is in both, nothing is carried. -/
theorem or_apart (x : BitVec w) {a b : BitVec w} (h : a &&& b = 0#w) : x &&& a ||| b = (x &&& a) + b := by
  rw [BitVec.add_eq_or_of_and_eq_zero]
  rw [BitVec.and_assoc, h, BitVec.and_zero]
theorem and_or_whole (x : BitVec w) {a b : BitVec w} (h : a ||| b = BitVec.allOnes w) : x &&& a ||| b = x ||| b := by
  ext i hi
  have := congrArg (·.getLsbD i) h
  simp [hi] at this ⊢
  cases x[i] <;> simp_all

/-! ### From one end to another -/

/-- Between two ends, both included. Below the first end the distance goes around, and is more than from end to end. -/
theorem within {a b : BitVec w} (x : BitVec w) (h : b.toNat ≤ a.toNat) : (x - b ≤ a - b) = (b ≤ x ∧ x ≤ a) := by
  have := a.isLt; have := b.isLt; have := x.isLt
  have ends : (a - b).toNat = a.toNat - b.toNat := BitVec.toNat_sub_of_le h
  apply propext
  rw [BitVec.le_def, BitVec.le_def, BitVec.le_def, ends]
  by_cases c : b.toNat ≤ x.toNat
  · rw [BitVec.toNat_sub_of_le c]; omega
  · rw [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega)]; omega

/-- And the opposite. -/
theorem beyond {a b : BitVec w} (x : BitVec w) (h : b.toNat ≤ a.toNat) : (a - b < x - b) = (x < b ∨ a < x) := by
  have := within x h
  simp only [BitVec.le_def, BitVec.lt_def] at this ⊢
  apply propext
  have := this.to_iff
  omega

/-! ### Conditions, on the numbers that the words stand for -/

theorem toNat_width_sub_one (W : Word w) : (BitVec.ofNat w w - 1#w).toNat = w - 1 := by
  have := W.least; have fits := @width_fits w
  rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ w)]; omega)]
  simp [Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ w)]

theorem next_said (W : Word w) (a : BitVec w) : (a < BitVec.ofNat w w - 1#w) = (a.toNat + 1 < w) := by
  rw [BitVec.lt_def, toNat_width_sub_one W]; apply propext; omega

theorem last_said (W : Word w) (a : BitVec w) : (a = BitVec.ofNat w w - 1#w) = (a.toNat = w - 1) := by
  rw [← BitVec.toNat_inj, toNat_width_sub_one W]

theorem sum_said (W : Word w) (a b : BitVec w) :
    (a.toNat < w ∧ b < BitVec.ofNat w w - a) = (a.toNat + b.toNat < w) := by
  have := W.least; have fits := @width_fits w
  apply propext
  constructor
  · intro ⟨h, g⟩
    rw [BitVec.lt_def, BitVec.toNat_sub_of_le (by simp [BitVec.le_def, Nat.mod_eq_of_lt fits]; omega)] at g
    simp [Nat.mod_eq_of_lt fits] at g; omega
  · intro h
    refine ⟨by omega, ?_⟩
    rw [BitVec.lt_def, BitVec.toNat_sub_of_le (by simp [BitVec.le_def, Nat.mod_eq_of_lt fits]; omega)]
    simp [Nat.mod_eq_of_lt fits]; omega

theorem sum_fits_word (W : Word w) {a b : BitVec w} (h : a.toNat < w ∧ b.toNat < w) : (a + b).toNat = a.toNat + b.toNat := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 4 := ⟨w - 4, by have := W.least; omega⟩
  have := @width_fits k
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by rw [Nat.pow_add]; omega)]

theorem past_said (W : Word w) (a b : BitVec w) : ((a.toNat < w ∧ b.toNat < w) ∧ BitVec.ofNat w w ≤ a + b) =
    (a.toNat < w ∧ b.toNat < w ∧ w ≤ a.toNat + b.toNat) := by
  refine propext (Iff.trans (and_congr_right fun h => ?_) and_assoc)
  rw [width_le, sum_fits_word W h]

theorem whole_said (W : Word w) (a b : BitVec w) : ((a.toNat < w ∧ b.toNat < w) ∧ a + b = BitVec.ofNat w w) =
    (a.toNat < w ∧ b.toNat < w ∧ a.toNat + b.toNat = w) := by
  refine propext (Iff.trans (and_congr_right fun h => ?_) and_assoc)
  rw [← BitVec.toNat_inj, sum_fits_word W h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt width_fits]

/-- The greatest number of half a word, less a number that fits there. -/
theorem half_said (W : Word w) (a : BitVec w) {c : BitVec w} (h : c.toNat < 2 ^ (w / 2)) :
    (a ≤ BitVec.allOnes w >>> ((BitVec.ofNat w w >>> ((1#w).toNat % w)).toNat % w) - c) = (a.toNat + c.toNat < 2 ^ (w / 2)) := by
  have least := W.least
  have one : (1#w).toNat = 1 := by simp [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega : w ≠ 0))]
  have half : (BitVec.ofNat w w >>> ((1#w).toNat % w)).toNat % w = w / 2 := by
    rw [one, Nat.mod_eq_of_lt (by omega : 1 < w), BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt width_fits,
      Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.mod_eq_of_lt (by omega)]
  have even : w - w / 2 = w / 2 := by
    obtain ⟨k, e⟩ := W.pow
    cases k with
    | zero => omega
    | succ k => rw [Nat.pow_succ] at e; omega
  have most : (BitVec.allOnes w >>> (w / 2)).toNat = 2 ^ (w / 2) - 1 := by rw [ones_bits, even]
  rw [half, BitVec.le_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, most]; omega), most]
  apply propext; omega

theorem product_said (n c m k : Nat) : (n < k ∧ n % k + c < m) = (n < k ∧ n + c < m) :=
  propext (and_congr_right fun h => by rw [Nat.mod_eq_of_lt h])

/-- A keeps all bits that a shift by n does not drop. -/
theorem high_kept (a : BitVec w) (n : Nat) :
    (n < w ∧ a >>> (n % w) = BitVec.allOnes w >>> (n % w)) = (n < w ∧ (~~~a) >>> n = 0#w) := by
  apply propext
  refine and_congr_right fun h => ?_
  rw [Nat.mod_eq_of_lt h]
  constructor <;> intro g <;> ext i hi <;> have g := congrArg (·.getLsbD i) g <;> simp at g ⊢ <;> grind

theorem low_kept (a : BitVec w) (n : Nat) :
    (n < w ∧ a <<< (n % w) = BitVec.allOnes w <<< (n % w)) = (n < w ∧ (~~~a) <<< n = 0#w) := by
  apply propext
  refine and_congr_right fun h => ?_
  rw [Nat.mod_eq_of_lt h]
  constructor <;> intro g <;> ext i hi <;> have g := congrArg (·.getLsbD i) g <;> simp at g ⊢ <;> grind

theorem below_said (b : BitVec w) (n : Nat) :
    (n < w ∧ b ≤ BitVec.allOnes w >>> (n % w)) = (n < w ∧ b ≤ BitVec.allOnes w >>> n) :=
  propext (and_congr_right fun h => by rw [Nat.mod_eq_of_lt h])

/-! ### The tactic -/

/-- Proves `∀ w, Word w → r.Holds w` for a line `r` of the table. It unfolds the meaning of both sides, rewrites
with the facts above, and leaves the arithmetic to `grind`. -/
macro "rule" : tactic => `(tactic| (
  intro w W e g v h
  obtain ⟨x, y, z, A, B, C⟩ := e
  have least := W.least; have most := W.most; have fits := @width_fits w; have two : 1 < w := by omega
  have one := one_ne W; have ones := ones_ne W; have top := ones_msb W
  simp only [Rule.applies] at g
  try simp only [Term.eval, Leaf.eval, Op.eval, flag, shl_count, lsr_count, asr_count, bind, pure, Option.bind_some, Option.getD_some, ne_eq,
    flag_and, flag_holds W, Decidable.not_not] at g
  try simp only [lt_width] at g
  try simp only [pow2_said, next_said W, last_said W, sum_said W, past_said W, whole_said W, high_kept, low_kept, below_said] at g
  -- The counts of the condition are below the width.
  try have a_lt : A.toNat < w := by omega
  try have b_lt : B.toNat < w := by omega
  simp only [Term.eval, Leaf.eval, Op.eval, field, flag, lane, Turns, shl_count, lsr_count, asr_count, BitVec.shiftLeft_eq',
    BitVec.ushiftRight_eq', BitVec.sshiftRight', toNat_count, bind, pure,
    Option.bind_some, Option.bind_eq_some_iff, Option.ite_none_left_eq_some, Option.ite_none_right_eq_some,
    Option.some.injEq] at h ⊢
  -- What the left side needs to have a value, such as a divisor that is not 0.
  try simp only [and_assoc, exists_and_left, exists_eq_left'] at h
  try obtain ⟨needs, h⟩ := h
  -- A sum that has to fit in a field, once the left side has said that C does.
  try simp only [umulh_eq_zero, half_said W _ needs] at g
  try simp only [umulh_eq_zero, half_said W _ h.1, BitVec.toNat_mul, product_said] at g
  -- `f` is 0 or 1, and `m` is 0 or all ones.
  try rcases needs with rfl | rfl
  -- A field that starts at A, taken from C.
  all_goals try simp only [field_from _ _ g]
  -- A question about both ends of a range.
  all_goals try (simp only [within (a := A) (b := B) _ g, beyond (a := A) (b := B) _ g, flag_and, flag_or]; done)
  all_goals try simp_all [and_count W, asr_all _ W, lsr_top _ W, asr_twice, sum_fits, last_fits W, and_sign, lt_sign, smax_lt, slt_zero, sle_not, Nat.mod_eq_of_lt, Nat.pos_iff_ne_zero, Nat.mod_lt _ (Nat.zero_lt_of_lt two), shl_twice, lsr_twice, lsr_drops, shl_drops, sub_and, put_back,
    toNat_last _ W, count_cut W, counts_fit W, sum_count, lt_width, width_le, last_le W, asr_over _ W,
    add_lt, add_lt', le_add, not_lt, le_not, lt_add, add_le, ones_sub, lt_sub, sub_le,
    div_zero, umulh_eq_zero, le_ones_div, ones_div_lt, lsr_lt, lsr_zero _ W, asr_lt,
    lsr_and_shl, asr_shl_and, shl_asr_shl, shl_asr, neg_one, zero_sub_one, and_and_not, lsr_keeps, shl_keeps, shl_clears,
    or_and_apart, xor_and_apart, and_or_whole,
    self_add, smulh_zero, umulh_one, umulh_pow2 _ W, mul_pow2, div_pow2, mod_pow2, high_zero, and_lt, and_lt_word, and_le, not_lt_and,
    low8_mask, low16_mask, low32_mask,
    half_fits, field_cut, BitVec.add_assoc, or_and_right, and_assoc]
  all_goals try grind))

end BlazeIr
