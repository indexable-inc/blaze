/-!
# BlazeCrypto.ConstTime — Formally Verified Constant-Time Bitvector Primitives

Machine-checked functional-equivalence proofs for branch-free constant-time masking,
selection, equality, unsigned less-than, and conditional swap primitives matching
Blaze's `#![no_std]` `crates/blaze-pqc/src/ct.rs` and `crates/blaze-pqc/src/x25519.rs`:

- `ct_select_eq_ite`: `(a &&& ~~~mask) ||| (b &&& mask) = if cond then b else a`
  (width-polymorphic `BitVec w`, plus `BitVec 64`, `BitVec 32`, `BitVec 8`, and `UInt8`)
- `ct_eq_u64_correct`: branchless `((x ^^^ y) ||| (0 - (x ^^^ y))) >>> 63` equality test
  `ctEq64 x y = true ↔ x = y` (plus `BitVec 32` & `BitVec 8`)
- `ct_lt_u64_correct`: branchless same-width unsigned less-than bit-trick `↔ x < y`
  AND `ct_lt_u64_widen_correct` matching `ct.rs::from_u64_lt`'s 128-bit borrow extraction
- `ct_cswap_correct` & `ct_cswap_fe_correct`: branchless XOR conditional swap used
  in the RFC 7748 X25519 Montgomery ladder

Every theorem is proved directly by algebraic bitvector reasoning in core Lean 4
(ZERO `bv_decide`, ZERO `native_decide`, ZERO `Lean.ofReduceBool`, ZERO `sorry` —
standard Lean 4 kernel axioms only).
-/

namespace BlazeCrypto.ConstTime

/-! ### Helper Bitvector Lemmas (Width-Polymorphic, Pure Kernel Proofs) -/

private theorem two_pow_pred_mul {w : Nat} (hw : 0 < w) :
    2 ^ w = 2 * 2 ^ (w - 1) := by
  have hw1 : w = (w - 1) + 1 := by omega
  conv => lhs; rw [hw1, Nat.pow_succ, Nat.mul_comm]

/-- For `v : BitVec w` (`w > 0`), `v.toNat / 2^(w - 1)` is `1` iff `2^(w - 1) ≤ v.toNat`, else `0`. -/
private theorem toNat_div_msb {w : Nat} (hw : 0 < w) (v : BitVec w) :
    v.toNat / 2 ^ (w - 1) = if 2 ^ (w - 1) ≤ v.toNat then 1 else 0 := by
  have hlt : v.toNat < 2 ^ w := v.isLt
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := two_pow_pred_mul hw
  have hpos : 0 < 2 ^ (w - 1) := Nat.pow_pos (by omega)
  by_cases hge : 2 ^ (w - 1) ≤ v.toNat
  · simp only [hge, ↓reduceIte]
    rw [Nat.div_eq_sub_div hpos hge]
    have hrem : v.toNat - 2 ^ (w - 1) < 2 ^ (w - 1) := by omega
    rw [Nat.div_eq_of_lt hrem]
  · simp only [hge, ↓reduceIte]
    exact Nat.div_eq_of_lt (by omega)

/-- The MSB `v.getLsbD (w - 1)` is `true` iff `2^(w - 1) ≤ v.toNat`. -/
private theorem getLsbD_msb_iff {w : Nat} (hw : 0 < w) (v : BitVec w) :
    v.getLsbD (w - 1) = decide (2 ^ (w - 1) ≤ v.toNat) := by
  rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, toNat_div_msb hw v]
  by_cases hge : 2 ^ (w - 1) ≤ v.toNat <;> simp [hge]

/-- For any `w > 0`, shifting right by `w - 1` extracts the most-significant bit into bit 0. -/
private theorem msb_shift_eq {w : Nat} (hw : 0 < w) (v : BitVec w) :
    v >>> (w - 1) = if v.getLsbD (w - 1) then 1 else 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_div_msb hw v, getLsbD_msb_iff hw v]
  have hge2 : 1 < 2 ^ w := by
    have hpow := two_pow_pred_mul hw
    have hpos : 0 < 2 ^ (w - 1) := Nat.pow_pos (by omega)
    omega
  by_cases hge : 2 ^ (w - 1) ≤ v.toNat
  · simp [hge, Nat.mod_eq_of_lt hge2]
  · simp [hge]

private theorem bitvec_eq_of_xor_eq_zero {w : Nat} {x y : BitVec w} (h : x ^^^ y = 0) :
    x = y := by
  have h1 := congrArg (· ^^^ y) h
  simpa [BitVec.xor_assoc] using h1

/-! ### Constant-Time Masks & Branchless Selection -/

/-- All-ones (`0xFF...FF`) when `cond = true`, all-zeros (`0`) when `cond = false`. -/
def ctMask {w : Nat} (cond : Bool) : BitVec w :=
  if cond then BitVec.allOnes w else 0

/-- Arithmetic mask expansion `0 - b` (`0u64.wrapping_sub(bit)` in `ct.rs` & `x25519.rs`). -/
def ctMaskFromBit {w : Nat} (b : BitVec w) : BitVec w :=
  0 - b

theorem ctMaskFromBit_zero {w : Nat} :
    ctMaskFromBit (0 : BitVec w) = 0 := by
  simp [ctMaskFromBit]

theorem ctMaskFromBit_one {w : Nat} :
    ctMaskFromBit (1 : BitVec w) = BitVec.allOnes w := by
  apply BitVec.eq_of_toNat_eq
  cases w with
  | zero => simp [ctMaskFromBit]
  | succ n =>
    simp [ctMaskFromBit, BitVec.toNat_allOnes]

theorem ctMaskFromBit_eq_ctMask {w : Nat} (cond : Bool) :
    ctMaskFromBit (if cond then (1 : BitVec w) else 0) = ctMask cond := by
  cases cond
  · exact ctMaskFromBit_zero
  · exact ctMaskFromBit_one

/-- Branchless constant-time select: `(a &&& ~~~mask) ||| (b &&& mask)`. -/
def ctSelect {w : Nat} (cond : Bool) (a b : BitVec w) : BitVec w :=
  let mask := ctMask cond
  (a &&& ~~~mask) ||| (b &&& mask)

/-- Width-polymorphic constant-time select equivalence for ALL bitvector widths `w`. -/
theorem ct_select_eq_ite {w : Nat} (cond : Bool) (a b : BitVec w) :
    let mask := ctMask cond
    (a &&& ~~~mask) ||| (b &&& mask) = if cond then b else a := by
  cases cond <;> simp [ctMask]

theorem ct_select_u64_eq_ite (cond : Bool) (a b : BitVec 64) :
    ctSelect cond a b = if cond then b else a :=
  ct_select_eq_ite cond a b

theorem ct_select_u32_eq_ite (cond : Bool) (a b : BitVec 32) :
    ctSelect cond a b = if cond then b else a :=
  ct_select_eq_ite cond a b

theorem ct_select_u8_bv_eq_ite (cond : Bool) (a b : BitVec 8) :
    ctSelect cond a b = if cond then b else a :=
  ct_select_eq_ite cond a b

/-- `UInt8` constant-time byte selection (`crates/blaze-pqc/src/ct.rs::select_u8`). -/
def ctSelectUInt8 (cond : Bool) (a b : UInt8) : UInt8 :=
  let mask : UInt8 := if cond then 0xFF else 0x00
  (a &&& ~~~mask) ||| (b &&& mask)

theorem ct_select_uint8_eq_ite (cond : Bool) (a b : UInt8) :
    ctSelectUInt8 cond a b = if cond then b else a := by
  cases cond
  · apply UInt8.eq_of_toBitVec_eq
    simp [ctSelectUInt8]
  · apply UInt8.eq_of_toBitVec_eq
    simpa [ctSelectUInt8, ctMask] using ct_select_eq_ite true a.toBitVec b.toBitVec

/-! ### Branchless Nonzero & Constant-Time Equality (`ct.rs::from_u64_nz`, `from_u64_eq`) -/

/-- Branchless nonzero detector (`crates/blaze-pqc/src/ct.rs::from_u64_nz`):
`((x ||| (0 - x)) >>> (w - 1))` equals `1` iff `x ≠ 0`, else `0`. -/
def ctNzBit {w : Nat} (x : BitVec w) : BitVec w :=
  (x ||| (0 - x)) >>> (w - 1)

theorem ctNzBit_correct {w : Nat} (hw : 0 < w) (x : BitVec w) :
    ctNzBit x = if x = 0 then 0 else 1 := by
  unfold ctNzBit
  rw [msb_shift_eq hw, BitVec.getLsbD_or, getLsbD_msb_iff hw, getLsbD_msb_iff hw]
  have hlt : x.toNat < 2 ^ w := x.isLt
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := two_pow_pred_mul hw
  have hpos : 0 < 2 ^ (w - 1) := Nat.pow_pos (by omega)
  by_cases hx0 : x = 0
  · subst hx0
    have hsub0 : (0 : BitVec w) - 0 = 0 := by simp
    have h0n : (0 : BitVec w).toNat = 0 := by simp
    have hnot : ¬ (2 ^ (w - 1) ≤ (0 : BitVec w).toNat) := by
      rw [h0n]
      omega
    rw [hsub0]
    simp only [hnot, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  · have hxpos : 0 < x.toNat := by
      cases hxn : x.toNat with
      | zero =>
        exfalso
        apply hx0
        apply BitVec.eq_of_toNat_eq
        simpa using hxn
      | succ k => omega
    have hneg : (0 - x).toNat = 2 ^ w - x.toNat := by
      have h0n : (0 : BitVec w).toNat = 0 := by simp
      rw [BitVec.toNat_sub, h0n, Nat.add_zero]
      exact Nat.mod_eq_of_lt (by omega)
    have hor : 2 ^ (w - 1) ≤ x.toNat ∨ 2 ^ (w - 1) ≤ (0 - x).toNat := by
      omega
    rcases hor with h1 | h2
    · simp only [hx0, decide_eq_true h1, Bool.true_or, ↓reduceIte]
    · simp only [hx0, decide_eq_true h2, Bool.or_true, ↓reduceIte]

/-- Branchless 64-bit constant-time equality (`crates/blaze-pqc/src/ct.rs::from_u64_eq`). -/
def ctEq64 (x y : BitVec 64) : Bool :=
  (ctNzBit (x ^^^ y) ^^^ 1) == 1

/-- Branchless 32-bit constant-time equality (`crates/blaze-pqc/src/ct.rs::from_u32_eq`). -/
def ctEq32 (x y : BitVec 32) : Bool :=
  (ctNzBit (x ^^^ y) ^^^ 1) == 1

/-- Branchless 8-bit constant-time equality (`crates/blaze-pqc/src/ct.rs::from_u8_eq`). -/
def ctEq8 (x y : BitVec 8) : Bool :=
  (ctNzBit (x ^^^ y) ^^^ 1) == 1

private theorem ct_eq_bit_iff {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    ((ctNzBit (x ^^^ y) ^^^ 1) == 1) = true ↔ x = y := by
  rw [ctNzBit_correct hw]
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hxor : x ^^^ y ≠ 0 := fun h0 => hxy (bitvec_eq_of_xor_eq_zero h0)
    have hne01 : (0 : BitVec w) ≠ 1 := by
      intro h
      have hnat := congrArg BitVec.toNat h
      have hpow := two_pow_pred_mul hw
      have hpos : 0 < 2 ^ (w - 1) := Nat.pow_pos (by omega)
      have h0n : (0 : BitVec w).toNat = 0 := by simp
      have h1n : (1 : BitVec w).toNat = 1 % 2 ^ w := by simp
      rw [h0n, h1n, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ w)] at hnat
      omega
    simp only [hxor, ↓reduceIte, BitVec.xor_self, beq_iff_eq, hxy, iff_false]
    exact hne01

theorem ct_eq_u64_correct (x y : BitVec 64) :
    ctEq64 x y = true ↔ x = y :=
  ct_eq_bit_iff (by decide) x y

theorem ct_eq_u32_correct (x y : BitVec 32) :
    ctEq32 x y = true ↔ x = y :=
  ct_eq_bit_iff (by decide) x y

theorem ct_eq_u8_correct (x y : BitVec 8) :
    ctEq8 x y = true ↔ x = y :=
  ct_eq_bit_iff (by decide) x y

/-! ### Branchless Unsigned Less-Than (`ct_lt_u64_correct` & `ct.rs::from_u64_lt`) -/

/-- Same-width branchless unsigned less-than bit-trick (Hacker's Delight / HACL* / BoringSSL):
extracts the borrow-out of `x - y` purely in `w`-bit registers without widening. -/
def ctLtBit {w : Nat} (x y : BitVec w) : BitVec w :=
  (x ^^^ ((x ^^^ y) ||| ((x - y) ^^^ y))) >>> (w - 1)

theorem ct_lt_bit_correct {w : Nat} (hw : 0 < w) (x y : BitVec w) :
    ctLtBit x y = if x < y then 1 else 0 := by
  unfold ctLtBit
  rw [msb_shift_eq hw]
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_xor]
  rw [getLsbD_msb_iff hw x, getLsbD_msb_iff hw y, getLsbD_msb_iff hw (x - y)]
  have hxlt : x.toNat < 2 ^ w := x.isLt
  have hylt : y.toNat < 2 ^ w := y.isLt
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := two_pow_pred_mul hw
  have hpos : 0 < 2 ^ (w - 1) := Nat.pow_pos (by omega)
  have hsub : (x - y).toNat = (2 ^ w - y.toNat + x.toNat) % 2 ^ w := BitVec.toNat_sub x y
  by_cases hxm : 2 ^ (w - 1) ≤ x.toNat <;> by_cases hym : 2 ^ (w - 1) ≤ y.toNat
  · by_cases hxy : x < y
    · have hxyn : x.toNat < y.toNat := hxy
      have hdm : 2 ^ (w - 1) ≤ (x - y).toNat := by
        rw [hsub, Nat.mod_eq_of_lt (by omega)]
        omega
      simp only [decide_eq_true hxm, decide_eq_true hym, decide_eq_true hdm, hxy,
        Bool.xor_self, Bool.false_or, Bool.xor_false, ↓reduceIte]
    · have hxyn : y.toNat ≤ x.toNat := by
        have : ¬ (x.toNat < y.toNat) := hxy
        omega
      have hdm : ¬ (2 ^ (w - 1) ≤ (x - y).toNat) := by
        rw [hsub]
        have heq : (2 ^ w - y.toNat + x.toNat) % 2 ^ w = x.toNat - y.toNat := by
          have h1 : 2 ^ w - y.toNat + x.toNat = (x.toNat - y.toNat) + 2 ^ w := by omega
          rw [h1, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [heq]
        omega
      simp only [decide_eq_true hxm, decide_eq_true hym, decide_eq_false hdm, hxy,
        Bool.xor_self, Bool.false_or, Bool.false_xor, Bool.false_eq_true, ↓reduceIte]
  · have hxy : ¬ (x < y) := by
      show ¬ (x.toNat < y.toNat)
      omega
    simp only [decide_eq_true hxm, decide_eq_false hym, hxy,
      Bool.xor_false, Bool.true_or, Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
  · have hxy : x < y := by
      show x.toNat < y.toNat
      omega
    simp only [decide_eq_false hxm, decide_eq_true hym, hxy,
      Bool.false_xor, Bool.true_or, ↓reduceIte]
  · by_cases hxy : x < y
    · have hxyn : x.toNat < y.toNat := hxy
      have hdm : 2 ^ (w - 1) ≤ (x - y).toNat := by
        rw [hsub, Nat.mod_eq_of_lt (by omega)]
        omega
      simp only [decide_eq_false hxm, decide_eq_false hym, decide_eq_true hdm, hxy,
        Bool.xor_self, Bool.false_or, Bool.xor_false, Bool.false_xor, ↓reduceIte]
    · have hxyn : y.toNat ≤ x.toNat := by
        have : ¬ (x.toNat < y.toNat) := hxy
        omega
      have hdm : ¬ (2 ^ (w - 1) ≤ (x - y).toNat) := by
        rw [hsub]
        have heq : (2 ^ w - y.toNat + x.toNat) % 2 ^ w = x.toNat - y.toNat := by
          have h1 : 2 ^ w - y.toNat + x.toNat = (x.toNat - y.toNat) + 2 ^ w := by omega
          rw [h1, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [heq]
        omega
      simp only [decide_eq_false hxm, decide_eq_false hym, decide_eq_false hdm, hxy,
        Bool.xor_self, Bool.false_or, Bool.false_eq_true, ↓reduceIte]

/-- Branchless 64-bit unsigned less-than (`ctLtBit`). -/
def ctLt64 (x y : BitVec 64) : Bool :=
  ctLtBit x y == 1

/-- Branchless 32-bit unsigned less-than (`ctLtBit`). -/
def ctLt32 (x y : BitVec 32) : Bool :=
  ctLtBit x y == 1

theorem ct_lt_u64_correct (x y : BitVec 64) :
    ctLt64 x y = true ↔ x < y := by
  unfold ctLt64
  rw [ct_lt_bit_correct (by decide)]
  by_cases h : x < y <;> simp [h]

theorem ct_lt_u32_correct (x y : BitVec 32) :
    ctLt32 x y = true ↔ x < y := by
  unfold ctLt32
  rw [ct_lt_bit_correct (by decide)]
  by_cases h : x < y <;> simp [h]

/-- Exact model of Blaze's `crates/blaze-pqc/src/ct.rs::from_u64_lt`:
128-bit zero-extended subtraction followed by MSB shift `>> 127`. -/
def ctLt64Widen (x y : BitVec 64) : Bool :=
  ((BitVec.zeroExtend 128 x - BitVec.zeroExtend 128 y) >>> 127) == 1

theorem ct_lt_u64_widen_correct (x y : BitVec 64) :
    ctLt64Widen x y = true ↔ x < y := by
  unfold ctLt64Widen
  rw [msb_shift_eq (w := 128) (by decide), getLsbD_msb_iff (w := 128) (by decide)]
  have hxlt : x.toNat < 2 ^ 64 := x.isLt
  have hylt : y.toNat < 2 ^ 64 := y.isLt
  have hzx : (BitVec.zeroExtend 128 x).toNat = x.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  have hzy : (BitVec.zeroExtend 128 y).toNat = y.toNat := by
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  have hsub : (BitVec.zeroExtend 128 x - BitVec.zeroExtend 128 y).toNat =
      (2 ^ 128 - y.toNat + x.toNat) % 2 ^ 128 := by
    rw [BitVec.toNat_sub, hzx, hzy]
  by_cases hxy : x < y
  · have hxyn : x.toNat < y.toNat := hxy
    have hdm : 2 ^ 127 ≤ (BitVec.zeroExtend 128 x - BitVec.zeroExtend 128 y).toNat := by
      rw [hsub, Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [decide_eq_true hdm, ↓reduceIte, beq_self_eq_true, hxy]
  · have hxyn : y.toNat ≤ x.toNat := by
      have : ¬ (x.toNat < y.toNat) := hxy
      omega
    have hdm : ¬ (2 ^ 127 ≤ (BitVec.zeroExtend 128 x - BitVec.zeroExtend 128 y).toNat) := by
      rw [hsub]
      have heq : (2 ^ 128 - y.toNat + x.toNat) % 2 ^ 128 = x.toNat - y.toNat := by
        have h1 : 2 ^ 128 - y.toNat + x.toNat = (x.toNat - y.toNat) + 2 ^ 128 := by omega
        rw [h1, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [heq]
      omega
    simp only [decide_eq_false hdm, Bool.false_eq_true, ↓reduceIte, hxy, iff_false]
    decide

/-! ### Branchless Conditional Swap (X25519 Montgomery Ladder `cswap`) -/

/-- Branchless XOR conditional swap (`crates/blaze-pqc/src/ct.rs::cswap_u64` &
`crates/blaze-pqc/src/x25519.rs::cswap`). -/
def ctCswap {w : Nat} (swap : Bool) (a b : BitVec w) : BitVec w × BitVec w :=
  let mask := ctMask swap
  let diff := mask &&& (a ^^^ b)
  (a ^^^ diff, b ^^^ diff)

/-- Width-polymorphic branchless conditional swap correctness:
returns `(b, a)` when `swap = true` and `(a, b)` when `swap = false`. -/
theorem ct_cswap_correct {w : Nat} (swap : Bool) (a b : BitVec w) :
    ctCswap swap a b = if swap then (b, a) else (a, b) := by
  cases swap
  · simp [ctCswap, ctMask]
  · simp only [ctCswap, ctMask, ↓reduceIte, BitVec.allOnes_and]
    apply Prod.ext
    · dsimp only
      rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    · dsimp only
      rw [BitVec.xor_comm a b, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem ct_cswap_u64_correct (swap : Bool) (a b : BitVec 64) :
    ctCswap swap a b = if swap then (b, a) else (a, b) :=
  ct_cswap_correct swap a b

theorem ct_cswap_involutive {w : Nat} (swap : Bool) (a b : BitVec w) :
    let (a', b') := ctCswap swap a b
    ctCswap swap a' b' = (a, b) := by
  rw [ct_cswap_correct]
  cases swap <;> simp [ct_cswap_correct]

/-- 5-limb X25519 Montgomery ladder field element tuple (`[u64; 5]`). -/
structure Fe64 where
  l0 : BitVec 64
  l1 : BitVec 64
  l2 : BitVec 64
  l3 : BitVec 64
  l4 : BitVec 64
  deriving DecidableEq, Repr

/-- Exact model of `crates/blaze-pqc/src/x25519.rs::cswap` over 5×64-bit limbs. -/
def ctCswapFe (swap : Bool) (a b : Fe64) : Fe64 × Fe64 :=
  let m := ctMaskFromBit (if swap then (1 : BitVec 64) else 0)
  let x0 := m &&& (a.l0 ^^^ b.l0)
  let x1 := m &&& (a.l1 ^^^ b.l1)
  let x2 := m &&& (a.l2 ^^^ b.l2)
  let x3 := m &&& (a.l3 ^^^ b.l3)
  let x4 := m &&& (a.l4 ^^^ b.l4)
  ( ⟨a.l0 ^^^ x0, a.l1 ^^^ x1, a.l2 ^^^ x2, a.l3 ^^^ x3, a.l4 ^^^ x4⟩
  , ⟨b.l0 ^^^ x0, b.l1 ^^^ x1, b.l2 ^^^ x2, b.l3 ^^^ x3, b.l4 ^^^ x4⟩ )

/-- Exact correctness of the 5-limb X25519 Montgomery ladder `cswap`. -/
theorem ct_cswap_fe_correct (swap : Bool) (a b : Fe64) :
    ctCswapFe swap a b = if swap then (b, a) else (a, b) := by
  unfold ctCswapFe
  rw [ctMaskFromBit_eq_ctMask]
  cases swap
  · simp [ctMask]
  · simp only [ctMask, ↓reduceIte, BitVec.allOnes_and]
    have h0 : a.l0 ^^^ (a.l0 ^^^ b.l0) = b.l0 := by
      rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    have h1 : a.l1 ^^^ (a.l1 ^^^ b.l1) = b.l1 := by
      rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    have h2 : a.l2 ^^^ (a.l2 ^^^ b.l2) = b.l2 := by
      rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    have h3 : a.l3 ^^^ (a.l3 ^^^ b.l3) = b.l3 := by
      rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    have h4 : a.l4 ^^^ (a.l4 ^^^ b.l4) = b.l4 := by
      rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    have g0 : b.l0 ^^^ (a.l0 ^^^ b.l0) = a.l0 := by
      rw [BitVec.xor_comm a.l0 b.l0, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    have g1 : b.l1 ^^^ (a.l1 ^^^ b.l1) = a.l1 := by
      rw [BitVec.xor_comm a.l1 b.l1, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    have g2 : b.l2 ^^^ (a.l2 ^^^ b.l2) = a.l2 := by
      rw [BitVec.xor_comm a.l2 b.l2, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    have g3 : b.l3 ^^^ (a.l3 ^^^ b.l3) = a.l3 := by
      rw [BitVec.xor_comm a.l3 b.l3, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    have g4 : b.l4 ^^^ (a.l4 ^^^ b.l4) = a.l4 := by
      rw [BitVec.xor_comm a.l4 b.l4, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    simp [h0, h1, h2, h3, h4, g0, g1, g2, g3, g4]

end BlazeCrypto.ConstTime
