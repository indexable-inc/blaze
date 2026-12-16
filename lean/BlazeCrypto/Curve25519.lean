/-!
# BlazeCrypto.Curve25519 — Formally Verified GF(2^255 - 19) 5x51-Bit Limb Arithmetic

Machine-checked Fiat-Crypto / HACL*-style verification of Blaze's `#![no_std]`
Curve25519 / Ed25519 / X25519 prime-field representation (`crates/blaze-ed25519/src/field.rs`
and `crates/blaze-pqc/src/x25519.rs`):

- Prime modulus `P = 2^255 - 19`
- 5-limb radix-`2^51` representation (`Limb5`) and integer interpretation `eval5`
- Exact carry-propagation soundness (`carry_eval_mod`, `carry_bounds`, `carry_no_u64_overflow`)
- Field addition, Ed25519 bias-protected subtraction (`16p`), scalar `× 19` / `× A24`,
  and full 5×5 schoolbook multiplication with `19`-folding (`mul5_eval_mod`, `mul5_bounds`)
- Canonical reduction `mod P` (`reduce_tight`, `reduce_lt_p`, `reduce_eq_mod`) with
  the two sequential carry passes used by X25519. Ed25519 uses a parallel carry
  before conditional subtraction, which need not produce tight limbs.

Zero `sorry`, zero Mathlib, standard Lean 4 kernel axioms only.
-/

namespace BlazeCrypto.Curve25519

/-- Radix per limb: `2^51`. -/
abbrev RADIX : Nat := 2 ^ 51

/-- Low 51-bit mask: `2^51 - 1`. -/
abbrev MASK51 : Nat := 2 ^ 51 - 1

/-- Curve25519 prime field modulus: `p = 2^255 - 19`. -/
abbrev P : Nat := 2 ^ 255 - 19

/-- RFC 7748 Montgomery ladder constant `a24 = (486662 - 2) / 4 = 121665`. -/
abbrev A24 : Nat := 121665

/-- 5-limb radix-`2^51` representation of an element of `GF(2^255 - 19)`. -/
structure Limb5 where
  l0 : Nat
  l1 : Nat
  l2 : Nat
  l3 : Nat
  l4 : Nat
  deriving DecidableEq, Repr

/-- Integer value represented by a 5-limb radix-`2^51` field element. -/
def eval5 (x : Limb5) : Nat :=
  x.l0 + x.l1 * 2 ^ 51 + x.l2 * 2 ^ 102 + x.l3 * 2 ^ 153 + x.l4 * 2 ^ 204

/-- Canonical limb bound: every limb strictly below `2^51`. -/
def Limb5.Tight (x : Limb5) : Prop :=
  x.l0 < 2 ^ 51 ∧ x.l1 < 2 ^ 51 ∧ x.l2 < 2 ^ 51 ∧ x.l3 < 2 ^ 51 ∧ x.l4 < 2 ^ 51

/-- Weakly reduced limb bound (`crates/blaze-ed25519/src/field.rs`): every limb `< 2^52`. -/
def Limb5.Weak (x : Limb5) : Prop :=
  x.l0 < 2 ^ 52 ∧ x.l1 < 2 ^ 52 ∧ x.l2 < 2 ^ 52 ∧ x.l3 < 2 ^ 52 ∧ x.l4 < 2 ^ 52

/-- Addition-chain input bound (`crates/blaze-ed25519/src/field.rs`): every limb `< 2^54`. -/
def Limb5.AddBound (x : Limb5) : Prop :=
  x.l0 < 2 ^ 54 ∧ x.l1 < 2 ^ 54 ∧ x.l2 < 2 ^ 54 ∧ x.l3 < 2 ^ 54 ∧ x.l4 < 2 ^ 54

/-- Every limb fits in an unsigned 64-bit machine word (`< 2^64`). -/
def Limb5.FitsU64 (x : Limb5) : Prop :=
  x.l0 < 2 ^ 64 ∧ x.l1 < 2 ^ 64 ∧ x.l2 < 2 ^ 64 ∧ x.l3 < 2 ^ 64 ∧ x.l4 < 2 ^ 64

/-- Wide accumulator bound (`crates/blaze-ed25519/src/field.rs::carry_wide`): every limb `< 2^121`. -/
def Limb5.FitsU121 (x : Limb5) : Prop :=
  x.l0 < 2 ^ 121 ∧ x.l1 < 2 ^ 121 ∧ x.l2 < 2 ^ 121 ∧ x.l3 < 2 ^ 121 ∧ x.l4 < 2 ^ 121

theorem p_pos : 0 < P := by
  decide

theorem two_pow_255_eq : 2 ^ 255 = P + 19 := by
  decide

theorem radix_pow5_mod_p : 2 ^ 255 % P = 19 := by
  decide

/-- Core reduction identity: folding a `2^255`-weighted carry into limb 0 scaled by `19`
preserves the residue modulo `p = 2^255 - 19`. -/
theorem fold_high_mod_p (lo hi : Nat) :
    (lo + hi * 2 ^ 255) % P = (lo + hi * 19) % P := by
  have h255 : 2 ^ 255 = P + 19 := two_pow_255_eq
  rw [h255]
  have hrewrite : lo + hi * (P + 19) = (lo + hi * 19) + hi * P := by
    rw [Nat.mul_add]
    omega
  rw [hrewrite, Nat.add_mul_mod_self_right]

/-! ### Carry Propagation (`carryPass`, `carryStep`, `carry`, `carriedParallel`) -/

/-- One sequential carry pass (`crates/blaze-pqc/src/x25519.rs::reduce_weak`):
propagates `l0 → l1 → l2 → l3 → l4` and wraps `l4 / 2^51` times `19` back into `l0`. -/
def carryPass (x : Limb5) : Limb5 :=
  let h1 := x.l1 + x.l0 / RADIX
  let r0 := x.l0 % RADIX
  let h2 := x.l2 + h1 / RADIX
  let r1 := h1 % RADIX
  let h3 := x.l3 + h2 / RADIX
  let r2 := h2 % RADIX
  let h4 := x.l4 + h3 / RADIX
  let r3 := h3 % RADIX
  let r0' := r0 + (h4 / RADIX) * 19
  let r4 := h4 % RADIX
  ⟨r0', r1, r2, r3, r4⟩

/-- Wide sequential carry pass with final `r0 → r1` carry
(`crates/blaze-ed25519/src/field.rs::carry_wide` & `crates/blaze-pqc/src/x25519.rs::mul`). -/
def carryStep (x : Limb5) : Limb5 :=
  let h1 := x.l1 + x.l0 / RADIX
  let r0 := x.l0 % RADIX
  let h2 := x.l2 + h1 / RADIX
  let r1 := h1 % RADIX
  let h3 := x.l3 + h2 / RADIX
  let r2 := h2 % RADIX
  let h4 := x.l4 + h3 / RADIX
  let r3 := h3 % RADIX
  let r0' := r0 + (h4 / RADIX) * 19
  let r4 := h4 % RADIX
  let r1' := r1 + r0' / RADIX
  let r0'' := r0' % RADIX
  ⟨r0'', r1', r2, r3, r4⟩

/-- Full two-pass carry propagation (`crates/blaze-pqc/src/x25519.rs::to_bytes`),
reducing any 64-bit-bounded 5-limb vector to strictly `< 2^51` limbs. -/
def carry (x : Limb5) : Limb5 :=
  carryPass (carryPass x)

/-- Parallel single-step carry (`crates/blaze-ed25519/src/field.rs::carried`). -/
def carriedParallel (x : Limb5) : Limb5 :=
  ⟨ x.l0 % RADIX + (x.l4 / RADIX) * 19
  , x.l1 % RADIX + x.l0 / RADIX
  , x.l2 % RADIX + x.l1 / RADIX
  , x.l3 % RADIX + x.l2 / RADIX
  , x.l4 % RADIX + x.l3 / RADIX ⟩

theorem carryPass_eval_mod (x : Limb5) :
    eval5 (carryPass x) % P = eval5 x % P := by
  dsimp only [carryPass, eval5, RADIX]
  let h1 := x.l1 + x.l0 / 2 ^ 51
  let h2 := x.l2 + h1 / 2 ^ 51
  let h3 := x.l3 + h2 / 2 ^ 51
  let h4 := x.l4 + h3 / 2 ^ 51
  have hlo :
      (x.l0 % 2 ^ 51 + h1 % 2 ^ 51 * 2 ^ 51 + h2 % 2 ^ 51 * 2 ^ 102 +
        h3 % 2 ^ 51 * 2 ^ 153 + h4 % 2 ^ 51 * 2 ^ 204) + (h4 / 2 ^ 51) * 2 ^ 255 =
      x.l0 + x.l1 * 2 ^ 51 + x.l2 * 2 ^ 102 + x.l3 * 2 ^ 153 + x.l4 * 2 ^ 204 := by
    omega
  have hlhs :
      x.l0 % 2 ^ 51 + h4 / 2 ^ 51 * 19 + h1 % 2 ^ 51 * 2 ^ 51 + h2 % 2 ^ 51 * 2 ^ 102 +
        h3 % 2 ^ 51 * 2 ^ 153 + h4 % 2 ^ 51 * 2 ^ 204 =
      (x.l0 % 2 ^ 51 + h1 % 2 ^ 51 * 2 ^ 51 + h2 % 2 ^ 51 * 2 ^ 102 +
        h3 % 2 ^ 51 * 2 ^ 153 + h4 % 2 ^ 51 * 2 ^ 204) + (h4 / 2 ^ 51) * 19 := by
    omega
  rw [hlhs, ← hlo, fold_high_mod_p]

theorem carryStep_eval_mod (x : Limb5) :
    eval5 (carryStep x) % P = eval5 x % P := by
  have hstep : eval5 (carryStep x) = eval5 (carryPass x) := by
    dsimp only [carryStep, carryPass, eval5, RADIX]
    omega
  rw [hstep, carryPass_eval_mod]

theorem carry_eval_mod (x : Limb5) :
    eval5 (carry x) % P = eval5 x % P := by
  unfold carry
  rw [carryPass_eval_mod, carryPass_eval_mod]

theorem carriedParallel_eval_mod (x : Limb5) :
    eval5 (carriedParallel x) % P = eval5 x % P := by
  dsimp only [carriedParallel, eval5, RADIX]
  have hlo :
      (x.l0 % 2 ^ 51 + (x.l1 % 2 ^ 51 + x.l0 / 2 ^ 51) * 2 ^ 51 +
        (x.l2 % 2 ^ 51 + x.l1 / 2 ^ 51) * 2 ^ 102 +
        (x.l3 % 2 ^ 51 + x.l2 / 2 ^ 51) * 2 ^ 153 +
        (x.l4 % 2 ^ 51 + x.l3 / 2 ^ 51) * 2 ^ 204) + (x.l4 / 2 ^ 51) * 2 ^ 255 =
      x.l0 + x.l1 * 2 ^ 51 + x.l2 * 2 ^ 102 + x.l3 * 2 ^ 153 + x.l4 * 2 ^ 204 := by
    omega
  have hlhs :
      x.l0 % 2 ^ 51 + x.l4 / 2 ^ 51 * 19 +
        (x.l1 % 2 ^ 51 + x.l0 / 2 ^ 51) * 2 ^ 51 +
        (x.l2 % 2 ^ 51 + x.l1 / 2 ^ 51) * 2 ^ 102 +
        (x.l3 % 2 ^ 51 + x.l2 / 2 ^ 51) * 2 ^ 153 +
        (x.l4 % 2 ^ 51 + x.l3 / 2 ^ 51) * 2 ^ 204 =
      (x.l0 % 2 ^ 51 + (x.l1 % 2 ^ 51 + x.l0 / 2 ^ 51) * 2 ^ 51 +
        (x.l2 % 2 ^ 51 + x.l1 / 2 ^ 51) * 2 ^ 102 +
        (x.l3 % 2 ^ 51 + x.l2 / 2 ^ 51) * 2 ^ 153 +
        (x.l4 % 2 ^ 51 + x.l3 / 2 ^ 51) * 2 ^ 204) + (x.l4 / 2 ^ 51) * 19 := by
    omega
  rw [hlhs, ← hlo, fold_high_mod_p]

/-- Every output limb of `carry x` is strictly below `2^51` (hence fits in `u64` with 13
headroom bits) for every 64-bit-bounded input `x`. -/
theorem carry_bounds (x : Limb5) (hx : x.FitsU64) : (carry x).Tight := by
  rcases hx with ⟨h0, h1, h2, h3, h4⟩
  dsimp only [carry, carryPass, Limb5.Tight, RADIX]
  omega

/-- Bounds before masking each sum in `carryPass`, including the high carry product.
The final sum is limb zero of the pass output. -/
def carryPassFits (x : Limb5) : Prop :=
  let h1 := x.l1 + x.l0 / RADIX
  let h2 := x.l2 + h1 / RADIX
  let h3 := x.l3 + h2 / RADIX
  let h4 := x.l4 + h3 / RADIX
  h1 < 2 ^ 64 ∧ h2 < 2 ^ 64 ∧ h3 < 2 ^ 64 ∧ h4 < 2 ^ 64 ∧
    (h4 / RADIX) * 19 < 2 ^ 64

/-- Both passes fit in 64 bits at every intermediate sum and product when
the input limbs are below `2^63`. -/
theorem carry_no_u64_overflow (x : Limb5)
    (h0 : x.l0 < 2 ^ 63) (h1 : x.l1 < 2 ^ 63) (h2 : x.l2 < 2 ^ 63)
    (h3 : x.l3 < 2 ^ 63) (h4 : x.l4 < 2 ^ 63) :
    let p1 := carryPass x
    let p2 := carryPass p1
    carryPassFits x ∧ p1.FitsU64 ∧ carryPassFits p1 ∧ p2.Tight ∧ p2.FitsU64 := by
  dsimp only [carryPassFits, carryPass, Limb5.FitsU64, Limb5.Tight, RADIX]
  omega

/-- `carryStep` reduces any `2^121`-bounded 128-bit accumulator vector to weakly reduced
`< 2^52` limbs (`crates/blaze-ed25519/src/field.rs::carry_wide`). -/
theorem carryStep_weak_of_u121 (x : Limb5) (hx : x.FitsU121) :
    (carryStep x).Weak := by
  rcases hx with ⟨h0, h1, h2, h3, h4⟩
  dsimp only [carryStep, Limb5.Weak, RADIX]
  omega

/-! ### Field Addition, Subtraction, Scalar `× 19` / `× A24`, and 5×5 Multiplication -/

/-- Limbwise addition with no carry chain (`crates/blaze-ed25519/src/field.rs::add`). -/
def add5 (a b : Limb5) : Limb5 :=
  ⟨a.l0 + b.l0, a.l1 + b.l1, a.l2 + b.l2, a.l3 + b.l3, a.l4 + b.l4⟩

theorem add5_eval (a b : Limb5) :
    eval5 (add5 a b) = eval5 a + eval5 b := by
  dsimp only [add5, eval5]
  omega

theorem add5_eval_mod (a b : Limb5) :
    eval5 (add5 a b) % P = (eval5 a + eval5 b) % P := by
  rw [add5_eval]

theorem add5_bounds_weak (a b : Limb5) (ha : a.Weak) (hb : b.Weak) :
    (add5 a b).AddBound ∧ (add5 a b).FitsU64 := by
  rcases ha with ⟨_, _, _, _, _⟩
  rcases hb with ⟨_, _, _, _, _⟩
  dsimp only [add5, Limb5.AddBound, Limb5.FitsU64]
  omega

/-- Bias `16p` limb constants from `crates/blaze-ed25519/src/field.rs::sub`. -/
abbrev P16_0 : Nat := 16 * (2 ^ 51 - 19)
abbrev P16_REST : Nat := 16 * (2 ^ 51 - 1)

theorem eval5_bias16p :
    eval5 ⟨P16_0, P16_REST, P16_REST, P16_REST, P16_REST⟩ = 16 * P := by
  decide

/-- Bias-protected subtraction `a + 16p - b` followed by parallel carry
(`crates/blaze-ed25519/src/field.rs::sub`). -/
def sub5 (a b : Limb5) : Limb5 :=
  carriedParallel
    ⟨ a.l0 + P16_0 - b.l0
    , a.l1 + P16_REST - b.l1
    , a.l2 + P16_REST - b.l2
    , a.l3 + P16_REST - b.l3
    , a.l4 + P16_REST - b.l4 ⟩

theorem sub5_eval_mod (a b : Limb5) (hb : b.AddBound) :
    (eval5 (sub5 a b) + eval5 b) % P = eval5 a % P := by
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  unfold sub5
  have hmod := carriedParallel_eval_mod
    ⟨ a.l0 + P16_0 - b.l0
    , a.l1 + P16_REST - b.l1
    , a.l2 + P16_REST - b.l2
    , a.l3 + P16_REST - b.l3
    , a.l4 + P16_REST - b.l4 ⟩
  have hadd : (eval5 (carriedParallel
    ⟨ a.l0 + P16_0 - b.l0
    , a.l1 + P16_REST - b.l1
    , a.l2 + P16_REST - b.l2
    , a.l3 + P16_REST - b.l3
    , a.l4 + P16_REST - b.l4 ⟩) + eval5 b) % P =
    (eval5 ⟨ a.l0 + P16_0 - b.l0
    , a.l1 + P16_REST - b.l1
    , a.l2 + P16_REST - b.l2
    , a.l3 + P16_REST - b.l3
    , a.l4 + P16_REST - b.l4 ⟩ + eval5 b) % P := by
    rw [Nat.add_mod, hmod, ← Nat.add_mod]
  rw [hadd]
  have hno_underflow :
      eval5 ⟨ a.l0 + P16_0 - b.l0
      , a.l1 + P16_REST - b.l1
      , a.l2 + P16_REST - b.l2
      , a.l3 + P16_REST - b.l3
      , a.l4 + P16_REST - b.l4 ⟩ + eval5 b = eval5 a + 16 * P := by
    dsimp only [eval5, P16_0, P16_REST, P]
    omega
  rw [hno_underflow, Nat.add_mul_mod_self_right]

theorem sub5_bounds (a b : Limb5) (ha : a.AddBound) (hb : b.AddBound) :
    (sub5 a b).Weak ∧ (sub5 a b).FitsU64 := by
  rcases ha with ⟨_, _, _, _, _⟩
  rcases hb with ⟨_, _, _, _, _⟩
  dsimp only [sub5, carriedParallel, Limb5.Weak, Limb5.FitsU64, P16_0, P16_REST, RADIX]
  omega

/-- Multiplication by `19` modulo `p = 2^255 - 19`, with carry reduction. -/
def mul19 (x : Limb5) : Limb5 :=
  carry ⟨x.l0 * 19, x.l1 * 19, x.l2 * 19, x.l3 * 19, x.l4 * 19⟩

theorem mul19_eval_mod (x : Limb5) :
    eval5 (mul19 x) % P = (19 * eval5 x) % P := by
  unfold mul19
  rw [carry_eval_mod]
  have h : eval5 ⟨x.l0 * 19, x.l1 * 19, x.l2 * 19, x.l3 * 19, x.l4 * 19⟩ = 19 * eval5 x := by
    dsimp only [eval5]
    omega
  rw [h]

theorem mul19_bounds (x : Limb5) (hx : x.AddBound) :
    (mul19 x).Tight ∧ (mul19 x).FitsU64 := by
  have h64 : (Limb5.mk (x.l0 * 19) (x.l1 * 19) (x.l2 * 19) (x.l3 * 19) (x.l4 * 19)).FitsU64 := by
    rcases hx with ⟨_, _, _, _, _⟩
    dsimp only [Limb5.FitsU64]
    omega
  have ht := carry_bounds _ h64
  refine ⟨ht, ?_⟩
  rcases ht with ⟨_, _, _, _, _⟩
  dsimp only [mul19, Limb5.FitsU64]
  omega

/-- Multiplication by RFC 7748 Montgomery constant `A24 = 121665`
(`crates/blaze-pqc/src/x25519.rs::mul_a24`). -/
def mulA24 (x : Limb5) : Limb5 :=
  carryStep ⟨x.l0 * A24, x.l1 * A24, x.l2 * A24, x.l3 * A24, x.l4 * A24⟩

theorem mulA24_eval_mod (x : Limb5) :
    eval5 (mulA24 x) % P = (A24 * eval5 x) % P := by
  unfold mulA24
  rw [carryStep_eval_mod]
  have h : eval5 ⟨x.l0 * A24, x.l1 * A24, x.l2 * A24, x.l3 * A24, x.l4 * A24⟩ = A24 * eval5 x := by
    dsimp only [eval5, A24]
    omega
  rw [h]

/-- Full 5×5 schoolbook multiplication with `19`-folding of high limbs
(`crates/blaze-ed25519/src/field.rs::mul` and `crates/blaze-pqc/src/x25519.rs::mul`). -/
def mul5Raw (a b : Limb5) : Limb5 :=
  let b1_19 := b.l1 * 19
  let b2_19 := b.l2 * 19
  let b3_19 := b.l3 * 19
  let b4_19 := b.l4 * 19
  ⟨ a.l0 * b.l0 + a.l4 * b1_19 + a.l3 * b2_19 + a.l2 * b3_19 + a.l1 * b4_19
  , a.l1 * b.l0 + a.l0 * b.l1  + a.l4 * b2_19 + a.l3 * b3_19 + a.l2 * b4_19
  , a.l2 * b.l0 + a.l1 * b.l1  + a.l0 * b.l2  + a.l4 * b3_19 + a.l3 * b4_19
  , a.l3 * b.l0 + a.l2 * b.l1  + a.l1 * b.l2  + a.l0 * b.l3  + a.l4 * b4_19
  , a.l4 * b.l0 + a.l3 * b.l1  + a.l2 * b.l2  + a.l1 * b.l3  + a.l0 * b.l4 ⟩

def mul5 (a b : Limb5) : Limb5 :=
  carryStep (mul5Raw a b)

private theorem mul5Raw_eval_eq (a b : Limb5) :
    eval5 a * eval5 b =
      (a.l0 * b.l0
        + (a.l1 * b.l0 + a.l0 * b.l1) * 2 ^ 51
        + (a.l2 * b.l0 + a.l1 * b.l1 + a.l0 * b.l2) * 2 ^ 102
        + (a.l3 * b.l0 + a.l2 * b.l1 + a.l1 * b.l2 + a.l0 * b.l3) * 2 ^ 153
        + (a.l4 * b.l0 + a.l3 * b.l1 + a.l2 * b.l2 + a.l1 * b.l3 + a.l0 * b.l4) * 2 ^ 204)
      + ((a.l4 * b.l1 + a.l3 * b.l2 + a.l2 * b.l3 + a.l1 * b.l4)
        + (a.l4 * b.l2 + a.l3 * b.l3 + a.l2 * b.l4) * 2 ^ 51
        + (a.l4 * b.l3 + a.l3 * b.l4) * 2 ^ 102
        + (a.l4 * b.l4) * 2 ^ 153) * 2 ^ 255 := by
  dsimp only [eval5]
  grind

private theorem mul5Raw_folded_eq (a b : Limb5) :
    eval5 (mul5Raw a b) =
      (a.l0 * b.l0
        + (a.l1 * b.l0 + a.l0 * b.l1) * 2 ^ 51
        + (a.l2 * b.l0 + a.l1 * b.l1 + a.l0 * b.l2) * 2 ^ 102
        + (a.l3 * b.l0 + a.l2 * b.l1 + a.l1 * b.l2 + a.l0 * b.l3) * 2 ^ 153
        + (a.l4 * b.l0 + a.l3 * b.l1 + a.l2 * b.l2 + a.l1 * b.l3 + a.l0 * b.l4) * 2 ^ 204)
      + ((a.l4 * b.l1 + a.l3 * b.l2 + a.l2 * b.l3 + a.l1 * b.l4)
        + (a.l4 * b.l2 + a.l3 * b.l3 + a.l2 * b.l4) * 2 ^ 51
        + (a.l4 * b.l3 + a.l3 * b.l4) * 2 ^ 102
        + (a.l4 * b.l4) * 2 ^ 153) * 19 := by
  dsimp only [mul5Raw, eval5]
  grind

theorem mul5_eval_mod (a b : Limb5) :
    eval5 (mul5 a b) % P = (eval5 a * eval5 b) % P := by
  unfold mul5
  rw [carryStep_eval_mod, mul5Raw_eval_eq, mul5Raw_folded_eq, fold_high_mod_p]

private theorem nat_mul_lt_of_lt {x y m n : Nat} (hx : x < m) (hy : y < n) :
    x * y < m * n := by
  have h := Nat.mul_le_mul (Nat.succ_le_of_lt hx) (Nat.succ_le_of_lt hy)
  simp only [Nat.succ_mul, Nat.mul_succ] at h
  omega

theorem mul5Raw_fits_u121 (a b : Limb5) (ha : a.AddBound) (hb : b.AddBound) :
    (mul5Raw a b).FitsU121 := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  have h19 : (2 ^ 54 : Nat) * (2 ^ 54 * 19) = 19 * 2 ^ 108 := by decide
  have h1 : (2 ^ 54 : Nat) * 2 ^ 54 = 2 ^ 108 := by decide
  have p00 : a.l0 * b.l0 < 2 ^ 108 := h1 ▸ nat_mul_lt_of_lt ha0 hb0
  have p01 : a.l0 * b.l1 < 2 ^ 108 := h1 ▸ nat_mul_lt_of_lt ha0 hb1
  have p02 : a.l0 * b.l2 < 2 ^ 108 := h1 ▸ nat_mul_lt_of_lt ha0 hb2
  have p03 : a.l0 * b.l3 < 2 ^ 108 := h1 ▸ nat_mul_lt_of_lt ha0 hb3
  have p04 : a.l0 * b.l4 < 2 ^ 108 := h1 ▸ nat_mul_lt_of_lt ha0 hb4
  have p10 : a.l1 * b.l0 < 2 ^ 108 := h1 ▸ nat_mul_lt_of_lt ha1 hb0
  have p11 : a.l1 * b.l1 < 2 ^ 108 := h1 ▸ nat_mul_lt_of_lt ha1 hb1
  have p12 : a.l1 * b.l2 < 2 ^ 108 := h1 ▸ nat_mul_lt_of_lt ha1 hb2
  have p13 : a.l1 * b.l3 < 2 ^ 108 := h1 ▸ nat_mul_lt_of_lt ha1 hb3
  have p20 : a.l2 * b.l0 < 2 ^ 108 := h1 ▸ nat_mul_lt_of_lt ha2 hb0
  have p21 : a.l2 * b.l1 < 2 ^ 108 := h1 ▸ nat_mul_lt_of_lt ha2 hb1
  have p22 : a.l2 * b.l2 < 2 ^ 108 := h1 ▸ nat_mul_lt_of_lt ha2 hb2
  have p30 : a.l3 * b.l0 < 2 ^ 108 := h1 ▸ nat_mul_lt_of_lt ha3 hb0
  have p31 : a.l3 * b.l1 < 2 ^ 108 := h1 ▸ nat_mul_lt_of_lt ha3 hb1
  have p40 : a.l4 * b.l0 < 2 ^ 108 := h1 ▸ nat_mul_lt_of_lt ha4 hb0
  have q14 : a.l1 * (b.l4 * 19) < 19 * 2 ^ 108 := h19 ▸ nat_mul_lt_of_lt ha1 (by omega)
  have q23 : a.l2 * (b.l3 * 19) < 19 * 2 ^ 108 := h19 ▸ nat_mul_lt_of_lt ha2 (by omega)
  have q24 : a.l2 * (b.l4 * 19) < 19 * 2 ^ 108 := h19 ▸ nat_mul_lt_of_lt ha2 (by omega)
  have q32 : a.l3 * (b.l2 * 19) < 19 * 2 ^ 108 := h19 ▸ nat_mul_lt_of_lt ha3 (by omega)
  have q33 : a.l3 * (b.l3 * 19) < 19 * 2 ^ 108 := h19 ▸ nat_mul_lt_of_lt ha3 (by omega)
  have q34 : a.l3 * (b.l4 * 19) < 19 * 2 ^ 108 := h19 ▸ nat_mul_lt_of_lt ha3 (by omega)
  have q41 : a.l4 * (b.l1 * 19) < 19 * 2 ^ 108 := h19 ▸ nat_mul_lt_of_lt ha4 (by omega)
  have q42 : a.l4 * (b.l2 * 19) < 19 * 2 ^ 108 := h19 ▸ nat_mul_lt_of_lt ha4 (by omega)
  have q43 : a.l4 * (b.l3 * 19) < 19 * 2 ^ 108 := h19 ▸ nat_mul_lt_of_lt ha4 (by omega)
  have q44 : a.l4 * (b.l4 * 19) < 19 * 2 ^ 108 := h19 ▸ nat_mul_lt_of_lt ha4 (by omega)
  dsimp only [mul5Raw, Limb5.FitsU121]
  omega

/-- Full 5×5 multiplication preserves the weakly reduced `< 2^52` output invariant
without overflowing 128-bit intermediate accumulators. -/
theorem mul5_bounds (a b : Limb5) (ha : a.AddBound) (hb : b.AddBound) :
    (mul5 a b).Weak :=
  carryStep_weak_of_u121 (mul5Raw a b) (mul5Raw_fits_u121 a b ha hb)

/-! ### Canonical Branchless Reduction `mod p` (`Fe::to_bytes`) -/

/-- Constant-time conditional subtraction of `p = 2^255 - 19` from a tight (`< 2^51`)
5-limb vector (`crates/blaze-ed25519/src/field.rs::to_bytes` &
`crates/blaze-pqc/src/x25519.rs::to_bytes`). -/
def reduceTight (h : Limb5) : Limb5 :=
  let q0 := (h.l0 + 19) / RADIX
  let q1 := (h.l1 + q0) / RADIX
  let q2 := (h.l2 + q1) / RADIX
  let q3 := (h.l3 + q2) / RADIX
  let q  := (h.l4 + q3) / RADIX
  let r0 := h.l0 + 19 * q
  let r1 := h.l1 + r0 / RADIX
  let l0 := r0 % RADIX
  let r2 := h.l2 + r1 / RADIX
  let l1 := r1 % RADIX
  let r3 := h.l3 + r2 / RADIX
  let l2 := r2 % RADIX
  let r4 := h.l4 + r3 / RADIX
  let l3 := r3 % RADIX
  let l4 := r4 % RADIX
  ⟨l0, l1, l2, l3, l4⟩

/-- X25519 reduction over naturals. The modular equality accepts 64-bit inputs,
while `carry_no_u64_overflow` requires limbs below `2^63` for machine arithmetic. -/
def reduce (x : Limb5) : Limb5 :=
  reduceTight (carry x)

theorem reduceTight_tight (h : Limb5) : (reduceTight h).Tight := by
  dsimp only [reduceTight, Limb5.Tight, RADIX]
  omega

theorem reduceTight_eval_eq_mod (h : Limb5) (ht : h.Tight) :
    eval5 (reduceTight h) = eval5 h % P := by
  rcases ht with ⟨h0, h1, h2, h3, h4⟩
  dsimp only [reduceTight, eval5, RADIX, P]
  have hq :
      (h.l4 + (h.l3 + (h.l2 + (h.l1 + (h.l0 + 19) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51 = 0 ∨
      (h.l4 + (h.l3 + (h.l2 + (h.l1 + (h.l0 + 19) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51) / 2 ^ 51 = 1 := by
    omega
  rcases hq with hq | hq
  · rw [hq]
    have hlt : h.l0 + h.l1 * 2 ^ 51 + h.l2 * 2 ^ 102 + h.l3 * 2 ^ 153 + h.l4 * 2 ^ 204 < 2 ^ 255 - 19 := by
      omega
    rw [Nat.mod_eq_of_lt hlt]
    have hl0 : (h.l0 + 19 * 0) / 2 ^ 51 = 0 := by omega
    have hm0 : (h.l0 + 19 * 0) % 2 ^ 51 = h.l0 := by omega
    rw [hl0, hm0]
    have hl1 : (h.l1 + 0) / 2 ^ 51 = 0 := by omega
    have hm1 : (h.l1 + 0) % 2 ^ 51 = h.l1 := by omega
    rw [hl1, hm1]
    have hl2 : (h.l2 + 0) / 2 ^ 51 = 0 := by omega
    have hm2 : (h.l2 + 0) % 2 ^ 51 = h.l2 := by omega
    rw [hl2, hm2]
    have hl3 : (h.l3 + 0) / 2 ^ 51 = 0 := by omega
    have hm3 : (h.l3 + 0) % 2 ^ 51 = h.l3 := by omega
    rw [hl3, hm3]
    have hm4 : (h.l4 + 0) % 2 ^ 51 = h.l4 := by omega
    rw [hm4]
  · rw [hq]
    have hge : 2 ^ 255 - 19 ≤ h.l0 + h.l1 * 2 ^ 51 + h.l2 * 2 ^ 102 + h.l3 * 2 ^ 153 + h.l4 * 2 ^ 204 := by
      omega
    have hlt2 : h.l0 + h.l1 * 2 ^ 51 + h.l2 * 2 ^ 102 + h.l3 * 2 ^ 153 + h.l4 * 2 ^ 204 < 2 * (2 ^ 255 - 19) := by
      omega
    have hmod :
        (h.l0 + h.l1 * 2 ^ 51 + h.l2 * 2 ^ 102 + h.l3 * 2 ^ 153 + h.l4 * 2 ^ 204) % (2 ^ 255 - 19) =
        (h.l0 + h.l1 * 2 ^ 51 + h.l2 * 2 ^ 102 + h.l3 * 2 ^ 153 + h.l4 * 2 ^ 204) - (2 ^ 255 - 19) := by
      omega
    rw [hmod]
    have h19 : (19 * 1 : Nat) = 19 := by decide
    rw [h19]
    omega

/-- Canonical reduction yields strictly `< 2^51` limbs for any 64-bit-bounded input. -/
theorem reduce_tight (x : Limb5) : (reduce x).Tight :=
  reduceTight_tight (carry x)

/-- Canonical reduction yields the exact mathematical remainder `eval5 x % (2^255 - 19)`. -/
theorem reduce_eq_mod (x : Limb5) (hx : x.FitsU64) :
    eval5 (reduce x) = eval5 x % P := by
  unfold reduce
  rw [reduceTight_eval_eq_mod (carry x) (carry_bounds x hx), carry_eval_mod]

/-- Canonical reduction output is strictly below `p = 2^255 - 19`. -/
theorem reduce_lt_p (x : Limb5) (hx : x.FitsU64) :
    eval5 (reduce x) < P := by
  rw [reduce_eq_mod x hx]
  exact Nat.mod_lt _ p_pos

end BlazeCrypto.Curve25519
