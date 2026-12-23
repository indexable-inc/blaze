import BlazeCrypto.MlKemNtt

/-!
# BlazeCrypto.MlDsaNtt — Formally Verified ML-DSA (FIPS 204 / Dilithium) NTT & Power2Round

Machine-checked proofs for ML-DSA (Dilithium, FIPS 204) arithmetic over `ℤ_8380417`:

- Prime modulus `Q = 8380417 = 2^23 - 2^13 + 1`, Montgomery `R = 2^32`, `QINV = 58728449`
  (`Q * QINV ≡ 1 [ZMOD 2^32]`)
- Exact 32-bit signed Montgomery reduction (`montReduce32_correct`: congruence mod `8380417`
  AND tight output bound `|montReduce32 a| < 8380417` across the full `i32 * q` domain)
- Primitive 512th root of unity `ζ = 1753` (`1753^256 ≡ -1 [ZMOD 8380417]`,
  `1753^512 ≡ 1 [ZMOD 8380417]`, and exact order 512: `∀ 1 ≤ k < 512, 1753^k % 8380417 ≠ 1`)
- Cooley-Tukey & Gentleman-Sande butterfly invertibility mod `8380417`
  (`ct_gs_butterfly_inverse`, `ct_gs_fips204_butterfly_inverse`)
- FIPS 204 `Power2Round` (`d = 13`): exact reconstruction (`r1 * 2^13 + r0 = r`),
  tight centered bounds (`-2^12 < r0 ≤ 2^12`, `0 ≤ r1 ≤ 1023`), and decomposition uniqueness

Zero `sorry`, zero Mathlib, standard Lean 4 kernel axioms only.
-/

namespace BlazeCrypto.MlDsaNtt

open BlazeCrypto.MlKemNtt (ZModEq sqPowMod sqPowMod_eq primitive_two_pow_root)

/-- ML-DSA prime modulus `q = 8380417 = 2^23 - 2^13 + 1`. -/
abbrev Q : Int := 8380417

/-- Signed 32-bit Montgomery radix `R = 2^32 = 4294967296`. -/
abbrev R : Int := 4294967296

/-- 32-bit Montgomery inverse `QINV = 58728449` (`Q * QINV ≡ 1 [ZMOD 2^32]`). -/
abbrev QINV : Int := 58728449

/-- ML-DSA primitive 512th root of unity `ζ = 1753`. -/
abbrev ZETA : Nat := 1753

/-- Inverse of `256` modulo `8380417` (`f = 256⁻¹ mod q` for inverse NTT scaling). -/
abbrev INV_256 : Int := 8347681

/-- FIPS 204 `Power2Round` dropped bit count `d = 13`. -/
abbrev D_BITS : Nat := 13

local notation:50 a " ≡ " b " [ZMOD " m "]" => ZModEq m a b

theorem q_decomp : Q = 2 ^ 23 - 2 ^ 13 + 1 := by
  decide

theorem q_mul_qinv_mod_r : (Q * QINV) ≡ 1 [ZMOD R] := by
  decide

theorem inv_256_correct : (256 * INV_256) ≡ 1 [ZMOD Q] := by
  decide

/-! ### Exact Signed 32-Bit Truncation & Montgomery Reduction -/

/-- Exact signed 32-bit truncation (`int32_t` cast) into `[-2^31, 2^31 - 1]`. -/
def smod32 (x : Int) : Int :=
  ((x + 2147483648) % 4294967296) - 2147483648

theorem smod32_bounds (x : Int) :
    -2147483648 ≤ smod32 x ∧ smod32 x < 2147483648 := by
  dsimp only [smod32]
  omega

theorem smod32_mod_eq (x : Int) :
    smod32 x ≡ x [ZMOD R] := by
  dsimp only [ZModEq, smod32, R]
  omega

/-- Signed ML-DSA 32-bit Montgomery reduction (`montgomery_reduce` in FIPS 204 / Dilithium):
maps `a` to `(a - smod32 (a * QINV) * Q) / 2^32`. -/
def montReduce32 (a : Int) : Int :=
  let t := smod32 (a * QINV)
  (a - t * Q) / R

theorem montReduce32_exact_div (a : Int) :
    (a - smod32 (a * QINV) * Q) % R = 0 := by
  have h1 : smod32 (a * QINV) % R = (a * QINV) % R := smod32_mod_eq (a * QINV)
  have h2 : (smod32 (a * QINV) * Q) % R = (a * QINV * Q) % R := by
    rw [Int.mul_emod, h1, ← Int.mul_emod]
  have h3 : (a * QINV * Q) % R = a % R := by
    have hassoc : a * QINV * Q = a * (Q * QINV) := by
      dsimp only [Q, QINV]
      omega
    rw [hassoc, Int.mul_emod, q_mul_qinv_mod_r]
    have h1r : (1 : Int) % R = 1 := by decide
    rw [h1r, Int.mul_one, Int.emod_emod]
  rw [Int.sub_emod, h2, h3, Int.sub_self]
  decide

theorem montReduce32_mul_r_eq (a : Int) :
    montReduce32 a * R = a - smod32 (a * QINV) * Q := by
  have hd := montReduce32_exact_div a
  dsimp only [montReduce32, R, Q] at hd ⊢
  omega

/-- Exact Montgomery reduction congruence for ALL integers `a`:
`montReduce32 a * 2^32 ≡ a [ZMOD 8380417]`. -/
theorem montReduce32_congruent (a : Int) :
    (montReduce32 a * 2 ^ 32) ≡ a [ZMOD 8380417] := by
  have hmul : montReduce32 a * 2 ^ 32 = a - smod32 (a * QINV) * 8380417 := by
    simpa [R, Q] using montReduce32_mul_r_eq a
  dsimp only [ZModEq]
  rw [hmul]
  omega

/-- Exact tight output bound of 32-bit Montgomery reduction across all inputs in
`[-2^31 * 8380417, 2^31 * 8380417)` (the full `i32 * q` product domain):
`|montReduce32 a| < 8380417`. -/
theorem montReduce32_bound (a : Int)
    (hlo : -2147483648 * 8380417 ≤ a) (hhi : a < 2147483648 * 8380417) :
    -8380417 < montReduce32 a ∧ montReduce32 a < 8380417 ∧ (montReduce32 a).natAbs < 8380417 := by
  have hmul := montReduce32_mul_r_eq a
  have ht := smod32_bounds (a * QINV)
  dsimp only [R, Q] at hmul
  omega

/-- Master ML-DSA 32-bit Montgomery reduction correctness theorem: congruence modulo `8380417`
AND tight output bound `|montReduce32 a| < 8380417`. -/
theorem montReduce32_correct (a : Int)
    (hlo : -2147483648 * 8380417 ≤ a) (hhi : a < 2147483648 * 8380417) :
    (montReduce32 a * 2 ^ 32) ≡ a [ZMOD 8380417] ∧
    -8380417 < montReduce32 a ∧ montReduce32 a < 8380417 ∧ (montReduce32 a).natAbs < 8380417 :=
  ⟨montReduce32_congruent a, montReduce32_bound a hlo hhi⟩

/-! ### Cooley-Tukey & Gentleman-Sande Butterflies Modulo `8380417` -/

/-- Forward Cooley-Tukey NTT butterfly: `(a, b) ↦ (a + z·b, a - z·b)`. -/
def ctButterfly (a b z : Int) : Int × Int :=
  (a + z * b, a - z * b)

/-- Inverse Gentleman-Sande NTT butterfly: `(u, v) ↦ (u + v, (u - v)·zInv)`. -/
def gsButterfly (u v zInv : Int) : Int × Int :=
  (u + v, (u - v) * zInv)

/-- Algebraic invertibility of the Cooley-Tukey / Gentleman-Sande butterfly pair modulo `8380417`:
applying `ctButterfly` with `z` followed by `gsButterfly` with `zInv`
(where `z · zInv ≡ 1 [ZMOD 8380417]`) recovers `(2a, 2b) mod 8380417`. -/
theorem ct_gs_butterfly_inverse (a b z zInv : Int)
    (hinv : (z * zInv) ≡ 1 [ZMOD 8380417]) :
    let (u, v) := ctButterfly a b z
    let (a', b') := gsButterfly u v zInv
    a' ≡ (2 * a) [ZMOD 8380417] ∧ b' ≡ (2 * b) [ZMOD 8380417] := by
  dsimp only [ctButterfly, gsButterfly, ZModEq] at hinv ⊢
  constructor
  · have h1 : a + z * b + (a - z * b) = 2 * a := by omega
    rw [h1]
  · have h2 : (a + z * b - (a - z * b)) * zInv = (2 * b) * (z * zInv) := by
      grind
    rw [h2, Int.mul_emod, hinv]
    have h1q : (1 : Int) % 8380417 = 1 := by decide
    rw [h1q, Int.mul_one, Int.emod_emod]

/-- FIPS 204 inverse butterfly form `(u, v) ↦ (u + v, zNegInv · (v - u))`
with `z · zNegInv ≡ -1 [ZMOD 8380417]`. -/
def gsButterflyFips204 (u v zNegInv : Int) : Int × Int :=
  (u + v, zNegInv * (v - u))

theorem ct_gs_fips204_butterfly_inverse (a b z zNegInv : Int)
    (hinv : (z * zNegInv) ≡ -1 [ZMOD 8380417]) :
    let (u, v) := ctButterfly a b z
    let (a', b') := gsButterflyFips204 u v zNegInv
    a' ≡ (2 * a) [ZMOD 8380417] ∧ b' ≡ (2 * b) [ZMOD 8380417] := by
  dsimp only [ctButterfly, gsButterflyFips204, ZModEq] at hinv ⊢
  constructor
  · have h1 : a + z * b + (a - z * b) = 2 * a := by omega
    rw [h1]
  · have h2 : zNegInv * (a - z * b - (a + z * b)) = (-2 * b) * (z * zNegInv) := by
      grind
    rw [h2, Int.mul_emod, hinv]
    have hm1 : (-1 : Int) % 8380417 = 8380416 := by decide
    rw [hm1]
    omega

/-! ### Primitive 512th Root of Unity `ζ = 1753` Modulo `8380417` -/

/-- `1753^256 ≡ -1 [ZMOD 8380417]`, proved by kernel `decide` via 8 modular squarings. -/
theorem zeta_pow_256_mod_q :
    ((ZETA : Int) ^ 256) ≡ (-1 : Int) [ZMOD 8380417] := by
  have hsq : sqPowMod 1753 8 8380417 = 8380416 := by decide
  rw [sqPowMod_eq] at hsq
  have h256 : (2 ^ 8 : Nat) = 256 := by decide
  rw [h256] at hsq
  dsimp only [ZModEq, ZETA]
  have hcast :
      ((1753 : Nat) : Int) ^ 256 % ((8380417 : Nat) : Int) = Int.ofNat (1753 ^ 256 % 8380417) := by
    rw [← Int.natCast_pow, ← Int.natCast_emod]
    rfl
  change ((1753 : Nat) : Int) ^ 256 % ((8380417 : Nat) : Int) = (-1 : Int) % 8380417
  rw [hcast, hsq]
  decide

/-- `1753^512 ≡ 1 [ZMOD 8380417]`, proved directly from `1753^256 ≡ -1 [ZMOD 8380417]`. -/
theorem zeta_pow_512_mod_q :
    ((ZETA : Int) ^ 512) ≡ 1 [ZMOD 8380417] := by
  have hexp : ((ZETA : Int) ^ 512) = ((ZETA : Int) ^ 256) * ((ZETA : Int) ^ 256) := by
    rw [← Int.pow_add]
  dsimp only [ZModEq]
  rw [hexp, Int.mul_emod, zeta_pow_256_mod_q]
  decide

/-- Exact primitivity of `ζ = 1753` as a 512th root of unity in `ℤ_8380417*`:
`1753^256 ≡ -1`, `1753^512 ≡ 1`, and for EVERY `1 ≤ k < 512`, `1753^k % 8380417 ≠ 1`. -/
theorem zeta_primitive_512 :
    ((ZETA : Int) ^ 256) ≡ (-1 : Int) [ZMOD 8380417] ∧
    ((ZETA : Int) ^ 512) ≡ 1 [ZMOD 8380417] ∧
    ∀ k : Nat, 1 ≤ k → k < 512 → (ZETA ^ k) % 8380417 ≠ 1 := by
  refine ⟨zeta_pow_256_mod_q, zeta_pow_512_mod_q, ?_⟩
  have hhalf : (1753 ^ (2 ^ 8)) % 8380417 = 8380417 - 1 := by
    rw [← sqPowMod_eq]; decide
  have hprim := primitive_two_pow_root (b := 1753) (m := 8380417) (n := 8) (by omega) hhalf
  intro k hk1 hk2
  exact hprim k hk1 (by omega)

/-! ### FIPS 204 `Power2Round` (`d = 13`) -/

/-- FIPS 204 Algorithm 35 (`Power2Round` with `d = 13`):
decomposes `r` into `(r1, r0)` with `r = r1 * 2^13 + r0` and `r0 ∈ (-2^12, 2^12]`. -/
def power2Round (r : Int) : Int × Int :=
  let r1 := (r + 4095) / 8192
  let r0 := r - r1 * 8192
  (r1, r0)

/-- Exact reconstruction identity for `Power2Round` across ALL integers `r`:
`r1 * 2^13 + r0 = r`. -/
theorem power2Round_reconstruct (r : Int) :
    let (r1, r0) := power2Round r
    r1 * 2 ^ 13 + r0 = r := by
  dsimp only [power2Round]
  omega

/-- Exact centered low-bit bound (`-2^12 < r0 ≤ 2^12`) for ALL integers `r`,
plus high-bit 10-bit packing bound (`0 ≤ r1 ≤ 1023`) for canonical `r ∈ [0, Q)`. -/
theorem power2Round_bounds (r : Int) (hlo : 0 ≤ r) (hhi : r < Q) :
    let (r1, r0) := power2Round r
    (-2 ^ 12 : Int) < r0 ∧ r0 ≤ 2 ^ 12 ∧ 0 ≤ r1 ∧ r1 ≤ 1023 := by
  dsimp only [power2Round, Q] at hhi ⊢
  omega

/-- Uniqueness of the `Power2Round` centered decomposition: any `(r1', r0')` satisfying
`r1' * 2^13 + r0' = r` with `-2^12 < r0' ≤ 2^12` equals `power2Round r`. -/
theorem power2Round_unique (r r1' r0' : Int)
    (hrec : r1' * 2 ^ 13 + r0' = r)
    (hlo : -2 ^ 12 < r0') (hhi : r0' ≤ 2 ^ 12) :
    (r1', r0') = power2Round r := by
  dsimp only [power2Round]
  have hr1 : r1' = (r + 4095) / 8192 := by omega
  have hr0 : r0' = r - (r + 4095) / 8192 * 8192 := by omega
  rw [hr1, hr0]

end BlazeCrypto.MlDsaNtt
