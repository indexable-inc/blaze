/-!
# BlazeCrypto.MlKemNtt — Formally Verified ML-KEM (FIPS 203 / Kyber) NTT Arithmetic

Machine-checked proofs for ML-KEM modular arithmetic over `ℤ_3329` matching FIPS 203
and Blaze's `#![no_std]` `crates/blaze-pqc/src/ml_kem.rs`:

- Modulus `Q = 3329`, signed Montgomery `R = 2^16`, `QINV = -3327` (`62209 mod 2^16`)
- Exact Montgomery reduction soundness (`montgomery_reduce_correct`: congruence mod `3329`
  AND tight output bound `|montReduce a| < 3329` across the full signed `i16 * q` range)
- Exact signed Kyber Barrett reduction (`v = 20159`, `shift = 26`, `barrett_reduce_correct`:
  congruence mod `3329` AND tight centered bound `|barrettReduce a| ≤ 1664 < 3329`)
- Exact unsigned Blaze `ml_kem.rs::mul_mod` Barrett reduction (`BARRETT_M = 1290167`,
  `shift = 32`, `blazeMulMod_correct`)
- Cooley-Tukey & Gentleman-Sande butterfly inverse identity (`ct_gs_butterfly_inverse`)
- Primitive 256th root of unity `ζ = 17` (`17^128 ≡ -1 [ZMOD 3329]`, `17^256 ≡ 1 [ZMOD 3329]`,
  and exact order 256: `∀ 1 ≤ k < 256, 17^k % 3329 ≠ 1`)

Zero `sorry`, zero Mathlib, standard Lean 4 kernel axioms only.
-/

namespace BlazeCrypto.MlKemNtt

/-- ML-KEM prime modulus `q = 3329 = 2^8 * 13 + 1`. -/
abbrev Q : Int := 3329

/-- Natural-number form of `Q = 3329`. -/
abbrev QNat : Nat := 3329

/-- Signed Montgomery radix `R = 2^16 = 65536`. -/
abbrev R : Int := 65536

/-- Signed 16-bit Montgomery inverse `QINV = -3327` (`Q * QINV ≡ 1 [ZMOD 2^16]`). -/
abbrev QINV : Int := -3327

/-- Unsigned 16-bit representation of `QINV` (`62209 ≡ -3327 [ZMOD 2^16]`). -/
abbrev QINV_U16 : Int := 62209

/-- Kyber/ML-KEM signed Barrett multiplier `v = round(2^26 / 3329) = 20159`. -/
abbrev BARRETT_V : Int := 20159

/-- Blaze `ml_kem.rs::mul_mod` unsigned Barrett multiplier `floor(2^32 / 3329) = 1290167`. -/
abbrev BLAZE_BARRETT_M : Nat := 1290167

/-- ML-KEM primitive 256th root of unity `ζ = 17`. -/
abbrev ZETA : Nat := 17

/-- Inverse of `128` modulo `3329` (`crates/blaze-pqc/src/ml_kem.rs::INV_128_MOD_Q`). -/
abbrev INV_128 : Int := 3303

/-- Integer modular congruence `a ≡ b [ZMOD m]`. -/
abbrev ZModEq (m a b : Int) : Prop :=
  a % m = b % m

local notation:50 a " ≡ " b " [ZMOD " m "]" => ZModEq m a b

theorem q_mul_qinv_mod_r : (Q * QINV) ≡ 1 [ZMOD R] := by
  decide

theorem q_mul_qinv_u16_mod_r : (Q * QINV_U16) ≡ 1 [ZMOD R] := by
  decide

theorem qinv_u16_equiv : QINV_U16 ≡ QINV [ZMOD R] := by
  decide

theorem inv_128_correct : (128 * INV_128) ≡ 1 [ZMOD Q] := by
  decide

/-! ### Exact Signed 16-Bit Truncation & Montgomery Reduction -/

/-- Exact signed 16-bit truncation (`int16_t` cast) into `[-32768, 32767]`. -/
def smod16 (x : Int) : Int :=
  ((x + 32768) % 65536) - 32768

theorem smod16_bounds (x : Int) :
    -32768 ≤ smod16 x ∧ smod16 x < 32768 := by
  dsimp only [smod16]
  omega

theorem smod16_mod_eq (x : Int) :
    smod16 x ≡ x [ZMOD R] := by
  dsimp only [ZModEq, smod16, R]
  omega

/-- Signed ML-KEM Montgomery reduction (`montgomery_reduce` in FIPS 203 / Kyber):
maps `a` to `(a - smod16 (a * QINV) * Q) / 2^16`. -/
def montReduce (a : Int) : Int :=
  let t := smod16 (a * QINV)
  (a - t * Q) / R

theorem montReduce_exact_div (a : Int) :
    (a - smod16 (a * QINV) * Q) % R = 0 := by
  have h1 : smod16 (a * QINV) % R = (a * QINV) % R := smod16_mod_eq (a * QINV)
  have h2 : (smod16 (a * QINV) * Q) % R = (a * QINV * Q) % R := by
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

theorem montReduce_mul_r_eq (a : Int) :
    montReduce a * R = a - smod16 (a * QINV) * Q := by
  have hd := montReduce_exact_div a
  dsimp only [montReduce, R, Q] at hd ⊢
  omega

/-- Exact Montgomery reduction congruence for ALL integers `a`:
`montReduce a * 2^16 ≡ a [ZMOD 3329]`. -/
theorem montgomery_reduce_congruent (a : Int) :
    (montReduce a * 2 ^ 16) ≡ a [ZMOD 3329] := by
  have hmul : montReduce a * 2 ^ 16 = a - smod16 (a * QINV) * 3329 := by
    simpa [R, Q] using montReduce_mul_r_eq a
  dsimp only [ZModEq]
  rw [hmul]
  omega

/-- Exact tight output bound of Montgomery reduction across all inputs in
`[-32768 * 3329, 32768 * 3329)` (the full `i16 * q` product domain):
`|montReduce a| < 3329`. -/
theorem montgomery_reduce_bound (a : Int)
    (hlo : -32768 * 3329 ≤ a) (hhi : a < 32768 * 3329) :
    -3329 < montReduce a ∧ montReduce a < 3329 ∧ (montReduce a).natAbs < 3329 := by
  have hmul := montReduce_mul_r_eq a
  have ht := smod16_bounds (a * QINV)
  dsimp only [R, Q] at hmul
  omega

/-- Master ML-KEM Montgomery reduction correctness theorem: congruence modulo `3329`
AND tight output bound `|montReduce a| < 3329`. -/
theorem montgomery_reduce_correct (a : Int)
    (hlo : -32768 * 3329 ≤ a) (hhi : a < 32768 * 3329) :
    (montReduce a * 2 ^ 16) ≡ a [ZMOD 3329] ∧
    -3329 < montReduce a ∧ montReduce a < 3329 ∧ (montReduce a).natAbs < 3329 :=
  ⟨montgomery_reduce_congruent a, montgomery_reduce_bound a hlo hhi⟩

/-! ### Signed Kyber Barrett Reduction (`v = 20159, shift = 26`) & Blaze `mul_mod` -/

/-- Standard ML-KEM / Kyber signed Barrett reduction (`v = 20159`, `shift = 26`). -/
def barrettReduce (a : Int) : Int :=
  let t := (BARRETT_V * a + 2 ^ 25) / 2 ^ 26
  a - t * Q

theorem barrett_reduce_congruent (a : Int) :
    barrettReduce a ≡ a [ZMOD 3329] := by
  dsimp only [ZModEq, barrettReduce, Q]
  omega

/-- Tight centered output bound for ALL signed 16-bit inputs `a ∈ [-32768, 32767]`:
`-1664 ≤ barrettReduce a ≤ 1664` (strictly within `(-q/2, q/2)`). -/
theorem barrett_reduce_bound (a : Int) (hlo : -32768 ≤ a) (hhi : a ≤ 32767) :
    -1664 ≤ barrettReduce a ∧ barrettReduce a ≤ 1664 ∧ (barrettReduce a).natAbs < 3329 := by
  dsimp only [barrettReduce, BARRETT_V, Q]
  omega

/-- Master ML-KEM Barrett reduction correctness theorem: congruence modulo `3329`
AND tight centered bound `|barrettReduce a| ≤ 1664 < 3329`. -/
theorem barrett_reduce_correct (a : Int) (hlo : -32768 ≤ a) (hhi : a ≤ 32767) :
    barrettReduce a ≡ a [ZMOD 3329] ∧
    -1664 ≤ barrettReduce a ∧ barrettReduce a ≤ 1664 ∧ (barrettReduce a).natAbs < 3329 :=
  ⟨barrett_reduce_congruent a, barrett_reduce_bound a hlo hhi⟩

/-- Exact model of Blaze's `crates/blaze-pqc/src/ml_kem.rs::mul_mod`:
unsigned Barrett reduction with `BARRETT_M = 1290167`, `shift = 32`, and constant-time
conditional subtraction of `3329`. -/
def blazeMulMod (a b : Nat) : Nat :=
  let prod := a * b
  let qEst := (prod * BLAZE_BARRETT_M) / 2 ^ 32
  let rem := prod - qEst * QNat
  if rem < QNat then rem else rem - QNat

private theorem nat_mul_lt_of_lt {x y m n : Nat} (hx : x < m) (hy : y < n) :
    x * y < m * n := by
  have h := Nat.mul_le_mul (Nat.succ_le_of_lt hx) (Nat.succ_le_of_lt hy)
  simp only [Nat.succ_mul, Nat.mul_succ] at h
  omega

/-- Exact correctness of Blaze's `ml_kem.rs::mul_mod` across ALL `a, b < 3329`:
exact remainder `(a * b) % 3329` and canonical output `< 3329`, with zero hardware division. -/
theorem blazeMulMod_correct (a b : Nat) (ha : a < 3329) (hb : b < 3329) :
    blazeMulMod a b = (a * b) % 3329 ∧ blazeMulMod a b < 3329 := by
  have hprod : a * b < 3329 * 3329 := nat_mul_lt_of_lt ha hb
  dsimp only [blazeMulMod, BLAZE_BARRETT_M, QNat]
  split <;> omega

/-! ### Cooley-Tukey & Gentleman-Sande Butterflies -/

/-- Forward Cooley-Tukey NTT butterfly: `(a, b) ↦ (a + z·b, a - z·b)`. -/
def ctButterfly (a b z : Int) : Int × Int :=
  (a + z * b, a - z * b)

/-- Inverse Gentleman-Sande NTT butterfly: `(u, v) ↦ (u + v, (u - v)·zInv)`. -/
def gsButterfly (u v zInv : Int) : Int × Int :=
  (u + v, (u - v) * zInv)

/-- Algebraic invertibility of the Cooley-Tukey / Gentleman-Sande butterfly pair modulo `3329`:
applying `ctButterfly` with twiddle factor `z` followed by `gsButterfly` with `zInv`
(where `z · zInv ≡ 1 [ZMOD 3329]`) recovers `(2a, 2b) mod 3329`. -/
theorem ct_gs_butterfly_inverse (a b z zInv : Int)
    (hinv : (z * zInv) ≡ 1 [ZMOD 3329]) :
    let (u, v) := ctButterfly a b z
    let (a', b') := gsButterfly u v zInv
    a' ≡ (2 * a) [ZMOD 3329] ∧ b' ≡ (2 * b) [ZMOD 3329] := by
  dsimp only [ctButterfly, gsButterfly, ZModEq] at hinv ⊢
  constructor
  · have h1 : a + z * b + (a - z * b) = 2 * a := by omega
    rw [h1]
  · have h2 : (a + z * b - (a - z * b)) * zInv = (2 * b) * (z * zInv) := by
      grind
    rw [h2, Int.mul_emod, hinv]
    have h1q : (1 : Int) % 3329 = 1 := by decide
    rw [h1q, Int.mul_one, Int.emod_emod]

/-- FIPS 203 / `crates/blaze-pqc/src/ml_kem.rs` inverse butterfly form
`(u, v) ↦ (u + v, zNegInv · (v - u))` with `z · zNegInv ≡ -1 [ZMOD 3329]`. -/
def gsButterflyFips (u v zNegInv : Int) : Int × Int :=
  (u + v, zNegInv * (v - u))

theorem ct_gs_fips_butterfly_inverse (a b z zNegInv : Int)
    (hinv : (z * zNegInv) ≡ -1 [ZMOD 3329]) :
    let (u, v) := ctButterfly a b z
    let (a', b') := gsButterflyFips u v zNegInv
    a' ≡ (2 * a) [ZMOD 3329] ∧ b' ≡ (2 * b) [ZMOD 3329] := by
  dsimp only [ctButterfly, gsButterflyFips, ZModEq] at hinv ⊢
  constructor
  · have h1 : a + z * b + (a - z * b) = 2 * a := by omega
    rw [h1]
  · have h2 : zNegInv * (a - z * b - (a + z * b)) = (-2 * b) * (z * zNegInv) := by
      grind
    rw [h2, Int.mul_emod, hinv]
    have hm1 : (-1 : Int) % 3329 = 3328 := by decide
    rw [hm1]
    omega

/-! ### Primitive 256th Root of Unity `ζ = 17` Modulo `3329` -/

/-- Repeated modular squaring: computes `b^(2^k) % m` in `k` steps (`O(log e)` kernel depth). -/
def sqPowMod (b : Nat) : Nat → Nat → Nat
  | 0, m => b % m
  | k + 1, m =>
      let prev := sqPowMod b k m
      (prev * prev) % m

theorem sqPowMod_eq (b k m : Nat) :
    sqPowMod b k m = (b ^ (2 ^ k)) % m := by
  induction k with
  | zero =>
    simp [sqPowMod]
  | succ n ih =>
    simp only [sqPowMod, ih]
    rw [← Nat.mul_mod, ← Nat.pow_add]
    have h2 : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := by omega
    rw [h2]

/-- `17^128 ≡ -1 [ZMOD 3329]`, proved by kernel `decide` via 7 modular squarings. -/
theorem zeta_pow_128_mod_q :
    ((ZETA : Int) ^ 128) ≡ (-1 : Int) [ZMOD 3329] := by
  have hsq : sqPowMod 17 7 3329 = 3328 := by decide
  rw [sqPowMod_eq] at hsq
  have h128 : (2 ^ 7 : Nat) = 128 := by decide
  rw [h128] at hsq
  dsimp only [ZModEq, ZETA]
  have hcast : ((17 : Nat) : Int) ^ 128 % ((3329 : Nat) : Int) = Int.ofNat (17 ^ 128 % 3329) := by
    rw [← Int.natCast_pow, ← Int.natCast_emod]
    rfl
  change ((17 : Nat) : Int) ^ 128 % ((3329 : Nat) : Int) = (-1 : Int) % 3329
  rw [hcast, hsq]
  decide

/-- `17^256 ≡ 1 [ZMOD 3329]`, proved by kernel `decide` via 8 modular squarings. -/
theorem zeta_pow_256_mod_q :
    ((ZETA : Int) ^ 256) ≡ 1 [ZMOD 3329] := by
  have hsq : sqPowMod 17 8 3329 = 1 := by decide
  rw [sqPowMod_eq] at hsq
  have h256 : (2 ^ 8 : Nat) = 256 := by decide
  rw [h256] at hsq
  dsimp only [ZModEq, ZETA]
  have hcast : ((17 : Nat) : Int) ^ 256 % ((3329 : Nat) : Int) = Int.ofNat (17 ^ 256 % 3329) := by
    rw [← Int.natCast_pow, ← Int.natCast_emod]
    rfl
  change ((17 : Nat) : Int) ^ 256 % ((3329 : Nat) : Int) = (1 : Int) % 3329
  rw [hcast, hsq]
  decide

private theorem pow_mod_mul_of_one {b m d k : Nat} (hm : 1 < m) (hd : (b ^ d) % m = 1) :
    (b ^ (d * k)) % m = 1 := by
  induction k with
  | zero =>
    simp [Nat.mod_eq_of_lt hm]
  | succ n ih =>
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih, hd]
    simpa using Nat.mod_eq_of_lt hm

private theorem pow_mod_gcd_eq_one {b m : Nat} :
    ∀ x y : Nat, (b ^ x) % m = 1 → (b ^ y) % m = 1 → (b ^ Nat.gcd x y) % m = 1 := by
  intro x y
  induction hsum : x + y using Nat.strongRecOn generalizing x y with
  | ind s ih =>
    intro hx hy
    by_cases hx0 : x = 0
    · subst hx0; simpa using hy
    · by_cases hy0 : y = 0
      · subst hy0; simpa using hx
      · by_cases hle : x ≤ y
        · have hsub : (b ^ (y - x)) % m = 1 := by
            have h1 : (b ^ (y - x) * b ^ x) % m = 1 := by
              rw [← Nat.pow_add, Nat.sub_add_cancel hle]
              exact hy
            rw [Nat.mul_mod, hx, Nat.mul_one, Nat.mod_mod] at h1
            exact h1
          have hgcd : Nat.gcd x y = Nat.gcd x (y - x) := by
            rw [Nat.gcd_comm, ← Nat.gcd_sub_self_left hle, Nat.gcd_comm]
          rw [hgcd]
          exact ih (x + (y - x)) (by omega) x (y - x) rfl hx hsub
        · have hlt : y ≤ x := by omega
          have hsub : (b ^ (x - y)) % m = 1 := by
            have h1 : (b ^ (x - y) * b ^ y) % m = 1 := by
              rw [← Nat.pow_add, Nat.sub_add_cancel hlt]
              exact hx
            rw [Nat.mul_mod, hy, Nat.mul_one, Nat.mod_mod] at h1
            exact h1
          have hgcd : Nat.gcd x y = Nat.gcd (x - y) y := by
            rw [← Nat.gcd_sub_self_left hlt]
          rw [hgcd]
          exact ih ((x - y) + y) (by omega) (x - y) y rfl hsub hy

private theorem dvd_two_pow_of_lt {d n : Nat} (hdvd : d ∣ 2 ^ (n + 1)) (hlt : d < 2 ^ (n + 1)) :
    d ∣ 2 ^ n := by
  rcases hdvd with ⟨q, hq⟩
  have hq2 : 2 ≤ q := by
    match q with
    | 0 =>
      have : 0 < 2 ^ (n + 1) := Nat.pow_pos (by omega)
      omega
    | 1 => omega
    | _ + 2 => omega
  have hq_even : q % 2 = 0 := by
    cases hmod : q % 2 with
    | zero => rfl
    | succ r =>
      have hq_mod : q % 2 = 1 := by omega
      have hgcd2 : Nat.gcd q 2 = 1 := by
        rw [Nat.gcd_comm, Nat.gcd_rec, hq_mod]
        decide
      have hcop : ∀ k : Nat, Nat.Coprime q (2 ^ k) := by
        intro k
        induction k with
        | zero => exact Nat.coprime_one_right q
        | succ j ih =>
          rw [Nat.pow_succ]
          exact ih.mul_right (by simpa [Nat.Coprime] using hgcd2)
      have hqdvd : q ∣ 2 ^ (n + 1) := ⟨d, by rw [Nat.mul_comm]; exact hq⟩
      have hq1 : q ∣ 1 := by
        have hc := hcop (n + 1)
        have hgcd_eq : Nat.gcd q (2 ^ (n + 1)) = 1 := hc
        have hqd : q ∣ Nat.gcd q (2 ^ (n + 1)) := Nat.dvd_gcd (Nat.dvd_refl q) hqdvd
        rwa [hgcd_eq] at hqd
      have := Nat.le_of_dvd (by omega) hq1
      omega
  refine ⟨q / 2, ?_⟩
  have h2n : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hqhalf : q = 2 * (q / 2) := by omega
  have : 2 * 2 ^ n = 2 * (d * (q / 2)) := by
    calc 2 * 2 ^ n = 2 ^ (n + 1) := h2n.symm
      _ = d * q := hq
      _ = d * (2 * (q / 2)) := by rw [← hqhalf]
      _ = 2 * (d * (q / 2)) := by rw [Nat.mul_left_comm]
  omega

/-- General algebraic primitivity criterion for power-of-two roots of unity:
if `b^(2^n) % m = m - 1` (with `m > 2`), then automatically `b^(2^(n+1)) % m = 1` and `b`
has exact multiplicative order `2^(n+1)` modulo `m`. -/
theorem primitive_two_pow_root {b m n : Nat} (hm : 2 < m)
    (hhalf : (b ^ (2 ^ n)) % m = m - 1) :
    ∀ k : Nat, 1 ≤ k → k < 2 ^ (n + 1) → (b ^ k) % m ≠ 1 := by
  have hm1 : 1 < m := by omega
  have hfull : (b ^ (2 ^ (n + 1))) % m = 1 := by
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    rw [h2, Nat.pow_add, Nat.mul_mod, hhalf]
    have hsq : (m - 1) * (m - 1) = 1 + (m - 2) * m := by
      rcases m with _ | _ | k
      · omega
      · omega
      · change (k + 1) * (k + 1) = 1 + k * (k + 2)
        grind
    rw [hsq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm1]
  intro k hk1 hlt hk
  have hg : (b ^ Nat.gcd k (2 ^ (n + 1))) % m = 1 :=
    pow_mod_gcd_eq_one k (2 ^ (n + 1)) hk hfull
  have hgle : Nat.gcd k (2 ^ (n + 1)) ≤ k := Nat.gcd_le_left _ (by omega)
  have hglt : Nat.gcd k (2 ^ (n + 1)) < 2 ^ (n + 1) := by omega
  have hgdvd : Nat.gcd k (2 ^ (n + 1)) ∣ 2 ^ n :=
    dvd_two_pow_of_lt (Nat.gcd_dvd_right _ _) hglt
  rcases hgdvd with ⟨t, ht⟩
  have hhalf_one : (b ^ (2 ^ n)) % m = 1 := by
    rw [ht]
    exact pow_mod_mul_of_one hm1 hg
  omega

/-- Exact primitivity of `ζ = 17` as a 256th root of unity in `ℤ_3329*`:
`17^128 ≡ -1`, `17^256 ≡ 1`, and for EVERY `1 ≤ k < 256`, `17^k % 3329 ≠ 1`. -/
theorem zeta_primitive_256 :
    ((ZETA : Int) ^ 128) ≡ (-1 : Int) [ZMOD 3329] ∧
    ((ZETA : Int) ^ 256) ≡ 1 [ZMOD 3329] ∧
    ∀ k : Nat, 1 ≤ k → k < 256 → (ZETA ^ k) % 3329 ≠ 1 := by
  refine ⟨zeta_pow_128_mod_q, zeta_pow_256_mod_q, ?_⟩
  have hhalf : (17 ^ (2 ^ 7)) % 3329 = 3329 - 1 := by
    rw [← sqPowMod_eq]; decide
  have hprim := primitive_two_pow_root (b := 17) (m := 3329) (n := 7) (by omega) hhalf
  intro k hk1 hk2
  exact hprim k hk1 (by simpa using hk2)

end BlazeCrypto.MlKemNtt
