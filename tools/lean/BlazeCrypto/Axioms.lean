import BlazeCrypto.Curve25519
import BlazeCrypto.MlKemNtt
import BlazeCrypto.MlDsaNtt
import BlazeCrypto.ConstTime

/-!
# BlazeCrypto.Axioms — Kernel Axiom Audit

Prints the exact Lean 4 kernel axioms depended on by every master theorem in
`BlazeCrypto.{Curve25519, MlKemNtt, MlDsaNtt, ConstTime}`.

Every theorem below must depend ONLY on standard Lean 4 kernel axioms
(`propext`, `Classical.choice`, `Quot.sound`) — ZERO `sorryAx`, ZERO custom axioms,
and ZERO `Lean.ofReduceBool` / `Lean.trustCompiler` (`native_decide` / `bv_decide`).

Run directly with:
```sh
cd lean && lake env lean BlazeCrypto/Axioms.lean
```
-/

-- Curve25519 / Ed25519 / X25519 GF(2^255 - 19) 5x51-bit limb arithmetic
#print axioms BlazeCrypto.Curve25519.radix_pow5_mod_p
#print axioms BlazeCrypto.Curve25519.fold_high_mod_p
#print axioms BlazeCrypto.Curve25519.carryPass_eval_mod
#print axioms BlazeCrypto.Curve25519.carryStep_eval_mod
#print axioms BlazeCrypto.Curve25519.carry_eval_mod
#print axioms BlazeCrypto.Curve25519.carriedParallel_eval_mod
#print axioms BlazeCrypto.Curve25519.carry_bounds
#print axioms BlazeCrypto.Curve25519.carry_no_u64_overflow
#print axioms BlazeCrypto.Curve25519.carryStep_weak_of_u121
#print axioms BlazeCrypto.Curve25519.add5_eval_mod
#print axioms BlazeCrypto.Curve25519.add5_bounds_weak
#print axioms BlazeCrypto.Curve25519.sub5_eval_mod
#print axioms BlazeCrypto.Curve25519.sub5_bounds
#print axioms BlazeCrypto.Curve25519.mul19_eval_mod
#print axioms BlazeCrypto.Curve25519.mul19_bounds
#print axioms BlazeCrypto.Curve25519.mulA24_eval_mod
#print axioms BlazeCrypto.Curve25519.mul5_eval_mod
#print axioms BlazeCrypto.Curve25519.mul5_bounds
#print axioms BlazeCrypto.Curve25519.reduce_tight
#print axioms BlazeCrypto.Curve25519.reduce_eq_mod
#print axioms BlazeCrypto.Curve25519.reduce_lt_p

-- ML-KEM (FIPS 203 / Kyber) mod 3329 NTT, Montgomery & Barrett reduction
#print axioms BlazeCrypto.MlKemNtt.q_mul_qinv_mod_r
#print axioms BlazeCrypto.MlKemNtt.q_mul_qinv_u16_mod_r
#print axioms BlazeCrypto.MlKemNtt.inv_128_correct
#print axioms BlazeCrypto.MlKemNtt.montgomery_reduce_congruent
#print axioms BlazeCrypto.MlKemNtt.montgomery_reduce_bound
#print axioms BlazeCrypto.MlKemNtt.montgomery_reduce_correct
#print axioms BlazeCrypto.MlKemNtt.barrett_reduce_congruent
#print axioms BlazeCrypto.MlKemNtt.barrett_reduce_bound
#print axioms BlazeCrypto.MlKemNtt.barrett_reduce_correct
#print axioms BlazeCrypto.MlKemNtt.blazeMulMod_correct
#print axioms BlazeCrypto.MlKemNtt.ct_gs_butterfly_inverse
#print axioms BlazeCrypto.MlKemNtt.ct_gs_fips_butterfly_inverse
#print axioms BlazeCrypto.MlKemNtt.zeta_pow_128_mod_q
#print axioms BlazeCrypto.MlKemNtt.zeta_pow_256_mod_q
#print axioms BlazeCrypto.MlKemNtt.zeta_primitive_256

-- ML-DSA (FIPS 204 / Dilithium) mod 8380417 NTT, Montgomery & Power2Round
#print axioms BlazeCrypto.MlDsaNtt.q_decomp
#print axioms BlazeCrypto.MlDsaNtt.q_mul_qinv_mod_r
#print axioms BlazeCrypto.MlDsaNtt.inv_256_correct
#print axioms BlazeCrypto.MlDsaNtt.montReduce32_congruent
#print axioms BlazeCrypto.MlDsaNtt.montReduce32_bound
#print axioms BlazeCrypto.MlDsaNtt.montReduce32_correct
#print axioms BlazeCrypto.MlDsaNtt.ct_gs_butterfly_inverse
#print axioms BlazeCrypto.MlDsaNtt.ct_gs_fips204_butterfly_inverse
#print axioms BlazeCrypto.MlDsaNtt.zeta_pow_256_mod_q
#print axioms BlazeCrypto.MlDsaNtt.zeta_pow_512_mod_q
#print axioms BlazeCrypto.MlDsaNtt.zeta_primitive_512
#print axioms BlazeCrypto.MlDsaNtt.power2Round_reconstruct
#print axioms BlazeCrypto.MlDsaNtt.power2Round_bounds
#print axioms BlazeCrypto.MlDsaNtt.power2Round_unique

-- Constant-time branch-free bitvector identities (ct.rs & X25519 cswap)
#print axioms BlazeCrypto.ConstTime.ctMaskFromBit_eq_ctMask
#print axioms BlazeCrypto.ConstTime.ct_select_eq_ite
#print axioms BlazeCrypto.ConstTime.ct_select_u64_eq_ite
#print axioms BlazeCrypto.ConstTime.ct_select_u32_eq_ite
#print axioms BlazeCrypto.ConstTime.ct_select_u8_bv_eq_ite
#print axioms BlazeCrypto.ConstTime.ct_select_uint8_eq_ite
#print axioms BlazeCrypto.ConstTime.ctNzBit_correct
#print axioms BlazeCrypto.ConstTime.ct_eq_u64_correct
#print axioms BlazeCrypto.ConstTime.ct_eq_u32_correct
#print axioms BlazeCrypto.ConstTime.ct_eq_u8_correct
#print axioms BlazeCrypto.ConstTime.ct_lt_bit_correct
#print axioms BlazeCrypto.ConstTime.ct_lt_u64_correct
#print axioms BlazeCrypto.ConstTime.ct_lt_u32_correct
#print axioms BlazeCrypto.ConstTime.ct_lt_u64_widen_correct
#print axioms BlazeCrypto.ConstTime.ct_cswap_correct
#print axioms BlazeCrypto.ConstTime.ct_cswap_u64_correct
#print axioms BlazeCrypto.ConstTime.ct_cswap_involutive
#print axioms BlazeCrypto.ConstTime.ct_cswap_fe_correct
