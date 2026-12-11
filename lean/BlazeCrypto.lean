import BlazeCrypto.Curve25519
import BlazeCrypto.MlKemNtt
import BlazeCrypto.MlDsaNtt
import BlazeCrypto.ConstTime

/-!
# BlazeCrypto — Formally Verified Finite-Field, NTT & Constant-Time Cryptography Proofs

Fiat-Crypto / HACL*-level Lean 4 machine-checked proofs for Blaze's `#![no_std]`
cryptographic primitives (`crates/blaze-ed25519`, `crates/blaze-pqc`):

- `BlazeCrypto.Curve25519`: `GF(2^255 - 19)` 5×51-bit limb representation, carry propagation
  soundness & tight `< 2^51` overflow-free bounds, addition, bias-protected subtraction (`16p`),
  scalar `× 19` / `× A24`, 5×5 schoolbook multiplication with `19`-folding, and branchless
  canonical reduction `mod (2^255 - 19)`.
- `BlazeCrypto.MlKemNtt`: ML-KEM (FIPS 203 / Kyber) modulus `q = 3329`, signed 16-bit
  Montgomery reduction (`montgomery_reduce_correct`), signed Kyber Barrett reduction
  (`v = 20159`, `shift = 26`, `barrett_reduce_correct`), unsigned Blaze `ml_kem.rs::mul_mod`
  Barrett reduction (`BARRETT_M = 1290167`), Cooley-Tukey / Gentleman-Sande butterfly
  invertibility, and exact primitive 256th root of unity `ζ = 17` (`17^128 ≡ -1 [ZMOD 3329]`).
- `BlazeCrypto.MlDsaNtt`: ML-DSA (FIPS 204 / Dilithium) modulus `q = 8380417`, signed 32-bit
  Montgomery reduction (`QINV = 58728449`, `montReduce32_correct`), primitive 512th root of
  unity `ζ = 1753` (`1753^256 ≡ -1 [ZMOD 8380417]`), butterfly invertibility, and `Power2Round`
  exact reconstruction (`r1 * 2^13 + r0 = r`), tight bounds, and uniqueness.
- `BlazeCrypto.ConstTime`: width-polymorphic & 64/32/8-bit constant-time masking, selection
  (`ct_select_eq_ite`), branchless equality (`ct_eq_u64_correct`), branchless unsigned
  less-than (`ct_lt_u64_correct` & 128-bit widening `ct_lt_u64_widen_correct`), and branchless
  XOR conditional swap (`ct_cswap_correct` & 5-limb X25519 `ct_cswap_fe_correct`).
- `BlazeCrypto.Axioms`: kernel `#print axioms` audit over every master theorem confirming
  zero `sorry`, zero `Lean.ofReduceBool`, and standard Lean 4 kernel axioms only.
-/
