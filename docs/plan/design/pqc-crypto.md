---
status: plan
phase: partial
built: [crates/blaze-pqc, crates/blaze-std/src/crypto.rs, crates/blaze-std/src/digest.rs, crates/blaze-http/src/roots.rs, crates/blaze-http/src/h3/config.rs, crates/bgit/src/remote_transport.rs]
summary: "Post-quantum and hybrid cryptography architecture for blaze: pure #![no_std], zero-unsafe crates/blaze-pqc implementing FIPS 202 (SHA-3/SHAKE), RFC 7748 (X25519), FIPS 203 (ML-KEM-768/1024), FIPS 205 (SLH-DSA-SHAKE-128s), X-Wing hybrid KEM, PSK defense-in-depth, hybrid Ed25519 + SLH-DSA verification, bstd::crypto::recommended defaults, and TLS 1.3 X25519MLKEM768 + 256-bit cipher suite policy across blaze-http and bgit."
date: 2026-12-03
---
# Post-Quantum & Hybrid Cryptography (`crates/blaze-pqc`)

## Where it stands

Built: `crates/blaze-pqc` (SHA-3/SHAKE, X25519, ML-KEM-768/1024, FrodoKEM-976, HQC-128, SLH-DSA-SHAKE-128s, X-Wing, Quad-Hybrid KEM, PSK mixing, hybrid Ed25519+SLH-DSA verification, and the rustls PQ provider), re-exports in `crates/blaze-std/src/crypto.rs` and `crates/blaze-std/src/digest.rs`, and PQ-default TLS 1.3 wiring in `crates/blaze-http/src/roots.rs`, `crates/blaze-http/src/h3/config.rs`, and `crates/bgit/src/remote_transport.rs`.

## 1. Threat model & why we wrap classical + lattice + hash-based + PSK

Three realities drive blaze's December 2026 cryptographic posture:

1. **Harvest-now-decrypt-later (HNDL) and classical public-key pressure.** Traffic recorded today
   over stand-alone classical RSA or elliptic-curve key exchange has a bounded confidentiality
   lifetime as quantum hardware and AI-assisted cryptanalysis compress classical safety margins.
2. **Structured-lattice hedging.** Module-LWE/Module-SIS schemes (ML-KEM, ML-DSA) remain unbroken
   at standardized parameters, yet recent asymptotic advances (November 30, 2026) reinforce that no
   single algebraic family should be a single point of failure.
3. **Symmetric and hash-function durability.** 256-bit symmetric AEAD ciphers (AES-256-GCM,
   ChaCha20-Poly1305) and 256/512-bit hashes (SHA-3, SHAKE256, SHA-256/384/512, BLAKE3) maintain
   at least 128 bits of post-quantum security and carry no algebraic lattice or group structure.

Consequently, blaze's default cryptographic wrappers hedge across independent assumptions:

- **Confidentiality in transit:** Hybrid `X25519 + ML-KEM-768` (`X-Wing` for application KEMs;
  `X25519MLKEM768` for TLS 1.3) plus optional 256-bit pre-shared key (`Psk`) mixing so traffic
  stays confidential as long as *any* one of Curve25519, ML-KEM-768, or the symmetric PSK holds.
- **Authenticity & long-term signing:** Stateless hash-based signatures (`SLH-DSA-SHAKE-128s`,
  FIPS 205) relying exclusively on SHAKE256, paired with strict RFC 8032 Ed25519 in
  `HybridVerifyingKey` so verifying a release or cache head requires both classical and hash-based
  proofs.

## 2. `crates/blaze-pqc` architecture

`crates/blaze-pqc` is `#![cfg_attr(not(any(test, feature = "rustls")), no_std)]`,
`#![forbid(unsafe_code)]`, sans-IO, zero-allocation in all core algorithms, zero panicking slice
indexing, zero integer narrowing `as` casts, and takes explicit seed/randomness inputs everywhere
(no ambient RNG). Secrets redact themselves in `Debug` and zeroize on `Drop`.

| Module | Standard | Role |
|---|---|---|
| `sha3` | FIPS 202 | Keccak-f\[1600\] sponge: `Sha3_256`, `Sha3_512`, `Shake128`, `Shake256`, `XofReader`. |
| `x25519` | RFC 7748 | Constant-time 5x51-bit Montgomery ladder with checked low-order rejection. |
| `ml_kem` | FIPS 203 (Aug 2024 final) | `ML-KEM-768` and `ML-KEM-1024`, `G(d \|\| k)` domain separation, §7.2 `ek` modulus validation (`< 3329`), §7.3 `dk` `H(ek)` + modulus validation, Barrett modular arithmetic & compression (zero divisions), constant-time implicit rejection (`J(z \|\| c)`). |
| `slh_dsa` | FIPS 205 (Aug 2024 final) | Pure `SLH-DSA-SHAKE-128s` (`n=16, h=63, d=7, h'=9, a=12, k=14, w=16, sig=7856B`) using iterative zero-recursion treehash over SHAKE256 only. |
| `hybrid` | `draft-connolly-cfrg-xwing-kem` + blaze domain separation | `XWingKeyPair` (`SHAKE256(seed, 96)` expansion, `SHA3-256` combiner with `\.//^\`), `Psk` + `mix_psk`, and `HybridVerifyingKey` (`Ed25519 + SLH-DSA-SHAKE-128s`). |
| `recommended` | — | Opinionated type aliases (`KeyExchange`, `PreSharedKey`, `HashSignatureKeyPair`, `HybridVerifyingKey`) and `encapsulate_with_psk` / `decapsulate_with_psk`. |
| `rustls_provider` (`feature = "rustls"`) | `draft-ietf-tls-ecdhe-mlkem`, `draft-ietf-tls-mlkem` | `SupportedKxGroup` for `X25519MLKEM768`, `SECP256R1MLKEM768`, `MLKEM768`, `MLKEM1024` plus `default_provider()` and `provider_with_policy(TlsPolicy)`. |

## 3. `bstd::crypto::recommended` surface

`bstd` (`crates/blaze-std`) re-exports `blaze_pqc::sha3` under `bstd::digest` and exposes
`blaze_pqc::recommended`, `blaze_pqc::ml_kem`, `blaze_pqc::slh_dsa`, and `blaze_pqc::hybrid` under
`bstd::crypto`. Callers import `bstd::crypto::recommended::*` instead of hand-assembling raw
primitives, ensuring explicit entropy arguments, constant-time equality, domain-separated PSK
mixing, and automatic zeroization on drop.

## 4. Default TLS 1.3 policy (`blaze-http` & `bgit`)

With the `rustls` feature enabled, `blaze_pqc::rustls_provider::default_provider()` configures:

- **Key exchange preference (`HybridPostQuantumPreferred`):** `X25519MLKEM768`,
  `secp256r1MLKEM768`, `MLKEM768`, `MLKEM1024`, then classical `X25519`, `SECP384R1`, `SECP256R1`.
  `X25519MLKEM768` exposes `hybrid_component() -> Some((NamedGroup::X25519, ..))` so `rustls`
  offers both shares in the initial `ClientHello` with zero extra round trips against classical
  servers.
- **Cipher suite priority:** 256-bit TLS 1.3 suites first (`TLS13_AES_256_GCM_SHA384`,
  `TLS13_CHACHA20_POLY1305_SHA256`), then `TLS13_AES_128_GCM_SHA256`, followed by 256-bit-first
  TLS 1.2 suites for legacy compatibility.
- **Strict mode (`TlsPolicy::PostQuantumRequired`):** Restricts `kx_groups` solely to
  `[X25519MLKEM768, SECP256R1MLKEM768, MLKEM768, MLKEM1024]` and `cipher_suites` solely to
  `[TLS13_AES_256_GCM_SHA384, TLS13_CHACHA20_POLY1305_SHA256]`.

`blaze-http` and `bgit` adopt `blaze_pqc::rustls_provider::default_provider()` by default so all
HTTPS, HTTP/3, and Git-over-HTTPS transfers negotiate `X25519MLKEM768` + 256-bit AEAD wherever
the remote endpoint supports it.

## 5. Verification strategy

1. **FIPS 202 KATs:** Official NIST SHA3-256, SHA3-512, SHAKE128, and SHAKE256 test vectors
   (empty input, `"abc"`, multi-block inputs, and chunked streaming/squeezing parity).
2. **RFC 7748 KATs:** Vectors 1 and 2, 1,000-iteration ladder check, Alice/Bob DH agreement, and
   low-order all-zero rejection.
3. **FIPS 203 ML-KEM invariants & planted-bug control:** NTT/INTT/MultiplyNTTs equivalence against
   schoolbook polynomial multiplication mod `(X^256 + 1, 3329)`, exhaustive Barrett `Compress_d`
   check, ML-KEM-768 and ML-KEM-1024 round-trips, FIPS 203 §7.2/§7.3 invalid modulus and `H(ek)`
   rejection, domain-separation check (`G(d || k)`), implicit rejection matching `SHAKE256(z || c)`,
   and a planted-bug control verifying that disabling implicit rejection is caught.
4. **FIPS 205 SLH-DSA-SHAKE-128s verification:** Full deterministic and hedged keygen/sign/verify
   round-trips, tampered message/context/signature-region/public-key rejection, and 255-byte
   context bound enforcement.
5. **Hybrid & `rustls` provider checks:** X-Wing round-trips and weak classical share rejection,
   PSK domain/key binding, hybrid Ed25519 + SLH-DSA rejection checks, in-process `X25519MLKEM768` /
   `SECP256R1MLKEM768` / `MLKEM768` / `MLKEM1024` `rustls` key exchanges, and policy ordering
   assertions, followed by live TLS 1.3 handshakes through `blaze-http`.
