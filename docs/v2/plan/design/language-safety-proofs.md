---
status: current
summary: "Blaze's machine-checked language safety suite (crates/blaze-cert/src/lang_safety.rs): six formal language metatheorems across coinductive LRAT, bitvector LRAT, and zero-axiom CIC, paired with three causal planted-soundness-hole controls and the BLAZE-PCC-V1 VerifiedArtifact gate."
date: 2026-12-03
---
# Machine-Checked Language Safety Proofs

`crates/blaze-cert/src/lang_safety.rs` establishes six core language safety metatheorems and three
causal planted-soundness-hole controls directly inside Blaze's `#![no_std]`, `#![forbid(unsafe_code)]`
verification core. Every positive proof is independently re-checked and sealed into a portable
`BLAZE-PCC-V1` envelope that mints a Rule-74 `VerifiedArtifact` proof token.

## 1. Six Machine-Checked Language Metatheorems

| # | Item | Verification Tier | Guarantee Proved |
|---|---|---|---|
| 1 | `lang_safety::memory_and_borrow_safety` | Coinductive LRAT (`coind_cegis`) | Ownership transitions (`Uninit → Owned ↔ SharedBorrowed/MutBorrowed → Freed`), XOR mutability (`!(mut_active == 1 && shared_count > 0)`), zero UAF/double-free (`ub_flag == 0`), and frame-region non-dangling (`max_ref_region >= slot_region`) over all unbounded traces. |
| 2 | `lang_safety::linear_resource_safety` | Coinductive LRAT (`coind_cegis`) | `#[blaze::linear]` lifecycle (`Uncreated → Live → Consumed`): zero leaks on scope exit or `?` early return (`leaked == 0`), zero double-consumption (`double_consumed == 0`), and exact-once invariant (`Consumed ⇔ consume_count == 1`). |
| 3 | `lang_safety::effect_and_capability_soundness` | Bitvector LRAT (`bv_lrat`) | Universal 8-bit effect row lattice laws (`sub(a, b) := (a & !b) == 0`: reflexivity, antisymmetry, transitivity, join LUB) plus capability confinement for `#[blaze::pure]` (`cap == 0 → e_body == 0`) and `#![blaze::sans_io]` (`(cap & (IO\|BLOCK)) == 0 → (e_body & (IO\|BLOCK)) == 0`). |
| 4 | `lang_safety::core_blaze_type_soundness` | Zero-Axiom CIC (`lean_kernel`) | Constructive structural induction in `KernelEnv` proving Wright-Felleisen Type Preservation (`CoreBlaze.preservation`), Progress (`CoreBlaze.progress`), and `CoreBlaze.type_soundness` over `CoreTy` and `CoreExpr` (`valNat`, `valBool`, `inc`, `isZero`, `notB`) with **0 axioms** (`verify_theorem(..., &[])`). |
| 5 | `lang_safety::constant_time_non_interference` | 2-Safety Bitvector LRAT (`bv_lrat`) | Self-composition non-interference (`obs_1 ↔ obs_2` across arbitrary secret pairs) plus exact 32-bit functional correctness for branchless `ct_select` and `ct_eq_mask`. |
| 6 | `lang_safety::incremental_key_soundness` | Bitvector LRAT (`bv_lrat`) | Rule-21 completeness: full key `K = (body, dep_sig, cfg)` implies deterministic output `Q(b1, d1, c1) == Q(b2, d2, c2)`, while omitting `cfg` is refuted with a concrete `TwoValues` collision. |

## 2. Three Causal Planted-Soundness-Hole Controls

Following Rule 23 (`test-the-cause`), every major safety discipline is paired with a broken rule
variant that the checker **must** refute with an explicit counterexample witness:

1. **`planted::mut_aliasing_hole`** — drops the `mut_active == 0` exclusivity check from
   `BorrowShared` in `BorrowRegionMachine`. Must return `CoindVerdict::StepViolated` with an exact
   simultaneous `&mut` + `&` aliasing trace step.
2. **`planted::linear_leak_on_early_return`** — drops the `state != Live` guard on `ScopeExit` in
   `LinearResourceMachine`. Must return `CoindVerdict::StepViolated` witnessing a leaked live handle.
3. **`planted::secret_timing_leak`** — replaces constant-time masking with a secret-dependent branch
   `obs = (secret < 10)`. Self-composition must return `BvVerdict::Refuted` with a diverging pair
   `(secret_1, secret_2)`.

## 3. Composition with the `BLAZE-PCC-V1` Gate

`verify_language_safety_suite(alloc)` runs all 9 items (6 metatheorems + 3 controls) and returns a
`LangPropertyReport` per item:

```text
Metatheorem Proof ──▶ seal_{bitvec_lrat, coinductive_lrat, cic_export}
                         │
                         ▼
               BLAZE-PCC-V1 Envelope (spec_blake3, impl_blake3, cert_blake3, envelope_blake3)
                         │
                         ▼  verify_pcc_envelope / verify_pcc_wire (&EffectManifest::pure_total())
                         │  • Fresh LRAT/RUP check (`verify_lrat_text`) or
                         │  • Fresh CIC kernel replay (`KernelEnv::load_export` + `verify_theorem`)
                         ▼
                  VerifiedArtifact (unforgeable Rule-74 proof token)
```

- Every positive metatheorem carries both a live `VerifiedArtifact` and a serialized `BLAZE-PCC-V1`
  `pcc_wire` payload that independently passes `verify_pcc_wire` against `EffectManifest::pure_total()`.
- `CoreBlaze.type_soundness` exports a self-contained Lean 4 `.export` closure via
  `KernelEnv::export_theorem_cert` and additionally passes `verify_theorem(..., &[])` (zero axioms)
  both before export and after round-tripping into a fresh `KernelEnv`.
- All three planted controls must fail verification and populate `counterexample: Some(...)`; if any
  control silently passes, the suite fails immediately.
