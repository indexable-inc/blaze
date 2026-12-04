---
status: current
summary: "Blaze's 2040 Proof-Carrying Code architecture: inline specs, zero-ceremony proof hints, content-addressed .pcc certificates off git, a three-tier verification core (native bitvector CDCL/LRAT, coinductive CEGIS synthesis, and CIC export kernel), and the zero-trust load-time VerifiedArtifact gate."
date: 2026-12-03
---
# 2040 Proof-Carrying Code Architecture

In an AI-authored codebase, machine code is generated and rewritten faster than humans can audit
it. Trust shifts from reviewing implementation lines to checking mathematical certificates against
concise specifications at load and link time.

## 1. Three Artifacts, Three Lifetimes

Blaze separates what humans author, what solvers need, and what loaders verify:

| Artifact | Where it lives | Who owns it | Committed to git? |
|---|---|---|---|
| **Specs** (`requires`, `ensures`, invariants, effect masks) | Inline next to item signatures | Humans & agents | Yes — source of truth |
| **Proof hints** (tactic seeds, invariant sketches) | Optional inline annotations (target: zero) | Agents / compilers | Only when non-derivable |
| **Certificates** (`.pcc` envelopes: LRAT, CIC `.export`) | Content-addressed store or binary section | Solvers & compilers | **Never** — regenerated or fetched by BLAKE3 |

Keeping `.pcc` certificates out of git prevents proof-script bitrot, eliminates multi-megabyte diff
churn, and lets Blaze re-verify any cached or remote artifact independently against its exact
`spec_blake3` and `impl_blake3` digests.

## 2. Three-Tier Verification Core

No single logic fits both machine-word arithmetic and unbounded structural induction. Blaze splits
proof generation and checking across three complementary tiers inside `crates/blaze-cert`:

1. **Tier 1 — Native Bitvector CDCL + LRAT TCB (`bv_lrat.rs`).**
   Machine integers (`u8..u128`, `i8..i128`, arbitrary `u1..u128`) are bit-blasted directly in exact
   two's-complement semantics with zero Peano `Nat` encoding. An untrusted CDCL solver searches for
   an UNSAT refutation of `spec ∧ ¬impl` (or translation-validation equivalence) and emits a linear
   LRAT proof. Only the ~200-LOC LRAT checker sits in the TCB (`verify_lrat_text`).
2. **Tier 2 — Coinductive Invariants & Proof-Carrying CEGIS (`coind_cegis.rs`).**
   Reactive loops, protocols, and state machines are certified coinductively via two LRAT
   obligations: **initiation** (`Init(s) → Inv(s)`) and **consecution**
   (`Inv(s) ∧ Step(s, s') → Inv(s')`). Counterexample-Guided Inductive Synthesis (CEGIS) turns a
   specification directly into a candidate implementation plus its paired initiation/consecution
   certificates, so specs synthesize verified code rather than only checking hand-written code.
3. **Tier 3 — Dependent CIC Glue Kernel (`crates/blaze-cert/src/lean_kernel.rs` + `crates/blaze-cert/src/cic_prelude.rs`).**
   Unbounded structural induction, higher-order composition, and cross-module theorem glue live in
   a standalone `#![no_std]` Calculus of Inductive Constructions kernel checking Lean 4 `.export`
   streams against `DEFAULT_ALLOWED_AXIOMS` (rejecting `sorryAx` and rogue axioms).

## 3. Canonical Wire Envelope & Load-Time Gate

Every tier seals its output into one portable, content-addressed `PccEnvelope`
(`crates/blaze-cert/src/pcc.rs`), serialized in the deterministic `BLAZE-PCC-V1` text wire format
with exact byte-length prefixes so arbitrary newlines and symbols round-trip losslessly:

- **Cryptographic binding:** `spec_blake3` hashes canonical spec IR/text; `impl_blake3` hashes
  canonical implementation IR or machine code; `cert_blake3` hashes the length-prefixed payload
  pair under domain `blaze.pcc.cert.v1`; `envelope_blake3` hashes version, item name, `CertKind`,
  `EffectManifest` flags, all three inner digests, and both payloads under domain
  `blaze.pcc.envelope.v1`.
- **Effect manifest:** `EffectManifest` declares five statically certified boundaries (`pure`,
  `no_alloc`, `no_panic`, `non_blocking`, `sans_io`). A loader supplies a required policy and
  rejects any envelope where `!env.effects.satisfies(required_effects)`.
- **Zero-trust verification gate (Rule 74 — verify once):**

```text
wire bytes / PccEnvelope
  │
  ├─ 1. Parse canonical BLAZE-PCC-V1 header & length-prefixed payloads
  ├─ 2. Recompute cert_blake3 and envelope_blake3 (reject any 1-bit tamper)
  ├─ 3. Enforce env.effects.satisfies(required_effects)
  ├─ 4. Dispatch to a fresh TCB kernel:
  │       • BitVecLrat      → verify_lrat_text(cnf, lrat)
  │       • CoinductiveLrat → verify_lrat_text(init) + verify_lrat_text(step)
  │       • CicExport       → KernelEnv::load_export + verify_theorem(DEFAULT_ALLOWED_AXIOMS)
  │
  └─ 5. Mint `VerifiedArtifact` (private constructor; unforgeable outside `pcc.rs`)
```

Downstream loaders, linkers, and slot-installers accept only a `VerifiedArtifact` proof token,
making unverified code paths unrepresentable by type.

## 4. Trust Boundary Summary

| Component | In TCB? | Role |
|---|---|---|
| AI code generator / CEGIS synthesizer | No | Produces candidate impl + hints |
| Bitvector CDCL solver / CIC tactic engine | No | Searches for LRAT or `.export` proofs |
| `blaze-blake3` + `crates/blaze-cert/src/pcc.rs` | Yes | Integrity binding, effect policy, token minting |
| LRAT checker (`bv_lrat.rs`) | Yes | ~250-LOC linear unit-propagation refutation check |
| CIC kernel (`crates/blaze-cert/src/lean_kernel.rs`) | Yes | Dependent type checking & axiom allowlist audit |
| Borrow/Move TCB verifier (`crates/blaze-flow/src/cert.rs`) | Yes | ~200-LOC zero-search CFG invariant verifier gating `record::Checked` |
| `blaze-flow` analyzer (`moves.rs`, `loans.rs`) | **No** | Untrusted analyzer; every accepted body is audited by `cert::verify_safety_witness` |
| LIR optimizer (`crates/blaze-lir/src/simplify/`) | **No** | Untrusted rewriter; every pass validated by BitVec LRAT (`certified_opt.rs`, `cert_validate.rs`) |

## 5. Proof-Carrying Borrow Checker & Unknown-Unknown Defense (`crates/blaze-flow`)

Compiler soundness bugs (such as rustc's 2019–2026 nested-index / slice-pattern UAF where
`let [row] = arr;` moves `Proj::ConstantIndex` while `&mut arr[0][...]` borrows `Proj::Index`, or
missing liveness on `StmtKind::Activate(l)`) cannot be eliminated solely by proving standalone toy
models. Blaze enforces defense-in-depth directly on the real compiler IR (`blaze_flow::Flow`):

1. **TCB-Gated Borrow Checking (`crates/blaze-flow/src/record.rs` + `crates/blaze-flow/src/cert.rs`):**
   `blaze_flow::record::check` never mints a `Checked` proof token on trust in `moves.rs` or
   `loans.rs`. Every non-empty clean body within the dense witness bound is audited by the
   independent zero-search TCB verifier (`cert::verify_safety_witness`), which checks entry
   invariants, per-statement safety with full `places_overlap`, and CFG edge preservation directly
   over raw `Flow` tables. If the untrusted analyzer misses a bug, `Checked` is withheld and
   `Record::cert_error` carries the exact `FlowCertError`.
2. **Concrete Cell-Memory Operational Oracle & Soundness-Hole Hunter (`crates/blaze-flow/src/soundness_oracle.rs`):**
   A Miri-style bounded operational interpreter executes real `Flow` CFGs over concrete cells,
   exhaustively branching across every `Switch` target and every runtime `Proj::Index` value
   (`0..len`). Any flow where the oracle witnesses concrete UB (`UseAfterMoveOrUninit`,
   `WriteWhileBorrowed`, `MutAliasing`, `DoubleMove`) while `record::check` returns `proof.is_some()`
   is flagged as a live `SoundnessHoleDetected`. On its first run over 250 generated multi-block
   flows, the hunter uncovered a real unknown-unknown soundness hole: `StmtKind::Activate(l)` did
   not mark `loan.at`'s destination reference local live, permitting conflicting `&mut` invalidation
   between two-phase reservation and activation.
3. **Zero-Drift Projection Verification + Formal LRAT Proofs (`crates/blaze-cert/src/flow_soundness_proofs.rs`):**
   `crates/blaze-flow/src/tests.rs` exhaustively checks the real `pub fn loans::constant_disjoint`
   directly against concrete array cell sets (`> 5,000` pairs, zero transcription drift), paired
   with machine-checked LRAT and coinductive proofs over all five `constant_disjoint` arms,
   `moves::maybe_uninit` overlap, nested-index evaluation order, and RFC 2025 two-phase borrows.

## 6. Full-Stack Verification (`blaze prove --verify-all` & Default-On `blaze check`)

- `blaze check` runs inline proof-carrying verification (`requires`/`ensures`, refinement types
  `x: u32 where ...`, `#[blaze::proof(P)] unsafe`, `#[blaze::synthesize]`, `#[blaze::secret]`
  constant-time, `#![deny(blaze::implicit_overflow)]`) and warn-by-default `Rule::UnprovenUnsafe`
  (`unproven-unsafe`) automatically (`--no-verify` opts out).
- `blaze prove --verify-all` executes all 74 machine-checked obligations across every layer of
  Blaze in-process: Language Safety Metatheory (9), `blaze-flow` Soundness (7), ARM64/Store/Scheduler
  (8), QF_ABV Array Theory & Bounds (5), Self-Certifying LIR Optimizer Rewrites (28), Symbolic LIR
  Pass Translation Validation (9), Coinductive/Liveness Worlds (5), and Proof-Carrying CEGIS (3).
