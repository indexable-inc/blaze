---
status: current
summary: "Blaze's 2040 end-to-end proof-carrying verification engine: zero external Lean binary, zero .lean glue files, direct IR-to-CIC lowering into Blaze's #![no_std] #![forbid(unsafe_code)] Lean 4 CIC kernel (blaze-cert), self-checked zero-axiom prelude (45 theorems), falsify-first + vacuity controls, proof-producing arithmetic/bitvec/refinement LCF solver, symbolic LIR translation validation across all 2^64 inputs, kernel-minted CertifiedParamProof feeding semproof, portable .export certificates round-trip audited in a fresh kernel, and first-class `blaze prove` + `blaze check --verify`."
date: 2026-12-03
---
# Proof-Carrying Compilation 2040: Unified In-Process CIC Verification

## What and why

Earlier plans ([formal-verification.md](../../../plan/design/formal-verification.md), [proofs-for-sans-io.md](../../../plan/design/proofs-for-sans-io.md))
emitted textual `.lean` files and spawned an external `lean`/`lake` toolchain beside `src/`. That
architecture carries a large, fragile seam: two source trees, an external prover binary, a trusted
text emitter, and optimizer passes that remain uncertified or only sampled.

Blaze already owns a `#![no_std]`, `#![forbid(unsafe_code)]`, explicit-allocator Lean 4 Calculus
of Inductive Constructions (CIC) kernel (`crates/blaze-cert/src/lean_kernel.rs`) and a
deterministic, fuel- and seed-controlled LCF auto-prover (`crates/blaze-cert/src/lean_auto.rs`).
The 2040 end state collapses the entire verification stack into one in-process, proof-carrying
pipeline with **zero external prover binaries** and **zero `.lean` glue files**:

1. **Self-checked CIC Prelude (`blaze_cert::cic_prelude`).**
   Registers core logic (`True`, `False`, `Not`, `And`, `Or`, `Iff`, `Eq`), `Bool`, `Nat`, fixed-width
   `Word`/`BitVec`, `Outcome` (`ok`, `trap`, `ub`, `diverge`) with CompCert/Alive2 `Outcome.Refines`,
   bounded refinement predicates (`NonZero`, `InRange`, `Le`, `Lt`), and `Machine` (generic all-runs
   state-machine induction) directly via `KernelEnv::check_decl`. Every algebraic, boolean, bitwise,
   refinement, and induction lemma is a concrete CIC proof term checked by `KernelEnv` with **zero
   extra axioms** beyond `DEFAULT_ALLOWED_AXIOMS` (`propext`, `Classical.choice`, `Quot.sound`).

2. **Portable `.export` Certificate Round-Trip (`KernelEnv::export_theorem_cert` / `load_export`).**
   `lean_kernel` supports full inductive/constructor/recursor export (`#IND`, `#CTOR`, `#REC`) in
   addition to `#AX`, `#DEF`, `#THM`, `#QUOT`. Every proved theorem serializes to a deterministic,
   self-contained Lean 4 `.export` certificate that is independently re-checked in a fresh
   `KernelEnv::load_export` (and can be checked by any external Lean 4 kernel).

3. **Direct IR → CIC Lowering + Falsify-First + Proof-Producing LCF Solver (`blaze_cert::cic_ir`, `cic_solver`, `cic_world`).**
   - `CicFn`, `CicExpr`, `CicContract`, `CicObligation` lower directly into in-memory `KernelEnv`
     `ExprId` terms — no textual Lean emitter.
   - **Falsify-first:** before spending proof fuel, a deterministic evaluator checks narrow domains
     exhaustively and wider domains via SMT corner cases + seeded SplitMix64 sampling, immediately
     reporting `ProveVerdict::Refuted { counterexample }` on false theorems (e.g. `x > x`).
   - **Vacuity / planted-bug control:** contracts with unsatisfiable preconditions or vacuous
     conclusions are flagged by name so empty theorems cannot pass silently.
   - **Proof-producing solver:** normalizes algebraic/boolean/bitwise/arithmetic goals and splits
     branches into concrete CIC proof terms (combining congruence closure, `Nat`/bitvector
     `omega`-style linear arithmetic proof construction, and `lean_auto::auto_prove_portfolio`),
     verified by `KernelEnv::verify_theorem` with strict axiom auditing (rejecting `sorryAx` and
     any rogue axiom).
   - **Self-certifying state machines (`cic_world`):** proves `init => wf`, `wf /\ allows => wf'`,
     `wf => prop`, composes them with kernel-checked `Machine.invariant_all_runs` inside `KernelEnv`,
     and checks real-world conformance traces against the same `allows` predicate.

4. **Symbolic Proof-Carrying LIR Translation Validation & Kernel-Minted `semproof` (`blaze-lir`).**
   - `blaze_lir::simplify::cert_validate` lowers `(before: View, after: View)` SSA LIR functions
     directly into `KernelEnv`, falsifies first, and synthesizes a **symbolic universal CIC
     equivalence proof** (`∀ args, Outcome.Refines (after args) (before args)`) covering all
     $2^{64k}$ inputs, audited in a fresh `KernelEnv`.
   - `blaze_lir::simplify::semproof::CertifiedParamProof` enforces Rule 74 (`verify-once`): range
     and `NonZero` optimization facts are minted only from a kernel-verified `ProofCertificate`,
     and `apply_certified_semantic_proofs` optimizes and certifies the resulting LIR in one closed
     loop.

5. **First-Class CLI (`blaze prove` & `blaze check --verify`).**
   - `blaze prove [path] [--fuel N] [--seed S] [--validate-lir] [--export-certs <dir>] [--view person|agent|json]`
     parses real Rust/Blaze files with Blaze's `parser`, extracts `#[blaze::theorem]` and
     `requires`/`ensures`/`-> (r: T)` contracts, runs the full in-process CIC pipeline, optionally
     certifies live `blaze-lir` optimization passes, and reports deterministic structured verdicts
     with BLAKE3 certificate digests.

## Losing alternative

Emitting `.lean` source files beside `src/` and shelling out to an external `lean`/`lake` binary:
two source trees to synchronize, an external toolchain dependency, uncertified optimizer passes,
and process-spawn overhead on every incremental edit.

## Cost budget & TCB

- **Incremental floor:** one BLAKE3 key lookup per unchanged item; zero external process spawns;
  fresh-kernel `.export` replay is linear in proof term size.
- **Trusted Computing Base (TCB):** `blaze_cert::lean_kernel` (`#![no_std]`, `#![forbid(unsafe_code)]`),
  the IR→CIC semantic correspondence (audited by falsify-first differential execution), and
  world-conformance tests against real OS/hardware. Every tactic, normalizer, and search heuristic
  is untrusted LCF code verified by `KernelEnv`.
