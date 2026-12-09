---
status: current
summary: "Canonical Blaze technical architecture paper in Typst (`docs/paper/blaze.typ`, compiled to `docs/paper/blaze.pdf`): item-granular content-addressed compilation, `using alloc` and Zero-LCD `bstd`, unified `bzcode10` non-LLVM backend and witness-table generics, three-tier Lean-4-verified AArch64 SFI confinement, in-process CIC verification, and measured systems evaluation."
---
# Blaze: Co-Designing a Language, Compiler, Standard Library, and Sandboxed Runtime

This directory holds Blaze's canonical conference-grade technical architecture reference, authored in Typst (`docs/paper/blaze.typ`, styled via `docs/paper/template.typ` and `docs/paper/figures.typ`, with bibliography in `docs/paper/refs.bib`) and compiled to `docs/paper/blaze.pdf`.

## Contents

1. **Introduction** — horizontal toolchain costs, high-concurrency CI and automated coding agents, Blaze's compatibility and fail-closed hermeticity commitments, and four-pillar architecture summary.
2. **Language Co-Design** — the three-layer Author/Erasure/Silicon contract, drop-in standard Rust, opt-in capabilities/regions, linear/range/error-union types, reflection, direct-style actors, and inline contracts feeding `Op::Assume`.
3. **Compiler, Storage, and Linker Co-Design** — item-granular page-cache CAS, read-addressed cache soundness, transactional DBSP Code DB, succinct sync/indexing/reclamation, flat `ZIR`/`AIR`, fused lints, streaming cold instruction selection, witness-table generics, accelerator extensibility, and incremental linking.
4. **Standard Library Co-Design (`bstd`)** — capability-based standard library (independent of Rust's `std`) with no ambient OS globals, direct OS interfaces, sans-IO cores, edition-scoped non-backwards-compatible evolution in an LLM-native world, abstractions vs. code-first interfaces, dual non-terminal/terminal surfaces, and the shared-core platform/GPU compounding flywheel.
5. **Sandboxed Runtime and Verification** — lazy JIT and `BPG3` profiles, three-tier native confinement with Lean-4-verified AArch64 SFI and deterministic `x27` instruction fuel, 100% deterministic testing (`blaze-sim`, selective tests), and in-compiler formal verification.
6. **Evaluation and Implementation Status** — latency, `blaze-zstd` AArch64 throughput vs. `rustc`/LLVM, mechanism fixtures with explicit baselines, and current limitations.
7. **Discussion, Related Work, and Conclusion** — steelmanned objections and trade-offs (including non-backcompat `bstd` churn and time-horizon realism against incumbent engines), related work, and closing synthesis.

## Rebuilding the PDF

```sh
typst compile docs/paper/blaze.typ docs/paper/blaze.pdf
```
