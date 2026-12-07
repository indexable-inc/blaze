---
status: current
summary: "Canonical Blaze technical architecture paper in Typst (`docs/paper/blaze.typ`, compiled to `docs/paper/blaze.pdf`): item-granular content-addressed compilation, `using alloc` and Zero-LCD `bstd`, unified `bzcode10` non-LLVM backend and witness-table generics, three-tier Lean-4-verified AArch64 SFI confinement, in-process CIC verification, and measured systems evaluation."
---
# Blaze Technical Architecture Paper

This directory holds Blaze's canonical conference-grade technical architecture reference, authored in Typst (`docs/paper/blaze.typ`, styled via `docs/paper/template.typ` and `docs/paper/figures.typ`, with bibliography in `docs/paper/refs.bib`) and compiled to `docs/paper/blaze.pdf`.

## Contents

1. **Introduction & Core Thesis** — why crate-granular, LLVM-bound Rust toolchains and third-party vendor walls fail under LLM hill-climbing, Blaze's vertical sovereignty thesis, lexicographic goal order, and workspace scale (`260` crates, `3.8M` lines of Rust, `0` `rustc` call sites).
2. **System Architecture & Content-Addressed Compilation** — sealed `Items`/`Source`, immutable page-cache-only CAS records, complete read-addressed keys, succinct CAS reconciliation, indexing and compaction, BDD presence conditions, Kahn forward-wake + LPT scheduling, and the transactional DBSP overlay in `crates/blaze-code-db`.
3. **Language Extensions & Zero-Cost Library Stack (`bstd`)** — zero-byte allocator containers with `using alloc`, lexical regions and `DropWith` elision, Zero-LCD `#![no_std]` `bstd`, SoA/wire layouts, machines, actors and reflection, GPU CuTe algebra, CPU layouts and schedule proofs.
4. **Compilation Pipeline, Witness Generics & Non-LLVM Backend** — the Author/Lints, Functional Erasure and Silicon Optimizer contract; flat ZIR/AIR, fused lints, contextual e-graphs and MemorySSA; pure-SSA scheduling and register allocation, direct isel, witness-table generics and witness niches; unified `bzcode10` JIT, bundles, PGO, parallel export and incremental linking.
5. **Three-Tier Native Confinement & Formal Verification** — Tier-0 reflection, Tier-1 Lean-4-verified base-relative AArch64 SFI with deterministic fuel, Tier-2 deterministic hypervisors (`hvbox`/KVM/WHPX), in-process CIC verification, Lean-4 proofs, and shrinking DST.
6. **Evaluation & Measured Reality** — fixture measurements, Apple Silicon check times, the Linux ARM64 canary, `blaze-zstd` AArch64 throughput vs. `rustc`/LLVM, cold codegen and parallel linking speedups, self-hosting milestones, and remaining bottlenecks.
7. **Objections, Replies & Future Architectural Directions** — seven steel-manned critiques from the Rust, Python/AI, and systems communities (ecosystem fragmentation, NIH vs. LLM hill-climbing sovereignty, why leave Python, lazy JIT vs. `rustc`+Cranelift+`mold`, explicit capabilities & linearity, native SFI + Code DB vs. WASM + Git, and in-process TCB discipline), each with a reply and concrete open direction.
8. **Related Work** — comparisons with compilation, storage, language and native confinement systems.
9. **Threats to Validity, Conclusion & References** — measurement limits, scope of the evidence, and closing synthesis.

## Rebuilding the PDF

```sh
typst compile docs/paper/blaze.typ docs/paper/blaze.pdf
```
