---
status: current
summary: "Canonical Blaze technical architecture paper in Typst (`docs/paper/blaze.typ`, compiled to `docs/paper/blaze.pdf`): item-granular content-addressed compilation, `using alloc` and Zero-LCD `bstd`, unified `bzcode10` non-LLVM backend and witness-table generics, three-tier Lean-4-verified AArch64 SFI confinement, in-process CIC verification, and measured systems evaluation."
---
# Blaze Technical Architecture Paper

This directory holds Blaze's canonical conference-grade technical architecture reference, authored in Typst (`docs/paper/blaze.typ`, styled via `docs/paper/template.typ` and `docs/paper/figures.typ`, with bibliography in `docs/paper/refs.bib`) and compiled to `docs/paper/blaze.pdf`.

## Contents

1. **Introduction & Core Thesis** — why crate-granular, LLVM-bound Rust toolchains and third-party vendor walls fail under LLM hill-climbing, Blaze's vertical sovereignty thesis, lexicographic goal order, and workspace scale (`260` crates, `3.8M` lines of Rust, `0` `rustc` call sites).
2. **System Architecture & Content-Addressed Compilation** — sealed `Items`/`Source` traits, page-cache-only immutable `blaze-cas` records, read-addressed cache-key completeness (Rule 21), BDD presence conditions (`crates/blaze-cond`), Kahn forward-wake + LPT scheduling, and transactional `crates/blaze-code-db`.
3. **Language Extensions & Zero-Cost Library Stack (`bstd`)** — unified 0-byte-stored-allocator `using alloc: Alloc<'_>` containers, lexical regions (`T in r`), 0-instruction `BumpAlloc` `DropWith` elision, Zero-LCD `#![no_std]` `bstd` (`crates/blaze-std`), `#[repr(soa)]`, `#[repr(wire(v1))]`, `crates/blaze-machine`, `bstd::actors`, and Tier-0 `#[blaze::reflect]`.
4. **Compilation Pipeline, Witness Generics & Non-LLVM Backend** — the three-layer Author/Lints vs. Functional Erasure vs. Silicon Optimizer contract, `crates/blaze-lir` (`aegraph`, MemorySSA), V3 pure-SSA `MFunc`/`misel`/`mopt`/`msched`/`mra`, deforested `DirectFastIselSink` + `mra_fast`, Phase 2–3 Swift-style witness-table generics (`WitnessRef`/`WitnessByVal`), and unified `bzcode10` JIT/`BZBI01`/`BLZPGO01`/parallel `crates/blaze-export`.
5. **Three-Tier Native Confinement & Formal Verification** — Tier-0 reflection, Tier-1 Lean-4-verified base-relative AArch64 SFI (`crates/blaze-sfi-verify`, `crates/blaze-cap`, zero WASM), Tier-2 deterministic hypervisors (`hvbox`/KVM/WHPX), three-tier formal verification (`crates/blaze-cert` in-process CIC kernel, `crates/blaze-formal`, 230 Lean-4 theorems), and shrinking DST (`crates/blaze-sim`, `crates/blaze-check`).
6. **Evaluation & Measured Reality** — directly measured latency, `blaze-zstd` AArch64 throughput vs. `rustc`/LLVM, cold codegen and parallel linking speedups, self-hosting milestones, and an explicit audit of remaining bottlenecks.
7. **Objections, Replies & Future Architectural Directions** — seven steel-manned critiques from the Rust, Python/AI, and systems communities (ecosystem fragmentation, NIH vs. LLM hill-climbing sovereignty, why leave Python, lazy JIT vs. `rustc`+Cranelift+`mold`, explicit capabilities & linearity, native SFI + Code DB vs. WASM + Git, and in-process TCB discipline), each with a reply and concrete open direction.
8. **Related Work, Threats to Validity, Conclusion & References**.

## Rebuilding the PDF

```sh
typst compile docs/paper/blaze.typ docs/paper/blaze.pdf
```
