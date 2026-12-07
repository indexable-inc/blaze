---
status: current
summary: "Canonical Blaze technical architecture paper in Typst (`docs/paper/blaze.typ`, compiled to `docs/paper/blaze.pdf`): item-granular content-addressed compilation, `using alloc` and Zero-LCD `bstd`, unified `bzcode10` non-LLVM backend and witness-table generics, three-tier Lean-4-verified AArch64 SFI confinement, in-process CIC verification, and measured systems evaluation."
---
# Blaze: Owning the Full Rust Stack in the LLM Era

This directory holds Blaze's canonical conference-grade technical architecture reference, authored in Typst (`docs/paper/blaze.typ`, styled via `docs/paper/template.typ` and `docs/paper/figures.typ`, with bibliography in `docs/paper/refs.bib`) and compiled to `docs/paper/blaze.pdf`.

## Contents

1. **Software Is Cheap: Why Own the Whole Stack Now?** — horizontal toolchain costs, what flips for frontier AI agent fleets and RLVR loops, Blaze's vertical co-design thesis, and lexicographic trade-off order.
2. **Core Tenets and Charter Principles** — compatibility first with opt-in evolution, mechanical verification at zero runtime cost, edit-proportional builds and one language across silicon, fail-closed sandboxing and bit-exact determinism, and open Sybil-resistant governance formalized in Lean 4 (`ix.dev/blaze/charter`).
3. **Vertical Co-Design in Architecture** — three cross-layer payoffs spanning item-granular page-cache CAS + succinct sync/storage + lazy JIT/incremental linking, Rust-native 2-IR/lints/backend/witness generics/SME2/GPU/ANE, and zero-LCD `bstd` + Lean-4-verified AArch64 SFI (`x27` instruction gas) + proofs feeding `Op::Assume` + hostile DST.
4. **Capability Atlas, Evaluation, and Radical Honesty** — the 7-domain Blaze Capability Atlas, directly measured startup/edit/`blaze-zstd`/storage/compiler numbers, pure-Blaze `v0.20261206.0` Linux ARM64 canary, and an explicit Today vs. Coming Next audit.
5. **Trade-Offs, Related Work, and Conclusion** — six candid architectural trade-offs, related work, threats to validity, and closing synthesis.

## Rebuilding the PDF

```sh
typst compile docs/paper/blaze.typ docs/paper/blaze.pdf
```
