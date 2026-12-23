---
status: plan
summary: "Find gaps in Ghostty compatibility and measure terminal throughput."
date: 2026-11-24
phase: partial
built: [packages/vt/src/lib.rs, packages/vt/src/inventory_tests.rs]
---
# Terminal compatibility

## Today

The terminal in `packages/vt/src/lib.rs` has tests in [`packages/vt/src/inventory_tests.rs`](../../../packages/vt/src/inventory_tests.rs). They cover individual
sequences. We still need a way to detect missing cases.

Compare the dispatch tables at Ghostty revision `73534c468` with named test cases.
Each case should check the screen, cursor, style, replies and host effects or
explain a deliberate difference. Include sequences that Ghostty ignores.

Replay Ghostty's `test/fuzz-libghostty/corpus/` and check that every resource limit
holds even on malformed input.

Compare `feed` against libghostty-vt ReleaseFast on identical ASCII, dense SGR and
scrolling workloads. Aim for throughput within 10% in MB/s per core on macOS and Linux arm64.
