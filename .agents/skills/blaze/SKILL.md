---
name: blaze
description: Load when starting any Blaze task, selecting a toolchain, running focused checks or isolating a failure.
---

# Start here

Trace the failing command before porting fixes between implementations.
Use the [native symptom map](../../../compiler/README.md) and [CLI dispatch](../../../compiler/src/main.zig)
for Zig. For Rust workspace roles and wired codegen tiers, see the [generated inventory](../../../agents/LIVE_REALITY.md).
If a known fact disappears from search, run `blaze know --check` and repair its
[condition](../../../agents/know.md). Search hides failed checks.

| Task | Read |
| --- | --- |
| Semantics, cache reuse, profiling or hangs | [compiler](../compiler/SKILL.md) |
| Rust drivers, storage, validation or simulation | [bstd](../bstd/SKILL.md) |
| Issues, pull requests or publication | [landing](../landing/SKILL.md) |
| Docs, scripts, instructions, diagnostics or reports | [writing](../writing/SKILL.md) |
| Harness systems, views or captures | [harness](../harness/SKILL.md) |

## Focus a run

- On Apple silicon keep Zig's default backend. `-fno-llvm` exhausts memory and
  `-fincremental` can crash the linker.
- In `compiler/`, try the local executable with `zig build run -- check <path> --stats`.
  Repeat `-Dfilter` for a union. This replaces the default namespaces in
  [build.zig](../../../compiler/build.zig). Unnamed tests can pass on a miss.
  Compare `--summary all` with a deliberately unmatched filter before trusting the count.
- For a new workspace, cap memory first. `blaze climb <workspace> --json` writes
  `.blaze/climb-state.json` even in JSON mode. Rank blockers by `crates_unlocked` and `hits`.
  Keep a five-second watchdog per JIT test.

## Locate a Mac crash

For a stripped Apple silicon executable, capture stderr from
`blaze build <path> -o <output> --function-map`. Reproduce with that exact binary.
Use the fault address and loaded image base from the matching report in
`$HOME/Library/Logs/DiagnosticReports/*.ips`. Subtract the base and the image-relative
start of `__text` (see `otool -l <output>`). Choose the greatest hexadecimal
`fn` offset at or below the result. Regenerate the map after every rebuild.
