---
name: blaze
description: Load when starting any Blaze task, selecting a toolchain, running focused checks or isolating a failure.
---

# Start here

Trace the failing command before porting fixes between implementations.
Use the [native compiler guide](../../../compiler/README.md) and [CLI dispatch](../../../compiler/src/main.zig)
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
- On Mac, `dev fast check DIR` checks a package with the edited compiler under Rosetta.
- In `compiler/`, try the local executable with `zig build run -- check <dir>`.
  Repeat `-Dfilter` for a union. This replaces the default namespaces in
  [build.zig](../../../compiler/build.zig). A filter that names no test fails.
- On a failed native build, read the effect counts as overlapping function instances. Each effect shows one call path. A path ending at an indirect call can mean the callee has no effect bound.
- For a blocked workspace, group failures with `zig build ladder -- DIR --rung=flow`.
- Keep a five-second watchdog per JIT test.
