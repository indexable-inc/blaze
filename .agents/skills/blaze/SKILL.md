---
name: blaze
description: Start any Blaze task here. Select a toolchain, focus checks or isolate a failure.
---

# Start here

Trace the failing command before porting fixes. Zig [guide](../../../compiler/README.md) and [dispatch](../../../compiler/src/main.zig). Rust [workspace and codegen tiers](../../../agents/LIVE_REALITY.md).
Missing fact? Run `blaze know --check` and repair its [condition](../../../agents/know.md). Search hides failed checks.

- [compiler](../compiler/SKILL.md) — semantics, cache, profiling, hangs
- [bstd](../bstd/SKILL.md) — drivers, storage, validation, simulation
- [landing](../landing/SKILL.md) — issues, PRs, releases
- [writing](../writing/SKILL.md) — docs, scripts, instructions, diagnostics, reports
- [harness](../harness/SKILL.md) — systems, views, captures

## Focus a run

- [Build rules](../../../AGENTS.md). On Apple silicon use Zig's default backend. `-fno-llvm` exhausts memory and `-fincremental` can crash the linker.
- For native checks in `compiler/` run `zig build run -- check <dir>`. Group blockers with `zig build ladder -- DIR --rung=flow`.
- Repeated `-Dfilter` selects a union replacing [default namespaces](../../../compiler/build.zig). Unmatched filters fail. Watchdog each JIT test at five seconds.
- Test reuse in `compiler/` with `env -u RUST_BACKTRACE -u RUST_LIB_BACKTRACE -u RUST_TEST_THREADS BLAZE_STD="$HOME/.blaze/library/$(awk -F'"' '/^pub const library_digest / {print $2}' src/store/pins.zig)/library" zig build test -Dfilter="rust.check tests run again only"`. Those variables disable reuse and the case skips. Unset them for `blaze-user test` comparisons too.
