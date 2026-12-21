---
name: build-and-test
description: Load before building the native compiler, testing Rust packages or choosing a landing gate.
---

# Build and test

Run on the Mac or in an ix virtual machine. Give each Linux lane one ix machine and remove it when done.
Never use an Amazon Web Services machine. Never run hvbox or Hypervisor.framework.
If `~/.blaze/store` breaks, stop. Preserve the error, reproducer and store for repair.
Never bypass a broken store with a scratch home.

## Native compiler

Run these commands in `compiler/` with Zig 0.17.1.
On Apple silicon keep the default backend. `-fno-llvm` exhausts memory and `-fincremental` crashes the linker.

| When | Command |
| --- | --- |
| Check the compiler and both Zig test roots without linking | `zig build check` |
| Run a focused test in debug mode | `zig build test -Dfilter=<topic> --summary all` |
| Before landing | `zig build test && zig fmt --check .` |
| For code generation, hardware kernel changes or releases | `zig build test-bench` |
| Try the local compiler on a Rust project | `zig build run -- check <path> --stats` |

A filter replaces the default namespaces. Repeat `-Dfilter` for a union of substrings.
Five unnamed tests run even for a miss. Check that the count rises above five.
Trust the exit status and build summary. Output on stderr can produce a misleading "failed command" line.
Run ReleaseFast and checks for all three target systems once after final rebase for installs, operating system changes, code generation or releases.

## Rust projects, including the older compiler in `crates/`

Use Blaze for Rust builds and tests. Reserve `rustc` for comparing output on newly passing leaf crates.
Native `blaze check` skips function bodies. Exercise changed bodies with `blaze test -p <crate>` or `blaze run <path>`.
Keep user code, build scripts and procedural macros sandboxed. Stop if isolation is unavailable.
Keep a five-second watchdog per just-in-time test.
For a new workspace, cap memory first. Use `blaze climb <workspace> --json` to group failures from leaf crates up.
Prioritize causes by `crates_unlocked` and `hits` in each track.
The command updates `.blaze/climb-state.json` in the workspace even with `--json`.
For slow runs follow [profiling](../perf-and-tracing/SKILL.md). For failures use [debugging](../debugging/SKILL.md).
