---
status: current
summary: "Blaze's primary typed REPL and stateful `blaze eval --session` interface: relational crate pipelines, Datalog-complete `fixpoint`/`reachable_from`/`sccs`, canonical `BuildSpec`/`EmitMode`, `.blzrepl` orthogonal persistence, and minimal CLI wrappers."
---
# `blaze repl` & `blaze eval`: Primary Typed Workflow Interface

`blaze repl`, stateful `blaze eval --session <name>`, and the `blaze_eval` MCP tool share one typed relational and JIT Rust engine over `blaze-api` and `blaze-repl`.

## Sharp Boundary: Minimal CLI vs. Typed REPL

- **Minimal CLI for first-time humans:** `blaze check`, `blaze build`, `blaze run`, `blaze test`, `blaze repl`, `blaze eval`, `blaze login`, `blaze self` — plus strict JSON specs (`blaze build '{...}'`) and one clean `--emit=jit|precompiled|bundle|standalone` shorthand.
- **Primary workflow for agents and power users:** multi-crate selection, dependency/reverse-dependency cones, Datalog-complete recursion, cycle detection, multi-target/PGO builds, and filtered test pipelines live directly in `blaze repl` / `blaze eval --session` / `blaze_eval`.

## Canonical `BuildSpec` & `EmitMode`

One tagged enum in `crates/blaze-api/src/build_spec.rs` replaces build flag soup:

| `EmitMode` | CLI `--emit` | Meaning |
| :--- | :--- | :--- |
| `Jit` (default) | `--emit=jit` | Lazy JIT `CodeRecord`s in store + persisted PGO |
| `Precompiled` | `--emit=precompiled` | Eager parallel `CodeRecord`s in store, zero AOT linking |
| `Bundle` | `--emit=bundle` | Self-contained portable `CodeRecord` bundle + PGO hot tier |
| `Standalone { link }` | `--emit=standalone` | Native Mach-O/ELF binary (`link: Full` on `--release`, `Incremental` on dev) |

Passing strict inline JSON to `blaze build '{...}'`, `blaze test '{...}'`, or `blaze run '{...}'` decodes through `blaze_api::decode_build_spec_json` (refusing unknown keys and illegal combinations with a `FixBox` hint).

## Typed Relational Pipelines & Datalog Completeness

Workspace crates are exposed as a first-class topologically ordered `CrateSet` (`crates`), with single-batch parallel action dispatch (`.check()`, `.build(...)`, `.test(...)` invoke ONE parallel Blaze execution per step — never N serial calls):

```rust
crates
  .rdeps("blaze-flow")
  .where(|c| !c.is_proc_macro)
  .build(.{ emit: Precompiled, profile: Release })
  .test(.{ filter: "dst" })
```

Full stratified Datalog expressive power composes directly into `.build(...)` / `.test(...)` / `.inspect()`:

```rust
// Conditional transitive closure (stops at proc-macro barriers):
fixpoint(crates.package("blaze-flow"), |s| s.direct_rdeps().where(|c| !c.is_proc_macro))
  .build(.{ emit: Precompiled, profile: Release })

// Arbitrary edge-predicate reachability:
reachable_from(crates.package("blaze-cli"), |a, b| a.depends_on(b) && b.edition == "blaze-2026.11")

// Iterative Tarjan strongly connected components & cycle detection:
crates.sccs().where(|r| r.is_cycle).sort_by("scc_id")
```

## Dual Output Over One Typed Core

- **Non-TTY `blaze repl`, `blaze eval`, and `blaze_eval` MCP:** emit token-efficient **`blaze-tab`** (`[[col1 col2]; [v1 v2] ...]`, zero ANSI escapes, zero repeated JSON keys).
- **Interactive TTY `blaze repl`:** renders an aligned human table over the exact same typed rows.

## Stateful File-Backed Sessions (`.blzrepl` + Optional `0600` Socket)

```sh
blaze eval --session dev 'let core = crates.rdeps("blaze-flow").where(|c| !c.is_proc_macro)'
blaze eval --session dev 'core.build(.{ emit: Precompiled, profile: Release }).test(.{ filter: "dst" })'
blaze eval --sessions
blaze eval --session dev --reset
blaze eval --session dev --close
```

- **File-backed first:** set `--session <name>` or `BLAZE_SESSION=<name>`; versioned `BLZREPL1` snapshots live at `~/.blaze/repl/<ws-hash>-<name>.blzrepl` (`0600` in a private `0700` dir), persisting pure values (`CrateSet`, `Table`, `BuildSpec`, scalars) and relocatable closures (`CodeId` + base-relative `env_bytes` + `using` capability descriptors, plus AST lambdas). Non-persistent OS handles are typed `EphemeralHandle` and skipped cleanly.
- **Optional warm accelerator:** first call auto-spawns a lightweight background worker on `~/.blaze/repl/<ws-hash>-<name>.sock` (`0600`, 30-minute idle auto-exit). If the worker idles out or the machine restarts, the next turn seamlessly reloads `.blzrepl` with zero lost state.
