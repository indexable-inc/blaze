---
status: current
summary: Transitive workspace dependency audit of blaze-cli and inventory of Git-style sibling binaries.
---
# What the Git-style command split removes from blaze

Counts are unique workspace dependencies of `blaze-cli`, including direct dependencies and excluding `blaze-cli` itself. These are manifest counts, independent of link-time dead code elimination.

| Graph | Before | After |
|---|---:|---:|
| Normal dependencies with CLI defaults | 140 | 129 |
| Member-local default override interpretation | 139 | 129 |
| Normal dependencies with CLI defaults disabled | 140 | 127 |
| All declared normal edges, including inactive optional dependencies | 142 | 141 |
| Direct normal dependencies with CLI defaults | 68 | 66 |

Removed from the default closure — `blaze-algebra`, `blaze-alloc-count`, `blaze-arrow-ipc`, `blaze-compute-quic`, `blaze-ecs`, `blaze-h2`, `blaze-hashcons`, `blaze-quic`, `blaze-replay`, `blaze-search`, `blaze-units`.

New in the default closure — none.

Removed direct edges whose targets remain reachable through another dependency — `blaze-comptime-sys`.

## Counting rules

Expand the root manifest's member globs and apply its exclusions. Read each member's normal dependencies and the union of all target-specific normal dependencies, including `cfg(blaze_check)`. Exclude build and development dependencies, nonmembers and third-party packages. Resolve package aliases such as `rustc_lexer`'s `memchr` to `blaze-memchr`. Count each workspace package once.

Start with the CLI's `default` feature (`fetch` and `sandbox`). Propagate requested features, child defaults and optional dependency activations until no edge or feature changes. For inherited edges, [Blaze's manifest reader](../crates/blaze-manifest/src/layout/mod.rs) previously took `default_features` exclusively from the workspace entry and ignored member-level `default-features = false` overrides; this split fixes `layout/mod.rs` to honor `dep.default_features.or(from.default_features).unwrap_or(true)` and disables `blaze-remote` defaults in the workspace. Before the split, `blaze-remote`'s inherited defaults enabled `bucket`, pulling in `blaze-http/h3` and `blaze-quic` even when `blaze-cli` declared `default-features = false` (140 before vs. 129 after; even with CLI defaults disabled, the original bucket feature pulled in HTTP and TLS).

## What stays in the default graph

Each package appears once, grouped by its role. Some are public exports of the standard library. Their presence here does not imply that every command calls their APIs.

- **CLI schema, tool dispatch, compiler requests, diagnostics and progress (5)**  `blaze-api`, `blaze-cli-spec`, `blaze-report`, `blaze-screen`, `blaze-tool-rt`
- **Workspace planning, dependency sources, SDK and toolchain (15)**  `blaze-apple-sdk`, `blaze-base-tools`, `blaze-c`, `blaze-fetch`, `blaze-git`, `blaze-git-fetch`, `blaze-glob`, `blaze-manifest`, `blaze-pack`, `blaze-paths`, `blaze-pins`, `blaze-semver`, `blaze-toolchain`, `blaze-unit-graph`, `blaze-world`
- **Incremental execution, content keys, storage and causal reporting (16)**  `blaze-answer`, `blaze-ask`, `blaze-cas`, `blaze-causal`, `blaze-drive`, `blaze-engine`, `blaze-format`, `blaze-format-core`, `blaze-id`, `blaze-ids`, `blaze-keyed`, `blaze-meter`, `blaze-parquet`, `blaze-record`, `blaze-remote`, `blaze-trace`
- **Parsing, expansion, resolution, checking and lints (22)**  `blaze-borrow`, `blaze-cond`, `blaze-consteval`, `blaze-effects`, `blaze-expand`, `blaze-flow`, `blaze-formal`, `blaze-impls`, `blaze-lex`, `blaze-lint`, `blaze-lint-defs`, `blaze-query`, `blaze-scope`, `blaze-solve`, `blaze-surface`, `blaze-tokens`, `blaze-ty`, `blaze-typeck`, `blaze-zir`, `edition`, `parser`, `rustc_lexer`
- **Lowering, emission, native images, JIT, execution and tests (13)**  `blaze-build`, `blaze-code`, `blaze-emit`, `blaze-export`, `blaze-ladder`, `blaze-launch`, `blaze-launch-rt`, `blaze-lir`, `blaze-native`, `blaze-profile`, `blaze-run`, `blaze-sfi-verify`, `blaze-tier`
- **Host builds, macro execution and capabilities (8)**  `blaze-build-script`, `blaze-cap`, `blaze-comptime`, `blaze-comptime-sys`, `blaze-fact-shim`, `blaze-proc-macro`, `blaze-roots`, `blaze-spawn`
- **System services, allocation, concurrency and shared collections (22)**  `blaze-bitflags`, `blaze-bytes`, `blaze-check`, `blaze-core`, `blaze-fixed`, `blaze-hash`, `blaze-int`, `blaze-kit`, `blaze-lock`, `blaze-machine`, `blaze-mem`, `blaze-own`, `blaze-phf`, `blaze-queue`, `blaze-radix`, `blaze-reclaim`, `blaze-rng`, `blaze-sort`, `blaze-spin`, `blaze-std`, `blaze-swiss`, `blaze-sys`
- **Standard library batteries, data formats and text (14)**  `blaze-base64`, `blaze-cbor`, `blaze-columns`, `blaze-data`, `blaze-hex`, `blaze-json`, `blaze-leb128`, `blaze-math`, `blaze-memchr`, `blaze-regex`, `blaze-tab`, `blaze-text`, `blaze-toml`, `blaze-unicode`
- **Transport, compression, hashes and signatures (13)**  `blaze-blake3`, `blaze-bzip2`, `blaze-deflate`, `blaze-ed25519`, `blaze-h1`, `blaze-http`, `blaze-pqc`, `blaze-sha1`, `blaze-sha256`, `blaze-tar`, `blaze-tls`, `blaze-url`, `blaze-zstd`
- **Lock verification and version warnings (1)**  `blaze-env`

## Why command names can mislead

- `blaze-borrow` uses `blaze-query::Answer` for incremental checks. The query command does not own this dependency. Similarly, `blaze-typeck` uses `blaze-formal`, and `blaze-manifest/native` pulls in `blaze-c`.
- `engine_check.rs` records causal data for `engine_why.rs`. This retains `blaze-causal` and `blaze-parquet`. Build flags and structured compiler requests use `blaze-api`. Core storage and reporting use `blaze-data`.
- Remote source checkout uses both `blaze-git` and `blaze-git-fetch`. The fetch engine independently needs the latter. The procedural macro runtime and world setup also share compiler and source dependencies.
- The CLI, CLI spec, tool runtime, linter and procedural macro runtime all disable `blaze-std` defaults. Its default `batteries` feature keeps the eight optional re-exports available to normal library users. The CLI still requests HTTP/1.1 via `requests`.
- The workspace now disables `blaze-remote` defaults. The cache reader needs neither `bucket` nor `compute`. CLI `fetch` still enables HTTP and TLS, so disabling CLI defaults now removes both. `blaze-comptime-sys` is a direct test dependency and remains reachable through `blaze-launch-rt`.

## In-process commands

- `check` (alias `engine-check`), `build`, `run` and `test` share compilation and execution. The names and units passes use `unused_deps`. The test driver uses `affected_tests` and `engine_start` invokes doctests. None is a standalone command.
- `daemon` and `status` manage the compiler service. `jit-exec` runs generated programs, and `journal-helper` serves checkout state. `engine-dry` and `engine-keys` inspect the incremental engine's stored answers.
- `clean`, `gc` and `store` own state maintenance and publication. The LAN cache command `peer` shares its probe and connection code with `store/take.rs`.
- `toolchain`, `sysroot` and `warm-toolchain` expose the pin, provision libraries and prepare the compiler. `self` manages the binary shelf. `doctor` inspects that shelf's history, the active pin and store heads through `bin_shelf`, `toolchain` and `store_usage`.
- `why` reads the checker's causal records. `explain`, `help` and `version` serve diagnostics, schema and version information locally.
- `ci` calls `engine_check::check_for_ci` and `engine_start::run_tests_status` with live diagnostics. `patch` calls `build::emit_overlay_for_workspace`. `rpc` decodes requests and runs the same compiler entry points in process.
- `install` and `profile` share the core store and prebuilt download transport. `build/bundle_hot.rs` uses `blaze_profile::heat` to select hot symbols. The separate `prof` command handles performance profiling.
- The compiler keeps the `blaze-env` lock reader for version warnings. The environment sibling opts into `commands`. Git checkout reuse in `git_replay.rs` remains on the check and build paths, independent of the reverse debugger. Authentication commands are spelled `login` and `logout`. The existing `eval` route shares `blaze-repl`.

## Sibling binaries

Known command names and aliases come from [the CLI spec](../crates/blaze-cli-spec/src/blaze_app.rs). The [sibling registry](../crates/blaze-tool-rt/src/sibling.rs) assigns each split command a package and executable. For a single executable, use `blaze build -p blaze-tool-replay`. For a shared package, select a binary, for example `blaze build -p blaze-tool-env --bin blaze-home`. Put the executable beside `blaze`, in `$BLAZE_HOME/bin` (by default `$HOME/.blaze/bin`), or on `PATH`. Lookup checks those locations in order and skips empty and repeated candidates.

A third-party `blaze-example` receives the words following `blaze example`, including `--help` and `--no-daemon`. Valid names contain ASCII letters, digits, underscores and hyphens and cannot start with a hyphen. Built-ins, aliases and retired names take precedence. Only registered tools get workspace build hints.

The root workspace already includes `crates/*`. Each executable below has its own binary target.

| Executable | Package directory | Status |
|---|---|---|
| `blaze-codemod` | [`crates/blaze-tool-codemod`](../crates/blaze-tool-codemod/Cargo.toml) | Existing |
| `blaze-deploy` | [`crates/blaze-tool-deploy`](../crates/blaze-tool-deploy/Cargo.toml) | Existing |
| `blaze-env`, `blaze-home`, `blaze-os`, `blaze-update` | [`crates/blaze-tool-env`](../crates/blaze-tool-env/Cargo.toml) | Added |
| `blaze-inspect` | [`crates/blaze-tool-inspect`](../crates/blaze-tool-inspect/Cargo.toml) | Added |
| `blaze-mcp` | [`crates/blaze-tool-mcp`](../crates/blaze-tool-mcp/Cargo.toml) | Existing |
| `blaze-prof` | [`crates/blaze-tool-prof`](../crates/blaze-tool-prof/Cargo.toml) | Added |
| `blaze-prove` | [`crates/blaze-tool-prove`](../crates/blaze-tool-prove/Cargo.toml) | Existing |
| `blaze-query`, `blaze-login`, `blaze-logout` | [`crates/blaze-tool-query`](../crates/blaze-tool-query/Cargo.toml) | Added |
| `blaze-repl` | [`crates/blaze-tool-repl`](../crates/blaze-tool-repl/Cargo.toml) | Existing |
| `blaze-replay` | [`crates/blaze-tool-replay`](../crates/blaze-tool-replay/Cargo.toml) | Added |
| `blaze-man`, `blaze-completions`, `blaze-__complete` | [`crates/blaze-tool-shell`](../crates/blaze-tool-shell/Cargo.toml) | Added |
| `blaze-size` | [`crates/blaze-tool-size`](../crates/blaze-tool-size/Cargo.toml) | Added |
| `blaze-top` | [`crates/blaze-tool-top`](../crates/blaze-tool-top/Cargo.toml) | Added |

## Per-dependency measurements

**Alone** counts the direct package itself and everything it reaches with only that CLI edge enabled. **Unified** follows the same edge after feature unification across the complete CLI. **Exclusive** counts packages lost when deleting that edge and resolving features again. **Declared** and **declared exclusive** repeat the reachability and deletion calculations using every declared normal edge. Overlapping closures cannot be added.

### Before

| Direct dependency | Alone | Unified | Exclusive | Declared | Declared exclusive |
|---|---:|---:|---:|---:|---:|
| `blaze-answer` | 46 | 46 | 0 | 46 | 0 |
| `blaze-api` | 14 | 14 | 1 | 14 | 1 |
| `blaze-apple-sdk` | 1 | 1 | 0 | 1 | 0 |
| `blaze-blake3` | 2 | 2 | 0 | 2 | 0 |
| `blaze-build` | 38 | 54 | 0 | 70 | 0 |
| `blaze-build-script` | 47 | 49 | 0 | 49 | 0 |
| `blaze-cap` | 11 | 11 | 0 | 11 | 0 |
| `blaze-cas` | 34 | 34 | 0 | 34 | 0 |
| `blaze-causal` | 19 | 19 | 2 | 19 | 2 |
| `blaze-cli-spec` | 67 | 68 | 1 | 74 | 1 |
| `blaze-code` | 14 | 20 | 0 | 20 | 0 |
| `blaze-comptime-sys` | 16 | 16 | 0 | 16 | 0 |
| `blaze-core` | 21 | 21 | 0 | 21 | 0 |
| `blaze-data` | 9 | 9 | 0 | 9 | 0 |
| `blaze-drive` | 45 | 45 | 0 | 45 | 0 |
| `blaze-emit` | 20 | 26 | 0 | 30 | 0 |
| `blaze-engine` | 48 | 48 | 0 | 48 | 0 |
| `blaze-env` | 14 | 14 | 1 | 14 | 1 |
| `blaze-expand` | 28 | 33 | 0 | 33 | 0 |
| `blaze-export` | 23 | 28 | 0 | 31 | 0 |
| `blaze-fetch` | 42 | 42 | 0 | 42 | 0 |
| `blaze-format` | 15 | 21 | 0 | 21 | 0 |
| `blaze-git` | 21 | 26 | 1 | 26 | 0 |
| `blaze-git-fetch` | 16 | 22 | 0 | 22 | 0 |
| `blaze-h1` | 8 | 8 | 0 | 8 | 0 |
| `blaze-hash` | 10 | 10 | 0 | 10 | 0 |
| `blaze-hex` | 8 | 8 | 0 | 8 | 0 |
| `blaze-http` | 30 | 31 | 0 | 31 | 0 |
| `blaze-id` | 13 | 19 | 0 | 19 | 0 |
| `blaze-ids` | 17 | 18 | 0 | 18 | 0 |
| `blaze-keyed` | 21 | 22 | 0 | 22 | 0 |
| `blaze-ladder` | 99 | 99 | 5 | 101 | 5 |
| `blaze-launch` | 13 | 13 | 0 | 13 | 0 |
| `blaze-launch-rt` | 45 | 45 | 0 | 48 | 0 |
| `blaze-lex` | 4 | 4 | 0 | 4 | 0 |
| `blaze-lint` | 76 | 78 | 1 | 84 | 1 |
| `blaze-lir` | 16 | 22 | 0 | 26 | 0 |
| `blaze-manifest` | 29 | 29 | 0 | 29 | 0 |
| `blaze-mem` | 11 | 11 | 0 | 11 | 0 |
| `blaze-meter` | 2 | 2 | 0 | 2 | 0 |
| `blaze-native` | 16 | 21 | 0 | 21 | 0 |
| `blaze-own` | 7 | 7 | 0 | 7 | 0 |
| `blaze-paths` | 1 | 1 | 0 | 1 | 0 |
| `blaze-proc-macro` | 91 | 92 | 0 | 94 | 0 |
| `blaze-profile` | 19 | 19 | 1 | 19 | 1 |
| `blaze-remote` | 46 | 46 | 3 | 46 | 2 |
| `blaze-replay` | 11 | 11 | 1 | 11 | 1 |
| `blaze-report` | 16 | 16 | 0 | 16 | 0 |
| `blaze-run` | 18 | 23 | 0 | 25 | 0 |
| `blaze-scope` | 50 | 59 | 0 | 59 | 0 |
| `blaze-screen` | 17 | 17 | 1 | 17 | 1 |
| `blaze-sfi-verify` | 1 | 1 | 0 | 1 | 0 |
| `blaze-sha1` | 1 | 1 | 0 | 1 | 0 |
| `blaze-sha256` | 1 | 1 | 0 | 1 | 0 |
| `blaze-std` | 67 | 67 | 0 | 73 | 0 |
| `blaze-surface` | 18 | 24 | 0 | 24 | 0 |
| `blaze-sys` | 1 | 1 | 0 | 1 | 0 |
| `blaze-text` | 9 | 9 | 0 | 9 | 0 |
| `blaze-tier` | 18 | 24 | 0 | 28 | 0 |
| `blaze-toml` | 11 | 11 | 0 | 11 | 0 |
| `blaze-tool-rt` | 67 | 68 | 1 | 74 | 1 |
| `blaze-toolchain` | 24 | 33 | 0 | 33 | 0 |
| `blaze-typeck` | 42 | 47 | 0 | 49 | 0 |
| `blaze-unit-graph` | 23 | 32 | 0 | 32 | 0 |
| `blaze-world` | 92 | 96 | 1 | 98 | 1 |
| `blaze-zir` | 27 | 37 | 0 | 37 | 0 |
| `edition` | 1 | 1 | 0 | 1 | 0 |
| `parser` | 21 | 25 | 0 | 25 | 0 |

### After

| Direct dependency | Alone | Unified | Exclusive | Declared | Declared exclusive |
|---|---:|---:|---:|---:|---:|
| `blaze-answer` | 46 | 46 | 0 | 46 | 0 |
| `blaze-api` | 14 | 14 | 1 | 14 | 1 |
| `blaze-apple-sdk` | 1 | 1 | 0 | 1 | 0 |
| `blaze-blake3` | 2 | 2 | 0 | 2 | 0 |
| `blaze-build` | 38 | 54 | 0 | 70 | 0 |
| `blaze-build-script` | 47 | 49 | 0 | 49 | 0 |
| `blaze-cap` | 11 | 11 | 0 | 11 | 0 |
| `blaze-cas` | 34 | 34 | 0 | 34 | 0 |
| `blaze-causal` | 19 | 19 | 2 | 19 | 2 |
| `blaze-cli-spec` | 59 | 60 | 0 | 74 | 0 |
| `blaze-code` | 14 | 20 | 0 | 20 | 0 |
| `blaze-core` | 21 | 21 | 0 | 21 | 0 |
| `blaze-data` | 9 | 9 | 0 | 9 | 0 |
| `blaze-drive` | 45 | 45 | 0 | 45 | 0 |
| `blaze-emit` | 20 | 26 | 0 | 30 | 0 |
| `blaze-engine` | 48 | 48 | 0 | 48 | 0 |
| `blaze-env` | 11 | 11 | 1 | 14 | 1 |
| `blaze-expand` | 28 | 33 | 0 | 33 | 0 |
| `blaze-export` | 23 | 28 | 0 | 31 | 0 |
| `blaze-fetch` | 42 | 42 | 0 | 42 | 0 |
| `blaze-format` | 15 | 21 | 0 | 21 | 0 |
| `blaze-git` | 21 | 26 | 1 | 26 | 0 |
| `blaze-git-fetch` | 16 | 22 | 0 | 22 | 0 |
| `blaze-h1` | 8 | 8 | 0 | 8 | 0 |
| `blaze-hash` | 10 | 10 | 0 | 10 | 0 |
| `blaze-hex` | 8 | 8 | 0 | 8 | 0 |
| `blaze-http` | 30 | 30 | 0 | 31 | 0 |
| `blaze-id` | 13 | 19 | 0 | 19 | 0 |
| `blaze-ids` | 17 | 18 | 0 | 18 | 0 |
| `blaze-keyed` | 21 | 22 | 0 | 22 | 0 |
| `blaze-ladder` | 99 | 99 | 5 | 101 | 5 |
| `blaze-launch` | 13 | 13 | 0 | 13 | 0 |
| `blaze-launch-rt` | 45 | 45 | 0 | 48 | 0 |
| `blaze-lex` | 4 | 4 | 0 | 4 | 0 |
| `blaze-lint` | 68 | 70 | 1 | 84 | 1 |
| `blaze-lir` | 16 | 22 | 0 | 26 | 0 |
| `blaze-manifest` | 29 | 29 | 0 | 29 | 0 |
| `blaze-mem` | 11 | 11 | 0 | 11 | 0 |
| `blaze-meter` | 2 | 2 | 0 | 2 | 0 |
| `blaze-native` | 16 | 21 | 0 | 21 | 0 |
| `blaze-own` | 7 | 7 | 0 | 7 | 0 |
| `blaze-paths` | 1 | 1 | 0 | 1 | 0 |
| `blaze-proc-macro` | 83 | 83 | 0 | 94 | 0 |
| `blaze-profile` | 19 | 19 | 1 | 19 | 1 |
| `blaze-remote` | 36 | 36 | 1 | 46 | 2 |
| `blaze-report` | 16 | 16 | 0 | 16 | 0 |
| `blaze-run` | 18 | 23 | 0 | 25 | 0 |
| `blaze-scope` | 50 | 59 | 0 | 59 | 0 |
| `blaze-screen` | 17 | 17 | 0 | 17 | 0 |
| `blaze-sfi-verify` | 1 | 1 | 0 | 1 | 0 |
| `blaze-sha1` | 1 | 1 | 0 | 1 | 0 |
| `blaze-sha256` | 1 | 1 | 0 | 1 | 0 |
| `blaze-std` | 59 | 59 | 0 | 73 | 0 |
| `blaze-surface` | 18 | 24 | 0 | 24 | 0 |
| `blaze-sys` | 1 | 1 | 0 | 1 | 0 |
| `blaze-text` | 9 | 9 | 0 | 9 | 0 |
| `blaze-tier` | 18 | 24 | 0 | 28 | 0 |
| `blaze-toml` | 11 | 11 | 0 | 11 | 0 |
| `blaze-tool-rt` | 68 | 69 | 1 | 82 | 1 |
| `blaze-toolchain` | 24 | 33 | 0 | 33 | 0 |
| `blaze-typeck` | 42 | 47 | 0 | 49 | 0 |
| `blaze-unit-graph` | 23 | 32 | 0 | 32 | 0 |
| `blaze-world` | 84 | 87 | 1 | 98 | 1 |
| `blaze-zir` | 27 | 37 | 0 | 37 | 0 |
| `edition` | 1 | 1 | 0 | 1 | 0 |
| `parser` | 21 | 25 | 0 | 25 | 0 |
