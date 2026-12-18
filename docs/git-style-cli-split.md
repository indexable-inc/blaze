---
status: plan
summary: Split compiler execution from network, terminal and tool commands behind a sibling-only dispatcher.
date: 2026-12-17
phase: partial
built: [crates/blaze-mux, crates/blaze-fmt/src/bin/blaze-fmt.rs, crates/blaze-ctx/src/bin/blaze-ctx.rs, crates/blaze-tool-repl, crates/blaze-tool-mcp]
unbuilt: [crates/blaze-compile, crates/blaze-net, crates/blaze-tui]
---
# Git-style CLI split

## Today

The installed target in `crates/blaze-cli/Cargo.toml` is still named `blaze`.
`crates/blaze-mux` builds a separate zero-dependency dispatcher called `blaze-mux`.
It forwards all arguments after the program name, including the command word.
`crates/blaze-fmt/src/bin/blaze-fmt.rs` and `crates/blaze-ctx/src/bin/blaze-ctx.rs`
accept direct calls and that forwarded form. `crates/blaze-tool-repl` and
`crates/blaze-tool-mcp` already own the REPL and MCP executables.

The mux only tries siblings of its own executable. Core routes try `blaze-compile`,
`blaze-core`, then `blaze-cli`. A package name alone cannot satisfy this lookup.
Tools have one candidate each. If no executable sibling is found, the mux
lists the paths it tried and exits with code 127. The blaze-lint and
blaze-bench packages still need executable targets. The blaze-tool-query
package provides `blaze-login`, but the mux routes login to `blaze-net`.
Unknown names fail before lookup. The older
[command graph](git-subcommand-graph.md) describes a different search policy
and an earlier snapshot with 66 direct and 129 total default dependencies.

## Direct dependency cut

The following partition covers all 84 keys in the CLI's normal dependencies,
including the optional HTTP edge enabled by default. It excludes development
dependencies. H579 would keep 74 direct edges and move 10. Keeping an edge
may require narrowing its features or splitting its implementation.

| Proposed owner | Count | Direct dependencies |
|---|---:|---|
| Compiler requests and scheduling | 6 | `blaze-driver`, `blaze-drive`, `blaze-engine`, `blaze-answer`, `blaze-build`, `blaze-lazy-demand` |
| Compiler frontend | 9 | `blaze-zir`, `blaze-lex`, `parser`, `blaze-surface`, `blaze-format`, `blaze-typeck`, `edition`, `blaze-scope`, `blaze-expand` |
| Code generation and execution | 13 | `blaze-ladder`, `blaze-tier`, `blaze-lir`, `blaze-export`, `blaze-launch`, `blaze-native`, `blaze-code`, `blaze-emit`, `blaze-bpg2`, `blaze-run`, `blaze-launch-rt`, `blaze-sfi-verify`, `blaze-profile` |
| Local storage and identity | 10 | `blaze-cas`, `blaze-keyed`, `blaze-hash`, `blaze-hex`, `blaze-ids`, `blaze-sha256`, `blaze-blake3`, `blaze-core`, `blaze-id`, `blaze-sha1` |
| Compiler workspace and local sources | 12 | `blaze-paths`, `blaze-apple-sdk`, `blaze-env`, `blaze-manifest`, `blaze-unit-graph`, `blaze-proc-macro`, `blaze-build-script`, `blaze-world`, `blaze-toolchain`, `blaze-fetch`, `blaze-git`, `blaze-toml` |
| Compiler runtime and reports | 10 | `blaze-sys`, `blaze-std`, `blaze-own`, `blaze-mem`, `blaze-meter`, `blaze-api`, `blaze-data`, `blaze-causal`, `blaze-report`, `blaze-text` |
| Compiler command adapters | 14 | `blaze-cli-cmd`, `blaze-cli-core`, `blaze-cli-daemon-wire`, `blaze-cli-fault`, `blaze-cli-inputs`, `blaze-cli-journal`, `blaze-cli-pgo`, `blaze-cli-records`, `blaze-cli-sandbox`, `blaze-cli-source`, `blaze-cli-spec`, `blaze-cli-store-ops`, `blaze-cli-test-cone`, `blaze-cli-ui` |
| Network sibling | 6 | `blaze-cli-peer`, `blaze-cli-prebuilt`, `blaze-remote`, `blaze-h1`, `blaze-http`, `blaze-git-fetch` |
| Terminal sibling | 1 | `blaze-screen` |
| Lint sibling | 2 | `blaze-cli-lint`, `blaze-lint` |
| Shared sibling runtime | 1 | `blaze-tool-rt` |

The wider budget is roughly 65–75 compiler crates and 180 workspace crates
outside the compiler in the 253-crate planning baseline. These are targets.
The table counts direct edges only. Transitive dependencies overlap, and even
one retained edge can pull in a large compiler or transport stack. Recompute
the unique closure after feature resolution using the graph's counting rules.

## H579 carve-out

1. Move the compiler entry to `crates/blaze-compile`. Keep check, build, run
   and test on one compilation session, including sandboxed macro and build
   script execution. Keep eval, clean, store, bootstrap, why, explain,
   warm-toolchain, help, version and leading flags on the core route. Preserve
   causal records for why, timing reports from blaze-cli-ui and local lock
   planning from blaze-fetch. A missing source must identify the required fetch.
2. Put fetch, publish and login in `crates/blaze-net`. Move remote cache,
   peer and prebuilt transport there. Keep verified source records and local
   store operations available offline. Remove the compiler's requests feature
   on blaze-std and fetch activations on proc macros, prebuilt, source and
   store adapters. Audit child defaults and the drive task's fetch dependency
   for indirect HTTP/TLS/QUIC edges. Keep signing and authentication outside
   the compiler.
3. Send progress events to `crates/blaze-tui` for tui and watch. Keep VT,
   interactive UI, CAD, GPU, SQL and benchmark harnesses outside the compiler.
   Keep REPL, MCP, fmt, ctx, lint and bench as separate siblings. Preserve
   check-time lint policy through typed findings. The compiler's blaze-format
   dependency is separate from the fmt command.
4. Before installing the mux as blaze, verify tool argument handling and
   internal calls such as MCP's rpc request. Account for legacy commands
   absent from the mux allowlist. Package the compiler and tools side by
   side, test missing siblings, then compare cold compiler and warm item
   work with the same target, features and store contents.

## One item store

All binaries share `~/.blaze/store`. A verified item's content identity and
its dependency identities, toolchain, target and code generation settings
determine reuse. Two binaries requesting the same compiled item reference one
stored payload, with zero duplicate compilation or storage for that key.
Different features or targets can require distinct items. Each binary still
has its own link output. An edit invalidates the changed items and their
dependents without forcing unrelated tools to recompile.
