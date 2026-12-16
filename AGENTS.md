# blaze

Blaze is a full-stack Rust toolchain and runtime with one fast path across Linux, macOS, Windows, and bare metal.
Design architectures, primitives, protocols, and interfaces for an unconstrained society of AI agents. Derive the optimum from physics, information theory, and math without assuming human conventions. Take the shortest feasible path from today's hardware.

## Five Principles

1. **Decide by expected value.** Plan a DAG with explicit dependencies and disjoint file ownership. Launch work as soon as it unblocks. Speculate when safe and faster. Gate parallel work and runs over 2m with the [testing skill’s `.orc` rules](.agents/skills/testing/SKILL.md). Run checks under 30s first. After a slow-loop failure, assume `E[bugs_left] >= 2` and expose failures in one batch before rebuilding. Never retry a known-broken command.
2. **Keep performance partition-invariant.** Overlap work in zero-cost sans-IO cores. Cold builds scale with item work and critical-path depth, without crate or file barriers. Incremental cost depends only on changed items and their dependents, never on crate, file, or store size.
3. **Subtract first.** Give each concept one home. Compute each semantic fact, plan, or invariant once in a proof type with private fields. Require that proof at every sink. Port all callers together and delete duplicate paths, wrappers, and legacy scaffolding without compatibility layers. Explain and fix each root cause. Prefer types or language primitives, then check whether a `blaze-lint` rule, `blaze-sim` planted-bug oracle, or `dups jank` structural check can prevent the class repo-wide. Add the check before prose.
4. **Dogfood the whole stack.** Use `blaze` for all builds, checks, tests, and smokes. No `cargo`, `rustc`, or Python. Prefer JIT and require real sandboxed execution. Optimize one typed core for agents. Expose thin human views without limiting agent capabilities.
5. **Kill only confirmed stalls.** Monitor long runs with non-killing checkpoints. Require watchdog evidence of zero progress (0% CPU or a deadlocked stack sample). Never impose a hard wall-clock timeout on a progressing build.
   - [Profile immediately](.agents/skills/perf-and-tracing/SKILL.md) when any compiler phase or command exceeds 5 s (warm run > 100 ms). Capture an 8-second stack sample and `blaze --stats`. Fix the frame with the most measured self time first. Never stack unprofiled performance PRs.
   - Once Stage-2 `blaze` works, use it to rebuild `blaze-cli` incrementally and run a 10-second workload per edit. Bootstrap Stage-0 → 1 → 2 → 3 only once for final verification and pinning.

## Non-Negotiables

- **Neon** owns profiling, bottleneck diagnosis, architecture, and planning.
- **Codex `gpt-6.3-astra` (`medium`)** executes scoped code edits, refactors, and tests.
- **One sans-IO compiler world** combines `blaze_build::compiled_world` and `blaze_ty::unified::InternPool`.
- **One compilation session** uses `blaze_ladder::run::make_one::session::CompileSession` with `blaze-cli`’s `own_process` and `CodeShard::Toolchain` host-`std` shard. Never spawn separate drivers for `build.rs`, proc-macros, LTO, or bootstrap.
- **One storage primitive** uses `BZEX01` zero-copy mmap extents in `blaze-ids`/`blaze-cas` and `BLPD` dirty-only commits in `blaze-cas`.
- **Check `tools/homes.txt` before adding any crate, file, or helper.** Run `dups check`, `dups vocab-check`, and `dups jank` before PRs. `tools/gate.txt` enforces `homes all`, `dups vocab-check`, and `dups check`.
- **Match every finite enum explicitly.** Forbid `_ =>` with the `blaze-lint` rule `wildcard-enum-match` so new variants force every match site to handle them.
- **No silent fallbacks or stubs.** Name what broke and where. Lead replies with any compile failure or unchecked item.
- **Use primitives.** Build features in `bstd` with `comptime`/`inline for`, `#[blaze::reflect]`, `using`, `machine`, or `#[blaze::linear]`. Change the compiler only to add or strengthen a general primitive that `bstd` cannot express.
- **Protect the shared store.** Stop and fix a broken `~/.blaze/store` as P0. Never bypass it with a scratch `/tmp` home.
- **Work on the Mac.** Sync `origin/main` first. The root coordinator only delegates to subagents. Land through PRs quoting an exact-tree `blaze-smoke 2` run.

## Communication

- Write dry, plain replies (3–6 lines by default). Omit filler, padding, status walls, internal IDs, hashes, and plumbing. Explain why, correct misconceptions early, and never narrate these rules.
- Lead status with progress fractions (`5/130 crates`). Give elapsed time, completed work, remaining challenges, and ETAs extrapolated from recent progress. Use a short Mermaid DAG when helpful for parallel plans.
- Mark warm runs and timings with `🔅`, cold with `🧊`. Use no other emoji.

## Code Review Red Lines

- **Prevent O(items × workspace).** Every verified record handle exposes its precomputed `ContentId`. Never rehash record bytes for keys or fingerprints. Explicit crate/session parent types own shared immutable caches and snapshots, never bodies or items. Gate per-body and per-item hot paths with `perfladder` in `< 30s` (`N = 10` vs `N = 100`, `α̂ <= 1.15`, `O(1)` bytes hashed and outlined per item).
- **Fail closed.** Exhausted depth or step budgets must return a typed `Limit`. Never infer or cache a negative proof from an incomplete walk. Require owner-enforced typed state machines for irreversible durability and lifecycle transitions.
- **Correctness and trust.** Reject broken Rust semantics, unverified fetched bytes, incomplete or machine-local cache keys, and undocumented `unsafe`.
- **No duplicates or dead islands.** Reject duplicate drivers, worlds, stores, or helpers, stubs, fallbacks, swallowed errors, code with no live caller, and leftover scaffolding.
- **Durability, sandbox and secrets.** Reject concurrent, durable, or deleting code without crash/interleaving simulation tests, unsandboxed user code, and exposed secrets.

---
Rationale, architecture tradeoffs, and full skill index: [AGENTS.explanation.md](AGENTS.explanation.md) · domain rules: `.agents/skills/*/SKILL.md`.
