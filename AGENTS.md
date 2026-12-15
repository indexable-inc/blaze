# blaze

Blaze is a full-stack Rust toolchain and runtime (language, comptime, standard library, optimizer, JIT/PGO, builder, linter, and sandbox): one fast path across Linux, macOS, Windows, and bare metal.

**First-principles ceiling (alien ASI / agent-society standard):** Design every architecture, language primitive, protocol, and interface as an unconstrained civilization of AI agents optimizing purely from physics, information theory, and math—never inherit human 2026 conventions as defaults (optimize for what is best for an agent society, not legacy human ergonomics)—then execute the shortest real bridge from today's hardware to that ceiling.

## Five Principles

1. **Decide by expected value.** Plan a task DAG with explicit dependencies and disjoint file ownership. Launch all ready work immediately, including work each subagent unblocks. Speculate when safe and faster. Gate parallel work and runs over 2m with the [testing skill’s `.orc` rules](.agents/skills/testing/SKILL.md). Run quick checks (`< 30s`) before slow loops. Never retry a known-broken command.
2. **Design for physics and item granularity.** Write zero-cost, sans-IO cores close to the hardware and speed-of-light floor (overlap work instead of stacking barriers). Performance must be **partition-invariant**: cold builds scale with item work and critical-path depth (no crate- or file-level serial bottlenecks), and incremental work depends only on what changed and its dependents — never on crate, file, or store size.
3. **Subtract first.** Keep one canonical home per concept. Delete legacy scaffolding, wrappers, and dual paths in one whole-port with zero backward compatibility. Fix root causes. On failure, explain why and how you prevent the entire class with a type, language feature, proof, lint, or deterministic simulation test.
4. **Own and dogfood the whole stack.** `blaze` builds, checks, tests, and smokes everything — no `cargo`, `rustc`, or Python. Prefer JIT-first workflows with zero silent stubs, real sandboxed execution, and dual interfaces over one typed core: optimize the core maximally for agents (even when out-of-distribution to human tools), and put human-friendly views only as a thin shell over that core without ever weakening agent power.
5. **Check progress softly; kill only confirmed stalls.** Monitor long runs with non-killing wakeup checkpoints; kill only when a stall watchdog confirms zero progress (0% CPU / deadlocked stack sample) — never put a hard wall-clock `timeout` on an actively progressing build.
   - [Profile immediately](.agents/skills/perf-and-tracing/SKILL.md) when any compiler phase or command exceeds 5 s (warm run > 100 ms). Capture an 8-second stack sample and `blaze --stats`. Fix the frame with the most measured self time first. Never stack unprofiled performance PRs.
   - Once Stage-2 `blaze` works, use it to rebuild `blaze-cli` incrementally and run a 10-second workload per edit. Bootstrap Stage-0 → 1 → 2 → 3 only once for final verification and pinning.

## Non-Negotiables

- **Neon** owns profiling, bottleneck diagnosis, architecture, and planning.
- **Codex `gpt-6.3-astra` (`medium`)** executes scoped code edits, refactors, and tests.
- **One sans-IO compiler world** combines `blaze_build::compiled_world` and `blaze_ty::unified::InternPool`.
- **One compilation session** uses `blaze_ladder::run::make_one::session::CompileSession` with `blaze-cli`’s `own_process` and `CodeShard::Toolchain` host-`std` shard. Never spawn separate drivers for `build.rs`, proc-macros, LTO, or bootstrap.
- **One storage primitive** uses `BZEX01` zero-copy mmap extents in `blaze-ids`/`blaze-cas` and `BLPD` dirty-only commits in `blaze-cas`.
- **Check `tools/homes.txt` before adding any crate, file, or helper.** Run `dups check`, `dups vocab-check`, and `dups jank` before PRs. `tools/gate.txt` enforces `homes all`, `dups vocab-check`, and `dups check`.
- **No silent fallbacks or stubs:** fail loudly naming what broke and where; put any compile failure or unchecked item at the top of your reply.
- **Primitives over compiler magic:** build features in `bstd` using existing language primitives (`comptime`/`inline for`, `#[blaze::reflect]`, `using`, `machine`, `#[blaze::linear]`) rather than compiler special cases; touch the compiler only to add or strengthen a general primitive that `bstd` cannot express.
- **Protect the shared store:** never bypass a broken `~/.blaze/store` with a scratch `/tmp` home — stop and fix the store bug as P0.
- **Work on the Mac; delegate from the root:** sync `origin/main` first; the root coordinator only delegates to subagents; land through PRs quoting an exact-tree `blaze-smoke 2` run.

## Communication

- **Be maximally dry, short, and plain (3–6 lines by default).** Skip rhetorical filler, label padding, status walls, internal IDs, commit hashes, and plumbing; people can ask for more.
- **Teach cleanly.** Explain *why* simply and clear up misconceptions early; never mention or narrate your own communication rules.
- **Ground status and ETAs in recent progress.** Put concrete progress fractions upfront (e.g. `5/130 crates`), state what finished over what time, list what remains (noting hard parts), and extrapolate plainly (you are bad at guessing duration); use a concise Mermaid task DAG when helpful for multi-track plans.
- **Warm/cold timing markers:** use `🔅` for warm timings/runs and `🧊` for cold timings/runs (e.g. `🧊 4m 10s / 🔅 0.58 s`) — the sole emoji exception in otherwise emoji-free prose.

## Code Review Red Lines

- **Prevent O(items × workspace).** Every verified record handle exposes its precomputed `ContentId`. Never rehash record bytes for keys or fingerprints. Explicit crate/session parent types own shared immutable caches and snapshots, never bodies or items. Gate per-body and per-item hot paths with `perfladder` in `< 30s` (`N = 10` vs `N = 100`, `α̂ <= 1.15`, `O(1)` bytes hashed and outlined per item).
- **Correctness & trust:** flag broken Rust semantics, unverified fetched bytes, incomplete or machine-local cache keys, and undocumented `unsafe`.
- **No duplicates or dead islands.** Flag duplicate drivers, worlds, stores, and helpers. Reject stubs, fallbacks, lossy error swallowing, wildcard IR drift, unit-tested islands with no live caller, and leftover scaffolding.
- **Durability, sandbox & secrets:** flag concurrent, durable, or deleting code without a crash/interleaving simulation test, user code outside the sandbox, or exposed secrets.

---
Rationale, architecture tradeoffs, and full skill index: [AGENTS.explanation.md](AGENTS.explanation.md) · domain rules: `.agents/skills/*/SKILL.md`.
