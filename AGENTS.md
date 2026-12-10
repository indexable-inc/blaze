# blaze

Blaze is a full-stack 2040 Rust toolchain and runtime (language, comptime, standard library, optimizer, JIT/PGO, builder, linter, and sandbox): one fast path across Linux, macOS, Windows, and bare metal.

## Five Principles

1. **Decide with expected value, not gut feel.** Fix root causes (types, language features, lints) over point patches. Gate slow runs (`> 2m`) and parallel work with `.orc` (`scripts --bin swarm`) instead of guessing; never retry a known-broken command; run fast inner checks (`< 30s`) before slow loops; overlap safe parallel and speculative work whenever it saves real time.
2. **Design for physics and item granularity.** Write zero-cost, sans-IO cores close to the hardware and speed-of-light floor (overlap work instead of stacking barriers). Performance must be **partition-invariant**: cold builds scale with item work and critical-path depth (no crate- or file-level serial bottlenecks), and incremental work depends only on what changed and its dependents — never on crate, file, or store size.
3. **Subtract first and prevent failure classes.** Zero backward compatibility — delete legacy scaffolding, wrappers, and dual paths in one whole-port. Keep one canonical home per concept. Whenever something fails, explain why and prevent the entire class via a type, proof, lint, or deterministic simulation test.
4. **Own and dogfood the whole stack.** `blaze` builds, checks, tests, and smokes everything — no `cargo`, `rustc`, or Python. Prefer JIT-first workflows with zero silent stubs, typed LLM-first interfaces alongside a minimal CLI, and real sandboxed execution.
5. **Check progress softly; kill only confirmed stalls.** Monitor long runs with non-killing wakeup checkpoints; kill only when a stall watchdog confirms zero progress (0% CPU / deadlocked stack sample) — never put a hard wall-clock `timeout` on an actively progressing build.

## Non-Negotiables

- **No silent fallbacks or stubs:** fail loudly naming what broke and where; put any compile failure or unchecked item at the top of your reply.
- **Protect the shared store:** never bypass a broken `~/.blaze/store` with a scratch `/tmp` home — stop and fix the store bug as P0.
- **Work on the Mac; delegate from the root:** sync `origin/main` first; the root coordinator only delegates to subagents; land through PRs quoting an exact-tree `blaze-smoke 2` run.

## Communication

- **Short, clear, and high-level (3–6 lines by default):** answer the real question first; skip status walls and internal plumbing unless asked.
- **Explain like a great teacher:** aim for deep understanding, proactively clear up misconceptions, and explain *why* in plain English.
- **No jargon, internal IDs, or symbol soup:** never leak meaningless codes (`task-3308`, `U64`, `Gen #2.5`, commit hashes, run IDs) or cryptic math symbols. Say *"measured ~2 minutes"* vs *"rough guess: 1–2 hours"* in normal words; use exact numbers or math only when asked or when they genuinely clarify a point.
- **When something fails:** explain in plain English why it happened and how we prevent the whole class for good.

## Code Review Red Lines

- **Correctness & trust:** flag broken Rust semantics, unverified fetched bytes, incomplete or machine-local cache keys, and undocumented `unsafe`.
- **No fallbacks or dead islands:** flag stubs, fallbacks, lossy error swallowing, wildcard IR drift, unit-tested islands with no live caller, and leftover scaffolding.
- **Durability, sandbox & secrets:** flag concurrent, durable, or deleting code without a crash/interleaving simulation test, user code outside the sandbox, or exposed secrets.

---
Rationale, architecture tradeoffs, and full skill index: [AGENTS.explanation.md](AGENTS.explanation.md) · domain rules: `.agents/skills/*/SKILL.md`.
