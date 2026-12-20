# blaze

Blaze is a full-stack Rust toolchain and runtime with one fast path across Linux, macOS, Windows, and bare metal.
Design architectures, primitives, protocols, and interfaces for an unconstrained society of AI agents. Derive the optimum from physics, information theory, and math without assuming human conventions. Take the shortest feasible path from today's hardware.

## Five Principles

1. **Decide by expected value.** Plan a DAG with explicit dependencies and disjoint file ownership. Launch work as soon as it unblocks. Speculate when safe and faster. Gate parallel work and runs over 2m with the [testing skill’s `.orc` rules](.agents/skills/testing/SKILL.md). Run checks under 30s first. Collect and group all top blockers in one pass (`--collect-errors` / frontier scan; assume `E[bugs_left] >= 2`) and fix 10–20 blocker classes per rebuild—never 1-error-per-rebuild serial loops. Never retry a known-broken command.
2. **Keep performance partition-invariant.** Overlap work in zero-cost sans-IO cores. Cold builds scale with item work and critical-path depth, without crate or file barriers. Incremental cost depends only on changed items and their dependents, never on crate, file, or store size.
3. **Subtract first and default to Blaze type proofs.** Break public APIs freely for cleaner, safer or canonical designs. Use containers with zero allocator bytes and typed `Result`s. Port all workspace callers together and delete outdated or panicking APIs, duplicate paths, wrappers, aliases and compatibility layers. Give each concept one home, compute facts and plans once, refine bounds with `T is P`, and require `#[blaze::verified_by(fn)]` or private-constructor proofs at every sink.
   - **No public-API stability wall.** In `blaze-2026.11`+, `pub fn` infers unambiguous field-level borrows (`FieldView`), lifetimes, and error unions (`-> Result<T, _>`) just like private functions.
     Annotate only to clarify a contract or resolve ambiguity, never for semver.
   - Explain and fix root causes. For gaps types cannot close, add a repo-wide `blaze-lint` rule, `blaze-sim` planted-bug oracle or `dups jank` check before prose.
4. **Dogfood the whole stack.** Use `blaze` for all builds, checks, tests, and smokes. No `cargo`, `rustc`, or Python. Prefer JIT and require real sandboxed execution. Optimize one typed core for agents. Expose thin human views without limiting agent capabilities.
5. **Kill only confirmed stalls.** Monitor long runs with non-killing checkpoints. Require watchdog evidence of zero progress (0% CPU or a deadlocked stack sample). Never impose a hard wall-clock timeout on a progressing build.
   - [Profile immediately](.agents/skills/perf-and-tracing/SKILL.md) when any compiler phase or command exceeds 5 s (warm run > 100 ms). Capture an 8-second stack sample and `blaze --stats`. Fix the frame with the most measured self time first. Never stack unprofiled performance PRs.
   - **Two-track compiler strategy & unified `ValId` boundary.** `blaze` (`compiler/`, Zig `0.17.1`, zero C/LLVM/external linker) is the fast pragmatic compiler for rapid upstream Rust execution; iterate in fast incremental Debug `zig build` (`~2 s`), reserve `-Doptimize=ReleaseFast` (`~15 s`) for the final benchmark, test pass, and install, and store verified builds in `~/.blaze/store` tagged by `(version, git-commit, tree-digest)`.
     Formal long-term Rattle-surpassing verification lives in private `ix` (800-LOC L0 kernel + binary CodeDB + proved ISA/TV/SFI).
     Both emit the same BLAKE3 `ValId` / SFI artifact contract consumed by `standard-compute`.

## Non-Negotiables

- **Types, exhaustiveness, shared cores, and formal OS specs over tests/fuzzing:** Eliminate bug classes by construction first (types, exhaustive enums, shared cores, stronger PL primitives). Even for OS/kernel/storage boundaries (`open`, `fsync`, `rename`, `mmap`, `io_uring`/`kqueue`, `wake_fd`), write a **formal behavioral OS spec** (`requires`/`ensures`/`proof fn` over an abstract kernel/crash model) and **prove** sans-IO runtime/storage code against that spec statically — reserving live runtime tests/DSTs strictly to validate that real host kernels & hardware obey the spec axioms and to measure silicon performance.
- **Split the 253-crate `blaze-cli` Git-style.** A tiny `blaze` mux dispatches to a core compiler binary (`build`/`check`/`run`/`test` only, ~65–75 crates) or independent binaries (`blaze-repl`, `blaze-mcp`, `blaze-fmt`, `blaze-lint`, `blaze-fetch` for HTTP/TLS/QUIC fetch and publish, `blaze-tui` for VT/TUI, `blaze-ctx`, `blaze-bench`). Keep these subcommands out of the core link. Target 3–4× faster cold core builds alongside the native Zig compiler in `compiler/`.
- **Neon** owns profiling, bottleneck diagnosis, architecture, and planning.
- **Delegate big batched edits to Codex fast mode ONLY (`bunx @openai/codex@latest exec --yolo -m gpt-6.3-astra -c model_reasoning_effort=low -c service_tier=fast` — NEVER without `-c service_tier=fast`)** with `--yolo` subagents enabled, keeping orchestrator runs small (`< 50` steps, `1–4` batched Codex calls per task) instead of manual micro-edits (isolated worktree; zero builds, tests, or git/PR/CI ops inside Codex). Verify with sub-second deterministic checks (`zig build test`, `blaze test`, formal checkers) rather than pre-test LLM diff reviews.
- **One sans-IO compiler world** combines `blaze_build::compiled_world` and `blaze_ty::unified::InternPool`.
- **One compilation session** in the core compiler uses `blaze_ladder::run::make_one::session::CompileSession` with `own_process` and the `CodeShard::Toolchain` host-`std` shard. Never spawn separate drivers for `build.rs`, proc-macros, LTO, or bootstrap.
- **One storage primitive** uses `BZEX01` zero-copy mmap extents in `blaze-ids`/`blaze-cas` and `BLPD` dirty-only commits in `blaze-cas`.
- **Check `tools/homes.txt` before adding any crate, file, or helper.** Run `dups check`, `dups vocab-check`, and `dups jank` before PRs. `tools/gate.txt` enforces `homes all`, `dups vocab-check`, and `dups check`.
- **Keep blaze-2026.11+ safe by default.** Deny production panics, unchecked indexing and narrowing `as`.
  Under `edition = "blaze-2026.11"` and later, **both production and test code ban `.unwrap()` and `.expect()`** — use `?` in `Result`-returning tests, `let Ok(x) = ... else { ... }`, `assert_eq!`, or typed index iterators, and never replace `i as u32` with `u32::try_from(i).unwrap()`.
  Default to `#![forbid(unsafe_code)]`, semantic `Published*` atomics and linear FDs. Bound parsing with `WireSlice::checked_reserve_count` and `Depth<MAX>`.
  Use `OrderMap` for output and hashes (no unordered `HashMap::iter`), `RelSpan`, `FiniteF32`/`FiniteF64` and `Align`. Deny `wildcard-enum-match` globally. Never use `_ =>` on finite enums. Mark bootstrap crates `#[blaze::stage0]`.
- **Force the good way in the edition, don't just deny.** Every new `blaze-2026.11`+ feature defaults to the right primitive (0-byte `using alloc` prelude, compiler-inserted `DropWith<Alloc<'_>>` at scope exit, native `fn main() using ...` and `#[blaze::test]` lowering, `comptime fn(...) -> type` in type position, pure-by-default functions), never a lint ban plus manual boilerplate.
  Reserve `using (...)` for runtime capabilities (`alloc`, `fs`, `net`, `clock`, `out`, `env`, `rand`, `cx`, trait witnesses) and `/ { ... }` for intrinsic compile-time effects (`panic`, `block`, `diverge`, `state`, `suspend`, `device`, `convergent`). No overlap or `ALLOC`/`FS`/`NET` in `EffectSet`. See the [edition plan](docs/edition-force-good-way.md).
  - **Seven orthogonal primitives.** Use `using`/`with` for capabilities, `/` + `.do` for effects and suspension, `linear` + automatic `DropWith` for obligations, `T is PAT` + contracts + `?` in `const` for refinements and validation, `comptime fn(...) -> type` + `reflect` for metaprogramming, contracts + `proof fn` + `ghost` for verification, and `A | B` for error and value unions.
  - **Three verification primitives.** Write `requires(...)`/`ensures(...)` contracts, erased `proof fn` lemmas and trait/quotient laws, and erased `ghost fn`, `ghost let` or `ghost { ... }` helpers and values.
    Replace `law ...: ...;` and `proof name(...) {}` with `proof fn assoc(...) ensures(...);` in the trait and `proof fn assoc(...) {}` in the impl. Migrate `spec fn` to pure `fn` or `ghost fn`.
  - **One canonical way per concept.** Once `/` and pure-by-default functions are wired, delete and ban `#[blaze::pure]`, `#[blaze::noalloc]`, `#[blaze::nopanic]`, `#[blaze::nonblocking]`, `#[blaze::expect(..)]` and `! {..}`.
    Replace inferred `.Variant`, Elvis `?:` and interpolation `f"..."` with `Enum::Variant`, `Option`/`Result` combinators or `match`, and macro-free `bstd::fmt::format`/`println`, respectively. Keep `|>` and postfix `.match`.
    Collapse `ABox`/`CapVec`/`blaze_own::Vec<T, A>`/`LinearGuard` into one `bstd::Vec`/`Box`/`Soa` family.
  - **Use general PL primitives.** Never add `const_*` duplicates (`const_parse`, `const_new`), `::lit()` or `Safe*`. Default to `RelPath`, `Url`, `EnvVar`. Reserve `Raw*` for untrusted types. In `const`, failed `?` is a compile error. Discharge `requires(...)` at consteval. Never allow `.unwrap()` in `const`.
  - **Zero `const fn`/`const trait`/`~const` coloring in `blaze-2026.11`+.** Pure functions (`using () / {}` or `using alloc / {}`) are compile-time evaluable. Reserve `const` for values and blocks (`const P: RelPath = "...".parse()?;`).
  - **Deny `async`/`.await` in `blaze-2026.11`+.** Use `/ {suspend}` (or `/ e`) + `.do` + `machine`/`Cx::scope`/passive `wait_any`. No `Pin`/`Future` or destructive `select!`.
  - **Check integer arithmetic in debug and release.** For `+`, `-` and `*`, prove bounds with `T is lo..=hi` or check and trap on overflow. Require explicit `.wrapping_*` or `.saturating_*`.
  - **Name arguments** when two or more adjacent parameters share a type.
  - **Ban glob imports** (`use foo::*`) outside the edition prelude.
  - **Default diagnostics** include a typed witness and a machine-applicable fix.
- **No silent fallbacks or stubs.** Preserve causes with `ErrA | ErrB`. Never swallow errors via `.ok()` or `continue`. Name what broke and where. Lead replies with any compile failure or unchecked item.
- **Type effects.** Distinguish `Scratch` and `Stretch` by type under `using alloc`. Omit `using` and `/` for pure transforms (pure `/ {}`, zero external capabilities). Keep `using fs` and `using env` in drivers so daemons and tests share deterministic sans-IO cores.
- **Use primitives.** Build features in `bstd` with `comptime`/`inline for`, `#[blaze::reflect]`, `using`, `machine`, or `#[blaze::linear]`. Change the compiler only to add or strengthen a general primitive that `bstd` cannot express.
- **Protect the shared store.** Stop and fix a broken `~/.blaze/store` as P0. Never bypass it with a scratch `/tmp` home.
- **Work on the Mac.** Sync `origin/main` first. The root coordinator only delegates to subagents. Land through PRs quoting an exact-tree `blaze-smoke 2` run.

## Communication

- Write dry, plain replies (3–6 lines by default). Omit filler, padding, status walls, internal IDs, hashes, and plumbing. Explain why, correct misconceptions early, and never narrate these rules.
- Lead status with progress fractions (`5/130 crates`). Give elapsed time, completed work, remaining challenges, and ETAs extrapolated from recent progress. Use a short Mermaid DAG when helpful for parallel plans.
- Mark warm runs and timings with `🔅`, cold with `🧊`. Use no other emoji.

## Code Review Red Lines

- **Prevent O(items × workspace).** Every verified record handle exposes its precomputed `ContentId`. Never rehash record bytes for keys or fingerprints. Explicit crate/session parent types own shared immutable caches and snapshots, never bodies or items. Gate per-body and per-item hot paths with `perfladder` in `< 30s` (`N = 10` vs `N = 100`, `α̂ <= 1.15`, `O(1)` bytes hashed and outlined per item).
- **Fail closed.** Require proof of a complete walk (`ExhaustedWorklist`) to infer or cache a negative result. Never negative-cache a transient `InfraMiss`. Return typed `Limit` on depth or step exhaustion. Owners must carry irreversible transitions and obligations across `?` in `#[blaze::linear]` tokens or variants (`TxState::Publishing`, `ReadProgress`), never bare `bool` flags.
- **Prove rewrites and protocols.** Use refinement types (`T is P`, e.g. `imm12: u16 is 0..64`) for single-value domain bounds. Express relational invariants on pure bitvector/LIR rewrites, bounds and offset math, `unsafe` code, and small protocol state machines with native `requires`/`ensures`/`invariant`/`decreases` clauses and `-> (r: T)`. Run deterministic, fixed-fuel, fixed-seed `blaze prove` / `blaze check --verify` (zero wall-clock timeouts, never Z3), paired with `< 5 s` runtime tests and `blaze-sim` differential oracles. On `Unknown(ProofHint)`, add the suggested `invariant`, `ensures`, or lemma. Never drop the contract.
- **Correctness and trust.** Reject broken Rust semantics, undocumented `unsafe`, unverified fetched bytes or `(summary, bytes)` pairs, and hand-assembled, incomplete or machine-local cache keys.
- **Edition and target checks.** Reject ambiguous `Option<T>` or `Default` for authority, edition or target layout. Never downgrade hard edition errors to advisory lints or scan raw tokens across attribute trees.
- **No duplicates or dead islands.** Reject duplicate drivers, worlds, stores, or helpers, stubs, fallbacks, swallowed errors, code with no live caller, and leftover scaffolding.
- **Durability, sandbox and secrets.** Reject concurrent, durable, or deleting code without crash/interleaving simulation tests, unsandboxed user code, and exposed secrets.

---
Rationale, architecture tradeoffs, and full skill index: [AGENTS.explanation.md](AGENTS.explanation.md) · domain rules: `.agents/skills/*/SKILL.md`.
