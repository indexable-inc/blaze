# Blaze Feature Requests & Strictness Log

A running log of missing features, compiler/tooling gaps, `bstd` ergonomics, and **stricter-by-default rules, types, or lints** discovered while building on blaze.

## When to append an entry

Append a concise row/section whenever something in blaze — language syntax/semantics, stricter compile-time or lint checking, `bstd` APIs, diagnostics, or agent/dev tooling — would have **prevented a bug, confusion, or workaround**.

**Bias toward strictness:** If non-strictness or a silent default let a mistake slip through (missing exhaustiveness, ignored unknown keys, weak type boundary, silent fallback, unclear sandbox block), request the **stricter** check/type/lint that would make that bug class unrepresentable or fail fast.

Format for new entries:
- `### YYYY-MM-DD — <Short title>`
- **Area**: crate(s) / subsystem / doc
- **Kind**: `language` | `strictness/lint` | `bstd` | `diagnostic` | `tooling`
- **Friction / Bug**: what went wrong or required a workaround
- **Request**: concrete end-state feature or stricter check

---

### 2026-11-26 — End-to-end `ConstSetPatTy` (`T is in CONST_SLICE`) + `core::reflect::FinitePat`

- **Area**: `crates/blaze-ty/src/pat_ty.rs`, `crates/blaze-typeck`, `crates/blaze-consteval`, `library/core/src/reflect.rs`, `docs/plan/design/refined-values.md`
- **Kind**: `language` + `strictness/lint`
- **Friction / Bug**: `ConstSetPatTy` exists in `blaze-ty::pat_ty` as a type algebra (`SemVer is in VERSIONS`, `&str is in ["1.1.1", "1.2.2"]`), but `blaze-typeck`, `matchck`, and `blaze-consteval` do not yet wire it end-to-end, forcing stringly-typed validation or manual enums when a domain is a finite const set.
- **Request**: Wire `T is in CONST_SLICE` end-to-end across lowering, `blaze-consteval` member evaluation, `blaze-typeck` subtyping/`&uniq` write guards, and `matchck` flow-sensitive exhaustiveness narrowing with missing-member witnesses, plus a `core::reflect::FinitePat` reflection surface for generic deserialization and validation.

### 2026-11-26 — Reflection-driven `decode_strict` vs `decode_lossy` in `blaze-data`

- **Area**: `crates/blaze-data`, `crates/blaze-std` (`bstd::data`, `bstd::comptime`)
- **Kind**: `bstd` + `strictness/lint`
- **Friction / Bug**: `FromValue`/`ToValue` are hand-written today, and callers who need forward-compatible/lenient decoding lack a structured report of what was ignored or defaulted, risking silent data loss when opting out of strict mode (`fields_allowing_extra`).
- **Request**: Provide reflection-driven `decode_strict::<T>` (default, refuses any unknown key or missing required field with path) alongside explicit `decode_lossy::<T> -> Result<Decoded<T>, Error>` where `Decoded<T> { value: T, unknown: Vec<Path>, defaulted: Vec<Path> }` makes every ignored or defaulted field inspectable by type.

### 2026-11-26 — `blaze-ctx` hierarchical summary tree + `blaze-tab` output + `agents/` annoyance indexing

- **Area**: `crates/blaze-ctx`, `crates/blaze-tab`, `agents/kb/`, `agents/howto/`
- **Kind**: `tooling`
- **Friction / Bug**: Agents spend multiple search/read turns reconstructing crate boundaries, module maps, and prior pitfalls spread across 190+ crates and the `agents/kb/` tables, often missing relevant annoyances or burning context on verbose JSON/grep output.
- **Request**: Make `blaze-ctx` maintain an item-/crate-grain hierarchical summary tree emitted in compact `blaze-tab` format and automatically surface matching `agents/howto/` and `agents/kb/` rows for any queried crate or path.

### 2026-11-26 — Fail fast on sandbox-blocked shell execution

- **Area**: agent harness / `AGENTS.md` / build scripts & CLI runner
- **Kind**: `strictness/lint` + `tooling`
- **Friction / Bug**: When the outer execution sandbox blocks shell commands or tool calls, agents can waste turns retrying alternate commands, probing ports/files, or falling back to partial static guesses instead of stopping loudly.
- **Request**: Detect sandbox-denied tool/shell calls explicitly with a typed refusal and immediately stop to request full permissions from the user — zero retries, zero silent fallbacks (consistent with rule 3 `no-fallback`).

### 2026-11-26 — Lint flagging $O(N)$ linear-search loops over slices (`SortedSlice::get` / `HashMap`)

- **Area**: `crates/blaze-lint`, `crates/blaze-own` (`SortedSlice`)
- **Kind**: `strictness/lint` + `bstd`
- **Friction / Bug**: While self-hosting blaze (Waves 12–19), hot mid-end and codegen passes repeatedly suffered quadratic $O(N^2)$ blowups from linear scans over `Vec` / slice lookup tables (`for &(k, v) in slice { if k == needle { return Some(v); } }`) invoked inside per-instruction or per-block loops, stalling mega-function compilation behind 600s timeouts.
- **Request**: Add a `blaze-lint` check flagging linear key-lookup loops (`for &(k, v) in slice { if k == needle { ... } }` or `.iter().find(|(k, _)| *k == needle)`) inside functions or nested loops and suggesting `blaze_own::SortedSlice::get` (binary search) or `blaze_hash::HashMap` with a structured fix hint.

### 2026-11-26 — Enforce `MakeWatch` telemetry & scale-test coverage for mid-end / codegen passes

- **Area**: `crates/blaze-ladder/src/run/make_one.rs`, `crates/blaze-cli`, `crates/blaze-lint`, `crates/blaze-lir`
- **Kind**: `strictness/lint` + `diagnostic`
- **Friction / Bug**: Production `Maker` sites (`engine_export.rs`, `wasm64_compile.rs`) silently dropped slow-function reporting when a post-hoc `.watch(...)` setter was omitted or when `build_lir` bypassed `MakeWatch` timing, hiding multi-second mega-functions until manual PID sampling; meanwhile quadratic mid-end passes shipped without large-N scale regression tests.
- **Request**: Require watch/telemetry policies by construction (no optional post-hoc setters; lint against passing `None` for `MakeWatch` in non-test crates) and add a `blaze-lint` / test-harness policy flagging new mid-end/LIR/emit passes that lack a super-linear scale guard test (e.g. $N = 10^4$ blocks/values).

### 2026-11-26 — Persist `Typed` body records for `Toolchain` and `Dependency` crates

- **Area**: `crates/blaze-cli/src/engine_export.rs`, `crates/blaze-ladder/src/front2/program/lazy/typed.rs`, `crates/blaze-cli/src/body_types.rs`
- **Kind**: `tooling` + `strictness/lint`
- **Friction / Bug**: `ByKind` currently reads persisted `Typed` body records only for workspace member crates and falls back to `BodySource::Run` re-typechecking for `Toolchain` (`core`/`alloc`/`std`) and `Dependency` crates during `engine_export.rs` and `blaze run`/`test`, burning redundant CPU time on every export/codegen cold miss.
- **Request**: Persist item-grained `Typed` body records for `Toolchain` and `Dependency` crates (shared via R2 for pinned `std`/crates.io) so `engine_export.rs` reads all reachable bodies via `BodySource::Read` and eliminates `BodySource::Run` re-typechecking entirely.

### 2026-11-27 — A doc claim of "built" is checked against a caller

- **Area**: `scripts/src/bin/docs.rs`, `docs/`
- **Kind**: `tooling` + `strictness/lint`
- **Friction / Bug**: A docs audit found about forty `current` or `plan` docs calling a design "built" whose crate was deleted or whose only callers are tests (`blaze-stage`, `blaze-malloc`, `blaze-test-reach`, `blaze-store-check`, `blaze-world-api`, `blaze-format-tiers`, `blaze-rel`, `blaze-profile` from the `blaze` binary, blaze-http's `h3` wire, `blaze_run::{heat, registry, tier}`); the docs check holds paths, not reachability.
- **Request**: A gate check that fails for a workspace crate no binary reaches (with a dated allowlist), and for a `current` doc naming such a crate without the words "built, not wired"; delete or wire each crate on the list.

### 2026-11-27 — Code that contradicts a stated rule, found while auditing docs

- **Area**: `crates/blaze-build/src/walk/tail_call.rs`, `crates/blaze-proc-macro/src/native_bridge.rs`, `crates/blaze-proc-macro/src/module.rs`, `crates/blaze-graph/src/sched/fiber.rs`, `crates/blaze-typeck`, `flake.nix`
- **Kind**: `strictness/lint`
- **Friction / Bug**: (1) `tail_call.rs:5` falls back to a call and a return for an ineligible `become` (rule 3; backend-next.md point 9 says refuse by name). (2) `native_bridge.rs:85-106` finds a proc-macro server through `rustc --print sysroot` (rules 1 and 3). (3) Compiled proc-macro and build-script modules are keyed per crate by SHA-256 (caches.md `compiled-modules`), not per item on `blaze_ids`. (4) Fiber code remains although D157/D161 decide no fibers. (5) blaze-typeck restarts from the top on `Need`; D161 decides park and resume. (6) `flake.nix` calls `.github/scripts/build_release.py`, which is not in the tree; `site/install.sh` and `harness/smoke/smoke.json` name a `blaze-engine` binary no crate builds. (7) Twelve code comments name the store folder `f5s3`; it is `f6s3`.
- **Request**: Fix each at its cause; for (1) and (2) a lint that refuses a second route (`rustcsites` already counts (2)'s kind and should fail on it).

### 2026-11-27 — Deleting a doc that code cites

- **Area**: `scripts/src/bin/docs.rs`
- **Kind**: `tooling`
- **Friction / Bug**: 154 comments and `clippy.toml` reasons cited one design doc by path and section title, so merging that doc meant editing about 290 files; cited section titles and decision ids are not checked at all, so a comment can cite a heading that was cut.
- **Request**: `docs check` also resolves a cited heading or `D<n>` id after a doc path in code comments, and code cites a decision id (stable) in preference to a doc section.

### 2026-11-27 — `BLAZE_HOME` does not hold all of a run's state, so a second smoke on one machine fails

- **Area**: `crates/blaze-cli` (`store::open_for_command` and callers reading `HOME`), `scripts/src/bin/smoke.rs`
- **Kind**: `strictness/lint` + `tooling`
- **Friction / Bug**: The smoke gives each project a fresh `BLAZE_HOME` but passes the machine's `HOME`; the release blaze wrote `~/.blaze/v2/{runs,journal,test}` during the run. A second smoke of the same hello-world code on the same Mac then printed `ran 0: 0 passed ... 1 reused from kept results` (cold step 0.5 s instead of 3 to 4 s) and the harness, which rightly demands one executed test, gave `verdict FAILED` for a tree whose only change was Markdown.
- **Request**: One `Home` value names every place (D162): with `BLAZE_HOME` set nothing is read or written under `HOME`; the smoke asserts its `BLAZE_HOME` is the only directory the run touched.

### 2026-11-27 — `blaze run` cannot start the gate's own scripts

- **Area**: `crates/blaze-cli` (`run`, `check`), `scripts`, `syntax`, `tools/astlog/*`
- **Kind**: `tooling`
- **Friction / Bug**: `blaze run -q -p scripts --bin docs -- check` with the release blaze of 2026-11-27 exits 125 after 38 s without starting the program. `blaze check` on the same tree reports 218 errors (mostly `std-not-bstd` on `scripts`, `syntax` and `tools/astlog/*`), 1,438 items unchecked, and 8 heads failing on `icu_properties` paths. So the gate's scripts can only be built with cargo, against rule 2 (blaze builds blaze).
- **Request**: `blaze run` of a workspace binary whose crates are on the `std-not-bstd` ratchet runs it (the ratchet is a lint, not a refusal to build), the `icu_properties` heads resolve, and the gate runs its scripts through `blaze run`.

### 2026-11-27 — The site's Flecs build fails on `const-macro-trees.flecs`

- **Area**: `site/content/updates/const-macro-trees.flecs`, `flecs-doc.wasm`
- **Kind**: `tooling` + `diagnostic`
- **Friction / Bug**: The site does not build: `flecs-doc.wasm` fails at line 9 (`(Requires, site.updates."const-macros")`) and again at line 19 of that file.
- **Request**: Fix the reference (or the quoted-name lookup it trips), and run the site build in CI on every change to `site/content/`, with an error that names the entity that does not resolve.

### 2026-11-27 — Deleting a crate or a doc leaves rows and citations nothing checks

- **Area**: `tools/ratchets/*.txt`, `scripts/layouts.txt`, `harness/v2/nostd.json`, `crates/blaze-report/tests/{prints,backticks}.txt`, `tools/ratchets/dups-not.json`, the hot crates' `clippy.toml` bans, `crates/blaze-ctx/src/tree.rs`, `docs/plan/design/caches.md`, `agents/kb/facts.jsonl`, `record` docs, code comments
- **Kind**: `tooling` + `strictness/lint`
- **Friction / Bug**: Deleting ten crates (D216, D218) meant hand-editing about twenty per-crate tables, a `match` of crate names in blaze-ctx, caches.md's domain lists (a domain string, `=blaze-bench-protocol`, only the deleted crate wrote), clippy bans on `blaze_profile::` paths, and about fifty comments citing deleted crates, paths (`crates/blaze-profile/src/schema.rs`) or docs (`no-tracing.md`, `profiling.md`). Nothing fails for a row or a citation of a path that no longer exists, so every missed one stays: `agents/kb/facts.jsonl` facts anchored on deleted files, and `record` docs linking to deleted docs.
- **Request**: Every per-crate table fails on a row whose crate directory does not exist (and its `write` drops it); blaze-ctx derives its crate grouping from data, not a Rust `match`; one "names a tracked path" check covers comments, `clippy.toml` reasons, kb facts and every doc status including `record`; and a `git rm -r crates/<x>` helper lists what still names it.

### 2026-11-27 — A test that reads another crate's files, and a script that calls a command the CLI does not have

- **Area**: `crates/blaze-sql/src/tests/query.rs` (deleted), `scripts/src/bin/smoke.rs`, `crates/blaze-script/src/engine.rs`
- **Kind**: `strictness/lint`
- **Friction / Bug**: blaze-sql's test did `include_str!("../../../blaze-profile/sql/views.sql")`, so a crate's tests depended on another crate's files with no dependency edge to say so; the graph showed blaze-profile with no users while one existed. The smoke harness diagnosed a failed step with `blaze debug sql`, a command the CLI no longer has, so its diagnosis always failed; blaze-script's list of expected commands still names `debug sql` and `daemon`.
- **Request**: A lint refuses `include_str!`/`include_bytes!` of a path outside the crate's own directory; a script's `blaze` subcommands are checked against blaze-cli's one command table at build time.

### 2026-11-27 — An unknown `blaze::` attribute gets no advice since the old front end went

- **Area**: `crates/blaze-surface/src/tool_attrs.rs` (`classify`, `KNOWN`), `crates/blaze-scope/src/task/lower.rs` (makes `blaze::` inert via `TOOLS`), `crates/blaze-ladder/src/front2`
- **Kind**: `diagnostic` + `strictness/lint`
- **Friction / Bug**: The old ladder front (`BlazeAttrs`, deleted 2026-11-27 with `run::findings`) gave `#[blaze::noaloc]` an advice finding `RefusalRule::UnknownBlazeAttribute` ("not an attribute this build of blaze knows; the nearest known is `blaze::noalloc`") and counted known-but-unchecked uses (`3 blaze:: attributes of 2 kinds are recorded but not checked`). Nothing calls `tool_attrs::classify` now outside blaze-surface's own tests: every `blaze::` path is inert, a typo included, so `#[blaze::noaloc]` silently checks nothing.
- **Request**: The front end that reads attributes (blaze-scope's lowering or front2's heads) classifies each `blaze::` attribute once with `tool_attrs::classify`, files the unknown ones as the advice finding with the nearest known name, and `blaze check` prints the unchecked-count note; port the deleted test `blaze_attributes_are_inert_and_unknown_ones_advice` (blaze-ladder src/tests.rs at 9fc855e62f) onto it.

### 2026-11-27 — `#[linkage = ".."]` other than `extern_weak` is accepted silently by front2

- **Area**: `crates/blaze-ladder/src/front2/program.rs` (`symbols_of`, the `"linkage"` arm), `crates/blaze-ladder/src/front2/statics.rs` (`static_attrs_of`)
- **Kind**: `strictness/lint` (correctness)
- **Friction / Bug**: The old front refused every `#[linkage]` on a fn (test `linkage_extern_weak_refused_in_front`, deleted with front.rs's old body 2026-11-27). front2 refuses `extern_weak` on a fn (program/tabled.rs, program/lazy/fill.rs) and on a non-foreign static (statics.rs), but reads any OTHER value (`"weak"`, `"linkonce"`, `"external"`, `"internal"`, ..) as no attribute: such an item is built with ordinary strong linkage, a different program from the one rustc builds. No front2 test covers the fn refusal either.
- **Request**: Each `#[linkage = "x"]` value front2 does not implement is a refusal naming the value and the item (rule 3), on fns and statics alike; a front2 test (one per item form) restores the deleted coverage with `#[link_name]` as its control.

### 2026-11-27 — Proc-macro crates that only ran on the deleted host route need wasm64 self-compilation

- **Area**: `crates/blaze-cli/src/wasm64_compile.rs` (`compile_proc_macro`), `crates/blaze-cli/src/macros.rs` (`MacroModule`), `crates/blaze-proc-macro/src/hook.rs`, `crates/blaze-proc-macro/src/module.rs`
- **Kind**: `tooling` (rules 1 and 9)
- **Friction / Bug**: `blaze-proc-macro` ran any proc-macro crate whose store folder held a `native.dylib` (written by no code in this tree; 81 such folders were in the owner's `~/.blaze/v2/proc-macro/modules` on 2026-11-27, none with a `module.wasm`) on the HOST through the toolchain's `rust-analyzer-proc-macro-srv`, found by `rustc --print sysroot`, with no sandbox and no read tracing. That route is deleted: such a crate is now a missing module, and the `MacroModule` task's wasm64 self-compile either makes its module or files "wasm64 proc-macro self-compilation failed" naming the crate. The crates those folders served (tempo/reth's derives: serde, clap, thiserror, strum, num_enum, derive_more, prost, alloy-sol-macro `sol!`, alloy-rlp, pin-project, async-trait, tracing `instrument`, tokio `main`/`test`, educe, darling, zerocopy, zerovec/yoke/zerofrom, rust-embed, include_dir, i18n-embed-fl `fl!`, jsonrpsee `rpc`, ouroboros, linkme, modular-bitfield, const_format, paste, indoc, serde_with, test-case, arbitrary, derive_where, ark-serialize, ark-ff, ...) fail the build until wasm64 compiles each.
- **Request**: `compile_proc_macro` compiles every proc-macro crate of tempo's and reth's graphs to wasm64 (a ladder rung per crate, its refusal cause named); macros that read package files (`rust-embed`, `include_dir`, `i18n-embed-fl`) read them through the sandbox's served package, not a host directory. The coordinator removes the leftover `native.dylib` folders (a wasm64 publish onto one fails its rename, naming the folder).

### 2026-11-27 — A native build script's `$RUSTC` probe has no answer since it was handed the real rustc

- **Area**: `crates/blaze-proc-macro/src/native_script.rs` (`run_script`), `crates/blaze-proc-macro/src/native_facts.rs` (the fact shim), `crates/blaze-proc-macro/src/spawn_route.rs` (`Route::Rustc`)
- **Kind**: `tooling` (rule 1)
- **Friction / Bug**: `native_script.rs` ran `rustc +<pin> --print sysroot` (and, if that failed, the active `rustc`'s) and granted the real rustc to every native (Seatbelt) build script as `$RUSTC`, read-and-exec, outside the run's key. That is deleted; `$RUSTC` is now the keyed environment's `rustc`, which no `PATH` folder holds, so a native script that probes it (`autocfg`, `version_check`, `rustversion`, `serde_core`/`thiserror`/`libc`-style probes) sees the start fail. Wasm scripts get these probes answered from the probe table (`spawn_route.rs` `Route::Rustc`); native scripts have no such answer.
- **Request**: The native fact shim answers `rustc` (`-vV`, `--print cfg`, probe compiles) from the same probe table the wasm route uses, linked under the shim's folder like `sw_vers`, so a native script's `$RUSTC` is blaze and its answers are in the key.

### 2026-11-27 — bstd's `Budget` cannot take an allocator without changing `Net::limit` and `Dir::quota`

- **Area**: `crates/blaze-std/src/budget.rs` (`Budget::new`), `crates/blaze-std/src/net.rs` (`Net::limit`, line 312), `crates/blaze-std/src/fs.rs` (`Dir::quota`, line 1537)
- **Kind**: `bstd`
- **Friction / Bug**: `Budget::new(limit, outer)` makes an `alloc::sync::Arc<Budget>` in the global heap (comment `// alloc: once per limit set`). An allocator parameter (`Budget::new(.., alloc)`) means the chain of outer budgets becomes `blaze_own::Arc<Budget, A>`, so `Net` and `Dir` would carry `A`, and their public `limit(&self, bytes)` and `quota(&self, bytes)` would need an allocator argument. The no-std lane of 2026-11-27 was additive only, so this was not built.
- **Request**: `Net::limit(bytes, alloc)` and `Dir::quota(bytes, alloc)` take the allocator the budget lives in (the `Heap` grant's), or the budget lives inline in the capability with the outer one borrowed, with all callers ported in one batch.

### 2026-11-27 — Piped stdin, a two-pipe wait and byte-held commands for `Spawner::output`

- **Area**: `crates/blaze-core` (`linked::run::Input`, `Command`, `DeadlineFd`), `crates/blaze-std/src/procs/linked/output.rs`, `crates/blaze-std/src/procs/hermetic/native.rs`
- **Kind**: `bstd`
- **Friction / Bug**: bstd's `Spawner::output` (2026-11-27) covers std's `Command::output` and `.status()`. Three gaps remain:
  - stdin: `Input` is only `Inherit | Null`, so the eight files that pipe bytes into a child cannot move: blaze-shell host.rs, bgit lib.rs and remote_transport.rs, harness daemon.rs, github.rs and runs.rs, blaze-core spawn.rs, blaze-cli tests/run_output.rs.
  - waiting: nothing waits on two descriptors at once, so stdout and stderr are read in 2 ms turns each (JANK, the same in `hermetic/native.rs`).
  - bytes: `Command` holds std `OsString`/`PathBuf` made from text, so a part that is not UTF-8 is refused (`PartFault::NotText`).
- **Request**: `Input::Bytes` with a `Started::stdin` write end; `DeadlineFd::read_either(&self, other, a, b, deadline, clock)` over `wait::readable(&mut [PollFd])`, replacing both 2 ms slices; and a `Command` that holds `blaze_own::OsStr` bytes.

### 2026-11-27 — No `blaze-sys` fd pair type; the owned and borrowed descriptors already exist

- **Area**: `crates/blaze-sys` (`OwnedFd`, `Fd`)
- **Kind**: `bstd`
- **Friction / Bug**: The no-std lane was asked for an fd pair type in blaze-sys. `OwnedFd` and the borrowed `blaze_sys::Fd` already exist, and `#[blaze::linear]` (must-consume) does not fit a descriptor that closes on drop, so nothing new was built. blaze-core still has 64 matches naming std's `OwnedFd`/`BorrowedFd`/`AsFd`.
- **Request**: Port blaze-core's std fd uses onto `blaze_sys::{OwnedFd, Fd}` in one batch, then ban `std::os::fd` there with a clippy ban.

### 2026-11-27 — `std-not-bstd` asks crates below bstd to take the blaze edition, which they cannot

- **Area**: `crates/blaze-cli/src/units.rs` (`StdPolicy`, ~:651-720), root `Cargo.toml` `[workspace.metadata.blaze] std-allow-rust`
- **Kind**: `stricter-is-better` (a check that refuses the right shape)
- **Friction / Bug**: The first `blaze check` of dedup-1127 refused the new leaf crates `blaze-hex`, `blaze-leb128` and `blaze-sha1` with `error[std-not-bstd]`. They are `#![no_std]`, core-only, and bstd depends on them (it re-exports them), so the blaze edition, which makes `std` name bstd, would be a cycle: they have no way to comply. Every crate in that position (`blaze-sha256`, `blaze-base64`, `blaze-hash`, ...) sits in `std-allow-rust`, a list whose header says it only shrinks, so each new leaf battery has to grow it.
- **Request**: The check exempts a member that is `#![no_std]`, names no `std`/`alloc`, and is in bstd's own dependency closure (a typed "below bstd" verdict from the unit graph, not a list), and refuses such a crate if it is in `std-allow-rust`, so the list holds only crates that still owe a migration.

### 2026-11-27 — No real-path effect, so bstd has no `canonicalize` (and no stand-in for `current_dir`)

- **Area**: `crates/blaze-core` (`Effect`, its native, sim, guest and layers arms, `disk.rs`), `crates/blaze-sys` (`getcwd`, `realpath` / `F_GETPATH`), `crates/blaze-std/src/fs.rs`, `crates/blaze-std/src/io.rs` (the effect matches near lines 2075-2198)
- **Kind**: `bstd`
- **Friction / Bug**: The tree has 77 `std::fs::canonicalize` lines, and `std::env::current_dir` is used across 147 files together with `temp_dir`, `args_os` and `var_os`. None of these can move. blaze-core has no effect that answers a directory's absolute path. std.md also has no current directory: the native root is `.`, made absolute only where a call needs it. So the no-std lane of 2026-11-27 built neither.
- **Request**: Add `Effect::RealPath { dir, tag }`, answered with `Done::Read` holding the absolute bytes. Its arms are `fcntl(F_GETPATH)` on macOS, `/proc/self/fd/N` on Linux, and a fixed `/sim` root in the sim. Then add `Dir::canonicalize_in(cx, Option<&Path>, alloc) -> Result<Canonical<A>, FsError>`, where `Canonical::as_rooted() -> &RootedPath`, and `Fs::root_path_in(cx, alloc)` in place of `current_dir`.

### 2026-11-27 — bstd `Args` holds only UTF-8, so `args_os` has no replacement

- **Area**: `crates/blaze-std/src/args.rs`
- **Kind**: `bstd`
- **Friction / Bug**: `Args` checks every argument is UTF-8 at start and keeps only `&str`s. The OS form is therefore `args.each().map(OsStr::from_text)`, which cannot carry a non-UTF-8 argument.
- **Request**: Keep the raw argument bytes at start and add `Args::each_os(&self) -> impl Iterator<Item = &OsStr>`. A UTF-8 failure then belongs to the caller who asks for text.

### 2026-11-27 — `Out`'s failure is a `String` from `rt::write_out`, so `OutError` cannot be typed

- **Area**: `crates/blaze-std/src/rt.rs` (`write_out`, `Backend::write_out`), `Io::put_out`, `Io::flush_out`, `crates/blaze-std/src/out.rs` (`OutWhy`)
- **Kind**: `bstd` (typed errors)
- **Friction / Bug**: `rt::write_out` returns `Result<_, String>`. The `Put` sink on `Out`'s `Writer` (2026-11-27) can therefore keep only that text, not a `Closed` or `Failed { stream, errno }` a caller could match on.
- **Request**: Make `write_out` return `blaze_sys::Errno`, port `Backend::write_out`, `put_out` and `flush_out` in one batch, then give `OutWhy` `Closed` and `Failed { stream, errno }`.

### 2026-11-27 — `Dir::txn_in(frame)` is asked for but has no design

- **Area**: `crates/blaze-std/src/fs.rs`, `docs/plan/design/std.md`
- **Kind**: `bstd`
- **Friction / Bug**: The no-std lane's brief asked for `Dir::txn_in(frame)`. std.md says nothing about a directory transaction: what it covers, how it commits, or how a crash is recovered. So it was not built. Per rule 43, a durable transaction also needs a DST before it lands.
- **Request**: First a std.md section on what a `Dir` transaction is (a staged set of writes published by one rename, or a journal), then the API and a crash DST.

### 2026-11-27 — A workspace's path packages outside its root's folder are not read

- **Area**: `crates/blaze-cli` (the checkout `Dir` is the located workspace root: `run_package::locate`, `units::lay`'s `Layout::new("")`, `LOCK`, `CARGO_CONFIG`, `.blaze/`, `macros::Place::checkout`), `crates/blaze-manifest/src/layout` (`Source::Outside`), `crates/blaze-unit-graph` (`DepSource::OutsideAnchor`, `UnitError::PathOutsideAnchor`, `SourceError::PathNotLaidOut`)
- **Kind**: `tooling` + `diagnostic`
- **Friction / Bug**: `blaze check` in `crates/blaze-shell` (its own `[workspace]`, every repo crate by `path = "../x"`) failed with 23 `PathOutsideWorkspace` errors ("the lock does not say where"), naming no manifest line. Cargo finds a path package by the `path` of the dependency line naming it, from that manifest's folder, members first and then through each path package's own manifest; blaze's layout already does exactly that (`Units::path_packages`, anchor-relative like members, through each package's own workspace for inheritance), but only beneath its anchor, and the anchor is the workspace root's folder, since bstd gives no `Dir` above the start folder. So `../bgit` was `Source::Outside`, read by nothing, and the store was asked for a path entry it can never answer. Now a reached one is `UnitError::PathOutsideAnchor` naming the package, the key and the path as written (an unreached `cfg(windows)` one refuses nothing), and a path entry asked of the store is `PathNotLaidOut`.
- **Request**: Split the anchor from the workspace root in blaze-cli: the checkout `Dir` (what every row, key and file of the names world is relative to) is a folder holding the workspace root AND every path package it reaches, and the workspace is `Layout::new(<root beneath it>)` with the lock, `.cargo/config*` and the root's listing read at that root. The anchor should be canonical, not wherever the command was started, so `crates/bgit/src/lib.rs` has one key whichever workspace reaches it: e.g. the nearest folder above holding `.git`, chosen once from stated facts and reported. That folder is above the start folder when the command starts in `crates/blaze-shell`, so either the start grant covers that folder (a stated grant, not an ambient one), or the command refuses by name with how to start (as `PickError::RootAboveStart` does for a root above). Then `bgit`, `blaze-base64`, ... are `Units::path_packages` with no other change (blaze-manifest test `path_packages_of_a_nested_workspace_found_through_manifests`). Also: a `[patch.*]` `path` that leaves the anchor is skipped quietly by the layout (`if let Some(joined) = join(..)`): make it the same named refusal.
### 2026-11-27 — a `let`'s closure object: gaps left on the stricter side

- **Area**: `crates/blaze-ladder/src/front2/body.rs` (`written_regions`), `crates/blaze-flow-lower/src/closure.rs` (`lay_let_sig_part`, `object_sig_unread`)
- **Kind**: stricter-is-better (each refuses or names a refusal; none accepts wrongly)
- **Friction / Bug**: (1) A `'_` in a `let`'s alias argument (`let f: Named<'_, '_> = &mut |t| ..`) is an inferred region in Rust, but it is recorded `Elided` and laid per call. The body is then refused by `ClosureObjectSigUnread` instead of being checked. (2) A fn pointer or `dyn` nested inside the object's input (`dyn Fn(fn(&u8))`) is laid `Late(None)`. (3) A `let` through a cast, a tuple or array under a layer, a non-`Box` call or a method call records nothing, so the closure falls back to the stricter reading. (4) front2 makes a nested `ObjectDefault` inside `Fn` sugar `'static`.
- **Request**: (1) Record a `let`'s `'_` as `Inferred` (owner regions), then narrow `object_sig_unread` to no record at all. (2) Have `lay_let_sig_part` descend into a nested binder. (3) Peel by the made type instead of the spelling, so any coercion site is covered (one walk with `unsize_to_object`).

### 2026-11-27 — `[workspace.metadata.blaze.sandbox]` and `.native` have no reader in the engine

- **Area**: root `Cargo.toml` (`sandbox.unsandboxed-build-scripts`, `native.llvm`), `crates/blaze-report/src/rules.rs` (`sandbox:link-arg`, `sandbox:link-dir`, `sandbox:rustc-env`), `crates/blaze-world`, `crates/blaze-proc-macro/src/script_sandbox.rs`
- **Kind**: `strictness/lint` + `diagnostic`
- **Friction / Bug**: `harness-native-render` is listed in `unsandboxed-build-scripts` and is still stopped by the path rule: no Rust in `crates/` reads the list (only `scripts/src/bin/proc_macro_modules.rs` has a flag of that name, from its own JSON input), nor `[workspace.metadata.blaze.native.*]`. Both were read by the layer deleted in 8e87a017ff. Yet three blaze-report rule texts still point users to the opt-out as their way out. Unknown manifest metadata is silently accepted.
- **Request**: The engine parses `[workspace.metadata.blaze]` into a typed struct that refuses unknown keys, so a table nothing reads cannot be written. Either build the native-input table (below) or delete it from the manifest. Delete `unsandboxed-build-scripts` and the rule texts' "way out" sentence (D192 and rule 9 leave no unsandboxed runner to opt into).

### 2026-11-27 — pinned native inputs for build scripts (CEF, LLVM) on the new engine

- **Area**: `crates/blaze-world` (script setting), `crates/blaze-proc-macro/src/script_sandbox.rs` (a mount), `pins/`
- **Kind**: `tooling`
- **Friction / Bug**: `cef-dll-sys`'s script reads `$HOME/Library/Caches/inc.indexable.harness/cef/<pin>` (`crates/harness/vendor/cef-dll-sys/build.rs:18-21`). The sandbox's environment has no `HOME` (by design), so the script panics. With `CEF_PATH` given, the path would still be outside `/workspace`. `HARNESS_CEF_DIR` also bakes that machine path into the binary.
- **Request**: `[workspace.metadata.blaze.native.<name>] { pin, env, packages }` read by the engine. blaze fetches the pin's archive, checks its sha256 and unpacks it read-only under its home. It serves the layout to the named packages' scripts at a fixed guest path (`/native/<name>`), sets `env` to that path, and puts the digest in the run's key. The deferred C compile reads from the same layout. `pins/cef.json` takes `crates/harness/scripts/cef.py`'s `PIN` (URL and sha256). The app finds the framework from its bundle at run time, not from a build-time path.

### 2026-11-27 — a git dependency's script sees only its package, not its checkout

- **Area**: `crates/blaze-expand/src/seen.rs` (`SeenRoot`), `crates/blaze-world/src/list.rs:518-561` (`Place::Pack` -> `SeenRoot::Package`), blaze-fetch's git record (only the package's files; submodules unpopulated, `script_sandbox.rs` `mem_tree_with_submodules`)
- **Kind**: `language` (rule 4: what cargo builds, blaze builds)
- **Friction / Bug**: `flecs-c` (git, indexable-inc/flecs-opinionated@959ccd4, `crates/flecs-c/build.rs:23-28`) reads `$CARGO_MANIFEST_DIR/../../vendor/flecs/distr/flecs.c`, a submodule of its repository. cargo serves a git dependency its whole checkout with submodules, so cargo builds it. blaze serves the package at `/package` (D96 (2)), and `script_sandbox.rs:983-985` stops `/package/../..` as "climbs above the root". The rule is right; the root is too small. 240 bodies of `site-render` go unchecked.
- **Request**: A third root, `SeenRoot::Git { dir }`. The fetched git source's repository tree is served, with its submodules fetched at the commits its tree's gitlinks name (deterministic, network allowed for sources). The package sits at `dir` in it. It is still workspace-independent, so D96's intent holds. It covers `env!`, proc macros and build scripts, with the repository's digest in the key. A path above the repository root stays refused.

### 2026-11-27 — a build-dependency's `env!("CARGO_MANIFEST_DIR")` names the script's own `/package`

- **Area**: `crates/blaze-expand/src/seen.rs`, `crates/blaze-proc-macro/src/script_sandbox/dep_mount.rs`
- **Kind**: `language` (rule 21)
- **Friction / Bug**: `hyperion-flecs-c`'s script compiles `flecs_distr::DIR`/`flecs.c`, where `flecs-distr` (git, a build-dependency) defines `DIR = env!("CARGO_MANIFEST_DIR")`. Under D96 (2) every dependency's root is `/package`, so inside the script the const names the script's OWN package. `dep_mount` renames `/package` paths only for `links` producers' `DEP_*` values. A deferred C request then names `/package/flecs.c` in the wrong tree. This is not yet observed: `check` defers the compile, so it surfaces at `run`/`build`.
- **Request**: Serve each fetched package in a script's build-dependency closure read-only at a distinct, workspace-independent guest root. That root is the package's `CARGO_MANIFEST_DIR` when it is compiled for the script side, with its tree's digest in the key. Until then, a C request naming a `/package` file that the tree lacks fails at the script's run, naming the build-dependency, not later at the compile.

### 2026-11-27 — git dependency root (D230): what stays open after the script side

- **Area**: `crates/blaze-cli/src/fetch.rs` (~1226, `Machine::wanting`), `crates/blaze-drive/src/fetch_task.rs`, `crates/blaze-cli/src/scripts.rs` `files_of`/`tree_of`, `crates/blaze-world/src/list.rs:518-561` + `crate_list.rs:420,713,947`, `crates/blaze-proc-macro/src/native_unit.rs:507-516`
- **Kind**: `language` (rule 4)
- **Friction / Bug**: built (uncompiled): `SeenRoot::Git`, `ScriptRoot::git`, `script_sandbox::fetched_tree` (a git dependency's script is served its commit's whole record at `/repo`, the package at `/repo/<dir>`), `blaze_fetch::submodule` (`.gitmodules` + gitlinks to `Unit::Git`s). Not built: the fetch stage does not fetch submodule commits yet, and no caller hands their records to `fetched_tree`, so flecs-c's `vendor/flecs/distr/flecs.c` is now in the tree but inside an unpopulated submodule (refused by name). The crate side still sees `/package` for a git crate, so a script's `cargo:rustc-env` naming its manifest dir is not under the crate's root. The native runner writes a `Tree::Mem` whole and takes the written root as the package folder (wrong for a git tree). A link in a fetched record is served as its target's text, never followed.
- **Request**: pieces C2, C3, D1-D3 of `docs/plan/design/git-dep-root.md`, each with its file and signature there.

### 2026-11-27 — pinned native inputs (D232): no bzip2 or xz decoder, and an opt-out table nothing read

- **Area**: `crates/blaze-fetch/src/native.rs` (`Format::of`), `crates/blaze-deflate` (siblings wanted), `crates/blaze-report/src/rules.rs`, root `Cargo.toml` `[workspace.metadata.blaze.sandbox]`
- **Kind**: `tooling` + `strictness/lint`
- **Friction / Bug**: CEF ships only `.tar.bz2` and LLVM/clang ship `.tar.xz`; the tree decodes gzip and zstd only, so `cef` cannot be unpacked even with the reader, mount and pin written. Separately, `unsandboxed-build-scripts` and `build-script-link-dirs` sat in the root manifest and in three rule texts for weeks with no reader: a `[workspace.metadata.blaze.*]` key nothing reads is silently ignored.
- **Request**: (1) a streaming, bounded bzip2 decoder crate and an xz/LZMA2 one beside blaze-deflate (native-inputs.md, Open 3). (2) The workspace-metadata reader refuses any `[workspace.metadata.blaze.*]` table or key no reader takes, naming it (the strict `Cursor::fields` check at the table's root, one place), so a dead opt-out fails the load instead of reading as a promise.

### 2026-11-27 — arena family: write-only lanes cannot see a non-compiling generic bound, and Soa/Paths/byte sinks have no arena form

- **Area**: `crates/blaze-own/src/{frame_box.rs, frame_flat.rs, frame_sorted.rs, brand.rs}`, `crates/blaze-hash/src/frame_map.rs`, `crates/blaze-text/src/put.rs`
- **Kind**: `tooling` + `strictness/lint`
- **Friction / Bug**: nine commits of new unsafe and generic code (min_specialization impls, `CoerceUnsized`, `#[may_dangle]`, inline-const no-drop asserts, `default_field_values` at use sites) were written without one `blaze check`, so a wrong bound or a feature missing at a use site shows only at the coordinator's build. An options struct with `..` defaults compiles in its crate and fails in a caller's crate without the feature (found by reading, `TestArenaOpts { .. }` in blaze-text).
- **Request**: (1) a per-file, seconds-long `blaze check --file <path>` a write-only lane may run (no build, no codegen), so signatures and bounds are checked as they are written. (2) A lint on a public `#[derive(Default)]`-with-defaults options struct naming the feature callers need, or bstd enabling `default_field_values` tree-wide. (3) Arena forms still missing: `FrameVec<'a, u8>` as a `blaze_format::cursor::Put` sink (in blaze-format), `ToValue` for the frame types (blaze-data), `Frame: Headed` (blaze-mem).

### 2026-11-27 — unmanaged rewriter: rule targets are checked against the API by hand

- **Area**: `tools/astlog/rules/unmanaged/*.yml`, `crates/blaze-own/src/frame_*.rs`, `crates/blaze-hash/src/frame_map.rs`
- **Kind**: `tooling`
- **Friction / Bug**: the rewrite rules name methods by regex over any Frame receiver (`push|extend|insert|reserve_exact|split_off|clone_in|..`, `.leak()` to `into_slice()`), but most are defined only on `FrameVec`: `FrameString`, `FrameDeque`, `FrameMap`/`FrameSet`, `FrameSortedMap` lack `extend`, `clone_in` and others, and `FrameString` has `into_str`, not `into_slice`. Checking it meant listing every `pub fn` per file by hand, before 329 files are rewritten.
- **Request**: an astlog check that resolves each rule's `fix` method against the receiver's converted type (from pass 30's type table) and lists every pair with no such method, run before the driver; or rules split per receiver type.

### 2026-11-27 — unmanaged rewriter: a `$` in copied source text breaks an ast-grep fix

- **Area**: the unmanaged driver (`conv/drive.py`), `tools/astlog/rules/unmanaged/*.yml`
- **Kind**: `tooling`
- **Friction / Bug**: ast-grep reads every `$NAME` in a rule's `fix` as a metavariable and has no escape for a literal `$` (`\$` and `$$` both fail: "Undefined meta var `OUT_DIR`"). The driver writes parameter and argument lists from source text into `fix`, so one string literal `"$OUT_DIR"` made the whole of `crates/blaze-proc-macro/src/probe_clang.rs` fail to convert, and it was listed as hand-converted. The work-around is a `replace` transform over the matched node, where `$$` is a literal `$`.
- **Request**: astlog (blaze's own rewriter) takes a fix as a literal or as a template explicitly (`fix: {text: ..}`), so source text copied into a fix can never be read as a pattern.

### 2026-11-27 — a lane edited Rust with a Python string replace

- **Area**: lane rules (rule 72, edit-rust-by-syntax)
- **Kind**: `strictness/lint`
- **Friction / Bug**: three exact-text replacements in `crates/blaze-scope/src/crate_scope.rs` were made with a Python `str.replace` instead of the Edit tool. The result was the same text, but nothing stopped it: rule 72 is a prompt rule only.
- **Request**: a pre-commit check (or a harness hook) that refuses a write to a `.rs` file from any process but the edit tools, astlog or ast-grep.

### 2026-11-28 — what the first self-check and first branch-built `run` exposed

Each row: a mistake blaze accepted or hid, found only by running. Model: claude-fable-5-2 (coordinator).

- **`blaze build` exits 0 with an unbuilt function and with printed errors** (`strictness`): build 9 wrote a binary whose `Arena::try_put` instance was not made (a const assert failed for a caller's type); it failed only when run. The same build printed three borrow errors and exited 0. Request: an instance that cannot be made, and any printed error, fails the build and names the calling function and type.
- **Unbuilt-function errors do not name the caller** (`diagnostics`): "the instance of fn 0x… was not made" gives the callee and the const block, not who instantiated it with which type.
- **A second process on one home is not refused** (`strictness`): two commands, or a command and a leftover `journal-helper` of another binary, on one `$HOME/.blaze` gave "the store holds no record at its key" later. Request: a home lock naming the holder's pid and binary; and a command stops its helper when it exits or says it left one.
- **`BLAZE_HOME` is silently ignored** (`strictness`): an unknown `BLAZE_*` variable should be refused, and `--stats` should print the home in use.
- **Method probe accepts a candidate without evaluating its impl where-clauses** (`correctness`, rule 4): autoref specialisation (`impl<T: Pure> Yes for P<T>` vs `impl<T> No for &P<T>`) is refused; reduced case in `crates/blaze-std/src/sync/memo/tests.rs`.
- **Implied bound from `&'s self` not used for a returned `impl Trait + 's`** (`correctness`, rule 4): `crates/blaze-manifest/src/native.rs` `granted`; an explicit `where 'a: 's` does not silence it either.
- **A shadowed lifetime name (E0496) is not diagnosed**, and the inner name is read as the outer one (`strictness`).
- **A destructor in a `const fn` (E0493) is not diagnosed** (`strictness`): `crates/blaze-own/src/spin.rs`.
- **Item-level `#[allow(blaze::…)]` is not honoured by the lint engine**, only file-top attributes (`lint`); say which forms suppress a finding in `crates/blaze-lint/src/marks.rs`.
- **`Paths::path(module, ..)` in head code resolves `$crate` in the caller's crate** (`lint`): a lint that requires `item_site::resolve_written` there; three unmarked sites remain (`receiver.rs:130,193`, `buckets.rs` `file_by_text`, `shape_step`).
- **The wasm64 linker silently drops duplicate exported C symbols and skips items it cannot read** (`strictness`, `collect_rust_c_exports`). It was NOT why proc-macro environment reads answered "not set" (corrected 2026-11-28): the front end binds std's `libc::getenv` to the one `#[no_mangle]` definition in the lang crates' link closure (front2/export_shim.rs), `wasi_rt`'s, before the linker sees a C call; the shim's `getenv` was outside that closure and never called (fixed by a reader `wasi_rt` asks, library/wasi_rt/src/rt/env.rs).
- **No tool says which definition a foreign declaration was bound to, or whether a wasm export is ever called** (`tooling`): the first fix rooted and exported a second `getenv` and its import check passed while nothing called it; a scratch decoder of the stored module's call graph found it in minutes. Request: `blaze why <module>::<symbol>` naming the bound definition, and a wasm call-graph dump (imports, exports, callers, table entries) next to the stored module.
- **A removed fallback needs a typed "not mine" answer, and nothing checked that** (`process`): the fallback sweep made three "ask the next resolver/tier" steps fatal (closure `call_once` track-caller lookup, `inline for` instance resolve, sota tier coverage). Request: hello-world `run` joins the checks a piece must pass before it joins the head.
- **`Cargo.lock` not matching the workspace's members is found only at check time** (`gate`): a gate row; and blaze should write the lock itself (today `cargo update -w`).
- **`blaze test` cannot select one integration-test target** (`tooling`): no `--test <name>`.
- **A lane has no per-crate check** (`tooling`): 35 plain compile errors from a day of uncompiled writing would each have been caught at the time of writing.
- **Sota selectors: 112 refusal reasons, 205 sites past the coverage check, the subset check run twice** (`design`, rule 74): a generated table of reasons and a proof type from `a64_covers`.
- **Head-level program errors (E0261, E0107, E0201, now E0496) are refusals, not diagnostics** (`design`): front2 heads refuse the item and its body reads "not checked"; there is no item-level diagnostic channel to the user with rustc's code and both places. Request: a head finding record (code, item-relative ranges, the container's) that `blaze check` prints as an error.
- **E0493 (a destructor in a `const fn`) is not checked** (`correctness`): needs rustc's value-based NeedsNonConstDrop qualif (a `None` of `Option<String>` may drop in a const fn, a call's result of that type may not), on the flow's `Drop(p)` where `drop_may_run`; a type-only check would refuse valid programs. Met in blaze-own spin.rs (8762f98d4f, fb3a90dda5).
- **A test whose first call fails in verification stops the whole suite** (`correctness`, rule 20): blaze-cli test_drive.rs `instance_site` places `WalkError::Make` and five other walk errors on their test but not `WalkError::Verify` (body_ids.rs), whose scope (scope.rs) is the inner refusal's (`Scope::One` for an `ImplQuestion`), so it becomes `OneError::Parent` and `DriveError::OneStopped`. A type would catch the class: `instance_site` matched exhaustively over `WalkError` with no `_` arm.
- **A fn-local static read 0 after a Drop impl beside it bumped it** (`correctness`, unreduced on hardware): blaze-own's four drop-count tests; rows in blaze-ladder tests/local_statics.rs and tests/front2_locals/drop_count_shapes_run.rs.
- **A linearity finding does not name the value it drops** (`tooling`): "a must-handle error is dropped here" at an early `?`/`continue`/`return` points at the exit, not at the live local (blaze-cli engine_bodies.rs: one `grown: Result<(), EngineCheckError>` held across a 1,100-line loop raised 11 findings at 11 exits). Request: the finding names the local and the line it was made at.
- **A `FieldRepresentingType` has two `TypeId`s** (`correctness`, rule 21 `TwoValues` class): blaze-consteval `type_id_field_representing_type` answers `frt_hash(base, variant, field)` (record.rs), while `type_id::<FieldRepresentingType<T, V, F>>()` (core reflect.rs `Field::NAME`) answers `type_id_hash` of the ADT; `type_id_eq` calls them unequal. Request: one id (the ADT's), which needs the FRT lang item in `ConstWorld`; `field_offset::<F>()` and `blaze_field_index::<F>()` wait on the same lang item.
- **`cfg(blaze)` is not set, so `#[cfg(not(blaze))]` blocks are evaluated** (`correctness`): bstd chan.rs `bounded`'s `const { assert!(is_flat::<T>()) }` ran the comptime walk (docs/plan/design/std.md:239).
- **No pass input lays blocks out of dominance order** (`correctness`, rule 54 class): LIR asks only that a definition dominate its uses (verify.rs), yet 22 simplify passes copy a function block by block in layout order through one value map (soa ifconv vectorize sched amac escape devirt bce gemm slp unroll egraph semproof modulo_sched loopnest prefetch memssa speculate mach_egraph taildup superopt simd_idioms); a use laid out before its dominating definition is copied as an unset operand and the verifier fails the build. modulo_sched now declines such a function by name (`NotPipelined::UseBeforeDefInLayout`); the rest are unread. Wanted: a `ShuffledLayout` shape in `blaze_lir::random::pass_input` so `simplify::sound_tests` finds each, then one typed proof (`LayoutOrdered`, from `reorder_blocks_rpo`) the copying passes take.

## 2026-11-27 — `names.rs` `ListDiffers` under one graph key after adding a workspace member and editing `.rs` files

- **Observed**: After adding `crates/blaze-machine` to `Cargo.toml` + `Cargo.lock` and editing `crates/blaze-machine/src/*.rs` and `crates/blaze-core/src/handle.rs`, `blaze test crates/blaze-machine` failed in stage `Names` with: `the world made answers 47 fact(s) otherwise than the crate list the request planned from: the list and the world under one graph key disagree (rule 21)`. Running `blaze clean` (removing `.blaze/v2`) resolved the checkout state.
- **Request**: Include whatever changed across those 47 crate-list facts (e.g. `crate_public` / new workspace-crate graph inputs) in the graph/crate-list record key so adding a workspace member and editing its sources never triggers a rule-21 `ListDiffers` refusal; also consider adding a `blaze lock` subcommand (`Cargo.toml` documents `blaze lock`, while the CLI currently asks users to run `cargo update -w` when a new workspace member is missing from `Cargo.lock`).
- **Exact `TwoValues` line (rule 21)**: `the store under the home's .blaze/v2/store/f6s3: two values under one key 55e2db6e60e38fa5: the record of UnitGraph(f96ae36bdec2) made now (2165859 bytes) differs from the one the store holds (2165859 bytes, committed), first at byte 70 (held whole record, put whole record, first differing in out) (rule 21: its key misses an input of its value)`.

## 2026-11-27 — `blaze clean --store` silently skips home store because `clean.rs:369` stats `HOME` relative to checkout `fs.root()`

- **Observed**: `crates/blaze-cli/src/clean.rs:369` checks `fs.root().stat(cx, &Path::new(home.trim_matches('/'))?)?.is_none()` where `fs.root()` is the checkout directory, not `/`. Unless the checkout IS `/`, `held` is always `None` and `blaze clean --store` silently never deletes `<HOME>/.blaze/v2/store`.
- **Request**: Open `fs.home(cx, "/", &Path::new(below)?)` directly (or check existence under `/`) instead of `fs.root().stat(...)`, and add a test running `blaze clean --store` from a subdirectory checkout.

### 2026-11-27 — `blaze-body-lower` refuses closures under `for<'s> R: Request<Answer<'s> = A>` (`ClosureSigUnaligned { why: BinderHidden }`)

- **Area**: `crates/blaze-body-lower`, `crates/blaze-machine/src/record.rs`, `crates/blaze-std/src/cx.rs`
- **Kind**: `language` + `diagnostic`
- **Friction / Bug**: Passing a closure `|ans: A| ans` or `|perf| ...` to a method taking `impl FnOnce(Perform<R::Answer<'_>>) -> Out` inside a function with a higher-ranked GAT bound `where R: for<'s> Request<Answer<'s> = A>` triggers `Lower(Refusal { form: ClosureSigUnaligned { part: 0, why: BinderHidden } })`, leaving the body `Typed` (borrow check refused) and blocked from `blaze test` execution even though `core::convert::identity` and non-HRTB associated types (`RecordableRequest`) pass `Clean`.
- **Request**: Support aligning closure parameter signatures across higher-ranked GAT equality bounds (`for<'s> R: Trait<Assoc<'s> = T>`) in `blaze-body-lower` so borrow checking completes cleanly without requiring callers to factor out a non-closure function item or helper trait.

## 2026-11-28 — `PartialEq for CStr` (`SlicePartialEq<[i8]>` with `poly::OpaqueThin`) SIGSEGV in `blaze test`
- **Observed**: Comparing `&CStr == c"..."` inside `blaze-sys::macos::tests::set_process_name_updates_proc_name_and_getprogname` under `blaze test` triggered SIGSEGV in `core::slice::cmp::SlicePartialEq::equal_same_length [Int(I8), poly::OpaqueThin]` (while `prog.to_bytes() == b"..."` over `[u8]` passed cleanly).
- **Request**: Fix polymorphic `SlicePartialEq` / `BytewiseEq` lowering for `[i8]` (`CStr::eq`) so `&CStr == &CStr` executes cleanly under `blaze run` / `blaze test`.

- **[2026-11-28] `blaze-typeck` trait method signature check accepts distinct nominal types with the same identifier (`blaze_own::FixedVec` vs `blaze_machine::FixedVec`):** `DirectFsHandler` implemented `blaze_machine::Handler<Batch<Stat<'io>, CAP>>` with `deliver: impl FnOnce(Perform<blaze_own::FixedVec<...>>)` where `Batch::Answer<'s>` required `blaze_machine::FixedVec<...>`. The two structs have opposite field orders (`slots` first vs `len` first), causing a silent runtime layout misread (`ready.len() == 0` instead of `4`) instead of a compile-time `E0053`/`E0308` mismatch error.
- **[2026-11-28] `blaze test -p <no-script-crate>` fails with `Scripts and Names have pending readers with no runnable producer` (`engine_check.rs:6472`):** Running `blaze test -p blaze-machine` or `blaze test -p blaze-int` (crates whose test closure has 0 `Scripts` tasks) fails after stage `Names` with exit 125 (`Scripts and Names have pending readers with no runnable producer`).
- **[2026-11-28] `blaze-lint` missing linear-in-loop complexity check:** Add a default lint flagging `insert_shift`, `remove_shift`, `.iter().any(...)`, and `.iter().find(...)` inside loops over `Vec` (would have caught `O(N^2)` scans in `consts.rs`, `const_at.rs`, `wasm64.rs`, `promote.rs`, `coroutine_needs.rs`, and `make_one.rs` at check time).

## 2026-11-28 — linear check: an or-pattern that moves a linear binding out of each alternative is read as dropping the later alternative's field (suspected false positive)
- **Observed**: `crates/bgit/src/machine.rs:477` `State::Init { oid_buf, .. } | State::Locking { oid_buf, .. } => { oid_buf.release(); .. }` (both variants hold `oid_buf: DmaBuf<'a>`, `#[blaze::linear]`, beside non-linear `FileName`s) is refused at the SECOND alternative's `..` (col 68: "a linear value is dropped here"); the first alternative's identical shape is not. The front2_linear `or_binding` rows bind a `Copy` payload only.
- **Reduced**: `#[blaze::linear] struct Buf; impl Buf { #[blaze::consumes] fn release(self) {} } enum S { A { b: Buf, n: u8 }, B { b: Buf, n: u8 } } fn f(s: S) { match s { S::A { b, .. } | S::B { b, .. } => b.release() } }` should be clean.
- **Request**: in blaze-flow-lower linear.rs, clear the moved rows of the alternative the binding switch's edge proves (each edge `i` its own alternative's field), and add the moving or-binding row with a control (the second alternative's `b` left unmoved by a guard) to tests/front2_linear.rs.

## 2026-11-28 — no consuming way for a planted-bug control to leak a linear `Lock<'io>` outside blaze-core
- **Observed**: `crates/bgit/src/machine.rs:215` `RefUpdatePlant::SkipUnlockOnError` leaks the lock on purpose with `drop(lock)` so the driver reports `LeakedHandles`; the checker refuses `drop` of a linear value, and the only consuming method, `Lock::into_id`, is `pub(crate)` (blaze-core's own tests use it for the same control).
- **Request**: a named, greppable consuming hatch on the handle types for planted leaks (for example `#[blaze::consumes] pub fn leak_planted(self, why: impl bstd::error::Why) -> LockId<'io>`, recorded like `bstd::error::ignored`), then port bgit's plant to it.

## 2026-11-28 — a by-value generic parameter is an unchecked sink for must-handle errors
- **Observed**: `fn harness(what: &str, error: impl Display) -> Broke` (blaze-cli store/take_tests.rs) and `words_of(error: impl Display)` (tests/engine_check_tests.rs) end a must-handle `CliError`/`TakeError` without `bstd::error::ignored`, and the check accepts it: the generic body's `E` is no marked ADT, and the call site counts the move into the argument as consumed.
- **Request**: decide whether a generic callee whose parameter's type is a type parameter (no `#[blaze::consumes]`, no bound that consumes) ends a must-handle value at the instantiation; if it should not, refuse it there with a fix naming `ignored`, and give tests a `bstd::test` sink that takes a reason.

### 2026-11-29 — `#[comptime]` / `blaze_format_core::persisted!` auto-generates layout version checks + previous-version rejection tests

- **Area**: `crates/blaze-format-core`, `scripts/src/bin/layouts.rs`, `scripts/layouts.txt`
- **Kind**: `language` + `bstd` + `strictness/lint`
- **Friction / Bug**: Every persisted record (`BZTR`, `BZG3`, `BLZMEMB\x04`, `BodyRoot`, `BZCL`, `BELA`) hand-writes its magic/version constant, hand-writes a repetitive `rejects_previous_version`/`rejects_previous_magic` unit test, and manually maintains a tab-separated row in `scripts/layouts.txt`.
- **Request**: Provide a single declarative `blaze_format_core::persisted!` (or `#[comptime]` reflection attribute) declaring `(magic, version, previous)` in one place that generates the header encoder/decoder AND the previous-layout rejection test automatically, eliminating manual boilerplate and `scripts/layouts.txt` drift.

### 2026-11-29 — `blaze build --features` / `--no-default-features` + `build.rs` keys scoped to `build-dependencies`

- **Area**: `crates/blaze-cli-spec`, `crates/blaze-cli/src/engine_export.rs`, `crates/blaze-proc-macro/src/script_unit.rs`
- **Kind**: `tooling` + `strictness/lint`
- **Friction / Bug**: `blaze build` cannot toggle package features (`--no-default-features --features sandbox`) to skip heavy optional subgraphs like `blaze-http` (`rustls`/`ring`, ~20k fns) during dev/bootstrap builds, and editing target features in `Cargo.toml` needlessly invalidated `blaze-cli/build.rs`'s compiled module key.
- **Request**: Add `--features` / `--no-default-features` to `blaze build` / `check` / `test`, and key a build script's compiled binary strictly on its `build-dependencies` + `build.rs` sources (never unrelated target `[features]`).

### 2026-11-29 — Implicit/erased `Alloc<'a>` capability (`with alloc`) + lint against generic `A: Allocator` monomorphization bloat & mega-functions

- **Area**: `crates/blaze-ty`, `crates/blaze-own`, `crates/blaze-lint`, `crates/blaze-cli`
- **Kind**: `language` + `strictness/lint`
- **Friction / Bug**: Parameterizing internal compiler state machines over generic `A: Allocator` / `D: Driver` (`Vec<T, A>`, `Driven<D, A>`, `Machine<W, C>`) explodes `blaze-cli` to ~75,000 monomorphized functions, while 6k–12k-line files with 26k–56k-block functions (`checking`, `export_program`) serialize 18 cores onto 1 core at item grain.
- **Request**: Support erased `Alloc<'a>` by default (or a language-level `with alloc: Alloc` capability passed implicitly without monomorphizing per allocator type) and add a `blaze-lint` check flagging functions past an LIR/AST size budget (e.g. >500 lines / >5k blocks) so item-grain parallelism stays uniformly fast for future agents.

### 2026-11-29 — Share/deduplicate unwind drop-cleanup ladders in `blaze-body-lower` / `blaze-build` (eliminates $O(\text{locals} \times \text{calls})$ LIR block blowup)

- **Area**: `crates/blaze-body-lower`, `crates/blaze-build`, `crates/blaze-lir`
- **Kind**: `language` + `tooling`
- **Friction / Bug**: `fn checking` (2,194 lines, 483 named locals) expands to **56,671 LIR blocks / 330,480 insts / 2.03 MB machine code** (~26 basic blocks per source line), and `fn export_program` (1,712 lines) expands to **26,349 LIR blocks / 255,413 insts / 4.34 s lower time** because unwind/drop cleanup ladders scale quadratically ($O(\text{live\_drops} \times \text{calls})$) inside large functions.
- **Request**: Deduplicate/share unwind drop-cleanup suffix chains (and merge identical cleanup pads) in `blaze-body-lower` / `blaze-build` so cleanup blocks scale $O(\text{live\_drops} + \text{calls})$ instead of $O(\text{live\_drops} \times \text{calls})$, cutting mega-function LIR size and lower time ~10× automatically across all Rust code without manual function splitting.

### 2026-11-29 — Per-home answer isolation for `blaze jit-exec` dogfooding

- **Area**: `crates/blaze-cli/src/jit_exec.rs`, `crates/blaze-cli/src/engine_check.rs`
- **Kind**: `tooling` + `dogfooding`
- **Friction / Bug**: Running a `--jit` build of `blaze` against its own repository with an isolated `HOME=/tmp/stage2-home` overwrites `<checkout>/.blaze/v2/answer` with keys that live only in `/tmp/stage2-home`, causing the parent `blaze jit-exec` (whose pinned `manifest.store_home` is `/tmp/self-home`) to fail with `a page of the stored answer is refused` on the next invocation.
- **Request**: Have `open_pinned_standing` resolve `manifest.cert` directly from `manifest.store_home` without reading `<checkout>/.blaze/v2/answer` (or key checkout answer pointers by store home identity), so self-hosted `--jit` runs against blaze's own checkout never collide.

### 2026-11-29 — Lint against generic `impl Fn` monomorphization on mega-functions & retire legacy `isel.rs`

- **Area**: `crates/blaze-emit/src/opt/isel.rs`, `crates/blaze-emit/src/opt/misel.rs`, `crates/blaze-lint`
- **Kind**: `strictness/lint` + `perf`
- **Friction / Bug**: `emit_opt_a64_with_abi_profile` (13.8k lines, 1.56M LIR insts / 16.7 MB pre-split) took `call_clobbers: impl Fn(usize) -> CallClobbers`, monomorphizing 4× duplicate 16.7 MB copies and blowing past Stage-0's 2 GiB LTO worker frame (`160 MiB` `MOp` alloc).
- **Request**: Add a `blaze-lint` check flagging `impl Fn`/`F: Fn` parameters on large functions (>500 lines) in favor of `&dyn Fn` (or a small thin wrapper delegating to a non-generic core), and finish absorbing the remaining `isel.rs` ops into `misel.rs` so legacy `isel.rs` can be deleted completely (Rule 24).

- **LLM-first composable `-p` package/target/test query language** (2026-11-29): Support glob + set/datalog query expressions in `-p` / `--select` (e.g. `blaze-*`, `deps(blaze-cli)`, `rdeps(blaze-own)`, `changed()`, `nondet()`, `tag(sans-io)`, set union/diff `|`/`&`/`-`) across `blaze check`, `blaze build`, `blaze test`, and `blaze inspect`, plus `blaze test --list [--nondet | --json]` showing exact static determinism classification and host-IO call chains.

- **2026-11-29 (Strictness win — non-exhaustive `match` on enum variants):** `crates/blaze-effects/src/scan.rs` (`value_facts`, `value_events`) was missing `blaze_body::Value::OffsetOf` and `Value::FormatArgs` after those variants were added to `blaze-body`, yet `blaze check` did not emit a hard E0004 non-exhaustive match error and emitted `brk #0xff02` (runtime `SIGTRAP` when checking any body using `format_args!`/`offset_of!`). Ensure `blaze-typeck` exhaustiveness checking refuses missing enum variants as a hard compile error on every `match`.

### 2026-11-30 — Stage-3 bootstrap & incremental-check findings

- **Temporary dropped while borrowed in `let ... else` (`strictness/borrowck`)**: `crates/blaze-ctx/src/tree.rs:1602` wrote `let Ok(Value::Map(ref map)) = blaze_json::read_in(...) else { continue; };`. In Rust's `let ... else` semantics, temporaries in the initializer are dropped at the `;`, not extended across the loop body; blaze accepted it silently instead of rejecting temporary-dropped-while-borrowed like rustc, causing 5 test panics reading a dropped map. Request: enforce `let ... else` temporary lifetime drop checks in `blaze-flow-lower`/`blaze-borrowck`.
- **`blaze gc` unlinking a segment still named by an active answer's `BodyCheck` record (`durability/store`)**: After running `blaze gc` on `/tmp/blaze-s3-home` (`17 files unlinked`), the immediately following `blaze build --jit` failed with `the answer has a row for BodyCheck(09f40560d294) whose record the store does not hold`. Request: trace active answer roots during `blaze gc` (and add a crash/eviction DST control in `blaze-cas`) so live `BodyCheck` records named by a standing answer are never unlinked.
- **Unflushed `InMemLirSlab` vs committed `LirStub` on interrupted `blaze build --aot` (`durability/export`)**: If an AOT build is interrupted between `export_walk` (which writes `LirStub`s to `HomeCodeStore` while retaining `BLZLIR02` in `InMemLirSlab` RAM) and `run_export_lto_phase`'s post-LTO flush, a resumed build skips walking those stubs and loses their `BLZLIR02` payloads, forcing `export_lto` to rebuild them via `build_lir_batch`. Request: flush `BLZLIR02` alongside `LirStub` batches (or only mark a stub LTO-ready once its `BLZLIR02` is persisted).
- **Double `resolve_single_pass` in `crates/blaze-cli/src/names/scope.rs:862-896` (`perf`)**: Whenever `!done_ok.names.bodies.is_empty()` under `BlockScopes::Bodies`, `names/scope.rs` runs a second full `resolve_single_pass` under `BlockScopes::Modules`, roughly doubling `crate scope` wall time (~1.3 s) on crates with held bodies. Request: reuse the first pass's module scopes without re-running full crate resolution.
- **`blaze-own::macros::enum_from_tests` (`StretchHeads::known`) (`tests`)**: Pre-existing test failure observed during Stage-3 verification; needs triage and fix.

### 2026-12-01 — `core::iter::Chain::next` with foreign-crate `.map(|...|)` closures emits `ForeignClosure` `UnbuiltStub` in `export_walk`

- **Area**: `crates/blaze-ladder/src/front2/body.rs` (`ForeignClosure`), `crates/blaze-ladder/src/run/make_one.rs`, `crates/blaze-cli/src/engine_export.rs`
- **Kind**: `correctness` (rule 4)
- **Friction / Bug**: Instantiating `core::iter::Chain<A, core::iter::Map<Iter, [closure in crate X]>>::next` during `export_walk` fails with `Gap { owner: Chain::next, gaps: [ForeignClosure { owner: <fn in crate X>, ordinal: 0, text: "closure #0 of an item the names source holds no path for" }] }`, emitting an `UnbuiltStub` that traps at runtime (`called unbuilt function`) when called (hit live in `blaze-file-items/src/nested.rs:1166`).
- **Request**: Resolve foreign-crate closure owners across crate boundaries in `export_walk`'s `NamesSource` when instantiating `core`/`alloc` generic methods parameterized over workspace closures, and make `export_walk` refuse any reachable `UnbuiltStub` on `Chain::next` instead of linking a trapping binary. (Partially resolved 2026-12-01 via `Fill::OwnerBody` in `world_items.rs`/`opaque_auto.rs`/`check.rs` for `Reveal::All` queries.)

### 2026-12-01 — Multi-bin `blaze build --bins` shared dep check, store GC partial answer eviction, and `Result::expect` linear ergonomics

- **`blaze build -p <pkg> --bins` shared dep check (`perf`)**: Building 27 separate `--bin` targets in `scripts` via sequential `blaze build --jit -p scripts --bin <name>` re-checked all 86,214 dependency items for each `--bin` because the answer root key includes `--bin <name>`. Request: support `--bins` and share dependency `CrateScope`/`BodyCheck` answer cells across bin targets of the same package.
- **`blaze gc` partial page eviction on older answer roots (`durability/store`)**: After building 27 separate `--bin` targets sequentially into `~/.blaze`, background GC evicted individual pages (`page 6930 is not in the store`) of earlier answer roots (`docs`) while leaving the root pointer live, causing `blaze run` to fail instead of treating an evicted root cleanly or evicting whole answer roots atomically.
- **`Result::expect` / `Result::unwrap` linear error ergonomics in tests (`strictness/ergonomics`)**: Calling `.expect()` / `.unwrap()` on `Result<T, E>` where `E` is `#[blaze::must_handle]` triggers `linear.md rule 4` (~1,687 test-only sites in `blaze-cli`). Request: allow diverging `expect`/`unwrap` (which format and panic on `Err(e)`) to count as consuming `#[blaze::must_handle]` errors, or provide a `bstd::test_ok!` helper.

### 2026-12-01 — Nix-style CAS version archive for `blaze` binaries & JIT `DEMAND_BOUND`

- **Nix-style content-addressed `blaze` version archive by default (`ergonomics/bootstrapping`)**: Store every self-built or installed `blaze` binary (plus sibling helpers `blaze-launcher`, `blaze-fact-shim`, `blaze-toolchain`) under a content-addressed release directory such as `~/.blaze/releases/<version>-<short-sha>-<blake3-8>/` with a `current` symlink and `blaze self list` / `blaze self use <id>` / `blaze self rollback` commands, so rolling back to any known-good compiler is instant and builds are identified by version + commit/hash instead of ad-hoc `/tmp/` stage names.
- **Align JIT `DEMAND_BOUND` with `ASK_BOUND` & trace cold-slot latency (`perf/jit`)**: `crates/blaze-launch-rt/src/run_mode.rs:111` raised `ASK_BOUND` to `300s`, while `crates/blaze-cli/src/own_process.rs:2384` still caps individual JIT slot compiles at `DEMAND_BOUND = 60s`, causing cold `--jit` runs of large binaries like `blaze-cli` itself to fail with `no answer within 60000 ms (rule 18)`. Align `DEMAND_BOUND` with `ASK_BOUND` and trace why cold JIT compilation of single giant functions can exceed `60s`.

### 2026-12-02 — JIT function-local `static AtomicUsize` in nested `impl Drop` reads 0; `engine_body_plan::reached` missing outline after `git rebase`

- **JIT function-local `static` shared with nested `impl Drop` (`correctness/jit`)**: Under `blaze test`, tests with a function-local `static DROPS: AtomicUsize = AtomicUsize::new(0)` incremented inside a local `struct`'s `impl Drop` (e.g. `blaze-own` `lists::tests::*`, `thin_arc::tests::zst_drop_count`, `thin_vec::tests::zst_drop_counts`) execute `Drop::drop` (panicking drops fire), yet the outer function reads `0` from `DROPS.load(Relaxed)` — indicating the nested `Drop` and enclosing function resolve different static storage under JIT.
- **`engine_body_plan.rs` `reached` missing outline after rebase/edit (`correctness/incremental`)**: Running `blaze run -q -p scripts --bin rules` after `git rebase origin/main` + editing `scripts/src/bin/rules.rs` failed with `Name { kind: FileItems, subject: feb2c1726593 }: the module tree of the crate rooted at ... reaches this file, and none of the request's outlines holds it (engine_body_plan.rs reached)`. Request: invalidate stale module-tree / outline sets cleanly when a package's files shift across a rebase.
- **Strictness win — `#[blaze::linear]` excluded from `AUTO_COPY_PUB` (`strictness/linear`)**: Fixing `front2/heads.rs` so `#[blaze::linear]` structs are never treated as auto-`Copy` immediately caught `crates/blaze-hash/src/unmanaged_map.rs:299` (`UnmanagedMap::try_with_capacity_and_hasher_in` dropping a live linear `UnmanagedMap` on `map.try_reserve(alloc, capacity)?`). Note also that `blaze-hash`'s `DropWith<&'a BrandedAlloc<'id, A>>` impl was not auto-elaborated at that `?` site under `src-bfa0629d` (emitted `LinearKind::Dropped` rather than resolving `alloc`); verify whether generic `A: Allocator` on `DropWith` impls needs pattern matching support in `borrow_linear.rs`.



### 2026-12-03 — `blaze check` / `blaze test` `--features` CLI flag for non-default Cargo features

- **`--features` / `--all-features` / `--no-default-features` on `blaze check`/`test`/`build` (`ergonomics/cli`)**: `crates/blaze-cli/src/graph.rs:317` currently constructs `Ask` with `features: Vec::new_in(..)`, `all_features: false`, `no_default_features: false`, and `blaze test --help` / `blaze check --help` do not yet accept `--features <LIST>`. Testing an opt-in non-default feature (such as `blaze-std`'s `std-bridge`) currently requires a separate consumer crate whose `Cargo.toml` enables the feature. Request: wire `--features` / `-F`, `--all-features`, and `--no-default-features` through `blaze-cli` into `Ask`.
### 2026-12-03 — `blaze journal-helper` inherits parent stdout/stderr pipe FDs on spawn

- **Area**: `crates/blaze-cli/src/journal_helper.rs`, `tools/blaze-mcp/src/main.rs`
- **Kind**: `tooling` + `strictness/lint`
- **Friction / Bug**: When a caller spawns `blaze run --quiet` with piped `stdout`/`stderr` (e.g. `blaze-mcp`), `blaze` daemonizes a long-lived `blaze journal-helper` child that inherits the pipe write descriptors, causing the parent's pipe reader threads to block indefinitely after `blaze` itself has exited (until `journal-helper` times out).
- **Request**: Explicitly redirect `stdin`/`stdout`/`stderr` to `/dev/null` (and set `CLOEXEC` on non-IPC FDs) when spawning `blaze journal-helper`, and add a regression test asserting piped `blaze run` closes stdout/stderr immediately on command exit.

### 2026-12-03 — JIT `core::ptr::drop_glue` erases generic reference allocator `&Frame` to `&()`

- **Area**: `crates/blaze-body-build` / `crates/blaze-ladder` (`core::ptr::drop_glue` monomorphization)
- **Kind**: `language` / `tooling`
- **Friction / Bug**: Dropping a generic struct field `Option<Struct<A>>` containing `Vec<T, A>` where `A = &'f Frame` (such as `ReachCache<&Frame>` and `Snapshot` test vectors in `crates/blaze-cas`) fails JIT compilation with `core::ptr::drop_glue [blaze_own::vec::Vec<..., &()>]: selecting an impl: no impl of trait ... holds at these arguments` because `&Frame` is erased to `&()` when constructing the drop glue substs.
- **Request**: Preserve the concrete pointee type (instead of erasing to `&()`) when monomorphizing `core::ptr::drop_glue` for reference-typed generic parameters that carry trait bounds (`A: Allocator`).

### 2026-12-03 — `diagnostics` arena OOM on `apps/` & orphaned `Signature` after `SIGTERM`

- **1 GiB `diagnostics` arena OOM on large `apps/` check (`memory/engine_bodies`)**: Running `blaze test --manifest-path apps/Cargo.toml -p blaze-sqlite --lib` panicked with `blaze_own: the allocator refused 640 bytes ... diagnostics (made at src/engine_bodies.rs:10214:27) is full: 1073741596 of its 1073741824 bytes used` during `lower_effect_ir`/`view_infer`. Request: bound or reset per-body scratch frames inside `engine_bodies` so `diagnostics` only holds emitted diagnostics rather than transient lowering tokens/slots.
- **Interrupted `SIGTERM` mid-stage leaves orphaned `Signature` row in stored answer (`store/durability`)**: When a cold `blaze test crates/blaze-cas` was terminated by `timeout` (`SIGTERM`) mid-Bodies, a subsequent run failed with `the answer has a row for Signature(2c76065407e3) whose record the store does not hold (run_ids.rs, engine_start.rs body_ids)`. Request: ensure partial/aborted runs never commit an answer pointing to uncommitted `Signature` records (or verify root completeness before flipping the stored answer pointer).

### 2026-12-03 — ARM64 JIT `extern "C"` fn pointer calls with HFA (`CGRect`/`CGSize`) SIMD registers

- **Area**: `crates/blaze-lir` / `crates/blaze-jit` (AAPCS64 indirect `extern "C"` call ABI)
- **Kind**: `language` / `tooling`
- **Friction / Bug**: Calling an `extern "C"` function pointer (`objc_msgSend`) with a `#[repr(C)]` homogeneous floating-point aggregate (`CGRect` / `CGSize`) fails JIT lowering with `a call through an extern "C" fn pointer: a homogeneous float aggregate (the SIMD registers are not built)`, requiring callers to manually flatten HFA arguments to scalar `f64` parameters (`d0..d3`).
- **Request**: Implement AAPCS64 HFA (`f32`/`f64` aggregates up to 4 elements) argument and return marshaling in `d0..d3` / `s0..s3` for indirect `extern "C"` calls in the ARM64 JIT.

### 2026-12-04 — Incremental `Heads` wave 0 `TwoValues` after editing `tools/bfind` + `tools/bfind/Cargo.lock` drift

- **Area**: `crates/blaze-cli` / `crates/blaze-ladder` (`Heads` wave 0 key `e5771fc7f10481c9`), `tools/bfind/Cargo.lock`
- **Kind**: `strictness/lint` + `tooling`
- **Friction / Bug**: (1) After running `blaze test --manifest-path tools/bfind/Cargo.toml` and then adding fields to `QueryTerm`/`PathMatchSummary` and helpers in `tokenize.rs`, incremental `blaze test` failed in `Heads` wave 0 with `TwoValues` under key `e5771fc7f10481c9` (496 B now vs 40 B committed in `.blaze/store/f6s3`, first diff at byte 4), requiring `blaze clean --store`. (2) Updating `crates/gpu/Cargo.toml` on `main` without updating `tools/bfind/Cargo.lock` broke `tools/bfind`'s unit graph silently until the next `tools/bfind` build.
- **Request**: Ensure `Heads` keys hash all inputs that affect record form (rule 21), and check sub-workspace lockfiles (`tools/bfind/Cargo.lock`) in CI when shared path crates change.

### 2026-12-04 — `scripts` cold-build & startup latency (why we almost reached for Python for `tasks.py`)

- **Area**: `scripts/Cargo.toml`, `crates/blaze-cli-spec`, `crates/blaze-lint`, `crates/blaze-std`, `blaze run -q -p scripts --bin <name>`
- **Kind**: `perf` + `dogfooding` (Rule 101 `no-python-dogfood-blaze`)
- **Friction / Bug**: Adding a small repo helper script (`tasks`) under `scripts/src/bin/` triggered temptation to write `tools/tasks.py` in Python because `scripts/Cargo.toml` pulls ~50 transitive battery crates (via `blaze-cli-spec` / `blaze-lint` -> `blaze-std` and `blaze-fetch` / `blaze-toolchain` / `blaze-unit-graph`), making cold `blaze run -q -p scripts --bin <name>` latency orders of magnitude higher than an instant CLI invocation.
- **Request**: (1) Keep lightweight repo scripts decoupled from heavy compiler/release/lint crate graphs (split heavy bins or make `blaze-cli-spec`/`blaze-lint` narrow leaf deps, and trim unused `scripts` transitive battery crates), (2) ensure `blaze run -p scripts --bin <name>` only checks/compiles crates actually referenced by that bin (item/bin-grained dep pruning instead of compiling all ~50 workspace deps of `scripts/Cargo.toml` on cold run), and (3) cache/shelf compiled script binaries so warm `blaze run -q -p scripts --bin <name>` runs in single-digit milliseconds — removing every excuse to ever reach for Python.

### 2026-12-08 — Run mode never calls a program's Rust `.init_array` statics on Linux

- **Area**: `crates/blaze-launch-rt/src/run_mode.rs` (`run`, `call_entry_with`), `crates/blaze-cli/src/run_parent.rs`, `crates/blaze-std/src/rt/block.rs`
- **Kind**: `language` (Rust semantics) + `strictness/lint`
- **Friction / Bug**: Under `blaze run` on Linux, run mode calls only a native C library's initializers before the entry; the program's own `#[link_section = ".init_array.<N>"]` statics (bstd's start-block capture `.00098`, Rust std's argument capture `.00099`) are never called. bstd programs (blaze-cli itself) stop at start with "glibc never called the start block's `.init_array` entry", and std programs see an empty `std::env::args()`. macOS hides it (bstd reads `_NSGetArgv`). Found bootstrapping an x86-64 seed: a JIT stage 1 (`blaze run -p blaze-cli`) on Linux arm64 cannot read its own command line (fork run 47979915355), so stage 1 had to be AOT. The AOT export already walks these statics (`build/walk.rs` `seed_export_walk_roots`, `InitStatic`).
- **Request**: The parent sends the program's init statics in priority order (the same list the AOT export links) and run mode's first thread calls each with `(argc, argv, envp)` before the entry, as glibc does; an E2E test runs a bstd program and a std `env::args()` program under `blaze run` on Linux.

### 2026-12-08 — x86-64 Linux: no release since 0.20261122.0, slow cold cross-builds, C-variadic definitions

- **Area**: `.github/workflows/release.yaml`, `.github/workflows/x86_64-linux.yaml`, `crates/blaze-build` (`intrinsics::VaListKind`), `crates/blaze-emit/src/opt/x86_64.rs`
- **Kind**: `tooling` + `language`
- **Friction / Bug**: (1) No release has shipped `x86_64-unknown-linux-gnu` since 0.20261122.0, so an x86-64 host cannot install a blaze that reads the current tree (the 0.20261122.0 one refuses today's workspace manifests), and the tree no longer builds with rustc (`using alloc` in blaze-own), so an x86-64 machine has no way in but a cross-built seed. (2) A cold `blaze check --target x86_64-unknown-linux-gnu` of the emitter crates needs >40 min on 4 cores and a cold AOT `blaze-cli` for x86-64 compiles ~676k functions (~4.3 h at ~49/s on 3 code workers); the remote cache answers none of x86-64's body records. (3) C-variadic definitions (`open`, `execl*`, `fcntl` in blaze-launch-rt and blaze-comptime-sys) were not lowered for the SysV64 `va_list`, so no blaze-launcher could be built for x86-64 Linux at all (fixed on the fork's x86-64/support: `VaListKind::SysV64`, `blaze.va_start_sysv64`).
- **Request**: A release gate that refuses to publish when any target in `RELEASE_TARGETS` is missing, an x86-64 seed path in `release.yaml` that does not depend on the arm64 pre-fanout check, and x86-64 body records in the remote cache.

### 2026-12-09 — export LTO stops at the first refused function; target-blind NEON idioms

- **Area**: `crates/blaze-ladder/src/run/export_lto_all.rs`, `crates/blaze-emit/src/opt/mod.rs` (`SimdIdiomOpts`)
- **Kind**: `tooling`
- **Friction / Bug**: The x86-64 `blaze-cli` cross-build ran ~4.5 h (walk + all-crate LTO) and then failed on one function (`blaze_columns::enc::bits::unpack`: `enable_tbl` lowered its scalar `swizzle_dyn` loop to `blaze.neon.tbl16` on every arch, which x86-64 emits only with AVX2). Export LTO reports only the first refusal, so each further refusal costs another full cold cross-build.
- **Request**: Export LTO collects every function the tier refuses and reports them all (or a cheap `blaze check --target`-time pass that runs each tier's precheck over every reachable body); midend idiom passes take their gates from the target's emitter instead of defaulting on.
