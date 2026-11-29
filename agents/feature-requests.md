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

- **Area**: `crates/blaze-ty/src/pat_ty.rs`, `crates/blaze-typeck`, `crates/blaze-consteval`, `library/core/src/reflect.rs`, `docs/v2/plan/design/refined-values.md`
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

- **Area**: `tools/ratchets/*.txt`, `scripts/layouts.txt`, `harness/v2/nostd.json`, `crates/blaze-report/tests/{prints,backticks}.txt`, `tools/ratchets/dups-not.json`, the hot crates' `clippy.toml` bans, `crates/blaze-ctx/src/tree.rs`, `docs/v2/plan/design/caches.md`, `agents/kb/facts.jsonl`, `record` docs, code comments
- **Kind**: `tooling` + `strictness/lint`
- **Friction / Bug**: Deleting ten crates (D216, D218) meant hand-editing about twenty per-crate tables, a `match` of crate names in blaze-ctx, caches.md's domain lists (a domain string, `=blaze-bench-protocol`, only the deleted crate wrote), clippy bans on `blaze_profile::` paths, and about fifty comments citing deleted crates, paths (`crates/blaze-profile/src/schema.rs`) or docs (`no-tracing.md`, `profiling.md`). Nothing fails for a row or a citation of a path that no longer exists, so every missed one stays: `agents/kb/facts.jsonl` facts anchored on deleted files, and `record` docs (`docs/support.md`) linking to deleted docs.
- **Request**: Every per-crate table fails on a row whose crate directory does not exist (and its `write` drops it); blaze-ctx derives its crate grouping from data, not a Rust `match`; one "names a tracked path" check covers comments, `clippy.toml` reasons, kb facts and every doc status including `record`; and a `git rm -r crates/<x>` helper lists what still names it.

### 2026-11-27 — A test that reads another crate's files, and a script that calls a command the CLI does not have

- **Area**: `crates/blaze-sql/src/tests/query.rs` (deleted), `scripts/src/bin/smoke.rs`, `crates/blaze-script/src/engine.rs`
- **Kind**: `strictness/lint`
- **Friction / Bug**: blaze-sql's test did `include_str!("../../../blaze-profile/sql/views.sql")`, so a crate's tests depended on another crate's files with no dependency edge to say so; the graph showed blaze-profile with no users while one existed. The smoke harness diagnosed a failed step with `blaze debug sql`, a command the CLI no longer has, so its diagnosis always failed; blaze-script's list of expected commands still names `debug sql` and `daemon`.
- **Request**: A lint refuses `include_str!`/`include_bytes!` of a path outside the crate's own directory; a script's `blaze` subcommands are checked against blaze-cli's one command table at build time.

### 2026-11-27 — A workspace's path packages outside its root's folder are not read

- **Area**: `crates/blaze-cli` (the checkout `Dir` is the located workspace root: `run_package::locate`, `units::lay`'s `Layout::new("")`, `LOCK`, `CARGO_CONFIG`, `.blaze/`, `macros::Place::checkout`), `crates/blaze-manifest/src/layout` (`Source::Outside`), `crates/blaze-unit-graph` (`DepSource::OutsideAnchor`, `UnitError::PathOutsideAnchor`, `SourceError::PathNotLaidOut`)
- **Kind**: `tooling` + `diagnostic`
- **Friction / Bug**: `blaze check` in `crates/blaze-shell` (its own `[workspace]`, every repo crate by `path = "../x"`) failed with 23 `PathOutsideWorkspace` errors ("the lock does not say where"), naming no manifest line. Cargo finds a path package by the `path` of the dependency line naming it, from that manifest's folder, members first and then through each path package's own manifest; blaze's layout already does exactly that (`Units::path_packages`, anchor-relative like members, through each package's own workspace for inheritance), but only beneath its anchor, and the anchor is the workspace root's folder, since bstd gives no `Dir` above the start folder. So `../bgit` was `Source::Outside`, read by nothing, and the store was asked for a path entry it can never answer. Now a reached one is `UnitError::PathOutsideAnchor` naming the package, the key and the path as written (an unreached `cfg(windows)` one refuses nothing), and a path entry asked of the store is `PathNotLaidOut`.
- **Request**: Split the anchor from the workspace root in blaze-cli: the checkout `Dir` (what every row, key and file of the names world is relative to) is a folder holding the workspace root AND every path package it reaches, and the workspace is `Layout::new(<root beneath it>)` with the lock, `.cargo/config*` and the root's listing read at that root. The anchor should be canonical, not wherever the command was started, so `crates/bgit/src/lib.rs` has one key whichever workspace reaches it: e.g. the nearest folder above holding `.git`, chosen once from stated facts and reported. That folder is above the start folder when the command starts in `crates/blaze-shell`, so either the start grant covers that folder (a stated grant, not an ambient one), or the command refuses by name with how to start (as `PickError::RootAboveStart` does for a root above). Then `bgit`, `blaze-base64`, ... are `Units::path_packages` with no other change (blaze-manifest test `path_packages_of_a_nested_workspace_found_through_manifests`). Also: a `[patch.*]` `path` that leaves the anchor is skipped quietly by the layout (`if let Some(joined) = join(..)`): make it the same named refusal.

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
