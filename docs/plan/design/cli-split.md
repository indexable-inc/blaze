---
status: plan
summary: "The blaze-cli split: its module dependency picture (one 88-module knot, 15 leaves), the target crates each group joins or becomes, the seams (a typed error per crate, a request value and a per-driver context for the 12-argument signature), the waves with disjoint files, what stays in blaze-cli, and the risks."
date: 2026-11-27
phase: partial
built: [crates/blaze-cli, crates/blaze-run, crates/blaze-screen, crates/blaze-export, crates/blaze-engine/src/kinds.rs, crates/blaze-tool-inspect/src/inspect_command.rs, crates/blaze-lazy-demand/src/lib.rs]
unbuilt: [crates/blaze-peer, crates/blaze-home, crates/blaze-sweep, crates/blaze-wasm64-make, crates/blaze-kinds, crates/blaze-run-parent, crates/blaze-test-drive, crates/blaze-export-drive, crates/blaze-request, crates/blaze-native-c, crates/blaze-rungs, crates/blaze-rungs/rungs]
switches: [crates/blaze-cli/src/engine_check.rs -> crates/blaze-engine/src/kinds.rs]
---
# The blaze-cli split: targets, seams, waves

The [Git-style command audit](../../git-subcommand-graph.md) tracks the extracted binaries, their build commands and the current compiler dependency graph. The module counts below describe the original plan.

Marks: **[V]** I read or counted it in the tree (branch dedup-1127, 2026-11-27); **[I]** inferred. Line counts are production lines from my own test-stripping heuristic (134.7k production, 29.9k inline tests, 40.5k test modules, 205k total; the audit says 127k).

## Today

The fixtures still live in `crates/blaze-cli/tests/ladder`. The `blaze-rungs` crate described in the November inventory is absent from the current tree.

- **Built:** existing destination crates `crates/blaze-run`, `crates/blaze-screen`, `crates/blaze-export`, and `crates/blaze-engine/src/kinds.rs` exist alongside `crates/blaze-cli`.
- **Built:** Since the November inventory, the inspect command moved to `crates/blaze-tool-inspect/src/inspect_command.rs`. The CLI now uses `LazyModuleGraph` and `LiveStreamingSession` from `crates/blaze-lazy-demand/src/lib.rs` for demand analysis and streaming.
- **Not built:** the ten new target crates (`crates/blaze-peer`, `crates/blaze-home`, `crates/blaze-sweep`, `crates/blaze-wasm64-make`, `crates/blaze-kinds`, `crates/blaze-run-parent`, `crates/blaze-test-drive`, `crates/blaze-export-drive`, `crates/blaze-request`, `crates/blaze-native-c`) and moving the ladder fixtures into `crates/blaze-rungs/rungs`; the D157 switch off `crates/blaze-cli/src/engine_check.rs` remains open in `tools/switches.txt`.

## 0. Four findings that shape everything

1. **One knot. [V]** Of the 110 production modules, 88 (116.7k lines) form one strongly connected group. `engine_export` and `engine_start` form a second (6.6k). Only 15 modules (5.7k lines) import no sibling.
2. **No gate-clean pure move exists today. [V]** `scripts/src/bin/ambient.rs` holds a crate with no row to 0 in every column and refuses a site "moved in from another crate". The blaze-cli row in `sans-io.txt` is std 806, implicit 290, io 124. `stops.txt` (1308) and `std-alloc.txt` (686) state the same new-crate-at-0 rule in their headers. So a file either reaches zero before it moves, or the ratchet scripts learn a transfer.
3. **D157 is open inside blaze-cli. [V]** `blaze_engine::kinds::TaskKind` exists (`kinds.rs:553`), but only `engine_ready_check.rs`, `engine_ready_edit.rs` and `fetch.rs` name it. The seven-way `fn checking` still lives at `engine_check.rs:3428`. D157 names what it deletes: `checking`, `HeadsOnce`, member rows, listing records, the journal checkpoint, `work::Record`, the page form of the answer. The `blaze-engine/src/pages.rs` switch to `blaze-answer` remains in `tools/switches.txt`. The drive’s legacy answers module has been deleted. `blaze-scope/src/resolve.rs -> cells` (D158) covers `names.rs` and every `CrateScope` user (`engine_bodies` 43, `engine_check` 33, `engine_heads` 30). About 54k lines are the old side of a switch: no crate is planned around them.
4. **Callers are spread across the knot. [V]** `CliError` has 1,562 uses in 89 files, and 4,327 items are `pub(crate)`. Every moved module's callers sit in files another lane owns, so path rewrites must be serialised (section 4).

## 1. Dependency picture

Method: every `crate::m` and top-level `super::m` path in production code, comments and `#[cfg(test)] mod` blocks stripped, then Tarjan. `main.rs` names siblings without `crate::`, so its edges come from its match arms.

**Leaves (no sibling import) [V]:**

| module | lines | used by |
|---|---|---|
| `peer` | 1790 | `store` |
| `engine_times` | 1180 | 9 engine files |
| `launcher_stub` | 624 | `engine_export`, `jit_exec`, `test_bins` |
| `run_line` | 612 | `engine_check`, `engine_export`, `engine_start` |
| `roster` | 429 | `journal_helper` |
| `test_args` | 255 | `engine_start` |
| `toolchain` | 132 | `body_types`, `graph`, `layout`, `names`, `scripts` |
| `proc_env` 121, `proc_callers` 116 | 237 | `proc_runner`, `names` |
| `graph_payload` | 115 | 8 files |
| `seal` | 106 | `engine_answer` |
| `item_name` 80, `host_grants` 66, `checkout` 43, `producers` 25 | 214 | few |

**Tops (nothing imports them) [V]:** `main`, `check_command` 82, `ci_command` 1145, `inspect_command` 515, `engine_dry` 593, `jit_exec` 119, `journal_helper` 598, `test_suite_cache` 1686. The last is `test_drive::suite_cache` (`test_drive.rs:95`), so it is used through that path.

**Layers and the upward edges that tie them [V].** I assigned layers by hand; the edges are counted.

| layer | lines | upward edges to cut (count: symbols) |
|---|---|---|
| base: `work`, `body_types`, `signature`, `item_name` | 2.8k | 50 in all. `work`->`sweep` 9, `work`->`data_include` 4, `body_types`->`fetch` 6 (`FetchEnv`, `SOURCES`, `key_hex`), `work`->`graph_payload` 5, `body_types`->`names` 4, `work`->`engine_heads` 1 (`outline_head_source`) |
| store: `store*`, `gc`, `clean`, `layout`, `home`, `code_store`, `pgo_store`, `seal`, `producers` | 7.5k | 21. `clean`->`checkout` 5, `store`->`graph::TRIPLE` 2, `store`->`engine_check::EngineCheckError` 1, `store`->`phases::Phases` 1, `store`->`start_list` 1, `clean`->`engine_answer::unroot_checkout` 1, `gc`->`fetch::key_hex` 1, `layout`->folder constants in `sweep`, `toolchain`, `fetch`, `sdk`, `run_parent`, `test_drive` (6) |
| sweep: `sweep`, `journal_*`, `roster`, `data_include` | 4.4k | 48. `sweep`->`engine_script_reads` 34 (`NONE` x18, `ReadKind` x7, `CheckoutSweep` x4, `settled_path_stamp`, `settled_meta_stamp`, `DENIED`), `sweep`->`graph::TRIPLE` 4, `sweep`->`engine_answer::Workspace` 3, `sweep`->`macro_files` 2, `journal_sweep`->`print::ensure_checkout_ignore` 1 |
| units: `fetch`, `graph`, `units`, `toolchain`, `sdk`, `graph_payload`, `run_package`, `checkout` | 4.4k | 14. `units`->`macro_files` 6, `units`->`unused_deps` 3, `graph`->`wasm64_compile::WASM64_TARGET` 2, `fetch`->`engine_script_reads::Served` 1 |
| procs: `macros`, `scripts`, `script_modules`, `wasm64_compile`, `native_runner_c`, `proc_*`, `macro_files` | 6.6k | 46. `scripts`->`engine_script_reads` 23, `proc_runner`->`job_texts::Packs` 10, `scripts` and `proc_runner`->`names` 8, `wasm64_compile`->`run_parent::command_make_watch` 2, `native_runner_c`->`engine_native::ScriptIn` 1 |
| engine: `engine_*` stages, `names`, `front_load`, `run_names`, `job_texts`, `lints`, `unused_deps` | 53.8k | 63. `engine_lines`->`fix` 27 (`Id`, `Listed`, `FULL`, `SHORT`, `ALPHABET`), `engine_check`->`engine_run_answer` 7, `engine_check`->`print::ensure_checkout_ignore` 3, `engine_check`->`engine_native::NativeAsk` 3 |
| run: `run_*`, `start_list`, `own_process`, `program`, `engine_start`, `engine_export`, `engine_native`, `engine_body_record`, `run_ids` | 16.1k | 55. `run_parent`->`test_cache` 13 (`VerifiedCache`, `VerifiedClosedContents`), `run_parent`->`test_drive::suite_cache` 7, `engine_export`->`suite_cache` 8, `engine_start`->`test_*` 15 |
| test: `test_*` | 7.8k | none upward |
| cli: `main`, `*_command`, `print`, `fix`, `phases`, `engine_dry`, `jit_exec`, `engine_why` | 5.2k | n/a |

Outside the engine layer, about 230 references to a few dozen symbols hold the layers in the knot; each is a symbol in the wrong home (rule 30). Inside the engine layer the knot is real: `engine_check` imports 60 siblings.

Items at the crate root that moved code reaches [V]: `CliError` (63 modules), `Flags`, `flags_in`, `parse_flags_in` (from `engine_check`, `engine_start`, `engine_export`, `engine_dry`, `store`), `ManifestRefused`, `UNCHECKED_ITEMS`, `Fixed`, `check_coverage`, `every_rule`.

## 2. Target crates

Names checked against `ls crates`. Taken and not reusable: `blaze-check` (model checker), `blaze-build`, `blaze-units` (quantities), `blaze-drive`, `blaze-world`, `blaze-ask`. Driver capabilities are from each file's `bstd::` uses [V] unless marked.

| # | crate | files moving (lines) | kind | capabilities | depends on | used by |
|---|---|---|---|---|---|---|
| T1 | `crates/blaze-rungs` (exists; its description already says it reads the rungs "from crates/blaze-cli/tests/ladder") | `tests/ladder/**`: 852 files, 55.1k lines of data | data | none | none | ladder, build, emit, typeck, lower, bstd example, cli tests |
| T2 | `crates/blaze-run` (exists, `#![blaze::sans_io]`, row near 0) | `test_loop` 1672 (already an Event/Effect machine), `test_args` 255, plus a new `ServeLoop<H>` lifted from `run_loop.rs` and `test_drive.rs` | core | none | adds `blaze-scope` for one `tests_record` use, or takes it as a value [I] | T10, T11 |
| T3 | `crates/blaze-screen` (exists, core) | the line cores of `run_line` 612 and `engine_status` 1149 as one status machine | core | none | `blaze-report` | cli printing |
| T4 | `crates/blaze-export` (exists, core) | the stub-slot codec in `launcher_stub` (`find_stub_slot`, `patch_stub_slot`, `read_patched_slot`, the hex helpers); `read_file_bytes` stays in a driver | core | none | no new dependency | T12, T11 |
| T5 | `crates/blaze-peer` (new; `crates/blaze-remote` is the signed R2 origin, not a LAN server) | `peer.rs` 1790 | wire core plus a driver module | net, fs, env, clock, rng, out | `blaze-fetch`, `blaze-cas`, `blaze-keyed`, `blaze-core`, bstd | T6, cli |
| T6 | `crates/blaze-home` (new; `crates/blaze-cas` is the format, this is the place and its upkeep; D159's "one Store" will shrink `store.rs`) | `layout` 285, `home` 182, `store.rs` 2417, `store/*` (3.9k production), `gc` 2072, `clean` 662, `code_store` 334, `pgo_store` 167, `checkout` 94, `roster` 428 | driver; `store/record_codec`, `forms`, `roots` as core modules | fs, env (`HOME`), host (boot, spawn for `BgGc`), clock, rng (nonce), net (http origin), err | `blaze-cas`, `blaze-keyed`, `blaze-remote`, `blaze-h1`, T5 | everything above |
| T7 | `crates/blaze-sweep` (new) | `sweep` 2203, `seal` 177, `journal_sweep` 1669, `journal_ask` 883, `journal_helper` 597, `data_include` 231, plus the read vocabulary out of `engine_script_reads`. Not `journal_checkpoint` (D157 deletes it) | core (leaf table, `judge`) plus a driver (`take`, the helper socket) | fs (`Dir::hold_changes`), clock, host (`current_exe` at `sweep.rs:53`), rng, out | `blaze-watch`, `blaze-build-script`, `blaze-proc-macro`, T6 | T8, T9, cli |
| T8 | `crates/blaze-wasm64-make` (new) | `wasm64_compile` 4027, `script_modules` 337, `macros` 319, `macro_files` 548 | driver; the stage plan as a core | fs, env, process, clock | `blaze-ladder`, `blaze-world`, `blaze-proc-macro`, `blaze-export`, T6 | T9, T10 |
| T9 | `crates/blaze-kinds` (new; `crates/blaze-engine` holds the driver and `TaskKind`, and D157 says each stage "becomes a kind") | written new, kind by kind, in D157's order: Outline, Script, Lint, Body, Head, CrateNames, UnitGraph, Manifest. Surviving logic is lifted by each kind's writer; `engine_times` 1180 moves as it is | core over one recording host; the host's driver is T13 | none (host: fs, clock) | `blaze-engine`, `blaze-answer`, `blaze-ladder`, `blaze-scope`, `blaze-lint`, T7, T8 | T13, T10 |
| T10 | `crates/blaze-run-parent` (new; D159 keeps one parent, and `crates/blaze-run`'s `Parent` is the core) | `run_parent` 2949, `run_loop` 866, `run_bytes` 352, `run_fault` 336, `own_process` 727, `program` 211, `start_list` 1108, `run_ids` 3870, `engine_body_record` 989, `host_grants` 92, plus `VerifiedCache`, `VerifiedClosedContents`, `classify_outside_symbol`, `closed_crates_digest_of_list` out of `test_cache` and all of `test_suite_cache` 1800 | driver | process (spawn, kill, wait), fs, clock, env, rng | `blaze-run`, `blaze-launch`, `blaze-ladder`, T6 | T11, T12, cli |
| T11 | `crates/blaze-test-drive` (new) | `test_drive` 6332, `test_bins` 2640, `test_cache` 3085 (remainder), `test_run` 1011 | driver | process, fs, clock, env, out | T2, T10, T6 | cli |
| T12 | `crates/blaze-export-drive` (new) | `engine_export` 6279, `jit_exec` 118, the rest of `launcher_stub` | driver | fs (write executable), env, clock | `blaze-export`, T10, T6, T13 | cli |
| T13 | `crates/blaze-request` (new; D170's "command machine": flags as a `Request` value stepping sweep, engine, print) | the survivors of `engine_check` `serve` and `Edge`, `engine_pool`, `engine_store`, `engine_start` 2075, `fetch` 1622, `units`, `graph`, `sdk`, `toolchain`, `run_package` | machine core plus a pool and fs driver | fs, env, net (fetch), host, clock, rng | T6 to T9, `blaze-engine`, `blaze-fetch`, `blaze-manifest` | cli, T10 to T12 |
| T14 | new native C driver crate | `native_runner_c` 1509, `native_c_tasks*`, `native_image` 133, `engine_native` 1796 | driver | process, fs, env | `blaze-build-script`, T6 | T10, T13 |

Notes on the table:
- **T2:** `blaze-run` depends on blaze-blake3, -format, -hash, -launch, -own, -sim only [V], so `run_bytes` and `run_fault` (which use `blaze_ladder`) cannot join it.
- **Not placed:** `scripts.rs`, `proc_runner`, `proc_env`, `proc_callers`, `engine_scripts`, `engine_script_reads`. They are the Script kind (second in D157's order) and go to T9 when its writer lands. `proc_runner` also sits above `blaze-proc-macro`, whose `server.rs` is the old side of the D175 switch [I: blocked until that closes].

## 3. Seams

**The error.** `CliError` (`main.rs:178`) already is a sum of per-module errors: `Store(StoreFailure)`, `Gc(GcError)`, `Clean(CleanError)`, `EngineCheck(..)`, `OwnProcess(..)`, `RunNames(..)`, `Lints(..)`. Each target gets one typed enum (C4) carrying what its files now return as bare `CliError::Fs`, `Path`, `Out` or `Text`, tagged with what it was doing. blaze-cli keeps `CliError`, its `From<TargetError>` impls, its wording and its two size asserts (`main.rs:288-289`). Uses to port, by file: `engine_export` 180, `engine_check` 146, `store` 82, `engine_answer` 63, `engine_lines` 62, `engine_start` 56, `sweep` 55, `run_package` 43, `fetch` 39, `gc` 28, `clean` 18, `peer` 12 [V].

**The 12-argument signature.** `(cx, args, fs, env, net, host, clock, rng, out, err, phases, heap)` is repeated at `check_command::run`, `ci_command::run`, `engine_check::{run, why, warm_toolchain, serve}`, `engine_start::command`, `engine_export::command`, `jit_exec::command`, `engine_dry::run`, `gc::run`, `store::open_for_command` and `store::publish_command::run` [V]. It becomes three parameters:
- `cx: &Cx`.
- A parsed request value. The moved code never sees `Args`: `Flags`, `flags_in` and `parse_flags_in` stay in blaze-cli, which builds `CheckRequest`, `RunRequest`, `GcOpts`, `CleanOpts`, `PeerOpts` (rule 83).
- One per-driver context struct naming only that crate's capabilities, built once in `main` (C3). Examples: `blaze_home::HomeIo { fs, host, rng, clock, err, heap }`, `blaze_peer::PeerIo { fs, env, net, clock, rng, out }`. `engine_check.rs:665` already has `struct Edge<'f>`, the seed of T13's.

`Phases` moves to `blaze-meter` (already a dependency) so `store` and the engine stop importing a cli module [I]. A core takes none of this: values in, effects out (C5).

| target | blaze-cli calls after the move (names as in the code) | must change first |
|---|---|---|
| T5 | `peer::run`, `probe_lan_segz`, `SegzPeerConn`, `DiscoveredSegzPeer`, `PeerError`, `SegzFetchError` | 12 `CliError`; its inline tests import `fetch`, `work`, `sdk`, `engine_script_reads` and need their own fixtures |
| T6 | `store::open_for_command -> Opened`, `Store`, `StoreFailure`, `RemoteError`, `Home::of`, `plain_place::STORE_DIR`, `gc::{run, run_with, BgGc, GcError}`, `clean::{run, CleanError}`, `store::publish_command::run`, `layout::{CHECKOUT, STORE, of}`, `checkout::{Checkout, checkout}`, `roster::{write_own, live}`, `load_pgo`, `record_jit_pgo` | the 21 upward edges: folder constants into `layout`; `ensure_checkout_ignore` and `unroot_checkout` into T6; `key_hex` and `TRIPLE` to their real homes; the `EngineCheckError::Grow` use at `store.rs:1472` becomes a `StoreFailure` variant; features `fetch` and `publish` forwarded (`store.rs` has 15 `cfg(feature)` lines) |
| T7 | `sweep::{Rows, Found, Stamps, FILE_DOMAIN, ABSENT, BOTH, mod_rs_of, real_path, wanted}`, `journal_sweep::{ChangedSince, judge, take}`, `journal_ask::HelperStart`, `journal_helper::run`, `seal::{seal, open, Torn}`, `data_include::{is_data, data_includes, data_out, absent_out}` | `ReadKind`, `NONE`, `DENIED`, `CheckoutSweep`, `Served`, `StatusCounts`, `settled_*_stamp` move in from `engine_script_reads`; `Workspace` out of `engine_answer`; the thread_local `TEST_FACT_INPUTS` (`sweep.rs:302`) becomes a `Planted` parameter; `current_exe` becomes a host value |
| T8 | `macros::{run, list, MacroCrates, MacrosError}`, `script_modules::run`, `macro_files::{read_row, present_macro_files, closure_digest, MacroFilesError}`, `WASM64_TARGET`, `SelfCompileError` | `static STAGE_SEQ` and `SYSROOT_INIT_LOCK: std::sync::Mutex` (`wasm64_compile.rs:75, :107`) become fields of a value the request owns; 35 direct `std` IO lines; `command_make_watch` is taken as a parameter, not imported from `run_parent` |
| T10 | `own_process::run_own`, `OwnError`, `run_parent::{Lazy, CommandFront, ParentError, CodeRefusal}`, `run_loop::{run_program, drive, Launch, Bounds}`, `start_list::*`, `BodyIds`, `IdsLine`, `host_grant` | the verified-closure types come down from `test_cache`; `run_ids`->`engine_check` (5) and `engine_plan_cfg` (5) cut through T9's interface |
| T11 | `test_drive::{prepare_suites, package_run, list, Suite, SuiteSpec, PreparedSuites, OneEach}`, `test_run::Runner`, `BinSuite` | the wait loop at `test_drive.rs:680` replaced by T2's `ServeLoop` |
| T13 | `engine_check::{run, why, warm_toolchain, check_for_start, Checked, Standing}`, `engine_start::command`, `EngineCheckError`, `StartError` | waits for D157 |

## 4. Order and waves

A lane edits only its listed files plus its new crate's directory. A lane never edits `main.rs`, `crates/blaze-cli/Cargo.toml`, the root `Cargo.toml` (it has one `[workspace.dependencies]` line per crate; `members` is `crates/*`) [V], `tools/ratchets/*`, `scripts/layouts.txt`, or any caller of what it moves.

Each lane reports three lists: modules removed, dependency lines, and `old path -> new path` per public item. Between waves, with no lane in flight, the coordinator makes one commit:
- the `mod` lines out of `main.rs`;
- the dependency lines into both manifests;
- one astlog rule per moved module rewriting `crate::m::` to `blaze_x::m::` across the tree (rule 72), with no alias left behind (rule 24);
- the ratchet rows, the `reached.txt` row, and the 42 `scripts/layouts.txt` rows keyed by crates/blaze-cli/src/<file> [V];
- then one build and admission.

**Wave 0: can start now; touches no file under `crates/blaze-cli/src`.**

| lane | work | files |
|---|---|---|
| 0a | ratchet transfer: a `move` input to the ambient, stops and std-alloc scripts where the source crate's row falls by at least what the target's rises, in one change | `scripts/src/bin/ambient.rs`, `stops.rs`, and the std-alloc script |
| 0b | `ServeLoop<H>` in `blaze-run`, proven in `blaze-sim` (states Serving, Closed, Ended) | new files in `crates/blaze-run/src` |
| 0c | the status-line machine in `blaze-screen` | new file in `crates/blaze-screen/src` |
| 0d | interfaces first (rule 79): empty roots, typed errors, `Io` and `Opts` structs for T5, T6, T7, T10 | new crate directories only; the coordinator adds their workspace lines once |
| 0e | a `switches.txt` row for the in-crate D157 switch, so the gate holds it (added 2026-11-27: `crates/blaze-cli/src/engine_check.rs` to `crates/blaze-engine/src/kinds.rs`) | `tools/switches.txt` (coordinator) |

**Wave 1: when the three holding lanes finish.** Leaves and near-leaves. Each lane first brings its files to zero ratchet counts and its own error, then moves them, so each new crate starts in `sans-io-done.txt`.

| lane | removes from `crates/blaze-cli/src` | edits there |
|---|---|---|
| 1a (T5) | `peer.rs` | none |
| 1b (T1) | none; moves `tests/ladder/` to `crates/blaze-rungs/rungs/` | `tests/world_run.rs`, `program.rs` (doc path), and the path strings outside the crate (139 in blaze-ladder, then blaze-build, -emit, -typeck, -lower, bstd's `hosted_hello.rs`, six files under `crates/blaze-cli/tests/`) |
| 1c (T7 part) | `seal.rs`, `data_include.rs`, `roster.rs`, `roster/` | `engine_script_reads.rs` (vocabulary lifted out), `sweep.rs` (its imports) |
| 1d (T6 part) | `layout.rs`, `checkout.rs`, `home.rs`, `code_store.rs`, `pgo_store.rs` | `sdk.rs`, `fetch.rs`, `toolchain.rs`, `run_parent.rs` (one folder constant each, moved to `layout`); `test_drive.rs`'s `TEMPS` waits for its lane or is reported to the coordinator |
| 1e (T2) | `test_loop.rs`, `test_args.rs` | none (inside the `test_*` hold; runs after that lane) |
| 1f (T4) | none | `launcher_stub.rs` (codec out) |
| 1g | none | `main.rs` only: `Flags` and parsing into `flags.rs`, `CliError` into `error.rs`, the request structs. This is the one lane allowed in `main.rs`; the coordinator's edit follows it |

**Wave 2: needs Wave 1's crates.**

| lane | removes | edits |
|---|---|---|
| 2a (T6 rest) | `store.rs`, `store/`, `gc.rs`, `clean.rs` and their `*_tests.rs` | `print.rs` (`ensure_checkout_ignore` out), `engine_answer.rs` (`unroot_checkout` out) |
| 2b (T7 rest) | `sweep.rs`, `journal_sweep.rs`, `journal_ask.rs`, `journal_helper.rs` | `graph.rs` (`TRIPLE`) |
| 2c (T8) | `wasm64_compile.rs`, `script_modules.rs`, `macros.rs`, `macro_files.rs`, `macro_files/` | `units.rs` |
| 2d (T10 interface) | `run_bytes.rs`, `run_fault.rs`, `run_loop.rs`, `host_grants.rs`, `start_list.rs` | `test_cache.rs` (closure types out), `run_parent.rs` |

2a and 2b both need the folder constants from 1d and conflict on nothing else.

**Wave 3: blocked.**

| piece | waits for |
|---|---|
| T9 kinds, T13 request | D157: each kind's writer lifts its stage into `blaze-kinds` and deletes the cli file. Moving `engine_bodies`, `engine_heads`, `engine_check` as they are would move 40 to 50% doomed code (D157's own estimate) |
| `engine_answer*`, `engine_lines` | the two `blaze-answer` rows in `switches.txt` |
| `names.rs`, `front_load`, `run_names`, `engine_names`, `engine_scope_reads` | D158 (`resolve.rs -> cells`) |
| `work.rs`, `engine_store`, `engine_records` | D159 and D160 (one store handle; `work::Record` deleted) |
| T10 rest (`run_parent`, `own_process`, `program`, `run_ids`), T11, T12 | D159 "one run parent" (`blaze-run`'s `Parent` is unused today), then T13's `Standing` |
| T14 | the lanes holding `native_runner_c.rs` and `engine_native.rs` |
| `proc_runner`, `scripts`, `engine_scripts` | D175 (`blaze-macro-run`) and the Script kind |

## 5. What stays, and blaze-cli at the end

| file | about | role |
|---|---|---|
| `main.rs` | 350 | `#[bstd::main]` grants, the contexts built once, dispatch over `blaze_cli_spec::blaze_app::BLAZE_APP`, help, version, `explain` |
| `flags.rs` | 350 | `Flags`, `parse_flags_in`, `choice`; flags to request values |
| `error.rs` | 450 | `CliError`, the `From` impls, wording, statuses (`INCOMPLETE`, `UNCHECKED_ITEMS`) |
| `check_command.rs`, `ci_command.rs`, `inspect_command.rs` (since moved to `blaze-tool-inspect`) | 1750 | commands as request builders |
| `print.rs`, `fix.rs`, `not_checked/`, `engine_why.rs` | 2600 | findings drawn, `--fix`, `why` |
| `phases.rs` (profile writer), status-line driver | 600 | the two threads become one driver over T3's machine |
| `bin/blaze-fact-shim.rs`, `build.rs` | as now | |

That is about 6k production lines, plus `tests/*.rs` (9.2k; 30 files run the binary through `CARGO_BIN_EXE` and name no module [V]). `fix::Id` and its alphabet are finding identity that `engine_lines` uses 27 times, so they move down to `blaze-report` [I].

## 6. Risks

| risk | evidence | handling |
|---|---|---|
| ratchets refuse moved sites | [V] `ambient.rs:1183-1204` | lane 0a, or zero before the move |
| test-only items stop being visible across crates | [V] 77 `#[cfg(test)]` `pub`/`pub(crate)` items; thread_local plants read across modules: `ROOT_PLANT` and `BASE_PLANT` (`engine_answer.rs:275, :635`), `PLAN_PLANT` (`engine_units.rs:208`), `NETWORK` (`fetch.rs:1108`), `RUNNER` (`engine_scripts.rs:624`) | each becomes a `P: Planted` parameter (C6) before its file moves; a dependency is never compiled with `cfg(test)` |
| statics with state | [V] `WATCHED`, `WATCHED_TESTS` (`names/sections.rs:266, :279`), `CHECKED` (`engine_names.rs:3298`), `STAGE_SEQ`, `SYSROOT_INIT_LOCK` | fields of the request; they sit in blocked files except the T8 pair |
| `include_str!` depth | [V] `main.rs:775, :820` (`../../../tools/pins/toolchain`) stay in place, though `blaze-pins` is the home; `src/tests/world_comptime.rs:20-24` breaks if it moves | use `blaze-pins`; keep that test at the same depth |
| `CARGO_MANIFEST_DIR` and `env!` | [V] 107 uses in 45 files under `src` and `tests` | each resolves to the new crate after a move; lanes list theirs |
| fixtures read by path | [V] 139 references in blaze-ladder; relative forms `../../../../blaze-cli/tests/ladder` (74), `../../` (33), `../../../` (9); also blaze-rungs, -build, -emit, -typeck, -lower, bstd; the root `Cargo.toml:616` comment; `tests/ladder/README.md`, which four crate descriptions cite | home is `crates/blaze-rungs/rungs/`; `blaze-rungs` is the only crate that reads by path, the rest take its constants (rule 30); the README moves too |
| tests that name moved paths | [V] `blaze-build-script/src/served_ban_tests.rs:72` reads `blaze-cli/src/macro_files.rs`; `blaze-lint/src/tests.rs:2135` (`is_hermetic_path("crates/blaze-cli/src/test_drive.rs")`); `scripts/layouts.txt` 42 rows; the since-deleted agents/kb had 122 references (`kb.rs` reports `STALE: missing`) | 2c and T11 own those edits; the coordinator rewrites the layout and kb paths |
| producer ids (D105) | [V] `build.rs` digests `Row::CodeBuilder`'s closure "excluding blaze-export and CLI glue"; blaze-cli declares no producer, so engine code that makes records is in no row today | each new crate that makes records declares `[package.metadata.blaze] producer`. This changes keys once and is correct by rule 21 [I]; decide per crate and say so in the PR |
| root attributes are lost | [V] `#![forbid(unsafe_code)]` and `#![feature(macro_attr, allocator_api, alloc_error_hook)]` at `main.rs:20-21` | each new root repeats `forbid(unsafe_code)` and says `#![blaze::sans_io]` or `#![blaze::driver]` (C7) |
| features | [V] `fetch`, `sandbox`, `publish`; `cfg(feature)` in `store.rs` 15, `fetch.rs` 9, `store/published.rs` 6, `proc_runner.rs` 5 | forwarded one to one; without `fetch` the binary must still open no socket |
| link and start | [V] `build.rs` passes `-dead_strip_dylibs`; `tests/links.rs` holds the library list | unchanged while the binary target stays in blaze-cli |
| speed | [I] 4,327 `pub(crate)` items become `pub` across crate lines; hot generic paths in `engine_bodies` may inline differently | spans before and after on tempo for each wave (rule 16) |
| in-process tests of the old path | [V] 40.5k lines in `src/tests/`, most named `engine_*_tests` | they stay until the D157 writers delete them with `checking` |
