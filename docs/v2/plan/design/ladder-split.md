---
status: plan
summary: "How crates/blaze-ladder (166k lines, one 127-module strongly connected group) is split: its module dependency picture, the target crates (blaze-symbols, blaze-poly-canon, blaze-body-checker, blaze-code-builder new; blaze-facts, blaze-borrow, blaze-export, blaze-lir, blaze-native, blaze-rungs joined), each seam, the waves with disjoint files, the fixture move to blaze-rungs, what the open switches delete, and when the crate disappears."
date: 2026-11-27
phase: partial
built: [crates/blaze-ladder, crates/blaze-rungs, crates/blaze-borrow, crates/blaze-facts, crates/blaze-export, crates/blaze-lir, crates/blaze-native]
unbuilt: [crates/blaze-symbols, crates/blaze-poly-canon, crates/blaze-body-checker, crates/blaze-code-builder, crates/blaze-facts/src/front_end.rs, crates/blaze-rungs/rungs]
switches: [crates/blaze-ladder/src/front2/program/tabled.rs -> crates/blaze-ladder/src/front2/program/lazy, crates/blaze-ladder/src/place.rs -> crates/blaze-run]
---
# The blaze-ladder split

Read-only analysis; V = verified by reading or counting, I = inferred.

Paths are relative to the repository root (counted on branch dedup-1127, 2026-11-27); `$L` = `crates/blaze-ladder/src`.

**Headline.** 127 of the 165 modules (135,750 of 166,624 lines) form one strongly connected group, so almost nothing is a free file move. The one cheap, decisive cut is checker (`front2/`) versus builder (`run/` and the code records), which the manifest's own producer rows already name. The upward edges across it are few and listed in section 1.3.

## Today

- **Built:** the existing join-target crates (`crates/blaze-rungs`, `crates/blaze-borrow`, `crates/blaze-facts`, `crates/blaze-export`, `crates/blaze-lir`, `crates/blaze-native`) live alongside `crates/blaze-ladder`.
- **Not built:** extracting the four new target crates (`crates/blaze-symbols`, `crates/blaze-poly-canon`, `crates/blaze-body-checker`, `crates/blaze-code-builder`), adding `crates/blaze-facts/src/front_end.rs`, moving ladder fixtures to `crates/blaze-rungs/rungs`, and closing the two open `tools/switches.txt` deletions (`tabled.rs` and `place.rs`).

## 1. Dependency picture

Method (V): every `crate::`, `super::` and `self::` path in `$L` resolved to a module, `#[path]` remaps honoured, test code separated (`*_tests.rs` and each file's first `#[cfg(test)] mod`), Tarjan over production edges. Nodes are top-level modules, each `front2::<child>` and each `run::<child>`.

### 1.1 Strongly connected groups (V)
| group | nodes | lines | members |
|---|---|---|---|
| S1 | 127 | 135,750 | all of `front2` except the files in 1.2, plus `run`, `run::{make_one,special,lay_states}`, `seam`, `front`, `refusal`, `resolve`, `code_records` (with `code_reads.rs`, `static_entry.rs`), `body_ids`, `scope`, `crates`, `library_set`, `program_texts`, `panic_strategy`, `personality`, `place`, `tls_index`, `clone_shim`, `fn_shim`, `fn_item_resolve`, `callee_shown` |
| S2 | 2 | 1,199 | `stub` and `trap` |

### 1.2 Outside S1 (V)
- **No sibling imports:** `symbols` 887 (used by 12), `argv` 206, `class_chain` 79, `emit_class` 67, `front2/rows` 487, `head_text` 133, `coroutine_needs` 458, `block_crates` 142, `adt_variance` 363, `foreign_closures` 230, `on_unimplemented` 454, `const_param_ty` 190, `direct_comptime` 260.
- **One sibling import:** `front2/poly_canon` 5,797 (imports `symbols`; `make_one.rs:3484` implements its `AnalysisFacts`), `declared_names` 130 (imports `symbols`), `adt_outlives` 197 (imports `adt_variance`).
- **Sinks nobody imports:** `run/export_lto.rs` 2,131 and `run/export_lto_all.rs` 3,515 (really `run::make_one::export_lto` and its `all_crates`, by `#[path]` at `make_one.rs:66` and `export_lto.rs:34`), `run/wasm64.rs` 2,003, `natives` 955 and `native_links` 455 (their only S1 import is `front2::links`), `front2/inspect` 2,643 and `inspect_view` 1,935, `census_why` 867, `borrows_print` 69, `gat_bounds`, `std_is_bstd`, `world_path_miss`, `surface_names`.
- `front2/borrows_ties.rs` and `borrow_fields.rs` are submodules of `borrows.rs` (`#[path]` at `borrows.rs:73-80`), not siblings.

### 1.3 Layer matrix: production references, rows import columns (V counts; the grouping is mine)
| from \ to | vocab | names | heads | body | borrow | tables | program | builder | prod / test lines |
|---|---|---|---|---|---|---|---|---|---|
| vocab (`front`, `refusal`, `symbols`, `rows`, `spell`) | – | 3 | 4 | 0 | 0 | 0 | 0 | 3 | 2,070 / 529 |
| names (`source`, `keys`, `index`, `buckets`, `world_*`, `scope_table`, `resolve`) | 15 | – | 183 | 20 | 0 | 16 | 0 | 25 | 17,532 / 717 |
| heads (`types`, `heads`, `head_record`, `consts*`, `preds`, `lifetimes`, others) | 43 | 491 | – | 107 | 9 | 26 | 24 | 16 | 39,824 / 3,810 |
| body (`body`, `check`, `inline_for`, `project`, `stalled_goals`, `inspect`) | 20 | 250 | 215 | – | 10 | 21 | 9 | 2 | 18,359 / 2,851 |
| borrow (`borrows*`, `borrow_*`, `adt_*`) | 1 | 44 | 39 | 35 | – | 6 | 0 | 0 | 11,100 / 3,382 |
| tables (`front2/tables/**`) | 3 | 85 | 82 | 24 | 4 | – | 0 | 13 | 8,470 / 5,926 |
| program (`program/**`, `reach/**`) | 22 | 181 | 306 | 91 | 11 | 42 | – | 66 | 12,692 / 1,107 |
| builder (`run/**`, `code_records`, `body_ids`, `scope`, shims, `poly_canon`) | 107 | 36 | 110 | 18 | 0 | 0 | 44 | – | 30,622 / 5,763 |

Read this as:
- Names, heads, body and tables are mutually tangled in the hundreds: names to heads 183 (`world_items` to `opaque_auto` and `rpitit`, `source` to `heads::HeadLowerings`, `buckets` to `head_record::HeadAt`), heads to body 107 (`check::Records`, `body::BodyError`), everything to `tables::{Cost, TableRead, Recorder}`. No file move separates them.
- The whole front (names through program, about 97k production lines) reaches up into the builder only 122 times, by these names:
  - `seam::{FrontEnd, PositionGap, LangRefusal, FnFacts}`: `source.rs` 25, `program` 19, `tables` 13, `const_at` 2, `coroutines` 2.
  - `run::RunError`: `program.rs` 28. `run::ClosureTable`: `consts.rs` 5, `const_at.rs` 2.
  - `run::{build_survey, build_stubbed}`: `program/walk_report.rs`. `make_one::LoweringCounts`, `special::{MakerStart, RootsError}`: `program`.
  - `code_records::{Callee, CodeRecordError, Declared}`: `builtins_shim.rs`. `code_records::{body_digest, Fixed}`: `body_reads.rs`. `code_records::term`: `program`.
  - `panic_strategy::of_program`: `reach`, `program`. `fn_shim`: `test_entry.rs`. `poly_canon::ParamUse`: `program`.

### 1.4 Who calls in from outside (V)
- `blaze-cli/src` (570 mentions): `front2::tables` 85 (`head` 27, `recorder` 15, `task` 14, `seeds` 12, `goals` 7, `owned_reads` 5, `view` 4), `code_records` 47, `run::special` 41, `front2::program` 38 (`lazy` 31, `Front2Refusal` 7, `run_entry` 2), `front2::source` 37 (`Records`, `NamesSource`), `run::make_one` 36 (`export_lto` 13, `NamesRecords` 7, `MakeWatch` 6, `Maker` 5, `wasm64` 4), `body_ids` 33, `front2::keys` 20, `front2::buckets` 20, `front2::heads` 19 (`Want` 14), `scope::Scope` 15, `native_links` 8+.
- From bare `run::` the CLI takes only `OverflowChecks`, `RunError`, `Panic`, `Named` and `entry_start`. It never names `place`, `trap`, `stub`, `argv`, `NewFront`, `Front2Program` or `build_*`.
- The crate's own `tests/` and `examples/` use `NewFront` 207 times and `Front2Program` 117 times. Other users are `blaze-real` (examples), `blaze-rung-tiers` (tests) and a symbol-name string in `blaze-screen/src/run_line.rs:1082`.

## 2. Target crates

No proposed name collides with `ls crates` (V). `blaze-check` exists and is the interleaving tester, so the checker is named after its producer row instead.

| target | new? | role | files that move | lines | depends on | used by | kind |
|---|---|---|---|---|---|---|---|
| `crates/blaze-rungs` | exists | the rung programs as data | `crates/blaze-cli/tests/ladder/**` (852 files, 50k) | data | none | ladder, cli, rung-tiers, emit tests | data |
| `crates/blaze-symbols` | new | an instance's symbol from its key and ground types | `symbols.rs`, `declared_names.rs` | 1,017 | build, code, ids, typeck | checker, builder, cli | sans-IO |
| `crates/blaze-poly-canon` | new | which instances share one body by layout | `front2/poly_canon.rs` | 5,797 | body, build, symbols | builder, `program` | sans-IO (its header says so) |
| `crates/blaze-borrow` | joins | region facts of types | `adt_variance.rs`, `adt_outlives.rs`, then `adt_facts.rs`, then the pure functions of `borrow_fields.rs` | 560 + 982 + part | flow, typeck, own | checker, flow-lower | sans-IO |
| `crates/blaze-facts` | joins (D1) | the one interface the builder asks the front end through, as a `front_end` module | `seam.rs`, `front.rs`, `refusal.rs`, `run.rs:56-420` (`Named`, `RunError`), `run.rs:480-535` (`ClosureTable`), the `LoweringCounts`, `MakerStart`, `RootsError` types | about 1,900 | typeck, lower, build (types only), ids, own; new to `blaze-facts`: blaze-build (types only), blaze-lower, blaze-flow-lower (for `StateRecipe`, until it is re-homed) and blaze-surface, beside its typeck, ids, own and hash | checker, builder, cli | types and one trait |
| `crates/blaze-body-checker` | new | text and records to checked heads and bodies (producer `body-checker`) | `front2/**` minus builder-side files, plus `resolve.rs` | about 108k | facts (the seam), scope, surface, impls, lower, typeck, solve, flow, flow-lower, borrow, consteval, engine, drive, ask | cli (`engine_*`), builder | core; `tables/task.rs` is the engine task |
| `crates/blaze-export` | joins | whole-program export LTO driver | `run/export_lto.rs` and `export_lto_all.rs` minus `MakerLirBuilder` | about 5,500 | lir, emit, code, tier, symbols | cli `engine_export.rs`, builder | driver over three traits |
| `crates/blaze-lir` | joins | LIR-only passes used before LTO | the libm call lowering and loop-heat scoring in `export_lto.rs` | I: 600 to 900 | none new | export | sans-IO |
| `crates/blaze-native` | joins | the link table of a program's native libraries | `native_links.rs` (+ tests), later `natives.rs` | 455, 955 | export, build-script | cli | mixed |
| `crates/blaze-code-builder` | rename of the remainder | records to code records (producer `code-builder`) | `run/make_one.rs`, `special`, `lay_states`, `wasm64`, `code_records.rs`, `code_reads.rs`, `static_entry.rs`, `body_ids.rs`, `scope.rs`, shims, `coroutine_needs`, `builtins_shim`, `personality`, `panic_strategy`, the `tls_index` symbol half | about 27k | facts (the seam), checker, build, emit, code, lir, tier | cli, export | core plus `Maker` driver |

**Borrow-check driver.** `blaze-flow-lower` already depends on `blaze-borrow` (V), so nothing that moves into `blaze-borrow` may name `blaze_flow_lower`.
- Belongs in `blaze-borrow` now: `adt_variance.rs` and `adt_outlives.rs`. Their `use` lines name only `blaze_own` and `blaze_typeck` (V). `adt_variance.rs` mentions `blaze_flow_lower` four times; I did not check whether those are comments or paths, and the lane must.
- Next: `adt_facts.rs`, once `borrows_unmade::AdtUnmade` is split from `HeadClass` (which needs `heads::HeadError` and `types::Why`).
- From `borrow_fields.rs`, the functions over `tc::PTys` and `Arity` with no `Records` argument (V by signature): `take`, `field_row`, `subtree_region_count`, `mark_region_params`, `collect_strict_params`, `adt_param_has_trait`, `trait_clause_in_preds`, `mapped_pty_eq`, `match_pattern`, `match_pattern_lists`, `hash_shape`, `hash_pty_structural`, `hash_pty_for_drop`. Their `FieldRegion` type comes from `blaze_flow_lower` and must move down first.
- Glue that stays in the checker: everything taking `r: &mut Records<'_, 'n, S>` (`gather_facts*`, `freeze_field_regions`, `copy_args_of`, `drop_facts_of`, `inst_needs_drop`, `ensure_*`, `auto_copy_walk`, `has_impl`), `borrow_reads.rs` (engine read rows), `borrows_unmade.rs`, the words and diagnostics, `witness_and_decide`, `borrows_of`.
- No new crate for the driver. `borrows.rs` names `blaze_flow_lower` 50 times and `impl Facts for ReadBy` (`:772`) is the old side of flow-lower to body-flow. D156 deletes `borrows_ties.rs`, `lifetimes.rs` and most of `heads_regions.rs` (V, `end-state.md`).

**LTO: four places, three roles.**
- `blaze-lir/src/lto.rs` is the home of the algorithm (SCC order, inlining, summaries; its header says sans-IO). Nothing moves out.
- Ladder's two files are the export driver. `export_lto_all.rs` calls `lto_optimize_module_par` and `tarjan_sccs` directly (`:31`, `:2071`). Their home is `blaze-export`; the LIR-only passes go to `blaze-lir`.
- `blaze-emit/src/sota/module.rs` `compile_module_a64` is a second whole-module driver over the same `lto_optimize_module`. Only its own tests and re-exports call it (V). D2: `blaze-emit/src/sota/module.rs` (1,522 lines) is deleted with its re-exports at `sota/mod.rs:50` and `lib.rs:221`; the `MidendPass::LtoOptimizeModule` name at `sota/mod.rs:273` and the mention in `sota/fallback_tests.rs:153` are checked by that lane (Wave 1, lane M).
- Moving the driver into `blaze-export` conflicts with the manifest's `producer-exclude` note and its `code_builder_never_calls_blaze_export` guard; both must be rewritten in the same change.

## 3. Seams after the move

| target | what callers name | what must change in the moved code first |
|---|---|---|
| `blaze-facts` (D1) | `FrontEnd`, `FnFacts`, `LangRefusal`, `PositionGap`, `CheckedBodies`, `SeamData`, `SeamRecipe`, `At`, `FnKind`, `FnLang`, `LitTexts`, `HOSTED_START`, `SourceFile`, `Refusal`, `RunError`, `Named`, `ClosureTable` | `seam.rs:22` imports `crate::run::{Named, RunError}`, so those move with it. `front.rs` imports `personality` and `seam`. `SeamRecipe` is `blaze_flow_lower::state_recipe::StateRecipe<Global>`, so that type must leave flow-lower before P7 deletes it (I). The three `Global` aliases become allocator-named (D170 C1). |
| `blaze-body-checker` | `tables::{head, recorder, task, seeds, goals, owned_reads, view, cost}`, `source::{Records, NamesSource}`, `heads::{Want, Store, Seeded}`, `keys::*`, `buckets::*`, `program::lazy::*` (`LazyProgram`), `program::{Front2Refusal, run_entry}`, `item_shown`, `body_host`, `index`, `Front2`, `FrontError` | Remove the 122 upward references of 1.3. `builtins_shim.rs` and `coroutine_needs.rs` go to the builder side; `body_digest` and `Fixed` come to the checker; `panic_strategy` splits (`of_program` to the checker, `of_profile` stays); `walk_report.rs` and `test_entry`'s `fn_shim` use go builder-side or are deleted with the whole program. `task.rs:2624-2950` (`FrontEndKeepFacts<P: FrontEnd>`) needs only the seam. |
| `blaze-code-builder` | `run::make_one::{Maker, NamesRecords, RecordsProgram, MakeWatch, MakeSizes, BuiltLir, Typing, SecondCheck}`, `run::special::*`, `code_records::*`, `body_ids::*`, `scope::Scope`, `OverflowChecks`, `Panic`, `entry_start` | Stays generic over `P: FrontEnd`; it already is (16 `impl<P: FrontEnd>` sites, V). |
| `blaze-export` (`lto`) | `ExportLtoOpts`, `ExportLtoError`, `ExportLtoCache`, `ExportLtoTimes`, `ExportLirBuilder`, `optimize_export_all_par_cached`, `built_lir_cache_key`, `decode_lto_scc_header`, `CachedLtoView`, `LtoRowResult` | `MakerLirBuilder` (`export_lto_all.rs:97`) and `prepare_and_encode_built_lir` stay in the builder. The driver's uses of `Callee`, `InstanceNames`, `emit_code_record_for_machine_with_abi`, `Routines`, `BoundRef`, `func_needs_soft_float`, `static_symbol`, `tls_symbol`, `Grant`, `Walk`, `BuiltLir` and `RunError` go behind `ExportLirBuilder` or into `blaze-symbols`. |
| `blaze-borrow` | `adt::{lay_out, constrain_field, lang_variances, requirements_of, AdtFactsTable}` (as its modules) | `Variance` and `FieldRegion` move down from flow-lower. |

## 4. Order and waves

**Serialising shared files.** One coordinator lane owns `$L/lib.rs`, `crates/blaze-ladder/Cargo.toml`, the root `Cargo.toml` and `tools/ratchets/*.txt`; no move lane edits them. Each lane hands over the `mod` lines to drop, dependencies to add and ratchet rows to split, and the coordinator applies one piece at a time at admission. Three things to carry over on every new crate:
- the root `Cargo.toml` `opt-level = 2` line, without which front2 tests run 120 to 600 s (comment at `:356`, V);
- the per-crate ratchet rows, split so their sums do not rise (`stops` 1301, `casts` 1372, `std-alloc` 1493, `alloc-sites`, `sans-io`, `reached.txt:68`, `orphans.txt:10-13`);
- callers' paths ported in the same change (rule 24), not left behind re-exports.

**Wave 1** (after the current lanes release their files; lanes share no file):
| lane | removes or edits in `$L` | elsewhere |
|---|---|---|
| A fixtures | the `blaze-cli/tests/ladder` strings in `front2/tables/task.rs` (74), `lib.rs`, `place.rs`, `run.rs:1155`, `front2/program.rs` | section 5 |
| B symbols | removes `symbols.rs`, `declared_names.rs`; path ports in their importers | new `blaze-symbols`; cli's `symbols::` uses |
| C poly-canon (after B) | removes `front2/poly_canon.rs`; ports in `body_ids.rs`, `callee_shown.rs`, `run/make_one.rs`, `front2/program.rs` | new `blaze-poly-canon` |
| D borrow leaves | removes `front2/adt_variance.rs`, `adt_outlives.rs`; import lines in `borrows.rs`, `adt_facts.rs` | `blaze-borrow` |
| E builder-side files out of `front2` | `git mv` `front2/coroutine_needs.rs` and `builtins_shim.rs` under `run/`; edits `run/lay_states.rs`, `export_lto_all.rs:51`, `tls_index.rs`, `front2/mod.rs` | cli's one `builtins_shim` use |
| F LTO pre-cut | new `run/export_lir_builder.rs` taking `MakerLirBuilder` and `prepare_and_encode_built_lir`; edits `export_lto.rs`, `export_lto_all.rs` | none |
| G dead code | removes `direct_comptime.rs` (nothing names it; it is ladder's only `blaze_inproc` user, V), with the owner's consent | drop the `blaze-inproc` dependency |
| M second LTO driver (D2) | none | deletes `crates/blaze-emit/src/sota/module.rs` (`compile_module_a64` and its types), its re-exports in `sota/mod.rs` and `lib.rs`, and the tests that call it; owns only those blaze-emit files |

C, E and F all touch `make_one.rs` or `export_lto_all.rs`, so run them in sequence C, E, F, or hand those two files' import edits to one of them. A's `task.rs` edit and D's `borrows.rs` edit wait for the lanes holding those files.

**Wave 2: the interface, then both sides in parallel (rule 79).**
- 2.0, one lane: move the seam into `crates/blaze-facts` as a `front_end` module (`seam.rs`, `front.rs`, `refusal.rs` and the `run.rs` error types; D1, no new seam crate) and port every `crate::seam`, `crate::front`, `crate::refusal` and `crate::run::RunError` path. It first confirms that none of blaze-facts' four new dependencies depends on `blaze-facts` (only blaze-build's manifest was checked), and in the same change adds the switch row `crates/blaze-facts/src/front_end.rs` (`FrontEnd`) to `crates/blaze-facts/src/lib.rs` (`Facts::ask`), D119 rule 9, deleted when the builder and the evaluator ask only through `Facts::ask`.
- Lane H (checker side, `front2/**` only): remove the remaining upward references of 1.3.
- Lane I (builder side, `run/**`, `code_records*`, `panic_strategy.rs`): the matching splits.
- Lane J: LTO to `blaze-export` and `blaze-lir`.
- Lane K: `native_links.rs` to `blaze-native`.
- Lane L: `adt_facts.rs` and the pure half of `borrow_fields.rs` to `blaze-borrow`.

**Wave 3: the cut.** One writer `git mv`s `front2/**` and `resolve.rs` into `blaze-body-checker` with one path rule (`crate::front2::` to `crate::`, `blaze_ladder::front2::` to `blaze_body_checker::`). The manifest's producer rows split as its comment promises.

**Wave 4, inside the checker.** Names, heads, body and tables need traits where `check::Records`, `types::Heads` and `tables::Tables` are concrete today. Start it only after D156 and D161 land, because they delete or rewrite the files that carry those edges.

**Blocked by a switch: build no crate around these.**
| code | switch | on completion |
|---|---|---|
| `front2/program.rs` `Front2Program`, `program/{tabled,suite,walk_report,left_out}.rs`, `reach/**` (about 5k); `run.rs` `build_with`, `build_from`, `build_stubbed`, `build_survey`, `NewFront` | `one-front-end.md`: whole program versus `LazyProgram`; row in `tools/switches.txt` (D3) | deleted outright |
| `front2/lifetimes.rs` 1,493, `borrows_ties.rs` 363, most of `heads_regions.rs` 1,999 | D156 | deleted |
| `borrows.rs` `impl Facts for ReadBy`, `borrows_nested.rs` `impl Facts for NestedFacts`, `borrows_print.rs`, `task.rs:2612` `keep_checked<F: blaze_flow_lower::Facts>` | flow-lower to body-flow (P7) | rewritten against body-flow; `borrows_print.rs` goes |
| `task.rs:2950-4955` `kept_body_tests` (the two-builder oracle, about 2,000 lines); `run.rs:670-830` `FrontConsts` and `eval_consts` | the walk and consteval's machine to `blaze-body-*` (P7) | oracle deleted; the `ConstWorld` impls go (I) |
| `place.rs`, `trap.rs`, `stub.rs`, `argv.rs`, `run.rs` `run`, `run_built`, `ran_built*` | the in-process line versus blaze-run's `Parent` (D159; `lib.rs`'s table calls it a stand-in); row in `tools/switches.txt` (D3) | deleted. Do not polish or re-home them. |
| `make_one.rs:98-131` and `:471` `SecondCheck` | D163 | deleted (I, from the week-old notes; the `:471` impl exists, V) |

## 5. The 852 fixture programs

**Home:** `crates/blaze-rungs/rungs/`. `blaze-rungs` already calls itself the home of the rungs and reads them by `include_str!` (`src/lib.rs:172-174`, V). It is a `no_std` leaf below every reader.

**Readers by path (V):**
- `crates/blaze-rungs/src/lib.rs:172-174`: three `concat!("../../blaze-cli/tests/ladder/", …)` become `"../rungs/"`.
- `$L/front2/tables/task.rs`: 74 `include_str!("../../../../blaze-cli/tests/ladder/…")` from `:3103`, inside `kept_body_tests`.
- `crates/blaze-ladder/tests/*.rs`: 30 `include_str!("../../blaze-cli/tests/ladder/…")`.
- `crates/blaze-ladder/tests/*/*.rs`: 9 `include_str!("../../../blaze-cli/tests/ladder/…")`.
- Five `join("../blaze-cli/tests/ladder…")`, among them `tests/rungs/mod.rs:22`.
- `crates/blaze-cli/tests/run_output.rs:124` and `:189`, `tests/command_rungs.rs:407`: `join("tests/ladder…")` on the CLI's manifest directory.
- About 25 comment or message mentions: `$L/lib.rs:1`, `place.rs:8`, `run.rs:1155` (inside a message string), `front2/program.rs:7`, blaze-build `lib.rs`, `instance.rs` and `Cargo.toml`, `blaze-emit/src/lib.rs:3`, `blaze-typeck/src/fixture.rs:2235`, `blaze-lower/src/typeck_tests.rs:42`, `blaze-rungs/Cargo.toml`, `examples/{rung,front2_rungs}.rs`, `docs/v2/plan/design/{coroutines,one-front-end}.md`.

**Edits:** `git mv crates/blaze-cli/tests/ladder crates/blaze-rungs/rungs`, then one textual rule `blaze-cli/tests/ladder` to `blaze-rungs/rungs`. The relative prefixes stay correct because both crates sit at the same depth; only `blaze-rungs`' own three lines become `../rungs/`. The three CLI sites become `join("../blaze-rungs/rungs…")`. `README.md` moves with the directory.

Not checked: `blaze-cc/src/ladder.rs`, `blaze-trace/examples/cost.rs` and `blaze-world/src/toolchain.rs` matched a loose "ladder" search. Better later (I): `kept_body_tests` reads `blaze_rungs::RUNGS` instead of 74 includes.

## 6. What is left

After waves 1 to 3, `blaze-ladder` holds `run.rs`'s in-process line, `place`, `trap`, `stub`, `argv`, `crates.rs`, `library_set.rs`, `program_texts.rs`, and its 296 test files (94k lines) and 7 examples, which drive `NewFront` and `Front2Program`. That is a test-and-oracle crate above checker and builder, which matches its name.

It disappears when both hold:
- `one-front-end.md`'s deletions are done (the ladders run over `LazyProgram`);
- D159's one run parent runs rungs through blaze-run and blaze-launch, so the in-process line and `build_from` are deleted.

The tests then move beside `blaze-rung-tiers`. `crates.rs` (`DirShelf`, used by cli) would go to `blaze-world` (I; I did not read blaze-world).

## 7. Risks

- **Statics.** `trap.rs:358-361` and `:601-604` hold signal-handler state and `tls_index.rs:202` a `#[thread_local]` root. They must exist once per process; if `tls_index` is split into a symbol half and a runtime half, the static stays in exactly one.
- **Keys that embed the crate name.** Domain strings such as `"blaze-ladder front2 borrow adt read v10"` (`borrow_reads.rs:44`, `:55`, `borrows_ties.rs:50-51`) feed stored keys. Keep them byte-identical on a move, or bump them deliberately. `blaze-screen/src/run_line.rs:1082` hard-codes a `blaze_ladder::…` type path. The producer digests (D105) change when crate membership changes, so expect one re-key of both producers' records (I).
- **`cfg(test)` items reached across modules (V)** become invisible across a crate line: `tables::head_tests` (`pub(crate)`), `task.rs:1433` `record_body_met`, `Coverage::RootOnly`, `lazy/fill.rs:1488` `use_refork_oracle`, `tables/head.rs:2314` `plant_failures`, `builtins_shim.rs:107` `of_keys`, `body_host.rs:295` `planted_solved_file`, `links.rs:361` `text_links`. They need a `testing` feature, as blaze-own has. The `asks-oracle` feature travels with `tables/task.rs`.
- **Unit tests in `front2` that call the builder** would make the checker dev-depend on the builder: `borrows.rs` (to `crates`, 55 references), `heads`, `inline_for`, `tables`, `program`, `opaque_auto`, `surface_names`, `make_one`. Move them to integration tests in what remains of ladder before wave 3.
- **Giant functions.**
  - `gather_facts_planted` (`borrows.rs:1641` to about `:3239`) takes `&mut Records` throughout, so it is glue as a whole. Do not split it across a crate line; P7 and D156 rewrite it.
  - `build_from` (`run.rs:2091` to about `:3567`) is the old in-process line. Do not move or split it; it is deleted.
  - `optimize_export_all_par_cached` (`export_lto_all.rs:1505-2967`) is generic over builder, runner and cache traits, so it moves whole. Its body names builder types directly, which lane F and wave 2 must lift first.
- **Old-side types in the seam.** The seam names `blaze_build::{Abi, Intrinsic, PanicConst, StaticItem, layout::ReprAttrs, data::DataRecord}` and flow-lower's `StateRecipe`. P7 deletes `walk.rs` and flow-lower, so those types need a surviving home first (I).
- **Churn.** `git status` shows ten modified files in `$L` now; every line number above drifts, so grep the names.

## Decisions (coordinator, 2026-11-27)

The plan asked three questions; the coordinator answered them, and the sections above follow.

- **D1. The seam goes into `blaze-facts`.** `blaze-facts` exists with no user (V: no `.rs` file
  names `blaze_facts`) and describes itself as the one interface the builder asks the front end
  through; a new seam crate would be a second home of that concept (rule 30). The seam becomes
  its `front_end` module (wave 2.0), with a switch row `FrontEnd` to `Facts::ask` added once
  that path exists. The cost: `blaze-facts` depends on blaze-build (types only), blaze-lower,
  blaze-flow-lower and blaze-surface until the seam's old-side types find a surviving home.
- **D2. `compile_module_a64` in blaze-emit is deleted.** Only its own tests and re-exports call
  it; the export driver in `blaze-export` (lane J) is the one whole-module driver over
  `lto_optimize_module`. Wave 1, lane M.
- **D3. Two switch rows are added to `tools/switches.txt`.** Whole program versus
  `LazyProgram`: old `crates/blaze-ladder/src/front2/program/tabled.rs`, new
  `crates/blaze-ladder/src/front2/program/lazy`, after `one-front-end.md`; deleted when the
  ladders, the survey and the suite run over `LazyProgram`, taking `Front2Program`, `tabled.rs`,
  `suite.rs`, `walk_report.rs`, `left_out.rs` and `reach/` with it. The in-process line versus
  the run parent: old `crates/blaze-ladder/src/place.rs`, new `crates/blaze-run`, D159; deleted
  when rungs run through blaze-run's `Parent`, taking `place.rs`, `trap.rs`, `stub.rs`,
  `argv.rs`, `build_from` and `run`/`run_built` with it.
