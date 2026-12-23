---
status: plan
summary: "Force the good way in blaze-2026.11+ by construction across 8 tracks: automatic DropWith, one Vec prelude, comptime fn -> type, native main/test and macro burn, blaze-cli split, sysroot dedup, explicit effects, and first-principles LLM edition rules & reversals."
date: 2026-12-17
phase: partial
built: [crates/edition/src/lib.rs, crates/blaze-cli-core, crates/blaze-cli-source, crates/blaze-cli-cmd]
unbuilt: [crates/blaze-cli-store, crates/blaze-cli-plan, crates/blaze-cli-engine, crates/blaze-cli-exec, crates/blaze-cli-test]
---

# Force the good way in `blaze-2026.11`+

Make the shortest valid program select the safe implementation. Defaults define the contract, the prelude supplies the types and compiler lowering performs the required work. A lint can flag an escape, but it cannot supply an allocator, discharge a linear obligation or prove a function pure.

## Today

The working tree adds 11 `const fn` capability predicates in `crates/edition/src/lib.rs`. Each exhaustively matches `Edition` (false for Rust 2015, 2018, 2021 and 2024) and `BlazeEdition` (true for `blaze-2026.11` and `blaze-2027`). `PackageEdition` dispatches through `blaze` when present and otherwise through `syntax`.

- `forces_cap_prelude` and `forces_auto_drop_with` select capability containers and lexical teardown.
- `forces_native_entry_and_test` and `forces_comptime_type_position` select native lowering.
- `forces_safe_defaults` and `forces_explicit_effects` select safety and purity defaults.
- `forces_single_canonical_syntax` selects one spelling per concept and one container family.
- `forces_checked_arith` and `forces_named_ambiguous_args` require overflow safety and names for ambiguous arguments.
- `denies_glob_imports` reserves globs for the edition prelude. `forces_witness_diagnostics` pairs typed witnesses with machine-applicable fixes.

These predicates establish policy. The audit measures HEAD `13fd9e2e54`, before the local edition additions. Stage-1 is the `blaze-bootstrap` closure at that commit (63 packages, 269 edges). Unless specified, inventories cover Rust files under `crates/`, including tests.

| Track | HEAD baseline | Stage-1 impact |
|---|---|---|
| 1. Lexical teardown | 8,210 `LinearGuard` + 5,896 `GuardedVec` = 14,106 | 2,583 + 3,042 matches, four wrappers, `blaze-own`, `blaze-typeck`, `blaze-build` |
| 2. One vector | 274 explicit uses, 2,965 candidates, 3,028 qualified host or alloc matches | `blaze-unit-graph` and `blaze-scope` select the prelude |
| 3. Type functions | 17 generators, 355 calls, 312 type-emitting | `blaze-comptime`, `blaze-zir`, `blaze-typeck`, `blaze-consteval`, `blaze-build` |
| 4. Native entry and tests | 16 exports, 1,464 formatting calls, 6 emitter sites | `blaze-scope`, `blaze-zir`, `blaze-typeck`, `blaze-build` and lower-layer callers |
| 5. CLI split | 360 source files, 432,595 LOC, 68 normal dependencies | Outside the closure |
| 6. Sysroot identity | One production drop trait can enter the index under two identities | World and CLI fix outside the closure |
| 7. Explicit effects | Two unchecked body paths, three redundant authority bits | `parser`, `blaze-zir`, `blaze-ty`, `blaze-typeck` |
| 8. First-principles LLM edition rules & reversals | Competing spellings and container families in Tracks 1, 2 and 7 | Parsing, resolution, type checking, arithmetic lowering and diagnostics |

Wait for `HC13` (live, pinned Stage-3 compiler) before changing Stage-1 semantics in 1–4, 7 and 8. This avoids repeatedly bootstrapping intermediate language states. Start 6 and 5A now. Neither requires a Stage-1 edit.

## Audit and implementation

### Track 1 — Insert `DropWith<Alloc<'_>>` at lexical scope exit

`crates/blaze-own/src/brand.rs` (L223) defines the sole `LinearGuard`. Seven `GuardedVec` definitions live under `crates/`. Stage-1 owns four in `blaze-expand`, `blaze-lir`, `blaze-scope` and `blaze-ty`. The other three live in `blaze-build-script`, `blaze-run` and `blaze-spawn`. An eighth lives in `tools/bfind/crates/bfind-expr/src/guarded.rs`.

| Name | Occurrences | Direct calls | Files | Packages | Stage-1 occurrences |
|---|---:|---:|---:|---:|---:|
| `LinearGuard` | 8,210 | 6,976 (5,447 `new` + 1,529 `dismiss`) | 933 | 176 | 2,583 |
| `GuardedVec` | 5,896 | 2,530 | 454 | 16 | 3,042 |

The combined inventory rises from 14,106 to 14,433 repo-wide. `crates/blaze-borrow/src/lower/linear.rs` (L2985–3210) and `crates/blaze-ladder/src/front2/drop_with.rs` already resolve contextual bindings. `crates/blaze-build/src/lower_lir.rs` (L4846–5179) lowers `StmtKind::DropWith`. The gap is `crates/blaze-build/src/body_lower.rs` (L1416–1452), which emits it only for a `LocalKind::Var` with an owner in `checked.local_region_owners`.

**1A.** Under `forces_auto_drop_with()`, close four gaps.

1. Carry the lexical binding plan checked by `blaze-borrow` and `blaze-typeck` through `Checked` to that emission point. Keep the original provider live through teardown, even across `with` rebinding.
2. Preserve projected owners through lowering (L1435). Resolve the actual place once.
3. Handle partial contextual drops in `crates/blaze-build/src/drop_lower.rs` (L529). Pass real linear locals at `crates/blaze-build/src/body_layout.rs` (L790) in place of `&[]`. Drop only initialized, unmoved fields.
4. Tear down the old assignment target before overwriting it in `crates/blaze-build/src/body_lower/expr.rs` (L2153–2179).

**1B.** After Track 2, remove both guard inventories, the seven crate wrappers and the tool wrapper. Require exactly one teardown per live value on fallthrough, early return, `?` and unwind. Preserve protection for the second tuple element if the first panics (`crates/blaze-own/src/brand.rs`, L211–213).

### Track 2 — Make `Vec<T>` use `using alloc`

`crates/blaze-std/src/lib.rs` (L1098–1112) exports `vec::Vec` at L1111 from `prelude::blaze_2026_11`. That selects `blaze_own::Vec<T, A>`. The target `blaze_own::cap::Vec<T>` stores zero allocator bytes and takes the capability for growth and teardown.

| Search | Matches | Files / packages | Largest contributors |
|---|---:|---:|---|
| Explicit two-argument stored vector | 274 | 102 / 33 | `blaze-cli` 110, `blaze-std` 33, `blaze-solve` 25, `blaze-ladder` 23, `blaze-typeck` 12 |
| Same-file import or alias candidates | 2,965 | 485 / 81 | `blaze-cli` 821, `blaze-std` 408, `blaze-typeck` 357, `blaze-ladder` 174, `blaze-remote` 147 |
| `alloc::vec::Vec` | 266 | 187 / 36 | `blaze-std` 35, `blaze-build` 33, `blaze-solve` 29, `blaze-vt` 27 |
| `std::vec::Vec` | 2,762 | 559 / 42 | `blaze-cli` 1,739, `blaze-typeck` 146, `blaze-ladder` 117, `blaze-proc-macro` 96, `blaze-build-script` 90 |
| Last two combined | 3,028 | 738 / 64 | Files and packages counted once |

Existing qualified uses include 1,307 `blaze_own::cap::Vec` and 66 `bstd::cap::Vec`. Resolve candidates before editing. The explicit search overlaps the broader inventory.

Thread `PackageEdition.blaze` from `crates/edition/src/lib.rs` through `crates/blaze-unit-graph/src/implicit.rs` (L97–152), then `crates/blaze-scope/src/graph.rs` (L399–465), `crates/blaze-scope/src/resolve.rs` (L3558–4240) and `crates/blaze-scope/src/task/lower.rs` (L3834–4313). Under `forces_cap_prelude()`, switch L1111 to `cap::Vec`. Supply `cap::String`, `Map`, `Set`, `Box` and `Soa` with zero allocator storage plus macro-free `fmt` and `out::println`. Once 1A supplies teardown and 5B assigns CLI owners, port Stage-1 and workspace callers together and delete `blaze_own::Vec<T, A>`.

### Track 3 — Evaluate `comptime fn(...) -> type` in type position

Normal dependencies are acyclic. `crates/blaze-consteval/Cargo.toml` depends on `blaze-typeck` (L19) and `blaze-build` (L25). Across 13 files, 151 lines mention `blaze_build`, including 23 explicit `use` statements covering layout, grounding, instance/vtable/schema/code hashes, validity, reflection, SIMD, drop facts and data records. Adding `blaze-typeck → blaze-consteval` closes three cycles (prefixes elided).

- `typeck → consteval → typeck`
- `typeck → consteval → build → typeck`
- `typeck → consteval → build → borrow → typeck` with the optional `borrow` edge enabled

**3A. Ship the language feature independently.** `crates/blaze-consteval/src/comptime_types.rs` (L7–21) imports neither `blaze_build` nor `blaze_typeck`. Move the pure `ComptimeTypeExpr` evaluator into `blaze-comptime`, already below both `blaze-zir` and `blaze-typeck`. Keep record caching and host helpers outside the pure core. Evaluate directly into the resolver’s `ComptimeTypeArena`.

`crates/blaze-typeck/src/rules/comptime_types.rs` (L115–124) defines `ComptimeTypeEvaluatorHook`. Only `MappedFields` is wired in production. Under `forces_comptime_type_position()`, automate the sequence stitched manually in `crates/blaze-ladder/tests/edition_2026_11/nominal.rs` (L27–110). Lower ZIR to `ComptimeTypeExpr`, invoke `eval_type_fn` through the hook and publish the nominal type. Connect `eval_and_intern` in `crates/blaze-build/src/comptime_type.rs` (L219, zero callers) on the build side. Require the same nominal identity on repeated evaluation.

**3B. Invert the full DAG.** Move shared typed IR, instance/vtable/data record identity, grounding, layout facts and intrinsic semantics below `blaze-typeck`. Remove both upward edges before placing all of `blaze-consteval` below `blaze-typeck`.

**Generator retirement.** The 17 local type-generating `macro_rules!` definitions have 355 direct calls, 312 of which emit types.

| Generator | Calls |
|---|---|
| `record!`, `plants!` | 129, 116 (73 enum-emitting) |
| `soa!` | 33 (25 production + 8 test in 18 files / 10 packages) |
| `points!`, `config_type!`, `vector!` | 22, 22, 9 |
| `packed_flags!`, `blaze_record!`, `_impl_slice_internable!` | 4 each |
| `numeric_type!`, `id!`, `newtype!` | 3, 2, 2 |
| `define_symbols!`, `create_config!`, `config_option_with_style_edition_default!`, `overflowable_items!`, `admit_code_extent!` | 1 each |

`bitflags!`, `row!` and `columns!` have zero local definitions or calls. Pair type functions with `#[blaze::reflect]` and `inline for` when a generator also emits methods or trait implementations (`soa!`, `record!`, `define_symbols!`). Count the four `packed_flags!` sites once, in 4B.

### Track 4 — Lower entry and tests natively, retire all 16 exports

**4A.** `crates/blaze-scope/src/task/lower.rs` (L2549, L3580–3620) injects a whole-item `::std::main` macro call. `main!` in `crates/blaze-std/src/entry.rs` accepts positional arguments only and cannot consume a trailing `using` clause. `prelude_attr` (L1388 in the scope file) does not normalize `#[blaze::test]`. HEAD has two lint strings and zero compiler lowering for it.

Under `forces_native_entry_and_test()`, lower `fn main() using ...` and `#[blaze::test]` directly. Reuse `blaze-zir`, `crates/blaze-typeck/src/rules/using_regions.rs`, `crates/blaze-build/src/body_lower/expr.rs` and `crates/blaze-build/src/lower_lir.rs` for capability passing. Preserve the hosted and guest ABI in `crates/blaze-ladder/src/front2/program/run_entry.rs` and test discovery records in `crates/blaze-scope/src/tests_record.rs`.

**4B.** Replace each `#[macro_export]` in `crates/blaze-std/src/` and delete its definition. Counts are calls / files / packages. Locations are relative to that directory.

| Family | Export | Inventory | Location |
|---|---|---:|---|
| Entry | `main!` | 29/29/6 | `entry.rs` L373 |
| Entry | `launch_body!` | 29/8/1 | `entry.rs` L448 |
| Test | `test!` | 15/11/1 | `simtest.rs` L189 |
| Test | `__test_setup!` | 13/2/1 | `simtest/granted.rs` L1170 |
| Test | `__test_body!` | 2/2/1 | `simtest/param.rs` L389 |
| Test | `__bstd_test_text!` | 6/2/2 | `test_kit.rs` L442 |
| Assertion | `__bstd_test_assert_eq!` via `assert_eq` | 365/27/9 | `test_asserts.rs` L144 |
| Assertion | `__bstd_test_assert_ne!` via `assert_ne` | 19/5/3 | `test_asserts.rs` L183 |
| Grant | `__grant_spellings!` | 14/3/1 | `grant/defaults.rs` L216 |
| Grant | `__made!` | 4/3/1 | `grant/made.rs` L156 |
| Environment | `var!` | 7/3/2 | `env.rs` L203 |
| Path | `path!` | 24/7/5 | `path.rs` L182 |
| Flags | `packed_flags!` | 4/2/2 | `view.rs` L32 |
| Flags | `__packed_flags_auto_consts!` | 2/1/1 | `view.rs` L91 |
| Flags | `__packed_flags_methods!` | 2/1/1 | `view.rs` L111 |
| Flags | `__packed_flags_ops!` | 2/1/1 | `view.rs` L199 |

Use native records for test setup, typed functions for assertions, grants, environment and paths, and 3A for packed flags. Require 16 → 0 exports.

**Formatting is separate.** `format_in!` lives in `crates/blaze-own/src/macros.rs` (L170), re-exported through `blaze-mem` and `bstd::mem`. Its 1,464 explicit calls span 176 files / 29 packages (692 non-test, 772 test). Leaders are `blaze-cli` 684, `blaze-std` 242, `blaze-remote` 92, `blaze-unit-graph` 62, `blaze-http` 49, `blaze-toml` 41, `blaze-ecs` 36, `blaze-semver` 30 and `blaze-ladder` 26.

Migrate to `bstd::fmt::format<A: FmtArgs, F: FmtInput<A>>(fmt: F, args: A) -> Result<cap::String, FmtError> using alloc: Alloc<'_>` in `crates/blaze-std/src/fmt.rs` (L541–554). Keep Stage-1 and lower layers free of an upward dependency. Share capability formatting in `blaze-own` or decouple test-only callers (`blaze-own` 2, `blaze-mem` 3). Rewrite all six generated-source sites in `crates/blaze-bstd-convert/src/sm_compiler/emit.rs` (L598, L601, L612, L614, L783) and `crates/blaze-bstd-convert/src/rewrite/rules.rs` (L1037) before deleting `format_in!` and its re-exports.

### Track 5 — Split `blaze-cli` along dependency boundaries

`crates/blaze-cli/src` contains 360 Rust files and 432,595 LOC, including 12 files / 21,023 LOC in `crates/blaze-cli/src/build/`. Internal `use` imports appear in 349 files. The package has 68 normal dependencies and 11 development dependencies, 73 distinct.

| Largest files | LOC | Next largest | LOC |
|---|---:|---|---:|
| `engine_check.rs` | 21,100 | `engine_heads.rs` | 7,523 |
| `engine_bodies.rs` | 16,396 | `run_parent.rs` | 7,089 |
| `own_process.rs` | 10,912 | `run_ids.rs` | 6,857 |
| `native_module_compile.rs` | 10,779 | `prebuilt_run.rs` | 6,372 |
| `test_drive.rs` | 8,635 | `test_cache.rs` | 6,150 |
| `engine_answer.rs` | 7,836 | `engine_names.rs` | 6,143 |

**5A. Extract contracts before moving files.** Separate `env_var`, `CliError` and `Flags` in `crates/blaze-cli/src/main.rs` (L280, L302, L624). Remove module-path coupling in `crates/blaze-cli/src/build_id_graph.rs` (L47–56) and `main.rs` (L141–154). Cut the following cycles at their shared data boundaries.

- `store/published.rs` ↔ `test_cache.rs` (the return edge reaches the store through `plain_place` and `roots`)
- `source_io.rs` ↔ `launcher_stub.rs`
- `pgo_guard` ↔ `pgo_store` ↔ `pgo_sketch`
- `engine_bodies` ↔ `engine_body_plan`
- `engine_answer` ↔ `engine_answer_rows`

**5B. Extract bottom-up.** Arrows point to dependencies. Keep `crates/blaze-cli` as a thin binary entry. The eight planned packages form this DAG.

- `crates/blaze-cli` → `crates/blaze-cli-cmd` → {`crates/blaze-cli-test`, `crates/blaze-cli-exec`, `crates/blaze-cli-engine`}
- `crates/blaze-cli-test` → `crates/blaze-cli-exec` → `crates/blaze-cli-engine` → `crates/blaze-cli-plan` → `crates/blaze-cli-source` → `crates/blaze-cli-store` → `crates/blaze-cli-core`

Prepare independent modules in parallel and integrate each layer after its dependencies. The CLI package owns 684/1,464 `format_in!` calls, 1,739/2,762 `std::vec::Vec` matches and 821/2,965 stored-vector candidates. Each destination owner applies Tracks 2 and 4 to its own files after the moves.

### Track 6 — Give compatible sysroot providers one world identity

`LangTwice { name: "blaze_drop_with" }` detects two identities. The only production `#[blaze::drop_with]` declaration is in `crates/blaze-own/src/brand.rs` (L183–184). `crates/blaze-scope/src/task/lower.rs` (L3699–3701) emits `LangSrc { name: "blaze_drop_with", .. }`.

`crates/blaze-ladder/src/front2/index.rs` defines `LangTwice` (L35) and raises it in `collect_source_langs` (L76–93) and `Index::new` (L361, L385–386). It surfaces in `crates/blaze-cli/src/engine_head_consts.rs` (L154–155), `crates/blaze-cli/src/engine_heads.rs` (L6191) and `crates/blaze-cli/src/engine_bodies.rs` (L11383).

The sysroot loads `blaze-own` transitively through `Role::Bstd` in `crates/blaze-cli-source/src/toolchain/cut.rs` (L1004–1187) → `crates/blaze-std/Cargo.toml` (L58) → `crates/blaze-scope/src/units.rs` (L409–627). An external workspace depending on a public `blaze-*` package can also bring the same provider into scope as a non-member.

`lang_places_of` in `crates/blaze-cli/src/front_load.rs` (L274–315) shadows pinned `blaze-own`, `blaze-machine` and `blaze-std` only when `list.member_package(at) == Some(*package)`. The lookup in `crates/blaze-world/src/crate_list.rs` (L1108–1109) returns `None` for non-member `Place::Path` and `Place::Pack` entries (`crates/blaze-world/src/list.rs`, L765–767). When both reach the index, a single declaration appears twice.

**Fix during world assembly.** In `crates/blaze-world/src/list.rs` (L383–550, L611–897) and `crates/blaze-world/src/crate_list.rs` (L285–287, L1108–1109), verify package, library, side, source, target, features and ABI before redirecting compatible toolchain and dependency edges to one canonical identity. Delete the CLI shadowing branch. Prove path and pack convergence and retain the `front_load.rs` conflict tests (L3511–3608) for unrelated packages and same-side duplicates. Keep the index diagnostic intact.

### Track 7 — Separate runtime capabilities from intrinsic effects

**Final edition contract.** Each requirement has one representation.

| Syntax | Meaning | Representation |
|---|---|---|
| `using (...)` | Runtime authority only — `alloc`, `fs`, `net`, `clock`, `out`, `env`, `rand`, `cx`, trait witnesses | Register-passed handles rebindable via `with` |
| `/ { ... }` | Intrinsic effects only — `panic`, `block`, `diverge`, `state`, `suspend`, `device`, `convergent` | Compile-time `FnHeader` bits, zero runtime bytes |
| No `using` | No external authority | A function that needs a handle names it |
| No row | In `blaze-2027`, the effects are [inferred](plan/design/look-change-keep.md#6-effects) and `blaze sig` prints them. In `blaze-2026.11`, every effect but `panic` is allowed | The settled row of the body and all it calls |
| `/ {}` | A promise of no intrinsic effect | Checked against the settled row |

Rows form a join-semilattice under union. Widen freely when `e1 ⊆ e2` and abstract over a row with `/ e`. Replace `! {..}` and `#[blaze::expect(..)]`. Delete `ALLOC`, `FS` and `NET` from `EffectSet` in `crates/blaze-ty/src/effect_ty.rs` (L44–108). External authority flows exclusively through `using`. A function can require a handle and independently declare intrinsic effects.

**7A. Hold every written row, and infer the rest.** An omitted row is never read as `/ {}`: steps 2 and 4 below, which say so, are superseded. `crates/blaze-effects` has 8 files / 6,223 LOC including its manifest. It scans AIR (`scan.rs`, 2,064 LOC), solves an interprocedural fixpoint (`solve.rs`, 518 LOC) and judges bounds (`check.rs`, 239 LOC). It references neither `BlazeEdition` nor `closed_effects_by_default`. Today `#[blaze::pure]` admits `PURE_BOUND = PANIC | ALLOC | DIVERGE` while `pure fn` and `! {}` require `PURE = ∅`. Of 11 `closed_effects_by_default` matches under `crates/`, only `crates/blaze-typeck/src/rules/compute_contracts.rs` invokes it in production.

1. Parse `/ {..}` in `crates/parser/src/grammar/items.rs` (L626–838) and `crates/parser/src/grammar/types.rs` (L84, L537). Carry rows through `crates/blaze-zir/src/body/machine.rs` (L1020–5331).
2. Under `forces_explicit_effects()`, replace the unmarked `FnHeader` default `HOST_ALL` in `crates/blaze-ty/src/tys.rs` (L289–304) with the empty row. Wire subset checks into function-pointer coercion. `fn_ptr_coerces` in `effect_ty.rs` (L737–751) has zero external callers.
3. Align `blaze-effects` marks, facts and judgment with the same bound. Carry it through ladder heads and cached head records. Close both fast paths that skip unmarked bodies when generic bounds require no check in `crates/blaze-ladder/src/front2/project.rs` (L3147–3181) and `crates/blaze-ladder/src/front2/effects_driver.rs` (L1418–1438).
4. Unify contract computation, purity and capability checking in `blaze-typeck`. `check_blaze_pure` in `crates/blaze-typeck/src/rules/pure_inline.rs` (L210–299) has no live production caller. Require identical judgments for explicit empty and omitted rows, including indirect calls and cached bodies.

**7B. Close ambient authority in `crates/blaze-std/src/`.** Mint authority at native entry and pass narrowed handles to the following consumers.

| Allocation escape | Inventory |
|---|---|
| `SharedAlloc::global()` | 8 calls in `io/native_in.rs`, `rt.rs`, `procs/hermetic.rs`, `procs/hermetic/landlock.rs`, `procs/hermetic/inode_record.rs` |
| Explicit `Global` | 18 non-test sites in `rt.rs` (1) and `task/threads.rs` (17) |
| `process_heap` | One `Heap::process()` root in `entry.rs` (L44–45), 10 call sites |
| Implicit `Arc::new` / `Rc::new` | 16 non-test sites. Audit 67 `use alloc::` lines across 53 non-test files and optional `bridge.rs` (`StdHeap` / `STD_HEAP`) |

The 12 public OS entry points are `Io::native`, `rt::run`, `rt::launch`, `start_block`, `run_io` (with internal `run_io_with`), `probe_dir_caps`, `MappedFileIo::open_or_create`, `DirectIo::open_file`, `DirectIo::open_block_device`, `probe_fast_datapath`, `HostLdCaps::detect` and `sampler::linux::install`.

Prevent authority widening through `RootReader::new`, `Io::beside`, Landlock `open_input` (12 calls) and `link_target` (3 calls). Trace the nine re-exported filesystem APIs from `crates/blaze-sys/src/bulk_io/` to driver sinks in `rt.rs`, `native.rs`, `rt/launch.rs`, `rt/block.rs`, `rt/image.rs` and `rt/tty.rs`. Verify that a caller missing a handle cannot acquire it through any of these paths.

### Track 8 — First-Principles LLM Edition Rules & Reversals

The last of the 8 tracks sets five rules for `blaze-2026.11` and later.

1. **One canonical way per concept** (`forces_single_canonical_syntax`). Reverse three earlier choices.
   - **8A. Syntax.** Keep inferred `.Variant` and `.{ field: value }`: they take the type expected at that place and search no other. Replace Elvis `?:` with `Option`/`Result` combinators or `match`, and `f"..."` interpolation with the single macro-free `bstd::fmt::format`/`println` API. Remove the old forms. Keep `|>` and postfix `.match`.
   - **8B. Effects.** Once 7A wires `/` and pure-by-default functions, delete and ban `#[blaze::pure]`, `#[blaze::noalloc]`, `#[blaze::nopanic]`, `#[blaze::nonblocking]`, `#[blaze::expect(..)]` and `! {..}`.
   - **8C. Containers.** Port callers to one family (`bstd::Vec`, `bstd::Box`, `bstd::Soa`). Delete `ABox`, `CapVec` and `blaze_own::Vec<T, A>` with Track 2 and `LinearGuard` with 1B.
2. **Check integer arithmetic** (`forces_checked_arith`). In debug and release, prove that integer `+`, `-` and `*` stay in range with `T is lo..=hi` or check at runtime and trap on overflow. Require explicit `.wrapping_*` or `.saturating_*` for those behaviors.
3. **Name ambiguous arguments** (`forces_named_ambiguous_args`). Require argument names when two or more adjacent parameters share a type.
4. **Ban glob imports** (`denies_glob_imports`). Reject `use foo::*` outside the edition prelude.
5. **Show the cause and repair** (`forces_witness_diagnostics`). Include a typed witness and a machine-applicable fix in diagnostics by default.

## Execution DAG and file ownership

Arrows here mean “unblocks”. Wave 0 can land immediately with zero Stage-1 changes. `HC13` gates Wave 1 independently. Only 5B also needs the Wave 0 handoffs. Start each later node as soon as its incoming edges are satisfied.

```mermaid
flowchart TD
  subgraph W0["Wave 0 · pre-HC13"]
    D["6 · Canonical sysroot providers"]
    C["5A · CLI core contracts and cycle cuts"]
  end
  H{"HC13 · Live Stage-3 compiler pinned"}
  subgraph W1["Wave 1 · Parallel compiler and CLI work"]
    A["1A · Checked lexical DropWith"]
    T["3A · Type-position evaluation"]
    N["4A · Native main and tests"]
    E["7A · Intrinsic rows and pure defaults"]
    S["5B · Extract CLI layers bottom-up"]
  end
  H --> A & T & N & E & S
  subgraph W8["Track 8 · Parallel with Waves 1 and 2"]
    X["8A · Reverse syntax, ban globs, require named arguments, checked arithmetic and witness diagnostics"]
    Y["8B · Delete effect attributes and legacy rows"]
  end
  H --> X
  E --> Y
  C --> S
  D -->|release front_load.rs| S
  subgraph W2["Wave 2 · Prelude and caller migration"]
    V["2 + 8C · Replace legacy containers · 2,965 candidates and 3,028 qualified matches"]
    G["1B + 8C · Remove 8,210 LinearGuard and 5,896 GuardedVec matches"]
    M["4B · 1,464 calls and 6 emitters · 16 exports to zero"]
    R["7B · Close allocator escapes and 12 OS entry points"]
  end
  A & S --> V
  N --> V
  A & V --> G
  N & T & S --> M
  E & N --> R
  M --> R
  V --> R
  subgraph W3["Wave 3 · Optional independent cleanup"]
    I["3B · Invert the full consteval DAG"]
    P["Retire generators · 312 type-emitting sites including 4B"]
  end
  T --> I
  T --> P
  V & G & R --> P
  M -->|packed flags accounted for| P
```

### File-disjoint ownership

Each row has one writer per file. Paths within a named crate are relative to its `src` directory. A handoff transfers the whole file. Other tracks supply interface requirements and tests to the writer.

| Owner | Exclusive files or module boundary | Handoff |
|---|---|---|
| 6 | `blaze-world` — `list.rs`, `crate_list.rs`. `blaze-cli` — `front_load.rs` | Release the CLI file to 5B after path, pack and conflict tests |
| 5A | `blaze-cli` — `main.rs`, `build_id_graph.rs`, `store/published.rs`, `test_cache.rs`, `source_io.rs`, `launcher_stub.rs`, `pgo_guard.rs`, `pgo_store.rs`, `pgo_sketch.rs`, `engine_bodies.rs`, `engine_body_plan.rs`, `engine_answer.rs`, `engine_answer_rows.rs` and the core contracts | Freeze interfaces for 5B. Leave `front_load.rs` to 6 |
| 1A | `blaze-borrow` lowering, ladder `front2/drop_with.rs`, `blaze-typeck` — `columns.rs`, `rules/writeback.rs`, `checked_record.rs`. `blaze-build` — `body_lower.rs`, `body_lower/expr.rs`, `drop_lower.rs`, `body_layout.rs`, `lower_lir.rs`. Stage-0 C files in Track 1 | Own build-side edits requested by 4A. Pass teardown guarantees to 2 and 1B |
| 3A | `blaze-comptime`, `blaze-consteval` — `comptime_types.rs`, `blaze-typeck` — `rules/comptime_types.rs`, `blaze-build` — `comptime_type.rs`, ladder nominal fixture | Supply typed evaluation to 4B and Wave 3 |
| 4A | `blaze-scope` — `task/lower.rs`, `tests_record.rs`. `blaze-ladder` — `front2/program/run_entry.rs` | Reuse 1A and 7A interfaces. Release `task/lower.rs` to 2 before prelude edits |
| 7A | `parser` — `grammar/items.rs`, `grammar/types.rs`. `blaze-ty` — `effect_ty.rs`, `tys.rs`. `blaze-effects` — `marks.rs`, `check.rs`, `facts.rs`, `scan.rs`, `solve.rs`. Ladder `front2` — `heads.rs`, `head_record.rs`, `project.rs`, `effects_driver.rs`. `blaze-typeck` rules — `compute_contracts.rs`, `pure_inline.rs`, `using_regions.rs` | Sole writer of `crates/blaze-typeck/src/world.rs` and `crates/blaze-zir/src/body/machine.rs` for 1A, 3A, 4A and 7A |
| 5B | All files under `crates/blaze-cli/src` after 5A and 6, plus the seven remaining destination crates in Track 5 | Assign each source file to one destination before moves. Destination owners integrate 2, 1B and 4B |
| 2 | `blaze-unit-graph` — `implicit.rs`, `blaze-scope` — `graph.rs`, `resolve.rs`, `task/lower.rs` after 4A, `blaze-std` — `lib.rs`, `crates/blaze-own/src/vec.rs` | Own prelude and re-export edits for 4B. Finish `lib.rs` before 7B. Release converted callers to 1B |
| 1B | `blaze-own` — `brand.rs`, `crates/blaze-lir/src/lib.rs`, `guarded.rs` in the six other wrapper crates and bfind from Track 1 | Remove definitions after callers no longer need them |
| 4B | `blaze-std` — `entry.rs`, `simtest/granted.rs`, other Track 4 export files and `fmt.rs`, `blaze-own` — `macros.rs`, `blaze-mem` re-exports and both converter files | Before 7B, update the heap root in `entry.rs` and both `process_heap()` calls in `simtest/granted.rs` (L678, L776). Release `view.rs` after packed flags |
| 7B | `blaze-std` allocation and OS files in Track 7 except `entry.rs`, `simtest/granted.rs` and `lib.rs`, plus `blaze-sys` bulk I/O | Wait for 4B to finish the entry and simulation changes and for 2 to finish the prelude changes |
| 8A | Expression grammar, import checks, argument checks, checked arithmetic and diagnostic fixes outside files assigned above | Route shared lowering through 1A and 7A, prelude resolution through 2 and formatting through 4B |
| 8B | Legacy effect syntax and attribute handling in files released by 7A | Take ownership after intrinsic rows and pure defaults work |
| 8C | Track 2 owns container definitions and callers. 1B owns guard deletion | Use the existing 2 to 1B handoff |
| 3B / generators | 3B owns evaluator dependencies and shared IR after 3A. Generator owners take remaining macro definitions and callers after 3A and all of Wave 2 (2, 1B, 4B and 7B) | Exclude sites retired by 4B. Route evaluator edits through 3B |

For overlapping caller inventories, the destination CLI owner has first claim, then the named file owner above. Assign any remaining shared caller once in the order 2, 1B, 4B, 7B, 8A, 8B. That writer applies all applicable changes in dependency order. Keep independent files parallel. Before deleting a definition, check both source callers and generated output, then verify the Stage-1 closure and the pinned compiler agree on the new defaults.
