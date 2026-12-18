---
status: plan
summary: "Codex first-principles audit of origin/main: Top 10 highest-ROI unfinished speedups, bug-class eliminations, monolith deletions, and bstd zero-macro wins with verified file:line anchors and file-disjoint parallel worker lanes."
date: 2026-12-18
phase: unstarted
---

# Codex Top-10 Highest-ROI Unfinished Wins

Read-only first-principles audit of public `indexable-inc/blaze` at `origin/main` (`79c374cc60`) conducted via two disjoint Codex (`gpt-6.3-astra`, `medium`) passes across `crates/` (262 crate manifests) and `scripts/`, incorporating the landed H594/H596/H597/H598/H599 commits (`#4486`–`#4490`).

**Measurement discipline.** No builds, tests, or timings were executed during this read-only audit. Items marked `🚨 >50% candidate` identify provably superlinear or redundant work on named scaling workloads whose actual elapsed savings must be verified under paired AB/BA execution measurements before awarding a measured `🚨 >50%` whole-build or `🔅 <100 ms` 1-edit label.

## Audit baseline (`79c374cc60`)

| Metric | Verified value |
| --- | ---: |
| Immediate `crates/*/Cargo.toml` manifests (incl. workspace exclusions) | 262 |
| Immediate `crates/*/Cargo.toml` + `scripts/Cargo.toml` (excl. `scripts-release/`) | 263 |
| `crates/blaze-cli` Rust LOC (total / `src/` only) | 428,251 / 369,862 |
| `crates/blaze-ladder` Rust LOC (total) | 386,021 |
| `crates/blaze-std/src` remaining `macro_rules!` definitions | 6 |
| `crates/blaze-typeck` `Limit::Steps` textual matches (incl. tests) | 218 lines / 45 files |

## Top-10 ranked summary (100% file-disjoint lanes)

Ranks 1–8 and 10 target live production paths (while Rank 9 deletes dead persistence machinery from `blaze-cli`), and every lane in Ranks 1–10 owns a strictly pairwise-disjoint set of files so the coordinator can spawn all 10 parallel Codex workers simultaneously with zero merge conflicts.

| Rank | Win | Pillar | Potential / Impact | Primary payoff |
| ---: | --- | --- | --- | --- |
| 1 | Demand-driven transitive `code_id` | Speedup + Bug-Class | `🚨 >50%` candidate (incremental closure) | Eliminates per-request closure rebuilds and unobservable empty-module invalidation |
| 2 | Dirty-only scope cell publication | Speedup (`<100 ms` 1-edit) | `🚨 >50%` candidate (1-edit publication) | Eliminates `Omega(S) + O(R log R)` whole-crate scope cell rebuilds |
| 3 | Live-edge obligation scheduling in `blaze-solve` | Speedup (Typeck / solve) | `🚨 >50%` candidate (staggered wide goals) | Eliminates `N(N+1)/2` subscriptions (`N(N-1)/2` stale entries) on shrinking variable sets |
| 4 | Resumable trait construction at blocked member | Speedup (Cold frontend) | `🚨 >50%` candidate (retry-heavy traits) | Eliminates `M(R + 1)` member re-enumeration under `NeedsMet::First` |
| 5 | Single-pass OSR liveness in fast JIT emission | Speedup (Fast JIT backend) | `🚨 >50%` candidate (loop-heavy JIT) | Eliminates worst-case `O(HB)` clears and `O(H(B+E))` floods in `plan_osr_loops` |
| 6 | Typed traversal work accounting replacing `Limit(Steps)` | Bug-Class | Splits core catch-all (218 textual matches incl. tests) | Separates frame-pop, representation, unique-node, and edge limits |
| 7 | Total fail-closed `DropWith` resolution | Bug-Class + PL | Eliminates silent `Err -> None` drops | Removes artificial 16-param / 8-delegate / depth-8 caps and false absences |
| 8 | Linear CAS durability state machine & inverted reachability | Bug-Class + Speedup | `🚨 >50%` candidate (disjoint-root commits) + formal safety | Consumes matched completions linearly and indexes live reachability by digest |
| 9 | Delete unused CLI segmented-rows persistence | Subtraction | ~1,500–2,000 net LOC deleted | Cuts dead parallel persistence from the 428k LOC `blaze-cli` monolith |
| 10 | Retire 4 of the last 6 `macro_rules!` in `bstd` | PL / `bstd` Leverage | Deletes `path!`/`var!`; replaces assert macros | Ships zero-macro APIs + lint/converter fixes (external assert callers follow) |

---

## 1. Demand-driven transitive `code_id`

**Pillar:** Speedup + Bug-Class · **Potential:** `🚨 >50%` candidate (incremental closure & invalidation)

**Verified anchors**
- `crates/blaze-ladder/src/front2/consts.rs:1666` and `crates/blaze-ladder/src/front2/consts.rs:1674` — `transitive_code_id` delegates to `linked_code_id`.
- `crates/blaze-ladder/src/front2/code_id.rs:57`, `crates/blaze-ladder/src/front2/code_id.rs:93`, and `crates/blaze-ladder/src/front2/code_id.rs:115-125` — `linked_code_id` reconstructs the linked closure, enumerates its crates, and builds digest rows per request.
- `crates/blaze-ladder/src/front2/code_id.rs:155`, `crates/blaze-ladder/src/front2/code_id.rs:202-205`, and `crates/blaze-ladder/src/front2/code_id.rs:918` — `source_digest` hashes files/expansion inputs; `source_identity_requires_a_complete_inventory_and_covers_empty_modules` explicitly locks in changing a comment in an empty module to alter behavior identity.
- `crates/blaze-consteval/src/code_id.rs:684` and `crates/blaze-consteval/src/code_id.rs:709` — `CrateInputs::digested_file` and `closure`.
- `crates/blaze-bootstrap/src/front.rs:2199` and `crates/blaze-bootstrap/src/front.rs:2226` — `reflected_id` uses the same closure primitive.

**Root cause.** Individual unit inputs are cached, yet every request reconstructs the linked crate closure (`R x C` reached-unit visits for `R` requests across `C`-unit closures, plus workspace-wide crate-slot initialization/scans and dependency-edge visits inside `linked_code_id`). Worse, behavior identity depends on crate source inventory outside the reachable computation — even a comment edit in an empty module invalidates downstream `code_id` consumers, breaking partition-invariance and warm-edit reuse.

**2040 fix.** Build one canonical graph of resolved semantic reads where vertices are instantiated producers and edges are actual callee, type, impl, cfg, expansion, and host-input dependencies. Condense recursive SCCs and hash each component once. Separate source-inventory authentication from behavior identity, requiring complete negative lookup evidence before reuse while preserving source/location edges only when actually observed.

**Parallel worker lane spec (exclusive ownership)**
```text
crates/blaze-ladder/src/front2/code_id.rs
crates/blaze-ladder/src/front2/consts.rs
crates/blaze-consteval/src/code_id.rs
crates/blaze-bootstrap/src/front.rs
```

**Verification oracle.** Extend `crates/blaze-ladder/src/front2/code_id.rs:810` (`unreached_sibling_edit_does_not_change_root_code_id`) and `crates/blaze-ladder/src/front2/code_id.rs:918`. Require both frontends to preserve behavior IDs across unobservable sibling/empty-module edits, change IDs on reachable transitive edits, refuse incomplete inventories, and hold warmed per-producer work `O(1)` when unrelated units scale `10 -> 100`.

---

## 2. Dirty-only scope cell publication

**Pillar:** Speedup (`🔅 <100 ms` 1-edit latency) · **Potential:** `🚨 >50%` candidate (1-edit scope publication)

**Verified anchors**
- `crates/blaze-cli/src/names.rs:1382`, `crates/blaze-cli/src/names.rs:1532`, and `crates/blaze-cli/src/names.rs:1607` — `scope_record_with_scratch` invokes `crate_table` at both publication sites.
- `crates/blaze-scope/src/names_cells.rs:645`, `crates/blaze-scope/src/names_cells.rs:876`, and `crates/blaze-scope/src/names_cells.rs:898` — `whole_digest`, `crate_table`, and `table`.
- `crates/blaze-scope/src/names_cells.rs:915-924`, `crates/blaze-scope/src/names_cells.rs:1042`, and `crates/blaze-scope/src/names_cells.rs:1057-1068` — whole-section hashing, item/binding population scans, and `encode_rows` sorting/emission.
- `crates/blaze-cli-records/src/sections.rs:260` — `cell_of`, the consumer lookup boundary.

**Root cause.** Fine-grained dependency cells exist, yet publishing a single changed binding rebuilds the entire crate's cell table: `Omega(S)` hashing over `S` whole-section bytes, full item/binding enumeration, `O(R log R)` sorting, and `32R` encoded row bytes (16-byte key + 16-byte digest per row). Single-function edit latency scales with crate size instead of changed items.

**2040 fix.** Replace the flat rebuilt table with a persistent radix directory keyed by the existing 128-bit cell keys, structurally sharing unchanged internal nodes and leaves across generations. Emit dirty cells (including tombstones and aggregate dependency updates) directly alongside semantic diffs, carry verified section digests from encoding into publication, and flip the directory root atomically.

**Parallel worker lane spec (exclusive ownership)**
```text
crates/blaze-cli/src/names.rs
crates/blaze-scope/src/names_cells.rs
crates/blaze-scope/src/tests/names_cells.rs
crates/blaze-cli-records/src/sections.rs
```

**Verification oracle.** Extend `crates/blaze-scope/src/tests/names_cells.rs:283` (`a_private_fn_added_moves_its_own_binding_cell_alone`). Assert bit-for-bit lookup/absence equivalence against full reconstruction, zero unchanged-section hashing, and `O(dirty)` directory writes as untouched siblings scale `10 -> 100`.

---

## 3. Live-edge obligation scheduling in `blaze-solve`

**Pillar:** Speedup (Typeck / trait solver) · **Potential:** `🚨 >50%` candidate (staggered wide obligations)

**Verified anchors**
- `crates/blaze-typeck/src/infer/mod.rs:2248` and `crates/blaze-typeck/src/infer/mod.rs:2291` — `fulfill_pending` drives the persistent fulfillment solver on non-cached typechecks with pending obligations (structural cache hits and empty obligation lists bypass solver selection at `crates/blaze-typeck/src/infer/mod.rs:2231-2234` and `crates/blaze-typeck/src/infer/mod.rs:2281-2291`).
- `crates/blaze-solve/src/fulfill.rs:172-190` and `crates/blaze-solve/src/fulfill.rs:219-229` — `stalled_on` rediscovers unresolved variables and `wait` appends stamped subscription triples.
- `crates/blaze-solve/src/fulfill.rs:235-269`, `crates/blaze-solve/src/fulfill.rs:299`, and `crates/blaze-solve/src/fulfill.rs:330-345` — `wake` walks stale generational chains and `select_from_opt` re-registers remaining ambiguity.
- `crates/blaze-solve/src/tests/mod.rs:321` — `fulfill_wake_equals_rescan`.

**Root cause.** Generational stamps invalidate obsolete subscriptions logically without reclaiming storage, so wake walks traverse stale entries. When an ambiguous obligation repeatedly stalls as `N` independent variables bind one by one (shrinking unresolved sets `N, N-1, ..., 1`), re-registration appends `N(N+1)/2` subscriptions (5,050 entries at `N=100` for at most 100 simultaneously live dependencies, compared to 100 for a single wait).

**2040 fix.** Represent pending obligations and unresolved inference variables as a bidirectional graph of live edges. Binding a variable consumes its incident edges directly, substitution exposes newly revealed dependencies incrementally, and a deduplicated ready queue schedules woken goals. Restore graph edges on solver rollback via a compact transaction log while keeping a separate evaluation budget for legitimately difficult trait goals.

**Parallel worker lane spec (exclusive ownership)**
```text
crates/blaze-solve/src/fulfill.rs
crates/blaze-solve/src/tests/mod.rs
```

**Verification oracle.** Extend `crates/blaze-solve/src/tests/mod.rs:321` (`fulfill_wake_equals_rescan`) with staggered wide obligations (`N = 10 -> 100`). Assert identical final states and reads, peak live subscriptions `<= N`, `N` consumed edges on scalar-binding sequences, and preservation of `crates/blaze-solve/src/fulfill.rs:373` (`wake_retries_stopped_obligation_and_keeps_tail`) and `crates/blaze-solve/src/fulfill.rs:395` (`wake_walk_visits_shared_subterms_once`).

---

## 4. Resume suspended trait construction at the blocked member

**Pillar:** Speedup (Cold frontend) · **Potential:** `🚨 >50%` candidate (retry-heavy trait head construction)

**Verified anchors**
- `crates/blaze-cli/src/engine_bodies.rs:11335` and `crates/blaze-cli/src/engine_bodies.rs:11682` — `run_stretch_with` selects `NeedsMet::First`.
- `crates/blaze-ladder/src/front2/heads.rs:4295` and `crates/blaze-ladder/src/front2/heads.rs:4897-4916` — `HeadFrame` and `members` (allocates and enumerates the full member vector).
- `crates/blaze-ladder/src/front2/heads.rs:7826`, `crates/blaze-ladder/src/front2/heads.rs:7976-7997`, and `crates/blaze-ladder/src/front2/heads.rs:8036-8037` — `Store::trait_members` reconstructs the full `members` vector and replays the prefix on every retry reaching member enumeration.
- `crates/blaze-ladder/src/front2/heads.rs:5098-5103` — documented cycle on `clap`/`core::iter` preventing a global flip to `NeedsMet::All`.

**Root cause.** Although line 7994 skips lowering already-filed functions (and `heads.rs:7833` can suspend before enumeration), every suspension retry under `NeedsMet::First` that reaches member enumeration re-allocates and re-enumerates all `M` trait members, then rescans the visited prefix and recovers its member keys. Across `R` retries reaching member enumeration, enumeration alone costs `M(R + 1)` — quadratic when successive members discover new dependencies.

**2040 fix.** Store an explicit continuation inside `HeadFrame` holding the enumerated member sequence, cursor index, partial declarations, blocking dependency witness, and unresolved signature. Resume directly at the blocked member once the dependency resolves, preserving `NeedsMet::First` discovery order and invalidating the continuation only if the trait's source identity changes.

**Parallel worker lane spec (exclusive ownership)**
```text
crates/blaze-ladder/src/front2/heads.rs
crates/blaze-ladder/src/front2/tables/head_tests.rs
crates/blaze-ladder/tests/front2_tables_cost.rs
```

**Verification oracle.** Extend `crates/blaze-ladder/src/front2/tables/head_tests.rs:1330` (`traits_naming_each_other_are_made_under_both_strategies`) and `crates/blaze-ladder/tests/front2_tables_cost.rs:503` (`cost_of_one_body`). Assert identical filed heads/reads/diagnostics, a single member enumeration across `Want::Members` retries (`heads.rs:7517` and `heads.rs:7709` independently enumerate members), `alpha <= 1.15` across `10 -> 100` independently blocked members, and add a dedicated regression test covering the documented `clap`/`core::iter` cycle (`crates/blaze-ladder/src/front2/heads.rs:5098-5102`).

---

## 5. Single-pass OSR liveness in fast JIT emission

**Pillar:** Speedup (Default JIT backend) · **Potential:** `🚨 >50%` candidate (loop-heavy fast JIT functions)

**Verified anchors**
- `crates/blaze-emit/src/opt/mod.rs:2890`, `crates/blaze-emit/src/opt/mod.rs:2960-2967`, and `crates/blaze-emit/src/opt/mod.rs:2981` — `try_emit_opt_a64_core` runs OSR planning on the default fast `GotSlot` JIT path (non-SFI).
- `crates/blaze-emit/src/opt/misel.rs:93`, `crates/blaze-emit/src/opt/misel.rs:274-276`, and `crates/blaze-emit/src/opt/misel.rs:363` — `OSR_MAX_LIVE = 128`, `default_emit_osr_polls`.
- `crates/blaze-emit/src/opt/misel.rs:12065`, `crates/blaze-emit/src/opt/misel.rs:12176`, `crates/blaze-emit/src/opt/misel.rs:12236`, and `crates/blaze-emit/src/opt/misel.rs:12441` — `plan_osr_loops` and `select_mfunc_ssa`.
- `crates/blaze-lir/src/loop_entry.rs:167` — `entry_variant` consuming OSR loop entry layouts.

**Root cause.** On qualifying functions (excluding dynamic frames, variadic/single-block functions, entry headers, and certain entry-reaching loops), `plan_osr_loops` repeats per processed loop header: clearing previously reached entries in a block-sized reachability vector (`crates/blaze-emit/src/opt/misel.rs:12112-12117`, worst-case `O(HB)` when loops overlap or share downstream blocks, though disjoint loops can cost `O(B)` total), flooding reachable successors (worst-case `O(H(B + E))` over `E` CFG edges), scanning instructions in reached blocks, sorting/deduping live keys, and only then enforcing `OSR_MAX_LIVE = 128`. Sequential loops trigger triangular downstream instruction re-scans on the default JIT compilation path.

**2040 fix.** Replace per-header flooding with one backward SSA dataflow pass per function over shared CFG facts. Compute header parameters, externally defined live values, enclosing values, and referenced slots once, emit validated OSR entry descriptors shared directly with `entry_variant`, and enforce `OSR_MAX_LIVE` after definition kills.

**Parallel worker lane spec (exclusive ownership)**
```text
crates/blaze-emit/src/opt/misel.rs
crates/blaze-lir/src/loop_entry.rs
```

**Verification oracle.** Extend `crates/blaze-emit/src/opt/misel.rs:21569` (`misel_fast_jit_emits_osr_backedge_poll_and_loop_live_map_and_seals`). Assert exact eligibility and live-map equivalence against the legacy oracle across nested loops, early exits, header params, and dynamic frames, with scaling exponent `<= 1.15` across `10 -> 100` sequential loops at fixed live width.

---

## 6. Typed traversal work accounting replacing overloaded `Limit(Steps)`

**Pillar:** Bug-Class Elimination · **Impact:** Splits the overloaded `Limit::Steps` core (218 textual matches across 45 files, including test assertions)

**Verified anchors**
- `crates/blaze-typeck/src/error.rs:14-18` — `Limit::Steps` documented solely as frame-pop exhaustion.
- `crates/blaze-typeck/src/machine.rs:553` and `crates/blaze-typeck/src/machine.rs:1291-1297` — `MAX_TYPE_STEPS = 1 << 20` and `Machine::run` enforcing `16 * nodes + 1040`.
- `crates/blaze-typeck/src/machine.rs:2649-2659` — `Machine::why_chain` misreports failed representation conversions as `Limit::Steps`.
- `crates/blaze-typeck/src/stalled.rs:236`, `crates/blaze-typeck/src/stalled.rs:251`, and `crates/blaze-typeck/src/stalled.rs:275-278` — `decide` decrements `remaining` *before* checking whether a portable type was already visited/verified.
- `crates/blaze-world/src/crate_list.rs:392` — the sole `encode_tables` definition in `crates/` (returns `ListError`, confirming `encode_tables` alone cannot identify which `blaze-typeck` traversal tripped `Limit(Steps)`).

**Root cause.** One catch-all `Limit::Steps` variant masks completely different failure classes (machine frame pops, column representation overflow, and shared-DAG edge fan-in). Worse, `stalled.rs:275` charges every repeated incoming edge against traversal fuel before deduping visited nodes, so a small DAG with high sharing exhausts fuel prematurely.

**2040 fix.** Replace bare `remaining` counters in the core machine and stalled-type traversals with typed traversal-budget states carrying owner, phase, current node, and distinct limits for frame transitions, unique nodes, traversed edges, and representation capacity. Deduplicate visited nodes before charging unique-node work, report exact overflowing columns on representation overflow, and never mask root causes by blindly bumping global fuel. This lane establishes the typed variants and fixes the core `error.rs`/`machine.rs`/`stalled.rs` sites; mechanical adoption across the remaining files in `blaze-typeck` follows once the core error algebra lands.

**Parallel worker lane spec (exclusive ownership)**
```text
crates/blaze-typeck/src/error.rs
crates/blaze-typeck/src/machine.rs
crates/blaze-typeck/src/stalled.rs
crates/blaze-typeck/src/suite/coroutine/stalled.rs
```

**Verification oracle.** Extend `crates/blaze-typeck/src/suite/coroutine/stalled.rs:161` (`a_stalled_finding_chains_on_the_exact_interior`) with shared high-fan-in DAGs, repeated edges, and malformed conversions. Require distinct typed failure witnesses one unit below each bound, exact unique-node vs. edge counts, and unchanged diagnostics at adequate fuel.

---

## 7. Total fail-closed `DropWith` resolution

**Pillar:** Bug-Class Elimination + PL · **Impact:** Removes silent `Err -> None` teardown suppression and arbitrary caps

**Verified anchors**
- `crates/blaze-ladder/src/front2/drop_with.rs:24-33` — hardcoded caps: `MAX_IMPL_PARAMS = 16`, 8 delegates, delegation depth 8, type depth 64.
- `crates/blaze-ladder/src/front2/drop_with.rs:348` and `crates/blaze-ladder/src/front2/drop_with.rs:356-361` — `unify_pattern` returns `false` on depth exhaustion or missing substitution slot.
- `crates/blaze-ladder/src/front2/drop_with.rs:403` and `crates/blaze-ladder/src/front2/drop_with.rs:414-423` — `resolve_all_needs_depth` returns `Limit(Solver)` on depth > 8 and skips failed unifications.
- `crates/blaze-ladder/src/front2/drop_with.rs:811` and `crates/blaze-ladder/src/front2/drop_with.rs:841-845` — `g4_extract_pattern_supports_four_delegates` explicitly asserts 9 delegates fail during extraction as malformed.
- `crates/blaze-ladder/src/front2/borrow_linear.rs:261` and `crates/blaze-ladder/src/front2/borrow_linear.rs:275-276` — `LinearView::resolve_ty_in_work` silently maps any `Err` from `resolve_all_needs` to `None`.
- `crates/blaze-borrow/src/lower/linear.rs:248-255` — `LinearFacts::resolve_drop_with` interprets `None` as "not droppable."

**Root cause.** While malformed clauses and >8 delegates fail during extraction and propagate extraction errors, any error reaching `resolve_all_needs` (such as depth > 8 `Limit(Solver)`) collapses into `None` at `borrow_linear.rs:275`, making incomplete search indistinguishable from proven absence of a `DropWith` destructor (which can produce misleading `Dropped`/`Overwritten` diagnostics). Artificial fixed limits (16 params, 8 delegates, depth 8) also reject valid impl structures.

**2040 fix.** Replace fixed stack arrays and recursive depth caps with arena-backed substitution slices and tabled iterative resolution over canonical instantiated goals. Return a closed result algebra distinguishing `Resolved(plan)`, `ProvenAbsent`, `Ambiguous`, `MissingCapability`, `Malformed`, and `Exhausted`. Discharge linear obligations only after all structural children are accounted for, charging each capability once per outer destructor invocation.

**Parallel worker lane spec (exclusive ownership)**
```text
crates/blaze-ladder/src/front2/drop_with.rs
crates/blaze-ladder/src/front2/borrow_linear.rs
crates/blaze-ladder/tests/edition_2026_11/drop_with.rs
crates/blaze-borrow/src/lower/linear.rs
```

**Verification oracle.** Replace the 9-delegate refusal with a valid 9-delegate test, and extend `crates/blaze-ladder/tests/edition_2026_11/drop_with.rs:76` (`lexical_drop_uses_the_allocator_once`) with depth-9 delegation, moved/shadowed capabilities, and forced exhaustion. Assert either one valid teardown plan or a typed refusal — never a silent `None`.

---

## 8. Linear CAS durability state machine & inverted reachability index

**Pillar:** Bug-Class (Formal Storage Safety) + Speedup · **Potential:** `🚨 >50%` candidate (disjoint-root commits) + crash-protocol proof

**Verified anchors**
- `crates/blaze-core/src/lib.rs:2607-2610` and `crates/blaze-cas/src/plain/driven.rs:610` — `Completion` carries independently supplied `tag` and `done`, forwarded by `run_with_par`.
- `crates/blaze-cas/src/plain/core.rs:1064`, `crates/blaze-cas/src/plain/core.rs:14080`, and `crates/blaze-cas/src/plain/core.rs:14958-15023` — `PlainConfig::io` only tests failure variants (not matching op kind); `complete_flip_slot` accepts 4 op codes under one `Phase::Flipping` state and decrements a scalar retirement counter without consuming a unique outstanding index.
- `crates/blaze-cas/src/plain/core.rs:10148`, `crates/blaze-cas/src/plain/core.rs:10197`, and `crates/blaze-cas/src/plain/core.rs:10395-10405` — `reused_par` tests other live roots against `pending.keys()` (returning early at `crates/blaze-cas/src/plain/core.rs:10402-10404` when `pending` empties).
- `crates/blaze-cas/src/plain/sidecar.rs:935-942` — `may_contain_any_digest` executes `keys.any(|k| accel.may_contain(k))` (short-circuiting on a hit, but performing worst-case `R x P` probes when `R` unrelated roots have all-negative filters and `P` pending keys remain live).

**Root cause.** Two coupled `plain/core.rs` defects: (1) `Phase::Flipping` allows mismatched non-failure completions to advance `HEAD_SYNC -> RETIRE_FILE` and allows duplicate retirement completions of the same index to drain the counter; (2) live-root reuse checks invert the join direction, incurring worst-case `R x P` sidecar probes on disjoint-root commits where `R` unrelated roots have all-negative filters and `P` pending keys survive.

**2040 fix.** (1) Encode the flip protocol as a linear state machine `WritingSlot(idx) -> AwaitingHeadSync -> Retiring(outstanding_set) -> AwaitingUnlock -> Committed` where each completion is checked against expected op kind, generation, and unique outstanding index (preserving explicit nondurable mode as its own typed transition). (2) Maintain a generation-bound persistent reverse reachability map from content digest to certified live root/index witnesses, updated atomically with the manifest and falling back to exact traversal only on incomplete or corrupt coverage.

**Parallel worker lane spec (exclusive ownership)**
```text
crates/blaze-cas/src/plain/core.rs
crates/blaze-cas/src/plain/sidecar.rs
crates/blaze-cas/src/plain/tests.rs
crates/blaze-cas/src/plain/phase_commit_tests.rs
```

**Verification oracle.** Extend `crates/blaze-cas/src/plain/phase_commit_tests.rs:1048` (`barrier_ordered_commits_cut_full_syncs_and_survive_power_cuts_at_every_step`) with wrong-kind, replayed, stale, and reordered completions; extend `crates/blaze-cas/src/plain/tests.rs:5014` (`reused_semi_join_tracks_dead_resurrection_without_touching_live_roots`) across lease expiry, torn publication, and `10 -> 100` unrelated roots. Assert zero premature retire/unlock transitions, 100% crash durability, and `O(P)` probes independent of `R` whenever reverse-index coverage is complete and valid.

---

## 9. Delete unused CLI segmented-rows persistence

**Pillar:** Subtraction-First Deletion · **Impact:** ~1,500–2,000 net LOC deleted from `blaze-cli` (428k LOC monolith)

**Verified anchors**
- `crates/blaze-cli/src/engine_answer_rows.rs:314`, `crates/blaze-cli/src/engine_answer_rows.rs:597`, `crates/blaze-cli/src/engine_answer_rows.rs:823`, and `crates/blaze-cli/src/engine_answer_rows.rs:1416` — `RowsAnswer`, `RowsNext`, `put_whole`, and `write_effects` have zero external production callers.
- `crates/blaze-cli/src/engine_answer_rows.rs:1167`, `crates/blaze-cli/src/engine_answer_rows.rs:1215`, and `crates/blaze-cli/src/engine_answer_rows.rs:1243` — live page-verification helpers (`verify_page_record`) called from `crates/blaze-cli/src/engine_answer.rs:1736`, `crates/blaze-cli/src/engine_answer.rs:1744`, `crates/blaze-cli/src/engine_answer.rs:2898`, `crates/blaze-cli/src/engine_check.rs:8270`, and `crates/blaze-cli/src/engine_check.rs:9106`.
- `crates/blaze-cli/src/engine_answer_rows.rs:1447` (`PagesAnswer`) and `crates/blaze-cli/src/tests/engine_answer_rows_tests.rs:31` (`with_store`) — consumed by test harnesses such as `crates/blaze-cli/src/tests/engine_workers_equal_tests.rs:21` and `crates/blaze-cli/src/tests/engine_workers_equal_tests.rs:26`.
- `crates/blaze-cli/src/main.rs:169` and `crates/blaze-cli/src/main.rs:2648-2649` — module and test registration; 3,546 total lines across `engine_answer_rows.rs`, `engine_answer_rows_tests.rs`, and `engine_answer_columns_tests.rs`.

**Root cause.** A dead segmented-rows persistence stack sits beside the production page-backed answer representation, adding ~1.5k–2.0k lines of uncalled maintenance surface and compile-time work inside the single largest crate in the repo (`blaze-cli`).

**2040 deletion wave.** Keep only the live `verify_page_record` helpers called by `engine_answer.rs`/`engine_check.rs`, the live `PublishError` and `ScopeRecordWhy` error types consumed at `crates/blaze-cli/src/engine_answer.rs:5447-5468`, and the shared test harness fixtures (`with_store`, `Asked`, `ask`, `universe` at `crates/blaze-cli/src/tests/engine_answer_rows_tests.rs:31`, `crates/blaze-cli/src/tests/engine_answer_rows_tests.rs:64`, `crates/blaze-cli/src/tests/engine_answer_rows_tests.rs:81`, `crates/blaze-cli/src/tests/engine_answer_rows_tests.rs:141`, plus `PagesAnswer`) needed by sibling tests such as `crates/blaze-cli/src/tests/engine_workers_equal_tests.rs:21`; delete the unused `RowsAnswer`/`RowsNext`/`put_whole`/`write_effects` machinery, and port the crash-reachability and worker-equivalence properties onto the production page path.

**Parallel worker lane spec (exclusive ownership)**
```text
crates/blaze-cli/src/engine_answer_rows.rs
crates/blaze-cli/src/main.rs
crates/blaze-cli/src/tests/engine_answer_rows_tests.rs
crates/blaze-cli/src/tests/engine_answer_columns_tests.rs
```

**Verification oracle.** Preserve crash reachability (`crates/blaze-cli/src/tests/engine_answer_rows_tests.rs:804`, `every_acknowledged_row_payload_is_reachable_after_a_cut`) on the page implementation and confirm `one_worker_and_eight_workers_give_equal_answers` and `unit_graph_stored_answer_survives_jit_gc_and_recovers_missing_start_page` pass with net ~1,500–2,000 LOC removed.

---

## 10. Retire 4 of the last 6 `macro_rules!` in `bstd` (`path!`, `var!`, assert macros)

**Pillar:** PL / `bstd` Zero-Macro Leverage · **Impact:** Deletes `path!`/`var!` immediately and ships generic replacements + lint/converter cutover for `__bstd_test_assert_eq!`/`ne!`

**Verified anchors**
- `crates/blaze-std/src/test_asserts.rs:64`, `crates/blaze-std/src/test_asserts.rs:147`, and `crates/blaze-std/src/test_asserts.rs:188` — `failed`, `__bstd_test_assert_eq!`, and `__bstd_test_assert_ne!`; re-exported via `crates/blaze-std/src/lib.rs:1030-1031`.
- `crates/blaze-lint/src/rules/core_assert_eq.rs:27-28` and `crates/blaze-lint/src/rules/core_assert_eq.rs:39` — lint diagnostics recommend the macro spellings (388 matching lines across 33 Rust files under `crates/`, 390 across 34 repo-wide including guidance/test strings in `scripts/src/bin/lint_ratchet.rs:250`, plus external macro callers outside Lane 10 across `blaze-cas`, `blaze-cli`, `blaze-cli-source`, `blaze-cli-spec`, `blaze-ladder`, `blaze-launcher`, `blaze-proc-macro`, `blaze-silicon`, and `blaze-tool-prove`).
- `crates/blaze-std/src/path.rs:174`, `crates/blaze-std/src/path.rs:188`, and `crates/blaze-std/src/path.rs:201` — `check_literal`, `CheckedLiteral::new`, and `path!`.
- `crates/blaze-std/src/env.rs:150`, `crates/blaze-std/src/env.rs:167-168`, `crates/blaze-std/src/env.rs:179`, `crates/blaze-std/src/env.rs:225`, and `crates/blaze-std/src/env.rs:475` — `EnvVar::parse`, `EnvVar::to_var_name` (allocating owned `VarName`), `EnvVar::new`, `var!`, and `Env::get` (which already borrows `&VarName` and is `#[blaze::noalloc]`).
- `crates/blaze-bstd-convert/src/rewrite/rules.rs:694` and `crates/blaze-bstd-convert/src/rewrite/rules.rs:877-892` — migration rewriter emits `env.get(&bstd::var!(...))`.
- `crates/edition/src/lib.rs:93-95` — `denies_macros` enforces macro-free code in `blaze-2026.11`.
- Remaining 2 definitions in `crates/blaze-std/src`: `crates/blaze-std/src/entry.rs:377` (`main!`) and `crates/blaze-std/src/simtest.rs:195` (`test!`) — `crates/blaze-scope/src/task/lower.rs:563` handles native test normalization and `crates/blaze-scope/src/task/lower.rs:3888-3890` bypasses implicit attribute expansion for native `using` `main` signatures (plain `main` still receives implicit attribute expansion), so those two require a separate caller-migration audit.

**Root cause.** `bstd` is four small macros away from zero utility macros, yet both the linter (`core_assert_eq`) and the migration tool (`blaze-bstd-convert`) actively emit the legacy macro forms, and converting validated borrowed `EnvVar` into owned `VarName` at `env.rs:167-168` forces unnecessary allocation before calling `Env::get`.

**2040 fix.** (1) Add ordinary generic reflected assertion functions taking borrowed operands, caller tracking, and an optional lazy message closure, and update `core_assert_eq` diagnostics simultaneously (deleting `__bstd_test_assert_eq!`/`ne!` in a dedicated mechanical follow-up wave once external callers across `blaze-cas`, `blaze-cli`, `blaze-cli-source`, `blaze-cli-spec`, `blaze-ladder`, `blaze-launcher`, `blaze-proc-macro`, `blaze-silicon`, and `blaze-tool-prove` plus guidance/test strings in `scripts/src/bin/lint_ratchet.rs` are updated). (2) Accept borrowed validated path/env-var references directly on read-only lookup APIs with comptime `?` discharge for literals and typed errors for dynamic input, deleting `path!` and `var!` directly and updating `blaze-bstd-convert` to emit zero `bstd::var!` calls.

**Parallel worker lane spec (exclusive ownership)**
```text
crates/blaze-std/src/test_asserts.rs
crates/blaze-std/src/lib.rs
crates/blaze-std/src/test_kit.rs
crates/blaze-std/src/path.rs
crates/blaze-std/src/env.rs
crates/blaze-std/src/safety.rs
crates/blaze-std/src/tests/names.rs
crates/blaze-lint/src/rules/core_assert_eq.rs
crates/blaze-lint/src/tests.rs
crates/blaze-lint-defs/src/lints.rs
crates/blaze-bstd-convert/src/rewrite/mod.rs
crates/blaze-bstd-convert/src/rewrite/rules.rs
crates/blaze-bstd-convert/src/tests.rs
crates/blaze-proc-macro/src/record.rs
crates/blaze-consteval/examples/census.rs
crates/blaze-cli/src/pkg_selector.rs
```

**Verification oracle.** Preserve `equal_values_pass_and_differing_ones_pass_assert_ne`, `a_message_is_evaluated_only_on_failure`, `unequal_values_print_both_sides_with_no_debug_impl`, `crates/blaze-std/src/tests/names.rs:53` (`literals_are_checked_as_the_crate_compiles`), `crates/blaze-std/src/env.rs:667` (`env_var_literal_and_parsers_agree`), and `crates/blaze-bstd-convert/src/tests.rs:802`. Assert single evaluation, zero success-path message evaluation, allocation-free borrowed env lookup (without `to_var_name`), and zero emitted `bstd::var!` calls.

---

## Immediate Wave 2 backlog (verified, ready to queue)

All items below were verified in the same Codex audit and are disjoint from Ranks 1–10 except where explicitly sequenced:

| Item | Verified anchors | Root cause & win | Sequencing |
| --- | --- | --- | --- |
| Build-script graph indexed once | `crates/blaze-proc-macro/src/script_unit.rs:1354`, `crates/blaze-proc-macro/src/script_unit.rs:1572`, and `crates/blaze-cli/src/names.rs:3102` | Each nonempty `checked_links_closure` and nonempty `served_links` rebuilds a whole-graph `BTreeMap` over `U` units, and `links_closure`/`links_inputs` silently swallow errors as empty sets. | Queue after Lane 2 (`names.rs`) |
| Incremental AOT export by changed IDs | `crates/blaze-cli/src/build/link.rs:1296` and `crates/blaze-export/src/layout.rs:4044` | Completed `scan_delta_changed_functions` scans hash every record (early exits allowed at `crates/blaze-cli/src/build/link.rs:1305-1319`; 272 B serialized slot+meta per slot) before checking the change cutoff; drive from session delta stream + paged slot metadata. | Ready immediately (disjoint) |
| Compiled shared-prefix macro-arm DAG | `crates/blaze-expand/src/rules/dispatch.rs:145` and `crates/blaze-expand/src/rules/mod.rs:1631` | Worst-case `O(AP)` prefix visits when all `A` admitted arms traverse a full `P`-token shared literal prefix before diverging or failing, plus same-style diagnostic replay on total exhaustion; compile a shared-prefix DAG verified by `crates/blaze-expand/src/rules/oracle_tests.rs:73`. | Ready immediately (disjoint) |
| Share sparse liveness (`msched` + `mra`) | `crates/blaze-emit/src/opt/msched.rs:1017` and `crates/blaze-ra/src/mra.rs:1768` | `msched` builds 4 dense bit-matrices (up to 2 MiB, 32 iters, silent empty fallback > 65,536 words) while `mra` already has sparse liveness. | Ready immediately (disjoint) |
| SCC-level LTO devirtualization index | `crates/blaze-ladder/src/run/export_lto_all.rs:2552` | Rebuilds adjacency/vtable/instruction/reloc indexes per qualifying body (`Theta(KI)` instruction scans for `K` qualifying bodies in an `I`-instruction SCC, plus sorting/searches); snapshot immutable SCC facts once. | Ready immediately (disjoint) |
| Borrowed `RowRef<'r>` in test cache | `crates/blaze-run/src/head.rs:264` and `crates/blaze-run/src/head.rs:379` | Unbranded `start`/`count` allows mixing a `RowRef` with a foreign `Head`; embed borrowed `&'r [u8]` slice and delete `Head::asks(row)`. | Ready immediately (disjoint) |
| Consolidate script stall watchdogs | `scripts/src/bin/bootstrap_fixpoint.rs:1389` and `scripts/src/bin/perfladder.rs:549` | Two independent Linux `/proc` parsers & kill state machines (702 + 505 lines); extract one shared deterministic watchdog (~250 net LOC deleted). | Ready immediately (disjoint) |
| Share ZIR expansion provenance (pre-wiring) | `crates/blaze-zir/src/lib.rs:845`, `crates/blaze-zir/src/lib.rs:893-898`, and `crates/blaze-zir/src/record.rs:1282` | When `self.rendered_expansion` is present (`crates/blaze-zir/src/lib.rs:893-898`), `ZirFile::lower_body` clones 3 parent provenance columns into every deferred body (`B(2T+H)` copies); currently has only test callers, so share one immutable extent before wiring deferred production lowering. | Ready immediately (disjoint) |

## Verified non-targets (do not waste compute)

- **Do not delete `blaze-driver` wholesale:** `crates/blaze-cli/Cargo.toml:19` and `crates/blaze-ladder/src/front2/body.rs` actively depend on it (`UnitDriverConfig`).
- **Do not delete `blaze-answer` wholesale:** `crates/blaze-engine/src/engine.rs:156` imports `CellDigest` and `crates/blaze-engine/src/engine.rs:579` consumes `MAX_READS_PER_ROW`; cut only the unused CLI `engine_answer_rows.rs` path (Rank 9).
- **Do not restart the Git-style CLI sibling split from scratch:** `crates/blaze-tool-rt/src/sibling.rs:15` (`SiblingTool`), `crates/blaze-cli/src/main.rs` dispatch, and `crates/blaze-mux/src/lib.rs` (`#4486`) are already landed; focus on removing remaining monolith weight (Rank 9) and default feature drag.
- **Do not treat `encode_tables` as a known `blaze-typeck` root cause:** the only `encode_tables` in `crates/` is `crates/blaze-world/src/crate_list.rs:392` (`ListError`). Land Rank 6 first so the next `Limit(Steps)` reproduction reports its exact traversal and frontier.

## End-to-end measurement gate

Before promoting any lane from a static candidate to a verified whole-build `🚨 >50%` or `🔅 <100 ms` claim, gate synthetic scaling and check-mode stressors with `blaze run -q -p scripts --bin perfladder -- ab --baseline <A> --candidate <B> --stressor <name> --record-kpi`, and measure whole-self-build and warm guest-output latency with paired interleaved AB/BA runs on the real workspace:

- **Cold self-build (`🧊`):** paired interleaved whole-workspace builds with elapsed time `< 50%` of baseline on identical tree, compiler, store, and worker count.
- **One-body warm edit (`🔅`):** paired interleaved real-workspace edit runs with p95 `< 100 ms` from save through publication and verified guest output.
- **Scaling laws:** run `blaze run -q -p scripts --bin perfladder -- scale --stressor <name> --sizes 10,32,100 --fail-superlinear` (enforcing `alpha <= 1.35` per `scripts/src/bin/perfladder/stats.rs:25`), plus a separate stricter `alpha <= 1.15` check for per-item/per-function hot paths.
- **Correctness & crash safety:** zero `PASS -> FAIL` across curriculum stages, zero acknowledged durable states lost under CAS crash injection, and net LOC reduction preserved for subtraction waves.
