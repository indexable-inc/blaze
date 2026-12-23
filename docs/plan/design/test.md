---
status: plan
summary: "What a test is on the rebuilt path. A test unit is a unit like any other with `test` in its cfg and its own key; its tests are one record per unit built from attributes alone (crates/blaze-scope/src/tests_record.rs); the runner is blaze's own, one forked process per test over the suite's shared code area; a result is a record read-addressed by the functions the test entered and the outside reads it made, so an edit reruns only the tests that entered what changed, found by a postings record. Built: the tests record, the plan machine, head, postings, results and Flaky findings (crates/blaze-run), the zygote and child, the suite as one program (blaze-ladder front2/program/suite.rs), D191's full view (blaze-drive view.rs) and `blaze test`'s drive loop (blaze-cli test_loop.rs, test_run.rs). Not built: D152's one crate key, the launcher's recording wrappers, the not-kept precheck from effect facts, doc tests, shared results. A second end state decides property tests as a kind the runner knows (case board, failing tapes as shared records, background search), differential tests (in-tree `differ`, the previous version by `previous(f)`), end-to-end tests (traced spawns, step traces, snapshots as reads) and judge-changed findings."
date: 2026-11-16
---
# Tests

Goal: a real leaf crate passes its own suite under Blaze. Library suites are the oracle.
Use rustc `--test` and libtest tables as references only (rule 5). Never call `test::test_main_static`.

## Sources, quoted

- Reference, Testing attributes: "The `test` attribute marks a function to be executed as a test.
  These functions are only compiled when in test mode." "The `ignore` attribute tells the test
  harness to not execute that function as a test." "The `should_panic` attribute makes the test
  only pass if it actually panics", with "an input string that must appear within the panic message".
- Reference, Conditional compilation: "`test`: Enabled when compiling the test harness."
- Cargo, Specifying dependencies: dev-dependencies "are not used when compiling a package for
  building, but are used for compiling tests, examples, and benchmarks."

## A test build is a view of its crate (D152, coordinator, 2026-11-19; NOT built; order changed by D191 below)

2026-11-19 failure (rounds/wave-1119/t5): `UnitKind::Test { bin: None }` (binary: `Some(name)`)
hashes kind in blaze-scope units.rs `unit_key` and `test` in blaze-world list.rs `unit_crate_key`.
task/lower.rs `make_key`/`key_of` propagates both through parent keys. Only outlines share.
engine_bodies.rs `Holders::decide` checked shared bodies for the first holder alone. A test
calling a library function found no row for its unit key and never ran.

D152 models one variable from conditions.md. D191 below supersedes the rollout order.

1. **One crate key.** Retain resolved features. Exclude test kind, test atom and dev-dependencies.
   Identical own-item references then encode identically. Delete front2 `shared_keys.rs`
   (`PrefixSwap`, `ByPlace`).
2. **Identity before cfg.** Count all written siblings by owner/tag/name. `Lower::item`
   dropping disabled items before `Lower::key` aliases complementary definitions and
   renumbers later impls. Use blaze-file-items digest.rs `sibling_keys` and `item_chain`
   (include unnamed heads). Later impls change keys once.
3. **View = (crate, test).** Build each `CrateScope` from shared outlines. Split extern-prelude
   names into separate cells so a new dev-dependency doesn't invalidate every path via
   `Root(crate)` (also holds `macro_use` and exported macros).
4. **Record cfg reads.** `Cfg::eval` and `CrateCfg` log atom and outcome after expansion.
   Attribute, field, variant, statement, arm and crate reads belong to the lowering record.
   A dependency macro emitting `cfg!(test)` reads the caller's atom. Store a crate-qualified
   `VarKey` (currently `cfg:<name>`), never request-local `Var`. Consume blaze-lower
   `CfgRead` and change blaze-expand from whole predicates to atoms.
5. **Lift rows in one engine answer** (rule 53). `at_condition` identifies a view by stable
   variable. Enter `CrateScope@v` with dev-dependencies and `cfg:test` (false → true).
   Absent items and files also publish cells (`not_held_cell`). A test-only item's absent
   base row reads `cfg:test`.
   - Merge drops `c@v` if its digest equals `c`. Read the override first. On fallback,
     record both the missing override and the base read.
   - When `c@v` appears, changes or disappears, enter its view readers. For each base
     reader `T` of `c` lacking `T@v`, enter `T@v` via `planned_of(T)`. Remove rows whose
     reads all fall back. No other lift rule. This covers cfg, test-only imports and impl
     buckets (front2 reads.rs). Later edits use normal read invalidation.
   - Remove first-holder selection. In blaze-engine sim.rs compare each history with a
     separately checked full crate, filling absent rows from base. Control drops the lift.
6. **View lookup.** Workers and body-id tables use `RecordKeys::get` override then base.
   First call resolves callees by id through this table, so equal caller code shares.
   Check coherence and choose entry per view. The harness replaces binary `main`.
7. **Visibility.** Only that crate sees its test atom. Dependents, integrations, examples
   and benches read the base (resolve.rs). Later add a `doctest` view.
8. **Self through dev-dependencies.** Keep distinct keys, types and statics in one program.
   Plan every test-view task without fallback. Examples: tempo `zone-node` and
   `tempo-precompiles`, 16 of 152 reth packages.

Until macro resolution enters body reads (`NotListed::LoweringMacros`), re-enter bodies
whose textual macro scope differs. Features and targets wait for variational records
(conditions.md) to avoid multiplying rows. Reuse identity, cfg reads, cells and lifting.

Port blockers (rounds/wave-1120/SEAMS.md): blaze-world list.rs:296–305 merges equal
keys, crate_list.rs `SameKey` and run_ids.rs `PrefixClash` refuse them. items_record.rs
`cfg_atoms` still varies by view.

Original sequence: 2 → 1 → 3 → 4 → lift simulation → roots → 6 → 8 → delete
`shared_keys.rs`. Verify a test calls a library function. Count only bodies reading
`test` or changed cells in the overlay. Adding one `cfg!(test)` must add exactly that
body. Tempo budget: base plus test-only bodies.

## The order as built (D191, coordinator, 2026-11-21)

On 2026-11-21 `blaze test -p tempo-hardfork` needed library rows under test-unit keys.
Ship D152 point 8 first for every package.

- Replace `Holders::decide` with one row per holder. First by rank (prefer non-test)
  gets the plain name, others `name@view` by unit beside `at_condition`.
- Run/test body-id lookup requires the holder's row. Refuse missing rows while keys differ.
- Deduplicate equal item-relative ranges and text. Name the view on view-specific findings.
- `ViewPlan::Full` is the simulation oracle for `Lifted` (rule 78). Tempo adds at most
  9,221 body tasks to 16,586, no names or heads (already frozen per unit).

Next: D152 point 2 → unit identity in all names → point 1 → point 4 → lift → `Lifted`
only for shared crate keys.

## The tests record

At name resolution, derive one record per test unit from attributes alone. Each 64-byte
`#[test]`/`#[bench]` row stores item key, `module::name` without crate, ignore reason,
panic expectation and flags. Sort rows by (path, key), strings by item key. Bounds-check
and binary search by path in place. Apply true `cfg_attr` and include macro products under
expansion keys (`#[tokio::test]` → `#[::core::prelude::v1::test]`). Refuse unread predicates,
unknown panic forms and impl-member tests by function. No test cfg → `NotATestUnit`.

## The runner

One manifest over ordinary code records. A generated entry takes the row number in argv[1]
and calls that instance via `SuiteEntry` (blaze-ladder front2/program/suite.rs), using
`Termination::report` when needed. `blaze test` starts a process per selected test with a
deadline. No unwind: success exits 0, panic aborts. The original parent judged expected
panic text on stderr. D81 below moves verdicts to descriptor 3. Isolation contains hangs,
overflows and wild writes (rules 18, 20). Estimate ~1 ms/spawn, seconds across cores for
tempo's 4,005 test bodies.

Print in path order (`test tests::panics ... ok`, `FAILED`, `ignored, slow`), failure
messages and totals (`3 tests: 2 passed, 0 failed, 1 ignored`). Exit 1 on failures, else 0.

## The other targets

- Integration tests (`tests/*.rs`): each file its own unit, kind test, depending on the library's
  PLAIN unit and the dev-dependencies; same record, same runner. The unit graph has their kinds
  (`UnitKind::IntegrationTest`, `Bench`, `Example`).
- `#[bench]`: listed in the tests record with its own flag so nothing is dropped quietly; the
  runner prints it as not run. Measuring is its own design.
- Doc tests: later work, in doctests.md.

## End state (architect, 2026-11-16)

D81 retains the tests record, runner verdicts and run.md's fixed environment and run spec.
Selection is a plan. The native CLI currently reruns the requested tests.

- Cached pass: `test parse::empty ... ok <0.012s> (cached)`, `41 passed (38 cached)`.
  JSON `"outcome": "passed"`, `cached` includes basis (`executed` or `reached`), reason,
  last actual milliseconds.
- Give miss reasons (`no-head`, `no-row`, `function-changed`, `read-changed`) or
  `(not kept: it read the wall clock)`. `--run-all` bypasses selection and records results.
- Require every observation to be reproducible or recorded. Classify by operation and
  site (blaze-run oscall.rs `RULES`, plan.rs `NotKept`).

| Observation | Policy |
|---|---|
| Wall clock | Never reuse (`Clock`) |
| Monotonic/CPU clocks, own loopback, temp folder | Test-local. Async polling reads `Instant`. |
| Provider randomness | Seed from base key and run number |
| Files, listings, variables anywhere | Named digest |
| Host loopback | Never reuse (`Network`) |
| Remote peer, writes outside temp | Sandbox failure naming target unless explicitly allowed below |
| Assembly, unbound foreign calls, external programs | Never reuse (`Foreign`) |
| Workspace child (`CARGO_BIN_EXE_<n>`) | Include its reads |
| Unknown descriptor origin | Never reuse (`Descriptor`) |
| Unsandboxed | Never reuse (`Unsandboxed`), distinct base key |

**Selection.** `TestRun` base id = `TestInputs` (toolchain, unit settings, item,
attributes, run spec digest, arguments). Address = H(id, asks, answers). Each entered
instance (item, type arguments) reads its code identity (body result, layouts,
constants, named statics). External reads include host facts. Exclude lints.
Mark stubs record entries (run.md, Tests). Starting another thread expands the set
to conservative reach (front2/reach.rs) because schedules vary.

Precheck effects. Launcher wrappers (unbuilt) trace open, stat, readdir, getenv,
clock_gettime, connect, getrandom and spawn. Report untraceable results by name.
`#[bstd::test]` (D109) always qualifies. Parameters after `cx` select fake-world
grants (virtual clock, in-memory files, seeded generator). Embed manifest/setup
in the binary and hash as run spec. `cx` alone gets one fault-free run.

- Cold: check scope (drive.md `Beside`), use opted-in CI records, compile on first call.
- Repeat: certificate → suite heads → kept results.
- Edit: look up changed code identities C and changed head reads R by binary search
  in sorted (ask, test) postings. Re-answer candidate asks and reuse matching passes,
  including after undo. Other passes stand. Rerun failures and unkept tests on request.

**Isolation.** Single-threaded zygote shares suite code, forks per test. Child applies
macOS `sandbox_init` or Linux namespaces/Landlock/seccomp (native_sandbox.rs), creates
temp, starts control thread and enters row. Keep statics, pools, cwd and mark ownership
private. Stable path order, width = performance cores or `threads = n`.
Charge fuel per logical step. Report exhaustion with the seed and step count. External cancellation
stops the group and leaves the run incomplete.
Signal, sandbox refusal or unexpected panic fails one test. Descriptor 3 carries verdict,
panic text and marks. Print captured failures immediately and again in path order.

**Each kind.** `should_panic(expected)`: judged from the descriptor-3 text (a crash with no panic
fails). `#[ignore]`: printed with its reason; `--ignored`/`--include-ignored` run it, kept alike.
`harness = false`: `main` is one test; `--` args go to it and into its key. `tests/*.rs`: a unit
each, in. Doctests: an example per unit (doctests.md), in for libraries. `#[tokio::test]`: a test
after expansion; a multi-thread runtime makes it `reached`. Benches: not run; `--benches` runs
each once as a test; measuring is `blaze bench`, never cached. **Filters**: substring over
`module::name`, `--exact`, `--skip`; libtest's flags (`--nocapture` runs one at a time,
`--test-threads`, `--list`, `--format json`) are blaze's; any other is refused by name.
**Inventory** (release runner): `blaze test --inventory [-- FILTER]` implies JSON. After check
diagnostics, read ordinary `empty_suite`/`listed` events through `listed_summary` from the run's
selected suites, then results and any doctests. Require a final `{"event":"inventory_complete","version":1}`
even on test failure. Missing marker means incomplete. Use exit status for success. Discover via
`blaze --old test --help`. Incompatible with `--doc` alone or `-- --list`.
**Flaky**: no retry (rule 3); a failure is filed beside the pass at its address, and both at one
address is a `Flaky` finding naming the two runs. **Shared** (off unless chosen): CI files passes in the
organisation's namespace, signed; a developer hits only an equal address, so exactly when its
code and reads answer as CI's did (target and host facts are asks). Developers never write one.

**Floors** (estimates, Mac). No edit: floor 2 ms (one head read), design
4 to 7 ms. One body edited in a tempo leaf crate, entered by k tests: the build (15 to 40 ms) +
one fork per test (0.3 ms Linux, 1 ms macOS; k at once) + the slowest test's own time + 1 ms of
report; floor the same less the forks: ratio about 1.1. blaze's tests are 0.1 to 2 s simulations:
blaze adds 2 to 5 ms, ratio about 1.0. Cargo: the test binary relinked, every dependent test run.

Design references: nextest process isolation, Bazel/Buck2 shared target results, Meta/
Google selection, testmon function tracking, Jest/Vitest `--changed` file imports,
Zig compiler discovery and parent protocol. D81 requires exact selection, including
layouts, constants and traced reads.

### Pieces (code comments cite them by number)

1. The plan machine: built, blaze-run plan.rs.
2. The postings record: built, blaze-run postings.rs.
3. The head record and its read table: built, blaze-run head.rs.
4. The result value and the `Flaky` finding: built, blaze-run result.rs.
5. The run report: built, blaze-run report.rs.
6. The tests record filed per test unit: built (blaze-cli names/sections.rs, the fifth section).
7. `blaze test` arguments into `plan::Config`: built, blaze-cli test_args.rs.
8. The suite entry: built, blaze-ladder front2/program/suite.rs `SuiteEntry`.
9. The zygote and the per-test child: built, blaze-run zygote.rs and child.rs.
10. The child's report, marks read per process: built, driven by blaze-cli test_run.rs.
11. The OS-import classifier: built, blaze-run oscall.rs. Its recording wrappers in the launcher
    are not built; until they exist a run is `NotKept::Untraced`.
12. The not-kept precheck from effect facts. Waits on effect facts on the new layer.
13. Basis `reached` for a test that started a thread: built, front2 reach.rs `reach_all`.
14. Integration-test units: the unit graph has the kinds (`UnitKind::IntegrationTest`).
15. Doctest units on the rebuilt path. Not built.
16. The drive loop: built, blaze-cli test_loop.rs and test_run.rs.
17. Shared results: CI puts `TestRun` in its namespace, signed; lookups through the remote
    source. After 16 and the store lane.
18. The test build as a view of its crate (D152, above): one crate key, cfg as a read, the
    overlay. D191's full view is built (blaze-drive view.rs); the one crate key is not.
19. A result valid by its reach, as a sans-IO core: not built. A crate of it was written and
    never wired, and was deleted on 2026-11-27
    (`git show 50dac12595:crates/blaze-test-reach/src/lib.rs`).

## End state: property, differential and end-to-end tests (architect, 2026-11-16)

Andrew's 2026-11-16 request covered all three kinds and verifier integrity. At audit,
`crates/blaze-sim` provided property tests outside the runner. `blaze test` lacked all
three integrations and judge-change detection. Apply D81 and bottom.md 11 (hooked
slot versions), no retries (rule 3) or rustc/cargo comparisons (rule 7).

### A. Property tests are a kind the runner knows

Classify at runtime in the head. Discovery still uses attributes alone.

- Opaque (`rand`, proptest, quickcheck): sandbox seeds `getrandom` and `/dev/urandom`
  from H(base key, run number). Foreground run 0, then 1, 2, … for more cases.
  Keep passes normally and record failing seeds. Track reads of `proptest-regressions/`.
  Refuse and report writes under root.
- Tape search: `blaze_sim::check(config, |tape| ..)` opens a case board. Split seeds
  across idle cores, isolate failures per case, shrink and share tapes with CI.
- Typed arguments: Blaze extends Rust with `#[test] fn round_trip(header: Header, body: Vec<u8>)`.
  Expand to the same tape search as contract mode (contracts.md). Replace nonprimitive
  draw.rs impls with comptime `blaze_sim::Any` via `fields_of`/`variants_of`. Draw structs
  in field order, enums by index then fields, simplest variant first. Invariants or
  inaccessible fields require `#[blaze::mark(Draw(path))]`, else refuse by type and field.

**Case board.** Zygote maps shared pages on descriptor 4 (reports on 3, wire.rs).
Store given tapes, seed range, budget, current case, choices as drawn and coverage.
Without board (cargo/libtest), keep check.rs `drive`. With board, loop in child without
round trips or `catch_unwind`. Panic ends child. Parent reads tape and drives search.rs
`Search` and shrink.rs `Shrinker`, reusing children until they exit. Replay minimum
once in fresh child. Different failure → `Verdict::NotAFunction` and
`CaseNotAFunction` (possible earlier case state).

**Records and order.**

1. Replay live failures first across edits. Key by test id (`TestInputs`, blaze-keyed
   kind.rs) and kind. Store text.rs tape, error, address, checkout, origin (local,
   CI, background). Never reuse while live. Stop on failure and re-shrink after reply.
   CI signs failures and corpora in the organisation namespace. Fetch in one batch.
2. Passing replay becomes a foreground regression tape. Cap 64/test, announce oldest
   eviction. Any tape remains valid after edits.
3. Run declared cases (default 256, search.rs `Config::DEFAULT`). A pass covers these
   and all regressions. Include seeds, count and given-tape digest in `TestInputs::args`,
   union reads and entered functions over cases. Reuse at equal D81 address.
4. Keep up to 1,024 new-coverage tapes per test as corpus. SEARCHED stores completed
   seed ranges and coverage digest per address to avoid repeats. Background exploration
   never strengthens the pass.

**Budgets.** Expiring, reconstructible helper (rule 70) after reply: 10,000 cases
or 30 s/test per new address, 120 s total. Per case 1 s and `Config::most_choices`.
Use Linux `perf_event` user instructions where possible. macOS deadline only until kpc
is verified (rule 45). Report findings next command. CI 100,000 cases/new address.
`blaze test --search[=cases]` runs foreground search.

**Coverage.** blaze-launch-rt observe.rs `mark` uses one byte/function/thread.
Clear entered bits per case (~1 µs estimated). Only background search hooks branches,
only in functions changed since SEARCHED. Key by function and hooks (bottom.md 11).
Splice corpus tapes or raise/lower one value. Retain new bits. Estimated overhead
5–15% on hooked functions.

### B. Differential tests

**In-tree.** `blaze_sim::differ(config, draw, a, b, Differ { normalize, approve })`
draws once per tape. Compare normalized outputs. `approve(input, a_out, b_out) ->
Option<&'static str>` names allowed differences. Report shrunk tape, input and outputs
(`Debug`, later structural reflection). Keep planted divergence in `blaze_sim::control`.
For each `#[blaze::mark(Seam)]` strategy reached at ≥2 instantiations, require a passing
`differ` test covering both or emit `SeamUntested { seam, instantiations }` from head
entries (postings.rs `FnName`, rule 78).

**Previous.** `core::blaze::previous(f)` returns a function with the same signature
from `--base green` (last green on branch, default) or `--base <commit>` in run spec.

- CI files manifests by instance key beside green certificates. Proposed retention:
  last 30 green builds of main and each open branch.
- Place old and new in one process. Share slots only for identical code. Allow one
  global allocator. Before launch reject `NoOldVersion { f, base }`,
  `BoundaryTypeMoved { f, type }` (argument or result identity), `NotPure { f, effect }`
  (statics, IO, clock). Compare bytes when boundaries move.
- Draw or sample via recording hook (bottom.md 11). Store ≤1,000 reflected argument
  values per (stable function name, tree certificate), selected by value hash (rule 25).
  Judge includes normalization and approvals (D).

  ```
  codec::decode differs from green 3f8b478055 at tape `2 0*3 255`
    input  Header { len: 0, kind: Ping }
    green  Ok(Frame { body: [] })
    now    Err(TooShort { at: 0 })
  10,000 cases: 9,996 equal, 1 differs, 3 approved ("len 0 is an error now, #2210")
  ```
Not in this form: state across calls, IO, and types that changed shape; each is refused above,
never compared loosely. A whole program against its previous build is C plus (ii)'s base: the
same e2e test run on the base's manifest and on today's, outputs compared.

**(iii) Never against rustc or cargo** (rule 7). The base is always a blaze build.

### C. End-to-end tests

Trace `tests/*.rs`, `harness = false` drivers and loopback servers. `CARGO_BIN_EXE_<n>`
points to a launcher stub for a workspace manifest (bottom.md 11). oscall.rs `RULES`
traces workspace `Spawn` and merges child reads and marks. Other spawns stay
`NotKept::Foreign`. Use `ConnectOwnLoopback` for test servers. Keep monotonic and
CPU clocks for async polling. Wall time disables reuse.

On failure or cancellation, report every child's symbolized stacks (zygote.rs
`Effect::Stacks`, wire.rs `Stacks`), per-thread blocked operation and resource
(Linux `/proc/self/task/*/syscall`, macOS `thread_info`), open blaze_core wait
spans (rules 15, 44), entered test functions in item order with active ones marked,
and last 20 output lines/process.

```
INCOMPLETE tests::place_order: cancelled
  step   place_order > wait_ready (still inside)
  waits  main: read(fd 7: pipe from `shop-server` pid 412)
         shop-server main: span "load payment form"
  output shop-server: "error: payment config missing: config/payment.toml"
```

**Expectations (snapshots).** An expectation is a file under the root a test reads (insta's
`snapshots/*.snap`, an expect-test file); it is an ask, so a changed expectation reruns the test.
A test never rewrites its judge: a write under the root is refused by the sandbox (oscall.rs
`(OpenWrite, Root)`). `blaze test --accept <filter>` is the documented opt-out: the selected
tests may write under the root, the run is never kept or shared, the verdict line says
"accepting", and the files it changed are reported as judge changes (D). Inline expectations
(`expect![[..]]`) are source: a change to them is a body edit of the test, seen by D.

**Effects.** Network off the machine is refused (oscall.rs `ConnectRemote`); the opt-out is
per test in the manifest's blaze table (`network = ["host:port"]`), printed on the verdict line,
never kept, never shared. Writes go to the test's temporary folder only.

### D. The verifier's own properties

- **No retry**: D81 and result.rs `flaky`; for cases, `CaseNotAFunction` (A).
- **Results name the exact tree**: a result record holds the run's checkout (result.rs's form,
  32 bytes after the header); the summary line ends with the tree certificate and, when the
  tree equals a commit, that commit (`at 3f8b478055`), else `at 3f8b478055 + 4 files`.
- **A change cannot modify its own check silently.** `blaze test` and `blaze check` compare the
  tree against the base (as B) and file a JUDGE-CHANGED finding (a record keyed by kind, test id,
  base and tree certificates; rule 81) for each test whose judge changed in the same change
  that moved code its last run entered: `TestDeleted` (a row gone from the tests record; worse
  when its last result failed), `IgnoreAdded`, `ShouldPanicChanged`, `BudgetLowered` (cases,
  seeds or deadline in its run spec), `ExpectationChanged` (a file under the root it read that
  is no unit's source), `ApproveChanged` (its `approve` or `normalize` body moved),
  `TapeDropped` (a failing or regression tape removed by hand), and `JudgeAndCodeMoved` (the
  test's own body moved). All print as advice after the answer. CI enforces the first seven:
  land.py refuses a merge with one unless the pull request carries
  `Judge-changed: <test path>: <reason>` for it. `JudgeAndCodeMoved` is reported, not gated
  (a refactor moves both every day).

### E. Floors (estimates unless marked; Mac, 8 performance cores)

1. Repeat `blaze test`, nothing changed, property tests included: one head read, every pass
   kept; floor 2 ms, design 4 to 7 ms (as "Floors" above). No case runs; the helper starts
   only if a SEARCHED budget is unspent and never delays the answer.
2. One body edited, entered by one property test of 10,000 declared cases at about 20 us a case:
   the build (15 to 40 ms) + 8 children (1 ms fork each, at once) + 10,000 x 20 us / 8 = 25 ms
   + report 1 ms: about 45 to 70 ms; floor the build plus 25 ms, ratio about 1.05. The
   background then searches 10,000 more with branch counters on the edited function, 0.2 s of
   CPU after the answer.
3. Replay of a kept failing tape: head read 2 ms + the build if code moved + one fork (1 ms
   macOS, 0.3 ms Linux) + one case + report: about 4 ms with no code moved. The verdict needs
   no other case.
4. An e2e suite of 100 tests, none of whose asks moved: the head read 2 ms + the read table
   answered (about 1,000 distinct files at 1.5 us a stat, 1.5 ms) = 3.5 ms floor, 5 to 10 ms
   design. cargo or nextest rerun all 100 (seconds to minutes). Measured today: nothing; the
   nearest measured number is the no-edit names step on tempo, 27.9 to 37 ms
   (read-addressed.md, Gap), which the head read replaces.

### G. Pieces

Built: 1 (blaze-sim board.rs), 3 (blaze-run property.rs), 4 (tapes.rs), 6 (oscall.rs `RULES`), 8 (blaze-sim guided.rs), 13 (blaze-sim differ.rs), 18's formatter (blaze-run report/steps.rs), 19 (judge.rs). "CHILD" = needs the test runner's child.

1. blaze-sim board.rs: the case board's form (plan, progress word, record area, coverage
   bits); encode, open with every bound checked. Test `board_round_trips` and a cut board
   refused. Touches nothing else. Parallel, now.
2. blaze-sim check.rs: `check` drives from a board when descriptor 4 holds one: seed phase in
   process, progress and choices written before each case, no `catch_unwind` under the board.
   Test (sim): a body panicking at case 17 leaves case 17's tape on the board. After 1.
3. blaze-run property.rs: the parent's machine over a board after a child ends: passed range,
   failing tape, `Shrinker` candidates to children, final replay, `CaseNotAFunction`. Sans-IO,
   tested in blaze-run's sim with a planted body. Prints "FAILED x: least tape 2 0*3 255".
   After 1; parallel with 2.
4. blaze-run tapes.rs: the failing-tape, regression, corpus and searched records: forms, caps,
   round trips. Parallel, now.
5. blaze-run plan.rs: a property row's decide: failing tape first and never kept, seed chunks
   across idle width, regression tapes in the run spec. After 4; coordinate with plan.rs's lane.
6. blaze-run oscall.rs `RULES`: monotonic and CPU clocks kept; `Spawn` of a workspace binary
   traced; doc text corrected to the randomness row of "Not kept, refused, own". Test `table_covers_every_op`
   stands. Parallel, now.
7. The launcher's `getrandom`/`/dev/urandom` wrapper answering from H(base key, run). CHILD.
8. blaze-sim search.rs: a guided phase over a corpus (splice, raise, lower), keeping a tape that
   sets a new bit; control: a planted needle found guided within 10,000 cases and not unguided.
   Parallel, now; touches no other module.
9. The background search helper: after the answer, budgets, expiry, records, the next command's
   print `blaze: background search found codec::round_trip failing at tape ..`. After 3, 5. CHILD.
10. Branch-coverage hook version for moved functions (launcher, bottom.md 11 versions). CHILD.
11. blaze-sim draw.rs `Any` by reflection and the `Draw` mark. Waits on comptime on the new layer.
12. The `#[test]`-with-arguments builtin attribute. After 11 for types
    other than primitives; parallel otherwise.
13. blaze-sim differ.rs: `differ`, `Differ { normalize, approve }`, the difference print, a
    planted-divergence control. Parallel, now.
14. blaze-run seams.rs: `SeamUntested` from the head's entered names and the `Seam` marks;
    pure; test with a planted untested seam. After test.md piece 3; parallel.
15. `previous(f)`: (a) the refusal check, sans-IO, given both instances' descriptions; now.
    (b) the primitive in core's blaze module and placement of the base manifest. CHILD, large.
    (c) CI files green manifests and the store keeps 30 greens. After test.md piece 17.
16. Samples: the recording version storing `f`'s arguments into a samples record. After 11. CHILD.
17. `CARGO_BIN_EXE_*` as launcher stubs; a spawned workspace program's asks joined. CHILD.
18. report.rs `timed_out`: the step trace print from given stacks, blocked calls, spans and
    entered steps; a pure formatter, golden-text test. Parallel, now. Its capture (the control
    thread reading blocked calls per OS): CHILD.
19. blaze-run judge.rs: the judge-changed findings from (base and tree tests records, heads,
    moved C, reads under the root, run specs). Pure, with one planted case per kind. Now.
20. land.py: refuse a merge with a gated judge finding and no `Judge-changed:` trailer. After 19.
21. `blaze test --accept` and the per-test network opt-out in the manifest table. CHILD.

### H. What blaze's own suite changes now

- Refinement tests become `differ`: blaze-keyed's `resident_refines_records_only`, and each rule-78 seam gets its `Seam` mark so `SeamUntested` lists
  the rest.
- The body referee of bottom.md 16 (the old driver against blaze-typeck) is a `differ` over
  sampled bodies, with its approved differences in code, not in prose.
- The ladder's rungs (hello world, `println!`, ripgrep) become e2e tests through the real
  `blaze run` command, judged by the program's output file, so a rung's failure prints a step.
- Every `blaze_sim::check` keeps working under cargo; under `blaze test` it gets the board,
  kept tapes and the background search with no edit.

Not determined here: whether proptest's failure-persistence write, refused by the sandbox,
only warns or fails the test (its code was not read); whether macOS gives a process an
instruction counter without root; the store's collection rule that must keep 30 greens'
manifests (no store design was read); and the real cost of a case-board progress write and
of branch counters, which want a measurement on the first built piece.

## End state: the search itself: edge values first, vacuity a failure, failures kept (coordinator, 2026-11-16)

D95 (Andrew, 2026-11-16). Existing primitives: replay and shrink (tape.rs, shrink.rs),
`Tape::int_in` small boundary offsets, draw.rs `SPECIAL_F64` (12), `Tape::reached`
and `Verdict::Unreached` for unexercised points, `check_given`, planted `control`,
guided.rs and `differ`. blaze-core `Sim` tears unsynced sectors, fails sync and
exhausts space. blaze-check explores schedules and checks linearizability.

S1a/b, S2–4 built under blaze-sim `edge-first`, off by default. S5 enumeration built
in blaze-core sim/every_cut.rs. S8 pending. Run the ~50 dependent suites one at a time
under the feature, keep every new failure (bug or faulty assumption) and send it to
the crate owner. Only after harvest make default and remove prior path. S4 reports
without failing until the harvest reviews it.

- S1a integer and size edges (edge_ints.rs, tape.rs `int`, `int_in`, `Int::draw_int`,
  `more`, `vec` sizes). All widths: 0, ±1, extrema and neighbours, powers of two and
  neighbours, narrower signed/unsigned boundaries. Within ranges add ends, midpoint
  and their neighbours. Sizes include 0, 1, 2, cap, cap−1, powers and neighbours
  within cap, rare near-cap draws even for large caps. Draw edges ~¼ of cases.
  Shrink toward simplest choice.
- S1b BYTES, CHARACTERS, TEXT, FLOATS (draw.rs `bytes`, `char`, `text`, `text_from`, the float draws; NEW
  src/edge_text.rs). Bytes: empty; one byte repeated (0x00, 0xFF, 0x7F, 0x80); ascending; a short pattern
  repeated; valid UTF-8 followed by one byte that breaks it; a long run inside random bytes. Characters: U+0000;
  the ends of each UTF-8 length (U+007F, U+0080, U+07FF, U+0800, U+FFFF, U+10000); U+D7FF and U+E000 beside the
  surrogates; U+10FFFF; U+FEFF; a combining mark; a zero-width joiner; U+202E; the line ends (CR, LF, U+0085,
  U+2028); a tab; a case pair that changes length when folded. Text: empty; one character repeated; CR LF pairs;
  the same text in composed and decomposed form; and for a text used as a NAME (a new draw `name`): ".", "..",
  a leading or trailing space or dot, a separator ("/", "\\"), a NUL, a name of 255 and of 256 bytes. Floats,
  added to the twelve: -0.0; the least and greatest subnormal; 1.0 with its two neighbours; 2^53 with its
  neighbours; the i64 and u64 conversion ends; NaNs of both signs with a payload.
- S2 SHAPES OF COLLECTIONS AND SEQUENCES (tape.rs `vec`; NEW src/shape.rs). Repetition at the tape's level,
  so it needs no `Clone`: with some chance a new element's span REPLAYS the choices of an earlier element's
  span (an equal element), or replays them with the last choice moved by one (a neighbour). A list is also,
  rarely, sorted, reversed, or all one element where the caller gives an order (`vec_ordered`). `Swarm`:
  `tape.swarm(kinds)` draws once a case which kinds are on (each with chance one half, never none), and
  `tape.op(swarm, ..)` draws the next operation from those on, repeating the previous operation or its key with
  some chance. A test that draws operations uses it; the kinds that were off are in the failure's notes.
- S3 KEPT FAILURES (NEW src/kept.rs; check.rs `report`). A failure prints ONE line to keep:
  `blaze-sim keep: <test path> v<primitives version> <the shrunk tape as text>  # <date> <one line why>`. A
  crate keeps its lines in a checked-in `sim-kept.tapes` beside its manifest, compiled in with `include_str!`
  (nothing ambient: the file is an input of the build), and `check_kept(config, KEPT, body)` replays this
  test's lines FIRST, in file order, before any search. A line whose test no longer exists, or that does not
  parse, fails naming the line (never skipped). A line of an older primitives version is still replayed and the
  report says so. Lines are only added (a later ratchet in the gate). In `blaze test` the same lines are
  records (piece 4 of the section above): a failure CI found replays on a laptop.
- S4 VACUITY AND POWER, IN OBSERVE MODE (check.rs, search.rs, control.rs; NEW src/observe.rs). After a search:
  each labelled draw that could have given more than one value and gave one value in every case is listed
  ("never varied"); each edge kind of S1 that no case produced for a label is listed; `control` prints for each
  planted bug the case that caught it ("caught at case k of n") and a plant caught only in the last tenth of the
  budget is listed as weak. One block of lines after the test's own; nothing fails yet.
- S5 CRASH POINTS, EVERY ONE (crates/blaze-core/src/sim/, a NEW file; additive). For an operation sequence of
  bounded length, enumerate EVERY crash point (after each write, between a write and its sync, at each sector
  of a torn write up to a bound) instead of drawing one: the recovery invariant is checked at each. The random
  search stays for long sequences. Also a list, checked against the code, of what `Sim` injects and what it does
  not (a short read, a spurious wake, a completion delivered twice or late, the clock jumping or standing
  still): each missing one added behind a swarm kind.
- S6 SCHEDULES (crates/blaze-check/src/explore.rs and a NEW file; additive). State what `explore` does today
  (exhaustive, bounded, random). Add what is missing of: a preemption bound with exhaustive search under it;
  priority schedules with d change points for a depth-d bug; the schedule of a failure as a kept tape (S3).
- S7 A SIGNAL FOR THE GUIDED PHASE (after S1; guided.rs, check.rs). The coverage words of a case are: its
  reach points, the edge kind each labelled draw took, and a bucket of each labelled draw's value. No compiler
  support needed; deterministic.
- S8 THE HARVEST (the SIM INTEGRATOR; after S1 to S4 compile). Every crate that calls `blaze_sim::check`, with
  `edge-first` on, one crate at a time; the table of new failures by crate and test, each with its kept line.
