---
status: plan
summary: "The end state the audits of 2026-11-20 agree on, as three switches to complete and the layers each deletes: regions inside types with one call rule (D156), one driver whose tasks are kinds (D157), names at module grain under one crate key with cfg read (D158). Also what a request plans and what is lazy (under D157), and how compile-time code runs: blaze's own native host modules with zero-`unsafe` safe-Rust instrumented `std` (`blaze-comptime-sys`), plus an explicit `unsafe` allowlist and OS confinement or micro-VM for native tools (D175). The order, the oracles and the rule that a piece is not done while the old path exists."
date: 2026-11-20
phase: partial
built: [crates/blaze-borrow, crates/blaze-engine/src/kinds.rs, crates/blaze-answer, crates/blaze-scope/src/cells]
switches: [crates/blaze-cli/src/engine_check.rs -> crates/blaze-engine/src/kinds.rs, crates/blaze-engine/src/pages.rs -> crates/blaze-answer, crates/blaze-scope/src/resolve.rs -> crates/blaze-scope/src/cells]
---
# The end state: the switches to complete (D156 to D159)

Historical Rust compiler plan. 2026-11-20 audits in `rounds/wave-1122-arch/` (A1 borrow,
A2 command, A3 names/macros/units) and `rounds/wave-1121-sm/` (states) found four
unused names designs (~14k lines), a simulation-only driver and three layers recovering
regions erased beside D148 columns. Complete the switches below.

## Today

- **Built:** the new contract crates and modules exist on disk: `crates/blaze-borrow` (D156
  regions/instantiate/relate), `crates/blaze-engine/src/kinds.rs` and `crates/blaze-answer`
  (D157 `TaskKind` driver and stored answers), and `crates/blaze-scope/src/cells` (D158 module-grain
  name cells).
- **Not built:** finishing the live switches tracked in `tools/switches.txt` and deleting the
  old paths (`crates/blaze-cli/src/engine_check.rs`'s seven-way `checking`,
  `crates/blaze-engine/src/pages.rs`, `CrateScope` in `crates/blaze-scope/src/resolve.rs`,
  and the old server in `crates/blaze-proc-macro/src/server.rs`), plus aspect-grained item digests.

## The rules of this work

1. Ship simulated contract, live switch and deletion together (rule 79).
2. Require equal answers on tempo, reth and blaze or justify each improvement (rule 23).
3. Remove repeated work. Persist derived facts as engine tasks with keys and reads only.
4. Use states.md's eight forms. Plant controls via test-only constructors.
5. Delete dead code immediately. Removed 20 parked crates (445,814 lines) on 2026-11-20.

## D156. Regions are inside types; one call rule

Carry regions in types. Erase only for keys and trait solving. One head walk handles
elision (D155 declared counts), object defaults and late binding. Report E0106, E0261,
E0107, E0637 there. Map place origins 1:1 to type region slots.

For operators, constructors, closures, trait methods, `dyn` and function pointers:
instantiate early slots from arguments and freshen late ones → normalize via selected
impl → relate arguments/result/destination by variance → emit clause outlives constraints.
Refuse type errors, malformed records, `asm!`, missing required selection and higher-ranked
subtyping pending placeholders.

- Contract: `crates/blaze-borrow` `instantiate`/`relate` → blaze-flow via `RegionTypes`
  over D148 columns first, then in-node regions.
- Oracle: match rustc accept/reject on `tests/ui/nll`, `regions`, `borrowck`,
  `lifetimes`. Require fixture per newly accepted body. Tempo refusals <800 at switch,
  then decrease. D190 below revisits this gate.

- Deletes: blaze-flow-lower's nine call paths (`hidden_call.rs`, `impl_call.rs`,
  `generic_call.rs`, `trait_ties.rs`, `param_outlives.rs`, the elision path, `unify_call`), its
  position model (`npos`, `lay_positions`, `LaidSig`), front2 `lifetimes.rs`, most of
  `heads_regions.rs`, `borrows_ties.rs`, `RegionSink`, `soft!`, the `Arity` lookups,
  `CountsNoting`, `unmade_counts`, `impl_scope_from_text`, about 45 of the 54 refusal forms.

## D157. One driver; a stage is a kind of task

`trait TaskKind { fn plan(..); fn run(..) -> Done | Need(cells) | Failed }`.
blaze-engine runs one ready set and pool. Record reads through one host. Enter
after read producers merge. `Need` schedules producers and parks caller. Workers
write records. Deterministic merge files keys and writes answer pages. Index by
item key and kind for run/test.

- Simulate equality with phased scheduling on every history. Plant premature entry
  and dropped `Need` producer.
- Port Outline → Script → Lint → Body → Head → CrateNames (until D158) →
  UnitGraph → Manifest.

- Deletes: the seven-way dispatch in `checking`, the Names wave path, `NamesQueue`,
  `ScriptQueue`, `Pipeline`, `PoolSlots`, the per-stage scopes, `HeadsOnce` and the seeds'
  freeze-on-the-spot, member rows, listing records, the plan index, the journal checkpoint, the
  body-id table, `kept_beside`, the lines record as a second form, the page form of the answer,
  `work::Record`. The audit's estimate: 40 to 50% of blaze-cli's 30,170 engine lines.
- Utilization (D153) follows from it: U1, U3, U5, U8 are this design's properties.

### What a request plans, and what is lazy (D131 to D135)

- Shared immutable mapped records: file outlines, module names (group glob/macro
  cycles), item heads, impls by crate/bucket, per-crate `NoImplsOf` (blaze-surface,
  blaze-impls), lang items, bodies with findings/typed result/reads. Private task frame.
- Unit graph and outlines determine names/head/impl keys before execution.
  Run scripts and macro modules in graph order. Resolve modules, expand resolved
  calls, outline expansions and repeat until no calls remain.
- Check own crates fully. Order bodies by recent changes, current member, then rest.
  Print findings as available, sorted within completed work.
- Dependencies (D134): lazy path lookup (blaze-scope `cells/lazy_deps.rs`), heads
  on read, no bodies. Expand item macros and resolve impl headers once per machine
  for candidate crates identified by orphan rules.
- Pending aspect digests per item cell: function parameters/results, bounds,
  lifetimes, ADT existence/generics, fields, layout, const type/value, trait head,
  members and signatures, impl header/members. Adding a field should spare readers
  of type identity alone.
- Bulk merge store puts and answer rows in key order (rule 25). Sweep → changed
  outlines → changed cells → reverse-index readers. Skip unchanged reads.
- D135 lint task per typed body. Dispatch selected lints by node kind in one
  walk. Key by body and lint code ids (lints-stage.md). Planned `blaze test` reuse follows
  [test.md](test.md).
- Pending request-wide claims for canonical goals and generic instantiations.
  Append transitive reads on hit. Audit by recomputation. New impls invalidate
  only matching goal readers. One digest per (toolchain, lock entry).
- D132 built, opt-in: local content store across checkouts. R2 optimized std and
  popular crates. Fetch names pages by range (remote-read.md), avoid ~160 MB
  packs for 6 s work.
- Tempo cold target <10 s on 18-core Mac (2026-11-17). Investigate any stage
  exceeding 1 ms CPU/body before extending it.

## D158. Names at module grain; one crate key; cfg is read

D152: crate key = package identity without cfg, test or side. Log every cfg
atom. Lift test-view rows from base. Read script output entries as cells. Key
module links (outline, uses, globs, item calls) by text. Resolve (module,
namespace, name) lazily. Record every hop. Solve import cycles by least fixed
point. Lookup proc and `macro_rules!` expansions by call key before work.

2026-11-20 choice (`rounds/wave-1122-arch/NAMES-CHOICE.md`): blaze-scope
cells/decide.rs over D116 module tables (links.rs, blaze-surface module_links.rs).
Preserves production rules. `Decided::Wait` and `Answered::Pending` become `Need`,
`HopRow` records reads.

1. Port worlds and three plants from blaze-names-demand/source. Measure tempo
   disagreement before removal. Keep `MacroRulesVsModularized` ambiguity test.
   Run D116 `decide_check` in command on tempo, reth and blaze against `CrateScope`.
   Name and fix every disagreement.
2. Turn lookup into task needing Outline, Expansion or Root. Persist per module.
   Target shelf reach ~2.9% modules per ask. Reopen choice if whole tree required.
3. Switch readers, retire oracle. Private function addition must re-enter (1, 1).
   Remove group/edit drivers and `EditError::SolveWhole`.

- Deletes: `CrateScope` and its sections, `names_cells.rs`, the old per-module core, the three
  unchosen designs, the items record's secondary indexes, `expansion_records.rs`' dedupe after
  the fact, the proc-macro results table, `Holders`, `shared_keys.rs`, the extra key
  derivations, five of six cfg evaluators, `Condition`, `join_scripts`. About 30,000 lines.

## D159. One body, one store, one answer form; code made ahead

Audit A4 found four incomplete migrations.

- **D119 body.** Builder, evaluator and flow each lower separately (115 blaze-build
  LIR gaps, three pattern walkers, duplicate move refusals). Wire blaze-body,
  -lower, -build, -eval, -drops, -flow. Last four unused at audit, `keep_checked`
  uncalled. Body task publishes one record for all consumers. Compare both
  builders on each ladder rung and tempo body. Delete ~17k-line builder walk,
  blaze-consteval compiler and form-specific refusals.
- **Compile ahead.** Replace synchronous parent with unused blaze-run `Parent`
  and startup image (~3,800 lines). Pool builds requested instance and bounded
  callees from record. Remove second parent, `build_from` with nine entry points
  and one of startup image/start list.
- **Store.** Remove obsolete blaze-cas pack store (~49,700 lines). Collapse five
  plain interfaces to `Store`: `Sync`, lock-free proven mappings, per-worker
  segment append (U3, no arena/copy), commit by flip.
- **Compaction.** plain/core.rs `plan` rejected second segments >64 MiB, stalling
  namespaces. Merge by size tier during commit. Simulate ≤k·log(bytes) segments
  after each commit. Enable `Reached`. Delete warning, two caps and blaze-gc.
- **Answer.** Replace four forms with blaze-answer rows written during D157 merge.
- **Memory.** Replace 122 blaze-cli `'static` leaks with phase arena
  `keep(T) -> &'phase T`. Lint `leak` outside blaze-mem.
- Removed 2026-11-20: blaze-vfs, blaze-gc, blaze-storemodel, blaze-llvm and
  blaze-native-load. With pack store, ~250k lines off live path.

## The second audit (2026-11-20): six classes, six mechanisms

16:43 owner request for long-term design. Notes `rounds/wave-1123-audit2/`:
B1 forms/keys, B2 checker/flow/builder/run, B3 output/tests/proof, B4 homes/
data/crates/docs. Apply the five rules above to D160–166.

## D160. A store's format is part of its place

blaze-cas derives `<home>/.blaze/store/f<FORMAT>s<SEGMENT_FORMAT>/` from all
compatibility constants. Announce other formats once and continue in own folder.
No migration. Reclaim via expiry or `blaze clean`. Same-format corruption is a
typed refusal. Commit and open require the same validated manifest row constructor.

## D161. A task that lacks a fact waits on it; nothing starts over

Engine: park on `Need(name)`, resume after merge. Remove waves, `WAVE_CAP` and
batch bookkeeping. Checker (typeck.md): enter once after named items settle.
Claim newly inferred methods, constants and opaque types inline or park with
state intact. Report cycles by item.

Delete nine restart loops and caps (blaze-typeck `infer/mod.rs`, front2
`check.rs`, `world_items.rs` `again`, `heads.rs`, constant and builder loops),
solver-stack head reentry and D157 leftovers. Require identical findings/record
bytes on fixtures and tempo, restarted goals 74% → 0.

**Head making** (front2 heads.rs, check.rs).

1. Save owned lowering cursors and filed row ids per ADT head/body, trait head/
   members, impl, member fn, fn head, alias and trait alias. Resume at stopped
   row. Measure stalled time per head.
2. Yield `Why::NeedConst(c)` to evaluator and park frame. Remove refill, make-loop
   cap and `MOST_ROUNDS` world restarts.
3. Measure deepest tempo chain before imposing blaze-ask `Asker` depth bound
   (`crates/blaze-ask`). Replace store stack/probe. Missing published need → `AskError`.

## D162. A key is subject, producer and schema; a place is named once

Require typed blaze-cas `Key::of(schema, producer, inputs)` on put/get.
blaze-format-core reflects schema. Producer starts as binary id, later function
code identity. Old schema misses. Only external formats (Mach-O, ELF, wasm, ar,
wire CBOR) use hand numbers. Ban numbered hash domains and record `FORM`/`VERSION`.
Construct one `Home` in `main`. Ban `".blaze"` elsewhere. Share root `tools/pins/`
between scripts and blaze-toolchain compile-time constants. Ban cross-crate
`include_*`.

- Deletes: about 85 form numbers and 46 numbered domains inside binary-keyed records, the payload
  magics that repeat the key, the per-read form checks, the profile history's migration, 18 path
  constants, two of three home-root rules, the copied toolchain constants.
- Order: places first (D160), then `Home` and `tools/pins/`, then the typed key on the store with the
  numbers deleted in one batch, and only then finer producer ids.

## D163. A proof is a type in a signature

`blaze_lir::verify` → `Verified<View>` → `emit`. Gate and builder require
`Checked`. `blaze run` reuses the D159 body. Delete `LazyProgram` checks in `run/make_one.rs`
and `program/lazy/fill.rs`. Carry stored validation proof across reads (rule 74).

## D164. A finding is a record; every view is a query

Finding = rule, subject (file/item/crate), item-relative range and typed arguments.
Incomplete/refused adds typed cause and key. Notes use the same blaze-report wording
and severity table. Query records for default, `--each`, `why`, machine form and
exit status. Group by cause key. Test `World::check` records in memory, snapshot
renderer separately.

- Deletes: `Said`'s `&'static str` causes and `note()`'s sentences, `Class::Under` and the five
  grouping printers, the severity `if` chain in print.rs, the status-from-tally code, and, as tests
  are moved, the text matches (about 1,288 `.contains("` in test files).

## D165. A limit is a value a simulation draws; a control is typed

Component `Limits` holds all caps with one production default. Simulate down to legal
minima with a reach point per limit. Each parameterized plant (rule 78) requires
a control at build time. Match typed oracle errors and report failing clean runs
by plant. No production thread-locals. Test kind determines tier (unit, simulation,
world, scale, process). Optimize scale tests.

## D166. Five layers, one store, a small document set

Crates in five layers, each depending only on those beneath it: base (bstd, allocators, ids, one
record-format crate, one lexer); front end (outline, expansion, names, types and traits, the
borrow rule, the one body: `front2` moves here out of blaze-ladder); back end and runtime; systems
(the store, fetch, toolchain, sandboxes, the engine with its stages, the journal and the sweep:
the `engine_*` files move here out of blaze-cli); the binary (arguments, `Home`, printing, exit).
Crates no binary reaches leave the workspace until wired, each with a line in parked.md saying
what would wire it; the profile crate is the exception to decide by itself, since the rules
depend on it. The toolchain shelf, sources, macro and script modules and run records become
namespaces of the one store. Heads are read in place by the solver (no copy into a job store).
A design document is `current` (names its crate) or `end-state` (names the unwired crate and the
live path it replaces); the `docs` script refuses a document of a deleted crate.

## D167. Today's errors, each closed by its design (2026-11-20)

The owner, 2026-11-20 16:49: "based on errors you are having redesign architecture to by design
fix these things". Each error of the day, its class, and the mechanism that makes the class
impossible. Where D160 to D166 already hold the mechanism the row says so; five are new here.

| The error | Its class | Closed by |
|---|---|---|
| The store committed a manifest its reader refuses (a 22 GiB merged segment) | writer and reader each define "valid" | D160: one validated row type; D165: the cap drawn by the simulation |
| A new build stopped on an older store's format | a format outside any key | D160, D162 |
| Two release steps broke on data files inside deleted crates | a fact read by path from another crate | D162: `tools/pins/`, the include ban |
| The ready driver failed three fixes; the checker overflowed its stack | waiting done by restarting | D161 |
| Tests broke on a note's wording | a fact stored as a sentence | D164 |
| Planted-bug controls proved nothing for a day | a proof matched by substring | D165 |
| Three writers could not say whether a form number had to change | identity kept by hand | D162 |
| One macro call's bodies checked as one 28.6 s task on a 16-core machine | grain coarser than the design's | NEW (a) |
| Names waits: rounds with 0.1 s of work take 42 s and 26 s, and the profile does not say on what | a wait with no name in the answer | NEW (b) |
| The file-event model passed while the real service failed | a model never held against what it models | NEW (c) |
| A lifetime behind an attribute was miscounted, then the same in the impl reader | two hand walks of one syntax | NEW (d) |
| The install was verified on a fresh home only; a failed run's home was deleted | a check that cannot see the failing case | NEW (e) |

(a) **Body grain holds for bodies a macro wrote.** A task is one body (or a batch sized by
predicted cost, never by origin): a macro call that writes thousands of bodies is thousands of
tasks. The largest single task bounds a stage's wall time, so the profile prints it against the
stage's wall as a ratio with its floor (rule 67).
(b) **A phase's wall is accounted for.** Every stretch of a stage's wall is work or a named wait
(rule 15), and the text profile prints, per stage, wall = work + waits by what was waited on; an
unnamed remainder over 1% is a finding of the profile itself. With D161 a task waits on a name, so
the name is at hand.
(c) **A model is held against what it models.** Every simulated outside service (the file-event
journal, the file system's sync and rename, the clock, the process host) has one conformance
suite of cases that runs unchanged on the model and on the real service; a case added for a bug
found on the real one is added to both by construction.
(d) **One walk per syntax.** A generics list, an attribute list and an item header are each read
by one function in blaze-file-items over the lexer's tokens; a second walker of the same syntax is
refused by a lint naming the first.
(e) **A real run meets real state and keeps its evidence.** The real-run script has an upgrade
case (the previous binary makes a home, the new one runs on it) and a large-store case; a scratch
home is kept, with its path printed, whenever a command in it fails.

## D168. An edit costs the body it changed: the edit path's floor (2026-11-20)

The owner, 2026-11-20 17:33: "look at architecture and see how we can improve incremental times
... insanely fast ... otherworldly". MEASURED (tempo, one body edited, release build c1725wave42,
`reports/score-c1725wave42/tempo-score.edit.profile.txt`; the no-op beside it): the edit is
1.21 s and the body's own check is 31 ms of it; the no-op is 0.22 s. Everything else is a cost
that does not depend on what was edited.

| Stretch | Edit (ms) | No-op (ms) | What it does today | Floor |
|---|---|---|---|---|
| Bodies stage beside the body | 587 | 0 | opens the whole scope for one body: 1,204 names records (1.0 GB mapped) asked 96,285 times, 29,771 dependency heads listed to read 4, 150 member rows read, 624 scope crates | the 33 cells the body's last read list holds |
| Plan | 187 | 0 | reads 1,797 of 1,797 unit and file rows, stats 920 sources, writes a plan index | the changed file's row |
| Scripts | 123 | 0 | two build scripts run again (68 ms each) because a `Given` they read whole moved its key; 55 ms planning the next round | 0: no read of theirs moved |
| Journal | 99 | 141 | two file-event streams made, replayed, flushed and stopped | under 1 with a live helper holding the stream; today's cost with none |
| Sweep | 45 | 52 | stats 191 of 1,249 files for 1 event in 1 folder | the files told |
| The body | 31 | 0 | one small function; most of it is a run's setup (seeds, lang index, evaluator prefix) | 1 to 2 for a body this size |
| Print | 23 | 0 | replays 491 files' sections | the lines that moved, or one stored block |
| Open checkout | 22 | 22 | not yet sampled | 1 |
| Layout, start, rest | 20 | 7 | | 5 |

Tempo targets: small edit ~30 ms with helper, ~130 ms without, no-op <10 ms
(~40× and 20× gains). Gate on edit and no-op scoreboard. Print each counter
against floor (rule 67), require ≤2× floor.

1. D157/D161: outline journal changes, wake changed-cell readers via stored
   edges, recheck reads against merged state. Remove stage plans and member scans.
2. Map on first cell lookup. Prefetch body's last reads as D161 gate. Resolve
   crate/module directory once, load seeds/lang items on request.
3. Split script `Given` by file, environment name and directory listing.
   Re-enter only for changed reads.
4. Rule 70: expiring helper owns journal stream. Answer changes since P over
   Unix socket in <1 ms. Never build. Require equality with direct replay
   (D167 c). Stat reported files only.
5. Persist answer page deltas. Reuse rendered block or splice changed sections.
6. Open checkout/store via one pointer read. Startup cost targets mapping only.

## D169. Every stretch says what it used, not only how long it took (2026-11-20)

The owner, 2026-11-20 17:44: "the data should include allocations too ideally or other things
statistics you could find to figure out why things are slow". MEASURED on the same one-body edit
of tempo (1.21 s, the body 31 ms), from the process's own totals: 17.9 billion instructions
retired, 0.82 s of user and 0.35 s of system time, 1.06 GB allocated on the global heap (0.92 GB
freed), 154,194 page faults (2.5 GB resident at most), 21 mmap, 32 munmap and 102 mprotect calls.
The totals say an edit of one function touches gigabytes; nothing says which stretch does.

One meter, read at the points where time is already taken: a snapshot of this thread's counters
(`Meter::now()`), and a stretch's use is the difference of two. Counters: allocations and bytes
by allocator (global heap, each frame tag), frees, the largest single allocation; page faults and
pages mapped; instructions and cycles (the thread's own counters; a macOS private call is allowed
by rule 45, commented and tested); system calls by kind with their time (open, stat, read, pread,
mmap, fsync, the journal's); store gets, distinct keys, bytes read, bytes copied, puts; bytes
hashed and hashes made; lock and park waits. Every row of the profile that has a time has these
beside it: the command's phases, each stage and wave, the slowest tasks, and per body the mean
and the most. Each counter that has a floor prints it (rule 67). The meter's own cost is stated
and measured: counters are thread-local adds, read without a lock, and a build with the meter
compiled out is byte-equal in what it stores.

## D170. Everything the binary reaches is a sans-IO state machine on bstd (2026-11-20)

The owner, 2026-11-20 17:47: "is everything sans io and written with bstd? this should be a
requirement and you should rewrite everything to be this and explicit state machine"; "and if
bstd need to be changed then fix it"; "first analyze everything and then do a mass rewrite in
parallel". The analysis is three reports and one inventory in the notes
(`rounds/wave-1124-sansio/`: inventory.csv, A-base-and-bstd.md, B-middle-layers.md,
C-top-layers.md). MEASURED: 108 crates reached by `blaze` and its launcher (665,000 lines); 42
`#![no_std]` at the root; 28 marked sans-IO at the root; 2,775 `Global`; 293 `Alloc::global()`;
7,431 allocating calls with no allocator named; 85 `thread_local!`; 22 crates naming third-party
packages; no crate clean on every count; and no lint or ratchet that checks any of it runs.
FOUND by reading: most crates are already pure logic; the debt is a few shared seams, a dozen
places where IO is mixed into logic, the test plants, and allocation; about 60% of the top
layers' `Global` sits in code D156 to D168 delete; about 27,000 lines of the middle are called
by nothing reached. 55 crates no binary reaches are out of this work.

**The conventions (every brief quotes these).**
- C1 ALLOCATOR. A function that allocates takes `alloc: Alloc<'_>`; it is generic over
  `A: Allocator` only inside a collection type or a measured hot loop naming its frame. Never
  `Global`, never `Alloc::global()` (tests too: a test makes a frame or uses
  `blaze_own::testing`), never a default type parameter `= Global`, no `// alloc:` hatch.
- C2 CONSTRUCTORS. A type with choices is `T::new(TOpts { .. })`: choices required, tunables
  defaulted, a bool parameter an enum. Collections keep `new_in(alloc)` until the owner says
  whether the rule covers them (the allocator is their one choice and `new_in` names it).
- C3 NOTHING AMBIENT. A core takes no `Cx` and no capability: time is a value (`now: u64` in
  nanoseconds, a `Deadline`), environment and configuration a value struct its driver built. A
  driver takes `cx: &Cx` and named capabilities; below bstd a per-driver context built once in
  `main`. No `static` or `thread_local!` with state, except the allocator, the profile ring and
  the signal handler, each named and capped.
- C4 ERRORS. A typed enum a module, naming the item and the rule; no `String`, `format!` or
  `io::Error` in a public signature.
- C5 THE MACHINE. Logic that waits, interleaves or speaks a protocol is
  `struct M { state: State, .. }` with `State` an enum and no flags beside it;
  `new(MOpts)`, `step(&mut self, now, event) -> Result<(), E>`, `next_effect(&mut self)`,
  `next_deadline(&self)`, `state(&self)`. A codec is
  `feed(bytes) -> Progress` and `finish()`. A driver is thin straight-line code: it owns the OS
  handles, turns effects into calls and completions into events, and decides nothing.
- C6 TESTS. A planted bug is a `P: Planted` parameter with `NoPlant` in shipped code
  (blaze-own planted.rs; D165); a machine is proven in blaze-sim with `controls` and `plants!`;
  a driver has a conformance case (D167 c).
- C7 THE GATE. A crate is done when its root says `#![blaze::sans_io]` (a core) or names itself
  a driver, its ratchet rows are zero (std and alloc lines, `Global`, ambient reach, third
  party), the lints are at deny in the crate, and its tests pass. The lints
  (`sans_io_core`, `std_use`, `implicit_allocator`, `process_static`) are implemented and the
  ratchets run in the test round and CI before any crate is called done (T0).

**Decided with it.** Windows is out of
scope now; blaze-sys's `windows/` seam keeps a place for it. `Alloc::global()` and
`SharedAlloc::global()` go everywhere. CPU feature detection goes through blaze-sys. Tools that never ship in the binary
(the model checker, the allocation counter, the derive macro) are exempt from C1. Vendored
cryptography and QUIC are not touched without the owner's word. Code the end state deletes is
not converted first; its replacement is written to these conventions from the start.

**The waves.** T0 the gate. W1 the leaf crates (41 crates, 54,000 lines: plants, root
attributes, the few ambient sites; public APIs unchanged), in parallel. The seams, each one
whole port with its callers: blaze-format-core's `Writer<Global>` default and `Persist` (13
crates); blaze-core's `Effect` and `Completion` payloads off the global heap with a typed
`IoError` (59 files, 8 crates); the parser's per-thread buffers as a scratch the caller passes
(8 caller crates); blaze-typeck's one allocator split into scratch and output. Then the middle
crates in parallel, blaze-mem and blaze-core driver by driver, bstd, the proc-macro host, and
the top layers' kept files (about 600 `Global` sites, 625 `format!` refusals, 25 plants, one
serve loop for run and test, a status machine, `main` taking its grants).

## D171. A worker's state is a value the pool owns, in typed columns (2026-11-20)

The owner, 2026-11-20 18:47, on a per-worker context: "YES add that ... should it kinda be like
an ECS too (so people can add arbitrary things)". Today a worker's state hides in thread-locals:
blaze-mem's frame stack and tag counts, the trace ring's per-thread half, the meter's counters,
test plants (85 `thread_local!` in the reached tree). A simulation cannot give each simulated worker its own, and nothing
in a signature says the state exists.

`Workers` is built once, in `main`, by the pool's options. It has the few fields bstd itself
needs (the worker's id, its scratch frame, its trace sink, its meter, its random stream) and
TYPED SLOTS for everything else. It takes the ECS's storage and not its machinery: a slot is a
column, one cache-line-separated cell a worker, indexed by the worker's id; a worker is the
entity; there are no archetypes, queries, names or `TypeId` lookups.
- A slot exists only by registration: `let key: Slot<T> = opts.slot(|worker, alloc| T::new(..))`
  before the pool is built. `Slot<T>` is a `Copy` token only that call makes, so a key without a
  column cannot be written and "missing" is not a state (rule 76). Reading it is two indexes.
- A crate adds its own (the checker's per-worker tables, the store's per-worker segment writer
  of D159, the engine's result buffer) without bstd knowing the type; `main` is where each is
  named, as it names its grants.
- A core never sees `Workers`. Its driver takes the cell and hands the core `&mut T` (C3).
- The cell is reached only inside `cx.on_worker(|w| ..)`, a closure that cannot wait, so nothing
  of a worker is held across a wait (rule 27) by construction.
- A simulation builds `Workers` for its simulated workers; a test builds one.
- Deletes, as each moves: blaze-mem's thread-local frame stack and tag counts, the meter's
  thread-local counters, the plants' thread-locals. The trace ring below bstd stays the one
  static C3 allows; code that has a `Cx` writes its spans through the worker's sink.

## D172. The open questions of D168 to D171, decided (2026-11-20)

The owner, 2026-11-20 18:49, asked which way each should go: "just do the best long term option
yea / whatever makes u happiest". Each decision is the one that leaves less to maintain and
nothing to remember.
- COLLECTIONS keep `new_in(alloc)`. The Opts form is for a type with choices; a collection's one
  choice is its allocator, and `new_in` names it. Rewriting 8,000 call sites would add no
  information. (C2 stands as written.)
- THIRD-PARTY PACKAGES leave every crate the binary reaches, except the
  vendored cryptography and QUIC (rustls, ring, quinn-proto with bytes), which stay behind thin
  drivers and are not edited: an own TLS is a security decision of its own, not a cleanup.
  serde, serde_json, url, imbl, sonic-rs, tracing, stacker and rustc-stable-hash go, each
  replaced by the tree's own crate (blaze-serde and blaze-serde-derive are already deleted); libc calls move behind blaze-sys; objc2 moves out of bstd into the application crate
  that needs it.
- CODE NOTHING REACHED CALLS: what is plainly dead is deleted (stdx, `Screen`, the legacy
  `Report`, blaze-protocol's `follow.rs` and its serde CBOR, `HashCons`, blaze-launch-rt's
  daemon path). What is a capability blaze will want again (the
  manifest's cargo layer, blaze-resolve, blaze-source: making and updating a lock file) leaves
  the workspace and is recorded in parked.md with what would wire it, on these conventions
  (done 2026-11-27 for the cargo layer, blaze-resolve and blaze-source: 2544cddab3).
- ONE HTTP CLIENT: bstd's, as a sans-IO machine over the one `Effect` boundary; blaze-http keeps
  the protocol cores (h1, h2, QUIC) and loses its own client.
- THE JOURNAL HELPER is built (D168, 4): it is the only way under a hundred milliseconds from a
  cold process, the rules allow it, and killing it changes no answer.
- RUN AND BODIES WITH NO TYPED RECORD (toolchain and dependency bodies): there is one check and
  it is the engine's. A body `run` needs that has no record is a `Need` for its `BodyCheck`
  task: the engine checks it once, stores the record, and `run` reads it. `SecondCheck` and the
  lazy program's own front end are deleted at that switch; nothing checks a body twice and
  nothing falls back.
- A FETCH'S BOUNDED RETRY (blaze-fetch `tries_most`) goes: a failed fetch is a typed error
  naming the source (rule 3); the user asks again.
- UNVERIFIED WORK IS NOT STACKED ACROSS SEAMS: while builds cannot run, new work is additive
  (a new crate, a new module, a base addition); a seam that changes a shared signature waits
  for the pile before it to compile.

## D173. There is no global allocator to reach; the heap is a grant (2026-11-20)

The owner, 2026-11-20 18:53: "ideally no global allocator and need explicit". Three things share
the word and only one may survive. (1) `Global`, the type: gone from every reached crate (D170
C1). (2) A way to get the process heap from anywhere: `Alloc::global()`,
`SharedAlloc::global()` and `Heap::process()` (blaze-own alloc_ref.rs, a `const fn` any code can
call) all go: the process heap is a GRANT. `main` names it in its signature (`heap: Heap`, as it
names `out: Out`), and it is passed down like any allocator; a test makes its own. (3) Rust's
`#[global_allocator]` static: blaze's own crates are `#![no_std]` with no `alloc` crate, so they
cannot name `Box::new`, `Vec::new`, `String` or `format!` at all: that is the compiler's
refusal, not a lint's. The static exists in exactly one place, the binary crate, for exactly one
reason: third-party code compiled into the binary (the vendored cryptography and QUIC)
allocates through Rust's hook. It is named the foreign heap, it is counted by the meter (D169)
as its own line, it has a cap, and the gate proves no blaze crate links `alloc`. When the last
third-party package goes, the static goes. The gate and the lint read one table of the statics
C3 allows (the foreign heap, the profile ring, the signal handler).

## D175. Compile-time code is blaze's own native host modules with instrumented `std`; `unsafe` and native tools go to OS confinement / micro-VM

The one statement of how compile-time code runs (revising this row and D193 (1)). blaze compiles
proc-macro crates and pure-Rust build scripts itself, off `blaze-lir`, to native host modules
(`crates/blaze-export/src/native_dylib.rs`, `native_so.rs`, driven by
`crates/blaze-cli/src/native_module_compile.rs`) linked against zero-`unsafe` safe-Rust
instrumented `std` (`crates/blaze-comptime-sys`), and runs them in-process under explicit grants
(`crates/blaze-proc-macro/src/host.rs`, `script.rs`: no ambient files, network or clock; bounded
memory and timeouts, rule 18). An existing crate's macro runs unchanged: its `proc_macro` library
is blaze's. Code requiring `unsafe` (gated by an explicit allowlist) or native tools and C-linking
build scripts (`cc`, `clang`, `cmake`) runs under OS confinement (Seatbelt on macOS, Landlock and
seccomp on Linux) or blaze's hypervisor micro-VM sandbox (D177's `Level::Execution`), which is not
run without the owner's word. blaze's own code needs no macro: `#[comptime]` reflection (Tier 0).
- Deletes: the interim `proc_macro_modules` builder (deleted), the superseded
  `wasm64`/Wasmtime runtime, and `blaze-wasi`.
- Oracle: each of tempo's macro expansions and build-script outputs matches deterministically across
  runs; a macro or script that reads what it was not granted is refused by name.
- The C compiler runs confined natively or in the micro-VM (D174).

## D177. One way to run a program hermetically, in bstd (2026-11-20)

19:09 owner request. Combine bstd `Spawner::start`/`start_served`
(procs/linked/run.rs, linked lifetime, typed streams/channel/exit, simulation),
D175 `blaze-comptime-sys` confinement/read lists and authorized execution
isolation for D174 C, comptime, build tools and tests.

`cx.hermetic(HermeticSpec { program, args, env, roots, clock, seed, budget, deadline, streams, level })`
returns exit, outputs and blaze-roots `Checked<ReadList>`. Inherit nothing.
Supply read-only trees and one output directory. Simulate same interface.
Refuse unavailable levels by program and level (rule 9).

- `Level::Inputs`: enforce inputs and report reads via macOS Seatbelt or Linux
  Landlock/seccomp. Determinism depends on program (pinned tools).
- `Level::Execution`: control scheduling, time and addresses. D175 instrumented
  host calls or hypervisor only where allowed. Historical proposal required
  owner approval.

Coordinator decisions (2026-11-20): `hermetic: Hermetic` grant from `Spawner`
and `Clock`. Keep Linux `clone(CLONE_VM|CLONE_VFORK)`. Before `execve` run
fixed data-driven `prctl(PR_SET_NO_NEW_PRIVS)`, `prlimit64` rows,
`landlock_restrict_self` and seccomp. No allocation, locks or parent writes
outside child stack and one error slot. Failed step exits child, parent names
step. Refuse `socket` and restrict files instead of user/network namespaces.
Keep macOS `sandbox-exec` since `posix_spawn` lacks Seatbelt attributes.

- **Provider.** A process started with
  `__BLAZE_PROVIDER=1:<seed, 64 hex digits>:<wall>` in its environment gets `RandomState`'s keys,
  `fill_bytes` and (when `<wall>` is a time) `SystemTime::now` as functions of the seed alone,
  read from `environ` before `main`, each child given its own derived seed; with no variable std
  is the nightly's, byte for byte (`library/std/src/sys/provider/`). This is how `HermeticSpec`'s
  `clock` and `seed` reach a program on Rust's std. Built in library/std, not wired: nothing in
  crates/ sets the variable. A build script's or proc macro's wall clock is the build's
  `SOURCE_DATE_EPOCH` when set, recorded as a read; `Instant` is always real.
- **The twice-run check** (not built): on request, each hermetic run is made twice with equal
  inputs in fresh roots and the outputs compared byte for byte (exit, streams, every output file);
  a difference is an error naming the program and the first differing file, so a nondeterministic
  tool is found and named, never hidden by the store.

## D178. Telemetry is a property of bstd, not of each crate (2026-11-20)

19:22 owner request. Replace command-specific phase, stage, Names and body
instrumentation at bstd allocator, driver, wait, lock, span and pool boundaries.

One typed `Report` per run and `cx.span`, deterministic encoding and text,
delivered to `main`'s granted sink. No ambient switch. Levels: `Totals`
(always-on thread-local adds), `Spans`, `Detail` (site allocations, stacks).
Require identical stored bytes across levels. Domain counters only through
D171 worker slots (e.g. bodies checked, records read).

- D169 usage plus named waits and lock holders. Per-name 64 power-of-two
  buckets with median, p99 and maximum.
- IO by effect: count, bytes and same latency distribution. Separate syncs.
- Pool: work/park/idle per worker, task count, longest task, 100 ready-depth
  samples, reason idle (nothing ready or all waiting).
- At exit, longest work/wait chain and span sum vs process totals with gap.
- Remove phases.rs marks, engine_times.rs tables/timeline and per-stage
  `used` plumbing after parity.
- The unreachable profile crate was removed on 2026-11-27
  (D216) with its Parquet history, flight recorder, watchdog, `blaze debug sql` over DuckDB,
  `BLAZE_PROFILE`, the query engine over it (blaze-rel), its benches (blaze-bench) and the
  any-program profiler under it (ix-prof, and its explorer server and `blaze run --prof` design).
- **Built (2026-11-27).** The `Report`, its cells, sinks, chain and sampler are
  crates/blaze-std/src/telemetry.rs and telemetry/; `blaze` runs at `Spans` under `--stats`
  (printed to stderr) and at `Totals` otherwise. A command's own profile, each phase's tasks
  planned and entered, wasted entries and why each task was entered, is `.blaze/profile.txt`
  (crates/blaze-cli/src/phases.rs, print.rs).
- **Spans and events are blaze-trace's** (crates/blaze-trace). A site is static data the macro
  makes where it is written (name, target, level, file, line, field names) with one state word;
  a span's edges and an event are fixed 32-byte entries in the calling thread's ring, timed by
  the CPU's counter, with no `dyn` call, allocation or lock; a `Sink` is the other reader. The
  process's profile ring is one of the statics C3 allows. The macros keep the call shape the
  crates wrote (`info_span!`, `warn!`, `field::Empty` then `record`), and a site nobody records
  costs one relaxed load and a branch. The old `0001-no-tracing` patch and vendor sync script are gone. The QUIC core
  now lives in `crates/blaze-quic`.
- **The sampler is part of it** (the owner, 2026-11-20 19:31: "ideally ... have some kind of
  sampler or something that you can figure out hot spots ... by default"). Counters say how much
  a span used; only a sampler says WHERE in the code. The runtime owns one: a sampler thread
  that, every period (a value in the runtime's options; a millisecond by default at level
  `Spans`, off at `Totals`), takes each worker's program counter and frame-pointer chain and the
  span the worker's cell says it is in, into a bounded per-worker ring (GATHERED, D179). On macOS
  by suspending a thread and reading its state (the kernel's thread calls); on Linux by a
  per-thread timer whose handler reads its own context, or the kernel's sampling ring where it
  may be opened. Parked workers are not sampled (the cell says it is parked), so the table is
  on-CPU time, which the system's `sample` cannot give without filtering. At exit the report
  holds, for the run and for each span: the functions on top of the stack by share, and for the
  top few, who called them; names come from the binary's own symbol table, read once at exit.
  Addresses, not names, are what is stored while the program runs. The same table with the
  processor's counters where the kernel grants them (instructions, cache and branch misses a
  function). This is what today's survey for vector code did by hand with the system's sampler
  and a script (tools `tempo-sample.sh`, `sample-leaves.py`); those go when this prints the same.

## D179. State shared between workers is one of three shapes; a lock is the named exception (2026-11-20)

The owner, 2026-11-20 19:23, on "state shared between workers should be one of three things":
"ok then design for this". The design is three primitives in bstd, each with one job, so that
code which shares state picks one by name and a lock is what is left when none fits.

1. **PUBLISHED: written once, then only read.** `Published<T>`: one owner fills it, and from the
   moment it is published it never changes; readers take `&T` with one atomic load and no lock.
   Reading it before it is published is not an error and not a spin: it is a `Need` (D161): the
   task parks and resumes when it is there. Its bulk form is the record: written once to the
   store, read in place by every worker. Heads, names, outlines, impl tables, the plan, the
   toolchain's facts: everything a stage produces for later stages is this.
2. **GATHERED: each worker writes its own, one owner merges.** `Gathered<T>` is a column of the
   worker cells (D171): a worker reaches only its own cell, with no atomics at all; the owner
   calls `gather` at a boundary it chooses (a tick, the end of a stage, the end of the run),
   when no worker holds a cell, and merges the cells IN WORKER-INDEPENDENT ORDER (by key, never
   by which worker or when: rule 25), so the result is the same on 1 and on 128 workers. Results
   of tasks, findings, read lists, counters and telemetry, store segments being written, IO
   submissions: everything workers produce in parallel for one consumer is this. A queue from
   workers to one owner is this shape with the merge done as items arrive.
3. **CLAIMED: the first to ask makes it; the others take what was made.** The claim table
   (blaze-core claim_table.rs, with its linear `Claim`): keyed by what is to be made; a worker
   that claims a free key makes the value and publishes it; one that finds it made reads it; one
   that finds it being made parks on it. Lock-free on every path, and what is made is a
   `Published` value, so 3 ends in 1. Anything computed on demand by whichever worker needs it
   first is this: a head, a constant, an instance, an interned value.

**The exception.** A `Lock` or `ReadLock` (always named) is for state that is mutated in place
by several workers and can be none of the three: the tree is to have very few. Each one says, at
its construction, which shape it was tried as and why that failed (an attribute the lint reads,
not a comment); the gate holds the count of locks in shipped code as a ratchet that only falls;
and the profile's `locks:` section (waits by lock, the holder that caused them, and the locks
never contended) is how a lock that should be one of the three is found.

**What becomes what** (from reading; the list is completed by the writer on the locks piece):
bstd's `World` lock on every IO submit and poll: GATHERED (a submission ring and a completion
queue a worker; the lock stays around the driver alone). The engine's results: GATHERED (it is
already merged by one thread at a tick, D157). The store: PUBLISHED records, GATHERED segment
writers a worker, one owner for the head's flip (D159). Heads, names and impl tables: PUBLISHED
through CLAIMED. Interners: CLAIMED (a value is interned once, by whoever meets it first). The
meter, the trace and telemetry: GATHERED. The proc-macro host's condition variable and threads:
a machine fed by events (D170), which is GATHERED with one owner.

**Between processes.** No build lock: any number of commands run at once against one store
(cargo makes a second build wait, "Blocking waiting for file lock"). Each output is committed by
an atomic rename or by the head's flip (D159), so a second command never waits for a first.

**Proof.** Warm no-op and hot-read throughput is measured on 1, 16, 64 and every core and must
scale near-linearly. A run under `perf c2c` must show no shared cache line written on the read
path.

## D180. No package from a registry: fifteen names to zero, the rest pinned in the tree meanwhile (2026-11-20)

The owner, 2026-11-20 19:40: "can we try to vendor all of our crates (no crates from crates.io)
or control all of our own". The scope already says blaze's own code uses no third-party crate;
this makes it a counted goal with an order. Measured on the verification tree (cargo metadata,
normal and build edges from the `blaze` binary, every platform): 107 crates of ours, 5 vendored,
and **205 registry packages**; but only **15 third-party packages are named directly**, by 21 of
our crates, and each brings a closure:

| named directly | by | closure | how it goes |
|---|---|---|---|
| wasmtime | none | 0 | done: replaced by direct native host modules with zero-`unsafe` instrumented `std` (`blaze-comptime-sys`) plus OS confinement / micro-VM (D175) |
| sonic-rs | none (2026-11-27) | 62 | done: blaze-report writes JSON with blaze-json (ec6b8a2a32) |
| quinn-proto, rustls, bytes | blaze-http | 62, 51, 1 | LAST: blaze's own TLS 1.3 and HTTP client; until then vendored and pinned (they are vendored today) |
| ring | blaze-remote | 45 | the remote is built, off unless chosen; `ring` stays under its `sign` feature and leaves the `blaze` binary |
| stacker | stdx | 37 | stdx is deleted (D172); deep recursion is a frame with a stated bound |
| url, imbl, rustc-stable-hash | none (2026-11-27) | 36, 10, 1 | done: the cargo layer, blaze-resolve and blaze-source are parked (D172, 2544cddab3); manifests are read by blaze-toml and typed paths |
| serde_json | blaze-script | 15 | one JSON reader and writer of the tree's own |
| windows-sys | blaze-core, blaze-mem, blaze-check | 10 | blaze-sys declares the Windows imports itself (`windows/`, `raw-dylib`, no import library), the seam that keeps Windows's place while it is out of scope (sys.md "Windows") |
| serde | none (2026-11-27) | 7 | done: records are blaze-format and CBOR; the derives went with it |
| libc | nine crates | 1 | blaze-sys is the one home of kernel calls (D170) |
| tracing | blaze-proc-macro | 4 | spans are bstd's (D178) |

- **The count is a ratchet in the gate**: registry packages reached by the binary (205 today),
  names of third-party packages in our manifests (15), and the same two for the whole graph with
  test edges (274 packages). Each only falls; a new name is refused.
- **Order**: what is already decided and blocked on nothing but the tree compiling (windows-sys,
  libc, tracing, stacker with stdx, ring out of the binary, the cargo layer's four, sonic-rs,
  serde), then TLS.
- **Meanwhile nothing is fetched to build blaze**: when the count has fallen to what is truly
  left (the TLS and QUIC closure), that remainder is placed in `vendor/` pinned by digest and the
  workspace builds with the registry replaced by it, so a build of blaze needs no network and no
  registry. Copying all 205 into the tree today would add tens of megabytes of code that the same
  month deletes; the lock file already pins every package by checksum
  until then.
- **Test-only packages** (the official blake3 crate a cost example compares against, and the
  like) are named in one list with the reason each is there; a comparison that has done its job
  is deleted with its package.
- **Open for the owner**: TLS and its cryptography are the one place where "our own" carries a
  security cost; the lean is our own with the system's verifier for certificates, proved against
  the standard vectors, and vendored until that exists.

## D181. What a command shows while it works: the answer's own state, in the user's words (2026-11-20)

19:50 owner request. Replace five-second growing counts and debug keys with
progress derived from stored answers and worker state.

1. Weight owed work by previous cost per key. Start edits with counts
   (`1 function to check, 4 scripts to ask`). Cold: `found so far 1,206 · still finding`
   without percentage. Record estimate error, show on request.
2. Show longest active tasks from D171 cells by typed subject (crate/version,
   file or item path), e.g. `build script of librocksdb-sys 0.17.3 (22 s)`.
3. Follow named waits from answer (D161, D178): alloy-primitives names ←
   sol! expansion ← librocksdb-sys script (22 s, 1 core).
4. Show invalidation cause: `orderbook.rs changed → is_empty rechecked; its 3 callers stand (signature unchanged)`.
5. Print findings immediately above live region. Keep findings and summary in scrollback.
6. End with checked count, elapsed, rechecks and errors. `--why` adds critical chain.

Versioned deterministic CBOR (rule 33): known, started, waiting, done, finding,
phase. Terminal, CI, editor and agent read `--events <fd>`. Reuse for D178
totals, `blaze why` and timeline. Sample D179 cells ≤20 Hz without per-task sends.
Render changed frames only after 200 ms. Plain logs on phase completion or a
task passing 10 s. Use synchronized terminal output, `file:line` hyperlinks,
native progress indicator and tone colors. Clear before `run` child output.
First-call compilation silent unless requested.

Pure snapshot → frame (ready state, workers, history costs, clock, terminal
geometry and capabilities). Simulate timing, graphs and sizes. Require fit,
no hashes and identical frames for differences outside visible tasks.
Delete `engine_status.rs` line, blaze-screen and debug names.

## D182. Block storage is a capability; the store's bottom is a range of blocks (2026-11-20)

The owner, 2026-11-20 19:55: "should bstd have a raw nvme thing in case you are handed raw nvme
or a raw block thing ... capabilities can depend upon"; then "ok do this". bstd gains a grant,
`Block`: a range of durable blocks, with nothing said about what is behind it.

- **The interface** (effects of a sans-IO machine, as all IO is): read and write at
  block-aligned offsets and lengths; `Durable::Yes` on a write (durable when it completes: a
  forced-unit-access write where the device has one, else write then flush); flush; discard; and
  the device's FACTS as a typed value read once at open: logical and physical block size, the
  largest write the device completes all-or-nothing, the queue depth, whether a volatile cache
  sits in front, the size. Offsets and lengths are types that are aligned by construction
  (rule 76): an unaligned write cannot be written.
- **What stands behind it**: (1) a preallocated file (every Mac, every test); (2) the simulated
  disk, with crashes that tear unsynced writes at the device's atomic unit and no smaller;
  (3) a raw block device on Linux through the ring, buffered by default so mapped and in-place
  reads keep working (rule 51: the page cache is the only cache), direct IO a separate measured
  choice; (4) native NVMe commands only when a measurement asks. One capability, each driver
  held equal by the same conformance suite the file drivers have (D165).
- **Capabilities compose**: a store is made from a `Block` or from a directory; a directory-like
  capability can itself be made over a `Block`. `main` is handed what the machine has
  (rule 75; main names its grants) and nothing above changes.
- **Why**: on a one-function edit about a tenth of the command's CPU is `open`, with `stat`
  and `read` beside it (sample of 2026-11-20); a store in one range of blocks opens nothing by
  path. The day's durability bug class (a new folder never made durable in its parent) has no
  folder to occur in. And where the device states an atomic write unit, a page of that size
  cannot tear, which is the fact the verify-once proof of the pages wants.
- **The store's bottom becomes a seam** (rule 78): one type parameter, `OverDir` and
  `OverBlock`, each instantiation run through the store's crash simulation with the same oracle
  and tested equal in what a reader sees. `OverBlock` lays segments out in the range itself (a
  superblock pair for the head, written in turn; extents; a free map rebuilt from the head).
  `OverDir` is today's store and stays the default until `OverBlock` passes on tempo.

## D183. A CAD library in blaze: models are programs over an implicit kernel, every result a record (2026-11-20)

20:01 owner request: importable general CAD builder on bstd, cross-run reuse and
mesh optimization for ships. First proof (rules 7, 82): port the existing ship
(2,188 lines Python, build123d/Open Cascade) and load it in the game.

**Model.** One canonical asset (20:06). Rust builder, later comptime. Typed
parameters define variants, named parts, child hierarchy, material zones/roles,
frames, sockets, mates, joints, mass, collision, gameplay metadata and detail rules.
Use typed `patch` → `check` transactions with structured diffs and rollback,
including imported changes. External viewers may consume exports. Keep build
deterministic and free of registry dependencies, C++ kernel, third-party physics
or mesh optimizers (D180).

**Field.** Typed signed-distance expression graph, one tape, three interpreters
(libfive/Fidget/nTop): SIMD points, intervals proving full/empty cells and pruning
tapes, derivatives for normals and curvature. Compose unions, cuts, shells,
offsets, rounds and blends. Distinguish exact distance from bounds in types
(rule 76). Re-distance bounds before exact shells/offsets. No trimmed spline
surfaces or native STEP. Open Cascade headers are c.md rung X3 for possible
STEP exchange via C++ import (20:07).

Solve mates/joints between named frames into exact transforms. Reference material
zones/details by fields, never transient faces or edges. Exclude seams, vents
and fasteners from coarse levels and colliders. Typed lengths, angles and masses
(D184). Require byte equality across machines and worker counts via blaze-math
floating-point functions (rule 25).

**Output.** Refine octree where intervals contain surface. Fit vertices to tangent
planes to preserve sharp edges. Prove watertight manifold with bounded error.
Preserve creases and material boundaries in simplification. Generate LODs,
renderer clusters, cache-ordered quantized buffers, one acceleration group per
articulated part, convex or primitive colliders, integrated mass and inertia,
walkable volumes, material roles, articulation, entity prefabs and binary glTF
with part metadata. Ray-march previews and goldens. Scene description later.

**Author API** (20:04). Single operation per purpose. Typed named options (D126),
no positional floats. Errors identify part, operation, value and accepted range.
Return typed bounds, volume, mass/centre, thinnest wall, clearances, interference,
disconnected pieces and plane slices. One-call six side views, three-quarter
view and field sections. Compact part tree with dimensions, frames and mates.
`min_wall(2 mm)`, `no_interference()`, `fits_within(..)` report location and
measurement. Compile and run the example reference in tests.

**Incremental engine** (first outside consumer). 20:10 targets (rule 67):
unchanged model <50 ms to identical bytes without new geometry. One dimension
changed in a 100-part ship: preview <100 ms, mesh file <1 s. Rehash ancestors
in microseconds. Reevaluate cells whose shortened tapes depend on the edit,
restitch their triangles, rebuild affected part's LODs, clusters and collider.
Write file from records. Print cells evaluated vs retained.

20:19 storage decisions refine the initial per-result cache:

1. Build geometry in part frame. Hoist rigid placements and mirror flags before
   hashing. Rotation changes one scene matrix with zero geometry/disk work.
   200 equal bolts share one geometry.
2. Compose transforms, normalize rigid placement, order commutative operands
   and remove identities.
3. Fixed-point authored values (whole nanometres), snap solver outputs before
   keying. Key by expression digest, tolerance and algorithm identity (rule 52).
4. Compare lookup vs recompute cost per stage. Recompute cheap fingerprints,
   tapes and single-cell triangles. Count operations × points, independent of
   machine load. Hash-cons equal submodels in bounded session memory. Save
   expensive bricks, meshes, levels and colliders only at checkpoints (commit,
   passing check, export). No intermediate drag writes. Report reads, writes
   and work below threshold. Storage choice must preserve bytes.
5. For internal moves, invalidate old and new regions. Exclude others only
   by proof. Check node boxes before intervals and transform query boxes into
   local frames to tighten bounds.
6. Refine below coarse cells so previews and finer exports share records.
7. Cell crossings and vertex depend only on key. Shared triangles derive from
   both cells by one deterministic boundary rule.
8. Initially bound simplification cost by moderate part sizes. Later use
   fixed-border patches and recompute only changed patches.
9. Include neighbour keys to declared reach for re-distancing and large blends.
   Print reach to expose nonlocal costs.
10. Preserve named-frame references across shape edits.
11. Publish whole records atomically. Equal keys require equal bytes. Claims
    avoid duplicate work.
12. Algorithm changes retire old keys. Retain checkpoint roots. Collect
    unreachable records oldest first to size budget without blocking runs.

Crates: `blaze-math`, `blaze-units`, `blaze-cad-field` (graph, tape, interpreters),
`blaze-cad-mesh`, `blaze-cad-out`, `blaze-cad` (parts, frames, mates, patches and checks, the
builder; the crate people import).

## D184. Quantities are typed, in bstd (2026-11-20)

The owner, 2026-11-20 20:04: "bstd maybe should have units in there too ... idk if that is like
const generics". Yes: `blaze-units`, re-exported by bstd. A number with a meaning is a type that
says so (rule 76). Two things make a quantity, and both are in the type:
- its DIMENSION (length, time, mass, angle, bytes, a count): `Length * Length` is an `Area`,
  `Length / Time` a `Speed`, and adding a length to an angle does not compile;
- its KIND, where one dimension has meanings that must not mix: CPU time and wall time are both
  seconds; bytes allocated and bytes resident are both bytes; a count of tasks is not a count of
  pages. (The coordinator misread the profile three times on 2026-11-20 by mixing exactly these.)
A quantity is stored in ONE base unit (metres, seconds, kilograms, radians, bytes), so there is
no unit conversion bug inside a program; units exist only at the edges, in named constructors
and accessors (`Length::mm(2.0)`, `.as_mm()`), and in printing, which picks the unit for people.
- **Const generics, later.** The general form is one type `Quantity<const D: Dim, K>` whose
  products compute the dimension in the type. That needs arithmetic on const generics, which the
  pinned nightly has only as an incomplete feature; so the crate is a closed table of named
  quantities and their products, written so each name is an alias that the general form can stand
  behind without changing a caller. When blaze's front end has the arithmetic, the table becomes
  the general type (rule 55: own the language).
- **Users from the first day**: the CAD crates (lengths, angles, masses, D183), and the meter
  and telemetry (`Nanos` by kind, `Bytes` by kind, counts by what is counted, D178), whose
  printed lines then cannot put CPU seconds under a wall-time heading.
- Integer and float carriers are separate types (`Nanos` is a `u64`; a `Length` is an `f64`); no
  implicit conversion between them.

## D185. No kernel floor; the best interface each kernel has, chosen once from probed facts (2026-11-20)

The owner, 2026-11-20 20:27: "no minimum kernel version I agree, but it should be the most
optimized API for each kernel version". Both hold together by one mechanism, which is the
design's own ("decide at run time: a version swapped into a slot"):
- **`KernelFacts`**: a value made ONCE at start by probing what this kernel offers, never by
  parsing a version string (distributions backport): each fact is the answer of one cheap call
  made for the purpose (the ring's own probe of its operations; a system call that reports "not
  implemented" for a number; a feature flag the kernel exposes). It is handed down like the clock
  and the allocator (rule 75), and a child blaze starts is handed its parent's.
- **A slot per operation with several forms**, each a strategy at one seam (rule 78) and each
  held equal by the same conformance tests: waiting on many things (`futex_waitv` where present,
  else one futex and a wake word), closing a range of descriptors (`close_range`, else a walk),
  starting a process (`clone3` with a pidfd, else `clone`), file facts (`statx`, else `fstatat`),
  opening beneath a root (`openat2` with resolve flags, else the checked walk), ring operations
  by what the probe lists (linked timeouts, direct descriptors, multishot accept and receive,
  zero-copy send, the NVMe passthrough command), atomic writes (D182), Landlock by its level.
- **This is not a fallback** (rule 3): nothing is tried and then quietly tried another way. The
  form is chosen from a stated fact before any work, the choice is printed in the profile
  (`kernel: ring ops N of M, waitv yes, clone3 yes, openat2 no ...`), and an operation that has NO
  form on this kernel is a typed refusal naming the missing fact.
- **The floor is whatever the oldest form needs**, stated in one table with the kernel that
  introduced each better form, so "what would a newer kernel give this machine" is a line the
  profile can print. The same on macOS by its own facts (the OS version and symbol presence,
  rule 45).

## D186. PROPOSED: one way to make, key, store and read a result (2026-11-20; under outside review, rule 66)

20:43 owner request for correctness by construction and IO/memory/CPU efficiency.
Verification tree: 33 command `engine_*.rs` files (31,500 lines), 44 puts, 33 gets,
15 manual key domains and 34 format constants. D187 below revises this proposal.

| bug found on 2026-11-20 | the choice that was free to be wrong |
|---|---|
| two values under one key (typed body record) | a key built by hand from some of the inputs |
| a failed fetch replayed as an answer | "done" and "failed for a reason outside" stored alike |
| every page hashed on every command (24% of an edit) | the reader decides whether to verify |
| 1,368 pages read for one function; all 128 header shards still | code may loop over every name |
| grains rebuilt from 624 crates' rows each command | a derived value with no home, so remade |
| a new folder never made durable; 17 store tests red | each write site chooses its syncs |
| a format-4 store stops a format-5 binary | a format is a constant, not a place |
| half a megabyte of locals in one function's frame | results passed and held by value |
| meter numbers wrapped across a switch | two snapshots subtracted without saying whose |

**Proposal before D187.**

1. Sans-IO `Task::run(input: &In, ask: &mut Asks) -> Out`. Reflect all `In`
   fields (rule 56). Record every other input through `Asks`. Content-key typed
   output. Replace command-store calls and manual domains with tasks.
2. Keyed reads or park (D161). Planner-only iteration. Derivations are tasks.
3. Certify `Made(out)`, `Stood(proof)`, `Refused(finding)`. External
   `Owed(why)` cannot certify.
4. Decoder requires `Proved<'a>` via segment seal once per boot (rule 74).
5. Mapped fixed-width columns ordered crate/file/item. Persistent fixed-slot
   hash index changes buckets only. Target one page per lookup.
6. Unsynced append, one group commit at head flip. Crash sees old or new head.
   Use D182 storage.
7. Separate format directories (D160), schema digest in every key.
8. Command owns stage state by mutable reference. Bound stack frames by lint
   and run a full check on a stated small stack.
9. D179 worker sharing, batch hashes, D184 quantities, D178 automatic
   telemetry for tasks made/reused, pages, hashed bytes and floors.

Tempo one-function edit target (rule 67): tens of read-list/index pages,
kilobytes hashed (file and new records), one commit, one body and lint, <100 ms.
Measured 187 pages (108 MB), four scripts, 0.6–1.2 s. Original rollout (rule 79):
small contract crate with simulated store → port each phase under tempo parity and
delete corresponding `engine_*.rs`.

## D187. The outsider's verdict on D186: rebuild narrower, on the seam that exists (2026-11-20)

Accepted rule 66 review: use D157 blaze-engine kinds.rs
`TaskKind::run(cx, src: &Recorded, task, out) -> Ran` and `Ready` instead of
adding a third driver. Gate store changes on green crash simulation.

- D168 forward wake replaces four whole-workspace planner loops. Delete
  pages/headers.rs secondary index (108 MB). Retain answer pages. In-place
  hash index violates deterministic write-once layout and needs a crash protocol.
- Keys identify questions and include producer code and schema (D162). Validity
  comes from cell reads via `Recorded`. Avoid post-hoc whole-record widening.
  Validate only woken tasks. Maintain whole-set views by delta as derived kinds
  (trait impls, exit status, printed answer, dependency roots, GC reach, cold plan).
- Open: append out-of-line posting deltas for hot cells with 100k readers.
- Model visible-but-unsynced state before separating process mapping and
  durability. One edit commit, cold checkpoints, concurrent commands merge at flip.
  Verify per-block checksums on first touch or bound segments (one was 22 GiB).
- 128 cores × 30 µs tasks require millions of merges/s. Batch by worker and shard
  ready set. Retain outcomes (`Fault` → `Owed(cause)`), proved bytes, format
  directories, frame lint and small-stack test.
- First day: dry run on tempo pages. Outline edited file → compare cells →
  lookup readers → check woken read lists. Require one body + lint, ≤~50 answer
  pages, zero header shards, ≤10 ms warm. If met, port Body onto `Ready` with
  100 ms target. Hundreds of pages indicate layout work (hot lists, scattered reads).

Risks: duplicate drivers split fixes. Coarse checker reads defeat edit target.

## D188. What 44 scoreboards say: the utilization budget, and the changes the data asks for (2026-11-20)

The owner, 2026-11-20 21:03: "redesign for optimal IO, mem and CPU utilization based on all our
historical data". The data: every tempo scoreboard on record (reports/score-*, 18 to 20 Nov; the
table is `tools-1119/s/tempo-history.py`), tonight's function-level sample, and the profile's own
accounting. What it says, measure by measure:

**CPU.** A first check uses 35 to 45% of 16 cores (about 1,200 CPU-seconds in 190 s). The Bodies
stage is full (55 s wall, about 1,000 CPU-s); the Names stage runs on TWO cores (83 s wall, 166
CPU-s) and its own profile says why: 95.5% of its wall is "a task whose producers had ended, not
yet admitted", against a critical path of 34.9 s. And Names cost a third of this until one
nine-line change on 18 Nov 22:36 (macro modules built with debug assertions: 21 s and 50 CPU-s
before, 78 s and 153 CPU-s after). On an edit one core works for a second to check one function
for 36 ms.
**Memory.** Peak footprint is 27 to 34 GB on every run, whatever was checked: it does not follow
the work. Tonight: regions 17 GB at the end of Bodies and never given back, frames 4.9 GB, heap
4.9 GB; one crate's names task holds 2.3 GB of scratch; 668 GB of heap is allocated and freed in
one check outside any span; 10.7 million soft page faults (171 GB of pages touched once).
**IO.** No block IO at all (everything is in the page cache): the cost of IO is system calls and
copies. An edit reads 65 MB through 172 pages; a first check copies 1.0 GB of names records at
put; the stored answer is 2.8 GB in 30,000 pages.
**Correctness, as a series.** Refused by the borrow check: about 2,000 on every build until 19
Nov 13:26, then 11,055, now 6,162, with a cause that did not exist before. Nobody saw it.

**The budget** (rule 67: stated so it can be missed), for tempo on 16 cores:
| | today | budget | from |
|---|---|---|---|
| first check, wall | 190 s | 60 s, then 35 s | Names at its critical path; then the path itself shortened |
| cores busy, first check | 6 of 16 | 14 of 16 | one ready driver, no rounds, no admission wait |
| peak footprint | 34 GB | 8 GB | a fixed frame a worker, returned; records read in place |
| heap allocated | 668 GB | under 20 GB | per-task frames; no allocation where a borrow does (rule 11) |
| edit, wall | 1.0 to 1.2 s | 100 ms | D187 |
| edit, bytes read | 65 MB | under 3 MB | D187 |

**What changes** (each is the data's own finding, in the order of what it buys):
1. **The Names regression is undone first**: the macro's crates keep debug assertions; the
   standard library under them does not; a module's compiled native code is a record a machine
   keeps. Back to about 21 s and 50 CPU-s. (With a writer.)
2. **One ready driver for every stage** (D187): a task runs the moment its producers end. For
   Names alone that is 83 s to the 35 s critical path; it is also the edit path's fix. Then the
   path itself: one crate's names are one task of up to 7 s (`coins_ledger`, `zerocopy`): item
   grain (a file's or a module's names a task) is the design's own rule and is not true here.
3. **Memory follows the workers, not the project**: each worker has one frame of a stated size,
   reset per task and returned at a stage's end (the regions line must fall, not only rise);
   a task that needs more than its frame says so by name; expansion scratch for one crate is
   bounded by streaming expansions to records. The profile already prints "kept past the phase":
   it becomes a gate.
4. **No copy on the way to the store**: a record is built in the bytes it will be stored in
   (1.0 GB "copied" at put in Names becomes 0); read in place.
5. **The borrow-check regression is found from its two refs** and undone. (With a writer.)
6. **The history is read by a tool every time**: every scoreboard ends with its numbers against
   the best on record and the word REGRESSED where it is worse (done: `tempo-history.py`; tonight
   it prints eleven). A regression is then seen in the run that makes it.
7. **The poles are profiled, then cut.** On tempo's cold check the slowest single tasks are a
   build script (`librocksdb_sys`, 50.8 s) and proc-macro calls of 9 to 28 s
   (`storable_arrays!`, `sol!`). Each is P0 until its span tree says where the time goes (rule
   16): for the script, what it runs (a C++ compile is done once per machine by the shared
   store); for a macro, whether it is the module's compile, its execution, or the tokens crossing.
8. **The answer is stored as it is made.** Storing the 2.82 GB answer in one pass after Bodies
   took the footprint from 10.7 GB to 32.9 GB, the whole peak of the command. Each stage's rows go
   to their pages when the stage merges, written by the workers, and leave memory then. The
   read-edge index is written in the same pass (82 bytes an edge is the floor; 21.5 M edges on
   tempo). Judge: no "answer stored" phase over 1 s.
9. **A worker writes its own record.** The coordinator's `put` between stages cost Names 19.8 s
   and Heads 3.6 s. The record's key and bytes are the worker's and the store's put is by
   content, so the worker puts and the merge files the key. Judge: put on the coordinator under
   1% of the stage.
10. **A script that reads git facts does not gate the bodies.** Build scripts whose reads move
    with the working tree are entered on every edit and run before Bodies, though a body waits
    only on what it reads. With the ready driver (item 2) they run beside it.
11. **The edit's Bodies stage is sampled before it is designed.** The stage costs about 20 times
    the body's own check. The rows name suspects, not causes: a body with no macro asks 1,107
    expansion texts, 150 member rows are read to list one file, the names records of 1,204 crates
    are opened. The floor is the body's own reads.
12. **The other floors.** Cold wall = max(longest chain of dependent tasks, CPU / workers) plus a
    tail under 2 s. No-op: the certificate read and the journal's new ids, under 30 ms. Memory on
    an edit: under 100 MB.

## D189. The outsider's verdict on block modules: rebuild; block scopes are the body's own (2026-11-21)

Rule 66 review after three fixes: rebuild. Synthetic modules for almost all
blocks helped ~100 tempo bodies but raised Names CPU 54.7 → 81.4 s, Heads
126 → 153 s. Following dependency `$crate` callees reduced expansions alone.
Earlier split: body lowering resolved functions/consts/uses, names library
resolved structs/impls/modules, `scope_table.rs` bridged both.

1. Scan body by text key. Keep block tree, item statements, macro calls with
   `#[cfg]` and `surface_by_text`. Set for item-position impl, extern block
   or attribute outside fixed inert list (derive, attribute macro,
   `macro_export`, `no_mangle`, `export_name`, `lang`, `panic_handler`,
   `global_allocator`, `used`).
2. Names solves module items only. Scanner lifts literal body
   `#[macro_export] macro_rules!` to crate root. Refuse expansion-generated
   body exports by name.
3. Key `MacroEffect { emits_surface, binds_at_top }` by definition. Follow
   `$crate` callees against finished names, including current crate.
   Proc macros set `emits_surface`.
4. Between Names and Heads key a surface pass by file text and names reads.
   Include bodies flagged by scanner, calls emitting surface or binding at
   top, and inputs containing item words, attributes or unproven nested calls.
5. For each such body, `BodyScope(body)` expands calls and solves block tree
   with existing solver against fixed module names. Write impl rows and
   reachable local heads keyed by (body, ordinal). Reuse at body check.
6. Other bodies invoke same `BodyScope` during lowering only.
7. Target no earlier body task/record, one lookup and record read per call.
   Names ≤20 Nov 22:55 profile (23.5 s wall, 54.7 s CPU).

Review sample: 6,576 of 13,833 tempo workspace bodies contain calls, only
18 contain literal block impl/derive/export. Of 185k vendored bodies 1.3%
qualify by text. ~2,300 serde derive `const _: () = { .. impl .. }` blocks
become small tasks. Resolve macro definitions before classifying calls.

It deletes: blaze-scope `blocks.rs` and `expanded_blocks.rs`; in `resolve.rs`: `make_blocks`, the
block-module branch of `expand_call` with `LITERAL_BUILTINS`, `block_places`, `MAX_BLOCK_DEPTH`;
the `is_block_module` cases in cells; `NestedItem::body_writes`, `Nested::writes`,
`makes_module`; the module-key derivation in front2 `scope_table.rs`, `WrittenBlock` in
`scoped.rs`, `LocalKind::unplaced`. The special cases of the second fix (extern-block lang rows,
the kept statement `#[cfg]`, a body `include!` planned as a data read) become ordinary work of the
body's lowering.

Proof before the old path is deleted: (1) a world test: an upstream body writes `impl Tr for X {
type A = Local; }` and a downstream body calls a method on `<X as Tr>::A`; (2) `use
dep::emits_impl as format; fn g() { format!(); }` is a surface body, with the planted bug of
skipping the `MacroEffect` lookup; (3) on tempo the impl table from the new path equals the
current one key for key.

## D190. The outsider's verdict on call relating: finish D156; the old call paths are frozen (2026-11-21)

Rule 66 review: rebuild via D156 (20 Nov 13:40). Freeze additions such as
“closed call through the impl row” and `JoinedSuperset`. Eleven production
paths paired flow positions with slots, erased types with second-pass columns
or checker rows by ordinal. Exact `Slot::Joined` requires substituting impl value.

Existing: `crates/blaze-borrow` inst.rs and relate.rs, `CallRule` in
`crates/blaze-borrow/src/lower/one_call.rs` (`Production = OneRule`), per-call
oracle.rs. Verdict baseline tempo 02:20 c0220wave84: 14,995 checked, 1,513
refused (~1,000 here), 564 distinct false findings (159 “must outlive”).

Required facts:

- Per call-like expression retain `FnDef(item, erased args)`, adjustments,
  written `'static`/owner lifetimes. Per body map erased projection or trait
  ref to `Impl`, `ParamEnv`, `OpaqueBound`, `ObjectBound` or `Builtin`.
  Keep closure signatures, kind, upvars. Instantiate from heads in borrow
  lowering. Never store instantiated signatures or region variables in typeck.
- Add variance per ADT parameter (invariant `Option<&'static str>` →
  `Option<&'a str>` wrongly requires `'a: 'static`), inferred outlives
  (RFC 2093), impl where-clauses (omission unsound), opaque captures and bounds.
- Record coarse steps in binary/aggregate `unify` and inexact `relate` before
  reporting findings.

Order, preserving builds and tempo scores:

1. `OldPaths` changes only to record stricter steps.
2. Census tempo with both paths. Print oracle counts and `OneRuleWhy` histogram.
3. Isolate positions vs slots behind seam, including closure, await, value
   and own-signature relations.
4. Fix in census order: selection table, closure/future slots, variances,
   inferred outlives.
5. Switch and delete together on exact-tree census: ≥14,995 checked, ≤564
   findings, zero “fewer pairs” outside hub calls, rustc `nll`, `regions`,
   `borrowck`, `lifetimes` fixtures pass with planted `OneRuleDropOne`.
6. Add in-head `RegionTypes`. Require identical per-call constraints on tempo
   before deleting D148 columns.

Target: only `HigherRanked` refusals, zero false call findings.

## D193. What a day of real runs changed: six revisions, and the order (2026-11-21)

The owner, 2026-11-21 17:03: "given all of these revise the architecture and implement in parallel
what u think the best long term architecture is". Evidence: eleven real runs on tempo (check 0
errors; 215 of 454 swept tests; `run` stops in C) and the first three on turso (2801, 1827, 115
errors). Nothing above is withdrawn. These six follow from what stopped the runs, and each names
what it deletes.

1. COMPILE-TIME CODE IS BLAZE'S OWN, NOW (D175, which states how). Evidence: on turso the interim
   module builder (cargo and rustc to wasm, rule 1's largest open bug) failed 10 of 148 modules
   with four tool bugs, its keys hold the whole lock so two projects share almost nothing (5 of
   148 reused from tempo), and bindgen scripts cannot be wasm at all: they are native tools.
2. A PROBE IS ANSWERED BY THE THING IT ASKS ABOUT. A build script that runs `rustc` on a snippet
   is asking blaze: the snippet is checked by blaze's front end for the asked target and the
   answer is a record keyed by the snippet (autocfg, rustix, proc-macro2, thiserror). A script
   that runs `cc` is asking the pinned clang: it runs, hermetically (D177), and the answer is a
   record. Deletes: `tools/pins/answers/*`, `CannotAnswerYet`, the harness that fills tables by hand.
3. ONE PINNED WORLD FOR NATIVE TOOLS (D192): the base tool set by digest, seen through hvbox's
   synthetic root (`/tools`, `/package`, `/out`, `/sdk`), `Level::Execution`. Seatbelt stays as
   `Level::Inputs` until the owner's first hvbox run passes its checklist. Deletes: `host_tools`.
4. NATIVE CODE OF A DEPENDENCY IS BUILT WHEN ITS FIRST SYMBOL IS BOUND, one image per links
   component (measured: building a test program's whole closure took tempo from 215 passing
   tests to none). The start image holds no deferred C.
5. NO ANSWER IS `None` ACROSS A CRATE BOUNDARY. Three of today's false errors were an unknown
   read as an absence (an impl that could not be filed; a glob import of a crate whose names
   failed; a constant's proc macro with no runner). D161 already says a task that lacks a fact
   waits; the guard is a type: a lookup that crosses a crate returns `Known(T)`, `Absent` or
   `Unknown(Cause)`, and only `Absent` may become an error. `Option` is banned at those seams.
6. THE EMITTER'S SCRATCH REGISTERS ARE TYPES. A flag register reused as an address scratch gave
   61 false overflow panics. In blaze-emit and in the fast tier a scratch register is a value
   taken from and returned to a small set, so two uses cannot overlap; every `test` run can be
   asked to compare a function's result with the LIR evaluator (`--differential`).

What `run` uses, stated (the owner asked): today the `Reference` tier, crates/blaze-emit: one
forward pass, every value in a stack cell, no optimization. Copy-and-patch stencils are parked
and their crate is deleted. The decided fast tier (D97 to D100, backend-next.md) is the
stencil idea with registers: one analysis pass, one emission pass with a greedy allocator,
composed from a table of templates that are data. CORRECTION (17:40, from the writer who read
the tree): it IS built (crates/blaze-emit `compose/analysis.rs`, `compose/emit.rs`, `table_gen/`,
`tier_tests.rs`) and is not the default; what was missing is typed scratch registers (now
`compose/scratch.rs`), far frames and their templates, and the switch. The switch happens when
the equality tests and every ladder rung pass at both tiers.

Order. In parallel now, disjoint files: (1) piece 0, the proc-macro program's interface crate and
its oracle against today's expansions; (2) the rustc probe; (3) the base tool set and hvbox's
root; (4) the component image. After tempo's ten packages are green: (5) as one port per seam;
D158's crate identity (a dependency bump re-keys every dependent item today: handoff e1), as
one port. (6) with the fast tier.

## Order

Initial parallel work: D157 driver, D156 borrow contract and rustc fixtures,
D158 names choice, dead-store/crate deletion and compaction. Then port smallest
stages first, switch region lowering, combine D158 with D152 `ItemKey` migration
and switch D159 builder. Before each switch save round ref and test round.
Tempo scoreboard must not regress errors or unchecked items.

Second audit order (parallel across disjoint files): D160 directory + validated
rows → D162 `tools/pins/` + `Home` → D164 findings → D165 typed controls/limits →
D161 engine then checker → D163/D159 run → D156/D166 mapped heads + regions +
call rule → D162 typed keys and number removal → D166 layers/docs.
