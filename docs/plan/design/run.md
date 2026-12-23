---
status: plan
summary: "`blaze run` and `blaze test` from checked bodies to a running program, with no executable written; `blaze build` exports one from the same records. End state (corrected 2026-11-16): a code record per instance and tier, position-independent, every outside reference through an import word that is the run's slot word; a stub a slot until its first call, which places a known record in-process or asks the parent (`blaze run` itself) over a socket pair, the record made then if absent; one placement, one release store, every waiter woken; callees compiled behind on idle cores; dependency bundles mapped in place; a repeat places the last run's records ahead of `main` in about 5 ms. Then the pieces and what of them is built. Below: blaze-run's sans-IO machines (Parent, Slots, FirstCall, Heat, Tier, Registry, Tests), the run path's."
date: 2026-11-16
---
# Run and test

Historical Rust driver plan. Andrew, 2026-11-15: no daemon, “everything in JIT world”.
`blaze build` exports (supersedes D83). Edits publish on next run. Live edits via
blaze-launch staging and gates remain future work. D147/D151 below revise D113 admission.
The native compiler currently reruns every requested test.

## End state (D113, 2026-11-16 evening: the whole run, redone)

Andrew, 19:30, after a 15.9 s hello world: "completely redesign blaze run to be sota".
Priority: incremental time and lints after restart → memory → cold time → nonblocking
cleanup → disk use. Target 128 cores and typical Macs. Share across worktrees by default.
Remote cache optional. Goal: rerun only affected tests.

18:12 measurement: library work 16.2 of 16.3 s (core/alloc/std names 5.1 s,
18,900 bodies checked and lowered 9.3 s, instances 1.8 s). Own code ~10 ms.
The old run checked bodies before computing code keys, built a program-wide table
and resolved all crates up front. Repeat `blaze check` found its answer by key in
2–3 ms (28.5 M instructions, 19:0x).

Cost tracks edits and execution. Reuse blaze-drive's first four stages (rule 30).

1. **Sweep** (blaze-cli sweep.rs, built). Stat only the previous answer's reads.
   The checkout pointer holds path, 40-byte stamp and content id. Skip locked
   dependencies. Even a sibling `target/` with 374,012 entries cost nothing.
   - Length, mtime, ctime and inode hint when to rehash. Omit device number (Linux
     restarts). Key by content. Rehash bytes each task actually reads and stop with
     `Changed` on mismatch. Never file changed bytes under an old id.
   - Drop stamps within one filesystem tick of sweep (control `RacyTrusted`). Use
     local clock with 10 ms minimum, 1 or 2 s on coarse filesystems. For shared
     volumes use an unnamed file's stamp at sweep start.
   - Serial won on tempo (870 files, 0.51 ms). At 100k files (~60 ms) batch by
     folder via pending `Effect::StatMany`. Narrow via persistent journals (macOS
     FSEvents event id, blaze-core kqueue watch) or expiring helper (rule 70).
     Lost history requires all stats.
2. **Certificate** (blaze-drive `cert_key`, built). Hash tool, command and input
   digests. Recompute directory tree along changed paths only. A hit supplies gate
   answer and start list. Share certificates, pages and answers in user store
   (drive.md). Checkout holds one leaf table and last answer per request shape.
   New worktrees hash once (parallel blake3, D96). Planned: use local or trusted
   builder map of git blob id → content id for clean tracked files.
3. **Forward.** Changed files → changed items → readers of changed facts. A body
   edit leaves other task keys stable. Propagate changed outputs only: opaque
   `impl Trait`/async auto traits and layout, const/static values, nested impls,
   exported macros, later line numbers (drive.md D114). No resident dependency graph.
4. **Original gate** (revised by D147). Start at `main`. Follow `BodyCheck` references
   across workspace, including all program impls for trait/`dyn` calls (front2
   reach.rs). The answer retains this task set. Extend from changed bodies only.
   Check misses in parallel before run. Reject errors before effects. Deferred
   network sends could block, so reject speculative execution with held outputs.
   `Gate::Beside` for tests only: start immediately, stop on first error, withhold
   verdicts until check finishes (bottom.md 11). Dependencies use shared checks
   or check on first code request. Refusal of a dependency building on pinned
   nightly is a compiler failure naming the body.
5. **Code** (D106 corrected). `Code(instance, tier)` key: symbol, body text key,
   producer (D105), target, tier, profile including panic strategy. Validate reads
   by individual digest: typed `BodyCheck`, callee names (also bodies if inlined),
   signatures, constants, static initializers, vtable shapes and hidden layouts.
   Lower directly from typed body. Delete `make_instance`'s second check and
   front-end entry (rule 74). No crate-wide invalidation. Use item-relative sites
   and place panic locations from `Lines` so line shifts only replace data.
6. **Launch.** Separate process (D103). Place start rows, resolve on first call
   and compile likely callees on idle cores as below.
7. **After.** Keep start hints separate from test results. Follow [test.md](test.md)
   for entered functions, static reach after threading, seeded entropy and traced
   external reads. Disable placement ahead in tests. Add reads to checkout sweep
   and store common suite reads plus per-test differences. D113 allowed clock
   samples but excluded non-loopback sockets and unsandboxed spawns. The test plan
   distinguishes wall time. An expiring helper tiers sampled functions
   (backend-next.md) and writes records only.

**Floors** (ms; "measured" where a run in the notes gave it; the rest derived and to be replaced by spans):

| Stage | hello world | 1M lines, 100k files | Today |
|---|---|---|---|
| blaze starts | 1.5 | 1.5 | bottom.md |
| sweep, nothing changed | under 0.1 | 60 serial (0.6 us a stat, measured on tempo's 870: 0.51); 2 to 8 with `StatMany` or a journal | tempo 0.51 measured |
| certificate, one read | 2 | 2 | hello 2 to 3 measured; tempo 13 against a floor of 2 (drive.md) |
| start to `main` (spawn 1, maps 0.3, placing behind) | about 5 | about 5 (placing is behind `main`) | 15,900 (ratio 3,000) |
| one body edited: + hash and split its file, 1 check, 1 Fast build | about +3 | about +3, plus 2 a MB of the edited file (target; the outline is 12.8 a MB today, tempo.md) | 110 on `check` (measured); run: 15,900 |
| a signature edited: + its readers' checks | readers x one check / cores | same | every body of the file (drive.md, D114) |
| a `pub` item added in a base crate | one outline, its askers' cell checks (1 us each) | same: no code record above it moves | every crate above re-solved; every code key above moved |
| another command after this one (`check`, then `run`, then `test`) | no file hashed again | same (one leaf table a checkout, a last answer a shape) | every file hashed, a full walk |
| a new worktree, equal content | hash once, then finds | 100k files hashed on all cores; none once the git-blob map is in | no memo |
| a branch switch of 5,000 files, each seen before by anyone | 5,000 finds: about 5 | same | not measured |
| after a restart, nothing changed | the stats, cold: to measure (macOS: the change journal narrows them; Linux: every stat, in batches) | same | not measured |
| after a pull CI certified | three round trips: the certificate, its pages in one batch, code by range | same | not built |
| cold, nothing in any cache | the reached workspace bodies / cores, plus names (5.1 s today for core, alloc and std alone) | bodies / cores | 16,300 on one core |

Measured body means: run walk 0.35 ms, drive 1.56 ms. Need phase spans (D114 point 6),
cold bulk directory reads, slot overhead and tempo's first-call count before useful output.
Local std/dependencies share by content. Opt-in remote-read retrieves matching CI
certificates after `git pull`, else batches by key. Verify signatures before mapping.

**Review 20:07, REVISE.** B1 missing inputs → 3/5. B2 snapshot and clock → 1
(bytes verified since 20:33, volume timing pending). B3 unsafe reuse → 7.
M1 unsafe replay → start list. M2 broad keys and duplicate checks → 5.
M3 worktrees/restarts/pulls → 2 and floors. M4 gate → 4. M5 placement → below.
Minor revisions: costs, common reads, idle release, pin and run segment.

**2026-11-16 gaps in priority order.**

1. body_types.rs gap (a): cross-file signatures with unchanged exports could leave stale
   checks. Record each signature digest.
2. File text around bodies invalidated all 100 bodies in drive test. Implement
   `Signature` for reader-only invalidation.
3. Main-thread `CrateScope` resolved whole crates (tempo 1,034 in 5.1 s).
   Implement `ModuleScope` and `Group` over solver cells.
4. Replace blaze-cli store.rs `PackStore` (whole unsynced pack per command, merge
   past eight) with blaze-cas mapped segments, generations and grace-period compaction.
   In-place reads, crash safety and nonblocking cleanup depend on this.
5. Drive `Code` returned `NotBuilt`. Move ladder records to stage 5.

### The child and the parent (D113's stage 6)

> Withdrawn from the architect's first draft (coordinator, 14:30): the eager build before `main`, the image bound
> ahead of time at fixed addresses with an edit rewriting posted words, and the patched clone. Kept: record, bundles.

Estimates pending hello world and tempo profiles.

- **Code record.** blaze-code `record` tag 27, PIC and relro per instance/tier.
  Targets (space, symbol). AArch64 Load `adrp; ldr`, Call `adrp; ldr; blr x16`,
  Relro `adrp; add`. Stage 5 key and reads.
- **Slot table.** Reserve code and import words together within 4 GiB `adrp` range.
  Child assigns one 8-byte word per encountered function instance, static, vtable,
  TLS and C name. Call/Load point to that word. Function pointers, vtables and
  relro use stable entry thunks (`ldr x16, word; br x16`) across tier changes and retirement.
- **Stub.** One immutable mapped segment across programs. Per slot AArch64 8 bytes
  (`adr x16, .; b head`), x86-64 16. Shared head and resolver (blaze-launch-rt
  arch.rs, built). Passing the index from each caller would permanently cost an
  instruction/site. First call costs 3+2+3+~24 instructions for site, stub, head
  and register saves, then enqueue and wait.
- **First call.** blaze-run `first_call::FirstCall` serializes first binding.
  Bound callers return immediately. Known record (history/offer) costs ~2 µs to
  place. Unknown → control thread asks parent over descriptor 3 socket pair
  (blaze-launch bounded deterministic CBOR). Parent = `blaze run` for child's
  lifetime. Return pack location, map read-only, no record bytes on wire.
  Estimate ~15 µs RTT plus lookup. `Parent` coalesces compilation across threads
  and runs with deadline.
- **Who places.** Corrected plan lets demanding thread place known records by
  atomic bump and slot CAS (unbound → placing → bound). Control thread handles
  parent offers/requests. Copy via write view, maintain caches (macOS
  `sys_icache_invalidate`, Linux `dc cvau`, `ic ivau`, `membarrier` SYNC_CORE),
  register unwind info, release-store once, wake all to reload. Kernel wait return
  synchronizes waiters. Reuse freed ranges only after all threads pass an epoch
  (`Slots`). Batch barriers until a test cites the architecture guarantee allowing
  fresh addresses to skip them. Then synchronize cores once per reuse epoch.
- **Executable memory.** RX/RW aliases via macOS `mach_vm_remap` or Linux double
  memfd mapping. blaze-launch-rt sys.rs measured 2026-11-15: ad hoc signed works,
  hardened runtime kills even with `allow-jit`, `allow-unsigned-executable-memory`
  works. Reject `MAP_JIT`/`pthread_jit_write_protect_np` because program JITs can
  flip the thread switch. Reserve macOS `F_ADDFILESIGS_RETURN` (~50–100 µs/file)
  for bundles.
- **Compiled behind.** Publish queues unknown Func targets at `Callee` priority
  in prior first-call order. Keep last free worker available. Place offers immediately.
- **Start list.** Replaces morning run record. One mutable root per user, program
  and request shape. At exit write certificate and ≤8,192 (symbol, code key) rows
  ordered by first call in start window. Skip unchanged writes, last writer wins.
  Same certificate: place directly while starting. Estimate 1.5 ms start + 2 ms
  certificate + 1 ms spawn + 0.3 ms bundle mapping, ~5 ms to main, 5.2 ms to
  finish hello vs linked 4.5 ms (1.15×). With forward proof rebuild dirty rows
  at `History` priority on idle cores. Without proof (undo, pull, another worktree)
  resolve every symbol through drive (~1 µs/row). Never trust stale keys.
- **Run segment.** Child maps growing file. Parent commits at exit and at most
  10 s apart. Crash loses uncommitted work. Pin records under named root for run
  lifetime. Release front-end state after 1 s idle and restore from records (rule 70).
- **Panics.** Unwind strategy in key. Register landing pads and unwind words before
  publication, withdraw at free (launch-rt unwind.rs). One area finder on macOS
  (`__unw_add_find_dynamic_unwind_sections`), else FDE per body (rule 45).
- **Tiers.** Counter and `Tier` produce optimized records. `Slots::publish`
  replaces one word. Reuse next run while reads stand.
- **Bundles.** Top-tier dependency closures via blaze-code `lay_out(Kind::Bundle)`.
  Group std/core/alloc. Keep workspace type arguments in workspace records.
  CI signs for macOS. Map RX, call internally via `bl`, bind (bundle key, offset)
  by addition and C names by one `dlsym` each.
- **Export.** Historical `blaze export` plan: optimized Mach-O/ELF, ASLR, one GOT,
  profile order, in-range `bl`, whole-file writes. Slot load and indirect branch
  cost estimated ~1%, up to 5% in call-bound loops (measure on reth). No such
  cost within bundles or exports.

References: dyld `__stubs`/`__la_symbol_ptr` (dyld 4 eager), V8 lazy compilation
and retirement, HotSpot counters, Julia pkgimages, LuaJIT, Dioxus subsecond and Zig.
Blaze persists tiers by key and reads, leaves call sites unchanged and links only on export.

### Pieces

Built: 1 (blaze-run first_call.rs, used by launch-rt run_mode.rs), 2 (blaze-code place.rs), 4 (blaze-run
parent/declare.rs, blaze-launch wire/run.rs), 5 (launch-rt run_mode.rs), 6 (blaze-cli run_parent.rs), 7
(blaze-cli code_store.rs), 8 (blaze-cli start_list.rs), 12 (D147 below: engine_start.rs) and 14's export
(`blaze build`, engine_export.rs). Left: 9, 10, 13 (ladder run.rs still holds `run_program_given` and
`build_records_new`), and tier-up: blaze-run's `heat`, `tier` and `registry` are built, not wired.

1. `FirstCall`: simulation with two planted bugs (`AskTwice`, `WakeBeforeStore`) in sim/first_call.rs.
2. `place`: a record's code completed against the run's words at its address; tests in place_tests.rs.
3. `blaze run` on the new front end (blaze-cli program.rs; the architect's piece 1) and `emit_record`'s
   sites on the run path (ladder run.rs). Test: the hello-world rung's records name targets by symbol.
4. `Parent::declare(instance) -> SlotId` and the wire's `Need` by symbol (additive): the run wire has its
   own schema (`Up::Need` by slot or symbol, `Down::Declare`/`Publish`/`Failed`); simulation sim/declare.rs
   with planted `DeclareTwice`, `PublishBeforeTell`. Test: a published record's new callee gets a slot once,
   whichever asks first.
5. The launcher's run mode (blaze-launcher main.rs, launch-rt control.rs, after 1, 2, 4): descriptor 3, the
   constant stub segment, `FirstCall` and `Slots` driving sys.rs. Test: a fake parent answering from a
   directory of records runs a rung that prints.
6. The parent (after 4): spawn, the socket loop, `Lookup`/`Compile` as drive
   `Code` jobs, `Stop` kills, `Exited`. Test: the hello world prints under `blaze run`, compiled on first call.
7. Code records in the store with the full key (blaze-build instance.rs, ladder; the architect's 6, 7).
   Test: a second run compiles 0.
8. The run record and placement ahead of `main` (blaze-run, launch-rt, after 6, 7). Test: a repeat run asks
   the parent nothing; the profile's span from start to `main` is quoted.
9. The std bundle (lay_out `Bundle`, a CI writer, the macOS signature, binding by (bundle, offset)).
   Test: hello world's std calls never reach a stub.
10. Compiled behind (the parent's `Callee` queue fed to idle workers, offers placed). Test: tempo's start
    waits on fewer than 5% of its first calls.
11. Unwinding (emitter pads, unwind word, registration before the store). Test: `catch_unwind` catches.
12. The gate before the start on the real path. Tests: a type error in a reached workspace body stops
    `blaze run` before the child is spawned; one in an unreached body does not (`blaze check` reports it);
    `blaze test` starts beside and holds verdicts until the check ends.
13. Delete: ladder place.rs's in-process run, blaze-code `Image` and its postings, the launcher's sidecar.
14. Tier-up, then `blaze export`, then symbolize and the debug object.

### The cut to the lazy parent (D124)

- run_parent.rs spawns after check answers (D147). Each `Need` runs one D106
  body_ids.rs `Walk::one`. Find by text and facts in code_store.rs `HomeCodeStore`
  or make and put. Declare reached rows without visiting. Unknown symbols must
  be special records (C entry shim, TLS getter/ender) or fail by name. Piece 10
  reuses this step on idle workers.
- blaze-cli run_ids.rs `BodyIds`: workspace uses drive `BodyCheck` key and reads,
  core/alloc/std use item and toolchain content id, locked dependencies use unit
  key. Toolchain/dependency checks happen once on code miss.
- ladder run.rs `make_one` opens one owned session on first miss. Load front2
  source.rs `Records`, index `member_owner`, avoid `resolve_crates`. Derive process,
  shim, `lang_start::<T>`, `main` and special records from `NamesSource` without bodies.
- blaze-cli start_list.rs stores at exit. Matching certificate publishes before
  `Begin` without lookup.
- Always isolate in child. For `fn main(cx: &Cx, out: Out)`, launcher accepts
  `hosted:<symbol>`, builds bstd `Hosting` over child `Io`, arguments and parent
  grants, calls `bstd_hosted_start(table)`.

Pending: remove `build_records_new` and ladder place.rs `run_program_given` (13),
map store/run records in place, compile behind, bundle std. Repeat hello world twice
in one clean environment. Second report `code records: reached R, found R, made 0, unkeyed 0`
or identify each unkeyed instance. Require no check/resolve span and <100 ms. Report
ratio to 5 ms floor.

### Statics in the run

Built: blaze-code datum.rs, launch-rt run_mode.rs, start_list.rs. Per Reference
“Static items”, initialize at compile time, allocate once per program, never drop.

- **Datum** (`bzdata01`, blaze-export `Data`): `ReadOnly` without interior mutability,
  `Writable` for `static mut`/`UnsafeCell`, `Zeroed { len }` writable without stored
  bytes. Alignment power of two ≤4 KiB. Append aligned auxiliary allocations.
  Words = (at, target or own byte, addend). Resolve (space, symbol) to function
  thunk, static first byte or vtable first word. Refuse TLS and C names pending
  support. Seal once, read in place.
- **Key.** body_ids.rs `Walk` follows code and datum references to instances and
  statics. `record_key` includes symbols.rs `static_symbol`, initializer
  `BodyCheck` key/reads, crate fact (rule 65), target, toolchain and forms.
  On miss front2 statics.rs evaluates just this static. Changing its initializer
  leaves code that only names its word valid.
- **Order.** No load stub. Send `Declare` for all referenced slots, then one
  `Down::Data { data: [(symbol, record)] }` covering unplaced transitive statics
  (cycles together), then `Publish`. Each static once per run. start_list.rs v4
  (2026-11-17) groups first-sent data, named statics and code per answer. Replay
  through same writer. Missing record, datum or earlier prerequisite drops
  entire group to first-call resolution.
- **Placement.** Assign every address before `datum::fill` writes bytes and resolves
  words through `Words`. Copy before storing each 8-byte static word. Read-only
  data uses code area's write alias, others writable data area. Reject any code
  record missing a `Static` target by name.
- **Sequence.** Verify hello at each step: read-only bytes → relocated functions
  and cyclic statics → writable and zeroed → TLS if needed. TLS template is
  another datum. Getter and descriptor already live in run/special.rs.

## The live picture (the run path's wire; the parent is `blaze run`, the socket a pair on descriptor 3)

```
blaze run (parent: alive exactly as long as the program)      the program's process (blaze-launcher)
  certificate stands? -> manifest of the program (records)       control thread: Slots, Heat
  Registry: entry in <state>/runs/, events stream                 program threads: load slot word,
  Parent: lookups, Compiler on workers, single flight             jump; a need stub fires -> queue
  Tier: Optimizer on background workers                           -> control thread -> Need
        <==== Unix socket, blaze_launch::wire (deterministic CBOR), one per run ====>
  Welcome{slots, known: slot -> code record}  ------------->  maps table, area; places entry + pre-main
  Begin                                      ------------->  runs initializers, then main
                                             <-------------  Need{slot, thread}   (no known record)
  Publish{slot, tier, record} / Failed{slot, error} ------>  reads record from the store, places,
                                                             stores the words, wakes the thread
  Hooks{slot, hooks}                         ------------->  hook stub in or out of the slot word
                                             <-------------  Hot{slot}  (a count stub reached 0)
                                             <-------------  TestEnded{test, verdict, entered}
                                             <-------------  Exited{status}  -> parent unregisters, exits
```

No process outlives the program. What the next run needs is in records: the code (by instance
key), the optimized code (read-addressed by what it inlined), the program's manifest and what it
ran (by the checkout's certificate), each test's record. A run started while another run of the
same checkout lives is its own process with its own parent; they share only the store.

## The machines (crates/blaze-run; the run path's, with `first_call::FirstCall` in the control thread)

Each takes an event and pushes effects into a caller's buffer; time is an event field
(`Nanos`); process liveness is a trait; every table is in the allocator its maker passes.

**Parent** (`parent::Parent`, in `blaze run`). Per slot: `Unasked`, `Looking{priority}`,
`Queued{priority}`, `Compiling{priority, deadline}`, `Ready{tier}`, `Failed{error}`.
In: `warm(image)`, `start(needed, history)`, `need(thread, slot)`, `looked(slot, found)`,
`compiled(slot, result)`, `toggle`, `tiered`, `tick(now)`, `ended`. Out: `Lookup`, `Compile`,
`Publish`, `Hooks`, `Answer`, `Begin`, `NoStart`, `WriteImage`, `Say(RunEvent)`. A need is looked up first (another run may have made the record),
compiled only on a miss, at most once however many threads ask; every asker is answered after
the publish, with the same answer. Priorities: `Asked` (a thread or the start waits), `Callee`
(a published function calls it), `History` (the last run ran it). Background work never takes
the last free worker (workers >= 2), so a thread waits only on its own function. A failed
compile answers every caller `Failed(CompileError)`: in the program, the call panics on that
thread with that error (rule 20) and every other function goes on. A compile has a deadline on
the driver's clock; past it the askers fail with `Why::Overran`, and a late success still
serves later callers. The `Compiler` trait: `CodeKey { function, tier }` -> `Made::Done(FastRecord
{ code, callees, reads })`, `Made::Need(keys)` or `Why`; its task writes the record before it
answers. No compile waits on another (bottom.md, "How a task waits"): on `Need` the slot is
`Blocked{left}` and holds no worker, each lacking record is made once however many compiles
lack it (`Make`, `made`), and the compile is entered again from the top when it lacks nothing;
one deadline covers all its entries. The `Optimizer` returns the same shape and `Tier` blocks
and re-enters its jobs the same way.

**Observing is never compiled in** (bottom.md, "Decide at run time"). A function's code, fast or
optimized, holds no counter, no mark and no hook, so its bytes are the same whatever any run
observes: a code record's key is `CodeKey { function, tier }`, with no hooks field, and one
record is shared by every run. What is observed is a stub in the slot word, in front of the
code, chosen at run time and gone when not wanted: a hot function, a function outside a test
run and a function nobody watches is called straight into its body and pays nothing. A slot's
watch (`Watch`) is a set of the run's two observers and the viewer's hooks:

- *Heat*: a count stub while the function is fast (below).
- *Mark*: a mark stub while tests run (Tests, below).
- *Hooks*: trace (calls and returns, the return through a trampoline the stub puts in the
  return address), exact counts and times, a breakpoint that parks the thread with its stack,
  sampling one call in N. Effects and allocations are traced by hooking the functions that make
  them (the syscall wrappers, the allocator's entries). What only changed code can see (each
  block entered, overflow and bounds checks inside one body) is not a hook: it is another
  program, keyed as such, outside this design.

`toggle(slots, hooks, on)` from the viewer sets each slot's hooks in the parent and sends
`Hooks{slot, hooks}` (the whole set); the control thread turns the hook stub in or out. Nothing
is compiled, so a toggle cannot fail, waits for nothing, and holds even before the function has
code (the stub then jumps to the need stub). `tiered` publishes optimized code whatever is
watched: a stub stays in front of the new body.

**Slots** (`slots::Slots`, in the program's control thread). Two words a function, each one
`u64`. The *slot word* is what callers load and jump through: the need stub, the function's
body, or the slot's watch stub. The *body word* is the current code: the need stub or a body;
a watch stub does its work, then jumps through it. (In the core a word is 0 for the need stub,
a stub bit with the watch, or body + 1 with a tier bit; in the real table an address.)
`publish(slot, tier, code)` writes `Place`, then `Body` (the body word), then `Slot` only when
the slot word held the old body word (no stub in it), then, if a body was replaced, `Epoch`;
publishing the code the body word already names is refused (`Same`). `observe(slot, watch)` and
`plain(slot, watch)` change the slot's watch and write `Slot`: the stub for what is still
watched, or with nothing left the body word as it is now, never one remembered from when the
stub went in. The control thread is the one writer of both words: a stub's runtime call (a
count reaching zero) queues its slot and stores nothing, so a publish and an observe or plain
never race as two writers on a word, in whatever order their requests come; writes are carried
in order, and an observe or plain may be issued while a publish's writes are still on their way.
The simulation holds that neither loses the other's store (with every write carried, each slot
word is exactly the stub of the asked watch or the body word, and each body word the newest
publish), with a planted `PublishOverStub` caught. Retirement is blaze-launch's protocol with
one body per batch (a first call and a promotion mean what they replace, so no gate): a thread
reports the epoch it loaded before walking its stack; it clears each retired body stamped at or
before that epoch that no frame of its stack is in; a body is freed once every thread alive at
its stamp cleared it or ended; a thread born later is told the epoch its parent loaded. A stub
is no safepoint: a thread between its load of the body word and its jump is held as a caller
between its load of the slot word and its call is.

**Heat** (`heat::Heat`, in the control thread). While a function is fast its slot word is a
count stub, which counts down a per-function `u32` in a data table beside the words, set to
`bound` when the stub goes in (a plain decrement: a lost one only delays the function a call).
At zero the stub's runtime call queues the slot; the control thread hands it to
`reached(slot)`, which makes the function hot exactly once per run (a stub that fires again
before its word is gone, or a late event, is nothing), then turns the count stub off
(`plain(slot, HEAT)`): a hot function stops paying for being counted, at most `bound` calls
after its first. Relax measured about 5% of cycles in count stubs before removing them at its
last tier; here they stop at hot, before the optimized tier. The count is of calls, not decayed
by time: a function called `bound` times is worth one background compile whenever the calls
came, and that compile never takes the worker kept for a thread's own function. `bound` is a
`Config`, to be measured on reth and tempo.

**Tier** (`tier::Tier`, in the parent). Per slot: `Fast`, `Queued`, `Optimizing{snapshot}`,
`Optimized`, `Failed`, `Dropped`. `hot(slot, instance)` -> `Optimize(job)`; the `Optimizer`
trait: instance + the callees it may inline (instance and code identity) -> `Optimized { code,
inlined: [(instance, code identity)], transitively }`; `done` -> `File{slot}` and
`Publish{slot, code}`. A job begun before a newer snapshot (another run of the checkout began on
newer text) is dropped when it ends; what is queued then never starts. `callers_of(code
identity)` is the reverse map `inlined_into`.

**Registry** (`registry::Registry`, in the parent). An entry file `run-<pid>-<start>` (pid and
the OS's start time of the process, so a reused pid is another name), 88 bytes, written whole by
rename; removed at the run's end. `read(listing, processes)` lists the live runs and removes
each entry whose pid has no process or a process of another start: a read never lists a dead
run. Beside it, `<name>.events`: the `RunEvent`s (began, compiling X, published X, tiered X,
failed X, test passed or failed, memory, ended) the machines push as `Append`, written each
flush as one blaze-format `events::Batch` in columns (`kinds`, `at`, `values`, `keys`, and
`checkouts` for the `Began` rows), each buffer at an `ALIGN` multiple so a viewer maps it in
place; opening one is O(1) in its rows. Keys and numbers only, names coming from records.

**Tests** (`suite::Tests`, in a test run's parent). A test run is a program run whose entry calls
each test. While tests run, each slot word is a mark stub (`MARK`), which stores 1 to the slot's
byte in the calling thread's bitmap and jumps through the body word: one store per call, in the
stub, only in a test run. At a test's end the control thread reads and clears the bytes set in
the bitmaps of the test's threads (its worker, and the threads it started, which the launcher's
`pthread_create` ties to it); `entered(marked, ids, inlined)` takes those slots and adds what the
optimizer inlined into each optimized body among them, since an inlined callee is never called
through its own slot. The cost is a scan of one byte a slot per test thread (a few microseconds
for 100k slots). `record(test, verdict, entered)` keeps postings from code identity to tests;
`affected(changed)` is a lookup per changed identity, plus every test with no record.

**Export** is `blaze export` (End state, above). What follows applies to it.

**Export takes what runs observed** (the owner, 2026-11-15: "blaze export ideally should take PGO
data from the previous blaze run"; decided, not built). A run or a test run leaves a profile
record: for each function instance it ran, how often (the count stub's count up to `bound`, then
hot), at each indirect call the callees seen and their share (the value hooks, one call in N),
and branch counts where the fast tier counts them. It is keyed per instance by code identity, so:

- after an edit every unchanged function keeps its profile: the stale profile of whole-program
  profile-guided builds does not arise;
- profiles from several runs and from tests add (with a decay per run), and a profile is a record
  like any other, so CI's benchmark run can publish one that every export reads;
- collecting it costs nothing new: the counts come from the fast tier's stubs, which is the code
  a program runs while it is being worked on. Sampling the program counter among functions
  already optimized, for their relative weight, is an option (`blaze run --profile`), off by
  default.

`blaze export` uses the merged profile for: which functions get the costly optimizations and
which are built small and placed apart; inlining, hot edges first within a size budget; a direct
call behind a guard where one callee dominates an indirect call; block order and the split of
hot from cold inside a function; the order of functions in the file, callers beside their hot
callees, so a start faults fewer pages. The profile is an input like any other: the exported
file's key holds its digest, the export says which profile it used, `--no-profile` exports
without one, and a release names a profile record by digest or uses none, so the same inputs
give the same bytes (rule 25). The optimized tier a RUN publishes stays as it is, with nothing
observed in its key: one record shared by every run.

## Export

crates/blaze-export (`export::export`, sans-IO, bytes into a vector the command passes): green
(integrator, tree 4213e95e5d: 9 tests pass; `export_smoke` on the Mac printed "exported file
exited with status 42"). The AArch64 site encoders moved to one home, blaze-code `a64`.

- **Layout** (layout.rs): every reached record placed once in one code region; equal records
  (equal bytes) folded; order: the profile's hot functions, then a depth-first walk from the entry
  over sites in code order, then the rest by symbol. Every call in reach is a `bl`, every address
  of a function, static or vtable an `adrp; add`: no slot, stub or import word. A C name is one GOT
  word the platform binds. Relro parts and read-only data after the GOT (read-only after fixups),
  writable data, then zeroed data with no file bytes. A target nothing given places is an error
  (`OutOfReach`): an export never leaves a hole.
- **Entry** (start.rs): macOS `LC_MAIN` is `main` itself for `extern "C" fn main() -> i32`, else a
  made wrapper (`fn main()`: call, return 0; `lang_start`: `(main, argc, argv, 0)`). Linux
  `_start` calls glibc's `__libc_start_main` with that main. bstd's hosted entry is refused.
- **Mach-O** (macho.rs, sign.rs): `__PAGEZERO`, `__TEXT`, `__DATA_CONST` (`SG_READ_ONLY`),
  `__DATA`, `__LINKEDIT`; chained fixups (`DYLD_CHAINED_PTR_64_OFFSET`), libSystem as ordinal 1,
  `LC_MAIN`, `LC_BUILD_VERSION` 12.0, `LC_FUNCTION_STARTS`, undefined symbols with an indirect
  table for `__got`, an ad-hoc code directory of SHA-256 page hashes, last.
- **ELF** (elf.rs): `ET_DYN` with `DF_1_PIE`, `PT_INTERP` (`ld-linux-aarch64.so.1`), a build-id
  note, the dynamic section at the head of the RELRO load, `R_AARCH64_RELATIVE` then `GLOB_DAT`
  and `ABS64` in RELA, `BIND_NOW`, `PT_GNU_STACK`, the symbol tables in a read-only last load.
- **Deterministic**: the same records, data, entry and profile give the same bytes in any input
  order on any machine; `LC_UUID` and the build id are a digest of the content and the profile's.
- **Refused or said plainly**: landing pads and any call of `_Unwind_RaiseException`,
  `_Unwind_Resume` or `_Unwind_ForcedUnwind` are refused (no unwind tables are written, so a panic
  would abort where Rust's rule says it unwinds); a program that never calls the unwinder exports,
  and the report says it needs no tables. Thread-locals are refused. The report's first line says
  the tier: "exported at the fast tier: N functions; the optimized tier is not built yet".

Pieces left, one writer each:
1. The optimized tier's records (export takes them as given; the report already counts tiers).
2. Unwind rows: records carry compact unwind and LSDA rows; Mach-O `__unwind_info` and
   `__eh_frame`, ELF `.eh_frame` and `.eh_frame_hdr`; then lift the unwinder refusal.
3. Debug information beside the file (debug-side-file.md), and a symbol table for profilers.
4. The profile's use beyond order: hot/cold splitting, inlining by count, guarded direct calls.
5. Thread-locals (`__thread_vars` and `tlv_get_addr`; `PT_TLS`), and C names from libraries
   other than libSystem and libc (`#[link]`), and RELR for ELF's relative words.
6. Range-extension thunks when the code passes `bl`'s 128 MiB (refused today by name).
7. The Linux run test, in CI (the facts elf.rs marks "to verify").

### The export command

The command is `blaze build` (blaze-cli engine_export.rs). It is the same request machine as `check` and `run`, with one difference: an export
leaves no hole, so it CLOSES the program before it writes.

1. Stages 1 to 4 as `run` (sweep, certificate, forward, the gate before: the workspace bodies the program
   reaches are checked, and an error stops the export).
2. THE CLOSURE: the root task needs the entry's code; each code record found or built is followed to
   everything its declared section names (functions, statics, vtables, C names), on the pool, until no new
   name appears. Found by key, a record costs a lookup; only what is missing is lowered and built. The
   closed set is the request's task set, kept with its answer: after an edit, only dirty code is rebuilt and
   only new names extend it. ONE seam gives the closed set: until `Code` is a drive task (stage 5), the run
   path's own reach (the set it builds and binds today) stands behind that seam; nothing else in the command
   knows which.
3. The tier: the optimized record where one exists, else the fast one; the report's first line says which.
4. `ProgramIn` is assembled from the records IN PLACE, sorted by symbol: the functions and data of the
   closure, the entry, the panic strategy from the program's inputs, the personality, the exports list
   (name, symbol) from the items that export a C name, the native image record when the program has
   natives, the name from the manifest. A blaze-edition program is exported with bstd's ORDINARY start (its
   grants made from the process, their manifest baked in as data); the hosted entry stays refused.
5. The bytes are written whole to a temporary name beside the destination and renamed. An `Export` record
   under (certificate, target, tier, profile) holds the file's content id and the report: a repeat with
   nothing changed compares the destination's id and writes nothing.

Floors: nothing changed, 3 ms (certificate, one compare); one body edited: its code, then the layout and the
write of the whole file (about 25 ms a 50 MB file each for the write and the page hashes): an export is
written whole by design, and its floor is the file's size, not the program's source.

### What a run takes from the request, and the native image

RULE: a run takes its inputs from the request's RECORDS, never from a second reading of the tree. The
native image (the BNL2 record) is R2 of D147 below (engine_native.rs `image_for`): keyed by the program's
link closure, each crate's link table (from its names record) and its `Script` record, found by that key on
a repeat, made at the first start that lacks it. A program with no C input has a real image that links
only the system library: there is no empty case. The parent sends `Down::Native` first, with the image's
place, then answers first calls.

### Run and test read the engine's answer (D147)

Built: engine_check.rs `check_for_start`, engine_start.rs (main.rs's `run` and `test` arms),
engine_run_answer.rs, engine_body_facts.rs, engine_body_record.rs, engine_native.rs with native_image.rs,
run_ids.rs, run_names.rs, run_package.rs and test_args.rs.

Use only the stored engine answer. Keep run_ids.rs `Today` (output, cell digest)
and `Answer` (record parts, payload) equal across old `Request`, test tables and engine
(rule 78). Delete old request with `check-old` once both commands pass. Original mapping:

| The run path needs | Old request | Engine |
|---|---|---|
| a name's out and cells today | `settled_input`, `cell_now` | the answer's row: `out`, `defines` |
| the walk Units -> FileItems -> BodyCheck parts | each record's parts | the Units and Outlines records' parts (the Bodies plan reads the same parts) |
| per body: checked or not, the items it covers, its key, its reads | the `BodyCheck` record (findings, `body_payload`), found by `body_check_key` | the row's key and reads; **nothing else is kept** (engine_check.rs: `Stage::Bodies => None`) |
| each crate's names and items | the `CrateScope` record at its `Input` | the Names stage's record at `NamesStage::input_of`: same reader, with the request's snapshot for expansion texts |
| the certificate that keys the start list and the tables | `req.certificate()` | the answer's root |
| `Owners` outs | part of `body_check_key` | not needed: the body's key is the row's |

**Body facts** (rule 51). Per `BodyCheck`, write class (clean, error count and
first rule, incomplete rule) and sorted covered keys including local functions
(front2 tables/task.rs `BodyReads::locals`, originally `covered`/`work::body_payload`).
Use `engine_store::record_key` and row verdict digest. Finding text stays in lines
record (rule 30). Tempo first check ~16,600 new puts beside 17,900, repeat zero,
one-body edit one. `Answer::body(check: Name)` returns key, class, reads and covered
items via old `record_reads`/`verdict` or engine row and facts. Keep `RunIds`,
`Checked` and parent `step` unchanged.

**D151 supersedes D113's gate.** Print check summary before start, even on errors.
run_parent.rs `step` asks `Checked::runs` at first workspace call. This avoids
11 false tempo errors blocking unrelated tests.

| Class | Decision |
|---|---|
| `Clean` | Admit |
| `Typed` | Admit until `BORROWS_ARE_ERRORS`. Show `0 errors, incomplete: NOT checked: borrows` if borrow check refused/skipped. |
| `Errors`, `Incomplete` | Stop program or fail calling test (`NOT RUN`, T1). Name body and class. |
| `NoRow` | Report workspace prefixes, row counts and called-prefix match (rule 19). Matching prefix means uncovered function, absent prefix means uncovered unit. |

Whole-parent hashes prevent recovering another unit's key without item place (D152).
Open: refuse `run` on any error in the program's own crates. Engine checks every
member before program/test selection from test-enabled unit graph. Verify before
E3 that library key ignores graph test flag (rule 21). Engine code tasks (D144
second half) and pooled run remain separate.

**R4 built** (D144 first half). engine_body_record.rs keeps a checked generic
`blaze-body` plus portable type table beside facts. Parent builds without lowering
again. Compare fresh and restored instance bytes (front2 tables/task.rs, blaze-body,
blaze-body-lower, blaze-cli engine_body_record.rs).

## Records, keys and read lists

| Record | Key | Read list / validity |
|---|---|---|
| Fast code (`CodeRecord`, blaze-keyed tag 27) | `CodeKey`: the instance's template identity and the fast tier; nothing observed (stubs are the run's) | none beyond the key: a callee's edit moves no caller's fast code (calls are through slots) |
| Optimized code | the instance at the optimized tier | read-addressed: its shape is the inlined list, each fact a callee's code identity; a changed callee is a new address, so the stale record is never found and costs nothing |
| Program manifest | the checkout's certificate and the entry | slot -> (instance, code identity, fast record key); what the run reached last (`history`) |
| Test result (`TestRun`, tag 8) | the test's base key | its asks: the code identities it entered, and its outside reads |
| Findings of a refused compile | as the compile's | as the compile's |
| Registry entry, event batches | not in the store: a live run's state, gone with it (batches are blaze-format buffers) | — |

## What crosses the boundary, and how

The need stub that exists is blaze-launch-rt's: a slot's word names it (`arch`: `adr x16, .;
b head` on AArch64), whose resolver saves the argument registers and calls `table::resolve`,
which pushes `Event::Need { slot, thread, reply }` on the control thread's queue (a lock-free
`SegQueue`, not a channel, since a stub can fire while its thread ends) and waits on a
`sys::Handoff<Bound>`; the control thread speaks `blaze_launch::wire` (deterministic CBOR) over
a Unix socket. That stays: the parent takes the daemon's place at the socket's other end. On
`Bound::Code` the resolver jumps through the word again, never to an address it was handed;
`Bound::Refused` becomes the caller's panic. blaze-lazy's hook (`blaze_lazy_resolve` over
blaze-inproc's shared-memory asks to the daemon) was the daemon's and is deleted. The count, mark and
hook stubs, the body word and the swap steps are blaze-launch's and blaze-launch-rt's (another
lane); they keep the rule above: a stub's runtime call queues and never stores a word.

The control thread places a known record without the parent: `Welcome` carries, for each slot
whose fast record the manifest names and the store has, its key. Only a slot with no record
crosses the socket. The warm start is the startup image (blaze-cas `plain::image`): the code
records the last run of this manifest placed before `main`, in order, under `ReservedTag::Image` keyed by
`StartupImage::key_for(manifest)`. Before the start the driver looks it up and hands it to
`Parent::warm(Some(rows) | None)`; every row's slot is looked up in that one call, the driver
reads them in one pass in the store's `read_order` and places them before the child's first ask,
which fills the Welcome's known slots. It is a hint, never a proof: a row is found by its slot's
key as any need is, and one the store lacks is an ordinary miss. The parent keeps what it placed
before `main` (`Parent::image`); when `main` returns, `ended` pushes `WriteImage` if the set or
order changed, put with the run's other records. The simulation holds that a run with an image
asks for exactly the records a run without one does, each once, the image's all first and in one
pass. New messages on the wire: `Hot{slot}`, `TestEnded{test, verdict, entered}`,
`Publish{slot, tier, record}`, `Hooks{slot, hooks}`, `Failed{slot, error}`; from the viewer to
the parent,
`Toggle{slots, hooks, on}` (over the parent's own socket `<name>.sock`, mode 0600, beside the
registry entry; `viewer`: the array `[1, 0, hooks, on, [slot...]]` in deterministic CBOR, a
non-shortest head, a hook bit no hook has, a trailing byte or slots past the caller's cap
refused by name).

## Floors of the live path (live patching, later)

The run path's floors are the End state's. These are the live machines'.

- **One stub miss with the record present** (known at Welcome): resolver, queue, wake of the
  control thread (a futex: 2 to 5 us), one `pread`, copy and fixups (about 1 us a KB), `Store`,
  wake of the thread: floor about 10 us. Without a record it is that plus a socket round trip
  (10 to 20 us) plus the compile. The daemon-era path was a round trip on every miss.
- **One publish.** The bytes written into the area once, an icache flush of their lines (and
  `membarrier` on Linux AArch64), two atomic stores (one under a stub), an epoch store when a
  body is replaced. Floor: under 1 us past the copy.
- **A call.** Into a function nobody observes: a load of the slot word and an indirect jump, as
  before. Through a stub: that, plus the stub's work (a decrement and a branch; a byte store)
  and a second load and jump through the body word. The floor of observing nothing is nothing.

## Reused, mirrored, deleted

- Mirrored from `blaze_lazy::fetch::Fetcher` (blaze-lazy is deleted; in git): single flight, waiters in ask order, priorities
  (`Asked`, `Callee`, `History`), a worker kept for asks, a failure answered to every asker. Not
  kept: its daemon waiter (client, seq), and `Stop` on the first failed ask (rule 20 now).
- Mirrored from `blaze_launch::launch::Launch`: the epoch protocol, its error names, the planted
  `FreeEarly` control. `Slots` drops the gate and multi-body batches (edits while running are
  not now); when live patching comes, `Launch` is the core and `Slots` folds into it.
- Reused as is: blaze-launch-rt (stubs, resolver, queue, `Handoff`, `drive`, `records`, `tls`,
  `unwind`, `symbols`), blaze-launch's area and placement, blaze-keyed's `CodeRecord` and
  `TestRun` kinds and read-addressing.
- Deleted already: blaze-lazy (hook, wire, stubs, fetcher, runner, session, plan),
  blaze-launch-host's daemon side, blaze-stencil's count-driven tier ladder (`Heat` and `Tier`
  replace it), the `BLAZE_LAUNCH` switch. Deleted when the drivers land: blaze-inproc's code
  memory and host for runs.

## What a program is given (decided 2026-11-15, not built)

**Root.** From invocation directory stop at nearest `blaze.lock` or workspace
`Cargo.toml`, never above git root. Paths in keys, records, findings and guest views
are root-relative. Default to starting package or name target relative to root.

**Environment.** Run/test cwd = package folder. Only `BLAZE_ROOT` (absolute),
`BLAZE_PACKAGE` and `BLAZE_START` (relative) plus explicitly granted variables
(`--env NAME` or manifest). Include names and values in run spec.

**Spec.** One std.md sandbox type holds argv, env, cwd, scoped grants, memory/time
limits and streams. Hash in run/test key and explain changed variables on misses.
`blaze run --spec` prints JSON without executing. `blaze run --spec-from FILE`
rejects unknown fields. Guest reads via `spec: Spec`.

    #[bstd::main]
    fn main(cx: &Cx, out: Out, data: Dir<ReadOnly>, api: Net) -> Result<(), Error>

Compile signature as manifest. Kind = type, grant = parameter name. Default
process-local parameters (arguments, streams, clock, memory and core count, subject
to implementation gaps below). Others require manifest or `--grant data=fixtures`,
`--grant api=api.example.com:443`. Refuse missing grants before execution and print
the required line. Tests follow suit (`fn reads(cx: &Cx, tmp: Dir<ReadWrite>)`).
D104 refuses `fn main(cx: &Cx, io: Io)` and suggests individual kinds. Only bstd
and simulations own `Io`. Narrow capabilities via `data.subdir(..)` or `.read_only()`.
Dependencies receive only passed values. Report flows by crate.

**Providers.** Route each typed effect through bstd's driver (2026-11-15 plan).

| command | what the program's capabilities are | for |
|---|---|---|
| `blaze run` | real, as granted | the ordinary run |
| `blaze run --dry` | real to read; every write, send and spawn goes to an overlay the program sees and the world does not; the changes are listed at the end, and `--apply` makes them | seeing what a program would do |
| `blaze run --fake` | the simulated world the tests use: files in memory (seeded from a folder if named), a network that answers from a script or refuses, a virtual clock, a seeded generator | the same output every time; no grants needed |
| `blaze run --record FILE` | real, and every effect and its answer is written down | an audit; a bug report that carries its inputs |
| `blaze replay FILE` | every effect answered from the record; a different effect stops with the first one that diverged | reproducing a run exactly, anywhere |
| `blaze run --ask` | real, but each new kind and scope of reach asks first: once, always (it prints the grant line to keep), or no (the call gets a typed refusal) | running a program not yet trusted |

Each is a field of the run spec (per grant: its provider and its layers), so `--spec` shows it and
a result's key holds it. A test's parameters are fake by default: a folder in memory, a virtual
clock, a seeded generator, no network; that is what makes a test's result a function of its key.
An ambient program (below) cannot be held this way: there is no seam inside it; for it the
operating system can refuse and log file paths and connections, and nothing more.

**Record and replay are built for a hosted run (2026-11-16).** The host wraps them around its
table (crates/blaze-std/src/hosting.rs, `Hold`), so the program does not change. A call that
fails the host's range or handle checks never reaches the world and is not held. `Record`
writes down each call that passes, with its answer and the bytes the answer put in the
exchange. The file is deterministic CBOR, `["bstd.record", 1, [call..]]`, and it is read
strictly: every length is bounded, a record of another version is refused, and nothing may
follow the record. `Replay` answers each call from the record and asks the world nothing. It
stops at the first call that is not the record's next one; `Diverged` names that call, what
the record held there and what the program made, and every later call is refused.
`Holding::of_spec` reads the spec (below). Provider `replay` needs a record handed in; the
`record` layer gives `Record`. A grant's own provider or layers are refused by name until the
wire carries grants' effects apart.

**Dry, ask and fake are built for a hosted run (2026-11-16).** All three sit at the same seam as
record and replay, written once over the effect stream in a sans-IO module
(crates/blaze-std/src/layers.rs) that the host drives from `Hosting::through`. None is a mode of
a capability, and the program does not change. The escape now carries the file effects
`ReadAll`, `Write`, `Append`, `Remove`, `Rename` and `MakeDir` beside the timer and randomness;
the host reads each name with `FileName::new` (no absolute name, no `..`) and bounds every
length.

What counts as changing is one function, `layers::changes`, written over every `Effect` by name,
so a new effect does not compile until it is placed. An effect changes the world when it leaves
something outside the run that was not there before, or takes something away: a file's bytes,
names, modes, times or durability, a directory, a lock, a process, a socket listening or
connected, bytes sent. Reads, lists, watches, the clocks, timers, randomness and name lookups do
not. Standard output and error do not either: they are the run's report to the person who
started it, so a dry run still prints what the program prints.

| CLI | spec | the host's `Holding` |
|---|---|---|
| `blaze run --dry` | layer `overlay` | `dry: true` |
| `blaze run --ask` | layer `ask` | `ask: Some(decider)` (the driver's terminal prompt) |
| `blaze run --fake name=provider` | provider `fake` | `fakes`: `clock=fixed:NS`, `fs=memory[:DIR]`, `CAP=recorded:FILE` |
| `blaze run --record FILE` | layer `record` | `hold: Hold::Record`; the host's `record()` written to `FILE` |
| `blaze replay FILE` | provider `replay` | `hold: Hold::Replay(Record::read(FILE))` |

- `--dry` withholds every changing effect: it is not performed, it is answered with the
  completion of its success (`layers::performed`: `Written`, `Removed`, ...), so the program goes
  on as it would, and it is listed in `Hosting::withheld()` in order, with its call's place. An
  effect whose success holds what only the world can say (a spawned process, a connection) is
  answered `Failed`, naming why. Reads are real. `Hosting::report()` is what the run prints at
  its end (`layers::Report`): one line per effect not performed, and, when a read followed a
  pretended change of its name, a first line "N later reads may differ from a real run".
- `--ask` hands each changing effect to the host's `layers::Decide` before it is performed:
  `fn decide(&mut self, question: &Question<'_>) -> Decision`, the question holding the call's
  place, the effect's kind (`write`, `rename`, ...), its scope (the name, or `from -> to`) and
  the effect. There are exactly three answers, and the prompt offers no default on Enter:

  | answer | the effect | the program is told | the report |
  |---|---|---|---|
  | `yes` | performed | what the world answered | nothing |
  | `no` | not performed | the wire's typed refusal (`Refusal::Refused`, the shape an ungranted capability gives), never a success | `refused` |
  | `pretend` | not performed | it succeeded, as `--dry` tells it | `not performed (pretended)` |

  So `pretend` throughout is the dry run, `yes` throughout is the plain run, and a person who
  answers `no` to "remove this file?" never leaves the program believing it is gone. The CLI's
  decider asks on the terminal and refuses `--ask` with no terminal; a test's is a script.

Written gaps, not to build now: there is no overlay, so a read after a pretended write sees
the world, not the write (the report's first line says how many reads that was); `--apply`,
which would perform a dry run's list, is not built.
- `--fake` puts a stand-in behind a capability (`layers::Fakes`): `clock=fixed:NS` answers both
  clocks with `NS` and fires every timer at once; `fs=memory[:DIR]` answers the file effects from
  a `layers::Folder` in memory, filled from `DIR` by the CLI, and the world's files are never
  touched (`Hosting::folder()` gives it back at the end); `CAP=recorded:FILE` answers the escaped
  effects of one capability from a record, each by the next recorded call with the same bytes,
  and refuses a call the record lacks. The network is the capability this is for; the wire does
  not carry its effects yet, so today it serves `rng`, `clock` and `fs`.

Layers stack: record outside, then dry and ask, then the provider (a fake or the world). So a
faked run, dry or not, can be recorded, and the record holds what the program saw. A replay
answers from the record alone: it reaches no layer, no fake and no host effect, and
`Holding::of_spec` refuses a replay with a layer or a fake (`ReplayHasNoLayers`), a fake
provider with no stand-in named (`NoFake`), stand-ins under a real provider (`FakeNotAsked`) and
an `ask` layer with no decider (`NoDecider`).

The tests (crates/blaze-std/src/tests/layers.rs) make seeded plans of any calls a program can
make through the table, as a hostile program would. A dry run leaves the world as an untouched
twin, and reports every changing call in order, answered as performed. A run answered `No`
throughout equals the dry run, answer for answer. A scripted run is asked exactly the changing
calls no earlier `Always` covered, withholds those answered `No`, and leaves the world that a
real run of the rest leaves. A faked run, dry or not, leaves the world untouched and replays
byte for byte on another world, which is asked nothing. Each layer has a planted bug the oracle
catches: dry lets one change through, ask performs one unasked, a `no` reaches the host, a
`no` is answered as a success, a replay reaches the host.

**For a successor (2026-11-16).** Built in bstd, uncommitted at this writing in the
rebuild-1115 tree: `layers.rs` (the rule, the gate, the report, the fakes), the host's seam in
`hosting.rs` (`through` then `layered` then `faked`), the escape's file effects in `guest.rs`
(`codec`, `Escaped`), tests in `tests/layers.rs` and `tests/hold.rs`; `lanecheck.sh blaze-std
test` passed 252. The CLI side (the flags, the three-answer prompt, the printed report) belongs
to the blaze-cli driver lane, wired through `Holding::of_spec` then `Hosting::holding`; tell it
when either signature moves. Next, in order: the hosted wire's other effects (a native run
holds every `Effect`, a hosted one only those the escape carries; `changes` already places
them all), the network's effects so `--fake net=recorded:FILE` serves its purpose, a grant's
own provider and layers, then the two gaps above. The test plants borrow unrelated `Plant`
variants as stand-ins (named in the test file's header); a `Plant` of their own would need the
long match in `Cx::until` touched.

**The types are the enforcement, for a checked program.** A program is checked when no code `main`
can reach is `unsafe`, foreign (`extern`, linked C, inline assembly) or on Rust's std, outside the
crates the workspace trusts by digest (bstd and blaze's own collections first). blaze decides that
at compile time, item by item. In a checked program nothing can forge or widen a capability, so
its grants hold by the language alone: no operating-system sandbox, no cost at start, the same on
every system. (The owner's correction, 2026-11-15: the capability model is for programs with no
`unsafe` and no C, and those need no sandbox.)

**Every other program is ambient.** `unsafe`, C or Rust's std outside the trusted crates means the
program can make any system call: blaze cannot say what it needs, or hold it to grants by type.
It runs only when that is said by name: `--ambient` on the command line or `ambient = true` in
the manifest (working name; `rust` and `suggest` projects in the adoption steps carry the manifest
line). Without it, `blaze run` refuses and names the items that made the program ambient. Build
scripts, proc macros and sandboxed tests keep the operating system's sandbox (rule 9); whether an
ambient `blaze run` also gets one is open.

**How the spec reaches the program: a pipe on file descriptor 3** (built 2026-11-15 in bstd:
`grant`, `spec`, `rt/launch.rs`). The parent writes `bstd spec\n` and the spec's JSON into a pipe,
closes its end, puts the read end at descriptor 3 and sets `BSTD_RUN_SPEC=fd3`. Why: an argument
is visible to `ps` and bounded in length, and it shifts the program's own arguments; a variable
is inherited by every child the program starts and is part of the environment the spec describes;
a file needs a path the program can see and someone to delete it. A pipe holds any length, is gone
when read, reaches only this process, and needs no `unsafe` (opened as `/dev/fd/3`). The variable
says the descriptor is the parent's: an inherited 3 (a jobserver's pipe) is never read. No mark
is an ordinary start (only what fills itself is filled); a marked descriptor that does
not close within 5 seconds, or holds anything but the header and a spec, is a refusal.
`bstd manifest\n` instead prints the program's manifest as JSON and runs nothing.

Departures, as built: standard output and error are both `Out`, told apart by the parameter's
name (`out`, `err`); no `Io` parameter and no `everything` scope (D104: `main` names each grant);
input and the core count are not parameters yet (bstd has no types for them).

Owed: the grant's place in the manifest; the trusted-crate list (who may add to it, pinned how);
the `record`, `overlay` and `ask` layers and the `fake` and `replay` providers for a native run
(built for a hosted one, above; the native launcher refuses them as not built); the overlay
that lets a dry run read its own writes, and `--apply`; what a test's parameters default to.

## The hosted world (decided 2026-11-16; wire, program side and host side built)

Under `blaze run` the parent process already holds a complete driver: blaze is a bstd program. So
a program blaze compiled carries none of its own. Its `Io` is backed by a provider that forwards
each reach across a small C table to the host's driver (`bstd::wire`, `bstd::guest`,
`bstd::hosting`). The program's side is then small, all of it compiled by blaze from bstd's
source. Every way of holding a run (record, replay, fake, dry, ask) is the host wrapping its
driver, with no change to the program. A program exported to run alone (`blaze export`, later)
links the native backend instead.

- **The start.** `#[bstd::main]` also makes
  `extern "C" fn bstd_hosted_start(table: *const HostTable) -> i32`. It checks the table's
  version, size and exchange before calling any entry. Then it asks the host for each of `main`'s
  parameters by kind and name (`grant`), and ends as refused (77) at the first one withheld. Then
  it runs `main` and returns its status.
- **The table** (`wire::HostTable`, version 1, `#[repr(C)]`) has these entries:
  - `write(stream, at, len)`
  - `clock(which)`
  - `arg(index)`
  - `grant(kind, name)`
  - `effect(at, len, budget)`, the escape
  - `exit(status)`, which does not return

  Each entry answers with two integers, a code and a value. A hot reach is one indirect call, with
  no allocation and no encoding.
- **The escape.** Any other effect is sent as deterministic CBOR (`guest::codec`). Version 1
  carries `Timer` and `Random`. Any other effect is failed on the program's side, naming it,
  before it crosses.
- **Trust.** Every byte crosses through one exchange buffer that the host owns and lends. Each
  byte argument is a range in it, and the host checks each range against the buffer it made
  before reading a byte. It checks every handle too. Anything else gets a typed code
  (`UNKNOWN`, `OUT_OF_RANGE`, `BAD_BYTES`, ...), and an entry never panics across the boundary.
- **Waiting.** A program is one thread for now, and its side of each entry is a plain call. A
  blocking effect is waited for by the host inside the call, under the call's budget. When
  programs get tasks of their own, the escape splits into `submit`, which returns a tag, and
  `poll` under a deadline, which parks the worker on the host. Each worker then gets its own
  exchange.

Owed: the environment, standard input and host facts on the wire. The rest of the effects on the
escape. Grants of folders and the network (only `io`, `out`, `err`, `args` and `clock` are made
from a hosted world today). The loader in `blaze run` that calls `bstd_hosted_start`.

## Open questions

1. Who owns the slot table across runs: slots are fixed for a run; a later run of an edited
   program numbers its own. A stable numbering (by instance) would let the history record be
   slots; today it is instances, mapped at start.
2. Whether a newer snapshot should also stop the parent's speculative compiles of this run.
3. Live patching (not now): an edit while running makes `callers_of` the set to take back to
   fast code, through `Launch`'s gate.
4. A thread that never reaches a safepoint holds every retired body (blaze-launch-rt has no
   scan from outside yet): with one run per program and no edits, only promotions retire, so
   the cost is the old fast bodies' memory until the program ends.
5. The parent's own footprint with the front end resident for compiles; rule 50.
