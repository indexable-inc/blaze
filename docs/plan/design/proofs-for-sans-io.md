---
status: plan
summary: "Lean proofs for sans-IO Rust, extra evidence on top of its deterministic-simulation tests, never in their place (rule 43). A theorem is an ordinary Rust function marked `#[blaze::theorem]` that returns `bool`; its statement is that it returns `true` for every argument, and returns. A state machine is proved by three of them over a well-formedness predicate written in Rust (it holds at the start, each step keeps it, it implies the property), and one Lean lemma gives every run. Worlds (clock, file system with crashes, locks, later atomics) are Rust predicates saying which answers the kernel may give; a theorem takes the answers as arguments. The translator that emitted the models from the Rust (hir-ty-lean) and `blaze prove` are not in the tree: the models it generated stay checked in under tools/lean/BlazeModel, the pinned Lean checks them and their proofs (scripts/src/bin/lean_gate.rs), and agents write the proofs."
date: 2026-11-13
---
# Proofs beside simulation tests

[formal-verification.md](formal-verification.md) defines MIR translation, semantics and trust.
Apply it to Blaze's sans-IO crates first, then others.

## The decision

Rule 43 keeps deterministic simulation tests (DST) for concurrent, durable, crash-recovering,
billing and deleting code. Add gated Lean proofs for all inputs in the supported subset.
For each world and real driver, one conformance test checks `allows(observed)` across all
invariants. Compare models to binaries (§6) until translation and lowering are validated.

## The idea

- `#[blaze::theorem] fn name(args..) -> bool` means ∀ arguments, ∃ fuel returning `ok true`.
  Panic and divergence fail. Express a precondition by early `return true`. Ordinary Rust
  suffices. Keep `requires` and `ensures` for single calls.
- Write `fn wf(&self) -> bool` and prove initialization, preservation by one step given
  `wf(s)` and an allowed answer, and `wf ⇒ property`. One `Blaze.Machine` induction gives
  every run. Local edits invalidate the corresponding goals.
- Quantify over answers that DST draws from seeds, including completion order, failures and
  crash effects. The world's `allows` restricts answers to feasible ones.

## Pieces

### 1. Statements

Reject `#[blaze::theorem]` by name except on functions returning `bool`. Document each with
`/// The invariant (proved: <proof file>): ...`. First try to falsify the whole-run form
`fn run(ops: Vec<Op>, answers: Vec<Answer>) -> bool` checking `wf` after each step with
`blaze_sim::check` over a choice tape (`crates/blaze-sim`). Prove the individual steps.

### 2. Worlds

Each pure Rust type in `crates/blaze-core/src/world/` gives state, transitions per completion,
and `allows` for kernel choices. Index loops and `Vec` keep proofs independent of iterator
and closure support. Models built 2026-11-14:

| World | Guarantees |
|---|---|
| `clock::Clock` | Nondecreasing readings, timer fires at or after deadline. `a_timer_never_fires_early` proved in `BlazeCore/World/Clock.lean`. |
| `disk::Disk` | Durable bytes per file plus ordered changes since covering sync. Models `sync`, `barrier`, `flush`, whole writes, renames (waiting for drive or not), removal and crashes. |
| `asks::World` | Pending requests over disk. Successful sync/barrier covers at least changes owed at request time still outstanding. Failed appends and writes from memory may partly land. Crash witnesses add in-flight sectors in any order, each at most once. |
| `blocking::Blocking` | Wait for one event with optional limit. Before event, signal, spurious or early returns allowed any time. Ready iff event occurred at return. Caller reads clock later. For limited calls one stated lateness bound covers pre-call and post-return delays. |
| `threads` | Shared cells and sleepers per futex (§8). |

Still missing: full disk, short reads, modes, links, locks, network and processes. No
identity guarantee for rename during sync by name.

**Loops.** Pass the real loop a world implementing its calls and clock. Replay every list
of answers valid at each step. Exclude invalid lists and lists exhausted before termination.
`wait/retry.rs`'s `a_wait_ends_by_its_deadline` covers every blocking retry against
`Blocking`. Proved 2026-11-14 by fuel induction relating the last reading to world time.
DST and simulated kernel remain owed under rule 43.

**Crashes.** For every `Disk::allows(cut)` on the disk left by the core, recovery from
`Disk::crash(cut)` must preserve `wf` and durable promises. A real crash conforms if some
allowed cut gives its disk. Each `Kept` witness follows `Sim::crash`:

- Keep durable bytes and a prefix of whole changes. The next append or offset write may
  keep a prefix. A write from memory may keep any set of 512-byte sectors.
- Keeping any part of any change after a completed `Effect::Barrier` requires keeping
  everything it covers across all files. Thus one disk-wide predicate.
- Unsynced whole writes and renames may revert atomically to the previous durable contents
  and old name.

Use the common minimum. Linux `Effect::Sync` uses `fsync`, Apple `F_FULLFSYNC`.
`Effect::Barrier` uses Apple's `F_BARRIERFSYNC` and Linux's stronger, durable `fdatasync`.
Extra durability only removes allowed crashes.

`crates/blaze-core/src/sim/world.rs` checks `Sim` against the world after overlapping,
failing and crashing effects. Compare files change for change, draw cuts separately from
applying them, check admissibility and resulting disk. Two fixed bugs remain controls:
rename flush omitted the renamed file, and crash restoration retained barriers of lost
changes. Goal: rebuild `Sim` on world types (`one-concept-one-home`).

**Disk lemmas.** `BlazeCore/World/DiskAllows.lean` proves `allows_orders` and `allows_total`
including cross-file barrier order. `disk.rs` theorem functions run on drawn disks and cuts.
`BlazeCore/World/Disk.lean` (2026-11-14) proves synced-file survival, prefix recovery with
all durable bytes for append-only files, and ordering of a barrier and later append. The
first ordering statement lacked bounds on file barriers and was false beyond generated
runs. Prove loop equations by induction on sufficient fuel. One constant suffices per
theorem since slice length ≤ 2^64 − 1.

Rejected: a generator reading `Vec<u64>` needs a surjectivity proof or can silently omit
answers. Handwritten Lean kernel rules with Perennial-style crash logic (v3) duplicate
Rust definitions. Step induction suffices here.

### 3. The translator's subset

Removed front end hir-ty-lean handled free monomorphic functions over integers, slices,
structs and enums. Rebuild on the new layer, replacing each refusal with golden tests.

| Step | Construct | Translation |
|---|---|---|
| 0 | Opaque items (`io::Error`, `PathBuf`, `format!` result, third-party types and functions) | Lean declarations without definitions, theorem valid under every interpretation. |
| a | Methods, associated functions, all `self` forms | `Type.method`, one module per type. |
| b | Generics, trait bounds, derives, `?` | One module per concrete instance. |
| c | Closures, safe combinators (`Option::map`, `is_some_and`) | Lean functions over captures, specialize safe `library/` source to closure. |
| d | `Vec`, `VecDeque`, `BTreeMap`, `String`, `Duration`, `Box`, Blaze containers | Rust path → `Blaze.Std.*` model, trusted until deep embedding proves it. Discharge obligations such as lawful `Ord` on map keys. |
| e | `for`, ranges, iterator chains | Model base iterators, translate adapters, index loops by fuel. |
| f | Nested or returned `&mut` | Aeneas backward functions. |
| g | Recursion | Fuel as for loops. |

Start from closed theorem roots in the production build, excluding `cfg(test)` and planted
bugs. Substitute concrete type and const arguments through bodies, callees and data types.
Erase lifetimes. Resolve impls with codegen's static dispatch. Name by path and arguments
(`Wheel.insert` at `u32` and `Vec<u8>` differ). Refuse name collisions and chains beyond a
stated depth, including growing recursive instantiations. Aeneas-style trait dictionaries
would prove all `T` but require another encoding for associated types. Revisit for open roots.

`blaze prove --subset` counts a generic function as translated iff all instances reached by
its crate's functions translate. Report first refusal or separate unreachable count. After
a, prioritize the feature solely blocking the most `#![blaze::sans_io]` functions as
reported by `blaze prove`. Wait retry needs 0, b, c and `Duration`. Profile history files
first need f for five `&mut` fields.

Until v1/v2 refuse `unsafe`, raw pointers, interior mutability, trait objects, atomics and
threads by name. Lock-free maps need §8.

### 4. The Lean side

- Move 4.20.0 → 4.35.0 (release on 2026-11-13) for `grind`, `mvcgen`, `Std.Do` Hoare
  triples and verified `Std` `TreeMap` and `HashMap`.
- `Blaze.Std.*` houses d. `Blaze.Machine` proves fold invariants and forward simulation
  implying refinement.
- Try `blaze_auto` (unfold, `mvcgen`, `grind`, `omega`) before requesting a proof file.

### 5. The command (not built)

Decision on formal-verification.md question 2: `blaze prove [-p crate]` emits each model
and statement, runs pinned Lean with `lean/` beside `src/`, and reports subset counts plus
a record per theorem. Compile every model even without proof files.

| Record | Meaning |
|---|---|
| `Proved` | Kernel accepts, no `sorry`, only Lean's three axioms. |
| `Open { goals }` | Model builds, proof missing or incomplete. Agent edits proofs and retries. Timeout names module. |
| `ModelBroken` | Translation bug. Give Lean's first error, file and line. Fails command like `Open`. |
| `Failed`, `Refused { rule, at }` | Failure or unsupported construct. |

`hir_ty_lean::plan` (`sans-io-cores`) maps crate theorem and proof texts to files, an
import-ordered DAG of Lean runs, and verdicts from output. One file can prove many theorems.
Share library runs across crates. Key runs by Lean release, module text and import keys
(`keys-cover-every-input`). Cache accepted outputs. An unchanged tree needs one lookup per
run and zero Lean invocations. Recheck only changed models and dependent proofs and checks.

The daemon runs independent `Effect::Spawn` steps concurrently like build scripts. Tactics
can do IO. Sandbox with read-only toolchain, read/write Blaze directory, no network and a
kill timer (`sandbox-everything`). Write the exact keyed texts there. Never reread checkout.

Key generated models by function code identity (`outputs-are-records`). Track proofs and
statement hashes. Keep historical hir-ty-lean outputs frozen under `tools/lean/BlazeModel/`
until regeneration works.

### 6. Evidence that the model is the code

Generate a comparison of complete results on identical drawn arguments for every translated
function, executable Lean vs built code. Keep until model equivalence to MIR is proved and
lowering below MIR validated. Running the theorem function alone says nothing about Lean.

### 7. Controls

For each invariant keep one planted bug and a witness returning `false` on that core, as
a unit test or evaluated Lean `example`. This catches vacuous statements.

### 8. Atomics and threads

Built 2026-11-14. `Blaze.Threads.Prog` (`tools/lean/Blaze/Threads.lean`) is a tree ending in
`Result` or one shared operation followed by a continuation taking the answer. Safe local
work is invisible between operations. Each thread step creates a cell, loads, stores,
performs one RMW (swap, weak/strong CAS, any `fetch_*`), waits or wakes. `Threads.World`
tracks cells and futex sleepers. The pick controls spurious weak CAS failures, spurious
returns, timeout and wake choice. Wait compares and sleeps atomically. Wake finds every
sleeper.

`blaze_core::world::threads::two(schedule, first, second)` runs two closures. Entries
choose thread and pick. Each ends returned, runnable or asleep with no wake coming. The
last state after the waker returns is a lost wake, a safety violation. Quantify over
schedules for all interleavings, sample them for DST. Rust hands a baton between real
threads at scheduled `blaze_core::atomic` operations (`crates/blaze-core/src/world/threads.rs`).
Lean's `Threads.two` is itself a program.

**Memory choice (D46).** `threads::two` runs actual operations under sequential consistency
(SC). Check each step and refuse (`Error.unmodelled`) unless every ordering is `SeqCst`
or only one cell is touched. Single-cell coherence suffices for parks, once, flags,
counters and lock words. For multiple cells with weaker operations (e.g. ring head/tail)
use `threads::two_weak` and `Prog.valueWeak`.

**Weak world.** `tools/lean/Blaze/ThreadsWeak.lean` runs the same programs and scheduler.
`crates/blaze-core/src/world/weak.rs` is its pure Rust reference model behind `two_weak`.
Each real word holds its newest message after each step. Rust panics naming the rule on
refusal.

- Order messages oldest first per cell. Per thread, record the newest message seen per
  cell. The pick chooses a read no older than that view and a store's insertion point.
- `Release` carries the writer's view. `Acquire` joins it on reading that write. RMW glues
  its message immediately after the one read and continues its release sequence.
- A futex look sees at least every completed waker's view. Spawn inherits parent view,
  join transfers children's views to parent.
- No promises means no ARM load buffering. R1 refuses a non-release write after a relaxed
  read of another cell. `handoff::Claims` therefore keeps its model-checked test.
- Weak `SeqCst` means `AcqRel`, conservatively losing SC-only guarantees. Use SC for
  all-`SeqCst` runs.

`tools/lean/Blaze/Tests/ThreadsWeak.lean` and Rust share 48 schedules and answers. They cover
store buffering under release/acquire but forbidden under SC, message passing with and
without synchronization, coherence, stale weak-CAS failure.

**Translation rule (translator absent).** Emit `Threads.Prog` for code reaching an atomic,
`two`, `wait` or `wake` transitively. Both runners lower to `Threads.two_of`. Propagate
runner choices through calls and closures. Require `ok true` under the chosen runner.
Refuse mixed runners by name. `Prog.valueAny` was removed. Name continuations `f.at_n`
after operation n and `f.loop_k.at_n` inside loop k with loop parameter. Share tails, emit
loops once. Park proof now references these definitions.

**Trusted.** Atomic wait comparison, wake finding sleepers and later wait seeing prior
writes even if wake found none. Compiled atomics respect `Ordering`. `Acquire` loads precede
later stores and `Release` stores follow earlier loads (aarch64 LDAR/STLR and x86-64 loads
and stores, beyond the Rust guarantees assumed here). Safe sharing uses only atomics.

**Proofs (2026-11-14).** `tools/lean/Blaze/ThreadsAuto.lean` enumerates reachable states
(thread points, cells, sleepers). Prove each thread preserves membership for any pick by
schedule induction (`two_ends`). Read the property from terminal states.

| Case | Evidence |
|---|---|
| Handwritten park order | `tools/lean/Blaze/Tests/ThreadsParkProof.lean`, 7 park points, 3 unpark points, 21 states. |
| First real lock-free proof | `no_unpark_is_lost` (`wait/parking.rs`, `BlazeCore/Wait/Parking.lean`), real park/unpark, all schedules, kernel choices, retries and stationary-clock error path. 8 park point kinds, 3 unpark, 26 states. DST injected whole unparks between park atomics, missing a park step between swap and wake. |
| First weak proof | `handoff::no_hand_back_is_missed` (`BlazeCore/Handoff.lean`), 11 states. Sender's relaxed slot write and `Wake::wake` vs driver's `drain` and relaxed read. Under every schedule and stale read, driver sees slot or sender is told to wake it. `Relaxed` flag swaps miss a hand-back on the same witness in Rust and `BlazeCore/HandoffModel.lean`. |

Weak method (`tools/lean/Blaze/ThreadsWeakAuto.lean`): `execWeak`, `AdvanceWeak`, `two_exec_weak`,
`two_ends_weak` and all-pick step lemmas. Reason by `World.place` and glued updates to
show a later swap read and acquired the earlier one. Next multi-cell proof needs a common
well-formedness predicate (unique ids below next, newest message unglued) and public
`AtomicBool` conversions.

**Thread clock (built and proved 2026-11-14).** `threads::clock(&readings)` installs a
script in exact whole nanoseconds. `threads::now()` steps to max(current,next) and returns
it. `threads::time()` observes without moving. Any nondecreasing observations form a
script. `threads::wait_until(word, expected, deadline)` only permits timeout with a
deadline, advancing to at least that time. At expiry a sleeper ceases to count as
`Asleep` and its next look times out regardless of pick.

Rust `threads::{clock, now, time, wait_until}` matches `Op.clock`, `Op.now`, `Op.wait_until`
in `tools/lean/Blaze/Threads.lean`, evaluated in `tools/lean/Blaze/Tests/ThreadsClock.lean`.
`wait/parking.rs` runs drawn readings and schedules with kernels reporting early,
ignoring deadlines or never sleeping.

- `a_park_keeps_its_deadline`: never report expiry early. No schedule leaves the park
  asleep at or past deadline.
- `a_park_left_alone_returns_or_sleeps`: from any reachable state, eight solo steps with
  quiet kernel (pick 0) suffice. Longest observed path in the proof is six. Together with
  no lost wake this bounds promptness in steps, excluding simulated latencies.
- `BlazeCore/Wait/ParkingDeadline.lean` and `ParkingTime.lean` cover 10 park points,
  3 unpark points, 31 states. Add `two_exec_append`, `two_exec_alone`, `two_exec_first`
  and a `now` lemma for any script.
- `a_park_is_ready_exactly_for_a_token` (`BlazeCore/Wait/ParkingToken.lean`) takes a
  waiting token and forbids `Ready` without token or unpark. Direct driver test remains.
  Core DST is owed (rule 43).

## Costs

At e6635c9ba7 on 2026-11-13, cold VM build of `tools/lean/` (18.7k lines, 85 modules) took
9 s with Lean 4.20.0. The then-current proof needed 597 handwritten lines for 9 source
lines, including 445 linking model to MIR. Generate that link, automate first and have
agents repair failed goals. Model changes block the gate until dependent proofs recheck.

## What this does not reach

- DST still covers drivers, lowering and real hangs. Tests cover real kernel behaviour,
  hardware timing and external formats.
- Prove bounded termination with fuel. Fair-scheduler eventual liveness remains outside.
- Unclosed goals retain existing evidence levels.

## Order of work

1. Real pipeline on `blaze_core::busy` (2026-11-13, two theorems held by lake gate,
   sampled test owed).
2. Opaque items, methods and `Duration` for `Retry::left` and `Retry::after` in
   `blaze_core::wait::retry` against clock. Add b/c for closure and trait in `drive`.
3. Refine chunked map against sorted map.
4. Prove profile history exactly-once recovery under `Disk`.
5. Parallelize by cost per invariants.md: pure functions, state invariants, refinements,
   crashes. One query-engine theorem for incremental-equals-clean.

## Checks

Require first proof with DST kept (D206), `Sim` conformance, numeric subset coverage,
`proved` count and atomics. Today `tools/lean/BlazeModel/blaze_core` holds the models checked by
proofs. No translator ties them to current source. Restore the Python gate's `models`
byte comparison in `scripts/src/bin/lean_gate.rs` when generation returns.
