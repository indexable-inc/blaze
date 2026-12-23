---
status: plan
summary: "How `blaze test` serves its test processes' first calls: what the one CI profile of `blaze test .` on blaze (linux arm64, 48 workers, 1,726 s) says the time went to (16 saturated code workers, not the command thread's 1 ms tick), what each code worker holds privately and why the 16 stays until blaze-ladder's names records are shareable (each of `Records`' memos classified, the ones that are not pure of their key named) and a make's scratch has a frame of its own, the floor, and the pieces: code-making width from the pool, the sans-IO serving core `ServeLoop` in blaze-run (built, with its simulation; its driver in test_drive.rs is the next piece), and the record walk moved to the workers."
date: 2026-11-27
---
# Serving test processes

## What serving must do

Each test runs in its own process. At a function's first call the child asks the parent (the
`blaze test` process) for its code; the parent walks records to find what to make (a cache hit
answers at once), hands a miss to a code worker, and writes the entry back. It also drains each
child's stdout/stderr, enforces each child's deadline and reaps it. Guarantees the tests rely on:
each child's requests are answered in order, output is attributed to its child, a dead child gets
no answer, every wait has a named deadline (rule 18).

## The evidence (the only measurement; CI, `blaze test . --stats`, 48 workers)

    reconciled: wall 1726 s, workers' lives 81306 s: working 26016 s, accounted 26016 s (UNACCOUNTED 55289 s); process cpu 28275 s, most resident 69 GB
    span …/blaze test: service one child's pipes, requests and deadline: 62,896,225× 1584 s (most 283 ms), … waited 1.4 s
    span …/blaze run: a first call, one step of the record walk: 811,041× 206 s (most 242 ms)
    span …/a code worker makes one entry: 254,575× 24757 s (most 8.6 s), … heap 10 TB, … waited 237 s
    span …/a code worker waits for its next make: 254,591× 602 s (most 4.4 s), waited 600 s
    worker 0..15: working 1625 s, … longest `blaze test: a code worker` 1625 s
    worker 16..45: working 15 ms..463 ms each, longest `answer pages`
    chain 1578 s: `blaze test: a code worker` 1574 s <- wait `blaze test: a code worker's inbox` 4.2 s

The run stopped early (a test's helper binary could not be served), so the counts are of a partial
run; the shape is what matters.

## What the code does (read, test_drive.rs at 7ab41bf39c)

- `OneEach::wait` (`test_drive.rs:1279`) sweeps every live child's future once per round
  (`sweep`, :1145). After a round with no progress it sets the next round's wait to 1 ms
  (`Duration::from_millis(1).min(DRAIN_EVERY)`, :1351). That wait goes to the *first* child
  polled only: `signals.wait.replace(Duration::ZERO)` (:3956), which blocks in `wait_ready`
  (:3960) or `recv_message` (:3985) on that one child's fds; every other child is polled with
  `Deadline::PASSED`. `next_turn` (:1035) wakes itself, so the futures never sleep on an event.
- So the loop is a **1 ms tick**, not a busy spin and not an event wait: iterations =
  rounds x live children, whatever happens. The span (:3734) is opened before the blocking wait,
  so its 1584 s includes the sleep. If about 48 children were live: 62.9M / 48 = 1.31M rounds,
  at most 1.31M x 1 ms = 1310 s asleep; the rest, about 274 s, is the inline record walks
  (206 s, inside `needs.serve`, :4027) and the non-blocking syscalls. The command thread was
  busy roughly 16% of the wall (an estimate: the live-child count is not in the profile).
- Each event waits up to one round (about 1.3 ms) to be seen: a latency per request, summed over
  48 parallel children a few seconds of wall, not hundreds.
- Code workers: `MAX_CODE_WORKERS = 16` (:2096), applied at :5191 and :5247, added in 32c81daaea
  (#2439) "so per-worker `Maker` memory stays bounded". 16 x 1625 s lives, 24757 s making (95%),
  600 s waiting for work (2.4%): saturated, and the chain says they are the critical path.
- Pool workers 16..45 have nothing to do in `test`; the profile reports them as neither parked
  nor idle (`parked 0 ns, idle 0 ns`), which is the UNACCOUNTED 55289 s (32 x 1726 s).

**The brief's picture is half right**: the 16-wide cap is the bottleneck; the 62.9M-iteration
loop is a sleeping tick costing latency and about 70 s of syscalls, not the wall.

## The floor (rule 62)

W code workers, E entries to make costing M seconds in all, T tests whose own run time is R
spread over width P: wall >= max(M / W, R / P) + the start (27 s units stage here). Here
M = 24757 s, so W = 47 gives 527 s against 1574 s today. The command thread's floor is one wake
per event (a request, a made entry, a pipe chunk, a child's exit, the earliest deadline): about
E + requests + exits wakes, not width x 1000 per second.

Today: wall = M / min(16, pool - 1) + start; command-thread iterations =
width x wall / (1 ms + width x c_poll), which grows with width and wall, not with events; record
walks (206 s) are serial on that thread. At W = 47 the same walks land in about a third of the
wall: about 37% of the command thread, which is when they must move.

## Why 16, and the cause to design around

Each worker keeps its own makers (`WORKER_MOST_MAKERS = 2`), names records and trees in a frame
of its own that may grow to `WORKER_FRAME_HARD_RESET_AT = 3 GiB`. Peak resident was 69 GB at 16;
the profile has no per-worker footprint, so whether 47 fit the CI host is not known from it, and
linear extrapolation says up to about 3x. A constant cap by memory is what rule 50 forbids
(footprint is the measure, the kernel's limit the ceiling); the cause is per-worker copies of
read-only suite state. The design removes the copies, not the width.

## What a code worker holds (read, test_drive.rs `work`, `SuiteMakers`, at 9628b4cf4f)

A worker (`work`) makes one frame (`Frame::new`, reserve 4 GiB), then loops: wait for a make,
make it with its `SuiteMakers`, hand it back; when the frame passes its reset point it drops the
makers, resets and trims the frame to 16 MiB, and builds them again. Per make it reads:

| piece | where it lives | bytes (basis) | class |
|---|---|---|---|
| the suite's crates (`RunCrates`), builder, make watch (`SuiteSide`) | the command's, one for all workers | small | (a), shared already |
| post-check typed records (`SyncTypedFrom` over the store snapshot) | the store, read in place lock-free | mapped | (a), shared already |
| the suite's names records (`NamesRecords`: `Records` over every crate's names and items records, their trees, the lang crates, body sources), opened at the worker's first make of the suite (run_names.rs `names_in`) | the worker's frame | part of up to 3 GiB a worker (`WORKER_FRAME_HARD_RESET_AT`); 69 GB resident at 16 workers is at most about 4.3 GB a worker in all | (a): read-only content, the same for every worker of the suite, but **not shareable today**: `Records` (`crates/blaze-ladder/src/front2/source.rs`) fills `RefCell`/`Cell` memos on read (beginnings, marks, local starts, the glob walk's scratch) and says it is one thread's |
| lowered heads, evaluated constants and statics, member indexes of the suite's program | each kept maker's `RecordsProgram` (`Store`, `Consts`) | not measured | (a): now ALSO in one `SuiteFront` a suite (`SharedLazyFront`, `crates/blaze-ladder/src/front2/program/lazy/shared.rs`), so each is lowered once across workers and frame resets; each worker's `Store` still imports its own copy of what it uses |
| a maker's state (`MakerState`: instances made, its checks), its rows and live bodies | the maker, tables in the command heap | not measured | (c) per maker: the session's memo of what it made; it is per worker because the maker is |
| what one make lowers, checks and builds | the same frame as the names records | `a code worker makes one entry`: heap 10 TB over 254,575 makes | (b) per task, but **cannot be reset per make**: it shares the frame with the long-lived names records and programs, so the frame grows until the reset point |
| the made entry's bytes (`scratch`) | the worker's heap vector, cleared per make | the entry | (b), per task already |
| the proc-macro runner (`WorkerProcs`), its trees count (`TreesSeen`) | the worker | a pointer, a count | (c), tiny |

So the two pieces that make a worker large are both blaze-ladder's (and blaze-scope's), and
neither can be changed from blaze-cli: the names records are not `Sync`, and a make's scratch
has no allocator of its own. **The cap stays until they change** (the `MAX_CODE_WORKERS`
comment names the change). Built: `Maker::share_front` (make_one.rs) takes the suite's
`SharedLazyFrontHandle` as the maker is made and `program_of` attaches it before the start is
decided, so the FIRST make of each maker reads the shared front too (before, `SuiteFront`
attached it after the make that made the program).

### What blocks sharing the names records (read, 2026-11-27)

`Records` (front2/source.rs) and what it holds, each piece with what it is and what sharing
needs. "Pure" means the value is a function of the key over the suite's immutable records, so
two racing computations agree and compute-outside, insert-if-absent, keep-the-first is sound.

| piece | what it is | pure of its key | what sharing needs |
|---|---|---|---|
| `paths.proofs` (`VerifiedNames`, `OnceCell` per crate) | a crate's names record verified once | yes: the loader's bytes of the crate; its one side effect is a `Log` row on failure | `OnceLock` (CLAIMED) |
| `items.open` (blaze-scope `RecordItems`, `OnceCell` per crate) and its `load: Rc<Loader>` | a crate's items record opened once | yes | `OnceLock`, `Arc`; blaze-scope items_record.rs |
| blaze-scope `ItemsRecord::seen` (`RefCell<Map<At, Seen>>`), `current` (`RefCell<Map<file, CurrentFile>>`), `atoms` (`OnceCell`), `decoded` (`Cell`) | each text read once, checked against its digest; each file's items "as it is now"; cfg atoms; a statistic | `seen`, `current`: pure only if the loader's text of a file is fixed for the command (the snapshot's, not a fresh read: front_load.rs `StoreLoad::file` reads `texts`; to be confirmed); `decoded`: a statistic | sharded maps of PUBLISHED values; `CurrentFile`s made in a shared allocator; `decoded` atomic |
| `beginnings` | `key_beginning`'s answer | yes: binary searches over immutable rows; a race files `KeysBeginAlike` twice (a log row, not a value) | **ported (D226)**: `bstd::sync::Memo`, a void search not kept; `Sync` once its allocator is shared (shared-memo.md) |
| `marks` (`RefCell<Map<(crate, call), Result<TextMarks>>>`, at most `MOST_MARKED_TEXTS`) | an expansion's origin column opened once | **yes since 2026-11-27**: `text_marks` peeks the call's `origin_parts` (as `call_origin` and `call_text` do) instead of removing them, so racing computations agree | a `Memo`, after the log per make (its gaps) and a shared allocator |
| `origin_parts` (`Rc<RefCell<Map>>`, shared with `Loader`) | the origin parts a text read brought, kept for its marks | kept, never taken (2026-11-27): a memo of the read | a `Memo` beside the items memo |
| `local_starts` (`RefCell<Map<crate, Result<Map>>>`) | a crate's written-local item starts, built once by the caller's `build` | yes if `build` is (local_position.rs `in_source` scans the crate's bodies over these records); `build` runs with no borrow held | sharded map, keep first |
| `incoherent` (`Cell<Option<(&[usize], ContentId)>>`) | `name_lang_crates`' fact, set once | yes: of the lang crates the suite names (one list a suite) | `OnceLock`; its slice made in a shared allocator, not `self.frame` |
| `extensions` | a crate root's `#![blaze::...]` flags | yes: file 0's text | **ported (D226)**: a `Memo` by crate; a root that did not read is no longer kept as "no extensions" |
| `origins_opened` (`Cell<u64>`), `HeadLowerings` (heads.rs `Cell<u64>`) | statistics | n/a | atomics |
| `reread_origins`, `no_impls`, `no_bucket_impl`, `no_item`, `no_lifetimes` (`Cell`s) | planted bugs, set by a test before it asks | n/a: configuration | set at construction (an options field) or atomics |
| `scratch` (`RefCell<ThroughScratch>`) | the glob walk's working memory, cleared by each walk | not a memo: per-call state | one a worker (handed to the walk) or one a call; never shared |
| `log` (`Log`: `RefCell<Vec<SourceError>>`, `Cell` dropped) | what the records could not answer; a make over records whose log is not empty is refused (`Maker::void`), and it is never cleared | **no: logic state**. Shared, one worker's records fault would void every worker's later makes of the suite | a log per make (the asking make's), which is the right design anyway: a fault voids the make that met it |
| every memo's storage (`Alloc<'n>`, `Bump<'n>`: the worker's frame) | where the memos and the lazily made `'n` values (`CurrentFile`, `TextMarks`, the lang crates' slice) live | n/a | a thread-safe allocator (`SharedAlloc`), as `SharedLazyFront` uses: `Frame` is not `Sync` |
| `load: &dyn Load` (front_load.rs `StoreLoad`: `unserved: RefCell`, by-need crate records, `bump`), `body_sources` and run_names.rs `RunEnvs`, `SharedTrees`/`TreesSeen` | the caller's effect layer | n/a | `Load + Sync` and its implementers made so |

The lock policy (lock-policy.md, D179) names the shape these memos become: CLAIMED, each value
PUBLISHED (as the engine's head maps), not a lock held across the computation. That shape is
now one type, `bstd::sync::Memo` (D226, shared-memo.md: compute with no lock held, the first
publish kept, the compute `Immutable` by type), and the lint `blaze::thread_bound_cache` counts
the cell caches left; shared-memo.md lists what still blocks deleting `MAX_CODE_WORKERS`, in
order.

### Why a make cannot yet be reset per entry

`Maker` itself puts nothing in the frame: `program_of` hands `NamesRecords::frame` to
`RecordsProgram::from_records`, and the lazy program keeps its memo there (lazy/mod.rs: its
`Store`, consts, seed and shared slot; tables/task.rs: "the frame a body's lowering keeps its
local items and expansions in"), beside the records' memos above. So the per-make scratch and
the session's memo share one bump; separating them is a change to `LazyProgram`, `Store` and
`Front2` (front2/program/lazy, front2/tables): the memo in an allocator named by the program's
options, each make's lowering scratch in a frame the worker resets per entry. The proof then:
an entry's bytes equal with the frame reset after every make and never reset, with a planted
memo-in-the-per-entry-frame caught.

With both, a worker's footprint is its maker's memo plus one make's scratch; then
`MAX_CODE_WORKERS` is deleted and the width is `config.plan.width.min(pending_runs.len())`
beside the pool's `cx.workers() - 1`, decided once in `DirtySuites::run`.

## The design, in pieces

1. **Width from the pool, decided once, reported.** `MAX_CODE_WORKERS` deleted; code workers =
   `cx.workers() - 1` (capped by the tests asked, as now), printed in `--stats` ("code workers:
   47 of 48"), with a per-worker peak-footprint row. If 47 workers' footprint is over the host,
   piece 3 comes first, never a constant. Status: the cap STAYS until the blaze-ladder changes of
   "What a code worker holds" land. Reported now, as spans (no `--stats` gauge reaches the test
   command): `blaze test: a code worker started (...)`, one a worker, its count the width; and
   `blaze test: a code worker's frame reached N` for N in 64 MiB .. 4 GiB, one a worker the first
   time its frame holds that much, so the deepest row with a count is the peak footprint and the
   counts say how many workers reached it. One `SuiteFront` a suite shares heads and constants,
   handed to each maker before its first make (`Maker::share_front`).
2. **`ServeLoop<H>` in `crates/blaze-run/src/serve_loop.rs`** (sans-IO, allocator handed in,
   typed errors): states Serving, Closed, Ended per child; events in (a frame from child c, a
   pipe chunk, child exit, an entry made by worker w, the clock at a wake); effects out (route
   a request to a worker, write an answer, kill c, reap c) and one value: the next wake's
   deadline (the earliest child deadline or write bound). The test_drive.rs driver does one
   wait over every child's fds plus the code workers' done channel's wake fd, with that one
   deadline, named (rule 18). No round, no tick, no per-child future: `OneEach::sweep`,
   `next_turn`, `Signals::wait`/`progress` and the per-child loop at :3732 are deleted with it.
   Status: the core and its simulation are built (`ServeLoop`, `Handles`, `Event`, `Effect`,
   `ServePlant`; `ServeLoop::next_wake` is the one deadline). Its events are a whole ask (a
   decoded frame), a made answer, an exit, a start with the child's deadline, a wake, the end
   of starts, a stop; pipe chunks stay the driver's (they are bytes to a buffer, not a state
   change). The driver switch is next and is not done: (1) `Host for TestLoop`'s child map
   becomes `ServeLoop<TestServe>` with `Ask = (Frame bytes, the child's needs cursor)`,
   `Answer = Reply`; (2) the driver loop is one `bstd::procs` wait over every child's channel
   and pipes plus the pool relay's wake fd until `next_wake()`, feeding each frame as `Asked`,
   each relay reply as `Made`, each `Waited` as `Exited`; (3) `Effect::Give` goes to the pool
   as a job that runs `needs.serve` itself (piece 3), `Answer` is a channel write, `Dropped` is
   counted, `Kill` is `RunChild::kill`, `Reap` closes the row; (4) `OneEach`, `sweep`,
   `next_turn`, `DRAIN_EVERY`, `Signals::wait` and the per-child future are deleted in the same
   change (compiler/tools/dev/switches.txt row: test_drive.rs to serve_loop.rs).
3. **Nothing that scales with the program on the command thread.** The record walk moves into
   the job: a request becomes a worker's walk + make; the command thread routes and writes back.
   Per-suite names records and lazy tables become one shared, read-only copy the workers read in
   place, so a worker's footprint is its make's scratch.

Losing alternative: shorten the tick or make it adaptive: the iterations stay proportional to
time, the walks stay serial, and the 16 stays.

## Invariants

- Every request answered exactly once, in each child's order; no answer to a dead child.
- Output chunks attributed to the child whose fd they came from, in order.
- The run ends: every child reaches Ended by exit, kill at its deadline, or the command's stop.
- Iterations <= k x events (k a small constant): the regression guard for the tick.
- At most one make in flight per worker; every worker is used when work waits.

## The proof (rule 43)

`crates/blaze-run/src/serve_loop_tests.rs`, on `blaze-sim`: N children issue interleaved
first-call requests; workers finish in shuffled order; children die at chosen points; the
virtual clock moves only on wakes. The oracle checks each invariant above per case. Planted
bugs, one per invariant, each caught: answer the lowest-numbered pending request instead of the
child's oldest; deliver a made entry to a child that exited; drop a dead child's pending answers
without ending it (the run never ends); a wake with no event (re-arm a 1 ms timer each wake);
hand a second make to a busy worker. Built with two more: a sweep of every child each step (the
step bound) and skipping a child's second ask (an ask unanswered). Each plant is a
`ServePlant` variant checked at the one line it changes, and `controls` proves each caught.

## Measurement after each piece (`blaze test . --stats`, same host)

- Piece 1: `a code worker makes one entry` unchanged in total (about 24,757 s) but spread over 47
  `worker N` rows; wall towards 600 s; `chain` still a code worker; peak resident and the new
  per-worker row quoted. If wall does not fall: the chain names the new wait (likely the record
  walk on the command thread: piece 3).
- Piece 2: `service one child's pipes` (renamed to the serve core's span) count falls from 62.9M
  to the order of the events (requests + makes + exits, about 1M); UNACCOUNTED falls by the idle
  pool threads once they are reported parked.
- Piece 3: `a first call, one step of the record walk` moves under the code workers' span.
