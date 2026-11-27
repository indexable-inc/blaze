---
status: plan
summary: "How `blaze test` serves its test processes' first calls: what the one CI profile of `blaze test .` on blaze (linux arm64, 48 workers, 1,726 s) says the time went to (16 saturated code workers, not the command thread's 1 ms tick), the floor, and the pieces in order: code-making width from the pool, then a sans-IO serving core in blaze-run that sleeps until a child or a worker has something."
date: 2026-11-27
unbuilt: [crates/blaze-run/src/serve_loop.rs, crates/blaze-run/src/serve_loop_tests.rs]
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

## The design, in pieces

1. **Width from the pool, decided once, reported.** `MAX_CODE_WORKERS` deleted; code workers =
   `cx.workers() - 1` (capped by the tests asked, as now), printed in `--stats` ("code workers:
   47 of 48"), with a per-worker peak-footprint row. If 47 workers' footprint is over the host,
   piece 3 comes first, never a constant.
2. **`ServeLoop<H>` in `crates/blaze-run/src/serve_loop.rs`** (sans-IO, allocator handed in,
   typed errors): states Serving, Closed, Ended per child; events in (a frame from child c, a
   pipe chunk, child exit, an entry made by worker w, the clock at a wake); effects out (route
   a request to a worker, write an answer, kill c, reap c) and one value: the next wake's
   deadline (the earliest child deadline or write bound). The test_drive.rs driver does one
   wait over every child's fds plus the code workers' done channel's wake fd, with that one
   deadline, named (rule 18). No round, no tick, no per-child future: `OneEach::sweep`,
   `next_turn`, `Signals::wait`/`progress` and the per-child loop at :3732 are deleted with it.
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
hand a second make to a busy worker.

## Measurement after each piece (`blaze test . --stats`, same host)

- Piece 1: `a code worker makes one entry` unchanged in total (about 24,757 s) but spread over 47
  `worker N` rows; wall towards 600 s; `chain` still a code worker; peak resident and the new
  per-worker row quoted. If wall does not fall: the chain names the new wait (likely the record
  walk on the command thread: piece 3).
- Piece 2: `service one child's pipes` (renamed to the serve core's span) count falls from 62.9M
  to the order of the events (requests + makes + exits, about 1M); UNACCOUNTED falls by the idle
  pool threads once they are reported parked.
- Piece 3: `a first call, one step of the record walk` moves under the code workers' span.
