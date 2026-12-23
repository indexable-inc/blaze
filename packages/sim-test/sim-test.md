# Simulation as the default test

## Today

The [test runner](/packages/sim-test/src/simtest.bl) creates the simulated world.
Let a test supply a world with scripted peers or a withheld capability and still
use the same seed loop. Add full disks as a fault scoped to a directory.

## Replay

For a provider trait with owned, repeatable questions and answers, use
[the recorder](/packages/runtime/src/replay.bl). In a Blaze edition, bring
`blaze_runtime::replay::{Boundary, Recorder, record}` into scope and put
`#[blaze::intercept(Boundary)]` on the trait. The compiler
[forwards each method](/compiler/design/effects.md#intercepting-trait-calls).
Give each provider on a recorder a distinct stable name. For example, with
a provider implementing `Gauge` and a shared allocator that lives for the
program, the Blaze 2026.11 spelling is

```rust
#[blaze::intercept(Boundary)]
trait Gauge { fn sample(&mut self, offset: i32) -> i32; }

let session = Recorder::new(alloc)?;
let mut gauge = session.wrap("intake", provider);
with recorder = &session {
    let run = record(|| gauge.sample(3));
    let again = run.recording.play(|| gauge.sample(3));
    let edit = again.recording.play(|| gauge.sample(4));
    let difference = edit.recording.difference();
}
```

Keep the returned recording after each play. `at(0)` inspects the first
event. `play_until(n, body)` starts over and pauses before returning answer
`n`, counting from zero. Use `record_test` to keep the prefix when the
body panics. These stops require unwinding. A provider that panics before
answering leaves an incomplete capture. Wrap the outermost providers only.
Nested calls through the same recorder stop the run.

To simulate a provider, make a `Script::new(alloc)`. For each expected
question call `script.answer(source, method, arguments, answer)?`.
Use the same source and qualified method as the event, and a tuple for
the arguments. `script.finish().play(body)` checks these answers exactly
as it checks a captured run. The wrapped provider is never consulted.

Recordings stay in memory. A recording can move to a task with a fresh
recorder and the same provider names. Each event lists its method, source
and types. `storage_bytes()` counts direct storage, including spare
capacity. Inspect `values::<Q, R>()` only when it is safe to show the
contents. Implement `blaze_runtime::own::Sensitive` on types that must
never be recorded. Untagged data, including bytes read from a file, can
contain private information. Both the argument tuple and result need
`StepCopy + Send + Sync + 'static`, and questions also need `Eq + Debug`.

Only calls through wrappers on the active recorder are captured. A wrapper
on another recorder still calls its provider. A cooperative scheduler can
use `session.wrap("tasks", tape).turn(ready)`. This
cannot reproduce arbitrary native thread interleavings or direct system
calls. See [session warnings](/compiler/src/project/live-session.md).

For a hosted program inspect [the host record](/packages/entry/src/hosting.bl).
`contents()` lists payload lengths without printing data. For each row of
`exchanges()`, `layers::scope(&row.question)` identifies paths and
`row.answer` contains the decoded completion, including bytes read.
`observed_time()` spans the first and last monotonic readings. Hosted
records have their own wire encoding. Treat saved copies as private.

Pass the replay seed as a typed harness setting. Give the checker memory that
survives simulated power loss so its expected result is independent of the disk
being checked. Use this runner by default for Blaze edition tests.

## Measure a function

Run the [standalone integration test](/packages/measured-run/src/main.bl)
with `blaze run packages/measured-run`. It exercises the public
methods and formatting from a separate caller.

Use `blaze_runtime::run(|| parse(text)).used` for a synchronous call.
Display and Debug give one line each for instructions, allocations, allocated
bytes and instrumented system calls. The full thread reading is in `used.0`.
The totals include nested work on that thread, panic handling and any recording.
They exclude work on other threads. A missing counter carries its reason.
`value` returns a panic with its location when the target supports unwinding.

To supply a private file tree and wall clock, use `blaze_entry::layers`.
Given a checked relative file name and its bytes,

```rust
let disk = layers::memory([(move name, move bytes)]);
let clock = layers::still(42);
let world = layers::Providers {
    fs: Some(&disk),
    clock: Some(&clock),
    ..layers::Providers::NONE
};
let report = world.run(inspect);
```

`inspect` takes a `layers::Guest`. Its `fs()`, `clock()`, `env()` and
`out()` return only supplied providers. A nested `guest.run(offers, f)`
can remove each one. The function pointer excludes closure captures.
Only the host holds the driver context. This does not check for ambient
effects or isolate arbitrary code. The folder lends its bytes read-only.
For writable files provide a `Directory { cx, dir }`. On a simulated driver,
`layers::slow(io, dir, delay)` delays writes and `layers::fails(io, dir, one_in)`
uses the simulation’s seeded read faults. These settings affect the driver.

Plain calls return empty `did`. To collect rows, wrap a repeatable provider
and run on its recorder. For example, with the WallClock trait in scope,

```rust
let clock = session.wrap("clock", layers::still(42));
let first = session.run(|| clock.wall_ns());
let rows = first.did.events();
let changed = session.wrap("clock", layers::still(99));
let again = session.replay(move first.did, || changed.wall_ns());
```

The replay returns 42. Outside playback the replacement returns 99.
Only wrapped calls are replayed. Unwrapped effects still execute, including
file reads and writes. Keep them on a simulation when repeating a run.
