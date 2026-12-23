# Running code from code

A program can run a function and decide what world it sees, what it may use, and what is measured. The one that runs it may be a test, a
benchmark, a session, a server with plugins or an agent. All of them use the same call.

    let r = run(|| build(site), fs: memory(files), clock: still(noon), within: steps(10M))

    r.value               // Result: the value, or stopped, or panicked, with the place
    r.used.steps          // 4_812_331 for the same checked calls and path
    r.used.instructions   // what the processor counted
    r.used.allocated      // bytes
    r.did.where(.fs).per(.path).count()

## Target interface

**What a function can touch is what it was given.** It has no hidden way to the disk, the clock or the network: they are values with a trait,
and they appear in its signature or are passed on without being written. Whoever calls supplies them, so whoever calls decides. `run`
is a call that supplies all of them at once and looks at the counters before and after.

- **A world of your own** is a value with that trait. Write only the methods that differ, the rest goes on to the world behind it:

      type NoWrites(behind: dyn Fs)
      impl Fs for NoWrites { fn write(self, path: Path, bytes: [u8]) -> Error { Error::ReadOnly } }

- **What is not given is not there.** `run(f)` with nothing else gives no disk and no network. A function whose effects need one does not
  compile there, and the error names the call that needs it. Our `sim` world is one of the values that can be given, with its seed.
- **Worlds are layers**: `record(real)`, `slow(memory(files), ms(20))`, `fails(net, third)`. A recording can be given again as a world: that is replay.

## Counting

| Count | What it is | Good for |
|---|---|---|
| steps | the compiler adds a counter where a loop turns and a function is called | limits, tests that must not grow, repeatable on the same path |
| instructions, cycles | the processor's own counters for this thread, null where the system has none | comparing two versions on one machine |
| allocations, calls to the outside | counted where they are given, since both are given | budgets, "reads each file once" |
| time | from the clock that was given for `f`, from the real one for `r.used` | people |

A limit in steps stops at the same place each time. Code that runs under no limit is compiled without counters and costs nothing: the counted
form is another instance of the function, made when it is first asked for.

## How far apart

`run(f)` stays in this process. Confinement requires checking what the function already holds. It can run code by its digest or from another branch:
`run(code.at(branch).build, ...)`. The value has the same type on both sides, or the call does not compile.

`run(f, apart: true)` starts another process, for `unsafe` code, for foreign code, and where a crash must not reach us. It takes the same worlds:
each call goes over a channel to them. The answer looks the same.

A `run` inside a `run` can give away only what it has. Its use counts for the outer one too.

## What overlaps today

1. The CLI's reflected function call already supplies arguments and grants in a separate process.
2. A loaded module checks an entry and its effects. `module_region` bounds the lifetime of its handles.
3. A sandbox plan constrains a process. An offer gates construction of a capability inside it.
4. Entry grants and contextual arguments both pass values. A trait witness selects methods, without granting access.
5. Files, environment, clocks and output share the runtime driver. Keep raw `Io` behind the grants.
6. `Io::simulated` hosts the core simulation. A hosted `Folder` answers a subset of its file operations.
7. Simulation tapes replay choices. Runtime recordings replay typed answers, including errors.
8. Hosted records encode exchanges. `replay_trace` checks portable bytes and hashes, which local replay can omit.
9. The Zig and package meters both read instructions. Use the package meter for a closure and its heap and call counts.
10. A recorded call can hit memory and make zero system calls. Keep the event stream separate from the thread counts.

## What still needs compiler support

An ordinary closure can capture a Dir, even under an empty offer. It can also
call a function with ambient access. Treat an unrestricted in-process call as
measurement. For confinement check captures, arguments, indirect calls and
destructors against the enclosing grants. Reject unknown effects. Intersect
grants at every nesting level. A recorder observes only its wrapped providers.

Interception forwards every method through one handler. For selective forwarding,
consider `impl Read for Cache { forward self.source; fn get(...) ... }`.
Resolve missing methods after explicit ones, check the field implements Read,
borrow it with the declared receiver mode and type-check each forwarded call.
Reject incompatible Self results and associated types. This also fits a buffered
writer, a filtered iterator and a clock that changes only sleep.

Key counted instances separately, including indirect targets and cache entries.
Charge before transferring call arguments and on each taken edge back to a loop
head (including continue), skipping initial entry. Do this in checked flow before
drop elaboration. Each charge can exit at its source span, so optimization must
preserve order and multiplicity even across inlining, unrolling and dead results.
An exhausted budget unwinds through cleanup to its owning boundary, bypassing
ordinary catches. Suspend that budget during cleanup. Charge enclosing budgets
too. Different inputs, target configuration or scheduling can change the path.
