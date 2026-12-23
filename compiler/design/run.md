# Running code from code

A program can run a function and decide what world it sees, what it may use, and what is measured. The one that runs it may be a test, a
benchmark, a session, a server with plugins or an agent. All of them use the same call.

    let r = run(|| build(site), fs: memory(files), clock: still(noon), within: steps(10M))

    r.value               // Result: the value, or stopped, or panicked, with the place
    r.used.steps          // 4_812_331, the same on every machine
    r.used.instructions   // what the processor counted
    r.used.allocated      // bytes
    r.did.where(.fs).per(.path).count()

## Why it needs no special feature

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
| steps | the compiler adds a counter where a loop turns and a function is called | limits, tests that must not grow, the same number everywhere |
| instructions, cycles | the processor's own counters for this thread, null where the system has none | comparing two versions on one machine |
| allocations, calls to the outside | counted where they are given, since both are given | budgets, "reads each file once" |
| time | from the clock that was given for `f`, from the real one for `r.used` | people |

A limit in steps stops at the same place each time. Code that runs under no limit is compiled without counters and costs nothing: the counted
form is another instance of the function, made when it is first asked for.

## How far apart

`run(f)` stays in this process. Safe code cannot reach past what it was given, so no wall is needed. It can run code by its digest or from another branch:
`run(code.at(branch).build, ...)`. The value has the same type on both sides, or the call does not compile.

`run(f, apart: true)` starts another process, for `unsafe` code, for foreign code, and where a crash must not reach us. It takes the same worlds:
each call goes over a channel to them. The answer looks the same.

A `run` inside a `run` can give away only what it has. Its use counts for the outer one too.
