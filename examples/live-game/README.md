# Star catcher

Catch stars (`*`) for five points and dodge rocks (`@`) that cost ten.
Move the scoop with `a` and `d`. Press `q` or Ctrl-C to quit.

## What runs today

From `examples/live-game`, run `blaze check state`, `blaze check rules`
and `blaze test rules`. The tests call the systems and replay the simulation
from a snapshot.

Both host modes need [blaze-live](../../crates/blaze-live) and a compiler
that can build the [module entry](../../docs/plan/design/live-code.md).
The supplied compiler rejects `#[blaze::module]`, so the example currently
exports a public `step` by name. If the loader requires the marker, add it
above `step` once supported. Calling `step` in a native test also reports
a forbidden blocking effect through the standard panic handler. The tests
exercise its body through `simulate` and leave that boundary unverified.

## Play once the loader lands

Run these commands from this directory so the host can open `rules`.

```sh
blaze run ./host -- --seed 42
```

Use an ANSI terminal at least 80 columns by 17 rows on macOS or Linux.
Only [terminal.rs](host/src/terminal.rs) uses unsafe code. It calls libc
to save and change the terminal settings. The guard restores them on quit,
I/O errors and panic unwinding. A forced kill or abort can bypass cleanup.

Edit the constants in [rules/src/lib.rs](rules/src/lib.rs) and save.
Try `WIND = 1` to bend the paths of stars already falling, `SPAWN_EVERY = 1`
to double the rain, or `STAR = b'+'` to redraw every star. Each tick takes
100 ms. Successful builds advance the generation while the score, scoop
and falling objects carry over. Restart for changes to the shared data types.

A failed rebuild shows the first error line and keeps the previous rules
running. A rules panic discards the unfinished frame and pauses play until
a new build succeeds. A panic during scripted play ends the run with an error.

## Replay a live edit

```sh
blaze run ./host -- --frames 3 --seed 42 --script 'a.d'
blaze run ./host -- --frames 3 --seed 42 --script 'a|.d'
```

Each byte supplies one tick. A dot or missing byte means idle. The special
`|` consumes no tick. It prints the completed tick and generation to stderr
and waits for a line on stdin before refreshing. With no edit, both runs
should print the same world hash on stdout. Compare hashes with the same host build.

For a stronger check, run `a|.d` again. At `ready 1`, change `SPEED` from 2
to 4, save and press Enter. The scoop moved two cells left before the edit
and four right after it. The hash should now match a run with the original
speed and script `..d`. A reset would lose the first tick and its falling object.
