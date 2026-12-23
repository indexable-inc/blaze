# Star catcher

Catch stars (`*`) for five points and dodge rocks (`@`) that cost ten.
Move the scoop with `a` and `d`. Press `q` or Ctrl-C to quit.

The rules of the game are [a module](/packages/live/live-code.md): change them while the game runs.
[blaze-live](/packages/live/README.md) builds and loads them. It needs a Mac with Apple silicon so far.

## Play

Run these commands from this directory.

```sh
blaze build host
./host/target/blaze/host
```

The interactive entry calls `host::play(1)`. To choose another seed, pass it to `play`.
Do not use `blaze run` for the live host: it confines the game, which then cannot start the compiler.
The game looks for `rules` beside the folder that it was built in, so it can start anywhere.

Use an ANSI terminal at least 80 columns by 17 rows. Only [terminal.rs](host/src/terminal.bl) uses unsafe code. It calls
libc to save and change the terminal settings. The guard restores them on quit, I/O errors and panic unwinding. A forced
kill or abort can bypass cleanup.

Edit the constants in [rules/src/lib.bl](rules/src/lib.bl) and save. Try `WIND = 1` to bend the paths of stars already
falling, `SPAWN_EVERY = 1` to double the rain, or `STAR = b'+'` to redraw every star. The frame after the save waits for
the build. Successful builds advance the generation while the score, scoop and falling objects carry over. Restart for
changes to the shared data types: the game says which field changed.

A failed rebuild shows the first error line and keeps the previous rules running. A rules panic discards the unfinished
frame and pauses play until a new build succeeds. A panic during scripted play ends the run with an error.

## Replay

```sh
blaze run ./rules.replay --frames 3 --seed 42 --script 'a.d'
blaze run ./rules.replay --frames 3 --seed 42 --script 'a|.d'
```

Each byte supplies one tick. A dot or missing byte means idle. The special `|` consumes no tick.
The shell uses a fixed version of the rules, so both calls return the same world hash.

For live edits, replace `host::play(1)` in the host entry with the following and rebuild.

```rust
let hash = host::replay(3, 42, "a|.d")?;
assert_eq!(hash, host::replay(3, 42, "a.d")?);
Ok(())
```

This compares a paused replay with an uninterrupted one when no rules change.
Only the live host pauses at `|`. It prints
the completed tick and generation to stderr and waits for a line on stdin before refreshing.

For a stronger check, change the second script to `..d` and run the host again. At `ready 1`, change `SPEED` from 2 to 4, save and press Enter. The scoop moved
two cells left before the edit and four right after it. The hash should now match a run with the original speed and
script `..d`. A reset would lose the first tick and its falling object.

`blaze test rules` replays the rules from a snapshot without a host.
