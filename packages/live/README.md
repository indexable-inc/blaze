# blaze-live

Runs a function that is built apart, and replaces it while the program runs.
[The design](../../docs/plan/design/live-code.md) says why taking code away is safe.
It needs the native compiler, and macOS on ARM64 so far.

```rust
// rules/src/lib.rs
#[blaze::module]
pub fn step(world: &mut World, input: Input) { .. }

// host/src/main.rs, which has `rules` as a dependency or shares the crate of `World` with it
let mut game = Live::<fn(&mut World, &Input)>::open("rules", "step")?;
loop {
    match game.refresh() {
        Refresh::Same | Refresh::New => {}
        Refresh::Failed(reason) => eprintln!("{reason}"), // the old code goes on
    }
    game.call((&mut world, &input))?; // `Panicked` has the message and the place
}
```

`open` looks for a folder with the name of the package: the one that the program was built in, or one inside or beside it.
It runs `blaze build FOLDER --module FUNCTION` with the `blaze` on the PATH. `blaze run` confines a program, so that it
starts no other. So build the program with `blaze build` and start it yourself.

`refresh` asks the system about each file that the last build read, and builds only when one changed. It waits for the
build. After a failure it tries again at the next change.

In the edition `blaze-2027` a parameter `input: Input` is a borrow, so its type is `&Input` as above. With Rust's editions
it is `Input`.

On a busy M-series Mac (load 40), a small module went from a save to the first call of its new code in 91 to 130 ms. A
refresh with no change took 7 µs, and one call of a tiny function about 40 ns.

After a panic the arguments may be half changed. Give the function a copy when that matters.

`Code<F>` is the part without a policy: `Code::open(file)`, `call`, and drop to unload. A type that both sides use has to
be the same in both. When it is not, the error has the field with both of its types and places.
