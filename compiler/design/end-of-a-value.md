# How a value ends

`Drop` cannot say that it failed. A file whose last write is lost at `close` looks like a success, in Rust and here. Three
additions work around `Drop` today: [`drop_with`](/compiler/src/rust/flow/drop-with.md) hands something in, [`linear`](/compiler/src/rust/flow/linear.md) forces a call by hand,
and a cleanup that waits has no form at all. One trait replaces them, and `Drop`, in `blaze-2027`.

```rust
trait End {
    type Error = !;
    type With = ();
    /// The work succeeded. Finish, and say if that failed.
    fn end(move self, with: Self::With) -> Result<(), Self::Error>;
    /// The work failed. Let go. This cannot fail.
    fn abandon(move self, with: Self::With);
}
```

| Today | As `End` |
|---|---|
| `Drop` | both do the same, `Error = !`. A type writes one function |
| `drop_with` | `With` is what has to be handed in |
| a file being written, a stream that compresses | `Error = io::Error` |
| a cleanup that waits | `end` waits. The effect row says so, as for any call |
| commit or roll back | no `End`: the type is `linear`, because the program has to decide |

## What the program looks like

```rust
fn save(dir: Dir, text: str) -> Result<(), _> {
    let mut f = dir.create("notes.txt")?;
    f.write(text)?;
}
```

If all went well, `f` ends at the closing brace, and an error of its close is the error of `save`. If `write` failed, `f` is abandoned and the
caller gets the error of `write`.

## Rules

1. **A success ends, a failure abandons.** The end of a scope, `break`, `continue`, an overwrite and `return` of a success call `end`, in reverse order of
   declaration. An exit with an error, and a panic, call `abandon`. The trait `Try` says which one a returned value is, so it works for a user's type.
2. **The error joins the errors of the function.** With `Result<T, _>` it is added to the set. A written set has to contain it. A function that cannot return it does
   not compile, and the fix is offered: change the return type, or handle `f.end()`.
3. **The first error wins.** After it, all other values are abandoned. Nothing is lost silently: `abandon` that has something to report hands it to the trace of the first error.
4. **The result is made first.** In `return Ok(v)`, `v` is computed, then the values end. If one fails, `v` is abandoned.
5. **It can be called.** `f.end()?` ends it early. The compiler then does nothing at the brace.
6. **Containers pass it on.** The `End` of a `Vec<T>`, tuple or struct ends each part and has their errors. All parts are ended or abandoned, whatever fails.
7. **Shared values cannot fail.** The last owner of an `Rc` is not known where the code is written, so an error would arrive somewhere unrelated. `Rc<T>` and a
   static need `T: End<Error = !>`. A type parameter means that too, unless it says otherwise.
8. **It is not hidden from who asks.** The brace has no mark in the file. `blaze sig`, the effect row and the REPL show which values end there and with which errors.

A file that is only read has nothing to lose at its close. It has a type of its own with `Error = !`.
A close without an error does not mean that the bytes are on the disk. That is `sync`, and stays a call.

## Cleanup that no value owns

First look for the value. A temporary file belongs to a `TempDir`, a lock to its guard: the type says once how it ends, and no caller can
forget it. A guard type written for one place, with a clone of what it needs, is the sign that there is no such value. For that there is `defer`.

```rust
fn ask(term: mut Terminal) -> Result<Key, _> {
    let before = term.mode();
    term.set(Mode.raw)?;
    defer term.set(before)?;
    term.key()?
}
```

1. **It runs where the block ends**, on every way out, in reverse order together with the values of the block.
2. **It uses what it names only when it runs.** Nothing is captured or cloned, and `term` stays free to change until then. To move away a value that a `defer`
   needs is an error at the move, and names the `defer`.
3. **Its error counts**, as in rules 2 and 3 above: after a success it is the error of the function, after a failure the first error stays and has this one attached.
4. **It cannot leave.** `return`, and a `break` or `continue` to the outside, are refused in it.
5. **There is no `errdefer`.** What has to be undone only after a failure is a value that can be abandoned.

The compiler puts the code at each exit, so it costs what the version written by hand costs.

## What the optimizer gets

A type with `Error = !` costs what `Drop` costs. For the others the exit is one more `?`. `end` and `abandon` are known apart at compile time, so
neither tests a flag for "did it fail", as a `Drop` with a `committed` field does. A test on the emitted code compares both with the version written by hand.

## Rust

Rust editions keep `Drop`. A type with `Drop` has `End` with `Error = !`. A type with only `End` is seen from Rust with a `Drop` that abandons: Rust
code that wants the error calls `end`.

## Order

1. The trait, rules 1 and 5 for `Error = !`, and `Drop` through it. No program changes.
2. Errors, rules 2 to 4, on a type that the test declares.
3. Containers and shared values. Files of `runtime`.
4. `With`, then remove `drop_with`. `end` that waits.

`defer` waits for none of these: its rules 1, 2 and 4 work with `Drop` alone. Rule 3 comes with step 2.

## Reviewing the package migration

Run `dev end-impl FILE...` on the source files of one package. It parses the
impls in both Blaze editions and reports which bodies consist entirely of calls on fields with the
same context. It skips comments and unexpanded macro bodies. Use
`dev end-impl --omit FILE` to preview the file without those candidates.
Before applying, compare field order, check the trait bounds and look for
explicit callers. An impl that releases storage behind a pointer still needs
to describe the live elements and release the storage.

For a source census including local impls, feed the parser the impl items
alone. This also works when the rest of a file needs macro expansion. The
filter assumes the closing brace has the indentation of the impl and skips
macro templates with a metavariable in the header. Use the totals only.
Locations refer to the input stream.

```sh
rg -UP --sort path --no-filename -g '*.bl' '^( *)impl\b(?![^\n]*\$)[^\n]*\bDropWith<[^\n]+\n(?:[^\n]*\n)*?^\1\}' packages | compiler/tools/bin/dev end-impl /dev/stdin
```

One associated type cannot describe two independent choices of provider for
the same owner. For example, both `impl Release<Pool> for Buffer` and
`impl Release<Arena> for Buffer` can exist. Two `impl End for Buffer` would
overlap. A context such as `&'a mut Pool` can also have a lifetime chosen
at the call that does not occur in `Buffer`. Migrating those owners requires
a common provider interface or a context parameter chosen at the call.
