# A program is functions that anyone can call

Not built. The parts that exist: grants as parameters of `main` ([grant.rs](../../packages/runtime/src/grant.rs)),
samples of any value ([session](../../packages/session/session-layers.md)).

```blaze
data Cleaned { files: u64, bytes: u64 }

fn clean(target: Dir<ReadWrite>, older: Duration) -> Cleaned { .. }
```

```blaze
clean(dir("target"), older: 3.days).bytes      // from the REPL or from other code
```

```sh
blaze run clean --target target --older 3d     # from a shell script. Nobody wrote a parser.
```

## Rules

1. Every function of a package can be started. `main` is only the name of the one that starts when none is named.
   It is for what a system starts and no code calls: a server, an app, a boot image.
2. The signature says all that goes in. A capability is a parameter of a capability type (`Dir`, `Net`, `Clock`).
   Everything else is plain data with its real type: `Duration` and not a string, a struct with default fields
   and not a builder or a list of flags.
3. The result is a value. A function never prints its result, and never formats it. The reader's view does that.
   `print` stays for notes on the way, and a session records it apart from the value.
4. Text becomes arguments in one place. The shell's wrapper reads flags or one literal by the types of the
   parameters, through reflection, for every function alike. Our programs contain no flag parser.
5. Missing capability: if the session holds exactly one that fits, it is filled in and the reply says so. If several
   fit, they are offered. If none fits, the reply names the grant. Plain data is never guessed.
6. What runs on (a server, a watch) returns a handle. The session lists it, reads its events and stops it.

`fn main()` with no parameters stays legal. It says that the program reaches nothing outside, and the compiler
holds it to that. Rust editions keep Rust's `main`.

## Open

- What a shell sees as exit code: 0 for a value, 1 for an `Err`, 2 for arguments that do not fit.
- A parameter whose type has no text form (a closure, a borrow of a live value) can only be given from code.
  `blaze run` has to say so for the function, before it reads any argument.

## Order

1. `blaze run PACKAGE.FUNCTION` with arguments read by type. 2. The same call from a session with capabilities filled.
3. Move the programs in `packages/` that parse flags, and delete the parsers.
