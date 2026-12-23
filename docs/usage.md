---
status: current
summary: "Getting started: check, test, run and build a project, run a program from GitHub, evaluate an expression, and what does not work yet."
---
# Using blaze

Not installed yet: [install.md](install.md).

## Use it on your project

Run these in the folder of a `Cargo.toml`. No daemon stays behind, and no cargo or rustc runs.

```sh
cd my-project
blaze check
blaze test
blaze run
```

| Command | What it does |
|---|---|
| `blaze check` | reports the errors and makes no code |
| `blaze test` | builds and runs the tests, and skips those that passed and cannot have changed |
| `blaze test --why` | also says why a test runs every time; `--rerun` runs them all |
| `blaze run -- ARGS` | builds the program and runs it with `ARGS` |
| `blaze build -o app` | writes a native executable to `app`; without `-o`, to `target/blaze/NAME` |

Each takes a folder or one `.rs` file in place of the current folder. When a package has several programs,
`run` and `build` need `--bin NAME`. In a workspace, `blaze run -p NAME` picks the package.
`blaze --help` lists every command with its flags.

`blaze check` exits 0 when everything was checked, 1 for errors in the program, and 2 when blaze could not
check something, which it names. It never hands a build to cargo ([the rule](no-rustc.md)). An exit code of 2
on code that rustc accepts is a bug: please open an [issue](https://github.com/indexable-inc/blaze/issues).

## Choose a native optimization goal

Native `build`, `run` and `test` accept the same `--opt` option. The default favors short builds.

| Goal | Use it when |
|---|---|
| `--opt build` | You edit and rebuild often. |
| `--opt speed` | The program runs often enough to justify more compiler work across functions and loops. |
| `--opt size` | You want a smaller file and can give up local names in backtraces. |

For example, use `blaze test --opt speed` to test the same optimizations as
`blaze build --opt speed -o app`. Changing the goal keeps test results separate.
Measure the workload you plan to ship. A smaller file can still take longer to run.

## Export functions to WebAssembly

Save this as `math.rs`.

```rust
pub fn add(a: u32, b: u32) -> u32 { a + b }
pub fn scale(a: f64, factor: f64) -> f64 { a * factor }
```

```sh
blaze build math.rs --target wasm32-unknown-unknown --export add --export scale -o math.wasm
```

Serve `math.wasm` next to your page. In a browser module, load it and call the functions by name.

```js
const bytes = await (await fetch("./math.wasm")).arrayBuffer()
const { instance } = await WebAssembly.instantiate(bytes)
console.log(instance.exports.add(17, 25))    // 42
console.log(instance.exports.scale(28, 1.5)) // 42
```

Each `--export` selects a top-level function. The file needs no `main`. The module has no imports.
Use `i32`, `u32`, `i64`, `u64`, `f32` or `f64` for arguments and results. JavaScript uses
`BigInt` for 64-bit integers and `Number` for the other types. Use `>>> 0` to read a `u32`
result as unsigned. Integer arithmetic uses release overflow rules.

This target accepts one self-contained source file with scalar operations, direct calls,
branches and loops. When a function loads or stores integers through an address, the module
exports a growable `memory` starting at 64 KiB. Addresses outside Wasm32 or the current
memory trap. Stack allocations that survive optimization, host imports, packages and WASI
are unsupported.

## Run a program from GitHub

```sh
blaze run github:BurntSushi/ripgrep --grant fs=ro:. -- text .
```

This builds the newest ripgrep and searches the folder you are in. A fetched program gets no files, input or
network unless you [grant them](blazepkgs.md#grant-access) before `--`: `fs=ro:PATH`, `fs=rw:PATH`, `stdin`, `net` or
`env=NAME` for one variable of your environment.
Your own program may use the network and write to its package and a temporary folder.

`blaze run ripgrep --grant fs=ro:. -- text .` runs the version pinned in [Blazepkgs](blazepkgs.md).

## Evaluate an expression

```sh
blaze eval 'ls("src").where(.size > 10k).sort(-.size)'
```

This prints a table of the entries in `src` larger than 10,000 bytes, largest first. The expression can read the
working directory. It cannot write, use the network or see the environment, unless you add a `--grant` as above.
[repl.md](repl.md) has sessions and questions about your project.

## Choose an edition

Stay on a Rust edition (2015–2024) if the package relies on macros. The [Blaze edition](plan/design/edition.md) is
experimental. To try it, set `edition = "blaze-2026.11"` under `[package]`. For calls that show what can
change, set [`blaze-2027`](language/ownership.md).

Blaze editions ban `macro_rules!` and procedural macros. `blaze check` does not refuse them yet, so do
not rely on them. It also rejects the pipe `|>` and postfix `.match`, which are still planned for it.
[extensions.md](../compiler/src/rust/extensions.md) says which forms work, each with its test.

## Diagnostics and maintenance

`blaze explain E0308` prints the diagnostic and a short example. A number such as `308`
also works. Use `blaze sig PATH` to inspect a declaration and
`blaze eval 'project.check()'` to query diagnostics.

Preview [store cleanup](gc.md) with `blaze gc --dry-run` or `blaze clean --dry-run`.
`blaze toolchain` and `blaze warm-toolchain` show the library pin offline.
The compiler fetches inputs on first use.

## Plain `cargo build`

Plain cargo does not build through blaze: `blaze` is the only way in.

## What works and what doesn't yet

- **Platforms.** macOS on Apple silicon, and Linux on ARM64 and x86-64. [Windows x86-64](install.md#windows) runs no build scripts or procedural macros yet. Intel Macs are not supported.
  [What works today](install.md#what-works-today) has what each release must pass.
- **One pinned Rust nightly.** blaze builds with the dated nightly it pins
  (`compiler/library.patch`, bumped by hand) whatever toolchain the project pins. Stable code and
  `#![feature(...)]` code both build. Code that needs what that nightly lacks, such as a feature
  it removed, fails with blaze's error ([toolchain.md](toolchain.md#what-it-means-for-a-project)).
- **Correctness.** If a program behaves differently under blaze, that's a bug, and an
  [issue](https://github.com/indexable-inc/blaze/issues) is welcome.
