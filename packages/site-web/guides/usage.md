# Using blaze

[Install Blaze](install.md) first.

## Use it on your project

Run these in the folder of a `project.bl` or a `Cargo.toml`. No daemon stays behind, and no cargo or rustc runs.

```sh
cd my-project
blaze check
blaze test
blaze run
```

Treat exit status 2 from `blaze check` as an incomplete check. If rustc accepts the
program, please [report the gap](https://github.com/indexable-inc/blaze/issues).
Keep running CI with [your project's Rust toolchain](toolchain.md#what-it-means-for-a-project).

Test with the optimization goal you plan to ship. For example, pair
`blaze test --opt speed` with `blaze build --opt speed -o app`.
Each goal keeps its own test results.

To measure how long a one-function edit takes to reach the terminal, follow the
[edit-to-output benchmark](benchmarks.md). It checks that the edited program prints the new answer.

## Find code that no test checks

`blaze test --weak` changes the package's own code in one place at a time, such as `<` to `<=` or
`true` to `false`, and runs its tests after each change. It lists each change after which every test
still passed. It works in a copy, so your files stay as they are.

```sh
blaze test --weak --limit 20
```

It tries 50 places without `--limit`, in the order of the files. Your tests have to pass first.
A change that makes them take far longer is stopped and listed as not known. macOS and Linux only.

## Ask one process about several packages

Use the [`blaze session` protocol](session.md). Start in the directory
where you would run the commands. Drain the process's stderr separately
for crashes and optional `BLAZE_TIMES` traces. An invalid request can return
status 1 with a null id. Discard incomplete replies and treat unanswered
requests as unfinished. Close stdin after the last request and wait for exit
status 0.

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

This target accepts one self-contained source file with scalar operations, branches,
loops, direct calls and function pointers. Indirect calls use a private table. A null
pointer, invalid index or mismatched Wasm signature traps. Host imports, packages,
thread-local storage and WASI are unsupported.

Functions that use memory share a growable `memory` export. Use its first 64 KiB for host
buffers. Blaze reserves the rest of the initial memory for stack frames, constants and
globals. The stack has a 1 MiB limit when present. Stack exhaustion and accesses outside
Wasm32 or the current memory trap. A new call starts with a fresh stack after a trap.

## Run a program from GitHub

```sh
blaze run github:BurntSushi/ripgrep --grant fs=ro:. -- text .
```

This searches the current folder with read-only access. To use a pinned version,
replace `github:BurntSushi/ripgrep` with `ripgrep`. See [Blazepkgs](blazepkgs.md)
for access grants and [the REPL](repl.md) for interactive queries.

## Choose an edition

Stay on a Rust edition if the package relies on macros. To try the experimental
[Blaze language](/compiler/design/the-language.md), set `edition = "blaze-2027"` under `[package]`.
