# Blaze

A programming system for machines that write code.

```
type Blaze(language, compiler, tests, code)
type Source = Blaze | Rust
```

One language. One compiler. It compiles Rust too.
No rustc. No Cargo. No LLVM.

An edit is checked only as far as it reaches.
A passing test runs again only when something it read has changed.
If safe Blaze cannot reach the fastest machine code, that is a bug.

```rust
add(mut cart, move item);
let n = total(cart);
```

`add` changes the cart and keeps the item. `total` only reads. A call says what it does.

## Use

```sh
curl -fsSL https://blaze-releases.ix.dev/install.sh | sh
blaze check
blaze test
blaze run
```

macOS on Apple silicon. Linux on ARM64 and x86-64.

## Not yet

- Every crate. [What works today](packages/site-web/guides/install.md#what-works-today).
- Skipped tests in the release. `0.20261222.2` still runs them all, `main` does not.
- Windows. It comes with the next release.
- A stable language. `blaze-2027` changes every day.
- Code in a database, with files and Git as views of it. [The design](compiler/design/code-store.md).

## Read

[Use](packages/site-web/guides/usage.md) |
[REPL](packages/site-web/guides/repl.md) |
[Ownership](packages/site-web/guides/ownership.md) |
[Philosophy](packages/site-web/philosophy/philosophy.md) |
[Compiler](compiler/README.md) |
[Paper](packages/site-web/paper/blaze.pdf) |
[Site](https://ix.dev/blaze/) |
[Discord](https://discord.gg/KWnzdyJpZ3)

[MIT](LICENSE-MIT) | [Apache 2.0](LICENSE-APACHE). Built by [Indexable](https://ix.dev).
