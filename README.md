# Blaze

A Rust-compatible programming system for machines that write code.

<a href="https://www.ycombinator.com">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="packages/site-web/assets/btn-yc-dark.svg">
    <img alt="Backed by Y Combinator" src="packages/site-web/assets/btn-yc-light.svg" width="214">
  </picture>
</a>

```
type Blaze(language, compiler, tests, code)
```

Compiles `Blaze | Rust`. No `(rustc | cargo | llvm)`.

An edit rechecks what it can reach. A passing test runs again if something it read changed.
If safe Blaze is slower than the best machine code, that is a bug.

```rust
add(mut cart, move item);
let n = total(cart);
```

`add` changes the cart and keeps the item. `total` only reads.

## Speed

Rebuild after an edit to one function:

```
            Cargo    Blaze
helix      6.84 s    82 ms   ████████████████████████████ 83×
just       1.51 s    43 ms   ████████████ 35×
bevy      22.81 s   884 ms   █████████ 26×
nushell    7.20 s   323 ms   ███████ 22×
bun       10.63 s   486 ms   ███████ 22×
ripgrep    1.18 s    62 ms   ██████ 19×
```

Median of five, Linux on ARM64 with 16 cores, October 2026, with Blaze v1. The compiler on `main` is newer and not in this chart yet.

## Use

```sh
curl -fsSL https://blaze-releases.ix.dev/install.sh | sh
```

Then `blaze (check | test | run)`, on `macOS(arm64) | Linux(arm64 | x86_64)`.

## Not yet

- Every crate. [What works today](packages/site-web/guides/install.md#what-works-today).
- Skipping tests in the release. `0.20261222.2` runs them all, `main` does not.
- Windows. It comes with the next release.
- A stable language. `blaze-2027` changes every day.
- Code in a database, with `files | git` as views of it. [The design](compiler/design/code-store.md).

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
