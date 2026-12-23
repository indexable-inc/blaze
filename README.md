# Blaze

A programming system for machines that write code.

```
type Blaze(language, compiler, tests, code)

type Source = Blaze | Rust
type Target = macOS(arm64) | Linux(arm64 | x86_64)

compile : Source -> Target
```

## Laws

```
{ rustc, cargo, llvm } ∩ Blaze  =  ∅

check(code + edit)              =  check from nothing
cost(check(code + edit))        ∝  reach(edit)

passed(test) ∧ same(reads(test))  ⇒  skip(test)

fastest(safe)                   =  fastest(possible)  |  bug
```

## Calls

```
total(cart)                     cart is read
add(mut cart, move item)        cart changes, item is gone
```

## Start

```sh
curl -fsSL https://blaze-releases.ix.dev/install.sh | sh
```

```
blaze (check | test | run | build)
```

## Not yet

```
Windows | every crate | a language that holds still | code in a database
```

The laws hold on `main`, except where they say `bug`. Release `0.20261222.2` still runs every test.
[What works today](packages/site-web/guides/install.md#what-works-today).

## Read

[Use](packages/site-web/guides/usage.md) |
[REPL](packages/site-web/guides/repl.md) |
[Ownership](packages/site-web/guides/ownership.md) |
[Philosophy](packages/site-web/philosophy/philosophy.md) |
[Fastest from safe](compiler/design/fastest-from-safe.md) |
[Code database](compiler/design/code-store.md) |
[Compiler](compiler/README.md) |
[Paper](packages/site-web/paper/blaze.pdf) |
[Site](https://ix.dev/blaze/) |
[Discord](https://discord.gg/KWnzdyJpZ3)

[MIT](LICENSE-MIT) | [Apache 2.0](LICENSE-APACHE)

[Indexable](https://ix.dev)
