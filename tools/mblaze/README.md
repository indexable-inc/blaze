# mblaze — Strict ISO C99 Stage-0 Bootstrap Compiler for Blaze

`mblaze` is a zero-dependency, human-auditable ISO C99 transpiler that lowers Blaze/Rust `.rs`
sources directly to deterministic, zero-UB ISO C99. It compiles cleanly under GCC, Clang, TinyCC,
and CompCert using only the six ISO C99 headers (`<stdint.h>`, `<stddef.h>`, `<stdbool.h>`,
`<stdio.h>`, `<stdlib.h>`, `<string.h>`).

## Frozen-Snapshot + Auditable Portable Seed + DDC Plan

1. **2-Stage `mrustc` Path:** Grow `mblaze` along the bottom-up crate ladder (see
   [LADDER.md](LADDER.md)) until it compiles one pinned lean `blaze-min` snapshot directly to C99,
   then **freeze `mblaze`** permanently (zero ongoing C maintenance).
2. **Stepping-Stone Chain + Portable Seed:** Future releases advance via pure-source stepping
   stones (`mblaze -> v0.2 -> v0.3 -> ... -> latest`) and publish a fast 1-hop portable seed
   (WASM64/C) whose SHA-256 is provably derived from that chain.
3. **Diverse Double-Compiling (DDC) & `verify_chain`:** `mblaze` emits 100% deterministic C99
   (zero timestamps, zero host paths, zero pointer-order dependence). Building `mblaze` with two
   independent C99 compilers (Clang vs GCC/TinyCC) under `SOURCE_DATE_EPOCH=0` yields byte-identical
   C99 and Stage-2 == Stage-3 SHA-256 hashes, verifiable by anyone with `cc` + `git` via
   `verify_chain`.

## Build & Verify

```sh
cc -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -fsanitize=address,undefined \
  tools/mblaze/src/*.c -o /tmp/mblaze

cc -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion \
  tools/mblaze/tests/verify_stage0.c -o /tmp/verify_stage0

/tmp/verify_stage0 --ladder /tmp/mblaze tools/mblaze cc -fsanitize=address,undefined
```

## Implemented Subset (Stage 0 + Milestone 2)

- **Modules & Attributes:** `mod foo;` (`.rs` / `foo/mod.rs`), inline `mod foo { ... }`,
  `use a::b::{C, D as E};`, `crate::` / `super::` / `self::`, `#[...]` / `#![...]` attributes
  (skipping `#[cfg(test)]` / `#[cfg(all(test, ...))]`), `pub(crate)`.
- **Generics & Traits:** Generic `struct`/`enum`/`fn`/`impl<T>` + `where`, turbofish `f::<u32>(...)`,
  demand-driven monomorphization, prelude `Option<T>`/`Result<T, E>`, `trait` (required + default
  methods), `impl Trait for Type`, `impl<T: Trait>`, static dispatch.
- **Capabilities & Safety:** First-class `using (cap: &mut Ty, ...)` capability threading,
  capturing & non-capturing closures (`|a, b| ...`), `type` aliases, tuples `(A, B)` + `.0`/`.1` +
  `let (a, b) = ...;`, `for x in a..b` / `a..=b` / slice / array, `static` / `static mut`,
  raw pointers `*const T` / `*mut T` + `unsafe { ... }`, `?` on `Option`/`Result`, bounds-checked
  slices, checked integer arithmetic, exhaustive `match`, and `MbBumpAlloc` (`runtime/mblaze_rt.h`).
