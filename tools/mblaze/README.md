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
   `tools/mblaze/src/verify_chain.c` (built-in FIPS 180-4 SHA-256, zero external libraries).

## Build & Verify

```sh
# 1. Build mblaze (strict ISO C99 + ASan/UBSan)
cc -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -fsanitize=address,undefined \
  tools/mblaze/src/arena.c tools/mblaze/src/lexer.c tools/mblaze/src/macro.c \
  tools/mblaze/src/clone.c tools/mblaze/src/parser.c tools/mblaze/src/resolve.c \
  tools/mblaze/src/emit_c99.c tools/mblaze/src/main.c -o /tmp/mblaze

# 2. Run Rung-0 + Rung-1..3a suite (16/16 tests + 16 real Blaze leaf modules + 5-mod harness)
cc -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion \
  tools/mblaze/tests/verify_stage0.c -o /tmp/verify_stage0
/tmp/verify_stage0 --ladder /tmp/mblaze tools/mblaze cc -fsanitize=address,undefined

# 3. Run zero-dep DDC SHA-256 chain verifier across all 32 targets (pass --cc1 clang --cc2 gcc-14 for 2-family DDC)
cc -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion \
  tools/mblaze/src/verify_chain.c -o /tmp/verify_chain
/tmp/verify_chain
```

## Implemented Subset (Stage 0 + M2 + Rung 1..3a / Wave D)

- **Multi-Crate & Macros:** Repeatable `--extern <name>=<path>` cross-crate loader with isolated
  `crate::` roots, `pub use` re-exports, order-independent sibling-module macro tree prescanning
  (`mb_prescan_mod_tree`), `use Macro_ as Macro;` macro aliases (`T![#]`, `$crate`), and cross-crate
  `#[macro_export] macro_rules!` expansion; built-in `offset_of!`, `matches!`, `assert!`,
  `debug_assert!`, `assert_eq!`, `assert_ne!`, `panic!`, `unreachable!`, `todo!`, `unimplemented!`,
  `format!`, `format_args!`, `vec!`, `write!`, `writeln!`, `cfg!`, `stringify!`, `thread_local!`,
  `cfg_if!`, `#![cfg(...)]` and field/item-level `#[cfg(test)]` filtering.
- **Modules, Generics & Traits:** `mod foo;` (`.rs` / `foo/mod.rs`), inline `mod`, nested `use`
  trees (`{self, *, a::B}`), leading `::` paths, generic `struct`/`enum`/`fn`/`impl<T>` + `where`
  (including `for<'a>` HRTBs, associated type bounds `Assoc: Bound`, `+ use<'a>` precise capturing,
  default/const generic params, GATs), `::<<T as Trait>::Assoc>` nested turbofish, demand-driven
  monomorphization, associated types/consts, `impl Trait` args/returns + `Option<impl Iterator>`,
  `dyn Trait` (including `dyn FnMut(...) -> R`), default struct field values, `extern "ABI"` fns/blocks.
- **Rust 2024, Blaze Capabilities & `core` Runtime:** Real Blaze `with cap = expr { ... }` +
  `using cap: Ty` / `using (cap: Ty)` capability threading, arbitrary-length Rust 2024 let-chains
  (`if let A = e1 && let B = e2 && cond`), `if let` match arm guards, labeled loops & value blocks
  (`'lbl: loop`/`{ ... }` + `break 'lbl [expr]`), destructuring `fn`/closure pattern parameters,
  slice patterns (`[b'\r', b'\n', ..]`), uninitialized `let [mut] x;` deferred typing, `&&`
  types/patterns/unary refs, `c"..."` C-strings, `&raw const`/`&raw mut`, structural `==`/`!=` on
  enums/structs/`&str`/`&T`, `Iter::position`, `slice.contains`, `core::iter::from_fn`, `&str` ops,
  persistent `FnMut` closure captures, `?`, and C99 `core` prelude (`runtime/mblaze_core.h` + `runtime/mblaze_rt.h`).
