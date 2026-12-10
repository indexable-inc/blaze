# mblaze — Stage-0 Auditable Core-Blaze to ISO C99 Bootstrap Compiler

`mblaze` is a tiny, zero-dependency, human-auditable ISO C99 transpiler for the Stage-0 Core-Blaze
subset. It compiles cleanly under GCC, Clang, TinyCC, and CompCert using only the six ISO C99
headers (`<stdint.h>`, `<stddef.h>`, `<stdbool.h>`, `<stdio.h>`, `<stdlib.h>`, `<string.h>`).

## 3-Stage Trusting-Trust Bootstrap Plan (Guix / Mes Style)

1. **Stage 0 (`tools/mblaze/`):** Auditable C99 transpiler (`mblaze`) built from source by any
   system C99 compiler; lowers Core-Blaze source to zero-UB ISO C99.
2. **Stage 1 (`blaze-seed`):** Minimal Blaze compiler written in Core-Blaze, compiled via
   `mblaze` + C99 into a native Stage-1 binary.
3. **Stage 2 == Stage 3 Fixpoint:** `blaze-seed` builds full `blaze` (Stage 2), which rebuilds
   itself (Stage 3); byte-identical Stage 2 and Stage 3 binaries prove a reproducible,
   binary-seed-free bootstrap chain.

## Build & Verify

```sh
cc -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion \
  tools/mblaze/src/*.c -o /tmp/mblaze

cc -std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion \
  tools/mblaze/tests/verify_stage0.c -o /tmp/verify_stage0

/tmp/verify_stage0 /tmp/mblaze tools/mblaze cc
```

## Stage-0 Core-Blaze Subset

- **Items:** `struct`, tagged-union `enum` (unit, tuple, and struct variants), `const`, `fn`,
  `impl` inherent methods (`self`, `&self`, `&mut self`, associated `Type::new`), `using (cap: &mut Ty, ...)`.
- **Capabilities:** First-class `using` capability resolution automatically threads matching
  in-scope `using` parameters and local capabilities into callees.
- **Types & Safety:** Primitives (`()`, `bool`, `u8`..`u64`, `usize`, `i8`..`i64`, `isize`, `&str`),
  `&T`, `&mut T`, bounds-checked `&[T]`/`&mut [T]` slices, `[T; N]` arrays, checked integer
  arithmetic, exhaustive `match`, `if`/`else`, `while`, `loop`, `println!`/`print!`, and
  `MbBumpAlloc` in `runtime/mblaze_rt.h`.
