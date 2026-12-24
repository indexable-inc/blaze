# A length has a name

```rust
fn add(a: mut [f32; n], b: [f32; n]) {
    for (x, y) in mut a.zip(b) { *x += *y; }
}
```

`n` is no constant. It is the number of elements, whatever it is when the
program runs. Written twice it says that both are the same. One compiled `add`
serves every length.

## Rules

1. **The first use names the length, each further use is a promise.** It means
   `requires(a.len() == b.len())`, which the [range proof](numbers.md) knows.
   In the body `n` is an ordinary number.
2. **The caller proves it.** Two columns of one [`Soa`](tables.md), a list and
   what was mapped from it, and a test `if a.len() == b.len()` do. If nothing
   does, the call is an error that names both lengths.
3. **A name with a definition keeps it.** `[u8; BLOCK]` is an array of `BLOCK`
   bytes. A new name that is used once is an error, so that a misspelled constant
   is not taken for a length.
4. **`[T; 4]`, `[T; n]` and `[T]` are one thing** with a length known at compile
   time, named, or neither. What takes `[T; n]` takes an array too.
5. **A list that grows loses the fact.** A push ends the equality from there on.
   Nothing has to be written for that.
6. **A result can promise it.** `fn squares(a: [f32; n]) -> Vec<f32; n>` gives a
   list with `n` elements, proved in the body.

## `zip` does not lose elements

In Rust `zip` stops at the shorter side and says nothing. Here `zip` takes two
sides of the same length, by proof. `zip_shortest` stops early, and says so.
Without the test for the shorter side the loop has one counter and vectorizes.

The rewrite of today's code writes `zip` where the proof succeeds and
`zip_shortest` elsewhere, so no program changes.

## What works today

Named lengths in parameters and results of functions, and the error at a call that proves nothing. The function
tests once, at its start, that the lengths are the same, so a subscript in its loops needs no test. That also holds
for a caller through a function pointer, which proves nothing.

`zip` still stops at the shorter side, with or without a proof, and `zip_shortest` does not exist. It becomes strict
together with the rewrite of the 2,609 calls below, not before. Std's `zip` of two slices takes the smaller length
once, before the loop.

Of the library, `vec![x; n]` and `to_vec` tell how long their result is. `chunks`, `as_chunks` and `split_at` give
parts whose lengths the optimizer sees once they are inlined. `collect` cannot promise a length for every collection,
and `with_capacity` tells how much room there is, not how many elements.

## Package inventory

On 2026-12-23, `rg -g '*.bl' '\bzip\(' packages` matched 2,339 lines.
Counting matches with `-o` gives 2,609 spellings, including free functions,
declarations and comments. Of these, 2,558 have a preceding dot. One line
can contain several calls, and some methods pair optional values. Use the
resolved iterator method and the call site for a proof count.

These 30 sites were sampled by source before checking. The grouping estimates
intent from context. It does not say which calls pass the checker. Paths start
in `packages/`.

| Intent | Evidence | Sites |
|---|---|---|
| Equal | Fixed-size operands or bounded range | `cad-mesh/src/measure.bl:138`, `cad-mesh/src/simplify.bl:835`, `cad-picture/src/lib.bl:889`, `core/src/net/udp.bl:688`, `db/src/tests.bl:249`, `harness/harness-ghostty-config/src/config.bl:44`, `harness/harness-native-kip/src/anim.bl:853` |
| Equal | Test or assertion near the call | `arrow-ipc/src/tests.bl:177`, `pg/src/tests/sim.bl:723`, `syntax-tree/src/view/tests.bl:387` |
| Equal | Parallel construction or common fill count | `cad-cloth/src/solver.bl:416`, `lir/src/loop_entry.bl:966`, `lir/src/simplify/reg_budget.bl:186` |
| Equal | Equal fill count and equal chunk size | `gpu-emit/src/eval.bl:806` |
| Equal | Shape invariant, caller promise or checked split | `check/src/linear.bl:296`, `gpu/src/mugraph.bl:711`, `sort/src/compare.bl:124`, `cad/src/export.bl:720` |
| Shortest | Consume a prefix | `base64/src/lib.bl:327`, `bulk-io/src/tests.bl:271`, `git-fetch/src/store.bl:268`, `memchr/src/simd/scan.bl:431`, `machine/src/durable/codec.bl:261` |
| Shortest | Adjacent pairs | `cad-print/src/dfm.bl:1384` |
| Shortest | Partial batch | `core/src/net/udp.bl:690`, `ids/src/many.bl:266` |
| Shortest | Counter exceeds available entries | `hash/examples/hash_cost.bl:384`, `silicon/src/probe_live.bl:966`, `vt/src/screen.bl:162` |
| Shortest | Compare common prefix of shell inputs | `sh/src/builtins.bl:4495` |

For the equal cases, fixed sizes and guards come first. Then track the
number of elements actually written, including both sides of a paired push.
Capacity alone says nothing about that number. A debug assertion alone
cannot justify removing a check in a release build.
