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
2. **The caller proves it.** Two columns of one [`Soa`](columns.md), a list and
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
