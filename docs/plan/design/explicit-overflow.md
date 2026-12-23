---
status: plan
phase: unstarted
summary: "Require a proof of fit or an explicit overflow policy wherever a crate opts into the lint."
date: 2026-11-12
---
# Explicit overflow

The proposed `blaze::implicit_overflow` lint lets a crate require a proof or
a named overflow policy in any edition. Rust profiles can disagree on overflow.
In Blaze, the lint also rejects an implicit panic even when the function allows one.

```rust
fn total(a: u32, b: u32) -> u32 { a + b }                // refused: nothing bounds `a` or `b`
fn next(v: &[u32], i: usize) -> usize { if i < v.len() { i + 1 } else { 0 } } // fits
fn sum(a: u32, b: u32) -> Option<u32> { a.checked_add(b) } // says what overflow is
```

## What is refused

Integer `+ - * << >>`, their compound forms, unary `-` of a signed integer, an `as` that can
lose an integer's value (narrower, signed and unsigned, a float to an integer), and calls whose
overflow is the profile's (`pow`, `abs`, `next_power_of_two`, integer `Iterator::sum` and
`product`) or a panic in every profile (`strict_*`). These are the explicit forms: `checked_*` (with `?` or a typed error),
`wrapping_*` and `Wrapping<T>`, `saturating_*`, `overflowing_*`, `TryFrom`.

`/` and `%` are not covered. A zero divisor, or `MIN / -1`, panics the same way in every
profile, so the meaning does not depend on the profile. `nopanic` and the prover already treat
them as panic sites. Floats are not covered either, except a float cast to an integer, which
the prover does not follow, so it is always refused.

## Design

Use the [range analysis](../../../compiler/src/rust/flow/check/reach.zig) once
per function or closure, independently of the selected profile.

- **Assume-fits semantics.** An operation that is not shown to fit is recorded, and from then
  on it is taken to fit: a fresh value equal to the exact result. The optional overflow
  `Assert`s add nothing. So the profile with checks and the one without give the same answer:
  a body with nothing recorded overflows in neither.
- **Verdicts, not just yes or no.** Each site records what fact is missing: an operand nothing
  bounds, `b <= a` for an unsigned difference, the value the bounds let it reach, a shift
  amount below the bit width, `a != MIN`, a cast's range end. The message names that fact.
- **Shifts** are judged by their amount only: dropping high bits is defined in every profile.
- **Casts** are checked against the target's portable range: `usize` and `isize` count as
  32 bits on the target side, as `as_cast` counts them. The candidates come from `as_cast`'s
  classification, its one home. Where this lint is on and reports a cast, `as_cast` gives way
  there, so one cast has one finding.
- **Masks and remainders** bound their result (`x & 0xff`, `i % len`), so code that means to
  truncate passes once it says so.
- `u128` values above `i128::MAX` are outside the prover's range, so any `u128` operation is
  reported as such. Nothing is assumed about them.
- A body that does not lower, or whose proof does not settle in its budget, has every
  operation refused with that reason. There is no fallback.

## Fixes

`blaze check --fix` makes a fix only where the rewrite is clear (machine-applicable):

- In a function returning `Option`, outside closures: `a + b` becomes `a.checked_add(b)?`, and
  likewise for `-`, `*` and unary `-`. `<<` and `>>` are fixed only when the amount is `u32`.
  `a += b` becomes `a = a.checked_add(b)?` when `a` is a local. A cast `x as T` becomes
  `T::try_from(x).ok()?`.
- In a function returning `Result<_, E>` where `E: From<TryFromIntError>`: a cast becomes
  `T::try_from(x)?`.

## Tests

- Each operator and cast is found when unbounded and accepted when guarded; each explicit form
  is accepted; `strict_add`, `pow` and `abs` are found; macro arguments and closures are
  covered; the `--fix` output is checked. Every case runs under both profiles, and the results
  must match.
- A blaze-sim oracle: if an operation is shown to fit, a run with overflow checks must not
  panic, and the proof must be the same in both profiles. A control plants a prover that takes
  every `+` to fit, and the oracle catches it.

## Not done

- Fixes for arithmetic in a `Result` function. That needs a typed overflow error the caller
  can take.
- A checked float-to-integer conversion in bstd, as the explicit form for float casts.
- `u128` values above `i128::MAX`.
- Models for `checked_*` results and for calls like `abs`, so that a result the prover has
  bounded keeps its bound.
- Async bodies (coroutines), which the prover refuses. Every operation in them is refused.
