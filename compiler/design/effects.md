# Exact effects

## Today

A positive list lets the reader see every possibility at once. An upper bound
can go stale when a callee stops allocating or blocking. An exact declaration
should report the stale word as well as a missing one.

## What a caller gives

Apply exactness to the [definition's own effects](/compiler/src/rust/tests/effects_own.zig).
Charging a generic function for every callback would force it to list effects
that most callers never supply.

What a value of a type parameter does belongs to the caller: a call of it, a
method that a bound promises, and its drop. A closure belongs to the function
that wrote it, also when a method that the caller chose calls it. A pointer or
a `dyn` hides who made it, so a call through one counts as anything unless its
type is `pure fn`. Trust covers the function's own code only.

Each instance keeps one row of all that it does, which its callers see. Read
the [definition](/compiler/src/rust/mono/effects/own.zig) only where that row goes
beyond the written one. If the definition cannot be followed, the whole row is
the function's own. A specialized impl counts only if the instance leads to it.

## What is declared, and where it comes from

A function's own `#[blaze::expect(..)]` replaces its nearest module default.
A trait method bounds every implementation. An implementation can narrow
the bound but cannot widen it. Check exactness only for a body with its own
declaration. A default, a trait obligation and a trusted declaration are bounds.

For a missing word, show the shortest call chain to the operation and where
the allowance came from. For an excess word, offer removal only when the
effect is proved absent across supported profiles. Treat unresolved calls
conservatively. Failure to inspect a body cannot justify removing a word.

## Proving a loop ends

Find each cyclic component of the control-flow graph. Prove that a block in
it can run only finitely often, remove the block and repeat for every remaining
cycle. A counted loop needs an invariant limit, a counter that cannot be
aliased, and a positive step in the same direction on every path around the
loop. A checked step may panic, which also ends the path. A wrapping step
needs a proof it cannot wrap. For instance, a strict upper bound and a single
increment by one per turn suffice.

Compare the proof with exhaustive execution of small bounded graphs. Include
a path bypassing the increment, a nested cycle, and a counter that wraps.

## Intercepting trait calls

Put `#[blaze::intercept(Meter)]` on a plain trait in a Blaze edition.
The wrapper supplies one generic function for tracing, access control or
answer substitution. For example, given

```rust
#[blaze::intercept(Meter)]
trait Gauge { fn sample(&mut self, offset: i32) -> i32; }
```

the implementation for `Meter<T>` where `T: Gauge` calls
`Meter::intercept(self, "Gauge::sample", (offset,), |t, args| T::sample(t, args.0))`.
For a mutable receiver the last argument can have the bound
`F: FnOnce(&mut T, Q) -> R`. A shared receiver can use `&T`.
The provider runs only if the wrapper invokes that argument. Default
methods cross this boundary once. Calls inside the provider stay inside.

Use a trait with no supertraits or trait parameters, borrowed receivers
and named arguments. The wrapper must support every argument tuple and
result. Calls outside this trait, including direct foreign calls, remain
outside the recording. The method label is relative to the trait. Keep
different interfaces with the same name on separate streams.
