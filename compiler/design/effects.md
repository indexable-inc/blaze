# Effects and limits

In blaze-2027, an unannotated function has the effects of its body.
`blaze sig` and `project.sig` show the inferred row. A question mark means
that the compiler cannot tell what a call does.

## Say the promise once

In `package.bl`, `Package { limit: [panic, alloc, block], .. }` forbids
those effects across all targets. An inner attribute adds limits to a
module and its descendants. This includes private functions, methods and
tests. Foreign declarations describe code elsewhere. The generated test
runner has its own effects.

```rust
#![blaze::limit(alloc, block)]

fn next(x: u32) -> u32 { x.wrapping_add(1) }

#[blaze::may(block)]
fn wait() { wait_for_input() }

#[blaze::limit(panic)]
fn double(x: u32) -> u32 { x.wrapping_mul(2) }
```

`may` removes only inherited limits. A local promise and a written
positive row still apply. Callers see the actual effects of an exception.
A checked promise also takes precedence over a trusted one, such as
`#[blaze::limit(alloc, trusted = "the foreign routine uses stack storage")]`.

The same list accepts `panic`, `alloc`, `block`, `diverge`, `io`, `suspend`,
`positions`, `unbounded` and `state`. A broken limit reports its source
and the shortest path to the operation.

## Migrate existing declarations

`blaze migrate-limits FILE.bl ...` rewrites files in place. It counts
checked promises per effect, moving a strict majority to the file and
writing exceptions. It keeps local limits where external modules or
item macros prevent a complete count. Only direct source declarations
participate in the comparison. It reparses each proposed file and
compares checked and trusted effects in function order before writing.
Conditional attributes and callback bounds keep their original scope.

## What a caller gives

Limits apply to the [definition's own effects](/compiler/src/rust/tests/effects_own.zig).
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
