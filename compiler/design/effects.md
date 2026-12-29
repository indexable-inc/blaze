# Effects and limits

In blaze-2027, an unannotated function has the effects of its body.
`blaze sig` and `project.sig` show the inferred row. A question mark means
that the compiler cannot tell what a call does.

## Say the promise once

In `package.bl`, `limit: [panic, alloc, block]` forbids
those effects across all targets. An inner attribute adds limits to a
module and its descendants. This includes private functions, methods and
tests. Tests may still report results through inherited I/O limits.
Foreign declarations describe code elsewhere. The generated test
runner has its own effects. The derives of the compiler write `may` with every
effect on the functions that they make, so the limit does not cover those. A
function of the module that calls one still has to keep it. What a procedural
derive or `macro_rules!` makes keeps the limit, unless it writes `may` too.

```rust
#![blaze::limit(alloc, block)]

fn next(x: u32) -> u32 { x.wrapping_add(1) }

#[blaze::may(block)]
fn wait() { wait_for_input() }

#[blaze::limit(panic)]
fn double(x: u32) -> u32 { x.wrapping_mul(2) }
```

In `.bl` files a function says it [after its types](/compiler/design/signature.md): `fn wait() may block` and
`fn double(x: u32) -> u32 never panic`. A reason for trust still needs the attribute.

`may` removes only inherited limits. A local promise and a written
positive row still apply. Callers see the actual effects of an exception.
A checked promise also takes precedence over a trusted one, such as
`#[blaze::limit(alloc, trusted = "the foreign routine uses stack storage")]`.

The same list accepts `panic`, `alloc`, `block`, `diverge`, `io`, `suspend`,
`positions`, `unbounded` and `state`. A broken limit reports its source
and the shortest path to the operation.

Inline assembly counts as anything, unless its instructions tell more. On
x86-64, those that only move registers have no effect, and those that ask the
processor too have `state`. Where the instructions do not tell, the author can: with
`options(pure, nomem)` the outputs come from the inputs alone, and the block
has no effect. That word is not taken for a block that names a
function or a static, in its text or as `sym`, nor for one that may unwind. A
question about what a program may reach still names a block that has only the
word of its author, since nobody checks it.

Open: a generic function with a row passes a closure of its own to a function
whose promise is trusted. If the closure breaks the row, only a caller with
a row reports it. The definition has to be checked with that closure in it.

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
that wrote it, also when a method that the caller chose calls it. Trust covers
the function's own code only.

A pointer or a `dyn` has forgotten its type, so a call through one cannot name
what runs. That call has the effect `given`: it can do what it was handed can
do. Whoever turns a function into a pointer, or a value into a `dyn`, has the
effects of all that a call through it can reach: each method of the trait and
the end of the value. So nothing is lost, and `Formatter` needs no special
trust. A crate that is `sans_io` can print into what it was handed. It cannot
make a `dyn Write` of a file.

`sans_io` and the limit of a package accept `given`. A row, `pure` and the row
of a callback do not unless they list it. Whoever moves, merges, remembers or
skips a call must take `given` for anything. The value behind the pointer can
change between two calls, and the row of its maker is somewhere else.

A constant or a static that holds a function counts for whoever uses it, since
the compiler made it. In a generic definition the body of the constant says
which functions those are, so what the caller's type puts in a table stays the
caller's. A pointer made of plain bits by `transmute` counts as anything there.
A cast of the memory around a pointer is not seen, and has `state` only. A call
through a `pure fn` has no effect.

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

## Intercepting trait calls

Put `#[blaze::intercept(Meter)]` on a plain trait in a Blaze edition.
The wrapper supplies one generic function for tracing, access control or
answer substitution. For example, given

```rust
#[blaze::intercept(Meter)]
trait Gauge { fn sample(&mut self, offset: i32) -> i32; }
```

the implementation for `Meter<T>` where `T: Gauge` calls
`Meter::intercept(self, "app::Gauge::sample", (offset,), |t, args| T::sample(t, args.0))`
in the root of crate `app`.
For a mutable receiver the last argument can have the bound
`F: FnOnce(&mut T, Q) -> R`. A shared receiver can use `&T`.
The provider runs only if the wrapper invokes that argument. Default
methods cross this boundary once. Calls inside the provider stay inside.

Use a trait with no supertraits or trait parameters, borrowed receivers
and named arguments. The wrapper must support every argument tuple and
result. Calls outside this trait, including direct foreign calls, remain
outside the recording. The method label includes the enclosing module path.

## Waiting and cancellation

The `block` effect includes calls that can give up the current worker. Blaze 2027
checks a direct Rust async call against the output of the declared future.
The compiler passes the future to the `wait_future` language item with its
concrete input and output types. The hosted implementation currently requires
the [tasks package](/packages/tasks/src/scope.bl). A Rust function returning
a future as ordinary data keeps that return type.

In a hosted scope, `all` returns results in spawn order. `first` cancels its
siblings and waits for them to return. `wait` checks cancellation before each
poll, including the poll after a wake. The stack stays on its original thread
so values held across waits need not move. Outside a scope the calling thread
parks. A foreign call promising an arbitrary T cannot manufacture a cancellation
error. The current bridge waits for that call to finish. Use a fallible wait
when an owner must be able to stop the operation.

The scope asks `Order::choose` for a position in the ready queue before each
normal dispatch. A recording can store the chosen spawn index. Playback finds
its position among the ready indices. An invalid choice cancels the scope and
drains it in FIFO order. The hosted driver takes the same controller through
`Runtime::with_order` and reports schedule failures through `finish`. The separate
runtime package's worker pool still makes its own decisions.

To measure idle stacks, call `blaze_tasks::scope::idle_100k()` in a fresh
process. The last job samples peak resident bytes after every preceding job
suspended. A complete run returns 100000 cancelled waits and the reading.
Compare against the same executable without starting the scope.
