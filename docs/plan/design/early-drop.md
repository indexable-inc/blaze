---
status: plan
phase: unstarted
summary: "Release storage after its last use when the destructor has no observable effect beyond freeing memory."
date: 2026-11-10
---
# Early drop

## 1. Which values

Keep the scope of guards and shared owners. Other code can observe an unlock or
a changed reference count. A composite without its own destructor can end early
only when all its fields can. Classify generic bodies once, keeping unknown types
scoped so that substitution cannot change borrow checking.

Require a declaration on custom destructors. Check that teardown only frees
storage and ends eligible fields, without unwinding. Inferring that promise
would let a new log statement in a destructor break downstream borrow checks.
A scoped opt-out also applies to every enclosing value.

## 2. Where

Insert a drop before borrow checking on each normal edge after the last use of
the local and every value that could hold a borrow of it. Follow borrows through
moves, calls, returned values and captures. Count a scoped destructor as a use.
Keep values live around loop back edges and treat branch exits independently.

Leave scope and unwind drops in place for [drop elaboration](../../../compiler/src/rust/flow/drops/mod.zig)
to handle conditional initialization and partial moves. If several locals die on
one edge, keep the order their scopes prescribe, innermost and last declared first.

Preserve the original scope if a pointer can escape the loan analysis. This includes
raw pointers hidden inside other values, casts to integers, transmutation and inline
assembly. A move must carry this restriction with it.

## 3. What can observe it

Allowed to differ: allocation counters, `GlobalAlloc` hooks and heap profilers see frees
earlier (a custom `#[global_allocator]` is ambient, as in Rust); a freed address may be reused
sooner; peak memory; a debugger sees the value gone. Not affected: `size_of_val`,
`mem::forget`, `ManuallyDrop`, `Rc`/`Arc` counts, what a scoped destructor does.

## 4. The lint

`blaze::unused_guard` (`blaze::edition`): `let _ = expr;` of a scoped type drops it at once,
which is almost never meant. Fix: `let _guard = `.
