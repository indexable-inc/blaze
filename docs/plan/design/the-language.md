---
status: plan
summary: "The Blaze language on one page: what a program says, what it leaves out, the one way to do each thing, what is refused on purpose, and what is built today."
date: 2026-12-23
phase: unstarted
---
# The language on one page

[The goal](../../philosophy.md#the-goal) says what for. This page says what the language looks like when it
is right, so that each change moves toward one design. Where another design document disagrees, this page
decides. The [extension table](../../../compiler/src/rust/extensions.md) says what the native compiler runs.

```rust
fn slow_routes(log: Path, over: Duration) -> Result<Vec<Route>, _> using dir: &Dir<ReadOnly> {
    dir.read(log)?
        .lines()
        .map(Route.parse)?
        .where(.time > over)
        .sort(-.time)
        .take(20)
}
```

This is the shape to reach, not code that runs today. It says what differs from any other program: which
file, how slow, how many. It does not say that only twenty rows need be kept while reading, that the time
can be parsed before the rest of the line, or which errors reading and parsing have. The library and the
compiler know all three.

## What a program says

1. **What happens to a value.** A parameter looks (`x: T`), changes (`mut x: T`) or keeps (`move x: T`).
   No lifetime is written. *Built.*
2. **What outside things it may touch.** Files, network, clock and memory are values handed in, by `using`
   where naming them at each call would be noise. There is no other list of permissions. *`using` is built;
   bstd is moving to it.*
3. **How it can fail.** `Result<T, _>`: the compiler works out the exact set, `A | B`. An error is a value,
   so it can be kept, sent and matched. A set is written out where others store it or build on it.
   *Sets are built, `_` is not.*
4. **What it promises.** A row such as `/ {alloc}` says that this function does nothing else. Without one the
   compiler infers it and [`blaze sig`](look-change-keep.md#7-blaze-sig) prints it. *Built, checked for each
   use.*
5. **What must hold.** `usize is 1..` in a type, and a contract where a type cannot say it. A function is
   proved when it asks to be, not when its project reaches a level. *Ranges are built, contracts are not.*

## What it leaves out

- **Visibility marks.** Items need no `pub`, and [`sealed struct`](open-and-sealed.md) reserves construction
  and field changes for the defining module and its descendants.
- **Which way to go through data.** A query says which rows, in what order. The library reads the closure
  and picks the plan. `.explain()` shows it. Files, tables, a project's errors and messages between agents
  are all rows, with the same five verbs.
- **What a callback can do.** `map` can do what its function can do, and nothing is written for that. A row
  on a generic function speaks of its own code. No variable for effects exists, because each use is checked
  with the function it was given. Only a function behind a pointer has to say its row in its type.
- **Whether a call waits.** Every function is called the same way. That it can block is an effect to ask
  for or forbid, not a second kind of function.
- **What a derive writes.** One generic function over the fields of a type replaces the macro.

## Numbers

`+` gives the right number or stops the program, in every build. It never wraps. So `n += 1` is
ordinary code whose row has `panic`. It is an error in two cases only: the compiler can show that it
always overflows, or the function promised not to panic. Then the message offers the forms that say what
should happen: `checked_add`, `wrapping_add`, a wider type or a range.

An error at each sum that nobody proved is wrong for a model. It costs a retry on correct code, and the
usual answer, a wrapping form, is worse than stopping. When a range is known, the check goes away and the
loop can be vectorized. That is a reason to give the range, not a duty.

## Many agents, one machine

- Each agent has a session of its own. Two that share variables race.
- What they share are tables that only grow, with typed rows. To send is to add a row. To subscribe is to
  keep a query open: `builds.where(.failed).watch()`. *Not built.*
- A reader keeps its own place, so one that restarts misses nothing and a slow one holds nobody up.
- A channel is handed in like a directory. Who does not hold it cannot read it, or learn that it exists.
- Live work is an actor with an inbox. What has to outlast it is in a table.
- The same query asks the compiler: `callers("parse").watch()` says when somebody starts to call it.

## Left out on purpose

| not added | because |
|---|---|
| `x \|> f` | `x.f()` says it, and a second way must be chosen between each time |
| `x.match { .. }` | the same: `match x { .. }` is what models write |
| `fails { A, B }` beside `Result` | an error that cannot be stored needs a second form to store it |
| variables for effects | see above: checking each use needs none |
| levels of verification for a project | one function is worth proving long before its project is |
| `async` as a kind of function | it splits every library in two |
| a faster, longer spelling of anything | the optimizer has to learn the normal one |

## Hard cases, decided

- **Code that nobody can see**, such as C or a function pointer without a row, can do everything.
- **A closure that holds a capability** has it. Who gives such a closure away gives the capability away, and
  its type says so.
- **Old Rust can reach the system by itself.** The sandbox holds it, never the type system alone.
- **A new effect or error deep down** breaks the callers that promised its absence or listed the cases. It
  passes through the others in silence.
- **Too careful is wrong as well.** A pure call that counts as impure stops an optimization and says
  nothing. So `.explain()` names the reason, and each such reason is a bug to fix.
- **An answer that depends on order** says so: a sort is stable, and rows without a sort have no order that
  a program may rely on.
