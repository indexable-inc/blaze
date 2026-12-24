# The language on one page

[The goal](/packages/site-web/philosophy/philosophy.md#the-goal) says what for. This page says what the language looks like when it
is right, so that each change moves toward one design. Where another design document disagrees, this page
decides. The [extension table](/compiler/src/rust/extensions.md) says what the native compiler runs.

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

1. **Which capabilities it needs.** Move packages to explicit grants passed by `using`.
2. **How it can fail.** Infer the exact error set in `Result<T, _>`. Write it out where others store it or build on it.
3. **What must hold.** Use contracts where types cannot express a condition. Ask for proof per function.

## Types

A type is a value that is known early or late: where it is written, where a function is used, or while the program runs. All three have the
same names and patterns. A match turns a late type into an early one, and a function that asks what its `T` is has the effect `reflect`.
See [one kind of type](/compiler/design/types-are-values.md).

## What it leaves out

- **Visibility marks.** Items need no `pub`, and [`sealed struct`](/compiler/src/rust/body/sealed.zig) reserves construction
  and field changes for the defining module and its descendants.
- **Which way to go through data.** A query says which rows, in what order. The library reads the closure
  and picks the plan. `.explain()` shows it. Files, tables, a project's errors and messages between agents
  are all rows, with the same five verbs.
- **What a callback can do.** `map` can do what its function can do, and nothing is written for that. A row
  on a generic function speaks of its own code. No variable for effects exists, because each use is checked
  with the function it was given. A call through a pointer or a `dyn` is `given`, and whoever made that has its effects.
- **Whether a call waits.** Every function is called the same way. That it can block is an effect to ask
  for or forbid, not a second kind of function.
  A Blaze caller writes `let n = socket.read(buf)?;` even when Rust declares the method
  `async fn read`. The call waits for the output. A Rust caller sees a Blaze function as an
  ordinary blocking function. Calling it on an executor worker can hold that worker until it returns.
  See [waiting and cancellation](/compiler/design/effects.md#waiting-and-cancellation).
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
  keep a query open: `builds.where(.failed).watch()`.
- A reader keeps its own place, so one that restarts misses nothing and a slow one holds nobody up.
- A channel is handed in like a directory. Who does not hold it cannot read it, or learn that it exists.
- Live work is an actor with an inbox. What has to outlast it is in a table.
- The same query asks the compiler: `callers("parse").watch()` says when somebody starts to call it.

## Left out on purpose

| not added | because |
|---|---|
| `x \|> f` | `x.f()` says it, and a second way must be chosen between each time |
| `x.match { .. }` | the same: `match x { .. }` says it |
| `fails { A, B }` beside `Result` | an error that cannot be stored needs a second form to store it |
| variables for effects | see above: checking each use needs none |
| levels of verification for a project | one function is worth proving long before its project is |
| `async` as a kind of function | it splits every library in two |
| a faster, longer spelling of anything | the optimizer has to learn the normal one |

## Hard cases, decided

- **Code that nobody can see**, such as C, can do everything.
- **A closure that holds a capability** has it. Who gives such a closure away gives the capability away, and
  its type says so.
- **Old Rust can reach the system by itself.** The sandbox holds it, never the type system alone.
- **A new effect or error deep down** breaks the callers that promised its absence or listed the cases. It
  passes through the others in silence.
- **Too careful is wrong as well.** A pure call that counts as impure stops an optimization and says
  nothing. So `.explain()` names the reason, and each such reason is a bug to fix.
- **An answer that depends on order** says so: a sort is stable, and rows without a sort have no order that
  a program may rely on.
