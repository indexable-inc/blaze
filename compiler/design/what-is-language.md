# What belongs in the language

The language gives what a library cannot. All else is a library that anyone could have written, and that anyone may replace.

A library can do it when the language has these four: **claims** with a state, **effects** with capabilities, **code as a
value** (`code(f)`) and **sealed types**.

| Wish | Where | What it uses |
|---|---|---|
| Find a body for a specification, keep several, take the fastest proven one | library | claims, `code(f)`, passing an implementation by name |
| Say where data may go: secret, not trusted | library: `Secret<T>`, `Untrusted<T>` | sealed types, and the capability to open them. The compiler adds one query: what reaches this output. |
| Compute again only what changed | library, next to `grad` | `code(f)` in, `code` out |
| A bound on the cost | claims over counters | see below |
| Why has this value come out | the session | a recorded run, played again. It costs nothing until someone asks. |
| Ask a model | library, a package like any other | a function that needs the network. No syntax, no type and no effect of its own. |

**No service, product or kind of model is ever named in the language.** A model is one way to compute an answer over a wire. What
matters about it is what matters about each such call: which capability it needs, that the answer is not trusted, that it may fail,
what it may spend, and that a recorded run plays it again.

## Cost

Only what is counted can be claimed: steps, calls, allocations, bytes sent. Time depends on the machine, so it is measured and
never proven.

- A bound is over the sizes of the arguments: `ensures steps <= 3 * xs.len()`. A counter exists for the proof and not at run time.
- A function that takes a function has the cost of that one in its bound: `xs.len() * cost(f)`.
- A push is cheap over many calls and dear in one. A bound says which: for each call, or for all calls on a value together.
- Work and longest chain are two numbers when things run at the same time.
- Waiting for others is no step. It has a limit in time, which is a capability.
- A bound may be wrong by a constant when the compiler changes, so it is given in the source's steps, not in instructions.
- A loop until an answer converges has no bound that can be proven. Then the bound is a limit that stops it.
