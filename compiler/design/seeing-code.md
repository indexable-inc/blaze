# Written, meant, became

A function exists three times, and today only the first can be read.

| | What it is | Example |
|---|---|---|
| **written** | the definition, as somebody put it down | `t = t + x` |
| **meant** | the same with nothing left out | `t` is a `u64`, `+` stops on overflow, `xs` ends after the loop |
| **became** | what the machine runs | four lanes at once, one check after the loop, the call is gone |

They differ, and the difference is where mistakes and lost speed are. So all three are data in the [code store](/compiler/design/code-store.md).

## One table

```
fact(definition, place, kind, value, known, because)
```

- **place** is a node of the syntax tree and not a line. It survives an edit elsewhere.
- **kind** is a type of its own, with a value of its own type: a query over ranges compares numbers and not text.
- **known** is a state of [certainty](/compiler/design/certainty.md), or `measured` with the run it comes from.
- **because** names the facts that it follows from. "Why" is a walk along it.
- A fact can depend on what the type parameters are, on the machine and on the options. Then these are part of its key.

| About | Kinds |
|---|---|
| values | type, range, where it ends, who looks at it until when, copied or passed on, moved into what |
| calls | which function in the end, how each argument is passed, what was handed over without being written, what it may do, how it can fail |
| checks | which are left, which are gone, and the statement that decided |
| memory | what is allocated, where, how much, the layout of each type |
| machine | inlined into, how many at once, instructions, time and misses where it was run |
| people and time | who wrote it, for what, what tested it, when a fact changed |

A fact is found when somebody asks, and kept under the digest of what it was found from. A package can add a kind: a function
from [code](/compiler/design/builds.md) to rows. Ours have no other rights.

## Views

A view is a query with a way to print it. It is made, never stored.

```
total.show()                    what was written
total.show(.meant)              everything said: this is Blaze too, compiles, and means the same
total.show(.became)             after the optimizer, for this machine
total.show(.ends, .checks)      what was written, with these facts beside it
```

A fact beside the text cannot be taken for text, by eye or by a parser:

```
fn total(xs: [u64]) -> u64 {
    let mut t = 0              ‹u64›
    for x in xs {              ‹4 at once›
        t = t + x              ‹overflow: one check after the loop›
    }
    t
}
```

An edit made in a view is an edit of the definition. Pasting facts back does nothing. An edit of a fact is a request:
`‹u64›` to `‹u32›` writes the type down, `‹4 at once›` cannot be written and the answer says what would have to be true.

## What nobody expected

`total.surprises()`: where `became` or `meant` is not what the text leads one to think. A large copy, a lock held longer than its last
use, a check inside a hot loop, a call that could not be resolved, an allocation for each row, an error that is dropped. Ranked by what it costs.
Each is a query that anybody could have written, so the list grows by adding queries.

## Questions over everything

```
project.functions.where(.allocates and .in_loop).sort(-.time).take(10)
project.calls.where(.to == fs.write and not .handled)
main.facts - yesterday.facts                      what became different, by meaning
branch.facts(.checks) - main.facts(.checks)       this change brought back three checks
```

The last form is the review: a change is shown by what it changes in `meant` and `became`, and a change that alters neither is only spelling.
Questions that follow a chain (who can reach the network through this, what would have to be checked again) are recursive rules in
the same language. A question can stay open: then the answer changes as the code does.
