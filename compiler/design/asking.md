# Asking the caller

Only the first use is written, `for` over a function that yields: see [loops](/compiler/design/loops.md#what-there-is). State on 23 December 2026.

A function often needs something that only its caller can decide: what to do with the next value, where memory comes from, what time it is, whether an error
is the end. Blaze has a separate mechanism for each. They are one:

**A function asks. The nearest caller that answers it runs its answer in place, and then either goes on in the function or leaves it.**

| A function asks | Today | Answered by | Goes on? |
|---|---|---|---|
| "do something with this value" | `Iterator::next`, turned inside out | the body of a `for` | yes, or leaves with `break` |
| "this failed" | `Result` and `?` | `match`, or `?` further up | never |
| "I need memory" | `using alloc` | the owner of the memory | yes |
| "what time is it", "a random number", "read this file" | a capability in a parameter | the program, or a test with its own clock | yes |
| "may I call this" | `#[blaze::intercept]` | a recorder, a limit, a fake | yes |
| "this is wrong, end the task" | a panic | the scope of the task | never |

What a function asks for is its row of [effects](effects.md), which the compiler infers and `sig` shows. An answer takes the effect out of the row, so a function that calls a walk and
answers it is as pure as one that has the loop inside. A function like `map` need not mention the effects of what it is given.

## Why it costs nothing

Three limits make this simpler than effect handlers elsewhere:

1. **An answer comes at most once, and at once.** It runs on top of the asking function and returns into it or leaves it. Nobody can keep the rest of the function for later. So no stack is
   copied and nothing is allocated.
2. **Who answers is decided when the program is compiled.** Each answer is a hidden parameter with a type of its own, so a question is a direct call, or the code itself in its
   place. No table is searched while the program runs.
3. **An answer is given to one call and is seen there.** A `for` answers the walk it names. A `yield` in its body belongs to the function around the `for`. So an answer cannot catch by accident what a
   function deep below asked of somebody else.

Leaving a function ends its owned values in the usual order, for a `break` as for an error. So there is one path for cleanup and not four.

Whoever does need the rest for later says so: `walk.steps()` makes a walk a value that remembers its place, and a [task](effects.md#waiting-and-cancellation) waits on a stack of its own.

## What stays as it is

- `for`, `?`, `match` and calls keep their form. This is one mechanism below, not one syntax above: a reader still sees at each place which question it is.
- **An error stays a value.** `Result` can be stored, compared and sent. Only the way up through `?` may use this mechanism, if it measures faster than the test after each call.
- Rights stay values that somebody hands over. An answer cannot grant what its owner does not hold.

## Order

1. `yields`, built as the general question with one kind of answer. No part of it may know that it is about loops.
2. `using alloc` on the same path. Delete the older one when all its tests pass on it.
3. Interception, and the clock, chance and files that a test supplies.
4. `?`, measured against today on the parsers of the comparison with Blood.

Each step deletes the mechanism that it replaces, or it is not done.
