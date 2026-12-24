# The optimizer

How Blaze gets past LLVM and stays there. **LLVM guesses and forgets. We know and remember.**

LLVM is given code without its reasons: which references are apart, what a call may do, how long a list is, where a panic ends. It works
much of that back, for one file at a time, and throws the answer away. We own the language, the packages, the optimizer and the machine
code, so we need not lose any of it. That is the only lasting lead. A better peephole is not one.

## When it is true

All three, measured in turns on one machine, and shown again for every release:

1. **Blood**: fewer cycles in every row of its benchmark, in the best run and in the median.
2. **LLVM**: from the same Blaze code, faster than `-O3` in every program, also in the half that was never used to find anything.
3. **Build time**: at most a tenth of what LLVM takes for the same code.

## State on 23 December 2026

| | |
|---|---|
| One fact store, with a reason for each fact | done: `facts.zig`, `flow.zig` |
| Control flow is data flow: `Option`, `match` and drop flags dissolve | done: `thread.zig`, `joins.zig` |
| Scalar rules are data, each proved for all values | done: `rules.zig`, `vector_rules.zig`, proofs in `packages/proofs` |
| The front end hands over a loop with its body in it | done: [loops](/compiler/design/loops.md) |
| **One loop form** | **no.** Eight files each match loops of their own shape, about 7,000 lines, and none takes an ordinary loop |
| **One plan for registers, order and calls** | **no.** A value has one place for its whole life, instructions stay in the order they were written |
| **What was learned is kept** | **no.** The search finds rules, people carry them over |

## 1. One loop form

`Form.of(loop)` reads a loop and changes nothing. It is the only place that knows what a loop looks like.

- **Counters**: start, step and the number of turns, as values or bounds from the fact store.
- **Accesses**: the object, the index as a sum of counters, the width, read or write. Two objects are apart because the type says so
  (`mut` is alone), or one comparison before the loop asks.
- **What is carried**: a sum, a minimum, a last value, or a chain where each turn needs the one before.
- **Ways out**: the count, a check that ends in a panic, or something found.
- **What a turn does to the world**, from its effects.

A **schedule** says how the turns run: how many at once, in lanes or side by side, where the checks are asked. One emitter writes it, and
one cost table for the machine picks it. Unrolling, vectors, a byte search, `memset` and a sum with a check are schedules, not passes.

**The rule that makes all of them right.** A group of turns first computes and writes nothing. Then one branch asks whether a turn might
have left the loop. If surely none did, the group writes. If one might have, its results are thrown away and the old loop runs these turns
again, one by one. So the old loop stays in the program and finds the first failure in the order that was written. A wrong "might" costs
time and nothing else, so the question may be a simple one: the sum so far and the sum of the sizes of what is added fit, and not that the
last sum fits, which says nothing of the middle. This is one argument to prove, not one for each pattern. `checked.zig` is its first case.

After a failed group the old loop gives control back. When groups keep failing, it keeps more and more turns before the next try.

A group may read ahead for one of two reasons, named for each access: a type says that the bytes are there, or they lie in the same aligned
16 bytes as one that is proved readable. A sum of floats keeps its order unless the program frees it.

## 2. One plan for the machine

Registers, the order of instructions and the way a function is called are one question with one cost, counted in cycles of a named machine.

- A value may live in different places at different times. A hot loop does not pay for a cold path.
- **No fixed calling convention between our own functions.** Each function says which registers it takes, gives back and destroys, so small
  results, numbers and floats stay where they are. Only a call from or to the outside follows the system.
- The order follows what the machine can do at once, from measured numbers.

## 3. The compiler remembers

A build has milliseconds. A search has all night. So the search runs apart, and the build looks up what it found.

- Kept as text beside the compiler: a pattern, what replaces it, the name of its proof, and the cycles it saved. Review is a diff.
- A choice for a hot function (a schedule, an order, what to inline) is kept the same way, with the shape it is for. A choice can only be
  slow and never wrong, so it needs a measurement and no proof.
- Half of the programs are never used to find anything. They say whether it was learned or only memorized.

## 4. The best algorithm, once, in a package

No optimizer turns a byte loop into a better way to unpack gzip. That is written once, in short safe Blaze, and every program gets it. If it
cannot be written so without loss, that is [a bug](/compiler/design/fastest-from-safe.md) of sections 1 to 3.

## 5. The compiler owns the layout

Nobody can see how a private value lies in memory. So fields that are read together lie together, a list of records may become a list for each
field, and a flag goes into spare bits. This comes after 1 and 2, since they say what is read together.

## Rules

- **No new recognizer.** A loop that is slow is a gap in the form or in the schedule. Each step deletes the files that it replaces.
- What memory holds is asked at a place: `memory.at(place).read(object, offset, width)`. Nobody gets the state at the end of a block.
- A fact keeps its reason. Only what is proved or assumed can be in the store.
- Each rule is proved once for all values. Each pass is run before and after by the plain interpreter on random programs, with a planted
  wrong version that the test must catch.
- Winning is decided on cycles, in turns with the other program.
- A build must not get slower. One scalar pass for each change, not eight for each round, pays for what is added.

## Order

1. The form alone, as text for every loop of every program, with the reason where it is refused. Four numbers, as shares of the executed
   instructions: in innermost loops, in those that the form reads completely, in those where a schedule is possible, and where it also pays.
2. The emitter for maps and sums with checks. Delete `checked`, `reductions`, `autovec`.
3. Ways out: searches. Delete `byte_search`, `loop_egraph`, `fusion`. Then conditions as masks, then `periodic` and `scev`.
4. Lives that split, own conventions, order. At the same time as 1 to 3, since it touches only `codegen`.
5. The kept results. At the same time as well.
