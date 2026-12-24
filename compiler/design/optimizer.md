# The optimizer

How Blaze gets past LLVM and stays there. **LLVM guesses and forgets. We know and remember.**

LLVM is given code without its reasons: which references are apart, what a call may do, how long a list is, where a panic ends. It works
much of that back in each build and throws the answer away. We own the language, the packages, the optimizer and the machine
code, so we need not lose any of it. That is the only lasting lead. A better peephole is not one.

## When it is true

All three, measured in turns on one machine, and shown again for every release:

1. **Blood**: fewer cycles in every row of its benchmark, in the best run and in the median.
2. **LLVM**: from the same Blaze code, faster than `-O3` in every program, also in the half that was never used to find anything.
3. **Build time**: at most a tenth of what LLVM takes for the same code.

## State on 23 December 2026

| | |
|---|---|
| One fact store, with a reason for each fact | there: `facts.zig`, `flow.zig` |
| Scalar rules are data, each proved for all values | there: `src/learned/*.rules`, proofs in `packages/proofs` |
| Control flow is data flow: `Option`, `match` and drop flags dissolve | there: `thread.zig`, `joins.zig` |
| The front end hands over a loop with its body in it | there for `yields`: [loops](/compiler/design/loops.md) |
| **One loop form** | in part: `loop_form.zig` reads the loop, `loop_lanes.zig` runs maps and checked sums in lanes, `loop_search.zig` looks at 16 places at once. No other pass matches loops of its own shape, but for `whole_search`, which x86-64 needs until it has lanes |
| **One plan for registers, order and calls** | **no.** A value has one place for its whole life, instructions stay in the order they were written |
| **What was learned is kept** | **no.** The search finds rules, people carry them over |

## How it is built

What a function goes through, in this order:

| | How | Today |
|---|---|---|
| **Facts** | The front end writes on each value what its type proves: a range, a length, who else may reach it. A call says what it does to the world | there |
| **One graph** | The pure part of a function is a graph in which equal ways to compute a value stand side by side. Rules only add to it. The cheapest way is taken out at the end, when the cost on the machine is known. Effects and branches stay a skeleton in order | the graph is there (`pass.zig`), but it takes the first winner and runs over a whole function up to eight times in a round |
| **Work by change** | A list of what changed. Rules, facts, memory and branches look again only at what is on it, until it is empty or a budget is spent | no |
| **Loops** | What a loop does is apart from how it runs. The first is read, the second is chosen, see 1 | no |
| **Calls** | Callees first, all that do not depend on each other at once. Each leaves a summary: reads, writes, range of the result, registers. The caller needs only that. The digest of body and summaries is the key of the cache | in part |
| **Machine code** | Every build: choose, order and place in one linear walk with a table of costs. For the few functions where the time goes: a search over night, whose choices are kept and looked up, see 3 | the walk without order |

**How a rule gets in.** A search over short sequences and a model both propose. Random inputs refute the wrong ones in milliseconds. Lean proves
the rest for all values. The six programs and the held back half say what it saves in cycles. Then it is a few lines of text. All rules are
compiled into one decision tree, so the time of a build follows the size of the program and not the number of rules.

**How it stays right.** A rule needs a proof before it gets in. After every allocation, `regalloc_check.zig` follows each value through the
finished machine code. It runs in every build and shares nothing with the allocator. A change of control flow or of a loop is one of a few
transformations, each with one argument, run on random programs before and after. A choice, a cost or an order can make code slow and never
wrong, so the search may play with all of them.

What others showed: Cranelift keeps equal values in such a graph and compiles its rules into a tree. Halide keeps what a loop computes apart
from how it runs. Souper and Minotaur find rules by search and prove them. Each is one part. We know of no
compiler that has all of them, together with the language and the packages.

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
last sum fits, which says nothing of the middle. This is one argument to prove, not one for each pattern. `loop_lanes.zig` is its first case.

After a failed group the old loop gives control back. When groups keep failing, it keeps more and more turns before the next try.

Only a read that a question depends on has to come before the branch. Any other one waits until behind it, where every turn is known to
happen, so most loops read nothing ahead.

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

- Kept as text beside the compiler (`src/learned/*.rules`): a pattern, what replaces it, when it holds, and below it what it saved, in which
  programs, and the name of its proof where Lean needs one. Zig and Lean read the same lines. Review is a diff.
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
- What memory holds is asked at a place: `memory.at(place).read(object, offset, width)`. The answer is a value and the store that wrote it, or
  nothing. Nobody gets the state at the end of a block. A store that cannot be followed makes its whole object unknown from there on, for
  every pointer into it.
- A fact keeps its reason: the definition, the edge or the facts it follows from. Only what is proved or assumed can be in the store, and
  [seeing-code](/compiler/design/seeing-code.md) reads it from there.
- Loops are scheduled once, after the last inlining. Earlier the result would land in a place where it is wrong.
- A branch becomes a `select` only at the end and by cost, since a `select` hides what the branch proved.
- A phase depends on the digest of its input and never on time.
- Each rule is proved once for all values. Each pass is run before and after by the plain interpreter on random programs, with a planted
  wrong version that the test must catch.
- Winning is decided on cycles, in turns with the other program.
- A build must not get slower. One scalar pass for each change, not eight for each round, pays for what is added.

## Order

1. The form alone, as text for every loop of every program, with the reason where it is refused. Four numbers, as shares of the executed
   instructions: in innermost loops, in those that the form reads completely, in those where a schedule is possible, and where it also pays.
2. The emitter for maps and sums with checks. Done, and `checked`, `reductions`, `periodic`, `loop_egraph`,
   `autovec`, `fusion`, `scev` and `pointer_walks` are gone.
3. Ways out: searches. Done, and `byte_search` is gone. Then the lanes for x86-64, then steps of more than one element, then conditions as masks.
4. Lives that split, own conventions, order. At the same time as 1 to 3, since it touches only `codegen`.
5. The kept results. At the same time as well.
