# The fastest code, from safe code

**If the best machine code for a task cannot be reached from short, safe Blaze, that is a bug in Blaze.** Not in the program, and not a
reason for `unsafe`, for assembly or for a second and uglier way to write it. The bug is one of three:

- **Language**: the program knows a fact that it cannot say.
- **Optimizer**: the fact is there and is not used.
- **Package**: the algorithm is missing.

Our own packages show where we are. On 23 December 2026 they held 7,982 uses of `unsafe` in 684 files, 632 lines that pick vector
instructions or a kind of processor, 92 of assembly and 2,405 orders to inline or not to. Many talk to an operating system. The rest are such bugs.

## Where it is not true yet

| Safe code loses here | Who must change | What makes it true |
|---|---|---|
| Initial stores are overwritten before any read | optimizer | remove only stores whose bytes are all overwritten before any observer, including on paths through calls |
| A producer fills fresh storage or stops early | package | [guard the written prefix](/compiler/design/fresh-storage.md) and publish only initialized values |
| An index is checked although it cannot be wrong | both | an index belongs to its list, ranges in types, and checks that move out of the loop |
| Lists with links both ways, graphs, trees with parents | language | links are indexes of a pool that nobody can mix up. No count, no check |
| A check for overflow keeps a loop from becoming vectors | optimizer | ask once whether the sum before a group is so small that no turn of the group can go past the end, and else let the old loop do these turns (`ir/opt/loop_lanes.zig`) |
| Shuffles, masks, carry chains, multiplication without carry, AES | package and optimizer | each instruction is a safe function with a meaning written in Blaze. The optimizer also finds it from the plain form |
| Vectors as wide as the machine that runs it | both | the width is no number in the source. One body, compiled for each machine, chosen once |
| A `for` asks for each value and unwraps the answer | language | [the collection runs the body](/compiler/design/loops.md) |
| Loops that end early: search, parse, compare | both | reading ahead is allowed where it cannot fault, and a text says that some bytes after it may be read |
| Interpreters and state machines | both | [last calls](/compiler/design/lastcall.md) can reuse the frame when no caller storage or cleanup remains live. Keep state in registers where it fits |
| One buffer grows, one list turns into another | optimizer | the last use hands over its memory |
| Many small values that end together | both | a block owns them and frees them at once |
| Hot and cold fields in one row, flags in the spare bits of a pointer | optimizer | nobody sees the layout, so the compiler picks it from the use |
| Reading while another writes, without a lock | package | sealed protocols publish with release and acquire. A sequence lock can copy initialized atomic bytes (relaxed on both sides) and validate before decoding. Discarding a racing plain read cannot make it valid |
| Counts that go up and down for a value that is only lent | package | a scoped task borrows its input through the join. An owned count may be observable, so never erase it just because the task finishes early |
| Sums of floats, multiply and add in one step | language | the sum says that its order is free, or how much error is fine |
| A function that is chosen while it runs | both | compile it for the value that came, see [any function](/compiler/design/call-any-function.md) |
| Code for secrets has no branch on them | language | `Secret<T>` keeps that down to the last instruction, and the checker looks at the output |
| Cache misses in large tables | package | lookups in groups that fetch ahead. Fetching ahead is a hint, so it is safe |
| Walks over several arrays, blocks for the cache | optimizer | loops may be joined, split and turned where no order is seen |
| Calls into the system | language | read the header, state its contract once, and every call is safe |
| The last tenth: order and registers | optimizer | search for better code in the hot few hundred instructions, each result proven equal |

## How we find the next one

The table is a guess until something measures it.

1. **A race with the best.** For each kind of work, the best code that anyone has written, in any language, against the short safe Blaze one. The
   distance is a number that may only fall. A new best from outside opens the bug again.
2. **A search for better.** For small hot functions a search looks for shorter or faster code with the same meaning. Each find is a missing
   rule, and the rule is added and not the one function.
3. **Every `unsafe` names its reason**: talks to the system, or a line of the table. The second kind may only get rarer.
4. **A model writes it plainly.** What a model writes at the first try is what must be fast. If it has to know a trick, the trick belongs in the optimizer.

"Best" is for a stated machine and input, and includes the memory it uses. Nobody can prove that no faster code exists for a large program.
So the claim is weaker and can be tested: nobody has shown us better code that we cannot reach.
