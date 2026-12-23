# The optimizer

What the machine code of 18 small loops showed, and the shape the optimizer gets because of it.

## What costs most today, worst first

1. **`Option`, `Range` and slice iterators are never dissolved.** `next` gives a tag or a null pointer, and the caller tests
   it twice. Nothing sends the edge that made `Some` straight to the arm that wants it. `for x in xs` keeps 13 to 16
   instructions an element, where 3 to 5 do the work, and no loop pass sees a counted loop. Of 18 loops, no loop pass changed one.
2. **Straight-line blocks stay apart.** 29,731 jumps in 12,539 functions of one small program go to a block that nothing else
   enters. Each pattern that asks "in the same block" or "a loop of four blocks" then fails: the bounds check `i < n` after the
   test `i < n` survives for this reason alone.
3. **A fact dies with the pass that found it.** Three range analyses, six recognizers of a counted loop. `&T` is never null, but
   the constructor of `Some(&T)` knows that and the test for `None` does not.
4. **Five vectorizers, each for one control-flow shape**, one of them inside code generation. None takes a reduction narrower
   than a word with a check, a minimum, a loop in a loop, or a loop that can leave early.
5. **Arrays returned by value are copied two and three times**, and zeroed by a loop of words.
6. **Selection sees too little**: `cset` then `cbnz` for one `b.cond`, moves in threes at the back edge.
7. **The same scalar pass runs up to eight times for a function in a round**, and each run rebuilds dominators and constants.

## The design

**One fact store.** A fact says something of a value at a place: its range, its known bits, not a niche, aligned, less than
another value, points into an object nobody else can reach. It comes from a type (the front end writes it on the
definition), from a branch (true below that edge) or from a proof. Each keeps its **because**: the definition, the edge, or the facts it
follows from. So the rows of [seeing-code](/compiler/design/seeing-code.md) are read from this store and not worked out a second time,
and only what is `proved` or `assumed` can be in it. `facts.zig` holds them on a walk of the dominator tree and takes back what a
subtree learned. Every rewrite asks it, and none walks dominators for itself.

**What memory holds is asked at a place.** A value stays the same everywhere, a byte of memory does not. So the only question is
`memory.at(place).read(object, offset, width)`, where the place is an instruction, and the answer is a value and the store that wrote
it, or nothing. There is no call without a place, and nobody gets the state at the end of a block to read from. A store that cannot be
followed makes its whole object unknown from there on, for every pointer into it. `peval` broke both halves of this rule: it
answered a load from the state after a later store, and through an old pointer into an object it had given up on.

**Rewrites are data.** `rules.zig` stays the only place for a scalar identity: a left side, a right side of any size, a condition
over facts, a cost. Each is checked on all bytes and all conditions when it is added, and planted wrong ones must be refused.

**Control flow is data flow.** An edge into a block that decides the block's branch goes to the arm it decides. That one
transformation, with the join of blocks and the repair of values, removes `Option`, `Result`, `Range`, `match` after `match` and drop
flags. It knows no library type. A branch becomes a `select` only at the end, by cost, since a `select` hides what the branch proved.

**One loop form.** A loop is a nest of counters, a trip count, memory accesses as affine functions of the counters, reductions,
and exits. Unrolling, vectors, interchange, fusion, tiling and idioms (`memset`, a byte search, a byte sum) are schedules of
that form with one cost model. A check that can fail (overflow, a bound) is gathered over a group of iterations. When one fires, the
scalar loop runs the group again from its start and reports the first failure in program order.

**Order.** For each function, callees first: simplify to a fixed point under a budget (scalar, control flow, memory), inline.
After the last inlining: loops, once. Then `select`, layout, instructions. An early round never runs a loop pass, since the result
would be inlined into a place where it is wrong. Every phase is a function of its input's digest and never of time.

## What proves it

- Each rule: exhaustively on bytes. Each transformation of control flow or loops: random programs, run before and after by the plain
  interpreter, with a planted wrong version that the same test catches.
- Native code against the interpreter on the same programs.
- Instructions executed for each element, which a busy machine does not change, beside time.

## Slices

1. Join blocks. Facts from types and branches. Thread edges. Delete `range_iteration`, `slice_iteration`, `correlate`, `guarded`.
2. The loop form. Delete `loops.counted`, `findCountedLoop`, the matchers of `scev`, `periodic`, `reductions`, `autovec`.
3. Vectors as a schedule of it, with gathered checks. Delete the kernels.
4. Arrays by value, `memset`, `memcpy`. 5. Selection and scheduling by machine cost. 6. One scalar pass per change.
