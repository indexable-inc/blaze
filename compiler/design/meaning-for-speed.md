# What a program should say so that it can be fast

The optimizer may do only what cannot be noticed. So the language should fix little that nobody
asked for, and let a program state facts that no analysis finds. The first four are worth the most.

1. **Nobody sees the layout.** The order of fields, the split of a table into columns, and hot fields
   apart from cold ones are the compiler's choice, taken from how the program reads them. `layout(c)` fixes
   it where bytes leave the program. `Vec<Row>` then becomes columns where a loop reads two of twenty fields.
2. **Order is said only where it matters.** A query, a `sum` or an unordered loop has no order, so it can run in
   vectors and on many cores. A sum of floats says whether it may be regrouped.
3. **Laws.** `merge` is associative, `encode` then `decode` gives the same back. A law is a function that returns
   `bool`. Blaze looks for an input that breaks it, a proof removes the doubt, and the optimizer uses only
   proven ones. Laws allow parallel reduction, incremental views and dropped work.
4. **Ranges and sizes in types.** `n is ..=1024` removes checks, narrows numbers and bounds a loop.
5. **Memory that ends together.** A block with one allocator frees nothing one by one, and what does not leave a function needs no heap.
6. **Effects.** A pure call can be shared, moved out of a loop, run at compile time or remembered.
7. **Borrows.** Two `&mut` never overlap. All passes must be told, down to the vectorizer.

A fact is one of three: proven, checked when it runs, or not used. An unproven claim never changes the code.

## What survives to machine code

Read down each column. A dash keeps the fact on surviving definitions without using it.
Call proofs belong to a batch. The next batch infers them again from the new bodies.

| Stage or pass | Exclusive | Frozen bytes | Pure | Cannot panic | Non-null and aligned |
|---|---|---|---|---|---|
| Rust body → ABI words | restricted loans | primitive or Freeze | unknown | unknown | reference data word |
| effects, driver | promotion candidate | — | infer | infer safe to skip | — |
| inliner | scope per call | scope per call | rederive | drop leaf pads on no unwind | scoped copy |
| memory_ssa, dse | separate writes | — | skip call | require safe return | — |
| sroa, mem2reg | promote direct inputs | — | — | — | — |
| pass, scalar, gvn | — | — | share | require safe return | fold null and mask |
| licm | hoist loads | hoist loads | hoist calls | require safe return | — |
| autovec | prove independence | — | — | — | — |
| fusion, reductions | copy inputs | copy inputs | — | — | copy inputs |
| dce_layout | — | — | delete | require safe return | — |
| specialize | drop on constant | drop on constant | rederive | rederive | drop on constant |
| validate, poly_dedup, cache, pack | check or key | check or key | batch key | batch key | check or key |
| cfg, dom, call_graph, devirt, profile, prune, remap, rewrite | — | — | — | — | — |
| bit_count, const_fold, fast_math, loop_egraph, loop_tree, periodic, rules, scev, store_forward, terminal_slot | — | — | — | — | — |
| Native emission | vector accesses | preheader load | one call | fewer calls | constant |

The borrow checker excludes competing accesses during a mutable loan. Lowering certifies
only simple scalar, array and slice signatures without opaque uses. Inlined copies compare
only within one call. The vectorizer consumes this proof before rebuilding the scalar tail.
An unknown pair means `overlap`. A raw alias used to violate exclusivity is invalid.

A shared loan forbids writes to Freeze bytes, including writes through unsafe pointers.
Interior mutability loses this proof. Loop motion uses only mandatory reads inside the
known prefix of an entry argument. Reference validity rules out null and misalignment
even for empty slices. It gives no permission to read them. Raw pointers get neither fact.

A direct, closed SSA body supplies the effect proof. An `indirect` call or `opaque`
operation such as assembly stops it. No unwind alone still allows division traps and
infinite loops. Sharing, moving and skipping calls here also require a terminating body
without traps or memory effects. A remaining bounds `check` keeps its failure path.

What stopped the optimizer is a row with a [fix](/compiler/design/fixes.md#speed-is-a-fix-too).

### How a proof gets there

Three carriers, and no fourth. None is a new field of a function, so inlining, cloning, hashing and the packs keep them.

| What it says | Where it stands | Example |
|---|---|---|
| who else may use the memory behind a pointer | on the parameter, and on the copy that inlining leaves of it (`ssa.Borrow`) | `&mut T`, a frozen `&T` |
| what one word can be | on a copy of the word (`ssa.Known`) | a reference is not null, the tag of an enum with three variants is below 3 |
| how two words compare | a branch on the ordinary comparison, whose other side is a trap marked `ssa.proved_away` | the result of `#[blaze::ensures(\|out\| *out <= s.len())] fn run(s: &[u8]) -> usize` |

The third needs no pass to know it. A pass that does not know the mark sees a check and is right. The later check that asks
the same goes away as the second of two equal checks. When inlining has ended, `cfg.trust` takes the branch out, so the
statement costs nothing. A build that looks for undefined behavior tests it instead.

Only what is proved goes this way. A condition that was tried on samples keeps its check. `assert_unchecked` is a claim of
its author: the optimizer learns nothing from it, so nothing tests it either, except in a build that looks for undefined
behavior.

The front end proves without a word from the author:

- An index, a sum or a division after the test that makes it safe.
- `s.len() * 2 + 1` for `s: &[u8]`: a reference leads to at most `isize::MAX` bytes. Not so for `&[()]` or `&[T]`.
- `table[kind as usize]` for an enum whose variants count from zero and a table with one entry for each.

A package in an older edition gets the first of these in an optimized build, and the conditions that it states. The proof
refuses nothing there: a check that may fail stays. Where such an edition lets a sum wrap or takes a shift by its
distance modulo the width, the proof says nothing of the result unless it fits.
What it takes from the source, and why each holds without the newer rules, stands at `spares` in
[the range proof](/compiler/src/rust/flow/range/mod.zig).

A computation whose arguments are all constants belongs in `const { .. }`. It then runs while compiling, and no function
around it can panic because of it.

## Where layout is visible

The [layout query](/compiler/src/rust/layout/query.zig) still gives one canonical answer
per type. [Records](/compiler/src/rust/layout/mod.zig) keep offsets indexed by declaration.
The usual order ranks fields by effective alignment and niche space, breaking ties by
declaration. A possibly unsized tail stays last. C and integer representations suppress
sorting. Packing caps alignment. [Enums](/compiler/src/rust/layout/variants.zig) can omit a
tag for a single present variant. Otherwise a tag in unused values of the largest payload
wins if smaller, or at equal size if it leaves more unused values. C and integer
representations keep a direct tag. [Indexing](/compiler/src/rust/code/arrays.zig) uses the
canonical element size as stride, including padding.

Changing that answer from a late scan of uses would be unsound. A representation promise
can cross a foreign boundary. A field pointer exposes its distance from another pointer.
An offset can already be a constant, a transmute can have become a cast, and a byte view
can come from a blanket implementation of [Flat](/packages/flat/src/extended.bl).
None of these requires a surviving named operation at the point where loops are visible.

So the choice belongs in front: [the compiler owns the layout](/compiler/design/optimizer.md#5-the-compiler-owns-the-layout), and
picks it before any code reads it. A pass that looked for private rows in the finished functions and turned them into
columns was taken out. It changed not one instruction in 18 whole programs.

For example, after `rows.push(row)` a loop that sums `rows[i].price` can read a column only if every writer uses that
mapping too. When the list grows, each column moves to a new base. A slice, a raw pointer, a borrowed field that leaves
or an unknown call keeps the rows.
