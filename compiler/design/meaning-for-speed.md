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
