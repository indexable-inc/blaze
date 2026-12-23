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

What stopped the optimizer is a row with a [fix](/compiler/design/fixes.md#speed-is-a-fix-too).
