---
status: plan
summary: Key lowered instances so another build can safely reuse them.
date: 2026-12-22
phase: partial
built: [compiler/src/project/verdicts.zig, compiler/src/project/bodies.zig, compiler/src/rust/types/portable.zig]
---
# Storing lowered instances

## Today

The [body store](../../../compiler/src/project/bodies.zig) shares checked bodies and graphs.
Start with repeated builds of one root. Separate lock files often select different features
or versions, so even related programs share few instances. Skip instances whose arguments
name items in the root crate at first.

## Key

Use the full crate key and item index for the definition and each item its arguments name.
Include the compiler sources through code generation and these inputs too.

- `obligations`, a flag of the whole database
- the root program's `recursion_limit`
- panic strategy, target and code options
- the file names that a `Location` prints, unless the record leaves them open
- the language items that a crate above can define: panic handler, allocator
- which crate defines each foreign symbol that it calls: `no_mangle`, linkage names, labels in global assembly, and the
  panic runtime. An instance can so change with a crate that it never names. `Need.demanded` and `Need.static` in
  `mono/record.zig` record these reads

### Impls

An impl lies in the crate of its trait or of a type anywhere in its header: `impl Tr<Local> for Vec<X>` lies in the
crate of `Local`. A goal can name a type that no argument does, one that a projection or an opaque type gives. The
crate that gives it is in the key, so the crate of the type is that one or a dependency of it. The crates in the key
therefore hold every impl that a choice can find, when all of these are true:

- The key holds full crate keys, with those of the dependencies inside. The content of a crate alone is too little.
- Every crate in the key has a verdict. Only then has it passed the orphan rule (`orphan` in `items/coherence.zig`).
  The library may break that rule for primitive types; it is in every key.
- The goal is closed. A generic body has open ones; there `sees` restricts the choice to the crates below the item.

### Obligations

`obligations` is a flag of the whole database today, so it must be in the key. The right questions are narrower:

- For a body or graph: has the item's crate, or a crate below it, a type that must be used up?
- For an instance: has the item's crate, a crate of an argument, or a crate below one of them, such a type?

Both answers follow from the crate keys, so then the flag leaves the key. They need two functions: a generic graph
made without the flag has no `drop_fields`, and an instance with such an argument from another crate must not take
that graph as final. The flag is read in `flow/build/facts.zig`, `flow/linear.zig`, `check.zig` and `mono/mod.zig`.

## Check reuse

Build two programs that number a shared dependency differently. Compare the code,
relocations, landing pads, unwind rows and data against fresh builds before any
optimization across functions. Change a foreign definition in one program and
check that the old choice cannot leak into the other.
