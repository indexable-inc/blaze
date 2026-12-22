---
status: plan
summary: One machine-wide store for verdicts of bodies, squeezed graphs and lowered instances. Says what a key must hold for each, which existing key it comes from, and what has to be tested before anything is stored.
date: 2026-12-22
---
# Body store

Nothing here is built. Three records share one key rule:

- the verdict of a body: checked, nothing wrong
- its checked body and graph, squeezed (`fast/squeeze.zig`)
- a lowered instance (`mono/record.zig`)

## Key

There are two keys today and the store adds none.

| whose | key | home |
|---|---|---|
| a crate below the program | the crate's key and the item's index in the crate | `verdicts.keys` in `project/verdicts.zig` |
| the program's own crate | what the answer read | head of `rust/reuse.zig` |

The crate's key covers its tokens after macros, features, cfgs, environment, build script, the library, the
checker's sources and the keys of its dependencies. `facts.name` is no name for an item below: it holds the
session's number of the crate.

A body or graph below the program: crate key, item index, `obligations`.

An instance: the key and index of its item, the same for each item that its arguments name, and

- `obligations`, a flag of the whole database
- the root program's `recursion_limit`
- panic strategy, target and code options
- the file names that a `Location` prints, unless the record leaves them open
- the language items that a crate above can define: panic handler, allocator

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

An instance with an argument of the program's own crate is not stored at first.

## Plan

Today `project/dependencies.zig` maps one image per package: the names, item answers and bodies of all its published
crates. Its pointers are addresses, and its crates, terms and symbols are numbers of one program, so two images that
were made apart cannot lie on each other. Bodies move out of it into one file for each crate:

- A file belongs to one crate key. It names other crates by their keys in one table, the library's by number, because
  its key holds the library.
- Terms and symbols have numbers of the file, with one table for each. The opener resolves the crate table once. A term
  or symbol gets its number in the program when the first body needs it, and keeps it in an array beside the file.
- A body is the squeezed bytes that `fast/squeeze.zig` makes now, with numbers of the file in place of those of the
  program. It is read from the mapping when an instance opens it. An index by item and topic says where it lies.
- The image of a package keeps names and item answers. A body then has one home.
- The library keeps its image. It is one set of crates on every program.
- A file is written beside its place and renamed. Two writers leave one whole file. A build that made bodies which the
  file lacks writes it again with both.
- The header holds the key and a sum over the tables; each body has a sum of its own, checked when it is opened. A
  wrong one counts as absent. Numbers out of range are refused where they are read.
- Faults and refusals are not stored.

Traps found in the source:

- `dyn` lists its auto traits in the order of their numbers in the program, so a term is sorted again when it is made.
- `hir.Body.extra` holds symbols as plain words. They need a column with their type.
- Bodies of a crate can differ with `obligations`, so it is in the name of the file until it is asked per crate.

A mode of the ladder builds each crate twice, from nothing and from the store, and compares the machine code.

## Test first

- One crate has the same item indexes in two programs. So far a comment in the source says it.
- One crate gives the same graphs and instances below two different programs. This finds inputs that the key lacks:
  the list above comes from reading the code. One of the programs has a type that must be used up, the other has none.

## Is the crate's key too coarse

No. Measured on 2026-12-22 over the build plans of the corpus, taken in order into an empty store, each root with its
own lock file. A build unit misses when no earlier root had it:

| key | first 1,000 roots, 22,206 units | 5,000 roots, 305,770 units |
|---|---|---|
| package and version | 12.9% | 5.0% |
| and features | 17.2% | 7.3% |
| and versions of direct dependencies | 19.8% | 9.6% |
| and the keys of all dependencies: the crate's key | 21.6% | 13.5% |

A finer key can save at most the step from the second row to the last: 4.4% of the units, 6.2% over all 5,000. Of
3,830 crates with features, 3,284 have one key. Outputs of build scripts were not in the count and can add misses.

## Limits

- The key holds absolute directories: published crates are shared, two checkouts of one path dependency are not.
- `sources.verdicts` names the sources of the front end down to lowering. Machine code needs a wider list. A list for
  each kind of record would keep more of them after an edit of the compiler.
