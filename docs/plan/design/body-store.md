---
status: plan
summary: One machine-wide store for verdicts of bodies, squeezed graphs and lowered instances. Says what a key must hold for each, which existing key it comes from, and what has to be tested before anything is stored.
date: 2026-12-22
phase: partial
built: [compiler/src/project/verdicts.zig, compiler/src/project/bodies.zig, compiler/src/rust/types/portable.zig]
---
# Body store

## Today

Three records share one key rule:

- the verdict of a body: checked, nothing wrong. Built: `compiler/src/project/verdicts.zig`
- its checked body and graph, squeezed. Built for the crates below a program: `compiler/src/project/bodies.zig` has the files,
  `compiler/src/rust/types/portable.zig` the format
- a lowered instance (`mono/record.zig`). Not built

## Key

There are two keys today and the store adds none.

| whose | key | home |
|---|---|---|
| a crate below the program | the crate's key and the item's index in the crate | `verdicts.keys` in `compiler/src/project/verdicts.zig` |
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

An instance with an argument of the program's own crate is not stored at first.

## Files of bodies

The published crates of a package have two images (`project/dependencies.zig`), in the way of the library: their names,
and on them the answers to items. The names are written as soon as they are read, so that the memory which reading took
goes back before anything is checked. They name the row number that the library's next image will have, and count only
once that image exists, because their symbols are in it. A program has an image on top (`project/program_image.zig`).
`library_names.Place` writes and maps all of them. Bodies lie in one file for each crate, in `~/.blaze/store/bodies-1`:

- A file belongs to one crate key and one value of `obligations`. It names other crates by their keys in one table,
  the library's by number under the library's key.
- Terms and symbols have numbers of the file. One gets its number in the program when the first body needs it.
- A body is the squeezed bytes, read from the mapping when an instance opens it.
- The library keeps its image. It is one set of crates on every program.
- A file is written beside its place and renamed. Two writers leave one whole file, the later one's: what only the
  other found is made again. A build that made bodies which the file lacks writes it again with both.
- The header has the key and a sum over the tables, and each body a sum of its own, checked when it is looked up. What
  does not match counts as absent, and the next writer writes the file whole.
- A program on a layer that others share (`db.common`) uses the files like any other. The layer holds terms and
  lowered instances, which are copies. Bodies and graphs stay with the program, so none outlives its mapping.
- New bodies and graphs of the dependencies lie in memory of their own (`db.passing`, `.file`). A build checks at depth
  `.graph`, which keeps each proved graph for the code, so `settle` writes those too. Between two crates the check
  pauses when 32 MiB wait, and writes the crates that it is done with, each once. When `blaze build` has checked
  everything, `Bodies.settle` writes the files, reads each answer from its file from then on, and gives that
  memory back as a whole before code is made. What no file can have is copied. If this fails, all stays in memory and
  the build says so. No question may run meanwhile. The questions of a graph keep their address, which names them.
- A plan has one unit where scripts or macros and the program compile a package the same. Two units with one key would
  leave the crate and all that depend on it without a file.
- Faults, refusals and bodies that name a function which the compiler made are not stored.
- After a build wrote files, `prune` deletes those that were not mapped for longest, until at most 8 GiB are left and
  the disk has 10 GiB free. Mapping a file that is older than a day marks it used. What a killed writer left goes
  after an hour. The choice is `gc.plan` in `store/gc.zig`.
- A file is written again only if a new body can really be stored: some never can, and would cause it on each build.

Traps:

- `dyn` lists its auto traits in the order of their numbers in the program, so a term is sorted again when it is made.
- A check gives the anonymous constants inside a body their types (`expectConst`). That is an effect on the database
  and no part of the body, so `Kept.expects` holds it and the reader gives it again.
- An empty list has any address. `squeeze` compares lists by content, or equal bodies have other bytes.
- Who records what a check read (`q.reads`) has to run the check, so it gets nothing from a file.

`blaze-ladder --rung=code --stored=STORE DIR` makes each crate from nothing, with the files that the crates before it
left, and with all of them. It compares the machine code of each function with its relocations, landing pads and unwind
rows, and the data. The optimiser that sees more than one function runs later, so its result is not compared.

## Tests

`rust/tests/portable.zig` and `compiler/src/project/bodies.zig`: one crate has the same bytes below two programs that number it
differently, and below one with a type that must be used up. A flipped byte or a short file costs only the check. Two
writers and a killed one, in each order of their steps, leave a whole file. After a power loss a file can have its name
and none, some or zeros of its bytes: it is refused as `TornRecord` and written again. A mapped file can be replaced and
removed, and who mapped it keeps the old bytes; on Windows only CI runs that test. A program that
reads its own bodies from the files goes on with the same bytes, and nothing is left in the memory for new ones.

Not tested: one crate's instances below two programs.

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

## Would stored instances be found by other crates

Seldom. Measured on 2026-12-22: machine code of 53 crates around arrow, datafusion and lance, each root with its own
lock file, 10.9 million instances. A repeat is an instance that another program of the set has under the same key. The
saving is what is left after taking an instance costs its median, so it comes on top of today's sharing in one process.

| key | instances that repeat | saves of all instructions | of it, a dependency of the set has the record |
|---|---|---|---|
| the crate's key, one job | 5.2 of 9.9 million | 7.4% | not known |
| the crate's key, three jobs | 5.5 of 10.9 million | 9.9% | 6.0% |
| the crate's name, any version and features: a bound that no correct key reaches | 8.9 of 10.9 million | 64.2% | 64.3% |

- For most edges the record does not exist when the later crate asks. `lance` takes 26 programs of the set below it and
  finds 0.4 of its 627 G instructions there. Its lock file gives those crates other features or other versions.
- `CARGO_PRIMARY_PACKAGE` is part of a root's key, so a crate that was built as a root never has the key it has as a
  dependency. The run with three jobs left it out. The run with one job had it and found next to nothing on edges.
- A second build of the same root is the case that pays: 85% of the instructions are in instances that name no item of
  the root (2,174 of 2,562 G).
- Ranks 1-300 are not measured.

## Limits

- The key holds absolute directories: published crates are shared, two checkouts of one path dependency are not.
- `sources.verdicts` names the sources of the front end down to lowering. Machine code needs a wider list. A list for
  each kind of record would keep more of them after an edit of the compiler.
