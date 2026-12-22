---
status: plan
summary: One machine-wide store for verdicts of bodies, squeezed graphs and lowered instances. Says what a key must hold for each, which existing key it comes from, and what has to be tested before anything is stored.
date: 2026-12-22
---
# Body store

Nothing here is built. Three records share one file and one key rule:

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

An impl lies in the crate of its trait or of a type that it names. The trait is a dependency of the item's crate
or comes with an argument, so the crates in the key hold every impl that a choice can find.

An instance with an argument of the program's own crate is not stored at first.

## Test first

- One crate has the same item indexes in two programs. So far a comment in the source says it.
- One crate gives the same graphs and instances below two different programs. This finds inputs that the key lacks:
  the list above comes from reading the code.
- How often the same crate comes with another key, because features or versions of its dependencies differ. Only
  if that is often is a finer key worth it.

## Limits

- The key holds absolute directories: published crates are shared, two checkouts of one path dependency are not.
- `sources.verdicts` names the sources of the front end down to lowering. Machine code needs a wider list. A list for
  each kind of record would keep more of them after an edit of the compiler.
