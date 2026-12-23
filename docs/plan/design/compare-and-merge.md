---
status: plan
summary: "How `project.diff` and `project.merge` work in the REPL: why source stays text, named pieces for each format, and the rules of a merge."
date: 2026-12-23
---
# Compare and merge by item

Source, `blaze.lock` and docs stay text. A model reads and writes text directly, git stores it, and to read it costs little: a file of 32,000
lines took 0.2 ms to read and 43 ms to parse, once, on a busy Mac. What is derived from text (trees, types, indexes) is binary, in the store, and never committed.

What text lacks is a comparison and a merge that know what the lines mean. Lines say that two branches touched the same place. Items say
that each added a field, which is no conflict.

## In the REPL

```rust
project.diff("main")                                  // rows: item, change, before, after, callers
project.diff("main").where(.change == .Signature)
let m = project.merge("main");                        // a plan. Nothing is written
m.conflicts                                           // rows: item, base, ours, theirs, why
m.conflicts[0].take(.Both)
m.accept()                                            // writes, all or nothing
```

A change is one of: added, removed, renamed, moved, signature, body, docs. A rename is one row, not a removal and an addition.
A plan is a value like every [other change of a project](code-is-data.md#a-change-is-a-transaction): it is checked before it is accepted.

## The primitive

A reader for a format turns a file into **named pieces**: a tree in which each piece has a kind, a key, its text with the comments that belong to it, and
whether the order of its children means something. One comparison and one merge work on such trees. They know no format.

| Format | Pieces | Key |
|---|---|---|
| Blaze, Rust | items, fields, variants, methods, arms, imports | kind and path. An impl: its trait and type |
| Zig | container members, fields, tests, entries of a list literal | name, or the text |
| Markdown | sections, rows of a table | heading, first cell |
| TOML, `blaze.lock` | tables, entries | the key |
| anything else | lines | as git does it |

A user's format gets the same by implementing the reader. Nothing in the merge asks which format it has.

## Rules of a merge

1. A piece that only one side changed is taken from that side.
2. Pieces that both sides added under different keys are both kept, ours first.
3. The same piece added twice with the same text is one piece.
4. A piece that both changed is merged through its children. A body without named children is merged by lines.
5. What is left is a conflict of that piece only. The rest of the file is merged.
6. Where the order means something, two additions at one place are a conflict: fields under `repr(C)`, variants without a number that is
   written down and used, arms that overlap, statements. The reader says so. When in doubt it means something.
7. One side removed or renamed what the other changed: a rename carries the change along. A removal is a conflict.
8. Then the result is checked. An error that neither side had is a row of the plan: a call to a function whose signature the other side
   changed. Git merges that without a word.

Text outside a changed piece stays byte for byte. If a file does not parse, it is merged by lines and the plan says so.

## Where git needs a command

Git starts a program for a merge, so there is `blaze merge-driver`, a wrapper of the call above. It leaves git's usual markers around a real
conflict and nothing around the rest. GitHub does not run such programs, neither for its merge button nor for its diff. So `dev land`
merges main on this machine before it pushes, and the PR gets the rows of `project.diff` in its text.

The driver is built and off. `compiler/tools/merge_replay.zig` first has to merge the history of this repository again without one silent difference.
Then `dev land` sets `merge.blaze.driver` to `blaze merge-driver %O %A %B %P`. A clone without that setting merges as git does.

## Order

1. The tree of pieces, comparison and merge, with readers for Blaze and Zig. The compiler is written in Zig, and most conflicts are there.
2. Markdown, TOML and the lock file. `merge-driver`, `.gitattributes`, `dev land`.
3. `project.diff` and `project.merge` as rows, then the check of the result.

Test it on real merges: run each merge commit of this repository again. The result must be what was committed, or a conflict. It may never be
a different file without a conflict, unless a person looked at it and it is as good.
