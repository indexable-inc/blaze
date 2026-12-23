# Code is a database, git is a view of it

Files and lines are how people once kept programs. The unit of a program is a definition. Two agents that add two
functions at the end of one file have no conflict, and git reports one. For each agent that works at the same time we keep a
whole copy of the repository: 693 of them on one machine on 23 December 2026.

## What is stored

| Table | Row | Notes |
|---|---|---|
| definitions | digest, syntax tree with comments and documentation | Never changed. The same content is there once. |
| identities | a number that stays | So a rename is a change of a label, not a deletion and an addition. |
| state of a branch | identity, name, owner, digest, place in the file | A persistent map. A new branch copies nothing. |
| transactions | parent, changes, author, message, what was checked | A log that only grows. |
| other files | path, digest | Pictures and text are kept whole. |

It is one more use of our stored form (`format-core`, `columns`) and of `store`, with no format of its own.

## A transaction

[Transactions](/compiler/design/transactions.md) are functions that anyone can write. This is what one is for code.

It names the state it read and the changes it wants: put a definition, rename, move, remove. It lands whole or not at all.

1. **What it read is still so**: it lands.
2. **Something else changed**: it is carried over. Only the same identity changed on both sides is a conflict.
3. **The result is checked**: only what the two sides reach together. One side changes a signature, the other adds a caller.
   Git merges that and main is broken. Here the caller is reported, and the transaction waits with a fix or lands marked open.

So a branch is a name for a state, a hundred agents work on one store, and what one of them has checked is checked for all.

## Git is a view

- **Out**: the formatter prints the files, and one transaction is one commit. The same state always gives the same bytes, so
  the commit has the same digest on each machine. Git's history, GitHub and those who read files lose nothing.
- **In**: a commit from outside is parsed and compared by definition, and becomes a transaction. A definition keeps its identity by
  name, else by content, else by likeness, and a guess is marked as one.
- **Files on disk** are the same view for those who edit text. Saving a file is a transaction.
- A file that does not parse is kept as text until it does. Nobody loses work because of a missing bracket.

The store is the truth only when both ways have run over all of our history and lost nothing. Until then git is.

## Steps

1. [A merge by definition](/compiler/design/merge-file.md) as a merge driver for git. It helps today and proves the comparison.
2. The store, with transactions, branches and a simulated disk that stops at each write.
3. Both ways to git, run over our history.
4. The session writes to it: `edit`, `rename`, `branch`, `land`, `why`.
5. Agents get a branch in place of a copy of the repository.

## Open

Order within a file has meaning for readers and stays as data. Macros that make definitions are stored, what they make is not.
A definition in two packages with the same content is one row with two identities. Secrets that were once stored need a way to be
removed for good, which a log that only grows does not have: a digest stays, its content may be struck out.
