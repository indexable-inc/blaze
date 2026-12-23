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

## Text is a view too

The store is the original. A `.bl` file is what the formatter prints from it, for whoever wants to read or edit text. So the store
may know things that text cannot say, and nothing has to be squeezed into a comment or an attribute only to survive in a file.

| What the store knows | What text makes of it |
|---|---|
| This definition is the one that was called `f` yesterday | nothing, a rename looks like a removal and an addition |
| This comment is about that argument | a line above something |
| This type was written, that one was found | both the same, or the second not at all |
| Checked, by whom, against what | nothing |
| Layout | the printer decides, so there is no diff about it |

**A comment is a row** `(definition, node, kind, text, digest of the node it was written for)`, with the kinds `what` (documentation),
`why` (a reason, on a statement or an expression) and `part` (a heading between definitions, which belongs to the place).

- It moves with its node, through renames, moves and rewrites by a tool.
- When its node changes, the digest no longer fits and the comment is listed as written for older code. Comments that
  went stale are a query, not something that a reader finds out.
- When its node goes, the transaction says which reasons go with it. A `why` is never dropped in silence.

**Coming back from text is exact, not a guess.** Whoever edits text edits a page that we printed, and we kept which state it was
printed from. So the edit is compared with that page, where the node of each byte is known: what was not touched keeps its identity
and its comments. Only text that we did not print, such as a commit from outside, has to be matched by name, content and likeness.
A new comment in text goes to the node that starts after it, at the end of a line to the node that ends before it, and after
a blank line on both sides to the place. The printer writes each kind so that reading it back gives the same row: `read(print(x)) = x`
is a law with a generated test.

**One store, not a folder of binary files.** A binary `.bl` for each file would keep the file as the unit and lose what makes text
useful to others, GitHub and every editor, for nothing. The boundary of a file is itself only a place in the view. An agent asks for
a definition, its callers or a whole file and gets text. It sends back an edit of a node or of the text it got, as it likes.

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
