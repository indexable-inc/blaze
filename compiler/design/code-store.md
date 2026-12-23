# Code is a database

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

## For now: one exact text

The owner decided on 2026-12-23 that `.bl` stays text that a person can read, until the store has earned its place. The text is then not a
view that loses something, but the store written out:

    print(read(text)) = text        read(print(store)) = store

- **Each content has one text.** Order, line breaks, blank lines, brackets, spelling of numbers: the printer decides all of it and has no
  options. Text that differs is not in the form. `check` says so and `fix` writes it, and what lands is always in the form. So two
  equal programs are equal bytes, and a diff shows only what changed.
- **It is made to be read, not to be typed.** Anyone may still type what they like: the session and `fix` read loose text and print the exact one.
- **What text cannot show stands at the end of the file**, below one line that says so: the number that stays for each definition, and for each
  comment the digest of the code it was written for. One line for each, sorted, so two branches seldom touch the same. The
  code above stays clean, and a model gets a file without that part unless it asks.
- **A comment has one place for each kind**: `///` above what it describes, `//` above the statement or argument it gives the reason for, a heading between two
  blank lines. Never at the end of a line, so nobody has to guess what it belongs to.
- **What can be found again is not written**: inferred types, effects, proofs. They are facts in a cache.
- A line without a known number is new. A number without its code is gone. Both are said, and a missing end part is made again, with guesses
  marked, so a file from elsewhere always reads.

Git, `rg` and a second reader work on it as before. The database is made from the text and can be thrown away. When the three conditions
under "Later: git is a disk" hold, the same content moves into packs, and nothing about it has to be decided again.

### `.bbl` is the same content in binary

One `.bbl` holds many definitions with everything they need, compressed: a package, a release, a branch. It is what a session downloads
to import a package and what git will hold later. It is made from `.bl` or the store and prints as `.bl`, and all three have the same digest.

There is no `.bbl` beside each `.bl`, and never both in git: two copies of one thing drift apart, and the reader has to know which is right.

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

**One store, not a folder of binary files.** A binary `.bl` for each file would keep the file as the unit. The boundary of a file is
itself only a place in the view. An agent asks for a definition, its callers or a whole file and gets text, because text is what it
reads best. It sends back an edit of a node or of the text it got, as it likes. No text is kept.

## A name is a label

A variable, parameter, field, type or function is a number that stays. Its name is a row beside it, and a use refers to the number.

- **A rename changes one row.** Uses, callers and open branches do not change. Two branches that rename the same thing differently are one
  question about one label.
- **No use can meet the wrong variable.** The view prints two variables of the same name apart where a reader could mix them up.
- **The digest that decides whether to compile again leaves out the names of locals and parameters**, because they do not change the machine code.
  Debug information is made from the labels when somebody asks for it.
- **Text that comes in is resolved once.** An edit of a printed page knows the number behind each name. In text from elsewhere a
  renamed variable is matched by its place and uses, and marked as a guess.
- **Where a name leaves the program it is data**: a key in JSON, a symbol for C, a field that `Debug` prints, a named argument in text not yet
  read in. There a rename changes what the program does, so the name is in the digest and the rename says so.

Names are still written with care. A model understands code by its names, so a bad one costs as much as before. It is only cheap to fix.

## A transaction

[Transactions](/compiler/design/transactions.md) are functions that anyone can write. This is what one is for code.

It names the state it read and the changes it wants: put a definition, rename, move, remove. It lands whole or not at all.

1. **What it read is still so**: it lands.
2. **Something else changed**: it is carried over. Only the same identity changed on both sides is a conflict.
3. **The result is checked**: only what the two sides reach together. One side changes a signature, the other adds a caller.
   Git merges that and main is broken. Here the caller is reported, and the transaction waits with a fix or lands marked open.

So a branch is a name for a state, a hundred agents work on one store, and what one of them has checked is checked for all.

## Later: git is a disk

We control the repository, and nobody has to read it on GitHub. So what is committed is the store itself, and no `.bl` text.

- **Packs that never change** (`.bbl`): each push adds one file with the objects that are new, compressed with a dictionary of our own
  code. Names of files are digests, so two pushes never touch the same file and git has nothing to merge.
- **One root**: a small file that names the newest state of each branch. A push replaces it only if it still says what the writer
  read. If not, the transaction is carried over as above and tried again. That is the only place where two writers meet.
- **Small packs are joined** in the background. Git keeps the old ones in its history, so this happens seldom, and its cost
  in bytes is measured.
- **A reader takes the root and then only what it asks for.** CI and a session fetch packs by digest and never have a checkout.
- **Commits from others** and our history until now come in as text, matched by definition, and a guess is marked as one.
- What has to be text for others stays text: the README, the licences, the workflow files.

Text gave us three things for free that the store has to give before it takes over:

1. **Search** as fast as `rg` over files, by text and by meaning.
2. **Reading without our compiler.** The format is described in one page, and a second, small reader that shares no code with the first
   prints everything. It runs in CI on each push. A bug in the store must not cost us the source.
3. **Proof of nothing lost**: all of our history goes in and comes out with the same trees.

Until these three hold, the text in git is the original.

## Steps

1. [A merge by definition](/compiler/design/merge-file.md) as a merge driver for git. It helps today and proves the comparison.
2. The store, with transactions, branches and a simulated disk that stops at each write.
3. Text in and out, run over our history.
4. The session writes to it: `edit`, `rename`, `branch`, `land`, `why`.
5. Agents get a branch in place of a copy of the repository.
6. The packs and the root are committed beside the text, and CI builds from them. When both agree for a week, the text goes.

## Open

Order within a file has meaning for readers and stays as data. Macros that make definitions are stored, what they make is not.
A definition in two packages with the same content is one row with two identities. Secrets that were once stored need a way to be
removed for good, which a log that only grows does not have: a digest stays, its content may be struck out.
