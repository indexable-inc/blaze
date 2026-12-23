---
status: plan
summary: "A project as a database that agents query and change through the REPL: items, uses, errors and fixes are rows; a change is a transaction that is checked before it is written; an error offers fixes that the compiler has already tried."
date: 2026-12-23
phase: partial
built: [compiler/src/project/report.zig, compiler/src/project/recheck.zig, compiler/src/rust/names/candidates.zig, compiler/src/project/wrappers.zig, crates/blaze-rows/src/project.rs]
---
# A project is a database

## Today

Native diagnostics and [project queries](../../repl.md#preview-and-write-fixes) share
fixes for missing names, simple imports, trait methods and some type mismatches.
A trial checks the affected crate in memory. It records which errors disappeared
and the first new one. Trials stop at eight per file or 32 per run. Propagating
with `?` is a choice because it can return early.

The plan combines individually tried edits and shows unselected diagnostics.
It does not recheck the combination. Writes stage the files, check for stale
text and attempt rollback on failure. Crash recovery and a check of the
combined plan remain open. Native compilation and end-to-end trials await verification.

## Target

```rust
project.check()                                   // errors, each with the fixes that work
project.check().fix()                             // apply each fix that has one right answer
project.item("Job.run").uses().where(.file.starts_with("src/net"))
project.item("Job.run").rename("start")           // a plan: shows the diff and what would fail
project.item("Job.run").rename("start").write()   // checks once more, then writes
```

These calls are the shape to reach. What runs today is in [the REPL guide](../../repl.md).

## Why

An editor for people already does this: it knows every use of a name, offers the missing import and renames in one step.
An agent gets text and line numbers instead. So it searches, edits, compiles, reads an error, and starts again. In a study of
agents that repair Rust projects, about 44% of the compile errors were names and imports that were not found
([arXiv 2602.22764](https://arxiv.org/abs/2602.22764), table 4). The compiler knew the answer to most of these when it printed
the error.

## An error comes with its fix, already tried

Before the compiler shows a fix it applies it in memory and checks again. So the answer says what each one leads to:

```text
src/job.rs:12  `Config` is two things
  a  app::Config     checks
  b  http::Config    then line 14 fails: expected Config, found &str
accept: project.fix("job.rs:12", "a")
```

Three cases, by what the fix means:

1. **One right answer, and the meaning cannot differ** (the only item with that name, a missing `Ok(..)` around the last value).
   The compiler does it and says so. To ask would cost a turn and teach nothing.
2. **Several answers, or one that changes what the program does.** It asks, as above. One short call accepts.
3. **A fix that only makes the error go away.** It is never offered as a fix: `clone()`, `unwrap()`, `wrapping_add`, `unsafe`, an
   `allow`, a weaker test. The message may name such a form and say what it gives up. A cell of the REPL is different: it runs once,
   so [it may copy a value](live-session.md) and says so.

## What stays silent and what is written down

The compiler fills in a lot. Where it puts the result depends on one question: can it change what the program does?

- **No: nothing is written.** Imports, types, lifetimes, derives, the fields that a method borrows. `blaze sig` shows them.
- **Yes: the compiler writes it into the file.** A missing `?` leaves the function at that place. If money was taken and not yet
  given, a reader has to see that. So a model may leave out the `?`, and spends no turn on it, but the file has it.
- **In a cell of the REPL a `Result` that is used as its value ends the cell on an error.** Nothing is written there: a cell happens
  entirely or not at all, so no half state can be left behind.

`?` without a mark at all would be an exception: every call might leave, and only its type tells. `let r = save();` would then mean
two things, the result or the value.

## A change is a transaction

- It names things, not lines: `project.item("Job.run")`. Line numbers move while another agent works.
- It is a plan first. The plan shows a short diff and the errors that it would add or remove.
- `.write()` writes all files or none. It refuses when a file changed since the plan was made, and says which.
- It refuses a change that adds errors, unless the call says so: `.write_with_errors()`. Half of a large change is sometimes right.
- A plan can be kept as a value, combined with another, and given to another agent.

The verbs, in the order to build them: `fix`, `rename`, `replace` of a body, `move_to`, `param` (add or drop one and update every call),
`remove` (refused while something uses it).

## Text stays the truth

Files in git hold the program. The database is a view that the compiler builds from them and can always build again. So review,
history, merging and every other tool go on working, and an agent may still edit a file by hand. A program kept in a
private store would lose all of that, and models have learned from text.

## What must be true before this helps

- An answer is as fast as reading a file. Else agents go back to searching text.
- A row is short and says how many more there are.
- A fix that was "tried" was checked for the whole project, or says which part was checked.

## Order

1. Errors with tried fixes, in `project.check()` and in the printed diagnostics. First for imports and names.
2. `item`, `uses`, `rename`.
3. Plans as values, and the other verbs.
