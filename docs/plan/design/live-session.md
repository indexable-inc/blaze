---
status: plan
summary: "A REPL session is one function that grows at its end, in one process that stays: every value lives on, a cell happens entirely or not at all, and each result has a name. What the front end, the host process and the compiler each do."
date: 2026-12-23
phase: unstarted
---
# A session that stays alive

```rust
[1] let files = walk("src").run()?            // 1,204 rows, kept
[2] files.iter().map(.size).sum()             // no disk: asks what is in memory
[3] fn big(f: File) -> bool { f.size > 10k }
[4] files.retain(big)                         // panics or is stopped: `files` is as it was before [4]
[5] fn big(f: File) -> bool { f.size > 50k }  // [6] uses this one
[6] files.iter().filter(big).count()
```

Today each cell starts a process and replays the declarations before it, so `let` keeps only literals. An agent that has read a
large input must read it again for each question. That costs time, and tokens for every workaround.

## The meaning: one function that grows

A session is the body of one function, and a cell is its next statements. All rules of the language follow from that, and none is new:

- a binding lives until the session ends, or until it is moved. To use it after a move is the usual error, and it names both cells;
- a borrow may last over cells. If cell 7 changes `files` while `first = &files[0]` exists, cell 8 cannot use `first`;
- a later `let` of the same name hides the earlier one, which stays alive if something borrows it;
- a loop, an `if` or a closure sees the bindings as any code would.

What a session does is what a program with the same cells in one function would do. So a session can be printed as a program.

Items are different from statements. A function, type or impl that is written again replaces the old one, as an edit of a file would:
functions that used it are compiled again. A closure or function pointer that a value holds keeps its old code. When a type changes,
its values are carried over by the names of the fields, as [live code](live-code.md) does. If that fails, the message names the field,
and the cell with the new type is refused.

## A cell happens entirely or not at all

Before a cell runs, the host process forks. The child runs the cell and becomes the session. The parent waits with the state from
before. If the cell panics, crashes, is stopped or runs out of its limit, the parent goes on, and all values are as they were.

- `undo()` goes back one cell. The last 8 states are kept, and memory that did not change is shared.
- What a cell did outside, a file it wrote or a message it sent, stays done. The answer to a failed cell says which of these happened.
- A fork copies one thread. So the tasks of a cell end with the cell. Work that has to go on runs in its own process and reports
  through a channel.
- Windows has no fork. There a failed cell makes the bindings that it could change unusable, and the message names them.

## Each result has a name

The value of cell 7 is `r7`. The answer shows the start of it, with type and size, and how much there is. So a model asks for more
with `r7.skip(20)` and does not run the work again. A result that was not bound may be dropped when memory is short, oldest first,
and to use it then says so.

## It helps, and says so

A cell that is one obvious edit away from right runs with that edit, and the answer says what was done:

```text
> let m = HashMap::from([(1, "a")]); channel::<String>("builds").send("ok")
did: use std::collections::HashMap; added `?` after channel::<String>("builds")
```

Each kind of help is a behavior with three settings: `auto` does it and says so, `ask` shows the edit and waits for `yes`, `off` gives
the plain error.

| Behavior | Default | What it does |
|---|---|---|
| `imports` | auto | uses the one item that has the name |
| `question` | auto | adds `?` where a `Result` or `Option` is used as its value |
| `wrap` | auto | puts `Ok(..)` or `Some(..)` around the last value |
| `borrow` | auto | adds or drops `mut` or `move` where only one form fits and it copies nothing |
| `clone` | auto | copies a value that was moved or borrowed, and says how large the copy is. Not where the cell then changes the copy: that change would be lost, so it asks |
| `fix` | ask | any other fix that the compiler has tried, such as a choice between two items |
| `say` | on | the `did:` line. `off` hides it, and the session still keeps it |

`behavior` shows all, `behavior.question = ask` changes one for the session, `--behavior question=ask` starts with it. A project may
set its own in `project.bl`. An `unwrap()` is never needed: `question` ends the cell with the error itself, which says more.

In a file `clone` stands at `ask`, since a copy there costs memory on every run and may hide who should own the value. A cell runs once.
The text that a session keeps has the edits in it. When a cell is saved to a file, the copies in it are listed as errors to settle.

## When the process is gone

A session keeps the text of its cells. After a restart of the machine, items are back at once. Cells whose row has no `io` run again
when a value of theirs is asked for. A cell with `io` does not run again by itself: the message names it and the call that runs it.

## Permission

The host is confined with the grants that the session was opened with. A cell that needs more is refused with the grant to ask for.
A new grant starts a new host and rebuilds as above.

## How it is built

| Part | Job |
|---|---|
| Front end | Check the session as one body, but only what is new. Types and borrows of older cells are facts that are kept. |
| Code | Compile only the new statements. A binding that lives over cells is a slot: memory with a fixed address that the host owns. |
| Module | A cell is a shared library with one entry, as in [live code](live-code.md). It stays loaded until the session ends. |
| Host | A small program: opens the module, gives it the slots, forks, limits time and memory, returns the printed value. |
| Clients | `blaze repl`, `blaze eval --session`, `blaze mcp`. All three use the same host. |

The border between code and host is one function and one table:

```rust
extern "C" fn cell(slots: *const *mut u8, report: *mut Report) -> u32   // 0 done, 1 panicked
struct Slot { id: u32, size: usize, align: usize }                      // new ones, sent before the call
```

The host never looks inside a slot. Code that drops or shows a value is in the cell that does it.

## Fast enough to be the first choice

A cell that adds nothing to compile but itself has to answer in less than 50 ms, or models go back to files. The parts are: check the
new statements, make their code, link, load and fork. Each has a line in `:time`.

## Order

1. Host with slots, one module for each cell and no fork. `let` of any value.
2. Checks and borrows over cells. Items that replace items.
3. Fork, `undo()`, limits, `r7`.
4. The three clients on it. Then remove the replay.
5. Rebuild after a restart. Values carried over when a type changes.
