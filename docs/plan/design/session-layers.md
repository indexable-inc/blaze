---
status: plan
summary: "The REPL as a library in four layers: a session that answers with data, transports that move it, a view that writes for one model within a token budget, and an agent loop. What each may know, the events between them, and the rules of a view."
date: 2026-12-23
---
# A session, and who reads it

Today one place runs a cell and writes the text that everybody gets. A result leaves the process as printed text, cut where a buffer ends. To name a
missing grant, `mcp_text.zig` searches the output for words such as `PermissionDenied`. Both throw away what was known and guess it again.

So the session answers with data, and text is made last, by the one who knows the reader.

| Layer | Knows | Does not know | Where |
|---|---|---|---|
| 1. Session | code, values, grants, undo | who asks, tokens, text for a reader | `compiler/`, started as `blaze session`. Types and client: `crates/blaze-session` |
| 2. Transport | how bytes travel: pipe, socket, MCP | what a cell or an event means | one small package each |
| 3. View | one reader: its budget, its tokenizer, what it was told | how code runs. It cannot run anything | `crates/blaze-view` |
| 4. Agent loop | a model, a task, when to stop | how a session or a view works inside | an application, such as the harness |

A layer uses only those before it in this table. A person's terminal is one more view. A session can have several readers, each with a view of its own.

## What a session says

A cell gives a list of [events](../../../crates/blaze-session/src/event.rs), in order, while it runs. There is no other answer: what is not an event, no reader can
learn. Between processes an event is one line of JSON. The types in that file are the only definition. The compiler's side is tested against samples that they write.

An event says what happened, not how to put it. An error has its code, its place, and its fixes with what each leads to. A refusal has the call that was
refused and the grant that allows it, from our std, which made the call. No reader looks for words in a text.

## A value is described, not printed

`Debug` prints all or nothing. A session shows the start of a value and lets the reader ask for more, so there is one trait for it:

```rust
trait Describe {
    fn describe(self, ask: Ask) -> Sample;   // no deeper, longer or wider than asked
}
```

A [`Sample`](../../../crates/blaze-session/src/sample.rs) is a tree of lists, records, texts and numbers that knows how much it left out. Every struct and enum has it by itself, field by
field. A type may write its own. A type that can offer nothing is `Opaque`, with its name.

- To describe a value never changes it, never reads a file, and costs time by what was asked and not by its size. A query that has not run says that.
- A table is a list of records. The view sees that. Nothing in the session does.
- The same tree serves an editor, a debugger, JSON output and a UI.

`r7` stays in the session. A reader asks again with a path: `r7`, field `errors`, items 20 to 40. That runs no user code but `describe`.

## Rules of a view

1. **It says what it left out**, how much, and the call that gets it. A cut never looks like the end.
2. **What to do next comes first**: a fix that can be accepted, then the error, then the explanation. An error that has the same cause as one above it is a count.
3. **It repeats nothing.** It keeps what this reader was told. A second check says what is new and what is gone, and that the other 78 stay.
4. **What a program printed cannot pass for the session.** Output and values are inside a border that the text cannot close, and the view's own lines are outside. The content of a file is data, whatever it asks for.
5. **Same events, same text.** No clock, no random border, no order of a hash map. Text that was sent is never changed. Both keep the prompt cache of the model.
6. **The budget holds.** Tokens are counted by a function that is handed in. If all does not fit, whole parts go, the least useful first, and rule 1 applies. What a cell did outside and how it ended always stay.
7. **It is a pure function** of the events, what the reader was told, and the samples it asks for. So it is tested with recorded sessions, and two views can be compared on them.

## From a model to a cell

The way in is in the same package, as it depends on the model as well. It takes the reply in pieces and gives cells: from a tool call, or from a marked block in a text.
A cell can be checked as soon as it is whole. It runs only when the reply says that it is finished. It repairs nothing: to add an import is a
[behavior](live-session.md#it-helps-and-says-so) of the session, so all readers get it and the event says so.

## Several readers

Cells run one at a time, in the order in which they arrive. An event names who sent the cell. A reader may listen to all or only to its own. `undo()` of a cell is refused if a
later cell of someone else used what it made, and the answer names that cell.

## How to know that a view is good

Fewer tokens is not the goal: fewer tokens until the task is right is. So:

1. Recorded sessions give the size of the text in tokens. A change of the view shows in it at once, without a model.
2. A set of tasks, run with each view and the same model, gives tokens until right, and how many are right. Only this decides.

## Order

1. The types, `Describe`, and JSON for them. `blaze-view` with all seven rules, on recorded events.
2. The live session answers with events. `blaze session` speaks them on a pipe. `mcp_text.zig` loses its search for words.
3. `blaze mcp` and `blaze repl` become programs in Blaze over a view and a transport, built with the release. The Zig versions go when the same end-to-end test passes.
4. Several readers. The harness uses it. Tasks that compare views.
