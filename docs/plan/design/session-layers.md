---
status: plan
phase: partial
built: [packages/session]
summary: "The REPL as a library in four layers: a session that answers with data, transports that move it, a view that writes for one model within a token budget, and an agent loop. What each may know, the events between them, and the rules of a view."
date: 2026-12-23
---
# A session, and who reads it

## Today

The [event](../../../packages/session/src/event.rs) and [sample](../../../packages/session/src/sample.rs)
types define the data. Send it all the way to each reader so the reader can choose
what fits and ask for more. A missing grant should arrive as a refusal with the
call and the grant it needs.

| Layer | Knows | Does not know | Where |
|---|---|---|---|
| 1. Session | code, values, grants, undo | who asks, tokens, text for a reader | `compiler/`, started as `blaze session`. Types and client: `packages/session` |
| 2. Transport | how bytes travel: pipe, socket, MCP | what a cell or an event means | one small package each |
| 3. View | one reader: its budget, its tokenizer, what it was told | how code runs. It cannot run anything | `packages/view` |
| 4. Agent loop | a model, a task, when to stop | how a session or a view works inside | an application, such as the harness |

A layer uses only those before it in this table. A person's terminal is one more view. A session can have several readers, each with a view of its own.

## A value is described, not printed

Stream one JSON line per event in order. Test the compiler against samples written
by the package. Derive a description field by field for structs and enums unless the
type supplies one. Only the view needs to recognize a list of records as a table.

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

1. JSON for events and samples. `blaze-view` with all seven rules, on recorded events.
2. The live session answers with events. `blaze session` speaks them on a pipe. `mcp_text.zig` loses its search for words.
3. `blaze mcp` and `blaze repl` become programs in Blaze over a view and a transport, built with the release. The Zig versions go when the same end-to-end test passes.
4. Several readers. The harness uses it. Tasks that compare views.
