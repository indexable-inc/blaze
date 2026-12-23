---
status: current
summary: "Use Blaze interactively or one cell at a time, keep declarations in a named session, query project diagnostics and serve all of it to an agent with blaze mcp."
---
# Start with `blaze repl`

Run `blaze repl` in your project. A cell can leave out a `use` or a `?`.
Blaze checks the edit before running the cell. For example, a function
that returns an option needs `Some` around its last value.

```text
> fn answer() -> Option<i32> { 42 }
did: Some(42)
> answer()
Some(42)
```

| Behavior | Default | What Blaze does |
|---|---|---|
| `imports` | auto | Uses the only item with the missing name. |
| `question` | auto | Adds `?` where an operation needs the value inside a `Result` or `Option`. |
| `wrap` | auto | Wraps the last value in `Ok` or `Some`. |
| `borrow` | auto | Adds, changes or drops `mut` or `move` when only one form checks. |
| `clone` | auto | Copies a moved or borrowed value and reports its size in bytes, excluding heap data. Asks before changing a copy. |
| `fix` | ask | Offers other tried edits, including a choice between items with the same name. |
| `say` | on | Prints the `did:` line. Set it to `off` to hide the line and keep the edits in the session. |

Enter `behavior` to list settings or `behavior.question` to read one.
Enter `behavior.question = ask` to change it for the session. You can also
start with `blaze repl --behavior question=ask` or use the same flag with
`blaze eval` or `blaze mcp`. Repeat the flag to set several behaviors.

With `auto`, Blaze applies compatible edits together. With `ask`, it shows
what each edit leads to. Enter its letter next, or `yes` for a single choice.
Any other cell drops the offer. Without a session, `blaze eval` prints a
command you can run. With `off`, you get the original error.

Blaze tries up to four rounds and sixteen checks of edits. It runs the
cell once if it checks. Otherwise it shows the original error and what
it tried. At the top level a propagated error or missing value ends the
cell and gives `blaze eval` a nonzero exit status. A call like `r.is_err()`
still sees the result itself.

Use `--json` with `blaze eval` or `blaze repl` for one object per cell. Its `did` array
lists each behavior by `name` with its `edit`, even with `say` off.

## Keep declarations

Enter each of these lines as a cell.

```rust
fn half(x: i32) -> i32 { x / 2 }
let n = 84
half(n)
```

The last cell prints `42`. Cells follow `blaze-2027`, so `n + n` gives the right number or stops the cell
with a panic; it never wraps.

Open braces, parentheses and brackets continue a cell
on the next line. Use Up and Down to recall lines, Left and Right to edit,
Ctrl-C to cancel input and Ctrl-D on an empty line to leave. Piped input uses
the same cell boundaries without prompts or history.

Use `:sig PATH` to inspect a declaration in the current project, `:help` to
list commands and `:quit` to exit. The exit status follows the last cell.

## Work without a terminal

```sh
blaze eval --session dev 'let n = 21'
blaze eval --session dev 'n * 2'
```

The second command prints `42`. `blaze repl --session dev` opens the same session. Without a name, each
`blaze eval` stands alone and the REPL forgets its declarations on exit. Use `blaze eval -` to read one
expression from stdin.

Sessions live under `~/.blaze/repl`. Names have 1–64 ASCII letters, digits, underscores or hyphens, are case
sensitive. Close one writer before opening another.

On Apple silicon macOS the REPL, eval and MCP use a live host when the sandbox permits it.
This integration awaits runtime testing. Keep the same compiler, directory, grants and granted environment
when reopening a name. A named host exits after 30 idle minutes. Its values and items are then gone.
Behavior settings remain on disk.

Each successful code cell runs once. Bindings, mutations and items carry over. A later definition replaces
the item of the same name. For example, enter these lines as separate cells in a fresh REPL.

```rust
let mut v = vec![10]
v.push(20); v.len()
undo()
v.len()
```

The last expression gives `1`. A stored expression result has the name `rN`, where N counts submitted cells
from one. Failed cells and undo leave gaps. A borrowed temporary has only its initial sample.
Describing a query leaves it unevaluated. Use `.run()?` for its rows.
The [session pipe](session.md) lets a reader ask for a different part of a stored value.

A panic or a stopped cell leaves the previous values intact. `undo()` restores one of the last eight
states per call. Neither reverses effects outside the process, such as a file write.

If the first answer announces replay, only items and simple literal bindings persist.
This also applies to old sessions with replay declarations. Calls in a standalone binding
can then fail with `CannotReplayLet`. Group the binding and its uses in a block to run them once.

## Search and change files

```rust
walk("src").where(.name.ends_with(".rs")).lines().where(.text.contains("TODO")).take(5)
read("Cargo.toml")
edit("Cargo.toml").replace("0.1.0", "0.2.0")
walk("src").where(.name.ends_with(".rs")).edit().replace_all("TODO", "DONE")
```

Search prints `path:number: text`. Use `.count()` for a total. Edits preview a diff.
`replace` requires exactly one match. Append `.write()` to apply the plan, or use
`write(path, text)` to write a whole file immediately. Grant the containing
directory with `--grant fs=rw:PATH`. Each cell reads afresh. Walks skip `.git`
but include ignored files.

## Ask about this project

```sh
blaze eval 'project.check().where(.code == "E0507")'
blaze eval 'project.build("server")'
blaze eval 'project.test("parser")'
blaze eval 'project.sig("parse")'
```

The first prints `[]` when no error has that code. Build takes an optional binary
name and test takes an optional test filter. Start the cell with one direct `project.` call. Arguments are string literals.

Chain `.where(...)`, `.sort(...)` or `.take(...)` to query the rows. A row has
`crate_name`, `file`, `line`, `code` and `message`. An unknown line is zero.
Signature rows use code `sig` and carry the Rust signature in `message`.

Check and build return diagnostics. Test also reports a `test_failed` row per
failed harness. Test programs can print their own output. Filtering leaves
the project command's failure status intact. After more than 20 diagnostics
or failed harnesses, the command line suggests a query for the most frequent
code. CI and JSON output omit the hint.

## Preview and write fixes

```sh
blaze eval 'project.check().fix()'
blaze eval 'project.fix("job.rs:12", "a")'
blaze eval --grant fs=rw:src 'project.check().fix().write()'
```

Each diagnostic has `.fixes`. A fix gives its label, name, kind, edits, crate
scope, outcome, errors removed and first new error. Blaze tries up to eight
per file and 32 per run, in diagnostic order. An unchanged error stays visible
so you can see why a candidate was skipped.

`.fix()` previews the checked `sure` edits and lists unselected rows. The first
edit wins an overlap. Use the full path if a suffix matches twice. Append
`.write()` to either preview with a write grant for every containing directory.
It refuses stale files and choices that add an error. Each call starts a fresh
check. The exit status reflects that check.

## What a cell may do

An ordinary cell can read the current directory. It cannot write, use the network or see the environment.
`blaze eval`, `blaze repl` and `blaze mcp` give more with `--grant net`, `--grant fs=ro:PATH`,
`--grant fs=rw:PATH` or `--grant env=NAME`. Confined execution requires macOS or Linux with Landlock.

The only variable that a cell always has is `TMPDIR`, a private folder that goes when the host or standalone cell exits. On Windows
these are `TMP` and `TEMP`, and `SystemRoot`, which the system needs to load its libraries. Live cells report the grant for a missing variable when the standard library looks it up. The tests that `project.test` runs are not cells: they have the
environment, as with `blaze test`.

For a `project.` cell the host checks the query, runs the requested command in the current directory
and gives the confined cell up to 1 MiB of rows in a private file for live cells or on stdin for replay. The cell cannot
request another command over that stream.
REPL input is limited to 1 MiB per cell and captured output to 64 MiB.

## Give it to an agent

`blaze mcp` serves the REPL over the Model Context Protocol on stdin and
stdout. The agent gets one tool, `blaze`, with one argument, `code`: a cell.
Start it in the project, as Claude Code does:

```sh
claude mcp add blaze -- blaze mcp
```

Other clients take a line in their JSON configuration. Set the working
directory to the project if the client does not:

```json
{ "mcpServers": { "blaze": { "command": "blaze", "args": ["mcp"], "cwd": "/path/to/project" } } }
```

Each server has a session of its own in memory, which ends with the server.
Name one with `blaze mcp --session dev` to keep it. No other process can open
that session while the server runs.

Start with `blaze mcp --behavior question=ask` to review each proposed
`?`. Send `yes` as the next cell to accept a single offer, or send a
letter to pick one. The answer shows applied edits on a `did:` line.
`structuredContent.did` lists each edit by `name` and `edit` even when
`behavior.say = off` hides that line.

Program output and diagnostics share one answer. In live sessions, lines from
program output and values start with `| `. A failed cell is a result with `isError`, never a protocol error.
The server keeps the first 24 KiB and the last 8 KiB of an answer and says how
many rows and bytes it left out. Cells run one after the other.

A cell is stopped after 60 seconds, with the time to compile it and to run a
command of `project`. `blaze mcp --limit SECONDS` changes that. The answer says
so and has what the cell printed until then. Changes to files stay. A client
that cancels a call also ends its cell. Live cells in `blaze repl` and `blaze eval --session NAME` also default to 60 seconds of execution. Use `--limit SECONDS` to change that limit.

Cells have the rights of `blaze eval`. Give all cells of a server more when
you start it, for example `blaze mcp --grant net --grant fs=rw:/tmp/out`.
A cell cannot do that. When the system refuses an access, the answer names the
flag that would allow it. Paths and variables must exist, and no path may allow writes to
`~/.blaze`, which holds the programs of the next cells.

The server speaks revision 2025-11-25 of the protocol and older ones that start
with `initialize`. It answers a newer client with an error that sends it back
to `initialize`, because revision 2026-07-28 has no sessions.

See [planned extensions](plan/design/repl.md).
