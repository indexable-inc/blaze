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

Enter `behavior` to see the settings. To review each proposed `?`, enter
`behavior.question = ask`. Enter the letter of a choice or `yes` for a single
offer. Any other cell drops the offer. Use `off` to see the original error.
Even with `behavior.say = off`, JSON output lists applied edits in `did`.

## Keep declarations

Enter each of these lines as a cell.

```rust
fn half(x: i32) -> i32 { x / 2 }
let n = 84
half(n)
```

The last cell prints `42`. Use Ctrl-C to cancel input and Ctrl-D on an empty
line to leave. The exit status follows the last cell.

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

Chain `.where(...)`, `.sort(...)` or `.take(...)` after one direct project call
with literal arguments. Filtering leaves the command's failure status intact.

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

Tests launched by `project.test` inherit the environment. A cell can read up
to 1 MiB of project rows. Input is limited to 1 MiB per cell and captured
output to 64 MiB.
Live cells name the grant for a missing variable when the standard library looks it up.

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

In live sessions, lines from program output and values start with `| `.
A failed cell returns `isError`. The server keeps the first 24 KiB and last
8 KiB of long answers and reports how much it omitted.

Cells run one at a time. The default 60-second limit includes compilation
and project commands. Cancellation and timeouts leave file changes in place.
Grant access when starting the server. Each grant applies to every cell.
Paths and variables must exist. Keep `~/.blaze` outside write grants because
it holds programs for later cells.
