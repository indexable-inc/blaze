---
status: current
summary: "Use Blaze interactively or one cell at a time, keep declarations in a named session and query project diagnostics."
---
# Start with `blaze repl`

Run `blaze repl` in your project. Enter each of these lines as a cell.

```rust
fn half(x: i32) -> i32 { x / 2 }
let n = 84
half(n)
```

The last cell prints `42`. Cells follow `blaze-2027`, where arithmetic that may overflow is an error, so
`fn double(x: i32) -> i32 { x + x }` is refused.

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
sensitive and are shared across directories. Close one writer before opening another.

Put one function, struct, enum, trait, impl, type alias, constant
or simple binding in its own cell. Each cell builds on the declarations before it, in an ordinary `blaze-2027`
package. A rejected declaration leaves the session
unchanged. Expressions run once. Mutations do not carry over.

Blaze rebuilds `let name = value` from source. It accepts literals, tuples and
simple literal arithmetic. It refuses calls and other initializers it cannot
safely replay with `CannotReplayLet`, before executing them. To run an effect
once, enter an expression or put the binding inside a block expression.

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

An ordinary cell can read the current directory. It cannot write or use the network. To give a single
evaluation more access use `--grant net`, `--grant fs=ro:PATH` or
`--grant fs=rw:PATH`. Confined execution requires macOS or Linux with Landlock.

For a `project.` cell the host checks the query, runs the requested command in the current directory
and sends up to 1 MiB of rows to the confined cell on stdin. The cell cannot
request another command over that stream.
REPL input is limited to 1 MiB per cell and captured output to 64 MiB.

See [planned extensions](plan/design/repl.md).
