# blaze-rows

Blaze plans filters at compile time from the typed code of each closure.
This crate requires the native compiler with version 2 quotes and `blaze_code_run`.

```rust
use blaze_rows::prelude::*;

fn main() -> Result<(), blaze_rows::Error> {
    ls("src")
        .where(.name.ends_with(".rs") && .size > 10k)
        .sort(-.size)
        .take(10)
        .show()
}
```

`ls` lists one directory in name order. `walk` visits subdirectories depth first,
even when their own rows fail a filter. Neither descends into symlink entries.
Directories have size zero. Paths must be UTF-8. An I/O error ends the scan and
reports the path.

`explain()` shows the steps without opening the directory. For example, if
`is_new` may do I/O, its step reads `check is_new(path) after size: it may do io`.
`run()` collects the rows, `count()` counts them and `show()` prints files with
their sizes. Each consumes the query except `explain()`.

In a live cell, leave the query as the last expression. The session scans it
once to count matches and keeps a page of row samples. JSON and MCP expose
the columns in `sample.List.items`. To read the next page of a saved result,
use `page(&r1, 10)`. A new scan sees changes to the files. For a standalone
cell, use `blaze eval --skip 10 'ls(".")'`. An edit shows a diff. Only an
explicit `.write()` applies it.

A name, path or directory check can save a metadata read. In `a && b` or
`.where(a).where(b)`, b can move ahead when it can only allocate and a can
only allocate, panic, diverge or run without a bound. This can suppress a panic
in a. A check that may panic stays behind its guard. I/O, blocking, suspension,
state and position effects prevent movement in both directions. A closure
containing opaque code runs intact once per row that reaches it.

Sorting is stable. A direct key already in source order, including
`.sort(.name.clone())` on a listing when the clone only allocates, needs no sort.
Without a remaining sort, `take(n)` stops the scan early. Immediately after a
sort it bounds the heap to n rows. With `-.size`, a file that cannot win needs
no output path or row unless a check requires it. Listings are buffered separately
for name order. Statistics and cost estimates are out of scope.

## Channels

`channels()` lists [channels](/packages/channel/README.md) in name order.
Each row has `name`, `shape` and `rows`. An empty channel has zero rows.
Listing an absent directory returns no rows.

```rust
let jobs = channel("jobs")?;
jobs.send("build")?;
let messages = jobs.rows().run()?;
channels().where(.rows > 0).sort(.rows).show()?;
```

## Search and change files

```rust
walk("tests/fixtures").where(.name.ends_with(".txt")).lines().where(.text.contains("TODO")).take(5)
walk("tests/fixtures").lines().sort(.number).take(1)
walk("tests/fixtures").lines().count()
read("tests/fixtures/notes.txt")
edit("tests/fixtures/notes.txt").replace("draft", "revision")
walk("tests/fixtures").where(.name.ends_with(".txt")).edit().replace_all("TODO", "DONE")
```

File checks run before opening regular files. Recursive walks skip `.git` and
include ignored and untracked files. A line has `path`, one-based `number` and
`text` without LF or CRLF. Output cuts after 200 characters with `…`.
The scan validates one file at a time and counts non-UTF-8 files in `skipped`.
`count()?` returns the row count in `rows`, `run()?` returns the collected lines
in `rows`. Showing and counting stream. Sorting retains matching rows, bounded
by an immediate `take(n)`. Without sorting, take stops opening files.

`read(path)?` returns UTF-8 text. `write(path, text)` replaces the whole file
immediately. An edit shows a preview of up to four differing line positions per
file. Chain literal replacements in order. Each `replace` requires exactly one
occurrence, including overlapping candidates. `replace_all` counts non-overlapping
matches. A batch retains snapshots of files matching the first replacement.
Later replacements operate on those files. Only changed files are listed or written.

Append `.write()` to apply. Grant the containing directory with
`--grant fs=rw:PATH`. Each cell creates a fresh plan. Within a plan, a failed
replacement prevents every write. Blaze checks a batch for stale inputs up front,
then rechecks each file before renaming its completed sibling over it. A writer
can still race the final check and rename. Publication is atomic per file.
An I/O failure can leave earlier files in a batch published.

The CLI embeds this crate at build time. Run `blaze test packages/rows`
from the repository root to run [these examples](tests/cells.bl).
Keep new modules in the embedding list in [sources.zig](/compiler/sources.zig).

## Supplying rows

Implement `Source` and pass it to `Query::new`. In `scan`, run the supplied
checks and stop when `emit` returns false. A source with only complete rows
uses `Entry = ()`, `Size = ()` and calls `tests.row` as in `src/project.bl`.
Scans borrow the source. Implement `previewable(self) -> bool` only when a
scan is finite and read-only. Filters and sort keys must also pass the
planner's effect check for the query to run during display.
For staged access, declare `FIELDS` in row declaration order. Each field maps to
a same-named entry field by index, the path, the size or the complete row.
See `src/files.bl` for the stage calls and stable descending size cutoff.
`ordered()` identifies an ascending field by index.

A custom `files::Disk` returns immediate names, directory flags and a metadata
handle for each entry. `stat` receives the entry and must leave symlinks unfollowed.
Use `Handle = ()` for a fake disk keyed by name.
Implement `storage::Storage` on a shared disk handle for lines and edits.
See [tests/text.bl](tests/text.bl) for simulated interruption before rename.

Quotes are limited to 256 nodes (`rows_node_limit`) and each generated stage
to 16 KiB (`rows_program_too_long`). Invalid generated code is a compile error
(`bad_code`).

## Pinned snapshots

`records(items).where(.cost > 2).sort(.cost).take(1).run()?` queries a
borrowed slice of user-defined items. The result borrows the original rows.
Keep the snapshot alive until the last reader finishes. Call `.explain()`
before consuming the query. For examples of questions over code and their
evidence requirements see [Forty questions](/compiler/design/questions.md).
