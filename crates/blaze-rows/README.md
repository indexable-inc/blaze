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

## Supplying rows

Implement `Source` and pass it to `Query::new`. In `scan`, run the supplied
checks and stop when `emit` returns false. A source with only complete rows
uses `Entry = ()`, `Size = ()` and calls `tests.row` as in `src/project.rs`.
For staged access, declare `FIELDS` in row declaration order. Each field maps to
a same-named entry field by index, the path, the size or the complete row.
See `src/files.rs` for the stage calls and stable descending size cutoff.
`ordered()` identifies an ascending field by index.

A custom `files::Disk` returns immediate names, directory flags and a metadata
handle for each entry. `stat` receives the entry and must leave symlinks unfollowed.
Use `Handle = ()` for a fake disk keyed by name.

Quotes are limited to 256 nodes (`rows_node_limit`) and each generated stage
to 16 KiB (`rows_program_too_long`). Invalid generated code is a compile error
(`bad_code`).
