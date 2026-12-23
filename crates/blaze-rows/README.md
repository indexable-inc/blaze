# blaze-rows

Blaze reads the typed body of a closure through `blaze_code_of`. The crate uses that
information to skip unnecessary file metadata reads. It requires the native Blaze compiler.

```rust
use blaze_rows::prelude::*;

fn main() -> Result<(), blaze_rows::Error> {
    ls("src")
        .r#where(|row| row.size > 10000)
        .sort(|row| -row.size)
        .take(5)
        .show()
}
```

`ls` lists one directory in name order. `walk` visits subdirectories depth first,
including those whose own rows fail a filter. It never descends into symlink entries.
Directories have size zero. Paths must be UTF-8. An I/O failure ends the query and
reports the path.

`explain()` describes the plan without opening the directory. `run()` collects the rows,
`count()` counts them, and `show()` prints their sizes and paths. Each consumes the query
except `explain()`. Sorting is stable. An immediately following `take(n)` bounds the sort
heap to n rows. Directory listings are buffered separately for name ordering.

To supply a different source, implement `Source` and pass it to `Query::new`.
The planner offers one conjunct at a time to `accept`. Inspect `code.node(id)` and use
the supplied function on capture ids to get their values. Return true only if the
source stored an equivalent filter that cannot panic or cause side effects. Returning
false closes the prefix for all later filters. A sort or take also closes it.
`rows` yields results in source order. Every original predicate runs on the rows that
reach its step. A `check` line shows the whole predicate when any part stayed in place.

For a different filesystem, implement `files::Disk` and use
`Query::new(Files::new(disk, path, recursive))`. A listing must report immediate
entry names and directory flags without following links. Only surviving
non-directory entries need a size lookup.
