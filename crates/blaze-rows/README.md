# blaze-rows

Blaze reads the typed body of a closure through `blaze_code_of`. The planner moves
filters it understands into the directory scan. Use the native Blaze compiler.

```rust
use blaze_rows::prelude::*;
use bstd::{Cx, fs::{Dir, ReadOnly}, out::Out, path::Path};

fn largest(path: &Path) -> Result<(), blaze_rows::ShowError>
    using dir: &Dir<ReadOnly>, cx: &Cx, out: &Out {
    ls(path).where(.size > 10k).sort(-.size).take(5).show()
}
```

Pass a checked path such as `&Path::new("src")?`. A query retains a read-only
handle to the supplied directory. `ls_all()` lists that directory and `ls(path)`
lists one folder beneath it. `walk(path)` visits subdirectories depth first,
including those whose own rows fail a filter. It never descends into links.
The explicit forms are `dir.ls_all()`, `dir.ls(path)` and `Listing::walk(&dir, path)`.
The last spelling disambiguates bstd's visitor method. A flat handle permits
only `ls_all`.

Entries arrive in name order with sizes. Directories have size zero.
A row's `name` is a string and its `path` is a relative bstd `Path`.
Use `.path.as_str().starts_with("a")` for a text prefix the planner can push
down. A filesystem failure ends the query with an `FsError` naming the path.

`explain()` describes the plan without opening the directory. `run()` collects
the rows, `count()` counts them, and `show()` prints their sizes and paths.
Each consumes the query and uses a `Cx` except `explain()`. Printing also
requires an `Out`. Sorting is stable. An immediately following `take(n)` bounds
the sort heap to n rows. The scan retains one listing per active directory.

To supply a different source, implement `Source` and pass it to `Query::new`.
The planner offers one conjunct at a time to `accept`. Inspect `code.node(id)` and use
the supplied function on capture ids to get their values. Return true only if the
source stored an equivalent filter that cannot panic or cause side effects. Returning
false closes the prefix for all later filters. A sort or take also closes it.
`rows` yields results in source order. Every original predicate runs on the rows that
reach its step. A `check` line shows the whole predicate when any part stayed in place.
