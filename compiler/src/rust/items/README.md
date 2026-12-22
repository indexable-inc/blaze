# Item queries

From `compiler/`, run `zig build test -Dfilter=rust.items`. The parser fixture
is for isolated declarations.

```sh
zig build ladder -- "$library/core" --rung=items --failures
python3 src/ladder/items_oracle.py "$library" "$scratch"
zig build ladder -- --rung=items --oracle "$scratch"
```

Use an empty scratch directory. The script generates rustdoc JSON from the
installed rust-src and selects declarations present verbatim in the supplied
library. It wraps renamed declarations in one trait and compares input and
output shapes, constness and safety. It excludes external binders and aliases.
The rate covers the query table, item answers and index on the generated
declarations. It does not measure name resolution, parsing or whole-library speed.

## Real roots

Names, items, bodies and flow use the same sysroot plan. Pass the library
directory for the entire dependency closure. Passing members selects their
results. Corpus roots automatically share the pinned libraries and index.

```sh
zig build ladder -Doptimize=ReleaseFast -- --rung=items "$library"/{core,alloc,std} --failures
zig build ladder -Doptimize=ReleaseFast -- --rung=items "$subset" --unlocked --jobs=4
zig build ladder -Doptimize=ReleaseFast -- --score --jobs=4
```

The score includes the pinned sysroot and the first 300 corpus roots. Reserve
`--score --all` for the final 5,000-root measurement. Each mode replaces its
own ledger in `~/.blaze/ladder-{300,5000}.ledger` after comparing it with the last one.
The lex and syntax columns count source files loaded by names. Their time
is included in names. The top five reasons rank sole blockers on each rung.

For a subset, use a directory with the first 300 rows of the corpus
`top5000.tsv` and symlinks to its `src` and `index`. Item diagnostics group by
definition and syntax kind. Missing registry sources include the package
selected by the planner when available. Answers count completed queries.
An incomplete index or failed checks still prevent crate completion.
Corpus runs charge arena reservations and symbol storage against a shared
6 GB budget. A rejected allocation can surface as `CorpusMemoryLimit`.
Registry caches above 64 MiB are recycled between roots. Use `/usr/bin/time -l`
on the ReleaseFast ladder executable for peak RSS including allocator overhead.

## Ownership

* Pass immutable crates and their definition counts in crate-id order to
  `Database(Names).init`. Use the session's symbol and type interners with
  thread-safe backing allocators.
* To share a sysroot, set `session.base` to its indexed database. The
  exact crate pointers in that database must prefix the new plan. Keep the
  base alive. Definition locations, impl buckets and the checked bodies and
  graphs of the library cross the boundary. Such a body is worked out in the
  library's own database, so it cannot read an impl of the crates above it.
* Create one worker per concurrent lane. Its arena and the name tables must
  outlive all users of the answers. Set `worker.current` for crate-relative
  `traitsInScope` calls. Collect faults from every lane, including the one
  that first computed a failed answer.
* Set `worker.query_scratch` to a reclaiming allocator for body checks and
  method comparisons. Query results still live in the worker arena.
* Build the index before asking for inferred closure signatures. The first
  request checks the owner and caches all sibling closures together.
* Call `buildIndex` once before sharing the index. Run orphan, coherence and
  well-formedness checks separately. Failed arguments remain candidates.
  `buildIndex` returns `error.Reported` after publication if headers lack
  a trait or inherent receiver key. Inspect `db.index.unplaced.items` before
  treating absence as proof that no implementation exists.
* After workers join, `cache.Record.freeze` exports queried answers as words,
  with a per-definition offset table in topic order. Struct fields follow
  declaration order. Slices start with a length, unions with a tag and optional
  values with a presence bit. Generic parent links are definition ids. The
  record needs matching symbol and type interners. Rebuild the index on load.

The names and items library reports show the first source site for each
fault group, with a zero-based byte offset and a short excerpt. Expanded
code points to the outer call. Groups without a site show the crate path.
