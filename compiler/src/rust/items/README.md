# Item queries

From `compiler/`, run `zig build test -Dfilter=rust.items`. The parser fixture
is for isolated declarations. The real ladder requires `rust.names`.

```sh
zig build ladder -- "$library/core" --rung=items --failures
# Until names lands, test its committed sources without changing the checkout.
python3 src/ladder/items_snapshot.py rust/names-1221 "$library/core" --jobs=1
python3 src/ladder/items_oracle.py "$library" "$scratch"
zig build ladder -- --rung=items --oracle "$scratch"
```

Use an empty scratch directory. The script generates rustdoc JSON from the
installed rust-src and selects declarations present verbatim in the supplied
library. It wraps renamed declarations in one trait and compares input and
output shapes, constness and safety. It excludes external binders and aliases.
The rate covers the query table, item answers and index on the generated
declarations. It does not measure name resolution, parsing or whole-library speed.

## Ownership

* Pass immutable crates and their definition counts in crate-id order to
  `Database(Names).init`. Use the session's symbol and type interners with
  thread-safe backing allocators.
* Create one worker per concurrent lane. Its arena and the name tables must
  outlive all users of the answers. Set `worker.current` for crate-relative
  `traitsInScope` calls. Collect faults from every lane, including the one
  that first computed a failed answer.
* Call `buildIndex` once before sharing the index. Run orphan, coherence and
  well-formedness checks separately. Failed headers prevent index publication.
* After workers join, `cache.Record.freeze` exports queried answers as words,
  with a per-definition offset table in topic order. Struct fields follow
  declaration order. Slices start with a length, unions with a tag and optional
  values with a presence bit. Generic parent links are definition ids. The
  record needs matching symbol and type interners. Rebuild the index on load.
