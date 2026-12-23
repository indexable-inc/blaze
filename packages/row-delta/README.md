# Keep a question open

Start with immutable snapshots, one per branch or transaction. Project
the fields that determine the answer. An edge is a pair of resolved
identities. A file position or a display name cannot stand in for identity.

```rust
let old = row_delta::collect(records(before).where(.active), a, |e| (e.from, e.to))?;
let new = row_delta::collect(records(after).where(.active), a, |e| (e.from, e.to))?;
let mut callers = row_delta::callers(id, rounds).keep(a);
let initial = callers.apply(old.rows())?;
let changed = callers.apply(new.minus(&old)?.rows())?;
```

The first answer contains paths of positive length. The selected id appears
only if it reaches itself. Use the store's recheck walk to include the seed
unconditionally. Insertions have positive counts and removals negative counts.
Submit a revision as a single batch. A failed step leaves the previous answer
in place. Keep the old snapshot pinned until success. The limit includes the
final round that discovers no callers. It applies even to cyclic input.

`records` comes from the rows prelude. Use ordinary `where`, `sort` and
`take` before collection. A bag forgets order and preserves multiplicity.
Use its `group` and `join`, or a retained `delta::input()` plan for further
changes. Keep branches separate or include the head in every join key.
See [the delta operator contracts](/packages/delta/README.md).
