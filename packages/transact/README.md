# Transactions

[Three bodies to copy](/packages/transact/src/examples.bl) transfer money,
claim a task and move a definition with its callers. The caller owns the
storage. The body gets only a transaction and its explicit input.

```bl
let mut bank = transact::examples::Table::new([Some(10); 8]);
bank.bank = true;
let mut journal = [None; 16];
let mut main = transact::Name::new(1, bank, &mut journal);
let reader = main.read();
let pending = main.preview(transact::examples::transfer, (0, 1, 3))?;
let index = main.commit(pending)?;
assert_eq!(reader.rows()[0], Some(10));
assert_eq!(main.read().rows()[0], Some(7));
```

Use `land(f, input)` to do both steps in one turn. Drop a preview on
cancellation. The first lost comparison buys an exclusive rerun. A body
cannot wait for the world. A nested call shares the trace. Wrap a fallible
part with `tx.part(f, input)` to give back only its writes and messages.

## Boundary

Implement `State` once. Copying the root must isolate writes. Use small
values or handles to immutable data. A key has one canonical identity.
A put changes only that key and derived indexes. Queries have exact,
comparable answers. An interval query must capture boundaries, order and
membership. A query for the existence of a caller may return a bool.
Include the author and intent in Input for diagnostics.

A body has a `pure fn` type. No capability is supplied. Deterministic
state methods, immutable roots, complete query answers and the merge laws
are obligations of the implementation. A pure signature alone cannot
prove those obligations. The missing general primitive is a checked claim
on a generic operation, for example
`valid(a) && valid(b) implies valid(join(a, b))`.
[converge](/packages/converge/src/lib.bl) checks order, grouping and
repetition on supplied triples. Its disconnected entry point permits
only joins with lower-bound claims, and refuses arbitrary predicates
before calling the body. A passing sample proves no universal claim.

The const bound N counts trace events, including save and restore. An
overflow fails the whole attempt. Each record holds a root and its trace.
Validation walks the trace, redoing queries against the root at that
point. Distinct write keys are found by comparing the earlier writes,
quadratic in the trace length. The bank maintains its sum along with each
write so checking it never walks the accounts. Full journals refuse
publication. Keep roots alive for readers and undo. There is no automatic
history collection.

## Code store

The store owns syntax, definitions, checks, disk and publication.
[Rows](/packages/transact/src/rows.bl) can borrow its current snapshot
without importing that package here. For a move whose input is an identity
and target digest and whose query answers are booleans, the projection is

```bl
type Code<'a> = transact::rows::Rows<'a, code_store::Row, code_store::Id,
    code_store::Value, (code_store::Id, code_store::Digest), bool, 32>;

pure fn project(row: &code_store::Row) -> (code_store::Id, Option<code_store::Value>) {
    (row.id, row.value)
}

let root = Code::new(snapshot.rows, project);
```

Use a new overlay on each freshly opened head. Turn each pair from
`preview.changes()` into a change with that id and either `Edit::Put(value)`
or `Edit::Remove`. Propose on the exact head, check the proposal and land
through the store. A lost root comparison invalidates the verdict. Reopen
and preview again. A preview alone never authorizes sending mail.

## Driving a name

Give each name its own stable number. On a parent publication call
`child.follow(&parent, scratch)` between steps, then notify descendants.
Scratch needs one slot per local transaction. On failure inspect
`blocked()`. A follow that would change an existing message number's
payload stops even if the new state would otherwise be valid. Pinning
detaches permanently. Undo appends an inverse only when the suffix still
validates. For a sent effect write a compensating transaction.

Drive [checkpoint](/packages/transact/src/recovery.bl) into a fresh
generation and publish its root atomically. Poll `pending()` only on the
durable generation. Send the number along with the payload, deduplicate
at the receiver, then checkpoint the acknowledgement. Recover with
`root.open` on a working copy of the published rows. The simulator keeps
typed images. A persistent adapter needs stable code identities for
function values and durable storage for the referenced roots.

[measure::run](/packages/transact/src/measure.bl) takes caller-owned
journals and a monotonic nanosecond clock. It measures simultaneous
previews on a single owner, checks the total after each run and returns
six rates plus follow time and the rerun count. The expected count is 50.
