# Code in a session

One name has an owner, a head and optionally a parent to follow. Forking,
branching, backing up and working offline differ in who owns the name,
which objects are local and whether the parent moves. A frozen state is a
digest. Hold a root for the duration of a query.

These are target REPL expressions. The last column names the available
library operation or the missing layer. N counts identities including
tombstones, H counts changes, D counts changed identities, B counts
branches and S counts stored objects plus edges. P is one index path
(at most 129 nodes). Costs count object visits, plus bytes transferred.
Every disk pin currently adds a full reachable graph validation.

| Intent | Session expression | Cost | Support |
|---|---|---|---|
| Open | `main.open()` | 1 root and 1 header | disk::index |
| Read | `state.get(id)` | P and one value | Index::get |
| Stay | `me.name("trial", main.head())` | one pin | disk::name, owner service missing |
| Follow | `me.name("trial", main.follow())` | one pin or diff plus bulk snapshot and publication | disk::refresh reapplies hand edits, function replay missing |
| Fork across machines | `me.name("mine", peer.head())` | S and pin | store.send and receive, transport missing |
| Discard | `trial.discard()` | one unlink | store.unpin |
| Preview | `main.preview(change)` | snapshot plus affected edges and checks | Snapshot::propose |
| Land | `preview.land()` | D × P and pin | disk::land |
| Compare meaning | `a.diff(b)` | changed paths, up to N × P when splits move | disk::diff by identity, spelling changes visible |
| Explain | `main.why(id)` | history back to last write | disk::why returns author and message |
| Undo | `main.undo(tx)` | later edits and inverse delta | disk::undo and proposal reject intervening writes on same identity |
| Earlier state | `main.at(tx)` | 1 header | disk::index by digest, clock index missing |
| First failure | `history.first_failure(test)` | H tests worst case | disk::first_failure scans nonmonotone history without checkout |
| Callers | `world.callers(id)` | B plus supplied edges | callers needs resolved edges per head |
| Rename | `main.rename(id, label)` | one edit plus resolved uses | Edit::Rename, caller rewrite missing |
| Move | `main.move(id, path, place)` | one edit plus path fixes | Edit::Move, import fixes missing |
| Copy | `main.copy(peer, id, fresh)` | P plus one put | disk::copy needs a fresh identity |
| Subscribe | `main.since(head)` | one root per poll | Subscription::poll coalesces heads |
| Read grant | `main.give(reader, part, Read)` | linear in grants | Name::give and read_as, authentication missing |
| Write grant | `main.give(writer, part, Write)` | linear in grants | Name::give and land_as, authentication missing |
| Revoke | `main.revoke(grant)` | linear in grants | Name::revoke cannot recall disclosed bytes |
| Offline | `me.name("trip", main.head())` | S | send and receive then pin locally |
| Join | `main.land(base.diff(trip))` | delta plus concurrent writes | disk::edits supplies base → trip changes with original read |
| Back up | `vault.name("daily", main.head())` | S | store.send to an independent store |
| Account | `world.usage()` | S per root for attribution | store.usage emits root, digest and logical bytes |
| Keep | `main.keep(state, until, reason)` | pin, constant expiry check | disk::keep, held, expire and checkpoint |
| Forget | `world.forget(secret)` | S per root and match plus pin costs | store::redact_all, scope below |

Retention must list every live name and every explicit hold with requester,
expiry and reason. Expiry removes only that hold. To free history, sever
both parent and read links at a retained checkpoint. Shared reachability
still wins. Forget overrides holds. Inventory replicas first, quarantine
offline writers until scrubbed, rewrite affected values and incoming
edges, publish replacements, collect, then independently check absence.
A receipt must separate verified objects, failures, unknown copies and
unreachable owners. A digest alone cannot locate substrings or variants.
Never infer physical media erasure from absence in a namespace.

## What runs today

Inside a locked store callback these are ordinary library expressions.
The owner holds the grant table and assigns unique labels within the store.
Only expose read_as and land_as to clients after authenticating the actor.
The low-level store handle gives full access. No network service is installed.

```bl
let head = db.root("main")?;
let state = code_store::disk::index(cx, db, head)?;
let row = state.get(cx, db, id)?;
let last = code_store::disk::why(cx, db, head, id)?;
code_store::disk::diff(cx, db, old, state, report)?;
let inverse = code_store::disk::undo(cx, db, transaction, mut scratch)?;
db.send(head.ok_or(store::Error::Name)?, |id, bytes| backup.receive(id, bytes))?;
db.usage(attribute)?;
```

After receiving, pin the head in the destination before releasing its lock.
Acquire distinct stores in a consistent order. Do not send an entire head
on the strength of a grant to one identity. A checkpoint starts an open
history with current values and tombstones. Expire holds by name and call
collect. A hold on one commit also keeps all its ancestors. There is no
scheduler. A checkpoint loses provenance once those ancestors are collected.

For a known file digest use `db.forget(id, replacement)?`. For a literal
use `store::redact_all(replicas, needle, replacement, removed, report)`.
Inventory every store, cache and backup explicitly, including disconnected
ones with no handle. Quiesce imports and writers throughout. Each matching
file payload is replaced **in full**. Inspect `db.containing(needle, emit)?`
first and ensure the replacement is valid for every matching field.
A successful report covers reachable file payloads and collection of
unreachable objects at that instant. Receipts attest a local absence check,
without signatures. A failure may leave only some roots rewritten. Retry
before allowing reads. Temporary files, names, encoded variants, external
exports, unknown replicas and physical blocks are outside this check.
No automatic quarantine prevents a stale peer from reintroducing data.
