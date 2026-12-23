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
| Stay | `me.name("trial", main.head())` | one pin | disk::branch, owner service missing |
| Follow | `me.name("trial", main.follow())` | one pin then revalidate affected reads | transact, automatic replay missing here |
| Fork across machines | `me.name("mine", peer.head())` | missing objects and pin | transport missing |
| Discard | `trial.discard()` | one unlink | store.unpin |
| Preview | `main.preview(change)` | snapshot plus affected edges and checks | Snapshot::propose |
| Land | `preview.land()` | D × P and pin | disk::land |
| Compare meaning | `a.diff(b)` | changed index paths | by identity, spelling changes visible |
| Explain | `main.why(id)` | history back to last write | author and message |
| Undo | `main.undo(tx)` | later edits and inverse delta | reject intervening writes on same identity |
| Earlier state | `main.at(tx)` | 1 header | disk::index by digest, clock index missing |
| First failure | `history.first_failure(test)` | H tests worst case | chronological scan handles flaky history without checkout |
| Callers | `world.callers(id)` | B plus supplied edges | needs resolved edges per head |
| Rename | `main.rename(id, label)` | one edit plus resolved uses | Edit::Rename, caller rewrite missing |
| Move | `main.move(id, path, place)` | one edit plus path fixes | Edit::Move, import fixes missing |
| Copy | `main.copy(peer, id, fresh)` | P plus one put | Edit::Put with fresh identity |
| Subscribe | `main.since(head)` | one root per poll | store.root, notification service missing |
| Read grant | `main.give(reader, part, Read)` | one rule | enforcement service missing |
| Write grant | `main.give(writer, part, Write)` | one rule | enforcement service missing |
| Revoke | `main.revoke(grant)` | one rule | cannot recall disclosed bytes |
| Offline | `me.name("trip", main.head())` | missing objects | local pin, replication missing |
| Join | `main.land(trip.diff(base))` | delta plus concurrent writes | submit base → trip changes with original read |
| Back up | `vault.name("daily", main.head())` | missing objects | independent replica missing |
| Account | `world.usage()` | S per root for attribution | measure counts logical bytes |
| Keep | `main.keep(state, until, reason)` | pin and expiry sweep | policy below |
| Forget | `world.forget(secret)` | all reachable copies and verification | scope below |

Retention must list every live name and every explicit hold with requester,
expiry and reason. Expiry removes only that hold. To free history, sever
both parent and read links at a retained checkpoint. Shared reachability
still wins. Forget overrides holds. Inventory replicas first, quarantine
offline writers until scrubbed, rewrite affected values and incoming
edges, publish replacements, collect, then independently check absence.
A receipt must separate verified objects, failures, unknown copies and
unreachable owners. A digest alone cannot locate substrings or variants.
Never infer physical media erasure from absence in a namespace.
