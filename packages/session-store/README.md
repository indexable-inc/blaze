# Working on one store

Open a local session with `session::code::open`. This is the typed library
interface, separate from the live compiler's transport. It uses the
code-store, transact, git-view and git-view-store packages together.
Git stays authoritative. Give each experiment a fresh store and an empty,
private output directory. Nothing here discovers or removes worktrees.

1. Import with `git_view::Folder::receive` on a `git_view_store::Branch`.
   Keep the source root pinned and call `code_store::disk::open` with that
   head for both head and read. Pass the ready snapshot to
   `session_store::open(arena, "main", &snapshot)` once.
2. `main.branch("trial")` shares the index. `trial.edit(batch, check)` takes
   one slice of store changes, including a signature and its callers.
   `trial.rename(id, label)` and `trial.r#move(id, owner, place)` take interned
   digests. Moving a row does not repair imports. Supply those changes in
   the same batch. The check sees the complete candidate.
3. `main.land(&trial, check)` compares the edited identities with their
   values at the fork and checks the combined state before publication.
   Fork again for new work after landing. `main.at(0)` is the initial state,
   `main.time()` counts publications, and `main.definition(id).history()`
   yields revision and value pairs. `main.undo(0)` undoes the first
   publication only if still latest. Undo is another publication.
4. `main.transaction(author, message, changes)` includes everything since
   disk import, even on a nested fork. Open the current disk head with
   that transaction's read root. Use `Snapshot::propose` with old and new
   dependency edges, then `session_store::disk::publish` with the resulting
   verdict. Retry requires another comparison and check. Use Open for an
   unchecked edit. Reopen the published root for subsequent saves.
5. `main.read().project(...)` takes the compiler's resolved written ranges
   grouped by identity and syntax digest, and a label lookup. Bind each
   declaration too. Convert world file offsets to item offsets including
   the leading gap. Refuse unknown targets, ambiguous words or a missing
   binding set. Never infer these from spelling. The outline-to-store ID
   join and invalidation on resolution changes still belong to the caller.
6. Use `view.export` with fresh metadata for edited text.
   `view::checkout` writes a requested ordinary-file view with local edit
   protection. Feed `view::saved` the same published snapshot and its
   projected view on a save event. Unpublished or stale views cannot save.
   Reproject after publication. Nonordinary
   modes and sparse placement need a separate view or normalization.
   Keep Git as the recovery source until replay has been verified.

## Comparison

`measure::run` accepts 1,000 pre-interned batches, a monotonic nanosecond
and cumulative arena byte sampler, and a check. The first fork is included
in the ten. The arena delta excludes the branch handle, any borrowed label
storage, disk pins, syntax objects, application startup and file views.
The focused test uses synthetic digests and a fixed clock. It checks
composition and counts, and cannot establish elapsed time or Git fidelity.

For the Git control I added an isolated package with 1,000 pairs of public
functions to the original repository tree (6,978 files, 129,287,140 bytes).
Agent i changes every tenth pair starting at i. Successive groups of ten
edit a return value, rename a callee, move a callee to the end of the file,
or add an argument and update the caller. Each agent writes one commit from
the same base. For each landing Git merge-tree compares the accumulated
result with the next branch. On conflict the known intended result becomes
the next comparison base. These are branch conflicts, not hunk counts.

One Mac run, one driver core, with shared source objects and loose
new Git objects. Times include subprocess startup. The initial cache state
was uncontrolled. Cold means first invocation in this trial. Byte counts
are new compressed object lengths.

| Step | Elapsed | Bytes |
|---|---:|---:|
| Seed the package | 🧊 153 ms | 22,970 |
| Make ten tips | 🔅 1,441 ms | 233,538 |
| Compare and write ten results | 🔅 1,628 ms | 485,802 |
| Archive and unpack the last result | 🔅 3,551 ms | 135,495,680 tar bytes |

Nine of ten Git comparisons conflicted. The generated package passed
`blaze-new check` after unpacking. This is a deliberately crowded file,
not a sample of conflict frequency in ordinary development.

### Session run on the same tree

The one-core Mac driver imported Git's tracked paths, modes and blob IDs
as 6,978 opaque file rows (474,504 bytes of prepared input). It added
2,000 definition rows for the fixture, forked ten branches and applied
the same operation schedule as the Git control. It checked all original
rows for equality and checked that 1,250 definition rows changed.
All ten landed with zero identity conflicts. The first fork is included
in the ten.

| Step | Elapsed | Bytes |
|---|---:|---:|
| Open prepared rows and build index | 🧊 53.008 ms | 21,509,368 |
| First additional branch | 🔅 1.500 µs | 16 |
| Ten branches | 🔅 7.000 µs | 160 |
| Apply 1,000 batches | 🔅 7.866 ms | 3,247,680 |
| Land ten branches | 🔅 34.114 ms | 2,516,256 |
| Gather live rows and order the file | 🔅 3.122 ms | 1,405,184 |
| Print definitions and callers | 🔅 13.411 ms | 68,311 output |
| Write one Git commit | 🔅 143.025 ms | 25,080 loose objects in bytes |
| Unpack a requested checkout | 🔅 3,079 ms | 129,355,451 file bytes |

The first five rows and the gather step count arena growth. The branch
handle itself took another 200 bytes. Preparing batches took 160,008
arena bytes outside the edit timer. The printed file matched the Git
control byte for byte. Writing it into an isolated Git object directory
yielded the same root tree as the control. The exported package passed
`blaze-new check`.

This measured the in-memory session, with Git holding the original blobs.
It did not parse the original tree into definitions or pin a disk store.
The fixture supplied the bindings and syntax variants, printed through
`view::print`, and used Git plumbing for the final commit. The comparison
includes process startup for Git and excludes compiler startup for the
session. The session emitted one final commit and Git made intermediate
commits. The fixture and timings do not establish that every package
checks, that a durable fork costs 216 bytes, or that the 693 worktrees
can be replaced.

### What ran

On the Mac the transaction revision test passed. With the sibling store,
Git view and definition merge packages in an isolated copy, both session
packages checked. Filtered tests passed for one-row rename and atomic
landing, bound-word printing, nested forks and the thousand transactions.

In a disposable Git export a file editor changed the argument of
`host::play` in `packages/live-game/host/src/main.bl`. With that one
definition explicitly selected, a driver fed the two file versions to
`session::code` and verified landing, history and undo. Automatic matching
of the saved file did not run. The compiler refused an I/O effect in
formatting while building the Git delta driver and a state effect in
duration construction while building the simulated disk round trip.
