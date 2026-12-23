# Code store

This package needs the store package from `codex/castore`. The core takes
borrowed rows and caller scratch. Only disk and measure use capabilities.

## One publication

1. In `store::with_store`, read the branch root. Use `disk::open` with
   that head and the root the editor read. Leave the handle. A snapshot
   holds only numbers and digests. Keep the branch or another root alive
   while reading objects. An unrelated read needs a new comparison.
2. Assign a fresh u128 to each creation. One allocation scheme uses a
   unique writer number in the upper half and a persistent counter in
   the lower half. Reuse the number for a matched definition or file.
   Use `disk::intern` to store the path, optional name and lossless bytes.
   Keep defmerge's gap with its item and the final tail with the final
   item. Preserve an empty scope or failed parse as a whole file.
   Author and message are also store file digests. Unpinned input objects
   can be collected. If that happens, intern them again before landing.
3. Outside the lock, call `Snapshot::propose` with the union of old and
   proposed dependency edges. Supply buffers for one row per changed
   identity and one id per reachable vertex on each side. Deleted rows
   still count as writes. Check the returned ids against the proposed
   state. An empty graph is correct only if there are no dependencies.
4. Pass the compiler's answer to `Proposal::verdict`. Rejection produces
   no append. Pass an accepted request to `disk::land` inside a new
   `with_store`. On Retry, repeat from step 1 with the original read.
   An IO failure can follow publication. Read back the root and log
   before resubmitting.
5. `Snapshot::file` orders rows by place then identity. `disk::render`
   reads checked bytes and gives the formatter the identity, current
   name and lossless spelling. The formatter applies the name to the
   declaration. Whole files go straight to the raw sink.

Each log entry is one immutable store tree referencing the previous
entry, the original read, metadata, checks and changed rows. A missing
parent means the initial state. An empty row tree means removal.
There is one root replacement. Store trees encode the columns and expose
all references to collection. Branch creation adds only a root, though
store.pin currently traces the entire history. Opening reads one index header. Bulk open scans the index
and materializes the latest row per identity. Older unindexed logs require migration.

## Measurement and simulation

Call `measure::run` with a fresh target, the tracked relative file paths
under compiler and packages, and a transaction count. The opaque-file
baseline treats all inputs as ordinary files. Stored bytes sum logical
object and root lengths before branching. Divide transactions by elapsed
seconds for the rate. The comparison multiplies logical source bytes by
693 and excludes filesystem sharing, git metadata and build outputs.

The simulator sweeps available bytes from zero through the first
successful two-file publication and crashes after each attempt. It also
corrupts the committed log object. This exercises short writes and
recovery after errors. The lower-level store simulation covers cuts
between individual filesystem effects. The reader test keeps an old
snapshot while another handle publishes. The writer model serializes
200 competing submissions with a common read.

## [Session calls and costs](calls.md)

For one identity use `disk::index` then `Index::get`. The first reads a
header after the branch root. The second takes one compressed radix path
then decodes the value (one tree plus mode and optionally place). A full
snapshot scans the index. Comparing a stale nonempty base additionally
walks only the intervening log to detect even writes that changed back.

Simulated object reads for identity zero after sequential puts starting at
zero. The fixed workload wraps at 64 keys. The growing one never wraps.
These are model counts, excluding value decoding, with no disk timings.
The Mac model path-copied the tree and checked an old snapshot at each
sample. `measure::simulate` reproduces the left spine counts from the
split points without allocating the rest of the tree.

| Changes | Open including root | Index pages, fixed | Index pages, growing |
|---:|---:|---:|---:|
| 100 | 2 | 7 | 8 |
| 10,000 | 2 | 7 | 15 |
| 1,000,000 | 2 | 7 | 21 |
