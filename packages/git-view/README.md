# Git view

A file state determines a tree. A commit additionally depends on the ordered
parents, author and committer including both dates and zones, message and
extension headers. Replaying the original body preserves signatures. An edit
requires fresh metadata. The API reads no clock and consults no Git config.

## Replay on a Mac, 23 December 2026

An independent reference run over the 500 commits ending at 791238f8f4
(the starting main revision) found no differing trees. It used Git's batch
object reader, hashed raw blobs, parsed each directory into mode, byte name
and child, sorted with the directory slash, encoded octal modes and raw object
ids, and hashed the resulting trees. It reused 34,504 distinct objects across
the run. The mean after the first commit was 🔅 19.5 ms on one core for the
sequential replay, with a separate Git reader. This measures the reference
algorithm only. The package checks could not acquire the shared lock.

The installed bgit pushed a binary blob and a symlink over loopback HTTP to
a temporary bare repository. A separate repository fetched the same commit
and tree with bgit. Neither run exercised Blaze store publication.

## Check the store path

Use git_view_store::round_trip inside a locked disposable store. Supply a
branch and snapshot at the first parent, its projected files, fresh ids,
scratch for all live rows plus deletions, and an independent destination
object store. A root starts with an empty snapshot. For a bounded window,
seed parents outside it first. Treat Retry as an incomplete sample. Record
each error with its input commit. The function lands open, reopens, rebuilds
the tree and checks the entire commit id. git_view::replay checks only the
Git codec. Both functions accept the same ObjectStore as bgit.

The adapter depends on the store, code-store and defmerge branches. Keep
the external folder exclusively owned while applying follow. Feed saved
each changed leaf and use Folder::save for a batch such as a rename.
Executable and link saves can be read. The current runtime atomic writer
publishes ordinary files only. Other modes and unrepresentable paths are
refused before any writes. The Git view retains their raw bytes.

The codec uses the repository's SHA-1 Git object ids, standard Git modes,
parser and object size limits, and a depth budget of 128. Its matching
unit is the top-level definition. It uses exact name, exact content including
a declaration rename, then a similarity threshold of one half. Guess ids
are returned to the caller. The log has no dedicated evidence field.
