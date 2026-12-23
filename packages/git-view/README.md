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
algorithm only.

The Blaze replay below matched all 500 commit ids. It unpacked the Git pack
into one memory store and rebuilt 35,004 objects in another, initially empty
store. Each tree is encoded again from its entries. A blob is verified once
per replay, and a tree once per depth budget. The cache records only successes.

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

The adapter uses store, code-store and defmerge. Keep
the external folder exclusively owned while applying follow. Feed saved
each changed leaf and use Folder::save for a batch such as a rename.
Executable and link saves can be read. The current entry atomic writer
publishes ordinary files only. Other modes and unrepresentable paths are
refused before any writes. The Git view retains their raw bytes.

The codec uses the repository's SHA-1 Git object ids, standard Git modes,
parser and object size limits, and a depth budget of 128. Its matching
unit is the top-level definition. It uses exact name, exact content including
a declaration rename, then a similarity threshold of one half. Guess ids
are returned to the caller. The log has no dedicated evidence field.

## Reproduce the 500-commit replay

Run in a clean checkout with no `packages/git-history`. The temporary test
embeds the pack in chunks to stay below the compiler's per-file input limit.
It uses a separate empty destination. Only commits in the window are written.
The parent ids outside that window remain in the original commit bodies.

```sh
mkdir packages/git-history && mkdir packages/git-history/src
src=packages/git-history/src
git rev-list --max-count=500 791238f8f4 | xxd -r -p > "$src/history.ids"
git rev-list --objects --no-object-names --max-count=500 791238f8f4 |
    git pack-objects --threads=1 --stdout | split -b 2m - "$src/chunk"
(
    cd "$src" || exit 1
    for part in chunk*; do
        printf '        pack.try_extend_from_slice(include_bytes!("%s")).unwrap_or_else(|_| panic!("pack allocation"));\n' "$part"
    done
) > "$src/includes"
sed -n '/^```blaze$/,/^```$/p' packages/git-view/README.md |
    sed '1d;$d;/\/\/ pack chunks/r packages/git-history/src/includes
        /\/\/ pack chunks/d' > "$src/lib.bl"
blaze test packages/git-history --opt speed
```

```blaze
#[test]
fn history() {
    let grant = own::testing::heap().alloc();
    with alloc = grant {
        let mut source = git::storage::MemStore::new(grant);
        let mut target = git::storage::MemStore::new(grant);
        let limits = git_fetch::PackLimits::SHIPPED;
        let mut pack = git_view::Buffer::new_in(grant);
        // pack chunks
        git::pack_write::unpack_pack_into_store(&pack, &mut source, limits, grant).unwrap_or_else(|_| panic!("pack failed"));
        let mut commits = [git_fetch::Oid([0; 20]); 500];
        for (id, bytes) in commits.iter_mut().zip(include_bytes!("history.ids").chunks_exact(20)) {
            id.0.copy_from_slice(bytes);
        }
        let mut count = 0usize;
        git_view::replay(&source, &mut target, &commits, |want, got| {
            assert!(got.is_ok_and(|id| id == want));
            count = count.checked_add(1).unwrap();
        });
        assert_eq!(count, 500);
        assert_eq!(target.object_count(), 35004);
    }
}
```
