# Merge by definition

The design needs one qualification. Two different definitions can conflict when
their relative order matters. Inserting two implicit enum variants at the same
position can change the value of either variant. Keep that decision visible.
A clean syntax merge also cannot verify that a changed signature still fits
all its callers.

## Setup

Put the built Blaze on PATH. These attributes already exist in this repository.
More specific rules later in the file still take precedence.

```gitattributes
*.bl merge=blaze
*.rs merge=blaze
*.zig merge=blaze
```

Enable the driver in the intended repository with

```sh
git config --local merge.blaze.driver 'blaze merge-file %O %A %B %P'
```

For regular files use `blaze merge-file BASE OURS THEIRS`. Git supplies the
fourth argument because its temporary files lose their extension. The command
replaces OURS atomically, returns 0 for clean, 1 for conflicts and 129 on a
driver failure. It calls `git merge-file` for unsupported syntax or failed
validation. A conflict includes both sides and the base. Check the result
before staging it.

The compiler driver uses its existing parsers and merge engine. The
`defmerge` package exposes Rust and Blaze scopes for consumers of the
lossless syntax tree. Concatenate each gap and text in order, then the tail.
Compare only siblings with the same owner. Duplicate keys require a caller
decision. The store assigns persistent identities.

## History sample

[The sample](/compiler/design/merge-sample.tsv) records commit and path for
450 file conflicts in 200 two-parent merges, 449 Zig files and one Rust file.
Scan `git log HEAD --branches='codex/*' --merges --topo-order` with one
merge base and distinct edits on both sides at an unchanged path. Of 2,227
candidate files, keep those for which Git reported 1 through 127 conflicts.
The sample excludes file renames, add/add and delete/edit. It measures file
merges, not whether a whole commit builds.

Run from the repository root with the new binary on PATH. Each clean difference
prints its patch against the recorded resolution. Keep errors separate from
conflicts. No checkout, index or ref changes are needed.

```sh
set -eu
mkdir -p .blaze
work=$(mktemp -d .blaze/replay.XXXXXX)
while read -r commit path; do
    base=$(git merge-base "$commit^1" "$commit^2")
    git show "$base:$path" > "$work/base"
    git show "$commit^1:$path" > "$work/ours"
    git show "$commit^2:$path" > "$work/theirs"
    git show "$commit:$path" > "$work/expected"
    status=0
    git merge-file -p "$work/ours" "$work/base" "$work/theirs" >/dev/null || status=$?
    test "$status" -gt 0 && test "$status" -le 127 || exit 2
    status=0
    blaze merge-file "$work/base" "$work/ours" "$work/theirs" "$path" || status=$?
    case "$status" in
        0) if cmp -s "$work/expected" "$work/ours"; then
               echo "same $commit $path"
           else
               echo "different $commit $path"
               diff -u "$work/expected" "$work/ours" || test "$?" = 1
           fi ;;
        1) echo "conflict $commit $path" ;;
        *) echo "error $commit $path" ;;
    esac
done < compiler/design/merge-sample.tsv
```
