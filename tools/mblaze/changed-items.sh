#!/bin/sh
# From the workspace root: sh tools/mblaze/changed-items.sh [BASE [file.rs | directory ...]]
# Emit path, new line and count. Zero lines means the boundary AFTER that line.
set -eu
export LC_ALL=C
die() { printf 'changed-items: %s\n' "$*" >&2; exit 1; }
prefix=$(git rev-parse --show-prefix)
[ -z "$prefix" ] || die 'run from the workspace root'
base=$(git rev-parse --verify --end-of-options "${1-HEAD}^{commit}")
if [ "$#" -gt 0 ]; then shift; fi
if [ "$#" -eq 0 ]; then set -- .; fi
for path do
    shift
    path=${path%/}
    case "$path" in
        .) set -- "$@" '*.rs'; continue ;;
        ''|-*|*[!a-zA-Z0-9_./' '+-]*) die "unsupported path: $path" ;;
    esac
    case "/$path/" in *//*|*/../*|*/./*|*/.git/*) die "unsafe path: $path" ;; esac
    case "$path" in
        *.rs) set -- "$@" "$path" ;;
        *) [ -d "$path" ] || die "expected a Rust file or directory: $path"
           set -- "$@" "$path/*.rs" ;;
    esac
done

tmp=$(mktemp -d "${TMPDIR:-/tmp}/changed-items.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
git ls-files --unmerged -- "$@" > "$tmp/conflicts"
[ ! -s "$tmp/conflicts" ] || die 'resolve unmerged Rust files first'

# One tracked diff includes staged and unstaged edits relative to the same base.
# Raw headers supply exact paths even for empty files, without parsing patch text.
patch_for() {
    git -c core.quotePath=false diff --no-ext-diff --no-textconv --no-color --no-renames \
        --src-prefix=a/ --dst-prefix=b/ --raw -p -U0 --inter-hunk-context=0 "$@"
}
: > "$tmp/diff"
git -c core.quotePath=false ls-files --others --exclude-standard -- "$@" > "$tmp/new"
while IFS= read -r path; do
    case "$path" in \"*) die "unsupported quoted path: $path" ;; esac
    [ -f "$path" ] && [ ! -L "$path" ] || die "expected regular Rust file: $path"
    # An index deletion can leave the file untracked. Compare it once against its
    # original contents by restoring just its base entry in a private index.
    git --literal-pathspecs ls-tree -z "$base" -- "$path" > "$tmp/entry"
    if [ -s "$tmp/entry" ]; then
        if [ ! -f "$tmp/index" ]; then
            cp "$(git rev-parse --git-path index)" "$tmp/index"
            export GIT_INDEX_FILE="$tmp/index"
        fi
        git update-index -z --index-info < "$tmp/entry"
        continue
    fi
    # --no-index returns 1 for differences. Other errors must stop the probe.
    patch_for --no-index -- /dev/null "$path" >> "$tmp/diff" || [ "$?" -eq 1 ]
done < "$tmp/new"
patch_for "$base" -- "$@" >> "$tmp/diff"
# A .gitattributes diff driver can force a binary file to appear as text.
if rg --text -q '\x00' "$tmp/diff"; then die 'NUL byte in Rust patch'; else [ "$?" -eq 1 ]; fi

awk '
function fail(msg) { print "changed-items: " msg > "/dev/stderr"; bad=1; exit 1 }
function finish() {
    if (removed || added) fail("incomplete hunk for " path)
    if (path != "" && !hunks && status[i] != "M") print path, 0, 0
}
BEGIN { OFS="\t" }
/^:/ {
    if ($1 !~ /^:(100644|100755|000000)$/ || $2 !~ /^(100644|100755|000000)$/ || $5 !~ /^[AMD]$/)
        fail("unsupported file change: " $0)
    file = substr($0, index($0, "\t") + 1)
    if (file !~ /\.rs$/ || file ~ /^[-\/"]|[[:cntrl:]:\\]/ || ("/" file "/") ~ /\/(\.|\.\.|\.git)\//)
        fail("unsupported Rust path: " file)
    files[++n]=file; status[n]=$5; next
}
/^diff --git / {
    finish()
    path=files[++i]; hunks=0
    if ($0 != "diff --git a/" path " b/" path) fail("unexpected patch header: " $0)
    next
}
/^Binary files |^GIT binary patch/ { fail("binary Rust file: " path) }
/^@@/ {
    if (!path || removed || added || $0 !~ /^@@ -[0-9]+(,[0-9]+)? \+[0-9]+(,[0-9]+)? @@/)
        fail("invalid hunk: " $0)
    removed = split(substr($2,2), old, ",") == 2 ? old[2]+0 : 1
    added = split(substr($3,2), newlines, ",") == 2 ? newlines[2]+0 : 1
    if ((!added && !removed) || (added && newlines[1] == 0) || (removed && old[1] == 0))
        fail("invalid line range: " $0)
    print path, newlines[1], added
    hunks++; next
}
/^\\ / { next }
removed || added {
    if (/^-/ && removed) removed--
    else if (/^\+/ && added) added--
    else fail("invalid hunk body for " path)
}
END { if (!bad) { finish(); if (i != n) fail("missing patch") } }
' "$tmp/diff" > "$tmp/ranges"
sort -t "$(printf '\t')" -k1,1 -k2,2n -k3,3n "$tmp/ranges"
