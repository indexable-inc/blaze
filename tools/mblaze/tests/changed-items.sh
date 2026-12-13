#!/bin/sh
# No compiler needed. The checkout under test is entirely disposable.
set -eu
script=$(cd "$(dirname "$0")/.." && pwd)/changed-items.sh
tmp=$(mktemp -d "${TMPDIR:-/tmp}/changed-items-test.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
unset GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
git init -q "$tmp/work"
cd "$tmp/work"
git config user.name fixture
git config user.email fixture@example.invalid
mkdir src
printf 'one\ntwo\nthree\nfour\nfive\n' > src/a.rs
printf 'gone\n' > gone.rs
: > empty.rs
git add .
git commit -qm base
sh "$script" > "$tmp/got"
test ! -s "$tmp/got"
printf 'changed\ntwo\nthree\nfour\nfive\n' > src/a.rs
printf 'new\nfile\n' > staged.rs
git add .
git rm -q gone.rs empty.rs
printf 'changed\ntwo\nfour\n++ not a header\n' > src/a.rs
printf 'no final newline' > 'src/new file.rs'
printf 'ignore\n' > notes.txt
cat > "$tmp/want" <<'RANGES'
empty.rs	0	0
gone.rs	0	0
src/a.rs	1	1
src/a.rs	2	0
src/a.rs	4	1
src/new file.rs	1	1
staged.rs	1	2
RANGES
sh "$script" HEAD > "$tmp/got"
diff -u "$tmp/want" "$tmp/got"
sh "$script" HEAD src > "$tmp/got"
sed -n '/^src\//p' "$tmp/want" > "$tmp/filtered"
diff -u "$tmp/filtered" "$tmp/got"
git add .
git commit -qm edits
sh "$script" HEAD~1 src/a.rs 'src/new file.rs' > "$tmp/got"
diff -u "$tmp/filtered" "$tmp/got"

reject() {
    if sh "$script" "$@" > "$tmp/got" 2> "$tmp/err"; then echo "accepted $*" >&2; exit 1; fi
    test ! -s "$tmp/got"
    test -s "$tmp/err"
}
reject bad-ref
reject HEAD ../escape.rs
reject HEAD ':(exclude)src/a.rs'
printf 'invalid path\n' > 'bad:path.rs'
reject HEAD
rm 'bad:path.rs'
printf '\000' > bad.rs
reject HEAD
printf '*.rs diff\n' > .gitattributes
reject HEAD
rm .gitattributes
git add bad.rs
reject HEAD
git rm -qf bad.rs
ln -s src/a.rs link.rs
reject HEAD
rm link.rs
git rm -q --cached staged.rs
sh "$script" HEAD > "$tmp/got"
test ! -s "$tmp/got"
printf 'edited\nfile\n' > staged.rs
sh "$script" HEAD > "$tmp/got"
printf 'staged.rs\t1\t1\n' > "$tmp/want"
diff -u "$tmp/want" "$tmp/got"
test -z "$(git ls-files -- staged.rs)"
blob=$(git rev-parse HEAD:src/a.rs)
printf '0 %s\tsrc/a.rs\n100644 %s 2\tsrc/a.rs\n' "$blob" "$blob" | git update-index --index-info
reject HEAD
