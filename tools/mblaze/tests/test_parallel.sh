#!/bin/sh
# Run from the repository root with paths to mblaze and optionally bootstrap.
set -eu
mb=${1:?usage: test_parallel.sh mblaze [bootstrap]}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/mblaze-parallel.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
root=$tmp/app
for name in a b c app; do
    mkdir -p "$tmp/$name/src"
    printf '[package]\nname = "%s"\nversion = "0.1.0"\nedition = "2021"\n[dependencies]\n' \
        "$name" > "$tmp/$name/Cargo.toml"
    printf 'pub fn value_%s() -> u32 { 42u32 }\n' "$name" > "$tmp/$name/src/lib.rs"
done
cat >> "$tmp/a/src/lib.rs" <<'RS'
pub fn escaped() -> &str { "line\n\x41" }
pub fn raw_text() -> &str { r#"line\n"# }
pub fn byte() -> u8 { b'A' }
RS
echo 'a = { path = "../a" }' >> "$tmp/b/Cargo.toml"
printf '%s\n' 'b = { path = "../b" }' 'c = { path = "../c" }' >> "$root/Cargo.toml"

for bad in 0 -1 1025 4x 9999999999999999999999999; do
    if "$mb" -j "$bad" --workspace "$root" --print-graph > "$tmp/out" 2> "$tmp/err"; then
        echo "accepted invalid job count $bad" >&2
        exit 1
    fi
    test -s "$tmp/err"
done
"$mb" --workspace "$root" --print-graph-deps > "$tmp/graph"
awk -F '\t' '
    NR == 1 && /^0: a / && $2 == "" { next }
    NR == 2 && /^1: b / && $2 == "0" { next }
    NR == 3 && /^2: c / && $2 == "" { next }
    NR == 4 && /^3: app / && ($2 == "1,2" || $2 == "2,1") { next }
    { print "unexpected graph row", $0; exit 1 }
    END { if (NR != 4) exit 1 }
' "$tmp/graph"

compare_runs() {
    expected=$1
    shift
    for jobs in 1 4; do
        rc=0
        "$mb" --workspace "$root" --jobs "$jobs" "$@" \
            > "$tmp/out.$jobs" 2> "$tmp/err.$jobs" || rc=$?
        if test "$rc" != "$expected"; then
            cat "$tmp/err.$jobs" >&2
            echo "$* with $jobs jobs exited $rc, expected $expected" >&2
            exit 1
        fi
    done
    cmp "$tmp/out.1" "$tmp/out.4"
    cmp "$tmp/err.1" "$tmp/err.4"
}
compare_runs 0 --lib
test -s "$tmp/out.1"
"$mb" -j4 --workspace "$root" --lib > "$tmp/attached"
cmp "$tmp/out.1" "$tmp/attached"
compare_runs 0 --check
compare_runs 0 --check --check-crates
# Two independent failures. A limited budget must retain the first error.
echo '/*' >> "$tmp/b/src/lib.rs"
echo '/*' >> "$tmp/c/src/lib.rs"
compare_runs 1 --check
test -s "$tmp/err.1"
compare_runs 1 --check --jsonl-errors
test -s "$tmp/err.1"
compare_runs 1 --check --group-errors --max-errors 1
test -s "$tmp/err.1"
compare_runs 1 --check --check-crates
awk '/\/b\/src\/lib.rs/ { b = 1 } /\/c\/src\/lib.rs/ { if (!b) exit 1; c = 1 }
     END { if (!c) exit 1 }' "$tmp/err.1"
# The package c shares its name with b's library. Both c's own check
# and app's check must diagnose c, even though b precedes it in the graph.
printf '\n[lib]\nname = "c"\n' >> "$tmp/b/Cargo.toml"
printf '\n[lib]\nname = "cee"\n' >> "$tmp/c/Cargo.toml"
compare_runs 1 --check --check-crates
awk '/\/c\/src\/lib.rs:.*lex error/ { ++n } END { if (n != 2) exit 1 }' "$tmp/err.1"
echo 'parallel workspace tests passed'

if test "$#" -lt 2; then exit 0; fi
bootstrap=$2
out=$tmp/boot
obj=$out/subset29/obj
subset() {
    expected=$1
    shift
    "$bootstrap" --subset-29 --keep-temp --mblaze-bin "$mb" --out-dir "$out" "$@" > "$tmp/log" ||
        { cat "$tmp/log" >&2; exit 1; }
    if test "$expected" = disabled; then
        if rg -F 'cache hits/misses:' "$tmp/log"; then exit 1; fi
    else
        rg -F "cache hits/misses: $expected" "$tmp/log" || { cat "$tmp/log" >&2; exit 1; }
    fi
    if test -d "$tmp/cold"; then
        for file in "$tmp"/cold/*.c "$tmp"/cold/*.o; do
            cmp "$file" "$obj/${file##*/}"
        done
    fi
}
subset '.c 0/30 .o 0/33' -j 1
mv "$obj" "$tmp/cold"
mkdir "$obj"
for file in "$tmp"/cold/*.o; do
    for suffix in status mb.err cc.err; do
        echo stale > "$obj/${file##*/}.$suffix"
    done
done
subset '.c 30/0 .o 33/0' --jobs 4
for file in "$obj"/*.o; do
    rg -q '^PASS_OBJ ' "$file.status"
    test ! -e "$file.mb.err"
    test ! -e "$file.cc.err"
done
for entry in "$out"/cache/c/*.c; do printf 'corrupt' > "$entry"; break; done
for entry in "$out"/cache/obj/*.o; do printf 'corrupt' > "$entry"; break; done
subset '.c 29/1 .o 32/1' -j 4
for c_hash in "$out"/cache/c/*.c.sha256; do break; done
for o_hash in "$out"/cache/obj/*.o.sha256; do break; done
cp "$c_hash" "$tmp/c.sha256"
cp "$o_hash" "$tmp/o.sha256"
printf '%064d\n' 0 > "$tmp/bad.sha256"
cp "$tmp/bad.sha256" "$c_hash"
cp "$tmp/bad.sha256" "$o_hash"
subset disabled --no-cache -j 4
cmp "$tmp/bad.sha256" "$c_hash"
cmp "$tmp/bad.sha256" "$o_hash"
subset '.c 29/1 .o 32/1' -j 4
cmp "$tmp/c.sha256" "$c_hash"
cmp "$tmp/o.sha256" "$o_hash"
echo 'bootstrap cache tests passed'
