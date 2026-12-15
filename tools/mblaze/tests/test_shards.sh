#!/bin/sh
# Run from tools/mblaze via make test-shards.
set -efu
mb=$1 cc=$2
work=$(mktemp -d "${TMPDIR:-/tmp}/mblaze-shards.XXXXXX")
trap 'rm -rf "$work"' 0
trap 'exit 1' HUP INT TERM
src=$work/input.rs
first="$work/first run"
second=$work/second

fixture() {
    cat > "$src" <<EOF
static BASE: i32 = 40;
const STEP: i32 = 1;
thread_local! {
    static LOCAL: core::cell::Cell<i32> = core::cell::Cell::new(0);
}
fn a() -> i32 { LOCAL.with(|x| x.set(BASE)); $1 }
fn b() -> i32 { let delta = a(); LOCAL.with(|x| x.get()) + delta + STEP }
fn main() -> i32 { b() - 42 }
EOF
}

reject() {
    if "$mb" "$src" "$@" > /dev/null 2>"$work/error"; then
        echo "unexpected success for $*" >&2
        exit 1
    fi
    test -s "$work/error"
}

compiler() {
    if test -f "$cc"; then "$cc" "$@"; else $cc "$@"; fi
}

compile() {
    dir=$1
    set --
    while IFS= read -r file; do
        set -- "$@" "$dir/$file"
    done < "$dir/shards.list"
    compiler -std=c99 -Wall -Wextra -Werror -pedantic -I runtime "$@" -lm -o "$work/bin"
    "$work/bin"
}

fixture 1
reject --emit-shards "$first" -o "$work/out.c"
reject --shards 4
reject --emit-shards "$first" --shards 4x
reject --emit-shards "$first" --shards -1
reject --emit-shards "$first" --shards 1 --shards 2
reject --emit-shards "$first" --check
reject --emit-shards
"$mb" "$src" -o "$work/out.c"
"$mb" "$src" > "$work/stdout.c"
cmp "$work/out.c" "$work/stdout.c"
awk '/^static __thread .*LOCAL/ { n++ } END { exit n != 2 }' "$work/out.c"

for dest in "$first" "$second"; do
    "$mb" "$src" --emit-shards "$dest" --shards 4
done
diff -r "$first" "$second"
printf '%s\n' shard_main.c shard_00.c shard_01.c shard_02.c shard_03.c | cmp - "$first/shards.list"
compile "$first"

# FNV-1a modulo 4 puts the TLS write in 03 and the read in 02.
awk '/^extern __thread .*LOCAL;/ { n++ } END { exit n != 1 }' "$first/shared.h"
awk '/^__thread .*LOCAL = / { n++ } END { exit n != 1 }' "$first/shard_main.c"
awk '/mb_fn_a\(void\) \{/ { found=1 } END { exit !found }' "$first/shard_03.c"
awk '/mb_fn_b\(void\) \{/ { found=1 } END { exit !found }' "$first/shard_02.c"
fixture 2
"$mb" "$src" --emit-shards "$second" --shards 4
diff -u "$first/shards.list" "$second/shards.list"
for file in shared.h shard_main.c shard_00.c shard_01.c shard_02.c; do
    cmp "$first/$file" "$second/$file"
done
test -s "$second/shard_03.c"
if cmp -s "$first/shard_03.c" "$second/shard_03.c"; then
    echo 'missing body change in shard_03.c' >&2
    exit 1
fi

fixture 1
"$mb" "$src" --emit-shards "$second" --shards 1
printf '%s\n' shard_main.c shard_00.c | cmp - "$second/shards.list"
compile "$second"

# A failed re-emission must invalidate the previous manifest.
rm "$second/shard_00.c"
mkdir "$second/shard_00.c"
reject --emit-shards "$second" --shards 1
test ! -e "$second/shards.list"
rmdir "$second/shard_00.c"

# Verify the default, both clamps, and the two-to-three-digit transition.
for n in default 0 100 256 257; do
    case $n in
        default) set --; count=16 ;;
        0) set -- --shards 0; count=1 ;;
        257) set -- --shards 257; count=256 ;;
        *) set -- --shards "$n"; count=$n ;;
    esac
    "$mb" "$src" --emit-shards "$second" "$@"
    awk -v n="$count" 'BEGIN {
        print "shard_main.c"
        for (i=0; i<n; ++i) printf "shard_%02d.c\n", i
    }' > "$work/expected"
    cmp "$work/expected" "$second/shards.list"
    while IFS= read -r file; do test -s "$second/$file"; done < "$second/shards.list"
done

# Exercise strings, vtable thunks, closures, split helpers and array initializers.
for src in tests/01_hello.rs tests/12_rung1_assoc_dyn_impl_trait.rs \
           tests/33_emit_c99_str_pattern_split.rs tests/51_wave_n1_const_init_emit.rs; do
    "$mb" "$src" -o "$work/out.c"
    compiler -std=c99 -I runtime "$work/out.c" -lm -o "$work/single"
    "$work/single" > "$work/expected"
    "$mb" "$src" --emit-shards "$second" --shards 4
    compile "$second" > "$work/actual"
    cmp "$work/expected" "$work/actual"
done

# Exercise the actual host prelude, state definitions and process entry point.
"$mb" tests/64_exit_code.rs --emit-shards "$second" --shards 4
set --
while IFS= read -r file; do set -- "$@" "$second/$file"; done < "$second/shards.list"
compiler -std=c99 -I runtime -DMBLAZE_SHARDED=1 -DMBLAZE_PTHREADS -pthread \
    "$@" runtime/mblaze_std_shim.c runtime/mblaze_sys_bridge.c -lm -o "$work/host"
status=0
"$work/host" || status=$?
test "$status" -eq 17
