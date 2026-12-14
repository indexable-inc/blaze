#!/bin/sh
# Run from tools/mblaze. Count real compiler and linker calls, excluding probes.
set -eu
make_cmd=$1
export REAL_CC="$2"
work=$(mktemp -d /tmp/mblaze-stage1-test.XXXXXX)
trap 'rm -rf "$work"' EXIT
cat > "$work/cc" <<'SH'
#!/bin/sh
set -eu
if test "$1" = --version; then
    printf 'test compiler %s\n' "${TEST_CC_VERSION:-1}"
elif test "$1" != -E && test "$1" != -print-prog-name=ld; then
    printf '%s\n' "$*" >> "$CALLS"
fi
exec $REAL_CC "$@"
SH
chmod +x "$work/cc"

build() {
    expected=$1
    out=$work/$2
    opt=$3
    shift 3
    export CALLS="$out.calls"
    : > "$CALLS"
    "$make_cmd" -s OUT="$out" CC="$work/cc" STAGE1_CACHE_DIR="$work/cache" \
        STAGE1_OPT="$opt" STAGE1_BIN="$out-bin" "$@"
    if test "$expected" != race && test "$(wc -l < "$CALLS")" -ne "$expected"; then
        echo "$out: expected $expected compile/link calls, got" >&2
        cat "$CALLS" >&2
        exit 1
    fi
}

runtime() {
    suffix=
    if test "$3" = 1; then suffix=-O1; fi
    build "$@" "$work/$2.stage1/mblaze_std_shim$suffix.o" \
        "$work/$2.stage1/mblaze_sys_bridge$suffix.o"
}

runtime 2 cold 0
runtime 0 warm 0
for object in mblaze_std_shim.o mblaze_sys_bridge.o; do
    cmp "$work/cold.stage1/$object" "$work/warm.stage1/$object"
done
set -- "$work"/cache/obj/*.o
test "$#" -eq 2
printf 'corrupt\n' > "$1"
runtime 1 repair 0
# A crash or partial cleanup may leave a valid pointer but no payload.
rm "$1"
runtime 1 missing 0
runtime 2 warm 1

# Supply a tiny emitted unit. Both shims must hit after repair, then a new
# OUT must reuse all three objects and the executable without invoking CC.
program() {
    dir=$work/$2.stage1
    mkdir "$dir"
    : > "$dir/graph.mk"
    echo 'int main(void) { return 0; }' > "$dir/main.c"
    build "$1" "$2" 0 -o "$dir/graph.mk" -o "$dir/main.c" stage1-blaze-bootstrap
    "$work/$2-bin"
}
program 2 first
program 0 second
cmp "$work/first-bin" "$work/second-bin"
set -- "$work"/cache/bin/*.sha256
test "$#" -eq 1
echo invalid > "$1"
program 1 relink

# The command and OUT stay fixed as the installed compiler changes.
build 1 disabled 0 STAGE1_CACHE_DIR= "$work/disabled.stage1/mblaze_std_shim.o"
export TEST_CC_VERSION=2
build 1 cold 0 "$work/cold.stage1/mblaze_std_shim.o"
printf '\n# replacement with unchanged version\n' >> "$work/cc"
build 1 cold 0 "$work/cold.stage1/mblaze_std_shim.o"

# Same source and search path, changed contents of an external header.
mkdir "$work/include"
export CPATH="$work/include"
printf '#include <probe.h>\nint probe = VALUE;\n' > "$work/probe.c"
for value in 1 2; do
    echo "#define VALUE $value" > "$work/include/probe.h"
    sh stage1-cache.sh obj "$work/probe$value.o" 0 "$work/cache" "$work/cc" "$work/probe.c"
done
if cmp -s "$work/probe1.o" "$work/probe2.o"; then
    echo 'Stage-1 cache reused stale external header' >&2
    exit 1
fi

# Either writer may see the other's published entry. A third reader must hit.
program race left &
left=$!
program race right &
right=$!
rc=0
wait "$left" || rc=$?
wait "$right" || rc=$?
test "$rc" -eq 0
program 0 reader
for writer in left right; do
    cmp "$work/$writer.stage1/mblaze_sys_bridge.o" "$work/reader.stage1/mblaze_sys_bridge.o"
done
echo 'Stage-1 cache tests passed'
