#!/bin/sh
# Run from tools/mblaze. Count real compiler and linker calls, excluding probes.
set -eu
make_cmd=$1
export REAL_CC="$2"
work=$(mktemp -d /tmp/mblaze-stage1-test.XXXXXX)
trap 'rm -rf "$work"' 0
trap 'exit 1' HUP INT TERM
cat > "$work/cc" <<'SH'
#!/bin/sh
set -efu
if test "$1" = --version; then
    printf 'test compiler %s\n' "${TEST_CC_VERSION:-1}"
elif test "$1" != -E && test "$1" != -print-prog-name=ld; then
    case " $* " in
        *" -c "*) echo compile >> "$CALLS" ;;
        *) echo link >> "$CALLS" ;;
    esac
fi
if test -f "$REAL_CC"; then exec "$REAL_CC" "$@"; fi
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

# Supply a tiny emission. Ignore stale shards and reuse both repaired shims.
program() {
    dir=$work/$2.stage1
    shards=$dir/shards-2
    mkdir -p "$shards"
    : > "$dir/graph.mk"
    printf '%s\n' shard_main.c shard_00.c shard_01.c > "$shards/shards.list"
    cat > "$shards/shared.h" <<EOF
#define MBLAZE_SHARDED 1
#include "mblaze_std_shim.h"
#include "mblaze_sys_pal.h"
#define BASE ${4:-0}
int a(void);
int b(void);
EOF
    cat > "$shards/shard_main.c" <<'EOF'
#include "shared.h"
MBLAZE_DEFINE_CORE_STATE
MBLAZE_DEFINE_OS_STATE
MBLAZE_DEFINE_STD_STATE
MBLAZE_DEFINE_SYS_STATE
int main(int argc, char **argv) {
    mb_os_args_init(argc, (const char *const *)argv);
    if (mb_std_arg_count() != (size_t)argc || mb_std_arg_get(0) != argv[0]) return 97;
    mb_os_args_init(0, NULL);
    mb_std_init_args(argc, (const char *const *)argv);
    if (mb_os_process_argc() != (size_t)argc) return 99;
    return a() + b();
}
EOF
    printf '#include "shared.h"\nint a(void) { return %s; }\n' "${3:-0}" > "$shards/shard_00.c"
    printf '#include "shared.h"\nint b(void) { return mb_os_process_argc() ? BASE : 98; }\n' > "$shards/shard_01.c"
    echo '#error stale shard' > "$shards/shard_02.c"
    suffix=
    if test "${5:-0}" = 1; then suffix=-O1; fi
    build "$1" "$2" "${5:-0}" -o "$dir/graph.mk" -o "$shards/shards.list" SHARDS=2 JOBS=2 "stage1-blaze-bootstrap$suffix"
    status=0
    "$work/$2-bin$suffix" || status=$?
    test "$status" -eq "$((${3:-0} + ${4:-0}))"
}
: > "$work/first"  # Older Stage-0 prerequisite for the freshness probe below.
program 4 first
# With all shard outputs present, changing only the embedded toolchain pin
# must make the emission stale. Simulate the change without editing the pin.
emission_current() {
    "$make_cmd" -q OUT="$work/first" SHARDS=2 -o "$work/first" \
        -o "$work/first.stage1/graph.mk" "$@" "$work/first.stage1/shards-2/shards.list"
}
emission_current
pin_status=0
emission_current -W ../../crates/blaze-toolchain/PINNED || pin_status=$?
test "$pin_status" -eq 1
program 0 second
cmp "$work/first-bin" "$work/second-bin"
set -- "$work"/cache/bin/*.sha256
test "$#" -eq 1
echo invalid > "$1"
program 1 relink
# Link flags change the executable key without invalidating any objects.
(
    export LDFLAGS="${LDFLAGS-} -L$work"
    program 1 link_flags
    program 0 link_flags_warm
)
# A body edit recompiles one shard and relinks. A shared header edit must
# invalidate even shards that never expand the changed macro.
program 2 body 1
program 4 header 1 1
program 4 optimized 0 0 1
program 0 optimized_warm 0 0 1

# Exercise relative paths with spaces through the real xargs worker interface.
(
    root=$PWD
    case $REAL_CC in /*) ;; */*) if test -f "$REAL_CC"; then REAL_CC=$root/$REAL_CC; fi ;; esac
    cp "$work/cc" "$work/compiler wrapper"
    cp -R "$shards" "$work/input dir"
    ln -s "$root/runtime" "$work/runtime"
    cd "$work"
    for pass in cold warm; do
        : > "$CALLS"
        sh "$root/stage1-cache.sh" shards "out $pass" 0 "cache dir" "./compiler wrapper" \
            "input dir/shards.list" 2 2 "$dir/mblaze_std_shim-O1.o" "$dir/mblaze_sys_bridge-O1.o"
        "./out $pass"
    done
    test ! -s "$CALLS"
)

# Reject reordered or truncated manifests before any worker starts.
for bad in reordered truncated; do
    case $bad in
        reordered) printf '%s\n' shard_main.c shard_01.c shard_00.c ;;
        truncated) printf 'shard_main.c\nshard_00.c\nshard_01.c' ;;
    esac > "$shards/bad.list"
    : > "$CALLS"
    if sh stage1-cache.sh shards "$work/failed" 0 "" "$work/cc" "$shards/bad.list" 2 2 \
            > "$work/failure.log" 2>&1; then
        echo "accepted $bad manifest" >&2
        exit 1
    fi
    test ! -s "$CALLS"
done

# A failed worker must stop the build before a linker is even invoked.
echo '#error worker failed' > "$shards/shard_00.c"
if sh stage1-cache.sh shards "$work/failed" 0 "" "$work/cc" "$shards/shards.list" 2 2 \
        "$dir/mblaze_std_shim-O1.o" "$dir/mblaze_sys_bridge-O1.o" \
        > "$work/failure.log" 2>&1; then
    echo 'Stage-1 continued after a shard compile failure' >&2
    exit 1
fi
awk '/worker failed/ { found=1 } END { exit !found }' "$work/failure.log"
awk '$0 != "compile" { exit 1 } END { if (!NR) exit 1 }' "$CALLS"
test ! -e "$work/failed"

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
