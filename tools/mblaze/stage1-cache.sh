#!/bin/sh
# stage1-cache.sh obj|bin target opt cache-dir compiler input...
# stage1-cache.sh shards target opt cache-dir compiler manifest count jobs shims...
set -eu
export LC_ALL=C
kind=$1 target=$2 opt=$3 cache=$4 cc=$5
shift 5
case $target in -*) target=./$target ;; esac
case $cache in -*) cache=./$cache ;; esac
if [ "$kind" != shard ] && [ -d "$target" ]; then
    echo "Stage-1 output is a directory: $target" >&2
    exit 1
fi
shared=
if [ "$kind" = shards ]; then
    manifest=$1 count=$2 jobs=$3
    shift 3
    case $manifest in -*) manifest=./$manifest ;; esac
    case $count in
        ''|*[!0-9]*|0*|????*) echo "SHARDS must be in 1..256" >&2; exit 1 ;;
    esac
    if [ "$count" -gt 256 ]; then echo "SHARDS must be in 1..256" >&2; exit 1; fi
    case $jobs in
        ''|*[!0-9]*|0*) echo "JOBS must be a positive decimal integer" >&2; exit 1 ;;
    esac
    if [ "${#jobs}" -gt 3 ] || [ "$jobs" -gt "$((count + 1))" ]; then
        jobs=$((count + 1))
    fi
    # Snapshot and validate all filenames before passing them to xargs. Each
    # invocation gets private objects, even on a cache miss with sharing off.
    work=$(mktemp -d "$target.shards.XXXXXX")
    trap 'rm -rf "$work"' 0
    trap 'exit 1' HUP INT TERM
    case $manifest in
        */*) dir=${manifest%/*} ;;
        *) dir=. ;;
    esac
    awk -v n="$count" 'BEGIN {
        print "shard_main.c"
        for (i = 0; i < n; i++) printf "shard_%02d.c\n", i
    }' > "$work/list"
    cmp -s "$work/list" "$manifest" || {
        echo "Invalid Stage-1 shard manifest: $manifest" >&2
        exit 1
    }
    cp "$dir/shared.h" "$work/shared.h"
    # A 255 exit can make xargs return while peers still use $work. Use
    # ordinary failure and skip queued compiles until all workers drain.
    if ! xargs -n 1 -P "$jobs" sh -c '
        [ ! -f "$3/failed" ] || exit 1
        sh "$@" || { : > "$3/failed"; exit 1; }
    ' worker "$0" shard "$work" "$opt" "$cache" "$cc" "$dir" < "$work/list"; then
        echo "Stage-1 shard compilation failed: $manifest" >&2
        exit 1
    fi

    if [ -f "$work/failed" ] || ! cmp -s "$dir/shared.h" "$work/shared.h" ||
            ! cmp -s "$manifest" "$work/list"; then
        echo "Stage-1 workers failed or emission changed during compilation: $manifest" >&2
        exit 1
    fi
    hits=0 total=0 shims=$#
    while IFS= read -r src || [ -n "$src" ]; do
        obj=$work/${src%.c}.o
        if [ ! -s "$obj" ]; then echo "Missing Stage-1 object: $obj" >&2; exit 1; fi
        if [ -f "$obj.hit" ]; then hits=$((hits + 1)); fi
        total=$((total + 1))
        set -- "$@" "$obj"
    done < "$work/list"
    # Preserve the original generated-code-before-runtime link order.
    while [ "$shims" -gt 0 ]; do
        shim=$1
        shift
        case $shim in -*) shim=./$shim ;; esac
        set -- "$@" "$shim"
        shims=$((shims - 1))
    done
    echo "$hits/$total shards cached, $((total - hits)) compiled"
    sh "$0" bin "$target" "$opt" "$cache" "$cc" "$@"
    exit 0
elif [ "$kind" = shard ]; then
    shared=$1/shared.h
    target=$target/${2%.c}.o
    set -- "$1/$2"
    kind=obj
fi
case $kind in
    obj)
        [ "$#" -eq 1 ] || { echo "Expected one Stage-1 C source" >&2; exit 1; }
        case $1 in -*) set -- "./$1" ;; esac
        flags="-std=c99 -O$opt -DMBLAZE_PTHREADS -pthread -I runtime"
        # Both shims must see the extern declarations owned by shard_main.c.
        case ${1##*/} in mblaze_std_shim.c|mblaze_sys_bridge.c)
            flags="$flags -DMBLAZE_SHARDED=1" ;;
        esac
        suffix=.o ;;
    bin) flags="-pthread ${LDFLAGS-} -lm"; suffix= ;;
    *) echo "Unknown Stage-1 artifact: $kind" >&2; exit 1 ;;
esac

# A literal compiler path may contain spaces. Otherwise CC can include
# a launcher and whitespace-separated arguments, without shell evaluation.
compiler() (
    set -f
    if [ -f "$cc" ]; then "$cc" "$@"; exit; fi
    $cc "$@"
)

work=$(mktemp -d "$target.XXXXXX")
data= meta=
trap 'rm -f "$data" "$meta"; rm -rf "$work"' 0
trap 'exit 1' HUP INT TERM
# Mach-O ad hoc signatures include the link output's basename.
tmp=$work/stage1-blaze-bootstrap$suffix

install_output() {
    if [ "$kind" = bin ]; then chmod +x "$tmp"; fi
    mv -f "$tmp" "$target"
}

# Resolve launchers as well as the driver. A tool may be replaced in place
# without changing either the command line or --version.
tool_ids() (
    set -f
    if [ -f "$cc" ]; then set -- "$cc"; else set -- $cc; fi
    for arg do
        case $arg in -*) continue ;; esac
        if path=$(command -v "$arg") && [ -f "$path" ]; then
            sha "$path" || exit 1
        elif [ -f "$arg" ]; then
            sha "$arg" || exit 1
        fi
    done
    if [ "$kind" = bin ]; then
        linker=$(compiler -print-prog-name=ld) || exit 1
        path=$(command -v "$linker") || exit 1
        sha "$path"
    fi
)

object_inputs() {
    # Keep raw source and runtime headers in the key. Probe the actual
    # include search too, including system headers and __FILE__ expansions.
    # -P omits line markers containing output-specific paths.
    compiler -E -P $flags "$1" -o "$work/preprocessed" || return 1
    if [ -n "$shared" ]; then
        printf '%s\n' "${1##*/}"
        sha < "$shared" || return 1
    fi
    sha - runtime/*.h < "$1" || return 1
    sha < "$work/preprocessed"
}

if [ -n "$cache" ]; then
    if command -v sha256sum >/dev/null 2>&1; then
        sha() { sha256sum "$@"; }
    else
        sha() { shasum -a 256 "$@"; }
    fi

    version=$(compiler --version)
    tools=$(tool_ids)
    if [ "$kind" = obj ]; then
        inputs=$(object_inputs "$1")
    else
        # Hash and link the same private snapshots, in argument order.
        index=0
        for file do
            index=$((index + 1))
            cp "$file" "$work/$index.o"
            shift
            set -- "$@" "$work/$index.o"
        done
        : > "$work/inputs"
        for file do sha < "$file" >> "$work/inputs"; done
        inputs=$(sha < "$work/inputs")
    fi
    printf '%s\0' stage1-v4 "$kind" "$opt" "$cc" "$version" "$tools" "$flags" "$inputs" \
        "${PATH-}" "${CPATH-}" "${C_INCLUDE_PATH-}" "${LIBRARY_PATH-}" \
        "${COMPILER_PATH-}" "${GCC_EXEC_PREFIX-}" "${SOURCE_DATE_EPOCH-}" \
        "${SDKROOT-}" "${DEVELOPER_DIR-}" "${MACOSX_DEPLOYMENT_TARGET-}" \
        "${ARCHFLAGS-}" "${CCC_OVERRIDE_OPTIONS-}" > "$work/key"
    key=$(sha < "$work/key")
    base=$cache/$kind/${key%% *}
    sidecar=$base.sha256
    if [ -f "$sidecar" ]; then
        IFS= read -r digest < "$sidecar" || digest=
        case $digest in
            *[!0123456789abcdef]*) digest= ;;
        esac
        artifact=$base.$digest$suffix
        if [ "${#digest}" -eq 64 ] && [ -f "$artifact" ] &&
                printf '%s\n' "$digest" | cmp -s - "$sidecar"; then
            cp "$artifact" "$tmp"
            actual=$(sha < "$tmp")
            if [ "${actual%% *}" = "$digest" ]; then
                echo "stage1-cache hit $target"
                if { [ "$kind" = bin ] && [ ! -x "$target" ]; } || ! cmp -s "$tmp" "$target"; then
                    install_output
                fi
                if [ -n "$shared" ]; then : > "$target.hit"; fi
                exit 0
            fi
            rm -f "$tmp"
        fi
    fi
    echo "stage1-cache miss $target"
fi

if [ "$kind" = obj ]; then
    compiler $flags -c "$@" -o "$tmp"
else
    # Libraries must follow their users on linkers with --as-needed.
    set -f
    compiler "$@" $flags -o "$tmp"
fi
if [ ! -s "$tmp" ]; then
    echo "Compiler produced no Stage-1 output for $target" >&2
    exit 1
fi
if [ -n "$cache" ]; then
    if [ "$kind" = obj ]; then
        after=$(object_inputs "$1")
        if [ "$inputs" != "$after" ]; then
            echo "Stage-1 inputs changed during compilation of $1" >&2
            exit 1
        fi
    fi
    mkdir -p "$cache/$kind"
    digest=$(sha < "$tmp")
    digest=${digest%% *}
    # The sidecar is the only commit point. Even writers producing different
    # bytes never overwrite the payload named by another writer's digest.
    artifact=$base.$digest$suffix
    data=$(mktemp "$artifact.XXXXXX")
    meta=$(mktemp "$sidecar.XXXXXX")
    cp "$tmp" "$data"
    printf '%s\n' "$digest" > "$meta"
    mv -f "$data" "$artifact"
    mv -f "$meta" "$sidecar"
fi
install_output
