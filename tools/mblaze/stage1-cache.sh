#!/bin/sh
# stage1-cache.sh obj|bin target opt cache-dir compiler input...
set -eu
export LC_ALL=C
kind=$1 target=$2 opt=$3 cache=$4 cc=$5
shift 5
case $kind in
    obj) flags="-std=c99 -O$opt -DMBLAZE_PTHREADS -pthread -I runtime"; suffix=.o ;;
    bin) flags=-pthread; suffix= ;;
    *) echo "Unknown Stage-1 artifact: $kind" >&2; exit 1 ;;
esac

# The compiler command can include a launcher and arguments.
compiler() (
    set -f
    $cc "$@"
)

work=$(mktemp -d "$target.XXXXXX")
data= meta=
trap 'rm -f "$data" "$meta"; rm -rf "$work"' EXIT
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
    for arg in $cc; do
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
    # -P omits line markers containing the output-specific main.c path.
    compiler -E -P $flags "$1" -o "$work/preprocessed" || return 1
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
    printf '%s\0' stage1-v2 "$kind" "$opt" "$cc" "$version" "$tools" "$flags" "$inputs" \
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
    compiler $flags "$@" -o "$tmp"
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
