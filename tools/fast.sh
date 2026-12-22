#!/bin/bash
# The edit loop on a Mac: 3-4 s from an edit to a running program, where LLVM takes 35-50.
#   tools/fast.sh test rust.mono rust.flow     run the tests whose name contains a filter
#   tools/fast.sh test gate                    the whole correctness suite
#   tools/fast.sh ladder ROOT --rung=bodies    run the ladder (any arguments of `zig build ladder --`)
#   tools/fast.sh steady [PROGRAM.rs]          build it twice from nothing, compare every byte (ladder/steady.zig)
#   tools/fast.sh random SECONDS [SEED]        edit a program at random and compare each check with one from nothing
#   tools/fast.sh random SECONDS SEED DIR...   `blaze check` against `blaze check --fresh` on copies of real packages, two minutes each in turn
# Zig's own x86_64 generator, under Rosetta: programs run 2-3 times slower than native, so score whole rounds with
# `zig build ladder-dev` and land with `tools/gate.sh`. Tests of aarch64 code
# generation are skipped here, and the ladder's run rung has no target. The code rung lowers for arm64 macOS as always.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
zig=$HOME/.local/zig-fast/$(shasum -a 256 "$root/tools/zig-fast/zig-0.17.1.patch" | cut -c1-16)/zig
[ -x "$zig" ] || { echo "fast: this Mac has no fast Zig for this checkout's patch; build it once with tools/zig-fast/build.sh" >&2; exit 2; }
export ZIG_LIB_DIR=${ZIG_LIB_DIR:-$HOME/.local/zig/lib}
what=${1:-}; [ $# -gt 0 ] && shift
case $what in test | ladder | steady | random) ;; *) sed -n 2,10p "$0" >&2; exit 2 ;; esac
"$root/tools/bin/mains"
renice -n 10 -p $$ >/dev/null # The scoring build goes first; see tools/bin/zig.
cd "$root/compiler"
# One output per checkout, tool and process, so that two runs do not replace each other's program.
out=.zig-cache/fast; mkdir -p "$out"
# Rosetta has AVX2 and FMA, and cpuid says so only when asked.
export ROSETTA_ADVERTISE_AVX=1
# What a killed run left: the name ends in its process.
for old in "$out"/{test,ladder,steady,random}.*; do pid=${old#"$out"/*.}; pid=${pid%%.*}; [ ! -e "$old" ] || ps -p "$pid" >/dev/null || rm -rf "$old"; done
# f16c: without it a conversion to f16 calls a routine that returns in ax, and this generator reads xmm0.
flags=(-fno-llvm -target x86_64-macos -mcpu=baseline+f16c -lc --stack 268435456 --cache-dir .zig-cache)
# The digests that name store entries. The tool is native, so it is built once for each of its versions.
digests=$out/sources-$(shasum -a 256 sources.zig | cut -c1-16)
[ -x "$digests" ] || { "$HOME/.local/zig/zig" build-exe -Osafe sources.zig --cache-dir .zig-cache -femit-bin="$digests.$$" && mv "$digests.$$" "$digests"; }
"$digests" src "$out/sources.zig" 0.0.0-dev
if [ "$what" = steady ]; then
    # Without safety checks, which fill all new memory with one byte and so hide what reads it unwritten.
    "$zig" build-exe "${flags[@]}" -Ofast --dep sources -Mroot=src/ladder_main.zig "-Msources=$out/sources.zig" -femit-bin="$out/steady.$$"
    trap 'rm -rf "$out/steady.$$" "$out/steady.$$.dSYM"' EXIT
    [ $# -gt 0 ] || set -- src/ladder/steady.rs
    "$out/steady.$$" --steady "$@"
elif [ "$what" = ladder ]; then
    "$zig" build-exe "${flags[@]}" -Osafe --dep sources -Mroot=src/ladder_main.zig "-Msources=$out/sources.zig" -femit-bin="$out/ladder.$$"
    trap 'rm -rf "$out/ladder.$$" "$out/ladder.$$.dSYM"' EXIT
    # A score of this checkout is compared with its own last one, the first with the machine's, and uses the idle cores.
    case " $* " in *" --score "*)
        rung=score; for x in "$@"; do case $x in --rung=*) rung=${x#--rung=} ;; esac; done
        case " $* " in *" --ledger="*) ;; *)
            mine=$out/score.$rung.ledger
            [ -f "$mine" ] || cp "$HOME/.blaze/ladder-300.$rung.ledger" "$mine" 2>/dev/null || :
            set -- "$@" "--ledger=$mine" ;; esac
        case " $* " in *" --jobs="*) ;; *)
            idle=$(sysctl -n hw.ncpu vm.loadavg | awk 'NR==1 {n=$1} NR==2 {n=int(n-$2)} END {print (n < 4 ? 4 : (n > 12 ? 12 : n))}')
            set -- "$@" "--jobs=$idle" ;; esac ;;
    esac
    "$out/ladder.$$" "$@"
elif [ "$what" = random ]; then
    # For hours beside other work: the lowest priority, and a budget of time, which load cannot turn into a failure.
    [[ ${1:-} =~ ^[1-9][0-9]*$ ]] || { echo "usage: tools/fast.sh random SECONDS [SEED [PACKAGE...]]" >&2; exit 2; }
    renice -n 20 -p $$ >/dev/null
    if [ $# -gt 2 ]; then
        # These need the optimised ones, which other builds of this checkout replace.
        "$root/tools/bin/zig" build ladder-score user host-scripts
        mkdir "$out/random.$$"
        cp zig-out/bin/{blaze-ladder,blaze-user,blaze-host-tool,blaze-host-worker,libblaze-host-parents.dylib,libblaze-macro-host.dylib} "$out/random.$$"
        trap 'rm -rf "$out/random.$$"' EXIT
        end=$((SECONDS + $1)); seed=$2; shift 2; bad=0
        while [ "$SECONDS" -lt "$end" ]; do
            for package in "$@"; do
                [ "$SECONDS" -lt "$end" ] || break
                # 1: a difference, which stays on disk. All others end the run.
                "$out/random.$$/blaze-ladder" --edits "$out/random.$$/blaze-user" "$package" 120 "$seed" || { code=$?; [ "$code" = 1 ] || exit "$code"; bad=1; }
            done
            seed=$((seed + 1000))
        done
        exit "$bad"
    fi
    "$zig" test "${flags[@]}" -Odebug --dep sources -Mroot=src/all_tests.zig "-Msources=$out/sources.zig" --test-filter "rust.reuse after any" --test-runner test_runner.zig --test-no-exec -femit-bin="$out/random.$$"
    trap 'rm -rf "$out/random.$$" "$out/random.$$.dSYM"' EXIT
    end=$((SECONDS + $1)); seed=${2:-$(date +%s)}
    while left=$((end - SECONDS)); [ "$left" -gt 0 ]; do
        echo "seed $seed"
        BLAZE_SECONDS=$((left < 40 ? left : 40)) BLAZE_SEED=$seed "$out/random.$$" "--filter=rust.reuse after any"
        seed=$((seed + 1))
    done
else
    [ $# -gt 0 ] || { echo "fast: name at least one test filter, such as rust.mono" >&2; exit 2; }
    if [ "$*" = gate ]; then set --; fi
    filters=(); names=(); for f in "$@"; do filters+=(--test-filter "$f"); names+=("--filter=$f"); done
    "$zig" test "${flags[@]}" -Odebug --dep sources -Mroot=src/all_tests.zig "-Msources=$out/sources.zig" ${filters[@]+"${filters[@]}"} --test-runner test_runner.zig --test-no-exec -femit-bin="$out/test.$$"
    trap 'rm -rf "$out/test.$$" "$out/test.$$.dSYM"' EXIT
    "$out/test.$$" ${names[@]+"${names[@]}"}
fi
