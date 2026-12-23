#!/bin/sh
# Run from compiler/. No inputs from the corpus. An argument is the part of a test's name to run instead of all.
set -eu
export PATH="$(git rev-parse --show-toplevel)/tools/bin:$HOME/.local/zig:$PATH"
root=$(mktemp -d)
trap 'rm -rf "$root"' EXIT
root=$(realpath "$root")
mkdir "$root/macros" "$root/src" "$root/out" "$root/dependency"
printf bundled >"$root/dependency/data"
printf '[package]\nname="caller"\n' >"$root/src/Cargo.toml"
printf declared >"$root/src/input"
zig cc -O2 src/rust/host/worker.c -o "$root/worker"
CARGO_MANIFEST_DIR="$root/dependency" rustc +nightly-2026-11-15 -Ccodegen-units=1 --crate-type cdylib src/rust/host/hostile.rs -o "$root/script.dylib"
(
ln -s "$PWD/src" "$root/src_compiler"
printf 'comptime { _ = @import("src_compiler/rust/host/oracle.zig"); }\n' >"$root/entry.zig"
cd src/rust/host
zig build-obj -j2 -O ReleaseFast -fPIC -lc "$root/entry.zig" -femit-bin="$root/oracle.o"
rustc +nightly-2026-11-15 -Ccodegen-units=1 -O --crate-type cdylib client.rs -Clink-arg="$root/oracle.o" -o "$root/client.dylib"
)
rustc +nightly-2026-11-15 -Ccodegen-units=1 --edition 2021 src/rust/host/program.rs -o "$root/program"
zig build host-macros -j2 -p "$root/tools"
mv "$root/tools/bin/libblaze-macro-host.dylib" "$root/macros.dylib"
mkdir "$root/csrc" "$root/shims" "$root/hostile" "$root/hostile/lib"
zig cc -O2 src/rust/host/tool_fixture.c -o "$root/tool_fixture"
cp "$root/tool_fixture" "$root/hostile/zig"
zig run sources.zig -- src "$root/sources.zig"
zig build-exe -O ReleaseSafe -lc --dep sources -Mroot=src/host_tool_main.zig -Msources="$root/sources.zig" -femit-bin="$root/shim"
for name in $(sed -n 's/^    "\(.*\)",$/\1/p' src/base/names.zig) rustc pkg-config cc c++ clang clang++ gcc g++ ar ranlib x86_64-linux-gnu-gcc; do cp "$root/shim" "$root/shims/$name"; done
zig cc -O2 -shared src/rust/host/parents.c -o "$root/shims/libblaze-host-parents.dylib"
echo SECRET >"$root/secret"
echo 'int f(int x) { return x + 1; }' >"$root/csrc/t.c"
printf '#define A f\n.globl A\nA:\n' >"$root/csrc/t.S"
echo 'int f(' >"$root/csrc/bad.c"
printf '#include <stdio.h>\n#ifndef __linux__\n#error host\n#endif\nint g(void) { return puts("x"); }\n' >"$root/csrc/libc.c"
echo '#include <os/log.h>' >"$root/csrc/sdk.c"
echo 'char big[1500000000] = {1};' >"$root/csrc/big.c"
sed '/^#\[proc_macro/d' src/rust/host/fixture_macros.rs >"$root/macros.rs"
{ echo '#![feature(proc_macro_span)]'; cat src/rust/host/macro_program.rs -; } >"$root/macro_program.rs" <<'RUST'
static ENTRIES: [Entry; 14] = [
    Entry { client: Client::expand1(macros::same), attribute: 0 },
    Entry { client: Client::expand1(macros::opens), attribute: 0 },
    Entry { client: Client::expand1(macros::show), attribute: 0 },
    Entry { client: Client::expand1(macros::placed), attribute: 0 },
    Entry { client: Client::expand1(macros::joined), attribute: 0 },
    Entry { client: Client::expand1(macros::parts), attribute: 0 },
    Entry { client: Client::expand1(macros::reads), attribute: 0 },
    Entry { client: Client::expand1(macros::crash), attribute: 0 },
    Entry { client: Client::expand2(macros::beside), attribute: 1 },
    Entry { client: Client::expand1(macros::whose), attribute: 0 },
    Entry { client: Client::expand1(macros::real), attribute: 0 },
    Entry { client: Client::expand1(macros::keeps), attribute: 0 },
    Entry { client: Client::expand1(macros::tells), attribute: 0 },
    Entry { client: Client::expand1(macros::counts), attribute: 0 },
];
mod macros;
RUST
rustc +nightly-2026-11-15 -Ccodegen-units=1 --edition 2024 "$root/macro_program.rs" -o "$root/macro_program"
rustc +nightly-2026-11-15 -vV >"$root/version"
for pair in aarch64-unknown-linux-gnu:aarch64 x86_64-unknown-linux-gnu:x86 i686-unknown-linux-gnu:x86; do
    rustc +nightly-2026-11-15 --print target-features --target "${pair%:*}" | cmp - "src/rust/host/target_features/${pair#*:}.txt"
done
# Recorded from the Mac's own programs: see base/record.py.
for case in shell scope files make patch m4 bash; do
    mkdir "$root/base_$case"
    (cd "$root/base_$case" && env -i HOME=/ PATH="$root/shims" "$root/shims/$([ $case = bash ] && echo bash || echo sh)" "$OLDPWD/src/base/cases/$case.sh" 2>/dev/null) | cmp - "src/base/cases/$case.out"
done
# The shell keeps nothing of a command that ended: 2000 turns once held 100 MB, and each fork copied them.
printf 'i=0\nwhile test $i -lt 2000; do x=`echo a$i | sed s/a/b/`; i=`expr $i + 1`; done\n' >"$root/turns.sh"
held=$(/usr/bin/time -l "$root/shims/sh" "$root/turns.sh" 2>&1 | awk '/maximum resident/ { print $1 }')
[ "$held" -lt 20000000 ] || { echo "the shell held $held bytes after 2000 commands"; exit 1; }
export BLAZE_HOST_FIXTURE=$root
# Not the wrapper that `zig` is in tools/bin: a tool runs confined, and may open only this directory.
export BLAZE_HOST_ZIG="$HOME/.local/zig/zig"
export BLAZE_HOST_LIBC="$HOME/.local/zig/lib/libc"
export BLAZE_HOST_SDK="$(xcrun --show-sdk-path)"
python3 -I src/rust/host/startup.py "$root"
zig build check -j2
BLAZE_TEST_JOBS=2 zig build test -j2 -Dfilter="${1:-rust.host}"
env -i "$root/worker" 5,67108864,5000000000,900000000000,268435456 "$root/client.dylib" "$root/src" "$root/macros" "$root/dependency" >/dev/null
zig run -j2 -O ReleaseFast src/rust/host/bench.zig
cd src/rust/host
printf 'test { _ = @import("src_compiler/rust/host/spawn.zig"); }\n' >"$root/spawn_test.zig"
for arch in x86_64 aarch64; do
    zig cc -target "$arch-linux-gnu" -O2 -Wall -Werror -c linux.c -o "$root/$arch.o"
    zig test -j2 -target "$arch-linux-gnu" -lc -fno-emit-bin "$root/spawn_test.zig"
done
zig cc -target x86_64-windows-gnu -Wall -Werror -c windows.c -o "$root/windows.o"
