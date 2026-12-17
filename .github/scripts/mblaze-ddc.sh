#!/usr/bin/env bash
set -euo pipefail
export SOURCE_DATE_EPOCH=0 TZ=UTC LC_ALL=C PATH=/usr/bin:/bin
export ASAN_OPTIONS=detect_leaks=0:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1
jobs=$(nproc)
work="$RUNNER_TEMP/ddc"
mkdir "$work"
filcc=/opt/filc/build/bin/filcc
flags='-std=c99 -O0 -Wall -Wextra -Werror -Wpedantic -Wconversion'
asan='-fsanitize=address,undefined -fno-sanitize-recover=all -no-pie'
ubsan='-fsanitize=undefined -fno-sanitize-recover=all'

# Use Make's SRCS for every compiler. Both tests share the same sanitized prerequisite.
make -C tools/mblaze -j"$jobs" CC=clang OUT="$work/clang" CFLAGS="$flags" SANFLAGS="$asan" \
  test-abi-contract test-diag bootstrap
clang -std=c99 -O2 tools/mblaze/tests/verify_stage0.c -o "$work/verify_stage0"
clang -std=c99 -O2 tools/mblaze/src/verify_chain.c -o "$work/verify_chain"
# verify_chain independently rebuilds at O0/O2/O2 and compares each transpilation.
log="$work/chain.log"
"$work/verify_chain" --mblaze-dir tools/mblaze --cc1 clang --cc2 gcc --cc3 "$filcc" | tee "$log" &
chain_pid=$!
ladder() {
  "$work/verify_stage0" --ladder --jobs "$jobs" "$work/$1" tools/mblaze "$2" "$3"
}
ladder clang clang "$asan"
for cc in gcc "$filcc"; do
  san=
  if [[ $cc == gcc ]]; then san=$ubsan; fi
  make -C tools/mblaze -j"$jobs" mblaze-parallel CC="$cc" OUT="$work/${cc##*/}" CFLAGS="$flags" SANFLAGS="$san"
done
ladder gcc gcc "$ubsan -Wno-type-limits -Wno-pedantic"
ladder filcc "$filcc" ""

wait "$chain_pid"
awk '/DDC MODE: 3-WAY INDEPENDENT COMPILER FAMILIES/{three=1}
     /VERIFIED \(SHA-256 match\)/{ok=1}
     END {exit !(three && ok)}' "$log"
make -C tools/mblaze -j"$jobs" mblaze-parallel CC=clang OUT="$work/mblaze" SANFLAGS=
"$work/clang-bootstrap" --stage1-live --sanitize --jobs "$jobs" --cc clang \
  --mblaze-bin "$work/mblaze" --out-dir "$work/live"
sums="$RUNNER_TEMP/SHA256SUMS.mblaze"
sha256sum tools/mblaze/{Makefile,bootstrap.c,src/*.[ch],runtime/*.h} > "$sums"
sha256sum -c "$sums" >/dev/null
awk '/^  \[/ {sub(/^  \[[^]]+\] /,""); if (length($1)==64 && $1~/^[0-9a-f]+$/) {print $1 "  ddc:" $2; n++}}
     /MANIFEST SHA-256/ {print "# " $0; manifest=1}
     END {exit !(n && manifest)}' "$log" >> "$sums"
echo "# Fil-C sha256:$FILC_SHA256" >> "$sums"
awk '/MANIFEST SHA-256/ {print "Three-way DDC passed. " $0}' "$log" >> "$GITHUB_STEP_SUMMARY"
