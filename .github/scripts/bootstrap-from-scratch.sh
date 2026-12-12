#!/usr/bin/env bash
set -euo pipefail
export SOURCE_DATE_EPOCH=0 TZ=UTC LC_ALL=C
export ASAN_OPTIONS=detect_leaks=0:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1
out="$RUNNER_TEMP/bootstrap"
jobs=$(nproc)
mkdir "$out"
cd "$out"
files=(stage0/mblaze stage1/blaze-bootstrap stage2/blaze stage3/blaze stage4/blaze)
labels=('C99 + DDC' blaze-bootstrap blaze-cli 'blaze-cli + receipt' 'blaze-cli fixpoint')
started=$SECONDS
stage=0
report() {
  local rc=$? i status duration digest
  trap - EXIT
  printf '\n### Source bootstrap\n\n| Stage | SHA-256 | Duration | Result |\n|---|---|---:|---|\n'
  for i in {0..4}; do
    duration=—
    digest=—
    status='Not run'
    if [[ -f "$out/${files[i]}" ]]; then
      digest=$(sha256sum "$out/${files[i]}" | cut -d' ' -f1)
    fi
    if ((i < stage)); then
      status=Pass
      duration=${times[i]}
    elif ((i == stage)); then
      status=Fail
      duration="$((SECONDS-started))s"
    fi
    printf '| %s · %s | `%s` | %s | %s |\n' "$i" "${labels[i]}" "$digest" "$duration" "$status"
  done
  exit "$rc"
}
trap 'report >> "$GITHUB_STEP_SUMMARY"' EXIT
cd "$GITHUB_WORKSPACE"
bash .github/scripts/mblaze-ddc.sh
mkdir "$out/stage0" "$out/stage4"
cp "$RUNNER_TEMP/ddc/mblaze" "$out/stage0/mblaze"
times=("$((SECONDS-started))s")
stage=1
started=$SECONDS
# Keep both hops in one invocation so the driver attests the actual Stage 1 sources.
# Record progress even on a failed link or rejected fixpoint.
rc=0
"$RUNNER_TEMP/ddc/clang-bootstrap" --stage1-link --stage2-smoke \
  --cc clang --jobs "$jobs" --mblaze-bin "$out/stage0/mblaze" --out-dir "$out" \
  | tee "$out/driver.log" || rc=$?
cd "$out"
compile=$(sed -nE 's/.*in parallel \(([0-9]+) ms, jobs=.*/\1/p' driver.log)
link=$(sed -nE 's/.*link_ms=([0-9]+), sha256:.*/\1/p' driver.log)
if [[ -n $compile && -n $link ]]; then
  times[1]="$((compile+link))ms"
  stage=2
fi
for i in 2 3; do
  ms=$(sed -nE "s/.*stage${i}_ms=([0-9]+), sha256:.*/\\1/p" driver.log)
  if [[ -z $ms ]]; then break; fi
  times[i]="${ms}ms"
  stage=$((i+1))
done
if ((rc != 0)); then
  if ((stage == 4)); then stage=3; fi
  # Deduct completed builds from the failed stage's elapsed time.
  for ((i=1; i<stage; i++)); do
    ms=${times[i]%ms}
    started=$((started+ms/1000))
  done
  exit "$rc"
fi
stage=3
test "$(head -c6 bootstrap_chain.bzhc01)" = BZHC01
test "${#times[@]}" = 4
sha256sum "${files[@]:0:4}" bootstrap_chain.bzhc01 > SHA256SUMS
stage=4
started=$SECONDS
cd "$GITHUB_WORKSPACE"
"$out/stage3/blaze" build -p blaze-cli --bin blaze --aot-experimental \
  --workers "$jobs" -o "$out/stage4/blaze"
cd "$out"
sha256sum stage4/blaze >> SHA256SUMS
sha256sum -c SHA256SUMS
cmp stage2/blaze stage3/blaze
cmp stage3/blaze stage4/blaze
times[4]="$((SECONDS-started))s"
stage=5
