#!/usr/bin/env bash
# Resolve release metadata and check the pinned inputs before installing the compiler.
set -euo pipefail
export LC_ALL=C
die() { echo "::error::$*" >&2; exit 1; }

if [[ "$ARM64_ONLY" == true && -n "$PUBLISH_FROM_RUN" ]]; then
  die "ARM64-only releases require a fresh build and native smoke"
fi
if [[ "$REF_TYPE" == tag ]]; then
  TAG="$REF_NAME"
  PROMOTE=true
elif [[ "$GITHUB_REF" == refs/heads/main && "$EVENT_NAME" == push ]]; then
  TAG="v0.$(date -u +%Y%m%d).$GITHUB_RUN_NUMBER"
  PROMOTE=false
else
  TAG="$INPUT_TAG"
  PROMOTE="$INPUT_STABLE"
fi
[[ "$TAG" =~ ^v[0-9]+\.[0-9]+(\.[0-9]+)?$ ]] || die "invalid release tag '$TAG' (expected vMAJOR.MINOR[.PATCH])"
if [[ "$ARM64_ONLY" == true ]]; then PROMOTE=false; fi

floor=$(tr -d '[:space:]' < .github/blaze-cli-version)
[[ "${floor#v}" =~ ^[0-9]+(\.[0-9]+)+$ ]] || die "invalid .github/blaze-cli-version '$floor'"
[[ -s pins/toolchain ]] || die "missing or empty pins/toolchain"
for script in .github/actions/{blaze,script}/*.sh .github/scripts/release-*.sh; do
  bash -n "$script"
done
.github/actions/script/bins.sh release >/dev/null
jq -e '
  (.version | type == "string" and length > 0) and
  (.cross_sysroots | type == "object" and length > 0) and
  (.targets | [.["aarch64-unknown-linux-gnu"], .["x86_64-unknown-linux-gnu"], .["aarch64-apple-darwin"]]
    | all(.sha256 | type == "string" and test("^[0-9a-f]{64}$")))
' pins/clang.json >/dev/null || die "invalid pins/clang.json"
for answers in pins/answers/{rustc,own_targets}.json; do
  jq -e '.targets | type == "object" and length > 0' "$answers" >/dev/null || die "invalid $answers"
done

pin=crates/blaze-toolchain/PINNED
pinned=$(tr -d '[:space:]' < "$pin")
[[ "$pinned" =~ ^[0-9a-f]{64}$ ]] || die "$pin must contain 64 lowercase hex digits"
pin_commit=$(git log -1 --format=%H -- "$pin")
shallow=$(git rev-parse --git-path shallow)
# Git can report the shallow boundary as the file's creation commit.
if [[ -f "$shallow" ]] && { [[ -z "$pin_commit" ]] || grep -Fxq -- "$pin_commit" "$shallow"; }; then
  timeout -k 5 60 git fetch --unshallow --quiet
  pin_commit=$(git log -1 --format=%H -- "$pin")
fi
[[ -n "$pin_commit" ]] || die "missing history for $pin"

manifests=()
while IFS= read -r m; do
  [ -n "$m" ] && manifests+=("$m")
done < <(find crates -maxdepth 4 -name Cargo.toml \
  ! -path '*/target/*' ! -path '*/tests/*' ! -path '*/benches/*' ! -path '*/examples/*' ! -path '*/vendor/*' \
  -type f | sort)

bstd_dirs=()
while IFS= read -r d; do
  [ -n "$d" ] && bstd_dirs+=("$d")
done < <(awk '
  FNR == 1 {
    cur_dir = FILENAME
    sub(/\/Cargo\.toml$/, "", cur_dir)
    cur_pkg = ""
    section = ""
  }
  /^\[/ {
    section = $0
    sub(/[ \t]*#.*$/, "", section)
    next
  }
  section == "[package]" && cur_pkg == "" && /^[ \t]*name[ \t]*=/ {
    v = $0
    sub(/^[^"]*"/, "", v)
    sub(/".*$/, "", v)
    cur_pkg = v
    pkg_dir[cur_pkg] = cur_dir
    next
  }
  (section == "[dependencies]" || section ~ /^\[target\..*\.dependencies\]$/) && cur_pkg != "" {
    line = $0
    sub(/#.*$/, "", line)
    if (line ~ /optional[ \t]*=[ \t]*true/) next
    if (line ~ /^[ \t]*[A-Za-z0-9_-]+[ \t]*(\.|=)/) {
      k = line
      sub(/^[ \t]*/, "", k)
      sub(/[ \t]*(\.|=).*$/, "", k)
      if (line ~ /package[ \t]*=[ \t]*"/) {
        p = line
        sub(/^.*package[ \t]*=[ \t]*"/, "", p)
        sub(/".*$/, "", p)
        dep = p
      } else {
        dep = k
      }
      deps[cur_pkg] = deps[cur_pkg] "\t" dep
    }
  }
  END {
    q[1] = "blaze-std"; h = 1; t = 1
    while (h <= t) {
      p = q[h++]
      if (seen[p]++) continue
      if (p in pkg_dir) {
        print pkg_dir[p]
        n = split(deps[p], arr, "\t")
        for (i = 2; i <= n; i++) {
          if (arr[i] != "" && !seen[arr[i]]) q[++t] = arr[i]
        }
      }
    }
  }
' "${manifests[@]}" | sort -u)

[ "${#bstd_dirs[@]}" -gt 0 ] || { echo "::error::failed to resolve default blaze-std crate closure" >&2; exit 1; }

stale_files=$(git diff --name-only "$pin_commit"..HEAD -- library/ pins/answers/{rustc,own_targets}.json "${bstd_dirs[@]}" |
  awk '$0 !~ /(^|\/)\./ && $0 !~ /(^|\/)target\//')
if [ -n "$stale_files" ]; then
  echo "::error::crates/blaze-toolchain/PINNED ($pinned, last updated in ${pin_commit:0:10}) is stale: toolchain source files changed since then!" >&2
  printf '%s\n' "$stale_files" | head -n 30 >&2
  echo "::error::refresh crates/blaze-toolchain/PINNED via toolchain_cut (write_pin: true) before running a release" >&2
  exit 1
fi

BLAZE_VERSION=$(INPUT_VERSION="$INPUT_BLAZE_VERSION" .github/actions/blaze/resolve.sh --version-only)
printf 'tag=%s\nversion=%s\npromote_stable=%s\nblaze_version=%s\n' \
  "$TAG" "${TAG#v}" "$PROMOTE" "$BLAZE_VERSION" >> "$GITHUB_OUTPUT"
