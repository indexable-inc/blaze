#!/usr/bin/env bash
# Smoke one target's packaged release artifacts on a machine of that target: decompress and
# checksum the binaries, install the BZSB01 sysroot the way install.sh does, then run
# release-smoke.sh (version stamp + std hello world). A target no runner executes ships unchecked,
# which is how a darwin binary pinning a toolchain its archive lacked reached stable (#3536).
#
# Usage: release-smoke-target.sh <dist-dir>   (env: TAG, TARGET, BLAZE_RELEASE, RUNNER_TEMP)
set -euo pipefail
die() { echo "::error::$*" >&2; exit 1; }

dist=$1
: "${TAG:?}" "${TARGET:?}" "${BLAZE_RELEASE:?}" "${RUNNER_TEMP:?}"

# macOS runners ship shasum but not always sha256sum.
if command -v sha256sum >/dev/null 2>&1; then
  sha256() { sha256sum "$@"; }
else
  sha256() { shasum -a 256 "$@"; }
fi

if [[ "$(uname -s)" == Linux ]]; then
  # blaze's Linux sandbox needs unprivileged user namespaces and unlimited locked memory.
  if [[ -f /proc/sys/kernel/apparmor_restrict_unprivileged_userns ]] &&
    [[ "$(cat /proc/sys/kernel/apparmor_restrict_unprivileged_userns)" != 0 ]]; then
    sudo sysctl kernel.apparmor_restrict_unprivileged_userns=0
  fi
  if [[ "$(ulimit -l)" != unlimited ]]; then
    worker=$(pgrep -o -f Runner.Worker)
    sudo prlimit --pid "$worker" --memlock=unlimited:unlimited
    sudo prlimit --pid "$$" --memlock=unlimited:unlimited
    ulimit -l unlimited
  fi
fi

stage="$RUNNER_TEMP/smoke-bin"
mkdir -p "$stage"
for bin in blaze blaze-launcher blaze-fact-shim; do
  base="${bin}-${TAG}-${TARGET}"
  [[ -s "$dist/${base}.gz" ]] || die "missing ${base}.gz"
  (cd "$dist" && sha256 -c "${base}.gz.sha256")
  gzip -dc "$dist/${base}.gz" > "$stage/${bin}"
  want=$(awk '{print $1}' "$dist/${base}.sha256")
  got=$(sha256 "$stage/${bin}" | awk '{print $1}')
  [[ "$got" == "$want" ]] || die "SHA-256 mismatch for ${bin}"
  chmod 755 "$stage/${bin}"
done

sysroot="sysroot-${TAG}-${TARGET}.bzsb01"
(cd "$dist" && sha256 -c "${sysroot}.sha256")
timeout -k 10 120 "$stage/blaze" sysroot fetch --file "$dist/${sysroot}" --target "$TARGET"
bash "$(dirname "$0")/release-smoke.sh" "$stage/blaze"
