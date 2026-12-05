#!/usr/bin/env bash
# install.sh: verifies Linux locked memory, installs the resolved blaze release on cache miss
# (using site/install.sh from the caller checkout or the action repo), verifies blaze-launcher,
# and configures PATH, BLAZE_HOME, and BLAZE_STORE_MAX_GB.
set -euo pipefail

die() {
  echo "::error::blaze/install.sh: $*" >&2
  exit 1
}

here=$(cd "$(dirname "$0")" && pwd -P)
action_repo="${ACTION_REPO:-$(cd "$here/../../.." && pwd -P)}"
install_pinned="${INSTALL_PINNED:-true}"
version="${BLAZE_RESOLVED_VERSION:-}"
pinned_toolchain="${BLAZE_PINNED_TOOLCHAIN:-}"
require_launcher="${REQUIRE_LAUNCHER:-true}"
save_store="${SAVE_STORE:-true}"
store_max_gb="${STORE_MAX_GB:-12}"
progressive="${BLAZE_PROGRESSIVE:-1}"
cas_url="${BLAZE_CAS_URL:-https://pkg.ix.dev}"

if [ "$install_pinned" = "true" ]; then
  [ -n "$version" ] || die "BLAZE_RESOLVED_VERSION is empty"
fi

if [ "${RUNNER_OS:-}" = "Linux" ]; then
  if [ "$(ulimit -l)" != "unlimited" ]; then
    die "locked memory: RLIMIT_MEMLOCK is $(ulimit -l) KiB (expected unlimited after prlimit)"
  fi
fi

blaze_home="${BLAZE_HOME:-$HOME/.blaze}"
export BLAZE_HOME="$blaze_home"
bin="$blaze_home/bin"
export PATH="$bin:$PATH"
if [ -n "${GITHUB_PATH:-}" ]; then
  echo "$bin" >> "$GITHUB_PATH"
fi

if [ "$install_pinned" = "true" ]; then
  have=""
  if [ -x "$bin/blaze" ]; then
    have=$("$bin/blaze" --version 2>/dev/null | awk '$1 == "blaze" { print $2 }' || true)
  fi

  need_install=false
  if [ "$have" != "$version" ]; then
    need_install=true
  elif [ "$require_launcher" = "true" ] && [ ! -x "$bin/blaze-launcher" ]; then
    need_install=true
  elif [ -n "$pinned_toolchain" ] && [ ! -f "$blaze_home/toolchain/$pinned_toolchain" ]; then
    need_install=true
  fi

  if [ "$need_install" = "true" ]; then
    installer=""
    if [ -f site/install.sh ]; then
      installer="site/install.sh"
    elif [ -f "$action_repo/site/install.sh" ]; then
      installer="$action_repo/site/install.sh"
    else
      die "site/install.sh not found in checkout or action repo ($action_repo)"
    fi

    export BLAZE_PROGRESSIVE="$progressive"
    export BLAZE_CAS_URL="$cas_url"
    export BLAZE_NO_MODIFY_PATH=1
    extra_flags=""
    if [ "$progressive" = "0" ]; then
      extra_flags="--no-progressive"
    fi

    if command -v timeout >/dev/null 2>&1; then
      timeout -k 30 300 sh "$installer" --version "$version" --no-toolchain --no-completions --no-man --verbose $extra_flags
    elif command -v gtimeout >/dev/null 2>&1; then
      gtimeout -k 30 300 sh "$installer" --version "$version" --no-toolchain --no-completions --no-man --verbose $extra_flags
    else
      sh "$installer" --version "$version" --no-toolchain --no-completions --no-man --verbose $extra_flags
    fi
  fi

  [ -x "$bin/blaze" ] || die "blaze binary missing at $bin/blaze after install"
  # On progressive installs (`blaze-boot`), running `blaze --version` immediately preempts P0
  # (`blaze`, `blaze-launcher`, `blaze-fact-shim`) and verifies/execs the real compiler while P1
  # (`std` + `bstd` CAS seed) and P2 (`BLZBLM01` Bloom) hydrate in parallel in the background.
  "$bin/blaze" --version
  if [ "$require_launcher" = "true" ] && [ ! -x "$bin/blaze-launcher" ]; then
    die "blaze-launcher missing at $bin/blaze-launcher (v2 release $version must bundle blaze-launcher)"
  fi
fi

if [ -n "${GITHUB_ENV:-}" ]; then
  echo "BLAZE_HOME=$blaze_home" >> "$GITHUB_ENV"
  if [ "${RUNNER_ENVIRONMENT:-}" = "self-hosted" ]; then
    echo "BLAZE_STORE_MAX_GB=200" >> "$GITHUB_ENV"
  elif [ "$save_store" != "true" ]; then
    echo "BLAZE_STORE_MAX_GB=0" >> "$GITHUB_ENV"
  else
    echo "BLAZE_STORE_MAX_GB=$store_max_gb" >> "$GITHUB_ENV"
  fi
fi

mkdir -p "$blaze_home/v2"
if [ ! -e "$blaze_home/v2/toolchain" ] && [ -d "$blaze_home/toolchain" ]; then
  ln -s "$blaze_home/toolchain" "$blaze_home/v2/toolchain"
fi
