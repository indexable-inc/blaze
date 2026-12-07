#!/usr/bin/env bash
# Installs a SHA-256 verified Blaze release from https://blaze-releases.ix.dev for GitHub Actions,
# adds ~/.blaze/bin to $GITHUB_PATH, exports BLAZE_HOME (and optional BLAZE_REMOTE_CACHE) to
# $GITHUB_ENV, and emits `version` and `target` to $GITHUB_OUTPUT.
#
# Supports `--dry-run` (or `--resolve-only`) to detect target, resolve channel/version, and verify
# release metadata reachability without modifying $BLAZE_HOME or GitHub Actions state files.
set -euo pipefail

export LC_ALL=C

die() {
  local msg="$*"
  msg="${msg//'%'/'%25'}"
  msg="${msg//$'\r'/'%0D'}"
  msg="${msg//$'\n'/'%0A'}"
  echo "::error::blaze/setup: ${msg}" >&2
  exit 1
}

trim() {
  local s="$1"
  s="${s#"${s%%[![:space:]]*}"}"
  s="${s%"${s##*[![:space:]]}"}"
  printf '%s' "$s"
}

require_single_line() {
  local name="$1"
  local val="$2"
  case "$val" in
    *$'\n'* | *$'\r'*)
      die "$name must be a single line"
      ;;
  esac
}

require_bool() {
  local name="$1"
  local val="$2"
  case "$val" in
    true | false) ;;
    *) die "invalid $name='$val' (expected 'true' or 'false')" ;;
  esac
}

is_valid_version() {
  [[ "$1" =~ ^[0-9]+(\.[0-9]+)+$ ]]
}

dry_run=false
while [ $# -gt 0 ]; do
  case "$1" in
    --dry-run | --resolve-only)
      dry_run=true
      shift
      ;;
    --channel)
      [ $# -gt 1 ] || die "--channel requires a value ('stable' or 'canary')"
      INPUT_CHANNEL="$2"
      shift 2
      ;;
    --channel=*)
      INPUT_CHANNEL="${1#--channel=}"
      shift
      ;;
    --version)
      [ $# -gt 1 ] || die "--version requires a value (e.g. 0.20261207.0)"
      INPUT_VERSION="$2"
      shift 2
      ;;
    --version=*)
      INPUT_VERSION="${1#--version=}"
      shift
      ;;
    *)
      die "unknown argument: $1"
      ;;
  esac
done

# -----------------------------------------------------------------------------
# Validate inputs and environment

releases="${BLAZE_RELEASES:-https://blaze-releases.ix.dev}"
releases="${releases%/}"
case "$releases" in
  https://*) ;;
  *) die "BLAZE_RELEASES='$releases' must use https://" ;;
esac
require_single_line "BLAZE_RELEASES" "$releases"

channel=$(trim "${INPUT_CHANNEL:-stable}")
version=$(trim "${INPUT_VERSION:-}")
remote_cache=$(trim "${INPUT_REMOTE_CACHE:-}")
input_cache=$(trim "${INPUT_CACHE:-true}")
input_warm=$(trim "${INPUT_WARM_TOOLCHAIN:-true}")

require_single_line "channel" "$channel"
require_single_line "version" "$version"
require_single_line "remote-cache" "$remote_cache"
require_bool "cache" "$input_cache"
require_bool "warm-toolchain" "$input_warm"

# Accept channel names passed via `version` for ergonomics (matches site/install.sh).
case "$version" in
  stable | canary)
    channel="$version"
    version=""
    ;;
esac

if [ -n "$version" ]; then
  version="${version#v}"
  is_valid_version "$version" || die "invalid version '$version' (expected numeric semver/calver such as 0.20261207.0)"
else
  case "$channel" in
    stable | canary) ;;
    *) die "unsupported channel '$channel' (expected 'stable' or 'canary')" ;;
  esac
fi

command -v curl >/dev/null 2>&1 || die "curl is required to download Blaze releases"

# -----------------------------------------------------------------------------
# Detect supported host target triple

os=$(uname -s)
arch=$(uname -m)
target=""

case "$os" in
  Darwin)
    # A shell under Rosetta reports x86_64 on Apple silicon.
    if [ "$arch" = "x86_64" ] && [ "$(sysctl -n sysctl.proc_translated 2>/dev/null || true)" = "1" ]; then
      arch="arm64"
    fi
    case "$arch" in
      arm64 | aarch64)
        target="aarch64-apple-darwin"
        ;;
      *)
        die "unsupported macOS architecture '$arch'. Blaze supports: aarch64-apple-darwin (Apple silicon), x86_64-unknown-linux-gnu, and aarch64-unknown-linux-gnu."
        ;;
    esac
    ;;
  Linux)
    case "$arch" in
      x86_64 | amd64)
        target="x86_64-unknown-linux-gnu"
        ;;
      aarch64 | arm64)
        target="aarch64-unknown-linux-gnu"
        ;;
      *)
        die "unsupported Linux architecture '$arch'. Blaze supports: x86_64-unknown-linux-gnu, aarch64-unknown-linux-gnu, and aarch64-apple-darwin."
        ;;
    esac
    ldd_out=$(ldd --version 2>&1 || true)
    if printf '%s\n' "$ldd_out" | grep -qi musl; then
      die "unsupported Linux libc (musl). Blaze Linux builds require glibc 2.34+ (e.g. Ubuntu 22.04+, Debian 12+, Fedora)."
    fi
    glibc=$(getconf GNU_LIBC_VERSION 2>/dev/null | sed -n 's/^glibc //p' || true)
    if [ -n "$glibc" ]; then
      glibc_major="${glibc%%.*}"
      glibc_rest="${glibc#*.}"
      glibc_minor="${glibc_rest%%.*}"
      if [[ "$glibc_major" =~ ^[0-9]+$ ]] && [[ "$glibc_minor" =~ ^[0-9]+$ ]]; then
        if [ "$glibc_major" -lt 2 ] || { [ "$glibc_major" -eq 2 ] && [ "$glibc_minor" -lt 34 ]; }; then
          die "unsupported glibc $glibc (Blaze requires glibc 2.34+; use Ubuntu 22.04+, Debian 12+, or newer)."
        fi
      fi
    fi
    ;;
  MINGW* | MSYS* | CYGWIN* | Windows_NT)
    die "unsupported OS '$os'. This GitHub Action currently supports Linux (x86_64, aarch64) and macOS (Apple silicon). Windows tracking: https://github.com/indexable-inc/blaze/issues/1389"
    ;;
  *)
    die "unsupported OS '$os' ($arch). Blaze supports: x86_64-unknown-linux-gnu, aarch64-unknown-linux-gnu, and aarch64-apple-darwin."
    ;;
esac

# -----------------------------------------------------------------------------
# Resolve version from channel when not explicitly pinned

fetch_text() {
  curl --proto '=https' --tlsv1.2 -fsSL --connect-timeout 10 --retry 3 --max-time 30 "$1"
}

fetch_file() {
  curl --proto '=https' --tlsv1.2 -fsSL --connect-timeout 10 --retry 3 --max-time 300 -o "$2" "$1"
}

if [ -z "$version" ]; then
  channel_url="${releases}/channels/${channel}"
  fetched=$(fetch_text "$channel_url") || die "failed to resolve Blaze channel '$channel' from $channel_url"
  fetched=$(trim "$fetched")
  fetched="${fetched#v}"
  is_valid_version "$fetched" || die "channel '$channel' ($channel_url) returned invalid version '$fetched'"
  version="$fetched"
fi

tag="v${version}"
asset="blaze-${tag}-${target}.tar.xz"
archive_url="${releases}/${tag}/${asset}"
sha256_url="${archive_url}.sha256"

if [ "$dry_run" = "true" ]; then
  sha_line=$(fetch_text "$sha256_url") || die "release asset checksum not found at $sha256_url (verify release $tag publishes $target)"
  expected_sha=$(printf '%s\n' "$sha_line" | awk '{ print tolower($1); exit }')
  [[ "$expected_sha" =~ ^[0-9a-f]{64}$ ]] || die "invalid SHA-256 in $sha256_url: '$sha_line'"
  printf 'version=%s\n' "$version"
  printf 'target=%s\n' "$target"
  printf 'archive_url=%s\n' "$archive_url"
  printf 'sha256_url=%s\n' "$sha256_url"
  printf 'sha256=%s\n' "$expected_sha"
  exit 0
fi

# -----------------------------------------------------------------------------
# Download, verify SHA-256, and atomically install into ${BLAZE_HOME:-~/.blaze}

sha256_file() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{ print tolower($1) }'
  elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "$1" | awk '{ print tolower($1) }'
  else
    die "neither sha256sum nor shasum is installed to verify download integrity"
  fi
}

blaze_home="${BLAZE_HOME:-$HOME/.blaze}"
require_single_line "BLAZE_HOME" "$blaze_home"
bin="$blaze_home/bin"

have=""
if [ -x "$bin/blaze" ]; then
  have=$("$bin/blaze" --version 2>/dev/null | awk '$1 == "blaze" { print $2; exit }' || true)
fi

if [ "$have" = "$version" ]; then
  echo "Blaze ${version} (${target}) is already installed at ${bin}/blaze"
else
  if ! command -v xz >/dev/null 2>&1 && ! tar --version 2>/dev/null | grep -qi bsdtar; then
    die "xz (or bsdtar) is required to unpack ${asset}"
  fi

  tmp=$(mktemp -d 2>/dev/null || mktemp -d -t blaze-setup)
  trap 'rm -rf "$tmp"' EXIT

  echo "Installing Blaze ${version} (${target}) from ${releases}..."
  fetch_file "$sha256_url" "$tmp/${asset}.sha256" ||
    die "failed to fetch checksum ${sha256_url} (check that release ${tag} exists for ${target}: https://github.com/indexable-inc/blaze/releases)"

  expected_sha=$(awk '{ print tolower($1); exit }' "$tmp/${asset}.sha256")
  expected_name=$(awk '{ print $2; exit }' "$tmp/${asset}.sha256")
  [[ "$expected_sha" =~ ^[0-9a-f]{64}$ ]] ||
    die "invalid SHA-256 digest in ${sha256_url}"
  if [ -n "$expected_name" ] && [ "$expected_name" != "$asset" ] && [ "$expected_name" != "*${asset}" ]; then
    die "checksum filename mismatch in ${sha256_url}: expected '${asset}', got '${expected_name}'"
  fi

  fetch_file "$archive_url" "$tmp/${asset}" ||
    die "failed to download ${archive_url}"

  actual_sha=$(sha256_file "$tmp/${asset}")
  if [ "$actual_sha" != "$expected_sha" ]; then
    die "SHA-256 verification failed for ${asset}: expected ${expected_sha}, got ${actual_sha}"
  fi

  mkdir -p "$tmp/unpacked"
  tar -xof "$tmp/${asset}" -C "$tmp/unpacked" ||
    die "failed to unpack ${asset}"

  shopt -s nullglob
  unpacked_dirs=("$tmp/unpacked"/*/)
  shopt -u nullglob
  if [ "${#unpacked_dirs[@]}" -ne 1 ]; then
    die "${asset} is not a valid Blaze release archive (expected 1 top-level directory, found ${#unpacked_dirs[@]})"
  fi
  unpacked="${unpacked_dirs[0]%/}"
  [ -x "$unpacked/blaze" ] || die "${asset} is missing executable 'blaze' binary"

  mkdir -p "$bin"

  put_exec() {
    local stage="$bin/.$2.blaze-new.$$"
    cp "$1" "$stage"
    chmod 755 "$stage"
    mv -f "$stage" "$bin/$2"
  }

  # Install companion binaries, data files, and toolchain shelf BEFORE atomically
  # publishing `bin/blaze` so an interrupted install can never leave a matching
  # `blaze --version` with missing companions.
  for program in "$unpacked"/*; do
    base=$(basename "$program")
    case "$base" in
      blaze | blaze-[0-9]*) continue ;;
    esac
    if [ -f "$program" ] && [ -x "$program" ]; then
      put_exec "$program" "$base"
    fi
  done

  if [ -f "$unpacked/explore-core.wasm" ]; then
    stage="$bin/.explore-core.wasm.blaze-new.$$"
    cp "$unpacked/explore-core.wasm" "$stage"
    chmod 644 "$stage"
    mv -f "$stage" "$bin/explore-core.wasm"
  fi

  if [ -d "$unpacked/toolchain" ]; then
    shelf="$blaze_home/toolchain"
    mkdir -p "$shelf"
    for entry in "$unpacked/toolchain"/*; do
      [ -f "$entry" ] || continue
      name=$(basename "$entry")
      if [ ! -f "$shelf/$name" ]; then
        stage="$shelf/.$name.blaze-new.$$"
        cp "$entry" "$stage"
        chmod 644 "$stage"
        mv -f "$stage" "$shelf/$name"
      fi
    done
  fi

  put_exec "$unpacked/blaze" "blaze-${version}"
  link_stage="$bin/.blaze.blaze-new.$$"
  rm -f "$link_stage"
  ln -s "blaze-${version}" "$link_stage"
  mv -f "$link_stage" "$bin/blaze"
  for stale in "$bin"/blaze-[0-9]*; do
    if [ -f "$stale" ] && [ "$(basename "$stale")" != "blaze-${version}" ]; then
      rm -f "$stale"
    fi
  done
fi

mkdir -p "$blaze_home/v2"
if [ ! -e "$blaze_home/v2/toolchain" ] && [ -d "$blaze_home/toolchain" ]; then
  ln -s "$blaze_home/toolchain" "$blaze_home/v2/toolchain"
fi

[ -x "$bin/blaze" ] || die "blaze binary missing at ${bin}/blaze after installation"
"$bin/blaze" --version

# -----------------------------------------------------------------------------
# Wire PATH, environment variables, and GitHub Action outputs

export PATH="$bin:$PATH"
if [ -n "${GITHUB_PATH:-}" ]; then
  printf '%s\n' "$bin" >> "$GITHUB_PATH"
fi

if [ -n "${GITHUB_ENV:-}" ]; then
  printf 'BLAZE_HOME=%s\n' "$blaze_home" >> "$GITHUB_ENV"
  if [ -n "$remote_cache" ]; then
    printf 'BLAZE_REMOTE_CACHE=%s\n' "$remote_cache" >> "$GITHUB_ENV"
  fi
fi

if [ -n "${GITHUB_OUTPUT:-}" ]; then
  printf 'version=%s\n' "$version" >> "$GITHUB_OUTPUT"
  printf 'target=%s\n' "$target" >> "$GITHUB_OUTPUT"
  printf 'blaze-home=%s\n' "$blaze_home" >> "$GITHUB_OUTPUT"
fi
