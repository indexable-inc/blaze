#!/usr/bin/env bash
# resolve.sh: resolves pinned blaze version (explicit, .github/blaze-cli-version, or channel),
# auto-detects whether the repo needs the 1.8 GB pinned clang-23 shelf (<30 ms pure bash/awk),
# and emits deterministic GitHub Actions outputs for all 4 decoupled caches:
#   1. blaze-tools-v2-...        (pinned blaze binary + stdlib toolchain packs)
#   2. blaze-clang-...           (pinned clang-23 shelf, ONLY when need-clang=true)
#   3. blaze-store-v2-...        (incremental ~/.blaze/* store + PGO)
#   4. blaze-warm-stdlib-v1-...  (immutable warmed stdlib seed for ~2s cold-store recovery)
set -euo pipefail

export LC_ALL=C

die() {
  echo "::error::blaze/resolve.sh: $*" >&2
  exit 1
}

sha256_file() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{ print $1 }'
  else
    shasum -a 256 "$1" | awk '{ print $1 }'
  fi
}

here=$(cd "$(dirname "$0")" && pwd -P)
action_repo="${ACTION_REPO:-$(cd "$here/../../.." && pwd -P)}"
os="${RUNNER_OS:-$(uname -s)}"
arch="${RUNNER_ARCH:-$(uname -m)}"
ref="${GITHUB_REF_NAME:-local}"
sha="${GITHUB_SHA:-local}"
manifest_path="${INPUT_MANIFEST_PATH:-Cargo.toml}"
manifest_path="${manifest_path#./}"
cache_scope="${INPUT_CACHE_SCOPE:-}"
raw_version="${INPUT_VERSION:-}"
raw_need_clang="${INPUT_NEED_CLANG:-auto}"
releases_url="${BLAZE_RELEASES:-https://blaze-releases.ix.dev}"
releases_url="${releases_url%/}"

# 1. Resolve exact blaze release version (zero network when pinned or .github/blaze-cli-version exists).
version=""
channel=""
case "$raw_version" in
  "")
    if [ -f .github/blaze-cli-version ]; then
      version=$(tr -d '[:space:]' < .github/blaze-cli-version)
    else
      channel="stable"
    fi
    ;;
  stable|canary)
    channel="$raw_version"
    ;;
  *)
    version="${raw_version#v}"
    ;;
esac

if [ -n "$channel" ]; then
  channel_url="$releases_url/channels/$channel"
  version=$(curl --proto '=https' --tlsv1.2 -fsSL --retry 3 --max-time 30 "$channel_url" | tr -d ' \r\n') ||
    die "failed to resolve blaze channel '$channel' from $channel_url"
  case "$version" in
    *[!0-9.]*|.*|*.|*..*) die "channel '$channel' returned invalid version '$version' from $channel_url" ;;
    [0-9]*.[0-9]*) ;;
    *) die "channel '$channel' returned invalid version '$version' from $channel_url" ;;
  esac
fi

[ -n "$version" ] || die "resolved empty blaze version"

# 2. Resolve pinned stdlib toolchain hash (present in Blaze's own repo, 'default' in external repos).
pinned_full=""
pinned_short="default"
if [ -f crates/blaze-toolchain/PINNED ]; then
  pinned_full=$(tr -d '[:space:]' < crates/blaze-toolchain/PINNED)
  if [ -n "$pinned_full" ]; then
    pinned_short="${pinned_full:0:16}"
  fi
fi

# 3. Resolve need-clang (`true`, `false`, or `auto` in <30 ms pure bash/awk).
need_clang="false"
clang_reason=""

detect_clang_auto() {
  local ws_dir
  ws_dir=$(dirname "$manifest_path")
  ws_dir="${ws_dir#./}"

  local lockfiles=()
  if [ "$ws_dir" != "." ] && [ -f "$ws_dir/Cargo.lock" ]; then
    lockfiles+=("$ws_dir/Cargo.lock")
  fi
  if [ -f Cargo.lock ]; then
    lockfiles+=("Cargo.lock")
  fi

  local native_regex='^(cc|cmake|bindgen|bindgen-cli|pkg-config|vcpkg|autotools|meson|nasm-rs|cxx-build|autocxx-bindgen|ring|aws-lc-sys|aws-lc-fips-sys|boring-sys|openssl-sys|mbedtls-sys-auto|libsodium-sys|libsqlite3-sys|rusqlite|zstd-sys|bzip2-sys|curl-sys|lz4-sys|libz-sys|libz-ng-sys|librocksdb-sys|rocksdb|libssh2-sys|libgit2-sys|pq-sys|mysqlclient-sys|tikv-jemalloc-sys|jemalloc-sys|libmimalloc-sys|mimalloc|snappy-sys|onig_sys|sass-sys|skia-safe|freetype-sys|expat-sys|fontconfig-sys|clang-sys|llvm-sys|tree-sitter|luajit-src|mlua-sys|libduckdb-sys|duckdb|rdkafka-sys|secp256k1-sys|blst|esaxx-rs|sentencepiece-sys|ort-sys|llama-cpp-sys-2|whisper-rs-sys|shaderc-sys|glslang-sys|spirv-cross|sdl2-sys|glfw-sys|alsa-sys|wayland-sys|x11-dl|v8|deno_core|gmp-mpfr-sys|openblas-src|blas-src|lapack-src|hdf5-sys|geos-sys|proj-sys|gdal-sys|ffmpeg-sys-next|gstreamer-sys|opencv|tesseract-sys|leptonica-sys)$'

  # Pass A: inspect Cargo.lock (instant single awk pass, ~2 ms).
  if [ "${#lockfiles[@]}" -gt 0 ]; then
    local hit
    hit=$(awk -v re="$native_regex" '
      /^name[ \t]*=[ \t]*"/ {
        v = $0
        sub(/^[^"]*"/, "", v)
        sub(/".*$/, "", v)
        if (v ~ re) {
          print v "\t" FILENAME
          exit 0
        }
      }
    ' "${lockfiles[@]}")
    if [ -n "$hit" ]; then
      local crate file
      crate=$(printf '%s' "$hit" | cut -f1)
      file=$(printf '%s' "$hit" | cut -f2)
      need_clang="true"
      clang_reason="auto: detected native/C dep '$crate' in $file"
      return 0
    fi
  else
    # Pass A2 (no Cargo.lock): inspect workspace/member Cargo.toml dependency keys.
    local tomls=()
    if [ -f "$manifest_path" ]; then
      tomls+=("$manifest_path")
    fi
    local scan_root="."
    [ "$ws_dir" != "." ] && [ -d "$ws_dir" ] && scan_root="$ws_dir"
    while IFS= read -r f; do
      [ -n "$f" ] && [ "$f" != "$manifest_path" ] && tomls+=("$f")
    done < <(find "$scan_root" -maxdepth 3 -name Cargo.toml ! -path '*/target/*' ! -path '*/.git/*' ! -path '*/vendor/*' 2>/dev/null || true)
    if [ "${#tomls[@]}" -gt 0 ]; then
      local hit
      hit=$(awk -v re="$native_regex" '
        FNR == 1 { in_deps = 0 }
        /^[ \t]*\[/ {
          in_deps = ($0 ~ /dependencies\]/ || $0 ~ /workspace\.dependencies\]/)
          next
        }
        in_deps && /^[ \t]*[A-Za-z0-9_-]+[ \t]*[=.]/ {
          k = $0
          sub(/^[ \t]+/, "", k)
          sub(/[ \t]*[=.].*$/, "", k)
          if (k ~ re) {
            print k "\t" FILENAME
            exit 0
          }
        }
      ' "${tomls[@]}")
      if [ -n "$hit" ]; then
        local crate file
        crate=$(printf '%s' "$hit" | cut -f1)
        file=$(printf '%s' "$hit" | cut -f2)
        need_clang="true"
        clang_reason="auto: detected native/C dep '$crate' in $file"
        return 0
      fi
    fi
  fi

  # Pass B: inspect repository build.rs files for C/C++/cmake/bindgen invocations.
  local build_scripts=()
  local scan_root="."
  [ "$ws_dir" != "." ] && [ -d "$ws_dir" ] && scan_root="$ws_dir"
  if git rev-parse --is-inside-work-tree >/dev/null 2>&1; then
    while IFS= read -r bs; do
      [ -n "$bs" ] && [ -f "$bs" ] || continue
      case "$bs" in
        vendor/*|*/vendor/*|tests/fixtures/*|*/tests/fixtures/*) continue ;;
      esac
      build_scripts+=("$bs")
    done < <(git ls-files -- "$scan_root/build.rs" "$scan_root/*/build.rs" "$scan_root/*/*/build.rs" "$scan_root/*/*/*/build.rs" 2>/dev/null || true)
  else
    while IFS= read -r bs; do
      [ -n "$bs" ] && [ -f "$bs" ] && build_scripts+=("$bs")
    done < <(find "$scan_root" -maxdepth 4 -name build.rs ! -path '*/target/*' ! -path '*/.git/*' ! -path '*/vendor/*' 2>/dev/null || true)
  fi

  if [ "${#build_scripts[@]}" -gt 0 ]; then
    local hit
    hit=$(awk '
      {
        line = $0
        sub(/\/\/.*/, "", line)
        if (line ~ /(cc::Build|cmake::Config|cmake::build|bindgen::Builder|cxx_build::|pkg_config::|nasm_rs::|autotools::|Command::new\("(cc|clang|clang\+\+|gcc|g\+\+|make|cmake)"\))/) {
          print FILENAME
          exit 0
        }
      }
    ' "${build_scripts[@]}")
    if [ -n "$hit" ]; then
      need_clang="true"
      clang_reason="auto: detected native C/C++ build script in $hit"
      return 0
    fi
  fi

  need_clang="false"
  clang_reason="auto: pure Rust (no C/native build scripts detected)"
}

case "$raw_need_clang" in
  true)
    need_clang="true"
    clang_reason="explicit true"
    ;;
  false)
    need_clang="false"
    clang_reason="explicit false"
    ;;
  auto)
    detect_clang_auto
    ;;
  *)
    die "invalid need-clang='$raw_need_clang' (expected auto, true, or false)"
    ;;
esac

# 4. Resolve pins/clang.json hash (caller repo if present, else action repo).
clang_json=""
if [ -f pins/clang.json ]; then
  clang_json="pins/clang.json"
elif [ -f "$action_repo/pins/clang.json" ]; then
  clang_json="$action_repo/pins/clang.json"
fi
clang_hash="none"
if [ -n "$clang_json" ]; then
  clang_hash=$(sha256_file "$clang_json")
  clang_hash="${clang_hash:0:16}"
fi

# 5. Build deterministic cache keys (commas/spaces sanitized for actions/cache).
safe_ref="${ref//,/-}"
safe_ref="${safe_ref// /-}"
scope_suffix=""
if [ -n "$cache_scope" ]; then
  safe_scope="${cache_scope//,/-}"
  safe_scope="${safe_scope// /-}"
  scope_suffix="-${safe_scope}"
fi

ver_tag="${version}-${pinned_short}"
tools_key="blaze-tools-v2-${os}-${arch}-${ver_tag}"
warm_key="blaze-warm-stdlib-v1-${os}-${arch}-${ver_tag}"
clang_key="blaze-clang-${os}-${arch}-${clang_hash}"
store_prefix="blaze-store-v2-${os}-${arch}-${ver_tag}"
store_key="${store_prefix}-${safe_ref}-${sha}${scope_suffix}"

printf 'version=%s\n' "$version"
printf 'pinned-full=%s\n' "$pinned_full"
printf 'pinned-short=%s\n' "$pinned_short"
printf 'tools-key=%s\n' "$tools_key"
printf 'warm-key=%s\n' "$warm_key"
printf 'need-clang=%s\n' "$need_clang"
printf 'clang-reason=%s\n' "$clang_reason"
printf 'clang-key=%s\n' "$clang_key"
printf 'store-key=%s\n' "$store_key"
printf 'store-branch-prefix=%s-%s-\n' "$store_prefix" "$safe_ref"
printf 'store-main-prefix=%s-main-\n' "$store_prefix"
printf 'store-any-prefix=%s-\n' "$store_prefix"
