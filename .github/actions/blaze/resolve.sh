#!/usr/bin/env bash
# resolve.sh: resolves INPUT_VERSION or BLAZE_VERSION, otherwise R2 canary with
# .github/blaze-cli-version as its floor and fallback, or stable when no floor exists.
# With --version-only, prints the exact version and skips clang detection and cache keys.
# Otherwise it auto-detects whether the repo needs the 1.8 GB pinned clang-23 shelf (<30 ms pure bash/awk),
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

is_valid_version() {
  [[ "$1" =~ ^[0-9]+(\.[0-9]+)+$ ]]
}

version_gt() {
  awk -v lhs="$1" -v rhs="$2" 'BEGIN {
    nl = split(lhs, left, /[.]/)
    nr = split(rhs, right, /[.]/)
    for (i = 1; i <= nl || i <= nr; i++) {
      if (left[i] + 0 > right[i] + 0) exit 0
      if (left[i] + 0 < right[i] + 0) exit 1
    }
    exit 1
  }'
}

raw_version="${INPUT_VERSION:-${BLAZE_VERSION:-}}"
releases_url="${BLAZE_RELEASES:-https://blaze-releases.ix.dev}"
releases_url="${releases_url%/}"

# 1. Resolve the exact blaze release version. Exact pins require no network.
floor_version=""
if [ -f .github/blaze-cli-version ]; then
  floor_version=$(tr -d '[:space:]' < .github/blaze-cli-version)
  floor_version="${floor_version#v}"
  is_valid_version "$floor_version" || die "invalid version '$floor_version' in .github/blaze-cli-version"
fi

version=""
channel=""
case "$raw_version" in
  "")
    if [ -n "$floor_version" ]; then
      channel="canary"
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
  fetch_ok=false
  if fetched=$(curl --proto '=https' --tlsv1.2 -fsSL --connect-timeout 5 --retry 2 --max-time 15 "$channel_url" | tr -d '[:space:]'); then
    fetch_ok=true
  fi
  fetched="${fetched#v}"
  if [ "$fetch_ok" = true ] && is_valid_version "$fetched"; then
    if [ "$channel" = canary ] && [ -n "$floor_version" ] && version_gt "$floor_version" "$fetched"; then
      echo "::notice::blaze/resolve.sh: canary $fetched is below the floor $floor_version. Using the floor." >&2
      version="$floor_version"
    else
      version="$fetched"
    fi
  elif [ "$channel" = canary ] && [ -n "$floor_version" ]; then
    echo "::warning::blaze/resolve.sh: could not resolve a valid canary version from $channel_url. Using floor $floor_version." >&2
    version="$floor_version"
  else
    die "could not resolve a valid blaze version for channel '$channel' from $channel_url"
  fi
fi

is_valid_version "$version" || die "invalid blaze version '$version'"
if [ "${1:-}" = --version-only ]; then
  printf '%s\n' "$version"
  exit 0
fi

here=$(cd "$(dirname "$0")" && pwd -P)
action_repo="${ACTION_REPO:-$(cd "$here/../../.." && pwd -P)}"
os="${RUNNER_OS:-$(uname -s)}"
arch="${RUNNER_ARCH:-$(uname -m)}"
ref="${GITHUB_REF_NAME:-local}"
sha="${GITHUB_SHA:-local}"
manifest_path="${INPUT_MANIFEST_PATH:-Cargo.toml}"
manifest_path="${manifest_path#./}"
cache_scope="${INPUT_CACHE_SCOPE:-}"
raw_need_clang="${INPUT_NEED_CLANG:-auto}"
affected_packages="${INPUT_AFFECTED_PACKAGES:-}"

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

  local native_regex='^(cc|clang|cmake|bindgen|bindgen-cli|pkg-config|vcpkg|autotools|meson|nasm-rs|cxx-build|autocxx-bindgen|ring|aws-lc-sys|aws-lc-fips-sys|boring-sys|openssl-sys|mbedtls-sys-auto|libsodium-sys|libsqlite3-sys|rusqlite|zstd-sys|bzip2-sys|curl-sys|lz4-sys|libz-sys|libz-ng-sys|librocksdb-sys|rocksdb|libssh2-sys|libgit2-sys|pq-sys|mysqlclient-sys|tikv-jemalloc-sys|jemalloc-sys|libmimalloc-sys|mimalloc|snappy-sys|onig_sys|sass-sys|skia-safe|freetype-sys|expat-sys|fontconfig-sys|clang-sys|llvm-sys|tree-sitter|luajit-src|mlua-sys|libduckdb-sys|duckdb|rdkafka-sys|secp256k1-sys|blst|esaxx-rs|sentencepiece-sys|ort-sys|llama-cpp-sys-2|whisper-rs-sys|shaderc-sys|glslang-sys|spirv-cross|sdl2-sys|glfw-sys|alsa-sys|wayland-sys|x11-dl|v8|deno_core|gmp-mpfr-sys|openblas-src|blas-src|lapack-src|hdf5-sys|geos-sys|proj-sys|gdal-sys|ffmpeg-sys-next|gstreamer-sys|opencv|tesseract-sys|leptonica-sys)$'

  # Pass A0 (scoped PR optimization): when affected workspace packages are known and Cargo.lock
  # exists, compute the exact forward transitive dependency closure of ONLY those affected crates
  # in one ~5 ms awk BFS pass, plus inspect build.rs files of reached workspace crates only.
  # Pure-Rust affected crates skip the 1.8 GB clang shelf completely (0 ms)!
  if [ -n "$affected_packages" ] && [ "${#lockfiles[@]}" -gt 0 ]; then
    local primary_lock="${lockfiles[0]}"
    local scoped_out
    scoped_out=$(awk -v re="$native_regex" -v seeds="$affected_packages" '
      /^\[\[package\]\]/ {
        cur = ""
        in_deps = 0
        next
      }
      /^name[ \t]*=[ \t]*"/ {
        v = $0
        sub(/^[^"]*"/, "", v)
        sub(/".*$/, "", v)
        cur = v
        known[cur] = 1
        next
      }
      /^dependencies[ \t]*=[ \t]*\[/ {
        in_deps = 1
        if ($0 ~ /\]/) in_deps = 0
        next
      }
      in_deps && /^\]/ {
        in_deps = 0
        next
      }
      in_deps && cur != "" {
        d = $0
        if (match(d, /"[^"]+"/)) {
          dep = substr(d, RSTART + 1, RLENGTH - 2)
          sub(/[ \t].*$/, "", dep)
          if (dep != "") {
            edge_key = cur SUBSEP dep
            if (!(edge_key in seen_edge)) {
              seen_edge[edge_key] = 1
              deg[cur]++
              adj[cur, deg[cur]] = dep
            }
          }
        }
      }
      END {
        n_seeds = split(seeds, sarr, /[ \t\r\n]+/)
        q_head = 1
        q_tail = 0
        for (i = 1; i <= n_seeds; i++) {
          s = sarr[i]
          if (s == "") continue
          if (!(s in known)) {
            print "UNKNOWN\t" s
            exit 0
          }
          if (!(s in visited)) {
            visited[s] = 1
            queue[++q_tail] = s
          }
        }
        if (q_tail == 0) {
          print "UNKNOWN\tempty"
          exit 0
        }
        while (q_head <= q_tail) {
          u = queue[q_head++]
          if (u ~ re) {
            print "HIT\t" u
            exit 0
          }
          d_cnt = deg[u] + 0
          for (k = 1; k <= d_cnt; k++) {
            v = adj[u, k]
            if (!(v in visited)) {
              visited[v] = 1
              queue[++q_tail] = v
            }
          }
        }
        printf "PURE"
        for (p in visited) {
          printf "\t%s", p
        }
        printf "\n"
      }
    ' "$primary_lock")

    case "$scoped_out" in
      HIT$'\t'*)
        local hit_crate="${scoped_out#HIT$'\t'}"
        need_clang="true"
        clang_reason="auto(scoped): affected closure depends on native/C dep '${hit_crate}' in ${primary_lock}"
        return 0
        ;;
      PURE*)
        # Also inspect build.rs files belonging ONLY to workspace crates inside the reached closure.
        local reached_set=" ${scoped_out#PURE} "
        reached_set="${reached_set//$'\t'/ }"
        local scan_root="."
        [ "$ws_dir" != "." ] && [ -d "$ws_dir" ] && scan_root="$ws_dir"
        local scoped_build_scripts=()
        local bs bs_dir pkg_name
        local all_bs=()
        if git rev-parse --is-inside-work-tree >/dev/null 2>&1; then
          while IFS= read -r bs; do
            [ -n "$bs" ] && [ -f "$bs" ] || continue
            case "$bs" in
              vendor/*|*/vendor/*|tests/fixtures/*|*/tests/fixtures/*) continue ;;
            esac
            all_bs+=("$bs")
          done < <(git ls-files -- "$scan_root/build.rs" "$scan_root/*/build.rs" "$scan_root/*/*/build.rs" "$scan_root/*/*/*/build.rs" 2>/dev/null || true)
        else
          while IFS= read -r bs; do
            [ -n "$bs" ] && [ -f "$bs" ] && all_bs+=("$bs")
          done < <(find "$scan_root" -maxdepth 4 -name build.rs ! -path '*/target/*' ! -path '*/.git/*' ! -path '*/vendor/*' 2>/dev/null || true)
        fi
        for bs in ${all_bs[@]+"${all_bs[@]}"}; do
          bs_dir=$(dirname "$bs")
          if [ -f "$bs_dir/Cargo.toml" ]; then
            pkg_name=$(awk '
              /^\[/ { in_pkg = ($0 == "[package]"); next }
              in_pkg && /^name[ \t]*=/ {
                v = $0
                sub(/^[^"]*"/, "", v)
                sub(/".*$/, "", v)
                print v
                exit
              }
            ' "$bs_dir/Cargo.toml")
            case "$reached_set" in
              *" $pkg_name "*) scoped_build_scripts+=("$bs") ;;
            esac
          fi
        done
        if [ "${#scoped_build_scripts[@]}" -gt 0 ]; then
          local bs_hit
          bs_hit=$(awk '
            {
              line = $0
              sub(/\/\/.*/, "", line)
              if (line ~ /(cc::Build|cmake::Config|cmake::build|bindgen::Builder|cxx_build::|pkg_config::|nasm_rs::|autotools::|Command::new\("(cc|clang|clang\+\+|gcc|g\+\+|make|cmake)"\))/) {
                print FILENAME
                exit 0
              }
            }
          ' "${scoped_build_scripts[@]}")
          if [ -n "$bs_hit" ]; then
            need_clang="true"
            clang_reason="auto(scoped): affected crate has native C/C++ build script in $bs_hit"
            return 0
          fi
        fi
        local pkg_count
        pkg_count=$(printf '%s\n' $affected_packages | wc -l | tr -d ' ')
        need_clang="false"
        clang_reason="auto(scoped): ${pkg_count} affected crate(s) are pure Rust (skipping 1.8 GB clang shelf)"
        return 0
        ;;
      *)
        # Unknown package in Cargo.lock: fall through safely to full-workspace scan below.
        ;;
    esac
  fi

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
clang_key="blaze-clang-v2-${os}-${arch}-${clang_hash}"
store_prefix="blaze-store-v2-${os}-${arch}-${ver_tag}"
store_key="${store_prefix}-${safe_ref}-${sha}${scope_suffix}"

for field in "$clang_reason" "$store_key" "$tools_key" "$warm_key" "$clang_key" "$pinned_full"; do
  [[ "$field" != *$'\n'* && "$field" != *$'\r'* ]] || die "multiline action output"
done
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
