#!/usr/bin/env bash
# affected-crates.sh: computes the exact transitive reverse-dependency closure of
# changed files across any Cargo workspace or single-crate Rust repository
# (and Blaze's own `Cargo.toml` + `apps/Cargo.toml` workspaces).
#
# Zero Python, zero compilation — pure POSIX bash + awk (<100 ms).
#
# Usage:
#   .github/scripts/affected-crates.sh [options]
#
# Options:
#   --manifest-path <path>   Workspace or package Cargo.toml (default: Cargo.toml)
#   --base <ref>             Diff against <ref> (uses `git merge-base <ref> HEAD` when
#                            available, or `<ref>` directly with --direct)
#   --direct                 Compare directly against --base without merge-base
#   --files-stdin            Read repo-relative changed file paths from stdin (one per line)
#   --threshold-pct <N>      Promote to full workspace when >N% of members are affected (default: 25)
#   --force-full <reason>    Force full workspace mode with the given reason
#   --format <fmt>           Output format: summary (default), github-output, or json
set -euo pipefail

export LC_ALL=C

die() {
  echo "affected-crates.sh: $*" >&2
  exit 1
}

manifest_path="Cargo.toml"
base=""
direct=false
files_stdin=false
threshold_pct=25
force_full=""
format="summary"

while [ $# -gt 0 ]; do
  case "$1" in
    --manifest-path)
      [ $# -ge 2 ] || die "--manifest-path requires a path to Cargo.toml"
      manifest_path=$2
      shift 2
      ;;
    --base)
      [ $# -ge 2 ] || die "--base requires a git ref"
      base=$2
      shift 2
      ;;
    --direct)
      direct=true
      shift
      ;;
    --files-stdin)
      files_stdin=true
      shift
      ;;
    --threshold-pct)
      [ $# -ge 2 ] || die "--threshold-pct requires an integer"
      threshold_pct=$2
      shift 2
      ;;
    --force-full)
      [ $# -ge 2 ] || die "--force-full requires a reason"
      force_full=$2
      shift 2
      ;;
    --format)
      [ $# -ge 2 ] || die "--format requires summary, github-output, or json"
      format=$2
      shift 2
      ;;
    *)
      die "unknown option: $1"
      ;;
  esac
done

case "$format" in
  summary|github-output|json) ;;
  *) die "unknown --format '$format' (expected summary, github-output, or json)" ;;
esac

manifest_path="${manifest_path#./}"
[ -f "$manifest_path" ] || die "manifest not found: $manifest_path (run from repository root)"

ws_root_dir=$(dirname "$manifest_path")
ws_root_dir="${ws_root_dir#./}"

changed_files=""
if [ -n "$force_full" ]; then
  changed_files=""
elif [ "$files_stdin" = true ]; then
  changed_files=$(sed 's|^\./||' | sed '/^[[:space:]]*$/d' | sort -u)
else
  [ -n "$base" ] || die "provide --base <ref>, --files-stdin, or --force-full <reason>"
  if [ "$direct" = true ]; then
    diff_base=$(git rev-parse --verify "${base}^{commit}") || die "invalid --base '$base'"
  else
    diff_base=$(git merge-base "$base" HEAD 2>/dev/null) || die "cannot find merge-base between '$base' and HEAD (pass --direct for shallow checkouts)"
  fi
  changed_files=$(git diff --name-only "$diff_base" HEAD | sed 's|^\./||' | sed '/^[[:space:]]*$/d' | sort -u)
fi

# Returns 0 if a file inside a root-package directory (e.g. `.` or `ws_dir`) is a pure
# documentation/repository-metadata file that cannot affect Rust compilation/tests
# (checked against `include_str!`/`include_bytes!` for `.md` files).
is_root_non_code_file() {
  local rel=$1
  local pkg_dir=$2
  local base_name
  base_name=$(basename "$rel")
  case "$rel" in
    docs/*|doc/*|.github/ISSUE_TEMPLATE/*|.github/PULL_REQUEST_TEMPLATE*|.github/FUNDING.yml|.github/CODEOWNERS|.github/dependabot.yml|.github/SECURITY.md|.github/CONTRIBUTING.md|.vscode/*|.idea/*)
      return 0
      ;;
    LICENSE|LICENSE-*|LICENSE.*|COPYING|COPYING.*|NOTICE|AUTHORS|CHANGELOG|CHANGELOG.*|CONTRIBUTING|CONTRIBUTING.*|CODE_OF_CONDUCT|CODE_OF_CONDUCT.*|SECURITY|SECURITY.*|.gitignore|.gitattributes|.editorconfig|.prettierrc*|.markdownlint*|.yamllint*|cliff.toml|typos.toml)
      return 0
      ;;
    *.md|*.markdown|*.rst|*.adoc)
      # Keep `.md` files if any Rust source in the root package embeds them via `include_str!` / `include_bytes!`.
      local src_root
      if [ "$pkg_dir" = "." ]; then
        src_root="src"
      else
        src_root="$pkg_dir/src"
      fi
      if [ -d "$src_root" ] && grep -rqF "$base_name" "$src_root" 2>/dev/null; then
        return 1
      fi
      return 0
      ;;
  esac
  return 1
}

# Analyze a single Cargo manifest (`ws_manifest`, workspace, hybrid root+workspace, or single-crate)
# against the changed file list in `$2`. Prints tab-separated key/value rows:
#   TOTAL\t<count>
#   DIRECT\t<space-separated>
#   AFFECTED\t<space-separated>
#   COUNT\t<count>
analyze_workspace() {
  local ws_manifest=$1
  local changed_file_path=$2
  local ws_dir
  ws_dir=$(dirname "$ws_manifest")
  ws_dir="${ws_dir#./}"

  # Extract [package] presence, [workspace] members/excludes, and [workspace.dependencies] path map.
  local ws_meta
  ws_meta=$(awk -v ws_dir="$ws_dir" '
    function normpath(p,   n, a, out, top, i, seg, res) {
      n = split(p, a, "/")
      top = 0
      for (i = 1; i <= n; i++) {
        seg = a[i]
        if (seg == "" || seg == ".") continue
        if (seg == "..") {
          if (top > 0 && out[top] != "..") top--
          else out[++top] = ".."
        } else {
          out[++top] = seg
        }
      }
      res = ""
      for (i = 1; i <= top; i++) res = (i == 1 ? out[i] : res "/" out[i])
      return (res == "" ? "." : res)
    }
    function join_ws(rel) {
      if (ws_dir == "." || ws_dir == "") return normpath(rel)
      return normpath(ws_dir "/" rel)
    }
    function strip_comment(line,   i, c, in_sq, in_dq) {
      in_sq = 0; in_dq = 0
      for (i = 1; i <= length(line); i++) {
        c = substr(line, i, 1)
        if (c == "\"" && !in_sq) in_dq = !in_dq
        else if (c == "'"'"'" && !in_dq) in_sq = !in_sq
        else if (c == "#" && !in_sq && !in_dq) return substr(line, 1, i - 1)
      }
      return line
    }
    function emit_quoted(str, tag,   s, m) {
      s = str
      while (match(s, /"[^"]+"/)) {
        m = substr(s, RSTART + 1, RLENGTH - 2)
        print tag "\t" m
        s = substr(s, RSTART + RLENGTH)
      }
    }
    {
      raw = strip_comment($0)
      gsub(/^[ \t]+|[ \t]+$/, "", raw)
      if (raw == "") next
      if (raw ~ /^\[/) {
        section = raw
        in_members = 0
        in_exclude = 0
        if (section == "[package]") has_package = 1
        if (section == "[workspace]") has_workspace = 1
        next
      }
      if (section == "[workspace]") {
        if (raw ~ /^members[ \t]*=/) {
          in_members = 1
          emit_quoted(raw, "MEMBER")
          if (raw ~ /\]/) in_members = 0
          next
        }
        if (in_members) {
          emit_quoted(raw, "MEMBER")
          if (raw ~ /\]/) in_members = 0
          next
        }
        if (raw ~ /^exclude[ \t]*=/) {
          in_exclude = 1
          emit_quoted(raw, "EXCLUDE")
          if (raw ~ /\]/) in_exclude = 0
          next
        }
        if (in_exclude) {
          emit_quoted(raw, "EXCLUDE")
          if (raw ~ /\]/) in_exclude = 0
          next
        }
      }
      if (section == "[workspace.dependencies]") {
        if (match(raw, /^[A-Za-z0-9_-]+[ \t]*=/)) {
          key = substr(raw, 1, RLENGTH - 1)
          gsub(/[ \t]+$/, "", key)
          if (match(raw, /path[ \t]*=[ \t]*"[^"]+"/)) {
            p = substr(raw, RSTART, RLENGTH)
            sub(/^path[ \t]*=[ \t]*"/, "", p)
            sub(/"$/, "", p)
            print "WSDEP\t" key "\t" join_ws(p)
          }
        }
      }
    }
    END {
      printf "HAS_PACKAGE\t%d\n", has_package + 0
      printf "HAS_WORKSPACE\t%d\n", has_workspace + 0
    }
  ' "$ws_manifest")

  local has_package has_workspace
  has_package=$(printf '%s\n' "$ws_meta" | awk -F'\t' '$1 == "HAS_PACKAGE" { print $2 }')
  has_workspace=$(printf '%s\n' "$ws_meta" | awk -F'\t' '$1 == "HAS_WORKSPACE" { print $2 }')

  # Collect excludes (normalized repo-relative paths, with glob expansion).
  local excl_file wsdep_file manifests_file filtered_changed_file
  excl_file=$(mktemp)
  wsdep_file=$(mktemp)
  manifests_file=$(mktemp)
  filtered_changed_file=$(mktemp)

  local excl_globs=()
  while IFS= read -r g; do
    [ -n "$g" ] && excl_globs+=("$g")
  done < <(printf '%s\n' "$ws_meta" | awk -F'\t' '$1 == "EXCLUDE" { print $2 }')

  local expanded_excludes=()
  shopt -s nullglob
  for pat in "${excl_globs[@]}"; do
    local full_pat
    if [ "$ws_dir" = "." ]; then
      full_pat="$pat"
    else
      full_pat="$ws_dir/$pat"
    fi
    # shellcheck disable=SC2206
    local matches=( $full_pat )
    if [ "${#matches[@]}" -gt 0 ]; then
      for d in "${matches[@]}"; do
        expanded_excludes+=("$d")
      done
    else
      expanded_excludes+=("$full_pat")
    fi
  done
  shopt -u nullglob

  if [ "${#expanded_excludes[@]}" -gt 0 ]; then
    printf '%s\n' "${expanded_excludes[@]}" | awk '
      function normpath(p,   n, a, out, top, i, seg, res) {
        n = split(p, a, "/")
        top = 0
        for (i = 1; i <= n; i++) {
          seg = a[i]
          if (seg == "" || seg == ".") continue
          if (seg == "..") {
            if (top > 0 && out[top] != "..") top--
            else out[++top] = ".."
          } else out[++top] = seg
        }
        res = ""
        for (i = 1; i <= top; i++) res = (i == 1 ? out[i] : res "/" out[i])
        return (res == "" ? "." : res)
      }
      { print normpath($0) }
    ' | sort -u > "$excl_file"
  fi

  printf '%s\n' "$ws_meta" | awk -F'\t' '$1 == "WSDEP" { print $2 "\t" $3 }' > "$wsdep_file"

  # Expand member globs relative to ws_dir.
  local member_globs=()
  while IFS= read -r g; do
    [ -n "$g" ] && member_globs+=("$g")
  done < <(printf '%s\n' "$ws_meta" | awk -F'\t' '$1 == "MEMBER" { print $2 }')

  local expanded_dirs=()
  # Cargo always includes the root manifest itself when it defines `[package]`
  # (covers both single-crate repos and hybrid `[package]` + `[workspace]` repos).
  if [ "$has_package" = "1" ]; then
    expanded_dirs+=("$ws_dir")
  fi

  shopt -s nullglob
  for pat in "${member_globs[@]}"; do
    local full_pat
    if [ "$ws_dir" = "." ]; then
      full_pat="$pat"
    else
      full_pat="$ws_dir/$pat"
    fi
    # shellcheck disable=SC2206
    local matches=( $full_pat )
    for d in "${matches[@]}"; do
      [ -f "$d/Cargo.toml" ] || continue
      expanded_dirs+=("$d")
    done
  done
  shopt -u nullglob

  if [ "${#expanded_dirs[@]}" -gt 0 ]; then
    local norm_dirs
    norm_dirs=$(printf '%s\n' "${expanded_dirs[@]}" | awk '
      function normpath(p,   n, a, out, top, i, seg, res) {
        n = split(p, a, "/")
        top = 0
        for (i = 1; i <= n; i++) {
          seg = a[i]
          if (seg == "" || seg == ".") continue
          if (seg == "..") {
            if (top > 0 && out[top] != "..") top--
            else out[++top] = ".."
          } else out[++top] = seg
        }
        res = ""
        for (i = 1; i <= top; i++) res = (i == 1 ? out[i] : res "/" out[i])
        return (res == "" ? "." : res)
      }
      { print normpath($0) }
    ' | sort -u)
    if [ -s "$excl_file" ]; then
      norm_dirs=$(printf '%s\n' "$norm_dirs" | grep -Fxv -f "$excl_file" || true)
    fi
    printf '%s\n' "$norm_dirs" | awk '
      $0 == "" { next }
      $0 == "." { print "Cargo.toml"; next }
      { print $0 "/Cargo.toml" }
    ' > "$manifests_file"
  fi

  local manifest_list=()
  while IFS= read -r m; do
    [ -n "$m" ] && [ -f "$m" ] && manifest_list+=("$m")
  done < "$manifests_file"

  if [ "${#manifest_list[@]}" -eq 0 ]; then
    rm -f "$excl_file" "$wsdep_file" "$manifests_file" "$filtered_changed_file"
    printf 'TOTAL\t0\nDIRECT\t\nAFFECTED\t\nCOUNT\t0\n'
    return
  fi

  # When the workspace root itself is a `[package]` (single-crate or hybrid repo), filter out
  # pure root-level documentation/metadata files so docs-only PRs skip CI cleanly.
  if [ "$has_package" = "1" ]; then
    while IFS= read -r f; do
      [ -n "$f" ] || continue
      local rel="$f"
      if [ "$ws_dir" != "." ]; then
        case "$f" in
          "$ws_dir"/*) rel="${f#"$ws_dir"/}" ;;
          *)
            printf '%s\n' "$f"
            continue
            ;;
        esac
      fi
      if ! is_root_non_code_file "$rel" "$ws_dir"; then
        printf '%s\n' "$f"
      fi
    done < "$changed_file_path" > "$filtered_changed_file"
  else
    cp "$changed_file_path" "$filtered_changed_file"
  fi

  # Single awk pass parses every member manifest, resolves path & workspace=true deps,
  # maps changed files to deepest owning member (or path dependency) directory, and
  # runs BFS over the reverse-dependency graph.
  awk -v wsdep_path="$wsdep_file" -v changed_path="$filtered_changed_file" '
    function normpath(p,   n, a, out, top, i, seg, res) {
      n = split(p, a, "/")
      top = 0
      for (i = 1; i <= n; i++) {
        seg = a[i]
        if (seg == "" || seg == ".") continue
        if (seg == "..") {
          if (top > 0 && out[top] != "..") top--
          else out[++top] = ".."
        } else out[++top] = seg
      }
      res = ""
      for (i = 1; i <= top; i++) res = (i == 1 ? out[i] : res "/" out[i])
      return (res == "" ? "." : res)
    }
    function strip_comment(line,   i, c, in_sq, in_dq) {
      in_sq = 0; in_dq = 0
      for (i = 1; i <= length(line); i++) {
        c = substr(line, i, 1)
        if (c == "\"" && !in_sq) in_dq = !in_dq
        else if (c == "'"'"'" && !in_dq) in_sq = !in_sq
        else if (c == "#" && !in_sq && !in_dq) return substr(line, 1, i - 1)
      }
      return line
    }
    function record_dep(from_dir, dep_dir,   edge_key) {
      if (dep_dir == "" || dep_dir == from_dir) return
      edge_key = dep_dir SUBSEP from_dir
      if (edge_seen[edge_key]++) return
      rev_count[dep_dir]++
      rev_adj[dep_dir, rev_count[dep_dir]] = from_dir
      if (!(dep_dir in match_dir_seen)) {
        match_dir_seen[dep_dir] = 1
        match_dirs[++n_match_dirs] = dep_dir
      }
    }
    BEGIN {
      FS = "\t"
      while ((getline line < wsdep_path) > 0) {
        split(line, parts, "\t")
        wsdep[parts[1]] = parts[2]
      }
      close(wsdep_path)
      n_changed_files = 0
      while ((getline line < changed_path) > 0) {
        if (line != "") changed_files[++n_changed_files] = line
      }
      close(changed_path)
    }
    FNR == 1 {
      cur_dir = FILENAME
      if (cur_dir == "Cargo.toml") {
        cur_dir = "."
      } else {
        sub(/\/Cargo\.toml$/, "", cur_dir)
      }
      cur_dir = normpath(cur_dir)
      section = ""
      sub_dep_key = ""
      in_deps = 0
    }
    {
      raw = strip_comment($0)
      gsub(/^[ \t]+|[ \t]+$/, "", raw)
      if (raw == "") next
      if (raw ~ /^\[/) {
        section = raw
        in_deps = 0
        sub_dep_key = ""
        if (section == "[dependencies]" || section == "[dev-dependencies]" || section == "[build-dependencies]" ||
            section ~ /^\[target\..*\.(dependencies|dev-dependencies|build-dependencies)\]$/) {
          in_deps = 1
        } else if (section ~ /^\[(dependencies|dev-dependencies|build-dependencies)\.[A-Za-z0-9_-]+\]$/ ||
                   section ~ /^\[target\..*\.(dependencies|dev-dependencies|build-dependencies)\.[A-Za-z0-9_-]+\]$/) {
          sub_dep_key = section
          sub(/^.*\./, "", sub_dep_key)
          sub(/\]$/, "", sub_dep_key)
        }
        next
      }
      if (section == "[package]" && raw ~ /^name[ \t]*=/) {
        if (!(cur_dir in dir_to_pkg)) {
          val = raw
          sub(/^[^"]*"/, "", val)
          sub(/".*$/, "", val)
          dir_to_pkg[cur_dir] = val
          pkg_to_dir[val] = cur_dir
          dirs[++n_dirs] = cur_dir
          if (!(cur_dir in match_dir_seen)) {
            match_dir_seen[cur_dir] = 1
            match_dirs[++n_match_dirs] = cur_dir
          }
        }
        next
      }
      if (in_deps) {
        # Form 1: key.workspace = true
        if (match(raw, /^[A-Za-z0-9_-]+\.workspace[ \t]*=[ \t]*true([ \t]|$)/)) {
          k = substr(raw, 1, index(raw, ".") - 1)
          if (k in wsdep) record_dep(cur_dir, wsdep[k])
          next
        }
        # Form 2: key = { ... }
        if (match(raw, /^[A-Za-z0-9_-]+[ \t]*=/)) {
          k = substr(raw, 1, RLENGTH - 1)
          gsub(/[ \t]+$/, "", k)
          if (raw ~ /workspace[ \t]*=[ \t]*true/) {
            if (k in wsdep) record_dep(cur_dir, wsdep[k])
          } else if (match(raw, /path[ \t]*=[ \t]*"[^"]+"/)) {
            p = substr(raw, RSTART, RLENGTH)
            sub(/^path[ \t]*=[ \t]*"/, "", p)
            sub(/"$/, "", p)
            record_dep(cur_dir, normpath(cur_dir "/" p))
          }
        }
        next
      }
      if (sub_dep_key != "") {
        if (raw ~ /^workspace[ \t]*=[ \t]*true([ \t]|$)/) {
          if (sub_dep_key in wsdep) record_dep(cur_dir, wsdep[sub_dep_key])
        } else if (match(raw, /^path[ \t]*=[ \t]*"[^"]+"/)) {
          p = substr(raw, RSTART, RLENGTH)
          sub(/^path[ \t]*=[ \t]*"/, "", p)
          sub(/"$/, "", p)
          record_dep(cur_dir, normpath(cur_dir "/" p))
        }
      }
    }
    END {
      # Map each changed file to deepest owning member (or path-dependency) directory.
      for (f = 1; f <= n_changed_files; f++) {
        file = changed_files[f]
        best_dir = ""
        best_len = -1
        for (i = 1; i <= n_match_dirs; i++) {
          d = match_dirs[i]
          matched = 0
          d_len = length(d)
          if (d == ".") {
            # Root package catches any repo file not claimed by a deeper member directory.
            matched = 1
            d_len = 0
          } else if (file == d || index(file, d "/") == 1) {
            matched = 1
          }
          if (matched && d_len > best_len) {
            best_dir = d
            best_len = d_len
          }
        }
        if (best_dir != "" && !(best_dir in direct_seen)) {
          direct_seen[best_dir] = 1
          if (best_dir in dir_to_pkg) {
            direct_dir[best_dir] = 1
          }
          queue[++q_tail] = best_dir
          visited[best_dir] = 1
        }
      }

      # BFS reverse-dependency closure (output restricted to members of this workspace).
      q_head = 1
      while (q_head <= q_tail) {
        u = queue[q_head++]
        cnt = rev_count[u] + 0
        for (k = 1; k <= cnt; k++) {
          v = rev_adj[u, k]
          if ((v in dir_to_pkg) && !(v in visited)) {
            visited[v] = 1
            queue[++q_tail] = v
          }
        }
      }

      # Collect sorted package names via insertion sort.
      n_direct = 0
      for (d in direct_dir) {
        direct_pkgs[++n_direct] = dir_to_pkg[d]
      }
      for (i = 2; i <= n_direct; i++) {
        x = direct_pkgs[i]; j = i - 1
        while (j >= 1 && direct_pkgs[j] > x) { direct_pkgs[j + 1] = direct_pkgs[j]; j-- }
        direct_pkgs[j + 1] = x
      }
      direct_str = ""
      for (i = 1; i <= n_direct; i++) direct_str = (i == 1 ? direct_pkgs[i] : direct_str " " direct_pkgs[i])

      n_aff = 0
      for (d in visited) {
        if (d in dir_to_pkg) {
          aff_pkgs[++n_aff] = dir_to_pkg[d]
        }
      }
      for (i = 2; i <= n_aff; i++) {
        x = aff_pkgs[i]; j = i - 1
        while (j >= 1 && aff_pkgs[j] > x) { aff_pkgs[j + 1] = aff_pkgs[j]; j-- }
        aff_pkgs[j + 1] = x
      }
      aff_str = ""
      for (i = 1; i <= n_aff; i++) aff_str = (i == 1 ? aff_pkgs[i] : aff_str " " aff_pkgs[i])

      printf "TOTAL\t%d\n", n_dirs
      printf "DIRECT\t%s\n", direct_str
      printf "AFFECTED\t%s\n", aff_str
      printf "COUNT\t%d\n", n_aff
    }
  ' "${manifest_list[@]}"

  rm -f "$excl_file" "$wsdep_file" "$manifests_file" "$filtered_changed_file"
}

changed_tmp=$(mktemp)
trap 'rm -f "$changed_tmp"' EXIT
printf '%s\n' "$changed_files" > "$changed_tmp"

# Check full-workspace triggers for the selected manifest.
full_trigger=""
ws_lock="Cargo.lock"
ws_cargo_dir=".cargo"
if [ "$ws_root_dir" != "." ]; then
  ws_lock="$ws_root_dir/Cargo.lock"
  ws_cargo_dir="$ws_root_dir/.cargo"
fi

if [ -n "$force_full" ]; then
  full_trigger="$force_full"
else
  while IFS= read -r f; do
    [ -n "$f" ] || continue
    if [ "$f" = "$manifest_path" ] || [ "$f" = "$ws_lock" ]; then
      full_trigger="core/manifest file changed: $f"
      break
    fi
    case "$f" in
      Cargo.lock|.rustfmt.toml|rust-toolchain|rust-toolchain.toml|.github/blaze-cli-version|.github/workflows/blaze.yaml|.github/scripts/affected-crates.sh)
        full_trigger="core/manifest file changed: $f"
        break
        ;;
      pins/*|.cargo/*|"$ws_cargo_dir"/*|library/*|vendor/*|.github/actions/blaze/*|.github/actions/ci/*)
        full_trigger="core/manifest path changed: $f"
        break
        ;;
    esac
  done <<< "$changed_files"
fi

w1_out=$(analyze_workspace "$manifest_path" "$changed_tmp")
w1_total=$(printf '%s\n' "$w1_out" | awk -F'\t' '$1 == "TOTAL" { print $2 }')
w1_direct=$(printf '%s\n' "$w1_out" | awk -F'\t' '$1 == "DIRECT" { print $2 }')
w1_affected=$(printf '%s\n' "$w1_out" | awk -F'\t' '$1 == "AFFECTED" { print $2 }')
w1_count=$(printf '%s\n' "$w1_out" | awk -F'\t' '$1 == "COUNT" { print $2 }')

w2_total=0
w2_direct=""
w2_affected=""
w2_count=0
if [ "$manifest_path" = "Cargo.toml" ] && [ -f apps/Cargo.toml ]; then
  w2_out=$(analyze_workspace "apps/Cargo.toml" "$changed_tmp")
  w2_total=$(printf '%s\n' "$w2_out" | awk -F'\t' '$1 == "TOTAL" { print $2 }')
  w2_direct=$(printf '%s\n' "$w2_out" | awk -F'\t' '$1 == "DIRECT" { print $2 }')
  w2_affected=$(printf '%s\n' "$w2_out" | awk -F'\t' '$1 == "AFFECTED" { print $2 }')
  w2_count=$(printf '%s\n' "$w2_out" | awk -F'\t' '$1 == "COUNT" { print $2 }')
fi

mode="none"
reason=""
args=""

if [ -n "$full_trigger" ]; then
  mode="full"
  reason="$full_trigger"
elif [ "$w1_count" -gt 0 ]; then
  if [ "$w1_total" -le 1 ] || [ "$w1_count" -ge "$w1_total" ]; then
    mode="full"
    reason="${w1_count}/${w1_total} workspace crates affected (all members)"
  elif [ $(( w1_count * 100 )) -gt $(( w1_total * threshold_pct )) ]; then
    mode="full"
    reason="${w1_count}/${w1_total} workspace crates affected (>${threshold_pct}% threshold)"
  else
    mode="scoped"
    reason="${w1_count}/${w1_total} workspace crates affected (<=${threshold_pct}% threshold)"
    for pkg in $w1_affected; do
      args="${args:+$args }-p $pkg"
    done
  fi
else
  mode="none"
  if [ "$w2_count" -gt 0 ]; then
    reason="0/${w1_total} root workspace crates affected (${w2_count}/${w2_total} apps workspace crates affected: ${w2_affected})"
  else
    reason="0/${w1_total} workspace crates affected"
  fi
fi

json_array() {
  local items=$1
  if [ -z "$items" ]; then
    printf '[]'
    return
  fi
  local first=true
  printf '['
  for item in $items; do
    if [ "$first" = true ]; then first=false; else printf ', '; fi
    printf '"%s"' "$item"
  done
  printf ']'
}

case "$format" in
  github-output)
    printf 'mode=%s\n' "$mode"
    printf 'reason=%s\n' "$reason"
    printf 'args=%s\n' "$args"
    printf 'packages=%s\n' "$w1_affected"
    printf 'direct=%s\n' "$w1_direct"
    printf 'affected_count=%s\n' "$w1_count"
    printf 'total_count=%s\n' "$w1_total"
    printf 'apps_packages=%s\n' "$w2_affected"
    printf 'apps_affected_count=%s\n' "$w2_count"
    printf 'apps_total_count=%s\n' "$w2_total"
    ;;
  json)
    printf '{\n'
    printf '  "mode": "%s",\n' "$mode"
    printf '  "reason": "%s",\n' "${reason//\"/\\\"}"
    printf '  "args": "%s",\n' "$args"
    printf '  "root": {\n'
    printf '    "total": %s,\n' "$w1_total"
    printf '    "affected_count": %s,\n' "$w1_count"
    printf '    "direct": %s,\n' "$(json_array "$w1_direct")"
    printf '    "affected": %s\n' "$(json_array "$w1_affected")"
    printf '  },\n'
    printf '  "apps": {\n'
    printf '    "total": %s,\n' "$w2_total"
    printf '    "affected_count": %s,\n' "$w2_count"
    printf '    "direct": %s,\n' "$(json_array "$w2_direct")"
    printf '    "affected": %s\n' "$(json_array "$w2_affected")"
    printf '  }\n'
    printf '}\n'
    ;;
  summary)
    printf 'mode:          %s\n' "$mode"
    printf 'reason:        %s\n' "$reason"
    printf 'root direct:   %s\n' "${w1_direct:-<none>}"
    printf 'root affected: (%s/%s) %s\n' "$w1_count" "$w1_total" "${w1_affected:-<none>}"
    printf 'blaze args:    %s\n' "${args:-<none>}"
    printf 'apps direct:   %s\n' "${w2_direct:-<none>}"
    printf 'apps affected: (%s/%s) %s\n' "$w2_count" "$w2_total" "${w2_affected:-<none>}"
    ;;
esac
