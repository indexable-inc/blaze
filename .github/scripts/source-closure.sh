#!/usr/bin/env bash
set -euo pipefail
# Generate from a clean source checkout and a flat directory of downloaded assets.
export LC_ALL=C
commit=$(git rev-parse HEAD)
[[ "$commit" == "$GITHUB_SHA" ]]
tree=$(git rev-parse HEAD^{tree})
pin=$(tr -d '[:space:]' < crates/blaze-toolchain/PINNED)
[[ "$pin" =~ ^[0-9a-f]{64}$ ]]
cd "$1"
shopt -s dotglob
assets=(*)
for file in "${assets[@]}"; do
  [[ -f "$file" && ! -L "$file" && "$file" =~ ^[a-zA-Z0-9][a-zA-Z0-9._-]*$ &&
     "$file" != SHA256SUMS && "$file" != source-closure.tsv ]] || {
    echo "Unexpected asset: $file" >&2
    exit 1
  }
done
sha256sum "${assets[@]}" > SHA256SUMS
{
  printf 'commit\t%s\ngit-tree\t%s\ntoolchain-pin\t%s\n' "$commit" "$tree" "$pin"
  case "$2" in
    release)
      printf 'blaze\t%s\nrelease\t%s\n' "$BLAZE_VERSION" "$TAG"
      for bundle in sysroot-*.bzex01; do
        target=${bundle#sysroot-"$TAG"-}
        printf 'target\t%s\n' "${target%.bzex01}"
      done
      ;;
    bootstrap)
      printf 'target\tx86_64-unknown-linux-gnu\n'
      cat compilers.tsv
      ;;
    *) exit 1 ;;
  esac
  awk '{print "output\t" $2 "\t" $1}' SHA256SUMS
} > source-closure.tsv
# Keep raw executable hashes for the streaming installer as well as the gzip hashes.
if [[ "$2" == release ]]; then
  for stream in blaze-*.gz; do
    read -r digest name < "${stream%.gz}.sha256"
    [[ "$digest" =~ ^[0-9a-f]{64}$ && "$name" == "${stream%.gz}" ]]
    printf '%s  %s\n' "$digest" "$name" >> SHA256SUMS
  done
fi
sha256sum source-closure.tsv >> SHA256SUMS
sort -k2,2 -o SHA256SUMS SHA256SUMS
