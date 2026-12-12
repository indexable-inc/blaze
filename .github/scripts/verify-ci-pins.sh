#!/usr/bin/env bash
set -euo pipefail
# Maintainer audit only. Keep network requests outside the per-PR structural gate.
bash .github/scripts/check-ci.sh
images=$(ruby -E UTF-8:UTF-8 -ryaml <<'RUBY'
def refs(node)
  case node
  when Hash
    node.flat_map do |key, value|
      case key.to_s.downcase
      when "uses", "image" then [value]
      when "container" then value.is_a?(String) ? [value] : refs(value)
      when "services" then value.values.flat_map { |v| v.is_a?(String) ? [v] : refs(v) }
      else refs(value)
      end
    end
  when Array
    node.flat_map { |item| refs(item) }
  else
    []
  end
end

pins = {}
images = []
Dir.glob(".github/{workflows,actions}/**/*.{yaml,yml}").sort.each do |path|
  source = File.read(path, encoding: "UTF-8")
  refs(YAML.safe_load(source)).uniq.each do |ref|
    next if ref.start_with?("./")
    if ref.include?("@sha256:")
      abort "unsupported registry: #{ref}" unless ref.start_with?("debian:")
      images << ref
      next
    end
    action, commit = ref.split("@")
    repo = action.split("/").take(2).join("/")
    source.scan(/#{Regexp.escape(ref)}['"]?\s*# (v\d+\.\d+\.\d+)\b/).flatten.each do |tag|
      pins[[repo, tag, commit]] = true
    end
  end
end
pins.each_key do |repo, tag, commit|
  base = "refs/tags/#{tag}"
  peeled = base + "^{}"
  lines = IO.popen(["git", "ls-remote", "--tags", "https://github.com/#{repo}.git", base, peeled], &:readlines)
  abort "#{repo}: ls-remote failed" unless $?.success?
  entries = lines.map { |line| line.split.reverse }.to_h
  actual = entries[peeled] || entries[base]
  abort "#{repo} #{tag}: expected #{commit}, got #{actual.inspect}" unless actual == commit
  warn "#{repo} #{tag} #{actual}"
end
puts images.uniq.sort
RUBY
)
[[ -n "$images" ]] || exit 0
token=$(curl -fsS 'https://auth.docker.io/token?service=registry.docker.io&scope=repository:library/debian:pull' | jq -er .token)
while read -r image; do
  [[ "$image" == debian:*@sha256:* ]]
  digest=${image##*@}
  actual=$(curl -fsS -H "Authorization: Bearer $token" -H 'Accept: application/vnd.oci.image.index.v1+json' \
    "https://registry-1.docker.io/v2/library/debian/manifests/$digest" | ruby -rdigest -e 'STDIN.binmode; puts Digest::SHA256.hexdigest(STDIN.read)')
  [[ "sha256:$actual" == "$digest" ]] || { echo "registry mismatch for $image" >&2; exit 1; }
  echo "$image"
done <<< "$images"
