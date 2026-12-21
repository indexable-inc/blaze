#!/usr/bin/env bash
set -euo pipefail
# Run from repository root. Psych parses folded, quoted and flow syntax alike.
ruby -E UTF-8:UTF-8 -ryaml <<'RUBY'
def check(ok, reason)
  abort "#{@path}: #{reason}" unless ok
end

def unique_keys(node)
  if node.mapping?
    node.children.each_slice(2) do |key, value|
      next unless key.value.downcase == "uses" && !value.value.start_with?("./", "docker://")
      line = @lines.fetch(value.start_line)
      check(line.match?(/#{Regexp.escape(value.value)}['"]?[ \t]*# v\d+\.\d+\.\d+\b/), "missing version at line #{value.start_line + 1}")
    end
    keys = node.children.each_slice(2).map { |key, _| key.value.downcase }
    check(keys.uniq == keys, "duplicate mapping key")
  end
  node.children&.each { |child| unique_keys(child) }
end

def image(ref)
  check(/\A[\w.\/:_-]+@sha256:[0-9a-f]{64}\z/.match?(ref), "unpinned container #{ref}")
end

def audit(node)
  case node
  when Array
    node.each { |child| audit(child) }
  when Hash
    node.each do |key, value|
      case key.to_s.downcase
      when "run"
        if value.is_a?(String)
          IO.popen(["bash", "-n"], "w") { |io| io.write(value) }
          check($?.success?, "invalid inline shell syntax")
        end
        check(!value.to_s.include?('${{'), "expression inside run")
      when "image"
        image(value)
      when "container"
        image(value) unless value.is_a?(Hash)
      when "services"
        value.each_value { |service| image(service) unless service.is_a?(Hash) }
      when "uses"
        if value.start_with?("./")
          check(value.match?(%r{\A\./\.github/actions/[\w/-]+\z}) &&
                Dir.glob("#{value}/action.{yml,yaml}").size == 1, "unexpected local action #{value}")
        elsif value.start_with?("docker://")
          image(value)
        else
          check(value.match?(%r{\A[\w.-]+/[\w./-]+@[a-f0-9]{40}\z}), "unpinned action #{value}")
          action = value.downcase.split("@").first
          if action.start_with?("actions/cache")
            if @path.match?(%r{/actions/(blaze|script)/})
              check(node["if"].to_s.include?("github.workflow != 'release'") && !node["if"].include?("||"), "release cache forbidden")
            end
          end
          case action
          when "actions/checkout"
            check(node.dig("with", "persist-credentials") == false, "checkout persists credentials")
          when "actions/cache", "actions/cache/save"
            guard = "github.event_name == 'push' && github.ref == 'refs/heads/main'"
            condition = node["if"].to_s
            check((condition == guard || condition.start_with?(guard + " && ")) && !condition.include?("||"), "cache write outside main push")
          end
        end
      end
      audit(value)
    end
  end
end

files = Dir.glob(".github/**/*", File::FNM_DOTMATCH).sort
files.each do |path|
  @path = path
  check(!File.symlink?(path), "symlink under .github")
  next unless File.file?(path)
  @source = File.read(path, encoding: "UTF-8")
  if path.end_with?(".sh", ".bash") || @source.match?(/\A#!.*\b(?:ba)?sh\b/)
    check(system("bash", "-n", path), "shell syntax")
    first = @source.lines.find { |line| !line.match?(/\A\s*(?:#|$)/) }
    check(first&.strip == "set -euo pipefail", "strict mode must precede commands")
  end
  next unless path.end_with?(".yaml", ".yml")
  @lines = @source.lines
  stream = Psych.parse_stream(@source, filename: path)
  check(stream.children.size == 1, "expected one YAML document")
  unique_keys(stream)
  doc = YAML.safe_load(@source)
  audit(doc)
  next unless path.start_with?(".github/workflows/")
  check(doc["permissions"] == {}, "expected permissions: {}")
  events = doc.fetch("on") { doc.fetch(true) } # Psych resolves plain on as true
  events = events.is_a?(Hash) ? events.keys : Array(events)
  events = events.map(&:downcase)
  check(!events.include?("pull_request" + "_target"), "unsafe PR trigger")
  check(!events.include?("pull_request") && !events.include?("merge_group"), "PR/merge_group CI disabled; reserve CI for stable releases (v* tags, release/*, schedule, workflow_dispatch)")
  concurrency = doc.fetch("concurrency")
  check(!concurrency.fetch("group").to_s.strip.empty?, "empty concurrency group")
  check(concurrency["cancel-in-progress"] == false, "cancel-in-progress must be false (PR CI disabled)")
  signer = %w[.github/workflows/release.yaml].include?(path)
  jobs = doc.fetch("jobs")
  check(!jobs.empty?, "empty workflow")
  if signer
    check(!events.include?("pull_request"), "PR signing forbidden")
    check(!@source.include?("actions/cache"), "no caches in signing workflows")
  end
  if signer
    kind = File.basename(path).split(/[.-]/).first
    check(doc["name"] == "release", "release cache guards require workflow name release") if kind == "release"
    check(Array(jobs.fetch("publish")["needs"]).include?("attest"), "publication must follow signing")
    %w[attest publish].each do |phase|
      steps = jobs.fetch(phase).fetch("steps")
      verify = steps.index { |step| step["run"] == "bash .github/scripts/verify-assets.sh #{kind} #{phase}" }
      download = steps.rindex { |step| step["uses"].to_s.start_with?("actions/download-artifact@") }
      check(download && verify && download < verify, "#{phase}: missing post-download verification")
      check(!steps[verify].key?("if") && !steps[verify].key?("continue-on-error"), "verification must be mandatory")
      if phase == "attest"
        action = steps.fetch(verify + 1)
        check(action["uses"].to_s.start_with?("actions/attest-build-provenance@") &&
              action.dig("with", "subject-path") == "out/*", "attest every verified file")
      else
        check(steps[verify].dig("env", "SIGNED_SUMS") == "${{ needs.attest.outputs.sums }}", "missing signed digest")
      end
    end
  end
  jobs.each do |name, job|
    id = "#{File.basename(path)}/#{name}"
    if id == "ecosystem-release-gate.yml/zig-compiler-3os"
      allowed_matrix = %w[macos-15 ubuntu-latest windows-latest]
      matrix_os = Array(job.dig("strategy", "matrix", "os"))
      check(job["runs-on"] == "${{ matrix.os }}" && !matrix_os.empty? && (matrix_os - allowed_matrix).empty?,
            "#{name}: expected matrix.os subset of #{allowed_matrix.join(', ')}")
    elsif id == "ecosystem-release-gate.yml/ecosystem-stable-gate"
      check(job["runs-on"] == "macos-15", "#{name}: expected macos-15")
    else
      x64 = %w[release.yaml/smoke-x86_64]
      runner = x64.include?(id) ? "ubuntu-26.04" : "ubuntu-26.04-arm"
      check(job["runs-on"] == runner, "#{name}: expected #{runner}")
    end
    minutes = job["timeout-minutes"]
    check(minutes.is_a?(Integer) && minutes.between?(1,360), "#{name}: invalid timeout")
    permissions = job.fetch("permissions", {})
    check(permissions.is_a?(Hash), "#{name}: explicit scopes only")
    allowed = {"contents"=>"read"}
    case id
    when "release.yaml/publish"
      allowed["contents"] = "write"
    when "verified-opt-automerge.yaml/auto-merge"
      allowed = {"contents"=>"write", "pull-requests"=>"write"}
    end
    grants = permissions.select { |key,_| %w[id-token attestations].include?(key.downcase) }
    check(permissions.reject { |k,_| grants.key?(k) }.all? { |k,v| allowed[k] == v }, "#{name}: excessive permissions")
    if signer && name == "attest"
      check(job.key?("needs"), "signing must follow a build")
      check(grants == {"id-token"=>"write", "attestations"=>"write"}, "missing signing grants")
      check(job.fetch("steps").any? { |step| step["uses"].to_s.start_with?("actions/attest-build-provenance@") }, "missing provenance")
    else
      check(grants.empty?, "#{name}: signing permissions forbidden")
    end
  end
  puts "OK #{path}"
end
RUBY
