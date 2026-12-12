#!/usr/bin/env bash
set -euo pipefail
# Run from the repository root to audit workflows and composite actions.
for script in .github/scripts/*.sh .github/actions/*/*.sh; do
  bash -n "$script"
  if [[ "$script" == .github/scripts/* && "$(sed -n '2p' "$script")" != 'set -euo pipefail' ]]; then
    echo "$script: expected strict mode immediately after the shebang" >&2
    exit 1
  fi
done
ruby -ryaml <<'RUBY'
runners = %w[ubuntu-26.04-arm ubuntu-26.04]
# Fil-C and native execution of the x86-64 release require x86-64 hardware.
x64_jobs = %w[bootstrap-from-scratch.yaml/bootstrap mblaze-bootstrap.yaml/ddc-bootstrap release.yaml/smoke-x86_64]
Dir.glob(".github/{workflows/*,actions/*/action}.{yaml,yml}").sort.each do |path|
  doc = YAML.safe_load(File.read(path))
  steps = doc.dig("runs", "steps") || []
  doc.fetch("jobs", {}).each do |name, job|
    runner = job.fetch("runs-on")
    id = "#{File.basename(path)}/#{name}"
    abort "#{id}: unexpected runner #{runner.inspect}" unless runners.include?(runner)
    expected = x64_jobs.include?(id) ? runners.last : runners.first
    abort "#{id}: expected #{expected}" unless runner == expected
    abort "#{id}: missing timeout" unless job.fetch("timeout-minutes").positive?
    steps.concat(job.fetch("steps"))
  end
  external = steps.map { |step| step["uses"] }.compact.reject { |ref| ref.start_with?("./") }
  external.each do |ref|
    abort "#{path}: unpinned action #{ref}" unless ref.match?(/\A[^@\s]+@[0-9a-fA-F]{40}\z/)
  end
  puts "OK #{path} (#{external.size} external pins)"
end
RUBY
