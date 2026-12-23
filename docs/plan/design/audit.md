---
status: plan
phase: unstarted
summary: Match locked dependencies against pinned RustSec advisories and yanked versions.
date: 2026-11-13
---
# Audit locked dependencies

Check the advisory database against a pinned tree digest before reading its entries.
Bound each input and reject duplicate advisory IDs. Match crates.io versions using
Cargo's prerelease rules. A version is affected if neither a patched nor an unaffected
range admits it.

Report vulnerabilities, unsound releases and yanked versions as errors. Warn on notices
and unmaintained packages. An acceptance needs a reason and an expiry date. Evaluate it
against an explicit date, restore expired errors and warn about unused acceptances.

Return one finding per package, version, rule and advisory, sorted by severity and then
by that tuple. Include the shortest dependency chain from a member, breaking ties by
name, the lowest patched upgrade, whether it is compatible and the manifest line to
edit. Mark missing database or index coverage explicitly. Listing affected functions
does not establish reachability.
