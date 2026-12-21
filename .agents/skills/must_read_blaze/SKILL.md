---
name: must_read_blaze
description: Load when starting work in Blaze or choosing which compiler to change.
---

# Start here

Fix compiler bugs in the native Zig compiler. Start with the symptom table in
[compiler/README.md](../../../compiler/README.md). Check native command syntax in
[main.zig](../../../compiler/src/main.zig).
The older Rust compiler lives under `crates/`. That tree also contains the
[standard library](../../../crates/blaze-std/) and tools still in use.
Trace the failing entry point before porting a fix between implementations.

Look up unfamiliar code with `blaze know <path or words>`.
It hides stale facts. Run `blaze know --check` to identify broken checks.
Record hard-to-find facts in [agents/know.md](../../../agents/know.md).
Give each claim a path under `about:`, a `holds:` check that fails when the claim
changes, and the action to take. Reserve `seen:` for observations no file can confirm.

## Choose the next read

- Before running anything, check [machine and build limits](../build-and-test/SKILL.md).
- Before editing, check [code conventions](../changing-code/SKILL.md).
- For a wrong result, [isolate the failure](../debugging/SKILL.md) and
  [check compiler invariants](../compiler-correctness/SKILL.md).
- For slow runs, [profile the command](../perf-and-tracing/SKILL.md).
- Before publishing, check [landing](../landing/SKILL.md).

## Share a checkout

Assign disjoint files using a [worker brief](../authoring-prompts/SKILL.md).
Writers can share one worktree. Follow [shared checkout precautions](../landing/SKILL.md).
One person reviews the combined diff and builds once.
When launching a separate worker, use this command with the brief as input.
Change `low` to `medium` for hard bugs.

```sh
codex exec --subagents --yolo -m gpt-6.3-astra -c model_reasoning_effort=low -c service_tier=fast
```
