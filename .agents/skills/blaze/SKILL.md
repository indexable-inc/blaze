---
name: blaze
description: Start any Blaze task here. Select a toolchain, focus checks or isolate a failure.
---

# Start here

Trace the failing command before porting fixes. Zig [guide](../../../compiler/README.md) and [dispatch](../../../compiler/src/main.zig). Rust [workspace and codegen tiers](../../../agents/LIVE_REALITY.md).
Missing fact? Run `blaze know --check` and repair its [condition](../../../agents/know.md). Search hides failed checks.

- [compiler](../compiler/SKILL.md) — semantics, cache, profiling, hangs
- [bstd](../bstd/SKILL.md) — drivers, storage, validation, simulation
- [landing](../landing/SKILL.md) — issues, PRs, releases
- [writing](../writing/SKILL.md) — docs, scripts, instructions, diagnostics, reports
- [harness](../harness/SKILL.md) — systems, views, captures

## Focus a run

- [Build rules](../../../AGENTS.md). On Apple silicon use Zig's default backend. `-fno-llvm` exhausts memory and `-fincremental` can crash the linker.
- On Mac `dev fast check DIR` checks with the edited compiler under Rosetta. For native checks in `compiler/` run `zig build run -- check <dir>`. Group blockers with `zig build ladder -- DIR --rung=flow`.
- Repeated `-Dfilter` selects a union replacing [default namespaces](../../../compiler/build.zig). Unmatched filters fail.
- Native build effect counts overlap by function instance. Each effect shows one path. An indirect call at the end can mean the callee lacks an effect bound.
- Test reuse in `compiler/` with `env -u RUST_BACKTRACE -u RUST_LIB_BACKTRACE -u RUST_TEST_THREADS BLAZE_STD="$HOME/.blaze/library/$(awk -F'"' '/^pub const library_digest / {print $2}' src/store/pins.zig)/library" zig build test -Dfilter="rust.check tests run again only"`. Those variables disable reuse and the case skips. Unset them for `blaze-user test` comparisons too.

## Rebuild library.patch offline

On Mac clone the pinned library twice into scratch (`cp -Rc`), as `base` and `lib`. Reverse with `git -C base apply -R "$checkout/compiler/library.patch"`. Edit only `lib`. From scratch regenerate with:

```
git diff --no-index --no-ext-diff --full-index base lib > raw
sed -e 's|a/base/|a/|g' -e 's|a/lib/|a/|g' -e 's|b/lib/|b/|g' raw > patch
```

Diff exits 1 for changes. External diffs produce unparseable output. With the seven-line DIGEST hunk first, `sed '1,7d' patch | shasum -a 256 | cut -d' ' -f1 >lib/DIGEST`, regenerate, check `rg '^-[^-]' patch` finds nothing and `git -C base apply --check "$PWD/patch"` passes. Update the patch and `library_digest` in pins.zig. Clone lib as library under the new digest only.
