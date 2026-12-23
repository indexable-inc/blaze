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
- For native checks in `compiler/` run `zig build run -- check <dir>`. Group blockers with `zig build ladder -- DIR --rung=flow`.
- Repeated `-Dfilter` selects a union replacing [default namespaces](../../../compiler/build.zig). Unmatched filters fail.
- Test reuse in `compiler/` with `env -u RUST_BACKTRACE -u RUST_LIB_BACKTRACE -u RUST_TEST_THREADS BLAZE_STD="$HOME/.blaze/library/$(awk -F'"' '/^pub const library_digest / {print $2}' src/store/pins.zig)/library" zig build test -Dfilter="rust.check tests run again"`. Those variables disable reuse and the case skips. This includes the spin watchdog. Point BLAZE_STD at scratch/lib during library edits. Unset the RUST_* variables for `blaze-user test` comparisons too.

## Rebuild library.patch offline

On Mac clone the pinned library twice into scratch (`cp -Rc`), as `base` and `lib`. Reverse with `git -C base apply -R "$checkout/compiler/library.patch"`. Edit only `lib`. From scratch regenerate with:

```
(
set -e
blaze_library_diff() {
    git diff --no-index --no-ext-diff --full-index base lib >raw || test $? = 1
    sed -e 's|a/base/|a/|g' -e 's|a/lib/|a/|g' -e 's|b/lib/|b/|g' raw >patch
}
blaze_library_diff
test "$(sed -n '6p' patch)" = '@@ -0,0 +1 @@'
sed '1,7d' patch | shasum -a 256 | cut -d' ' -f1 >lib/DIGEST
blaze_library_diff
if rg '^-[^-]' patch; then exit 1; fi
git -C base apply --check "$PWD/patch"
cat lib/DIGEST
)
```

Copy `patch` to `compiler/library.patch`, set `library_digest` in pins.zig and clone lib as library under the new digest only. Set `library.sha256` there to what `zig build release -- sum FOLDER/library` prints. After a merge in which both sides changed the patch, rebuild it: git keeps one side's DIGEST, and `zig build quick` refuses that. BLAZE_STD selects the source for Zig tests only. Before running blaze-user offline, install the new digest folder and rebuild with zig build user. A missing pin triggers a fetch.

Offline preflight from compiler/ before running the rebuilt CLI:

```
digest=$(awk -F'"' '/^pub const library_digest / {print $2}' src/store/pins.zig)
test -n "$digest" && test "$(cat "$HOME/.blaze/library/$digest/library/DIGEST")" = "$digest" || exit 1
```
