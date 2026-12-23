---
name: blaze
description: Start any Blaze task here. Select a toolchain, focus checks, isolate a failure or change the standard library source.
---

# Start here

Releases use the native compiler in Zig ([guide](../../../compiler/README.md), [dispatch](../../../compiler/src/main.zig))..
Write no `use` lines in new `blaze-2027` code: [names are found](../../../docs/plan/design/found-names.md). Qualify a name that several items have.
A fact is missing? Run `blaze know --check` and repair its [condition](../../know.md). A search hides facts whose check fails.

- [compiler](../compiler/SKILL.md) — semantics, cache, ladder scores, profiling, hangs, hot code
- [bstd](../bstd/SKILL.md) — API shape, drivers, storage, validation, simulation
- [landing](../landing/SKILL.md) — issues, PRs, releases, coordinating workers
- [writing](../writing/SKILL.md) — docs, scripts, instructions, diagnostics, reports
- [blazepkgs](../blazepkgs/SKILL.md) — pinned tools, `blaze run NAME`
- [harness](../harness/SKILL.md) — systems, views, captures

In the REPL leave out `use` and `?`. Blaze reports tried edits with `did:`.

Preview individually checked fixes with `blaze eval 'project.check().fix()'` or [select one choice and grant writes](../../../docs/repl.md#preview-and-write-fixes).

## Focus a run

- From `compiler/` on Apple silicon, build as in `.github/workflows/archive.yml` with `zig libc > .zig-cache/libc.txt` (create `.zig-cache` first) and `zig build user -j4 -Dtarget=aarch64-macos -Dversion=0.0.0 --libc "$PWD/.zig-cache/libc.txt"`. The host libraries need the SDK headers.
- After that build, `BLAZE_JOBS=4 zig test tools/session.zig` compares answers after 200 edits with fresh commands and checks the memory footprint through request 1,000.

[Check](../../../AGENTS.md#check) has the usual commands. Here is the rest.

- Check a project with the native compiler of this tree: `zig build run -- check <dir>` in `compiler/`. Group its blockers: `zig build ladder -- DIR --rung=flow`.
- Repeat `-Dfilter` to run the union of the matches. Filters replace the [default namespaces](../../../compiler/build.zig). A filter that matches nothing fails.
- On Apple silicon keep Zig's default backend. `-fno-llvm` exhausts memory and `-fincremental` can crash the linker.
- The queue of `tools/bin/zig` allows 4 test builds (`HEAVY=n`), 3 ladder builds and 2 optimized builds at once on the machine.
- Run `dev mains` before you start a ladder that is already built. It waits for mains power and free memory, as the other heavy tools do by themselves.
- Test reuse in `compiler/` with `env -u RUST_BACKTRACE -u RUST_LIB_BACKTRACE -u RUST_TEST_THREADS BLAZE_STD="$HOME/.blaze/library/$(awk -F'"' '/^pub const library_digest / {print $2}' src/store/pins.zig)/library" zig build test -Dfilter="rust.check tests run again"`. Those three variables turn reuse off and the case skips. Point BLAZE_STD at `lib` for Zig tests while you edit the library. `blaze-user test` always uses the digest built into the executable (`rust/front.zig`), so rebuild `zig build user` after changing the pin before measuring a CLI run. Unset them for `blaze-user test` comparisons too.

## Rebuild library.patch offline

For scratch inside the checkout, run both Git operations from its root with `git apply --directory=.work/base -R compiler/library.patch` and `git apply --directory=.work/base --check .work/patch`. Git from inside `base` can silently skip the paths. Confirm that reversing removes `base/DIGEST`. Give `BLAZE_STD` an absolute path without `..` or the source reader rejects it.

The patch may only add lines. On a Mac clone the pinned library twice into scratch (`cp -Rc`), as `base` and `lib`. Reverse one with `git -C base apply -R "$checkout/compiler/library.patch"`. Edit only `lib`. From scratch regenerate:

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

1. Copy `patch` to `compiler/library.patch`, set `library_digest` in pins.zig, and clone `lib` as library under the new digest only.
2. Set `library.sha256` there to what `zig build release -- sum FOLDER/library` prints.
3. Run `zig build quick`. It refuses a patch whose digest is not its own, as after a merge in which both sides changed it: git keeps one side's DIGEST. Rebuild the patch then.
