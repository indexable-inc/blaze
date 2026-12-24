# Benchmarks from edit to output

How long after changing one function does a new answer appear? A tiny Rust program prints the number returned by `answer()`. The benchmark checks each exit status and the exact output.

## December 24, 2026

On an Apple M5 Max (18 cores, macOS 27.2.1), the median time from writing an edit to seeing the new answer was **80.836 ms**. We built [this revision of main](https://github.com/indexable-inc/blaze/commit/117ad4ebc50d795ca98805e39e08dce540552e4a) with Zig 0.17.1 and requested one Blaze worker. The machine was shared.

| Input | Minimum (ms) | Median (ms) | Maximum (ms) |
| --- | ---: | ---: | ---: |
| Unchanged | 13.520 | 15.634 | 16.160 |
| One edit | 77.569 | 80.836 | 86.137 |

The first invocation in a new project took 468.443 ms. The compiler store already existed. We left the operating system's file cache alone.

## What each sample includes

The [driver](https://github.com/indexable-inc/blaze/blob/117ad4ebc50d795ca98805e39e08dce540552e4a/compiler/src/ladder/commands.zig#L429-L484) checks the first answer, 1000, and excludes that run from the table. It then runs 11 pairs. Each pair runs the unchanged program, increases the return value by one and runs the edited program. The final answer must be 1011.

Each sample includes starting `blaze run`, compilation or lookup, running the program and collecting output through process exit. The edit also includes writing the source file. The driver runs at the ladder's scheduling priority.

Two agents sharing a store might reuse work. This experiment ran one command at a time. It did not measure cache hit rates or savings from concurrent builds.

## December 23, 2026

These earlier measurements used the same host and one requested worker while other builds were active. We did not rerun the release on December 24. The compilers had different caches and the times vary from run to run, so these measurements cannot establish which compiler is faster.

| Compiler | Input | Minimum (ms) | Median (ms) | Maximum (ms) |
| --- | --- | ---: | ---: | ---: |
| [Release 0.20261222.2](https://github.com/indexable-inc/blaze/commit/383e7f5fbb64feb04d624d967d9d57f57949ca17) | Unchanged | 24.356 | 38.516 | 74.930 |
| Release 0.20261222.2 | One edit | 150.280 | 192.211 | 242.927 |
| [Development build](https://github.com/indexable-inc/blaze/commit/8e57673c313b809f20aed16ed2fcf31873ffe0c1) | Unchanged | 18.645 | 25.047 | 207.977 |
| Development build | One edit | 115.443 | 140.170 | 344.163 |

The first run in a new project took 163.200 ms with the release and 2553.690 ms with the development build. Each used an existing compiler store and an uncontrolled OS file cache.

## Repeat the measurement

From the repository root on Apple silicon with Zig 0.17.1, build the compiler and driver from the December 24 revision. The driver prints every sample in microseconds. Use a new project directory each time.

```sh
work=$(mktemp -d)
git worktree add --detach "$work/source" 117ad4ebc50d795ca98805e39e08dce540552e4a
(
  set -e
  cd "$work/source/compiler"
  git rev-parse HEAD
  mkdir -p .zig-cache
  zig libc > .zig-cache/libc.txt
  zig build user ladder-dev -j2 -Dtarget=aarch64-macos -Dversion=0.0.0 --libc "$PWD/.zig-cache/libc.txt"
  BLAZE_JOBS=1 zig-out/bin/blaze-ladder-dev --edit-output "$PWD/zig-out/bin/blaze-user" "$work/project"
) && git worktree remove "$work/source"
```

To measure a release, give `--edit-output` the absolute path of the installed Blaze executable in place of `"$PWD/zig-out/bin/blaze-user"`.
