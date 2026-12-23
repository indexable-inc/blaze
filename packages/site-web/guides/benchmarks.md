# Benchmarks from edit to output

How long after changing one function does a new answer appear? A tiny Rust program prints the number returned by `answer()`. The benchmark checks each exit status and the exact output.

## Results in milliseconds

On 2026-12-23, an Apple M5 Max (18 cores, macOS 27.2.1) ran two compilers with one requested worker. Other builds were active.

| Compiler | Input | Minimum | Median | Maximum |
| --- | --- | ---: | ---: | ---: |
| [Release 0.20261222.2](https://github.com/indexable-inc/blaze/commit/383e7f5fbb64feb04d624d967d9d57f57949ca17) | Unchanged | 24.356 | 38.516 | 74.930 |
| Release 0.20261222.2 | One edit | 150.280 | 192.211 | 242.927 |
| [Development build](https://github.com/indexable-inc/blaze/commit/8e57673c313b809f20aed16ed2fcf31873ffe0c1) | Unchanged | 18.645 | 25.047 | 207.977 |
| Development build | One edit | 115.443 | 140.170 | 344.163 |

The first run in a new project took 163.200 ms with the release and 2553.690 ms with the development build. The compiler store already existed and the OS file cache was uncontrolled. We excluded the first run, then ran 11 pairs. Each pair ran the unchanged program, increased the return value by one and ran the edited program.

The two compilers had different caches and the times vary from run to run, so the table does not show that one is faster than the other.

Each sample includes starting Blaze, compilation or lookup, running the binary and collecting output through process exit. The edit also includes writing the source file. The measurement used a focused driver at the ladder's scheduling priority.

Two agents sharing a store might reuse work. These runs measure one process at a time. They tell us neither how often the cache hit nor how much time concurrent agents would save.

## Repeat the measurement

From the repository root with Zig installed, build the benchmark driver from your checkout and the development compiler in a separate worktree. For the release, pass the path of an installed 0.20261222.2 instead. The driver prints every sample in microseconds.

```sh
cd compiler
git rev-parse HEAD
zig build ladder-dev
work=$(mktemp -d)
git worktree add --detach "$work/source" 8e57673c313b809f20aed16ed2fcf31873ffe0c1
(cd "$work/source/compiler" && zig build user)
BLAZE_JOBS=1 zig-out/bin/blaze-ladder-dev --edit-output "$work/source/compiler/zig-out/bin/blaze-user" "$work/project"
git worktree remove "$work/source"
```
