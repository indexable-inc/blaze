# Blaze against other languages

`dev versus` builds a program in Blaze and one in the other language for every workload, requires the same output from
both, measures them and prints one table with the worst loss first. Blaze does not win it. The table that a run prints
is the standing, and no other number here or elsewhere is.

An earlier version of this folder said that Blaze used fewer cycles than Blood on 20 of 20 workloads. **That was
wrong.** Its programs called one small function in a loop whose input repeats every 8 or 65,536 steps. The optimizer
computes one period and multiplies, so 15 of the 20 measured how fast a process starts. With input that does not repeat,
Blaze won 5 of the 17 that could be changed, and two of those because constant input became a table. Those programs are
gone.

```sh
dev versus                          # everything; fetches the pinned release of Blood once
dev versus cli-bwc packages         # some suites
dev versus --blaze EXE --tsv FILE   # another compiler, and every number behind the table
dev versus --blaze EXE --runs 1     # a quick round for a new compiler. Nothing counts as won in it.
dev versus packages/image --artifacts image-run
```

Use `--artifacts DIR` to compare the actual machine code from a run. Give a new directory in an
existing parent. It holds the compiler checksums and run count in `run.json`, one copy of each
executable and the corresponding `otool -tvV` listing with a `.s` suffix. A `row-NNN.json`
appears after each finished workload. Its `ours` and `theirs` keys name those files, even when
several rows use one program. Check `same_work` and `fault` before comparing the matching TSV
counters. A failed row records the reason and has no TSV. A missing program has no executable.
Use the listings for instruction selection and the measured counters for work done at run time.

When comparing runs, match the invocation, final scale and `inputs_sha256` in the row JSON.
For measured rows with declared inputs, this digest covers their names and contents at zero,
the final scale and twice that scale. Directory inputs include sorted relative names and file
contents. The digest omits scratch paths and unrelated files. It is null for failed rows and
rows with no external inputs. An older report without the field cannot attest to input equality.

For each comparable native pair, `row-NNN.code.tsv` puts the two ARM64 listings side by side.
The first data row counts all the four-byte words in the two text sections. The rows that follow
count each mnemonic in the listings, including padding and undecoded words such as `.long`.
The last column subtracts Blood from Blaze. The files are sorted by mnemonic, so a diff across
builds can show whether a selection change survives in the final program. For example, to see
the largest increases in the first workload, run

```sh
tail -n +3 image-run/row-040.code.tsv | sort -k4,4nr | head
```

Every workload that shares a binary sees the same static counts, including code outside
the hot loop. Do not sum them across workloads. Use the ordinary row TSV for retired
instructions and cycles. Missing, failed, unequal-work and WebAssembly rows have no ARM64 table.

## Find a sampled loop in each listing

Each native binary in a comparable pair gets one `NAME.backedges.tsv`, even if it has no
symbols. A row covers a direct branch to its own address or an earlier address. Both ends
are inclusive. The address columns use the unslid hex addresses in `NAME.s`, and the line
numbers start at one. The index skips indirect and symbolic destinations and ranges with
missing addresses.

Start with an instruction address from a frequently sampled function in the **same executable
and workload**. For example, after `dev versus packages/bitmap --artifacts bitmap-run`, check
the image UUID in the sample against `dwarfdump --uuid bitmap-run/job-bitmap`. Replace the two
addresses below with the sampled PC and the image's load address from the report.

```sh
exe=bitmap-run/job-bitmap
sample_pc=0x1029c2e08
load=0x1029bc000
base=$(otool -l "$exe" | awk '$1=="segname" && $2=="__TEXT" {text=1} text && $1=="vmaddr" {print $2; exit}')
pc=$(printf '%016x' "$((sample_pc - load + base))")
awk -v pc="$pc" 'NR>1 && ("x"$1)<=("x"pc) && ("x"pc)<=("x"$2)' "$exe.backedges.tsv" | sort -k5,5n
```

For a result with line numbers 6033 and 6043, read `sed -n '6033,6043p' "$exe.s"`.
Repeat for the other executable with its own sample and load address. Compare how much input
each pass handles. `words` counts four-byte slots, `branches` counts direct branch instructions
including forward branches, `calls` counts `bl` and `blr`, and `sp_refs` counts instructions
addressing memory through `[sp`. A stack reference can be a local variable or an argument.
Ranges can overlap, include cold paths, or describe jumps between functions. Only the
profile tells you where the workload spent time.

## Runs and scores

Each run creates a private Blood workspace on the first build cache miss. Concurrent runs
can use different workspace members and job sources. They share the pinned release and
completed binaries. Run a failed suite again with a new artifacts directory and keep its
results separate from the original table.

The summary compares median retired instructions before rounding. It counts only measured workloads
with equal answers and equivalent work. A tie on any of the four required metrics rules out a win.
On Apple silicon the command exits 0 only when every selected workload wins in at least five runs.
Missing programs, different work and failed measurements keep the exit code at 1.

## What is compared

Each row in [versus_rows.zig](/compiler/tools/dev/versus_rows.zig) is a whole job: a program that reads its input from
a file at run time and writes its result.

- **Blood's own suites.** All 27 of its `bench/manifest.json`, with its arguments and its input files byte for byte.
  Where Blaze has no such program the row says `missing`. A row is never left out.
- **Packages.** `NAME-job` holds `src/main.bl` and `main.blood`: the same whole file through the public function of our
  package and of theirs, such as every value of a TOML file as JSON or every block of an LZ4 file decoded.
- **Substrate.** Jobs that languages are compared by in public: 500 words looked for at once, two hashes over a million
  keys, an ordered map of 200,000 integers. Blood's side is `std.BTreeMap` for the map. Its library has no search for
  many words and neither of the two hashes, so those three programs are ours, in Blood, with the same algorithm.

Blood is 0.0.20, its programs unchanged, built with `--release --opt 3 --lto full`. The checksums are in
[versus.zig](/compiler/tools/dev/versus.zig). Ours are built with `--opt speed`. Ours are safe Blaze without copies of a
loop made for speed, and nothing in a program or a package may know the input of a workload.

`bench-inputs NAME SCALE FILE` writes the same bytes on every machine. Each run builds it once,
when the first missing file needs generation. Jobs with no input files skip this build, as do
jobs that only need downloads or the Git path corpus.

## How it is measured

- Both sides must give the same output and exit code at each of three sizes before anything counts.
  For a silent timing loop, set `check_args` to a command that prints the whole answer.
  Both invocations must succeed and print identical, nonempty bytes outside the timing.
  JSON DOM jobs use `emit dom FILE` to compare the complete document, including number spellings.
- Five runs of each side, alternating, before anything counts as won. The median of each counter by itself.
- Cycles, instructions and peak memory are those that the system counts for the process. The sandbox that confines both
  programs starts before the counters.
- **Too little work** is a failure: each side must spend 20 times the cycles of starting, measured with the least valid
  input. So is a result that does not grow: twice the input must give at least 1.8 times the instructions.
  If either side is too short, both grow enough and both clear the cycle minimum at double size,
  the runner retries the pair once. It checks answers and measures both programs again at zero,
  twice and four times the original scale. Only the fresh measurements count, under the same rules.
  Different workloads never qualify for a retry.
- The table flags retries. The final `scale` column of each TSV of measured counters and the
  row JSON give the size that was measured. Compare counts across runs only at matching scales.
- A win needs fewer cycles, fewer instructions, less memory and a smaller program. Blaze wins only if every row does.
- Wall time is printed and does not decide. On a machine with other work it says who had to wait. Cycles vary there too:
  repeat a run before a difference under 10% means anything.

## Add a workload

Add the row, the input in `bench-inputs`, and for a pair of packages the folder `NAME-job`. Take the public function that
a user would call, and check errors as a user would have to. If one side has no such function, take the nearest whole
job that both have and say so in the row.

[lastcall](/compiler/design/lastcall-bench.md) is a benchmark of its own.
