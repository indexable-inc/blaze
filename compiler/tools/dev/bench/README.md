# Package comparisons on Apple silicon

Use a clean local Blood tree and trusted compiler binaries. The original inventory used
`anomalyco/blood` revision `41baa1c936a72866a49ec415e667473a18c62909` with Blood 0.0.19.
Run from the Blaze root after installing `dev` and building Blaze. Keep revisions,
binary checksums, machine model, coverage, TSV and diagnostics together.

```sh
git rev-parse HEAD
git -C "$BLOOD_TREE" rev-parse HEAD
shasum -a 256 "$BLOOD" "$BLAZE"
sysctl -n machdep.cpu.brand_string
dev pkgbench "$BLOOD_TREE/pkg" >coverage.tsv
dev pkgbench --strict "$BLOOD_TREE/pkg" "$BLOOD" "$BLAZE" >results.tsv 2>run.log
```

Each fixture pairs `NAME.blood` with `NAME.bl`. After an edition change, run
`dev pkgbench --ours "$BLAZE"` to build and check the Blaze drivers without Blood.
For syntax or indexing errors, compare `Package.older` with the source package's edition in the root `project.bl`.

Inventory stages the drivers from `packages/` (override with `BLAZE_PACKAGES`) without compiling.
A fixture covers just its input and operation. Color compares six- and eight-digit CSS hex,
including an invalid digit. Both sides sum packed big-endian RGBA values, counting rejection
as zero. The Blaze driver uses the parser from term-api and the decoder from hex.

Only verified pairs enter the TSV. Every process including warmup must return its fixture's
expected answer. Each side gets six recorded runs with alternating start order.
`cycle_samples` records cycles in execution order. See `dev pkgbench --help` for compiler
flags and measurement scope. A failed fixture causes a nonzero exit even without strict mode.

Strict additionally fails for ties, losses or any package without a fixture. Append one
fixture name after the compiler paths to restrict the verdict to that workload.

### Scope of the additional pairs

- `image` reverses the low 1–16 bits of Huffman codes using Blood's image entropy
  writer and Blaze's DEFLATE tables. The sum weights each result by the input plus one.
- `lz4` computes XXH32 frame checksums on 0, 1, 3 and 26-byte alphabet prefixes
  with seed zero. The expected digests come from the pinned LZ4 test vectors.
- `snappy` masks framing checksums with both halves set to the same 16-bit word.
  XOR with the input word before summing. This excludes CRC calculation and compression.
- `regex` sums ASCII word characters across all 128 byte values. Blood's Unicode
  predicate and Blaze's byte predicate agree in this domain.
- `vt` sums private-use code points over 32 sweeps of U+0000 through U+10FFFF. Both sides extract the predicate alone. Blood 0.0.19 lacks the zstd interface used elsewhere by the terminal.
  The runner stages the VT package's `ui.tokens` dependency from the same checkout.
- `arrow` sums one-based valid row indices for 121–128 row batches with the
  same 16 bitmap bytes. Both drivers use the original LSB-first readers
  extracted from Arrow and arrow-ipc. No IPC or array construction is timed.
- `binfmt` rounds 16-bit file offsets up to powers of two from 1 through 32768.
  Inputs stay within the domain where both APIs return the same result.
- `xz` computes the CRC-32 of empty input, `a`, `abc` and `123456789`.
  This measures short checksums, including a full eight-byte group and tail,
  using the XZ and DEFLATE implementations.
- `cbor` widens every non-NaN binary16 pattern to binary64. The sum covers
  the high 32 bits, which hold all significant bits of these exact conversions.
  NaN payloads differ between libraries and are outside this comparison.
- `git` validates eight reference names in the shared domain, including a
  one-level name, nested paths, a hidden component, repeated slashes and whitespace.
- `quic` checks the two endpoints of each RFC 9000 integer width, including
  the 62-bit maximum. Only the length codec runs.
- `shader` counts LF bytes in four source fragments, including an unterminated
  line, against the formatter's newline counter.
- `toml` checks whether eight key segments may be emitted without quoting.
  The last four workloads weight each result by its input position.

For one loss, run `dev pkgbench --inspect "$BLOOD_TREE/pkg" "$BLOOD" "$BLAZE" snappy`.
Stderr gives Blaze/Blood median ratios and the disassembly command for the measured
binaries. Inspect keeps the named scratch directory including staged sources and logs,
even on failure. Remove it after inspection. Ordinary runs still clean up.
