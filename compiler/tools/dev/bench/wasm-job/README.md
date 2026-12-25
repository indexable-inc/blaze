# Wasm comparisons

Run `dev versus wasm` on the Mac for all six workloads, or select individual rows
such as `dev versus wasm/blake3_4mb wasm/sha256_4mb`.
Install Node on PATH. Building Blood for this target also requires LLVM's `wasm-ld` on PATH
or `BLOOD_WASM_LD` set to its absolute path. For `--artifacts`, install `wasm-tools`.
The artifact directory includes the modules and their `.wasm.wat` listings.

The Blood exports call the pinned release's `bench/wasm/blood` kernels and repetition loop.
Its freestanding target uses ThinLTO. Blaze builds the same interface with `--opt speed`.
Both modules have no host imports. The only unsafe Blaze operation forms a slice over the
single input allocation after checking both its address and length. The instance has no
shared memory, callbacks or allocator that can recycle the input.

The fixture generator in `bench-inputs/src/wasm.bl` reproduces the three pinned text corpora
and the shared 4 MiB binary file `rand_4mb.bin`.
`dev versus` checks the original byte checksums before measuring. The host checks each
module's output against the expected answer from Blood's `bench/wasm/expected.tsv`, folded
once for every requested turn with the same seed on both sides.

Each sample launches a fresh sandboxed Node process, loads the file and module and runs the
kernel in V8. Scale zero includes one turn. The other samples add one or two batches of
turns over the same bytes. Process counters include V8 startup and compilation, and the
size column counts only the module. These measurements compare two Wasm programs on the
same host. They do not measure native instructions emitted by either compiler directly.

- CSV visits raw field lengths and quoting, or validates and counts rows and fields.
- NDJSON decodes five typed fields per record, including escaped strings. The Blaze reader
  uses 8 KiB of scratch space per record, reused across lines.
- Literal search uses leftmost-longest non-overlapping matches. Blood uses Teddy and Blaze
  uses Aho-Corasick, so the row stays separate from the win count.
- BLAKE3 and SHA-256 each process the whole binary file through the public one-shot
  function on every turn. Both modules fold all 32 output bytes using the pinned benchmark's
  position-dependent multiplier. The host verifies the result for the requested turn count.

Run `blaze test compiler/tools/dev/bench/wasm-job` for small non-corpus cases and
`blaze test packages/csv` for the shared scan and table parser.
