// Identical host for both import-free modules. Payloads and byte counts
// come from the pinned Blood release's bench/wasm/expected.tsv.
import {readFileSync} from "node:fs";

// Exit one is a legitimate answer for some native tools. A failed module,
// fixture or fold is always a failed step, even on the timed repetitions.
process.on("uncaughtException", error => {
  console.error(error);
  process.exitCode = 2;
});

const expected = new Map([
  ["csv_parse",   [881124, 13248063396657084256n]],
  ["csv_count",   [881124, 17577162451458092539n]],
  ["regex_teddy", [4670098, 16875476589529824599n]],
  ["json_ndjson", [6143230, 1914450096090144537n]],
  ["blake3_4mb",  [4194304, 10519852384278614064n]],
  ["sha256_4mb",  [4194304, 4850105615561900680n]],
]);

const [moduleFile, name, turns, input] = process.argv.slice(2);
const [length, payload] = expected.get(name);
const n = Number(turns);
if (!Number.isInteger(n) || n <= 0 || n > 0xffffffff) throw Error("invalid repetition count");
const bytes = readFileSync(input);
if (bytes.length !== length) throw Error("unexpected fixture length");
const mod = new WebAssembly.Module(readFileSync(moduleFile));
if (WebAssembly.Module.imports(mod).length) throw Error("unexpected Wasm imports");
const w = new WebAssembly.Instance(mod, {}).exports;
const ptr = w.bench_alloc ? w.bench_alloc(length) : w.blood_alloc(length, 16);
if (!ptr) throw Error("cannot allocate input");
new Uint8Array(w.memory.buffer, ptr, length).set(bytes);

// Use the same nonzero seed for both modules. The start measurement always
// invokes the kernel once so compilation and reading the entire file are included.
const seed = 0x6a31;
const result = BigInt.asUintN(64, w["b_bench_" + name](ptr, length, seed, n));
let want = 0n;
for (let i = 0; i < n; i++) {
  want = BigInt.asUintN(64, want * 0x100000001b3n ^ payload ^ BigInt(seed) ^ BigInt(i));
}
if (result !== want) throw Error(`${name} produced ${result}, expected ${want} after ${n} turns`);
console.log(result.toString());
