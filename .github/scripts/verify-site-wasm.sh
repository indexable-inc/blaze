#!/usr/bin/env bash
set -euo pipefail

# Use the runner's WebAssembly engine to check the same ABI as blaze_shim.js.
node - "${1:?expected a site WASM module}" <<'JS'
const assert = require('node:assert/strict');
const bytes = require('node:fs').readFileSync(process.argv[2]);
const mod = new WebAssembly.Module(bytes);
assert.deepEqual(WebAssembly.Module.imports(mod), [], 'site client must be freestanding');
const client = new WebAssembly.Instance(mod, {}).exports;
assert.ok(client.memory instanceof WebAssembly.Memory, 'missing linear memory');
for (const method of ['new', 'free', 'alloc', 'dealloc', 'out_ptr', 'out_len',
                      'dispatch', 'tick', 'load_search', 'query_search']) {
  const name = 'site_wasm_' + method;
  assert.equal(typeof client[name], 'function', 'missing export ' + name);
}
const handle = client.site_wasm_new();
assert.ok(handle, 'site client initialization failed');
client.site_wasm_free(handle);
JS
