// Loads the site's module in this Node, with the exports that static/blaze_shim.js calls. Usage: node packages/site-web/verify-wasm.mjs MODULE.wasm
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
const bytes = readFileSync(process.argv[2]);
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
