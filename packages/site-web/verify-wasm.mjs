// Loads the site's module in this Node, with the exports that static/blaze_shim.js calls. Usage: node packages/site-web/verify-wasm.mjs MODULE.wasm [DIST]
import assert from 'node:assert/strict';
import { readFileSync, readdirSync } from 'node:fs';
const bytes = readFileSync(process.argv[2]);
const mod = new WebAssembly.Module(bytes);
assert.deepEqual(WebAssembly.Module.imports(mod), [], 'site client must be freestanding');
const client = new WebAssembly.Instance(mod, {}).exports;
assert.ok(client.memory instanceof WebAssembly.Memory, 'missing linear memory');
for (const method of ['new', 'free', 'alloc', 'dealloc', 'out_ptr', 'out_len',
                      'dispatch', 'load_search', 'query_search']) {
  const name = 'site_wasm_' + method;
  assert.equal(typeof client[name], 'function', 'missing export ' + name);
}
const handle = client.site_wasm_new();
assert.ok(handle, 'site client initialization failed');
if (process.argv[3]) verifySite(process.argv[3]);
client.site_wasm_free(handle);

function invoke(method, text, ...prefix) {
  const data = Buffer.from(text);
  const ptr = client.site_wasm_alloc(handle, data.length) >>> 0;
  assert.ok(ptr, 'could not allocate input');
  try {
    new Uint8Array(client.memory.buffer, ptr, data.length).set(data);
    assert.equal(method(handle, ...prefix, ptr, data.length), 0);
    const start = client.site_wasm_out_ptr(handle) >>> 0;
    const size = client.site_wasm_out_len(handle) >>> 0;
    return Buffer.from(client.memory.buffer, start, size).toString();
  } finally {
    client.site_wasm_dealloc(handle, ptr, data.length);
  }
}

function verifySite(dist) {
  const read = name => readFileSync(dist + '/' + name, 'utf8');
  const home = read('index.html');
  const install = read('install.html');
  const sitemap = read('sitemap.xml');
  const json = read('search.json');
  const entries = JSON.parse(json);
  invoke(client.site_wasm_load_search, json);
  for (const file of readdirSync(new URL('./guides/', import.meta.url))) {
    if (!file.endsWith('.md')) continue;
    const name = file.slice(0, -3);
    const path = '/blaze/' + name;
    const entry = entries.find(row => row.u === path);
    assert.ok(entry?.t, 'missing search entry for ' + path);
    const results = invoke(client.site_wasm_query_search, entry.t);
    assert.ok(results.includes('href="' + path + '"'), 'search cannot find ' + path);
    assert.ok(sitemap.includes('<loc>https://ix.dev' + path + '</loc>'), 'missing sitemap entry for ' + path);
    assert.ok(install.includes('href="' + path + '"'), 'missing navigation for ' + path);
    assert.ok(read(name + '.html').includes('<main'), 'missing guide body for ' + path);
  }
  assert.ok(home.includes('href="/blaze/benchmarks"'), 'missing benchmark method');
  assert.ok(home.includes('<details class="install-help"><summary>'), 'missing installer explanation');
  assert.ok(!home.includes('class="score"'), 'keep the benchmark table in its guide');
  for (const os of ['windows', 'unix']) {
    const [patch] = JSON.parse(invoke(client.site_wasm_dispatch, os, 1));
    assert.equal(patch.a, os);
    assert.ok(patch.b && home.includes('data-cmd="' + patch.b + '"'), 'home command differs for ' + os);
    assert.ok(install.includes('data-copy="' + patch.b + '"'), 'guide command differs for ' + os);
  }
}
