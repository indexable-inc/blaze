#!/usr/bin/env bash
set -euo pipefail

# Check the publishable tree, including stale files left by a previous build.
node - "${1:?expected the generated site directory}" <<'JS'
const assert = require('node:assert/strict');
const fs = require('node:fs');
process.chdir(process.argv[2]);
for (const name of ['paper.pdf', 'rfcs', 'rfcs.html']) {
  assert.ok(!fs.existsSync(name), 'retired asset in build: ' + name);
}
const read = file => fs.readFileSync(file, 'utf8');
for (const file of fs.readdirSync('.', {recursive:true})) {
  if (!/\.(html|xml|json)$/.test(file)) continue;
  assert.doesNotMatch(read(file), /(?:^|[\s"'/(])(?:paper\.pdf|rfcs\b)/i, file);
}
assert.match(read('index.html'), /href="\/blaze\/install"/);
assert.ok(read('install.html').includes('https://ix.dev/blaze'));
assert.match(read('sitemap.xml'), /\/blaze\/install<\/loc>/);
assert.ok(JSON.parse(read('search.json')).some(entry => entry.u === '/blaze/install'));
JS
