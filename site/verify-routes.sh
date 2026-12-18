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
const home = read('index.html');
for (const asset of ['install-help.css', 'install-help.js']) {
  assert.ok(home.includes('"/blaze/' + asset + '"'), 'missing homepage reference to ' + asset);
  assert.ok(fs.statSync(asset).size > 0, 'empty ' + asset);
}
assert.match(home, /href="\/blaze\/install"/);
assert.ok(read('install.html').includes('https://ix.dev/blaze'));
const sitemap = read('sitemap.xml');
const search = JSON.parse(read('search.json'));
for (const url of ['/blaze/install','/blaze/docs/','/blaze/docs/language/','/blaze/docs/how-it-works/']) {
  assert.ok(sitemap.includes('<loc>https://ix.dev' + url + '</loc>'), 'missing sitemap entry ' + url);
  assert.ok(search.some(row => row.u === url), 'missing search entry ' + url);
  if (url.endsWith('/')) {
    const html = read(url.slice('/blaze/'.length) + 'index.html');
    assert.ok(html.includes('href="' + url + '" aria-current="page"'), url);
    const topic = search.find(row => row.u === url);
    for (const [, heading] of html.matchAll(/<h2[^>]*>([^<]+)<\/h2>/g)) {
      assert.ok(topic.x.includes(heading), 'missing heading in search: ' + heading);
    }
    for (const [, name] of html.matchAll(/(?:href|src|srcset)="\/blaze\/([^"?#]+)[^"]*"/g)) {
      assert.ok(fs.existsSync(name), 'missing asset ' + name + ' on ' + url);
    }
  }
}
assert.match(home, /href="\/blaze\/docs\/">Docs<\/a>/);
assert.equal(read('fonts/FiraCode-Regular.woff2').slice(0, 4), 'wOF2');
assert.match(read('fonts/FiraCode-LICENSE.txt'), /SIL OPEN FONT LICENSE/i);
JS
