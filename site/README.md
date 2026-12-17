# blaze site

Blaze generates the pages and styles for https://ix.dev/blaze/ and copies the WebGPU scene
as static assets. The normal site build needs no TypeScript, Bun or Node.

## Architecture

- **`crates/blaze-site-gen`** (`#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`
  library + `edition = "blaze-2026.11"` `bstd` CLI):
  - Declares every page, nav group, citation (`RefEntry`), and film chapter in
    `crates/blaze-ecs` (`World`, non-fragmenting `Parent` hierarchy, `Page` prefab,
    and typed `InGroup` relations).
  - Generates every HTML5 page (`index.html`, `install.html`,
    `404.html`, `explore.html`, `graph.html`, `v0.2/index.html`), typed CSS
    stylesheets (`site.css`, `blaze-home.css`, `explore/explore.css`, `graph/graph.css`),
    `search.json`, `sitemap.xml`, and `.gen/{site,build}.json`.
  - Copies static media (`site/static/**`), brand art (`docs/brand/fire`) and installers
    (`install.sh`, `install.ps1`) into `site/dist/`.
- **`crates/blaze-site-wasm`** (`#![no_std]`, `#![blaze::sans_io]`, `wasm32-unknown-unknown`):
  - Freestanding zero-import WASM client runtime over `blaze-ecs` handling install OS tabs,
    scoreboard replay, sidebar/drawer state, and ranked docs search.
- **`site/static/blaze_shim.js`** loads the client and applies DOM updates.
- **`site/static/js/hero.js`** renders the opening scene and builds its model in a worker.
  It uses `brand/first-fire.sim`, `js/hero-sound.js` and the samples in `sound/`.

## Docs and installer help

The three guides in `crates/blaze-site-gen/src/pages/docs/` have their own HTML,
styles and compiler diagrams. The generator publishes these templates under
`/blaze/docs/`, includes all headings in search and adds each page to the sitemap.
Keep Fira Code and its license together under `site/static/fonts/`.

The homepage loads `site/static/install-help.js` with `install-help.css` from the
generator. When editing an install command, check both rows on both OS tabs.
Hover, focus and tap each part, dismiss with Escape, and confirm that Copy
preserves the command without the prompt. Run `site/verify-routes.sh site/dist`
to catch missing assets, search topics and retired links before publishing.

## Check the opening scene


Serve `site/dist/` at `/blaze/` on localhost. Serve the gzipped `.sim` bytes without a
`Content-Encoding` header because the renderer decompresses them. On a WebGPU desktop with
motion enabled, wait for `figure.print[data-live]`, click the robot to make it jump, then
click open ground to send the fox there. Reload with `?hero-weather=rain&hero-t=44&hero-fire=1`
to check rain and firelight. With reduced motion enabled, check that the still remains visible.

## Verify the renderer assets

The two bundles match the deployed scene byte for byte. From the repository root, run
`shasum -a 256 site/static/js/hero*.js` and compare with these digests.

```text
9e56afcc853dbfa9f6e9a5b8764697a8e7668449bdaa0fdcb45bead49176fed3  site/static/js/hero-sound.js
0c582c2cba30fab9814fa35d4227b8f8f99ce8543fe0d0827d44407bd6639690  site/static/js/hero.js
```

For a source audit, reproduce the historical bundles outside the checkout with Bun 1.4.2.

```sh
audit=$(mktemp -d)
git archive dd5d472f8778bb2c6733a3ad55c829f8b57951da site/client | tar -x -C "$audit"
(cd "$audit/site/client" && bun build --target=browser --minify hero.ts hero-sound.ts --outdir="$audit/js")
cmp "$audit/js/hero.js" site/static/js/hero.js
cmp "$audit/js/hero-sound.js" site/static/js/hero-sound.js
```

For updates, regenerate both files from a reviewed source revision, verify the scene and
sound against the matching simulation record, and update the revision and digests together.

## Build

Run both commands from the repository root.

```sh
blaze build --target wasm32-unknown-unknown -p blaze-site-wasm -o site/static/blaze_site.wasm
blaze run -p blaze-site-gen -- --out site/dist --gen site/.gen --wasm site/static/blaze_site.wasm
```

The generator copies `site/static/_headers` to `site/dist/_headers`. Verify the copy and check for stale routes with Node 22 or newer after building
from the repository root.

```sh
cmp site/static/_headers site/dist/_headers
site/verify-routes.sh site/dist
```

The [site workflow](../.github/workflows/site.yaml) builds pull requests and pushes to `main`
that match its path filters. It also supports manual runs. Pushes and manual runs on `main`
deploy the verified `site/dist` artifact to Cloudflare Workers using `site/wrangler.jsonc`.

## Preview and verify a release

From the repository root, serve the candidate at the production path on the Mac.
The preview directory and symlink can be reused after rebuilding.

```sh
mkdir -p site/.gen/preview
ln -sfn ../../dist site/.gen/preview/blaze
ruby -run -e httpd -- -b 127.0.0.1 -p 4863 "$PWD/site/.gen/preview"
```

Open http://127.0.0.1:4863/blaze/ at desktop and phone widths. Check the
endorsement under the wordmark, the install guide and the 1, 10 and 100 agent
examples. Compare the published files with the candidate from another shell.

```sh
curl -fsSL -A Mozilla/5.0 -H 'Accept: text/html' https://ix.dev/blaze/ | rg 'Can your builds keep up'
curl -fsSL https://ix.dev/blaze/blaze-home.css | cmp - site/dist/blaze-home.css
curl -fsSL https://ix.dev/blaze/ | cmp - site/dist/install.sh
```

The last command checks the installer without running it. The production Worker
serves an installer to curl and a page to browsers. A static preview cannot test
that routing. Preserve the Worker and its bindings when publishing asset changes.

## Preserve the production Worker

The tracked Wrangler configuration describes static assets only. The live Worker
also handles browser and installer routing, version selection, release metadata
and events. Deploying the static configuration alone can replace those handlers.
Before publishing, compare the candidate with the active Worker version and
preserve its entry point, routes, asset binding, V1 service binding, R2 bindings,
rate limit and secrets. Keep a rollback version. The local staging files under
`site/.gen/` are ignored and may be absent or stale.

The Worker strips the `/blaze` mount before serving assets. Keep its explicit redirects
in sync with `site/static/_redirects`. The old Paper HTML paths redirect to Docs,
including the query string. Leave the PDF and RFC routes retired.

For the legacy homepage the Worker adds the Docs link to `nav.bar-links` and
loads both installer help assets in the head. It routes `/docs/*`, the guide fonts
and art, `/install-help.js` and `/install-help.css` to current assets. Change the V1
HTML ETag suffix when changing these injections to avoid stale markup.

The legacy homepage and installer use the V1 service. The active Worker filters
retired links from that homepage and serves current docs, search and sitemap
for both versions. Verify the default and `bz_site=v1` cookie variants after
publishing. Check browser navigation, installer responses, `latest.json` and
the HTTP status of retired routes. Leave the legacy service intact.
