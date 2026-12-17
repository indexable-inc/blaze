# blaze site

Blaze generates the pages and styles for https://ix.dev/blaze/ and copies the WebGPU scene
as static assets. The normal site build needs no TypeScript, Bun or Node.

## Architecture

- **`crates/blaze-site-gen`** (`#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`
  library + `edition = "blaze-2026.11"` `bstd` CLI):
  - Declares every page, RFC, nav group, citation (`RefEntry`), and film chapter in
    `crates/blaze-ecs` (`World`, non-fragmenting `Parent` hierarchy, `Page`/`Rfc` prefabs,
    and typed `Status`/`Cites`/`DependsOn`/`InGroup` relations).
  - Generates every HTML5 page (`index.html`, `charter.html`, `install.html`, `rfcs.html`,
    `rfcs/*.html`, `404.html`, `explore.html`, `graph.html`, `v0.2/index.html`), typed CSS
    stylesheets (`site.css`, `blaze-home.css`, `explore/explore.css`, `graph/graph.css`),
    `search.json`, `sitemap.xml`, and `.gen/{site,build}.json`.
  - Copies static media (`site/static/**`), installers (`install.sh`, `install.ps1`), and
    `docs/paper/blaze.pdf` into `site/dist/`.
- **`crates/blaze-site-wasm`** (`#![no_std]`, `#![blaze::sans_io]`, `wasm32-unknown-unknown`):
  - Freestanding zero-import WASM client runtime over `blaze-ecs` handling install OS tabs,
    scoreboard replay, sidebar/drawer state, and ranked docs/RFC search.
- **`site/static/blaze_shim.js`** loads the client and applies DOM updates.
- **`site/static/js/hero.js`** renders the opening scene and builds its model in a worker.
  It uses `brand/first-fire.sim`, `js/hero-sound.js` and the samples in `sound/`.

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

The generator copies `site/static/_headers` to `site/dist/_headers`. Verify the copy after building
from the repository root.

```sh
cmp site/static/_headers site/dist/_headers
```

The [site workflow](../.github/workflows/site.yaml) builds pull requests and pushes to `main`
that match its path filters. It also supports manual runs. Pushes and manual runs on `main`
deploy the verified `site/dist` artifact to Cloudflare Workers using `site/wrangler.jsonc`.
