# blaze site

Served at https://ix.dev/blaze/ as static assets generated 100% by Blaze — zero TypeScript,
zero Bun/Node, zero hand-written `.css`/`.html`/`.flecs` files.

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
    scoreboard replay, sidebar/drawer state, tooltips, and ranked docs/RFC search.
- **`site/static/blaze_shim.js`**:
  - The plain ES2022 loader and DOM patch shim runs without a bundler.

## Build

Native WebAssembly exports require a single source file. To build the site package, the workflow uses the standalone
ARM64 release `0.20261202.0`. With that release on PATH, run both commands from the repository root.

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
