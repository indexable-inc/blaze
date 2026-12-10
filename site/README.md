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
  - The single minimal plain ES2022 loader & DOM patch shim (~150 lines, zero bundler).

## Build

```sh
blaze build --release --target wasm32-unknown-unknown -p blaze-site-wasm
cp target/wasm32-unknown-unknown/release/blaze_site_wasm.wasm site/static/blaze_site.wasm
blaze run --release -p blaze-site-gen -- --out site/dist --gen site/.gen --wasm site/static/blaze_site.wasm
```

CI (`.github/workflows/site.yaml`) runs this build on every PR and deploys `site/dist` via
Cloudflare Workers static assets (`site/wrangler.jsonc`) on pushes to `main`.
