# blaze site

Served at https://ix.dev/blaze/ as static assets generated 100% by Blaze — zero TypeScript,
zero Bun/Node, zero hand-written `.css`/`.html`/`.flecs` files.

## Architecture

- **`packages/site-gen`** (`#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`
  library + `edition = "blaze-2026.11"` `runtime` CLI):
  - Declares every page, RFC, nav group, citation (`RefEntry`), and film chapter in
    `packages/ecs` (`World`, non-fragmenting `Parent` hierarchy, `Page`/`Rfc` prefabs,
    and typed `Status`/`Cites`/`DependsOn`/`InGroup` relations).
  - Reads [guides](guides/) through [the guide registry](/packages/site-gen/src/world/guides.bl).
    Register each guide there for navigation, search and the sitemap. Separate blocks with blank lines.
    Use fenced examples, flat lists, pipe tables and level two or three headings.
  - Generates every HTML5 page (`index.html`, `charter.html`, `install.html`, `rfcs.html`,
    `rfcs/*.html`, `404.html`, `explore.html`, `graph.html`, `v0.2/index.html`), typed CSS
    stylesheets (`site.css`, `blaze-home.css`, `explore/explore.css`, `graph/graph.css`),
    `search.json`, `sitemap.xml`, and `.gen/{site,build}.json`.
  - Copies static media (`packages/site-web/static/**`), installers (`install.sh`, `install.ps1`), and
    `packages/site-web/paper/blaze.pdf` into `packages/site-web/dist/`.
- **`packages/site-wasm`** (`#![no_std]`, `#![blaze::sans_io]`, `wasm32-unknown-unknown`):
  - Freestanding zero-import WASM client runtime over `blaze-ecs` handling install OS tabs,
    sidebar/drawer state and ranked docs/RFC search.
- **`packages/site-web/static/blaze_shim.js`**:
  - The plain ES2022 loader and DOM patch shim runs without a bundler.

## Build

Run both commands from the repository root. The first fails for now: the compiler builds WebAssembly from one source
file, and the client is a package.

```sh
blaze build packages/site-wasm --target wasm32-unknown-unknown -o packages/site-web/static/blaze_site.wasm
blaze run ./packages/site-gen -- --out packages/site-web/dist --gen packages/site-web/.gen --wasm packages/site-web/static/blaze_site.wasm
```

The generator copies `packages/site-web/static/_headers` to `packages/site-web/dist/_headers`. Check the headers, search, sitemap and installer commands after building
from the repository root.

```sh
cmp packages/site-web/static/_headers packages/site-web/dist/_headers
node packages/site-web/verify-wasm.mjs packages/site-web/dist/blaze_site.wasm packages/site-web/dist
```

The [site workflow](/.github/workflows/site.yaml) builds pushes to `main`
that match its path filters. It also supports manual runs. Pushes and manual runs on `main`
deploy the verified `packages/site-web/dist` artifact to Cloudflare Workers using `packages/site-web/wrangler.jsonc`.
