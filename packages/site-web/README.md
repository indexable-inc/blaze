# blaze site

Served at https://ix.dev/blaze/ as static assets generated 100% by Blaze — zero TypeScript,
zero Bun/Node, zero hand-written `.css`/`.html`/`.flecs` files.

## Architecture

- **`packages/site-gen`** (`#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::limit(io)]`
  library + `edition = "blaze-2026.11"` `runtime` CLI):
  - Declares every page, RFC, nav group, citation (`RefEntry`), and film chapter in
    `packages/ecs` (`World`, non-fragmenting `Parent` hierarchy, `Page`/`Rfc` prefabs,
    and typed `Status`/`Cites`/`DependsOn`/`InGroup` relations).
  - Reads [guides](guides/) through [the guide registry](lib.bl).
    Register each guide there for navigation, search and the sitemap. Separate blocks with blank lines.
    Use fenced examples, flat lists, pipe tables and level two or three headings.
  - Generates every HTML5 page (`index.html`, `charter.html`, `install.html`, `rfcs.html`,
    `rfcs/*.html`, `404.html`, `explore.html`, `graph.html`, `v0.2/index.html`), typed CSS
    stylesheets (`site.css`, `blaze-home.css`, `explore/explore.css`, `graph/graph.css`),
    `search.json`, `sitemap.xml`, and `.gen/{site,build}.json`.
  - Copies static media (`packages/site-web/static/**`), installers (`install.sh`, `install.ps1`), and
    `packages/site-web/paper/blaze.pdf` into `packages/site-web/dist/`.
- **`packages/site-wasm`** (`#![no_std]`, `#![blaze::limit(io)]`, `wasm32-unknown-unknown`):
  - Freestanding zero-import WASM client runtime over `blaze-ecs` handling install OS tabs,
    scoreboard replay, sidebar/drawer state, tooltips, and ranked docs/RFC search.
- **`packages/site-web/static/blaze_shim.js`**:
  - The plain ES2022 loader and DOM patch shim runs without a bundler.

## Build

Run from the repository root. Check the guide registry first, then render the
site in memory with the [discovery check](/packages/site-web/discovery.repl).
It runs the production generator with empty optional assets and checks every
registered guide against its HTML file, the search index and the sitemap.
It needs neither a browser module nor a writable output directory.

```sh
blaze test packages/site-web
blaze eval - < packages/site-web/discovery.repl
```

To include the browser module and publish files to the local output directory, run

```sh
blaze build packages/site-wasm --target wasm32-unknown-unknown -o packages/site-web/static/blaze_site.wasm
blaze run ./packages/site-gen -- --out packages/site-web/dist --gen packages/site-web/.gen --wasm packages/site-web/static/blaze_site.wasm
```

After a successful build, check the generated files. The install instructions and the
edit-to-output benchmark should both appear in search and the sitemap.

```sh
set -e
cmp packages/site-web/static/_headers packages/site-web/dist/_headers
for page in install benchmarks; do
  test -s "packages/site-web/dist/$page.html"
  jq -e --arg path "/blaze/$page" 'any(.[]; .u == $path)' packages/site-web/dist/search.json
  rg -Fq "<loc>https://ix.dev/blaze/$page</loc>" packages/site-web/dist/sitemap.xml
done
```

The [site workflow](/.github/workflows/site.yaml) builds pull requests and pushes to `main`
that match its path filters. It also supports manual runs. Pushes and manual runs on `main`
deploy the verified `packages/site-web/dist` artifact to Cloudflare Workers using `packages/site-web/wrangler.jsonc`.
