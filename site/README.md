# blaze site

https://ix.dev/blaze/ (where it is served and how: [Hosting](#hosting-ixdevblaze)). Every page is a [Flecs](https://github.com/SanderMertens/flecs) script. A Rust renderer
(`renderer/`, compiled to wasm) turns them into HTML at build time; every page is static. TS is the host around it:
the build, a small Cloudflare Worker (redirects, the base path, `/latest.json`, the installer for curl, headers), and
the browser scripts.

## Architecture: Rust core, TS host

```
content/*.flecs ─┬─ gen/tree.ts (flecs-doc.wasm) ── bake: highlight.js ───────────────────────────┐
                 └──────────────────────────────────────────── site-snapshot.wasm ◀────────────────┘
                                                            │ snapshot (.gen/site.cbor)
                                                            ▼
                 gen/build.ts ── site.wasm ──▶ dist/*.html (every page)
```

- `renderer/`: the renderer, in Rust (`renderer/README.md`). `core` turns a snapshot of the site into one page's HTML; it is sans-IO. Two wasm modules with a small C ABI and no imports:
  `site.wasm` (the renderer) and `site-snapshot.wasm` (the content scripts run in Flecs, compiled in, to the snapshot;
  build time only). Both are platform-independent build outputs, never checked in.
- `gen/build.ts`: the build, under Bun, with no native code. It runs the scripts under `flecs/flecs-doc.wasm` to bake
  what the renderer leaves to TS (highlighted code), gets the snapshot from `site-snapshot.wasm`,
  renders every page with `site.wasm` into `dist/`, bundles `client/*.ts`, concatenates `styles/` and copies `static/`.
  Each build empties `dist/` and `.gen/` first. For the worker it writes `.gen/site.json` (where the site is served)
  and `.gen/build.json` (`assets`, a hash of the client scripts and styles); `.gen/site.cbor` is the snapshot, for
  `renderer/serve`. `gen/site-wasm.ts` is the host side of both modules (about 100 lines).
- `worker/`: the Worker (below).
- `content/*.flecs`: the pages. `schema.flecs` defines the element types (`P`, `Li`, `Code`, `Section`, `Issue`, ...),
  the relationships (`Status`, `Cites`, `DependsOn`) and the page prefabs (`Page`, `Rfc`); `refs.flecs` the
  references pages cite. An entity's path is its URL: `site.rfcs.capabilities` is `/rfcs/capabilities`.
- `flecs/`: Flecs compiled to wasm (`flecs-doc.wasm`, checked in; `python3 flecs/build.py <flecs checkout>` rebuilds it
  with zig). The build's bake step and the editor's `.flecs` type checking (`content/tsconfig.json`) read the scripts
  with it.
- `content/nav.flecs`: the sidebar's groups (`Group`, `Icon`) and outside links. A page joins one with `Nav` and
  `(InGroup, nav.x)`; `renderer/core/src/side.rs` draws the sidebar, crumb, pager and outline from them, in the ix
  docs' layout.
- `client/`: browser scripts (the sidebar's folds, drawer, search over `dist/search.json`, outline and the top line's
  button that shuts it in `side.ts`; the course and its player, the charts' tooltips, copy buttons; `home.ts` for `/` and `charter.ts` for
  `/charter`, the two pages `gen/home.ts` writes, see "Home page and charter"). `nav.ts` is the client router: a click on a link to
  another page fetches it (fetched ahead on hover) and swaps only the page column, the head's tags and the sidebar's
  open row, without a load, as the ix docs move between pages; anything unexpected falls back to a plain load. Each
  page script sets itself up through `client/lib/page.ts` `onPage`, again after every swap and undone before the
  next.

The flecs skill (`.agents/skills/flecs/`) has the script syntax and its traps.

### The wasm modules: build outputs, fetched

CI builds both modules on every run of the `site` workflow and uploads them as the `site-renderer` artifact. The build
looks for them in `renderer/target/site/` (or `SITE_WASM_DIR`) and, when they are missing, prints how to get them. A
machine without the Rust toolchain fetches them; changing `renderer/` itself means building them where Rust builds
run (an ix VM, CI) and fetching from there:

```
uv run --script renderer/fetch.py                                 # the latest green CI run: this branch, else main
uv run --script renderer/fetch.py --scp HOST:DIR [--port 9999]    # DIR = renderer/target/site of a build.py run
uv run --script renderer/build.py                                 # with the Rust toolchain, clang and wasm-opt
```

## Code graph (`/graph`)

`graph/`: a standalone page, not a Flecs page: blaze's symbols and their relations (from `blaze index`; a hand-made
sample until then) as a live force-directed graph on WebGPU. `gen/build.ts` builds it into `dist/graph.html` and
`dist/graph/`; the worker sends it a CSP that lets it compile its layout simulation's wasm. `graph/README.md` has the
rest, `graph/schema.ts` the file format.

## Commands

```
bun install
uv run --script renderer/fetch.py   # once, and again when renderer/ changes
bun run build    # dist/ and .gen/ in about 150 ms
bun run check    # tsc over worker/, client/, gen/ and content/
bun run check:wgsl  # every film shader module and pipeline compiled in headless Chrome (the Mac; about 4 s)
bun scripts/hero-nav-check.ts   # the home scene's robot and fox: 30 simulated minutes x 4 seeds, about 50 s
bun scripts/commit-hunks.ts -m "msg" <file>[:marker...|@from-to,...|=target]  # commit only your hunks in a tree other lanes edit (--dry lists; =target needs --on <rev it was made on>)
bun scripts/tree-lost.ts [--commits n] [file...]  # committed work the shared working files have lost (a stale whole-file write); commit-hunks refuses such a file; restore with git merge-file
git config merge.collide-baseline.driver "bun site/scripts/collide-baseline-merge.ts %O %A %B"  # once per clone: scripts/hero-collide-baseline.json then merges entry by entry (site/.gitattributes) in rebases, merges and commit-hunks
bun scripts/pictures.ts          # fails naming each picture from the scene that is stale (site-ship re-renders them)
bun scripts/commit-check.ts --bare --run "<cmd>"   # one command (a check) on HEAD as committed, past other lanes' half-written files; --commit <rev> for another
bun scripts/commit-check.ts --commit <rev> --hero  # build, check, check:hero on an archive of one commit, past other lanes' edits (--all: every check:hero step, timed, failures listed at the end)
bun scripts/hero-palm-check.ts [1-5] [1800]  # the robot's first crumb on each seed, whether the tit takes it, and why none came earlier (Robot.palmNo; about 30 s; in check:hero)
bun scripts/hero-palm-check.ts --why 5       # one seed's first crumb: the plan (RobotSpell.plan) beside what the tit's check sees each half second it is out
bun scripts/igniter-bank.ts      # static/sound/igniter.wav, the scene's gas igniter, cut from two CC0 recordings (static/sound/igniter-LICENSE.txt)
bun scripts/thorn-bank.ts        # static/sound/thorn.wav, the fox's yelp and whimper in the thorn scene, cut from two CC0 fox recordings (static/sound/thorn-LICENSE.txt)
bun scripts/squirrel-bank.ts     # static/sound/squirrel.wav, the squirrel's chatter, scold and nut, cut from two CC0 recordings (static/sound/squirrel-LICENSE.txt)
bun scripts/igniter-measure.ts --fetch  # twenty CC0 recordings of real igniters re-fetched and measured: the range hero-sound-render.ts holds the scene's to
bun run dev      # wrangler dev: rebuilds on change
bun run deploy   # build + wrangler deploy
bun scripts/heavy.ts             # who holds the Mac's three heavy slots now
bun scripts/heavy-check.ts       # proves the slots and the tree lock (six at once, kill -9, nested), a few seconds
```

**Heavy runs queue: at most three at once on this Mac.** commit-check (one slot for its whole run), site-ship (one for
its build and checks), `pictures.ts --render`, hero-shot, og-video and the hero checks (hero-nav-check,
hero-collide-check, hero-reach-check, hero-trample-check, hero-bird-check, hero-palm-check) each take one of three Mac-wide slots (`scripts/heavy.ts`,
lock files under `~/.cache/blaze-site-heavy`), across every lane and checkout; with all three held, a run waits and
says every 30 s `waiting for slot (held by: <label> [pid], ...)`. So a check may sit for minutes before it starts:
that is the queue, not a hang. What a holder runs (commit-check's `check:hero`, pictures.ts's hero-shot) uses its
parent's slot, found by pid among its ancestors, so nesting never waits for a fourth. A slot is an flock, so a holder
that dies, even by `kill -9`, frees it at once. A new heavy script takes one with `await heavyProcess('<name>')` at
its top (or `await heavy('<label>', fn)` around a stretch). Writing into a checkout has its own one-writer lock,
`exclusive(treeLock(dir), ...)`: site-ship holds the preview checkout's for its whole run and `pictures.ts --render`
its tree's, so two lanes no longer render into the preview checkout at once ("inputs ... changed while rendering").
Lanes share this Mac: stop a run by its own pid or task, never `pkill -f <pattern>`, which kills every lane's matching
check (one did, and every collide ratchet running then died with exit 143).

## Two versions (the redesign is the default)

Since 2026-12-05 two workers answer https://ix.dev/blaze (`worker/versions.ts` has the rule, `wrangler.jsonc` the
routes):

- `ra-jit`: the site as it was deployed that morning (version b6d233d1-1e55-4766-9010-af9e0749c071). It keeps the
  old hosts. **Do not redeploy it**: it was built from work that was never committed, so that deployment is the only
  copy of that site. It was the default until 2026-12-05 17:30 PST; now a visitor gets it only by asking for it.
- `blaze-site`: this tree, on the zone route `ix.dev/blaze*` (moved from `ra-jit` with `scripts/site-route.ts`). It
  passes a visitor who asked for the previous site (`?site=v1`) to `ra-jit` through the `V1` service binding, unchanged but for one thing:
  the film's entry ("Watch blaze work") is taken out of that site's home page on the way (`v1` in `worker/index.ts`).

| Address | What it does |
|---|---|
| `https://ix.dev/blaze/?site=v1` | sets the cookie `bz_site=v1` (30 days) and shows the previous site from then on |
| `https://ix.dev/blaze/?site=next` | clears the cookie: back to the default, this tree |

To ship, use `bun scripts/site-ship.ts [--commit <rev>]`: it deploys one commit (never the working tree, so
unfinished edits cannot go out), first re-rendering from that commit any picture from the scene that is stale for it
and committing them on it (the commit that ships; `scripts/pictures.ts`), checks what link previews get before it deploys
(`scripts/preview-check.ts`, below), checks the live page in Chrome and the curl installer, rolls `blaze-site` back if the
check fails, then lands its changes on main (three-way, keeping what others changed there) by PR and admin merge (`--no-land` to skip, `--smoke-only` to only
check). `bun run deploy` deploys `blaze-site` from the working tree, unchecked.

`bun scripts/preview-check.ts` (about 10 s, after `bun gen/build.ts`) serves the built dist/ in `wrangler dev` and checks
what a link preview gets: each preview fetcher's user agent (iMessage, Facebook, X, Discord, Slack, WhatsApp,
Telegram, LinkedIn), asking for anything, gets the page with og:video naming og.mp4 at `?v=` its digest; curl and
wget get install.sh; og.mp4 answers a range with a 206 and one past its end with a 416; Apple's LinkPresentation
(`scripts/lp-probe.swift`, what Messages builds previews with) downloads the video. It then plants two bugs in a copy
of the worker (ranges off, the preview-fetcher rule off) and fails unless the checks catch both. The public
validators need the deployed page: discord.com/developers/embeds, Facebook's Sharing Debugger, LinkedIn's Post
Inspector. Messages keeps a preview per conversation: after a deploy, paste the page with a new query (`?v=2`).

Check it after a deploy:

```
bun scripts/versions-check.ts                                  # the rule, without a worker
curl -s -H 'Accept: text/html' https://ix.dev/blaze/ | rg -o '<title>[^<]*'                              # the default: this tree's title
curl -s -H 'Accept: text/html' -H 'Cookie: bz_site=v1' https://ix.dev/blaze/ | rg -o '<title>[^<]*'     # the previous site's
curl -fsSL https://ix.dev/blaze | head -3                      # the installer, from this tree
bun scripts/site-route.ts                                      # which worker the route is on
```

Putting every visitor back on `ra-jit` alone, in one call: `bun scripts/site-route.ts ra-jit` (and `blaze-site` to
come back). Never `wrangler delete` the worker that holds the route. Making the previous site the default again: `DEFAULT = 'v1'` in `worker/versions.ts`, then `bun run deploy`. To try the switch locally, run a
stand-in worker named `ra-jit` under `wrangler dev` and this one with `--local-upstream ix.dev`.

The rest of this section describes `ra-jit`'s routes, which `blaze-site` takes over when the two versions end.

## Hosting (ix.dev/blaze)

The site is the Cloudflare Worker `blaze` (account Indexable). `.github/workflows/site.yaml` deploys it on a push
to main once the repo secrets `CLOUDFLARE_API_TOKEN` and `CLOUDFLARE_ACCOUNT_ID` are set (the token needs Workers
Scripts and Workers Routes edit on the account and the ix.dev zone, and Workers R2 Storage edit for the bucket
below); until then it only builds, and the site is
deployed by hand from an up-to-date main, logged in with `wrangler login`:

```
cd site && uv run --script renderer/fetch.py && bunx wrangler deploy
```

(`wrangler deploy` runs the build itself.) The worker serves `/latest.json` (docs/release.md, "latest.json") from the
R2 bucket `blaze-releases` (binding `RELEASES`), which the release workflows write with their own secret `CLOUDFLARE_R2_API_TOKEN` (an R2 API token with Object Read &
Write on `blaze-releases` alone); the bucket is made once by hand, `bunx wrangler r2 bucket create blaze-releases`,
before the first deploy that binds it. The move to ix.dev/blaze was deployed that way on 2026-10-27 (version
2f7138f1-5ae3-42cf-b417-8538770f446e); nothing was changed in the Cloudflare dashboard or API by hand.

It is reached three ways, all declared in `wrangler.jsonc` `routes`, so `wrangler deploy` creates them:

- `ix.dev/blaze*`: a zone route on ix.dev. The rest of ix.dev (its `ix.dev/*` route to the `ix-web` worker, DNS,
  the other routes) is terraform in indexable-inc/ix (`nix/terraform/cloudflare`); Cloudflare picks the most specific
  route, so this one wins over `ix.dev/*` without touching that config. It ends in `*` because a pattern without one
  does not match a URL with a query.
- `blaze.ix.dev` (the old home) and `blaze.ix.dev`: Workers custom domains (Cloudflare makes their DNS records and
  certificates). The worker answers every request on them with a 301 (308 for a non-GET, which keeps a form post) to
  the same path and query under https://ix.dev/blaze.

`/blaze` itself is a 301 to `/blaze/`. The origin and base are `Served` on `site` in `content/site.flecs`: the
renderer prefixes every link and asset with the base and writes the canonical and `og:` tags from the
origin; the build writes `.gen/site.json` (for the worker) and `dist/sitemap.xml`, and copies `site/install.sh`
to `dist/install.sh` (https://ix.dev/blaze/install.sh, and https://ix.dev/blaze/ itself for a client that doesn't
ask for HTML, so `curl -fsSL https://ix.dev/blaze | sh` installs). To move the site again, change `Served` and the routes.

## RFCs

An RFC is a file in `content/rfcs/`: an instance of the `Rfc` prefab under `site.rfcs`.

## Worker (`worker/`)

`worker/index.ts` is the Worker entry (plain `export default { fetch }`). `assets.run_worker_first` is `true`, so
every request reaches the worker: `base.ts` `enter` redirects other hosts and strips the base (`/blaze`) from the
path; then `/usage` is a 301 to `/` (its content moved into the home lesson), `/` for a client that doesn't ask for
HTML is `install.sh`, `/latest.json` comes from the RELEASES bucket, and anything else goes to `env.ASSETS`, which
serves `dist/` (built by `bun gen/build.ts`, laid out without the base). A missing page gets `dist/404.html`. Since
every response comes from the worker, a `_headers` file would not apply: `http.ts` `assetHeaders` sets the CSP
(`csp.ts`), nosniff, the referrer policy and `x-blaze-assets` (the client router swaps a page in only when it was built
with the same scripts and styles, so after a deploy an open tab's next click is a load).

- `base.ts`: where the site is served (`Served` on `site` in `content/site.flecs`, written by the build to
  `.gen/site.json`), `outer` (a site path as the browser sees it) and the redirects from the old hosts.
- `http.ts`: plain responses and the asset headers. `env.ts`: the `Env` type.

The worker imports `.gen/` (written by the build), so build before `wrangler dev` or `deploy` (both run the build
themselves):

```
bun gen/build.ts
bunx wrangler dev
bunx tsc --noEmit -p tsconfig.json                         # type-checks worker/ only
```

Run one `wrangler dev` per checkout. Each one rebuilds `dist/` on every change, so two of them watching the same tree
write it at once and a build fails (`No such file or directory: writing chunk`) or serves a half-written script. A
second agent or script points at the running one (`--url http://localhost:<port>/blaze/`).

## Home page and charter (`/`, `/charter`)

Both are written by `gen/home.ts` (`renderHomeHtml`, `renderCharterHtml`), not by the renderer, and load one sheet,
`dist/blaze-home.css` (`styles/fonts.css` then `styles/home.css`). They are the manual and menus of an isometric
pixel-art game about an overgrown world of old machines: English only; a title screen in the scene, a scoreboard, a
manual with pieces of the world as its art, and an ending in the scene's night. Type: Inter at weight 800, tight, for
the page's headlines and titles; Departure Mono (one subset file, `styles/fonts.css` has the subset command; set it
only at whole multiples of 11 px) for the logo, numbers and HUD labels only; Inter for running text, Berkeley Mono for
code; and over the scene Jersey 10 and Jersey 15 (SIL OFL, `static/fonts/Jersey-LICENSE.txt`), pixel faces set on the
scene's pixel grid (next point).

- **Two themes, no switch:** the page below the opening follows `prefers-color-scheme` with CSS alone. Every colour
  is a token on `:root` (the head of `styles/home.css`): light is the warm off-white of an old terminal's casing with
  a green-black ink; dark is the clearing at night (`--page` is the scene's `--night`, `#121713`, so the opening runs
  into the page without an edge), cream ink, the plates as lit panels, the fire colours as accents. The class
  `.machine` (the opening, the scoreboard's screen, the ending, the home footer) re-declares the light tokens on
  itself: those are objects in the world and look the same in both themes. A new colour goes in as a token with both
  values, never as a literal in a rule. `/`'s root is `--night` in both themes (a rubber-band scroll past either end
  shows the dark it meets); the charter's root is its page colour.
- **`/` from the top:** the scene `figure.print[data-hero]` edge to edge (a still, `static/brand/first-fire*.webp`,
  and over it the hero lane's WebGPU canvas: `client/home.ts` imports the module `data-hero` names once the figure is
  on screen and the browser has WebGPU, and calls its default export `mount(figure)`; a failure leaves the still and
  one console warning) as the game's **title screen**, the words real HTML in the scene with no scrim: the logo top
  left with a plate saying who is behind it, the links as chips top right, and a column at the right with the title
  card at its top (the `h1` and the sentence) and the dock at its foot (the install console and the three ways in).
  - **The words are made of the scene's pixels.** `--art` on `.hero` is the scene's art pixel in CSS px (what
    `artPxFor` in `client/lib/hero/mount.ts` gives: media queries repeat it for the usual screen densities; 1 px in
    the phone frame). The headline is Jersey 10 with one of its pixels `--k` art pixels (`--title-px`; font size
    56/3 of that, lines 16 title pixels apart); the sentence and the menu are Jersey 10 with one font pixel to the art
    pixel (28 px at 2x) or, at 1x and on phones, Jersey 15 at 27 px (one font pixel to the device pixel). Set these
    faces at no other sizes. Each letter has a ring one art pixel wide and a hard drop (`--title-cast`,
    `--text-cast`) in place of a scrim; the scene lane keeps the forest behind the words dark at every hour
    (`FRAMES[..].quiet` in mount.ts). In the narrower frames (1100 px and under) brighter things come behind the
    words, and a soft shade no larger than them is added (`--veil`).
  - **The words sit in the scene's light:** mount.ts writes `--scene-light` (0..1) and `--scene-warm` (0..1) on
    `.hero`; `--title-ink` and `--title-shade` mix from them (cooler and dimmer at night and in a storm, warm by the
    fire, a lift in a flash). Both have defaults in the sheet for the still.
  - **The console** (`renderConsole`, also in the ending) is the scene's terminal brought forward: a beige bezel, the
    glass with the command in phosphor green and a block cursor, Copy as a key beside it, and on the bezel's foot one
    link with the power light, the repository and a counter window with its stars (`.gh-card`). Pressing the
    opening's Copy also dispatches `hero-copy` (a `CustomEvent`, not bubbling, no detail) on `figure.print`: the
    scene's robot types the line and the fire catches.
  - **The menu** (`nav.paths`): the cursor (`path-on`) stands at one choice; pointing or focusing moves it, Up and
    Down move it while the focus is in the menu, Enter follows the link.
  - **Sound:** no plate on the scene. `button.print-sound` (`soundKey`; the hero lane's `ear.ts` binds every one on
    the page and writes `aria-pressed`) stands twice: the last key of the side rail (1180 px and wider) and a chip in
    the top row (narrower); the sheet shows one, and only while the scene is live. Icon only, with the page's tooltip
    (`data-tip="sound"`). The first click or tap on the scene still starts the sound.
  - At 820 px and under the headline lies over the scene's top and the sentence, console and menu stand on the dark
    below it.

  Then, in `div.page`:
  - **the scoreboard** (`section#proof`, `renderScoreboard`): the edit-and-rebuild measurements (`SPEED_ROWS`,
    `SPEED_NOTE` in `gen/home.ts`; measured numbers only), read in three steps. Largest, the claim across all
    projects: the smallest and largest multiple among the rows, computed at build time ("19× to 83× faster rebuilds
    than cargo"; never typed in). Then the projects as equal rows (`button[data-pick]`, each carrying its numbers as
    data attributes): name, what it is, both bars on the board's one scale (the track is the longest build), cargo's
    time, blaze's time as the row's large figure, the multiple. No row is marked in the markup. Last the replay:
    pressing a row marks it and replays its rebuild inside it, and "Run it" (`button[data-run]`, in the strip under
    the rows) replays the marked row; `client/home.ts` grows each bar at a constant rate from the clock for exactly
    as long as that build took and ends on the strings the page was built with. `SPEED_FIRST` (the best-known
    project) replays once on its own when the rows come into view (`AUTO_RUN` in `client/home.ts`); under reduced
    motion a press only marks the row and "Run it" is hidden; without the script the board is the finished state.
    Footnote 1 (`#note-1`, marked on the board's label) is directly under it;
  - **what people are saying** (`section.community`): one row of cards that drifts; arrows (`button[data-mq]`), a
    mouse's drag, a finger or the wheel move it;
  - **the manual**: its contents (`#views`, seven keys in a dark tray) and five entries on one grid (words in five
    columns, figure in seven): `instant`, `drop-in`, `why`, `disk`, `opt-in`, each headed by its number, a HUD
    label and seven pips, with its figure as a pixel-bordered `figure.plate` set into the foot of a piece of the
    world (`renderArt`: `static/brand/world/<name>-day.webp`, and `-night.webp` in the dark theme through
    `<picture media>`);
  - **coming next** (`section#next`): `verified` and `gpu` as two dashed cards with half-drawn art and a
    today/next list, marked "Not ready";
  - the film's entry, off for now: `FILM_ENTRY` in `gen/home.ts` is `false`, which leaves the entry in the page
    with `hidden` (the player, the film JSON and `#watch` keep working); `true` shows it again.
  Then **the ending** (`section.ending#install`): the scene lane's night still
  (`static/brand/first-fire-night*.webp`) edge to edge carrying "Install blaze", the same console and the founder's
  note (`#sign`), and the footer on the same night.
- **Pictures from the scene, never stale:** the opening's and the ending's stills (`hero-shot.ts --brand`), the
  manual's art (`world-art.ts`: each a closer look at one thing in the scene, by day and by firelight) and
  `static/og.png`, the 1200x630 link preview (the night still, the logo and the headline in the page's faces; keep
  og-card.ts's `HEADLINE` the same as the page's) and `static/og.mp4`, the same card over a seamless loop of 5 to 8 s of
  the scene (`scripts/og-video.ts`, which ranks the stretches the story closes best and renders them in turn until
  one's loop point passes; `--seams` lists them: `og:video` on the home page, its URL `?v=` its bytes' digest, played inline by
  iMessage, Discord and Facebook; X, Slack, WhatsApp and LinkedIn show og.png; the worker answers its range requests,
  which Safari needs, with a 206). Their recipes are one table, `PICTURES` in `scripts/pictures.ts`;
  the generators record each picture in `scripts/pictures.json` with the digest of exactly its inputs (the files the
  bundle of `client/hero.ts` reads, the shot scripts, its recipe; for og the fonts, the logo and the night still's
  bytes) and the bytes it made. `bun scripts/pictures.ts` (first in `check:hero`) fails naming each picture whose
  inputs changed since, and why; site-ship re-renders those from the commit it ships and commits them before it
  deploys (`--pictures-only` does only that), so a picture on the site is always of the scene it ships with. All 17
  take about 35 to 50 s and only the stale ones are rendered; the same inputs give the same bytes. Render only from a
  commit (site-ship does): a render in the working tree takes in other lanes' half-written hero files, and
  `record` refuses one whose inputs moved while it ran.
- **Parts drawn once:** the pixel drawings (flame, check, cross, sprout, play, star) are symbols and the dither three
  patterns in one hidden `<svg>` (`renderDefs`), each written as rows of characters, one per pixel (`pixelPaths`);
  borders, bevels, keys and rules are CSS. No inline style or script (strict CSP).
- **Motion** is in steps and off under reduced motion: the prompt's cursor blinks, the flame cycles its colours;
  `client/home.ts` puts `live` on `<html>` and `in` on each `[data-reveal]` element when it scrolls into view (a
  rule steps in); the scoreboard's replay and the quotes' drift are described above. Without the script, or with
  reduced motion, everything is simply there. The scene itself plays under reduced motion too (see the next section).

`bun scripts/page-shot.ts [--path /charter] [--sizes desktop,wide,tablet,phone] [--out <dir>] [--tiles] [--scale 1]
[--scheme light|dark] [--reduced] [--no-gpu] [--arm a] [--clip '<selector>'] [--contrast '<selector>'] [--cast]
[--flash] [--jpeg]`
shoots a page in headless Chrome at 1440x900, 1920x1080, 1024x768 and 390x844 (or any window, `--sizes 768x1024,320x640`): the first viewport
(`<name>-<size>-top`), the full page after a walk down it (`-full`) and, with `--tiles`, every viewport as it looks
scrolled there (`-tile-NN`; a tile or a `--clip` is shot once the animations that end have ended, so a rule or bar
is never caught halfway). It prints, per size, console errors, `overflowX` and the elements that stick out sideways,
`smallTargets` (links and buttons under 44 px in a touch window), `heroLive` and the fonts that loaded. `--scheme`
asks for that colour scheme and puts it in the file names (`home-desktop-dark-full`): shoot both. With
`--contrast '.page'` it also walks that element a screen at a time and measures every text in it against the pixels
really behind it (a picture, a scrim, a plate), marking any under 4.5:1 (expect only the cards cut by the quotes'
faded edges, text for screen readers, and the half-drawn numerals of "Coming next"); run it for `.page` and
`.ending` in both schemes. The opening changes with its hour and weather, so measure `.hero` at noon, at night, in
a storm and under lightning: `--path '/?hero-t=8'`, `'/?hero-t=45'`, `'/?hero-t=8&hero-weather=storm'`, and
`--flash --path '/?hero-weather=storm&hero-seed=1&hero-t=19'` (`--flash` stops every animation frame the moment the
scene's light jumps, so the picture and the measure are of the stroke; that seed has a near one at second 24). The
measure takes a text's own `text-shadow` off, so the title screen's ringed letters are judged against the bare scene;
`--cast` keeps it. When another lane's half-edited hero is built into the shared `dist/`, the page
stays a still and the numbers are the still's: the tool then prints a WARNING line on stderr before the summary
(`heroStill: true`, `heroLive: false`). It needs
the site served (`bunx wrangler dev --port 8799 --local`, or `--url`) and Google Chrome. Run it after any change to
`gen/home.ts`, `styles/home.css` or `client/home.ts`, and look at every size.

## Opening scene: "First fire" (`client/hero.ts`)

The picture at the top of `/` is a small WebGPU rasteriser of its own (no film renderer, no Flecs), finished as pixel
art. `client/hero.ts` default-exports `mount(figure): { stop() }`; `client/home.ts` imports it for
`figure.print[data-hero]`, and it draws on `canvas.print-live` over the still, sets `data-live` on the figure after the
first frame, pauses off screen and in a hidden tab, and stops quietly on device loss. It plays for everyone with
WebGPU (no `prefers-reduced-motion` gate; under it the weather is calm, `Spell.calm`: no lightning flash and no bolt,
the scene only darkens a little after a stroke, and the thunder still sounds; `?hero-calm=1` shows it).

Start-up: the still is the page's first picture (`gen/home.ts` `stillFirst`: preloaded at high priority, the phone's
or the wide one by the `<picture>`'s own media query) and hero.js is preloaded with the page (`modulepreload`). The
live scene then starts three things at once (`mount.ts`): the model's meshes and the air's solve in a worker running
hero.js itself (`modelwork.ts`, the buffers moved back), the GPU's adapter, device and pipelines (`Engine.create`
takes the model as a promise and waits for it last), and the story walked to the still's second on the page's thread
in 25 ms slices (`story.ts` `walk`). Its first frame is the still's second and step (`Math.round`, as the still), the
wind's slow swing starts from the still's way (`sky.ts` `Spell.turn`), and the still is enlarged unsmoothed
(`image-rendering: pixelated`, as the live picture's art pixels are), so the swap shows nothing. `scripts/hero-startup-check.ts` measures it (first hero paint, first frame, moving; desktop
and a throttled phone, cold and warm), holds budgets, the causes and the swap's pixel diff, and fails on its plants.

- `client/lib/hero/world.ts`: the clearing as procedural meshes (slabs, the furnace-engine, cabinets, catwalk,
  terminal, props, cables, trees); `actors.ts`: the robot, the fox, two birds, on bones; `plants.ts`: instanced grass,
  ferns, flowers, leaves, ivy, and the cards (fire, sparks, moths, dust, steam); `scene.ts` joins them into one model
  from one seed.
- `world.ts` is also the one place solid things are placed: `SOLIDS` (every footprint a walker goes round), `WALK`,
  `solidAt`, `PUDDLES`. The meshes are built from the same lists, so the two cannot drift; say so in the shared log
  when one moves.
- `sky.ts`: the hour and the weather, whoever is in the scene. `envAt(t)`: where the sun or the moon stands (it moves
  every frame, and the shadow map is fitted again each frame), its colour, the sky's, the shafts through the canopy,
  the hung wire's sway; `ambient(frame, t)`: the bones the world owns (`WORLD_BONE`, 24 and 25).
- Weather (`sky.ts`): `weatherAt(t, spell)` gives one `Weather` (cloud, rain, wet, pool, wind, fog, mist, gloom,
  strike, flash) that the light (`envAt`), the shaders (uniforms `wx`, `wx2`), the story (`input.weather`) and the
  sound (`frame.weather`) all read. A visit starts fair (as the still is) and its seed picks patterns of `SPELL`
  seconds: fair, breezy, or a shower that builds, falls, eases and dries. `gloom` is how dark the weather makes it on
  top of the hour: nothing in drizzle and light rain, a third in a shower, all of it in a storm (one shower in seven),
  which by day is a deep blue-grey and by night near black, so that the firebox, the lamps and the screen do the
  lighting (`lightOn`: the firebox's light is shadowed by the big boxes and the two walkers, `fireShade`).
  Lightning is an event: `Strike { at, bearing, distance, strength, strokes }` on `Weather.strike` (`strikesAt`
  lists a storm cell's strokes ahead; storms have them, and now and then a heavy shower has far ones); the light, the
  thunder (distance / 343 s late, sound.ts `thunder`: a crack near, a roll far) and whoever flinches read the same
  one. Strikes come 8 to 25 s apart, sometimes in a run 5 s apart (`GAP`, never less). Each has return strokes
  (`lightOf`: each a flicker, 55 to 100 ms apart, then an afterglow), two mostly and never more than three in a
  second (`FLASH_CAP`, WCAG 2.3.1). Its light (`envAt`) is a cold blue-white key from the stroke's bearing with
  hard shadows away from it; wet stone glints, the pools and the door's glass catch it, and the clouds are lit from
  inside (the far wood's haze, the sky in the water). A stroke nearer than `BOLT_FAR` (2.6 km) also draws its bolt
  (`Weather.bolt`; shaders.wgsl.ts `boltAt`): a branching channel of pixel bands in the far wood at the top left
  (the one place the picture shows past the clearing, engine.ts `boltPlace`), white core, blue halo; a farther one is
  sheet lightning only. A second or two after a near one the sky opens (`Weather.pour`, `pourOf`): for a few seconds
  more and bigger drops fall and the rain's beds swell (up to 2 LU in the mix), reduced motion or not.
  In hard rain (a shower or a storm, once the ground is wet; never drizzle) the old taped splice on the live cable at
  the cabinets' foot (world.ts `PLACES.splice`, two strands of copper out of it) fizzes now and then: `Weather.fizz`
  (sky.ts `fizzesAt`: one in about 22 s of a shower, 50 s of a storm, never within 4 s of a stroke, a quarter of them
  twice). Each crack is a blue-white burst above white for three frames, its light on the cabinets, the cables and the
  water's rim for two, and a spray of blue points in short falling arcs, gone in half a second (story.ts); then a puff
  of steam. It is heard from the joint: a snap, an arc's buzz at about the mains' rate, a sizzle (sound.ts `fizz`).
  The fox near it flinches (behave.ts `Sim.fizzAt`) and the robot, if free, looks over. Under reduced motion only
  the steam and the sound. hero-flash-check counts the brightest double fizz too.
  Rain is drawn from one set of drops (COMMON, "The rain's drops"): each falls at 5 to 9 m/s plus the wind of the
  gust field the grass uses, in columns scattered through eight slabs of depth; `compose` draws the streaks (hidden
  by what stands before them, none under the roof map `ROOF` or across glowing glass) and `landing` draws what
  each does where it ends: crown, rebound drop and rings on water, specks on stone, a spatter on iron and wood.
  Wet stone and the pools are in `solidF`; the pools mirror the scene (`compose`, off on phones).
  Glass is one material with a level per kind (world.ts `GLASS`, `GLASS_KINDS`; the shader's `glassHere` and
  `glassAt`): the firebox door (thick, sooted at the top, two fixed highlight streaks and a pale rim; behind it
  is a fire in a box, `fireBox`, traced along the eye's look: two crossed split logs (angular charred blocks,
  burning orange along their undersides and cracks) on a grate in a bed of coals that beat slowly (ash where it
  is cool), one fire standing up off them (`fireShape`: a body narrowing into three tips, licks that travel up it
  and pieces that come away at the tips; its bands are the same shape again smaller on the same foot, red, orange,
  yellow and a white heart low in the middle; a darker, wider copy behind it for depth), and the box's firebrick
  back and left walls bathed in its light in three steps, warm orange near it, darker at the corners;
  the level `lit 0` sets the flames' height and the light, so a fire that is out shows only the glass. It is seen
  through a bore `DOOR_BORE` deep in the door's iron, so the bore's wall cuts it on the low left and the box past the bore's edge is in shadow; the glass's surface goes over it: under a streak or the rim less of the fire comes through;
  the fire's light leaves by the glass, so the door's ring, its bolts and the face round it get little of it), the gauges (domed covers: a dot and an arc over the needle), the terminal's
  tube, the lamps (frosted), the tape unit's window, the robot's visor and the dead hardware (dusty). Each reflects
  at most `reflect` (0.15), weighted to grazing looks, of what the pools see: the sky, the ground, the lamps, the
  fire in front of it, and the robot or the fox standing close. In rain all of it beads; the door and the
  `MAT.glass` panes also run.
  `?hero-weather=rain|drizzle|storm|clearing|fog|clear`, `?hero-seed=n`, `?hero-t=seconds` and `?hero-fire=1`
  (the firebox lit from the start) hold a state on the page; `hero-shot.ts --fire` does the last for a still.
- Above white (HDR): on a screen that matches `(dynamic-range: high)` the canvas is configured `rgba16float` with
  `toneMapping: { mode: 'extended' }` (Chrome 129+; used only when `getConfiguration()` says the mode was kept), and
  `presentF` lifts what the scene marks hot (colour target alpha: the fire's core and coals, sparks and embers, a
  lamp's glass, the screen's letters) up to `HDR.fire` (4) times white, and a lightning bolt's core up to `HDR.bolt`
  (8) times (shaders.wgsl.ts `HDR`, the one place to change them). On a `(color-gamut: p3)` screen it asks for a
  `display-p3` canvas first (and converts to it). Below white the numbers are the SDR picture's, so a screen without
  the range shows the same frame clipped at white, and the bolt as its palest palette colour.
  `?hero-hdr=1` forces it on (if the browser keeps the mode), `?hero-hdr=0` off, `?hero-hdr=map` marks the lift in
  magenta and `?hero-hdr=sim` dims the rest so white stands for the peak (for screens and captures without the
  range); `hero-shot.ts --hdr map|sim` does the same for a still. The figure says which it got in `data-hdr`.
- What turns and flickers is drawn as an eye sees it, not as a camera samples it (client/lib/hero/motion.ts): every
  phase is a closed-form function of the scene's clock (identical at 30, 60 and 120 fps); the tape reels are drawn by
  the shader (`MAT.reel`, `Frame.spin`) smeared along their arc over `EYE` (1/15 s), so fast they are an even ring
  with a slow drift, never a wagon-wheel beat; anything the story steps 12 times a second stays under `STEP_HZ`
  (4 Hz), and the fire's brightness is one signal, `flicker`, for its flame, its light, its image and its sound.
- `bun run check:wgsl` compiles the film's and the hero's WGSL in headless Chrome (scripts/hero-wgsl-check.ts for
  the four hero modules: each error with its module, line and the line of shaders.wgsl.ts it came from).
- Judging it on the page (a built site served somewhere, `HERO_PAGE=<its home url>`): `bun scripts/hero-page-shots.ts
  <outdir> <name> '<query>' <click x,y or -> <seconds...>` screenshots the page at 1440x900 at those seconds after the
  scene went live (with the walkers, optionally after a click); `bun scripts/hero-page-burst.ts <outdir> <name>
  '<query>' <from> <to>` lists every drawn frame's mean luminance (whole, left, right) and the page's `--scene-light`
  and `--scene-warm` between two seconds: a lightning flash's shape and the flash-safety margin are read from it.
- The quiet side (`FRAMES[..].quiet`, `View.quiet`, the shader's `quietAt`): where the page's words lie over the
  picture (right of 57% of the wide one, the top of the tall one) the wood stands in deep shade: little light, no
  bright thing, no flying card, less sway. The page reads the scene's light from `--scene-light` and `--scene-warm`
  (0..1), which `mount.ts` sets on the nearest `.hero` a few times a second.
- Water (`world.ts` `POOLS`, `water.ts`): the pad's hollows are one list, drawn by the shader (`poolDeep`) and known
  to everything else through `water.ts`: `poolAt(x, z, pool)` (depth, more than 0 is under water), `inWater`, `fillOf`
  (two hollows never dry, the rest fill in `order` as `Weather.pool` rises), `shelterAt(x, y, z)` and
  `rainAt(x, y, z, weather)` (the rain that reaches a place under the catwalk, the machine and the crowns), `landAt`
  (what a falling drop hits). Standing water is a true mirror: the engine draws the scene a second time turned over
  about `FLOOR` (`clipOf`, `sunk`; grass left out; scissored to the water's box) into `mirCol`, and compose reads it
  at the same pixel, pushed whole art pixels by rain rings, the walkers' rings (`Frame.rings`, from `wade` in
  `mount.ts`) and the wind's chop; wet stone gets a faint smear of it. Phones skip the second pass and show sky and
  lamps only (`Model.mirror`).
- Rain on things: each plant instance carries how open to the sky it is (the fraction of its kind, baked from
  `shelterAt`); a leaf's water is a hash of its own number on the GPU, not kept state (`leafLoad`: it fills, hangs
  lower and darker with a bead at its tip, dumps and springs back; `strike`: a quick dip when a drop hits). Card kinds
  7, 8, 9 are a drop, its splash (a ring on water, a crown on stone) and a petal (it falls as `Weather.petals` rises,
  lies on the stone, floats in the hollows). Upright faces get running drops (`solidF`), flagstones a sparkle of
  bursting drops, the joints glints running to the nearest hollow (`runTo`). `gustWide` in `wind.ts` is the CPU twin
  of the shader's gust.
- Finding things to look at: `scripts/hero-shot.ts --where flower --near x,y,z` prints the nearest plants of a kind
  (grass, fern, stem, flower, crown, ivy, falling, dripper, ivy-dripper).
- Looking closely (`scripts/hero-shot.ts`): `--no-walkers` leaves the robot and the fox out of a still, and
  `--size 1440x900 --art 2` is the page's scale. Also: `--at x,y,z` centres `--zoom` on a point of the world; `--leaf-dump x,y,z`
  names the dripping leaf nearest a point and the second it next dumps (`water.ts` `leafDump`, the twin of the
  shader's leaf clock, which is plain arithmetic on the leaf's number so that the two agree).
- The day dial: the leftmost gauge on the firebox (`DAY_DIAL`) has a pale face with a sun mark, a dark part with a
  moon mark, and a needle on the world's bone that goes once round in a day (noon straight up). No clock on the page.
- The camera glides: `viewFor` moves the camera by whole art pixels (the scene is always drawn on the world's
  art-pixel grid, one art pixel larger than the canvas, and the dither is laid on that grid), and `present` slides
  the picture by the rest in whole device pixels.
- Wind (shaders): every rate is fixed and slow and neighbours share their phase; a gust (`gustWide`, a front crossing
  the clearing) changes how far things lean, never how fast they beat. A rate that follows the gust makes phases
  race: that was the leaves "shaking like crazy". `ear.ts` keeps a TypeScript twin of the gust for the sound.
- One wind (`client/lib/hero/wind.ts`): the gust field is a function of place, scene time and the weather's wind
  (fronts at 2.7 m/s every 19 m, near-calm lulls between). The CPU twin (`gustWide`, `windHere(x, z, t, wind, dir)` for
  a character: direction, gust, push, seconds since the front) and the WGSL (`WIND_WGSL`: `gustAt`, `gustCrown`,
  `frontAt`) are generated from one table. Everything that moves in the wind reads it, each at its own lag: grass and
  leaves turn pale under a front (`Plant.sheen`), the lamp shade and wire swing, falling leaves, motes, embers and
  smoke take the gust they were born in (so nothing drifts back upwind in a lull), the flame leans, flattens and
  gutters then stands up in the lull (`draught`/`gutter`, also the door's light). Card kinds 10 (a drawn wind line
  with a curl that rides a front; none in fog or the mirror) and 11 (dust off the dry path) and seeds (kind 6, strength
  under 1) make the wind visible. `composeF` grades the mood (`g.mood`: gloom, relief, fog hush, night): colour drains
  and cools away from the fire, the fire's surroundings stay warm, a storm flattens what is far, clearing comes back
  warmer and richer, fog is hushed.
- Trampled grass (`trample.ts`, `trample.wgsl.ts`): where the fox, the robot or anything with a hull goes through
  the grass, the ferns and the flowers' stems, they bend away from its real shape (legs, chest, belly, the sweeping
  tail; the robot's wheels and shoes) and part round it; where one lies they are pressed flat; when it goes they
  spring back over about a second, each a little after its neighbour, the wind still in them; lain on three seconds or
  more (`TRAMPLE_NEST`), they rise slowly over half a minute, so a flattened nest stays where the fox slept. The
  bodies are the collision lane's capsules (`hull.ts` `hullFit`), posed on the CPU each frame (`Trample.frame`, about
  a hundred capsules) and handed to the GPU, which does all the work on the plants: a compute pass (`trampleStep`, before
  the shadow pass, one thread a rooted plant) solves each one's least bend out of every capsule along its drawn ribbon
  (middle line, edges, a flower's head) and steps its spring and memory; `plant`'s vertex stage then bends it, lays
  what is flat on the ground as the ground goes, and puts each vertex out of any capsule it is still in (the shorter
  way: sideways, or down onto the ground). Why per-blade state and not a pushed-grass texture: a field is sampled at
  a few centimetres, coarser than a paw or a robot's shoe, so blades stand through thin legs or bend round where a leg
  is not; it cannot say which way each blade must go (two legs either side of one), and its decay is the field's, not
  the blade's, so no stagger and no nest that rises blade by blade. Per-blade it is two vec4s a rooted plant (112k in
  the wide picture: 3.6 MB) and exact. hero-trample-check holds it to that.

  **trample and Apple's GPUs.** hero-trample-check --quick failed about one run in five on the same tree (a held
  blade at a bend of about 1.8 let go to 0 in one frame: nap pops up to 2.5 rad/frame² against 0.06, meadow 1.7,
  robot 1.3), while clean runs were byte for byte the same. The fault: on an M5 Max under Chrome's Metal, the same
  `trampleStep` with the same state and bodies now and then gave another answer for a few plants, grass blades only,
  in runs of neighbouring indices (one SIMD group), in one copy of the step and not in a second run beside it; more
  often when the GPU was busy or hot. No read out of bounds or of anything unwritten (a flag buffer stayed 0), no
  race inside the dispatch (one thread a plant, its own two vec4s), no write left over between frames. What it
  shared: a variable set on the pass a loop broke out on (`hi = t; break;` in the two searches), or set just before
  a branch's end, read as it was before by some lanes. Run three times a frame and compared on the GPU, HEAD gave
  219 differing plants in six runs; the decision's `||` made a `|` of two values, 3; with no break (a `found` flag
  the loop tests) and mem written once after every branch has joined, 0. Alternated in one hot hour with three
  heavy jobs busy, HEAD differed on 10 to 48 plants in each of ten runs (294 in all), the new shape on none in ten
  (none in sixteen in the day). So `trampleStep` is written that way, with a comment, and `Engine.probe` runs the step twice a
  frame, the second on a copy of the state, and throws on any plant the two answers differ on, naming the GPU and
  what each answer did: every check that asks the picture (all the hero checks) is the detector now. The rest of
  the site's WGSL had the same shape three times, all in the film's per-pixel marches (`objects.wgsl.ts`'s device
  and object march, `sky.wgsl.ts`'s ground shadow): worked out again each frame and kept nowhere, wrong there is
  one pixel for one frame, so they stay until a frame shows one. The wind's carry and the motes' step out of a
  solid (`flow.ts`) break at the top of a pass with nothing set, not the shape. `bun run check:wgsl` fails on a new
  one (`scripts/wgsl-break.ts`), the film's three named in `KNOWN_BREAKS`.
- `story.ts`: the frame (every bone, light and card) at a second, `at(t, input)`: a thin shell over the simulation in
  `behave.ts`, which it steps to that second (60 steps a second; a clock that goes backwards starts it again, so a
  still is the same on every machine). Two clocks: the day (`DAY`, 72 s) and the fire story (`S`, 16 s: the robot's
  key, the fox's tail on the terminal, the spark down the cable, the firebox, arms up, the tail fluffed), which
  starts each dusk (`STORY_AT`, once both stand on their marks) and on a press of the terminal or the fox.
  `STILL_TIME` is the second the stills show, and where the live picture starts. `cues(from, to)` gives the sound its
  footfalls, keys, yawns, shakes and splashes.
- Footprints: `Sim.print` (`behave.ts`) keeps the last `PRINTS` / 2 of each walker (64 in all, `world.ts`) in two rings, so the fox's quick paws never push the robot's trail out, one each time the robot
  sets a shoe down while walking and the fox a fore paw (x, z, when, and a code of kind, how well the ground took it,
  the heading and the foot). `printTake` says how well: the mud and bare earth best, the trodden way as far as it is bare, the
  slabs' dust a little less, never grass, machines or water. The frame carries them (`Frame.prints`, uniform
  `prints`) and the shader presses them into the ground and slab tops (`printsAt`, `printed`: the ground's own
  colour a little darker and greyer, darker when wet, strong enough to read at home zoom, still never a stain). Each maker's trail
  is its own at a glance: the robot's boot is a machine's stamp, three straight tread bars and a separate square heel
  block, set `ROBOT_PRINT.out` outward of each foot so the two lines stand wide apart (mirrored for the right foot,
  code bit 12); the fox's paw is an oval pad and four toes (two ahead of two) with claw nicks, `FOX_PRINT.scale` times
  life size, laid on its walk line (a fox's hind paw lands in its fore paw's print) at least `FOX_PRINT.gap` apart, so
  its trail is a neat single-file row (both in `world.ts`). Each
  lasts about 30 s on dry ground and 60 s in mud or after rain (rain falling washes them sooner), whole for the first
  half and then fading smoothly away; each walker's newest two dozen are drawn, the last few paler toward the end. No sound or puff of their own.
- The two who live there (`nav.ts`, `gait.ts`, `rig.ts`, `behave.ts`, `actors.ts`):
  - `nav.ts`: where a body can go. A 10 cm grid over `WALK` with every footprint of `SOLIDS` grown by the walker's
    radius; A* on it, then the path pulled straight; `clear()` is the exact test the mover asks before every step, so
    a walker never stands in anything whatever the grid thought. The other walker is a disc to plan round; the
    hollows that hold water now (`POOLS`, `fillOf`) are discs the fox prefers to go round. `Grid.reachable` gives the
    nearest open cell to a point that can be walked to (open is not reachable: there are pockets among the crates),
    `Grid.refuge` the nearest cell that satisfies a test. A path's two ends are snapped into one such stretch of open
    cells (`Grid.roomAt`): a fox stood close against the stack, whose nearest open cells were a pocket between its feet,
    had no way anywhere.
  - `gait.ts`: feet. A foot is planted at a place in the world and stays there until its turn to step (`Stepper`);
    the step's phase advances with the ground covered, so feet match the ground at any speed. The robot waddles
    (`WADDLE`); the fox walks in four beats and trots in diagonal pairs (`foxGait`). `Spring` gives everything that
    follows (head, ears, tail, aerial, arms) its lag and settle.
  - `rig.ts`: the bones (`ABONE`) from a pose: two-bone legs to the planted feet (folded flat when it lies), chest
    and hips that tip separately over the leg that carries them, a neck that keeps the head level, a tail of three
    lengths with a short link round each joint (`TAIL_LINK`) so that it curves. `tailTo` bends the tail so its tip
    lands on a point (the terminal's button).
  - `behave.ts`: what they do. `Mover` follows a path with turning arcs, slowing for corners and stopping short of
    anything in the way; each of the two runs a routine (a generator, one step a tick) that a press, the weather or
    the story can interrupt. Places are named in `SPOTS`, each with a way to face. The robot types, checks the gauge
    at dawn, lifts the kettle's lid (its hand on it: `ARM_LID`), steps back from the terminal when the spark leaves
    it, and powers down left of the firebox door at night; before a walk its head goes first and it gathers itself
    (`windUp`), and it rocks once on stopping. The fox follows it, sits by it, watches the butterfly (and once in a
    while pounces), noses about, makes way when the robot's path crosses it, and sleeps curled before the fire (by
    the stove if that place is taken or wet). Where each waits out a shower is found, not named: `Sim.dryPlace` asks
    the world's `shelterAt` for the best-sheltered stone it can reach that is not in a hollow and does not hide the
    fire's mirror image (`hidesFire`: from this camera a reflection lies straight below its source, so a body in the
    door's column covers it). Under heavy cloud the post's lamp comes on as at dusk (`Sim.gloom`, on above 0.66 cover,
    off below 0.5). Wind leans ears, tail and aerial, each by the wind where it stands (`Sim.windOn`, wind.ts
    `windHere`: the grass's own fronts): the aerial bobs on in a gust and the robot leans into it; in a hard gust the
    fox squints, lays its ears flat, tucks its tail and its tail's fur ruffles. The robot's arms: a two-bone solve
    with the elbow out and a little back (`body.ts` `elbowAt`, `armClear`), held out of its own head and barrel by
    their places after every give, so a raised arm goes up and out, never through the head. An act of the hands is
    done toward the eye: the barrel turns on its feet up to 40 degrees (the shorter way with both hands, the way that
    brings the acting hand round with one), and with both hands up it turns its feet first, to no more than 43 degrees
    from the eye; thinking with its back to the eye, its hand goes to its head's side rather than its chin, which
    the head hides from behind (`ARM_TEMPLE`). The typing is a typist's
    (`typedKey`): words at six to eight keys a second, a pause at each space,
    a longer one after each line's Enter, the odd hesitation; the hands' taps and the key sounds read the same
    schedule. The fox's eyes are warm brown with an amber lower rim and one pale catchlight; it blinks every 3 to 7
    s (a slow blink when settled), shuts them asleep, half shuts them in rain and in a hard gust, and softens them
    sitting by the robot. It does not sit, lie or curl where a paw would rest on a lump (`pawsRest`), nor bow its
    chest onto one. The pointer draws their eyes; a press
    on either gets a reaction; a press on open ground sends the fox to look.
  - The desk: the keyboard lies squarely before the screen and the whole desk is turned (`DESK_YAW` in `world.ts`,
    points given in its frame by `onDesk`), so the robot types with its back part turned to the eye, both hands on
    the key tops (`ARM_KEYS`, by search over the rig). Its face shows in the pauses: `glance` turns its head to the
    fox (at its right hand, `SPOTS.beside`), toward the eye, to the fire or the kettle, tipped, and back to the
    screen. The typing place covers the fire's image in the pool, so while the fire burns over standing water
    (`Sim.mirror`) it keeps a step back (`SPOTS.back`); `Walker.open` refuses any place in the image then, and one
    caught standing in it moves out (`clearMirror`).
  - Storms (`Sim.storm`: hard rain and a gale): with the fire lit both go to it (`stormPart`: the robot left of the
    door, the fox down at the door's near side on stone the full pool leaves dry, `SPOTS.hearthDry`), the fox
    shivers, the robot wipes its face plate (`ARM_WIPE`), both look up at a flash; a fire that would die down in a
    storm is kept in, and an unlit one is a reason to light it (the story starts once). In plain rain they keep the
    tree's shelter, with the same shiver and wipe now and then.
  - The page's Copy button dispatches `hero-copy` on the figure (`mount.ts`): `SimInput.copied` starts the fire story
    as a press on the terminal does; with a story running or the fire burning the fire flickers up (`Sim.stoked`)
    and the robot looks toward the reader and nods (`ack`), where it was when called, unless no stand would be
    chosen there (`Walker.open`: crossing the fire's image), which it leaves first (`clearMirror`).
  - Scenes (`SceneName`: `pet`, `comfort`, `greet`, `sleep`, `tailFire`): small acted moments the two play
    together, chosen by `Sim.direct` from mood, time of day and weather, never the same twice running, between their
    routines and never across the story (`SCENE_ROOM`: one starts only with room for it, and for the robot's walk back
    to its keys, before the gather). `pet`:
    the robot types, the fox comes, sits close, begs, nudges its leg; it stops, looks down, turns and strokes its head
    (the fox leans in, eyes shut, ears flat), a scratch behind the ear, back to the keys. `comfort`: the fox lies
    sad a few steps off (of a morning after a night apart by the dead fire, likelier in rain; on a rainy night), sighs; the robot notices, comes, crouches
    and lays a hand on its back (bent over it in rain) and the fox presses up into it. `greet`: of a morning after a
    night apart, the fox runs up, its back end wagging, and gets a pat. `sleep`: at night by the robot's place, the
    robot settles, the fox curls against its feet, a goodnight touch, both asleep till morning (the robot rises,
    stretches, the fox sleeps in a moment longer). `tailFire` (rare: once a visit at most, dry nights only): the
    fox's tail sets a tuft alight (`Sim.blaze`: small flames, smoke, embers, story.ts cards), it jumps back; the
    robot starts, waddles to the kettle, pours it on (splash, hiss, steam; a scorch decal fades over a minute), and
    pats the sheepish fox. A hand on the fox is IK'd to its head or back as it moves (`Sim.touch`) and
    lands on the fur, never into it (`HAND_ON` off its parts, where the fox's lean a step later meets it). Each beat is a `SimEvent` of kind `scene` (`Beat`: `fox_beg`, `pet_stroke`,
    `fox_sigh`, `comfort_touch`, `tail_ignite`, `douse`, ...), read with story.ts `cues(from, to)` like every
    other event; the fox's act and sound timings are in `foxacts.ts`. `hero-timeline.ts --scenes` lists them;
    `--scene pet@330` (there and in hero-shot) asks for one from that second on.
  - A bird out of reach (`Fox.birdPart`, chosen by `Sim.direct` twice a second like a scene, `Fox.birdWanted`:
    a few times an hour, never two within ten minutes, by day and dry): a bird sits on its perch (`PLACES.perches`:
    the wire, the rail), the fox stops dead at the sight of it (`excited`: ears up, tail high and going), creeps
    under it, low (`creep`), and springs up at it twice (`rearUp`: the weight back onto the haunches, a quick
    lunge up off the hind legs with the fore legs reaching up and out at it, rig.ts `FoxPose.rear`, `REAR_PITCH`,
    `REAR_REACH`, swiping the air by turns, `paw`; the head and neck stretched up, a pause at the top, a drop back
    onto the fore paws; the tail out low behind as a counterweight); at the second the bird, unbothered, hops a
    little along its perch or flutters up and settles (`Sim.stirBird`, a birds.ts `BirdMove`, and back home some
    seconds later) and the robot's head comes round to it; one more `hopeful` look up, then it sits staring up
    (`gazeUp`, the tail swishing) or trots off. It is begun only when the whole of it fits (the bird sits on till
    it is stirred, the robot is free, the story is far enough off), and nothing cuts it off: the robot stops where
    it is and keeps still, watching (`Robot.watchBird`, till `Sim.birdHold`), and no scene starts. Its moments
    are `fox` events (`excited`; `rear` and `hop` at each spring), the bird's a `bird` event (`hop` or
    `flutter`); the timings are foxacts.ts `EXCITED`, `BIRD_CREEP`, `REAR`, `HOPEFUL`. `--scene bird@600`
    (hero-timeline, hero-shot, hero-collide-check) asks for one at the first moment it fits from that second on.
  - A bird on the ground (`Fox.stalkPart`, chosen by `Sim.direct` twice a second like a scene, `Fox.stalkWanted`:
    by day, the fox free and awake, no scene or quiet spell, a robin or tit on its feet on the ground, birds.ts
    `groundBirds`, at most `STALK.far` metres off, `STALK.gap` seconds after the last; its own draws, `Sim.stalkR`):
    round to it and down low (`stalk`: bent legs, chest and hips a quarter lower than stood and held so through every
    freeze, the head level and thrust at it, the tail low but for its twitching tip), creeping slowly (`STALK.creep`,
    each paw half the cycle in the air, `STALK.duty`) while the bird's head is down, it is behind the bird, the bird runs, or the fox is still over
    `STALK.wary` times its flight distance off; frozen mid-step with a fore paw eased up (`freeze`) while it stands looking its way. At the edge of the bird's flight distance (`birdFid`, shorter for a fox low
    and stalking, `Fox.seen`) the chest goes lower still and the haunches up and wiggle (`shimmy`; the bird going
    meanwhile sets the dash off at once, or, gone about its own business, leaves it stood looking), then the dash (`dash`, bounds `STALK.bound` long at up
    to `STALK.burst` m/s, a `MoverCfg.burst`); the Sim flushes the bird, and still near it the fox snaps up after it
    (`snap`), skids (`skid`), and huffs (`huff`) or sits staring up. A bird that looks up while the fox is too near goes
    early; one that goes about its own business leaves it stood looking. Nothing else starts while it stalks
    (`Fox.stalkOn`), and no palm is held out. The timings are foxacts.ts `STALK`; `--scene forage@300,stalk@300`
    brings the robin down to the lawn and asks for a stalk from that second on (the robin must be at home).
  - The robot's quiet spells (`Robot.spellPart`, chosen by `Sim.direct` like a scene, `Robot.spellWanted`; about
    two an hour, at least ten minutes apart, `SPELL`): `still`, it settles where it stands and holds still, its
    breath and the sway of its weight slower and smaller (`stillK`, its sway's clock held back by `calmLag`, so nothing jumps);
    `palm`, it holds a crumb out on its open palm for a bird (`CRUMB`; where it stands, a step back from the desk
    if it is at it, or if the tit's way down is not clear there the nearest open spot within `CRUMB.near` metres
    from which it is), the head turned to it and tipped, the palm a pale cup rolled in toward it with the crumb in it (world.ts
    `BONE.crumb`, from `Robot.crumb`). The crumb only when the tit could come (`Robot.palmAt`, the one home for it):
    at a spot clear of the fox (`SPELL.clear` from where it is and where its way ends; awake and not roaming,
    `CRUMB.fox` past the tit's flight distance at ease, the fox keeping back that far from the robot while it walks there
    and holds the crumb out instead of following it, `Sim.palmKeep`; from a fox asleep it steps away), and at some second once it has walked there (by the way round) and settled with the crumb out, the tit about (birds.ts `birdAbout`: sat, not
    off on its daily trip, which the visit gives up) and its way down clear (birds.ts `robotVisitFlight`) to about
    where the crumb will be (`CRUMB.reach`, as measured on the untwisted body, turned by the twist that shows the palm to the eye, `showTwist`; with
    `CRUMB.arm` room for the arm); such moments are few
    and short (a few an hour), so it is held out in every one from `CRUMB.first` seconds in and `SPELL.gap` past
    the last crumb held out (a still spell does not put it off; a walk to it cut short waits `CRUMB.retry`), and
    held at least till the tit could have come (its planned flight down and the pecks, `PALM_AFTER`); once out, it is held on
    till the tit could come to the palm as it really is (`Sim.palmTitBy`, the same way-down test `Sim.stepTrust` makes on
    `Sim.palmVisit`, asked every `TRUST_ASK`), not past the gathering. Nothing else starts while it walks and turns to it
    (`Robot.spellComing`). It turns to face the tit's perch first (the palm out to its side, on the eye's side), and the
    tit comes to every crumb it may. Only by day, dry, free of the story and scenes (but for the fox's lie-in after a
    night's sleep, once the robot is up: `Sim.direct` asks then, the mornings being short), with time for the shortest before the gathering
    (the spell cut short to fit), with the fox not after
    a bird (`Fox.stalking`) and (a still spell) over `SPELL.clear` metres off; the fox within `SPELL.stay` calls it off, the arm lowered as
    slowly as at its end. Planned whole as it begins (`Sim.robotSpell`): birds read `Sim.robotStill(t)` (settled,
    `{from, to}`) and `Sim.palmOut(t)` (also `perch`, the top of the hand as drawn, hull.ts `Hull.perch`, each
    step). `--scene still@300` or `palm@300` asks for one, and no scene starts while it waits.
    `bun scripts/hero-palm-check.ts` times the first crumb of a natural run on seeds 1-5, whether the tit takes it, and
    the seconds before it by why none came (`Robot.palmNo`, typed `PalmNo`: busy, night, rain, fox, late, gap, tit,
    way; or a walk cut short, or held by `Sim.direct`), and while the crumb is out and not taken, why the tit does not
    come (`Sim.trustNo`, typed `TrustNo`: fox, perch, way, late, wings, flushed); it fails without a first palm before 600 s on all seeds but
    one, or with a crumb not taken on any seed, and is part of `check:hero`. `--why <seed>` follows one seed's first crumb: where
    `Robot.palmAt` planned it and when the tit could come (`RobotSpell.plan`), then each half second the palm as it is,
    how far off the plan, the tit about, its way down there and `Sim.trustNo`: where the plan and the visit part.
  - The birds (birds.ts) are a closed form of time with no state: `birdLegs`, `birdPose`, `birdBones(i, time, wetAt,
    moves)`, where `wetAt` is how wet it is as a function of time (sky.ts `Weather.wetAt`) and `moves` what the Sim did
    to them (`BirdMove`). After rain the worms come up (worms.ts, more the wetter; an eaten one stays gone) and the
    robin works the lawn in bouts (`boutSpan`: runs, dead stops, stabs, a worm tugged and gulped); the grey tit picks
    along the ivy of the catwalk posts. `groundBirds` lists the birds on their feet on the ground; the Sim puts one up
    when the fox comes inside its flight distance (`birdFid`) or the robot walks near. In a quiet spell the birds trust
    the robot (`Sim.stepTrust`, `TRUST`): the robin sits on its aerial's tip, and now and then (the fox far off, the tit
    not away on its round) the tit takes the crumb off its palm; the bird rides the bone it stands on and is put up when the robot moves
    or the fox comes near. A visit goes only if its flights keep clear of what stands and its body and wing tips, as
    drawn, keep off the robot (`robotVisitFlight`, `robotVisitClear`). Not its head (the aerial is within a wingspan of
    every place there) nor its key (it turns). On the page's Sim, `--scene still@30` brings the robin at 72.7 s.
    `bun scripts/hero-bird-check.ts` proves all of it (about 55 s; each `--plant-*` must fail).
  - To add a behaviour: a spot in `SPOTS` (the nav check refuses one that is not clear or not reachable), a routine
    that walks there with `goTo` and plays named acts, and a `case` for each act in `makePose`. Then run the check.
- `engine.ts` + `shaders.wgsl.ts`: four passes: a sun shadow map; the scene at art resolution into colour, outline
  marks and depth; `compose` (outlines, lit creases, haze, 4x4 ordered dither, nearest colour of `PALETTE`); `present`
  (each art pixel enlarged to whole device pixels, unfiltered). `mesh.ts` and `math.ts` are the mesh builder and
  vector helpers.
- What the pointer is over is read from the picture, never from boxes: each thing that can be pointed at (`mesh.ts`
  `WHO`: the robot, the fox, the terminal, the firebox's door, the day dial) carries its WHO in the top three bits of
  every vertex's material byte, the scene writes it with the outline id into the mark target (rgba16float, w = id +
  256 x WHO), `Engine.pick` reads it under the pointer from the next frame, and the uniform `hover.x` names it.
  While something is hovered a selection pass (SCENE `selV`) draws that thing alone into `sel`, and compose inks
  the ring just outside it: solid where the edge is seen, dotted where it is behind something, with what of it is
  hidden faintly lit. To make a new thing pointable, give it a `WHO` and wrap its parts in `mb.with({ who })`.
- `mount.ts`: the two frames (`FRAMES`: wide 2400x1350, phone 1200x1500), the camera worked out from where the browser
  put the still, the art-pixel size (3 device pixels at 2x on a desk), whole-pixel pan after the pointer and a slow
  drift. Bones move at 12 steps a second, like sprites; the wind in the grass and leaves, the flames, smoke, insects
  and cloud shadows run in the shaders on the smooth clock, so a frame is drawn every display frame while on screen.

### How a model should look (read before changing any model, and paste into a modeller's brief)

Beautiful, not detailed. The viewer's mind fills in what a few good shapes suggest; every extra detail takes that
away. The owner, comparing the soft old fox with a detailed remodel (2026-12-05): "you want things to be beautiful,
but you don't want things to be so detailed. It removes your brain filling in things." And: "some things can be
detailed ... but things that are overly detailed look a little too realistic and not charming anymore." Detail is
not banned; realism is the failure. Spend detail where it carries character or story (a face, the fire, the tape
deck's reels, a glowing screen) and keep the rest simple, so the eye has somewhere to rest and somewhere to land. So:

- Few, big, rounded shapes. A thing is three to five main volumes, and its silhouette must read at home zoom, which
  is the view that counts. Close-ups are not the judge.
- Suggest, do not describe. A single scallop of fur, one seam, one dent or one knot says "fur", "panel", "worn" or
  "wood". Never cover a surface with tufts, screws, rings, cracks or planks. If a detail is smaller than about two art
  pixels at home zoom, leave it out: it turns into noise or splinters.
- Smooth, calm shading: two or three clean bands across a form. Facets must not each get their own band. No thin
  pale shards or slivers along an edge.
- Colour does the describing: markings are a few clean flat shapes (a cream muzzle, dark socks) with soft one-step
  edges, never patches shaped like triangles.
- Faces: big, clear, simple eyes with a catchlight. Charm comes before anatomy.
- Match the scene. A model that looks more "3D" or more finished than its neighbours is wrong, even if it is better
  on its own.
- Judge it side by side: old against new at home zoom, day and night (`hero-shot.ts --beside`). When the new one is
  busier, cut it back.

Stills and measurements come from the same renderer, in a headless Chrome on Metal (no dev server needed):

```sh
bun scripts/pictures.ts                         # which pictures from the scene are stale, and why (site-ship re-renders them)
bun scripts/hero-shot.ts --brand [first-fire]    # the four stills the page ships (lossless; recipes in scripts/pictures.ts)
bun scripts/hero-shot.ts --out shot.png [--phone] [--time 37.9] [--size 2400x1350] [--zoom u,v,k]
bun scripts/hero-shot.ts --out f.png --times 2,10,21,29   # f-00.png ...: one frame per second named, to judge motion
bun scripts/hero-shot.ts --bench [--phone] [--size 2880x1800] [--dpr 2]   # GPU ms per drawn frame
bun scripts/hero-shot.ts --burst 20,2,60 --out flips.png   # motion check: 2 s of frames at 60 a second from second 20
bun scripts/hero-shot.ts --rev HEAD --out before.png --time 40 --fire --at -3.55,1.6,-1.6 --zoom 0,0,4   # the same shot of the client at a commit: the before of a change (or past half-written files)
bun scripts/hero-shot.ts --beside HEAD --out cmp.png --times 40,58 --fire --at -3.55,1.6,-1.6 --zoom 0,0,10   # each still at that commit | now, side by side (cmp-00.png ...)
bun scripts/hero-shot.ts --prints --out p.png --times 270 --weather clearing   # adds the fresh footprints (who, x, z, age) to each JSON line: where to point --at
bun scripts/hero-shot.ts --burst 50,1,60 --follow robot --zoom 0,0,3 --ink --strip 12 --out w.png   # the ink on a walker: held close-up, inkFlicker (lines on-off-on where nothing moved), w-strip-00.png ...
bun scripts/hero-shot.ts --out a.png --rehearse "stretch:1.5@edge:2.36;wave:1.4@edge" --times 15,16 --follow robot --zoom 0,0,6 --sheet 2   # the robot's acts, at a spot and facing, from second 0
bun scripts/hero-nav-check.ts [--minutes 30] [--seeds 1,2,3,4] [--map nav.png] [--why] [--weather storm] [--fair] [--plant desk|tail|narrow|self|pocket] [--trace seed:from:to[:n]]   # the two never walk through anything
bun scripts/hero-collide-check.ts [--ratchet [--shrink]] [--rehearsal [--only robot|fox|spell|scene]] [--quick] [--minutes 10] [--seeds 1,2,3,4] [--plant tail] [--why]   # the meshes as drawn: no part of either body into the other, a solid or the ground, no pop or shake from the giving way; check:hero runs --ratchet
bun scripts/hero-collide-check.ts --ratchet --only 'scene pet,works feeder'   # (and hero-reach-check.ts the same) a quick partial ratchet while iterating on those parts: seconds, not minutes; new and worse held, gone not told, no --shrink; the whole runs in check:hero
bun scripts/hero-collide-check.ts --ratchet --only changed   # (and hero-reach-check.ts the same) the partial ratchet of just the parts the change since the map reaches, each hunk told with how many parts ran it; every part when it cannot tell (see "Which parts a change reaches")
bun scripts/part-map.ts collide|reach [--plant fitBody|gaugeTap]   # what --only changed would run now and why, without running it; `probe <file>[:from-to]` shows a file's probes
bun scripts/hero-reach-check.ts [--ratchet [--shrink]] [--plant reach] [--at thornPull [--part 'scene thorn'] [--every 0.25]] [--seed 2] [--all]   # the robot's hands as drawn against where each act asked for them: p50, p95, the longest run over 5 cm, per act and hand; the ratchet fails on a p95 1 cm worse or a new miss (scripts/hero-reach-baseline.json)
bun scripts/hero-place-check.ts [--stand x,z,deg [--part name:fwd,right[,r]] ...] [--thing name:x,z[,h,r]] [--json] | --controls   # before moving a stand or a thing on the floor: for each robot stand (deg: its turn left from facing the eye), whether it stands in the fire's pool image, how much of it the terminal or a crate hides from the page's eye and the phone's, its room, whether a bow or its key on a turn hits a solid, and its ways in round the parts; for each part or thing, how much is hidden and its room (with no arguments: projects.ts's stands and parts; `placeCheck` imports for a search; `--controls`: each planted bad place fails as planted)
bun scripts/hero-ab.ts --base HEAD --patch x.diff [--patch y.diff] [--only 'scene pet,scene thorn'] [--check collide|reach] [--keep]   # a change (git diff output, any site/ file) tried on that commit in a scratch folder, past other lanes' half-written files: both ratchets, only their NEW/WORSE/BETTER and summary lines; no patch runs the commit as it is
bun scripts/hero-timeline.ts --rev <git rev> [...]   # the same at a past commit (git archive into a temporary folder), as hero-shot --rev
bun scripts/hero-timeline.ts [--from 40] [--to 62] [--who fox] [--only trot] [--weather rain] [--near x,z,r] [--rehearse "..."]   # when each does what: the seconds to give --times (and hero-shot's --rehearse)
bun scripts/hero-timeline.ts --strikes --weather storm --to 1100 [--seed 1] [--near-m 1200] [--bolt]   # the lightning: each stroke's second, hour, distance, return strokes, ahead/side/behind the eye, and bolt (where across) / sheet / light only; hand --times <second + 0.01>:storm
bun scripts/hero-timeline.ts --sparks --weather storm --to 600 [--seed 1] [--double]   # the splice's fizzes: second, hour, cracks, size, rain and wetness, the nearest stroke; hand --times <s + 0.02>:storm
bun scripts/hero-timeline.ts --scenes [--to 4320] [--scene comfort@41]   # the scenes and their beats only (pet, comfort, greet, sleep, tailFire), with a count; --scene asks for one
bun scripts/hero-shot.ts --scene pet@1 --burst 12.6,4,60 --strip 240 --follow fox --zoom 0.5,0.5,4 --out p.png   # a scene asked for, held close (the seconds from hero-timeline --scenes --scene pet@1)
bun run check:hero   # the checks below, --quick (headless Chrome with WebGPU, the Mac; seconds)
bun scripts/hero-rain-check.ts [--quick] [--plant]   # no drop ever moves up, at 30/60/120 fps, through onsets, storms and held switches
bun scripts/hero-air-check.ts [--quick] [--plant] [--plant-door]   # nothing the wind carries is drawn inside a solid, nothing of the fire over the door's glass, a day of fair and of storm
bun scripts/hero-wind-check.ts [--quick] [--plant carry|rate|hover] [--brief] [--trace <class>] [--try 'find=>replace']   # what the wind moves moves smoothly (shake, turns, pops per class at 60 fps), the same at 30/60/120 fps, and a fallen leaf lies on the ground, never over it
bun scripts/hero-trample-check.ts [--quick] [--plant nosolve|nopush|stuck|snap|openside] [--runs nap,meadow,robot,'robot edge',routes]   # the grass gives way to the fox and the robot: no blade drawn into a body's capsule (above the last 1.5 cm), let go it stands again within 1.6 s with no pop, a nap leaves a nest; `robot edge` (50 s of the robot's routes from the edge) is kept for the planted nopush and openside, and fails if the solve alone leaves nothing in a body there for the push to put out
bun scripts/hero-trample-check.ts --quick --controls   # every planted bug in turn over the quick runs; fails if any passes (nopush and openside passed unseen for hours once the story stopped walking the quick runs over what they break): site-ship runs it when the range it ships touches one of its inputs (`scripts/trample-controls.ts`: the story, routes, solids, trample code) and logs that it ran or why it skipped
bun scripts/hero-trample-check.ts --quick --runs robot --why   # and why each run's deepest plant is in a body: blade, fern, stem or flower head (open or shut, its petals as drawn against what trample keeps level), its bend, and the worst triangle's corners as bent and as drawn, what the push did to each (none, laid down, put out) and how deep each is; read it before guessing at an `in` failure
bun scripts/hero-select-check.ts [--quick] [--plant] # the pointer's line goes round exactly the thing hovered, closed, and a pick names it
bun scripts/hero-flash-check.ts [--quick] [--plant] [--json] [--trace]   # lightning: at most 3 flashes in any second, whole frame and every 341x256 box, at 60 fps through a storm minute; none under reduced motion
bun scripts/hero-hdr-check.ts [--plant]   # the bolt's frame goes past the fire's lift, an ordinary frame does not, range off stays at white (reads the canvas back)
bun scripts/hero-drops-check.ts [--plant]   # rain's first drops (shaders.wgsl.ts DROPS) are round drops on every height and the dome, never blocks, and grow with the wet
bun scripts/hero-startup-check.ts [--measure [--swap]] [--url URL] [--dir DIR] [--film DIR] [--trace DIR] [--plant nopreload|serial|floor]   # the opening scene's start: the still at first paint, live and moving in budget, hero.js and the GPU not waiting, the swap invisible
bun scripts/hero-space-check.ts [--out DIR] [--plant swap|open]   # the sound's head (client/lib/hero/space.ts): a voice's ear differences left/right/behind/hidden, and walk.wav, zoom.wav, thunder-left.wav measured (listen on headphones)
bun scripts/hero-shot.ts --out s.png --times 25.28:storm --seed 1 [--calm]   # a stroke (seed 1's held storm); --calm as under reduced motion
```

The rain and air checks ask the page's own shaders (`client/lib/hero/probe.ts` through `Engine.probe`, a compute pass over the
scene's WGSL; `scripts/hero-chrome.ts` runs them in Chrome), so they assert what is drawn. `--plant` puts the old bug
back and the check must fail: the rain's speed tied to how hard it rains (drops jump up as it changes), and the wind
blind to the world (`client/lib/hero/flow.ts`'s `carry`, `keepOut` and `insideAir` reduced to straight downwind).
The air check also fails if a card on the fire's light (slot 0: the embers out of the grate and the stack, the
stack's smoke) is drawn over the firebox door's glass, in front of it (followed along the eye's look onto the glass's
plane, `PLACES.doorGlass`); the fire's sparks leave only by the stack and the grate (whose embers, the ember `w`,
are thrown out through it and climb 0.3 m at most). `--plant-door` puts back the sparks once thrown out through the
door's top, where there is no opening, and it must fail.
The air (flow.ts) is solved once at the engine's start on the CPU: a potential flow round the tall things, a
height field of what stands (rounded up, so a point above it is outside exactly) and, when the wind turns, the lee.
Each card reads it in its vertex (`carried` in shaders.wgsl.ts), and the falling leaves and the grass in `plant`. The
air knows the machine and the trees by their true masses (world.ts `MACHINE_AIR`, `TRUNKS_AIR`), not the walkers'
step-arounds. Run hero-air-check after changing those, `SOLIDS`, or what a card does; hero-shot's `:visit` weather
(`--times 53.8:visit`) is a visit's own weather from second 0, for the rain's onsets.

`hero-select-check` draws each pointable thing close up with the pointer over it and without, reads the engine's own
targets back (`Engine.readTargets`, `client/lib/hero/select-probe.ts`) and fails if a pixel of the thing seen is
not selected or is changed, if anything is changed that is not the selection or beside it, if the line round what is
seen has a gap, or if a pick at the middle of what is seen names something else. Its `--plant` reads the selection
two art pixels off. The firebox and the dial are checked with the fire out: the heat above it wobbles the picture,
the line with it, and the read-back would not line up.

`hero-nav-check` runs the behaviour headless (no browser) with weather, presses and pokes thrown at it, and fails if
at any step a body overlaps a footprint or the other body, leaves `WALK`, moves faster than its top speed, a planted
foot drifts more than 12 mm, a bone jumps, a fire story is abandoned, either gives up more than one walk in half an
hour (`--why` lists each with its cause), or either stands in the way of the fire's mirror image while the fire burns
over standing water; and, before anything walks, if from some place on the ground the fox's body fits, within a
snap of the yard's open cells, there is no way to the hearth (`walk back`; `--plant pocket` snaps a path's ends each on
its own, and must fail). It lays the world first (`scene.ts` `layWorld`), so the shelter under the crowns is the page's. `--plant desk` leaves that footprint out of
what the walkers know: the check must then fail (run it once after changing the check). `--map` draws the grid, the
footprints, the spots and the paths walked from above. Run it after any change to `SOLIDS`, `WALK`, `SPOTS` or the
behaviour.

`hero-collide-check` holds the bodies as drawn, where hero-nav-check holds their balls: each bone's capsules,
fitted round its mesh (`client/lib/hero/hull.ts` `Hull`, posed each step as `Sim.hull`: `hull.caps` is every
capsule of the robot, the fox and the birds, the one place a lane that pushes on them, the grass, reads them), then
the meshes themselves where the capsules meet. A breach is a part of one into a part of the other, a solid or the
ground by more than 2 mm, or a pop or a shake the giving way adds to a part's pose; each is reported with how bad,
where and every act it happened in. What it holds is a rehearsal, not random minutes: every act of the robot's, the
fox standing, sitting, lying and curled with its acts at each of its places, the robot's quiet spells with a bird come to it, each scene asked for (the fox's outing up
onto the machine's roof among them), and every route each walks between its places (`client/lib/hero/routes.ts` `routeLegs`: each ordered pair once, the other held
still), each part from a fresh start by direct asks. So every part meets what its acts bring it to by construction,
and a change elsewhere in the behaviour (the odds of the fox's wandering, a draw moved to its own stream) does not
send it another way: a breach on a path the random minutes happen not to take today is still caught. Seeded minutes
follow, listed and not held. Up on the machine a body is on what it stands on (world.ts `SURFACES`, `Hull.setWorld`):
over a raised place and above its plate its top is the floor and its own solids (the stack, the steam chest, the
pipes) what there is to go into, and the machine's tall stand-in block is, above its lowest place, the firebox under
the roof. Today's bodies still have breaches, so check:hero runs it as a ratchet:
`scripts/hero-collide-baseline.json` lists the rehearsal's breaches when it was set, and the check fails on a part
into something it was never into, or on one deeper than its entry by more than a tenth; an entry that no longer
happens is good news, reported with "run --ratchet --shrink" (which takes it out and never adds one). Fix an entry where it comes from (the act's pose keys, timing or
approach), one a commit, and shrink the file in the same commit. `--plant tail` (the tail blind to the solids,
`Sim.fault('tail')`) must fail it. Without `--ratchet` it fails on any breach at all.

Which parts a change reaches (`--only changed`, hero-collide-check and hero-reach-check alike): `--only <parts>`
makes a partial ratchet take seconds, but a lane had to guess which parts its change reaches (a one-line
`Fox.fitBody` change reached every lying fox, and only the 8-minute whole run showed it). So a whole `--ratchet` that
passes records which statement lines each part ran, in `scripts/hero-collide-map.json` and
`scripts/hero-reach-map.json` (next to the baselines, not in git), keyed by the contents of every file the parts
loaded (every `.ts` under client/ and scripts/, all the hero code loads; each a git blob, written to the store). The lines come from probes, not from `bun test --coverage`: inside a
class method Bun counts every line as run once the method runs, so it could not tell the robot's `gaugeTap` from its
`read`. Each part's process runs with `scripts/part-map.ts` preloaded, whose Bun plugin puts `__pcovK[line]=1;` at
the start of every statement line of every source file it loads, on that line, and proves the probes change nothing
else (the file transpiled with and without them differs only by them; a file that fails that is not probed, and a
change to it reaches every part). `--only changed` then diffs every one of those files against the map's copy: the
change since the tree the map was measured on (the working diff when that is HEAD's, and the commits since when not,
so there is no `--since <rev>`), so the map is never stale. A comment- or type-only hunk reaches no part; a hunk on a statement line reaches the parts
that ran a line of it; an insertion, or an edit that opens or closes a block, reaches the parts that entered the block
it is in (its first statement line ran), and a hunk out of every block (the top level, a class body) every part. It
prints each hunk with what it is in and how many parts ran it, then the parts. It works that out before taking a
heavy slot: when no part is reached it says so and exits with none, and a run of at most 3 parts (`LIGHT_PARTS`: a
part is 2 to 10 s of one core, so half a minute of CPU at most) runs without one, its parts' processes too. Every part runs (a whole ratchet, which
writes a new map) when there is no map, the check or `part-map.ts` changed, or the map's copy of a file is gone from
the store. A whole run probes every part (about 3% more CPU a part) and writes the map only if no file the parts
load changed while it ran. Its controls run on every write, each an edit made in memory: one to `Fox.fitBody`
must select every lying-fox part, and one to the robot's `gaugeTap` act must select its part and no fox route
(collide), no scene (reach); if one fails, the run fails and the map is not written.

Collision is about the whole body, not a circle at the root, and the bar is 5 mm: no part of either body further
than that into a solid, the ground or the other one in any step, and no planted foot further than that off the ground
under it. The check holds every run to it (4 seeds x 30 min pass in the visit's weather, in a storm and in none, and 8
seeds in the first two); there is no table of allowances. `client/lib/hero/body.ts` gives each walker its parts as
spheres on its bones (`foxParts`, `robotParts`) and the solids with their heights (`bodySolids`, `solidDist3`: a tail
may pass over a low thing, not through a tall one). What keeps the parts out, in `behave.ts`, by cause:

- The fox is never asked to stand where its length does not fit. Routes, goals and standing places are searched for
  the whole body at its heading (`nav.ts` `poseSearch`, a lattice of place and heading over a distance field,
  `Field`; `Fox.free` is the same test before every step, with its real head as posed). It stops a head's reach
  short of the robot, the stove and the machine and looks from there.
- Its tail is carried where there is room (`tailHold`): straight behind, swung round to a side from the root, or up
  over its back, by the room a tail lying each way would have, and only a way it can sweep round to with room all
  the way (not through a cabinet's corner). Sat or lain down it keeps the side it carried it on (`fitSide`,
  `curlTail`). It does not turn where it stands, or step back, onto a squeezed tail.
- What still meets something gives way (`body.ts` `Give`: the tail's, the neck's and the arms' angles are the
  unknowns, a damped least-squares step puts each point out of what it is in, no point goes further in a step than a
  limb can; squeezed with every bend tried, the joints give past their limits rather than go into the wall, and
  another way to hold itself is looked for). At the thorn's paw, an arm it leaves hanging off its pose for a moment, clear of
  everything, is led back by its places, the elbow swung round the barrel (`Robot.giveWay`, `ARM_LIFT_OFF`, `LEADS`,
  `Give.take`): by its angles the way back may run up into its own barrel's shoulder, which held both hands 0.2 m
  under the paw.
- Feet (`gait.ts` `Stepper`, `behave.ts` `Footing`, `landing`): a foot chooses its landing place when it lifts, on
  level ground (not astride a slab's edge, not on a lump), and its sole comes to that ground's height by the time it
  lands; a foot left too far from its hip takes a quick step after the body, and one whose place has gone out of
  reach (the body pulled up) reaches on instead of coming down there; standing, a foot where a step to a resting
  place astride a slab's edge would come down is home, and so is one standing level no nearer the edge than that (the
  landing place swaps sides with the side it is stepped from: judged by it alone, the fox stepped over a slab's edge
  and back twice a second); the body sinks to its planted paws
  (`rig.ts` `foxBones`). A paw held out to the robot (the thorn's) is let down out of the robot's arms and barrel
  once the robot no longer has it in hand (it walking off swept an elbow through it), and a tail in a leap down off
  something keeps out of what it lands beside as well as what it leaves (`Fox.fitTail`: the drum it jumped off).
- A body going one way at speed pulls up before it goes another (`Mover.step`), and steps backward or sideways at no
  more than a careful pace: nobody runs backward.
- The robot carries a hanging arm forward where it would be pinched between its barrel and a crate or a fox pressed
  in against its side (`CARRY`), and
  waits for a fox's squeezed tail rather than walk onto it.

The simulation costs 77 us a step with all of it (13 us with the tail's collision off). `--plant desk` leaves a
footprint out of what the walkers know, `--plant tail` makes the tail ignore solids and `--plant narrow` plans routes,
goals and standing places for a circle as they once were: each must fail, the last on every seed. `--plant self`
lets the robot's arms into its own body and raises its stretch over its head, and must fail the first part of every
run, `self`: each of its acts after each other one (the blends between, sampled) with every part of each arm held 5 mm
out of its head, aerial, barrel and other arm, and every acting hand at eight facings seen from the eye (an act of
the hands must show its hand: its share hidden behind the head or barrel is printed, least first). `--weather storm`
runs it in a storm, `--fair` in no weather. `--why` adds what each was doing at a breach; `--trace seed:from:to[:n]`
prints one stretch of one seed for looking into a moment (the script's header lists what each `n` shows: the tail's
solver, an arm's, the head's, the feet, or who refuses whom when the two stand in each other's way).

`--burst` counts, per part of the picture, the pixels that change each frame, the pixels that flip A, B, A (something
shaking between two places: crowns and ivy stay under 3 per thousand) and the mean brightness (a shadow crossing moves
it one way, evenly); `--out` gets a map of where pixels flipped. Run it after any change to wind, light or shadows.
`--burst ... --drift 1 --art 3` moves the view as the page does and reports `viewMoved`: the whole picture must never
move more than one pixel a frame. `--weather rain|storm|clearing|fog` holds a weather for stills, bursts and the bench.
`--times 0,12,42:rain,60:fog --sheet 4` renders a frame per second named (each may name its weather) and joins them
into one sheet, four to a row.
`--zoom 0,0,8 --follow fox|robot` keeps the closer look on that one at each frame's second, so a sheet of a walk stays
on the walker (how the character sheets are made). `--hover terminal|fox|robot|firebox|dial` draws the pointer's outline; `--src <dir>` bundles a pinned copy of `client/`.
The weather sheet, after any change to wet, fog, mood or the ground's shading: `--times 30:rain,30:storm,30:fog,30:clearing
--zoom 0,0,5 --follow robot --sheet 4 --size 800x600`. Look at the fog frame most: the robot and the ground there must be
even, with no blocks (the rain's first spots once showed through fog's damp as a fixed grey camouflage).
No held weather shows a shower's first drops (they fall only while it rains and the stone is under three quarters
wet): `--weather visit --seed 1 --times 320 --follow robot --zoom 0,0,4 --art 2 --size 1200x900` is seed 1's
golden-hour shower 4 s in. They are round dark drops a few art pixels across; 5 cm squares there were the "grid
pixelation" over the stone and the robot's dome the owner saw on the live page.

Re-render the stills after any change to the scene, the story's `STILL_TIME` or `FRAMES`, or the page shows one picture
and then another. `static/brand/fox-sit.svg` and `fox-sleep.svg` are hand-drawn pixel grids (paths of unit squares,
`shape-rendering: crispEdges`).

## Film screenshots

`bun scripts/film-shots.ts [--chapters 0,3,10] [--at 2.6,5,10] [--sizes desktop,phone] [--scheme light] [--out <dir>]`
opens each chapter of the home page film by its `#watch-N` link in headless Chrome (WebGPU on Metal), shoots it at
1440x900 and 390x844 at the given seconds, writes `<size>-<chapter>-<t>s.jpg` and one contact sheet per size, and
prints the files and each chapter's console errors and failed requests as JSON. It needs the site served (`bunx
wrangler dev --port 8799 --local`, or `--url`) and Google Chrome installed. Run it after any change to
`client/lib/film-*.ts` or the film's CSS and look at every shot.

- `--pointer x,y` (fractions of the viewport from its left and top) puts the mouse there when a chapter opens and
  again 1.2 s before each shot, so the film's look (the pointer turns the camera a few degrees, `Look` in
  `client/lib/film-player.ts`) has settled. Two runs, `--pointer 0.15,0.3` and `--pointer 0.85,0.7`, each with its own
  `--out`, show the view shift.
- `--render [--sub 1] [--scale 1]` shoots the chapters through the deterministic film renderer (`?film-render=1`,
  the trailer's path) by seeking its clock instead of playing: `--at` then counts seconds after the chapter lands
  (negative: inside the flight in), and the same tree gives the same frame byte for byte, so two trees compare with
  `cmp` and a composition change is judged without the live player's timing noise. `--sub N` blends N sub-frames per
  shot (motion blur), `--scale S` renders at S times the size; `--pointer` and `--frames` do not apply, and
  `--transition` takes its place. This is the camera pass's tool: shoot every chapter of a scene you changed, in film order, and keep a before
  sheet (`bun scripts/film-shots.ts --render --sizes desktop --chapters 0,1,2,3,4,5,6,7 --at 0.5,2.5,4.5,6.5,8.5,11`).
- `--poster [--hover 1.5]` shoots the home page's hero instead of the chapters: `<size>-poster-rest.jpg`, then
  `<size>-poster-hover.jpg` after that many seconds under the mouse (at `--pointer` as fractions of the poster;
  0.3,0.35 when absent). At the phone size nothing hovers, so that shot is the poster under the keyboard's focus. The
  summary gives `live` (the poster was showing the film's first place drawn live, `.fp-on`), `by` (`hover` or
  `focus`) and `gpu` (the live picture's GPU ms per frame and render scale).
- **The score.** `bun scripts/film-audio-render.ts [--wav <file>] [--json] [--score <file.ts>] [--until <s>]` renders
  the film's sound (`client/lib/film-audio.ts`, all Web Audio, nothing fetched) offline in headless Chrome in about
  20 s, with the scenes' cues the story needs (the keystrokes of `hello, world`, the storm, the peaks waking), and
  prints each chapter's loudness, limiter reduction and the notes each voice played, then its checks (the motif in every
  chapter, the storm's lantern going out to silence, the end loudest, the opening quiet, the peak under -1 dBFS, and
  the rest in the script's header). `--json` adds `momentary` and `limiter` every 0.25 s, to find where a level comes
  from; `--score` renders another copy of the score for an A/B. Run it after any change to the score and listen to the
  WAV. A scene types with the cue `key` (one per keystroke; each plays, however close); the cursor's tick is the
  score's own (`tick` notes in the dawn and the end).
- **The instruments.** `client/lib/film-voices.ts` holds the score's instruments as reusable voices on any audio
  context: shakuhachi, koto (a Karplus-Strong string computed per note), sho, felt piano (additive, computed per
  note), low hummed choir, taiko (o-daiko, shime, kotsuzumi, the BOOM), sub drone, the drop (its note, A5, is the
  theme's first), drips and the shishi-odoshi (trickle, fill, knock). `bun scripts/film-audio-render.ts --voices <dir>`
  renders each alone, plus an `ensemble` sketch, to `<dir>/<name>.wav` and prints their levels, so a voice can be
  judged by ear and its level set before it goes into the score.

## Film renderer modules

The film's renderer lives in `client/lib/film/`, one concern per file; `client/lib/film-gpu.ts` only re-exports it.

- `renderer.ts`: the device, pipelines, passes, uniform packing (`Gpu.draw`) and the quality knob; `shaderSources()`
  lists every shader module by its label.
- `common.wgsl.ts`: the uniform block `u` with **the table of its slots** (`u.v[n]`) and the blocks reserved per
  module, hashes, the camera ray, the sky lookups, the fullscreen vertex stage, the noise bakes.
- `sky.wgsl.ts` (atmosphere, sun, stars, aurora, fog, rain, the ground from orbit), `clouds.wgsl.ts`,
  `terrain.wgsl.ts` (bake and shading), `water.wgsl.ts` (rivers, lakes, the storm ocean), `objects.wgsl.ts` (the
  Batch's lights and glows, the SDF forms and their materials), `post.wgsl.ts` (composite, the temporal resolve,
  shafts, streak, bloom, upscale, tone map and grade, present, accumulation).
- `waves.ts`: the storm sea's wave bands, one table read twice: `water.wgsl.ts` unrolls it into the ocean's height
  function, and a scene calls `ride(x, z, t, waves)` for the sea under a hull (and sets `World.waveTime` to that `t`),
  so a ship heaves and leans on the hills the shader draws.
- `grade.ts`: the look of each region after the tone map (`LOOK`: split toning, black point, the accent kept,
  optional letterbox), set per scene as `World.grade`; `mixGrade` crosses two as the light changes.
- `land.ts`: the land's bake (`Land`). A scene's `Terrain` is drawn by its kind and weathered on the GPU (streams
  cut, slopes slide, soil creeps; coarse to fine) into a height texture and a companion (open sky, water gathered,
  what was cut or laid down); the land to come is baked a little a frame ahead (`Gpu.prepare`), two stay baked.
  `land-view.ts` draws one from above for `scripts/film-land.ts`.
- `scene.wgsl.ts` assembles the scene pass from the modules' chunks; `world.ts` is what scenes hand the renderer
  (World, Terrain, Batch); `math.ts` the vectors, matrices and camera.

`bun run check:wgsl` (`scripts/film-wgsl-check.ts`) bundles the renderer, compiles every module in both variants of
the scene (with and without filterable float textures) and builds every pipeline in headless Chrome, with no server.
Each error prints its module, line and message, the line itself and the file and line under `client/lib/film/` that
holds it. `--dump <dir>` writes each assembled module's source, to compare two trees. It needs Chrome with WebGPU, so
it is not part of `bun run check` (CI's Linux runner has none); run it after any shader change.

`bun scripts/film-land.ts [--land 0] [--size 2048] [--map 0..3] [--window x,z,span] [--px 2048] [--probe "x,z;x,z"]
[--out <file.png>]` bakes one of the film's lands (`LANDS` in `client/lib/film-scenes.ts`: 0 coast, 1 glacier valley,
2 alpine range, 3 archipelago) in headless Chrome, with no server, and writes it seen from above: relief, water and
cut, open sky, masks (all four, or `--map` one over a `--window` in metres). It prints the bake's time, the lowest and
highest ground, and the ground's height at each `--probe` point: use it after changing a land's form, its weather
(`WEATHER` in `land.ts`) or a `Terrain`, to see the landforms and to check that every camera, lantern and pad still
clears or meets the ground, before shooting the film.

`bun scripts/film-poke.ts --chapter N --to x,y [--down] [--wait 9] [--url ...] [--out <dir>]` checks a chapter's
pointer interaction: it opens `#watch-N`, waits for the chapter to land, glides the mouse to `x,y` (fractions of the
picture), screenshots it, and prints the reticle's class changes, the hint and the `film_interact` events the page
sent. Scenes report an interaction with `Env.interact(kind)` (client/lib/film-scenes.ts).

## Film as a video

`bun scripts/film-render.ts [--size 3840x2160] [--fps 60] [--chapters 0,1] [--captions on|off] [--out <dir>]` renders
the film offline, frame by frame, to `<out>/film.mp4` (H.264) and `<out>/film.webm` (AV1; `--webm vp9` for VP9), with
the score muxed in. The file's header lists every option (`--sub`, `--shutter`, `--scale`, `--ui`, `--crf`, `--name`,
`--no-audio`, `--frame`). It needs the site served, Google Chrome and ffmpeg, and prints a JSON summary: files, sizes,
frames, ms per frame, whether the score was muxed, the page's errors.

- **How.** The page is opened with `?film-render` (plus `fps`, `sub`, `shutter`, `scale`, `ui`, `captions`). The
  player (`FilmRender` in `client/lib/film-player.ts`) then opens the film at once, silent, sends no analytics, and
  never moves by itself: `await window.__film.seek(chapter, seconds)` steps the film's own clock to that frame
  (seconds from where the chapter's flight begins), draws it at the renderer's offline quality, and resolves when it
  is on screen. `window.__film.plan` is the timeline: each chapter's `go`, `land` and `end` in seconds. Caption
  animations run on the same clock. The script screenshots each frame as PNG and pipes it to both encoders.
- **Sound.** The timeline is the one `scripts/film-audio-render.ts` renders the score to (first landing at 0.5 s,
  later ones 1.25 s after the chapter before ends), so the script runs it and muxes its WAV when the chapters are the
  whole film or its first few in order. Any other choice of chapters gives silent video.
- **The poster.** `bun scripts/film-render.ts --frame 0,<s> --size 1600x900 --captions off --sub 16` writes one frame
  as PNG. The home page's live poster starts 1.5 s before the first chapter's end (`PREVIEW_BACK`), so with a first
  chapter of N seconds the matching still is `--frame 0,<N - 1>`. Convert it to `static/film/poster.jpg`
  (`sips -s format jpeg -s formatOptions 82 <png> --out static/film/poster.jpg`).
- **Without WebGPU.** When `static/film/trailer.mp4` exists (and, beside it, `trailer.webm`), the build names it on the
  poster (`data-video`, `data-video-webm`; `gen/home.ts`). A browser without WebGPU then keeps the poster and plays
  that video full screen when it is pressed (`playVideo` in `client/home.ts`), and the film offers "Watch it as a
  video" when it cannot start. Without the file such a browser gets no poster, as before. Keep the file under about
  12 MB: render at 1920x1080 and raise `--crf` or lower `--fps` until it is.

## Analytics and experiments

First-party only: no third-party script, the CSP stays `'self'`. A browser sending Global Privacy Control or Do Not
Track sends nothing.

- **Collected** (`client/lib/track.ts`, started by the page's script with `startTracking({ endpoint: '/blaze/e' })`):
  `view` (path, viewport, dpr, color scheme, reduced motion, WebGPU, language, time zone, touch), `section` (first time
  a `section[id]` or `[data-track-view]` element is 40% in view), `click` (elements with `data-track="<id>"`, links to
  other hosts), `scroll` (25/50/75/100%), `engaged` (ms visible with input in the last 30 s), and whatever a page adds
  with `track(name, props)` (the film's `film.play`, `film.chapter` with a numeric `index`, `film.end`; `film.video` and `film.video_close` when
  the film is played as a video instead, with `why` and the seconds watched; `poster_hover`
  once per page view when the film's poster is first hovered or focused, with `by`; `film_look` once per film view
  when the pointer, a finger's drag or the phone's tilt first turns the camera, with `by` and the chapter). Each batch
  carries random ids (visitor `bz.vid` in localStorage, session `bz.sid` per tab, page load), the first touch
  (`bz.src`: referrer host, `utm_*`, `ref`, landing path, date) and this load's, and the served A/B meta tag.
- **Stored** (`worker/events.ts`): `POST /e` takes at most 60 batches a minute per client (the `EVENTS_LIMIT` rate
  limit binding, keyed by IP address, which is not stored; 429 past it), checks each batch strictly and writes one object to the R2 bucket
  `blaze-site-events` (binding `EVENTS`), key `v1/YYYY-MM-DD/HH/<sid>-<seq>-<pv>.json` (UTC), with the time, the
  country and colo, and a coarse browser/OS/mobile reading of the User-Agent. No IP address, no full User-Agent.
- **Read**: `bun scripts/events.ts --day 2026-12-05 [--hour 14] [--raw]` fetches `GET /e/export` (the worker secret
  `EVENTS_TOKEN` as a bearer token, kept in `/Volumes/Projects/api/blaze-site-events-token`, or `$EVENTS_TOKEN`) and
  prints a markdown digest made to paste to an LLM: per audience and per arm the sessions, median engaged time,
  sections reached, clicks, the film and the copy buttons, then sources, countries, devices and one line per session.
  `--raw` prints the batches as ndjson. `--origin http://127.0.0.1:8787/blaze` reads a `wrangler dev`.
- **Experiments** (`worker/experiments.ts`, applied by `worker/ab.ts`): for an HTML request of `/` the worker picks the
  audience (`utm_source` or `ref`, else the Referer: `rust`, `x`, `hn`, `github`, `search`, `direct`, `other`; a
  request from the site itself keeps the cookie's), keeps each experiment's arm in the first-party cookie `bz_ab`
  (`hero=b&aud=rust`, 90 days, the only cookie), and rewrites the page with HTMLRewriter before it is sent, so nothing
  flickers: an element `data-ab="<slot>"` gets the arm's HTML for that audience, and the head gets
  `<meta name="bz-ab" content="hero=b;aud=rust">`. `/` is then `private, no-cache` with `Vary: Accept, Cookie` and an
  ETag per variant. To add an experiment, add an entry (arms with weights, slots with each arm's HTML, a string or a
  map by audience with `default`) and mark the element with `data-ab`. Reddit sends only its origin as the Referer,
  so link to the site from r/rust with `?ref=rust` for those visitors to count as `rust`.

The bucket was made once with `bunx wrangler r2 bucket create blaze-site-events`, the token with
`printf %s "$TOKEN" | bunx wrangler secret put EVENTS_TOKEN`.

## Retired: comments, sign-in, presence and chat

The site once had per-paragraph and per-page comments, GitHub sign-in, live presence (who is reading, their
pointers) and a chat, all removed on 2026-11-12. What they left in Cloudflare:

- The D1 database `ra-jit-updates` (database id `c8d4a72a-3d01-48d5-9af5-46ce7b0f4670`) is no longer bound. It still
  holds its tables and rows: `users`, `sessions`, `comments`, `doc_versions` (the comments) and `signups`,
  `signup_attempts` (the older `/updates` signup form). Read it with
  `npx wrangler d1 execute ra-jit-updates --remote --command "select ..."`; delete it with `wrangler d1 delete` once
  nothing in it is wanted.
- The `Presence` Durable Object class is deleted by the `v2` migration in `wrangler.jsonc` (with its storage, the chat's
  messages); keep both migration tags.
- The secret `GITHUB_CLIENT_SECRET` can be removed (`wrangler secret delete GITHUB_CLIENT_SECRET`), and the GitHub OAuth
  App `blaze` in the indexable-inc org deleted.
