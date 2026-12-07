/**
 * Ships one commit of the site: lands it on main by pull request and admin merge first (no check waits on that),
 * then deploys it to https://ix.dev/blaze, checks the live page and rolls the deploy back if the check fails. One command instead of the hand steps
 * (copy into the preview checkout, build, check, deploy, smoke, open a PR, merge).
 *
 *   bun scripts/site-ship.ts                      # HEAD of this checkout
 *   bun scripts/site-ship.ts --commit 9cd240d15f  # one commit, whatever the working tree holds
 *   bun scripts/site-ship.ts --no-land            # deploy and check only
 *   bun scripts/site-ship.ts --smoke-only         # check the live page, change nothing
 *   bun scripts/site-ship.ts --land-only          # land on main only (after a run whose deploy passed and landing failed)
 *   bun scripts/site-ship.ts --pictures-only      # steps 1 and 2 only: bring the commit's pictures up to date, commit them
 *   bun scripts/site-ship.ts --controls-only      # step 3's trample controls only: run or skip them as a ship would
 *
 * It ships a commit, never the working tree, so builders' unfinished edits in the tree cannot go out. Step 5 runs
 * first, then 2 to 4; a pictures commit step 2 makes lands after the live check. refs/site-ship/live names the commit
 * last deployed and checked live: steps 3 time startup and range the trample controls from it. Steps:
 *   1. `git archive <commit> site` into a scratch folder, mirrored into the preview checkout (SITE_PREVIEW, default
 *      /Volumes/Projects/blaze-site-preview/site), which keeps node_modules and the renderer's wasm (gitignored).
 *   2. The pictures rendered from the scene (scripts/pictures.ts): there, `pictures.ts --json` names the stale ones;
 *      if any, `pictures.ts --render` re-renders only those from that tree (same inputs, same bytes) and they are
 *      committed as their own commit whose parent is <commit> (a private index: the lanes' index and files are left
 *      alone). The branch is moved to it when its tip is still <commit>, or a copy of it is put on the tip when the
 *      tip changed none of the pictures' inputs since; else the tip's pictures stay stale for the next ship. That
 *      commit is what ships from here on (archived and mirrored again), so the deploy is a committed tree whose
 *      pictures are of its own scene. (Re-rendering at deploy time instead, without a commit, would ship a tree that
 *      is no commit, and main would land stale pictures.) refs/site-ship/shipped keeps it reachable.
 *   3. There: install, build, `check`, `check:wgsl`, `check:hero` (which fails on a stale picture), the trample
 *      controls when the range shipped (the last ship's rev, as step 5 finds it, to the commit) touches one of their
 *      inputs (scripts/trample-controls.ts: the story, routes, solids, trample code; `hero-trample-check --quick
 *      --controls`, which fails if a planted bug passes; the log says it ran or why it skipped), versions-check,
 *      preview-check (what link previews get: og:video, the range answers, install.sh for a shell, Apple's
 *      LinkPresentation; the built site in `wrangler dev`).
 *   4. Notes blaze-site's live version, `wrangler deploy`, then the smoke check (below) on the live default. A
 *      failed check rolls blaze-site back to the noted version and exits 1.
 *   5. Lands: a branch off origin/main in SITE_LAND (default /Volumes/Projects/blaze-site-land), with this branch's
 *      changes since the commit main last took (the "Shipped by ... from <rev>" line; --base <rev> names it) applied
 *      three-way, so what others changed in site/ on main stays; install.sh, install.ps1, v0.2 stay main's. Then
 *      commit, push, PR, `gh pr merge --admin`. A conflict stops it, naming the files.
 *
 * The smoke check: the default page in headless Chrome, with and without reduced motion, has no page errors, its
 * scene goes live (`.print[data-live]`) and the canvas changes over a second; the installer that `curl -fsSL
 * https://ix.dev/blaze` gets is byte-identical to the shipped tree's install.sh.
 *
 * Never touches the worker `ra-jit` (the previous site, `?site=v1`): README.md, "Two versions".
 */
import { archiveSite } from "./archive-site";
import { createHash } from "node:crypto";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { chromium } from "playwright-core";
import { exclusiveProcess, heavy, treeLock } from "./heavy";
import { controlsTouched } from "./trample-controls";

const SITE = join(import.meta.dir, "..");
const REPO = join(SITE, "..");
const PREVIEW =
  process.env.SITE_PREVIEW ?? "/Volumes/Projects/blaze-site-preview/site";
const LAND = process.env.SITE_LAND ?? "/Volumes/Projects/blaze-site-land";
const LIVE = "https://ix.dev/blaze/";
const WORKER = "blaze-site";
const BUILT = ["node_modules", "renderer/target", "dist", ".gen", ".wrangler"];

const arg = (name: string) => {
  const i = process.argv.indexOf(`--${name}`);
  return i > 0 ? process.argv[i + 1] : undefined;
};
const has = (name: string) => process.argv.includes(`--${name}`);

/** Runs a command with a timeout; throws naming it, with its output's tail, when it fails or runs out of time. */
async function run(
  cmd: string[],
  cwd: string,
  timeoutMs = 300_000,
  env: Record<string, string> = {},
): Promise<string> {
  const p = Bun.spawn(cmd, {
    cwd,
    stdout: "pipe",
    stderr: "pipe",
    env: { ...process.env, ...env },
  });
  const timer = setTimeout(() => p.kill(), timeoutMs);
  const [out, err] = await Promise.all([
    new Response(p.stdout).text(),
    new Response(p.stderr).text(),
  ]);
  const code = await p.exited;
  clearTimeout(timer);
  if (code !== 0)
    throw new Error(
      `${cmd.join(" ")} (in ${cwd}) exited ${code}${p.signalCode ? ` by ${p.signalCode} after ${timeoutMs} ms` : ""}:\n${(out + err).trim().split("\n").slice(-25).join("\n")}`,
    );
  return out + err;
}
const say = (s: string) => console.log(`site-ship: ${s}`);
const sha = (b: ArrayBuffer | Uint8Array | string) =>
  createHash("sha256")
    .update(typeof b === "string" ? b : new Uint8Array(b))
    .digest("hex")
    .slice(0, 12);

/** The live page's health. Empty when it is well. */
async function smoke(installSha: string): Promise<string[]> {
  const bad: string[] = [];
  const curlish = await fetch(LIVE.replace(/\/$/, ""), {
    headers: { "user-agent": "curl/8", accept: "*/*" },
  });
  const got = sha(await curlish.arrayBuffer());
  if (got !== installSha)
    bad.push(
      `the installer curl gets is ${got}, the shipped install.sh is ${installSha}`,
    );
  const browser = await chromium.launch({
    executablePath:
      "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
    headless: true,
    args: [
      "--enable-unsafe-webgpu",
      "--enable-features=Vulkan,WebGPU",
      "--use-angle=metal",
      "--ignore-gpu-blocklist",
    ],
  });
  try {
    for (const reducedMotion of ["no-preference", "reduce"] as const) {
      const ctx = await browser.newContext({
        viewport: { width: 1440, height: 900 },
        reducedMotion,
      });
      const page = await ctx.newPage();
      const errs: string[] = [];
      page.on("pageerror", (e) => errs.push(e.message));
      page.on("console", (m) => {
        // The Cloudflare Insights beacon is refused by the page's own CSP: known, not this site's code.
        if (m.type() === "error" && !m.text().includes("cloudflareinsights"))
          errs.push(m.text());
      });
      await page.goto(`${LIVE}?ship=${Date.now()}`, {
        waitUntil: "load",
        timeout: 60_000,
      });
      const live = await page
        .waitForSelector(".print[data-live]", { timeout: 30_000 })
        .then(
          () => true,
          () => false,
        );
      let moving = false;
      if (live) {
        const canvas = page.locator("canvas.print-live");
        const a = sha(await canvas.screenshot());
        await page.waitForTimeout(1200);
        moving = sha(await canvas.screenshot()) !== a;
      }
      const title = await page.title();
      say(
        `smoke ${reducedMotion}: title "${title}", live ${live}, moving ${moving}, errors ${errs.length}`,
      );
      if (!live) bad.push(`${reducedMotion}: the scene never went live`);
      if (live && !moving)
        bad.push(
          `${reducedMotion}: the scene is live but did not change in 1.2 s`,
        );
      if (errs.length)
        bad.push(`${reducedMotion}: page errors: ${errs.join(" | ")}`);
      await ctx.close();
    }
  } finally {
    await browser.close();
  }
  return bad;
}

async function liveVersion(): Promise<string> {
  const out = await run(
    ["bunx", "wrangler", "deployments", "list", "--name", WORKER, "--json"],
    PREVIEW,
    120_000,
    { CI: "1" },
  );
  const list = JSON.parse(out.slice(out.indexOf("["))) as {
    versions: { version_id: string; percentage: number }[];
  }[];
  const id = list
    .at(-1)
    ?.versions.find((v) => v.percentage === 100)?.version_id;
  if (!id)
    throw new Error(
      `no live version of ${WORKER} in \`wrangler deployments list\``,
    );
  return id;
}

const installOf = async (dir: string) =>
  sha(await Bun.file(join(dir, "install.sh")).arrayBuffer());

if (has("smoke-only")) {
  const bad = await smoke(await installOf(SITE));
  if (bad.length) {
    console.error(bad.join("\n"));
    process.exit(1);
  }
  say("live page well");
  process.exit(0);
}

let commit = (
  await run(["git", "rev-parse", "--short=10", arg("commit") ?? "HEAD"], REPO)
).trim();
const subject = (
  await run(["git", "log", "-1", "--format=%s", commit], REPO)
).trim();
say(`shipping ${commit} "${subject}"`);
// The preview checkout's one writer for the whole run (another ship, or a lane's pictures --render there, waits); the
// heavy steps below each take one of the Mac's heavy slots too: scripts/heavy.ts.
await exclusiveProcess(treeLock(PREVIEW), `site-ship ${commit}`);

// 1. The commit's site/, and only it.
const scratch = await mkdtemp(join(tmpdir(), "site-ship-"));
/** Archives a commit's site/ into the scratch folder and mirrors it into the preview checkout; returns the archive. */
async function mirror(rev: string): Promise<string> {
  const into = join(scratch, rev);
  await run(["mkdir", "-p", into], REPO);
  await run(
    ["bash", "-c", `git -C '${REPO}' archive ${rev} site | tar -x -C '${into}'`],
    REPO,
  );
  const tree = join(into, "site");
  await run(
    [
      "rsync",
      "-a",
      "--delete",
      ...BUILT.flatMap((b) => ["--exclude", b]),
      `${tree}/`,
      `${PREVIEW}/`,
    ],
    REPO,
  );
  return tree;
}

/**
 * The last shipped commit's site, built beside the preview (its own archive, the preview's node_modules and renderer
 * wasm): hero-startup-check times it alongside this commit (STARTUP_BASE), so a busy Mac's load is not read as the
 * change (hero-startup-check `LOAD_MARGIN`).
 */
async function builtBase(rev: string): Promise<string> {
  const { site } = await archiveSite(rev, PREVIEW, join(scratch, `base-${rev}`));
  await run(["bun", "run", "build"], site, 300_000);
  return site;
}

let shippedRev: Promise<string> | undefined;
/** The commit main last took from this branch: --base, else main's last "Shipped by site/scripts/site-ship.ts from <rev>". */
function shippedFrom(): Promise<string> {
  shippedRev ??= (async () => {
    const base = arg("base");
    if (base) return base;
    await run(["git", "fetch", "-q", "origin", "main"], LAND, 120_000);
    const last = (
      await run(["git", "log", "-1", "--format=%B", "--grep", "Shipped by site/scripts/site-ship.ts from", "origin/main"], LAND)
    ).trim();
    const from = /Shipped by site\/scripts\/site-ship\.ts from (\w+)/.exec(last)?.[1];
    if (!from)
      throw new Error(
        'main has no commit "Shipped by site/scripts/site-ship.ts from <rev>": name the commit main last took from this branch with --base <rev>',
      );
    return from;
  })();
  return shippedRev;
}

/**
 * Step 3's trample controls (scripts/trample-controls.ts): runs `hero-trample-check --quick --controls` in the
 * preview checkout when the range shipped touches one of their inputs, else skips; says which, and why. Throws when a
 * control passes (a planted bug the quick runs no longer reach).
 */
async function trampleControls(from: string, c: string): Promise<void> {
  const paths = (await git(["diff", "--name-only", from, c, "--", "site"]))
    .split("\n")
    .filter(Boolean)
    .map((f) => f.replace(/^site\//, ""));
  const touched = controlsTouched(paths);
  if (!touched.length) {
    say(`trample controls skipped: ${from}..${c} changes ${paths.length} file(s) in site/, none of their inputs (scripts/trample-controls.ts)`);
    return;
  }
  say(`trample controls: ${from}..${c} touches ${touched.slice(0, 6).join(", ")}${touched.length > 6 ? ` and ${touched.length - 6} more` : ""}; running hero-trample-check --quick --controls`);
  const out = await run(["bun", "scripts/hero-trample-check.ts", "--quick", "--controls"], PREVIEW, 900_000);
  say(`trample controls ran: ${out.trim().split("\n").at(-1)?.replace(/^hero-trample-check --controls: /, "")}`);
}

type Picture = { name: string; file: string; why: string[] };
/** Git, through a private index when `index` is given. Missing revs give "" with --verify. */
const git = (args: string[], index?: string) =>
  run(["git", ...args], REPO, 120_000, index ? { GIT_INDEX_FILE: index } : {}).then((s) => s.trim());
const blobAt = (rev: string, rel: string) =>
  git(["rev-parse", "-q", "--verify", `${rev}:${rel}`]).catch(() => "");

/**
 * Step 2: re-renders the stale pictures of the tree in the preview checkout (the archive of `c`) and commits them on
 * `c`. Returns the commit to ship: `c` when none was stale, else the pictures' commit.
 */
async function freshenPictures(c: string): Promise<string> {
  const stale = (await run(["bun", "scripts/pictures.ts", "--json"], PREVIEW, 120_000))
    .split("\n")
    .filter((l) => l.startsWith("{"))
    .map((l) => JSON.parse(l) as Picture);
  if (!stale.length) {
    say("pictures: all fresh");
    return c;
  }
  say(`pictures: ${stale.length} stale (${stale.map((s) => s.name).join(", ")}): re-rendering them from ${c}`);
  const t0 = performance.now();
  await run(["bun", "scripts/pictures.ts", "--render"], PREVIEW, 900_000);
  const secs = ((performance.now() - t0) / 1000).toFixed(1);
  const manifest = (await Bun.file(join(PREVIEW, "scripts/pictures.json")).json()) as Record<
    string,
    { file: string; inputs: Record<string, string> }
  >;
  const cFull = await git(["rev-parse", c]);
  const changed: { rel: string; blob: string; from: string }[] = [];
  for (const p of [...Object.values(manifest).map((e) => e.file), "scripts/pictures.json"]) {
    const rel = `site/${p}`;
    const blob = await git(["hash-object", "-w", join(PREVIEW, p)]);
    if (blob !== (await blobAt(cFull, rel))) changed.push({ rel, blob, from: join(PREVIEW, p) });
  }
  const names = stale.map((s) => s.name);
  const message = [
    `pictures: ${names.length} re-rendered from ${c}, whose scene they were stale for`,
    stale.map((s) => `- ${s.file}: ${s.why[0]}${s.why.length > 1 ? ` (+${s.why.length - 1})` : ""}`).join("\n"),
    `Rendered by site/scripts/site-ship.ts from the archive of ${c} (bun scripts/pictures.ts --render, ${secs} s); scripts/pictures.json records each one's inputs.`,
  ].join("\n\n");
  const index = join(scratch, "pictures.index");
  const commitOn = async (parent: string) => {
    await rm(index, { force: true });
    await git(["read-tree", parent], index);
    for (const ch of changed) await git(["update-index", "--add", "--cacheinfo", `100644,${ch.blob},${ch.rel}`], index);
    const tree = await git(["write-tree"], index);
    return git(["commit-tree", tree, "-p", parent, "-m", message]);
  };
  const shipped = await commitOn(cFull);
  await git(["update-ref", "refs/site-ship/shipped", shipped]);
  say(`pictures: ${names.length} re-rendered in ${secs} s, ${changed.length} files changed: ${shipped.slice(0, 10)} on ${c}`);

  // Onto the branch: what the pictures were made from, and the pictures themselves.
  const watched = [
    ...new Set([
      "site/scripts/pictures.ts",
      ...changed.map((ch) => ch.rel),
      ...names.flatMap((n) => Object.keys(manifest[n]?.inputs ?? {}).map((k) => `site/${k.split("#")[0]}`)),
    ]),
  ];
  const ref = await git(["symbolic-ref", "-q", "HEAD"]);
  for (let attempt = 0; attempt < 3; attempt++) {
    const tip = await git(["rev-parse", "HEAD"]);
    let onto = shipped;
    if (tip !== cFull) {
      const touched = (await git(["diff", "--no-ext-diff", "--name-only", cFull, tip, "--", ...watched])).split("\n").filter(Boolean);
      if (touched.length) {
        say(`pictures: ${ref} moved past ${c} and changed their inputs since (${touched.slice(0, 4).join(", ")}): ${shipped.slice(0, 10)} ships but stays off the branch (refs/site-ship/shipped); the next ship renders the tip's`);
        return shipped.slice(0, 10);
      }
      onto = await commitOn(tip);
    }
    const moved = await git(["update-ref", "-m", "site-ship: pictures", ref, onto, tip]).then(
      () => true,
      () => false,
    );
    if (!moved) continue; // a lane committed at that moment: look again
    // The lanes' index and files follow the new tip for these paths only, and only where nobody changed them.
    for (const ch of changed) {
      const before = await blobAt(tip, ch.rel);
      const staged = (await git(["ls-files", "-s", "--", ch.rel])).split(/\s+/)[1] ?? "";
      if (staged === before) await git(["update-index", "--add", "--cacheinfo", `100644,${ch.blob},${ch.rel}`]);
      else say(`pictures: ${ch.rel} is staged by someone else: their entry is left`);
      const file = join(REPO, ch.rel);
      const onDisk = (await Bun.file(file).exists()) ? await git(["hash-object", file]) : "";
      if (onDisk === before) await Bun.write(file, Bun.file(ch.from));
      else say(`pictures: ${ch.rel} has someone's own change in the working tree: left as it is`);
    }
    say(`pictures: ${ref.replace("refs/heads/", "")} is now ${onto.slice(0, 10)}${onto === shipped ? "" : ` (the same pictures on its tip; ${shipped.slice(0, 10)} ships)`}`);
    return shipped.slice(0, 10);
  }
  throw new Error(`pictures: ${ref} kept moving; ${shipped.slice(0, 10)} (refs/site-ship/shipped) has the pictures: ship it with --commit`);
}

/**
 * Step 5, run first: lands this branch's changes from..to on main, applied three-way: never the tree copied over main,
 * which would undo what others changed in site/ on main meanwhile (#3119 undid #3116's edits that way). Landing waits
 * for no check: the deploy that follows is what gates the live page, and a slow or stuck deploy no longer holds work
 * off main (the night of 2026-12-06 a ship waited hours for a slot and landed nothing).
 */
async function landed(from: string, to: string): Promise<void> {
  if (from === to) return say(`main already took ${to}: nothing to land`);
  const title = (await run(["git", "log", "-1", "--format=%s", to], REPO)).trim();
  const branch = `site-ship-${to}`;
  await run(["git", "fetch", "-q", "origin", "main"], LAND, 120_000);
  await run(["git", "checkout", "-q", "-B", branch, "origin/main"], LAND);
  const patch = join(scratch, "land.patch");
  await run(
    [
      "bash",
      "-c",
      `git -C '${REPO}' diff --no-ext-diff --no-color --binary ${from} ${to} -- site ':!site/install.sh' ':!site/install.ps1' ':!site/v0.2' > '${patch}'`,
    ],
    REPO,
  );
  say(`landing the changes ${from}..${to}`);
  if ((await Bun.file(patch).size) > 0) {
    try {
      await run(["git", "apply", "-3", "--index", patch], LAND);
    } catch (e) {
      throw new Error(
        `the changes ${from}..${to} do not apply to main cleanly (someone changed the same lines there); resolve in ${LAND} and land by hand:\n${(e as Error).message}`,
      );
    }
  }
  const changed = (
    await run(["git", "status", "--porcelain", "--", "site"], LAND)
  ).trim();
  if (!changed) say("main already has this tree: nothing to land");
  else {
    await run(["git", "add", "-A", "site"], LAND);
    await run(
      [
        "git",
        "commit",
        "-q",
        "-m",
        title,
        "-m",
        `Shipped by site/scripts/site-ship.ts from ${to}.`,
      ],
      LAND,
    );
    await run(
      ["git", "push", "-q", "-f", "-u", "origin", branch],
      LAND,
      180_000,
    );
    const body = `Site-only. Tree of ${to}, landed before its deploy: site-ship then builds it, runs check, check:wgsl, check:hero, versions-check and preview-check, deploys it to ${LIVE} and checks the live page, rolling the deploy back if that fails.`;
    const url = (
      await run(
        [
          "gh",
          "pr",
          "create",
          "--base",
          "main",
          "--head",
          branch,
          "--title",
          `site: ${title}`.slice(0, 120),
          "--body",
          body,
        ],
        LAND,
        120_000,
      )
    )
      .trim()
      .split("\n")
      .at(-1)!;
    await run(
      ["gh", "pr", "merge", url, "--admin", "--squash"],
      LAND,
      180_000,
    );
    const state = (
      await run(
        ["gh", "pr", "view", url, "--json", "state", "--jq", ".state"],
        LAND,
        60_000,
      )
    ).trim();
    say(`landed ${url}: ${state}`);
  }
}

/** The commit live now as far as this Mac knows: refs/site-ship/live, set after a deploy's live check passes; else
 * what main last took (a fresh Mac). The base for the startup timing and the trample controls' range. */
async function deployedFrom(): Promise<string> {
  const live = (await git(["rev-parse", "-q", "--verify", "refs/site-ship/live"]).catch(() => "")).trim();
  return live ? live.slice(0, 10) : shippedFrom();
}

try {
  let tree = await mirror(commit);

  if (has("controls-only")) {
    await run(["bun", "install", "--frozen-lockfile"], PREVIEW, 180_000);
    await heavy(`site-ship ${commit}: trample controls`, async () => trampleControls(await deployedFrom(), commit));
    process.exit(0);
  }

  // 5 first: land on main, before any check (see landed()).
  const mainHad = await shippedFrom();
  if (!has("no-land") && !has("pictures-only")) await landed(mainHad, commit);
  if (has("land-only")) process.exit(0);
  const liveWas = await deployedFrom();
  const landedAs = commit;

  // 2. The pictures from the scene, fresh for this commit (they ship as their own commit on it).
  {
    await run(["bun", "install", "--frozen-lockfile"], PREVIEW, 180_000);
    const fresh = await freshenPictures(commit);
    if (fresh !== commit) {
      commit = fresh;
      tree = await mirror(commit);
    }
  }

  // 3. Build and check where the build outputs live.
  if (has("pictures-only")) say(`pictures-only: ${commit} is the commit to ship`);
  else {
    await heavy(`site-ship ${commit}: build and checks`, async () => {
      const base = await builtBase(liveWas);
      say(`startup timed against the build of ${liveWas}, the last commit deployed (${base})`);
      for (const script of ["build", "check", "check:wgsl"]) {
        await run(["bun", "run", script], PREVIEW, 600_000);
        say(`${script} passes`);
      }
      // check:hero step by step (package.json's chain, as written there): each with its own limit, so a hang fails at
      // the step that hangs and the chain's whole length (17 steps, past 10 minutes on a busy Mac) is no limit; each
      // step's time in the log, so the next one to grow is seen.
      const chain = String((await Bun.file(join(PREVIEW, "package.json")).json()).scripts["check:hero"]);
      const t0 = performance.now();
      for (const step of chain.split("&&").map((s) => s.trim())) {
        const t1 = performance.now();
        await run(["bash", "-c", step], PREVIEW, 900_000, { STARTUP_BASE: base });
        say(`check:hero: ${step.replace(/^bun scripts\//, "")} passes in ${((performance.now() - t1) / 1000).toFixed(0)} s`);
      }
      say(`check:hero passes in ${((performance.now() - t0) / 1000).toFixed(0)} s`);
      await trampleControls(liveWas, commit);
      await run(["bun", "scripts/versions-check.ts"], PREVIEW, 60_000);
      await run(["bun", "scripts/preview-check.ts"], PREVIEW, 300_000);
      say("preview-check passes");
    });

    // 4. Deploy, check live, roll back on failure.
    const before = await liveVersion();
    const out = await run(["bunx", "wrangler", "deploy"], PREVIEW, 300_000, {
      CI: "1",
    });
    const now = /Current Version ID: (\S+)/.exec(out)?.[1] ?? "(unknown)";
    say(`deployed ${WORKER} ${now} (was ${before})`);
    await Bun.sleep(5000);
    const bad = await smoke(await installOf(tree));
    if (bad.length) {
      console.error(bad.join("\n"));
      await run(
        [
          "bunx",
          "wrangler",
          "rollback",
          before,
          "--name",
          WORKER,
          "--message",
          `site-ship: ${commit} failed its live check`,
          "-y",
        ],
        PREVIEW,
        120_000,
        { CI: "1" },
      );
      say(`ROLLED BACK ${WORKER} to ${before}`);
      process.exit(1);
    }
    say("live page well");
    await git(["update-ref", "refs/site-ship/live", commit]);
    // The pictures commit step 2 may have made lands too, now that it is live.
    if (!has("no-land") && commit !== landedAs) await landed(landedAs, commit);
  }
} finally {
  await rm(scratch, { recursive: true, force: true });
}
