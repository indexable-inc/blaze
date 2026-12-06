/**
 * Ships one commit of the site: deploys it to https://ix.dev/blaze, checks the live page, rolls back if the check
 * fails, then lands the same tree on main by pull request and admin merge. One command instead of the hand steps
 * (copy into the preview checkout, build, check, deploy, smoke, open a PR, merge).
 *
 *   bun scripts/site-ship.ts                      # HEAD of this checkout
 *   bun scripts/site-ship.ts --commit 9cd240d15f  # one commit, whatever the working tree holds
 *   bun scripts/site-ship.ts --no-land            # deploy and check only
 *   bun scripts/site-ship.ts --smoke-only         # check the live page, change nothing
 *   bun scripts/site-ship.ts --land-only          # land on main only (after a run whose deploy passed and landing failed)
 *
 * It ships a commit, never the working tree, so builders' unfinished edits in the tree cannot go out. Steps:
 *   1. `git archive <commit> site` into a scratch folder, mirrored into the preview checkout (SITE_PREVIEW, default
 *      /Volumes/Projects/blaze-site-preview/site), which keeps node_modules and the renderer's wasm (gitignored).
 *   2. There: install, build, `check`, `check:wgsl`, `check:hero`, versions-check.
 *   3. Notes blaze-site's live version, `wrangler deploy`, then the smoke check (below) on the live default. A
 *      failed check rolls blaze-site back to the noted version and exits 1.
 *   4. Lands: a branch off origin/main in SITE_LAND (default /Volumes/Projects/blaze-site-land), with this branch's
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
import { createHash } from "node:crypto";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { chromium } from "playwright-core";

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

const commit = (
  await run(["git", "rev-parse", "--short=10", arg("commit") ?? "HEAD"], REPO)
).trim();
const subject = (
  await run(["git", "log", "-1", "--format=%s", commit], REPO)
).trim();
say(`shipping ${commit} "${subject}"`);

// 1. The commit's site/, and only it.
const scratch = await mkdtemp(join(tmpdir(), "site-ship-"));
try {
  await run(
    [
      "bash",
      "-c",
      `git -C '${REPO}' archive ${commit} site | tar -x -C '${scratch}'`,
    ],
    REPO,
  );
  const tree = join(scratch, "site");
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

  // 2. Build and check where the build outputs live.
  let now = "(not deployed by this run)";
  if (!has("land-only")) {
    await run(["bun", "install", "--frozen-lockfile"], PREVIEW, 180_000);
    for (const script of ["build", "check", "check:wgsl", "check:hero"]) {
      await run(["bun", "run", script], PREVIEW, 600_000);
      say(`${script} passes`);
    }
    await run(["bun", "scripts/versions-check.ts"], PREVIEW, 60_000);

    // 3. Deploy, check live, roll back on failure.
    const before = await liveVersion();
    const out = await run(["bunx", "wrangler", "deploy"], PREVIEW, 300_000, {
      CI: "1",
    });
    now = /Current Version ID: (\S+)/.exec(out)?.[1] ?? "(unknown)";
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
  }

  // 4. Land on main.
  if (!has("no-land")) {
    // Lands this branch's changes since the last ship, applied three-way onto main: never the tree copied over main,
    // which would undo what others changed in site/ on main meanwhile (#3119 undid #3116's edits that way).
    const branch = `site-ship-${commit}`;
    await run(["git", "fetch", "-q", "origin", "main"], LAND, 120_000);
    await run(["git", "checkout", "-q", "-B", branch, "origin/main"], LAND);
    const last = (
      await run(
        [
          "git",
          "log",
          "-1",
          "--format=%B",
          "--grep",
          "Shipped by site/scripts/site-ship.ts from",
          "origin/main",
        ],
        LAND,
      )
    ).trim();
    const from =
      arg("base") ??
      /Shipped by site\/scripts\/site-ship\.ts from (\w+)/.exec(last)?.[1];
    if (!from)
      throw new Error(
        'main has no commit "Shipped by site/scripts/site-ship.ts from <rev>": name the commit main last took from this branch with --base <rev>',
      );
    const patch = join(scratch, "land.patch");
    await run(
      [
        "bash",
        "-c",
        `git -C '${REPO}' diff --no-ext-diff --no-color --binary ${from} ${commit} -- site ':!site/install.sh' ':!site/install.ps1' ':!site/v0.2' > '${patch}'`,
      ],
      REPO,
    );
    say(`landing the changes ${from}..${commit}`);
    if ((await Bun.file(patch).size) > 0) {
      try {
        await run(["git", "apply", "-3", "--index", patch], LAND);
      } catch (e) {
        throw new Error(
          `the changes ${from}..${commit} do not apply to main cleanly (someone changed the same lines there); resolve in ${LAND} and land by hand:\n${(e as Error).message}`,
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
          subject,
          "-m",
          `Shipped by site/scripts/site-ship.ts from ${commit}; live as ${WORKER} ${now}.`,
        ],
        LAND,
      );
      await run(
        ["git", "push", "-q", "-f", "-u", "origin", branch],
        LAND,
        180_000,
      );
      const body = `Site-only. Tree of ${commit}, deployed as ${WORKER} ${now} and checked live by site/scripts/site-ship.ts: build, check, check:wgsl, check:hero, versions-check, then the live default page in Chrome (no page errors, scene live and moving, with and without reduced motion) and the curl installer byte-identical.`;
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
            `site: ${subject}`.slice(0, 120),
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
} finally {
  await rm(scratch, { recursive: true, force: true });
}
