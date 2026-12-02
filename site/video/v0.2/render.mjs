#!/usr/bin/env bun
/**
 * Parallel 4K60 Headless Chrome CDP -> FFmpeg renderer for Blaze v0.2 launch video.
 * Zero external npm dependencies (uses Bun, local Google Chrome, and ffmpeg).
 */
import { existsSync, mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";

const HERE = dirname(new URL(import.meta.url).pathname);
const SITE_STATIC = resolve(HERE, "../../static");
const CFG_PATH = join(HERE, "config.json");
const CFG = JSON.parse(readFileSync(CFG_PATH, "utf8"));

const CHROME =
  process.env.CHROME_BIN ||
  "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome";

// CLI args
let previewsOnly = false;
let outDir = join(HERE, "out");
let numWorkers = 10;
for (let i = 2; i < process.argv.length; i++) {
  const a = process.argv[i];
  if (a === "--previews") previewsOnly = true;
  else if (a === "--out-dir" && process.argv[i + 1]) outDir = resolve(process.argv[++i]);
  else if (a === "--workers" && process.argv[i + 1]) numWorkers = Math.max(1, parseInt(process.argv[++i], 10));
}

mkdirSync(outDir, { recursive: true });

const FPS = CFG.fps || 60;
const TOTAL_FRAMES = Math.round((CFG.durationSeconds || 48.0) * FPS);

// Exact midpoint frames for each of the 7 scenes (matching the richest animated moment)
const PREVIEW_FRAMES = new Map([
  [Math.round(2.8 * FPS),  "preview_scene_1.png"],
  [Math.round(9.6 * FPS),  "preview_scene_2.png"],
  [Math.round(18.0 * FPS), "preview_scene_3.png"],
  [Math.round(26.2 * FPS), "preview_scene_4.png"],
  [Math.round(32.6 * FPS), "preview_scene_5.png"],
  [Math.round(39.6 * FPS), "preview_scene_6.png"],
  [Math.round(46.2 * FPS), "preview_scene_7.png"],
]);

if (!existsSync(CHROME)) {
  console.error(`Chrome binary not found at: ${CHROME}`);
  process.exit(1);
}

// 1. Minimal local static HTTP server for scene.html + fonts + brand SVG
const MIME = {
  ".html": "text/html; charset=utf-8",
  ".json": "application/json; charset=utf-8",
  ".svg": "image/svg+xml",
  ".woff2": "font/woff2",
  ".png": "image/png",
  ".js": "text/javascript; charset=utf-8",
};

const server = Bun.serve({
  hostname: "127.0.0.1",
  port: 0,
  fetch(req) {
    const u = new URL(req.url);
    const pathname = decodeURIComponent(u.pathname);
    let filePath = null;
    if (pathname === "/" || pathname === "/scene.html") {
      filePath = join(HERE, "scene.html");
    } else if (pathname.startsWith("/static/")) {
      const rel = pathname.slice("/static/".length);
      if (!rel.includes("..")) filePath = join(SITE_STATIC, rel);
    }
    if (!filePath || !existsSync(filePath)) {
      return new Response("Not found", { status: 404 });
    }
    const ext = filePath.slice(filePath.lastIndexOf("."));
    return new Response(Bun.file(filePath), {
      headers: { "Content-Type": MIME[ext] || "application/octet-stream" },
    });
  },
});

const SCENE_URL = `http://127.0.0.1:${server.port}/scene.html`;
console.log(`Serving scene at ${SCENE_URL}`);

// 2. Chrome CDP helper
async function launchChromeWorker(workerId) {
  const dbgPort = 29100 + workerId + (process.pid % 1000);
  const profileDir = `/tmp/blaze-v02-chrome-${process.pid}-${workerId}`;
  rmSync(profileDir, { recursive: true, force: true });

  const proc = Bun.spawn(
    [
      CHROME,
      "--headless=new",
      "--no-sandbox",
      "--disable-gpu-sandbox",
      "--disable-background-timer-throttling",
      "--disable-renderer-backgrounding",
      "--disable-dev-shm-usage",
      "--hide-scrollbars",
      "--mute-audio",
      "--force-color-profile=srgb",
      `--remote-debugging-port=${dbgPort}`,
      `--user-data-dir=${profileDir}`,
      SCENE_URL,
    ],
    { stdout: "ignore", stderr: "ignore" }
  );

  let wsUrl = "";
  for (let i = 0; i < 80; i++) {
    try {
      const res = await fetch(`http://127.0.0.1:${dbgPort}/json/list`);
      const list = await res.json();
      const page = list.find((t) => t.type === "page" && t.webSocketDebuggerUrl);
      if (page) {
        wsUrl = page.webSocketDebuggerUrl;
        break;
      }
    } catch {}
    await Bun.sleep(100);
  }
  if (!wsUrl) {
    proc.kill();
    throw new Error(`Worker ${workerId}: failed to connect to Chrome CDP on port ${dbgPort}`);
  }

  const ws = new WebSocket(wsUrl);
  await new Promise((resolveOpen, rejectOpen) => {
    ws.addEventListener("open", resolveOpen, { once: true });
    ws.addEventListener("error", rejectOpen, { once: true });
  });

  let nextId = 1;
  const pending = new Map();
  ws.addEventListener("message", (ev) => {
    const msg = JSON.parse(ev.data);
    if (msg.id && pending.has(msg.id)) {
      const { res, rej } = pending.get(msg.id);
      pending.delete(msg.id);
      if (msg.error) rej(new Error(msg.error.message));
      else res(msg.result);
    }
  });

  const send = (method, params = {}) =>
    new Promise((res, rej) => {
      const id = nextId++;
      pending.set(id, { res, rej });
      ws.send(JSON.stringify({ id, method, params }));
    });

  // Wait until page & fonts are completely ready
  await send("Emulation.setDeviceMetricsOverride", {
    width: 1920,
    height: 1080,
    deviceScaleFactor: 2,
    mobile: false,
  });

  for (let i = 0; i < 60; i++) {
    const r = await send("Runtime.evaluate", {
      expression: "Boolean(window.__initConfig && window.__setFrame)",
      returnByValue: true,
    });
    if (r?.result?.value === true) break;
    await Bun.sleep(100);
  }

  await send("Runtime.evaluate", {
    expression: `document.fonts.ready.then(() => window.__initConfig(${JSON.stringify(CFG)}))`,
    awaitPromise: true,
    returnByValue: true,
  });

  async function captureFrame(frameIdx) {
    await send("Runtime.evaluate", {
      expression: `window.__setFrame(${frameIdx})`,
      returnByValue: true,
    });
    const res = await send("Page.captureScreenshot", {
      format: "png",
      optimizeForSpeed: true,
    });
    return Buffer.from(res.data, "base64");
  }

  async function close() {
    try { ws.close(); } catch {}
    try { proc.kill(); } catch {}
    try { await proc.exited; } catch {}
    rmSync(profileDir, { recursive: true, force: true });
  }

  return { workerId, captureFrame, close };
}

// 3. Mode A: Fast 7-scene 4K preview render (~3s)
if (previewsOnly) {
  const t0 = performance.now();
  const worker = await launchChromeWorker(0);
  try {
    for (const [frameIdx, name] of PREVIEW_FRAMES.entries()) {
      const png = await worker.captureFrame(frameIdx);
      const outPath = join(outDir, name);
      writeFileSync(outPath, png);
      console.log(`Captured ${name} (frame ${frameIdx}, t=${(frameIdx / FPS).toFixed(2)}s, ${(png.length / 1024).toFixed(0)} KB)`);
    }
  } finally {
    await worker.close();
    server.stop(true);
  }
  console.log(`All 7 4K previews captured in ${((performance.now() - t0) / 1000).toFixed(2)}s.`);
  process.exit(0);
}

// 4. Mode B: Full 4K60 + 1080p60 render with synthesized loudness-normalized audio
const tStart = performance.now();
const wavPath = join(outDir, ".soundtrack_raw.wav");
const aacPath = join(outDir, ".soundtrack_norm.m4a");
const mp44k = join(outDir, "blaze-v0.2-launch-4k60.mp4");
const mp41080 = join(outDir, "blaze-v0.2-launch-1080p60.mp4");

console.log("Step 1/3: Synthesizing 48 kHz stereo soundtrack...");
{
  const p = Bun.spawnSync(["bun", join(HERE, "audio.mjs"), wavPath, CFG_PATH], {
    stdout: "inherit",
    stderr: "inherit",
  });
  if (p.exitCode !== 0) process.exit(p.exitCode);

  const norm = Bun.spawnSync(
    [
      "ffmpeg",
      "-y",
      "-hide_banner",
      "-loglevel", "error",
      "-i", wavPath,
      "-af", "loudnorm=I=-16:TP=-1.5:LRA=11",
      "-ar", "48000",
      "-ac", "2",
      "-c:a", "aac",
      "-b:a", "192k",
      aacPath,
    ],
    { stdout: "inherit", stderr: "inherit" }
  );
  if (norm.exitCode !== 0) process.exit(norm.exitCode);
}

console.log(`Step 2/3: Launching ${numWorkers} parallel 4K Chrome workers for ${TOTAL_FRAMES} frames @ ${FPS} FPS...`);
const workers = await Promise.all(
  Array.from({ length: numWorkers }, (_, i) => launchChromeWorker(i))
);

// Spawn single FFmpeg pipeline encoding BOTH native 4K60 and Lanczos-supersampled 1080p60!
const ffmpeg = Bun.spawn(
  [
    "ffmpeg",
    "-y",
    "-hide_banner",
    "-loglevel", "warning",
    "-f", "image2pipe",
    "-vcodec", "png",
    "-framerate", String(FPS),
    "-i", "pipe:0",
    "-i", aacPath,
    "-filter_complex", "[0:v]split=2[v4k][v1080in];[v1080in]scale=1920:1080:flags=lanczos[v1080]",
    // Output 1: 4K60 UHD (X.com max 4K60)
    "-map", "[v4k]",
    "-map", "1:a",
    "-c:v", "libx264",
    "-preset", "slow",
    "-crf", "16",
    "-pix_fmt", "yuv420p",
    "-profile:v", "high",
    "-level:v", "5.1",
    "-r", String(FPS),
    "-g", String(FPS * 2),
    "-color_primaries", "bt709",
    "-color_trc", "bt709",
    "-colorspace", "bt709",
    "-c:a", "copy",
    "-shortest",
    "-movflags", "+faststart",
    mp44k,
    // Output 2: 1080p60 (Lanczos supersampled from 4K)
    "-map", "[v1080]",
    "-map", "1:a",
    "-c:v", "libx264",
    "-preset", "slow",
    "-crf", "16",
    "-pix_fmt", "yuv420p",
    "-profile:v", "high",
    "-level:v", "4.2",
    "-r", String(FPS),
    "-g", String(FPS * 2),
    "-color_primaries", "bt709",
    "-color_trc", "bt709",
    "-colorspace", "bt709",
    "-c:a", "copy",
    "-shortest",
    "-movflags", "+faststart",
    mp41080,
  ],
  {
    stdin: "pipe",
    stdout: "inherit",
    stderr: "inherit",
  }
);

// Sliding-window parallel frame producer -> ordered FFmpeg consumer
let nextDispatch = 0;
let nextWrite = 0;
const readyFrames = new Map();
const MAX_IN_FLIGHT = numWorkers * 3;
let fatalErr = null;
let flushing = false;

async function drainReady() {
  if (flushing) return;
  flushing = true;
  try {
    while (readyFrames.has(nextWrite)) {
      const buf = readyFrames.get(nextWrite);
      readyFrames.delete(nextWrite);
      const previewName = PREVIEW_FRAMES.get(nextWrite);
      if (previewName) {
        writeFileSync(join(outDir, previewName), buf);
      }
      ffmpeg.stdin.write(buf);
      nextWrite++;
      if (nextWrite % 180 === 0 || nextWrite === TOTAL_FRAMES) {
        const elapsed = (performance.now() - tStart) / 1000;
        const fpsEff = nextWrite / Math.max(0.1, elapsed);
        const pct = ((nextWrite / TOTAL_FRAMES) * 100).toFixed(1);
        console.log(`Progress: ${nextWrite}/${TOTAL_FRAMES} (${pct}%) — ${fpsEff.toFixed(1)} fps eff (${elapsed.toFixed(1)}s)`);
      }
    }
    await ffmpeg.stdin.flush();
  } finally {
    flushing = false;
  }
}

async function runWorker(worker) {
  while (!fatalErr) {
    // Backpressure so memory stays bounded
    while (nextDispatch - nextWrite >= MAX_IN_FLIGHT && !fatalErr) {
      await drainReady();
      await Bun.sleep(10);
    }
    const f = nextDispatch++;
    if (f >= TOTAL_FRAMES) break;
    try {
      const png = await worker.captureFrame(f);
      readyFrames.set(f, png);
      if (f === nextWrite) {
        await drainReady();
      }
    } catch (err) {
      fatalErr = err;
      throw err;
    }
  }
}

try {
  await Promise.all(workers.map((w) => runWorker(w)));
  await drainReady();
  ffmpeg.stdin.end();
  console.log("Step 3/3: Finalizing H.264 4K60 + 1080p60 MP4 streams (+faststart)...");
  const exitCode = await ffmpeg.exited;
  if (exitCode !== 0) {
    throw new Error(`ffmpeg exited with code ${exitCode}`);
  }
} finally {
  await Promise.all(workers.map((w) => w.close()));
  server.stop(true);
  rmSync(wavPath, { force: true });
  rmSync(aacPath, { force: true });
}

const totalSec = ((performance.now() - tStart) / 1000).toFixed(1);
console.log(`Done in ${totalSec}s!`);
console.log(`  4K60:    ${mp44k}`);
console.log(`  1080p60: ${mp41080}`);
