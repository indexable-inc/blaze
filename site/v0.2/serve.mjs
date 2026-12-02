#!/usr/bin/env bun
/**
 * Local zero-dependency server for the Blaze v0.2 interactive WebGPU walkthrough.
 * Usage: bun site/v0.2/serve.mjs [--port 4321]
 */
import { existsSync } from "node:fs";
import { dirname, join, resolve } from "node:path";

const HERE = dirname(new URL(import.meta.url).pathname);
const SITE_STATIC = resolve(HERE, "../static");

let port = 4321;
for (let i = 2; i < process.argv.length; i++) {
  if (process.argv[i] === "--port" && process.argv[i + 1]) {
    port = parseInt(process.argv[++i], 10);
  }
}

const MIME = {
  ".html": "text/html; charset=utf-8",
  ".json": "application/json; charset=utf-8",
  ".wgsl": "text/plain; charset=utf-8",
  ".metal": "text/plain; charset=utf-8",
  ".svg": "image/svg+xml",
  ".woff2": "font/woff2",
  ".png": "image/png",
  ".js": "text/javascript; charset=utf-8",
};

const server = Bun.serve({
  hostname: "127.0.0.1",
  port,
  fetch(req) {
    const u = new URL(req.url);
    const pathname = decodeURIComponent(u.pathname);
    let filePath = null;
    if (pathname === "/" || pathname === "/index.html") {
      filePath = join(HERE, "index.html");
    } else if (pathname.startsWith("/static/")) {
      const rel = pathname.slice("/static/".length);
      if (!rel.includes("..")) filePath = join(SITE_STATIC, rel);
    } else {
      const rel = pathname.replace(/^\/+/, "");
      if (!rel.includes("..")) filePath = join(HERE, rel);
    }
    if (!filePath || !existsSync(filePath)) {
      return new Response("Not found", { status: 404 });
    }
    const ext = filePath.slice(filePath.lastIndexOf("."));
    return new Response(Bun.file(filePath), {
      headers: {
        "Content-Type": MIME[ext] || "application/octet-stream",
        "Cache-Control": "no-store",
      },
    });
  },
});

console.log(`Blaze v0.2 WebGPU walkthrough running at http://localhost:${server.port}/`);
