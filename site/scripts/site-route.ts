/**
 * Which worker answers https://ix.dev/blaze: shows it, or points the zone route `ix.dev/blaze*` at another worker in
 * one call, with no moment where the route has none (README.md, "Two versions").
 *
 *   bun scripts/site-route.ts                 # the ix.dev routes that touch /blaze, and their workers
 *   bun scripts/site-route.ts blaze-site      # this tree in front (it passes visitors who did not opt in to ra-jit)
 *   bun scripts/site-route.ts ra-jit          # the previous site alone: undoes the opt-in for everyone at once
 *
 * It uses `CLOUDFLARE_API_TOKEN` when set, else wrangler's own login (`bunx wrangler whoami` refreshes it). Cloudflare
 * does not rank `ix.dev/blaze/*` above `ix.dev/blaze*` (tried on 2026-12-05: the first one never received a request),
 * so the one route is moved rather than a second one added.
 */
import { homedir } from 'node:os';

const ZONE = 'ix.dev';
const PATTERN = 'ix.dev/blaze*';
const WORKERS = ['blaze-site', 'ra-jit'];

async function token(): Promise<string> {
	if (process.env.CLOUDFLARE_API_TOKEN) return process.env.CLOUDFLARE_API_TOKEN;
	const cfg = await Bun.file(`${homedir()}/.wrangler/config/default.toml`).text();
	const t = /oauth_token\s*=\s*"([^"]+)"/.exec(cfg)?.[1];
	if (!t) throw new Error('no CLOUDFLARE_API_TOKEN and no wrangler login: run `bunx wrangler login`');
	return t;
}

interface Route {
	id: string;
	pattern: string;
	script?: string;
}

const auth = { authorization: `Bearer ${await token()}`, 'content-type': 'application/json' };
async function api<T>(path: string, init: RequestInit = {}): Promise<T> {
	const res = await fetch(`https://api.cloudflare.com/client/v4${path}`, { ...init, headers: auth });
	const body = (await res.json()) as { success: boolean; errors?: unknown; result: T };
	if (!body.success) throw new Error(`${init.method ?? 'GET'} ${path}: ${JSON.stringify(body.errors)}`);
	return body.result;
}

const zone = (await api<{ id: string }[]>(`/zones?name=${ZONE}`))[0]?.id;
if (!zone) throw new Error(`no zone ${ZONE} in this account`);
const routes = await api<Route[]>(`/zones/${zone}/workers/routes`);
const show = (list: Route[]) => {
	for (const r of list.filter((x) => x.pattern.includes('/blaze'))) console.log(`${r.pattern} -> ${r.script ?? '(no worker)'}`);
};

const to = process.argv[2];
if (!to) {
	show(routes);
} else {
	if (!WORKERS.includes(to)) throw new Error(`${to} is not one of ${WORKERS.join(', ')}`);
	const route = routes.find((r) => r.pattern === PATTERN);
	if (!route) throw new Error(`the zone has no route ${PATTERN}`);
	if (route.script === to) console.log(`${PATTERN} is already on ${to}`);
	else {
		await api<Route>(`/zones/${zone}/workers/routes/${route.id}`, { method: 'PUT', body: JSON.stringify({ pattern: PATTERN, script: to }) });
		console.log(`${PATTERN}: ${route.script ?? '(no worker)'} -> ${to}`);
	}
	show(await api<Route[]>(`/zones/${zone}/workers/routes`));
}
