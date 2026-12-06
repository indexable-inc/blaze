/**
 * Checks worker/versions.ts `choose`, the rule that picks which version of the site a request gets while the redesign
 * is opt-in, without a worker:
 *
 *   bun scripts/versions-check.ts
 *
 * Exits 1 with the failed cases named. The live check of the same rule is in README.md ("Two versions").
 */
import { COOKIE, DEFAULT, type Choice, choose } from '../worker/versions';

const BASE = '/blaze';
const at = (path: string, method = 'GET', cookie: string | null = null, local = false): Choice =>
	choose(new URL(`https://${local ? 'localhost:8787' : 'ix.dev'}${path}`), method, cookie, BASE, local);

const failed: string[] = [];
let cases = 0;
function expect(name: string, got: unknown, want: unknown): void {
	cases++;
	if (JSON.stringify(got) !== JSON.stringify(want)) failed.push(`${name}: got ${JSON.stringify(got)}, want ${JSON.stringify(want)}`);
}

expect('the default is the redesign', DEFAULT, 'next');

// Nobody chose: the default, for pages, assets, the daemons' latest.json and an event batch.
for (const p of ['/blaze/', '/blaze/js/home.js', '/blaze/latest.json', '/blaze/charter']) expect(`plain ${p}`, at(p), { kind: 'serve', version: DEFAULT });
expect('plain POST /e', at('/blaze/e', 'POST'), { kind: 'serve', version: DEFAULT });

// The cookie decides every later request, whatever else the Cookie header holds.
expect('cookie next', at('/blaze/', 'GET', `${COOKIE}=next`), { kind: 'serve', version: 'next' });
expect('cookie among others', at('/blaze/js/hero.js', 'GET', `bz_ab=hero=b&aud=rust; ${COOKIE}=next; x=1`), { kind: 'serve', version: 'next' });
expect('cookie on POST', at('/blaze/e', 'POST', `${COOKIE}=next`), { kind: 'serve', version: 'next' });
expect('cookie v1', at('/blaze/', 'GET', `${COOKIE}=v1`), { kind: 'serve', version: 'v1' });
expect('cookie with no version', at('/blaze/', 'GET', `${COOKIE}=later`), { kind: 'serve', version: DEFAULT });
expect('a cookie whose name only ends the same', at('/blaze/', 'GET', `x${COOKIE}=next`), { kind: 'serve', version: DEFAULT });

// The parameter: a redirect to the same address without it, keeping the rest of the query, with the cookie set or cleared.
const on = at('/blaze/?site=next');
expect('param next (the default): clears the cookie', on, { kind: 'chosen', version: 'next', location: '/blaze/', cookie: `${COOKIE}=; Max-Age=0; Path=/blaze; SameSite=Lax; Secure` });
const off = at('/blaze/?site=v1', 'GET', `${COOKIE}=next`);
expect('param v1 (the previous site): sets the cookie', off, { kind: 'chosen', version: 'v1', location: '/blaze/', cookie: `${COOKIE}=v1; Max-Age=2592000; Path=/blaze; SameSite=Lax; Secure` });
expect('param keeps the query', (at('/blaze/charter?utm_source=hn&site=next&x=1') as { location?: string }).location, '/blaze/charter?utm_source=hn&x=1');
expect('param wins over the cookie', at('/blaze/?site=v1', 'GET', `${COOKIE}=next`).kind, 'chosen');

// Not a choice: a value that names no version, and anything but a page load.
expect('param with no version', at('/blaze/?site=old'), { kind: 'serve', version: DEFAULT });
expect('param on POST', at('/blaze/e?site=next', 'POST'), { kind: 'serve', version: DEFAULT });

// wrangler dev has no v1.
expect('localhost', at('/blaze/', 'GET', null, true), { kind: 'serve', version: 'next' });
expect('localhost ignores the parameter', at('/blaze/?site=v1', 'GET', null, true), { kind: 'serve', version: 'next' });

if (failed.length) {
	console.error(failed.join('\n'));
	process.exit(1);
}
console.log(`versions: ${cases} cases pass`);
