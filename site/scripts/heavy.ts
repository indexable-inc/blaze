/**
 * Mac-wide slots for heavy runs: at most `SLOTS` (3) of them at once on this Mac, across every lane and checkout (the
 * house rule; five at once put the Mac to sleep, and a load of 40 to 60 made every measurement and check slow). A run
 * that finds them all held waits, and says so every 30 s with what holds them:
 *
 *   heavy: commit-check 0e89f16cf6: waiting for slot (held by: commit-check 7a43be0e43 [pid 812], pictures --render [pid 990], hero-bird-check [pid 1204])
 *
 *   await heavy('pictures --render', async () => { ... })   // one slot for `fn`
 *   await heavyProcess('hero-bird-check')                    // one slot until this process ends (a script's top level)
 *   await exclusive(treeLock(dir), 'pictures --render', fn)  // the one lock of a name: writing into one checkout
 *   await exclusiveProcess(treeLock(dir), 'site-ship')       // the same, until this process ends
 *
 * A slot is a file under ~/.cache/blaze-site-heavy/<pool>/ held with flock(2): the kernel lets it go when the
 * holder's process ends, however it ends (a kill -9 too), so a dead holder never keeps one; the file also names the
 * holder (its label, pid and command) for the waiters' message. A call for a pool that this process or one of its
 * ancestors holds reuses that slot instead of waiting for a second (commit-check holds one; the check:hero it runs, and
 * pictures.ts and hero-shot under that, take none more): without that, three holders whose children each wait for a
 * fourth slot would wait for ever. The holder is found by its pid among this process's ancestors, not by an environment
 * variable handed down: Bun.spawn without `env` hands its children the environment the process started with, not
 * `process.env` as changed since, so a variable set by the holder is lost at the first such spawn (pictures.ts's).
 *
 * Lock order, so two pools cannot deadlock: a checkout's `exclusive` lock first, then `heavy` (site-ship takes the
 * preview checkout's, then a slot per step; pictures.ts --render its tree's, then a slot).
 *
 * `bun scripts/heavy.ts` lists the holders. scripts/heavy-check.ts proves the locks (in a folder of its own, named by
 * `BLAZE_SITE_HEAVY_ROOT`: that variable is for it only).
 */
import { dlopen, FFIType } from 'bun:ffi';
import { createHash } from 'node:crypto';
import { closeSync, ftruncateSync, mkdirSync, openSync, readFileSync, realpathSync, writeSync } from 'node:fs';
import { homedir } from 'node:os';
import { join } from 'node:path';

export const SLOTS = 3;
const ROOT = process.env.BLAZE_SITE_HEAVY_ROOT ?? join(homedir(), '.cache', 'blaze-site-heavy');
const SAY_EVERY_MS = 30_000;
const POLL_MS = 250;

const LOCK_EX = 2;
const LOCK_NB = 4;
const LOCK_UN = 8;
const libc = dlopen('/usr/lib/libSystem.B.dylib', { flock: { args: [FFIType.i32, FFIType.i32], returns: FFIType.i32 } });
const flock = (fd: number, op: number) => libc.symbols.flock(fd, op) === 0;

/** This process and its ancestors, up to launchd. */
function lineage(): Set<number> {
	const parent = new Map<number, number>();
	for (const l of Bun.spawnSync(['ps', '-A', '-o', 'pid=,ppid=']).stdout.toString().split('\n')) {
		const [pid, ppid] = l.trim().split(/\s+/).map(Number);
		if (pid) parent.set(pid, ppid!);
	}
	const out = new Set<number>();
	for (let p: number | undefined = process.pid; p && !out.has(p); p = parent.get(p)) out.add(p);
	return out;
}
/** Whether this process or an ancestor holds one of `pool`'s slots. */
const heldHere = (pool: string): boolean => {
	const mine = lineage();
	return holders(pool).some((h) => mine.has(h.pid));
};
const command = () => process.argv.slice(1).map((a) => a.replace(/^.*\/site\//, '')).join(' ');

type Holder = { label: string; pid: number; cmd: string; since: string };
type Held = { release(): void; slot: number };

/** Takes one of `slots` slots of `pool`, waiting (and saying for what) while all are held. */
async function take(pool: string, slots: number, label: string): Promise<Held> {
	const dir = join(ROOT, pool.replace(/[^\w.-]+/g, '_'));
	mkdirSync(dir, { recursive: true });
	const files = Array.from({ length: slots }, (_, i) => join(dir, `slot-${i}`));
	const t0 = Date.now();
	let said = t0;
	for (;;) {
		for (const [i, file] of files.entries()) {
			const fd = openSync(file, 'a+');
			if (!flock(fd, LOCK_EX | LOCK_NB)) {
				closeSync(fd);
				continue;
			}
			ftruncateSync(fd, 0);
			writeSync(fd, JSON.stringify({ label, pid: process.pid, cmd: command(), since: new Date().toISOString() } satisfies Holder));
			const waited = Date.now() - t0;
			if (waited >= SAY_EVERY_MS) console.error(`heavy: ${label}: got slot ${i + 1} of ${slots} after ${Math.round(waited / 1000)} s`);
			return {
				slot: i,
				release() {
					ftruncateSync(fd, 0);
					flock(fd, LOCK_UN);
					closeSync(fd);
				},
			};
		}
		if (Date.now() - said >= SAY_EVERY_MS) {
			said = Date.now();
			console.error(`heavy: ${label}: waiting for slot (held by: ${holders(pool).map(show).join(', ') || '?'})`);
		}
		await Bun.sleep(POLL_MS);
	}
}

const show = (h: Holder) => `${h.label} [pid ${h.pid}]`;

/** Who holds `pool`'s slots now (a slot whose file names a holder but is not locked is free: its holder died). */
export function holders(pool: string): Holder[] {
	const dir = join(ROOT, pool.replace(/[^\w.-]+/g, '_'));
	const out: Holder[] = [];
	for (let i = 0; i < SLOTS; i++) {
		const file = join(dir, `slot-${i}`);
		let fd: number;
		try {
			fd = openSync(file, 'r');
		} catch {
			continue;
		}
		try {
			if (flock(fd, LOCK_EX | LOCK_NB)) {
				flock(fd, LOCK_UN);
				continue;
			}
			const text = readFileSync(file, 'utf8');
			if (text) out.push(JSON.parse(text) as Holder);
		} finally {
			closeSync(fd);
		}
	}
	return out;
}

async function holding<T>(pool: string, slots: number, label: string, fn: () => Promise<T>): Promise<T> {
	if (heldHere(pool)) return fn();
	const h = await take(pool, slots, label);
	try {
		return await fn();
	} finally {
		h.release();
	}
}

/** Runs `fn` in one of the Mac's heavy slots (or in the one this process, or a run that started it, holds). */
export const heavy = <T>(label: string, fn: () => Promise<T>): Promise<T> => holding('heavy', SLOTS, label, fn);

/**
 * Holds a heavy slot until this process ends (the kernel lets it go then): one line at a script's top level, under
 * `if (import.meta.main)` in a script others import. What the script runs uses it.
 */
export const heavyProcess = (label: string): Promise<void> => holdProcess('heavy', SLOTS, label);

async function holdProcess(pool: string, slots: number, label: string): Promise<void> {
	if (!heldHere(pool)) await take(pool, slots, label);
}

/** The pool name of the one lock for writing into the checkout at `dir`. */
export const treeLock = (dir: string) => `tree-${createHash('sha256').update(realpathSync(dir)).digest('hex').slice(0, 12)}`;

/** Runs `fn` holding the one lock of `name` (`treeLock(dir)`: nobody else writes into that checkout meanwhile). */
export const exclusive = <T>(name: string, label: string, fn: () => Promise<T>): Promise<T> => holding(name, 1, label, fn);
/** Holds the one lock of `name` until this process ends. */
export const exclusiveProcess = (name: string, label: string): Promise<void> => holdProcess(name, 1, label);

if (import.meta.main) {
	const h = holders('heavy');
	console.log(`heavy: ${h.length} of ${SLOTS} slots held${h.length ? `: ${h.map((x) => `${show(x)} since ${x.since}: ${x.cmd}`).join('; ')}` : ''}`);
}
