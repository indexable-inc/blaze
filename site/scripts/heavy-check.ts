/**
 * Proves scripts/heavy.ts's locks with real processes, in a folder of its own (`BLAZE_SITE_HEAVY_ROOT`), so the Mac's
 * real slots are neither taken nor waited for:
 *   1. six runs started at once: never more than three hold a slot, and all six finish;
 *   2. a holder killed with -9 gives its slot back: a fourth run waiting on three holders starts when one is killed;
 *   3. nested runs do not deadlock: with all three slots held, one of the holders runs a child that asks for a slot
 *      (`heavy`, `heavyProcess`) and for the tree lock its parent holds (`exclusive`), and the child finishes;
 *   4. the tree lock is exclusive: two `exclusive(treeLock(dir))` runs never overlap.
 *
 *   bun scripts/heavy-check.ts   # a few seconds; exits 1 naming the first claim that fails
 */
import { mkdtemp, rm } from 'node:fs/promises';
import { tmpdir } from 'node:os';
import { join } from 'node:path';

const HEAVY = join(import.meta.dir, 'heavy.ts');
const root = await mkdtemp(join(tmpdir(), 'heavy-check-'));
const log = join(root, 'log');
const env = { ...process.env, BLAZE_SITE_HEAVY_ROOT: join(root, 'locks') };
let failed = 0;
const claim = (ok: boolean, what: string) => {
	console.log(`${ok ? 'ok  ' : 'FAIL'} ${what}`);
	if (!ok) failed++;
};

/** A run: takes what `body` asks for, appends "start <name>" and "end <name>" to the log around `ms` of sleep. */
const worker = (name: string, ms: number, body = 'await heavyProcess(NAME)') =>
	Bun.spawn(
		[
			'bun',
			'-e',
			`import { appendFileSync } from 'node:fs';
import { exclusive, heavy, heavyProcess, treeLock } from '${HEAVY}';
const NAME = '${name}';
const mark = (s) => appendFileSync('${log}', s + ' ' + NAME + ' ' + Date.now() + '\\n');
${body};
mark('start');
await Bun.sleep(${ms});
mark('end');`,
		],
		{ env, stdout: 'inherit', stderr: 'inherit' },
	);
const marks = async () =>
	((await Bun.file(log).exists()) ? await Bun.file(log).text() : '')
		.split('\n')
		.filter(Boolean)
		.map((l) => l.split(' '))
		.map(([kind, name, at]) => ({ kind: kind!, name: name!, at: Number(at) }));
/** The most runs inside at once, from the log's starts and ends. */
const most = async (names: string[]) => {
	let now = 0;
	let top = 0;
	for (const m of (await marks()).filter((m) => names.includes(m.name)).sort((a, b) => a.at - b.at)) {
		now += m.kind === 'start' ? 1 : -1;
		top = Math.max(top, now);
	}
	return top;
};
const started = async (name: string) => (await marks()).some((m) => m.kind === 'start' && m.name === name);
const within = async (ms: number, ok: () => Promise<boolean>) => {
	for (const t0 = Date.now(); Date.now() - t0 < ms; await Bun.sleep(50)) if (await ok()) return true;
	return false;
};

try {
	// 1. Six at once.
	const six = Array.from({ length: 6 }, (_, i) => `six${i}`);
	const codes = await Promise.all(six.map((n) => worker(n, 600).exited));
	claim(codes.every((c) => c === 0) && (await marks()).filter((m) => m.kind === 'end').length === 6, 'six runs at once: all six finished');
	claim((await most(six)) === 3, `six runs at once: at most three held a slot at a time (saw ${await most(six)})`);

	// 2. kill -9 gives the slot back.
	const holders = ['kill0', 'kill1', 'kill2'].map((n) => worker(n, 60_000));
	await within(10_000, async () => (await Promise.all(['kill0', 'kill1', 'kill2'].map(started))).every(Boolean));
	const fourth = worker('kill3', 10);
	claim(!(await within(1500, () => started('kill3'))), 'with three holders, a fourth run waits');
	process.kill(holders[1]!.pid, 'SIGKILL');
	claim(await within(3000, () => started('kill3')), 'a holder killed with -9: the waiting run starts at once (its slot came back)');
	await fourth.exited;

	// 3. Nested: kill0 and kill2 still hold two slots; a third holder runs a child asking for a slot and its tree lock.
	const nest = worker(
		'nest',
		10,
		`await heavyProcess(NAME);
await exclusive(treeLock('${root}'), NAME, async () => {
	const child = Bun.spawn(['bun', '-e', \`import { appendFileSync } from 'node:fs';
import { exclusive, heavy, heavyProcess, treeLock } from '${HEAVY}';
await heavyProcess('child');
await heavy('child', () => exclusive(treeLock('${root}'), 'child', async () => appendFileSync('${log}', 'start child ' + Date.now() + '\\\\nend child ' + Date.now() + '\\\\n')));\`], { stdout: 'inherit', stderr: 'inherit' });
	if (await child.exited) throw new Error('the child failed');
})`,
	);
	const nested = await Promise.race([nest.exited.then((c) => c === 0), Bun.sleep(10_000).then(() => false)]);
	claim(nested && (await started('child')), 'nested: with every slot held, a holder\'s child that asks for a slot and its parent\'s tree lock runs (no deadlock)');
	nest.kill();
	for (const h of holders) h.kill('SIGKILL');

	// 4. The tree lock is exclusive.
	const two = ['tree0', 'tree1'];
	const trees = two.map((n) => worker(n, 0, `await exclusive(treeLock('${root}'), NAME, async () => { mark('start'); await Bun.sleep(400); mark('end'); });
process.exit(0)`));
	await Promise.all(trees.map((p) => p.exited));
	claim((await most(two)) === 1, `the tree lock: two runs never inside at once (saw ${await most(two)})`);
} finally {
	await rm(root, { recursive: true, force: true });
}
if (failed) {
	console.error(`heavy-check: ${failed} claim(s) failed`);
	process.exit(1);
}
console.log('heavy-check: the slots and the tree lock hold');
