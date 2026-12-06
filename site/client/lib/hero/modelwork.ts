/**
 * The model made off the page's thread. On the page, `modelOff(src, phone)` starts the scene's own script (`src`,
 * dist/js/hero.js) a second time as a module worker; there `serveModel` (run by client/hero.ts when it finds itself
 * in a worker) makes the model's data and the air's solve and sends them back, their buffers moved, not copied. The
 * page meanwhile walks the story to the still's second and asks the GPU for its device and pipelines (mount.ts), so
 * the three run at once instead of one after another. What only the page's thread can hold, the atlas and the
 * mirror's function, is added there (scene.ts `withPage`). scripts/hero-startup-check.ts measures it.
 */
import type { Model } from './engine';
import { type Air, solveAir } from './flow';
import { type ModelData, modelData, withPage } from './scene';

type Ask = { phone: boolean };
type Made = { data: ModelData; air: Air } | { failed: string } | { started: true };

/** Every buffer under `v` (typed arrays in objects and arrays), once each: what a message can move instead of copying. */
function buffers(v: unknown, out = new Set<ArrayBuffer>()): Set<ArrayBuffer> {
	if (ArrayBuffer.isView(v)) {
		if (v.buffer instanceof ArrayBuffer) out.add(v.buffer);
	} else if (Array.isArray(v)) for (const x of v) buffers(x, out);
	else if (v && typeof v === 'object') for (const x of Object.values(v)) buffers(x, out);
	return out;
}

/** In the worker: says it has started, answers the page's one ask with the model's data and the air, then closes. */
export function serveModel(): void {
	const scope = globalThis as unknown as { onmessage: ((e: MessageEvent<Ask>) => void) | null; postMessage(m: Made, t?: Transferable[]): void; close(): void };
	scope.postMessage({ started: true });
	scope.onmessage = (e) => {
		let made: Made;
		try {
			made = { data: modelData(e.data.phone), air: solveAir() };
		} catch (err) {
			made = { failed: String(err) };
		}
		scope.postMessage(made, [...buffers(made)]);
		scope.close();
	};
}

/**
 * On the page: the model, made in a worker running `src`. Rejects with what went wrong; `stop()` ends the worker (and
 * rejects, if it had not answered). `started` settles once the worker runs, or has failed: starting it takes the
 * page's thread now and then (its script fetched and run), so the page keeps that thread free until then (mount.ts;
 * the story's walk beside it put the worker's start back by about 270 ms on a desktop).
 */
export function modelOff(src: string, phone: boolean): { model: Promise<Model>; started: Promise<void>; stop(): void } {
	const worker = new Worker(src, { type: 'module', name: 'hero-model' });
	let stop = () => worker.terminate();
	let begun = () => {};
	const started = new Promise<void>((r) => (begun = r));
	const model = new Promise<Model>((resolve, reject) => {
		stop = () => {
			worker.terminate();
			reject(new Error('stopped before the model was made'));
		};
		worker.onmessage = (e: MessageEvent<Made>) => {
			const m = e.data;
			if ('started' in m) return begun();
			worker.terminate();
			if ('failed' in m) reject(new Error(`the model's worker failed: ${m.failed}`));
			else resolve({ ...withPage(m.data), air: m.air });
		};
		worker.onerror = (e) => {
			worker.terminate();
			reject(new Error(`the model's worker failed to run ${src}: ${e.message}`));
		};
	});
	model.then(begun, begun);
	worker.postMessage({ phone } satisfies Ask);
	return { model, started, stop: () => stop() };
}
