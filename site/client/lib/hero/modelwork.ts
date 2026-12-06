/**
 * The model made off the page's thread. On the page, modelstart.ts `modelOff(src, phone)` (run by the page's own
 * script, client/home.ts) starts the scene's own script (`src`, dist/js/hero.js) a second time as a module worker; there `serveModel` (run by client/hero.ts when it finds itself
 * in a worker) makes the model's data and the air's solve and sends them back, their buffers moved, not copied. The
 * page meanwhile walks the story to the still's second and asks the GPU for its device and pipelines (mount.ts), so
 * the three run at once instead of one after another. What only the page's thread can hold, the atlas and the
 * mirror's function, is added there (scene.ts `withPage`). scripts/hero-startup-check.ts measures it.
 */
import { solveAir } from './flow';
import type { Ask, Made } from './modelstart';
import { modelData } from './scene';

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
