/**
 * The model's worker, started by the page's own script (client/home.ts) the moment the opening is on screen, before
 * the scene's script (dist/js/hero.js) is fetched and run on the page: the worker runs that same script a second time
 * and makes the model there (modelwork.ts `serveModel`), so its start no longer waits for the page's import and
 * `mount`. This file is small and imports only types, so the page's script stays small; mount.ts takes the handle.
 */
import type { Air } from './flow';
import type { ModelData } from './scene';

/** The page's one ask of the worker, and what the worker sends back. */
export type Ask = { phone: boolean };
export type Made = { data: ModelData; air: Air } | { failed: string } | { started: true };

/** A model being made off the page's thread: for the phone's frame or the wide one, as `phone` says. */
export type ModelOff = { phone: boolean; model: Promise<{ data: ModelData; air: Air }>; started: Promise<void>; stop(): void };

/**
 * Whether the figure shows the phone's still: the `<source>` its `<picture>` chose (or, before it chose, would
 * choose). The model is made for the frame the still is of, so the live picture takes over the same one. Its stills'
 * names say nothing (they are named by their bytes, gen/build.ts `immutable`).
 */
export function phoneOf(figure: HTMLElement): boolean {
	const img = figure.querySelector<HTMLImageElement>('.print-still img, img');
	const source = figure.querySelector<HTMLSourceElement>('picture source');
	if (!source) return false;
	if (img?.currentSrc) return img.currentSrc === new URL(source.srcset, location.href).href;
	return matchMedia(source.media).matches;
}

/**
 * On the page: the model, made in a worker running `src`. Rejects with what went wrong; `stop()` ends the worker (and
 * rejects, if it had not answered). `started` settles once the worker runs, or has failed: starting it takes the
 * page's thread now and then (its script fetched and run), so the page keeps that thread free until then (mount.ts;
 * the story's walk beside it put the worker's start back by about 270 ms on a desktop).
 */
export function modelOff(src: string, phone: boolean): ModelOff {
	const worker = new Worker(src, { type: 'module', name: 'hero-model' });
	let stop = () => worker.terminate();
	let begun = () => {};
	const started = new Promise<void>((r) => (begun = r));
	const model = new Promise<{ data: ModelData; air: Air }>((resolve, reject) => {
		stop = () => {
			worker.terminate();
			reject(new Error('stopped before the model was made'));
		};
		worker.onmessage = (e: MessageEvent<Made>) => {
			const m = e.data;
			if ('started' in m) return begun();
			worker.terminate();
			if ('failed' in m) reject(new Error(`the model's worker failed: ${m.failed}`));
			else resolve(m);
		};
		worker.onerror = (e) => {
			worker.terminate();
			reject(new Error(`the model's worker failed to run ${src}: ${e.message}`));
		};
	});
	model.then(begun, begun);
	worker.postMessage({ phone } satisfies Ask);
	return { phone, model, started, stop: () => stop() };
}
