/**
 * The fire keeper: the home page's opening picture, alive. client/home.ts loads this file by URL (dist/js/hero.js,
 * named by the figure's `data-hero`) when the figure is in view and WebGPU exists (under reduced motion too), and calls
 * the default export, `mount(figure)`. The renderer and the model are under client/lib/hero/ (engine.ts says how a
 * frame is drawn, scene.ts what is in it). The page also starts it as a worker, which makes the model (modelwork.ts). `still`, `stillDone`, `stillPrints`, `bench`, `film` and `opening` (the record of the opening's simulation, story.ts) are for scripts/hero-shot.ts.
 */
export { bench, burst, film, leafNear, mount as default, still, stillDone, stillPrints, where } from './lib/hero/mount';
export { opening } from './lib/hero/story';
// (After mount: the modules load in the order they always have; some read each other's exports as they load.)
import { serveModel } from './lib/hero/modelwork';

// Started as a worker (lib/hero/modelwork.ts `modelOff`), this file makes the model for the page instead.
if ('WorkerGlobalScope' in globalThis) serveModel();
