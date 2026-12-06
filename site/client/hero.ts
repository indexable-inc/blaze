/**
 * The fire keeper: the home page's opening picture, alive. client/home.ts loads this file by URL (dist/js/hero.js,
 * named by the figure's `data-hero`) when the figure is in view and WebGPU exists (under reduced motion too), and calls
 * the default export, `mount(figure)`. The renderer and the model are under client/lib/hero/ (engine.ts says how a
 * frame is drawn, scene.ts what is in it). `still`, `stillDone`, `stillPrints`, `bench` and `film` are for scripts/hero-shot.ts.
 */
export { bench, burst, film, leafNear, mount as default, still, stillDone, stillPrints, where } from './lib/hero/mount';
