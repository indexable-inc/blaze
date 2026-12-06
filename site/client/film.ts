/**
 * The film's entry: client/home.ts imports this file by URL (dist/js/film.js) when the reader hovers the poster or
 * presses play, so the renderer and its scenes cost nothing until then. It brings no tracker of its own: home.ts passes
 * in `track`. `preview` is the poster's live picture; `openFilm` is the film.
 */
export { openFilm, preview } from './lib/film-player';
