/**
 * The film's script (content/film.flecs) as the JSON client/lib/film-player.ts plays: chapters in order, each with
 * its scene, length, captions and the values its scene shows. Embedded in `/` as a data block (not executed, so the
 * CSP's script-src 'self' holds), read once when the reader presses play.
 */
import type { Node } from './tree';

/** `card`: a title card, set large in the middle of the frame (the line its chapter turns on). */
export type FilmBeat = { text: string; from: number; to: number; card?: true };
export type FilmChapter = {
	id: string;
	title: string;
	scene: string;
	seconds: number;
	beats: FilmBeat[];
	nums: Record<string, number>;
	texts: Record<string, string>;
};
export type FilmScript = { chapters: FilmChapter[] };

/** The scenes client/lib/film-scenes.ts draws; a chapter naming another is a build error. */
export const SCENES = ['dawn', 'fork', 'comet', 'spire', 'storm', 'peaks', 'descent', 'end'] as const;

export function readFilm(tree: Map<string, Node>): FilmScript {
	const film = tree.get('film');
	if (!film) throw new Error('content/film.flecs: no `film` entity');
	const chapters = film.children.map((c): FilmChapter => {
		const ch = c.values.get('FilmChapter');
		if (!ch) throw new Error(`film.${c.name}: a chapter needs FilmChapter`);
		const scene = String(ch.scene);
		if (!(SCENES as readonly string[]).includes(scene)) throw new Error(`film.${c.name}: unknown scene "${scene}" (one of ${SCENES.join(', ')})`);
		const seconds = Number(ch.seconds);
		const beats: FilmBeat[] = [];
		const nums: Record<string, number> = {};
		const texts: Record<string, string> = {};
		for (const k of c.children) {
			const beat = k.values.get('FilmBeat');
			const num = k.values.get('FilmNum');
			const text = k.values.get('FilmText');
			if (beat) {
				const b: FilmBeat = { text: String(beat.text), from: Number(beat.from), to: Number(beat.to), ...(beat.card === true ? { card: true as const } : {}) };
				if (!(b.from >= 0 && b.to > b.from && b.to <= seconds)) throw new Error(`film.${c.name}.${k.name}: beat ${b.from}..${b.to} is outside 0..${seconds}`);
				beats.push(b);
			} else if (num) nums[k.name] = Number(num.value);
			else if (text) texts[k.name] = String(text.text);
			else throw new Error(`film.${c.name}.${k.name}: a chapter's child is a FilmBeat, FilmNum or FilmText`);
		}
		beats.sort((a, b) => a.from - b.from);
		return { id: c.name, title: String(ch.title), scene, seconds, beats, nums, texts };
	});
	if (!chapters.length) throw new Error('content/film.flecs: the film has no chapters');
	return { chapters };
}

/** The script as a JSON data block, `<` escaped so no text in it can close the element. */
export const filmJson = (s: FilmScript) => JSON.stringify(s).replace(/</g, '\\u003c');

/** m:ss of the whole film. */
export function filmLength(s: FilmScript): string {
	const total = Math.round(s.chapters.reduce((a, c) => a + c.seconds, 0));
	return `${Math.floor(total / 60)}:${String(total % 60).padStart(2, '0')}`;
}
