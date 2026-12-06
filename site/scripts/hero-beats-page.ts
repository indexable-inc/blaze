// The page half of scripts/hero-beats.ts: bundled and run in Chrome, it walks the simulation as a still or a burst
// does (story.ts `at`, a frame a step of `FPS`, the weather held) and hands back the scenes' moments.
import '../client/lib/hero/engine';
import '../client/lib/hero/behave';
import '../client/lib/hero/mount';
import { weatherAt } from '../client/lib/hero/sky';
import { layWorld } from '../client/lib/hero/scene';
import { FPS, REST, at, cues } from '../client/lib/hero/story';

export function beats(scenes: string, from: number, to: number, weather: 'clear' | 'rain' | 'storm' | 'clearing' | 'fog' | 'drizzle'): string[] {
	layWorld();
	(globalThis as { __heroScenes?: string }).__heroScenes = scenes;
	const out: string[] = [];
	let was = 0;
	for (let s = Math.round(from * FPS); s <= Math.round(to * FPS); s++) {
		at(s / FPS, { ...REST, weather: weatherAt(s / FPS, { seed: 1, origin: 0, force: weather, calm: false }) });
		for (const e of cues(was, s / FPS))
			if (e.kind === 'scene') out.push(`${e.time.toFixed(2).padStart(8)}  ${e.scene.padEnd(9)} ${e.beat.padEnd(16)} ${e.who.padEnd(5)}  at (${e.x.toFixed(2)}, ${e.z.toFixed(2)})`);
		was = s / FPS;
	}
	return out;
}
