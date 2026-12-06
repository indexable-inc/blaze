/**
 * What turns and what flickers in "First fire", each as a function of the scene's clock alone, so a frame is the same
 * picture whether the screen draws 30, 60 or 120 of them a second.
 *
 * The rule for anything periodic. A thing that is sampled (the story's 12 steps a second, a screen's frames) shows a
 * false slow motion when its period nears the sampling step: a wheel filmed. So:
 *   - a phase is the integral of its speed, in closed form (never `time * speed(time)`: there a small change of speed
 *     is a jump of the whole angle, and the wheel lurches or runs backward);
 *   - what is stepped by the story (`at`, 12 a second) has no part faster than `STEP_HZ` (a third of the step rate);
 *   - what turns faster than that is drawn as the eye sees it, by the shader: smeared along its arc over `EYE`
 *     seconds, and a steady ring once the smear closes (shaders.wgsl.ts, the reel).
 */
import { Math } from './dmath';
import { clamp, smooth } from './math';

/** How long the eye gathers light, seconds: a mark moving at speed v is seen as a streak v * EYE long. */
export const EYE = 1 / 15;
/** The fastest part a value stepped 12 times a second may have, Hz. */
export const STEP_HZ = 4;

// ---- the tape unit ----
// A reel-to-reel deck: the tape goes from the left reel (A) to the right (B) at one speed past the heads, so the
// emptying reel turns faster and the filling one slower, each under a turn a second. Once a day, just after the fire
// catches (sky.ts, story.ts: second 35.4), the machine wakes and rewinds the lot, fast: that is where the ring shows.
// Midway it seeks back a little and plays on. How far a reel has turned is a function of how much tape is on it, so
// the whole dance is closed-form in the day's second.

/** The hub's and the full pack's radius (world.ts draws the flange 0.2 m), and how many turns of tape lie between. */
export const REEL = { hub: 0.07, full: 0.185, turns: 27 };
const REWIND_AT = 36;

/** Position under a trapezoid of speed over u in 0..1: eases in over `a`, runs evenly, eases out over `a`. */
const trap = (u: number, a: number) => {
	const x = clamp(u);
	const v = 1 / (1 - a);
	if (x < a) return (v * x * x) / (2 * a);
	if (x > 1 - a) return 1 - (v * (1 - x) * (1 - x)) / (2 * a);
	return v * (x - a / 2);
};

/** How much of the tape is on the right reel (0..1) at second `u` after the day's rewind began, of `day` seconds. */
function taken(u: number, day: number): number {
	const lo = 0.1;
	const hi = 0.9;
	const back = 0.2;
	// rewind, rest, play, rest, seek back, rest, play, rest
	const t = [0, 2.6, 3.4, 0.46 * day, 0.46 * day + 0.5, 0.46 * day + 1.7, 0.46 * day + 2.3, day - 0.7];
	const playing = t[3] - t[2] + (t[7] - t[6]);
	const v = (hi - lo + back) / playing;
	const mid = lo + v * (t[3] - t[2]);
	if (u < t[1]) return hi + (lo - hi) * trap(u / t[1], 0.22);
	if (u < t[2]) return lo;
	if (u < t[3]) return lo + (mid - lo) * trap((u - t[2]) / (t[3] - t[2]), 0.02);
	if (u < t[4]) return mid;
	if (u < t[5]) return mid - back * trap((u - t[4]) / (t[5] - t[4]), 0.3);
	if (u < t[6]) return mid - back;
	if (u < t[7]) return mid - back + (hi - (mid - back)) * trap((u - t[6]) / (t[7] - t[6]), 0.02);
	return hi;
}

const radius = (f: number) => Math.sqrt(REEL.hub * REEL.hub + (REEL.full * REEL.full - REEL.hub * REEL.hub) * f);
const wound = (f: number) => (2 * Math.PI * REEL.turns * (radius(f) - REEL.hub)) / (REEL.full - REEL.hub);

export type Reel = { angle: number; speed: number; pack: number };

/**
 * The two reels at second `d` of a day of `day` seconds: how far each has turned (radians, about the world's z, as
 * `rotZ`), how fast it turns now (radians a second, signed) and the radius of the tape on it (metres).
 */
export function reelsAt(d: number, day: number): [Reel, Reel] {
	const at = (s: number) => {
		const x = taken((((s - REWIND_AT) % day) + day) % day, day);
		return [wound(1 - x), -wound(x), x];
	};
	const h = 1 / 240;
	const [a, b, x] = at(d);
	const [a0, b0] = at(d - h);
	const [a1, b1] = at(d + h);
	return [
		{ angle: a, speed: (a1 - a0) / (2 * h), pack: radius(1 - x) },
		{ angle: b, speed: (b1 - b0) / (2 * h), pack: radius(x) },
	];
}

// ---- the fire's brightness ----

const hash = (n: number) => {
	const s = Math.sin(n * 91.3458) * 47453.5453;
	return s - Math.floor(s);
};

/**
 * How bright the firebox's fire is at second `time`, about 1 (0.7 to 1.3): a slow swell, a flutter, and now and then a
 * log settling, when it jumps and sinks back. One signal for the flame's height, its light on the stone, its image in
 * the water and its sound (sky.ts `ambient` multiplies the story's level, `Frame.fire`, by it into `lit[0]` and the
 * door's light, on the smooth clock); no part of it is faster than `STEP_HZ`, so the story's own stepped copy agrees.
 */
export function flicker(time: number): number {
	const swell = 0.09 * Math.sin(time * 1.9) * Math.sin(time * 0.53 + 1) + 0.05 * Math.sin(time * 3.7 + Math.sin(time * 0.9));
	const flutter = 0.05 * Math.sin(time * 11.3) * Math.sin(time * 3.1 + 2) + 0.03 * Math.sin(time * 19 + 0.7);
	// A settling log: one in each stretch of 4.3 s, at its own moment, some of them hardly anything.
	const n = Math.floor(time / 4.3);
	const since = time - (n + 0.15 + 0.6 * hash(n)) * 4.3;
	const pop = since < 0 ? 0 : hash(n + 7.7) ** 2 * smooth(0, 0.14, since) * Math.exp(-since * 2.6);
	return 0.97 + swell + flutter + 0.3 * pop;
}
