/**
 * The hour and the weather of "First fire": what the world does by itself, whoever is in it. `envAt(t)` gives the
 * engine the light of second `t` (where the sun or the moon stands, its colour, the sky's, how strong the shafts
 * through the canopy are); `ambient(frame, t, weather)` moves the bones the world owns (`WORLD_BONE`). The wind
 * itself, the gusts that everything answers, is wind.ts. story.ts decides what the robot and the fox do and which
 * lamps burn; it reads `hour` here when it needs to know how dark it is. `weatherAt(t, spell)` is the weather (`Weather`): fair spells, breezy
 * ones, showers that build, fall, ease and dry, a storm's flashes, a foggy dawn.
 *
 * A day is `DAY` seconds. The sun comes up low in front of the picture's right (d = 56), climbs over to the left
 * where it stands in the afternoon (`SUN`, d = 8), and goes down low on the left (d = 31), raking long shadows across
 * the slabs. Its light fades out, the moon's fades in from high on the left, and before dawn the two change places
 * again in the dark of the moment. The direction moves every frame: at this day's pace a long shadow's tip crosses
 * about half an art pixel a frame, which reads as gliding; moved in steps it jumped (it was tried at 0.5 s).
 */
import { Math } from './dmath';
import { type Frame, SUN } from './engine';
import { type V3, about, clamp, lerp, lerp3, norm, rotZ, smooth } from './math';
import { WORM_CARD, birdBones, wormCards } from './birds';
import { squirrelBones } from './squirrel';
import { WORMS } from './worms';
import { flicker, reelsAt } from './motion';
import { ANSWER, WIND_TURN, gustWide } from './wind';
import { DAY_DIAL, PLACES, WORLD_BONE } from './world';

export const DAY = 72;
/** The middle of the day on the clock (the day runs from dawn, 58.5, round to dusk, 31.5): the dial's needle is straight up then. */
const NOON_AT = 9;
const DAWN = 56;
const DUSK = 32.5;
const NOON = 8;
const RISE: V3 = norm([0.62, 0.3, 0.6]);
const SET: V3 = norm([-0.7, 0.4, 0.58]);
const MOON: V3 = norm([-0.3, 0.84, 0.46]);

export type Env = {
	/** The way to the sun, or by night the moon. */
	sun: V3;
	/** Its colour, the sky's from above, the ground's from below. */
	sunCol: V3;
	up: V3;
	down: V3;
	/** How strong the shafts of light through the canopy are, 0..1. */
	shafts: number;
	/** How dark the hour is, 0 by day to 1 in the dark (`hour`). */
	night: number;
	/** The thing under the pointer, to be drawn round: its WHO (mesh.ts), 0 for nothing. */
	hover: number;
	/** The weather this light was worked out under. */
	weather: Weather;
	/**
	 * How far the cloud shadows have slid, in the shader's units. Kept as a distance and not worked out from the
	 * clock in the shader, so a change of wind changes their pace and never their place.
	 */
	cloudTravel: number;
};

/**
 * The weather: one value the whole scene reads (light, shaders, the story's characters, the sound). It changes over
 * minutes, on top of the day, and differently on each visit (`Spell.seed`).
 */
export type Weather = {
	/** A word for it. */
	kind: 'clear' | 'breezy' | 'overcast' | 'rain' | 'clearing' | 'fog';
	/** Cloud over the sun: 0 none, 1 a grey lid. */
	cloud: number;
	/** Rain falling now: 0, a few drops (under 0.2), to 1 a proper shower. */
	rain: number;
	/** How wet the ground and the leaves are: 0 dry, 1 soaked. Rises in rain, dries over a minute or two after. */
	wet: number;
	/**
	 * `wet` at any second of the same weather, for what is decided by how wet it was at another moment than this one
	 * (birds.ts: whether a worm is up when the robin sets off for it). One function for each spell, so it can be memoised.
	 */
	wetAt: (t: number) => number;
	/** How full the hollows of the flagstones and the path are: 0 dry, 1 brim-full. Slower than `wet` both ways. */
	pool: number;
	/** Wind strength (1 is the usual breeze) and the way it blows: a unit vector in world x, z. */
	wind: number;
	windDir: [number, number];
	/** The phase of the wind's slow swing (wind.ts `WIND_TURN`), so the shaders can ask which way it blew a minute ago; absent when it holds still. */
	windTurn?: number;
	/** Fog lying in the clearing, 0..1 (a dawn now and then). */
	fog: number;
	/** Mist lifting off wet ground when the sun is back on it, 0..1. */
	mist: number;
	/**
	 * How dark the weather makes it, on top of the hour: 0 fair, drizzle and light rain (soft, cool, fairly bright);
	 * about a third in a proper shower; 1 in a storm, a deep blue-grey gloom by day and near black by night, where
	 * the fire and the lamps do the lighting.
	 */
	gloom: number;
	/**
	 * The last stroke of lightning to have begun, for half a minute after it (the thunder of the farthest is 17.5 s
	 * behind its light), or null. The light, the thunder and whoever flinches all read this one event.
	 */
	strike: Strike | null;
	/**
	 * How bright that stroke's light is now, 0..1 (worked out from `strike`: `lightOf`): its return strokes, the dips
	 * between, an afterglow. A near one reaches 1; a far one is a dull glow under 0.3. 0 under reduced motion.
	 */
	flash: number;
	/** How bright the stroke's channel itself is now, 0..1: the bolt drawn beyond the clearing (`boltOf`). 0 for a far one (sheet lightning only) and under reduced motion. */
	bolt: number;
	/** Under reduced motion, in place of a flash: how much darker the scene goes for a moment, 0..0.1, slowly. */
	hush: number;
	/**
	 * The sky opening after a near crack, 0..1 (`pourOf`): a gust of heavier rain that comes a second or two after the
	 * stroke and eases off over the next few. More drops, a little bigger (the engine passes it as rain above 1), and a
	 * louder rain bed (sound.ts). Not a flash: it stays under reduced motion.
	 */
	pour: number;
	/** Seconds since `strike` began, or a large number (worked out from `strike`). */
	sinceFlash: number;
	/** The splice on the live cable fizzing in the wet (`fizzesAt`): the last one, while it is under 3 s old; else null. */
	fizz: Fizz | null;
	/** Seconds since `fizz` began, or a large number. */
	sinceFizz: number;
	/** How many of the petals and leaves the rain knocks down have fallen so far this visit, 0..1. It never goes down: they lie where they fell. */
	petals: number;
};
/** One visit's weather: `seed` picks what comes, and it all starts fair at second `origin` of the clock. */
/**
 * A stroke of lightning: an event with data, the same for the light (sky.ts `envAt`), the thunder (the sound takes
 * 1 s for each 343 m of `distance`, and its character from the distance too) and whoever flinches. A storm is a cell
 * that comes and goes: far glows first, two or three near strokes while it is overhead, then far ones again, 8 to
 * 25 s apart and never in step. `strikesAt` lists a storm's strokes ahead of time.
 */
export type Strike = {
	/** When it begins: the clock's second. */
	at: number;
	/** The way to it from the clearing: an angle in world x, z (0 is along +x, a quarter turn is toward +z). Its light comes from there. */
	bearing: number;
	/** How far off, metres: 300 (overhead: white, hard shadows on the ground) to 6000 (a dull glow in the cloud, no light on the ground). */
	distance: number;
	/** How big a stroke it is, 0..1. */
	strength: number;
	/**
	 * Its return strokes as the eye is shown them, in order: when each begins after `at` (s), how bright (0..1) and
	 * for how long it is at full (s). A real flash has one to five or more, 40 to 100 ms apart, down the same channel;
	 * the picture shows at most `FLASH_CAP.perSecond` (the safety cap, below) and mostly two.
	 */
	strokes: Stroke[];
};
export type Stroke = { at: number; k: number; hold: number };
/**
 * The splice fizzing: the taped joint on the live cable at the cabinets' foot (world.ts `PLACES.splice`), at the rim of the
 * water before the firebox door, shorts in the wet now and then while it rains hard: a crack and a spray of blue-white
 * sparks that fall and are gone in well under a second, the water catching the blue for a frame or two, a puff of
 * steam off the wet spot, a sharp sizzling crackle from there (story.ts, ear.ts, sound.ts). An event with data, like a
 * stroke, laid out ahead of time (`fizzesAt`), so a still, the timeline (`hero-timeline.ts --sparks`) and the sound all
 * agree. Never within `FIZZ_CLEAR` s of a stroke of lightning: it is its own small thing, not the storm's echo.
 */
export type Fizz = {
	/** When the first crack is: the clock's second. */
	at: number;
	/** How big, 0.6..1. */
	k: number;
	/** Its cracks, s after `at`: one, or now and then two (the second smaller, 0.15 to 0.35 s on). */
	pops: number[];
	/** Whether its light shows: 0 under reduced motion (the sparks and the blue are left out; the steam and the sound stay). */
	glow: number;
};
/**
 * One visit's weather: `seed` picks what comes, and it all starts fair at second `origin` of the clock. `calm`
 * (prefers-reduced-motion) keeps every stroke and its thunder but shows no flash and no bolt: the scene darkens a
 * little instead (`Weather.hush`). `turn`: the phase of the wind's slow swing (wind.ts `WIND_TURN`), else the seed's;
 * the page sets it so the swing starts from the still's way (`CLEAR`'s) at the second the still shows, and the plants
 * do not shift when the live picture takes over (mount.ts).
 */
export type Spell = { seed: number; origin: number; force?: 'clear' | 'rain' | 'storm' | 'clearing' | 'fog' | 'drizzle'; calm?: boolean; turn?: number };
/**
 * Photosensitive safety (WCAG 2.3.1, three flashes or below): every return stroke the scene shows is counted as a
 * flash, and no second of the picture holds more than `perSecond` of them, and most strokes show only `mostly`;
 * strokes of lightning are `GAP` s or more apart, so one stroke's flickers are all a second ever holds.
 * scripts/hero-flash-check.ts measures the drawn frames against the limit, and its `--plant` sets both to Infinity
 * (the five return strokes a real flash can have) to see the check fail. Nothing else may change it.
 */
export const FLASH_CAP = { perSecond: 3, mostly: 2 };
/** The least time between two strokes of lightning, s (two in a run); otherwise 8 s or more. */
export const GAP = 5;
/** Nearer than this a stroke's channel is drawn (a bolt beyond the clearing); farther, only the cloud glows (sheet lightning). */
export const BOLT_FAR = 2600;

const WIND0 = WIND_TURN.base;
const dirOf = (a: number): [number, number] => [Math.cos(a), Math.sin(a)];
export const CLEAR: Weather = { kind: 'clear', cloud: 0, rain: 0, wet: 0, wetAt: () => 0, pool: 0, wind: 1, windDir: dirOf(WIND0), fog: 0, mist: 0, gloom: 0, strike: null, flash: 0, bolt: 0, hush: 0, pour: 0, sinceFlash: 1e6, fizz: null, sinceFizz: 1e6, petals: 0 };
/** A pattern of weather lasts this long, start to end; each begins and ends fair. */
export const SPELL = 140;
const hash = (a: number, b: number) => {
	const x = Math.sin(a * 127.1 + b * 311.7 + 74.7) * 43758.5453;
	return x - Math.floor(x);
};
/** What pattern number `i` of a visit is: a shower (with how hard it rains, and whether it flashes), a breezy spell, or fair. */
function pattern(seed: number, i: number): { kind: 'shower' | 'breezy' | 'fair'; hard: number; storm: boolean } {
	const r = hash(seed, i * 3.1 + 1);
	// A visitor should not have to wait long for rain: the first pattern is more often a shower.
	const shower = i >= 0 && r < (i === 0 ? 0.65 : 0.45);
	const hard = 0.5 + 0.5 * hash(seed, i * 5.3 + 2);
	// (A storm is the rare weather: one shower in seven. Most visits are fair or gentle rain.)
	return { kind: shower ? 'shower' : r < 0.8 ? 'breezy' : 'fair', hard, storm: shower && hard > 0.93 };
}
/** A heavy shower that is not a storm now and then flashes too: far off, mostly sheet lightning, a few strokes. */
function heavy(seed: number, i: number, p: { kind: string; hard: number; storm: boolean }): boolean {
	return p.kind === 'shower' && !p.storm && p.hard > 0.85 && hash(seed + 23, i) < 0.45;
}
// A shower, as shares of its pattern: cloud builds, the first drops, the shower, it eases, the cloud breaks.
const RAIN0 = 0.3;
const RAIN1 = 0.72;

/** The weather at second `time` of the clock. A function of the time and the spell alone. */
export function weatherAt(time: number, spell: Spell): Weather {
	const fizz = fizzesAt(time, spell).findLast((f) => f.at <= time && time - f.at < 3) ?? null;
	return { ...skyAt(time, spell), wetAt: wetOf(spell), fizz, sinceFizz: fizz ? time - fizz.at : 1e6 };
}
const wets = new WeakMap<Spell, (t: number) => number>();
/** The spell's `Weather.wetAt`: the same function for every second of it. */
function wetOf(spell: Spell): (t: number) => number {
	let f = wets.get(spell);
	if (!f) {
		f = (t: number) => skyAt(t, spell).wet;
		wets.set(spell, f);
	}
	return f;
}
/** How often the splice may fizz: one chance in each `FIZZ_CELL` s, taken with `FIZZ_ODDS` (about one in 22 s of a shower, 50 s of a storm). */
const FIZZ_CELL = 9;
const FIZZ_ODDS = 0.42;
/** No fizz this near a stroke of lightning, s, before or after. */
const FIZZ_CLEAR = 4;
/**
 * The splice's fizzes round second `time` (the chance before `time`'s and its own), in order: only where it rains hard
 * (0.6 or more: a shower or a storm, never drizzle), on ground that has been wet a while (0.7), and never within
 * `FIZZ_CLEAR` s of a stroke.
 */
export function fizzesAt(time: number, spell: Spell): Fizz[] {
	const out: Fizz[] = [];
	const n = Math.floor(time / FIZZ_CELL);
	for (const c of [n - 1, n]) {
		if (hash(spell.seed + 61, c) >= FIZZ_ODDS) continue;
		// Up to four places in the cell, the first clear of every stroke by `FIZZ_CLEAR` (a storm's strokes come about
		// every 12 s: one place alone would almost never be clear).
		const clear = (at: number) => {
			const w = skyAt(at, spell);
			if (w.rain < 0.6 || w.wet < 0.7) return false;
			return ![at - FIZZ_CLEAR, at, at + FIZZ_CLEAR].flatMap((t) => strikesAt(t, spell)).some((s) => Math.abs(s.at - at) < FIZZ_CLEAR);
		};
		const at = [0, 1, 2, 3].map((j) => c * FIZZ_CELL + 0.5 + (FIZZ_CELL - 1) * hash(spell.seed + 67 + 1000 * j, c)).find(clear);
		if (at === undefined) continue;
		const two = hash(spell.seed + 71, c) < 0.25;
		out.push({ at, k: 0.6 + 0.4 * hash(spell.seed + 73, c), pops: two ? [0, 0.15 + 0.2 * hash(spell.seed + 79, c)] : [0], glow: spell.calm ? 0 : 1 });
	}
	return out;
}
/** The sky's weather alone (`weatherAt` without the splice). */
function skyAt(time: number, spell: Spell): Omit<Weather, 'fizz' | 'sinceFizz' | 'wetAt'> {
	const windTurn = spell.turn ?? spell.seed * 6.3;
	const windDir = dirOf(WIND0 + WIND_TURN.swing * Math.sin(time * WIND_TURN.rate + windTurn));
	if (spell.force === 'clear') return CLEAR;
	if (spell.force === 'rain' || spell.force === 'storm') {
		const storm = spell.force === 'storm';
		const strike = storm ? lastOf(strikesAt(time, spell), time) : null;
		return { kind: 'rain', cloud: 1, rain: storm ? 1 : 0.75, wet: 1, pool: 1, wind: storm ? 1.7 : 1.3, windDir, windTurn, fog: 0, mist: 0, gloom: storm ? 1 : 0.3, strike, ...flashOf(strike, time, spell), petals: 0.7 };
	}
	if (spell.force === 'drizzle') return { ...CLEAR, kind: 'rain', cloud: 0.85, rain: 0.28, wet: 1, pool: 0.9, wind: 0.9, windDir, windTurn, petals: 0.4 };
	if (spell.force === 'clearing') return { ...CLEAR, kind: 'clearing', cloud: 0.15, wet: 0.8, pool: 0.9, mist: 0.8, windDir, windTurn, petals: 0.7 };
	if (spell.force === 'fog') return { ...CLEAR, kind: 'fog', fog: 0.85, wet: 0.25, wind: 0.6, windDir, windTurn };
	const at = time - spell.origin;
	const i = Math.floor(at / SPELL);
	const p = at / SPELL - i;
	const now = pattern(spell.seed, i);
	const before = pattern(spell.seed, i - 1);
	let cloud = 0;
	let rain = 0;
	let wet = 0;
	let pool = 0;
	let wind = 1;
	let gloom = 0;
	let strike: Strike | null = null;
	// A shower knocks down a third of the petals there are to fall, the harder the more; the ones before it did too.
	let petals = 0;
	for (let k = 0; k < Math.min(i, 12); k++) if (pattern(spell.seed, k).kind === 'shower') petals += 0.36 * pattern(spell.seed, k).hard;
	if (at >= 0 && now.kind === 'shower') {
		petals += 0.36 * now.hard * smooth(RAIN0 + 0.04, RAIN1, p);
		cloud = smooth(0.06, 0.3, p) * (1 - smooth(0.68, 0.92, p));
		// Light at first (the drops that spot the stone), then the shower, then it eases.
		rain = now.hard * (0.16 * smooth(RAIN0 - 0.06, RAIN0, p) + 0.84 * smooth(RAIN0 + 0.03, RAIN0 + 0.14, p)) * (1 - smooth(RAIN1 - 0.16, RAIN1, p));
		wet = smooth(RAIN0 - 0.04, RAIN0 + 0.16, p) * (1 - smooth(0, 110, (p - RAIN1) * SPELL));
		pool = smooth(RAIN0 + 0.04, RAIN0 + 0.3, p) * Math.min(1, now.hard * 1.25) * (1 - smooth(15, 150, (p - RAIN1) * SPELL));
		wind = 1 + 0.75 * smooth(0.1, 0.34, p) * (1 - smooth(0.6, 0.85, p)) * now.hard;
		// It darkens as the rain comes on and lightens as it eases: a shower a little, a storm all the way.
		gloom = (now.storm ? 1 : 0.25 + 0.5 * (now.hard - 0.5)) * smooth(RAIN0 + 0.03, RAIN0 + 0.14, p) * (1 - smooth(RAIN1 - 0.16, RAIN1, p));
		if (now.storm || heavy(spell.seed, i, now)) strike = lastOf(strikesAt(time, spell), time);
	} else if (at >= 0 && now.kind === 'breezy') {
		const b = Math.sin(Math.PI * p) ** 2;
		cloud = 0.4 * b;
		wind = 1 + 0.7 * b;
	} else if (at >= 0) {
		cloud = 0.12 * Math.sin(Math.PI * p) ** 2;
	}
	// What the shower before left behind is still drying.
	if (at >= 0 && before.kind === 'shower' && i >= 1) {
		const since = (p + 1 - RAIN1) * SPELL;
		wet = Math.max(wet, 1 - smooth(0, 110, since));
		pool = Math.max(pool, Math.min(1, before.hard * 1.25) * (1 - smooth(15, 150, since)));
	}
	// A foggy dawn, one day in three.
	const d = wrap(time);
	const day = Math.floor(time / DAY);
	const fog = at >= 0 && hash(spell.seed + 9, day) < 0.34 ? 0.85 * span(d, 47, 70, 7) : 0;
	const night = hour(d).night;
	const mist = clamp(wet * 1.4 - 0.2) * (1 - clamp(rain * 4)) * (1 - cloud) * (1 - night);
	const kind: Weather['kind'] = rain > 0.02 ? 'rain' : fog > 0.3 ? 'fog' : wet > 0.25 ? 'clearing' : cloud > 0.55 ? 'overcast' : wind > 1.3 ? 'breezy' : 'clear';
	return { kind, cloud, rain, wet, pool, wind: wind * (1 - 0.4 * fog), windDir, windTurn, fog, mist, gloom, strike, ...flashOf(strike, time, spell), petals: Math.min(1, petals) };
}
/**
 * The strokes of the storm that `time` falls in, in order (none when it is not a storm). A storm is a cell that comes
 * over and goes: `CELL` seconds of a shower's pattern, or of every `HELD` seconds of a held storm.
 */
export function strikesAt(time: number, spell: Spell): Strike[] {
	if (spell.force === 'storm') {
		const n = Math.floor(time / HELD);
		return cell(spell.seed, n, n * HELD, HELD - 7, n * HELD + 26);
	}
	if (spell.force) return [];
	const i = Math.floor((time - spell.origin) / SPELL);
	if (time < spell.origin) return [];
	const p = pattern(spell.seed, i);
	const t0 = spell.origin + i * SPELL;
	if (p.storm) return cell(spell.seed, i, t0 + 0.2 * SPELL, 0.68 * SPELL, t0 + 0.5 * SPELL);
	// (A heavy shower's: two to four, far, while it pours.)
	if (heavy(spell.seed, i, p)) return cell(spell.seed, i, t0 + (RAIN0 + 0.1) * SPELL, 0.3 * SPELL, t0 + 0.47 * SPELL, 2600);
	return [];
}
const HELD = 64;
/**
 * One cell's strokes: from `start` for `len` seconds, nearest at `peak` (no nearer than `least` m). Gaps of 8 to 25
 * s, shorter while it is overhead, and now and then two only `GAP` s apart (a cell's strokes come in runs).
 */
function cell(seed: number, n: number, start: number, len: number, peak: number, least = 300): Strike[] {
	const out: Strike[] = [];
	const from = hash(seed + 5, n) * Math.PI * 2;
	let t = start + 2 + 6 * hash(seed + 3, n);
	for (let k = 0; t < start + len && k < 16; k++) {
		const far = clamp(Math.abs(t - peak) / (0.5 * len));
		const j = hash(seed + 11, n * 31 + k);
		const at = t;
		out.push({
			at,
			// (It comes over from one side and leaves by the other.)
			bearing: from + 0.02 * (t - peak) + 1.2 * (hash(seed + 13, n * 31 + k) - 0.5),
			distance: clamp(Math.max(least, 300 + 6000 * Math.pow(far, 1.25) * (0.7 + 0.6 * j) + 500 * j * (1 - far)), 300, 6000),
			strength: 0.55 + 0.45 * hash(seed + 19, n * 31 + k),
			strokes: strokesOf(seed, n * 31 + k),
		});
		const run = hash(seed + 29, n * 31 + k) < 0.22;
		t += run ? GAP + 1.5 * hash(seed + 31, n * 31 + k) : 8 + 17 * Math.pow(hash(seed + 17, n * 31 + k), 1.4) * (0.35 + 0.65 * far);
	}
	return out;
}
/**
 * A flash's return strokes: how many a real one has (one to five, two the likeliest), each 55 to 100 ms after the
 * last, the first the longest and the later ones nearly as bright (each a flicker the eye sees); then the safety
 * cap (`FLASH_CAP`): a third only now and then, never a fourth.
 */
function strokesOf(seed: number, k: number): Stroke[] {
	const u = hash(seed + 37, k);
	const real = u < 0.12 ? 1 : u < 0.6 ? 2 : u < 0.84 ? 3 : u < 0.95 ? 4 : 5;
	const shown = Math.min(real, hash(seed + 53, k) < 0.6 ? FLASH_CAP.mostly : FLASH_CAP.perSecond);
	const out: Stroke[] = [];
	let at = 0;
	for (let j = 0; j < shown; j++) {
		const h = hash(seed + 41 + j, k);
		out.push({ at, k: j === 0 ? 1 : (j === 1 ? 0.78 : 0.62) + 0.18 * h, hold: j === 0 ? 0.04 : 0.022 + 0.014 * h });
		at += 0.055 + 0.045 * hash(seed + 47 + j, k);
	}
	return out;
}
const lastOf = (all: Strike[], time: number): Strike | null => all.findLast((s) => s.at <= time && time - s.at < 30) ?? null;
/** How much of a stroke's light reaches the ground of the clearing, 0..1: all of a near one's, none of a far one's (sheet lightning). */
export const groundOf = (s: Strike): number => 1 - smooth(700, 3200, s.distance);
/**
 * The light of a stroke `since` s after it began, 0..1: each return stroke at full for its `hold`, falling fast
 * (18 ms) to the channel's dim glow between them, then an afterglow that dies over a third of a second. Each stroke
 * is one flash of the picture; the dips between are deep enough (under a fifth) to be seen at 60 frames a second.
 */
export function lightOf(s: Strike, since: number): number {
	if (since < 0 || since > 0.9) return 0;
	let v = 0;
	for (const k of s.strokes) {
		const dt = since - k.at;
		if (dt >= 0) v = Math.max(v, dt < k.hold ? k.k : k.k * Math.exp(-(dt - k.hold) / 0.018));
	}
	const end = s.strokes.at(-1)!;
	const after = since - end.at - end.hold;
	return Math.max(v, after < 0 ? 0.12 : 0.3 * Math.pow(1 - smooth(0, 0.32, after), 1.5));
}
/** A stroke's brightness now, its channel's (the bolt, near ones only), or under reduced motion the hush in their place. */
function flashOf(s: Strike | null, time: number, spell: Spell): { flash: number; bolt: number; hush: number; pour: number; sinceFlash: number } {
	if (!s) return { flash: 0, bolt: 0, hush: 0, pour: 0, sinceFlash: 1e6 };
	const since = time - s.at;
	const pour = pourOf(s, since);
	if (spell.calm) return { flash: 0, bolt: 0, hush: 0.1 * groundOf(s) * smooth(0, 0.6, since) * (1 - smooth(1.2, 3, since)), pour, sinceFlash: since };
	const power = (0.45 + 0.55 * s.strength) * Math.min(1, Math.pow(300 / s.distance, 0.55));
	const v = lightOf(s, since);
	return { flash: power * v, bolt: s.distance < BOLT_FAR ? v * (0.6 + 0.4 * s.strength) : 0, hush: 0, pour, sinceFlash: since };
}
/**
 * The sky opening `since` s after stroke `s` (`Weather.pour`): only after a near one (full within 500 m, none past
 * 1.6 km), rising from about 0.8 s to 2.2 s after the flash, held, and gone by 9 s. scripts/hero-sound-sim.ts uses it too.
 */
export function pourOf(s: Strike, since: number): number {
	const near = clamp((1600 - s.distance) / 1100);
	return near * (0.6 + 0.4 * s.strength) * smooth(0.8, 2.2, since) * (1 - smooth(4.5, 9, since));
}

const span = (x: number, a: number, b: number, e: number) => smooth(a, a + e, x) * (1 - smooth(b - e, b, x));
const wrap = (t: number) => ((t % DAY) + DAY) % DAY;

/** The light of second `d` of the day, before the sun's own rise and fall is counted. `night`: 0 by day to 1 in the dark. */
export function hour(d: number): { sky: { sun: V3; up: V3; down: V3 }; night: number; gold: number } {
	const night = smooth(27, 36, d) * (1 - smooth(54, 63, d));
	const gold = span(d, 19, 35, 8) + span(d, 53, 67, 6);
	const sun = lerp3(lerp3([1.42, 1.24, 0.9], [1.6, 0.84, 0.4], clamp(gold)), [0.22, 0.32, 0.56], night);
	const up = lerp3(lerp3([0.2, 0.35, 0.42], [0.34, 0.28, 0.4], clamp(gold)), [0.07, 0.12, 0.22], night);
	const down = lerp3([0.18, 0.25, 0.17], [0.04, 0.08, 0.1], night);
	return { sky: { sun, up, down }, night, gold };
}

/** Where the light comes from at second `d`: the sun on its arc by day, the moon by night. */
export function sunAt(d: number): V3 {
	if (d >= DUSK && d < DAWN) return MOON;
	const since = wrap(d - DAWN);
	const toNoon = wrap(NOON - DAWN);
	const toDusk = wrap(DUSK - DAWN);
	if (since < toNoon) return norm(lerp3(RISE, SUN, smooth(0, 1, since / toNoon) * 0.5 + (since / toNoon) * 0.5));
	return norm(lerp3(SUN, SET, Math.pow((since - toNoon) / (toDusk - toNoon), 1.6)));
}

/** The light at second `time` under weather `w` (fair when none is given, as the stills are). */
export function envAt(time: number, w: Weather = CLEAR): Env {
	const d = wrap(time);
	const { sky, night, gold } = hour(d);
	// Cloud takes most of the direct light and turns the sky's light grey and flat; when the sun comes back on wet
	// ground it comes back brighter. A flash lights everything from above for an instant.
	// (Cloud does not make the picture flat: a pale cool light still comes from above and less comes up off the
	// ground, so tops stay lighter than sides and shade is cool; and a third of the sun still gets through.)
	const dim = (1 - 0.93 * w.cloud) * (1 + 0.3 * w.wet * (1 - w.cloud) * (1 - night));
	const grey: V3 = [0.5 - 0.41 * night, 0.6 - 0.48 * night, 0.76 - 0.57 * night];
	const up = lerp3(sky.up, grey, 0.8 * w.cloud);
	const bounce = 1 - 0.4 * w.cloud;
	// The weather's own darkness, times the hour: a storm keeps a little over half of the overcast sky's light by
	// day (a quarter of a fair day's in all) and turns it a deep blue-grey; by night it keeps a third, near black.
	const gl = w.gloom;
	const lid = 1 - 0.42 * gl - 0.25 * gl * night;
	const deep: V3 = [lid * (1 - 0.28 * gl), lid * (1 - 0.16 * gl), lid];
	// Lightning. The sky and the cloud carry it (so the pools flash and the rain stands lit in the air); a near
	// stroke also throws a cool hard light from where it struck, high up, with shadows the wrong way for a moment.
	// What it lights rises to a cool brightness well short of white, and each return stroke is a flash of the picture
	// (so the safety cap, FLASH_CAP, is what keeps a second at three or fewer). After a near one the eye is a little
	// dazzled: it is darker than before for a second, and the fire takes the picture back.
	const st = w.strike;
	const lit = w.flash * 0.42;
	const ground = st ? w.flash * groundOf(st) : 0;
	const white = st ? 1 - smooth(300, 2500, st.distance) : 0;
	// (Under reduced motion there is no flash: the light only sinks a little and comes back, over seconds: `hush`.)
	const dazed = (st ? 1 - 0.14 * groundOf(st) * (0.45 + 0.55 * st.strength) * smooth(0.45, 0.62, w.sinceFlash) * (1 - smooth(0.9, 1.8, w.sinceFlash)) : 1) * (1 - w.hush);
	const high = st ? 0.95 + 0.3 * groundOf(st) : 1;
	const from: V3 = st && ground > 0.004 ? [Math.cos(st.bearing) * Math.cos(high), Math.sin(high), Math.sin(st.bearing) * Math.cos(high)] : [0, 1, 0];
	// The direct light sinks to nothing where the sun and the moon change places.
	const dip = smooth(0, 1, Math.min(Math.abs(d - DUSK), Math.abs(d - DAWN), Math.abs(d - DAWN + DAY)) / 3);
	return {
		// (While a near stroke lights the ground the one shadowed light is the stroke's: the sun gives next to nothing under a storm.)
		sun: ground > 0.004 ? from : sunAt(d),
		// (What sun comes through cloud has lost its warmth.)
		sunCol: [
			sky.sun[0] * dip * dim * (1 - 0.25 * w.cloud) * (1 - 0.7 * gl) * dazed + ground * lerp(0.8, 1.15, white),
			sky.sun[1] * dip * dim * (1 - 0.7 * gl) * dazed + ground * lerp(0.95, 1.22, white),
			sky.sun[2] * dip * dim * (1 + 0.3 * w.cloud) * (1 - 0.7 * gl) * dazed + ground * 1.38,
		],
		up: [up[0] * deep[0] * dazed + lit * 0.8, up[1] * deep[1] * dazed + lit, up[2] * deep[2] * dazed + lit * 1.3],
		down: [sky.down[0] * bounce * (1 - 0.1 * w.cloud) * (1 - 0.6 * gl) * dazed + lit * 0.2, sky.down[1] * bounce * (1 - 0.6 * gl) * dazed + lit * 0.2, sky.down[2] * bounce * (1 + 0.15 * w.cloud) * (1 - 0.5 * gl) * dazed + lit * 0.28],
		shafts: dip * (0.4 + 0.6 * clamp(gold)) * (1 - 0.65 * night) * (1 - w.cloud) * (1 + 1.3 * w.mist),
		night,
		hover: 0,
		weather: w,
		cloudTravel: time * CLOUD_PACE,
	};
}
/** The cloud shadows' pace in a breeze of strength 1, in the shader's units a second. */
export const CLOUD_PACE = 0.045;

/**
 * Moves what the world itself moves: the post's lamp swinging on its arm in the gusts (wind.ts, the one wind: it is
 * blown over as a front reaches the post, a beat after the grass there, and hangs nearly still in the lull), and the
 * day dial's needle (noon straight up, clockwise, once a day).
 */
export function ambient(frame: Frame, time: number, weather: Weather) {
	frame.bones[WORLD_BONE.dial] = about(PLACES.needles[DAY_DIAL], rotZ((-2 * Math.PI * (wrap(time) - NOON_AT)) / DAY));
	const [px, , pz] = PLACES.shadePivot;
	const blown = gustWide(px, pz, time, 0.3, ANSWER.crown[1], weather.windDir) * Math.min(weather.wind, 1.8);
	// (Blown away from the wind along the picture's x; it rocks on its arm a little, more in a gust, at one slow rate.)
	const swing = -weather.windDir[0] * (0.02 + 0.13 * blown) + (0.012 + 0.03 * blown) * Math.sin(time * 2.1);
	frame.bones[WORLD_BONE.shade] = about(PLACES.shadePivot, rotZ(swing));
	// The tape unit's reels, on the smooth clock: the shader draws them turning (motion.ts).
	frame.spin = reelsAt(wrap(time), DAY).map((r) => [r.angle, r.speed, r.pack] as [number, number, number]);
	// The birds fly on the smooth clock: a wingbeat is a key a sixtieth of a second (birds.ts).
	birdBones(frame.bones, time, weather.wetAt, frame.birdMoves);
	// The squirrel too (squirrel.ts): its runs and flicks are quick.
	if (frame.squirrel) squirrelBones(frame.bones, frame.squirrel, time);
	// And the worms with them (story.ts put their cards first): one in the robin's beak goes where the beak is.
	if (frame.cards.length >= WORMS * 12 && frame.cards[4] === WORM_CARD) wormCards(frame.cards, 0, time, weather.wetAt, frame.birdMoves);
	// The firebox burns on the smooth clock too: its level is the story's step's, its flicker this moment's. (Once per
	// frame drawn, after mount.ts `calm.ease` has set the lights from what the step asked for: the door's light is
	// scaled here, from that, each frame; its strength stays under 1.4 as story.ts made it.)
	if (frame.fire !== undefined) {
		const k = flicker(time);
		frame.lit[0] = frame.fire * k;
		const L = frame.lights[0];
		if (L) L.col = L.col.map((c) => c * Math.min(k, 1.4 / Math.max(frame.fire ?? 0, 1e-3))) as V3;
	}
}
