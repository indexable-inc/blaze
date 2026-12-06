/**
 * The hour and the weather of "First fire": what the world does by itself, whoever is in it. `envAt(t)` gives the
 * engine the light of second `t` (where the sun or the moon stands, its colour, the sky's, how strong the shafts
 * through the canopy are) and how far the wind has pushed the hung wire; `ambient(frame, t)` moves the bones the
 * world owns (`WORLD_BONE`). story.ts decides what the robot and the fox do and which lamps burn; it reads `hour`
 * here when it needs to know how dark it is. `weatherAt(t, spell)` is the weather (`Weather`): fair spells, breezy
 * ones, showers that build, fall, ease and dry, a storm's flashes, a foggy dawn.
 *
 * A day is `DAY` seconds. The sun comes up low in front of the picture's right (d = 56), climbs over to the left
 * where it stands in the afternoon (`SUN`, d = 8), and goes down low on the left (d = 31), raking long shadows across
 * the slabs. Its light fades out, the moon's fades in from high on the left, and before dawn the two change places
 * again in the dark of the moment. The direction moves every frame: at this day's pace a long shadow's tip crosses
 * about half an art pixel a frame, which reads as gliding; moved in steps it jumped (it was tried at 0.5 s).
 */
import { type Frame, SUN } from './engine';
import { type V3, about, clamp, lerp, lerp3, norm, rotZ, smooth } from './math';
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
	/** How far the wind has pushed the middle of a hung wire, metres. */
	sway: number;
	/** The thing under the pointer, to be drawn round: its middle and its half-sizes along x, y and z. */
	hover: { at: V3; half: V3 } | null;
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
	/** How full the hollows of the flagstones and the path are: 0 dry, 1 brim-full. Slower than `wet` both ways. */
	pool: number;
	/** Wind strength (1 is the usual breeze) and the way it blows: a unit vector in world x, z. */
	wind: number;
	windDir: [number, number];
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
	/** How bright that stroke is now, 0..1 (worked out from `strike`): the stroke, a dip, one weaker re-strike, an afterglow. A near one reaches 1; a far one is a dull glow under 0.3. */
	flash: number;
	/** Seconds since `strike` began, or a large number (worked out from `strike`). */
	sinceFlash: number;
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
};
export type Spell = { seed: number; origin: number; force?: 'clear' | 'rain' | 'storm' | 'clearing' | 'fog' | 'drizzle' };

const WIND0 = Math.atan2(-0.6, 0.8);
const dirOf = (a: number): [number, number] => [Math.cos(a), Math.sin(a)];
export const CLEAR: Weather = { kind: 'clear', cloud: 0, rain: 0, wet: 0, pool: 0, wind: 1, windDir: dirOf(WIND0), fog: 0, mist: 0, gloom: 0, strike: null, flash: 0, sinceFlash: 1e6, petals: 0 };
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
// A shower, as shares of its pattern: cloud builds, the first drops, the shower, it eases, the cloud breaks.
const RAIN0 = 0.3;
const RAIN1 = 0.72;

/** The weather at second `time` of the clock. A function of the time and the spell alone. */
export function weatherAt(time: number, spell: Spell): Weather {
	const windDir = dirOf(WIND0 + 0.3 * Math.sin(time * 0.011 + spell.seed * 6.3));
	if (spell.force === 'clear') return CLEAR;
	if (spell.force === 'rain' || spell.force === 'storm') {
		const storm = spell.force === 'storm';
		const strike = storm ? lastOf(strikesAt(time, spell), time) : null;
		return { kind: 'rain', cloud: 1, rain: storm ? 1 : 0.75, wet: 1, pool: 1, wind: storm ? 1.7 : 1.3, windDir, fog: 0, mist: 0, gloom: storm ? 1 : 0.3, strike, ...flashOf(strike, time), petals: 0.7 };
	}
	if (spell.force === 'drizzle') return { ...CLEAR, kind: 'rain', cloud: 0.85, rain: 0.28, wet: 1, pool: 0.9, wind: 0.9, windDir, petals: 0.4 };
	if (spell.force === 'clearing') return { ...CLEAR, kind: 'clearing', cloud: 0.15, wet: 0.8, pool: 0.9, mist: 0.8, windDir, petals: 0.7 };
	if (spell.force === 'fog') return { ...CLEAR, kind: 'fog', fog: 0.85, wet: 0.25, wind: 0.6, windDir };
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
		if (now.storm) strike = lastOf(strikesAt(time, spell), time);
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
	return { kind, cloud, rain, wet, pool, wind: wind * (1 - 0.4 * fog), windDir, fog, mist, gloom, strike, ...flashOf(strike, time), petals: Math.min(1, petals) };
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
	if (time < spell.origin || !pattern(spell.seed, i).storm) return [];
	const t0 = spell.origin + i * SPELL;
	return cell(spell.seed, i, t0 + 0.2 * SPELL, 0.68 * SPELL, t0 + 0.5 * SPELL);
}
const HELD = 64;
/** One cell's strokes: from `start` for `len` seconds, nearest at `peak`. Gaps of 8 to 25 s, shorter while it is overhead. */
function cell(seed: number, n: number, start: number, len: number, peak: number): Strike[] {
	const out: Strike[] = [];
	const from = hash(seed + 5, n) * Math.PI * 2;
	let t = start + 2 + 6 * hash(seed + 3, n);
	for (let k = 0; t < start + len && k < 16; k++) {
		const far = clamp(Math.abs(t - peak) / (0.5 * len));
		const j = hash(seed + 11, n * 31 + k);
		out.push({
			at: t,
			// (It comes over from one side and leaves by the other.)
			bearing: from + 0.02 * (t - peak) + 1.2 * (hash(seed + 13, n * 31 + k) - 0.5),
			distance: clamp(300 + 6000 * far ** 1.25 * (0.7 + 0.6 * j) + 500 * j * (1 - far), 300, 6000),
			strength: 0.55 + 0.45 * hash(seed + 19, n * 31 + k),
		});
		t += 8 + 17 * hash(seed + 17, n * 31 + k) ** 1.4 * (0.35 + 0.65 * far);
	}
	return out;
}
const lastOf = (all: Strike[], time: number): Strike | null => all.findLast((s) => s.at <= time && time - s.at < 30) ?? null;
/** How much of a stroke's light reaches the ground of the clearing, 0..1: all of a near one's, none of a far one's (sheet lightning). */
export const groundOf = (s: Strike): number => 1 - smooth(700, 3200, s.distance);
/**
 * A stroke's brightness now. Its shape in time is a real one's: the stroke at full for 40 ms, a dip, one weaker
 * re-strike 60 to 120 ms after it, then an afterglow that dies over a third of a second. Two peaks and no more, and
 * strokes are 8 s or more apart, so it stays well inside three flashes in any second.
 */
function flashOf(s: Strike | null, time: number): { flash: number; sinceFlash: number } {
	if (!s) return { flash: 0, sinceFlash: 1e6 };
	const since = time - s.at;
	const power = (0.45 + 0.55 * s.strength) * Math.min(1, (300 / s.distance) ** 0.55);
	const again = 0.1 + 0.06 * hash(s.at, s.distance);
	const shape = since > 0.75 ? 0 : since < 0.04 ? 1 : since < again ? 0.14 : since < again + 0.035 ? 0.55 : 0.3 * (1 - smooth(0, 0.32, since - again - 0.035)) ** 1.5;
	return { flash: power * shape, sinceFlash: since };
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
	return norm(lerp3(SUN, SET, ((since - toNoon) / (toDusk - toNoon)) ** 1.6));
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
	// What it lights rises to a cool middle brightness, never to white. After a near one the eye is a little dazzled:
	// it is darker than before for a second, and the fire takes the picture back.
	const st = w.strike;
	const lit = w.flash * 0.28;
	const ground = st ? w.flash * groundOf(st) : 0;
	const white = st ? 1 - smooth(300, 2500, st.distance) : 0;
	const dazed = st ? 1 - 0.14 * groundOf(st) * (0.45 + 0.55 * st.strength) * smooth(0.45, 0.62, w.sinceFlash) * (1 - smooth(0.9, 1.8, w.sinceFlash)) : 1;
	const high = st ? 0.95 + 0.3 * groundOf(st) : 1;
	const from: V3 = st && ground > 0.004 ? [Math.cos(st.bearing) * Math.cos(high), Math.sin(high), Math.sin(st.bearing) * Math.cos(high)] : [0, 1, 0];
	// The direct light sinks to nothing where the sun and the moon change places.
	const dip = smooth(0, 1, Math.min(Math.abs(d - DUSK), Math.abs(d - DAWN), Math.abs(d - DAWN + DAY)) / 3);
	return {
		// (While a near stroke lights the ground the one shadowed light is the stroke's: the sun gives next to nothing under a storm.)
		sun: ground > 0.004 ? from : sunAt(d),
		// (What sun comes through cloud has lost its warmth.)
		sunCol: [
			sky.sun[0] * dip * dim * (1 - 0.25 * w.cloud) * (1 - 0.7 * gl) * dazed + ground * lerp(0.56, 0.82, white),
			sky.sun[1] * dip * dim * (1 - 0.7 * gl) * dazed + ground * lerp(0.68, 0.88, white),
			sky.sun[2] * dip * dim * (1 + 0.3 * w.cloud) * (1 - 0.7 * gl) * dazed + ground * 1.0,
		],
		up: [up[0] * deep[0] * dazed + lit * 0.8, up[1] * deep[1] * dazed + lit, up[2] * deep[2] * dazed + lit * 1.3],
		down: [sky.down[0] * bounce * (1 - 0.1 * w.cloud) * (1 - 0.6 * gl) * dazed + lit * 0.2, sky.down[1] * bounce * (1 - 0.6 * gl) * dazed + lit * 0.2, sky.down[2] * bounce * (1 + 0.15 * w.cloud) * (1 - 0.5 * gl) * dazed + lit * 0.28],
		shafts: dip * (0.4 + 0.6 * clamp(gold)) * (1 - 0.65 * night) * (1 - w.cloud) * (1 + 1.3 * w.mist),
		sway: 0.03 * Math.sin(time * 1.1) + 0.018 * Math.sin(time * 2.3 + 1) + 0.012 * Math.sin(time * 0.37),
		hover: null,
		weather: w,
		cloudTravel: time * CLOUD_PACE,
	};
}
/** The cloud shadows' pace in a breeze of strength 1, in the shader's units a second. */
export const CLOUD_PACE = 0.045;

/** Moves what the world itself moves: the post's lamp swinging on its arm, and the day dial's needle (noon straight up, clockwise, once a day). */
export function ambient(frame: Frame, time: number) {
	frame.bones[WORLD_BONE.dial] = about(PLACES.needles[DAY_DIAL], rotZ((-2 * Math.PI * (wrap(time) - NOON_AT)) / DAY));
	frame.bones[WORLD_BONE.shade] = about(PLACES.shadePivot, rotZ(0.07 * Math.sin(time * 1.3) + 0.035 * Math.sin(time * 2.9 + 0.6)));
}

// ---- the wind's gusts, on the CPU: the one twin of shaders.wgsl.ts `gustWide` (for sound and for the characters) ----
const f32 = Math.fround;
const fract = (x: number) => x - Math.floor(x);
/** shaders.wgsl.ts `hash21`, in 32-bit floats as the GPU computes it. */
export function hash21(px: number, py: number): number {
	let qx = f32(fract(f32(px * 123.34)));
	let qy = f32(fract(f32(py * 456.21)));
	const d = f32(f32(qx * f32(qx + 45.32)) + f32(qy * f32(qy + 45.32)));
	qx = f32(qx + d);
	qy = f32(qy + d);
	return fract(f32(qx * qy));
}
/** shaders.wgsl.ts `vnoise`. */
export function vnoise(px: number, py: number): number {
	const ix = Math.floor(px);
	const iy = Math.floor(py);
	const fx = px - ix;
	const fy = py - iy;
	const ux = fx * fx * (3 - 2 * fx);
	const uy = fy * fy * (3 - 2 * fy);
	const a = hash21(ix, iy) + (hash21(ix + 1, iy) - hash21(ix, iy)) * ux;
	const b = hash21(ix, iy + 1) + (hash21(ix + 1, iy + 1) - hash21(ix, iy + 1)) * ux;
	return a + (b - a) * uy;
}
/**
 * The gust at ground point (x, z) at second `t` of the shaders' clock, 0..1: shaders.wgsl.ts `gustWide`, the same
 * numbers. `lag` seconds late, its front rising over `edge` of the way between fronts, the wind going `dir` ([x, z],
 * unit: `Weather.windDir`). The grass is `gustWide(x, z, t, 0, 0.07, dir)`, the canopy `(x, z, t, 0.7, 0.22, dir)`.
 * What moves a thing is this times `Weather.wind`.
 */
export function gustWide(x: number, z: number, t0: number, lag: number, edge: number, dir: readonly [number, number]): number {
	const t = t0 - lag;
	const along = x * dir[0] + z * dir[1];
	const across = x * -dir[1] + z * dir[0];
	const s = (along - t * 2.7) / 19 + 0.09 * Math.sin(across * 0.31 + t * 0.2) + 0.5;
	const u = fract(s);
	const front = smooth(1, 1 - edge, u) * Math.exp(-Math.max(1 - edge - u, 0) * 5.5) * (0.6 + 0.4 * vnoise(across * 0.35, Math.floor(s)));
	const n = vnoise(along * 0.3 - t * 0.75, across * 0.16 + t * 0.05);
	return clamp(front * 1.1 + 0.45 * smooth(0.5, 0.85, n));
}
/** The gust in the grass at a place: `gustWide` with the grass's numbers. */
export const gustAt = (x: number, z: number, t: number, w: Weather): number => gustWide(x, z, t, 0, 0.07, w.windDir);
