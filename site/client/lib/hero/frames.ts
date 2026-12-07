/**
 * The home eye and the two frames the stills are rendered in: one home for where the camera looks from and what it
 * shows. mount.ts draws with them; behave.ts stages a scene where both frames show it (`inFrame`).
 */
import { Math } from './dmath';
import { type V3, cross, norm } from './math';

export const YAW = Math.PI / 4;
/** 30 degrees down: lines along the ground's axes climb one pixel for every two across. */
export const PITCH = Math.PI / 6;
/** The afternoon sun direction (unit vector), shared by engine, sky, plants, and world canopy layout. */
export const SUN: V3 = norm([-0.62, 0.66, 0.42]);

/**
 * The two frames the stills are rendered in. `aspect` is width over height; `halfH` is how many metres of the world
 * the frame shows from its middle to its top; `look` is the frame's middle, in metres to the right and up of the
 * world's origin as the camera sees it; `art` is how many of the still's pixels make one art pixel.
 */
export const FRAMES = {
	// (`quiet`: where the page's words lie, engine.ts View.quiet: the right of the wide picture from about 57% of its width, the top of the tall one.)
	wide: { aspect: 2400 / 1350, halfH: 4.6, look: [1.5, 2.45] as [number, number], w: 2400, h: 1350, art: 2, quiet: [1, 0, 0.46, 0.6] as [number, number, number, number] },
	phone: { aspect: 1200 / 1500, halfH: 4.0, look: [0.1, 2.3] as [number, number], w: 1200, h: 1500, art: 3, quiet: [0, -1, -0.4, -0.24] as [number, number, number, number] },
} as const;
export type FrameName = keyof typeof FRAMES;

export function cameraAxes(yaw: number, pitch: number): { right: V3; up: V3; fwd: V3 } {
	const fwd: V3 = [-Math.cos(pitch) * Math.sin(yaw), -Math.sin(pitch), -Math.cos(pitch) * Math.cos(yaw)];
	const right = norm(cross(fwd, [0, 1, 0]));
	const up = cross(right, fwd);
	return { right, up, fwd };
}

const HOME = cameraAxes(YAW, PITCH);
/**
 * How far inside the frame `name` the point `p` is drawn and short of its quiet side (`quiet`: where the page's words lie
 * over it, in the deepest shade), in metres of the world: its least way in from the four edges and that line, less
 * than zero outside.
 */
export function inFrame(name: FrameName, p: V3): number {
	const f = FRAMES[name];
	const hw = f.halfH * f.aspect;
	const u = p[0] * HOME.right[0] + p[1] * HOME.right[1] + p[2] * HOME.right[2] - f.look[0];
	const v = p[0] * HOME.up[0] + p[1] * HOME.up[1] + p[2] * HOME.up[2] - f.look[1];
	// (The quiet side is past `to` of `a` times the place from the left plus `b` times the place from the top, each 0 to 1.)
	const [a, b, , to] = f.quiet;
	const q = a * (0.5 + u / (2 * hw)) + b * (0.5 - v / (2 * f.halfH));
	return Math.min(hw - Math.abs(u), f.halfH - Math.abs(v), (to - q) / Math.hypot(a / (2 * hw), b / (2 * f.halfH)));
}
