/**
 * Every way the robot and the fox walk, by construction, for the checks that hold their walks to something
 * (scripts/hero-collide-check.ts: nobody into anybody or anything; scripts/hero-trample-check.ts: no plant drawn into a
 * body). Each one's places (behave.ts `SPOTS`) and one walk that goes from each of them to each other once: an Euler
 * circuit of every ordered pair (each place has as many ways in as out, so there is one). A check that walks it meets
 * the route between every two places, planned as the behaviour plans it (behave.ts `Walker.goTo`, nav.ts `Grid`),
 * whatever the behaviour's random draws make of the minutes: a change elsewhere does not send it another way.
 */
import { OPENING, SPOTS, type Sim, type Starts } from './behave';

type Spot = keyof typeof SPOTS;
/** Where each walks to and from: the robot's errands and its keys; the fox's places by the robot, to lie and to find. */
export const ROUTE_PLACES = {
	robot: ['terminal', 'gauge', 'kettle', 'puddle', 'edge', 'firebox', 'back'],
	fox: ['beside', 'mark', 'markOut', 'warm', 'hearthDry', 'hearth', 'watch', 'nest', 'pool', 'burrow', 'log', 'clover', 'spanner'],
} as const satisfies Record<string, readonly Spot[]>;
export type RouteWalker = keyof typeof ROUTE_PLACES;
export type Leg = readonly [Spot, Spot];

/** The legs in the order walked: from the first place, every ordered pair of places once, and back to it (Hierholzer). */
export function routeLegs(who: RouteWalker): Leg[] {
	const p: readonly Spot[] = ROUTE_PLACES[who];
	const out = p.map((_, i) => p.map((_, j) => j).filter((j) => j !== i));
	const stack = [0];
	const tour: number[] = [];
	while (stack.length) {
		const v = stack[stack.length - 1];
		const w = out[v].shift();
		if (w === undefined) tour.push(stack.pop() as number);
		else stack.push(w);
	}
	tour.reverse();
	return tour.slice(1).map((b, i): Leg => [p[tour[i]], p[b]]);
}

/** Where a `Sim` for `walkRoutes(who, legs)` puts the two: the walker at the first leg's start, the other as the opening has it. */
export const routeStarts = (who: RouteWalker, legs: readonly Leg[]): Starts => ({ ...OPENING, [who]: SPOTS[legs[0][0]], ...(who === 'fox' ? { foxPosture: 'stand' } : {}) });
/** A walk under way: which leg (an index into the legs given), and whether it is over. */
export type Walking = { leg: () => number; done: () => boolean };
/**
 * Walks `legs` (a stretch of `routeLegs(who)`, in order) on a fresh `Sim` made at `routeStarts(who, legs)`: each leg,
 * a breath at each place. (Started there, not walked there from the opening: a change to the opening moves no route.) The other one is held still the while (the robot reading at its keys, behave.ts
 * `Sim.rehearse`, which keeps the story and the scenes off; the fox sat beside the robot), and each walks as the
 * behaviour walks it there: the robot at its errand pace, the fox at a walk, or a trot over a long way.
 */
export function walkRoutes(sim: Sim, who: RouteWalker, legs: readonly Leg[]): Walking {
	const w = who === 'robot' ? sim.robot : sim.fox;
	const s0 = SPOTS[legs[0][0]];
	if (Math.hypot(w.mover.x - s0.x, w.mover.z - s0.z) > 1e-6) throw new Error(`walkRoutes: the ${who} is not at ${legs[0][0]}, the first leg's start: make the Sim at routeStarts(who, legs)`);
	let leg = 0;
	let over = false;
	const breath = 0.3;
	if (who === 'robot') {
		sim.rehearsing = true;
		const fox = sim.fox;
		fox.interrupt(
			(function* () {
				const b = SPOTS.beside;
				yield* fox.goTo(b.x, b.z, b.face, 0.6);
				yield* fox.settle('sit');
				for (;;) yield;
			})(),
		);
		const robot = sim.robot;
		robot.interrupt(
			(function* () {
				for (let i = 0; i < legs.length; i++) {
					leg = i;
					const s = SPOTS[legs[i][1]];
					yield* robot.rise();
					yield* robot.goTo(s.x, s.z, s.face, 0.5);
					yield* robot.wait(breath);
				}
				over = true;
				for (;;) yield;
			})(),
		);
	} else {
		sim.rehearse([{ act: 'read', dur: 1e6 }]);
		const fox = sim.fox;
		fox.interrupt(
			(function* () {
				for (let i = 0; i < legs.length; i++) {
					leg = i;
					const s = SPOTS[legs[i][1]];
					const far = Math.hypot(s.x - fox.mover.x, s.z - fox.mover.z);
					yield* fox.goTo(s.x, s.z, s.face, far > 2.2 ? 1.5 : 0.6);
					yield* fox.wait(breath);
				}
				over = true;
				for (;;) yield;
			})(),
		);
	}
	return { leg: () => leg, done: () => over };
}
