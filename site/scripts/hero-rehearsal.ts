/**
 * The rehearsal's parts that hero-collide-check.ts and hero-reach-check.ts both play: each act or scene asked for
 * directly, from a fresh start where it is played, the other body held still, nobody touching anything. So what a
 * part measures depends on its act alone, not on where the random minutes happen to have taken the two.
 */
import { CRUMB, OPENING, ROBOT_ACTS, SPELL, type Rehearsed, SPOTS, type Sim, type Starts, THORN_HANDS, askedScenes } from '../client/lib/hero/behave';
import { PROJECTS, WORKS_ACTS, worksRehearse } from '../client/lib/hero/projects';

/**
 * A part of the rehearsal: which, how long at most, where the two stand at its first step (`at`, built for its act:
 * the fox made standing at the place it plays at, and settling from there, the robot at its act's; never walked there
 * from the opening, so a change to the opening moves only the parts played there), and its start on a fresh `Sim(1)`
 * made so (and when it is over).
 */
export type Part = { name: string; secs: number; at: Starts; start: (sim: Sim) => () => boolean };

/** The robot held at its keys reading, the fire story kept off (`Sim.rehearsing`): what the fox's parts are played beside. */
export const robotHeld = (sim: Sim) => sim.rehearse([{ act: 'read', dur: 1e6 }]);
/** The fox sat where it starts, beside the robot, for as long as the robot's part lasts. */
export const foxHeld = (sim: Sim) => {
	const fox = sim.fox;
	fox.interrupt(
		(function* () {
			yield* fox.goTo(SPOTS.beside.x, SPOTS.beside.z, SPOTS.beside.face, 0.6);
			yield* fox.settle('sit');
			for (;;) yield;
		})(),
	);
};
/**
 * Each of the robot's acts (behave.ts `ROBOT_ACTS`), at its place or as it stands at its keys, the fox sat beside it.
 * Not the works' (projects.ts `WORKS_ACTS`): they are played at the works' stands only, `worksParts` (rummaged by the
 * desk, its hands would dig at a heap that is not there). Nor the thorn's (behave.ts `THORN_HANDS`): they are played
 * in their scene only, `sceneParts(['thorn'])`, bowed to the fox's paw where there is room (`Sim.thornRoom`); at the
 * keys the paw it bowed to was in the desk, its hands asked into the crate.
 */
export const robotActParts = (): Part[] =>
	Object.entries(ROBOT_ACTS).filter(([act]) => !(act in WORKS_ACTS) && !THORN_HANDS.includes(act)).map(([act, a]): Part => ({
		name: `robot ${act}`,
		secs: 40,
		at: { ...OPENING, robot: a.spot ? SPOTS[a.spot] : OPENING.robot },
		start: (sim) => {
			foxHeld(sim);
			const part: Rehearsed = { act, dur: a.dur, ...(a.spot ? { spot: SPOTS[a.spot] } : {}) };
			sim.rehearse([part, { act, dur: a.dur }]);
			return () => !sim.rehearsing;
		},
	}));
/**
 * The robot's quiet spells (behave.ts `Robot.spellPart`), each for its longest, asked for directly with the story kept
 * off (`Sim.rehearsing`), once the fox is curled up in its nest and held there: far enough off that a bird comes to
 * the robot (the robin to its aerial, the grey tit to the crumb on its palm, `Sim.stepTrust`). Asked for in the
 * ordinary way (`still@1`) a spell waits for the fox to be far off or asleep, which its own wandering decides.
 */
export const spellPart = (kind: 'still' | 'palm'): Part => ({
	name: `spell ${kind}`,
	secs: 90,
	at: { ...OPENING, fox: SPOTS.nest, foxPosture: 'stand' },
	start: (sim) => {
		sim.rehearsing = true;
		const { fox, robot } = sim;
		const n = SPOTS.nest;
		let there = false;
		fox.interrupt(
			(function* () {
				yield* fox.goTo(n.x, n.z, n.face, 0.6);
				yield* fox.settle('curl');
				there = true;
				for (;;) yield;
			})(),
		);
		let on = false;
		let off = Infinity;
		robot.interrupt(
			(function* () {
				while (!there) yield;
				sim.spellAsked = { kind, at: sim.time };
				yield* robot.spellPart({ kind, dur: (kind === 'palm' ? CRUMB.hold : SPELL.hold)[1], to: null });
				for (;;) yield;
			})(),
		);
		return () => {
			if (sim.robotSpell) on = true;
			else if (on && off === Infinity) off = sim.time + 2;
			return sim.time > off;
		};
	},
});
/** Each scene named, asked for from the first second (`askedScenes`); over a few seconds after it is. */
export const sceneParts = (names: readonly string[]): Part[] =>
	names.map((name): Part => ({
		name: `scene ${name}`,
		secs: name === 'roof' ? 240 : 90,
		at: OPENING,
		start: (sim) => {
			sim.asked = askedScenes(`${name}@1`);
			let on = false;
			let off = Infinity;
			return () => {
				const now = !!sim.scene.name || sim.birdHold > sim.time || !!sim.robotSpell || sim.fox.mover.level !== 0 || !!sim.fox.mover.flight;
				if (now) on = true;
				else if (on && off === Infinity) off = sim.time + 3;
				return sim.time > off;
			};
		},
	}));
/**
 * What the robot builds (projects.ts): each project from its start to its end, every beat one after another, the fox
 * sat beside the robot's keys.
 */
export const worksParts = (): Part[] =>
	PROJECTS.map((p, n): Part => ({
		name: `works ${p.name}`,
		secs: 150,
		at: OPENING,
		start: (sim) => {
			foxHeld(sim);
			sim.robot.interrupt(worksRehearse(sim.robot, n));
			return () => sim.works.project > n;
		},
	}));
