// When a ship must run `hero-trample-check --quick --controls` (every planted bug over the quick runs, failing if any
// passes): when the range it ships touches what decides whether the runs still reach what each planted bug breaks.
// The controls go blind when the story moves, not when the trample code does (f8b684513b, the terminal's solid as two
// boxes, walked the robot off the shut flower openside needed). scripts/site-ship.ts asks `controlsTouched` of its
// range and says in its log whether they ran or why not. One list, here, next to the check.
const HERO = 'client/lib/hero/';

/** Paths under site/ that move the trample runs or the code they measure (a path ending in / is a folder). */
export const TRAMPLE_CONTROL_INPUTS = [
	// The story and the simulation behind it: who walks where, when, posed how.
	...['story', 'behave', 'foxacts', 'gait', 'rig', 'nav', 'space', 'actors', 'motion', 'birds', 'squirrel', 'projects', 'sky', 'state'].map((f) => `${HERO}${f}.ts`),
	// The routes, and the solids they walk round (and the bodies' capsules the grass meets).
	`${HERO}routes.ts`,
	`${HERO}world.ts`,
	`${HERO}body.ts`,
	`${HERO}hull.ts`,
	// The trample code and what it bends: the plants, where they grow, the vertex stage, the probe and the check.
	...['trample', 'trample.wgsl', 'trampleprobe', 'plants', 'frond', 'scene', 'shaders.wgsl', 'engine'].map((f) => `${HERO}${f}.ts`),
	'scripts/hero-trample-check.ts',
	'scripts/trample-controls.ts',
];

/** Of `paths` (relative to site/), those that are trample control inputs. */
export function controlsTouched(paths: readonly string[]): string[] {
	return paths.filter((p) => TRAMPLE_CONTROL_INPUTS.some((q) => (q.endsWith('/') ? p.startsWith(q) : p === q)));
}
