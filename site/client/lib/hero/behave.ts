/**
 * Behaviour barrel for "First fire" — pure re-export of the 7 acyclic simulation domain modules:
 * - `sim-types.ts` (constants, types, `SPOTS`, `OPENING`, `THORN_*`, `KETTLE_*`, pure helpers)
 * - `locomotion.ts` (`Footing`, `Mover`, `Flight`, `arcY`, `Walker`)
 * - `robot-scenes.ts` / `robot.ts` (`ROBOT_ACTS`, `SPELL`, `CRUMB`, `Robot`)
 * - `fox-scenes.ts` / `fox.ts` (`HEAD_FIT_NOSE`, `headMesh`, `tailHull`, `Fox`)
 * - `sim.ts` (`Sim`, `rehearsal`, `askedScenes`)
 */
export {
	BURNS,
	DT,
	GATHER_AT,
	HAND_ON,
	KETTLE_GRIP,
	KETTLE_MOUTH,
	OPENING,
	S,
	SPOTS,
	STORY_AT,
	TERMINAL_FRONT,
	THORN_HANDS,
	THORN_PAD,
	armGivesTo,
	eyeSideRight,
	groundAt,
	hidesFire,
	igniter,
	showTwist,
	type AskedName,
	type Beat,
	type BirdStir,
	type FoxAct,
	type Igniter,
	type Rehearsed,
	type SceneName,
	type SimEvent,
	type SimInput,
	type Spot,
	type Starts,
} from './sim-types';
export { Mover, arcY, type Flight, type MoverCfg } from './locomotion';
export { CRUMB, ROBOT_ACTS, Robot, SPELL, seenTurned, type PalmNo, type PalmPlan, type RobotSpell, type TrustNo } from './robot';
export { Fox, HEAD_FIT_NOSE } from './fox';
export { Sim, askedScenes, rehearsal } from './sim';
