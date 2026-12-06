/**
 * The fox's acts on their own clocks, seconds from an act's start: the one home for the times that both its pose
 * (behave.ts `Fox.makePose`) and its voice (sound.ts) keep to, so a yawn's squeak ends as the jaw shuts and each burst
 * of sniffs comes as the nose dips.
 */

/** A yawn: the jaw drops from `open` (wide `ease` later) and shuts by `shut` (closing from `shut - ease`); a lick of the lips at `lick`. */
export const YAWN = { open: 0.15, shut: 1.45, ease: 0.4, lick: 1.65 } as const;
/** A sniff: the head goes down over `ease`; the nose bobs at `bob` radians a second, a burst of sniffs at each dip. */
export const SNIFF = { ease: 0.35, bob: 17 } as const;
/** A shake: the body swings at `swing` radians a second, strongest midway (`sin(π u) ** 0.6` of the act). */
export const SHAKE = { swing: 38 } as const;
/** A shiver: a tremble at `swing` radians a second, in and out over `ease`. */
export const SHIVER = { swing: 62, ease: 0.25 } as const;
/** The bow and bounce after a press: it bounces at `bounce` radians a second (`|sin|`: twice a period), in over `ease`. */
export const HAPPY = { bounce: 7, ease: 0.25 } as const;
/**
 * Out exploring (behave.ts `Fox.explore`). A paw held up mid-step, ears forward, listening: up over `ease`, held, down
 * over `ease` at the act's end.
 */
export const PAWLIFT = { ease: 0.18, lift: 0.07 } as const;
/** A dig at a find: the fore paws scrape in turn at `stroke` radians a second (one scrape a half period), the head low. */
export const DIG = { ease: 0.3, stroke: 15 } as const;
/** A sneeze after a nose full of earth: the head drawn back up to `at`, snapped down at `at` (the sneeze itself). */
export const SNEEZE = { at: 0.32, snap: 0.09 } as const;
/** A pounce's leap (the `leap` act): the spring off the hind legs at the act's start, the landing `air` seconds on. */
export const POUNCE = { air: 0.4 } as const;
/**
 * A jump up or down the machine (behave.ts `Fox.jump`, world.ts `HOPS`): the crouch before it `crouch` long; in the air
 * the fore paws drawn up `foreTuck` and the hind `hindTuck` (metres), the body tipped up the arc (nose up going up,
 * down coming down) by no more than `pitch` metres each way at the fore and hind paws; down on the fore paws (the
 * `land` act, `land` long), the hind coming down `tuck` after. It crouches facing its way within `twist` radians (or
 * goes back to its mark and round again first).
 */
export const JUMP = { crouch: 0.45, land: 0.5, tuck: 0.16, foreTuck: 0.12, hindTuck: 0.15, pitch: 0.09, twist: 0.12 } as const;

// ---- the scenes' acts (behave.ts `SceneName`), and when each of their moments is told (`SimEvent` kind `scene`) ----
/** Asking to be petted, sat close and looking up: the tail sweeps the ground at `sweep` radians a second; a whine (`fox_beg`) at `whine`, `whineDur` long. */
export const BEG = { dur: 2.6, whine: 0.3, whineDur: 2, sweep: 2.6 } as const;
/** Two nudges at the robot's leg, the nose in at each of `at` (`fox_nudge`, the second `second` as strong). */
export const NUDGE = { dur: 1.5, at: [0.42, 1.0], second: 0.6 } as const;
/** A sigh: breath in to its fullest at `inhale`, out at `exhale` (the chest's heave); `fox_sigh` told at `told`, `long` seconds. */
export const SIGH = { dur: 1.8, inhale: 0.55, exhale: 1.3, told: 0.35, long: 1.2 } as const;
/** Into the hand on its head: `after` the robot begins its strokes; eyes shut, ears back (`fox_lean`, `long` seconds); then `content`. */
export const LEAN = { after: 0.95, long: 3.6, content: 1.6 } as const;
/** Low and curled: `fox_sad` told `long`; a sigh every `every` to `every + more` seconds. */
export const SAD = { long: 3, every: 2.6, more: 1.6 } as const;
/** Up into the robot's side, `after` its hand settles on its back (`fox_press`, `long` seconds). */
export const PRESS = { after: 1.4, long: 3.5 } as const;
/** The greeting's whole back end going, `hz` swings a second (`fox_wiggle`, `long` seconds). */
export const WIGGLE = { hz: 3.2, long: 2.5 } as const;
/** Curling up against the robot's feet to sleep (`fox_snuggle`, `long` seconds). */
export const SNUGGLE = { long: 2 } as const;
/**
 * The tail fire: the tail swept along the ground behind it for `sweep` seconds, and it catches (`tail_ignite`); it
 * grows (`fire_grow`, `grow` later, `growDur` long); `jump` after that the fox starts back (`fox_startle`);
 * `sorry` after it is out, sheepish (`fox_sheepish`, `sheepish` seconds).
 */
export const TAIL_FIRE = { sweep: 3.4, grow: 0.9, growDur: 3.5, jump: 0.5, sorry: 0.8, sheepish: 3 } as const;
/**
 * The thorn (behave.ts scene `thorn`), its acts and moments, the robot's part too (the fox flinches to its tug):
 *   yelp    trotting through the long grass it steps on one: a soft yelp at `at` (`thorn_yelp`, `long`), a hop
 *           (highest at `hop`), and the paw held up and shaken from `shake` (`paw_shake`, `shakeDur`, at `shakeHz`
 *           radians a second)
 *   limp    three legs at `speed`: the sore paw `lift` up and tucked; the head nods `dip` as the sound fore paw lands,
 *           the chest leant `lean` over it; the stride's feet down `duty` of it
 *   lick    sat, the paw up to the muzzle, licked at the pad from `at` (`paw_lick`, `long`, a lick each `hz` radians)
 *   ask     sat holding the paw out to the robot, ears back, looking up: a whimper at `whimper` (`fox_whimper`, `long`)
 *   take    the robot's hand under the paw (`paw_take` at `at`)
 *   pull    the other hand's tips to the pad; the tug at `tug` (`thorn_pull`); the flick at `flick`, the thorn's flight
 *           `fly` long (`thorn_tink` where it lands); the fox flinches at the tug and has relaxed `relax` after it
 *   wrap    the strip wound on from `at` (`bandage_wrap`, `long`)
 *   test    stood, the paw set down by itself at `at` (`paw_test`); a tentative step after
 *   thanks  the robot's hand licked twice (`hand_lick` at each of `at`)
 *   wear    the bandage worn for `wear` seconds and up to `more` more; then pulled off (`off`): the teeth on it at
 *           `bite`, pulled at `pull` (`bandage_pull`), dropped at `drop`; on the ground till the next dawn
 */
export const THORN = {
	yelp: { dur: 1.4, at: 0.04, long: 0.35, hop: 0.16, shake: 0.45, shakeDur: 0.6, shakeHz: 30 },
	limp: { speed: 0.5, lift: 0.075, dip: 0.07, lean: 0.11, duty: 0.8 },
	lick: { dur: 1.7, at: 0.35, long: 1.1, hz: 11 },
	ask: { whimper: 0.45, long: 1.1 },
	take: { dur: 1.3, at: 0.85 },
	pull: { dur: 2.8, tug: 1.15, show: 1.7, flick: 2.0, fly: 0.45, arc: 0.22, relax: 1.0 },
	wrap: { dur: 2.5, at: 0.3, long: 1.9 },
	test: { dur: 1.3, at: 0.4 },
	thanks: { dur: 1.5, at: [0.45, 0.9] },
	wear: 24,
	more: 20,
	off: { dur: 2.9, bite: 0.8, pull: 1.35, drop: 2.15 },
} as const;

// ---- a bird out of reach (behave.ts `Fox.birdPart`): its acts and its moments (`FoxAct`) ----
/** At the sight of a bird perched up high: stock still, ears up, the tail high and going at `wagHz` radians a second (`excited`, `dur` long). */
export const EXCITED = { dur: 1.3, wagHz: 9 } as const;
/** Closer under it, low and slow, `speed` metres a second, never taking its eyes off it. */
export const BIRD_CREEP = { speed: 0.32 } as const;
/**
 * Springs up at it on its hind legs (the `rearUp` act, `dur` long), once at each of `springs`: the weight goes back
 * onto the haunches for `load` before it, then a quick lunge up (`lunge` long: `rear` told, lasting till it lands, and
 * `hop`, `hopAir` long, the hind paws off the ground) with the fore legs reaching up and out at it, swiping the air at
 * `batHz` radians a second; a pause at the top (`top`), and back down onto its fore paws (`drop` long). The bird moves
 * off at `stir`, at the second spring's top (a hop along its perch, or up to a higher place: `SimEvent` kind `bird`).
 */
export const REAR = { dur: 3.5, springs: [0.45, 2.0], load: 0.4, lunge: 0.26, top: 0.5, drop: 0.22, hopAir: 0.3, batHz: 9, stir: 2.3 } as const;
/** Back on all fours, one more hopeful look up at it, the head cocked this way and that. */
export const HOPEFUL = { dur: 1.7 } as const;

// ---- a bird on the ground (behave.ts `Fox.stalkPart`): its acts and its moments (`FoxAct`) ----
/**
 * The stalk of a bird on the ground (birds.ts `groundBirds`): begun `far` metres off at most, `room` seconds before
 * the story, `gap` seconds after the last, `odds` a chance each time `Sim.direct` asks. Down low on bent legs, chest
 * and hips a quarter lower than stood (`Fox.lowFrom` on), the head level and thrust at it, the tail low and straight
 * but for its tip twitching (`stalk`), it creeps at `creep` m/s, each paw lifted slow and long (half the cycle in
 * the air, `duty`, where a walk's is a third), while the
 * bird's head is down (`headUp` under `freezeAt`), it is behind the bird (more than `view` radians off the way it
 * faces), the bird runs (over `runs` m/s) or it is further off than `wary` times the bird's flight distance with its head
 * up, and freezes mid-step, a fore paw held up (`freeze`), while it stands looking its way.
 * At `margin` metres outside the bird's flight distance as it is (birds.ts `birdFid`, nearer with its head down) it stops: the chest lower
 * still, the haunches up and wiggling for `shimmy` seconds (a range; `shimmyIn` begun close by), then the dash, bounds of `bound` metres `boundAir` seconds in the air
 * each (`dash`, told at each), to where the bird was. The bird goes as the dash begins (it is the Sim's to flush it:
 * `Sim.stepBirds`); within `snapReach` of the fox's head, still low, it snaps and swipes up at it (`snap`, `snap` s);
 * then it skids (`skid` s), stands looking up after it, and huffs (`huff` s) or sits and stares while the bird scolds.
 * A bird that looks up while it is inside its alert flight distance goes early; one that leaves on its own business
 * leaves it stood looking.
 */
export const STALK = {
	far: 6.5,
	room: 16,
	gap: 90,
	odds: 0.6,
	creep: 0.45,
	duty: 0.5,
	freezeAt: 0.7,
	view: 1.9,
	wary: 1.4,
	runs: 0.3,
	margin: 0.15,
	low: 0.55,
	inOdds: 0.4,
	shimmy: [0.7, 1.3],
	shimmyIn: [0.3, 0.55],
	bound: 0.6,
	bend: 0.6,
	boundAir: 0.17,
	burst: 4.2,
	snapReach: 1.1,
	snap: 0.5,
	skid: 0.5,
	huff: 0.8,
} as const;

// ---- a night visitor (behave.ts `SceneName` 'visitor', `Sim.visitor`): a coyote's eyes at the meadow's edge ----
/**
 * Hackles up at something in the dark: stood stiff and still, square to it, ears forward, the fur along its back and
 * tail raised (rig.ts `FoxPose.hackles`), the tail held low and bristling; up over `rise`, down over `fall` once it is
 * gone. (`hackles`, a `FoxAct` with no voice: the timeline's and the check's.)
 */
export const HACKLES = { rise: 0.35, fall: 1.1, fluff: 1.45 } as const;
/**
 * A growl: low and throaty, through the teeth, the lips a little drawn and the head lowered, `dur` long (sound.ts
 * `growlOf` is made to it, swelling in and dying away over `ease`).
 */
export const GROWL = { dur: 1.15, ease: 0.2 } as const;
/**
 * The alarm bark: one sharp bark at it, the head thrust forward and the mouth open at `at` for `open` (sound.ts
 * `barkOf` starts there, its length scaled with `open`), a jolt of the body with it; `dur` the whole act.
 */
export const BARK = { dur: 0.7, at: 0.08, open: 0.16 } as const;
/**
 * The visitor's beats, seconds from the eyes' first glint (`Sim.visitor`): they come up dim over `rise` (the fire's
 * light alone on them); the fox sees them at `notice`; growls `growl` after that; the eyes come `closer` metres nearer
 * from `approach`, over `approachDur`, the head dipped once on the way; the fox barks when they are `barkAt` of the way;
 * the robot's lamp on them brings them up to full over `lampUp`; `stare` seconds of that and the coyote blinks and turns
 * away (`turnAway` long), and they are gone; gone by `most` whatever happens. A blink of its own every `blinkEvery` to
 * `blinkEvery + blinkMore` seconds.
 */
export const VISITOR = { rise: 1.6, notice: 1.3, growl: 1.1, approach: 4.6, approachDur: 2.4, closer: 0.8, barkAt: 0.6, lampUp: 1.2, stare: 1.3, turnAway: 0.6, blinkEvery: 2.2, blinkMore: 2.6, most: 18 } as const;
/**
 * The chase of the squirrel down on the ground (behave.ts `Fox.chasePart`): rare, `odds` at each half-second ask once
 * `gap` seconds have gone by since the last, with the squirrel no further off than `far` and no nearer than `near`
 * (nearer, it has seen the fox first: squirrel.ts `SQ_FLEE`). Frozen at the sight (the `spot` act, `spot` long), then after it at
 * `speed` (m/s), aimed again every `aim` seconds at where it is or where it left the ground, for `most` seconds at
 * most; it stops `under` short of that, and never nearer the squirrel itself than `keep`. Then the hopeful look up
 * (`HOPEFUL`), and sat watching it `watch` seconds (`sit` of the time) or off about its business. It never catches it:
 * the squirrel is away at three halves of its speed (squirrel.ts `SPEED.bolt`) and up out of reach.
 */
export const CHASE = { gap: 150, odds: 0.03, far: 6, near: 2.8, spot: 1.1, speed: 1.8, aim: 0.5, most: 7, under: 0.55, keep: 0.7, sit: 0.6, watch: [4, 7] } as const;
