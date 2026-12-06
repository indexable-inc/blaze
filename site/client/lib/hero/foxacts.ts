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
