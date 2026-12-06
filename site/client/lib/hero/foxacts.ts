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
