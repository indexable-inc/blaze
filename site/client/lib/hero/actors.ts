/**
 * The ones who live in the clearing of "First fire": the little robot, the fox with the flame on its tail, two
 * sparrows. The robot and the fox are jointed toys: every part is built at the origin in its own frame (forward +x,
 * up +y, right +z) on its own bone, to the sizes in rig.ts (`RB`, `FX`), and rig.ts puts the parts in the world each
 * frame. The sparrows are built where they perch.
 */
import { BONE, C, GLASS } from './world';
import { type V3, TAU, add, chain, hex, rotX, rotY, rotZ, translate } from './math';
import { MAT, type Mesh, WHO } from './mesh';
import { ABONE, FX, RB, TAIL_LINK, TAIL_THICK } from './rig';

export const RIG = { birds: [] as { at: V3; yaw: number }[] };

export function buildActors(mb: Mesh, perches: { at: V3; yaw: number }[]) {
	mb.with({ who: WHO.robot }, () => robot(mb));
	mb.with({ who: WHO.fox }, () => fox(mb));
	perches.slice(0, 2).forEach((p, i) => bird(mb, p.at, p.yaw, i === 0 ? BONE.birdA : BONE.birdB, i === 0 ? BONE.birdAHead : BONE.birdBHead));
	RIG.birds = perches.slice(0, 2);
}

/** A lathe whose axis lies along +x (its profile's "y" runs forward). */
const alongX = (mb: Mesh, at: V3, fn: () => void) => mb.at(chain(translate(at[0], at[1], at[2]), rotZ(-Math.PI / 2)), fn);

function robot(mb: Mesh) {
	const shell = hex('#efe6d0');
	const dark = hex('#3b3531');
	const trim = hex('#d9cfb6');
	// ---- the body: a barrel with a vermilion sash, a row of rivets, a hatch on its back ----
	mb.with({ bone: ABONE.robotBody }, () => {
		mb.group(() => mb.lathe([[0.2, 0], [0.3, 0.06], [0.34, 0.28], [0.31, 0.5], [0.2, 0.6], [0.12, 0.62]], 18, { col: shell }));
		mb.lathe([[0.0, 0.004], [0.2, 0.0]], 12, { col: dark, noline: true, caps: false });
		mb.lathe([[0.343, 0.2], [0.35, 0.22], [0.348, 0.3], [0.338, 0.32]], 18, { col: C.verm });
		for (let i = 0; i < 12; i++) {
			const a = ((i + 0.5) / 12) * TAU;
			mb.at(translate(Math.cos(a) * 0.325, 0.42, Math.sin(a) * 0.325), () => mb.blob([0.016, 0.016, 0.016], () => 1, { col: hex('#b9b09a'), rings: 3, seg: 5, noline: true }));
		}
		mb.box([-0.33, 0.36, 0], [0.025, 0.2, 0.26], { col: trim });
		for (let i = 0; i < 4; i++) mb.box([-0.345, 0.42 - i * 0.04, 0], [0.004, 0.012, 0.16], { col: dark, noline: true });
		// A little dial on its chest.
		alongX(mb, [0.318, 0.42, 0], () => {
			mb.lathe([[0.062, 0], [0.062, 0.03], [0.048, 0.034]], 10, { col: C.brass, thin: true });
			mb.lathe([[0, 0.03], [0.048, 0.03]], 10, { col: hex('#ffd98a'), mat: MAT.glow, param: 12, noline: true, caps: false });
		});
		mb.lathe([[0.13, 0.62], [0.1, 0.66], [0.1, 0.7]], 12, { col: dark });
	});
	// The wind-up key in its back: it turns about its own shaft.
	mb.with({ bone: ABONE.robotKey }, () => {
		mb.rod([0.02, 0, 0], [-0.19, 0, 0], 0.018, 0.018, 6, { col: hex('#c9a13a') });
		mb.group(() => {
			for (const s of [-1, 1]) alongX(mb, [-0.215, 0, s * 0.07], () => mb.lathe([[0.0, -0.012], [0.06, -0.012], [0.06, 0.012], [0.0, 0.012]], 10, { col: hex('#d9b24a') }));
		});
	});
	// ---- arms: a ball at the shoulder, a short upper arm; a forearm with a mitten ----
	// (The upper arm, the elbow and the forearm are one drawn part over two bones: the elbow's ball goes into the
	// upper arm, and an ink line where they cross was a zigzag that changed shape at every bend.)
	for (const [upper, fore] of [[ABONE.robotArmL, ABONE.robotForeL], [ABONE.robotArmR, ABONE.robotForeR]] as const) {
		mb.with({ bone: upper }, () => mb.blob([0.085, 0.085, 0.085], () => 1, { col: dark, rings: 5, seg: 8 }));
		mb.group(() => {
			mb.with({ bone: upper }, () => mb.rod([0, -0.03, 0], [0, -RB.upper, 0], 0.062, 0.058, 8, { col: shell }));
			mb.with({ bone: fore }, () => {
				mb.blob([0.064, 0.064, 0.064], () => 1, { col: shell, rings: 4, seg: 8 });
				mb.rod([0, 0, 0], [0, -RB.fore + 0.07, 0], 0.057, 0.052, 8, { col: shell });
			});
		});
		mb.with({ bone: fore }, () => {
			mb.at(translate(0.008, -RB.fore + 0.02, 0), () => mb.blob([0.074, 0.086, 0.066], () => 1, { col: dark, rings: 5, seg: 8 }));
		});
	}
	// ---- feet: a rounded shoe on a short leg that slides up inside the barrel ----
	for (const bone of [ABONE.robotFootL, ABONE.robotFootR]) {
		mb.with({ bone }, () => {
			mb.at(translate(0.025, 0, 0), () => mb.blob([0.15, 0.075, 0.105], () => 1, { col: dark, sit: true, rings: 5, seg: 9 }));
			mb.rod([0, 0.06, 0], [0, 0.4, 0], 0.055, 0.055, 7, { col: hex('#57504a'), noline: true });
		});
	}
	// ---- the head: a wide soft dome, a dark glass band across its face ----
	mb.with({ bone: ABONE.robotHead }, () => {
		// Built looking down -z, as it was first drawn, then turned to look along +x.
		mb.at(chain(translate(0, 0.22, 0), rotY(-Math.PI / 2)), () => {
			mb.blob([0.36, 0.3, 0.33], (d) => 1 - 0.06 * Math.max(0, -d[1]), { col: shell, rings: 12, seg: 20 });
			mb.at(rotY(0.96 * Math.PI), () => mb.lathe([[0.345, -0.1], [0.366, -0.04], [0.366, 0.07], [0.345, 0.13]], 16, { col: dark, mat: MAT.glass, param: GLASS.visor, arc: Math.PI * 0.92, squash: 0.925 }));
			for (const s of [-1, 1]) mb.at(chain(translate(s * 0.35, 0, 0), rotZ(-s * Math.PI / 2)), () => mb.lathe([[0.09, 0], [0.09, 0.05], [0.05, 0.08], [0.0, 0.08]], 10, { col: C.verm }));
			mb.lathe([[0.352, 0.14], [0.356, 0.15], [0.35, 0.16]], 20, { col: hex('#cfc5ac'), noline: true, squash: 0.92 });
		});
	});
	// The eyes: two warm lamps behind the glass. On their own bone, so a blink can shut them.
	mb.with({ bone: ABONE.robotEyes }, () => {
		for (const s of [-1, 1]) {
			// Each sits on the dome's curve, a little to its side of the middle; taller than wide.
			mb.at(chain(translate(-RB.eyes[0], 0, 0), rotY(-s * 0.34), translate(RB.eyes[0], 0, 0)), () =>
				alongX(mb, [0, 0, 0], () => mb.at(rotY(Math.PI / 2), () => mb.lathe([[0.0, 0], [0.05, 0], [0.05, 0.012], [0.0, 0.012]], 12, { col: hex('#ffd98a'), mat: MAT.glow, param: 12, squash: 1.25, noline: true }))),
			);
		}
	});
	// The aerial: a springy wire with a red ball.
	mb.with({ bone: ABONE.robotAerial }, () => {
		mb.rod([0, -0.03, 0], [0, RB.aerialLen, 0], 0.012, 0.01, 5, { col: dark });
		mb.at(translate(0, RB.aerialLen + 0.02, 0), () => mb.blob([0.045, 0.045, 0.045], () => 1, { col: C.verm, rings: 5, seg: 8 }));
	});
}

function fox(mb: Mesh) {
	const fur = hex('#e08a3c');
	const under = hex('#c9742f');
	const sock = hex('#4a3a30');
	// ---- the trunk: chest, belly and hips, three soft lumps that overlap; drawn as one ----
	mb.group(() => {
		// (The belly is as deep as the two ends where it meets them and runs well into both: one body, not three.)
		mb.with({ bone: ABONE.foxChest }, () => mb.blob([0.14, 0.124, 0.104], (d) => 1 + 0.05 * d[0], { col: fur, rings: 8, seg: 12 }));
		mb.with({ bone: ABONE.foxBelly }, () => mb.blob([0.235, 0.121, 0.102], (d) => 1 - 0.06 * Math.max(0, -d[1]), { col: fur, rings: 8, seg: 12 }));
		mb.with({ bone: ABONE.foxHips }, () => mb.blob([0.13, 0.116, 0.102], (d) => 1 - 0.04 * d[0], { col: fur, rings: 8, seg: 12 }));
		// The neck: thick fur from the chest to the skull.
		mb.with({ bone: ABONE.foxNeck }, () => mb.rod([-0.05, -0.012, 0], [FX.neck + 0.03, 0, 0], 0.088, 0.068, 10, { col: fur }));
		// Shoulders and thighs: the upper legs, lost in the trunk's fur at their tops.
		for (const bone of [ABONE.foxLFu, ABONE.foxRFu]) mb.with({ bone }, () => mb.rod([0, 0.02, 0], [0, -FX.front[0] - 0.012, 0], 0.046, 0.034, 7, { col: fur }));
		for (const bone of [ABONE.foxLHu, ABONE.foxRHu])
			mb.with({ bone }, () => {
				mb.at(translate(0.005, -0.02, 0), () => mb.blob([0.075, 0.085, 0.05], () => 1, { col: fur, rings: 5, seg: 8 }));
				mb.rod([0, -0.02, 0], [0, -FX.hind[0] - 0.012, 0], 0.052, 0.036, 7, { col: fur });
			});
	});
	// The bib: cream down the front of the chest.
	mb.with({ bone: ABONE.foxChest }, () => mb.at(translate(0.07, -0.035, 0), () => mb.blob([0.07, 0.085, 0.076], () => 1, { col: C.cream, rings: 5, seg: 9, noline: true })));
	// A red neckerchief, knotted in front.
	mb.with({ bone: ABONE.foxNeck }, () => {
		alongX(mb, [0.0, 0, 0], () => mb.lathe([[0.098, -0.03], [0.1, 0.005], [0.086, 0.04]], 12, { col: C.verm, squash: 0.95 }));
		mb.at(chain(translate(0.035, -0.105, 0), rotZ(0.5)), () => mb.lathe([[0.0, -0.07], [0.04, 0], [0.02, 0.02]], 5, { col: C.red, squash: 0.5, thin: true }));
	});
	// ---- lower legs in dark socks, each with its paw ----
	for (const [bone, len] of [[ABONE.foxLFl, FX.front[1]], [ABONE.foxRFl, FX.front[1]], [ABONE.foxLHl, FX.hind[1]], [ABONE.foxRHl, FX.hind[1]]] as const) {
		mb.with({ bone }, () => {
			mb.group(() => {
				mb.blob([0.036, 0.036, 0.036], () => 1, { col: fur, rings: 4, seg: 7 });
				mb.rod([0, 0, 0], [0, -len * 0.45, 0], 0.035, 0.03, 7, { col: fur });
			});
			mb.group(() => {
				mb.rod([0, -len * 0.4, 0], [0, -len, 0], 0.031, 0.027, 7, { col: sock });
				mb.at(translate(0.018, -len - 0.004, 0), () => mb.blob([0.048, 0.03, 0.036], () => 1, { col: sock, rings: 4, seg: 8 }));
			});
		});
	}
	// ---- the head ----
	mb.with({ bone: ABONE.foxHead }, () => {
		mb.group(() => {
			// A wide skull with cheek ruffs; a short cream muzzle.
			mb.blob([0.118, 0.102, 0.118], (d) => 1 + 0.28 * Math.max(0, Math.abs(d[2]) - 0.45) * (d[1] < 0.25 ? 1 : 0) - 0.05 * Math.max(0, d[0]), { col: fur, rings: 9, seg: 14 });
			alongX(mb, [0.07, -0.02, 0], () => mb.at(rotX(0.0), () => mb.lathe([[0.072, 0], [0.06, 0.07], [0.036, 0.15], [0.0, 0.175]], 10, { col: C.cream, squash: 0.9 })));
		});
		// Cream cheeks under the eyes.
		for (const s of [-1, 1]) mb.at(translate(0.045, -0.04, s * 0.075), () => mb.blob([0.06, 0.045, 0.055], () => 1, { col: C.cream, rings: 4, seg: 7, noline: true }));
		mb.at(translate(0.25, -0.02, 0), () => mb.blob([0.026, 0.023, 0.028], () => 1, { col: C.sumi, rings: 4, seg: 6 }));
		// What shows when the mouth opens.
		mb.box([0.12, -0.078, 0], [0.12, 0.016, 0.06], { col: hex('#7a2a2a'), noline: true });
	});
	mb.with({ bone: ABONE.foxJaw }, () => {
		alongX(mb, [0.0, -0.012, 0], () => mb.lathe([[0.058, 0], [0.046, 0.08], [0.024, 0.15], [0.0, 0.165]], 8, { col: C.cream, squash: 0.95, thin: true }));
	});
	// The eyes: a warm dark brown (black ones read as holes), amber along the lower lid, and one speck of pale glass in
	// the upper corner on the muzzle's side, which the light on the face makes a catchlight: bright in sun or firelight,
	// a dull speck in the dark. On their own bone, so a blink (or a lid half down) shuts all of it. In each eye's frame
	// x is out of the head, and the muzzle's side is -s along z. (The speck cannot yet move to the key light's side: that
	// wants a bone of its own, and the engine's 48 are all taken.)
	mb.with({ bone: ABONE.foxEyes }, () => {
		for (const s of [-1, 1])
			mb.at(chain(translate(0.008, 0, s * 0.083), rotY(-s * 0.72)), () => {
				mb.box([0, 0, 0], [0.016, 0.036, 0.046], { col: hex('#2b1810'), noline: true });
				mb.box([0.0005, -0.0115, 0], [0.016, 0.013, 0.04], { col: hex('#8a4a1a'), noline: true });
				mb.at(chain(translate(0.0085, 0.007, -s * 0.01), rotZ(0.35)), () => mb.box([0, 0, 0], [0.003, 0.01, 0.01], { col: hex('#f4e2bc'), noline: true }));
			});
	});
	for (const [bone, s] of [[ABONE.foxEarL, -1], [ABONE.foxEarR, 1]] as const) {
		mb.with({ bone }, () => {
			mb.at(chain(rotX(s * 0.24), rotY(Math.PI / 2)), () => {
				mb.lathe([[0.062, -0.02], [0.05, 0.07], [0.0, 0.185]], 8, { col: fur, squash: 0.5 });
				mb.at(translate(0, 0.012, 0.016), () => mb.lathe([[0.042, 0], [0.034, 0.06], [0.0, 0.14]], 6, { col: C.cream, squash: 0.4, noline: true }));
				mb.at(translate(0, 0.14, 0), () => mb.lathe([[0.017, 0], [0.0, 0.05]], 6, { col: C.sumi, squash: 0.55, noline: true }));
			});
		});
	}
	// ---- the tail: thick and brushy, in three lengths; the last is cream, and ends in fire ----
	// (And a short link round each joint, rig.ts `TAIL_LINK`: the bend is shared out, so the tail curves.)
	const seg = (len: number, r: (t: number) => number, col: V3) => mb.tube(Array.from({ length: 6 }, (_, i): V3 => [0.03 - (len + 0.03) * (i / 5), 0, 0]), r, 10, { col, caps: true });
	const k = TAIL_LINK;
	mb.group(() => {
		mb.with({ bone: ABONE.foxTail1 }, () => seg(FX.tail[0] - k + 0.02, TAIL_THICK.one, fur));
		mb.with({ bone: ABONE.foxTailA }, () => seg(2 * k + 0.02, TAIL_THICK.linkA, fur));
		mb.with({ bone: ABONE.foxTail2 }, () => seg(FX.tail[1] - 2 * k + 0.02, TAIL_THICK.two, under));
		mb.with({ bone: ABONE.foxTailB }, () => seg(2 * k + 0.02, TAIL_THICK.linkB, under));
	});
	mb.with({ bone: ABONE.foxTail3 }, () => seg(FX.tail[2] - k, TAIL_THICK.three, C.cream));
}

function bird(mb: Mesh, at: V3, yaw: number, body: number, head: number) {
	const brown = hex('#8a6a4c');
	mb.at(chain(translate(at[0], at[1], at[2]), rotY(yaw)), () => {
		mb.with({ bone: body }, () => {
			mb.group(() => {
				mb.at(translate(0, 0.085, 0), () => mb.blob([0.1, 0.085, 0.08], (d) => 1 + 0.1 * d[0], { col: brown, rings: 6, seg: 9 }));
				mb.at(chain(translate(-0.1, 0.1, 0), rotZ(0.5)), () => mb.box([-0.06, 0, 0], [0.14, 0.012, 0.06], { col: hex('#5b463a') }));
			});
			mb.at(translate(0.01, 0.07, 0), () => mb.blob([0.07, 0.05, 0.085], () => 1, { col: C.cream, rings: 4, seg: 7, noline: true }));
		});
		mb.with({ bone: head }, () => {
			mb.at(translate(0.07, 0.19, 0), () => {
				mb.group(() => {
					mb.blob([0.065, 0.06, 0.06], () => 1, { col: hex('#7a5a3e'), rings: 5, seg: 8 });
					mb.at(chain(translate(0.05, -0.005, 0), rotZ(-Math.PI / 2)), () => mb.lathe([[0.02, 0], [0.0, 0.05]], 5, { col: C.sumi }));
				});
				for (const s of [-1, 1]) mb.at(translate(0.035, 0.012, s * 0.045), () => mb.blob([0.012, 0.012, 0.012], () => 1, { col: C.sumi, rings: 3, seg: 5, noline: true }));
			});
		});
	});
}
export const BIRD_PIVOT = (at: V3): V3 => add(at, [0, 0.19, 0]);
