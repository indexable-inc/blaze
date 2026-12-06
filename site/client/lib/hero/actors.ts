/**
 * The ones who live in the clearing of "First fire": the little robot, the fox with the flame on its tail, two
 * sparrows. Each part of the robot and fox is built at the origin in its own frame (forward +x,
 * up +y, right +z) on its own bone, to the sizes in rig.ts (`RB`, `FX`), and rig.ts puts the parts in the world each
 * frame. The sparrows are built where they perch.
 */
import { BONE, C, GLASS } from './world';
import { type V3, TAU, add, chain, cross, hex, mulS, norm, rotX, rotY, rotZ, sub, translate } from './math';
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
	const fur = hex('#e88737');
	const saddle = hex('#bf672f');
	const guard = hex('#efa04e');
	const cream = C.cream;
	const buff = hex('#e6c79c');
	const sock = hex('#45352e');

	// Cross sections from rump to nose. Markings share the coat surface and its lighting.
	// Bend a side marking up or down by shifting the samples around that ellipse.
	type Ring = [x: number, y: number, height: number, width: number, sweep?: number];
	const coat = (rings: Ring[], marking: (up: number, band: number) => V3) => {
		const sides = 10;
		const point = ([x, y, h, w, sweep = 0]: Ring, side: number): V3 => {
			const a = TAU * (side % sides) / sides;
			const angle = a + sweep * Math.sin(a);
			return [x, y + h * Math.cos(angle), w * Math.sin(angle)];
		};
		const loops = rings.map(ring => Array.from({ length: sides }, (_, side) => point(ring, side)));
		for (let side = 0; side < sides; side++) {
			const ps: V3[] = [], ns: V3[] = [];
			for (const [i, loop] of loops.entries()) {
				const lo = loops[Math.max(0, i - 1)], hi = loops[Math.min(rings.length - 1, i + 1)];
				for (const edge of [side, (side + 1) % sides]) {
					ps.push(loop[edge]);
					const around = sub(loop[(edge + 1) % sides], loop[(edge + sides - 1) % sides]);
					ns.push(norm(cross(around, sub(hi[edge], lo[edge]))));
				}
			}
			const up = Math.cos(TAU * (side + 0.5) / sides);
			// Share vertices down a stripe up to the edge of a new colour.
			for (let first = 0; first < rings.length - 1;) {
				const col = marking(up, first), tris: number[] = [];
				let end = first;
				do {
					const i = 2 * (end - first);
					tris.push(i, i + 1, i + 3, i, i + 3, i + 2);
					end++;
				} while (end < rings.length - 1 && marking(up, end) === col);
				mb.with({ col }, () => mb.smooth(ps.slice(2 * first, 2 * end + 2), ns.slice(2 * first, 2 * end + 2), tris));
				first = end;
			}
		}
		// Cap the overlapping ends too: a tight bend can expose the end of a tail link.
		for (const end of [0, rings.length - 1]) {
			const [x, y] = rings[end], loop = loops[end];
			for (let side = 0; side < sides; side++) {
				const a = loop[side], b = loop[(side + 1) % sides];
				mb.with({ col: marking(Math.cos(TAU * (side + 0.5) / sides), end === 0 ? 0 : end - 1) }, () =>
					mb.tri([x, y, 0], end === 0 ? b : a, end === 0 ? a : b));
			}
		}
	};
	// A lock of guard hairs folded along a ridge. Its wide root sits under the coat;
	// only the two sloping faces and the swept point break the silhouette.
	const lock = (root: V3, tip: V3, width: V3, depth: number, col: V3) => {
		const ridge = mulS(norm(cross(sub(tip, root), width)), depth);
		const rim = [add(root, width), add(root, ridge), sub(root, width), sub(root, ridge)];
		mb.with({ col }, () => {
			for (let i = 0; i < 4; i++) mb.tri(rim[i], rim[(i + 1) % 4], tip);
			mb.quad(rim[3], rim[2], rim[1], rim[0]);
		});
	};
	const coatColour = (up: number) => up < -0.3 ? buff : up > 0.8 ? saddle : fur;
	mb.group(() => {
		mb.with({ bone: ABONE.foxHips }, () =>
			coat([[-0.135, 0.02, 0.041, 0.038], [-0.08, 0.007, 0.099, 0.092], [0, 0.004, 0.12, 0.109], [0.1, 0.013, 0.091, 0.086]], coatColour));
		mb.with({ bone: ABONE.foxBelly }, () => {
			coat([[-0.21, 0.012, 0.09, 0.084], [-0.11, 0.013, 0.111, 0.1], [0, 0.016, 0.102, 0.092], [0.12, 0.002, 0.118, 0.099], [0.2, 0, 0.095, 0.084]], coatColour);
			for (const s of [-1, 1]) {
				lock([0.06, -0.069, s * 0.06], [-0.026, -0.124, s * 0.073], [0.04, -0.005, -s * 0.017], 0.025, buff);
				lock([-0.023, -0.064, s * 0.067], [-0.115, -0.10, s * 0.078], [0.038, -0.012, -s * 0.016], 0.022, buff);
			}
		});
		mb.with({ bone: ABONE.foxChest }, () => {
			coat([[-0.12, 0, 0.10, 0.083], [-0.038, 0, 0.129, 0.102], [0.045, -0.003, 0.14, 0.104, 0.29], [0.105, 0.008, 0.128, 0.094, -0.32], [0.147, 0.035, 0.077, 0.063, -0.65]],
				(up, band) => band >= 2 && up < 0.3 ? cream : coatColour(up));
			for (const s of [-1, 1])
				lock([0.097, -0.012, s * 0.075], [0.064, -0.123, s * 0.091], [0.04, 0.006, -s * 0.012], 0.025, cream);
			lock([0.109, -0.047, 0], [0.105, -0.179, 0], [0, 0, 0.083], 0.041, cream);
			for (const s of [-1, 1])
				lock([0.044, 0.094, s * 0.047], [-0.078, 0.111, s * 0.072], [0.009, -0.022, s * 0.028], 0.014, saddle);
		});
		mb.with({ bone: ABONE.foxNeck }, () => {
			coat([[-0.043, 0, 0.078, 0.078], [0.049, 0, 0.092, 0.094], [FX.neck + 0.035, 0, 0.071, 0.074]], up => up < -0.3 ? cream : fur);
			for (const s of [-1, 1])
				lock([0.079, 0.059, s * 0.048], [-0.026, 0.107, s * 0.063], [0, -0.021, s * 0.031], 0.029, guard);
		});
		// Shoulders and thighs: the upper legs, lost in the trunk's fur at their tops.
		for (const bone of [ABONE.foxLFu, ABONE.foxRFu]) mb.with({ bone }, () => {
			mb.rod([0, 0.02, 0], [0, -FX.front[0] - 0.01, 0], 0.043, 0.03, 7, { col: fur });
			lock([-0.018, -0.074, 0], [-0.058, -FX.front[0] - 0.02, 0], [0, 0, 0.031], 0.026, guard);
		});
		for (const bone of [ABONE.foxLHu, ABONE.foxRHu])
			mb.with({ bone }, () => {
				mb.at(translate(0.005, -0.02, 0), () => mb.blob([0.075, 0.085, 0.05], () => 1, { col: fur, rings: 5, seg: 8 }));
				mb.rod([0, -0.02, 0], [0, -FX.hind[0] - 0.012, 0], 0.052, 0.036, 7, { col: fur });
			});
	});
	// A red neckerchief, knotted in front.
	mb.with({ bone: ABONE.foxNeck }, () => {
		alongX(mb, [0.0, 0, 0], () => mb.lathe([[0.098, -0.03], [0.1, 0.005], [0.086, 0.04]], 12, { col: C.verm, squash: 0.95 }));
		mb.at(chain(translate(0.035, -0.105, 0), rotZ(0.5)), () => mb.lathe([[0.0, -0.07], [0.04, 0], [0.02, 0.02]], 5, { col: C.red, squash: 0.5, thin: true }));
	});
	// ---- lower legs in dark socks, each with its paw ----
	for (const [bone, len] of [[ABONE.foxLFl, FX.front[1]], [ABONE.foxRFl, FX.front[1]], [ABONE.foxLHl, FX.hind[1]], [ABONE.foxRHl, FX.hind[1]]] as const) {
		mb.with({ bone }, () => {
			mb.group(() => {
				mb.blob([0.032, 0.033, 0.032], () => 1, { col: fur, rings: 4, seg: 7 });
				mb.rod([0, 0, 0], [0, -len * 0.35, 0], 0.032, 0.025, 7, { col: fur });
				if (bone === ABONE.foxLHl || bone === ABONE.foxRHl)
					lock([-0.015, -0.006, 0], [-0.057, -0.054, 0], [0, 0, 0.026], 0.019, saddle);
			});
			mb.group(() => {
				mb.rod([0, -len * 0.31, 0], [0, -len, 0], 0.026, 0.021, 7, { col: sock });
				mb.at(translate(0.015, -len - 0.005, 0), () => mb.blob([0.041, 0.025, 0.029], () => 1, { col: sock, rings: 4, seg: 8 }));
			});
		});
	}
	// ---- the head ----
	mb.with({ bone: ABONE.foxHead }, () => {
		mb.group(() => {
			coat([[-0.102, 0.004, 0.05, 0.062], [-0.049, 0.006, 0.099, 0.116, 0.34], [0.025, 0.002, 0.103, 0.12, 0.54],
				[0.085, -0.002, 0.075, 0.084, 0.27], [0.14, -0.021, 0.043, 0.054, -0.15], [0.233, -0.023, 0.02, 0.023, -0.22]],
				up => up < 0.3 ? cream : fur);
			for (const s of [-1, 1]) {
				lock([0.02, 0.018, s * 0.10], [-0.096, 0.012, s * 0.16], [0.012, 0.043, 0], 0.032, guard);
				lock([0.024, -0.028, s * 0.098], [-0.091, -0.058, s * 0.158], [0.016, 0.036, 0], 0.038, cream);
				lock([0.005, -0.056, s * 0.076], [-0.062, -0.105, s * 0.11], [0.025, 0.022, 0], 0.029, buff);
			}
		});
		mb.at(translate(0.236, -0.02, 0), () => mb.blob([0.02, 0.018, 0.024], () => 1, { col: C.sumi, rings: 4, seg: 7 }));
		// What shows when the mouth opens.
		alongX(mb, [0.074, -0.059, 0], () => mb.lathe([[0.043, 0], [0.027, 0.081], [0.009, 0.133]], 8, { col: hex('#753a32'), squash: 0.82, noline: true }));
	});
	mb.with({ bone: ABONE.foxJaw }, () => {
		mb.group(() => coat([[-0.012, -0.009, 0.031, 0.054], [0.054, -0.021, 0.028, 0.048], [0.145, -0.017, 0.014, 0.024], [0.172, -0.011, 0.008, 0.011]], () => cream));
	});
	// The eyes: a warm dark brown (black ones read as holes), amber along the lower lid, and one speck of pale glass in
	// the upper corner on the muzzle's side, which the light on the face makes a catchlight: bright in sun or firelight,
	// a dull speck in the dark. On their own bone, so a blink (or a lid half down) shuts all of it. In each eye's frame
	// x is out of the head, and the muzzle's side is -s along z. (The speck cannot yet move to the key light's side: that
	// wants a bone of its own, and the engine's 48 are all taken.)
	mb.with({ bone: ABONE.foxEyes }, () => {
		for (const s of [-1, 1])
			mb.at(chain(translate(0.006, 0, s * 0.081), rotY(-s * 0.82)), () => {
				const lid: V3[] = [[-0.007, 0, -0.029], [-0.003, 0.017, -0.009], [-0.003, 0.016, 0.009],
					[-0.007, 0.002, 0.029], [-0.003, -0.013, 0.009], [-0.003, -0.013, -0.009]];
				for (let i = 0; i < lid.length; i++)
					mb.with({ col: i === 4 ? hex('#8a4a1a') : hex('#2b1810'), noline: true }, () => mb.tri(lid[i], lid[(i + 1) % lid.length], [0.014, 0, 0]));
				mb.at(translate(0.009, 0.005, -s * 0.006), () => mb.blob([0.005, 0.004, 0.004], () => 1, { col: cream, rings: 3, seg: 5, noline: true }));
			});
	});
	for (const [bone, s] of [[ABONE.foxEarL, -1], [ABONE.foxEarR, 1]] as const) {
		mb.with({ bone }, () => mb.group(() => {
			mb.at(chain(rotX(s * 0.24), rotY(Math.PI / 2)), () => {
				// A cupped pinna: russet rim seen from the muzzle, dark velvet seen from behind.
				const rim: V3[] = [[-0.058, -0.013, 0.014], [0.059, -0.013, 0.014], [0.061, 0.047, 0.019], [-s * 0.012, 0.185, -0.013], [-0.059, 0.053, 0.019]];
				const inside: V3[] = rim.map(([x, y, z]) => [x * 0.72, 0.026 + y * 0.69, z * 0.8]);
				for (let i = 0; i < rim.length; i++) {
					const j = (i + 1) % rim.length;
					mb.with({ col: fur }, () => mb.quad(rim[i], rim[j], inside[j], inside[i]));
					mb.with({ col: hex('#9c664d') }, () => mb.tri(inside[i], inside[j], [0, 0.057, -0.005]));
					mb.with({ col: sock }, () => mb.tri(rim[j], rim[i], [0, 0.055, -0.038]));
				}
				lock([0, 0.008, 0.018], [-s * 0.021, 0.092, 0.018], [0.03, 0, 0], 0.012, cream);
				lock([s * 0.024, 0.009, 0.017], [s * 0.026, 0.065, 0.025], [0.016, 0, 0], 0.009, buff);
			});
		}));
	}
	// All five brush sections use the collision profile. The shorter joint pieces
	// carry just a few long locks, staggered between those on the main lengths.
	const brush = (bone: number, length: number, radius: (t: number) => number, locks: number, turn: number) => mb.with({ bone }, () => {
		const pale = bone === ABONE.foxTail3;
		const rings: Ring[] = [];
		for (let i = 4; i >= 0; i--) {
			const t = i / 4, r = radius(t);
			rings.push([0.03 - (length + 0.03) * t, 0, r * (1 + r), r, -0.21]);
		}
		coat(rings, (up, band) => pale && (band < 2 || up < 0.65) ? cream : up < -0.3 ? buff : fur);
		for (let i = 0; i < locks; i++) {
			const angle = TAU * i / locks + turn;
			const c = Math.cos(angle), s = Math.sin(angle);
			const t = 0.32 + 0.22 * s, r = radius(t);
			const x = 0.03 - (length + 0.03) * t;
			const tip = Math.max(x - 0.14, pale ? -length + 0.015 : -length - 0.028);
			const endR = radius(Math.min(1, (0.03 - tip) / (length + 0.03))) + (pale ? 0.016 : 0.032);
			lock([x, c * r * 0.92, s * r * 0.87], [tip, Math.cos(angle + 0.10) * endR * 1.08, Math.sin(angle + 0.10) * endR],
				[0, -s * r * 0.63, c * r * 0.63], 0.025, pale ? cream : c < -0.2 ? buff : c > 0.75 ? guard : fur);
		}
	});
	const k = TAIL_LINK;
	mb.group(() => {
		brush(ABONE.foxTail1, FX.tail[0] - k + 0.02, TAIL_THICK.one, 4, 0.68);
		brush(ABONE.foxTailA, 2 * k + 0.02, TAIL_THICK.linkA, 3, 0.22);
		brush(ABONE.foxTail2, FX.tail[1] - 2 * k + 0.02, TAIL_THICK.two, 5, 0.94);
		brush(ABONE.foxTailB, 2 * k + 0.02, TAIL_THICK.linkB, 3, 1.59);
		brush(ABONE.foxTail3, FX.tail[2] - k, TAIL_THICK.three, 4, 0.42);
	});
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
