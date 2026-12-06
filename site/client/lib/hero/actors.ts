/**
 * The ones who live in the clearing of "First fire": the little robot, the fox with the flame on its tail, two
 * sparrows, and a red squirrel that comes by (squirrel.ts builds it). Each part of the robot and fox is built at the origin in its own frame (forward +x,
 * up +y, right +z) on its own bone, to the sizes in rig.ts (`RB`, `FX`), and rig.ts puts the parts in the world each
 * frame. The sparrows are built where they perch.
 */
import { Math } from './dmath';
import { BONE, C, GLASS } from './world';
import { type V3, TAU, add, chain, cross, hex, mulS, norm, rotX, rotY, rotZ, sub, translate } from './math';
import { MAT, type Mesh, WHO } from './mesh';
import { ABONE, FX, RB, TAIL_LINK, TAIL_SECTION, TAIL_THICK } from './rig';
import { BIRD_BONES, HIP, SHOULDER, TAIL_ROOT } from './birds';
import { squirrelMesh } from './squirrel';

export const RIG = { birds: [] as { at: V3; yaw: number }[] };

export function buildActors(mb: Mesh, perches: { at: V3; yaw: number }[]) {
	mb.with({ who: WHO.robot }, () => robot(mb));
	mb.with({ who: WHO.fox }, () => fox(mb));
	perches.slice(0, 2).forEach((p, i) => bird(mb, p.at, p.yaw, i));
	RIG.birds = perches.slice(0, 2);
	squirrelMesh(mb);
}

/** A lathe whose axis lies along +x (its profile's "y" runs forward). */
const alongX = (mb: Mesh, at: V3, fn: () => void) => mb.at(chain(translate(at[0], at[1], at[2]), rotZ(-Math.PI / 2)), fn);

function robot(mb: Mesh) {
	const shell = hex('#efe6d0');
	const dark = hex('#3b3531');
	// ---- the body: a barrel with a vermilion sash ----
	mb.with({ bone: ABONE.robotBody }, () => {
		mb.group(() => mb.lathe([[0.2, 0], [0.3, 0.06], [0.34, 0.28], [0.31, 0.5], [0.2, 0.6], [0.12, 0.62]], 18, { col: shell }));
		mb.lathe([[0.0, 0.004], [0.2, 0.0]], 12, { col: dark, noline: true, caps: false });
		mb.lathe([[0.343, 0.2], [0.35, 0.22], [0.348, 0.3], [0.338, 0.32]], 18, { col: C.verm });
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
	// ---- the crumb it holds out for a bird (behave.ts `Robot.crumb`): a golden lump in the open palm, a shallow
	// pale cup on the mitten's top (the bone is at the top of the hand, turned palm up) ----
	mb.with({ bone: BONE.crumb }, () => {
		mb.lathe([[0.0, -0.004], [0.034, -0.002], [0.05, 0.008], [0.046, 0.014], [0.03, 0.006], [0.0, 0.004]], 10, { col: shell });
		mb.at(translate(0, 0.016, 0), () => mb.blob([0.026, 0.016, 0.022], (d) => 1 + 0.18 * d[0] * d[2], { col: hex('#d9a24a'), rings: 3, seg: 6 }));
	});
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
			// A single lip frames the smoked glass. Both arcs wrap the same way towards the ears.
			mb.group(() => {
				mb.at(rotY(0.96 * Math.PI), () => mb.lathe([[0.338, -0.105], [0.368, -0.045], [0.365, 0.075], [0.338, 0.132]], 16,
					{ col: hex('#6e675a'), arc: Math.PI * 0.92, squash: 0.925 }));
				mb.at(rotY(0.94 * Math.PI), () => mb.lathe([[0.355, -0.075], [0.372, -0.034], [0.37, 0.063], [0.353, 0.103]], 16,
					{ col: hex('#343839'), mat: MAT.glass, param: GLASS.visor, arc: Math.PI * 0.88, squash: 0.925 }));
			});
			for (const s of [-1, 1]) mb.at(chain(translate(s * 0.35, 0, 0), rotZ(-s * Math.PI / 2)), () => mb.group(() => {
				mb.lathe([[0.092, 0], [0.093, 0.043], [0.042, 0.078]], 10, { col: C.verm });
				mb.lathe([[0.042, 0.078], [0, 0.083]], 10, { col: hex('#dc7446'), mat: MAT.glow, param: 12, noline: true });
			}));
		});
	});
	// The eyes: two warm lamps behind the glass. On their own bone, so a blink can shut them.
	mb.with({ bone: ABONE.robotEyes }, () => {
		for (const s of [-1, 1]) {
			// Each sits on the dome's curve, a little to its side of the middle; taller than wide.
			mb.at(chain(translate(-RB.eyes[0], 0, 0), rotY(-s * 0.34), translate(RB.eyes[0], 0, 0)), () =>
				alongX(mb, [0, 0, 0], () => mb.at(rotY(Math.PI / 2), () => mb.lathe([[0.053, 0], [0.052, 0.013], [0, 0.018]], 12, { col: hex('#ffd98a'), mat: MAT.glow, param: 12, squash: 1.25, noline: true }))),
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
	const fur = hex('#e38a3c');
	const cream = C.cream;
	const buff = hex('#edd1a5');
	const sock = hex('#45352e');

	// A cross-section is drawn in its bone's frame. The origin places that frame
	// along the straight, unposed coat so both sides of a joint get the same normal.
	type Frame = { bone: number; origin: number };
	type Section = [x: number, y: number, height: number, width: number, border: number, frame?: Frame];
	const pelt = (sections: Section[], under: V3, cheek?: (x: number, a: number) => V3) => {
		const point = ([x, y, h, w, , frame]: Section, a: number): V3 => {
			const p: V3 = [x + (frame?.origin ?? 0), y + h * Math.cos(a), w * Math.sin(a)];
			return cheek ? add(p, cheek(x, a)) : p;
		};
		for (const upper of [true, false]) {
			const steps = upper ? 8 : cheek ? 12 : 6;
			let previousRow = 0;
			for (const [i, section] of sections.entries()) {
				const [x, y, h, w, border, frame] = section;
				const prev = sections[Math.max(0, i - 1)], next = sections[Math.min(i + 1, sections.length - 1)];
				const ps: V3[] = [], ns: V3[] = [], tris: number[] = [];
				// Mesh.smooth adds its starting vertex to each index. Stitch back to
				// the previous row so the joints can bend without opening a seam.
				const back = previousRow - mb.nv;
				previousRow = mb.nv;
				for (let j = 0; j <= steps; j++) {
					const a = upper ? border * (2 * j / steps - 1) : border + (TAU - 2 * border) * j / steps;
					const p = point(section, a);
					ps.push([p[0] - (frame?.origin ?? 0), p[1], p[2]]);
					const tangent: V3 = cheek ? sub(point(section, a + 0.01), point(section, a - 0.01)) : [0, -h * Math.sin(a), w * Math.cos(a)];
					ns.push(norm(cross(tangent, sub(point(next, a), point(prev, a)))));
					if (i && j) tris.push(back + j - 1, back + j, j, back + j - 1, j, j - 1);
				}
				if (i === 0 || i === sections.length - 1) {
					const centre = ps.length;
					ps.push([x, y, 0]);
					ns.push([i === 0 ? -1 : 1, 0, 0]);
					for (let j = 0; j < steps; j++)
						tris.push(centre, i === 0 ? j + 1 : j, i === 0 ? j : j + 1);
				}
				mb.with({ col: upper ? fur : under, bone: frame?.bone }, () => mb.smooth(ps, ns, tris));
			}
		}
	};

	mb.group(() => {
		const hips = { bone: ABONE.foxHips, origin: -FX.spine / 2 };
		const belly = { bone: ABONE.foxBelly, origin: 0 };
		const chest = { bone: ABONE.foxChest, origin: FX.spine / 2 };
		// The underside marking widens over the brisket to make the bib.
		pelt([[-0.135, 0.012, 0.034, 0.035, 2.65, hips], [-0.102, 0.005, 0.085, 0.077, 2.69, hips],
			[-0.043, 0.002, 0.116, 0.104, 2.72, hips], [0.026, 0.005, 0.122, 0.109, 2.77, hips],
			[-0.057, 0.009, 0.113, 0.101, 2.82, belly], [0.035, 0.012, 0.107, 0.094, 2.82, belly],
			[-0.050, 0.007, 0.125, 0.101, 2.69, chest], [0.016, 0.001, 0.137, 0.105, 2.40, chest],
			[0.077, -0.003, 0.134, 0.099, 1.95, chest], [0.116, 0.007, 0.113, 0.081, 1.54, chest],
			[0.145, 0.024, 0.074, 0.055, 1.22, chest], [0.154, 0.03, 0.039, 0.033, 1.09, chest]], cream);
		mb.with({ bone: ABONE.foxNeck }, () =>
			mb.rod([-0.052, -0.009, 0], [FX.neck + 0.03, 0, 0], 0.09, 0.073, 12, { col: fur }));
		for (const bone of [ABONE.foxLFu, ABONE.foxRFu])
			mb.with({ bone }, () => mb.rod([0, 0.02, 0], [0, -FX.front[0] - 0.01, 0], 0.045, 0.032, 7, { col: fur }));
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
			});
			mb.group(() => {
				mb.rod([0, -len * 0.31, 0], [0, -len, 0], 0.026, 0.021, 7, { col: sock });
				mb.at(translate(0.015, -len - 0.005, 0), () => mb.blob([0.041, 0.025, 0.029], () => 1, { col: sock, rings: 4, seg: 8 }));
			});
		});
	}

	mb.with({ bone: ABONE.foxHead }, () => {
		mb.group(() => {
			// Sweep two broad lobes back under each ear as part of the skull surface.
			// The scallops and the cheek marking then turn and shade together.
			const ruff = (x: number, a: number): V3 => {
				const side = Math.sin(a), up = Math.cos(a);
				const bell = (t: number) => Math.exp(-t * t);
				const rear = bell((x + 0.043) / 0.061);
				const fullness = rear * (bell((up + 0.02) / 0.32) + 0.9 * bell((up + 0.64) / 0.24));
				return mulS([-0.036, -0.008, 0.040 * side], fullness);
			};
			pelt([[-0.102, 0.004, 0.05, 0.062, 1.05], [-0.070, 0.007, 0.089, 0.105, 0.97],
				[-0.038, 0.006, 0.101, 0.118, 1.08], [0.018, 0.002, 0.104, 0.12, 1.42],
				[0.065, 0, 0.088, 0.099, 1.72], [0.10, -0.008, 0.062, 0.072, 1.47],
				[0.146, -0.017, 0.042, 0.053, 1.10], [0.205, -0.022, 0.028, 0.033, 0.97],
				[0.233, -0.023, 0.02, 0.023, 0.96]], cream, ruff);
		});
		mb.at(translate(0.236, -0.02, 0), () => mb.blob([0.02, 0.018, 0.024], () => 1, { col: C.sumi, rings: 4, seg: 7 }));
		// What shows when the mouth opens.
		alongX(mb, [0.074, -0.059, 0], () => mb.lathe([[0.043, 0], [0.027, 0.081], [0.009, 0.133]], 8, { col: hex('#753a32'), squash: 0.82, noline: true }));
	});
	mb.with({ bone: ABONE.foxJaw }, () =>
		alongX(mb, [0.0, -0.012, 0], () => mb.lathe([[0.054, -0.01], [0.047, 0.051], [0.023, 0.144], [0.009, 0.171]], 10, { col: cream, squash: 0.62, thin: true })));
	// The highlight shares the blink with the eye. Its width is about one home art pixel.
	mb.with({ bone: ABONE.foxEyes }, () => {
		for (const s of [-1, 1])
			mb.at(chain(translate(0.008, 0.004, s * 0.085), rotY(-s * 0.83)), () => {
				mb.blob([0.014, 0.027, 0.034], () => 1, { col: hex('#312018'), rings: 5, seg: 10, noline: true });
				mb.at(chain(translate(0.014, 0.009, -s * 0.011), rotY(s * 0.13), rotZ(0.25)), () =>
					mb.with({ col: cream, noline: true }, () =>
						mb.quad([0, -0.010, -0.011], [0, 0.010, -0.011], [0, 0.010, 0.011], [0, -0.010, 0.011])));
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
					mb.with({ col: hex('#f6d5aa') }, () => mb.tri(inside[i], inside[j], [0, 0.057, -0.005]));
					mb.with({ col: sock }, () => mb.tri(rim[j], rim[i], [0, 0.055, -0.038]));
				}
			});
		}));
	}

	// One brush skin through all five bones. The short joint bones carry the
	// middle of each bend. The cream border sweeps up over the tip into the flame.
	const tail: Section[] = [];
	let origin = 0;
	const brush = (bone: number, length: number, radius: (t: number) => number, samples: number[], tip = false) => {
		const frame = { bone, origin };
		for (const t of samples) {
			const r = radius(t);
			const border = tip ? 1.68 - 1.56 * Math.sin(t * Math.PI / 2) : 1.68;
			tail.push([-length * t, 0, r * TAIL_SECTION.height, r * TAIL_SECTION.width, border, frame]);
		}
		origin -= length;
	};
	const k = TAIL_LINK;
	brush(ABONE.foxTail1, FX.tail[0] - k, TAIL_THICK.one, [0, 0.45, 0.85]);
	brush(ABONE.foxTailA, 2 * k, TAIL_THICK.linkA, [0.5]);
	brush(ABONE.foxTail2, FX.tail[1] - 2 * k, TAIL_THICK.two, [0.13, 0.5, 0.86]);
	brush(ABONE.foxTailB, 2 * k, TAIL_THICK.linkB, [0.5]);
	brush(ABONE.foxTail3, FX.tail[2] - k, TAIL_THICK.three, [0.12, 0.38, 0.67, 0.88, 1], true);
	mb.group(() => pelt(tail.reverse(), buff));
}

/**
 * A bird where it perches (birds.ts poses it): an egg of a body, a round head, a paddle tail, two short legs, and two
 * wings built spread (an arm and a hand each, on their own bones, a few primaries in the hand's outline) that birds.ts
 * folds against the flank as it sits.
 */
function bird(mb: Mesh, at: V3, yaw: number, i: number) {
	const B = BIRD_BONES[i];
	const body = B.body;
	const head = B.head;
	const robin = i === 0;
	const back = hex(robin ? '#95734f' : '#89958e');
	const breast = hex(robin ? '#df7048' : '#dad5ba');
	const belly = hex('#e5d7b6');
	const wing = hex(robin ? '#75593e' : '#647271');
	const cap = robin ? back : hex('#383e40');
	const legs = hex(robin ? '#8a6552' : '#4c4f57');

	// Paint the markings directly on the egg. The two sides of a colour boundary share the same normal.
	const egg = (r: V3, heights: number[], colours: V3[]) => {
		const sides = 10;
		for (let band = 0; band < colours.length; band++) {
			const ps: V3[] = [], ns: V3[] = [], tris: number[] = [];
			for (let i = 0; i < sides; i++) {
				const a = i * TAU / sides;
				for (const h of [heights[band], heights[band + 1]]) {
					const radius = Math.sqrt(1 - h * h), x = radius * Math.cos(a), z = radius * Math.sin(a);
					ps.push([r[0] * x, r[1] * h, r[2] * z]);
					ns.push(norm([x / r[0], h / r[1], z / r[2]]));
				}
				const lo = i * 2, next = (lo + 2) % (2 * sides);
				if (heights[band + 1] < 1) tris.push(lo, lo + 1, next + 1);
				if (heights[band] > -1) tris.push(lo, next + 1, next);
			}
			mb.with({ col: colours[band] }, () => mb.smooth(ps, ns, tris));
		}
	};

	mb.at(chain(translate(...at), rotY(yaw)), () => {
		// The body, tail and wings are one drawn part (no ink between them, as when the wing lay painted on the flank).
		mb.group(() => {
			mb.with({ bone: body }, () => mb.at(chain(translate(0, 0.097, 0), rotZ(0.7)), () =>
				egg([0.121, 0.10, 0.085], [-1, -0.52, 0.08, 0.66, 1], [belly, breast, back, back])));
			// A single paddle tail, on its own bone: it fans and dips.
			mb.with({ bone: B.tail }, () => alongX(mb, [TAIL_ROOT[0] - 0.01, TAIL_ROOT[1], 0], () => mb.at(rotZ(-0.15), () =>
				mb.lathe([[0, -0.149], [0.012, -0.124], [0.018, 0]], 8, { col: wing, squash: 2.8 }))));
			// Two short legs under the belly, a toe forward on each: tucked in flight, swung forward to land.
			mb.with({ bone: B.feet }, () => {
				for (const s of [-1, 1]) {
					const hip: V3 = [HIP[0], HIP[1], s * 0.022];
					const foot: V3 = [0.012, 0.004, s * 0.024];
					mb.rod(hip, foot, 0.0055, 0.0045, 4, { col: legs, noline: true });
					mb.rod(foot, [0.034, 0.002, s * 0.026], 0.004, 0.003, 4, { col: legs, noline: true });
				}
			});
			// The wings, built spread: span out along the side (z), chord along x (leading edge forward), flat. A lens of a
			// fan round a middle above and one below, rim shared. The arm is broad and round (the secondaries); the hand
			// tapers to a round tip, its trailing edge in four primaries' scallops. birds.ts turns each about the shoulder
			// and the hand about the wrist.
			const ARM: [number, number][] = [[0, 0.018], [0.03, 0.022], [0.06, 0.02], [0.088, 0.012], [0.105, -0.07], [0.08, -0.074], [0.05, -0.072], [0.02, -0.064], [0, -0.045]];
			const HAND: [number, number][] = [[0.088, 0.012], [0.12, 0.006], [0.15, -0.004], [0.175, -0.014], [0.19, -0.027], [0.181, -0.036], [0.177, -0.05], [0.165, -0.051], [0.157, -0.064], [0.143, -0.062], [0.132, -0.073], [0.105, -0.07]];
			const piece = (s: number, rim: [number, number][], thick: number) => {
				const sh = SHOULDER(s);
				const cu = rim.reduce((a, q) => a + q[0], 0) / rim.length;
				const cv = rim.reduce((a, q) => a + q[1], 0) / rim.length;
				const ps: V3[] = [[sh[0] + cv, sh[1] + thick, sh[2] + s * cu], [sh[0] + cv, sh[1] - thick, sh[2] + s * cu]];
				const ns: V3[] = [[0, 1, 0], [0, -1, 0]];
				const tris: number[] = [];
				for (const [k, [u, v]] of rim.entries()) {
					ps.push([sh[0] + v, sh[1], sh[2] + s * u]);
					ns.push(norm([v - cv, 0, s * (u - cu)]));
					const a = 2 + k, b = 2 + (k + 1) % rim.length;
					tris.push(0, a, b, 1, b, a);
				}
				mb.with({ col: wing }, () => mb.smooth(ps, ns, tris));
			};
			for (const s of [-1, 1]) {
				mb.with({ bone: s < 0 ? B.armL : B.armR }, () => piece(s, ARM, 0.017));
				mb.with({ bone: s < 0 ? B.handL : B.handR }, () => piece(s, HAND, 0.011));
			}
		});
		mb.with({ bone: head }, () => mb.at(translate(0.061, 0.178, 0), () => mb.group(() => {
			const cheek = robin ? breast : belly;
			egg([0.074, 0.069, 0.067], [-1, -0.53, robin ? -0.18 : 0.28, 0.71, 1], [cheek, cheek, cap, cap]);
			alongX(mb, [0.06, -0.003, 0], () =>
				mb.lathe([[0.023, 0], [0, 0.058]], 6, { col: C.sumi }));
			for (const s of [-1, 1]) mb.at(translate(0.036, 0.014, s * 0.054), () =>
				mb.blob([0.013, 0.013, 0.011], () => 1, { col: C.sumi, rings: 3, seg: 5, noline: true }));
		})));
	});
}
export const BIRD_PIVOT = (at: V3): V3 => add(at, [0, 0.19, 0]);
