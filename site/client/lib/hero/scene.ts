/**
 * Puts the model of "First fire" together: the clearing and the machine, the robot, the fox and the birds, the plants
 * and the fire cards, as one `Model` for the engine. `phone` asks for fewer instances. Everything is made from one
 * seed, so the model is the same on every machine.
 */
import { buildActors } from './actors';
import { paintAtlas } from './atlas';
import type { Model } from './engine';
import { rng } from './math';
import { Mesh } from './mesh';
import { buildCards, buildPlants } from './plants';
import { fillOf, setCanopy } from './water';
import { CATWALK, FLOOR, PLACES, POOLS, ROOF, buildWorld } from './world';

/**
 * The solid world alone, laid from the picture's seed, with its crowns handed to water.ts: all a check without a
 * screen needs to walk the same clearing the page shows (the shelter under the trees, the cable's run).
 */
export function layWorld() {
	const mb = new Mesh();
	const r = rng(20261205);
	const { crowns, ivy } = buildWorld(mb, r);
	setCanopy(crowns);
	return { mb, r, crowns, ivy };
}

/** The model without what only the page's thread can hold (the atlas, a canvas; `mirrored`, a function): plain data, which a worker can make and send (modelwork.ts). */
export type ModelData = Omit<Model, 'atlas' | 'mirrored'>;

/** `shift`: the cards' layout shift (plants.ts `buildCards`; 0 on the page, others for hero-wind-check --shift). */
export function buildModel(phone: boolean, shift = 0): Model {
	return withPage(modelData(phone, shift));
}

/** The model from its data: the atlas painted here and the mirror's places. */
export function withPage(data: ModelData): Model {
	return { ...data, atlas: paintAtlas(), mirrored };
}

/** The hollows that hold water now, each by the corners of its box; and the whole pad once the stone is wet. */
function mirrored(pool: number, wet: number): [number, number][] {
	const out: [number, number][] = [];
	for (const h of POOLS) {
		const fill = fillOf(h, pool);
		if (fill <= 0) continue;
		const rr = Math.max(h.rx, h.rz) * Math.sqrt(fill) * 1.2;
		out.push([h.x - rr, h.z - rr], [h.x + rr, h.z - rr], [h.x - rr, h.z + rr], [h.x + rr, h.z + rr]);
	}
	if (wet > 0.03) out.push([-6.2, -1.46], [3.4, -1.46], [-6.2, 3.34], [3.4, 3.34]);
	return out;
}

/** The model's data: everything made from the seed. */
export function modelData(phone: boolean, shift = 0): ModelData {
	const { mb, r, crowns, ivy } = layWorld();
	buildActors(mb, PLACES.perches);
	const { vertices, indices } = mb.finish();
	const plants = buildPlants(r, crowns, ivy, phone);
	// The roof map: the catwalk's deck, and the underside of the lowest crown over each cell.
	const roof = new Float32Array(ROOF.nx * ROOF.nz);
	for (let j = 0; j < ROOF.nz; j++) {
		for (let i = 0; i < ROOF.nx; i++) {
			const x = ROOF.x0 + i + 0.5;
			const z = ROOF.z0 + j + 0.5;
			let h = x > CATWALK.x0 - 0.2 && x < CATWALK.x1 + 0.2 && z > CATWALK.z0 - 0.2 && z < CATWALK.z1 + 0.2 ? CATWALK.y : 0;
			for (const c of crowns) {
				const d2 = ((x - c.c[0]) / c.r[0]) ** 2 + ((z - c.c[2]) / c.r[2]) ** 2;
				if (d2 < 0.85) h = Math.max(h, c.c[1] - c.r[1] * Math.sqrt(1 - d2));
			}
			roof[j * ROOF.nx + i] = h;
		}
	}
	return {
		vertices,
		indices,
		roof,
		plantVerts: plants.verts,
		plantInst: plants.inst,
		plantDraws: plants.draws,
		cards: buildCards(r, crowns, plants.drippers, shift),
		centre: [1.5, 2, -1.5],
		radius: 16,
		fire: PLACES.door,
		mirror: !phone,
		drippers: plants.drippers,
		strands: ivy.strands,
		ivySolids: ivy.solids,
		water: FLOOR,
	};
}
