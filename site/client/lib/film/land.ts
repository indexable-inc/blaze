/**
 * The land's bake (client/lib/film/renderer.ts owns one `Land`; the shaders are in terrain.wgsl.ts): each `Terrain`
 * a scene names is built on the GPU into two textures the scene pass reads, once, and kept.
 *
 * A bake starts from the land as its kind draws it (the scene's rivers, pads, shore and headland on forms made of
 * noise), then weathers it: rain gathers downhill and cuts channels by stream power, slopes too steep for their rock
 * slide to rest, soil creeps. That runs coarse to fine in levels of 256 cells a side, 512 and so on to the texture's
 * own, so the great valleys are settled cheaply before the gullies are cut (and a smaller texture, as a phone's, holds
 * the same land less finely), and the last pass writes the
 * height with the relief and forest masks, and beside it how open the sky is over each cell, the water gathered
 * through it and what the weather took or laid down.
 *
 * A bake is a list of compute passes. `use` finishes the one a frame needs at once; `prepare` queues the land to
 * come and each `use` runs a few passes of it, so a cut to a new place does not wait. `KEEP` lands stay baked; the
 * one used longest ago gives way to a new one (a land is rebaked in a fraction of a second).
 */
import { TERRAIN_KIND, type Terrain } from './world';

/** What the scene pass binds for a land: its height (rgba16float) and its companion (rgba8unorm). */
export type LandViews = { height: GPUTextureView; aux: GPUTextureView };
export type LandPipes = {
	init: GPUComputePipeline;
	iter: GPUComputePipeline;
	delta: GPUComputePipeline;
	up: GPUComputePipeline;
	fin: GPUComputePipeline;
	sim: GPUBindGroupLayout;
	out: GPUBindGroupLayout;
};

/**
 * How a kind of land weathers. `its`: iterations at each level, coarse (256 cells a side) to fine. `rate`: how fast streams cut;
 * `power`: the exponent of the drained area; `creep`: soil smoothing; `bank`: how hard a big stream pulls its banks
 * down. `soft`/`hard`: the slopes loose ground and hard beds stand at; `slide`: how fast the excess moves. `bed`: a
 * rock bed's thickness (m); `cap`: how much slower its hard cap cuts. `floor`: below this height the land holds.
 * `head`: the area (km²) a channel needs above it to begin; slopes draining less are not cut by water.
 */
type Weather = { its: [number, number, number, number]; rate: number; power: number; creep: number; bank: number; soft: number; hard: number; slide: number; bed: number; cap: number; floor: number; head: number };
const WEATHER: Record<Terrain['kind'], Weather> = {
	coast: { its: [300, 170, 80, 50], rate: 0.07, power: 0.5, creep: 0.004, bank: 0.003, soft: 0.75, hard: 2.2, slide: 0.06, bed: 90, cap: 0.15, floor: -1e9, head: 0.03 },
	glacier: { its: [200, 120, 60, 40], rate: 0.04, power: 0.5, creep: 0.003, bank: 0, soft: 1.05, hard: 1.9, slide: 0.06, bed: 140, cap: 0.3, floor: -1e9, head: 0.008 },
	alpine: { its: [220, 120, 60, 40], rate: 0.06, power: 0.5, creep: 0.002, bank: 0, soft: 1.25, hard: 1.9, slide: 0.06, bed: 120, cap: 0.3, floor: 1300, head: 0.004 },
	islands: { its: [150, 80, 40, 24], rate: 0.03, power: 0.45, creep: 0.01, bank: 0, soft: 0.8, hard: 2.2, slide: 0.06, bed: 40, cap: 0.3, floor: -1e9, head: 0.03 },
};
/** A finer level's first guess of each cell's drained area, as a share of the coarser cell's. */
const AREA_DOWN = 0.5;
/** Lands kept baked. */
const KEEP = 2;

type Pass = { pipe: GPUComputePipeline; group: GPUBindGroup; side: number };
type Baked = { key: string; height: GPUTexture; aux: GPUTexture; views: LandViews; bufs: GPUBuffer[]; plan: Pass[] | null; at: number; used: number };

export class Land {
	private sim: GPUTexture[] | null = null;
	private lands = new Map<string, Baked>();
	private queue: Baked[] = [];
	private none: Baked;
	/** Passes run and the texels they wrote, for scripts/film-land.ts. */
	readonly stats = { passes: 0, texels: 0 };

	/** The bake's pipelines from its shader module (BAKE_CS in terrain.wgsl.ts). */
	static async pipelines(d: GPUDevice, m: GPUShaderModule): Promise<LandPipes> {
		const C = GPUShaderStage.COMPUTE;
		const sim = d.createBindGroupLayout({
			entries: [
				{ binding: 0, visibility: C, buffer: { type: 'uniform' } },
				{ binding: 1, visibility: C, texture: { sampleType: 'unfilterable-float' } },
				{ binding: 2, visibility: C, storageTexture: { access: 'write-only', format: 'rgba32float' } },
			],
		});
		const out = d.createBindGroupLayout({
			entries: [
				{ binding: 0, visibility: C, buffer: { type: 'uniform' } },
				{ binding: 1, visibility: C, texture: { sampleType: 'unfilterable-float' } },
				{ binding: 3, visibility: C, storageTexture: { access: 'write-only', format: 'rgba16float' } },
				{ binding: 4, visibility: C, storageTexture: { access: 'write-only', format: 'rgba8unorm' } },
			],
		});
		const pipe = (entryPoint: string, bl: GPUBindGroupLayout) => d.createComputePipelineAsync({ layout: d.createPipelineLayout({ bindGroupLayouts: [bl] }), compute: { module: m, entryPoint } });
		const [init, iter, delta, up, fin] = await Promise.all([pipe('init', sim), pipe('iter', sim), pipe('delta', sim), pipe('up', sim), pipe('fin', out)]);
		return { init, iter, delta, up, fin, sim, out };
	}

	/** `size`: the side of every land's textures in cells (256, 512, 1024 or 2048). */
	constructor(
		private device: GPUDevice,
		private pipes: LandPipes,
		readonly size: number,
	) {
		this.none = this.textures('', 1);
	}

	private textures(key: string, size: number): Baked {
		const T = GPUTextureUsage;
		const height = this.device.createTexture({ size: [size, size], format: 'rgba16float', usage: T.STORAGE_BINDING | T.TEXTURE_BINDING });
		const aux = this.device.createTexture({ size: [size, size], format: 'rgba8unorm', usage: T.STORAGE_BINDING | T.TEXTURE_BINDING });
		return { key, height, aux, views: { height: height.createView(), aux: aux.createView() }, bufs: [], plan: null, at: 0, used: 0 };
	}

	/** The passes that bake `t` into `b`, over the two state textures. */
	private plan(t: Terrain, b: Baked): Pass[] {
		const d = this.device;
		const S = this.size;
		const wx = WEATHER[t.kind];
		const sim = (this.sim ??= [0, 1].map(() => d.createTexture({ size: [S, S], format: 'rgba32float', usage: GPUTextureUsage.STORAGE_BINDING | GPUTextureUsage.TEXTURE_BINDING })));
		const pts: number[] = [];
		for (const r of t.rivers) {
			if (pts.length) pts.push(0, 0, -1, 0);
			for (const p of r) pts.push(...p);
		}
		const passes: Pass[] = [];
		let cur = 0;
		const levels = Math.max(1, Math.round(Math.log2(S / 256)) + 1);
		for (let level = 0; level < levels; level++) {
			const R = S >> (levels - 1 - level);
			const u = new Float32Array(46 * 4);
			u.set([TERRAIN_KIND[t.kind], t.extent, Math.min(8, t.pads.length), Math.min(32, pts.length / 4), t.water, t.shore?.z ?? 0, R, S]);
			u.set(t.shore?.headland ?? [0, 0, 0, 0], 8);
			u.set([wx.rate, wx.power, wx.creep, wx.bank, wx.soft, wx.hard, wx.floor, wx.slide, wx.bed, wx.cap, AREA_DOWN, wx.head], 12);
			t.pads.slice(0, 8).forEach((p, i) => u.set(p, 24 + i * 4));
			u.set(pts.slice(0, 128), 56);
			const buf = d.createBuffer({ size: u.byteLength, usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST });
			d.queue.writeBuffer(buf, 0, u);
			b.bufs.push(buf);
			// A pass from the state texture `from` into the other.
			const groups = [0, 1].map((from) =>
				d.createBindGroup({
					layout: this.pipes.sim,
					entries: [
						{ binding: 0, resource: { buffer: buf } },
						{ binding: 1, resource: sim[from]!.createView() },
						{ binding: 2, resource: sim[1 - from]!.createView() },
					],
				}),
			);
			const run = (pipe: GPUComputePipeline) => {
				passes.push({ pipe, group: groups[cur]!, side: R });
				cur = 1 - cur;
			};
			run(level === 0 ? this.pipes.init : this.pipes.up);
			for (let i = 0; i < (wx.its[level] ?? 0); i++) run(this.pipes.iter);
			if (level < levels - 1) run(this.pipes.delta);
			else {
				const group = d.createBindGroup({
					layout: this.pipes.out,
					entries: [
						{ binding: 0, resource: { buffer: buf } },
						{ binding: 1, resource: sim[cur]!.createView() },
						{ binding: 3, resource: b.views.height },
						{ binding: 4, resource: b.views.aux },
					],
				});
				passes.push({ pipe: this.pipes.fin, group, side: R });
			}
		}
		return passes;
	}

	private get(t: Terrain): Baked {
		const key = JSON.stringify(t);
		let b = this.lands.get(key);
		if (!b) {
			b = this.textures(key, this.size);
			b.plan = [];
			this.lands.set(key, b);
			this.queue.push(b);
			// The plan is made when its turn comes: the state textures are one land's at a time.
			this.todo.set(b, t);
			// The baked land used longest ago gives way.
			const done = [...this.lands.values()].filter((x) => !x.plan).sort((x, y) => x.used - y.used);
			for (const x of done.slice(0, Math.max(0, this.lands.size - KEEP))) {
				this.lands.delete(x.key);
				this.trash.push(x.height, x.aux);
			}
		}
		b.used = ++this.clock;
		return b;
	}
	private todo = new Map<Baked, Terrain>();
	private clock = 0;
	private trash: (GPUTexture | GPUBuffer)[] = [];

	/** Runs up to `texels` texels' worth of the land at the head of the queue (all of it when Infinity). */
	private advance(enc: GPUCommandEncoder, texels: number) {
		const b = this.queue[0];
		if (!b) return;
		const t = this.todo.get(b);
		if (t) {
			b.plan = this.plan(t, b);
			this.todo.delete(b);
		}
		const plan = b.plan!;
		let spent = 0;
		while (b.at < plan.length && spent < texels) {
			const p = plan[b.at++]!;
			const pass = enc.beginComputePass();
			pass.setPipeline(p.pipe);
			pass.setBindGroup(0, p.group);
			pass.dispatchWorkgroups(Math.ceil(p.side / 8), Math.ceil(p.side / 8));
			pass.end();
			spent += p.side * p.side;
			this.stats.passes++;
			this.stats.texels += p.side * p.side;
		}
		if (b.at >= plan.length) {
			b.plan = null;
			this.queue.shift();
			// Freed once the passes that read them are submitted (see `sweep`): this land's uniforms, and the state
			// textures with the last land queued.
			this.trash.push(...b.bufs);
			b.bufs = [];
			if (!this.queue.length && this.sim) {
				this.trash.push(...this.sim);
				this.sim = null;
			}
		}
	}

	/** Frees what the passes of an earlier frame were the last to read. Called before a frame's first pass is encoded. */
	private sweep() {
		for (const x of this.trash) x.destroy();
		this.trash = [];
	}

	/** The land of a place with none: one empty cell. */
	get empty(): LandViews {
		return this.none.views;
	}

	/** A land that will be needed next: baked a little each frame by `use`. */
	prepare(t: Terrain) {
		this.get(t);
	}

	/**
	 * The land `t` baked (finishing it in `enc` if it is not yet), or the empty land for none; then up to `texels`
	 * texels' worth of the lands queued behind it. Once a frame, before the frame's commands are submitted.
	 */
	use(t: Terrain | null, enc: GPUCommandEncoder, texels: number): LandViews {
		this.sweep();
		const v = this.now(t, enc);
		this.advance(enc, texels);
		return v;
	}

	private now(t: Terrain | null, enc: GPUCommandEncoder): LandViews {
		if (!t) return this.none.views;
		const b = this.get(t);
		// Lands ahead of it in the queue hold the state textures: they finish first.
		while (b.plan) this.advance(enc, Infinity);
		return b.views;
	}

	destroy() {
		for (const b of [this.none, ...this.lands.values()]) {
			b.height.destroy();
			b.aux.destroy();
			for (const x of b.bufs) x.destroy();
		}
		for (const x of [...(this.sim ?? []), ...this.trash]) x.destroy();
		this.lands.clear();
		this.queue = [];
	}
}
