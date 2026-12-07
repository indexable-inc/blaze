/**
 * The fire keeper's renderer: a small WebGPU rasteriser of its own (the film's is another thing, client/lib/film/).
 *
 * A frame is four passes: the sun's shadow map (depth only), the scene (the built mesh, the instanced plants, the
 * fire cards; two colour targets and depth), `compose` (ink lines and ambient occlusion) and `present` (tilt-shift,
 * paper grain, the shadow on the page, down to the canvas). The scene is drawn at `internal` size, up to twice the
 * canvas each way, so edges and ink lines are filtered down and never stair-step. The background stays transparent:
 * the model floats on the page.
 *
 * What moves is given per frame as a `Frame` (story.ts makes it): bone matrices, the fires' lights, which fires are
 * lit. The model itself (`Model`, scene.ts) is uploaded once.
 */
import type { BirdMove } from './birds';
import type { SqLeg } from './squirrel';
import { AIR_N, type Air, SOLID_N, TURN, leePoint, shelterFor, solveAir } from './flow';
import { type Collider, type RopePlant, Ropes, type Strand } from './ivy';
import { type M4, type V3, cross, norm, ortho } from './math';
import { STRIDE } from './mesh';
import { COMPOSE, HDR, PRESENT, SCENE, SHADOW, TRAMPLE } from './shaders.wgsl';
import { TRAMPLE_FLOATS, Trample } from './trample';
import { TRAMPLE_SAME } from './trample.wgsl';
import { BONES, PRINTS } from './world';
import { cameraAxes } from './frames';
import { BOLT_FAR, type Env, type Weather } from './sky';

/** A draw of one plant shape over a run of instances. */
/** `low`: grass and stems, which are left out of the mirror image the water shows (they are too low to be in it). */
export type PlantDraw = { first: number; count: number; inst: number; n: number; shadow: boolean; hidden?: boolean; low?: boolean; name?: string };
export type Model = {
	vertices: Uint8Array;
	indices: Uint32Array;
	/** Plant shapes: 4 floats a vertex (x, y, z, root-to-tip). */
	plantVerts: Float32Array;
	/** 12 floats an instance: position, scale; yaw, pitch, phase, kind; colour, wind. */
	plantInst: Float32Array;
	plantDraws: PlantDraw[];
	/** Cards that never change (12 floats each, as `CIn` in the shader). */
	cards: Float32Array;
	/** The picture atlas, drawn once. */
	atlas: HTMLCanvasElement | OffscreenCanvas;
	/** What the sun's shadow map must cover. */
	centre: V3;
	radius: number;
	/** The roof map (world.ts ROOF): a height for each cell, 0 under open sky. Rain in the air is not drawn under a roof. */
	roof?: Float32Array;
	/** The firebox door: the air above it shimmers when the fire is up. */
	fire: V3;
	/** Whether standing water mirrors the scene (off on phones): the scene is then drawn a second time, turned over. */
	mirror: boolean;
	/** The leaves whose dumped water is followed as a drop (plants.ts): for scripts that want to look at one. */
	drippers?: { p: [number, number, number]; key: number; open: number; ivy?: boolean }[];
	/** The ivy's hanging strands (world.ts `ivy`), which the engine swings (ivy.ts `Ropes`), and what they may not go into. */
	strands: Strand[];
	ivySolids: Collider[];
	/** The height standing water lies at (the flagstones' top): the plane the mirror image is taken about. */
	water: number;
	/** Places on that plane (x, z) round all that can show the mirror image now, given how full the hollows are and whether the stone is wet: the image is drawn only inside their box on the picture. */
	mirrored: (pool: number, wet: number) => [number, number][];
	/** The air's solve (flow.ts `solveAir`), when it was made with the model (modelwork.ts, off the page's thread); else the engine solves it. */
	air?: Air;
};
export type LightSpec = { pos: V3; radius: number; col: V3 };
export type Frame = {
	time: number;
	/** What the Sim asked of the birds lately (behave.ts `Sim.birdMoves`): birds.ts `birdBones` poses them from it on either clock. */
	birdMoves?: BirdMove[];
	/** The squirrel's legs (behave.ts `Sim.squirrel`): squirrel.ts `squirrelBones` poses it from them on either clock. */
	squirrel?: SqLeg[];
	/** Superseded by `Env` (sky.ts), which the engine reads: story.ts may stop filling it. */
	sky?: { sun: V3; up: V3; down: V3 };
	bones: M4[];
	lights: LightSpec[];
	/** Up to 16 fires and lamps, 0 dark to 1 burning. */
	lit: number[];
	/**
	 * The firebox's level as the story steps it (story.ts), before its flicker: sky.ts `ambient` makes `lit[0]` and
	 * the door's light (`lights[0]`) from it on the smooth clock (motion.ts `flicker`), so the flame does not jump in
	 * the story's twelve steps a second.
	 */
	fire?: number;
	/** Where something has stepped in standing water, at most six: x, z, when (the smooth clock, seconds), how hard (0..1). Rings spread from each. */
	rings?: [number, number, number, number][];
	/** The footprints on the ground, newest first (behave.ts `Sim.print`): `PRINTS` of x, z, when (the smooth clock), code. */
	prints?: Float32Array;
	/** The two who walk about, for the shadows they throw in the firebox's light: x, z, half their width, their top (y). At most two. */
	walkers?: [number, number, number, number][];
	/** The tape unit's two reels (motion.ts `reelsAt`): for each its angle, its speed (radians a second) and the radius of the tape on it. */
	spin?: [number, number, number][];
	/** The terminal: lines scrolled so far, and how much of the last line is typed (0..1). */
	scroll: number;
	typed: number;
	/** Wind strength (1 is a breeze) and the pointer on the ground with its push. */
	wind: number;
	pointer: V3;
	push: number;
	/** Cards that move this frame (the spark on the cable), 12 floats each. */
	cards: Float32Array;
	/** The weather of this frame (sky.ts): mount.ts sets it after the story has made the frame, for whoever reads frames. */
	weather?: Weather;
};
/** The view: an orthographic camera looking at `centre` from `yaw` and `pitch`, `halfH` world units to the top. */
export type View = {
	/**
	 * The quiet side, where the page's words lie over the picture: it is 1 where `a * u + b * v` (u, v: the place on the
	 * picture, 0..1 from its left and top) is past `to`, 0 before `from`: [a, b, from, to]. There the wood stands in deep
	 * shade, nothing is bright and little moves.
	 */
	quiet?: [number, number, number, number];
	centre: V3;
	halfH: number;
	yaw: number;
	pitch: number;
	/** The side of an art pixel in device pixels; then how far the finished picture is slid left and up when it is enlarged, in device pixels (the part of the camera's move that is less than an art pixel). */
	shadow: [number, number, number, number];
	/** Where the camera stands on the world's art-pixel grid, right and down, each mod 4: the dither is laid by it, so it stays on the things and not on the glass. */
	grid?: [number, number];
};

const U = { viewProj: 0, sunProj: 16, camRight: 32, camUp: 36, camFwd: 40, camPos: 44, sunDir: 48, sunCol: 52, skyCol: 56, gndCol: 60, wind: 64, ptr: 68, res: 72, misc: 76, shade: 80, hover: 84, hoverR: 88, fire: 92, wx: 96, wx2: 100, lit: 104, lights: 120, rings: 216, walk: 240, bones: 248, roof: 248 + BONES * 16, quiet: 776 + BONES * 16, spin: 780 + BONES * 16, hdr: 788 + BONES * 16, mood: 792 + BONES * 16, prints: 796 + BONES * 16 } as const;
const U_FLOATS = U.prints + PRINTS * 4;
/** No footprints (a frame without them): all long gone. */
const NO_PRINTS = new Float32Array(PRINTS * 4).fill(-1e9);
/** Identity bone matrix (reused for absent bones with zero per-frame allocation). */
const IDENT_M4 = new Float32Array([1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]);
const MAX_LIGHTS = 12;
const SHADOW_SIZE = 2048;
const MAX_DYN_CARDS = 96;
const DEPTH_RANGE = 40;
/** The scene's second target: view-space normal xy, a spare, and the outline id plus 256 times the WHO (SCENE `markOf`). */
const MARK_FORMAT: GPUTextureFormat = 'rgba16float';
/** A pick reads this many art pixels a side round the pointer. */
const PICK = 5;
/** A half float's value (the mark target's channels, read back). */
function half(b: number): number {
	const e = (b >> 10) & 31;
	const f = b & 1023;
	const v = e === 0 ? f * 2 ** -24 : e === 31 ? Infinity : (1 + f / 1024) * 2 ** (e - 15);
	return b & 0x8000 ? -v : v;
}

/** To the sun: low, from the front left, so the faces toward the left of the picture are in gold. */
/** Where the sun stands in the afternoon: what the wood's unseen crowns and the leaves' baked shading are laid out for. */
export const SUN: V3 = norm([-0.62, 0.66, 0.42]);

/**
 * Where a lightning stroke's bolt stands in the picture, from its bearing and the eye's: drawn beyond the clearing, so
 * only for a stroke on the far side of it from the eye (`face` 1, falling to 0 as the stroke comes round behind it,
 * where it gives light only); and in the top left, the one place the picture shows the far wood (elsewhere the machine
 * and the crowns stand before it), so that it never stands in the page's words: `x` across the picture (0..1), in the
 * bearing's order left to right. For the frame's uniforms and hero-timeline.ts `--strikes`.
 */
export function boltPlace(bearing: number, yaw: number, pitch: number): { face: number; x: number } {
	const { right, fwd } = cameraAxes(yaw, pitch);
	const fl = Math.hypot(fwd[0], fwd[2]) || 1;
	const rl = Math.hypot(right[0], right[2]) || 1;
	const ahead = (Math.cos(bearing) * fwd[0] + Math.sin(bearing) * fwd[2]) / fl;
	const across = (Math.cos(bearing) * right[0] + Math.sin(bearing) * right[2]) / rl;
	return { face: Math.min(1, Math.max(0, (ahead + 0.35) / 0.5)), x: 0.03 + 0.24 * (0.5 + 0.5 * across) };
}

export type Hdr = 'off' | 'on' | 'map' | 'sim';
/** What `Engine.grabNext` read of the canvas as shown: its brightest channel (1 is white) and the share of pixels above white. */
export type Peak = { max: number; over: number; space: PredefinedColorSpace; format: GPUTextureFormat };

export class Engine {
	private uni = new Float32Array(U_FLOATS);
	private uBuf: GPUBuffer;
	/** The same block with the mirror's flag set, for the pass that draws the scene as the water mirrors it. */
	private uBufM: GPUBuffer;
	/** The ivy's hanging strands, stepped on the CPU each frame (`fill`), their points uploaded to `nodeBuf` (group 0, binding 5). */
	private ropes: Ropes;
	private nodeBuf: GPUBuffer;
	/** The lee for the strands, for a way the wind blows (they ask it of steps of direction, ivy.ts `LEE_STEP`, and keep it). */
	private strandLee = (dir: readonly [number, number], x: number, y: number, z: number) => leePoint(this.air, dir, x, y, z);
	/** The CPU time the strands took on the last frame, ms (hero-shot --bench reports it). */
	ropeMs = 0;
	/** A plant for hero-wind-check: strands that sink into what they hang over, stretch, or shake (ivy.ts `RopePlant`). */
	set ivyPlant(p: RopePlant | null) {
		this.ropes.plant = p;
	}
	/** Told the strands as each frame has them, and its second (hero-wind-check measures them: into solids, stretched). */
	onRopes: ((r: Ropes, t: number) => void) | null = null;
	/** How many times the strands have started again hanging still (ivy.ts `Ropes.starts`). */
	get ropeStarts(): number {
		return this.ropes.starts;
	}
	private g0M: GPUBindGroup;
	private mirCol: GPUTexture | null = null;
	private mirColView: GPUTextureView | null = null;
	private mirMark: GPUTexture | null = null;
	private mirMarkView: GPUTextureView | null = null;
	private mirDepth: GPUTexture | null = null;
	private mirDepthView: GPUTextureView | null = null;
	private vBuf: GPUBuffer;
	private iBuf: GPUBuffer;
	private pvBuf: GPUBuffer;
	private piBuf: GPUBuffer;
	private quadBuf: GPUBuffer;
	private cardBuf: GPUBuffer;
	private dynBuf: GPUBuffer;
	private nCards: number;
	private shadowTex: GPUTexture;
	private shadowView: GPUTextureView;
	private atlasTex: GPUTexture;
	private nearestSamp: GPUSampler;
	private col: GPUTexture | null = null;
	private colView: GPUTextureView | null = null;
	private mark: GPUTexture | null = null;
	private markView: GPUTextureView | null = null;
	private depth: GPUTexture | null = null;
	private depthView: GPUTextureView | null = null;
	private comp: GPUTexture | null = null;
	private compView: GPUTextureView | null = null;
	/** The thing under the pointer drawn alone (r8: 1 where any of it is), for its outline: SCENE `selV`. */
	private sel: GPUTexture | null = null;
	private selView: GPUTextureView | null = null;
	/** A pick asked for (`pick`): the canvas pixel, and who waits for the answer. One buffer, one read at a time. */
	private pickAsk: { x: number; y: number; wait: ((who: number) => void)[] } | null = null;
	private pickBuf: GPUBuffer | null = null;
	private picking = false;
	private g0: GPUBindGroup;
	/**
	 * The grass where a body goes through it (trample.ts): the bodies' capsules (group 0, binding 7), each rooted
	 * plant's bend and memory (binding 8, two vec4s each; the first `trN` instances), and the compute pass's own groups.
	 */
	private trample = new Trample();
	private capsBuf: GPUBuffer;
	private trBuf: GPUBuffer;
	private trN: number;
	private g0T: GPUBindGroup;
	private gT: GPUBindGroup;
	/** The air round the solids (flow.ts): the flow (A), what is solid (B), and the lee for the wind now (C). */
	private air: Air;
	private leeTex: GPUTexture;
	private leeDir = Number.NaN;
	private gScene: GPUBindGroup;
	private gCompose: GPUBindGroup | null = null;
	private gPresent: GPUBindGroup | null = null;
	private iw = 0;
	private ih = 0;
	private sunProj: M4;
	private lastSunX = Number.NaN;
	private lastSunY = Number.NaN;
	private lastSunZ = Number.NaN;
	private lastYaw = Number.NaN;
	private lastPitch = Number.NaN;
	private camAxes: { right: V3; up: V3; fwd: V3 } = cameraAxes(0, 0);
	private query: GPUQuerySet | null = null;
	private queryBuf: GPUBuffer | null = null;
	private queryRead: GPUBuffer | null = null;
	private reading = false;
	/** GPU milliseconds of the last frames measured (only where the browser gives timestamps). */
	gpuMs: number[] = [];
	/**
	 * Whether the picture goes above white: 'on' when the canvas took the extended range (`create`). 'map' shows where
	 * it would, in magenta; 'sim' shows the whole picture dimmed so that white is the brightest lift (both for screens
	 * and captures that cannot show it). Set it to 'off' when the window moves to a screen without the range.
	 */
	hdr: Hdr = 'off';
	/** The canvas's colours: 'display-p3' where the screen has that gamut and the canvas took it with the range (`create`). */
	space: PredefinedColorSpace = 'srgb';
	/** Read the next frame back as it went to the canvas (`peak`): for scripts/hero-hdr-check.ts, never in the page. */
	grabNext = false;
	/** The read of the frame `grabNext` asked for. */
	peak: Promise<Peak> | null = null;
	private format: GPUTextureFormat = 'bgra8unorm';
	lost = false;

	private constructor(
		private device: GPUDevice,
		private ctx: GPUCanvasContext,
		private model: Model,
		private pipes: Pipes,
		timing: boolean,
	) {
		const d = device;
		const B = GPUBufferUsage;
		this.uBuf = d.createBuffer({ size: U_FLOATS * 4, usage: B.UNIFORM | B.COPY_DST });
		this.uBufM = d.createBuffer({ size: U_FLOATS * 4, usage: B.UNIFORM | B.COPY_DST });
		const mk = (data: ArrayBufferView, usage: number) => {
			const b = d.createBuffer({ size: Math.max(16, Math.ceil(data.byteLength / 4) * 4), usage: usage | B.COPY_DST });
			d.queue.writeBuffer(b, 0, data.buffer, data.byteOffset, data.byteLength);
			return b;
		};
		this.vBuf = mk(model.vertices, B.VERTEX);
		this.iBuf = mk(model.indices, B.INDEX);
		this.pvBuf = mk(model.plantVerts, B.VERTEX);
		this.piBuf = mk(model.plantInst, B.VERTEX | B.STORAGE);
		this.quadBuf = mk(new Float32Array([-1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, 1]), B.VERTEX);
		this.cardBuf = mk(model.cards, B.VERTEX);
		this.nCards = model.cards.length / 12;
		this.dynBuf = d.createBuffer({ size: MAX_DYN_CARDS * 48, usage: B.VERTEX | B.COPY_DST });
		const T = GPUTextureUsage;
		this.shadowTex = d.createTexture({ size: [SHADOW_SIZE, SHADOW_SIZE], format: 'depth32float', usage: T.RENDER_ATTACHMENT | T.TEXTURE_BINDING });
		this.shadowView = this.shadowTex.createView();
		this.nearestSamp = d.createSampler({ magFilter: 'nearest', minFilter: 'nearest' });
		const aw = model.atlas.width;
		const ah = model.atlas.height;
		this.atlasTex = d.createTexture({ size: [aw, ah], format: 'rgba8unorm', usage: T.TEXTURE_BINDING | T.COPY_DST | T.RENDER_ATTACHMENT });
		d.queue.copyExternalImageToTexture({ source: model.atlas }, { texture: this.atlasTex }, [aw, ah]);
		this.air = model.air ?? solveAir();
		const tex = (n: number, data: Uint8Array) => {
			const t = d.createTexture({ size: [n, n], format: 'rgba8unorm', usage: T.TEXTURE_BINDING | T.COPY_DST });
			d.queue.writeTexture({ texture: t }, data, { bytesPerRow: n * 4 }, [n, n]);
			return t;
		};
		const flowTex = tex(AIR_N, this.air.flow);
		const solidTex = tex(SOLID_N, this.air.solid);
		const tallTex = tex(SOLID_N, this.air.tallFoot);
		this.leeTex = tex(AIR_N, new Uint8Array(AIR_N * AIR_N * 4));
		this.ropes = new Ropes(model.strands, model.ivySolids);
		this.nodeBuf = d.createBuffer({ size: this.ropes.out.byteLength, usage: B.STORAGE | B.COPY_DST });
		// (The rooted plants are the instances before the first that is not: plants.ts lays them first.)
		let trN = 0;
		for (let i = 0; i < model.plantInst.length / 12; i++) if (model.plantInst[i * 12 + 7] < 0.5) trN = i + 1;
		this.trN = trN;
		this.capsBuf = d.createBuffer({ size: TRAMPLE_FLOATS * 4, usage: B.STORAGE | B.COPY_DST });
		this.trBuf = d.createBuffer({ size: Math.max(1, trN) * 32, usage: B.STORAGE | B.COPY_SRC });
		const airSamp = d.createSampler({ magFilter: 'linear', minFilter: 'linear', addressModeU: 'clamp-to-edge', addressModeV: 'clamp-to-edge' });
		const g0 = (buffer: GPUBuffer, trample = true) =>
			d.createBindGroup({
				layout: trample ? pipes.l0 : pipes.l0T,
				entries: [
					{ binding: 0, resource: { buffer } },
					{ binding: 1, resource: flowTex.createView() },
					{ binding: 2, resource: solidTex.createView() },
					{ binding: 3, resource: this.leeTex.createView() },
					{ binding: 4, resource: airSamp },
					{ binding: 5, resource: { buffer: this.nodeBuf } },
					{ binding: 6, resource: tallTex.createView() },
					{ binding: 7, resource: { buffer: this.capsBuf } },
					...(trample ? [{ binding: 8, resource: { buffer: this.trBuf } }] : []),
				],
			});
		this.g0 = g0(this.uBuf);
		this.g0M = g0(this.uBufM);
		// (The compute pass writes the bends, so its group 0 leaves them out.)
		this.g0T = g0(this.uBuf, false);
		this.gT = d.createBindGroup({
			layout: pipes.lT,
			entries: [
				{ binding: 0, resource: { buffer: this.piBuf } },
				{ binding: 1, resource: { buffer: this.trBuf } },
			],
		});
		this.gScene = d.createBindGroup({
			layout: pipes.lScene,
			entries: [
				{ binding: 0, resource: this.shadowView },
				{ binding: 1, resource: d.createSampler({ compare: 'less', magFilter: 'linear', minFilter: 'linear' }) },
				{ binding: 2, resource: this.atlasTex.createView() },
				{ binding: 3, resource: d.createSampler({ magFilter: 'linear', minFilter: 'linear' }) },
			],
		});
		// Static uniform fields populated once instead of every frame.
		this.uni[U.fire] = model.fire[0];
		this.uni[U.fire + 1] = model.fire[1];
		this.uni[U.fire + 2] = model.fire[2];
		this.uni[U.fire + 3] = 0;
		if (model.roof) this.uni.set(model.roof, U.roof);
		this.sunProj = this.fitSun(SUN);
		this.lastSunX = SUN[0];
		this.lastSunY = SUN[1];
		this.lastSunZ = SUN[2];
		if (timing && d.features.has('timestamp-query')) {
			this.query = d.createQuerySet({ type: 'timestamp', count: 2 });
			this.queryBuf = d.createBuffer({ size: 16, usage: B.QUERY_RESOLVE | B.COPY_SRC });
			this.queryRead = d.createBuffer({ size: 16, usage: B.MAP_READ | B.COPY_DST });
		}
		device.lost.then(() => {
			this.lost = true;
		});
	}

	/** A renderer on `canvas` for `model`, or the reason there is none. */
	/** `plant`: an edit to every module's source, for a check's planted bug (scripts/hero-trample-check.ts --plant). */
	// (`model` may still be coming: the adapter, the device and the pipelines are asked for first, and wait for it only at the end.)
	static async create(canvas: HTMLCanvasElement, model: Model | Promise<Model>, timing = false, hdr: Hdr = 'off', plant?: (wgsl: string) => string): Promise<Engine | string> {
		if (!('gpu' in navigator) || !navigator.gpu) return 'no WebGPU';
		const adapter = await navigator.gpu.requestAdapter({ powerPreference: 'high-performance' }).catch(() => null);
		if (!adapter) return 'no WebGPU adapter';
		const wantTime = timing && adapter.features.has('timestamp-query');
		const device = await adapter.requestDevice({ requiredFeatures: wantTime ? ['timestamp-query'] : [] }).catch(() => null);
		if (!device) return 'no WebGPU device';
		const ctx = canvas.getContext('webgpu');
		if (!ctx) return 'no WebGPU canvas';
		// A screen with headroom above white gets a float canvas that is not clamped to it (`toneMapping: { mode:
		// 'extended' }`, WebGPU spec GPUCanvasToneMappingMode: Chrome 129 and later; Safari behind its WebGPU HDR
		// setting). It is used only when `getConfiguration()` (Chrome 131) says the mode was kept: a browser that drops
		// it, or has no way to say, gets the plain canvas, where a lift would only clip the fire's colour to white.
		// Everything up to white is the same numbers either way, sRGB-encoded (the canvas's 'srgb' is extended sRGB
		// above 1, measured: 0.5 there reads back 128 in a 2D canvas, as 0.5 does on the plain one): only what
		// `presentF` lifts goes above. A screen with the P3 gamut gets a 'display-p3' canvas, if it is kept, and
		// presentF turns the picture's sRGB into P3's numbers for it (the same colours; the room above white is P3's).
		// This is the one place the canvas is chosen; a screen or browser without any of it gets the plain canvas and
		// the same picture, clipped at white.
		let format = navigator.gpu.getPreferredCanvasFormat();
		let space: PredefinedColorSpace = 'srgb';
		let bright = false;
		const usage = GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.COPY_SRC;
		if (hdr === 'on') {
			const spaces: PredefinedColorSpace[] = matchMedia('(color-gamut: p3)').matches ? ['display-p3', 'srgb'] : ['srgb'];
			for (const colorSpace of spaces) {
				try {
					ctx.configure({ device, format: 'rgba16float', usage, alphaMode: 'premultiplied', colorSpace, toneMapping: { mode: 'extended' } });
					const got = ctx.getConfiguration?.();
					bright = got?.toneMapping?.mode === 'extended' && got.colorSpace === colorSpace;
				} catch {
					bright = false;
				}
				if (bright) {
					space = colorSpace;
					break;
				}
			}
		}
		if (bright) format = 'rgba16float';
		else ctx.configure({ device, format, usage, alphaMode: 'premultiplied' });
		device.pushErrorScope('validation');
		const pipes = await pipelines(device, format, space === 'display-p3', plant);
		const made = await Promise.resolve(model).catch((e: unknown) => `no model: ${String(e)}`);
		if (typeof made === 'string') {
			device.destroy();
			return made;
		}
		const engine = new Engine(device, ctx, made, pipes, timing);
		engine.hdr = hdr === 'on' ? (bright ? 'on' : 'off') : hdr;
		engine.space = space;
		engine.format = format;
		const err = await device.popErrorScope();
		if (err) {
			console.error('hero: pipeline error', err.message);
			device.destroy();
			return `WebGPU error: ${err.message}`;
		}
		return engine;
	}

	/** The internal targets, at `w` x `h`. */
	private targets(w: number, h: number) {
		if (w === this.iw && h === this.ih) return;
		const d = this.device;
		for (const t of [this.col, this.mark, this.depth, this.comp, this.sel, this.mirCol, this.mirMark, this.mirDepth]) t?.destroy();
		const T = GPUTextureUsage;
		const mk = (format: GPUTextureFormat) => d.createTexture({ size: [w, h], format, usage: T.RENDER_ATTACHMENT | T.TEXTURE_BINDING | T.COPY_SRC });
		this.col = mk('rgba8unorm');
		this.colView = this.col.createView();
		// (rgba16float: its w is the outline id plus 256 times the WHO, whole numbers: SCENE `markOf`.)
		this.mark = mk(MARK_FORMAT);
		this.markView = this.mark.createView();
		this.depth = mk('depth32float');
		this.depthView = this.depth.createView();
		this.comp = mk('rgba8unorm');
		this.compView = this.comp.createView();
		this.sel = mk('r8unorm');
		this.selView = this.sel.createView();
		// The mirror image: the same size, so a pixel of it is a pixel of the water.
		this.mirCol = mk('rgba8unorm');
		this.mirColView = this.mirCol.createView();
		this.mirMark = mk(MARK_FORMAT);
		this.mirMarkView = this.mirMark.createView();
		this.mirDepth = mk('depth32float');
		this.mirDepthView = this.mirDepth.createView();
		this.iw = w;
		this.ih = h;
		this.gCompose = d.createBindGroup({
			layout: this.pipes.lCompose,
			entries: [
				{ binding: 0, resource: this.colView },
				{ binding: 1, resource: this.markView },
				{ binding: 2, resource: this.depthView },
				{ binding: 3, resource: this.mirColView },
				{ binding: 4, resource: this.selView },
			],
		});
		this.gPresent = d.createBindGroup({
			layout: this.pipes.lPresent,
			entries: [
				{ binding: 0, resource: this.compView },
				{ binding: 1, resource: this.nearestSamp },
			],
		});
	}

	/** The light's view of the model, for the shadow map: worked out again only when the light has moved. */
	private fitSun(sun: V3): M4 {
		const sf: V3 = [-sun[0], -sun[1], -sun[2]];
		const sr = norm(cross(sf, [0, 1, 0]));
		const su = cross(sr, sf);
		const { centre, radius } = this.model;
		return ortho(centre, sr, su, sf, radius, radius, radius * 1.6);
	}

	/** Whether the wind has turned far enough since the lee was last worked out that `fill` works it out again. */
	private leeTurns(w: Weather): boolean {
		return !(Math.abs(Math.atan2(w.windDir[1], w.windDir[0]) - this.leeDir) < TURN);
	}
	/** The uniform block for a frame (`render`'s, and a probe's): into `this.uni`. Says whether the mirror pass is drawn. */
	private fill(view: View, f: Frame, env: Env, internal: [number, number]): boolean {
		const [iw, ih] = internal;
		const u = this.uni;
		if (view.yaw !== this.lastYaw || view.pitch !== this.lastPitch) {
			this.camAxes = cameraAxes(view.yaw, view.pitch);
			this.lastYaw = view.yaw;
			this.lastPitch = view.pitch;
		}
		const { right, up, fwd } = this.camAxes;
		const halfW = (view.halfH * iw) / ih;
		u.set(ortho(view.centre, right, up, fwd, halfW, view.halfH, DEPTH_RANGE), U.viewProj);
		if (env.sun[0] !== this.lastSunX || env.sun[1] !== this.lastSunY || env.sun[2] !== this.lastSunZ) {
			this.sunProj = this.fitSun(env.sun);
			this.lastSunX = env.sun[0];
			this.lastSunY = env.sun[1];
			this.lastSunZ = env.sun[2];
		}
		u.set(this.sunProj, U.sunProj);
		u[U.camRight] = right[0];
		u[U.camRight + 1] = right[1];
		u[U.camRight + 2] = right[2];
		u[U.camRight + 3] = (2 * view.halfH) / ih;
		u[U.camUp] = up[0];
		u[U.camUp + 1] = up[1];
		u[U.camUp + 2] = up[2];
		u[U.camUp + 3] = view.grid?.[0] ?? 0;
		u[U.camFwd] = fwd[0];
		u[U.camFwd + 1] = fwd[1];
		u[U.camFwd + 2] = fwd[2];
		u[U.camFwd + 3] = DEPTH_RANGE;
		u[U.camPos] = view.centre[0];
		u[U.camPos + 1] = view.centre[1];
		u[U.camPos + 2] = view.centre[2];
		u[U.camPos + 3] = view.grid?.[1] ?? 0;
		u[U.sunDir] = env.sun[0];
		u[U.sunDir + 1] = env.sun[1];
		u[U.sunDir + 2] = env.sun[2];
		u[U.sunDir + 3] = f.time;
		// (sunCol.w: how near the stroke whose bolt is drawn, 1 overhead to 0 at BOLT_FAR, for its size. skyCol.w: how
		// bright the cloud is lit from inside by a stroke at any distance, 0..1: sheet lightning, and the far wood's
		// glow and the pools' under a near one.)
		const w = env.weather;
		const stk = w.strike;
		u[U.sunCol] = env.sunCol[0];
		u[U.sunCol + 1] = env.sunCol[1];
		u[U.sunCol + 2] = env.sunCol[2];
		u[U.sunCol + 3] = stk ? 1 - Math.min(1, Math.max(0, (stk.distance - 300) / (BOLT_FAR - 300))) : 0;
		u[U.skyCol] = env.up[0];
		u[U.skyCol + 1] = env.up[1];
		u[U.skyCol + 2] = env.up[2];
		u[U.skyCol + 3] = Math.min(1, w.flash * 2.4);
		u[U.gndCol] = env.down[0];
		u[U.gndCol + 1] = env.down[1];
		u[U.gndCol + 2] = env.down[2];
		u[U.gndCol + 3] = this.model.water;
		u[U.wind] = w.windDir[0];
		u[U.wind + 1] = w.windDir[1];
		u[U.wind + 2] = f.wind * w.wind;
		u[U.wind + 3] = w.windTurn ?? -1;
		// (The lee follows the wind's direction, which drifts slowly: worked out again when it has turned TURN.)
		if (this.leeTurns(w)) {
			this.leeDir = Math.atan2(w.windDir[1], w.windDir[0]);
			this.device.queue.writeTexture({ texture: this.leeTex }, shelterFor(this.air, w.windDir), { bytesPerRow: AIR_N * 4 }, [AIR_N, AIR_N]);
		}
		// The ivy's strands, swung by the same wind (written to the GPU by the caller: render, or probe frame by frame).
		const r0 = performance.now();
		this.ropes.at(f.time, { dir: w.windDir, wind: f.wind * w.wind, lee: this.strandLee });
		this.ropeMs = performance.now() - r0;
		this.onRopes?.(this.ropes, f.time);
		// The weather and the hour as a mood (composeF): how cold and heavy (a storm), how much relief (the light back
		// after rain, the ground still wet and shining), how hushed (fog), how dark.
		u[U.mood] = w.gloom;
		u[U.mood + 1] = Math.min(1, 0.8 * w.mist + 0.6 * w.wet * (1 - w.cloud) * (1 - Math.min(1, 4 * w.rain)));
		u[U.mood + 2] = w.fog;
		u[U.mood + 3] = env.night;
		// (wx.x above 1: the sky opening after a near crack, Weather.pour; dropsOf reads it, all else clamps at 1.)
		u[U.wx] = w.rain * (1 + 0.35 * w.pour);
		u[U.wx + 1] = w.wet;
		u[U.wx + 2] = w.pool;
		u[U.wx + 3] = Math.min(1, w.fog + 0.5 * w.mist);
		// (Two of the pad's hollows never dry, so there is always water to mirror in.)
		// The mirror image costs a second pass: it is drawn only while the stone is wet, and eased in (wx2.w) from the
		// plain water (sky and lamps) the two hollows that never dry show in fair weather.
		const wetness = Math.max(w.wet, w.pool, w.rain);
		const fade = this.model.mirror ? Math.min(1, Math.max(0, (wetness - 0.02) / 0.25)) : 0;
		const mirror = fade > 0;
		u[U.wx2] = w.mist;
		u[U.wx2 + 1] = env.cloudTravel;
		u[U.wx2 + 2] = w.cloud;
		u[U.wx2 + 3] = fade;
		u[U.ptr] = f.pointer[0];
		u[U.ptr + 1] = f.pointer[1];
		u[U.ptr + 2] = f.pointer[2];
		u[U.ptr + 3] = f.push;
		u[U.res] = iw;
		u[U.res + 1] = ih;
		u[U.res + 2] = 1 / iw;
		u[U.res + 3] = 1 / ih;
		const q = view.quiet;
		if (q) {
			u[U.quiet] = q[0];
			u[U.quiet + 1] = q[1];
			u[U.quiet + 2] = q[2];
			u[U.quiet + 3] = q[3];
		} else {
			u[U.quiet] = 0;
			u[U.quiet + 1] = 0;
			u[U.quiet + 2] = 1;
			u[U.quiet + 3] = 2;
		}
		for (let i = 0; i < 2; i++) {
			const sp = f.spin?.[i];
			const o = U.spin + i * 4;
			u[o] = sp ? sp[0] : 0;
			u[o + 1] = sp ? sp[1] : 0;
			u[o + 2] = sp ? sp[2] : 0.1;
			u[o + 3] = 0;
		}
		// (w: a near stroke's light now, for the little that a flash is lifted above white and the wet ground's glints.)
		const near = stk ? w.flash * (1 - Math.min(1, Math.max(0, (stk.distance - 700) / 2500))) : 0;
		u[U.hdr] = this.hdr === 'on' ? 1 : 0;
		u[U.hdr + 1] = this.hdr === 'map' ? 1 : this.hdr === 'sim' ? 2 : 0;
		u[U.hdr + 2] = 0;
		u[U.hdr + 3] = near;
		u[U.misc] = f.scroll;
		u[U.misc + 1] = f.typed;
		u[U.misc + 2] = (2 * this.model.radius) / SHADOW_SIZE;
		u[U.misc + 3] = 0.5;
		u[U.shade] = view.shadow[0];
		u[U.shade + 1] = env.shafts;
		u[U.shade + 2] = view.shadow[1];
		u[U.shade + 3] = view.shadow[2];
		u[U.hover] = env.hover;
		u[U.hover + 1] = this.plantSel ? 1 : 0;
		u[U.hover + 2] = this.inkOff ? 1 : 0;
		u[U.hover + 3] = 0;
		// The bolt (composeF): how bright its channel is now, its shape (a number from the stroke), and where across the
		// picture it stands (`boltPlace`).
		if (stk && w.bolt > 0) {
			const place = boltPlace(stk.bearing, view.yaw, view.pitch);
			u[U.hoverR] = w.bolt * place.face;
			u[U.hoverR + 1] = (stk.at * 0.6180339887) % 1;
			u[U.hoverR + 2] = place.x;
		} else {
			u[U.hoverR] = 0;
			u[U.hoverR + 1] = stk ? (stk.at * 0.6180339887) % 1 : 0;
			u[U.hoverR + 2] = 0;
		}
		u[U.hoverR + 3] = w.petals;
		for (let i = 0; i < 16; i++) u[U.lit + i] = f.lit[i] ?? 0;
		for (let i = 0; i < 6; i++) {
			const r = f.rings?.[i];
			const o = U.rings + i * 4;
			if (r) {
				u[o] = r[0];
				u[o + 1] = r[1];
				u[o + 2] = r[2];
				u[o + 3] = r[3];
			} else {
				u[o] = 0;
				u[o + 1] = 0;
				u[o + 2] = 0;
				u[o + 3] = 0;
			}
		}
		for (let i = 0; i < 2; i++) {
			const wk = f.walkers?.[i];
			const o = U.walk + i * 4;
			if (wk) {
				u[o] = wk[0];
				u[o + 1] = wk[1];
				u[o + 2] = wk[2];
				u[o + 3] = wk[3];
			} else {
				u[o] = 0;
				u[o + 1] = 0;
				u[o + 2] = 0;
				u[o + 3] = -100;
			}
		}
		u.set(f.prints ?? NO_PRINTS, U.prints);
		for (let i = 0; i < MAX_LIGHTS; i++) {
			const L = f.lights[i];
			const o = U.lights + i * 8;
			if (L) {
				u[o] = L.pos[0];
				u[o + 1] = L.pos[1];
				u[o + 2] = L.pos[2];
				u[o + 3] = L.radius;
				u[o + 4] = L.col[0];
				u[o + 5] = L.col[1];
				u[o + 6] = L.col[2];
				u[o + 7] = 0;
			} else {
				u[o] = 0;
				u[o + 1] = -100;
				u[o + 2] = 0;
				u[o + 3] = 0.001;
				u[o + 4] = 0;
				u[o + 5] = 0;
				u[o + 6] = 0;
				u[o + 7] = 0;
			}
		}
		for (let i = 0; i < BONES; i++) {
			const b = f.bones[i];
			u.set(b ?? IDENT_M4, U.bones + i * 16);
		}
		return mirror;
	}

	/**
	 * Draws one frame into the canvas at its current size. `f` is what the story moves, `env` the hour and weather. `internal`: the size the scene is drawn at before it is
	 * filtered down (the canvas's own size, or more).
	 */
	/** Copies the canvas's texture as shown into a buffer (`grabNext`); the returned call reads it once the copy is done. */
	private grabOf(enc: GPUCommandEncoder, tex: GPUTexture): () => Promise<Peak> {
		const half = this.format === 'rgba16float';
		const px = half ? 8 : 4;
		const bpr = Math.ceil((tex.width * px) / 256) * 256;
		const buf = this.device.createBuffer({ size: bpr * tex.height, usage: GPUBufferUsage.COPY_DST | GPUBufferUsage.MAP_READ });
		enc.copyTextureToBuffer({ texture: tex }, { buffer: buf, bytesPerRow: bpr }, [tex.width, tex.height]);
		return async () => {
			await buf.mapAsync(GPUMapMode.READ);
			const raw = buf.getMappedRange();
			let max = 0;
			let over = 0;
			for (let y = 0; y < tex.height; y++) {
				for (let x = 0; x < tex.width; x++) {
					let m = 0;
					for (let c = 0; c < 3; c++) {
						const v = half ? f16(new DataView(raw).getUint16(y * bpr + x * 8 + c * 2, true)) : new Uint8Array(raw)[y * bpr + x * 4 + c] / 255;
						m = Math.max(m, v);
					}
					max = Math.max(max, m);
					if (m > 1.0001) over++;
				}
			}
			buf.unmap();
			buf.destroy();
			return { max, over: over / (tex.width * tex.height), space: this.space, format: this.format };
		};
	}

	render(view: View, f: Frame, env: Env, internal: [number, number]) {
		if (this.lost) return;
		const d = this.device;
		const [iw, ih] = internal;
		this.targets(iw, ih);
		const mirror = this.fill(view, f, env, internal);
		const u = this.uni;
		const w = env.weather;
		d.queue.writeBuffer(this.uBuf, 0, u);
		d.queue.writeBuffer(this.nodeBuf, 0, this.ropes.out);
		if (mirror) {
			u[U.fire + 3] = 1;
			d.queue.writeBuffer(this.uBufM, 0, u);
			u[U.fire + 3] = 0;
		}
		const nDyn = Math.min(MAX_DYN_CARDS, f.cards.length / 12);
		if (nDyn > 0) d.queue.writeBuffer(this.dynBuf, 0, f.cards.buffer, f.cards.byteOffset, nDyn * 48);
		d.queue.writeBuffer(this.capsBuf, 0, this.trample.frame(f.bones, f.time));

		const enc = d.createCommandEncoder();
		const p = this.pipes;
		const m = this.model;
		const timed = this.query && !this.reading;
		// The rooted plants bent out of the bodies, and what they remember stepped (trample.ts): before anything draws them.
		this.trampleStep(enc);
		{
			const pass = enc.beginRenderPass({
				colorAttachments: [],
				depthStencilAttachment: { view: this.shadowView, depthClearValue: 1, depthLoadOp: 'clear', depthStoreOp: 'store' },
				...(timed ? { timestampWrites: { querySet: this.query!, beginningOfPassWriteIndex: 0 } } : {}),
			});
			pass.setBindGroup(0, this.g0);
			pass.setPipeline(p.shadowSolid);
			pass.setVertexBuffer(0, this.vBuf);
			pass.setIndexBuffer(this.iBuf, 'uint32');
			pass.drawIndexed(m.indices.length);
			pass.setPipeline(p.shadowPlant);
			pass.setVertexBuffer(0, this.pvBuf);
			pass.setVertexBuffer(1, this.piBuf);
			for (const dr of m.plantDraws) if (dr.shadow && dr.n > 0) pass.draw(dr.count, dr.n, dr.first, dr.inst);
			pass.end();
		}
		if (mirror) {
			// The scene as the water mirrors it: the same draws with the world turned over about the water's plane
			// (the shaders do it, `clipOf`), into its own targets. No grass; the shadow map is the one just drawn.
			// Only the part of the picture where water or wet stone can show it is drawn.
			let x0 = iw, y0 = ih, x1 = 0, y1 = 0;
			const vp = u.subarray(U.viewProj, U.viewProj + 16);
			for (const [x, z] of m.mirrored(w.pool, w.wet)) {
				const cx = vp[0] * x + vp[4] * m.water + vp[8] * z + vp[12];
				const cy = vp[1] * x + vp[5] * m.water + vp[9] * z + vp[13];
				const px = (cx * 0.5 + 0.5) * iw;
				const py = (0.5 - cy * 0.5) * ih;
				x0 = Math.min(x0, px); x1 = Math.max(x1, px); y0 = Math.min(y0, py); y1 = Math.max(y1, py);
			}
			x0 = Math.max(0, Math.floor(x0) - 6); y0 = Math.max(0, Math.floor(y0) - 6);
			x1 = Math.min(iw, Math.ceil(x1) + 6); y1 = Math.min(ih, Math.ceil(y1) + 6);
			const pass = enc.beginRenderPass({
				colorAttachments: [
					{ view: this.mirColView!, clearValue: [0, 0, 0, 0], loadOp: 'clear', storeOp: 'store' },
					{ view: this.mirMarkView!, clearValue: [0.5, 0.5, 0, 0], loadOp: 'clear', storeOp: 'discard' },
				],
				depthStencilAttachment: { view: this.mirDepthView!, depthClearValue: 1, depthLoadOp: 'clear', depthStoreOp: 'discard' },
			});
			pass.setScissorRect(x0, y0, Math.max(1, x1 - x0), Math.max(1, y1 - y0));
			pass.setBindGroup(0, this.g0M);
			pass.setBindGroup(1, this.gScene);
			pass.setPipeline(p.solid);
			pass.setVertexBuffer(0, this.vBuf);
			pass.setIndexBuffer(this.iBuf, 'uint32');
			pass.drawIndexed(m.indices.length);
			pass.setPipeline(p.plant);
			pass.setVertexBuffer(0, this.pvBuf);
			pass.setVertexBuffer(1, this.piBuf);
			for (const dr of m.plantDraws) if (dr.n > 0 && !dr.hidden && !dr.low) pass.draw(dr.count, dr.n, dr.first, dr.inst);
			pass.setPipeline(p.card);
			pass.setVertexBuffer(0, this.quadBuf);
			if (this.nCards > 0) {
				pass.setVertexBuffer(1, this.cardBuf);
				pass.draw(6, this.nCards);
			}
			if (nDyn > 0) {
				pass.setVertexBuffer(1, this.dynBuf);
				pass.draw(6, nDyn);
			}
			pass.end();
		}
		{
			const pass = enc.beginRenderPass({
				colorAttachments: [
					{ view: this.colView!, clearValue: [0.09, 0.19, 0.17, 1], loadOp: 'clear', storeOp: 'store' },
					{ view: this.markView!, clearValue: [0.5, 0.5, 0, 0], loadOp: 'clear', storeOp: 'store' },
				],
				depthStencilAttachment: { view: this.depthView!, depthClearValue: 1, depthLoadOp: 'clear', depthStoreOp: 'store' },
			});
			pass.setBindGroup(0, this.g0);
			pass.setBindGroup(1, this.gScene);
			pass.setPipeline(p.solid);
			pass.setVertexBuffer(0, this.vBuf);
			pass.setIndexBuffer(this.iBuf, 'uint32');
			pass.drawIndexed(m.indices.length);
			pass.setPipeline(p.plant);
			pass.setVertexBuffer(0, this.pvBuf);
			pass.setVertexBuffer(1, this.piBuf);
			for (const dr of m.plantDraws) if (dr.n > 0 && !dr.hidden) pass.draw(dr.count, dr.n, dr.first, dr.inst);
			pass.setPipeline(p.card);
			pass.setVertexBuffer(0, this.quadBuf);
			if (this.nCards > 0) {
				pass.setVertexBuffer(1, this.cardBuf);
				pass.draw(6, this.nCards);
			}
			if (nDyn > 0) {
				pass.setVertexBuffer(1, this.dynBuf);
				pass.draw(6, nDyn);
			}
			pass.end();
		}
		if (env.hover > 0) {
			// The thing under the pointer alone, whole: compose draws its outline round this (SCENE `selV`).
			const pass = enc.beginRenderPass({ colorAttachments: [{ view: this.selView!, clearValue: [0, 0, 0, 0], loadOp: 'clear', storeOp: 'store' }] });
			pass.setPipeline(p.sel);
			pass.setBindGroup(0, this.g0);
			pass.setVertexBuffer(0, this.vBuf);
			pass.setIndexBuffer(this.iBuf, 'uint32');
			pass.drawIndexed(m.indices.length);
			pass.end();
		}
		const ask = this.picking ? null : this.pickAsk;
		if (ask) {
			// What is under a canvas pixel, read from this frame's mark target: the 5 x 5 art pixels round it.
			const [side, sx, sy] = view.shadow;
			const cx = Math.floor((ask.x + sx) / side);
			const cy = Math.floor((ask.y + sy) / side);
			const ox = Math.min(Math.max(0, cx - 2), Math.max(0, iw - PICK));
			const oy = Math.min(Math.max(0, cy - 2), Math.max(0, ih - PICK));
			this.pickBuf ??= d.createBuffer({ size: 256 * PICK, usage: GPUBufferUsage.MAP_READ | GPUBufferUsage.COPY_DST });
			enc.copyTextureToBuffer({ texture: this.mark!, origin: [ox, oy] }, { buffer: this.pickBuf, bytesPerRow: 256 }, [Math.min(PICK, iw), Math.min(PICK, ih)]);
			this.pickAsk = null;
			this.picking = true;
			this.pickAt = { ox, oy, cx, cy, wait: ask.wait };
		}
		{
			const pass = enc.beginRenderPass({ colorAttachments: [{ view: this.compView!, clearValue: [0, 0, 0, 0], loadOp: 'clear', storeOp: 'store' }] });
			pass.setPipeline(p.compose);
			pass.setBindGroup(0, this.g0);
			pass.setBindGroup(1, this.gCompose!);
			pass.draw(3);
			pass.end();
		}
		const shownTex = this.ctx.getCurrentTexture();
		{
			const pass = enc.beginRenderPass({
				colorAttachments: [{ view: shownTex.createView(), clearValue: [0, 0, 0, 0], loadOp: 'clear', storeOp: 'store' }],
				...(timed ? { timestampWrites: { querySet: this.query!, endOfPassWriteIndex: 1 } } : {}),
			});
			pass.setPipeline(p.present);
			pass.setBindGroup(0, this.g0);
			pass.setBindGroup(1, this.gPresent!);
			pass.draw(3);
			pass.end();
		}
		if (timed) {
			enc.resolveQuerySet(this.query!, 0, 2, this.queryBuf!, 0);
			enc.copyBufferToBuffer(this.queryBuf!, 0, this.queryRead!, 0, 16);
		}
		const grab = this.grabNext ? this.grabOf(enc, shownTex) : null;
		this.grabNext = false;
		d.queue.submit([enc.finish()]);
		if (grab) this.peak = grab();
		if (this.pickAt) this.readPick();
		if (timed) {
			this.reading = true;
			const rb = this.queryRead!;
			rb.mapAsync(GPUMapMode.READ).then(
				() => {
					const t = new BigInt64Array(rb.getMappedRange());
					const ms = Number(t[1] - t[0]) / 1e6;
					rb.unmap();
					if (ms > 0 && ms < 1000) {
						this.gpuMs.push(ms);
						if (this.gpuMs.length > 240) this.gpuMs.shift();
					}
					this.reading = false;
				},
				() => {
					this.reading = false;
				},
			);
		}
	}

	private probes = new Map<string, GPUComputePipeline>();
	private trSame?: GPUComputePipeline;
	/**
	 * Asks the shader itself where things are: runs `kernel`, a compute entry point `probe` written over the scene's
	 * own functions (SCENE: COMMON, the wind, the cards' motion), once for each of `frames` with the uniform block
	 * `render` would set for it and group 0 as the scene sees it. `kernel` writes to
	 * `out: array<vec4f>` (group 2, declared for it): each frame gets `per` of them (a multiple of 16), from
	 * `out[0]`, and `groups` workgroups are dispatched. Used by the checks (scripts/hero-rain-check.ts,
	 * hero-air-check.ts), so what they assert is what the page draws and not a copy of it. `patch` changes the probe's
	 * copy of the scene's source: a check's planted bug. `input`, if given, is `cards: array<vec4f>` (group 2,
	 * binding 1, read only): what the kernel is to ask about (instances, three vec4s each).
	 */
	/** The trample pass (trample.ts): the rooted plants' bends out of the bodies in `capsBuf`, for the frame in `uBuf`. */
	private trampleStep(enc: GPUCommandEncoder) {
		if (this.trN === 0) return;
		const pass = enc.beginComputePass();
		pass.setPipeline(this.pipes.trample);
		pass.setBindGroup(0, this.g0T);
		pass.setBindGroup(1, this.gT);
		pass.dispatchWorkgroups(Math.ceil(this.trN / 64));
		pass.end();
	}
	async probe(frames: { view: View; f: Frame; env: Env; internal: [number, number] }[], kernel: string, groups: [number, number, number], per: number, patch?: (scene: string) => string, input?: Float32Array): Promise<Float32Array> {
		const d = this.device;
		const key = `${patch ? 'planted' : ''}${input ? 'in' : ''}${kernel}`;
		let pipe = this.probes.get(key);
		if (!pipe) {
			const code = `${patch ? patch(SCENE) : SCENE}\n@group(2) @binding(0) var<storage, read_write> out: array<vec4f>;\n${input ? '@group(2) @binding(1) var<storage, read> cards: array<vec4f>;\n' : ''}${kernel}`;
			const module = d.createShaderModule({ label: 'probe', code });
			const info = await module.getCompilationInfo();
			const lines = code.split('\n');
			const errs = info.messages.filter((m) => m.type === 'error').map((m) => `probe:${m.lineNum}:${m.linePos} ${m.message}\n    ${lines[m.lineNum - 1]?.trim()}`);
			if (errs.length) throw new Error(errs.join('\n'));
			const lOut = d.createBindGroupLayout({
				entries: [
					{ binding: 0, visibility: GPUShaderStage.COMPUTE, buffer: { type: 'storage' } },
					...(input ? [{ binding: 1, visibility: GPUShaderStage.COMPUTE, buffer: { type: 'read-only-storage' as const } }] : []),
				],
			});
			const layout = d.createPipelineLayout({ bindGroupLayouts: [this.pipes.l0, d.createBindGroupLayout({ entries: [] }), lOut] });
			pipe = await d.createComputePipelineAsync({ layout, compute: { module, entryPoint: 'probe' } });
			this.probes.set(key, pipe);
		}
		const B = GPUBufferUsage;
		const UB = U_FLOATS * 4;
		const n = frames.length;
		const staging = d.createBuffer({ size: UB * n, usage: B.COPY_SRC | B.COPY_DST });
		const NB = this.ropes.out.byteLength;
		const nodeStaging = d.createBuffer({ size: NB * n, usage: B.COPY_SRC | B.COPY_DST });
		const CB = TRAMPLE_FLOATS * 4;
		const capsStaging = d.createBuffer({ size: CB * n, usage: B.COPY_SRC | B.COPY_DST });
		const outBuf = d.createBuffer({ size: per * 16 * n, usage: B.STORAGE | B.COPY_SRC });
		const read = d.createBuffer({ size: per * 16 * n, usage: B.MAP_READ | B.COPY_DST });
		const empty = d.createBindGroup({ layout: pipe.getBindGroupLayout(1), entries: [] });
		let inBuf: GPUBuffer | null = null;
		if (input) {
			inBuf = d.createBuffer({ size: Math.max(16, input.byteLength), usage: B.STORAGE | B.COPY_DST });
			d.queue.writeBuffer(inBuf, 0, input.buffer, input.byteOffset, input.byteLength);
		}
		// The trample step twice a frame, the second on a twin of the plants' state (what they were, copied before the
		// step), and the two answers compared: any plant they differ on fails the probe, naming the GPU and what each
		// answer did. The step is a function of what it is given; Apple's GPUs once ran it wrong now and then for some
		// lanes (site/README.md, "trample and Apple's GPUs"), a pop at random in one run in five.
		const TS = Math.max(1, this.trN) * 32;
		const was = d.createBuffer({ size: TS, usage: B.STORAGE | B.COPY_DST });
		const twin = d.createBuffer({ size: TS, usage: B.STORAGE | B.COPY_DST });
		const sameN = d.createBuffer({ size: 16, usage: B.STORAGE | B.COPY_SRC });
		const REC = 8 * 7 * 16;
		const sameRec = d.createBuffer({ size: REC, usage: B.STORAGE | B.COPY_SRC });
		const sameRead = d.createBuffer({ size: 16 + REC, usage: B.MAP_READ | B.COPY_DST });
		this.trSame ??= await d.createComputePipelineAsync({ layout: 'auto', compute: { module: d.createShaderModule({ label: 'trample same', code: TRAMPLE_SAME }), entryPoint: 'same' } });
		const same = this.trSame;
		const gTwin = d.createBindGroup({ layout: this.pipes.lT, entries: [{ binding: 0, resource: { buffer: this.piBuf } }, { binding: 1, resource: { buffer: twin } }] });
		const gSame = d.createBindGroup({ layout: same.getBindGroupLayout(0), entries: [was, this.trBuf, twin, sameN, sameRec].map((buffer, binding) => ({ binding, resource: { buffer } })) });
		const groupsT = Math.ceil(this.trN / 64);
		let enc = d.createCommandEncoder();
		for (let i = 0; i < n; i++) {
			const fr = frames[i];
			// (A frame that turns the lee writes its texture on the queue at once: what is encoded so far goes first,
			// so each frame is asked with the lee the page would draw it with.)
			if (i > 0 && this.leeTurns(fr.env.weather)) {
				d.queue.submit([enc.finish()]);
				enc = d.createCommandEncoder();
			}
			this.fill(fr.view, fr.f, fr.env, fr.internal);
			d.queue.writeBuffer(staging, i * UB, this.uni);
			enc.copyBufferToBuffer(staging, i * UB, this.uBuf, 0, UB);
			d.queue.writeBuffer(nodeStaging, i * NB, this.ropes.out);
			enc.copyBufferToBuffer(nodeStaging, i * NB, this.nodeBuf, 0, NB);
			// (The bodies' capsules as that frame has them, and the rooted plants bent out of them as the page bends them:
			// frames asked in a row step what the plants remember, as frames drawn do.)
			d.queue.writeBuffer(capsStaging, i * CB, this.trample.frame(fr.f.bones, fr.f.time));
			enc.copyBufferToBuffer(capsStaging, i * CB, this.capsBuf, 0, CB);
			if (this.trN > 0) {
				enc.copyBufferToBuffer(this.trBuf, 0, was, 0, TS);
				enc.copyBufferToBuffer(this.trBuf, 0, twin, 0, TS);
			}
			this.trampleStep(enc);
			if (this.trN > 0) {
				const tp = enc.beginComputePass();
				tp.setPipeline(this.pipes.trample);
				tp.setBindGroup(0, this.g0T);
				tp.setBindGroup(1, gTwin);
				tp.dispatchWorkgroups(groupsT);
				tp.end();
				const sp = enc.beginComputePass();
				sp.setPipeline(same);
				sp.setBindGroup(0, gSame);
				sp.dispatchWorkgroups(groupsT);
				sp.end();
			}
			const pass = enc.beginComputePass();
			pass.setPipeline(pipe);
			pass.setBindGroup(0, this.g0);
			pass.setBindGroup(1, empty);
			pass.setBindGroup(2, d.createBindGroup({ layout: pipe.getBindGroupLayout(2), entries: [{ binding: 0, resource: { buffer: outBuf, offset: i * per * 16, size: per * 16 } }, ...(inBuf ? [{ binding: 1, resource: { buffer: inBuf } }] : [])] }));
			pass.dispatchWorkgroups(...groups);
			pass.end();
		}
		enc.copyBufferToBuffer(outBuf, 0, read, 0, per * 16 * n);
		enc.copyBufferToBuffer(sameN, 0, sameRead, 0, 16);
		enc.copyBufferToBuffer(sameRec, 0, sameRead, 16, REC);
		d.queue.submit([enc.finish()]);
		await Promise.all([read.mapAsync(GPUMapMode.READ), sameRead.mapAsync(GPUMapMode.READ)]);
		const got = new Float32Array(read.getMappedRange().slice(0));
		read.unmap();
		const differ = new Uint32Array(sameRead.getMappedRange(0, 16).slice(0))[0]!;
		const rec = new Float32Array(sameRead.getMappedRange(16, REC).slice(0));
		sameRead.unmap();
		for (const b of [staging, nodeStaging, capsStaging, outBuf, read, inBuf, was, twin, sameN, sameRec, sameRead]) b?.destroy();
		if (differ) throw new Error(this.trampleDiffers(differ, rec, frames[0]!.f.time, frames[n - 1]!.f.time));
		return got;
	}

	/** What the trample twin found (`probe`): the GPU, how many plants, and for the first few what each answer did. */
	private trampleDiffers(differ: number, rec: Float32Array, t0: number, t1: number): string {
		const info = (this.device as GPUDevice & { adapterInfo?: GPUAdapterInfo }).adapterInfo;
		const gpu = info ? [info.vendor, info.architecture, info.device, info.description].filter(Boolean).join(' ') || 'unnamed' : 'unnamed';
		const v = (o: number) => Array.from(rec.subarray(o, o + 4));
		// (th is the bend, dn its way, mem.z the time it was last solved: changed this frame, a branch of the solve set it.)
		const did = (was1: number[], s0: number[], s1: number[], w0: number[]) =>
			s1[2] === was1[2] ? 'left to its spring (no solve: clear of every body)' : s0[0] === w0[0] && s0[1] === w0[1] ? `solved its own way (held, or pressed further), bend ${s0[2]!.toFixed(3)}` : `solved the body's way (moved), bend ${s0[2]!.toFixed(3)}`;
		const rows = [];
		for (let k = 0; k < Math.min(differ, 8); k++) {
			const o = k * 28;
			const ix = rec[o]!;
			const [w0, w1, a0, a1, b0, b1] = [1, 2, 3, 4, 5, 6].map((j) => v(o + j * 4));
			const kind = (this.model.plantInst[ix * 12 + 11] ?? 1) < 0.7 ? 'fern' : 'blade or stem';
			rows.push(`  plant ${ix} (${kind}), bend before ${w0![2]!.toFixed(3)}: one run ${did(w1!, a0!, a1!, w0!)}; the other ${did(w1!, b0!, b1!, w0!)}`);
		}
		return `trample: the GPU (${gpu}) gave two answers to one step, same state and same bodies, ${differ} times (a plant in a frame) in frames t ${t0.toFixed(2)} to ${t1.toFixed(2)} (trampleStep in trample.wgsl.ts; site/README.md, "trample and Apple's GPUs"):\n${rows.join('\n')}`;
	}

	/** Draw the selection line off the thing (compose reads the selection two art pixels over): the plant of scripts/hero-select-check.ts, which must fail. */
	plantSel = false;
	/** Draw without the ink lines and crease lights (hero-shot --burst --ink draws each frame both ways). */
	inkOff = false;
	private pickAt: { ox: number; oy: number; cx: number; cy: number; wait: ((who: number) => void)[] } | null = null;
	/**
	 * What is drawn at a pixel of the canvas (device pixels from its top left): its WHO (mesh.ts), 0 for nothing.
	 * Read from the next frame drawn, from the same mark target the outline is drawn from, so what the pointer is over
	 * is what gets outlined. The pixel itself, or else the nearest thing within two art pixels of it (a fox's ear,
	 * a needle, is hard to hit exactly). A newer ask before the frame replaces the older; both get its answer.
	 */
	pick(x: number, y: number): Promise<number> {
		return new Promise((done) => {
			const wait = this.pickAsk?.wait ?? [];
			wait.push(done);
			this.pickAsk = { x, y, wait };
		});
	}
	private readPick() {
		const at = this.pickAt!;
		this.pickAt = null;
		const buf = this.pickBuf!;
		const finish = (who: number) => {
			this.picking = false;
			for (const w of at.wait) w(who);
		};
		buf.mapAsync(GPUMapMode.READ).then(
			() => {
				const h = new Uint16Array(buf.getMappedRange().slice(0));
				buf.unmap();
				let best = 0;
				let bd = Infinity;
				for (let j = 0; j < PICK; j++) {
					for (let i = 0; i < PICK; i++) {
						const who = Math.floor(half(h[j * 128 + i * 4 + 3]) / 256);
						const dd = (at.ox + i - at.cx) ** 2 + (at.oy + j - at.cy) ** 2;
						if (who > 0 && dd <= 4.5 && dd < bd) {
							bd = dd;
							best = who;
						}
					}
				}
				finish(best);
			},
			() => finish(0),
		);
	}
	/**
	 * The last frame's internal targets, for the checks (scripts/hero-select-check.ts): the composed picture (rgba8),
	 * each pixel's WHO (from the mark target) and the selection pass's mask (1 where the thing under the pointer is,
	 * whole; drawn only while something is).
	 */
	async readTargets(): Promise<{ w: number; h: number; comp: Uint8Array; who: Uint8Array; sel: Uint8Array }> {
		const d = this.device;
		const w = this.iw;
		const h = this.ih;
		const row = (bpp: number) => Math.ceil((w * bpp) / 256) * 256;
		const take = async (tex: GPUTexture, bpp: number) => {
			const buf = d.createBuffer({ size: row(bpp) * h, usage: GPUBufferUsage.MAP_READ | GPUBufferUsage.COPY_DST });
			const enc = d.createCommandEncoder();
			enc.copyTextureToBuffer({ texture: tex }, { buffer: buf, bytesPerRow: row(bpp) }, [w, h]);
			d.queue.submit([enc.finish()]);
			await buf.mapAsync(GPUMapMode.READ);
			const got = new Uint8Array(buf.getMappedRange().slice(0));
			buf.unmap();
			buf.destroy();
			return got;
		};
		const [c, m, s] = await Promise.all([take(this.comp!, 4), take(this.mark!, 8), take(this.sel!, 1)]);
		const comp = new Uint8Array(w * h * 4);
		const who = new Uint8Array(w * h);
		const sel = new Uint8Array(w * h);
		const m16 = new Uint16Array(m.buffer);
		for (let y = 0; y < h; y++) {
			comp.set(c.subarray(y * row(4), y * row(4) + w * 4), y * w * 4);
			for (let x = 0; x < w; x++) {
				who[y * w + x] = Math.floor(half(m16[(y * row(8)) / 2 + x * 4 + 3]) / 256);
				sel[y * w + x] = s[y * row(1) + x] > 127 ? 1 : 0;
			}
		}
		return { w, h, comp, who, sel };
	}

	/** The model drawn (the checks read its cards). */
	modelOf(): Model {
		return this.model;
	}

	/** Resolves when everything submitted so far has been drawn. */
	async done(): Promise<void> {
		await this.device.queue.onSubmittedWorkDone();
	}

	destroy() {
		this.lost = true;
		for (const t of [this.col, this.mark, this.depth, this.comp, this.sel, this.shadowTex, this.atlasTex]) t?.destroy();
		this.pickBuf?.destroy();
		this.device.destroy();
	}
}

type Pipes = Awaited<ReturnType<typeof pipelines>>;

/** A half float's value (the HDR canvas's texels, read back by `Engine.grabOf`). */
function f16(b: number): number {
	const e = (b >> 10) & 31;
	const m = b & 1023;
	const v = e === 0 ? m * 2 ** -24 : e === 31 ? (m ? Number.NaN : Number.POSITIVE_INFINITY) : (1 + m / 1024) * 2 ** (e - 15);
	return b & 0x8000 ? -v : v;
}

async function pipelines(d: GPUDevice, format: GPUTextureFormat, p3: boolean, planted?: (wgsl: string) => string) {
	// (Group 0 is seen by compute too: the checks' probes, Engine.probe.)
	const VF = GPUShaderStage.VERTEX | GPUShaderStage.FRAGMENT | GPUShaderStage.COMPUTE;
	// (1 to 4: the air, flow.ts; read by the cards' and plants' vertices and the strokes' fragments.)
	const l0 = d.createBindGroupLayout({
		entries: [
			{ binding: 0, visibility: VF, buffer: { type: 'uniform' } },
			{ binding: 1, visibility: VF, texture: { sampleType: 'float' } },
			{ binding: 2, visibility: VF, texture: { sampleType: 'float' } },
			{ binding: 3, visibility: VF, texture: { sampleType: 'float' } },
			{ binding: 4, visibility: VF, sampler: { type: 'filtering' } },
			// (5: the ivy's strands, ivy.ts.)
			{ binding: 5, visibility: VF, buffer: { type: 'read-only-storage' } },
			// (6: the air's tall things alone, flow.ts D.)
			{ binding: 6, visibility: VF, texture: { sampleType: 'float' } },
			// (7: the bodies' capsules; 8: each rooted plant's bend, which the trample pass writes: trample.ts.)
			{ binding: 7, visibility: VF, buffer: { type: 'read-only-storage' } },
			{ binding: 8, visibility: GPUShaderStage.VERTEX | GPUShaderStage.COMPUTE, buffer: { type: 'read-only-storage' } },
		],
	});
	const l0T = d.createBindGroupLayout({
		entries: [
			{ binding: 0, visibility: GPUShaderStage.COMPUTE, buffer: { type: 'uniform' } },
			{ binding: 1, visibility: GPUShaderStage.COMPUTE, texture: { sampleType: 'float' } },
			{ binding: 2, visibility: GPUShaderStage.COMPUTE, texture: { sampleType: 'float' } },
			{ binding: 3, visibility: GPUShaderStage.COMPUTE, texture: { sampleType: 'float' } },
			{ binding: 4, visibility: GPUShaderStage.COMPUTE, sampler: { type: 'filtering' } },
			{ binding: 5, visibility: GPUShaderStage.COMPUTE, buffer: { type: 'read-only-storage' } },
			{ binding: 6, visibility: GPUShaderStage.COMPUTE, texture: { sampleType: 'float' } },
			{ binding: 7, visibility: GPUShaderStage.COMPUTE, buffer: { type: 'read-only-storage' } },
		],
	});
	const lT = d.createBindGroupLayout({
		entries: [
			{ binding: 0, visibility: GPUShaderStage.COMPUTE, buffer: { type: 'read-only-storage' } },
			{ binding: 1, visibility: GPUShaderStage.COMPUTE, buffer: { type: 'storage' } },
		],
	});
	const lScene = d.createBindGroupLayout({
		entries: [
			{ binding: 0, visibility: GPUShaderStage.FRAGMENT, texture: { sampleType: 'depth' } },
			{ binding: 1, visibility: GPUShaderStage.FRAGMENT, sampler: { type: 'comparison' } },
			{ binding: 2, visibility: GPUShaderStage.FRAGMENT, texture: { sampleType: 'float' } },
			{ binding: 3, visibility: GPUShaderStage.FRAGMENT, sampler: { type: 'filtering' } },
		],
	});
	const lCompose = d.createBindGroupLayout({
		entries: [
			{ binding: 0, visibility: GPUShaderStage.FRAGMENT, texture: { sampleType: 'float' } },
			{ binding: 1, visibility: GPUShaderStage.FRAGMENT, texture: { sampleType: 'float' } },
			{ binding: 2, visibility: GPUShaderStage.FRAGMENT, texture: { sampleType: 'depth' } },
			{ binding: 3, visibility: GPUShaderStage.FRAGMENT, texture: { sampleType: 'float' } },
			{ binding: 4, visibility: GPUShaderStage.FRAGMENT, texture: { sampleType: 'float' } },
		],
	});
	const lPresent = d.createBindGroupLayout({
		entries: [
			{ binding: 0, visibility: GPUShaderStage.FRAGMENT, texture: { sampleType: 'float' } },
			{ binding: 1, visibility: GPUShaderStage.FRAGMENT, sampler: { type: 'filtering' } },
		],
	});
	const mod = async (label: string, code: string) => {
		const m = d.createShaderModule({ label, code: planted ? planted(code) : code });
		const info = await m.getCompilationInfo();
		for (const msg of info.messages) if (msg.type === 'error') console.error(`hero: ${label}:${msg.lineNum}:${msg.linePos} ${msg.message}`);
		return m;
	};
	const [shadow, scene, compose, present, trampleM] = await Promise.all([mod('shadow', SHADOW), mod('scene', SCENE), mod('compose', COMPOSE), mod('present', PRESENT), mod('trample', TRAMPLE)]);
	const solidBuf: GPUVertexBufferLayout = {
		arrayStride: STRIDE,
		attributes: [
			{ shaderLocation: 0, offset: 0, format: 'float32x3' },
			{ shaderLocation: 1, offset: 12, format: 'snorm8x4' },
			{ shaderLocation: 2, offset: 16, format: 'unorm8x4' },
			{ shaderLocation: 3, offset: 20, format: 'uint8x4' },
			{ shaderLocation: 4, offset: 24, format: 'float32x2' },
		],
	};
	const inst = (first: number): GPUVertexBufferLayout => ({
		arrayStride: 48,
		stepMode: 'instance',
		attributes: [
			{ shaderLocation: first, offset: 0, format: 'float32x4' },
			{ shaderLocation: first + 1, offset: 16, format: 'float32x4' },
			{ shaderLocation: first + 2, offset: 32, format: 'float32x4' },
		],
	});
	const plantBufs: GPUVertexBufferLayout[] = [{ arrayStride: 16, attributes: [{ shaderLocation: 0, offset: 0, format: 'float32x4' }] }, inst(1)];
	const cardBufs: GPUVertexBufferLayout[] = [{ arrayStride: 8, attributes: [{ shaderLocation: 0, offset: 0, format: 'float32x2' }] }, inst(1)];
	const shadowLayout = d.createPipelineLayout({ bindGroupLayouts: [l0] });
	const sceneLayout = d.createPipelineLayout({ bindGroupLayouts: [l0, lScene] });
	const depthShadow: GPUDepthStencilState = { format: 'depth32float', depthWriteEnabled: true, depthCompare: 'less', depthBias: 2, depthBiasSlopeScale: 2 };
	const depthScene: GPUDepthStencilState = { format: 'depth32float', depthWriteEnabled: true, depthCompare: 'less' };
	const targets: GPUColorTargetState[] = [{ format: 'rgba8unorm' }, { format: MARK_FORMAT }];
	const make = (desc: GPURenderPipelineDescriptor) => d.createRenderPipelineAsync(desc);
	const [shadowSolid, shadowPlant, solid, plant, card, composeP, presentP, sel, trample] = await Promise.all([
		make({ layout: shadowLayout, vertex: { module: shadow, entryPoint: 'solid', buffers: [solidBuf] }, primitive: { cullMode: 'none' }, depthStencil: depthShadow }),
		make({ layout: shadowLayout, vertex: { module: shadow, entryPoint: 'plantV', buffers: plantBufs }, primitive: { cullMode: 'none' }, depthStencil: depthShadow }),
		make({
			layout: sceneLayout,
			vertex: { module: scene, entryPoint: 'solidV', buffers: [solidBuf] },
			fragment: { module: scene, entryPoint: 'solidF', targets },
			primitive: { cullMode: 'none' },
			depthStencil: depthScene,
		}),
		make({
			layout: sceneLayout,
			vertex: { module: scene, entryPoint: 'plantV', buffers: plantBufs },
			fragment: { module: scene, entryPoint: 'plantF', targets },
			primitive: { cullMode: 'none' },
			depthStencil: depthScene,
		}),
		make({
			layout: sceneLayout,
			vertex: { module: scene, entryPoint: 'cardV', buffers: cardBufs },
			fragment: { module: scene, entryPoint: 'cardF', targets },
			primitive: { cullMode: 'none' },
			depthStencil: depthScene,
		}),
		make({
			layout: d.createPipelineLayout({ bindGroupLayouts: [l0, lCompose] }),
			vertex: { module: compose, entryPoint: 'fullV' },
			fragment: { module: compose, entryPoint: 'composeF', targets: [{ format: 'rgba8unorm' }] },
		}),
		make({
			layout: d.createPipelineLayout({ bindGroupLayouts: [l0, lPresent] }),
			vertex: { module: present, entryPoint: 'fullV' },
			fragment: { module: present, entryPoint: 'presentF', targets: [{ format }], constants: { P3: p3 ? 1 : 0 } },
		}),
		make({
			layout: shadowLayout,
			vertex: { module: scene, entryPoint: 'selV', buffers: [solidBuf] },
			fragment: { module: scene, entryPoint: 'selF', targets: [{ format: 'r8unorm' }] },
			primitive: { cullMode: 'none' },
		}),
		d.createComputePipelineAsync({ layout: d.createPipelineLayout({ bindGroupLayouts: [l0T, lT] }), compute: { module: trampleM, entryPoint: 'trampleStep' } }),
	]);
	return { l0, l0T, lT, trample, lScene, lCompose, lPresent, shadowSolid, shadowPlant, solid, plant, card, compose: composeP, present: presentP, sel };
}
