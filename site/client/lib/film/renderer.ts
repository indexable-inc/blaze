/**
 * The film's renderer (client/lib/film-player.ts drives it): one sky, eight regions, all drawn by ray marching on the
 * GPU in a style of painted light over physically based forms.
 *
 * At start it bakes its inputs on the GPU (nothing is fetched): tileable Perlin-Worley and Worley volumes for the
 * clouds, a 2D noise texture, and the atmosphere's transmittance table. A chapter's land (a coast, a glacial valley,
 * alpine peaks, an archipelago, with the rivers and flat pads its scene gives) is baked and weathered by `Land`
 * (land.ts), a little each frame ahead of the chapter (`prepare`) or at once on the frame that first needs it.
 *
 * Each frame, in linear HDR:
 *   1. sky: a sky-view table of single scattering (Rayleigh, Mie, ozone) for the sun and the camera's altitude, so the
 *      same model gives a blue noon, a red sunset, the earth's shadow and, from 30 km up, the curve of the planet;
 *   2. scene, at the render scale: terrain (heightfield march, soft sun shadows, snow by height and slope), water
 *      (Fresnel, reflections of the terrain and sky, depth tint), the storm ocean (wave sum with sharp crests and foam,
 *      calm inside the dome), luminous objects (spire, dome, ship, devices as signed distance fields), glows and
 *      their light on what they touch, stars, the Milky Way, aurora, rain; aerial perspective over all of it;
 *   3. clouds, at half the render scale: a volumetric layer (coverage map, Perlin-Worley shape eroded by Worley
 *      detail, curved with the planet), lit by the sun through a short light march with multiple-scattering octaves
 *      and a two-lobe phase (silver linings), by the sky, and by the glows (lightning in a storm deck). Two passes
 *      (clouds.wgsl.ts): the march, each frame through one pixel of every 2x2 block of the render scale, jittered;
 *      then the resolve, which joins it at full scale with the frames before it (reprojected through the cloud's
 *      depth, held to what the fresh marches around allow). The march stops at the scene's depth;
 *   4. composite (depth-aware upsample of the clouds); the temporal resolve (each frame's rays are moved within their
 *      pixel, and the frame joins the ones before it through the scene's depth: anti-aliasing, and the marches' noise
 *      settled); light shafts from the sun, the streak, a seven-level bloom that moves light and adds none; then the
 *      upscale, AgX tonemapping, the region's grade (`World.grade`, grade.ts), vignette, grain and dither, into a
 *      frame texture;
 *   5. present: the frame to the screen or, between chapters, the frame and the last one of the place before blended
 *      by a `Blend` (a zoom through a matched light, a whip, a bend), so one place flows into the next.
 *
 * The render scale follows the frame time, so a weak device keeps a smooth picture.
 *
 * Quality (`setQuality`): 'realtime' (the default) holds 60 fps by adapting the render scale. 'offline' is for frames
 * that may take as long as they need (a trailer, the poster, a still for a browser without WebGPU): a fixed render
 * scale, clouds at full scale with no history, and every march, shadow and light sample at the shaders' best (the
 * shaders read it as `hq()`). In offline, `draw(..., sub)` is one of `sub.count` sub-frames of one output frame: each
 * is jittered within the pixel (supersampling) and the caller moves the clock between them (motion blur); they are
 * averaged in linear light and the last one presents. A frame is a pure function of its inputs: the clock is the
 * `time` passed in (no wall clock) and the noise is seeded by the sub-frame's index. The player drives it through
 * `FilmOpts.control` (client/lib/film-player.ts): `frame(chapter, seconds, { subframes, shutter })`.
 */

import { MIP3_CS, MIP_CS, NOISE2_CS, NOISE3_CS } from './common.wgsl';
import { Land, type LandPipes, type LandViews } from './land';
import { CLOUD_FS, CLOUD_RESOLVE_FS } from './clouds.wgsl';
import { add, cross, m4, norm, scale, sub, type Camera, type Mat4, type Vec3 } from './math';
import { NEUTRAL } from './grade';
import { ACC_FS, BLOOM_FS, BLOOM_LEVELS, COMPOSITE_FS, FINAL_FS, PRESENT_FS, RAYS_FS, STREAK_FS, TAA_FS } from './post.wgsl';
import { SCENE_FS } from './scene.wgsl';
import { SKY_CS, TRANS_CS } from './sky.wgsl';
import { BAKE_CS } from './terrain.wgsl';
import { MAX_LIGHT, MAX_OBJ, REGION, TERRAIN_KIND, type Batch, type Terrain, type World } from './world';

// ---------------------------------------------------------------------------------------------------------------
// The renderer

/** Every shader module's source by its label, for the scene's variant with (`filtered`) or without filterable floats. */
export function shaderSources(filtered: boolean) {
	return {
		sky: SKY_CS,
		scene: SCENE_FS(filtered),
		cloud: CLOUD_FS,
		cloudResolve: CLOUD_RESOLVE_FS,
		composite: COMPOSITE_FS,
		taa: TAA_FS,
		rays: RAYS_FS,
		bloom: BLOOM_FS,
		final: FINAL_FS,
		transmittance: TRANS_CS,
		noise3: NOISE3_CS,
		noise2: NOISE2_CS,
		bake: BAKE_CS,
		mip: MIP_CS,
		mip3: MIP3_CS,
		accumulate: ACC_FS,
		streak: STREAK_FS,
		present: PRESENT_FS,
	};
}

/** How a frame is rendered: held to 60 fps, or at the shaders' best whatever it costs (see the top of this file). */
export type Quality = 'realtime' | 'offline';
/** One of `count` jittered sub-frames averaged into one output frame (offline only). */
export type SubFrame = { index: number; count: number };

/**
 * How the frame drawn now meets the last frame of the place before (kept by `hold`), `p` 0..1 through the cut; screen
 * points are 0..1 with y down. `match` dives into the held frame's light at `from` and comes out of the live frame's
 * at `to`; `whip` turns the camera fast along `dir`; `bend` swings the picture about `pivot` by `angle` radians;
 * `dissolve` crosses them (a reader who asked for less motion, or going back).
 */
export type Blend =
	| { kind: 'dissolve'; p: number }
	| { kind: 'match'; p: number; from: [number, number]; to: [number, number] }
	| { kind: 'whip'; p: number; dir: [number, number] }
	| { kind: 'bend'; p: number; pivot: [number, number]; angle: number };
const BLEND_KIND = { dissolve: 0, match: 1, whip: 2, bend: 3 } as const;

const HDR: GPUTextureFormat = 'rgba16float';
const TERRAIN_SIZE = 2048;
/** Texels of queued land bakes a frame may run beside its own drawing (land.ts). */
const LAND_SLICE = 6e6;

type Entry = 'u' | 'ro' | 'tf' | 'tu' | 't3' | 's' | 'st';
type Targets = {
	key: string;
	textures: GPUTexture[];
	rw: number;
	rh: number;
	cw: number;
	ch: number;
	sceneC: GPUTexture;
	sceneD: GPUTexture;
	sceneGl: GPUTexture;
	/** The clouds as marched this frame (colour, depth) at half scale, and as resolved at full scale (two frames, swapped). */
	cloudLo: GPUTexture[];
	cloudC: GPUTexture[];
	cloudD: GPUTexture[];
	resolveG: GPUBindGroup[];
	hdr: GPUTexture;
	rays: GPUTexture;
	streak: GPUTexture;
	streak2: GPUTexture;
	/** The temporal resolve's two frames (this one and the last, swapped each frame); what follows reads the new one. */
	taa: GPUTexture[];
	taaG: GPUBindGroup[];
	down0: GPUBindGroup[];
	streakG: GPUBindGroup[];
	streakBG: GPUBindGroup;
	mips: GPUTexture[];
	sceneG: GPUBindGroup;
	/** The land `sceneG` binds (set by `draw`). */
	sceneLand?: LandViews;
	cloudG: GPUBindGroup;
	compG: GPUBindGroup[];
	raysG: GPUBindGroup[];
	down: GPUBindGroup[];
	up: GPUBindGroup[];
	finalG: GPUBindGroup[];
	/** Offline only: the tonemapped sub-frame and the running average, at the canvas's size. */
	ldr?: GPUTexture;
	acc?: GPUTexture;
	accG?: GPUBindGroup;
	showG?: GPUBindGroup;
};

export class Gpu {
	lost = false;
	/** Render pixels per CSS pixel, adapted to how long frames take. */
	scale: number;
	readonly maxScale: number;
	private minScale: number;
	private slow = 0;
	private fast = 0;
	private frame = 0;
	/** The uniform block `u` (96 vec4f): the slots are listed in common.wgsl.ts. */
	private uni = new Float32Array(96 * 4);
	private quality: Quality = 'realtime';
	/** 1 when the page's address has `?cloud-steps`: the clouds are drawn as their march's step count (clouds.wgsl.ts). */
	private cloudSteps = new URLSearchParams(location.search).has('cloud-steps') ? 1 : 0;
	private accBuf: GPUBuffer;
	private uBuf: GPUBuffer;
	private objBuf: GPUBuffer;
	private bloomBufs: GPUBuffer[] = [];
	/** The targets were just made: the clouds have no history to blend. */
	private fresh = false;
	/** A frame's GPU time is being measured. */
	private timing = false;
	private trans: GPUTexture;
	private sky: GPUTexture;
	private noise3: GPUTexture;
	private detail3: GPUTexture;
	private noise2: GPUTexture;
	private land: Land;
	private repS: GPUSampler;
	private clampS: GPUSampler;
	private mirS: GPUSampler;
	private targets: Targets | null = null;
	private prevVP: Mat4 = new Float32Array(16);
	private ping = 0;
	private lastRegion = -1;
	private destroyed = false;
	/** The frame drawn last and the one kept by `hold`, at the canvas's size and format; `kept` when the second holds one. */
	private frames: GPUTexture[] = [];
	private drawn = false;
	private kept = false;
	private blendBuf: GPUBuffer;

	private constructor(
		private device: GPUDevice,
		private ctx: GPUCanvasContext,
		private format: GPUTextureFormat,
		private filtered: boolean,
		private pipes: {
			sky: GPUComputePipeline;
			bake: LandPipes;
			scene: GPURenderPipeline;
			cloud: GPURenderPipeline;
			resolve: GPURenderPipeline;
			comp: GPURenderPipeline;
			taa: GPURenderPipeline;
			rays: GPURenderPipeline;
			streak: GPURenderPipeline;
			streakBlur: GPURenderPipeline;
			down: GPURenderPipeline;
			up: GPURenderPipeline;
			fin: GPURenderPipeline;
			finHdr: GPURenderPipeline;
			acc: GPURenderPipeline;
			show: GPURenderPipeline;
			present: GPURenderPipeline;
			layouts: Record<string, GPUBindGroupLayout>;
		},
		mobile: boolean,
	) {
		const d = device;
		const T = GPUTextureUsage;
		this.maxScale = Math.min(window.devicePixelRatio || 1, mobile ? 1.5 : 1.25);
		this.minScale = mobile ? 0.5 : 0.6;
		this.scale = mobile ? Math.min(1, this.maxScale) : Math.min(1, this.maxScale);
		this.uBuf = d.createBuffer({ size: this.uni.byteLength, usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST });
		this.objBuf = d.createBuffer({ size: MAX_OBJ * 64, usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_DST });
		this.accBuf = d.createBuffer({ size: 16, usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST });
		this.blendBuf = d.createBuffer({ size: 48, usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST });
		for (let i = 0; i < BLOOM_LEVELS * 2; i++) this.bloomBufs.push(d.createBuffer({ size: 16, usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST }));
		this.trans = d.createTexture({ size: [256, 64], format: 'rgba16float', usage: T.STORAGE_BINDING | T.TEXTURE_BINDING });
		this.sky = d.createTexture({ size: [192, 108], format: 'rgba16float', usage: T.STORAGE_BINDING | T.TEXTURE_BINDING });
		this.noise3 = d.createTexture({ size: [128, 128, 128], dimension: '3d', mipLevelCount: 6, format: 'rgba8unorm', usage: T.STORAGE_BINDING | T.TEXTURE_BINDING });
		this.detail3 = d.createTexture({ size: [32, 32, 32], dimension: '3d', format: 'rgba8unorm', usage: T.STORAGE_BINDING | T.TEXTURE_BINDING });
		this.noise2 = d.createTexture({ size: [512, 512], mipLevelCount: 10, format: 'rgba8unorm', usage: T.STORAGE_BINDING | T.TEXTURE_BINDING });
		this.land = new Land(d, pipes.bake, mobile ? TERRAIN_SIZE / 2 : TERRAIN_SIZE);
		this.repS = d.createSampler({ magFilter: 'linear', minFilter: 'linear', mipmapFilter: 'linear', addressModeU: 'repeat', addressModeV: 'repeat', addressModeW: 'repeat' });
		this.clampS = d.createSampler({ magFilter: 'linear', minFilter: 'linear' });
		this.mirS = d.createSampler({ magFilter: 'linear', minFilter: 'linear', addressModeU: 'mirror-repeat', addressModeV: 'mirror-repeat' });
		device.lost.then(() => {
			if (!this.destroyed) this.lost = true;
		});
	}

	/** Bakes the noise and the atmosphere's table: once, at start. */
	private async bakeInputs(extra: { trans: GPUComputePipeline; n3: GPUComputePipeline; d3: GPUComputePipeline; n2: GPUComputePipeline; mip: GPUComputePipeline; mip3: GPUComputePipeline }) {
		const d = this.device;
		const enc = d.createCommandEncoder();
		const run = (p: GPUComputePipeline, tex: GPUTexture, x: number, y: number, z: number) => {
			const pass = enc.beginComputePass();
			pass.setPipeline(p);
			pass.setBindGroup(0, d.createBindGroup({ layout: p.getBindGroupLayout(0), entries: [{ binding: 0, resource: tex.createView({ baseMipLevel: 0, mipLevelCount: 1 }) }] }));
			pass.dispatchWorkgroups(x, y, z);
			pass.end();
		};
		run(extra.trans, this.trans, 32, 8, 1);
		run(extra.n3, this.noise3, 32, 32, 32);
		run(extra.d3, this.detail3, 8, 8, 8);
		// The cloud volume's mips (clouds.wgsl.ts reads a level by its step's length).
		for (let l = 1; l < this.noise3.mipLevelCount; l++) {
			const mp = enc.beginComputePass();
			mp.setPipeline(extra.mip3);
			const entries = [
				{ binding: 0, resource: this.noise3.createView({ baseMipLevel: l - 1, mipLevelCount: 1 }) },
				{ binding: 1, resource: this.noise3.createView({ baseMipLevel: l, mipLevelCount: 1 }) },
			];
			mp.setBindGroup(0, d.createBindGroup({ layout: extra.mip3.getBindGroupLayout(0), entries }));
			const side = Math.ceil((128 >> l) / 4);
			mp.dispatchWorkgroups(side, side, side);
			mp.end();
		}
		const n2 = this.noise2;
		const pass = enc.beginComputePass();
		pass.setPipeline(extra.n2);
		pass.setBindGroup(0, d.createBindGroup({ layout: extra.n2.getBindGroupLayout(0), entries: [{ binding: 0, resource: n2.createView({ baseMipLevel: 0, mipLevelCount: 1 }) }] }));
		pass.dispatchWorkgroups(64, 64, 1);
		pass.end();
		for (let l = 1; l < n2.mipLevelCount; l++) {
			const mp = enc.beginComputePass();
			mp.setPipeline(extra.mip);
			const entries = [
				{ binding: 0, resource: n2.createView({ baseMipLevel: l - 1, mipLevelCount: 1 }) },
				{ binding: 1, resource: n2.createView({ baseMipLevel: l, mipLevelCount: 1 }) },
			];
			mp.setBindGroup(0, d.createBindGroup({ layout: extra.mip.getBindGroupLayout(0), entries }));
			const side = Math.max(1, 512 >> l);
			mp.dispatchWorkgroups(Math.ceil(side / 8), Math.ceil(side / 8), 1);
			mp.end();
		}
		d.queue.submit([enc.finish()]);
		await d.queue.onSubmittedWorkDone();
	}

	/** A renderer on `canvas`, or the reason there is none. */
	static async create(canvas: HTMLCanvasElement, mobile: boolean): Promise<Gpu | string> {
		if (!('gpu' in navigator) || !navigator.gpu) return 'This browser has no WebGPU.';
		const adapter = await navigator.gpu.requestAdapter({ powerPreference: 'high-performance' }).catch(() => null);
		if (!adapter) return 'WebGPU is turned off or unavailable on this device.';
		const filtered = adapter.features.has('float32-filterable');
		const device = await adapter.requestDevice({ requiredFeatures: filtered ? ['float32-filterable'] : [] }).catch(() => null);
		if (!device) return 'WebGPU could not start on this device.';
		const ctx = canvas.getContext('webgpu');
		if (!ctx) return 'WebGPU could not draw into the page.';
		const format = navigator.gpu.getPreferredCanvasFormat();
		// Drawn by a copy of the frame (or the present pass between chapters).
		ctx.configure({ device, format, alphaMode: 'opaque', usage: GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.COPY_DST });
		device.pushErrorScope('validation');
		try {
			const pipes = await Gpu.pipelines(device, format, filtered);
			const gpu = new Gpu(device, ctx, format, filtered, pipes.main, mobile);
			await gpu.bakeInputs(pipes.once);
			const err = await device.popErrorScope();
			if (err) {
				console.error('film: pipeline error', err.message);
				return `WebGPU error: ${err.message}`;
			}
			return gpu;
		} catch (e) {
			await device.popErrorScope().catch(() => null);
			console.error('film: pipeline error', e);
			return `WebGPU error: ${e instanceof Error ? e.message : String(e)}`;
		}
	}

	/**
	 * Compiles every shader module, in both variants of the scene (with and without filterable float textures), and
	 * then builds every pipeline of each: what fails, by module, line and message. Empty when all is well. For
	 * scripts/film-wgsl-check.ts; the page never calls it.
	 */
	static async compileAll(d: GPUDevice): Promise<{ variant: string; module: string; line: number; col: number; message: string; code: string }[]> {
		const out: { variant: string; module: string; line: number; col: number; message: string; code: string }[] = [];
		for (const filtered of [true, false]) {
			const variant = filtered ? 'filtered' : 'manual';
			let failed = false;
			for (const [module, code] of Object.entries(shaderSources(filtered))) {
				const info = await d.createShaderModule({ code, label: module }).getCompilationInfo();
				for (const m of info.messages)
					if (m.type === 'error') {
						failed = true;
						out.push({ variant, module, line: m.lineNum, col: m.linePos, message: m.message, code: code.split('\n')[m.lineNum - 1] ?? '' });
					}
			}
			if (failed) continue;
			d.pushErrorScope('validation');
			const thrown = await Gpu.pipelines(d, 'bgra8unorm', filtered).then(
				() => null,
				(e: unknown) => (e instanceof Error ? e.message : String(e)),
			);
			const err = await d.popErrorScope();
			if (thrown) out.push({ variant, module: 'pipelines', line: 0, col: 0, message: thrown, code: '' });
			if (err) out.push({ variant, module: 'pipelines', line: 0, col: 0, message: err.message, code: '' });
		}
		return out;
	}

	private static async pipelines(d: GPUDevice, format: GPUTextureFormat, filtered: boolean) {
		const S = GPUShaderStage;
		const layout = (entries: Entry[], vis: number = S.FRAGMENT) =>
			d.createBindGroupLayout({
				entries: entries.map((e, binding): GPUBindGroupLayoutEntry => {
					if (e === 'u') return { binding, visibility: vis, buffer: { type: 'uniform' } };
					if (e === 'ro') return { binding, visibility: vis, buffer: { type: 'read-only-storage' } };
					if (e === 'tf') return { binding, visibility: vis, texture: { sampleType: 'float' } };
					if (e === 'tu') return { binding, visibility: vis, texture: { sampleType: 'unfilterable-float' } };
					if (e === 't3') return { binding, visibility: vis, texture: { sampleType: 'float', viewDimension: '3d' } };
					if (e === 's') return { binding, visibility: vis, sampler: { type: 'filtering' } };
					return { binding, visibility: vis, storageTexture: { access: 'write-only', format: 'rgba16float' } };
				}),
			});
		const mod = async (code: string, label: string) => {
			const m = d.createShaderModule({ code, label });
			const info = await m.getCompilationInfo();
			const errs = info.messages.filter((x) => x.type === 'error');
			if (errs.length) throw new Error(`${label}: ${errs.map((x) => `${x.lineNum}:${x.linePos} ${x.message}`).join('; ')}`);
			return m;
		};
		const L = {
			sky: layout(['u', 'tf', 's', 'st'], S.COMPUTE),
			scene: layout(['u', 'ro', 'tf', 'tf', 'tf', 'tf', 's', 's', 's', 'tf']),
			cloud: layout(['u', 't3', 't3', 'tf', 'tf', 'tf', 'tu', 's', 's']),
			resolve: layout(['u', 'tu', 'tu', 'tf', 'tu', 'tu', 's']),
			comp: layout(['u', 'tu', 'tu', 'tu', 'tu', 'tu']),
			taa: layout(['u', 'tf', 'tu', 'tf', 's']),
			rays: layout(['u', 'tf', 's']),
			bloom: layout(['tf', 's', 'u']),
			fin: layout(['u', 'tf', 'tf', 'tf', 's', 'tf']),
			streak: layout(['u', 'tu']),
			acc: layout(['tu', 'u']),
			present: layout(['tf', 'tf', 's', 'u']),
		};
		const src = shaderSources(filtered);
		const [skyM, sceneM, cloudM, compM, raysM, bloomM, finM, transM, n3M, n2M, bakeM, mipM] = await Promise.all([
			mod(src.sky, 'sky'),
			mod(src.scene, 'scene'),
			mod(src.cloud, 'cloud'),
			mod(src.composite, 'composite'),
			mod(src.rays, 'rays'),
			mod(src.bloom, 'bloom'),
			mod(src.final, 'final'),
			mod(src.transmittance, 'transmittance'),
			mod(src.noise3, 'noise3'),
			mod(src.noise2, 'noise2'),
			mod(src.bake, 'bake'),
			mod(src.mip, 'mip'),
		]);
		const accM = await mod(src.accumulate, 'accumulate');
		const streakM = await mod(src.streak, 'streak');
		const presentM = await mod(src.present, 'present');
		const render = (m: GPUShaderModule, bl: GPUBindGroupLayout, targets: GPUColorTargetState[], entry = 'fs') =>
			d.createRenderPipelineAsync({
				layout: d.createPipelineLayout({ bindGroupLayouts: [bl] }),
				vertex: { module: m, entryPoint: 'vs' },
				fragment: { module: m, entryPoint: entry, targets },
				primitive: { topology: 'triangle-list' },
			});
		const add: GPUBlendState = { color: { srcFactor: 'one', dstFactor: 'one', operation: 'add' }, alpha: { srcFactor: 'one', dstFactor: 'one', operation: 'add' } };
		const comp = (m: GPUShaderModule, bl: GPUBindGroupLayout | 'auto', constants?: Record<string, number>) =>
			d.createComputePipelineAsync({ layout: bl === 'auto' ? 'auto' : d.createPipelineLayout({ bindGroupLayouts: [bl] }), compute: { module: m, entryPoint: 'main', constants } });
		const [sky, scene, cloud, compP, rays, down, up, fin, finHdr, acc, show, trans, n3, d3, n2, bake, mip] = await Promise.all([
			comp(skyM, L.sky),
			render(sceneM, L.scene, [{ format: HDR }, { format: 'r32float' }, { format: HDR }]),
			render(cloudM, L.cloud, [{ format: HDR }, { format: HDR }]),
			render(compM, L.comp, [{ format: HDR }]),
			render(raysM, L.rays, [{ format: HDR }]),
			render(bloomM, L.bloom, [{ format: HDR }], 'down'),
			render(bloomM, L.bloom, [{ format: HDR, blend: add }], 'up'),
			render(finM, L.fin, [{ format }]),
			render(finM, L.fin, [{ format: HDR }]),
			render(accM, L.acc, [{ format: HDR, blend: add }]),
			render(accM, L.acc, [{ format }], 'show'),
			comp(transM, 'auto'),
			comp(n3M, 'auto', { MODE: 0 }),
			comp(n3M, 'auto', { MODE: 1 }),
			comp(n2M, 'auto'),
			Land.pipelines(d, bakeM),
			comp(mipM, 'auto'),
		]);
		const streak = await render(streakM, L.streak, [{ format: HDR }]);
		const streakBlur = await render(streakM, L.streak, [{ format: HDR }], 'blur');
		const present = await render(presentM, L.present, [{ format }]);
		const taa = await render(await mod(src.taa, 'taa'), L.taa, [{ format: HDR }]);
		const resolve = await render(await mod(src.cloudResolve, 'cloudResolve'), L.resolve, [{ format: HDR }, { format: HDR }]);
		const mip3 = await comp(await mod(src.mip3, 'mip3'), 'auto');
		return { main: { sky, bake, scene, cloud, resolve, comp: compP, taa, rays, streak, streakBlur, down, up, fin, finHdr, acc, show, present, layouts: L }, once: { trans, n3, d3, n2, mip, mip3 } };
	}

	/** Called with each frame's duration: a run of slow frames lowers the render scale, a long run of quick ones raises it. */
	/**
	 * 'offline' renders at `scale` render pixels per CSS pixel (the device's pixel ratio if unset) with every sample
	 * count at its best; 'realtime' goes back to the adaptive scale.
	 */
	setQuality(q: Quality, opts: { scale?: number } = {}) {
		this.quality = q;
		if (q === 'offline') this.scale = opts.scale ?? (window.devicePixelRatio || 1);
		else this.scale = Math.min(1, this.maxScale);
		this.fresh = true;
	}

	/** Resolves when the GPU has finished every frame submitted so far. */
	done(): Promise<void> {
		return this.device.queue.onSubmittedWorkDone();
	}

	adapt(ms: number) {
		if (this.quality === 'offline') return;
		if (ms > 20) {
			this.slow++;
			this.fast = 0;
		} else if (ms < 14) {
			this.fast++;
			this.slow = Math.max(0, this.slow - 1);
		}
		if (this.slow > 12 && this.scale > this.minScale) {
			this.scale = Math.max(this.minScale, this.scale * 0.88);
			this.slow = 0;
		} else if (this.fast > 180 && this.scale < this.maxScale) {
			this.scale = Math.min(this.maxScale, this.scale * 1.06);
			this.fast = 0;
		}
	}

	private ensureTargets(rw: number, rh: number): Targets {
		const off = this.quality === 'offline';
		const cw = Math.max(2, off ? rw : rw >> 1);
		const ch = Math.max(2, off ? rh : rh >> 1);
		const key = `${rw}x${rh}${off ? 'o' : ''}`;
		if (this.targets && this.targets.key === key) return this.targets;
		if (this.targets) for (const t of [...this.targets.textures, this.targets.ldr, this.targets.acc]) t?.destroy();
		this.fresh = true;
		const d = this.device;
		const T = GPUTextureUsage;
		const textures: GPUTexture[] = [];
		const tex = (w: number, h: number, format: GPUTextureFormat) => {
			const t = d.createTexture({ size: [Math.max(1, w), Math.max(1, h)], format, usage: T.RENDER_ATTACHMENT | T.TEXTURE_BINDING });
			textures.push(t);
			return t;
		};
		const sceneC = tex(rw, rh, HDR);
		const sceneD = tex(rw, rh, 'r32float');
		const sceneGl = tex(rw, rh, HDR);
		const cloudLo = [tex(cw, ch, HDR), tex(cw, ch, HDR)];
		const cloudC = [tex(rw, rh, HDR), tex(rw, rh, HDR)];
		const cloudD = [tex(rw, rh, HDR), tex(rw, rh, HDR)];
		const hdr = tex(rw, rh, HDR);
		const rays = tex(rw >> 1, rh >> 1, HDR);
		const streak = tex(Math.max(1, rw >> 3), Math.max(1, rh >> 1), HDR);
		const streak2 = tex(Math.max(1, rw >> 3), Math.max(1, rh >> 1), HDR);
		const mips: GPUTexture[] = [];
		for (let i = 0; i < BLOOM_LEVELS; i++) mips.push(tex(rw >> (i + 1), rh >> (i + 1), HDR));
		const L = this.pipes.layouts;
		const group = (l: GPUBindGroupLayout, res: GPUBindingResource[]) => d.createBindGroup({ layout: l, entries: res.map((resource, binding) => ({ binding, resource })) });
		const ub = { buffer: this.uBuf };
		const sceneG = this.sceneGroup(this.land.empty);
		const cloudG = group(L.cloud!, [ub, this.noise3.createView(), this.detail3.createView(), this.noise2.createView(), this.sky.createView(), this.trans.createView(), sceneD.createView(), this.repS, this.clampS]);
		const resolveG = [0, 1].map((i) => group(L.resolve!, [ub, cloudLo[0]!.createView(), cloudLo[1]!.createView(), cloudC[1 - i]!.createView(), cloudD[1 - i]!.createView(), sceneD.createView(), this.clampS]));
		const compG = [0, 1].map((i) => group(L.comp!, [ub, sceneC.createView(), sceneD.createView(), cloudC[i]!.createView(), cloudD[i]!.createView(), sceneGl.createView()]));
		const taa = [tex(rw, rh, HDR), tex(rw, rh, HDR)];
		const taaG = [0, 1].map((i) => group(L.taa!, [ub, hdr.createView(), sceneD.createView(), taa[1 - i]!.createView(), this.clampS]));
		const raysG = taa.map((x) => group(L.rays!, [ub, x.createView(), this.clampS]));
		const streakG = taa.map((x) => group(L.streak!, [ub, x.createView()]));
		const down0 = taa.map((x) => group(L.bloom!, [x.createView(), this.clampS, { buffer: this.bloomBufs[0]! }]));
		const streakBG = group(L.streak!, [ub, streak.createView()]);
		const down: GPUBindGroup[] = [];
		const up: GPUBindGroup[] = [];
		for (let i = 0; i < BLOOM_LEVELS; i++) {
			const src = i === 0 ? hdr : mips[i - 1]!;
			const sw = Math.max(1, rw >> i);
			const sh = Math.max(1, rh >> i);
			d.queue.writeBuffer(this.bloomBufs[i]!, 0, new Float32Array([1 / sw, 1 / sh, 1, i === 0 ? 1 : 0]));
			down.push(group(L.bloom!, [src.createView(), this.clampS, { buffer: this.bloomBufs[i]! }]));
		}
		for (let i = BLOOM_LEVELS - 1; i > 0; i--) {
			const sw = Math.max(1, rw >> (i + 1));
			const sh = Math.max(1, rh >> (i + 1));
			d.queue.writeBuffer(this.bloomBufs[BLOOM_LEVELS + i]!, 0, new Float32Array([1 / sw, 1 / sh, 0.9, 0]));
			up[i] = group(L.bloom!, [mips[i]!.createView(), this.clampS, { buffer: this.bloomBufs[BLOOM_LEVELS + i]! }]);
		}
		const finalG = taa.map((x) => group(L.fin!, [ub, x.createView(), mips[0]!.createView(), rays.createView(), this.clampS, streak2.createView()]));
		this.targets = { key, textures, rw, rh, cw, ch, sceneC, sceneD, sceneGl, cloudLo, cloudC, cloudD, resolveG, hdr, rays, streak, streak2, taa, taaG, down0, streakG, streakBG, mips, sceneG, cloudG, compG, raysG, down, up, finalG };
		this.lastRegion = -1;
		return this.targets;
	}

	/** The camera's matrices for a `w` x `h` view: what the player uses to place labels. */
	/**
	 * Keeps the frame drawn last, for the next frames to `Blend` from (a cut between chapters). False when there is
	 * none yet.
	 */
	hold(): boolean {
		if (!this.drawn) return false;
		this.frames.reverse();
		this.kept = true;
		this.drawn = false;
		return true;
	}

	/** Where world point `p` is on a `w` by `h` picture through `cam`: 0..1, y down, kept a little inside the frame. */
	static screen(cam: Camera, w: number, h: number, p: Vec3): [number, number] {
		const m = Gpu.view(cam, w, h).viewProj;
		const x = m[0]! * p[0] + m[4]! * p[1] + m[8]! * p[2] + m[12]!;
		const y = m[1]! * p[0] + m[5]! * p[1] + m[9]! * p[2] + m[13]!;
		const ww = m[3]! * p[0] + m[7]! * p[1] + m[11]! * p[2] + m[15]!;
		if (ww <= 1e-6) return [0.5, 0.5];
		const c = (v: number) => Math.min(0.95, Math.max(0.05, v));
		return [c((x / ww) * 0.5 + 0.5), c(0.5 - (y / ww) * 0.5)];
	}

	static view(cam: Camera, w: number, h: number) {
		const f = norm(sub(cam.at, cam.eye));
		const side = norm(cross(f, [0, 1, 0]));
		const upT = cross(side, f);
		const roll = cam.roll ?? 0;
		const up: Vec3 = roll ? add(scale(upT, Math.cos(roll)), scale(side, Math.sin(roll))) : [0, 1, 0];
		const proj = m4.perspective(cam.fov, w / h, 1, 400000);
		const view = m4.lookAt(cam.eye, cam.at, up);
		const viewProj = m4.mul(proj, view);
		return { viewProj, inv: m4.invert(viewProj), view };
	}

	/** The scene pass's bindings over the land `v`. */
	private sceneGroup(v: LandViews): GPUBindGroup {
		const res: GPUBindingResource[] = [{ buffer: this.uBuf }, { buffer: this.objBuf }, this.sky.createView(), this.trans.createView(), v.height, this.noise2.createView(), this.repS, this.clampS, this.mirS, v.aux];
		return this.device.createBindGroup({ layout: this.pipes.layouts.scene!, entries: res.map((resource, binding) => ({ binding, resource })) });
	}

	/** The land the film comes to next: baked a little a frame while the place before it plays (see land.ts). */
	prepare(land: Terrain) {
		this.land.prepare(land);
	}

	/**
	 * Draws a frame; `blend` meets it with the frame kept by `hold` (between chapters). `cut` drops what the clouds
	 * remember of earlier frames (the region changed under them).
	 */
	draw(cssW: number, cssH: number, time: number, cam: Camera, w: World, b: Batch, blend: Blend | null, still: boolean, sub?: SubFrame) {
		const off = this.quality === 'offline';
		const dpr = Math.min(window.devicePixelRatio || 1, 2);
		const cwid = Math.max(2, Math.round(cssW * dpr));
		const chei = Math.max(2, Math.round(cssH * dpr));
		const canvas = this.ctx.canvas as HTMLCanvasElement;
		if (canvas.width !== cwid || canvas.height !== chei) {
			canvas.width = cwid;
			canvas.height = chei;
		}
		const rw = Math.max(2, Math.round(cssW * this.scale));
		const rh = Math.max(2, Math.round(cssH * this.scale));
		const t = this.ensureTargets(rw, rh);
		const { viewProj, view } = Gpu.view(cam, cssW, cssH);
		const right: Vec3 = [view[0]!, view[4]!, view[8]!];
		const up: Vec3 = [view[1]!, view[5]!, view[9]!];
		const fwd: Vec3 = [-view[2]!, -view[6]!, -view[10]!];
		const u = this.uni;
		u.fill(0);
		const set = (i: number, a: number, bb = 0, c = 0, dd = 0) => u.set([a, bb, c, dd], i * 4);
		const region = REGION[w.region];
		const cut = region !== this.lastRegion || this.fresh || off;
		this.fresh = false;
		this.lastRegion = region;
		const sun = norm(w.sun);
		set(0, cam.eye[0], cam.eye[1], cam.eye[2], time);
		set(1, fwd[0], fwd[1], fwd[2], Math.tan(cam.fov / 2));
		set(2, right[0], right[1], right[2], cssW / cssH);
		const seed = off ? (sub?.index ?? 0) : this.frame % 1024;
		this.frame++;
		set(3, up[0], up[1], up[2], seed);
		set(4, rw, rh, t.cw, t.ch);
		set(5, sun[0], sun[1], sun[2], w.sunAmt);
		const tint = w.sunTint ?? [1, 1, 1];
		set(6, tint[0], tint[1], tint[2], w.moon ? 1 : 0);
		set(7, region, w.exposure, 0, cut ? 1 : 0);
		const cl = w.clouds;
		if (cl) {
			set(8, cl.bottom, cl.top, cl.coverage, cl.density);
			set(9, cl.wind?.[0] ?? 4, cl.wind?.[1] ?? -2, cl.kind, 1);
		} else set(8, 1500, 2500, 0, 0);
		set(10, w.water ?? 0, w.waves ?? 0, w.water !== null ? 1 : 0, cl ? 1 : 0);
		set(11, w.aurora ?? 0, w.stars ?? 0, w.rain ?? 0, w.fog ?? 0);
		const fl = w.flash ?? [0, 0, 0, 0];
		set(12, fl[0], fl[1], fl[2], fl[3]);
		const g = w.tint ?? [1, 1, 1];
		set(13, g[0], g[1], g[2], w.sat ?? 1);
		set(14, w.contrast ?? 0.15, w.vignette ?? 0.5, w.rays ?? 0, w.bloom ?? 0.06);
		const tr = w.terrain;
		set(15, tr?.extent ?? 1, tr ? TERRAIN_KIND[tr.kind] : 0, w.snowline ?? 99999, tr?.maxH ?? 0);
		const feats = (w.features ?? []).slice(0, 4);
		const steps = off ? 420 : this.scale < 0.75 ? 56 : 80;
		set(16, b.n, b.nl, feats.length, still ? steps : steps);
		feats.forEach((f, i) => set(17 + i, f[0], f[1], f[2], f[3]));
		// The sun on screen, for the light shafts.
		const sp = m4.mul(viewProj, new Float32Array([sun[0] * 1e5 + cam.eye[0], sun[1] * 1e5 + cam.eye[1], sun[2] * 1e5 + cam.eye[2], 1]));
		let sx = 0;
		let sy = 0;
		let vis = 0;
		const sw = sp[3]!;
		if (sw > 0) {
			sx = (sp[0]! / sw) * 0.5 + 0.5;
			sy = 0.5 - (sp[1]! / sw) * 0.5;
			vis = Math.max(0, 1 - Math.max(Math.abs(sx - 0.5), Math.abs(sy - 0.5)) * 1.2);
		}
		set(21, sx, sy, vis * (w.moon ? 0 : 1), w.fogH ?? 1500);
		const calm = w.calm ?? [0, 0, 0];
		set(22, calm[0], calm[1], calm[2], still ? 0 : 0.008);
		// Water (72..75): the sea's clock.
		set(72, w.waveTime ?? time);
		const sh = w.shade ?? [0, 0, 1, 0];
		set(23, sh[0], sh[1], sh[2], sh[3]);
		set(56, w.flare ?? 0.6, still ? 0 : (w.aberration ?? 1), w.black ?? 0, 0);
		const pk = w.poke ?? [0, 0, 0, 0];
		set(57, pk[0], pk[1], pk[2], pk[3]);
		// The grade (post.wgsl.ts, slots 84..87).
		const gr = w.grade ?? NEUTRAL;
		set(84, gr.shadows[0], gr.shadows[1], gr.shadows[2], gr.balance);
		set(85, gr.highlights[0], gr.highlights[1], gr.highlights[2], gr.black);
		set(86, gr.accent, gr.sharpen ?? 0.5, gr.letterbox ?? 0, 0);
		set(87, gr.halation ?? 0.35, 0, 0, 0);
		// Offline sub-frames: a jitter within the render pixel (an R2 sequence, so any count covers it evenly).
		// In real time the same jitter, a new one each frame of sixteen: the temporal resolve (post.wgsl.ts) joins them.
		const ji = off ? (sub && sub.count > 1 ? sub.index : -1) : this.frame % 16;
		const jx = ji >= 0 ? ((0.5 + ji * 0.7548776662) % 1) - 0.5 : 0;
		const jy = ji >= 0 ? ((0.5 + ji * 0.5698402909) % 1) - 0.5 : 0;
		set(58, jx / rw, jy / rh, off ? 1 : 0, 0);
		set(64, this.cloudSteps, 0, 0, 0);
		u.set(viewProj, 24 * 4);
		u.set(this.prevVP, 28 * 4);
		u.set(b.lit.subarray(0, MAX_LIGHT * 12), 32 * 4);
		this.prevVP = viewProj;
		const d = this.device;
		d.queue.writeBuffer(this.uBuf, 0, u);
		d.queue.writeBuffer(this.objBuf, 0, b.obj, 0, Math.max(16, b.n * 16));
		d.queue.writeBuffer(this.bloomBufs[0]!, 12, new Float32Array([Math.max(w.exposure, 1e-3)]));

		const enc = d.createCommandEncoder();
		// The land: baked now if this frame is its first, and a few passes of the lands queued behind it.
		const lv = this.land.use(tr, enc, LAND_SLICE);
		if (t.sceneLand !== lv) {
			t.sceneG = this.sceneGroup(lv);
			t.sceneLand = lv;
		}
		{
			const pass = enc.beginComputePass();
			pass.setPipeline(this.pipes.sky);
			pass.setBindGroup(0, d.createBindGroup({ layout: this.pipes.layouts.sky!, entries: [{ binding: 0, resource: { buffer: this.uBuf } }, { binding: 1, resource: this.trans.createView() }, { binding: 2, resource: this.clampS }, { binding: 3, resource: this.sky.createView() }] }));
			pass.dispatchWorkgroups(24, 14);
			pass.end();
		}
		const rp = (view: GPUTextureView | GPUTextureView[], pipe: GPURenderPipeline, group: GPUBindGroup, load: GPULoadOp = 'clear') => {
			const views = Array.isArray(view) ? view : [view];
			const pass = enc.beginRenderPass({ colorAttachments: views.map((v) => ({ view: v, loadOp: load, storeOp: 'store' as const, clearValue: [0, 0, 0, 0] })) });
			pass.setPipeline(pipe);
			pass.setBindGroup(0, group);
			pass.draw(3);
			pass.end();
		};
		rp([t.sceneC.createView(), t.sceneD.createView(), t.sceneGl.createView()], this.pipes.scene, t.sceneG);
		const cur = this.ping;
		this.ping = 1 - this.ping;
		rp([t.cloudLo[0]!.createView(), t.cloudLo[1]!.createView()], this.pipes.cloud, t.cloudG);
		rp([t.cloudC[cur]!.createView(), t.cloudD[cur]!.createView()], this.pipes.resolve, t.resolveG[cur]!);
		rp(t.hdr.createView(), this.pipes.comp, t.compG[cur]!);
		rp(t.taa[cur]!.createView(), this.pipes.taa, t.taaG[cur]!);
		rp(t.rays.createView(), this.pipes.rays, t.raysG[cur]!);
		rp(t.streak.createView(), this.pipes.streak, t.streakG[cur]!);
		rp(t.streak2.createView(), this.pipes.streakBlur, t.streakBG);
		for (let i = 0; i < BLOOM_LEVELS; i++) rp(t.mips[i]!.createView(), this.pipes.down, i === 0 ? t.down0[cur]! : t.down[i]!);
		for (let i = BLOOM_LEVELS - 1; i > 0; i--) rp(t.mips[i - 1]!.createView(), this.pipes.up, t.up[i]!, 'load');
		if (off && sub && sub.count > 1) {
			// Tonemap this sub-frame aside, add it to the average at its weight, and show the average after the last.
			if (!t.ldr || t.ldr.width !== cwid || t.ldr.height !== chei) {
				for (const old of [t.ldr, t.acc]) old?.destroy();
				const mk = () => d.createTexture({ size: [cwid, chei], format: HDR, usage: GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.TEXTURE_BINDING });
				t.ldr = mk();
				t.acc = mk();
				const L = this.pipes.layouts;
				t.accG = d.createBindGroup({ layout: L.acc!, entries: [{ binding: 0, resource: t.ldr.createView() }, { binding: 1, resource: { buffer: this.accBuf } }] });
				t.showG = d.createBindGroup({ layout: L.acc!, entries: [{ binding: 0, resource: t.acc.createView() }, { binding: 1, resource: { buffer: this.accBuf } }] });
			}
			d.queue.writeBuffer(this.accBuf, 0, new Float32Array([1 / sub.count, 0, 0, 0]));
			rp(t.ldr.createView(), this.pipes.finHdr, t.finalG[cur]!);
			rp(t.acc!.createView(), this.pipes.acc, t.accG!, sub.index === 0 ? 'clear' : 'load');
			if (sub.index === sub.count - 1) {
				rp(this.frame0(cwid, chei).createView(), this.pipes.show, t.showG!);
				this.present(enc, blend, cssW / cssH);
			}
		} else {
			rp(this.frame0(cwid, chei).createView(), this.pipes.fin, t.finalG[cur]!);
			this.present(enc, blend, cssW / cssH);
		}
		d.queue.submit([enc.finish()]);
		// Every 20th frame, time submit to done on an otherwise idle queue: the GPU's cost of one frame, which rAF
		// deltas hide wherever the browser does not wait on the GPU (headless). Read by scripts/film-shots.ts --frames.
		if (this.frame % 20 === 0 && !this.timing) {
			this.timing = true;
			const t0 = performance.now();
			const canvas = this.ctx.canvas as HTMLCanvasElement;
			void d.queue.onSubmittedWorkDone().then(() => {
				this.timing = false;
				canvas.dataset.gpuMs = `${(performance.now() - t0).toFixed(2)} ${this.scale.toFixed(2)}`;
			});
		}
	}

	/** The texture this frame is drawn into, at the canvas's size (a resize drops the kept frame). */
	private frame0(w: number, h: number): GPUTexture {
		const f = this.frames[0];
		if (f && f.width === w && f.height === h) return f;
		for (const old of this.frames) old.destroy();
		const T = GPUTextureUsage;
		const mk = () => this.device.createTexture({ size: [w, h], format: this.format, usage: T.RENDER_ATTACHMENT | T.TEXTURE_BINDING | T.COPY_SRC });
		this.frames = [mk(), mk()];
		this.kept = false;
		return this.frames[0]!;
	}

	/** The frame to the screen: copied, or blended with the kept one. */
	private present(enc: GPUCommandEncoder, blend: Blend | null, aspect: number) {
		const out = this.ctx.getCurrentTexture();
		const f = this.frames[0]!;
		this.drawn = true;
		if (!blend || !this.kept) {
			enc.copyTextureToTexture({ texture: f }, { texture: out }, [f.width, f.height]);
			return;
		}
		const v = new Float32Array(12);
		v.set([BLEND_KIND[blend.kind], blend.p, aspect, 0]);
		if (blend.kind === 'match') v.set([...blend.from, ...blend.to], 4);
		else if (blend.kind === 'whip') v.set(blend.dir, 8);
		else if (blend.kind === 'bend') {
			v.set(blend.pivot, 4);
			v[10] = blend.angle;
		}
		this.device.queue.writeBuffer(this.blendBuf, 0, v);
		const group = this.device.createBindGroup({
			layout: this.pipes.layouts.present!,
			entries: [
				{ binding: 0, resource: this.frames[1]!.createView() },
				{ binding: 1, resource: f.createView() },
				{ binding: 2, resource: this.clampS },
				{ binding: 3, resource: { buffer: this.blendBuf } },
			],
		});
		const pass = enc.beginRenderPass({ colorAttachments: [{ view: out.createView(), loadOp: 'clear', storeOp: 'store', clearValue: [0, 0, 0, 1] }] });
		pass.setPipeline(this.pipes.present);
		pass.setBindGroup(0, group);
		pass.draw(3);
		pass.end();
	}

	destroy() {
		this.destroyed = true;
		for (const f of this.frames) f.destroy();
		if (this.targets) for (const t of [...this.targets.textures, this.targets.ldr, this.targets.acc]) t?.destroy();
		for (const t of [this.trans, this.sky, this.noise3, this.detail3, this.noise2]) t.destroy();
		this.land.destroy();
		this.device.destroy();
	}
}
