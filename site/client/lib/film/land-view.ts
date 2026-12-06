/**
 * A baked land seen from straight above, for scripts/film-land.ts (the page never loads this): bakes one `Terrain`
 * with `Land`, draws its textures as four maps on a canvas, and reads the heights back to report the time to build
 * the bake's pipelines (`compileMs`) and to run it (`ms`), its range and the height at given points.
 *
 * The four maps, each the whole square (north up, +x right): the relief shaded by a low north-west sun over a tint by
 * height; the water gathered (blue) and what the weather laid down (yellow) or cut (red); the open sky (the baked
 * occlusion); and the masks (rock ledges red, paddies or ice blue, forest green, the kind's own channel white).
 */
import { Land } from './land';
import { BAKE_CS } from './terrain.wgsl';
import type { Terrain } from './world';

const VIEW_FS = /* wgsl */ `
@group(0) @binding(0) var hT: texture_2d<f32>;
@group(0) @binding(1) var aT: texture_2d<f32>;
struct V { a: vec4f, b: vec4f }
@group(0) @binding(2) var<uniform> vv: V;
struct VO { @builtin(position) pos: vec4f, @location(0) uv: vec2f }
@vertex fn vs(@builtin(vertex_index) i: u32) -> VO {
  let p = vec2f(f32((i << 1u) & 2u), f32(i & 2u));
  var o: VO; o.pos = vec4f(p * 2.0 - 1.0, 0.0, 1.0); o.uv = vec2f(p.x, 1.0 - p.y); return o;
}
fn hAt(q: vec2i) -> f32 { let n = vec2i(textureDimensions(hT)); let s = textureLoad(hT, clamp(q, vec2i(0), n - 1), 0); return s.r + s.g; }
@fragment fn fs(i: VO) -> @location(0) vec4f {
  let n = vec2f(textureDimensions(hT));
  let v = vv.a;
  // One map (b.x: 0..3) over a window of the square (centre b.yz, span b.w, all in 0..1), or all four.
  var panel = vec2i(i.uv * 2.0);
  var uv = fract(i.uv * 2.0);
  if (vv.b.x >= 0.0) { panel = vec2i(i32(vv.b.x) % 2, i32(vv.b.x) / 2); uv = vv.b.yz + (i.uv - 0.5) * vv.b.w; }
  let q = vec2i(floor(uv * n));
  let cell = v.x / n.x;
  let h = hAt(q);
  let hm = textureLoad(hT, q, 0);
  let a = textureLoad(aT, q, 0);
  let nrm = normalize(vec3f(hAt(q - vec2i(1, 0)) - hAt(q + vec2i(1, 0)), 2.0 * cell, hAt(q - vec2i(0, 1)) - hAt(q + vec2i(0, 1))));
  let sun = normalize(vec3f(-0.6, 0.55, -0.6));
  let shade = max(dot(nrm, sun), 0.0);
  let t = clamp((h - v.y) / max(v.z - v.y, 1.0), 0.0, 1.0);
  var c = vec3f(0.0);
  if (panel.x == 0 && panel.y == 0) {
    let tint = mix(mix(vec3f(0.25, 0.4, 0.22), vec3f(0.6, 0.52, 0.36), smoothstep(0.0, 0.45, t)), vec3f(1.0), smoothstep(0.5, 1.0, t));
    c = tint * (0.25 + 1.1 * shade) * (0.4 + 0.6 * a.r);
    if (h < v.w) { c = vec3f(0.08, 0.2, 0.35); }
  } else if (panel.x == 1 && panel.y == 0) {
    c = vec3f(0.5 * shade + 0.15);
    c = mix(c, vec3f(0.1, 0.4, 1.0), smoothstep(0.25, 0.75, a.g));
    c += vec3f(1.0, 0.8, 0.0) * max(a.b - 0.5, 0.0) * 2.0 + vec3f(1.0, 0.0, 0.0) * max(0.5 - a.b, 0.0) * 2.0;
  } else if (panel.x == 0 && panel.y == 1) {
    c = vec3f(a.r);
  } else {
    c = vec3f(0.25 * shade + 0.05) + vec3f(max(hm.b, 0.0), hm.a, max(-hm.b, 0.0)) * 0.8 + vec3f(a.a) * 0.3;
  }
  return vec4f(pow(c, vec3f(1.0 / 2.2)), 1.0);
}
`;

export type LandReport = { compileMs: number; ms: number; passes: number; texels: number; size: number; min: number; max: number; probes: { at: [number, number]; h: number }[] };

/**
 * Bakes `t` at `size` cells a side, draws its maps on `canvas`, and reports; `probes` are world points [x, z].
 * `map` 0..3 draws that one map alone, over the `window` [centre x, centre z, span] in metres.
 */
export async function landView(canvas: HTMLCanvasElement, t: Terrain, size: number, probes: [number, number][], map = -1, window: [number, number, number] = [0, 0, t.extent]): Promise<LandReport | string> {
	const adapter = await navigator.gpu?.requestAdapter({ powerPreference: 'high-performance' });
	if (!adapter) return 'no WebGPU adapter';
	const d = await adapter.requestDevice();
	d.pushErrorScope('validation');
	const c0 = performance.now();
	const pipes = await Land.pipelines(d, d.createShaderModule({ code: BAKE_CS }));
	const compileMs = performance.now() - c0;
	const land = new Land(d, pipes, size);
	await d.queue.onSubmittedWorkDone();
	const t0 = performance.now();
	const enc = d.createCommandEncoder();
	const views = land.use(t, enc, 0);
	d.queue.submit([enc.finish()]);
	// The heights back: the texture is not ours to copy from (no COPY_SRC), so a pass draws it into one that is.
	const fmt = navigator.gpu.getPreferredCanvasFormat();
	const ctx = canvas.getContext('webgpu')!;
	ctx.configure({ device: d, format: fmt, alphaMode: 'opaque' });
	const m = d.createShaderModule({ code: VIEW_FS });
	const copyM = d.createShaderModule({
		code: /* wgsl */ `
@group(0) @binding(0) var hT: texture_2d<f32>;
@vertex fn vs(@builtin(vertex_index) i: u32) -> @builtin(position) vec4f { let p = vec2f(f32((i << 1u) & 2u), f32(i & 2u)); return vec4f(p * 2.0 - 1.0, 0.0, 1.0); }
@fragment fn fs(@builtin(position) p: vec4f) -> @location(0) vec4f { let s = textureLoad(hT, vec2i(p.xy), 0); return vec4f(s.r + s.g, 0.0, 0.0, 1.0); }`,
	});
	const out = d.createTexture({ size: [size, size], format: 'r32float', usage: GPUTextureUsage.RENDER_ATTACHMENT | GPUTextureUsage.COPY_SRC });
	const copyP = d.createRenderPipeline({ layout: 'auto', vertex: { module: copyM, entryPoint: 'vs' }, fragment: { module: copyM, entryPoint: 'fs', targets: [{ format: 'r32float' }] } });
	const buf = d.createBuffer({ size: size * size * 4, usage: GPUBufferUsage.COPY_DST | GPUBufferUsage.MAP_READ });
	{
		const e = d.createCommandEncoder();
		const pass = e.beginRenderPass({ colorAttachments: [{ view: out.createView(), loadOp: 'clear', storeOp: 'store' }] });
		pass.setPipeline(copyP);
		pass.setBindGroup(0, d.createBindGroup({ layout: copyP.getBindGroupLayout(0), entries: [{ binding: 0, resource: views.height }] }));
		pass.draw(3);
		pass.end();
		e.copyTextureToBuffer({ texture: out }, { buffer: buf, bytesPerRow: size * 4 }, [size, size]);
		d.queue.submit([e.finish()]);
	}
	await buf.mapAsync(GPUMapMode.READ);
	// The bake's time: from its submit to the heights read back (a readback waits for the GPU; the queue's own
	// "done" does not in every browser), so a little over.
	const ms = performance.now() - t0;
	const hs = new Float32Array(buf.getMappedRange().slice(0));
	buf.unmap();
	let min = Infinity;
	let max = -Infinity;
	for (const h of hs) {
		if (h < min) min = h;
		if (h > max) max = h;
	}
	const at = (x: number, z: number) => {
		// Bilinear, as the scene's sampler reads it.
		const fx = Math.min(Math.max((x / t.extent + 0.5) * size - 0.5, 0), size - 1.001);
		const fz = Math.min(Math.max((z / t.extent + 0.5) * size - 0.5, 0), size - 1.001);
		const i = Math.floor(fx);
		const j = Math.floor(fz);
		const u = fx - i;
		const w = fz - j;
		const g = (a: number, b: number) => hs[b * size + a]!;
		return (g(i, j) * (1 - u) + g(i + 1, j) * u) * (1 - w) + (g(i, j + 1) * (1 - u) + g(i + 1, j + 1) * u) * w;
	};
	const ub = d.createBuffer({ size: 32, usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST });
	d.queue.writeBuffer(ub, 0, new Float32Array([t.extent, min, max, t.water, map, window[0] / t.extent + 0.5, window[1] / t.extent + 0.5, window[2] / t.extent]));
	const pipe = d.createRenderPipeline({ layout: 'auto', vertex: { module: m, entryPoint: 'vs' }, fragment: { module: m, entryPoint: 'fs', targets: [{ format: fmt }] } });
	const e = d.createCommandEncoder();
	const pass = e.beginRenderPass({ colorAttachments: [{ view: ctx.getCurrentTexture().createView(), loadOp: 'clear', storeOp: 'store' }] });
	pass.setPipeline(pipe);
	pass.setBindGroup(0, d.createBindGroup({ layout: pipe.getBindGroupLayout(0), entries: [{ binding: 0, resource: views.height }, { binding: 1, resource: views.aux }, { binding: 2, resource: { buffer: ub } }] }));
	pass.draw(3);
	pass.end();
	d.queue.submit([e.finish()]);
	await d.queue.onSubmittedWorkDone();
	const err = await d.popErrorScope();
	if (err) return err.message;
	return { compileMs, ms, passes: land.stats.passes, texels: land.stats.texels, size, min, max, probes: probes.map((p) => ({ at: p, h: at(p[0], p[1]) })) };
}
