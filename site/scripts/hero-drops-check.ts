/**
 * The proof that rain's first drops (shaders.wgsl.ts `DROPS`, `rainSpots`: what solidF darkens on everything that faces
 * the sky while a shower starts) are round drops and never a grid of blocks. The page's own WGSL function is run in a
 * compute pass in headless Chrome over rasters at an art pixel's size (`mpp`, metres an art pixel): level ground at
 * several heights (the pad, a crate's top, the terminal's, a cabinet's) and a dome seen from above (the robot's head,
 * the part that faces the sky). In each raster the drops are found as 4-connected pieces, and it fails (exit 1) if a
 * piece is wider than one drop can be (two drops run together, or a square cell: the camouflage of 5 cm blocks over
 * the stone and the robot that the owner saw in a golden-hour shower), if a big piece fills its bounding box like a
 * square, if a height gets no drops (a raster at 0.1 m once had none), or if the drops do not grow with the wet or
 * cover the stone like a blanket.
 *
 *   bun scripts/hero-drops-check.ts
 *   bun scripts/hero-drops-check.ts --plant    the old drops (each 5 cm cell of the world's axes wholly in or out): must FAIL
 *
 * Needs Google Chrome with WebGPU (the Mac).
 */
import { join } from 'node:path';
import { inChrome } from './hero-chrome';

const site = join(import.meta.dir, '..');
const plant = process.argv.includes('--plant');

/** The old function, for --plant: the 5 cm cells, the world's heights in 14 cm bands. */
const OLD = `fn rainSpots(lp: vec3f, wet: f32, mpp: f32) -> f32 { return step(hash21(floor(lp.xz * 21.0) + floor(lp.y * 7.0)), wet * 1.7); }`;

const N = 192;
type Arg = { surface: string; y: number; dome: number; wet: number; mpp: number };
const args: Arg[] = [];
for (const mpp of [0.003, 0.0067, 0.012])
	for (const wet of [0.1, 0.25, 0.4]) {
		for (const y of [0.1, 0.43, 0.9, 1.37]) args.push({ surface: `ground at ${y} m`, y, dome: 0, wet, mpp });
		args.push({ surface: 'dome', y: 1.1, dome: 0.3, wet, mpp });
	}

// (engine.ts first: world.ts, engine.ts and shaders.wgsl.ts import one another, and only that order starts cleanly.)
const entry = `import '${join(site, 'client/lib/hero/engine.ts')}';
import { COMMON, DROPS } from '${join(site, 'client/lib/hero/shaders.wgsl.ts')}';
const N = ${N};
let dev;
let pipe;
window.__run = async (a) => {
	if (!dev) {
		const adapter = await navigator.gpu?.requestAdapter();
		if (!adapter) return 'no WebGPU adapter';
		dev = await adapter.requestDevice();
		const drops = ${plant ? JSON.stringify(OLD) : 'DROPS'};
		const code = COMMON + drops + \`
@group(1) @binding(0) var<storage, read_write> outBuf: array<f32>;
@group(1) @binding(1) var<uniform> P: vec4f; // y of the ground (or the dome's middle), the dome's radius (0: ground), wet, mpp
@compute @workgroup_size(8, 8) fn main(@builtin(global_invocation_id) id: vec3u) {
  if (id.x >= \${N}u || id.y >= \${N}u) { return; }
  // Each invocation an art pixel, seen from above: x and z in steps of mpp round the middle.
  let x = (f32(id.x) - \${N / 2}.0 + 0.5) * P.w + 0.013;
  let z = (f32(id.y) - \${N / 2}.0 + 0.5) * P.w - 0.021;
  var y = P.x;
  var on = 1.0;
  if (P.y > 0.0) {
    let rr = x * x + z * z;
    // (Only what faces the sky: solidF's n.y over 0.55, where n.y is sqrt(r^2 - rr) / r.)
    on = step(rr, P.y * P.y * (1.0 - 0.55 * 0.55));
    y = P.x + sqrt(max(P.y * P.y - rr, 0.0));
  }
  outBuf[id.y * \${N}u + id.x] = on * rainSpots(vec3f(x, y, z), P.z, P.w) + 2.0 * (1.0 - on);
}\`;
		const mod = dev.createShaderModule({ code });
		const info = await mod.getCompilationInfo();
		const errs = info.messages.filter((m) => m.type === 'error');
		if (errs.length) return errs.map((m) => m.lineNum + ':' + m.linePos + ' ' + m.message + ' | ' + code.split('\\n')[m.lineNum - 1]).join('\\n');
		pipe = await dev.createComputePipelineAsync({ layout: 'auto', compute: { module: mod, entryPoint: 'main' } });
	}
	const bytes = N * N * 4;
	const out = dev.createBuffer({ size: bytes, usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_SRC });
	const read = dev.createBuffer({ size: bytes, usage: GPUBufferUsage.COPY_DST | GPUBufferUsage.MAP_READ });
	const uni = dev.createBuffer({ size: 16, usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST });
	dev.queue.writeBuffer(uni, 0, new Float32Array([a.y, a.dome, a.wet, a.mpp]));
	const bind = dev.createBindGroup({ layout: pipe.getBindGroupLayout(1), entries: [{ binding: 0, resource: { buffer: out } }, { binding: 1, resource: { buffer: uni } }] });
	const enc = dev.createCommandEncoder();
	const pass = enc.beginComputePass();
	pass.setPipeline(pipe);
	pass.setBindGroup(1, bind);
	pass.dispatchWorkgroups(Math.ceil(N / 8), Math.ceil(N / 8));
	pass.end();
	enc.copyBufferToBuffer(out, 0, read, 0, bytes);
	dev.queue.submit([enc.finish()]);
	await read.mapAsync(GPUMapMode.READ);
	const f = new Float32Array(read.getMappedRange().slice(0));
	read.unmap();
	for (const b of [out, read, uni]) b.destroy();
	// 0 dry, 1 a drop, 2 not looked at (the dome's side).
	return Array.from(f, (v) => (v > 1.5 ? '2' : v > 0.5 ? '1' : '0')).join('');
};`;

type Piece = { area: number; w: number; h: number };
/** The 4-connected pieces of drop in a raster (`1`s of `s`, row by row). */
function pieces(s: string): Piece[] {
	const seen = new Uint8Array(N * N);
	const out: Piece[] = [];
	const stack: number[] = [];
	for (let i = 0; i < N * N; i++) {
		if (s[i] !== '1' || seen[i]) continue;
		let area = 0;
		let x0 = N;
		let x1 = -1;
		let y0 = N;
		let y1 = -1;
		seen[i] = 1;
		stack.push(i);
		while (stack.length) {
			const j = stack.pop()!;
			const x = j % N;
			const y = (j - x) / N;
			area++;
			x0 = Math.min(x0, x);
			x1 = Math.max(x1, x);
			y0 = Math.min(y0, y);
			y1 = Math.max(y1, y);
			for (const k of [x > 0 ? j - 1 : -1, x < N - 1 ? j + 1 : -1, y > 0 ? j - N : -1, y < N - 1 ? j + N : -1])
				if (k >= 0 && !seen[k] && s[k] === '1') {
					seen[k] = 1;
					stack.push(k);
				}
		}
		out.push({ area, w: x1 - x0 + 1, h: y1 - y0 + 1 });
	}
	return out;
}

// The widest one drop can be: its radius is at most 0.3 of DROP_CELL (6 cm) across, plus a pixel each side; on the
// dome's top seen from above a drop is no wider than on level ground.
const widest = (mpp: number) => (2 * 0.3 * 0.06) / mpp + 2;
const fails: string[] = [];
const cover = new Map<string, number[]>();
await inChrome<Arg, string>('hero-drops-check', entry, args, (a, got) => {
	if (got.length !== N * N) throw new Error(`hero-drops-check: ${got}`);
	const looked = [...got].filter((c) => c !== '2').length;
	const on = [...got].filter((c) => c === '1').length;
	const share = on / looked;
	const ps = pieces(got);
	const big = ps.reduce((m, p) => Math.max(m, p.w, p.h), 0);
	// A square fills its box; a disc about 0.79 of it. Only pieces 10 px across or more, for their shape to say: a 7 px disc is 45 of its box's 49 pixels.
	const square = ps.filter((p) => Math.min(p.w, p.h) >= 10 && p.area / (p.w * p.h) > 0.9);
	const squares = square.length;
	const key = `${a.surface} mpp ${a.mpp}`;
	cover.set(key, [...(cover.get(key) ?? []), share]);
	const line = `${a.surface.padEnd(16)} mpp ${a.mpp.toFixed(4)} wet ${a.wet.toFixed(2)}: ${(share * 100).toFixed(1).padStart(5)}% drop, ${String(ps.length).padStart(4)} drops, widest ${big} px (at most ${widest(a.mpp).toFixed(1)}), ${squares} square${square[0] ? ` (${square[0].w}x${square[0].h}, ${square[0].area} px)` : ''}`;
	console.log(line);
	if (big > widest(a.mpp)) fails.push(`${line}: a piece wider than a drop (drops run together, or cells laid as blocks)`);
	if (squares > 0) fails.push(`${line}: square pieces`);
	if (share > 0.35) fails.push(`${line}: a blanket, not drops`);
	if (a.wet >= 0.25 && on === 0) fails.push(`${line}: no drops at this height`);
});
for (const [key, shares] of cover) if (!(shares[0]! < shares[1]! && shares[1]! < shares[2]!)) fails.push(`${key}: the drops do not grow with the wet (${shares.map((s) => (s * 100).toFixed(1)).join(', ')}%)`);
if (fails.length) {
	console.error(`hero-drops-check: FAIL${plant ? ' (planted)' : ''}\n  ${fails.slice(0, 12).join('\n  ')}${fails.length > 12 ? `\n  ... ${fails.length - 12} more` : ''}`);
	process.exit(1);
}
console.log(`hero-drops-check: ok, ${args.length} rasters`);
