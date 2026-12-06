/**
 * The mesh builder of the fire keeper diorama: every solid thing in the model (planks, tiles, stones, the robot) is
 * pushed into one vertex buffer through this, in TypeScript, at start.
 *
 * A vertex is 32 bytes: position (3 x f32), normal (4 x snorm8), colour (4 x unorm8: sRGB, alpha is a baked shade),
 * aux (4 x uint8: bone, material with the thing's `WHO` in its top three bits, material parameter, outline id) and
 * uv (2 x f32). What the fields mean to the shader is in shaders.wgsl.ts. The outline id is what the ink pass draws lines between: each part gets its own
 * (1..127 a full line, 128..254 a thin one, 0 none), so two planks side by side are two drawn planks.
 */
import { Math } from './dmath';
import { type M4, type V3, TAU, add, cross, ident, mul, mulS, norm, sub, xdir, xform } from './math';

export const STRIDE = 32;

/** Materials (aux.y); the fragment shader's `surface` switches on these. */
export const MAT = {
	plain: 0,
	water: 1,
	screen: 2,
	/** Lit from inside when `lit[param]` is up: lantern windows, the brazier's coals. */
	glow: 3,
	/** `uv` reads the atlas (atlas.ts). */
	atlas: 4,
	/** Grain lines along `uv.x` (metres). */
	wood: 5,
	/** The cut sides of the slice: earth and rock in bands. */
	strata: 6,
	/** The ground: colour from the vertex, small speckle from the shader. */
	ground: 7,
	/** Stone: speckle, moss on what faces up. */
	stone: 8,
	/** Paper screens: a warm light from behind. */
	paper: 9,
	/** Roof tiles and iron: a small sheen band, no gloss. */
	tile: 10,
	/** Old iron: mottle, rust that runs (more with `param`), moss on top faces. */
	iron: 11,
	/** A panel of small blinking lamps: `param` low nibble + 2 columns, high nibble + 1 rows. */
	panel: 12,
	/** Standing water that shows the sky and the fire. */
	puddle: 13,
	/** A hung wire that sways: `param` is its length in decimetres, `uv.x` the way along it. */
	wire: 14,
	/** A tape reel's face, drawn turning by the shader (`param` 0 the left reel, 1 the right: `Frame.spin`). */
	reel: 15,
	/** Glass over what it covers, lit as its colour: `param` its kind (world.ts `GLASS`). */
	glass: 16,
} as const;

/**
 * The things that can be pointed at and pressed, each one identity over all its parts (the top three bits of aux.y):
 * the robot is every part on a robot bone, the fox every part on a fox bone, the terminal its box, screen and
 * keyboard, the firebox its door (ring, glass, bolts, hinge, handle), the dial the day dial's gauge. The scene pass
 * writes it to the mark target, so what the pointer is over is read from the picture (Engine.pick), and the hovered
 * one's whole silhouette is drawn again for its outline (Engine `sel`). 0 is nothing.
 */
export const WHO = { robot: 1, fox: 2, terminal: 3, firebox: 4, dial: 5 } as const;
export type Who = keyof typeof WHO;
export const WHO_NAMES = Object.keys(WHO) as Who[];

export type Opt = { col?: V3; ao?: number; mat?: number; param?: number; thin?: boolean; noline?: boolean; bone?: number; who?: number };

export class Mesh {
	private buf = new ArrayBuffer(STRIDE * 65536);
	private f32 = new Float32Array(this.buf);
	private u8 = new Uint8Array(this.buf);
	private i8 = new Int8Array(this.buf);
	private idx = new Uint32Array(65536 * 3);
	nv = 0;
	ni = 0;
	/** The current transform: local to model space. */
	m: M4 = ident();
	col: V3 = [1, 1, 1];
	ao = 1;
	mat = 0;
	param = 0;
	bone = 0;
	thin = false;
	noline = false;
	who = 0;
	private id = 1;
	private held = 0;
	private seq = 0;

	/** Runs `fn` with `m` applied on top of the current transform. */
	at(m: M4, fn: () => void) {
		const keep = this.m;
		this.m = mul(keep, m);
		fn();
		this.m = keep;
	}
	/** Runs `fn` with these settings, then puts the old ones back. */
	with(o: Opt, fn: () => void) {
		const keep = { col: this.col, ao: this.ao, mat: this.mat, param: this.param, thin: this.thin, noline: this.noline, bone: this.bone, who: this.who };
		this.set(o);
		fn();
		this.set(keep);
	}
	set(o: Opt) {
		if (o.col) this.col = o.col;
		if (o.ao !== undefined) this.ao = o.ao;
		if (o.mat !== undefined) this.mat = o.mat;
		if (o.param !== undefined) this.param = o.param;
		if (o.thin !== undefined) this.thin = o.thin;
		if (o.noline !== undefined) this.noline = o.noline;
		if (o.bone !== undefined) this.bone = o.bone;
		if (o.who !== undefined) this.who = o.who;
	}
	/** Everything `fn` adds is one drawn part: no ink lines between its pieces (creases still draw). */
	group(fn: () => void) {
		if (this.held === 0) this.next();
		this.held++;
		fn();
		this.held--;
	}
	/** A new outline id, unless a `group` holds the current one. */
	private next() {
		if (this.held > 0) return;
		this.seq = (this.seq + 37) % 127;
		this.id = this.seq + 1;
	}
	private outline(): number {
		return this.noline ? 0 : this.thin ? this.id + 127 : this.id;
	}

	private grow(v: number, i: number) {
		if ((this.nv + v) * STRIDE > this.buf.byteLength) {
			const nb = new ArrayBuffer(Math.max(this.buf.byteLength * 2, (this.nv + v) * STRIDE));
			new Uint8Array(nb).set(this.u8);
			this.buf = nb;
			this.f32 = new Float32Array(nb);
			this.u8 = new Uint8Array(nb);
			this.i8 = new Int8Array(nb);
		}
		if (this.ni + i > this.idx.length) {
			const ni = new Uint32Array(Math.max(this.idx.length * 2, this.ni + i));
			ni.set(this.idx);
			this.idx = ni;
		}
	}
	/** One vertex, already in model space. `shade` multiplies the baked shade (1 leaves it). */
	private vert(p: V3, n: V3, u: number, v: number, col: V3, shade: number): number {
		const o = this.nv * STRIDE;
		const f = o >> 2;
		this.f32[f] = p[0];
		this.f32[f + 1] = p[1];
		this.f32[f + 2] = p[2];
		this.i8[o + 12] = Math.round(n[0] * 127);
		this.i8[o + 13] = Math.round(n[1] * 127);
		this.i8[o + 14] = Math.round(n[2] * 127);
		this.u8[o + 16] = Math.round(Math.min(1, Math.max(0, col[0])) * 255);
		this.u8[o + 17] = Math.round(Math.min(1, Math.max(0, col[1])) * 255);
		this.u8[o + 18] = Math.round(Math.min(1, Math.max(0, col[2])) * 255);
		this.u8[o + 19] = Math.round(Math.min(1, Math.max(0, this.ao * shade)) * 255);
		this.u8[o + 20] = this.bone;
		this.u8[o + 21] = this.mat | (this.who << 5);
		this.u8[o + 22] = this.param;
		this.u8[o + 23] = this.outline();
		this.f32[f + 6] = u;
		this.f32[f + 7] = v;
		return this.nv++;
	}

	/** A flat quad a, b, c, d (counter-clockwise from its front), in local space. `uv`: one pair per corner. */
	quad(a: V3, b: V3, c: V3, d: V3, uv?: number[], cols?: V3[], shades?: number[]) {
		this.grow(4, 6);
		const A = xform(this.m, a);
		const B = xform(this.m, b);
		const C = xform(this.m, c);
		const D = xform(this.m, d);
		let n = cross(sub(B, A), sub(D, A));
		if (n[0] === 0 && n[1] === 0 && n[2] === 0) n = cross(sub(C, B), sub(D, B));
		n = norm(n);
		const u = uv ?? [0, 0, 1, 0, 1, 1, 0, 1];
		const i0 = this.vert(A, n, u[0], u[1], cols?.[0] ?? this.col, shades?.[0] ?? 1);
		this.vert(B, n, u[2], u[3], cols?.[1] ?? this.col, shades?.[1] ?? 1);
		this.vert(C, n, u[4], u[5], cols?.[2] ?? this.col, shades?.[2] ?? 1);
		this.vert(D, n, u[6], u[7], cols?.[3] ?? this.col, shades?.[3] ?? 1);
		this.idx.set([i0, i0 + 1, i0 + 2, i0, i0 + 2, i0 + 3], this.ni);
		this.ni += 6;
	}
	tri(a: V3, b: V3, c: V3) {
		this.grow(3, 3);
		const A = xform(this.m, a);
		const B = xform(this.m, b);
		const C = xform(this.m, c);
		const n = norm(cross(sub(B, A), sub(C, A)));
		const i0 = this.vert(A, n, 0, 0, this.col, 1);
		this.vert(B, n, 1, 0, this.col, 1);
		this.vert(C, n, 0.5, 1, this.col, 1);
		this.idx.set([i0, i0 + 1, i0 + 2], this.ni);
		this.ni += 3;
	}
	/** Vertices with their own normals (local space), and triangles over them: for smooth things. */
	smooth(ps: V3[], ns: V3[], tris: number[], uvs?: number[], shades?: number[], cols?: V3[]) {
		this.grow(ps.length, tris.length);
		const base = this.nv;
		for (let i = 0; i < ps.length; i++) this.vert(xform(this.m, ps[i]), norm(xdir(this.m, ns[i])), uvs?.[i * 2] ?? 0, uvs?.[i * 2 + 1] ?? 0, cols?.[i] ?? this.col, shades?.[i] ?? 1);
		for (let i = 0; i < tris.length; i++) this.idx[this.ni++] = base + tris[i];
	}

	/**
	 * A box of size `s` centred on `c`. `top` scales its top face in x and z (a taper). Its uv runs along its longest
	 * side, in metres, for the wood grain. `open`: leaves out the bottom face (most things stand on something).
	 */
	box(c: V3, s: V3, o?: Opt & { top?: [number, number]; shadeLow?: number }) {
		const run = () => {
			this.next();
			const [hx, hy, hz] = [s[0] / 2, s[1] / 2, s[2] / 2];
			const tx = o?.top?.[0] ?? 1;
			const tz = o?.top?.[1] ?? 1;
			const p = (x: number, y: number, z: number): V3 => [c[0] + x * hx * (y > 0 ? tx : 1), c[1] + y * hy, c[2] + z * hz * (y > 0 ? tz : 1)];
			const lo = o?.shadeLow ?? 1;
			const sh = [lo, lo, 1, 1];
			// Grain along the longest side.
			const long = s[0] >= s[1] && s[0] >= s[2] ? 0 : s[1] >= s[2] ? 1 : 2;
			const g = (a: V3, b: V3, cc: V3, d: V3, shades?: number[]) => {
				const along = (q: V3) => q[long];
				const acr = (q: V3) => (long === 0 ? q[1] + q[2] : long === 1 ? q[0] + q[2] : q[0] + q[1]);
				this.quad(a, b, cc, d, [along(a), acr(a), along(b), acr(b), along(cc), acr(cc), along(d), acr(d)], undefined, shades);
			};
			g(p(-1, -1, 1), p(1, -1, 1), p(1, 1, 1), p(-1, 1, 1), sh); // +z
			g(p(1, -1, -1), p(-1, -1, -1), p(-1, 1, -1), p(1, 1, -1), sh); // -z
			g(p(1, -1, 1), p(1, -1, -1), p(1, 1, -1), p(1, 1, 1), sh); // +x
			g(p(-1, -1, -1), p(-1, -1, 1), p(-1, 1, 1), p(-1, 1, -1), sh); // -x
			g(p(-1, 1, 1), p(1, 1, 1), p(1, 1, -1), p(-1, 1, -1)); // +y
			g(p(-1, -1, -1), p(1, -1, -1), p(1, -1, 1), p(-1, -1, 1), [lo, lo, lo, lo]); // -y
		};
		if (o) this.with(o, run);
		else run();
	}

	/**
	 * A surface of revolution about local y: `profile` is [radius, y] pairs from bottom to top. Smooth around, with a
	 * crease at each profile corner. `caps`: closes the ends. `arc`: how much of the turn (default all of it).
	 */
	lathe(profile: [number, number][], seg: number, o?: Opt & { caps?: boolean; arc?: number; squash?: number }) {
		const run = () => {
			this.next();
			const arc = o?.arc ?? TAU;
			const sq = o?.squash ?? 1;
			const closed = arc >= TAU - 1e-6;
			const cols = closed ? seg : seg + 1;
			for (let k = 0; k + 1 < profile.length; k++) {
				const [r0, y0] = profile[k];
				const [r1, y1] = profile[k + 1];
				if (r0 === r1 && y0 === y1) continue;
				// The outward normal of this band in the (r, y) plane.
				const dl = Math.hypot(r1 - r0, y1 - y0) || 1;
				const nr = (y1 - y0) / dl;
				const ny = -(r1 - r0) / dl;
				const ps: V3[] = [];
				const ns: V3[] = [];
				const uvs: number[] = [];
				for (let i = 0; i < cols; i++) {
					const a = (i / seg) * arc;
					const cx = Math.cos(a);
					const sz = Math.sin(a) * sq;
					ps.push([r0 * cx, y0, r0 * sz], [r1 * cx, y1, r1 * sz]);
					ns.push([nr * cx, ny, nr * sz], [nr * cx, ny, nr * sz]);
					uvs.push(a * Math.max(r0, r1), y0, a * Math.max(r0, r1), y1);
				}
				const tris: number[] = [];
				const n = closed ? seg : seg;
				for (let i = 0; i < n; i++) {
					const a = i * 2;
					const b = ((i + 1) % cols) * 2;
					tris.push(a, a + 1, b + 1, a, b + 1, b);
				}
				this.smooth(ps, ns, tris, uvs);
			}
			if (o?.caps) {
				for (const end of [0, profile.length - 1]) {
					const [r, y] = profile[end];
					if (r <= 1e-5) continue;
					const up = end === 0 ? -1 : 1;
					const ps: V3[] = [[0, y, 0]];
					const ns: V3[] = [[0, up, 0]];
					for (let i = 0; i <= seg; i++) {
						const a = (i / seg) * arc;
						ps.push([r * Math.cos(a), y, r * Math.sin(a) * sq]);
						ns.push([0, up, 0]);
					}
					const tris: number[] = [];
					for (let i = 1; i <= seg; i++) tris.push(0, up > 0 ? i + 1 : i, up > 0 ? i : i + 1);
					this.smooth(ps, ns, tris);
				}
			}
		};
		if (o) this.with(o, run);
		else run();
	}
	/** A round post from `a` to `b` (local space), radius `r0` at a and `r1` at b. */
	rod(a: V3, b: V3, r0: number, r1 = r0, seg = 8, o?: Opt & { caps?: boolean }) {
		this.tube([a, b], (t) => r0 + (r1 - r0) * t, seg, { caps: true, ...o });
	}

	/** A round section swept along `path` (local space); `radius` by t in [0, 1]. Smooth all over. */
	tube(path: V3[], radius: number | ((t: number) => number), sides: number, o?: Opt & { caps?: boolean; flat?: number }) {
		const run = () => {
			this.next();
			const n = path.length;
			const rad = (t: number) => (typeof radius === 'number' ? radius : radius(t));
			const ps: V3[] = [];
			const ns: V3[] = [];
			const uvs: number[] = [];
			// A frame carried along the path so the section does not twist.
			let tan = norm(sub(path[1], path[0]));
			let nx = norm(cross(Math.abs(tan[1]) > 0.9 ? [1, 0, 0] : [0, 1, 0], tan));
			let dist = 0;
			for (let i = 0; i < n; i++) {
				const t = i / (n - 1);
				const tn = norm(sub(path[Math.min(n - 1, i + 1)], path[Math.max(0, i - 1)]));
				// Carry the frame: take out what of the old normal runs along the new tangent.
				const d = nx[0] * tn[0] + nx[1] * tn[1] + nx[2] * tn[2];
				nx = norm([nx[0] - tn[0] * d, nx[1] - tn[1] * d, nx[2] - tn[2] * d]);
				tan = tn;
				const ny = cross(tan, nx);
				if (i > 0) dist += Math.hypot(...sub(path[i], path[i - 1]));
				const r = rad(t);
				const fl = o?.flat ?? 1;
				for (let k = 0; k <= sides; k++) {
					const a = (k / sides) * TAU;
					const dir = add(mulS(nx, Math.cos(a)), mulS(ny, Math.sin(a) * fl));
					ps.push(add(path[i], mulS(dir, r)));
					ns.push(dir);
					uvs.push(dist, (k / sides) * TAU * r);
				}
			}
			const tris: number[] = [];
			const w = sides + 1;
			for (let i = 0; i + 1 < n; i++)
				for (let k = 0; k < sides; k++) {
					const a = i * w + k;
					tris.push(a, a + w + 1, a + w, a, a + 1, a + w + 1);
				}
			this.smooth(ps, ns, tris, uvs);
			if (o?.caps) {
				for (const end of [0, n - 1]) {
					const dir = norm(end === 0 ? sub(path[0], path[1]) : sub(path[n - 1], path[n - 2]));
					const cps: V3[] = [path[end]];
					const cns: V3[] = [dir];
					for (let k = 0; k <= sides; k++) {
						cps.push(ps[end * w + k]);
						cns.push(dir);
					}
					const ct: number[] = [];
					for (let k = 1; k <= sides; k++) ct.push(0, end === 0 ? k : k + 1, end === 0 ? k + 1 : k);
					this.smooth(cps, cns, ct);
				}
			}
		};
		if (o) this.with(o, run);
		else run();
	}

	/**
	 * A polygon in the local xz plane (counter-clockwise seen from above, star-shaped about its centroid) pushed up
	 * from `y0` to `y1`: the top, the sides, no bottom.
	 */
	prism(poly: [number, number][], y0: number, y1: number, o?: Opt & { shadeLow?: number }) {
		const run = () => {
			this.next();
			const n = poly.length;
			let cx = 0;
			let cz = 0;
			for (const [x, z] of poly) {
				cx += x / n;
				cz += z / n;
			}
			const lo = o?.shadeLow ?? 1;
			for (let i = 0; i < n; i++) {
				const [ax, az] = poly[i];
				const [bx, bz] = poly[(i + 1) % n];
				this.tri([cx, y1, cz], [bx, y1, bz], [ax, y1, az]);
				const d = Math.hypot(bx - ax, bz - az);
				this.quad([bx, y0, bz], [ax, y0, az], [ax, y1, az], [bx, y1, bz], [0, y0, d, y0, d, y1, 0, y1], undefined, [lo, lo, 1, 1]);
			}
		};
		if (o) this.with(o, run);
		else run();
	}

	/**
	 * A stone: a sphere of `r` (per axis) pushed in and out by `bump(direction)` (0..1 in, about 1), smooth. Its
	 * flat-ish underside sits at local y = 0 when `sit` is set.
	 */
	blob(r: V3, bump: (d: V3) => number, o?: Opt & { rings?: number; seg?: number; sit?: boolean }) {
		const run = () => {
			this.next();
			const rings = o?.rings ?? 7;
			const seg = o?.seg ?? 10;
			const ps: V3[] = [];
			const at = (i: number, j: number): V3 => {
				const th = (i / rings) * Math.PI;
				const ph = (j / seg) * TAU;
				const d: V3 = [Math.sin(th) * Math.cos(ph), Math.cos(th), Math.sin(th) * Math.sin(ph)];
				const k = bump(d);
				let y = d[1] * r[1] * k;
				if (o?.sit) y = Math.max(y, -r[1] * 0.35) + r[1] * 0.35;
				return [d[0] * r[0] * k, y, d[2] * r[2] * k];
			};
			for (let i = 0; i <= rings; i++) for (let j = 0; j <= seg; j++) ps.push(at(i, j % seg));
			const w = seg + 1;
			const ns: V3[] = ps.map(() => [0, 0, 0]);
			const tris: number[] = [];
			for (let i = 0; i < rings; i++)
				for (let j = 0; j < seg; j++) {
					const a = i * w + j;
					tris.push(a, a + 1, a + w + 1, a, a + w + 1, a + w);
				}
			for (let t = 0; t < tris.length; t += 3) {
				const [a, b, c] = [tris[t], tris[t + 1], tris[t + 2]];
				const fn = cross(sub(ps[b], ps[a]), sub(ps[c], ps[a]));
				for (const v of [a, b, c]) ns[v] = add(ns[v], fn);
			}
			// The seam and the poles share positions: share their normals too.
			for (let i = 0; i <= rings; i++) {
				const s = add(ns[i * w], ns[i * w + seg]);
				ns[i * w] = s;
				ns[i * w + seg] = s;
			}
			for (const row of [0, rings]) {
				let s: V3 = [0, 0, 0];
				for (let j = 0; j <= seg; j++) s = add(s, ns[row * w + j]);
				for (let j = 0; j <= seg; j++) ns[row * w + j] = s;
			}
			this.smooth(ps, ns.map((n) => norm(n)), tris, ps.flatMap((p) => [p[0] + p[2], p[1]]));
		};
		if (o) this.with(o, run);
		else run();
	}

	/** The packed vertices and indices, cut to size. */
	finish(): { vertices: Uint8Array; indices: Uint32Array; nv: number; ni: number } {
		return { vertices: this.u8.subarray(0, this.nv * STRIDE), indices: this.idx.subarray(0, this.ni), nv: this.nv, ni: this.ni };
	}
}
