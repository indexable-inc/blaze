/** Vectors, 4x4 matrices and the camera the film's scenes and renderer share. */

export type Vec3 = [number, number, number];
export type Mat4 = Float32Array;
export type Rgb = readonly [number, number, number];

// ---------------------------------------------------------------------------------------------------------------
// Matrices (column-major, WebGPU clip depth 0..1)

export const m4 = {
	mul(a: Mat4, b: Mat4): Mat4 {
		const o = new Float32Array(16);
		for (let c = 0; c < 4; c++)
			for (let r = 0; r < 4; r++) o[c * 4 + r] = a[r]! * b[c * 4]! + a[4 + r]! * b[c * 4 + 1]! + a[8 + r]! * b[c * 4 + 2]! + a[12 + r]! * b[c * 4 + 3]!;
		return o;
	},
	perspective(fovy: number, aspect: number, near: number, far: number): Mat4 {
		const f = 1 / Math.tan(fovy / 2);
		const o = new Float32Array(16);
		o[0] = f / aspect;
		o[5] = f;
		o[10] = far / (near - far);
		o[11] = -1;
		o[14] = (near * far) / (near - far);
		return o;
	},
	lookAt(eye: Vec3, at: Vec3, up: Vec3): Mat4 {
		const z = norm(sub(eye, at));
		const x = norm(cross(up, z));
		const y = cross(z, x);
		return new Float32Array([x[0], y[0], z[0], 0, x[1], y[1], z[1], 0, x[2], y[2], z[2], 0, -dot(x, eye), -dot(y, eye), -dot(z, eye), 1]);
	},
	invert(m: Mat4): Mat4 {
		const o = new Float32Array(16);
		const [a00, a01, a02, a03, a10, a11, a12, a13, a20, a21, a22, a23, a30, a31, a32, a33] = m as unknown as number[];
		const b00 = a00! * a11! - a01! * a10!;
		const b01 = a00! * a12! - a02! * a10!;
		const b02 = a00! * a13! - a03! * a10!;
		const b03 = a01! * a12! - a02! * a11!;
		const b04 = a01! * a13! - a03! * a11!;
		const b05 = a02! * a13! - a03! * a12!;
		const b06 = a20! * a31! - a21! * a30!;
		const b07 = a20! * a32! - a22! * a30!;
		const b08 = a20! * a33! - a23! * a30!;
		const b09 = a21! * a32! - a22! * a31!;
		const b10 = a21! * a33! - a23! * a31!;
		const b11 = a22! * a33! - a23! * a32!;
		const det = b00 * b11 - b01 * b10 + b02 * b09 + b03 * b08 - b04 * b07 + b05 * b06 || 1e-9;
		const d = 1 / det;
		o[0] = (a11! * b11 - a12! * b10 + a13! * b09) * d;
		o[1] = (a02! * b10 - a01! * b11 - a03! * b09) * d;
		o[2] = (a31! * b05 - a32! * b04 + a33! * b03) * d;
		o[3] = (a22! * b04 - a21! * b05 - a23! * b03) * d;
		o[4] = (a12! * b08 - a10! * b11 - a13! * b07) * d;
		o[5] = (a00! * b11 - a02! * b08 + a03! * b07) * d;
		o[6] = (a32! * b02 - a30! * b05 - a33! * b01) * d;
		o[7] = (a20! * b05 - a22! * b02 + a23! * b01) * d;
		o[8] = (a10! * b10 - a11! * b08 + a13! * b06) * d;
		o[9] = (a01! * b08 - a00! * b10 - a03! * b06) * d;
		o[10] = (a30! * b04 - a31! * b02 + a33! * b00) * d;
		o[11] = (a21! * b02 - a20! * b04 - a23! * b00) * d;
		o[12] = (a11! * b07 - a10! * b09 - a12! * b06) * d;
		o[13] = (a00! * b09 - a01! * b07 + a02! * b06) * d;
		o[14] = (a31! * b01 - a30! * b03 - a32! * b00) * d;
		o[15] = (a20! * b03 - a21! * b01 + a22! * b00) * d;
		return o;
	},
};

export const sub = (a: Vec3, b: Vec3): Vec3 => [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
export const add = (a: Vec3, b: Vec3): Vec3 => [a[0] + b[0], a[1] + b[1], a[2] + b[2]];
export const scale = (a: Vec3, k: number): Vec3 => [a[0] * k, a[1] * k, a[2] * k];
export const dot = (a: Vec3, b: Vec3) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
export const cross = (a: Vec3, b: Vec3): Vec3 => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
export const norm = (a: Vec3): Vec3 => {
	const l = Math.hypot(a[0], a[1], a[2]) || 1;
	return [a[0] / l, a[1] / l, a[2] / l];
};

export type Camera = { eye: Vec3; at: Vec3; fov: number; roll?: number };
