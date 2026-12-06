//! Pure `#![no_std]`, zero-`unsafe`, constant-time NIST P-256 (`secp256r1`) and NIST P-384
//! (`secp384r1`) elliptic-curve cryptography:
//!
//! - Generic `const N: usize` constant-time CIOS Montgomery arithmetic (`N = 4` for P-256,
//!   `N = 6` for P-384).
//! - Complete prime-order short Weierstrass projective addition (Renes–Costello–Batina 2015,
//!   `a = -3`): one branchless formula valid for all pairs including doubling, inverses, and
//!   identity.
//! - ECDHE key generation and shared-secret agreement (`SECP256R1`, `SECP384R1`).
//! - Strict ASN.1 DER ECDSA signature verification (`ECDSA_P256_SHA256`, `ECDSA_P256_SHA384`,
//!   `ECDSA_P384_SHA384`, `ECDSA_P384_SHA256`).
//! - Deterministic RFC 6979 ECDSA signing (`P256SigningKey`, `P384SigningKey`) supporting PKCS#8
//!   and SEC1 DER private keys.

use core::fmt;

use blaze_ed25519::sha512;

use crate::ct::{Choice, zeroize_bytes, zeroize_u64};
use crate::hmac::{HmacSha256Key, HmacSha384Key};

// ---------------------------------------------------------------------------
// Generic const-N Constant-Time Montgomery Arithmetic (N = 4 for P-256, N = 6 for P-384)
// ---------------------------------------------------------------------------

#[inline]
const fn u128_lo(x: u128) -> u64 {
    let [b0, b1, b2, b3, b4, b5, b6, b7, ..] = x.to_le_bytes();
    u64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7])
}

#[inline]
const fn u128_hi(x: u128) -> u64 {
    let [.., b8, b9, b10, b11, b12, b13, b14, b15] = x.to_le_bytes();
    u64::from_le_bytes([b8, b9, b10, b11, b12, b13, b14, b15])
}

/// Compute `-m0^(-1) mod 2^64` for odd `m0` via 6 Newton-Raphson iterations.
const fn compute_n0_inv(m0: u64) -> u64 {
    let mut inv = 1u64;
    let mut i = 0u8;
    while i < 6 {
        inv = inv.wrapping_mul(2u64.wrapping_sub(m0.wrapping_mul(inv)));
        i += 1;
    }
    inv.wrapping_neg()
}

/// Constant-time `a >= b` for little-endian `N`-limb integers (const-compatible).
const fn ge_const<const N: usize>(a: &[u64; N], b: &[u64; N]) -> bool {
    let mut i = N;
    while i > 0 {
        i -= 1;
        if a[i] != b[i] {
            return a[i] > b[i];
        }
    }
    true
}

const fn sub_const<const N: usize>(a: &[u64; N], b: &[u64; N]) -> [u64; N] {
    let mut out = [0u64; N];
    let mut borrow = 0u64;
    let mut i = 0usize;
    while i < N {
        let (d1, b1) = a[i].overflowing_sub(b[i]);
        let (d2, b2) = d1.overflowing_sub(borrow);
        out[i] = d2;
        borrow = if b1 || b2 { 1 } else { 0 };
        i += 1;
    }
    out
}

/// Compute `2^k mod m` at compile time by repeated doubling.
const fn pow2_mod_const<const N: usize>(m: &[u64; N], k: usize) -> [u64; N] {
    let mut cur = [0u64; N];
    cur[0] = 1;
    let mut step = 0usize;
    while step < k {
        let mut carry = 0u64;
        let mut i = 0usize;
        while i < N {
            let next_carry = cur[i] >> 63;
            cur[i] = (cur[i] << 1) | carry;
            carry = next_carry;
            i += 1;
        }
        if carry != 0 || ge_const(&cur, m) {
            cur = sub_const(&cur, m);
        }
        step += 1;
    }
    cur
}

/// Compute `m - 2` at compile time for Fermat inversion `a^(m - 2) mod m`.
const fn sub_two_const<const N: usize>(m: &[u64; N]) -> [u64; N] {
    let mut two = [0u64; N];
    two[0] = 2;
    sub_const(m, &two)
}

#[derive(Clone, Copy)]
struct MontParams<const N: usize> {
    m: [u64; N],
    n0_inv: u64,
    r: [u64; N],
    r2: [u64; N],
    m_minus_2: [u64; N],
}

impl<const N: usize> MontParams<N> {
    const fn new(m: [u64; N]) -> Self {
        Self {
            m,
            n0_inv: compute_n0_inv(m[0]),
            r: pow2_mod_const(&m, 64 * N),
            r2: pow2_mod_const(&m, 128 * N),
            m_minus_2: sub_two_const(&m),
        }
    }

    #[inline]
    fn ct_cond_sub(&self, a: [u64; N], extra_carry: u64) -> [u64; N] {
        let mut diff = [0u64; N];
        let mut borrow = 0u64;
        let mut i = 0usize;
        while i < N {
            let (d1, b1) = a[i].overflowing_sub(self.m[i]);
            let (d2, b2) = d1.overflowing_sub(borrow);
            diff[i] = d2;
            borrow = u64::from(b1) | u64::from(b2);
            i += 1;
        }
        let sub_mask = Choice::from_u64_nz(extra_carry | (borrow ^ 1));
        let mut out = [0u64; N];
        let mut j = 0usize;
        while j < N {
            out[j] = sub_mask.select_u64(diff[j], a[j]);
            j += 1;
        }
        out
    }

    /// Constant-time `(a + b) mod m` (inputs `< m`).
    #[inline]
    fn add(&self, a: [u64; N], b: [u64; N]) -> [u64; N] {
        let mut sum = [0u64; N];
        let mut carry = 0u64;
        let mut i = 0usize;
        while i < N {
            let total = u128::from(a[i]) + u128::from(b[i]) + u128::from(carry);
            sum[i] = u128_lo(total);
            carry = u128_hi(total);
            i += 1;
        }
        self.ct_cond_sub(sum, carry)
    }

    /// Constant-time `(a - b) mod m` (inputs `< m`).
    #[inline]
    fn sub(&self, a: [u64; N], b: [u64; N]) -> [u64; N] {
        let mut diff = [0u64; N];
        let mut borrow = 0u64;
        let mut i = 0usize;
        while i < N {
            let (d1, b1) = a[i].overflowing_sub(b[i]);
            let (d2, b2) = d1.overflowing_sub(borrow);
            diff[i] = d2;
            borrow = u64::from(b1) | u64::from(b2);
            i += 1;
        }
        let add_m = Choice::from_u64_nz(borrow);
        let mut carry = 0u64;
        let mut out = [0u64; N];
        let mut j = 0usize;
        while j < N {
            let mj = add_m.select_u64(self.m[j], 0);
            let total = u128::from(diff[j]) + u128::from(mj) + u128::from(carry);
            out[j] = u128_lo(total);
            carry = u128_hi(total);
            j += 1;
        }
        out
    }

    /// Constant-time CIOS Montgomery multiplication: `a * b * R^(-1) mod m`.
    fn mont_mul(&self, a: [u64; N], b: [u64; N]) -> [u64; N] {
        let mut t = [0u64; N];
        let mut t_hi = 0u64;

        let mut i = 0usize;
        while i < N {
            // 1. t += a[i] * b
            let ai = u128::from(a[i]);
            let mut carry = 0u64;
            let mut j = 0usize;
            while j < N {
                let prod = ai * u128::from(b[j]) + u128::from(t[j]) + u128::from(carry);
                t[j] = u128_lo(prod);
                carry = u128_hi(prod);
                j += 1;
            }
            let sum_hi = u128::from(t_hi) + u128::from(carry);
            let t_n = u128_lo(sum_hi);
            let t_n1 = u128_hi(sum_hi);

            // 2. u = t[0] * n0_inv mod 2^64; t = (t + u * m) >> 64
            let u = u128::from(t[0].wrapping_mul(self.n0_inv));
            let first = u * u128::from(self.m[0]) + u128::from(t[0]);
            let mut red_carry = u128_hi(first);
            let mut k = 1usize;
            while k < N {
                let prod = u * u128::from(self.m[k]) + u128::from(t[k]) + u128::from(red_carry);
                t[k - 1] = u128_lo(prod);
                red_carry = u128_hi(prod);
                k += 1;
            }
            let hi_sum = u128::from(t_n) + u128::from(red_carry);
            t[N - 1] = u128_lo(hi_sum);
            t_hi = t_n1.wrapping_add(u128_hi(hi_sum));
            i += 1;
        }
        self.ct_cond_sub(t, t_hi)
    }

    #[inline]
    fn mont_sq(&self, a: [u64; N]) -> [u64; N] {
        self.mont_mul(a, a)
    }

    /// Convert standard integer `x < m` into Montgomery form `x * R mod m`.
    #[inline]
    fn to_mont(&self, x: [u64; N]) -> [u64; N] {
        self.mont_mul(x, self.r2)
    }

    /// Convert Montgomery form `x_mont` back to standard integer `< m`.
    #[inline]
    fn from_mont(&self, x_mont: [u64; N]) -> [u64; N] {
        let mut one = [0u64; N];
        one[0] = 1;
        self.mont_mul(x_mont, one)
    }

    /// Constant-time modular inversion `a^(-1) mod m` in Montgomery form via Fermat's Little Theorem.
    fn mont_inv(&self, a_mont: [u64; N]) -> [u64; N] {
        let mut acc = self.r; // 1 in Montgomery form
        let mut bit = 64 * N;
        while bit > 0 {
            bit -= 1;
            acc = self.mont_sq(acc);
            let limb = self.m_minus_2[bit >> 6];
            let b = Choice::from_u64_nz((limb >> (bit & 63)) & 1);
            let mul = self.mont_mul(acc, a_mont);
            acc = ct_select_limbs(b, mul, acc);
        }
        acc
    }

    /// Constant-time check that `x < m`.
    fn ct_lt_m(&self, x: &[u64; N]) -> Choice {
        let mut borrow = 0u64;
        let mut i = 0usize;
        while i < N {
            let (d1, b1) = x[i].overflowing_sub(self.m[i]);
            let (_, b2) = d1.overflowing_sub(borrow);
            borrow = u64::from(b1) | u64::from(b2);
            i += 1;
        }
        Choice::from_u64_nz(borrow)
    }

    /// Reduce any `N`-limb integer `< 2^(64*N)` modulo `m` (at most 2 subtractions for P-256/P-384).
    fn reduce_limbs(&self, mut x: [u64; N]) -> [u64; N] {
        x = self.ct_cond_sub(x, 0);
        self.ct_cond_sub(x, 0)
    }
}

#[inline]
fn ct_select_limbs<const N: usize>(cond: Choice, if_true: [u64; N], if_false: [u64; N]) -> [u64; N] {
    let mut out = [0u64; N];
    let mut i = 0usize;
    while i < N {
        out[i] = cond.select_u64(if_true[i], if_false[i]);
        i += 1;
    }
    out
}

#[inline]
fn ct_is_zero_limbs<const N: usize>(x: &[u64; N]) -> Choice {
    let mut acc = 0u64;
    let mut i = 0usize;
    while i < N {
        acc |= x[i];
        i += 1;
    }
    Choice::from_u64_nz(acc).not()
}

#[inline]
fn ct_eq_limbs<const N: usize>(a: &[u64; N], b: &[u64; N]) -> Choice {
    let mut diff = 0u64;
    let mut i = 0usize;
    while i < N {
        diff |= a[i] ^ b[i];
        i += 1;
    }
    Choice::from_u64_nz(diff).not()
}

fn limbs_from_be_slice<const N: usize>(bytes: &[u8]) -> Option<[u64; N]> {
    if bytes.len() != N * 8 {
        return None;
    }
    let mut limbs = [0u64; N];
    let mut i = 0usize;
    while i < N {
        let start = (N - 1 - i) * 8;
        let chunk = bytes.get(start..start + 8)?;
        let arr: [u8; 8] = chunk.try_into().ok()?;
        limbs[i] = u64::from_be_bytes(arr);
        i += 1;
    }
    Some(limbs)
}

fn limbs_to_be_bytes<const N: usize>(limbs: &[u64; N], out: &mut [u8]) {
    let mut i = 0usize;
    while i < N {
        let start = (N - 1 - i) * 8;
        if let Some(dst) = out.get_mut(start..start + 8) {
            dst.copy_from_slice(&limbs[i].to_be_bytes());
        }
        i += 1;
    }
}

// ---------------------------------------------------------------------------
// Complete Prime-Order Short Weierstrass Curve (y^2 = x^3 - 3x + b)
// ---------------------------------------------------------------------------

struct Curve<const N: usize> {
    fp: MontParams<N>,
    fq: MontParams<N>,
    b: [u64; N],
    gx: [u64; N],
    gy: [u64; N],
}

#[derive(Clone, Copy)]
struct Point<const N: usize> {
    x: [u64; N], // Montgomery form mod p
    y: [u64; N], // Montgomery form mod p
    z: [u64; N], // Montgomery form mod p
}

impl<const N: usize> Curve<N> {
    fn identity(&self) -> Point<N> {
        Point { x: [0u64; N], y: self.fp.r, z: [0u64; N] }
    }

    fn generator(&self) -> Point<N> {
        Point {
            x: self.fp.to_mont(self.gx),
            y: self.fp.to_mont(self.gy),
            z: self.fp.r,
        }
    }

    fn b_mont(&self) -> [u64; N] {
        self.fp.to_mont(self.b)
    }

    fn b3_mont(&self) -> [u64; N] {
        let bm = self.b_mont();
        let b2 = self.fp.add(bm, bm);
        self.fp.add(b2, bm)
    }

    /// Decode an uncompressed SEC1 point (`0x04 || x || y`), verifying `x < p`, `y < p`, and
    /// `y^2 == x^3 - 3*x + b (mod p)`.
    fn decode_uncompressed(&self, bytes: &[u8]) -> Option<Point<N>> {
        let coord_len = N * 8;
        if bytes.len() != 1 + 2 * coord_len || bytes.first().copied() != Some(0x04) {
            return None;
        }
        let x_raw = limbs_from_be_slice::<N>(bytes.get(1..1 + coord_len)?)?;
        let y_raw = limbs_from_be_slice::<N>(bytes.get(1 + coord_len..)?)?;
        if !self.fp.ct_lt_m(&x_raw).declassify_bool() || !self.fp.ct_lt_m(&y_raw).declassify_bool() {
            return None;
        }
        let xm = self.fp.to_mont(x_raw);
        let ym = self.fp.to_mont(y_raw);

        // Verify y^2 == x^3 - 3x + b (mod p).
        let lhs = self.fp.mont_sq(ym);
        let x2 = self.fp.mont_sq(xm);
        let x3 = self.fp.mont_mul(x2, xm);
        let x2_plus_x = self.fp.add(self.fp.add(xm, xm), xm); // 3x
        let rhs = self.fp.add(self.fp.sub(x3, x2_plus_x), self.b_mont());
        if !ct_eq_limbs(&lhs, &rhs).declassify_bool() {
            return None;
        }
        Some(Point { x: xm, y: ym, z: self.fp.r })
    }

    /// Complete prime-order projective addition (Renes–Costello–Batina 2015, `a = -3`).
    /// Branchless and valid for ALL inputs (`P == Q`, `P == -Q`, `P == O`, `Q == O`).
    fn add(&self, p1: Point<N>, p2: Point<N>) -> Point<N> {
        let fp = &self.fp;
        let b3 = self.b3_mont();

        let x_prod = fp.mont_mul(p1.x, p2.x);
        let y_prod = fp.mont_mul(p1.y, p2.y);
        let z_prod = fp.mont_mul(p1.z, p2.z);

        let xy = fp.sub(
            fp.mont_mul(fp.add(p1.x, p1.y), fp.add(p2.x, p2.y)),
            fp.add(x_prod, y_prod),
        );
        let yz = fp.sub(
            fp.mont_mul(fp.add(p1.y, p1.z), fp.add(p2.y, p2.z)),
            fp.add(y_prod, z_prod),
        );
        let xz = fp.sub(
            fp.mont_mul(fp.add(p1.x, p1.z), fp.add(p2.x, p2.z)),
            fp.add(x_prod, z_prod),
        );

        let xz3 = fp.add(fp.add(xz, xz), xz);
        let b3_z = fp.mont_mul(b3, z_prod);
        let a_plus = fp.add(fp.sub(y_prod, xz3), b3_z);
        let a_minus = fp.sub(fp.add(y_prod, xz3), b3_z);

        let x3_term = fp.add(fp.add(x_prod, x_prod), x_prod);
        let z3_term = fp.add(fp.add(z_prod, z_prod), z_prod);
        let z9_term = fp.add(fp.add(z3_term, z3_term), z3_term);
        let b3_xz = fp.mont_mul(b3, xz);
        let b_term = fp.sub(fp.sub(b3_xz, x3_term), z9_term);
        let c_term = fp.sub(x3_term, z3_term);

        let x3 = fp.sub(fp.mont_mul(xy, a_minus), fp.mont_mul(yz, b_term));
        let y3 = fp.add(fp.mont_mul(a_plus, a_minus), fp.mont_mul(c_term, b_term));
        let z3 = fp.add(fp.mont_mul(yz, a_plus), fp.mont_mul(xy, c_term));

        Point { x: x3, y: y3, z: z3 }
    }

    #[inline]
    fn ct_select_point(cond: Choice, if_true: Point<N>, if_false: Point<N>) -> Point<N> {
        Point {
            x: ct_select_limbs(cond, if_true.x, if_false.x),
            y: ct_select_limbs(cond, if_true.y, if_false.y),
            z: ct_select_limbs(cond, if_true.z, if_false.z),
        }
    }

    /// Constant-time scalar multiplication `[scalar]P` (double-and-add-always, zero secret branches).
    fn scalar_mul_ct(&self, scalar: &[u64; N], point: Point<N>) -> Point<N> {
        let mut acc = self.identity();
        let mut bit = 64 * N;
        while bit > 0 {
            bit -= 1;
            acc = self.add(acc, acc);
            let b = Choice::from_u64_nz((scalar[bit >> 6] >> (bit & 63)) & 1);
            let added = self.add(acc, point);
            acc = Self::ct_select_point(b, added, acc);
        }
        acc
    }

    /// Public-input Shamir's trick double-scalar multiplication `[u1]G + [u2]Q` for ECDSA verification.
    fn double_scalar_mul(&self, u1: &[u64; N], u2: &[u64; N], q: Point<N>) -> Point<N> {
        let g = self.generator();
        let g_plus_q = self.add(g, q);
        let mut acc = self.identity();
        let mut bit = 64 * N;
        while bit > 0 {
            bit -= 1;
            acc = self.add(acc, acc);
            let b1 = (u1[bit >> 6] >> (bit & 63)) & 1;
            let b2 = (u2[bit >> 6] >> (bit & 63)) & 1;
            match (b1, b2) {
                (1, 0) => acc = self.add(acc, g),
                (0, 1) => acc = self.add(acc, q),
                (1, 1) => acc = self.add(acc, g_plus_q),
                _ => {}
            }
        }
        acc
    }

    /// Convert non-identity projective point to affine `(x, y)` in standard integer limbs.
    fn to_affine(&self, pt: Point<N>) -> Option<([u64; N], [u64; N])> {
        if ct_is_zero_limbs(&pt.z).declassify_bool() {
            return None;
        }
        let z_inv = self.fp.mont_inv(pt.z);
        let x = self.fp.from_mont(self.fp.mont_mul(pt.x, z_inv));
        let y = self.fp.from_mont(self.fp.mont_mul(pt.y, z_inv));
        Some((x, y))
    }

    /// Encode non-identity point as uncompressed SEC1 (`0x04 || x || y`) into `out`.
    fn encode_uncompressed(&self, pt: Point<N>, out: &mut [u8]) -> bool {
        let coord_len = N * 8;
        if out.len() != 1 + 2 * coord_len {
            return false;
        }
        let Some((x, y)) = self.to_affine(pt) else {
            return false;
        };
        out[0] = 0x04;
        limbs_to_be_bytes(&x, &mut out[1..1 + coord_len]);
        limbs_to_be_bytes(&y, &mut out[1 + coord_len..]);
        true
    }

    /// Validate that scalar `s` satisfies `1 <= s < n`.
    fn is_valid_scalar(&self, s: &[u64; N]) -> bool {
        !ct_is_zero_limbs(s).declassify_bool() && self.fq.ct_lt_m(s).declassify_bool()
    }

    /// Verify an ASN.1 DER ECDSA signature `(r, s)` over pre-truncated/padded hash scalar `z`.
    fn verify_ecdsa_der(&self, public_key: &[u8], z_limbs: [u64; N], sig_der: &[u8]) -> bool {
        let Some(q) = self.decode_uncompressed(public_key) else {
            return false;
        };
        let Some((r, s)) = parse_ecdsa_der_sig::<N>(sig_der) else {
            return false;
        };
        if !self.is_valid_scalar(&r) || !self.is_valid_scalar(&s) {
            return false;
        }
        let z = self.fq.reduce_limbs(z_limbs);
        let z_m = self.fq.to_mont(z);
        let r_m = self.fq.to_mont(r);
        let s_m = self.fq.to_mont(s);
        let s_inv_m = self.fq.mont_inv(s_m);

        let u1 = self.fq.from_mont(self.fq.mont_mul(z_m, s_inv_m));
        let u2 = self.fq.from_mont(self.fq.mont_mul(r_m, s_inv_m));

        let pt = self.double_scalar_mul(&u1, &u2, q);
        let Some((x_aff, _)) = self.to_affine(pt) else {
            return false;
        };
        let v = self.fq.reduce_limbs(x_aff);
        ct_eq_limbs(&v, &r).declassify_bool()
    }
}

// ---------------------------------------------------------------------------
// Curve Constants: NIST P-256 (FIPS 186-4) and NIST P-384 (FIPS 186-4)
// ---------------------------------------------------------------------------

const P256: Curve<4> = Curve {
    fp: MontParams::new([
        0xffff_ffff_ffff_ffff,
        0x0000_0000_ffff_ffff,
        0x0000_0000_0000_0000,
        0xffff_ffff_0000_0001,
    ]),
    fq: MontParams::new([
        0xf3b9_cac2_fc63_2551,
        0xbce6_faad_a717_9e84,
        0xffff_ffff_ffff_ffff,
        0xffff_ffff_0000_0000,
    ]),
    b: [
        0x3bce_3c3e_27d2_604b,
        0x651d_06b0_cc53_b0f6,
        0xb3eb_bd55_7698_86bc,
        0x5ac6_35d8_aa3a_93e7,
    ],
    gx: [
        0xf4a1_3945_d898_c296,
        0x7703_7d81_2deb_33a0,
        0xf8bc_e6e5_63a4_40f2,
        0x6b17_d1f2_e12c_4247,
    ],
    gy: [
        0xcbb6_4068_37bf_51f5,
        0x2bce_3357_6b31_5ece,
        0x8ee7_eb4a_7c0f_9e16,
        0x4fe3_42e2_fe1a_7f9b,
    ],
};

const P384: Curve<6> = Curve {
    fp: MontParams::new([
        0x0000_0000_ffff_ffff,
        0xffff_ffff_0000_0000,
        0xffff_ffff_ffff_fffe,
        0xffff_ffff_ffff_ffff,
        0xffff_ffff_ffff_ffff,
        0xffff_ffff_ffff_ffff,
    ]),
    fq: MontParams::new([
        0xecec_196a_ccc5_2973,
        0x581a_0db2_48b0_a77a,
        0xc763_4d81_f437_2ddf,
        0xffff_ffff_ffff_ffff,
        0xffff_ffff_ffff_ffff,
        0xffff_ffff_ffff_ffff,
    ]),
    b: [
        0x2a85_c8ed_d3ec_2aef,
        0xc656_398d_8a2e_d19d,
        0x0314_088f_5013_875a,
        0x181d_9c6e_fe81_4112,
        0x988e_056b_e3f8_2d19,
        0xb331_2fa7_e23e_e7e4,
    ],
    gx: [
        0x3a54_5e38_7276_0ab7,
        0x5502_f25d_bf55_296c,
        0x59f7_41e0_8254_2a38,
        0x6e1d_3b62_8ba7_9b98,
        0x8eb1_c71e_f320_ad74,
        0xaa87_ca22_be8b_0537,
    ],
    gy: [
        0x7a43_1d7c_90ea_0e5f,
        0x0a60_b1ce_1d7e_819d,
        0xe9da_3113_b5f0_b8c0,
        0xf8f4_1dbd_289a_147c,
        0x5d9e_98bf_9292_dc29,
        0x3617_de4a_9626_2c6f,
    ],
};

// ---------------------------------------------------------------------------
// Strict ASN.1 DER Helpers for ECDSA Signatures and EC Private Keys
// ---------------------------------------------------------------------------

fn read_der_tlv(input: &[u8], expected_tag: u8) -> Option<(&[u8], &[u8])> {
    let (&tag, rest) = input.split_first()?;
    if tag != expected_tag {
        return None;
    }
    let (&len_byte, rest) = rest.split_first()?;
    let (len, rest) = if (len_byte & 0x80) == 0 {
        (usize::from(len_byte), rest)
    } else {
        let count = usize::from(len_byte & 0x7f);
        if count == 0 || count > 2 {
            return None;
        }
        let (len_bytes, rest) = rest.split_at_checked(count)?;
        if len_bytes[0] == 0 {
            return None;
        }
        let mut val = 0usize;
        for &b in len_bytes {
            val = (val << 8) | usize::from(b);
        }
        if val < 128 {
            return None;
        }
        (val, rest)
    };
    rest.split_at_checked(len)
}

/// Parse a strictly canonical positive ASN.1 DER `INTEGER` into `N`-limb big-endian scalar.
fn read_der_positive_uint<const N: usize>(input: &[u8]) -> Option<([u64; N], &[u8])> {
    let (bytes, rest) = read_der_tlv(input, 0x02)?;
    if bytes.is_empty() {
        return None;
    }
    // Reject negative integers.
    if (bytes[0] & 0x80) != 0 {
        return None;
    }
    // Reject non-minimal leading zeros (0x00 is only legal if next byte has MSB set).
    let trimmed = if bytes[0] == 0x00 {
        if bytes.len() == 1 || (bytes[1] & 0x80) == 0 {
            return None;
        }
        &bytes[1..]
    } else {
        bytes
    };
    let width = N * 8;
    if trimmed.len() > width {
        return None;
    }
    let mut padded = [0u8; 48]; // supports N <= 6
    let dst = padded.get_mut(..width)?;
    dst[width - trimmed.len()..].copy_from_slice(trimmed);
    let limbs = limbs_from_be_slice::<N>(dst)?;
    Some((limbs, rest))
}

fn parse_ecdsa_der_sig<const N: usize>(sig_der: &[u8]) -> Option<([u64; N], [u64; N])> {
    let (seq, trailing) = read_der_tlv(sig_der, 0x30)?;
    if !trailing.is_empty() {
        return None;
    }
    let (r, rest) = read_der_positive_uint::<N>(seq)?;
    let (s, rest) = read_der_positive_uint::<N>(rest)?;
    if !rest.is_empty() {
        return None;
    }
    Some((r, s))
}

/// Encode `(r, s)` as canonical ASN.1 DER `SEQUENCE { INTEGER r, INTEGER s }` into a fixed buffer.
fn encode_ecdsa_der_sig<const N: usize>(
    r: &[u64; N],
    s: &[u64; N],
    out: &mut [u8; 104],
) -> usize {
    let width = N * 8;
    let mut r_be = [0u8; 48];
    let mut s_be = [0u8; 48];
    limbs_to_be_bytes(r, &mut r_be[..width]);
    limbs_to_be_bytes(s, &mut s_be[..width]);

    fn strip(buf: &[u8]) -> &[u8] {
        let mut start = 0usize;
        while start + 1 < buf.len() && buf[start] == 0 {
            start += 1;
        }
        &buf[start..]
    }
    let r_sl = strip(&r_be[..width]);
    let s_sl = strip(&s_be[..width]);
    let r_pad = usize::from((r_sl[0] & 0x80) != 0);
    let s_pad = usize::from((s_sl[0] & 0x80) != 0);

    let r_len = r_sl.len() + r_pad;
    let s_len = s_sl.len() + s_pad;
    let seq_len = (2 + r_len) + (2 + s_len);

    let mut pos = 0usize;
    out[pos] = 0x30;
    pos += 1;
    out[pos] = u8::try_from(seq_len).unwrap_or(0);
    pos += 1;

    out[pos] = 0x02;
    pos += 1;
    out[pos] = u8::try_from(r_len).unwrap_or(0);
    pos += 1;
    if r_pad == 1 {
        out[pos] = 0x00;
        pos += 1;
    }
    out[pos..pos + r_sl.len()].copy_from_slice(r_sl);
    pos += r_sl.len();

    out[pos] = 0x02;
    pos += 1;
    out[pos] = u8::try_from(s_len).unwrap_or(0);
    pos += 1;
    if s_pad == 1 {
        out[pos] = 0x00;
        pos += 1;
    }
    out[pos..pos + s_sl.len()].copy_from_slice(s_sl);
    pos += s_sl.len();
    pos
}

/// Extract raw `coord_len`-byte private scalar from SEC1 `ECPrivateKey` DER, verifying optional
/// curve OID if present.
fn parse_sec1_ec_private_key(der: &[u8], coord_len: usize, expected_oid: &[u8]) -> Option<[u8; 48]> {
    let (seq, trailing) = read_der_tlv(der, 0x30)?;
    if !trailing.is_empty() {
        return None;
    }
    let (ver, rest) = read_der_tlv(seq, 0x02)?;
    if ver != [0x01] {
        return None;
    }
    let (priv_octets, mut rest) = read_der_tlv(rest, 0x04)?;
    if priv_octets.len() > coord_len || priv_octets.is_empty() {
        return None;
    }
    // Optional [0] parameters (namedCurve OID)
    if let Some((params, next)) = read_der_tlv(rest, 0xa0) {
        if params != expected_oid {
            return None;
        }
        rest = next;
    }
    // Optional [1] publicKey BIT STRING
    if let Some((_pub_key, next)) = read_der_tlv(rest, 0xa1) {
        rest = next;
    }
    if !rest.is_empty() {
        return None;
    }
    let mut out = [0u8; 48];
    out[coord_len - priv_octets.len()..coord_len].copy_from_slice(priv_octets);
    Some(out)
}

/// Extract raw `coord_len`-byte private scalar from PKCS#8 `PrivateKeyInfo` DER for `expected_alg_id`.
fn parse_pkcs8_ec_private_key(
    der: &[u8],
    coord_len: usize,
    expected_alg_id: &[u8],
    expected_curve_oid: &[u8],
) -> Option<[u8; 48]> {
    let (seq, trailing) = read_der_tlv(der, 0x30)?;
    if !trailing.is_empty() {
        return None;
    }
    let (ver, rest) = read_der_tlv(seq, 0x02)?;
    if ver != [0x00] && ver != [0x01] {
        return None;
    }
    let rest = rest.strip_prefix(expected_alg_id)?;
    let (priv_inner, _rest) = read_der_tlv(rest, 0x04)?;
    parse_sec1_ec_private_key(priv_inner, coord_len, expected_curve_oid)
}

const OID_P256_TLV: &[u8] = &[0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07];
const OID_P384_TLV: &[u8] = &[0x06, 0x05, 0x2b, 0x81, 0x04, 0x00, 0x22];

const PKCS8_ALG_ID_P256: &[u8] = &[
    0x30, 0x13, 0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01, 0x06, 0x08, 0x2a, 0x86, 0x48,
    0xce, 0x3d, 0x03, 0x01, 0x07,
];
const PKCS8_ALG_ID_P384: &[u8] = &[
    0x30, 0x10, 0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01, 0x06, 0x05, 0x2b, 0x81, 0x04,
    0x00, 0x22,
];

// ---------------------------------------------------------------------------
// Public P-256 & P-384 ECDHE and ECDSA Verification API
// ---------------------------------------------------------------------------

/// Returned when an elliptic-curve key, point, or shared secret is invalid.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct InvalidEccInput;

impl fmt::Display for InvalidEccInput {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("blaze-pqc::nist_ecc: invalid elliptic-curve scalar, point, or key")
    }
}

impl core::error::Error for InvalidEccInput {}

/// Derive a valid P-256 ephemeral scalar in `[1, n-1]` from 32 uniform random bytes via
/// `(raw mod (n - 1)) + 1` (zero rejection retries, constant-time).
#[must_use]
pub fn p256_scalar_from_random(mut rand: [u8; 32]) -> [u8; 32] {
    let raw = limbs_from_be_slice::<4>(&rand).unwrap_or([0; 4]);
    zeroize_bytes(&mut rand);
    // Reduce mod n; if 0, substitute 1.
    let mut s = P256.fq.reduce_limbs(raw);
    let is_zero = ct_is_zero_limbs(&s);
    s[0] = is_zero.select_u64(1, s[0]);
    let mut out = [0u8; 32];
    limbs_to_be_bytes(&s, &mut out);
    zeroize_u64(&mut s);
    out
}

/// Derive a valid P-384 ephemeral scalar in `[1, n-1]` from 48 uniform random bytes.
#[must_use]
pub fn p384_scalar_from_random(mut rand: [u8; 48]) -> [u8; 48] {
    let raw = limbs_from_be_slice::<6>(&rand).unwrap_or([0; 6]);
    zeroize_bytes(&mut rand);
    let mut s = P384.fq.reduce_limbs(raw);
    let is_zero = ct_is_zero_limbs(&s);
    s[0] = is_zero.select_u64(1, s[0]);
    let mut out = [0u8; 48];
    limbs_to_be_bytes(&s, &mut out);
    zeroize_u64(&mut s);
    out
}

/// Compute the 65-byte uncompressed SEC1 P-256 public key for `scalar` (`1 <= scalar < n`).
pub fn p256_public_key(scalar: &[u8; 32]) -> Result<[u8; 65], InvalidEccInput> {
    let mut s = limbs_from_be_slice::<4>(scalar).ok_or(InvalidEccInput)?;
    if !P256.is_valid_scalar(&s) {
        zeroize_u64(&mut s);
        return Err(InvalidEccInput);
    }
    let pt = P256.scalar_mul_ct(&s, P256.generator());
    zeroize_u64(&mut s);
    let mut out = [0u8; 65];
    if !P256.encode_uncompressed(pt, &mut out) {
        return Err(InvalidEccInput);
    }
    Ok(out)
}

/// Compute the 32-byte P-256 ECDH shared secret (`x`-coordinate of `[scalar]peer_pub`).
pub fn p256_ecdh(scalar: &[u8; 32], peer_pub: &[u8]) -> Result<[u8; 32], InvalidEccInput> {
    let mut s = limbs_from_be_slice::<4>(scalar).ok_or(InvalidEccInput)?;
    if !P256.is_valid_scalar(&s) {
        zeroize_u64(&mut s);
        return Err(InvalidEccInput);
    }
    let peer = P256.decode_uncompressed(peer_pub).ok_or_else(|| {
        zeroize_u64(&mut s);
        InvalidEccInput
    })?;
    let shared = P256.scalar_mul_ct(&s, peer);
    zeroize_u64(&mut s);
    let (mut x, mut y) = P256.to_affine(shared).ok_or(InvalidEccInput)?;
    let mut out = [0u8; 32];
    limbs_to_be_bytes(&x, &mut out);
    zeroize_u64(&mut x);
    zeroize_u64(&mut y);
    Ok(out)
}

/// Compute the 97-byte uncompressed SEC1 P-384 public key for `scalar` (`1 <= scalar < n`).
pub fn p384_public_key(scalar: &[u8; 48]) -> Result<[u8; 97], InvalidEccInput> {
    let mut s = limbs_from_be_slice::<6>(scalar).ok_or(InvalidEccInput)?;
    if !P384.is_valid_scalar(&s) {
        zeroize_u64(&mut s);
        return Err(InvalidEccInput);
    }
    let pt = P384.scalar_mul_ct(&s, P384.generator());
    zeroize_u64(&mut s);
    let mut out = [0u8; 97];
    if !P384.encode_uncompressed(pt, &mut out) {
        return Err(InvalidEccInput);
    }
    Ok(out)
}

/// Compute the 48-byte P-384 ECDH shared secret (`x`-coordinate of `[scalar]peer_pub`).
pub fn p384_ecdh(scalar: &[u8; 48], peer_pub: &[u8]) -> Result<[u8; 48], InvalidEccInput> {
    let mut s = limbs_from_be_slice::<6>(scalar).ok_or(InvalidEccInput)?;
    if !P384.is_valid_scalar(&s) {
        zeroize_u64(&mut s);
        return Err(InvalidEccInput);
    }
    let peer = P384.decode_uncompressed(peer_pub).ok_or_else(|| {
        zeroize_u64(&mut s);
        InvalidEccInput
    })?;
    let shared = P384.scalar_mul_ct(&s, peer);
    zeroize_u64(&mut s);
    let (mut x, mut y) = P384.to_affine(shared).ok_or(InvalidEccInput)?;
    let mut out = [0u8; 48];
    limbs_to_be_bytes(&x, &mut out);
    zeroize_u64(&mut x);
    zeroize_u64(&mut y);
    Ok(out)
}

/// Verify an ASN.1 DER ECDSA P-256 signature with SHA-256.
#[must_use]
pub fn p256_verify_ecdsa_sha256(public_key: &[u8], message: &[u8], sig_der: &[u8]) -> bool {
    let digest = blaze_sha256::digest(message);
    let Some(z) = limbs_from_be_slice::<4>(&digest) else {
        return false;
    };
    P256.verify_ecdsa_der(public_key, z, sig_der)
}

/// Verify an ASN.1 DER ECDSA P-256 signature with SHA-384 (leftmost 256 bits per FIPS 186-4).
#[must_use]
pub fn p256_verify_ecdsa_sha384(public_key: &[u8], message: &[u8], sig_der: &[u8]) -> bool {
    let digest = sha512::hash_384(message);
    let Some(z) = limbs_from_be_slice::<4>(&digest[..32]) else {
        return false;
    };
    P256.verify_ecdsa_der(public_key, z, sig_der)
}

/// Verify an ASN.1 DER ECDSA P-384 signature with SHA-384.
#[must_use]
pub fn p384_verify_ecdsa_sha384(public_key: &[u8], message: &[u8], sig_der: &[u8]) -> bool {
    let digest = sha512::hash_384(message);
    let Some(z) = limbs_from_be_slice::<6>(&digest) else {
        return false;
    };
    P384.verify_ecdsa_der(public_key, z, sig_der)
}

/// Verify an ASN.1 DER ECDSA P-384 signature with SHA-256 (zero-extended on the left per FIPS 186-4).
#[must_use]
pub fn p384_verify_ecdsa_sha256(public_key: &[u8], message: &[u8], sig_der: &[u8]) -> bool {
    let digest = blaze_sha256::digest(message);
    let mut padded = [0u8; 48];
    padded[16..].copy_from_slice(&digest);
    let Some(z) = limbs_from_be_slice::<6>(&padded) else {
        return false;
    };
    P384.verify_ecdsa_der(public_key, z, sig_der)
}

// ---------------------------------------------------------------------------
// Deterministic RFC 6979 ECDSA Signing Keys (P-256 & P-384)
// ---------------------------------------------------------------------------

/// RFC 6979 §3.2 deterministic ECDSA nonce generator for P-256 (SHA-256).
fn rfc6979_p256_k(priv_be: &[u8; 32], h1_reduced_be: &[u8; 32], extra_attempt: u32) -> [u64; 4] {
    let mut v = [0x01u8; 32];
    let mut k = [0x00u8; 32];

    k = HmacSha256Key::new(&k).sign_parts(&[&v, &[0x00], priv_be, h1_reduced_be]);
    v = HmacSha256Key::new(&k).sign_parts(&[&v]);
    k = HmacSha256Key::new(&k).sign_parts(&[&v, &[0x01], priv_be, h1_reduced_be]);
    v = HmacSha256Key::new(&k).sign_parts(&[&v]);

    let mut skips = extra_attempt;
    loop {
        v = HmacSha256Key::new(&k).sign_parts(&[&v]);
        let candidate = limbs_from_be_slice::<4>(&v).unwrap_or([0; 4]);
        if P256.is_valid_scalar(&candidate) {
            if skips == 0 {
                zeroize_bytes(&mut v);
                zeroize_bytes(&mut k);
                return candidate;
            }
            skips -= 1;
        }
        k = HmacSha256Key::new(&k).sign_parts(&[&v, &[0x00]]);
        v = HmacSha256Key::new(&k).sign_parts(&[&v]);
    }
}

/// RFC 6979 §3.2 deterministic ECDSA nonce generator for P-384 (SHA-384).
fn rfc6979_p384_k(priv_be: &[u8; 48], h1_reduced_be: &[u8; 48], extra_attempt: u32) -> [u64; 6] {
    let mut v = [0x01u8; 48];
    let mut k = [0x00u8; 48];

    k = HmacSha384Key::new(&k).sign_parts(&[&v, &[0x00], priv_be, h1_reduced_be]);
    v = HmacSha384Key::new(&k).sign_parts(&[&v]);
    k = HmacSha384Key::new(&k).sign_parts(&[&v, &[0x01], priv_be, h1_reduced_be]);
    v = HmacSha384Key::new(&k).sign_parts(&[&v]);

    let mut skips = extra_attempt;
    loop {
        v = HmacSha384Key::new(&k).sign_parts(&[&v]);
        let candidate = limbs_from_be_slice::<6>(&v).unwrap_or([0; 6]);
        if P384.is_valid_scalar(&candidate) {
            if skips == 0 {
                zeroize_bytes(&mut v);
                zeroize_bytes(&mut k);
                return candidate;
            }
            skips -= 1;
        }
        k = HmacSha384Key::new(&k).sign_parts(&[&v, &[0x00]]);
        v = HmacSha384Key::new(&k).sign_parts(&[&v]);
    }
}

/// Deterministic RFC 6979 ECDSA P-256 signing key.
pub struct P256SigningKey {
    scalar: [u64; 4],
    scalar_be: [u8; 32],
    public_key: [u8; 65],
}

impl Drop for P256SigningKey {
    fn drop(&mut self) {
        zeroize_u64(&mut self.scalar);
        zeroize_bytes(&mut self.scalar_be);
    }
}

impl fmt::Debug for P256SigningKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("P256SigningKey([REDACTED])")
    }
}

impl P256SigningKey {
    /// Construct from a 32-byte big-endian private scalar (`1 <= d < n`).
    pub fn from_scalar_be(bytes: &[u8; 32]) -> Result<Self, InvalidEccInput> {
        let scalar = limbs_from_be_slice::<4>(bytes).ok_or(InvalidEccInput)?;
        if !P256.is_valid_scalar(&scalar) {
            return Err(InvalidEccInput);
        }
        let public_key = p256_public_key(bytes)?;
        Ok(Self { scalar, scalar_be: *bytes, public_key })
    }

    /// Parse a SEC1 DER `ECPrivateKey` for P-256.
    pub fn from_sec1_der(der: &[u8]) -> Result<Self, InvalidEccInput> {
        let mut raw = parse_sec1_ec_private_key(der, 32, OID_P256_TLV).ok_or(InvalidEccInput)?;
        let mut bytes = [0u8; 32];
        bytes.copy_from_slice(&raw[..32]);
        zeroize_bytes(&mut raw);
        let res = Self::from_scalar_be(&bytes);
        zeroize_bytes(&mut bytes);
        res
    }

    /// Parse a PKCS#8 DER `PrivateKeyInfo` for P-256.
    pub fn from_pkcs8_der(der: &[u8]) -> Result<Self, InvalidEccInput> {
        let mut raw = parse_pkcs8_ec_private_key(der, 32, PKCS8_ALG_ID_P256, OID_P256_TLV)
            .ok_or(InvalidEccInput)?;
        let mut bytes = [0u8; 32];
        bytes.copy_from_slice(&raw[..32]);
        zeroize_bytes(&mut raw);
        let res = Self::from_scalar_be(&bytes);
        zeroize_bytes(&mut bytes);
        res
    }

    /// Return the 65-byte uncompressed SEC1 public key (`0x04 || x || y`).
    #[must_use]
    pub fn public_key_uncompressed(&self) -> &[u8; 65] {
        &self.public_key
    }

    /// Encode this P-256 key as a canonical PKCS#8 DER `PrivateKeyInfo` (67 bytes).
    #[must_use]
    pub fn to_pkcs8_der(&self) -> [u8; 67] {
        let mut out = [0u8; 67];
        // SEQUENCE (65): INTEGER 0, AlgorithmIdentifier (ecPublicKey + prime256v1),
        // OCTET STRING (39): SEQUENCE (37): INTEGER 1, OCTET STRING (32) <d>
        const PREFIX: [u8; 35] = [
            0x30, 0x41, 0x02, 0x01, 0x00, 0x30, 0x13, 0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d,
            0x02, 0x01, 0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07, 0x04, 0x27,
            0x30, 0x25, 0x02, 0x01, 0x01, 0x04, 0x20,
        ];
        out[..35].copy_from_slice(&PREFIX);
        out[35..].copy_from_slice(&self.scalar_be);
        out
    }

    /// Sign `message` with ECDSA P-256 / SHA-256 (RFC 6979), returning `(der_bytes, len)`.
    #[must_use]
    pub fn sign_sha256_der(&self, message: &[u8]) -> ([u8; 104], usize) {
        let digest = blaze_sha256::digest(message);
        let z_raw = limbs_from_be_slice::<4>(&digest).unwrap_or([0; 4]);
        let z = P256.fq.reduce_limbs(z_raw);
        let mut z_be = [0u8; 32];
        limbs_to_be_bytes(&z, &mut z_be);

        let d_m = P256.fq.to_mont(self.scalar);
        let z_m = P256.fq.to_mont(z);

        let mut attempt = 0u32;
        loop {
            let mut k = rfc6979_p256_k(&self.scalar_be, &z_be, attempt);
            attempt = attempt.wrapping_add(1);

            let r_pt = P256.scalar_mul_ct(&k, P256.generator());
            let Some((x_aff, _)) = P256.to_affine(r_pt) else {
                zeroize_u64(&mut k);
                continue;
            };
            let r = P256.fq.reduce_limbs(x_aff);
            if ct_is_zero_limbs(&r).declassify_bool() {
                zeroize_u64(&mut k);
                continue;
            }
            let k_m = P256.fq.to_mont(k);
            zeroize_u64(&mut k);
            let k_inv_m = P256.fq.mont_inv(k_m);
            let r_m = P256.fq.to_mont(r);
            let rd_m = P256.fq.mont_mul(r_m, d_m);
            let z_plus_rd = P256.fq.add(z_m, rd_m);
            let s = P256.fq.from_mont(P256.fq.mont_mul(k_inv_m, z_plus_rd));
            if ct_is_zero_limbs(&s).declassify_bool() {
                continue;
            }
            let mut out = [0u8; 104];
            let len = encode_ecdsa_der_sig(&r, &s, &mut out);
            return (out, len);
        }
    }
}

/// Deterministic RFC 6979 ECDSA P-384 signing key.
pub struct P384SigningKey {
    scalar: [u64; 6],
    scalar_be: [u8; 48],
    public_key: [u8; 97],
}

impl Drop for P384SigningKey {
    fn drop(&mut self) {
        zeroize_u64(&mut self.scalar);
        zeroize_bytes(&mut self.scalar_be);
    }
}

impl fmt::Debug for P384SigningKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("P384SigningKey([REDACTED])")
    }
}

impl P384SigningKey {
    /// Construct from a 48-byte big-endian private scalar (`1 <= d < n`).
    pub fn from_scalar_be(bytes: &[u8; 48]) -> Result<Self, InvalidEccInput> {
        let scalar = limbs_from_be_slice::<6>(bytes).ok_or(InvalidEccInput)?;
        if !P384.is_valid_scalar(&scalar) {
            return Err(InvalidEccInput);
        }
        let public_key = p384_public_key(bytes)?;
        Ok(Self { scalar, scalar_be: *bytes, public_key })
    }

    /// Parse a SEC1 DER `ECPrivateKey` for P-384.
    pub fn from_sec1_der(der: &[u8]) -> Result<Self, InvalidEccInput> {
        let mut raw = parse_sec1_ec_private_key(der, 48, OID_P384_TLV).ok_or(InvalidEccInput)?;
        let res = Self::from_scalar_be(&raw);
        zeroize_bytes(&mut raw);
        res
    }

    /// Parse a PKCS#8 DER `PrivateKeyInfo` for P-384.
    pub fn from_pkcs8_der(der: &[u8]) -> Result<Self, InvalidEccInput> {
        let mut raw = parse_pkcs8_ec_private_key(der, 48, PKCS8_ALG_ID_P384, OID_P384_TLV)
            .ok_or(InvalidEccInput)?;
        let res = Self::from_scalar_be(&raw);
        zeroize_bytes(&mut raw);
        res
    }

    /// Return the 97-byte uncompressed SEC1 public key (`0x04 || x || y`).
    #[must_use]
    pub fn public_key_uncompressed(&self) -> &[u8; 97] {
        &self.public_key
    }

    /// Sign `message` with ECDSA P-384 / SHA-384 (RFC 6979), returning `(der_bytes, len)`.
    #[must_use]
    pub fn sign_sha384_der(&self, message: &[u8]) -> ([u8; 104], usize) {
        let digest = sha512::hash_384(message);
        let z_raw = limbs_from_be_slice::<6>(&digest).unwrap_or([0; 6]);
        let z = P384.fq.reduce_limbs(z_raw);
        let mut z_be = [0u8; 48];
        limbs_to_be_bytes(&z, &mut z_be);

        let d_m = P384.fq.to_mont(self.scalar);
        let z_m = P384.fq.to_mont(z);

        let mut attempt = 0u32;
        loop {
            let mut k = rfc6979_p384_k(&self.scalar_be, &z_be, attempt);
            attempt = attempt.wrapping_add(1);

            let r_pt = P384.scalar_mul_ct(&k, P384.generator());
            let Some((x_aff, _)) = P384.to_affine(r_pt) else {
                zeroize_u64(&mut k);
                continue;
            };
            let r = P384.fq.reduce_limbs(x_aff);
            if ct_is_zero_limbs(&r).declassify_bool() {
                zeroize_u64(&mut k);
                continue;
            }
            let k_m = P384.fq.to_mont(k);
            zeroize_u64(&mut k);
            let k_inv_m = P384.fq.mont_inv(k_m);
            let r_m = P384.fq.to_mont(r);
            let rd_m = P384.fq.mont_mul(r_m, d_m);
            let z_plus_rd = P384.fq.add(z_m, rd_m);
            let s = P384.fq.from_mont(P384.fq.mont_mul(k_inv_m, z_plus_rd));
            if ct_is_zero_limbs(&s).declassify_bool() {
                continue;
            }
            let mut out = [0u8; 104];
            let len = encode_ecdsa_der_sig(&r, &s, &mut out);
            return (out, len);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::decode_hex;

    #[test]
    fn curve_generators_on_curve_and_prime_order() {
        // Verify G is on the curve and [n]G = O for both P-256 and P-384.
        let mut g256 = [0u8; 65];
        assert!(P256.encode_uncompressed(P256.generator(), &mut g256));
        assert!(P256.decode_uncompressed(&g256).is_some());
        let inf256 = P256.scalar_mul_ct(&P256.fq.m, P256.generator());
        assert!(P256.to_affine(inf256).is_none(), "[n]G must be identity on P-256");

        let mut g384 = [0u8; 97];
        assert!(P384.encode_uncompressed(P384.generator(), &mut g384));
        assert!(P384.decode_uncompressed(&g384).is_some());
        let inf384 = P384.scalar_mul_ct(&P384.fq.m, P384.generator());
        assert!(P384.to_affine(inf384).is_none(), "[n]G must be identity on P-384");
    }

    #[test]
    fn rfc5903_ecdh_p256_and_p384_kat() {
        // RFC 5903 §8.1 P-256 (Group 19) test vector.
        let di = decode_hex::<32>(
            b"c88f01f510d9ac3f70a292daa2316de544e9aab8afe84049c62a9c57862d1433",
        );
        let dr = decode_hex::<32>(
            b"c6ef9c5d78ae012a011164acb397ce2088685d8f06bf9be0b283ab46476bee53",
        );
        let expected_shared_256 = decode_hex::<32>(
            b"d6840f6b42f6edafd13116e0e12565202fef8e9ece7dce03812464d04b9442de",
        );
        let pub_i = p256_public_key(&di).expect("p256 pub i");
        let pub_r = p256_public_key(&dr).expect("p256 pub r");
        assert_eq!(p256_ecdh(&di, &pub_r), Ok(expected_shared_256));
        assert_eq!(p256_ecdh(&dr, &pub_i), Ok(expected_shared_256));

        // RFC 5903 §8.2 P-384 (Group 20) test vector.
        let di384 = decode_hex::<48>(
            b"099f3c7034d4a2c699884d73a375a67f7624ef7c6b3c0f160647b67414dce655\
              e35b538041e649ee3faef896783ab194",
        );
        let dr384 = decode_hex::<48>(
            b"41cb0779b4bdb85d47846725fbec3c9430fab46cc8dc5060855cc9bda0aa2942\
              e0308312916b8ed2960e4bd55a7448fc",
        );
        let expected_shared_384 = decode_hex::<48>(
            b"11187331c279962d93d604243fd592cb9d0a926f422e47187521287e7156c5c4\
              d603135569b9e9d09cf5d4a270f59746",
        );
        let pub_i384 = p384_public_key(&di384).expect("p384 pub i");
        let pub_r384 = p384_public_key(&dr384).expect("p384 pub r");
        assert_eq!(p384_ecdh(&di384, &pub_r384), Ok(expected_shared_384));
        assert_eq!(p384_ecdh(&dr384, &pub_i384), Ok(expected_shared_384));
    }

    #[test]
    fn rfc6979_ecdsa_p256_and_p384_kat_and_tamper() {
        // RFC 6979 Appendix A.2.5: ECDSA P-256 / SHA-256, message = "sample".
        let x256 = decode_hex::<32>(
            b"c9afa9d845ba75166b5c215767b1d6934e50c3db36e89b127b8a622b120f6721",
        );
        let sk256 = P256SigningKey::from_scalar_be(&x256).expect("p256 key");
        let expected_r = decode_hex::<32>(
            b"efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716",
        );
        let expected_s = decode_hex::<32>(
            b"f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8",
        );
        let (sig_buf, sig_len) = sk256.sign_sha256_der(b"sample");
        let sig = &sig_buf[..sig_len];
        let (r_limbs, s_limbs) = parse_ecdsa_der_sig::<4>(sig).expect("valid DER");
        let mut r_be = [0u8; 32];
        let mut s_be = [0u8; 32];
        limbs_to_be_bytes(&r_limbs, &mut r_be);
        limbs_to_be_bytes(&s_limbs, &mut s_be);
        assert_eq!(r_be, expected_r);
        assert_eq!(s_be, expected_s);

        assert!(p256_verify_ecdsa_sha256(sk256.public_key_uncompressed(), b"sample", sig));
        assert!(!p256_verify_ecdsa_sha256(sk256.public_key_uncompressed(), b"samplE", sig));

        // PKCS#8 round-trip for P-256.
        let pkcs8 = sk256.to_pkcs8_der();
        let reloaded = P256SigningKey::from_pkcs8_der(&pkcs8).expect("reload pkcs8");
        assert_eq!(reloaded.public_key_uncompressed(), sk256.public_key_uncompressed());

        // RFC 6979 Appendix A.2.6: ECDSA P-384 / SHA-384, message = "sample".
        let x384 = decode_hex::<48>(
            b"6b9d3dad2e1b8c1c05b19875b6659f4de23c3b667bf297ba9aa47740787137d8\
              96d5724e4c70a825f872c9ea60d2edf5",
        );
        let sk384 = P384SigningKey::from_scalar_be(&x384).expect("p384 key");
        let expected_r384 = decode_hex::<48>(
            b"94edbb92a5ecb8aad4736e56c691916b3f88140666ce9fa73d64c4ea95ad133c\
              81a648152e44acf96e36dd1e80fabe46",
        );
        let expected_s384 = decode_hex::<48>(
            b"99ef4aeb15f178cea1fe40db2603138f130e740a19624526203b6351d0a3a94f\
              a329c145786e679e7b82c71a38628ac8",
        );
        let (sig384_buf, sig384_len) = sk384.sign_sha384_der(b"sample");
        let sig384 = &sig384_buf[..sig384_len];
        let (r384_l, s384_l) = parse_ecdsa_der_sig::<6>(sig384).expect("valid P-384 DER");
        let mut r384_be = [0u8; 48];
        let mut s384_be = [0u8; 48];
        limbs_to_be_bytes(&r384_l, &mut r384_be);
        limbs_to_be_bytes(&s384_l, &mut s384_be);
        assert_eq!(r384_be, expected_r384);
        assert_eq!(s384_be, expected_s384);

        assert!(p384_verify_ecdsa_sha384(sk384.public_key_uncompressed(), b"sample", sig384));
        assert!(!p384_verify_ecdsa_sha384(sk384.public_key_uncompressed(), b"samplE", sig384));

        // Reject tampered point off-curve.
        let mut bad_pub = *sk256.public_key_uncompressed();
        bad_pub[64] ^= 0x01;
        assert!(!p256_verify_ecdsa_sha256(&bad_pub, b"sample", sig));
        assert_eq!(p256_ecdh(&x256, &bad_pub), Err(InvalidEccInput));
    }
}
