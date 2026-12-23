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
use crate::der::{read_der_tlv, read_der_uint_bytes};
use crate::hmac::{hmac_sha256_parts, hmac_sha384_parts};
use crate::limb::{compute_n0_inv, u128_hi, u128_lo};

// ---------------------------------------------------------------------------
// Generic const-N Constant-Time Montgomery Arithmetic (N = 4 for P-256, N = 6 for P-384)
// ---------------------------------------------------------------------------

/// Compare public curve constants during Montgomery parameter generation.
const fn ge_const<const N: usize>(a: &[u64; N], b: &[u64; N]) -> bool {
    let (mut lhs, mut rhs): (&[u64], &[u64]) = (a, b);
    while let (Some((&x, xs)), Some((&y, ys))) = (lhs.split_last(), rhs.split_last()) {
        if x != y {
            return x > y;
        }
        lhs = xs;
        rhs = ys;
    }
    true
}

const fn sub_const<const N: usize>(a: &[u64; N], b: &[u64; N]) -> [u64; N] {
    let mut out = [0u64; N];
    let mut borrow = 0u64;
    let (mut lhs, mut rhs): (&[u64], &[u64]) = (a, b);
    let mut dst: &mut [u64] = &mut out;
    while let (Some((&x, xs)), Some((&y, ys)), Some((word, rest))) =
        (lhs.split_first(), rhs.split_first(), dst.split_first_mut())
    {
        let (d1, b1) = x.overflowing_sub(y);
        let (d2, b2) = d1.overflowing_sub(borrow);
        *word = d2;
        borrow = if b1 || b2 { 1 } else { 0 };
        lhs = xs;
        rhs = ys;
        dst = rest;
    }
    out
}

/// Compute `2^k mod m` at compile time by repeated doubling.
const fn pow2_mod_const<const N: usize>(m: &[u64; N], k: usize) -> [u64; N] {
    let mut cur = [0u64; N];
    if let Some(low) = cur.first_mut() {
        *low = 1;
    }
    let mut step = 0usize;
    while step < k {
        let mut carry = 0u64;
        let mut words: &mut [u64] = &mut cur;
        while let Some((word, rest)) = words.split_first_mut() {
            let next_carry = *word >> 63;
            *word = (*word << 1) | carry;
            carry = next_carry;
            words = rest;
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
    if let Some(low) = two.first_mut() {
        *low = 2;
    }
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
            n0_inv: match m.first() {
                Some(&low) => compute_n0_inv(low),
                None => 0,
            },
            r: pow2_mod_const(&m, 64 * N),
            r2: pow2_mod_const(&m, 128 * N),
            m_minus_2: sub_two_const(&m),
        }
    }

    #[inline]
    fn ct_cond_sub(&self, a: &[u64; N], extra_carry: u64) -> [u64; N] {
        let mut diff = [0u64; N];
        let mut borrow = 0u64;
        for ((dst, &x), &m) in diff.iter_mut().zip(a).zip(&self.m) {
            let (d1, b1) = x.overflowing_sub(m);
            let (d2, b2) = d1.overflowing_sub(borrow);
            *dst = d2;
            borrow = u64::from(b1) | u64::from(b2);
        }
        let sub_mask = Choice::from_u64_nz(extra_carry | (borrow ^ 1));
        let out = ct_select_limbs(sub_mask, diff, *a);
        zeroize_u64(&mut diff);
        out
    }

    /// Constant-time `(a + b) mod m` (inputs `< m`).
    #[inline]
    fn add(&self, a: [u64; N], b: [u64; N]) -> [u64; N] {
        let mut sum = [0u64; N];
        let mut carry = 0u64;
        for ((dst, &x), &y) in sum.iter_mut().zip(&a).zip(&b) {
            let total = u128::from(x) + u128::from(y) + u128::from(carry);
            *dst = u128_lo(total);
            carry = u128_hi(total);
        }
        let reduced = self.ct_cond_sub(&sum, carry);
        zeroize_u64(&mut sum);
        reduced
    }

    /// Constant-time `(a - b) mod m` (inputs `< m`).
    #[inline]
    fn sub(&self, a: [u64; N], b: [u64; N]) -> [u64; N] {
        let mut diff = [0u64; N];
        let mut borrow = 0u64;
        for ((dst, &x), &y) in diff.iter_mut().zip(&a).zip(&b) {
            let (d1, b1) = x.overflowing_sub(y);
            let (d2, b2) = d1.overflowing_sub(borrow);
            *dst = d2;
            borrow = u64::from(b1) | u64::from(b2);
        }
        let add_m = Choice::from_u64_nz(borrow);
        let mut carry = 0u64;
        let mut out = [0u64; N];
        for ((dst, &x), &m) in out.iter_mut().zip(&diff).zip(&self.m) {
            let mj = add_m.select_u64(m, 0);
            let total = u128::from(x) + u128::from(mj) + u128::from(carry);
            *dst = u128_lo(total);
            carry = u128_hi(total);
        }
        zeroize_u64(&mut diff);
        out
    }

    /// Constant-time CIOS Montgomery multiplication: `a * b * R^(-1) mod m`.
    fn mont_mul(&self, a: [u64; N], b: [u64; N]) -> [u64; N] {
        let mut t = [0u64; N];
        let mut t_hi = 0u64;

        for &word in &a {
            // Each multiply-add fits: (2^64 - 1)^2 + 2*(2^64 - 1) = 2^128 - 1.
            let ai = u128::from(word);
            let mut carry = 0u64;
            for (dst, &bj) in t.iter_mut().zip(&b) {
                let prod = ai * u128::from(bj) + u128::from(*dst) + u128::from(carry);
                *dst = u128_lo(prod);
                carry = u128_hi(prod);
            }
            let sum_hi = u128::from(t_hi) + u128::from(carry);
            let t_n = u128_lo(sum_hi);
            let t_n1 = u128_hi(sum_hi);

            // 2. u = t[0] * n0_inv mod 2^64; t = (t + u * m) >> 64
            let mut words = t.iter_mut().zip(&self.m);
            if let Some((mut prev, &m0)) = words.next() {
                let u = u128::from(prev.wrapping_mul(self.n0_inv));
                let mut red_carry = u128_hi(u * u128::from(m0) + u128::from(*prev));
                for (current, &mk) in words {
                    let prod = u * u128::from(mk) + u128::from(*current) + u128::from(red_carry);
                    *prev = u128_lo(prod);
                    red_carry = u128_hi(prod);
                    prev = current;
                }
                let hi_sum = u128::from(t_n) + u128::from(red_carry);
                *prev = u128_lo(hi_sum);
                // Both summands are single carry bits. For reduced inputs the
                // next accumulator is < b + m <= 2m, so one subtraction suffices.
                t_hi = t_n1 + u128_hi(hi_sum);
            }
        }
        let reduced = self.ct_cond_sub(&t, t_hi);
        zeroize_u64(&mut t);
        reduced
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
        if let Some(low) = one.first_mut() {
            *low = 1;
        }
        self.mont_mul(x_mont, one)
    }

    /// Constant-time modular inversion `a^(-1) mod m` in Montgomery form via Fermat's Little Theorem.
    fn mont_inv(&self, a_mont: [u64; N]) -> [u64; N] {
        let mut acc = self.r; // 1 in Montgomery form
        for bit in bits_be(&self.m_minus_2) {
            acc = self.mont_sq(acc);
            let b = Choice::from_u64_nz(bit);
            let mut mul = self.mont_mul(acc, a_mont);
            acc = ct_select_limbs(b, mul, acc);
            zeroize_u64(&mut mul);
        }
        acc
    }

    /// Constant-time check that `x < m`.
    fn ct_lt_m(&self, x: &[u64; N]) -> Choice {
        let mut borrow = 0u64;
        for (&word, &m) in x.iter().zip(&self.m) {
            let (d1, b1) = word.overflowing_sub(m);
            let (_, b2) = d1.overflowing_sub(borrow);
            borrow = u64::from(b1) | u64::from(b2);
        }
        Choice::from_u64_nz(borrow)
    }

    /// Both curves' primes and orders have the high bit set, so x < 2m.
    fn reduce_limbs(&self, x: &[u64; N]) -> [u64; N] {
        self.ct_cond_sub(x, 0)
    }
}

#[inline]
fn ct_select_limbs<const N: usize>(cond: Choice, if_true: [u64; N], if_false: [u64; N]) -> [u64; N] {
    let mut out = [0u64; N];
    for ((dst, &x), &y) in out.iter_mut().zip(&if_true).zip(&if_false) {
        *dst = cond.select_u64(x, y);
    }
    out
}

#[inline]
fn ct_is_zero_limbs<const N: usize>(x: &[u64; N]) -> Choice {
    let mut acc = 0u64;
    for &word in x {
        acc |= word;
    }
    Choice::from_u64_nz(acc).not()
}

#[inline]
fn ct_eq_limbs<const N: usize>(a: &[u64; N], b: &[u64; N]) -> Choice {
    let mut diff = 0u64;
    for (&x, &y) in a.iter().zip(b) {
        diff |= x ^ y;
    }
    Choice::from_u64_nz(diff).not()
}

fn bits_be(words: &[u64]) -> impl Iterator<Item = u64> + '_ {
    words.iter().rev().flat_map(|&word| (0..64).rev().map(move |bit| (word >> bit) & 1))
}

fn limbs_from_be_slice<const N: usize>(bytes: &[u8]) -> Option<[u64; N]> {
    if bytes.len() != N * 8 {
        return None;
    }
    Some(decode_limbs(bytes))
}

/// Callers either validate the width or supply a curve-sized seed or HMAC tag.
fn decode_limbs<const N: usize>(bytes: &[u8]) -> [u64; N] {
    let mut limbs = [0u64; N];
    for (dst, chunk) in limbs.iter_mut().zip(bytes.rchunks_exact(8)) {
        let mut arr = [0u8; 8];
        arr.copy_from_slice(chunk);
        *dst = u64::from_be_bytes(arr);
        zeroize_bytes(&mut arr);
    }
    limbs
}

fn limbs_to_be_bytes<const N: usize>(limbs: &[u64; N], out: &mut [u8]) {
    for (dst, word) in out.rchunks_exact_mut(8).zip(limbs) {
        dst.copy_from_slice(&word.to_be_bytes());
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

impl<const N: usize> Point<N> {
    fn wipe(&mut self) {
        zeroize_u64(&mut self.x);
        zeroize_u64(&mut self.y);
        zeroize_u64(&mut self.z);
    }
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
    fn add(&self, mut p1: Point<N>, mut p2: Point<N>) -> Point<N> {
        let fp = &self.fp;
        let b3 = self.b3_mont();

        let mut x_prod = fp.mont_mul(p1.x, p2.x);
        let mut y_prod = fp.mont_mul(p1.y, p2.y);
        let mut z_prod = fp.mont_mul(p1.z, p2.z);

        let mut xy = fp.sub(
            fp.mont_mul(fp.add(p1.x, p1.y), fp.add(p2.x, p2.y)),
            fp.add(x_prod, y_prod),
        );
        let mut yz = fp.sub(
            fp.mont_mul(fp.add(p1.y, p1.z), fp.add(p2.y, p2.z)),
            fp.add(y_prod, z_prod),
        );
        let mut xz = fp.sub(
            fp.mont_mul(fp.add(p1.x, p1.z), fp.add(p2.x, p2.z)),
            fp.add(x_prod, z_prod),
        );

        let mut xz3 = fp.add(fp.add(xz, xz), xz);
        let mut b3_z = fp.mont_mul(b3, z_prod);
        let mut a_plus = fp.add(fp.sub(y_prod, xz3), b3_z);
        let mut a_minus = fp.sub(fp.add(y_prod, xz3), b3_z);

        let mut x3_term = fp.add(fp.add(x_prod, x_prod), x_prod);
        let mut z3_term = fp.add(fp.add(z_prod, z_prod), z_prod);
        let mut z9_term = fp.add(fp.add(z3_term, z3_term), z3_term);
        let mut b3_xz = fp.mont_mul(b3, xz);
        let mut b_term = fp.sub(fp.sub(b3_xz, x3_term), z9_term);
        let mut c_term = fp.sub(x3_term, z3_term);

        let x3 = fp.sub(fp.mont_mul(xy, a_minus), fp.mont_mul(yz, b_term));
        let y3 = fp.add(fp.mont_mul(a_plus, a_minus), fp.mont_mul(c_term, b_term));
        let z3 = fp.add(fp.mont_mul(yz, a_plus), fp.mont_mul(xy, c_term));

        p1.wipe();
        p2.wipe();
        for scratch in [
            &mut x_prod, &mut y_prod, &mut z_prod, &mut xy, &mut yz, &mut xz,
            &mut xz3, &mut b3_z, &mut a_plus, &mut a_minus, &mut x3_term,
            &mut z3_term, &mut z9_term, &mut b3_xz, &mut b_term, &mut c_term,
        ] {
            zeroize_u64(scratch);
        }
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
        for bit in bits_be(scalar) {
            acc = self.add(acc, acc);
            let b = Choice::from_u64_nz(bit);
            let mut added = self.add(acc, point);
            acc = Self::ct_select_point(b, added, acc);
            added.wipe();
        }
        acc
    }

    /// Public-input Shamir's trick double-scalar multiplication `[u1]G + [u2]Q` for ECDSA verification.
    fn double_scalar_mul(&self, u1: &[u64; N], u2: &[u64; N], q: Point<N>) -> Point<N> {
        let g = self.generator();
        let g_plus_q = self.add(g, q);
        let mut acc = self.identity();
        for (b1, b2) in bits_be(u1).zip(bits_be(u2)) {
            acc = self.add(acc, acc);
            match (b1 != 0, b2 != 0) {
                (true, false) => acc = self.add(acc, g),
                (false, true) => acc = self.add(acc, q),
                (true, true) => acc = self.add(acc, g_plus_q),
                (false, false) => {}
            }
        }
        acc
    }

    /// Convert non-identity projective point to affine `(x, y)` in standard integer limbs.
    fn to_affine(&self, mut pt: Point<N>) -> Option<([u64; N], [u64; N])> {
        if ct_is_zero_limbs(&pt.z).declassify_bool() {
            pt.wipe();
            return None;
        }
        let mut z_inv = self.fp.mont_inv(pt.z);
        let x = self.fp.from_mont(self.fp.mont_mul(pt.x, z_inv));
        let y = self.fp.from_mont(self.fp.mont_mul(pt.y, z_inv));
        zeroize_u64(&mut z_inv);
        pt.wipe();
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
        let Some((tag, coords)) = out.split_first_mut() else {
            return false;
        };
        *tag = 0x04;
        let (x_bytes, y_bytes) = coords.split_at_mut(coord_len);
        limbs_to_be_bytes(&x, x_bytes);
        limbs_to_be_bytes(&y, y_bytes);
        true
    }

    /// Validate that scalar `s` satisfies `1 <= s < n`.
    fn is_valid_scalar(&self, s: &[u64; N]) -> bool {
        ct_is_zero_limbs(s).not().and(self.fq.ct_lt_m(s)).declassify_bool()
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
        let z = self.fq.reduce_limbs(&z_limbs);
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
        let v = self.fq.reduce_limbs(&x_aff);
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

/// Parse a strictly canonical positive ASN.1 DER `INTEGER` into `N`-limb big-endian scalar.
fn read_der_positive_uint<const N: usize>(input: &[u8]) -> Option<([u64; N], &[u8])> {
    let (trimmed, rest) = read_der_uint_bytes::<2>(input)?;
    if trimmed == [0] {
        return None;
    }
    let width = N * 8;
    if trimmed.len() > width {
        return None;
    }
    let mut padded = [0u8; 48]; // supports N <= 6
    let dst = padded.get_mut(..width)?;
    dst.get_mut(width - trimmed.len()..)?.copy_from_slice(trimmed);
    let limbs = limbs_from_be_slice::<N>(dst)?;
    Some((limbs, rest))
}

fn parse_ecdsa_der_sig<const N: usize>(sig_der: &[u8]) -> Option<([u64; N], [u64; N])> {
    let (seq, trailing) = read_der_tlv::<2>(sig_der, 0x30)?;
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
) -> Option<usize> {
    let mut r_be = [0u8; 48];
    let mut s_be = [0u8; 48];
    let width = N.checked_mul(8)?;
    let r_bytes = r_be.get_mut(..width)?;
    let s_bytes = s_be.get_mut(..width)?;
    limbs_to_be_bytes(r, r_bytes);
    limbs_to_be_bytes(s, s_bytes);

    // Both signature integers are nonzero. Lengths fit in DER short form.
    let capacity = out.len();
    let mut dst = out.iter_mut();
    *dst.next()? = 0x30;
    let seq_len = dst.next()?;
    for bytes in [r_bytes, s_bytes] {
        let start = bytes.iter().position(|&byte| byte != 0)?;
        let value = bytes.get(start..)?;
        let pad = (*value.first()? & 0x80) != 0;
        *dst.next()? = 0x02;
        *dst.next()? = match u8::try_from(value.len() + usize::from(pad)) {
            Ok(n) => n,
            Err(_) => return None,
        };
        if pad {
            *dst.next()? = 0;
        }
        for &byte in value {
            *dst.next()? = byte;
        }
    }
    let len = capacity - dst.len();
    *seq_len = match u8::try_from(len - 2) {
        Ok(n) => n,
        Err(_) => return None,
    };
    Some(len)
}

/// Borrow the fixed-width scalar and any embedded public point directly from SEC1 DER.
fn parse_sec1_ec_private_key<'a, const B: usize>(
    der: &'a [u8],
    expected_oid: &[u8],
) -> Option<(&'a [u8; B], Option<&'a [u8]>)> {
    let (seq, trailing) = read_der_tlv::<2>(der, 0x30)?;
    if !trailing.is_empty() {
        return None;
    }
    let (ver, rest) = read_der_tlv::<2>(seq, 0x02)?;
    if ver != [0x01] {
        return None;
    }
    let (priv_octets, mut rest) = read_der_tlv::<2>(rest, 0x04)?;
    let Ok(scalar) = <&[u8; B]>::try_from(priv_octets) else {
        return None;
    };
    // Optional [0] parameters (namedCurve OID)
    if let Some((params, next)) = read_der_tlv::<2>(rest, 0xa0) {
        if params != expected_oid {
            return None;
        }
        rest = next;
    }
    // Optional [1] publicKey BIT STRING
    if rest.is_empty() {
        return Some((scalar, None));
    }
    let (explicit, []) = read_der_tlv::<2>(rest, 0xa1)? else {
        return None;
    };
    let (bits, []) = read_der_tlv::<2>(explicit, 0x03)? else {
        return None;
    };
    Some((scalar, Some(bits.strip_prefix(&[0])?)))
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

impl<const N: usize> Curve<N> {
    fn scalar_from_random<const B: usize>(
        &self,
        rand: &mut [u8; B],
        mac: impl Fn(&[u8], &[&[u8]]) -> [u8; B],
    ) -> [u8; B] {
        // The caller supplies only one seed. Expand rejected inputs with a
        // domain-separated PRF instead of folding them onto small scalars.
        loop {
            let mut scalar = decode_limbs::<N>(rand);
            let valid = self.is_valid_scalar(&scalar);
            zeroize_u64(&mut scalar);
            if valid {
                let out = *rand;
                zeroize_bytes(rand);
                return out;
            }
            *rand = mac(rand, &[b"blaze-pqc ECDHE scalar retry"]);
        }
    }

    fn checked_mul(&self, scalar: &[u8], peer: Option<&[u8]>) -> Result<Point<N>, InvalidEccInput> {
        let mut s = limbs_from_be_slice(scalar).ok_or(InvalidEccInput)?;
        let point = if !self.is_valid_scalar(&s) {
            None
        } else if let Some(bytes) = peer {
            self.decode_uncompressed(bytes)
        } else {
            Some(self.generator())
        };
        let product = point.map(|p| self.scalar_mul_ct(&s, p));
        zeroize_u64(&mut s);
        product.ok_or(InvalidEccInput)
    }

    fn public_key<const P: usize>(&self, scalar: &[u8]) -> Result<[u8; P], InvalidEccInput> {
        let pt = self.checked_mul(scalar, None)?;
        let mut out = [0u8; P];
        if !self.encode_uncompressed(pt, &mut out) {
            return Err(InvalidEccInput);
        }
        Ok(out)
    }

    fn ecdh<const B: usize>(&self, scalar: &[u8; B], peer_pub: &[u8]) -> Result<[u8; B], InvalidEccInput> {
        let mut shared = self.checked_mul(scalar, Some(peer_pub))?;
        let affine = self.to_affine(shared);
        shared.wipe();
        let (mut x, mut y) = affine.ok_or(InvalidEccInput)?;
        let mut out = [0u8; B];
        limbs_to_be_bytes(&x, &mut out);
        zeroize_u64(&mut x);
        zeroize_u64(&mut y);
        Ok(out)
    }
}

/// Derive a valid P-256 ephemeral scalar in `[1, n-1]` from 32 uniform random bytes.
#[must_use]
pub fn p256_scalar_from_random(mut rand: [u8; 32]) -> [u8; 32] {
    P256.scalar_from_random(&mut rand, hmac_sha256_parts)
}

/// Derive a valid P-384 ephemeral scalar in `[1, n-1]` from 48 uniform random bytes.
#[must_use]
pub fn p384_scalar_from_random(mut rand: [u8; 48]) -> [u8; 48] {
    P384.scalar_from_random(&mut rand, hmac_sha384_parts)
}

/// Compute the 65-byte uncompressed SEC1 P-256 public key for `scalar` (`1 <= scalar < n`).
pub fn p256_public_key(scalar: &[u8; 32]) -> Result<[u8; 65], InvalidEccInput> {
    P256.public_key(scalar)
}

/// Compute the 32-byte P-256 ECDH shared secret (`x`-coordinate of `[scalar]peer_pub`).
pub fn p256_ecdh(scalar: &[u8; 32], peer_pub: &[u8]) -> Result<[u8; 32], InvalidEccInput> {
    P256.ecdh(scalar, peer_pub)
}

/// Compute the 97-byte uncompressed SEC1 P-384 public key for `scalar` (`1 <= scalar < n`).
pub fn p384_public_key(scalar: &[u8; 48]) -> Result<[u8; 97], InvalidEccInput> {
    P384.public_key(scalar)
}

/// Compute the 48-byte P-384 ECDH shared secret (`x`-coordinate of `[scalar]peer_pub`).
pub fn p384_ecdh(scalar: &[u8; 48], peer_pub: &[u8]) -> Result<[u8; 48], InvalidEccInput> {
    P384.ecdh(scalar, peer_pub)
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
    let Some(z) = digest.get(..32).and_then(limbs_from_be_slice::<4>) else {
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
    for (dst, byte) in padded.iter_mut().skip(16).zip(digest) {
        *dst = byte;
    }
    let Some(z) = limbs_from_be_slice::<6>(&padded) else {
        return false;
    };
    P384.verify_ecdsa_der(public_key, z, sig_der)
}

// ---------------------------------------------------------------------------
// Deterministic RFC 6979 ECDSA Signing Keys (P-256 & P-384)
// ---------------------------------------------------------------------------

impl<const N: usize> Curve<N> {
    fn sign_candidate(
        &self,
        nonce: &[u64; N],
        d_m: &[u64; N],
        z_m: &[u64; N],
    ) -> Option<([u8; 104], usize)> {
        if !self.is_valid_scalar(nonce) {
            return None;
        }
        let mut point = self.scalar_mul_ct(nonce, self.generator());
        let affine = self.to_affine(point);
        point.wipe();
        let (mut x, mut y) = affine?;
        let mut r = self.fq.reduce_limbs(&x);
        zeroize_u64(&mut x);
        zeroize_u64(&mut y);

        let mut k_m = self.fq.to_mont(*nonce);
        let mut inv = self.fq.mont_inv(k_m);
        zeroize_u64(&mut k_m);
        let mut rd = self.fq.mont_mul(self.fq.to_mont(r), *d_m);
        let mut numerator = self.fq.add(*z_m, rd);
        zeroize_u64(&mut rd);
        let mut s_m = self.fq.mont_mul(inv, numerator);
        zeroize_u64(&mut inv);
        zeroize_u64(&mut numerator);
        let mut s = self.fq.from_mont(s_m);
        zeroize_u64(&mut s_m);

        let signature = if ct_is_zero_limbs(&r).or(ct_is_zero_limbs(&s)).declassify_bool() {
            None
        } else {
            let mut out = [0u8; 104];
            encode_ecdsa_der_sig(&r, &s, &mut out).map(|len| (out, len))
        };
        zeroize_u64(&mut r);
        zeroize_u64(&mut s);
        signature
    }

    /// RFC 6979 §3.2 for curves whose order and HMAC tag both occupy B bytes.
    fn sign_digest<const B: usize>(
        &self,
        scalar: &[u64; N],
        scalar_be: &[u8; B],
        mut digest: [u8; B],
        mac: impl Fn(&[u8], &[&[u8]]) -> [u8; B],
    ) -> ([u8; 104], usize) {
        let mut raw = decode_limbs::<N>(&digest);
        let mut z = self.fq.reduce_limbs(&raw);
        zeroize_u64(&mut raw);
        limbs_to_be_bytes(&z, &mut digest);
        let mut d_m = self.fq.to_mont(*scalar);
        let mut z_m = self.fq.to_mont(z);
        zeroize_u64(&mut z);

        let mut v = [0x01u8; B];
        let mut k = [0x00u8; B];
        k = mac(&k, &[&v, &[0x00], scalar_be, &digest]);
        v = mac(&k, &[&v]);
        k = mac(&k, &[&v, &[0x01], scalar_be, &digest]);
        v = mac(&k, &[&v]);
        zeroize_bytes(&mut digest);

        loop {
            v = mac(&k, &[&v]);
            let mut nonce = decode_limbs::<N>(&v);
            let signature = self.sign_candidate(&nonce, &d_m, &z_m);
            zeroize_u64(&mut nonce);
            if let Some(result) = signature {
                zeroize_bytes(&mut v);
                zeroize_bytes(&mut k);
                zeroize_u64(&mut d_m);
                zeroize_u64(&mut z_m);
                return result;
            }
            // §3.2.h.3 advances the current state for every rejected nonce.
            k = mac(&k, &[&v, &[0x00]]);
            v = mac(&k, &[&v]);
        }
    }
}

/// Deterministic RFC 6979 ECDSA signing key.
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

impl core::fmt::Debug for P256SigningKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("P256SigningKey([REDACTED])")
    }
}

impl P256SigningKey {
    /// Construct from a big-endian private scalar (`1 <= d < n`).
    pub fn from_scalar_be(bytes: &[u8; 32]) -> Result<Self, InvalidEccInput> {
        // Public-key derivation checks the scalar range before multiplication.
        let public_key = P256.public_key::<65>(bytes)?;
        let mut scalar = limbs_from_be_slice::<4>(bytes).ok_or(InvalidEccInput)?;
        let key = Self { scalar, scalar_be: *bytes, public_key };
        zeroize_u64(&mut scalar);
        Ok(key)
    }

    /// Parse a SEC1 DER `ECPrivateKey`.
    pub fn from_sec1_der(der: &[u8]) -> Result<Self, InvalidEccInput> {
        let (raw, embedded) = parse_sec1_ec_private_key::<32>(der, OID_P256_TLV)
            .ok_or(InvalidEccInput)?;
        let key = Self::from_scalar_be(raw)?;
        if let Some(point) = embedded {
            if !crate::ct::ct_eq_bytes(point, &key.public_key).declassify_bool() {
                return Err(InvalidEccInput);
            }
        }
        Ok(key)
    }

    /// Parse attribute-free PKCS#8 v0 containing a SEC1 key.
    pub fn from_pkcs8_der(der: &[u8]) -> Result<Self, InvalidEccInput> {
        let inner = crate::der::read_pkcs8::<2>(der, PKCS8_ALG_ID_P256).ok_or(InvalidEccInput)?;
        Self::from_sec1_der(inner)
    }

    /// Return the uncompressed SEC1 public key (`0x04 || x || y`).
    #[must_use]
    pub fn public_key_uncompressed(&self) -> &[u8; 65] {
        &self.public_key
    }
}

/// Deterministic RFC 6979 ECDSA signing key.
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

impl core::fmt::Debug for P384SigningKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("P384SigningKey([REDACTED])")
    }
}

impl P384SigningKey {
    /// Construct from a big-endian private scalar (`1 <= d < n`).
    pub fn from_scalar_be(bytes: &[u8; 48]) -> Result<Self, InvalidEccInput> {
        // Public-key derivation checks the scalar range before multiplication.
        let public_key = P384.public_key::<97>(bytes)?;
        let mut scalar = limbs_from_be_slice::<6>(bytes).ok_or(InvalidEccInput)?;
        let key = Self { scalar, scalar_be: *bytes, public_key };
        zeroize_u64(&mut scalar);
        Ok(key)
    }

    /// Parse a SEC1 DER `ECPrivateKey`.
    pub fn from_sec1_der(der: &[u8]) -> Result<Self, InvalidEccInput> {
        let (raw, embedded) = parse_sec1_ec_private_key::<48>(der, OID_P384_TLV)
            .ok_or(InvalidEccInput)?;
        let key = Self::from_scalar_be(raw)?;
        if let Some(point) = embedded {
            if !crate::ct::ct_eq_bytes(point, &key.public_key).declassify_bool() {
                return Err(InvalidEccInput);
            }
        }
        Ok(key)
    }

    /// Parse attribute-free PKCS#8 v0 containing a SEC1 key.
    pub fn from_pkcs8_der(der: &[u8]) -> Result<Self, InvalidEccInput> {
        let inner = crate::der::read_pkcs8::<2>(der, PKCS8_ALG_ID_P384).ok_or(InvalidEccInput)?;
        Self::from_sec1_der(inner)
    }

    /// Return the uncompressed SEC1 public key (`0x04 || x || y`).
    #[must_use]
    pub fn public_key_uncompressed(&self) -> &[u8; 97] {
        &self.public_key
    }
}

impl P256SigningKey {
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
        for (dst, &byte) in out.iter_mut().zip(PREFIX.iter().chain(&self.scalar_be)) {
            *dst = byte;
        }
        out
    }

    /// Sign `message` with ECDSA P-256 / SHA-256 (RFC 6979), returning `(der_bytes, len)`.
    #[must_use]
    pub fn sign_sha256_der(&self, message: &[u8]) -> ([u8; 104], usize) {
        P256.sign_digest(&self.scalar, &self.scalar_be, blaze_sha256::digest(message), hmac_sha256_parts)
    }
}

impl P384SigningKey {
    /// Sign `message` with ECDSA P-384 / SHA-384 (RFC 6979), returning `(der_bytes, len)`.
    #[must_use]
    pub fn sign_sha384_der(&self, message: &[u8]) -> ([u8; 104], usize) {
        P384.sign_digest(&self.scalar, &self.scalar_be, sha512::hash_384(message), hmac_sha384_parts)
    }
}

#[cfg(test)]
mod tests {
    use super::{
        InvalidEccInput, P256, P256SigningKey, P384, P384SigningKey, limbs_to_be_bytes, p256_ecdh,
        p256_public_key, p256_scalar_from_random, p256_verify_ecdsa_sha256, p384_ecdh,
        p384_public_key, p384_scalar_from_random, p384_verify_ecdsa_sha384, parse_ecdsa_der_sig,
    };
    use crate::decode_hex;

    #[test]
    fn scalar_and_coordinate_boundaries() {
        let mut order = [0u8; 32];
        limbs_to_be_bytes(&P256.fq.m, &mut order);
        assert_eq!(p256_public_key(&order), Err(InvalidEccInput));
        assert_eq!(p256_public_key(&[0; 32]), Err(InvalidEccInput));
        let mut one = [0u8; 32];
        one[31] = 1;
        assert_eq!(p256_scalar_from_random(one), one);
        for seed in [order, [0; 32]] {
            let sampled = p256_scalar_from_random(seed);
            assert_ne!(sampled, one);
            assert!(p256_public_key(&sampled).is_ok());
        }
        let mut point = crate::ok(p256_public_key(&one), "generator");
        limbs_to_be_bytes(&P256.fp.m, &mut point[1..33]);
        assert_eq!(p256_ecdh(&one, &point), Err(InvalidEccInput));

        let mut order384 = [0u8; 48];
        limbs_to_be_bytes(&P384.fq.m, &mut order384);
        assert_eq!(p384_public_key(&order384), Err(InvalidEccInput));
        let scalar = p384_scalar_from_random(order384);
        let mut point384 = crate::ok(p384_public_key(&scalar), "valid resampled scalar");
        limbs_to_be_bytes(&P384.fp.m, &mut point384[49..]);
        assert_eq!(p384_ecdh(&scalar, &point384), Err(InvalidEccInput));
    }

    #[test]
    fn sec1_requires_fixed_width_and_matching_public_key() {
        let mut der = [0u8; 109];
        der[..7].copy_from_slice(&[0x30, 107, 2, 1, 1, 4, 32]);
        der[38] = 1;
        der[39..44].copy_from_slice(&[0xa1, 68, 3, 66, 0]);
        let mut scalar = [0u8; 32];
        scalar[31] = 1;
        let public = crate::ok(p256_public_key(&scalar), "scalar one");
        der[44..].copy_from_slice(&public);
        assert!(P256SigningKey::from_sec1_der(&der).is_ok());
        der[108] ^= 1;
        assert!(P256SigningKey::from_sec1_der(&der).is_err());
        der[108] ^= 1;
        der[43] = 1;
        assert!(P256SigningKey::from_sec1_der(&der).is_err());
        assert!(P256SigningKey::from_sec1_der(&[0x30, 6, 2, 1, 1, 4, 1, 1]).is_err());
    }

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
        let pub_i = crate::ok(p256_public_key(&di), "p256 pub i");
        let pub_r = crate::ok(p256_public_key(&dr), "p256 pub r");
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
        let pub_i384 = crate::ok(p384_public_key(&di384), "p384 pub i");
        let pub_r384 = crate::ok(p384_public_key(&dr384), "p384 pub r");
        assert_eq!(p384_ecdh(&di384, &pub_r384), Ok(expected_shared_384));
        assert_eq!(p384_ecdh(&dr384, &pub_i384), Ok(expected_shared_384));
    }

    #[test]
    fn rfc6979_ecdsa_p256_and_p384_kat_and_tamper() {
        // RFC 6979 Appendix A.2.5: ECDSA P-256 / SHA-256, message = "sample".
        let x256 = decode_hex::<32>(
            b"c9afa9d845ba75166b5c215767b1d6934e50c3db36e89b127b8a622b120f6721",
        );
        let sk256 = crate::ok(P256SigningKey::from_scalar_be(&x256), "p256 key");
        let expected_r = decode_hex::<32>(
            b"efd48b2aacb6a8fd1140dd9cd45e81d69d2c877b56aaf991c34d0ea84eaf3716",
        );
        let expected_s = decode_hex::<32>(
            b"f7cb1c942d657c41d436c7a1b6e29f65f3e900dbb9aff4064dc4ab2f843acda8",
        );
        let (sig_buf, sig_len) = sk256.sign_sha256_der(b"sample");
        let sig = &sig_buf[..sig_len];
        let (r_limbs, s_limbs) = crate::some(parse_ecdsa_der_sig::<4>(sig), "valid DER");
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
        let reloaded = crate::ok(P256SigningKey::from_pkcs8_der(&pkcs8), "reload pkcs8");
        assert_eq!(reloaded.public_key_uncompressed(), sk256.public_key_uncompressed());

        // RFC 6979 Appendix A.2.6: ECDSA P-384 / SHA-384, message = "sample".
        let x384 = decode_hex::<48>(
            b"6b9d3dad2e1b8c1c05b19875b6659f4de23c3b667bf297ba9aa47740787137d8\
              96d5724e4c70a825f872c9ea60d2edf5",
        );
        let sk384 = crate::ok(P384SigningKey::from_scalar_be(&x384), "p384 key");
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
        let (r384_l, s384_l) = crate::some(parse_ecdsa_der_sig::<6>(sig384), "valid P-384 DER");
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
        let mut bad384 = *sk384.public_key_uncompressed();
        bad384[96] ^= 1;
        assert!(!p384_verify_ecdsa_sha384(&bad384, b"sample", sig384));
        assert_eq!(p384_ecdh(&x384, &bad384), Err(InvalidEccInput));
        let infinity = [0u8];
        assert!(!p256_verify_ecdsa_sha256(&infinity, b"sample", sig));
        assert!(!p384_verify_ecdsa_sha384(&infinity, b"sample", sig384));
        assert_eq!(p256_ecdh(&x256, &infinity), Err(InvalidEccInput));
        assert_eq!(p384_ecdh(&x384, &infinity), Err(InvalidEccInput));
    }
}
