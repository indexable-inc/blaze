//! Curve25519 prime-order subgroup (`FROST(Ed25519, SHA-512)`) scalar and point arithmetic.
//!
//! - [`Scalar`]: Constant-time arithmetic modulo the prime basepoint order
//!   `L = 2^252 + 27742317777372353535851937790883648493`, including wide 64-byte Barrett
//!   reduction, constant-time add/sub/neg/mul, and constant-time Fermat inversion `a^(L - 2)`.
//! - [`Point`]: Extended twisted Edwards25519 coordinates `(X : Y : Z : T)` over
//!   `GF(2^255 - 19)` with unified complete addition and constant-time 4-bit fixed-window scalar
//!   multiplication (zero secret-dependent branches or memory accesses).
//! - [`GroupElement`]: Verified proof type guaranteeing canonical RFC 8032 encoding, non-identity,
//!   and exact prime order `L` (`[L]P == O`).
//! - [`lagrange_coefficient`]: Exact Lagrange basis interpolation at `x = 0` over distinct
//!   non-zero [`ParticipantId`]s.

use core::fmt;
use core::hint::black_box;
use core::sync::atomic::{Ordering, compiler_fence};

use blaze_int::Cast;

use crate::{ELEMENT_LEN, FrostError, MAX_PARTICIPANTS, ParticipantId, SCALAR_LEN};

/// Group order `L = 2^252 + 27742317777372353535851937790883648493` in little-endian 64-bit limbs.
pub const GROUP_ORDER_L: [u64; 4] = [
    0x5812_631a_5cf5_d3ed,
    0x14de_f9de_a2f7_9cd6,
    0x0000_0000_0000_0000,
    0x1000_0000_0000_0000,
];

/// `L - 2`, used for constant-time Fermat scalar inversion `a^(L - 2) mod L`.
const L_MINUS_2: [u64; 4] = [
    0x5812_631a_5cf5_d3eb,
    0x14de_f9de_a2f7_9cd6,
    0x0000_0000_0000_0000,
    0x1000_0000_0000_0000,
];

/// `floor(2^512 / L)`, Barrett reduction constant computed at compile time.
const BARRETT_MU: [u64; 5] = compute_barrett_mu();

/// Overwrites every byte in `buf` with zero behind a `black_box` + compiler fence barrier
/// without any `unsafe` code.
#[inline(never)]
pub(crate) fn zeroize_bytes(buf: &mut [u8]) {
    for slot in buf.iter_mut() {
        *slot = 0;
    }
    black_box(buf);
    compiler_fence(Ordering::SeqCst);
}

/// Overwrites every `u64` word in `words` with zero behind a `black_box` + compiler fence barrier
/// without any `unsafe` code.
#[inline(never)]
pub(crate) fn zeroize_u64s(words: &mut [u64]) {
    for slot in words.iter_mut() {
        *slot = 0;
    }
    black_box(words);
    compiler_fence(Ordering::SeqCst);
}

#[inline(always)]
const fn wide(x: u64) -> u128 {
    Cast::<u64, u128>::widen(x)
}

#[inline(always)]
const fn low(x: u128) -> u64 {
    Cast::<u128, u64>::truncate(x)
}

/// Branchless equality returning `1` if `a == b`, else `0`.
#[inline(always)]
const fn ct_eq_u64(a: u64, b: u64) -> u64 {
    let diff = a ^ b;
    let nonzero = (diff | diff.wrapping_neg()) >> 63;
    nonzero ^ 1
}

/// Constant-time 32-byte array equality.
pub(crate) const fn ct_bytes_eq(a: &[u8; 32], b: &[u8; 32]) -> bool {
    ct_array_eq(a, b)
}

/// Constant-time 64-byte array equality.
pub(crate) const fn ct_bytes_eq_64(a: &[u8; 64], b: &[u8; 64]) -> bool {
    ct_array_eq(a, b)
}

const fn ct_array_eq<const N: usize>(a: &[u8; N], b: &[u8; N]) -> bool {
    let mut diff = 0u8;
    let mut left: &[u8] = a;
    let mut right: &[u8] = b;
    while let ([x, xs @ ..], [y, ys @ ..]) = (left, right) {
        diff |= *x ^ *y;
        left = xs;
        right = ys;
    }
    diff == 0
}

/// Returns `a` when `choice == 0`, `b` for any non-zero `choice` (branchless).
#[inline(always)]
const fn ct_select_limbs(a: &[u64; 4], b: &[u64; 4], choice: u64) -> [u64; 4] {
    let bit = (choice | choice.wrapping_neg()) >> 63;
    let mask = 0u64.wrapping_sub(bit);
    let [a0, a1, a2, a3] = *a;
    let [b0, b1, b2, b3] = *b;
    [
        (a0 & !mask) | (b0 & mask),
        (a1 & !mask) | (b1 & mask),
        (a2 & !mask) | (b2 & mask),
        (a3 & !mask) | (b3 & mask),
    ]
}

/// Branchless 256-bit addition returning `(sum, carry)`.
const fn add_raw(a: &[u64; 4], b: &[u64; 4]) -> ([u64; 4], u64) {
    let mut out = [0u64; 4];
    let mut carry = 0u64;
    let mut left: &[u64] = a;
    let mut right: &[u64] = b;
    let mut dst: &mut [u64] = &mut out;
    while let ([x, xs @ ..], [y, ys @ ..], [slot, tail @ ..]) = (left, right, dst) {
        // Two 64-bit limbs plus one carry bit need at most 65 bits.
        let sum = wide(*x).strict_add(wide(*y)).strict_add(wide(carry));
        *slot = low(sum);
        carry = low(sum >> 64);
        left = xs;
        right = ys;
        dst = tail;
    }
    (out, carry)
}

/// Branchless 256-bit subtraction returning `(diff mod 2^256, borrow)` where `borrow` is `0` or `1`.
const fn sub_raw(a: &[u64; 4], b: &[u64; 4]) -> ([u64; 4], u64) {
    let mut out = [0u64; 4];
    let mut borrow = 0u64;
    let mut left: &[u64] = a;
    let mut right: &[u64] = b;
    let mut dst: &mut [u64] = &mut out;
    while let ([x, xs @ ..], [y, ys @ ..], [slot, tail @ ..]) = (left, right, dst) {
        let diff = wide(*x).wrapping_sub(wide(*y)).wrapping_sub(wide(borrow));
        *slot = low(diff);
        borrow = low(diff >> 127);
        left = xs;
        right = ys;
        dst = tail;
    }
    (out, borrow)
}

/// Constant-time `a < b` for 4-limb unsigned integers.
const fn ct_lt(a: &[u64; 4], b: &[u64; 4]) -> bool {
    let (_, borrow) = sub_raw(a, b);
    borrow == 1
}

/// Constant-time single conditional subtraction by `L` for `r < 2L`.
const fn ct_reduce_once(r: [u64; 4]) -> [u64; 4] {
    let (diff, borrow) = sub_raw(&r, &GROUP_ORDER_L);
    ct_select_limbs(&diff, &r, borrow)
}

/// Computes `floor(2^512 / L)` by binary long division at compile time.
const fn compute_barrett_mu() -> [u64; 5] {
    let mut rem = [0u64; 4];
    let mut quotient = [0u64; 5];
    let mut bit = 513usize;
    while bit > 0 {
        bit -= 1;
        let incoming = if bit == 512 { 1u64 } else { 0u64 };
        let [r0, r1, r2, r3] = rem;
        rem = [
            (r0 << 1) | incoming,
            (r1 << 1) | (r0 >> 63),
            (r2 << 1) | (r1 >> 63),
            (r3 << 1) | (r2 >> 63),
        ];
        let (diff, borrow) = sub_raw(&rem, &GROUP_ORDER_L);
        if borrow == 0 {
            rem = diff;
        }
        let [q0, q1, q2, q3, q4] = quotient;
        quotient = [
            (q0 << 1) | (borrow ^ 1),
            (q1 << 1) | (q0 >> 63),
            (q2 << 1) | (q1 >> 63),
            (q3 << 1) | (q2 >> 63),
            (q4 << 1) | (q3 >> 63),
        ];
    }
    quotient
}

/// Low `C` limbs of `a * b` in 64-bit little-endian limbs.
const fn mul_low<const A: usize, const B: usize, const C: usize>(
    a: &[u64; A],
    b: &[u64; B],
) -> [u64; C] {
    let mut out = [0u64; C];
    let mut left: &[u64] = a;
    let mut row: &mut [u64] = &mut out;
    while let [x, xs @ ..] = left {
        let mut carry = 0u64;
        let mut right: &[u64] = b;
        let mut dst = &mut *row;
        while let [y, ys @ ..] = right {
            let [slot, tail @ ..] = dst else { break };
            // For M = 2^64 - 1, the maximum M*M + M + M is exactly u128::MAX.
            let t = wide(*x).strict_mul(wide(*y)).strict_add(wide(*slot)).strict_add(wide(carry));
            *slot = low(t);
            carry = low(t >> 64);
            right = ys;
            dst = tail;
        }
        if let [slot, ..] = dst {
            *slot = carry;
        }
        let [_, next @ ..] = row else { break };
        row = next;
        left = xs;
    }
    out
}

/// Constant-time Barrett reduction of an arbitrary 512-bit little-endian integer `x` modulo `L`.
const fn reduce_limbs(x: &[u64; 8]) -> Scalar {
    let product: [u64; 13] = mul_low(x, &BARRETT_MU);
    let [.., q0, q1, q2, q3, q4] = product;
    let q = [q0, q1, q2, q3, q4];
    let ql: [u64; 4] = mul_low(&q, &GROUP_ORDER_L);
    // 0 <= x - q*L < 2*L < 2^254 < 2^256, so low 256 bits give the exact remainder before final sub.
    let [x0, x1, x2, x3, ..] = *x;
    let (r, _) = sub_raw(&[x0, x1, x2, x3], &ql);
    Scalar(ct_reduce_once(r))
}

// All callers supply exactly eight bytes per limb.
const fn load_limbs<const N: usize>(mut bytes: &[u8]) -> [u64; N] {
    let mut limbs = [0u64; N];
    let mut dst: &mut [u64] = &mut limbs;
    while let ([a, b, c, d, e, f, g, h, rest @ ..], [word, tail @ ..]) = (bytes, dst) {
        *word = u64::from_le_bytes([*a, *b, *c, *d, *e, *f, *g, *h]);
        bytes = rest;
        dst = tail;
    }
    limbs
}

const fn store_limbs([a, b, c, d]: [u64; 4]) -> [u8; 32] {
    let [a0, a1, a2, a3, a4, a5, a6, a7] = a.to_le_bytes();
    let [b0, b1, b2, b3, b4, b5, b6, b7] = b.to_le_bytes();
    let [c0, c1, c2, c3, c4, c5, c6, c7] = c.to_le_bytes();
    let [d0, d1, d2, d3, d4, d5, d6, d7] = d.to_le_bytes();
    [
        a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7,
        c0, c1, c2, c3, c4, c5, c6, c7, d0, d1, d2, d3, d4, d5, d6, d7,
    ]
}

/// Canonical scalar modulo the Edwards25519 prime subgroup order `L`.
///
/// Invariant: every `Scalar` value is strictly in `[0, L - 1]`.
#[derive(Clone, Copy, Debug)]
pub struct Scalar(pub(crate) [u64; 4]);

impl PartialEq for Scalar {
    fn eq(&self, other: &Self) -> bool {
        self.ct_eq(other)
    }
}

impl Eq for Scalar {}

impl Scalar {
    /// Additive identity `0 mod L`.
    pub const ZERO: Scalar = Scalar([0, 0, 0, 0]);
    /// Multiplicative identity `1 mod L`.
    pub const ONE: Scalar = Scalar([1, 0, 0, 0]);

    /// Constructs a canonical scalar from a `u16`.
    #[must_use]
    pub const fn from_u16(value: u16) -> Scalar {
        Scalar([Cast::<u16, u64>::widen(value), 0, 0, 0])
    }

    /// Constructs a canonical scalar from a `u64`.
    #[must_use]
    pub const fn from_u64(value: u64) -> Scalar {
        Scalar([value, 0, 0, 0])
    }

    /// Decodes a canonical 32-byte little-endian scalar strictly below `L` (RFC 9591 Section 6.1).
    pub const fn from_canonical_bytes(bytes: &[u8; SCALAR_LEN]) -> Result<Scalar, FrostError> {
        let limbs = load_limbs::<4>(bytes);
        if ct_lt(&limbs, &GROUP_ORDER_L) {
            Ok(Scalar(limbs))
        } else {
            Err(FrostError::InvalidScalarEncoding)
        }
    }

    /// Encodes this scalar as 32 little-endian bytes (`SerializeScalar`, RFC 9591 Section 6.1).
    #[must_use]
    pub const fn to_bytes(&self) -> [u8; SCALAR_LEN] {
        store_limbs(self.0)
    }

    /// Reduces a 64-byte little-endian integer modulo `L` in constant time.
    #[must_use]
    pub const fn reduce_wide(bytes: &[u8; 64]) -> Scalar {
        reduce_limbs(&load_limbs::<8>(bytes))
    }

    /// Constant-time equality check.
    #[must_use]
    pub const fn ct_eq(&self, other: &Scalar) -> bool {
        let [a0, a1, a2, a3] = self.0;
        let [b0, b1, b2, b3] = other.0;
        let diff = (a0 ^ b0) | (a1 ^ b1) | (a2 ^ b2) | (a3 ^ b3);
        diff == 0
    }

    /// Constant-time zero check.
    #[must_use]
    pub const fn is_zero(&self) -> bool {
        self.ct_eq(&Scalar::ZERO)
    }

    /// Constant-time select: returns `a` when `choice == 0`, `b` for any non-zero `choice`.
    #[must_use]
    pub const fn ct_select(a: &Scalar, b: &Scalar, choice: u64) -> Scalar {
        Scalar(ct_select_limbs(&a.0, &b.0, choice))
    }

    /// Constant-time modular addition `(self + other) mod L`.
    #[must_use]
    pub const fn add(&self, other: &Scalar) -> Scalar {
        let (sum, _) = add_raw(&self.0, &other.0);
        Scalar(ct_reduce_once(sum))
    }

    /// Constant-time modular subtraction `(self - other) mod L`.
    #[must_use]
    pub const fn sub(&self, other: &Scalar) -> Scalar {
        let (diff, borrow) = sub_raw(&self.0, &other.0);
        let (diff_plus_l, _) = add_raw(&diff, &GROUP_ORDER_L);
        Scalar(ct_select_limbs(&diff, &diff_plus_l, borrow))
    }

    /// Constant-time modular negation `(-self) mod L`.
    #[must_use]
    pub const fn neg(&self) -> Scalar {
        Scalar::ZERO.sub(self)
    }

    /// Constant-time modular multiplication `(self * other) mod L`.
    #[must_use]
    pub const fn mul(&self, other: &Scalar) -> Scalar {
        let prod: [u64; 8] = mul_low(&self.0, &other.0);
        reduce_limbs(&prod)
    }

    /// Constant-time modular squaring `self^2 mod L`.
    #[must_use]
    pub const fn square(&self) -> Scalar {
        self.mul(self)
    }

    /// Modular multiplicative inverse `self^(-1) mod L` via Fermat's Little Theorem
    /// (`self^(L - 2) mod L`). Returns `None` if `self == 0`; the exponentiation over non-zero
    /// scalars is constant-time.
    #[must_use]
    pub const fn invert(&self) -> Option<Scalar> {
        if self.is_zero() {
            return None;
        }
        let mut acc = Scalar::ONE;
        let mut exponent: &[u64] = &L_MINUS_2;
        let mut bit = 253 - 3 * 64;
        while let [rest @ .., limb] = exponent {
            while bit > 0 {
                bit -= 1;
                acc = acc.square();
                let b = (*limb >> bit) & 1;
                let prod = acc.mul(self);
                acc = Scalar::ct_select(&acc, &prod, b);
            }
            exponent = rest;
            bit = 64;
        }
        Some(acc)
    }

    /// Overwrites this scalar's limbs with zero.
    pub(crate) fn zeroize(&mut self) {
        zeroize_u64s(&mut self.0);
    }
}

/// Non-`Copy`, zeroize-on-drop RAII wrapper for temporary secret scalars.
pub(crate) struct SecretScalar(Scalar);

impl SecretScalar {
    pub(crate) const fn new(scalar: Scalar) -> Self {
        Self(scalar)
    }

    pub(crate) const fn as_scalar(&self) -> &Scalar {
        &self.0
    }
}

impl Drop for SecretScalar {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

impl fmt::Debug for SecretScalar {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("SecretScalar([REDACTED])")
    }
}

// ============================================================================
// Field GF(2^255 - 19) in five 51-bit limbs
// ============================================================================

const FE_MASK: u64 = (1 << 51) - 1;

// Decoding and carrying leave each limb below 2^52. Point formulas add at most
// three such limbs before multiplication, so even an unreduced sum is below 2^54.
#[derive(Clone, Copy, Debug)]
struct Fe([u64; 5]);

#[inline(always)]
const fn fe_mul_limb(x: u64, y: u64) -> u128 {
    wide(x).strict_mul(wide(y))
}

// Each column of mul or square totals at most five products of two 54-bit
// limbs scaled by at most 19, hence < 2^115. Carry propagation stays below
// 2^116, so folding the top carry by 19 leaves l0 < 2^70 and l1 < 2^52.
const fn carry_wide([w0, w1, w2, w3, w4]: [u128; 5]) -> Fe {
    let mask = wide(FE_MASK);
    let c1 = w1.strict_add(w0 >> 51);
    let c2 = w2.strict_add(c1 >> 51);
    let c3 = w3.strict_add(c2 >> 51);
    let c4 = w4.strict_add(c3 >> 51);
    let l0 = (w0 & mask).strict_add((c4 >> 51).strict_mul(19));
    let l1 = (c1 & mask).strict_add(l0 >> 51);
    Fe([low(l0 & mask), low(l1), low(c2 & mask), low(c3 & mask), low(c4 & mask)])
}

impl Fe {
    const ZERO: Fe = Fe([0; 5]);
    const ONE: Fe = Fe([1, 0, 0, 0, 0]);

    const fn from_bytes(bytes: &[u8; 32]) -> Fe {
        let [w0, w1, w2, w3] = load_limbs::<4>(bytes);
        Fe([
            w0 & FE_MASK,
            ((w0 >> 51) | (w1 << 13)) & FE_MASK,
            ((w1 >> 38) | (w2 << 26)) & FE_MASK,
            ((w2 >> 25) | (w3 << 39)) & FE_MASK,
            (w3 >> 12) & FE_MASK,
        ])
    }

    // Even for a full u64 the carry is below 2^13 before scaling by 19.
    const fn carried(&self) -> Fe {
        let [l0, l1, l2, l3, l4] = self.0;
        Fe([
            (l0 & FE_MASK).strict_add((l4 >> 51).strict_mul(19)),
            (l1 & FE_MASK).strict_add(l0 >> 51),
            (l2 & FE_MASK).strict_add(l1 >> 51),
            (l3 & FE_MASK).strict_add(l2 >> 51),
            (l4 & FE_MASK).strict_add(l3 >> 51),
        ])
    }

    const fn to_bytes(&self) -> [u8; 32] {
        let [mut l0, mut l1, mut l2, mut l3, mut l4] = self.carried().0;
        // After carried(), each limb plus 19 fits in 52 bits and q is a single bit.
        let mut q = l0.strict_add(19) >> 51;
        q = l1.strict_add(q) >> 51;
        q = l2.strict_add(q) >> 51;
        q = l3.strict_add(q) >> 51;
        q = l4.strict_add(q) >> 51;
        l0 = l0.strict_add(q.strict_mul(19));
        l1 = l1.strict_add(l0 >> 51);
        l0 &= FE_MASK;
        l2 = l2.strict_add(l1 >> 51);
        l1 &= FE_MASK;
        l3 = l3.strict_add(l2 >> 51);
        l2 &= FE_MASK;
        l4 = l4.strict_add(l3 >> 51);
        l3 &= FE_MASK;
        l4 &= FE_MASK;
        store_limbs([
            l0 | (l1 << 51),
            (l1 >> 13) | (l2 << 38),
            (l2 >> 26) | (l3 << 25),
            (l3 >> 39) | (l4 << 12),
        ])
    }

    const fn ct_select(a: &Fe, b: &Fe, choice: u64) -> Fe {
        let bit = (choice | choice.wrapping_neg()) >> 63;
        let mask = 0u64.wrapping_sub(bit);
        let [a0, a1, a2, a3, a4] = a.0;
        let [b0, b1, b2, b3, b4] = b.0;
        Fe([
            (a0 & !mask) | (b0 & mask),
            (a1 & !mask) | (b1 & mask),
            (a2 & !mask) | (b2 & mask),
            (a3 & !mask) | (b3 & mask),
            (a4 & !mask) | (b4 & mask),
        ])
    }

    const fn add(&self, other: &Fe) -> Fe {
        let [a0, a1, a2, a3, a4] = self.0;
        let [b0, b1, b2, b3, b4] = other.0;
        Fe([
            a0.strict_add(b0),
            a1.strict_add(b1),
            a2.strict_add(b2),
            a3.strict_add(b3),
            a4.strict_add(b4),
        ])
    }

    const fn sub(&self, other: &Fe) -> Fe {
        const P16_0: u64 = 16 * ((1 << 51) - 19);
        const P16: u64 = 16 * ((1 << 51) - 1);
        let [a0, a1, a2, a3, a4] = self.0;
        let [b0, b1, b2, b3, b4] = other.0;
        // Each limb of 16p exceeds 2^54. The biased sum is below 2^56.
        Fe([
            a0.strict_add(P16_0).strict_sub(b0),
            a1.strict_add(P16).strict_sub(b1),
            a2.strict_add(P16).strict_sub(b2),
            a3.strict_add(P16).strict_sub(b3),
            a4.strict_add(P16).strict_sub(b4),
        ]).carried()
    }

    const fn neg(&self) -> Fe {
        Fe::ZERO.sub(self)
    }

    const fn mul(&self, other: &Fe) -> Fe {
        let [a0, a1, a2, a3, a4] = self.0;
        let [b0, b1, b2, b3, b4] = other.0;
        let (b1_19, b2_19, b3_19, b4_19) = (b1.strict_mul(19), b2.strict_mul(19), b3.strict_mul(19), b4.strict_mul(19));
        carry_wide([
            fe_mul_limb(a0, b0)
                .strict_add(fe_mul_limb(a4, b1_19))
                .strict_add(fe_mul_limb(a3, b2_19))
                .strict_add(fe_mul_limb(a2, b3_19))
                .strict_add(fe_mul_limb(a1, b4_19)),
            fe_mul_limb(a1, b0)
                .strict_add(fe_mul_limb(a0, b1))
                .strict_add(fe_mul_limb(a4, b2_19))
                .strict_add(fe_mul_limb(a3, b3_19))
                .strict_add(fe_mul_limb(a2, b4_19)),
            fe_mul_limb(a2, b0)
                .strict_add(fe_mul_limb(a1, b1))
                .strict_add(fe_mul_limb(a0, b2))
                .strict_add(fe_mul_limb(a4, b3_19))
                .strict_add(fe_mul_limb(a3, b4_19)),
            fe_mul_limb(a3, b0)
                .strict_add(fe_mul_limb(a2, b1))
                .strict_add(fe_mul_limb(a1, b2))
                .strict_add(fe_mul_limb(a0, b3))
                .strict_add(fe_mul_limb(a4, b4_19)),
            fe_mul_limb(a4, b0)
                .strict_add(fe_mul_limb(a3, b1))
                .strict_add(fe_mul_limb(a2, b2))
                .strict_add(fe_mul_limb(a1, b3))
                .strict_add(fe_mul_limb(a0, b4)),
        ])
    }

    const fn square(&self) -> Fe {
        let [a0, a1, a2, a3, a4] = self.0;
        let (a3_19, a4_19) = (a3.strict_mul(19), a4.strict_mul(19));
        let (d0, d1, d2) = (a0.strict_mul(2), a1.strict_mul(2), a2.strict_mul(2));
        carry_wide([
            fe_mul_limb(a0, a0).strict_add(fe_mul_limb(d1, a4_19)).strict_add(fe_mul_limb(d2, a3_19)),
            fe_mul_limb(a3, a3_19).strict_add(fe_mul_limb(d0, a1)).strict_add(fe_mul_limb(d2, a4_19)),
            fe_mul_limb(a1, a1).strict_add(fe_mul_limb(d0, a2)).strict_add(fe_mul_limb(a4.strict_mul(2), a3_19)),
            fe_mul_limb(a4, a4_19).strict_add(fe_mul_limb(d0, a3)).strict_add(fe_mul_limb(d1, a2)),
            fe_mul_limb(a2, a2).strict_add(fe_mul_limb(d0, a4)).strict_add(fe_mul_limb(d1, a3)),
        ])
    }

    const fn pow2k(&self, k: u32) -> Fe {
        let mut x = *self;
        let mut i = 0;
        while i < k {
            x = x.square();
            i += 1;
        }
        x
    }

    const fn pow22501(&self) -> (Fe, Fe) {
        let t0 = self.square();
        let t1 = t0.pow2k(2).mul(self);
        let t0 = t0.mul(&t1);
        let t2 = t0.square().mul(&t1);
        let t3 = t2.pow2k(5).mul(&t2);
        let t4 = t3.pow2k(10).mul(&t3);
        let t5 = t4.pow2k(20).mul(&t4);
        let t6 = t5.pow2k(10).mul(&t3);
        let t7 = t6.pow2k(50).mul(&t6);
        let t8 = t7.pow2k(100).mul(&t7);
        let t9 = t8.pow2k(50).mul(&t6);
        (t9, t0)
    }

    const fn invert(&self) -> Fe {
        let (t250, t11) = self.pow22501();
        t250.pow2k(5).mul(&t11)
    }

    const fn pow_p58(&self) -> Fe {
        let (t250, _) = self.pow22501();
        t250.pow2k(2).mul(self)
    }

    const fn is_negative(&self) -> bool {
        let [first, ..] = self.to_bytes();
        (first & 1) == 1
    }

    const fn is_zero(&self) -> bool {
        ct_bytes_eq(&self.to_bytes(), &[0u8; 32])
    }

    const fn equals(&self, other: &Fe) -> bool {
        ct_bytes_eq(&self.to_bytes(), &other.to_bytes())
    }
}

/// Curve constant `d = -121665 / 121666 mod p` (RFC 8032 Section 5.1).
const D: Fe = Fe::from_bytes(&[
    0xa3, 0x78, 0x59, 0x13, 0xca, 0x4d, 0xeb, 0x75, 0xab, 0xd8, 0x41, 0x41, 0x4d, 0x0a, 0x70, 0x00,
    0x98, 0xe8, 0x79, 0x77, 0x79, 0x40, 0xc7, 0x8c, 0x73, 0xfe, 0x6f, 0x2b, 0xee, 0x6c, 0x03, 0x52,
]);

/// `2d mod p` for extended Edwards point addition.
const D2: Fe = D.add(&D);

/// `sqrt(-1) = 2^((p - 1) / 4) mod p`.
const SQRT_M1: Fe = Fe::from_bytes(&[
    0xb0, 0xa0, 0x0e, 0x4a, 0x27, 0x1b, 0xee, 0xc4, 0x78, 0xe4, 0x2f, 0xad, 0x06, 0x18, 0x43, 0x2f,
    0xa7, 0xd7, 0xfb, 0x3d, 0x99, 0x00, 0x4d, 0x2b, 0x0b, 0xdf, 0xc1, 0x4f, 0x80, 0x24, 0x83, 0x2b,
]);

// ============================================================================
// Edwards25519 extended point arithmetic
// ============================================================================

#[derive(Clone, Copy, Debug)]
struct Projective {
    x: Fe,
    y: Fe,
    z: Fe,
}

#[derive(Clone, Copy, Debug)]
struct Completed {
    x: Fe,
    y: Fe,
    z: Fe,
    t: Fe,
}

#[derive(Clone, Copy, Debug)]
struct Cached {
    y_plus_x: Fe,
    y_minus_x: Fe,
    z: Fe,
    t2d: Fe,
}

impl Projective {
    const fn double(&self) -> Completed {
        let xx = self.x.square();
        let yy = self.y.square();
        let zz = self.z.square();
        let zz2 = zz.add(&zz);
        let x_plus_y_sq = self.x.add(&self.y).square();
        let yy_plus_xx = yy.add(&xx);
        let yy_minus_xx = yy.sub(&xx);
        Completed {
            x: x_plus_y_sq.sub(&yy_plus_xx),
            y: yy_plus_xx,
            z: yy_minus_xx,
            t: zz2.sub(&yy_minus_xx),
        }
    }
}

impl Completed {
    const fn to_point(self) -> Point {
        Point {
            x: self.x.mul(&self.t),
            y: self.y.mul(&self.z),
            z: self.z.mul(&self.t),
            t: self.x.mul(&self.y),
        }
    }

    const fn to_projective(self) -> Projective {
        Projective { x: self.x.mul(&self.t), y: self.y.mul(&self.z), z: self.z.mul(&self.t) }
    }
}

impl Cached {
    /// Unified, complete Edwards25519 addition (`add-2008-hwcd-3`).
    const fn add_to(&self, p: &Point) -> Completed {
        let pp = p.y.add(&p.x).mul(&self.y_plus_x);
        let mm = p.y.sub(&p.x).mul(&self.y_minus_x);
        let tt2d = p.t.mul(&self.t2d);
        let zz = p.z.mul(&self.z);
        let zz2 = zz.add(&zz);
        Completed { x: pp.sub(&mm), y: pp.add(&mm), z: zz2.add(&tt2d), t: zz2.sub(&tt2d) }
    }

    const fn ct_select(a: &Cached, b: &Cached, choice: u64) -> Cached {
        Cached {
            y_plus_x: Fe::ct_select(&a.y_plus_x, &b.y_plus_x, choice),
            y_minus_x: Fe::ct_select(&a.y_minus_x, &b.y_minus_x, choice),
            z: Fe::ct_select(&a.z, &b.z, choice),
            t2d: Fe::ct_select(&a.t2d, &b.t2d, choice),
        }
    }

    const fn ct_lookup(table: &[Cached; 16], digit: u64) -> Cached {
        let [first, rest @ ..] = table;
        let mut out = *first;
        let mut remaining: &[Cached] = rest;
        let mut i = 1u64;
        while let [entry, tail @ ..] = remaining {
            let choice = ct_eq_u64(i, digit);
            out = Cached::ct_select(&out, entry, choice);
            remaining = tail;
            // Exactly 15 entries follow the first.
            i = i.strict_add(1);
        }
        out
    }
}

/// Canonical encoding of the Edwards25519 basepoint `B` (`y = 4/5`, `x` even).
pub const BASEPOINT_BYTES: [u8; ELEMENT_LEN] = [
    0x58, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
    0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
];

const BASEPOINT_POINT: Point = GroupElement::BASEPOINT.to_point();
const _: () = assert!(Point::decode_canonical(&BASEPOINT_BYTES).is_ok());

/// Compile-time 4-bit fixed-window table `[0*B, 1*B, ..., 15*B]` for constant-time basepoint mul.
const BASE_RADIX16: [Cached; 16] = BASEPOINT_POINT.radix16_table();

/// Internal extended Edwards25519 point (may represent [`Point::IDENTITY`] during summation).
#[derive(Clone, Copy, Debug)]
pub struct Point {
    x: Fe,
    y: Fe,
    z: Fe,
    t: Fe,
}

impl Point {
    /// Neutral element `(0, 1)` in extended coordinates.
    pub const IDENTITY: Point = Point { x: Fe::ZERO, y: Fe::ONE, z: Fe::ONE, t: Fe::ZERO };

    /// Edwards25519 prime-order generator `B`.
    pub const BASEPOINT: Point = BASEPOINT_POINT;

    /// Strictly canonical RFC 8032 decoding (`y < p`, curve equation holds, no `-0`).
    pub const fn decode_canonical(bytes: &[u8; ELEMENT_LEN]) -> Result<Point, FrostError> {
        let y = Fe::from_bytes(bytes);
        let mut low_bytes = *bytes;
        let [.., last] = &mut low_bytes;
        let x_odd = (*last >> 7) == 1;
        *last &= 0x7f;
        if !ct_bytes_eq(&y.to_bytes(), &low_bytes) {
            return Err(FrostError::InvalidPointEncoding);
        }
        let (point, valid) = Self::recover_point(y, x_odd);
        if !valid {
            return Err(FrostError::InvalidPointEncoding);
        }
        Ok(point)
    }

    // RFC 8032 x recovery. Only a validated GroupElement can use the candidate
    // directly. Decoding external bytes also requires a square root and no -0.
    const fn recover_point(y: Fe, x_odd: bool) -> (Point, bool) {
        let yy = y.square();
        let u = yy.sub(&Fe::ONE);
        let v = D.mul(&yy).add(&Fe::ONE);
        let v3 = v.square().mul(&v);
        let v7 = v3.square().mul(&v);
        let mut x = u.mul(&v3).mul(&u.mul(&v7).pow_p58());
        let vxx = v.mul(&x.square());
        let square = vxx.equals(&u);
        let rotated = !square && vxx.equals(&u.neg());
        if rotated {
            x = x.mul(&SQRT_M1);
        }
        let valid = (square || rotated) && !(x.is_zero() && x_odd);
        if x.is_negative() != x_odd {
            x = x.neg();
        }
        (Point { x, y, z: Fe::ONE, t: x.mul(&y) }, valid)
    }

    /// Encodes this point to its canonical 32-byte RFC 8032 representation (branchless sign bit).
    #[must_use]
    pub const fn encode(&self) -> [u8; ELEMENT_LEN] {
        let z_inv = self.z.invert();
        let x = self.x.mul(&z_inv);
        let y = self.y.mul(&z_inv);
        let mut out = y.to_bytes();
        let [first, ..] = x.to_bytes();
        let [.., last] = &mut out;
        *last |= (first & 1) << 7;
        out
    }

    /// Returns `true` iff this point is the neutral element `(0, 1)`.
    #[must_use]
    pub const fn is_identity(&self) -> bool {
        (!self.z.is_zero()) & self.x.is_zero() & self.y.equals(&self.z)
    }

    /// Projective equality check (`X1 Z2 == X2 Z1` and `Y1 Z2 == Y2 Z1`, refusing `Z == 0`).
    #[must_use]
    pub const fn equals(&self, other: &Point) -> bool {
        let z_ok = (!self.z.is_zero()) & (!other.z.is_zero());
        let x_eq = self.x.mul(&other.z).equals(&other.x.mul(&self.z));
        let y_eq = self.y.mul(&other.z).equals(&other.y.mul(&self.z));
        z_ok & x_eq & y_eq
    }

    /// Point negation `-(x, y) = (-x, y)`.
    #[must_use]
    pub const fn neg(&self) -> Point {
        Point { x: self.x.neg(), y: self.y, z: self.z, t: self.t.neg() }
    }

    const fn to_cached(&self) -> Cached {
        Cached {
            y_plus_x: self.y.add(&self.x),
            y_minus_x: self.y.sub(&self.x),
            z: self.z,
            t2d: self.t.mul(&D2),
        }
    }

    const fn to_projective(self) -> Projective {
        Projective { x: self.x, y: self.y, z: self.z }
    }

    const fn radix16_table(&self) -> [Cached; 16] {
        let mut table = [Point::IDENTITY.to_cached(); 16];
        let mut current = Point::IDENTITY;
        let step = self.to_cached();
        let [_, rest @ ..] = &mut table;
        let mut remaining: &mut [Cached] = rest;
        while let [slot, tail @ ..] = remaining {
            current = step.add_to(&current).to_point();
            *slot = current.to_cached();
            remaining = tail;
        }
        table
    }

    /// Unified complete point addition `self + other`.
    #[must_use]
    pub const fn add(&self, other: &Point) -> Point {
        other.to_cached().add_to(self).to_point()
    }

    /// Unified complete point subtraction `self - other`.
    #[must_use]
    pub const fn sub(&self, other: &Point) -> Point {
        self.add(&other.neg())
    }

    /// Point doubling `2 * self`.
    #[must_use]
    pub const fn double(&self) -> Point {
        self.to_projective().double().to_point()
    }

    /// `[8]self` (cofactor multiplication via three doublings).
    #[must_use]
    pub const fn mul_by_cofactor(&self) -> Point {
        let mut proj = self.to_projective().double().to_projective();
        proj = proj.double().to_projective();
        proj.double().to_point()
    }

    /// Returns `true` iff `[8]self == O` (one of the 8 torsion points).
    #[must_use]
    pub const fn is_small_order(&self) -> bool {
        self.mul_by_cofactor().is_identity()
    }

    /// Constant-time 4-bit fixed-window scalar multiplication over an arbitrary 256-bit table.
    const fn scalar_mul_table(table: &[Cached; 16], limbs: &[u64; 4]) -> Point {
        let mut acc = Point::IDENTITY;
        let mut remaining: &[u64] = limbs;
        while let [rest @ .., limb] = remaining {
            // Sixteen 4-bit digits, with shift in 60, 56, ..., 0 after subtraction.
            let mut shift = 64u32;
            while shift > 0 {
                shift = shift.strict_sub(4);
                if rest.len() < 3 || shift < 60 {
                    let mut proj = acc.to_projective();
                    proj = proj.double().to_projective();
                    proj = proj.double().to_projective();
                    proj = proj.double().to_projective();
                    acc = proj.double().to_point();
                }
                let digit = limb.strict_shr(shift) & 0xf;
                let selected = Cached::ct_lookup(table, digit);
                acc = selected.add_to(&acc).to_point();
            }
            remaining = rest;
        }
        acc
    }

    /// Constant-time scalar multiplication `[scalar]B` using the compile-time basepoint table.
    #[must_use]
    pub const fn mul_base(scalar: &Scalar) -> Point {
        Point::scalar_mul_table(&BASE_RADIX16, &scalar.0)
    }

    /// Constant-time scalar multiplication `[scalar]self`.
    #[must_use]
    pub const fn scalar_mul(&self, scalar: &Scalar) -> Point {
        let table = self.radix16_table();
        Point::scalar_mul_table(&table, &scalar.0)
    }

    /// Returns `true` iff `[L]self == O` (lies in the prime-order subgroup).
    #[must_use]
    pub const fn is_torsion_free(&self) -> bool {
        let table = self.radix16_table();
        Point::scalar_mul_table(&table, &GROUP_ORDER_L).is_identity()
    }

    /// Public small-integer multiplication `[factor]self` (for public `ParticipantId` Horner
    /// polynomial commitment evaluation in Feldman VSS).
    #[must_use]
    pub const fn mul_u16(&self, factor: u16) -> Point {
        if factor == 0 {
            return Point::IDENTITY;
        }
        let cached = self.to_cached();
        let mut acc = Point::IDENTITY;
        let mut bit = 16u32;
        while bit > 0 {
            bit -= 1;
            acc = acc.double();
            if ((factor >> bit) & 1) == 1 {
                acc = cached.add_to(&acc).to_point();
            }
        }
        acc
    }

    /// Multi-scalar combination `sum_k [s_k]P_k` for verification equations.
    #[must_use]
    pub fn multi_scalar_mul(terms: &[(Scalar, Point)]) -> Point {
        let mut acc = Point::IDENTITY;
        for (scalar, point) in terms {
            acc = acc.add(&point.scalar_mul(scalar));
        }
        acc
    }
}

impl PartialEq for Point {
    fn eq(&self, other: &Self) -> bool {
        self.equals(other)
    }
}

impl Eq for Point {}

/// Validated non-identity Edwards25519 prime-order subgroup element (`ord(P) == L`).
///
/// Proof-type invariant: every `GroupElement` is canonically encoded per RFC 8032, is not the
/// identity element, and satisfies `[L]P == O`.
#[derive(Clone, Copy, Debug)]
pub struct GroupElement([u8; ELEMENT_LEN]);

impl PartialEq for GroupElement {
    fn eq(&self, other: &Self) -> bool {
        ct_bytes_eq(&self.0, &other.0)
    }
}

impl Eq for GroupElement {}

impl GroupElement {
    /// Prime-order Edwards25519 basepoint `B`.
    pub const BASEPOINT: GroupElement = GroupElement(BASEPOINT_BYTES);

    /// Strictly deserializes a 32-byte RFC 9591 Section 6.1 group element, rejecting:
    /// - non-canonical encodings (`y >= p`, off-curve, `-0`),
    /// - the identity element,
    /// - small-order torsion elements (`[8]P == O`),
    /// - mixed-order elements (`[L]P != O`).
    pub const fn from_bytes(bytes: &[u8; ELEMENT_LEN]) -> Result<GroupElement, FrostError> {
        let point = match Point::decode_canonical(bytes) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        if point.is_identity() {
            return Err(FrostError::IdentityElement);
        }
        if point.is_small_order() {
            return Err(FrostError::SmallOrderElement);
        }
        if !point.is_torsion_free() {
            return Err(FrostError::NonPrimeOrderElement);
        }
        Ok(GroupElement(*bytes))
    }

    /// Converts a prime-order subgroup [`Point`] into a [`GroupElement`], rejecting identity and
    /// verifying prime-order subgroup membership.
    pub const fn from_point(point: &Point) -> Result<GroupElement, FrostError> {
        if point.is_identity() {
            return Err(FrostError::IdentityElement);
        }
        if point.is_small_order() {
            return Err(FrostError::SmallOrderElement);
        }
        if !point.is_torsion_free() {
            return Err(FrostError::NonPrimeOrderElement);
        }
        Ok(GroupElement(point.encode()))
    }

    /// Converts an already-known prime-order subgroup [`Point`] (e.g. a sum/multiple of validated
    /// prime-order elements or `BASEPOINT`) into a [`GroupElement`], rejecting only the identity.
    pub(crate) const fn from_prime_order_point(point: &Point) -> Result<GroupElement, FrostError> {
        if point.is_identity() {
            return Err(FrostError::IdentityElement);
        }
        Ok(GroupElement(point.encode()))
    }

    /// Computes `[scalar]B`, rejecting `scalar == 0` (which yields the identity element).
    pub const fn mul_base(scalar: &Scalar) -> Result<GroupElement, FrostError> {
        if scalar.is_zero() {
            return Err(FrostError::IdentityElement);
        }
        let point = Point::mul_base(scalar);
        GroupElement::from_prime_order_point(&point)
    }

    /// Returns the canonical 32-byte RFC 8032 encoding (`SerializeElement`).
    #[must_use]
    pub const fn to_bytes(&self) -> [u8; ELEMENT_LEN] {
        self.0
    }

    /// Borrows the canonical 32-byte RFC 8032 encoding.
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; ELEMENT_LEN] {
        &self.0
    }

    /// Decompresses this validated element into extended coordinates.
    #[must_use]
    pub const fn to_point(&self) -> Point {
        let [.., last] = self.0;
        Point::recover_point(Fe::from_bytes(&self.0), (last >> 7) == 1).0
    }
}

/// Computes the Lagrange interpolation coefficient at `x = 0` for `participant` over the distinct
/// non-zero participant set `participants` (RFC 9591 Section 4.2):
///
/// `lambda_i(0) = prod_{j in S, j != i} (x_j / (x_j - x_i)) mod L`.
pub fn lagrange_coefficient(
    participant: ParticipantId,
    participants: &[ParticipantId],
) -> Result<Scalar, FrostError> {
    if participants.is_empty() {
        return Err(FrostError::UnknownParticipant(participant));
    }
    if participants.len() > MAX_PARTICIPANTS {
        return Err(FrostError::TooManyParticipants {
            max: MAX_PARTICIPANTS,
            actual: participants.len(),
        });
    }
    // Check uniqueness and membership.
    let mut found = false;
    let mut remaining = participants.iter();
    while let Some(&id_a) = remaining.next() {
        if id_a == participant {
            found = true;
        }
        for &id_b in remaining.as_slice() {
            if id_a == id_b {
                return Err(FrostError::DuplicateParticipant(id_a));
            }
        }
    }
    if !found {
        return Err(FrostError::UnknownParticipant(participant));
    }

    let x_i = participant.to_scalar();
    let mut numerator = Scalar::ONE;
    let mut denominator = Scalar::ONE;
    for &peer in participants {
        if peer == participant {
            continue;
        }
        let x_j = peer.to_scalar();
        numerator = numerator.mul(&x_j);
        denominator = denominator.mul(&x_j.sub(&x_i));
    }
    let den_inv = match denominator.invert() {
        Some(inv) => inv,
        None => return Err(FrostError::DuplicateParticipant(participant)),
    };
    Ok(numerator.mul(&den_inv))
}
