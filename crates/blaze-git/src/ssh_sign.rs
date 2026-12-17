//! Native `#![no_std]` sans-IO Ed25519 commit signing & OpenSSH `SSHSIG` v1 armor for GitHub-
//! verified Git commits (`gpgsig -----BEGIN SSH SIGNATURE-----`).
//!
//! - Implements constant-time RFC 8032 Ed25519 signing over `GF(2^255 - 19)` (zero `unsafe`,
//!   reusing `blaze_ed25519::sha512::Sha512` and self-verifying via `blaze_ed25519::verify`!).
//! - Implements OpenSSH `PROTOCOL.sshsig` v1 (`namespace = "git"`, `hash = "sha512"`) armor and
//!   Git commit `gpgsig` header embedding + stripping + verification.
//! - Parses & encodes OpenSSH `openssh-key-v1` Ed25519 private keys and `ssh-ed25519` public keys
//!   (explicitly detecting encrypted/passphrase keys and FIDO/Touch-ID `sk-ssh-ed25519` keys so
//!   automated callers NEVER hang on interactive prompts!).

#![blaze::sans_io]

use blaze_base64::{DecodeError, OutputTooSmall, STANDARD};
use blaze_ed25519::Refused;
use blaze_ed25519::sha512::Sha512;
use blaze_memchr::memchr;
use blaze_own::cap::{String, Vec};
use blaze_own::Alloc;

use crate::{guarded::{Scratch, Text, guard}, storage::u64_le};

// ---------------------------------------------------------------------------
// Constant-time GF(2^255 - 19) field arithmetic (five 51-bit limbs)
// ---------------------------------------------------------------------------

const MASK51: u64 = (1u64 << 51) - 1;

// Even the largest accepted comment fits with armor and line breaks in 128 KiB.
const MAX_COMMENT: usize = 64 << 10;
const MAX_KEY_PEM: usize = 128 << 10;

#[derive(Clone, Copy)]
struct Fe([u64; 5]);

#[inline]
const fn wide(x: u64) -> u128 {
    let [a, b, c, d, e, f, g, h] = x.to_le_bytes();
    u128::from_le_bytes([a, b, c, d, e, f, g, h, 0, 0, 0, 0, 0, 0, 0, 0])
}

// Extract the low limb without branching on secret data. The high limb
// is propagated separately in the schoolbook product.
#[inline]
const fn low_word(x: u128) -> u64 {
    let [a, b, c, d, e, f, g, h, ..] = x.to_le_bytes();
    u64::from_le_bytes([a, b, c, d, e, f, g, h])
}

#[inline]
const fn carry_wide(c: [u128; 5]) -> Fe {
    let mask = wide(MASK51);
    let [c0, c1, c2, c3, c4] = c;
    let c1 = c1 + (c0 >> 51);
    let c2 = c2 + (c1 >> 51);
    let c3 = c3 + (c2 >> 51);
    let c4 = c4 + (c3 >> 51);
    let l0 = (c0 & mask) + (c4 >> 51) * 19;
    let l1 = (c1 & mask) + (l0 >> 51);
    Fe([
        low_word(l0 & mask),
        low_word(l1),
        low_word(c2 & mask),
        low_word(c3 & mask),
        low_word(c4 & mask),
    ])
}

impl Fe {
    const ZERO: Fe = Fe([0; 5]);
    const ONE: Fe = Fe([1, 0, 0, 0, 0]);

    const fn from_bytes(bytes: &[u8; 32]) -> Fe {
        Fe([
            u64_le(bytes, 0) & MASK51,
            (u64_le(bytes, 6) >> 3) & MASK51,
            (u64_le(bytes, 12) >> 6) & MASK51,
            (u64_le(bytes, 19) >> 1) & MASK51,
            (u64_le(bytes, 24) >> 12) & MASK51,
        ])
    }

    const fn carried(&self) -> Fe {
        let [mut l0, mut l1, mut l2, mut l3, mut l4] = self.0;
        l1 += l0 >> 51;
        l0 &= MASK51;
        l2 += l1 >> 51;
        l1 &= MASK51;
        l3 += l2 >> 51;
        l2 &= MASK51;
        l4 += l3 >> 51;
        l3 &= MASK51;
        l0 += (l4 >> 51) * 19;
        l4 &= MASK51;
        l1 += l0 >> 51;
        l0 &= MASK51;
        Fe([l0, l1, l2, l3, l4])
    }

    fn to_bytes(&self) -> [u8; 32] {
        let [mut l0, mut l1, mut l2, mut l3, mut l4] = self.carried().0;
        let mut q = (l0 + 19) >> 51;
        q = (l1 + q) >> 51;
        q = (l2 + q) >> 51;
        q = (l3 + q) >> 51;
        q = (l4 + q) >> 51;
        l0 += 19 * q;
        l1 += l0 >> 51;
        l0 &= MASK51;
        l2 += l1 >> 51;
        l1 &= MASK51;
        l3 += l2 >> 51;
        l2 &= MASK51;
        l4 += l3 >> 51;
        l3 &= MASK51;
        l4 &= MASK51;
        let words = [
            l0 | (l1 << 51),
            (l1 >> 13) | (l2 << 38),
            (l2 >> 26) | (l3 << 25),
            (l3 >> 39) | (l4 << 12),
        ];
        scalar_to_32(&words)
    }

    const fn add(&self, rhs: &Fe) -> Fe {
        let [a0, a1, a2, a3, a4] = self.0;
        let [b0, b1, b2, b3, b4] = rhs.0;
        Fe([
            a0 + b0,
            a1 + b1,
            a2 + b2,
            a3 + b3,
            a4 + b4,
        ])
        .carried()
    }

    const fn sub(&self, rhs: &Fe) -> Fe {
        // Add 4*p (each limb < 2^52) so subtraction never underflows.
        const P4_0: u64 = 4 * ((1u64 << 51) - 19);
        const P4_REST: u64 = 4 * ((1u64 << 51) - 1);
        let [a0, a1, a2, a3, a4] = self.0;
        let [r0, r1, r2, r3, r4] = rhs.carried().0;
        Fe([
            (a0 + P4_0) - r0,
            (a1 + P4_REST) - r1,
            (a2 + P4_REST) - r2,
            (a3 + P4_REST) - r3,
            (a4 + P4_REST) - r4,
        ])
        .carried()
    }

    const fn mul(&self, rhs: &Fe) -> Fe {
        let [a0, a1, a2, a3, a4] = self.0;
        let [b0, b1, b2, b3, b4] = rhs.0;
        let (b1_19, b2_19, b3_19, b4_19) = (b1 * 19, b2 * 19, b3 * 19, b4 * 19);
        carry_wide([
            wide(a0) * wide(b0)
                + wide(a4) * wide(b1_19)
                + wide(a3) * wide(b2_19)
                + wide(a2) * wide(b3_19)
                + wide(a1) * wide(b4_19),
            wide(a1) * wide(b0)
                + wide(a0) * wide(b1)
                + wide(a4) * wide(b2_19)
                + wide(a3) * wide(b3_19)
                + wide(a2) * wide(b4_19),
            wide(a2) * wide(b0)
                + wide(a1) * wide(b1)
                + wide(a0) * wide(b2)
                + wide(a4) * wide(b3_19)
                + wide(a3) * wide(b4_19),
            wide(a3) * wide(b0)
                + wide(a2) * wide(b1)
                + wide(a1) * wide(b2)
                + wide(a0) * wide(b3)
                + wide(a4) * wide(b4_19),
            wide(a4) * wide(b0)
                + wide(a3) * wide(b1)
                + wide(a2) * wide(b2)
                + wide(a1) * wide(b3)
                + wide(a0) * wide(b4),
        ])
    }

    const fn square(&self) -> Fe {
        let [a0, a1, a2, a3, a4] = self.0;
        let (a3_19, a4_19) = (a3 * 19, a4 * 19);
        let (d0, d1, d2) = (a0 * 2, a1 * 2, a2 * 2);
        carry_wide([
            wide(a0) * wide(a0) + wide(d1) * wide(a4_19) + wide(d2) * wide(a3_19),
            wide(a3) * wide(a3_19) + wide(d0) * wide(a1) + wide(d2) * wide(a4_19),
            wide(a1) * wide(a1) + wide(d0) * wide(a2) + wide(a4 * 2) * wide(a3_19),
            wide(a4) * wide(a4_19) + wide(d0) * wide(a3) + wide(d1) * wide(a2),
            wide(a2) * wide(a2) + wide(d0) * wide(a4) + wide(d1) * wide(a3),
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

    /// Fermat inverse `self^(p - 2) mod p`.
    const fn invert(&self) -> Fe {
        let t0 = self.square();
        let t1 = t0.pow2k(2).mul(self);
        let t0 = t0.mul(&t1); // self^11
        let t2 = t0.square().mul(&t1);
        let t3 = t2.pow2k(5).mul(&t2);
        let t4 = t3.pow2k(10).mul(&t3);
        let t5 = t4.pow2k(20).mul(&t4);
        let t6 = t5.pow2k(10).mul(&t3);
        let t7 = t6.pow2k(50).mul(&t6);
        let t8 = t7.pow2k(100).mul(&t7);
        let t9 = t8.pow2k(50).mul(&t6); // self^(2^250 - 1)
        t9.pow2k(5).mul(&t0)
    }

    /// Constant-time select: returns `if_one` when `mask == u64::MAX`, else `if_zero` (`mask == 0`).
    #[inline]
    const fn ct_select(mask: u64, if_zero: &Fe, if_one: &Fe) -> Fe {
        let [a0, a1, a2, a3, a4] = if_zero.0;
        let [b0, b1, b2, b3, b4] = if_one.0;
        Fe([
            (a0 & !mask) | (b0 & mask),
            (a1 & !mask) | (b1 & mask),
            (a2 & !mask) | (b2 & mask),
            (a3 & !mask) | (b3 & mask),
            (a4 & !mask) | (b4 & mask),
        ])
    }
}

/// Curve constant `d = -121665 / 121666 mod p` (RFC 8032 section 5.1).
const D: Fe = Fe::from_bytes(&[
    0xa3, 0x78, 0x59, 0x13, 0xca, 0x4d, 0xeb, 0x75, 0xab, 0xd8, 0x41, 0x41, 0x4d, 0x0a, 0x70,
    0x00, 0x98, 0xe8, 0x79, 0x77, 0x79, 0x40, 0xc7, 0x8c, 0x73, 0xfe, 0x6f, 0x2b, 0xee, 0x6c,
    0x03, 0x52,
]);
const D2: Fe = D.add(&D);

/// RFC 8032 Ed25519 basepoint B = (x, y).
const BX: Fe = Fe::from_bytes(&[
    26, 213, 37, 143, 96, 45, 86, 201, 178, 167, 37, 149, 96, 199, 44, 105, 92, 220, 214, 253, 49,
    226, 164, 192, 254, 83, 110, 205, 211, 54, 105, 33,
]);
const BY: Fe = Fe::from_bytes(&[
    88, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102,
    102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102,
]);

/// Extended twisted Edwards point `(X : Y : Z : T)` with `x = X/Z, y = Y/Z, xy = T/Z`.
#[derive(Clone, Copy)]
struct ExtPoint {
    x: Fe,
    y: Fe,
    z: Fe,
    t: Fe,
}

impl ExtPoint {
    const IDENTITY: ExtPoint = ExtPoint { x: Fe::ZERO, y: Fe::ONE, z: Fe::ONE, t: Fe::ZERO };

    fn basepoint() -> ExtPoint {
        ExtPoint { x: BX, y: BY, z: Fe::ONE, t: BX.mul(&BY) }
    }

    /// Complete unified extended point addition (Hisil-Wong-Carter-Dawson 2008, `a = -1`).
    fn add(&self, other: &ExtPoint) -> ExtPoint {
        let a = self.y.sub(&self.x).mul(&other.y.sub(&other.x));
        let b = self.y.add(&self.x).mul(&other.y.add(&other.x));
        let c = self.t.mul(&other.t).mul(&D2);
        let d = self.z.mul(&other.z);
        let d = d.add(&d);
        let e = b.sub(&a);
        let f = d.sub(&c);
        let g = d.add(&c);
        let h = b.add(&a);
        ExtPoint { x: e.mul(&f), y: g.mul(&h), z: f.mul(&g), t: e.mul(&h) }
    }

    #[inline]
    fn ct_select(mask: u64, if_zero: &ExtPoint, if_one: &ExtPoint) -> ExtPoint {
        ExtPoint {
            x: Fe::ct_select(mask, &if_zero.x, &if_one.x),
            y: Fe::ct_select(mask, &if_zero.y, &if_one.y),
            z: Fe::ct_select(mask, &if_zero.z, &if_one.z),
            t: Fe::ct_select(mask, &if_zero.t, &if_one.t),
        }
    }

    /// Constant-time scalar multiplication `[scalar]B` (MSB-to-LSB double-and-add with ct_select).
    fn scalar_mul_base(scalar: &[u8; 32]) -> ExtPoint {
        let base = ExtPoint::basepoint();
        let mut acc = ExtPoint::IDENTITY;
        for &byte in scalar.iter().rev() {
            for bit in (0..8).rev() {
                acc = acc.add(&acc);
                let added = acc.add(&base);
                let b = u64::from((byte >> bit) & 1);
                let mask = 0u64.wrapping_sub(b);
                acc = ExtPoint::ct_select(mask, &acc, &added);
            }
        }
        acc
    }

    /// Canonical 32-byte RFC 8032 point encoding (`y` LE with `x & 1` in bit 255).
    fn encode(&self) -> [u8; 32] {
        let z_inv = self.z.invert();
        let x = self.x.mul(&z_inv).to_bytes();
        let mut y = self.y.mul(&z_inv).to_bytes();
        let [first, ..] = x;
        let [.., last] = &mut y;
        *last |= (first & 1) << 7;
        y
    }
}

// ---------------------------------------------------------------------------
// Scalar arithmetic mod L = 2^252 + 27742317777372353535851937790883648493
// ---------------------------------------------------------------------------

const SCALAR_L: [u64; 4] =
    [0x5812_631a_5cf5_d3ed, 0x14de_f9de_a2f7_9cd6, 0, 0x1000_0000_0000_0000];

/// Constant-time subtraction `a - b` returning `(diff, borrow)`.
#[inline]
fn sub_4(a: &[u64; 4], b: &[u64; 4]) -> ([u64; 4], bool) {
    let mut out = [0u64; 4];
    let mut borrow = false;
    for ((slot, &x), &y) in out.iter_mut().zip(a).zip(b) {
        let (d1, b1) = x.overflowing_sub(y);
        let (d2, b2) = d1.overflowing_sub(u64::from(borrow));
        *slot = d2;
        borrow = b1 | b2;
    }
    (out, borrow)
}

/// Constant-time reduction of any 512-bit little-endian integer modulo `L`.
fn reduce_512_mod_l(bytes: &[u8; 64]) -> [u64; 4] {
    let mut rem = [0u64; 4];
    for &byte in bytes.iter().rev() {
        for bit in (0..8).rev() {
            let mut incoming = u64::from((byte >> bit) & 1);
            for limb in &mut rem {
                let high = *limb >> 63;
                *limb = (*limb << 1) | incoming;
                incoming = high;
            }
            let (subbed, borrow) = sub_4(&rem, &SCALAR_L);
            let mask = 0u64.wrapping_sub(u64::from(!borrow));
            for (limb, &diff) in rem.iter_mut().zip(&subbed) {
                *limb = (*limb & !mask) | (diff & mask);
            }
        }
    }
    rem
}

#[inline]
fn scalar_from_32(bytes: &[u8; 32]) -> [u64; 4] {
    [
        u64_le(bytes, 0),
        u64_le(bytes, 8),
        u64_le(bytes, 16),
        u64_le(bytes, 24),
    ]
}

#[inline]
fn scalar_to_32(limbs: &[u64; 4]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (chunk, limb) in out.chunks_exact_mut(8).zip(limbs) {
        chunk.copy_from_slice(&limb.to_le_bytes());
    }
    out
}

/// Computes `(r + k * a) mod L` using exact 512-bit schoolbook multiplication + `reduce_512_mod_l`.
fn mul_add_mod_l(r: &[u64; 4], k: &[u64; 4], a: &[u64; 4]) -> [u8; 32] {
    let mut wide_sum = [0u64; 8];
    for (i, &factor) in k.iter().enumerate() {
        let mut carry = 0u128;
        // The zero fifth limb deposits the final carry into the next fresh word.
        let row = a.iter().copied().chain(core::iter::once(0));
        for (slot, limb) in wide_sum.iter_mut().skip(i).zip(row) {
            let acc = wide(*slot) + wide(factor) * wide(limb) + carry;
            *slot = low_word(acc);
            carry = acc >> 64;
        }
    }
    let mut carry = 0u128;
    let addend = r.iter().copied().chain(core::iter::repeat(0));
    for (slot, limb) in wide_sum.iter_mut().zip(addend) {
        let acc = wide(*slot) + wide(limb) + carry;
        *slot = low_word(acc);
        carry = acc >> 64;
    }
    let mut bytes64 = [0u8; 64];
    for (chunk, limb) in bytes64.chunks_exact_mut(8).zip(&wide_sum) {
        chunk.copy_from_slice(&limb.to_le_bytes());
    }
    scalar_to_32(&reduce_512_mod_l(&bytes64))
}

// ---------------------------------------------------------------------------
// Public Ed25519 signing key + OpenSSH key / SSHSIG v1 / Git gpgsig codecs
// ---------------------------------------------------------------------------

/// Reasons why an OpenSSH key file cannot be used for non-interactive Ed25519 commit signing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SshKeyError {
    Allocation(blaze_own::AllocFailure),
    Encoding(OutputTooSmall),
    /// PEM envelope or `openssh-key-v1` header is malformed.
    Malformed,
    /// Private key is encrypted with a passphrase (`cipher != "none"` or `kdf != "none"`).
    /// Callers MUST NOT block waiting for an interactive passphrase prompt.
    EncryptedPassphraseRequired,
    /// Key is a hardware/FIDO/Touch-ID key (`sk-ssh-ed25519@openssh.com` / `sk-ecdsa-...`).
    /// Callers MUST NOT block waiting for a physical tap/Touch ID prompt.
    HardwareKeyRequiresTouch,
    /// Key algorithm is not `ssh-ed25519` (e.g. RSA or ECDSA).
    UnsupportedAlgorithm,
    /// Internal public/private key check failed (mismatched checkints or pubkey).
    CheckFailed,
}

/// An unencrypted Ed25519 signing key capable of non-interactive RFC 8032 / OpenSSH `SSHSIG`
/// commit signing.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Ed25519SigningKey {
    seed: [u8; 32],
    public_key: [u8; 32],
    clamped_scalar: [u8; 32],
    nonce_prefix: [u8; 32],
}

impl core::fmt::Debug for Ed25519SigningKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let [a, b, c, d, ..] = self.public_key;
        write!(f, "Ed25519SigningKey(pub={a:02x}{b:02x}{c:02x}{d:02x}..)")
    }
}

impl Ed25519SigningKey {
    /// Derives a complete Ed25519 signing keypair from a 32-byte secret seed (RFC 8032 §5.1.5).
    pub fn from_seed(seed: [u8; 32]) -> Ed25519SigningKey {
        let mut h = Sha512::new();
        h.update(&seed);
        let digest = h.finalize();
        let mut clamped = [0u8; 32];
        let mut nonce_prefix = [0u8; 32];
        for (slot, &byte) in clamped.iter_mut().chain(&mut nonce_prefix).zip(&digest) {
            *slot = byte;
        }
        let [first, .., last] = &mut clamped;
        *first &= 248;
        *last = (*last & 127) | 64;
        let public_key = ExtPoint::scalar_mul_base(&clamped).encode();
        Ed25519SigningKey { seed, public_key, clamped_scalar: clamped, nonce_prefix }
    }

    #[inline]
    pub const fn seed(&self) -> &[u8; 32] {
        &self.seed
    }

    #[inline]
    pub const fn public_key(&self) -> &[u8; 32] {
        &self.public_key
    }

    /// Produces a deterministic RFC 8032 Ed25519 64-byte signature over `message`.
    pub fn sign(&self, message: &[u8]) -> [u8; 64] {
        let mut h1 = Sha512::new();
        h1.update(&self.nonce_prefix);
        h1.update(message);
        let r_limbs = reduce_512_mod_l(&h1.finalize());
        let r_bytes_scalar = scalar_to_32(&r_limbs);
        let r_point = ExtPoint::scalar_mul_base(&r_bytes_scalar).encode();

        let mut h2 = Sha512::new();
        h2.update(&r_point);
        h2.update(&self.public_key);
        h2.update(message);
        let k_limbs = reduce_512_mod_l(&h2.finalize());
        let a_limbs = scalar_from_32(&self.clamped_scalar);
        let s_bytes = mul_add_mod_l(&r_limbs, &k_limbs, &a_limbs);

        let mut sig = [0u8; 64];
        for (slot, &byte) in sig.iter_mut().zip(r_point.iter().chain(&s_bytes)) {
            *slot = byte;
        }
        sig
    }

    /// Encodes the OpenSSH public key line (`ssh-ed25519 AAAA... <comment>\n`), ready for
    /// `gh ssh-key add --type signing` and GitHub Settings -> SSH and GPG keys (Signing Key).
    pub fn encode_openssh_public_key<'a>(&self, comment: &str) -> Result<Text<'a>, SshKeyError> using alloc: Alloc<'a> {
        if comment.len() > MAX_COMMENT || comment.contains(['\r', '\n', '\0']) {
            return Err(SshKeyError::Malformed);
        }
        let blob = ed25519_blob(&self.public_key)?;
        let b64 = encode_base64(blob.as_slice())?;
        let mut out = guard(String::new(), alloc);
        out.0.try_reserve(14 + b64.len() + comment.len()).map_err(SshKeyError::Allocation)?;
        out.0.push_str("ssh-ed25519 ");
        for &byte in b64.as_slice() {
            out.0.push(char::from(byte));
        }

        if !comment.is_empty() {
            out.0.push(' ');
            out.0.push_str(comment);
        }
        out.0.push('\n');
        Ok(Text::from_guard(out))
    }

    /// Encodes this unencrypted Ed25519 key in standard OpenSSH `openssh-key-v1` PEM format
    /// (`-----BEGIN OPENSSH PRIVATE KEY-----`), usable by both `bgit` and standard `ssh-keygen`.
    pub fn encode_openssh_private_key<'a>(
        &self,
        comment: &str,
        checkint: u32,
    ) -> Result<Text<'a>, SshKeyError> using alloc: Alloc<'a> {
        if comment.len() > MAX_COMMENT || comment.contains(['\r', '\n', '\0']) {
            return Err(SshKeyError::Malformed);
        }
        let pub_blob = ed25519_blob(&self.public_key)?;

        let mut priv_sec = Scratch::new();
        priv_sec.try_reserve(160 + comment.len()).map_err(SshKeyError::Allocation)?;
        priv_sec.extend_from_slice(&checkint.to_be_bytes());
        priv_sec.extend_from_slice(&checkint.to_be_bytes());
        priv_sec.extend_from_slice(&pub_blob);
        let mut raw = Scratch::new();
        raw.try_reserve(256 + comment.len()).map_err(SshKeyError::Allocation)?;
        raw.extend_from_slice(b"openssh-key-v1\0");
        push_ssh_str(&mut raw, b"none");
        push_ssh_str(&mut raw, b"none");
        push_ssh_str(&mut raw, b"");
        raw.extend_from_slice(&1u32.to_be_bytes());
        push_ssh_str(&mut raw, &pub_blob);
        const BEGIN: &str = "-----BEGIN OPENSSH PRIVATE KEY-----\n";
        const END: &str = "-----END OPENSSH PRIVATE KEY-----\n";
        let mut sk64 = [0u8; 64];
        for (slot, &byte) in sk64.iter_mut().zip(self.seed.iter().chain(&self.public_key)) {
            *slot = byte;
        }
        push_ssh_str(&mut priv_sec, &sk64);
        push_ssh_str(&mut priv_sec, comment.as_bytes());
        let mut pad = 1u8;
        while priv_sec.len() % 8 != 0 {
            priv_sec.push(pad);
            pad = pad.wrapping_add(1);
        }

        push_ssh_str(&mut raw, &priv_sec);

        let b64 = encode_base64(raw.as_slice())?;
        let mut out = guard(String::new(), alloc);
        out.0.try_reserve(BEGIN.len() + b64.len() + b64.chunks(70).len() + END.len())
            .map_err(SshKeyError::Allocation)?;
        out.0.push_str(BEGIN);
        append_wrapped_70(b64.as_slice(), &mut out.0);

        out.0.push_str(END);
        Ok(Text::from_guard(out))
    }

    /// Parses an OpenSSH `openssh-key-v1` private key PEM file.
    ///
    /// Explicitly returns [`SshKeyError::EncryptedPassphraseRequired`] or
    /// [`SshKeyError::HardwareKeyRequiresTouch`] so callers never hang on interactive prompts!
    pub fn parse_openssh_private_key<'a>(
        pem: &[u8],
        alloc: Alloc<'a>,
    ) -> Result<Ed25519SigningKey, SshKeyError> {
        if pem.len() > MAX_KEY_PEM {
            return Err(SshKeyError::Malformed);
        }
        let raw = with alloc = alloc {
            decode_pem_block(
                pem,
                b"-----BEGIN OPENSSH PRIVATE KEY-----",
                b"-----END OPENSSH PRIVATE KEY-----",
            )?
        };
        let rest = raw.as_slice().strip_prefix(b"openssh-key-v1\0").ok_or(SshKeyError::Malformed)?;
        let (cipher, rest) = read_ssh_str(rest)?;
        let (kdf, rest) = read_ssh_str(rest)?;
        let (kdfopts, rest) = read_ssh_str(rest)?;
        let rest = rest.strip_prefix(&1u32.to_be_bytes()).ok_or(SshKeyError::Malformed)?;
        let (pub_blob, rest) = read_ssh_str(rest)?;
        let (pub_alg, pub_rest) = read_ssh_str(pub_blob)?;
        if pub_alg.starts_with(b"sk-") {
            return Err(SshKeyError::HardwareKeyRequiresTouch);
        }
        if cipher != b"none" || kdf != b"none" {
            return Err(SshKeyError::EncryptedPassphraseRequired);
        }
        if pub_alg != b"ssh-ed25519" {
            return Err(SshKeyError::UnsupportedAlgorithm);
        }
        let outer_pk = final_ssh_str(pub_rest)?;
        let priv_sec = final_ssh_str(rest)?;
        if !kdfopts.is_empty() || outer_pk.len() != 32 || priv_sec.len() % 8 != 0 {
            return Err(SshKeyError::Malformed);
        }
        let [a, b, c, d, e, f, g, h, private @ ..] = priv_sec else {
            return Err(SshKeyError::Malformed);
        };
        if [a, b, c, d] != [e, f, g, h] {
            return Err(SshKeyError::CheckFailed);
        }
        let (priv_alg, p_rest) = read_ssh_str(private)?;
        if priv_alg.starts_with(b"sk-") {
            return Err(SshKeyError::HardwareKeyRequiresTouch);
        }
        if priv_alg != b"ssh-ed25519" {
            return Err(SshKeyError::UnsupportedAlgorithm);
        }
        let (pk_bytes, p_rest) = read_ssh_str(p_rest)?;
        let (sk_bytes, p_rest) = read_ssh_str(p_rest)?;
        let (comment, padding) = read_ssh_str(p_rest)?;
        if pk_bytes.len() != 32 || sk_bytes.len() != 64
            || comment.len() > MAX_COMMENT || padding.len() >= 8
            || padding.iter().enumerate().any(|(i, &b)| usize::from(b) != i + 1)
        {
            return Err(SshKeyError::Malformed);
        }
        let seed = crate::read_array(sk_bytes).ok_or(SshKeyError::Malformed)?;
        let key = Ed25519SigningKey::from_seed(seed);
        if key.public_key != pk_bytes || sk_bytes.get(32..) != Some(pk_bytes) || outer_pk != pk_bytes {
            return Err(SshKeyError::CheckFailed);
        }
        Ok(key)
    }
}

fn ed25519_blob<'a, const N: usize>(bytes: &[u8; N]) -> Result<Scratch<'a, u8>, SshKeyError> using alloc: Alloc<'a> {
    let mut blob = Scratch::new();
    blob.try_reserve(19 + bytes.len()).map_err(SshKeyError::Allocation)?;
    push_ssh_str(&mut blob, b"ssh-ed25519");
    push_ssh_str(&mut blob, bytes);
    Ok(blob)
}

#[inline]
fn push_ssh_str(out: &mut Vec<u8>, s: &[u8]) using alloc: Alloc<'_> {
    // All fields are fixed-size except the bounded comment and its enclosing record.
    let [lo, b1, b2, hi, ..] = s.len().to_le_bytes();
    out.extend_from_slice(&[hi, b2, b1, lo]);
    out.extend_from_slice(s);
}

#[inline]
fn read_ssh_str(buf: &[u8]) -> Result<(&[u8], &[u8]), SshKeyError> {
    let [a, b, c, d, rest @ ..] = buf else {
        return Err(SshKeyError::Malformed);
    };
    let len = crate::index32(u32::from_be_bytes([*a, *b, *c, *d]));
    let field = rest.get(..len).ok_or(SshKeyError::Malformed)?;
    let tail = rest.get(len..).ok_or(SshKeyError::Malformed)?;
    Ok((field, tail))
}

fn final_ssh_str(buf: &[u8]) -> Result<&[u8], SshKeyError> {
    let (field, rest) = read_ssh_str(buf)?;
    if !rest.is_empty() {
        return Err(SshKeyError::Malformed);
    }
    Ok(field)
}

pub(crate) fn encode_base64<'a>(input: &[u8]) -> Result<Scratch<'a, u8>, SshKeyError>
using alloc: Alloc<'a> {
    let len = STANDARD.encoded_len(input.len())
        .ok_or(SshKeyError::Encoding(OutputTooSmall { need: usize::MAX, have: 0 }))?;
    let mut out = Scratch::new();
    out.try_resize(len, 0).map_err(SshKeyError::Allocation)?;
    let written = STANDARD.encode_into(input, out.as_mut_slice()).map_err(SshKeyError::Encoding)?;
    out.truncate(written);
    Ok(out)
}

fn append_wrapped_70(bytes: &[u8], out: &mut String) using alloc: Alloc<'_> {
    for chunk in bytes.chunks(70) {
        for &byte in chunk {
            out.push(char::from(byte));
        }
        out.push('\n');
    }
}

fn decode_pem_block<'a>(
    pem: &[u8],
    begin_marker: &[u8],
    end_marker: &[u8],
) -> Result<Scratch<'a, u8>, SshKeyError> using alloc: Alloc<'a> {
    let mut trimmed = pem;
    while let [first, rest @ ..] = trimmed {
        if !first.is_ascii_whitespace() {
            break;
        }
        trimmed = rest;
    }
    while let [rest @ .., last] = trimmed {
        if !last.is_ascii_whitespace() {
            break;
        }
        trimmed = rest;
    }
    let inner = trimmed
        .strip_prefix(begin_marker)
        .and_then(|body| body.strip_suffix(end_marker))
        .ok_or(SshKeyError::Malformed)?;
    if !(inner.starts_with(b"\n") || inner.starts_with(b"\r\n")) || !inner.ends_with(b"\n") {
        return Err(SshKeyError::Malformed);
    }
    let mut clean = Scratch::new();
    clean.try_reserve(inner.len()).map_err(SshKeyError::Allocation)?;
    for &b in inner {
        if !matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
            clean.push(b);
        }
    }
    let mut decoded = Scratch::new();
    decoded.try_resize(STANDARD.decoded_len_most(clean.len()), 0).map_err(SshKeyError::Allocation)?;
    let len = STANDARD.decode_into(clean.as_slice(), decoded.as_mut_slice())
        .map_err(|error| match error {
            DecodeError::NotASymbol { .. } | DecodeError::Length { .. }
            | DecodeError::Padding { .. } | DecodeError::TrailingBits { .. } => SshKeyError::Malformed,
            // A short buffer violates decoded_len_most, independent of the input format.
            DecodeError::OutputTooSmall(error) => SshKeyError::Encoding(error),
        })?;
    decoded.truncate(len);
    Ok(decoded)
}

/// Builds the exact OpenSSH `PROTOCOL.sshsig` v1 pre-image bytes signed by Ed25519 for
/// `namespace = "git"` and `hash = "sha512"`.
fn build_sshsig_preimage<'a>(prefix: &[u8], suffix: &[u8]) -> Result<Scratch<'a, u8>, SshKeyError> using alloc: Alloc<'a> {
    let mut hash = Sha512::new();
    hash.update(prefix);
    hash.update(suffix);
    let digest = hash.finalize();

    let mut msg = Scratch::new();
    msg.try_reserve(128).map_err(SshKeyError::Allocation)?;
    msg.extend_from_slice(b"SSHSIG");
    push_ssh_str(&mut msg, b"git");
    push_ssh_str(&mut msg, b"");
    push_ssh_str(&mut msg, b"sha512");
    push_ssh_str(&mut msg, &digest);
    Ok(msg)
}

/// Produces an armored OpenSSH `SSHSIG` v1 signature (`-----BEGIN SSH SIGNATURE-----` ...
/// `-----END SSH SIGNATURE-----`) for `payload` under namespace `"git"` (`sha512`).
///
/// Bit-for-bit compatible with `ssh-keygen -Y sign -n git` and GitHub's native SSH commit
/// signature verification.
pub fn sign_sshsig_git<'a>(
    key: &Ed25519SigningKey,
    payload: &[u8],
) -> Result<Text<'a>, SshKeyError> using alloc: Alloc<'a> {
    let preimage = build_sshsig_preimage(payload, b"")?;
    let sig64 = key.sign(&preimage);

    let pub_blob = ed25519_blob(&key.public_key)?;

    let sig_blob = ed25519_blob(&sig64)?;

    let mut wire = Scratch::new();
    wire.try_reserve(192).map_err(SshKeyError::Allocation)?;
    wire.extend_from_slice(b"SSHSIG");
    wire.extend_from_slice(&1u32.to_be_bytes());
    push_ssh_str(&mut wire, &pub_blob);
    push_ssh_str(&mut wire, b"git");
    push_ssh_str(&mut wire, b"");
    push_ssh_str(&mut wire, b"sha512");
    push_ssh_str(&mut wire, &sig_blob);

    let b64 = encode_base64(wire.as_slice())?;
    let mut out = guard(String::new(), alloc);
    out.0.try_reserve(64 + b64.len() + b64.chunks(70).len()).map_err(SshKeyError::Allocation)?;
    out.0.push_str("-----BEGIN SSH SIGNATURE-----\n");
    append_wrapped_70(b64.as_slice(), &mut out.0);

    out.0.push_str("-----END SSH SIGNATURE-----");
    Ok(Text::from_guard(out))
}

/// Verifies an armored OpenSSH `SSHSIG` v1 signature over `payload` (`namespace = "git"`) using
/// `blaze_ed25519::verify` and returns the verified 32-byte Ed25519 public key!
pub fn verify_sshsig_git<'a>(
    armored_sig: &[u8],
    payload: &[u8],
    alloc: Alloc<'a>,
) -> Result<[u8; 32], SshKeyError> {
    verify_sshsig_parts(armored_sig, payload, b"", alloc)
}

// The supported 173-byte SSHSIG encodes to 232 symbols. Even one symbol per
// CRLF-terminated line plus both markers fits in 1 KiB.
const MAX_SSHSIG_ARMOR: usize = 1024;

fn verify_sshsig_parts(
    armored_sig: &[u8],
    prefix: &[u8],
    suffix: &[u8],
    alloc: Alloc<'_>,
) -> Result<[u8; 32], SshKeyError> {
    if armored_sig.len() > MAX_SSHSIG_ARMOR {
        return Err(SshKeyError::Malformed);
    }
    let wire = with alloc = alloc {
        decode_pem_block(
            armored_sig,
            b"-----BEGIN SSH SIGNATURE-----",
            b"-----END SSH SIGNATURE-----",
        )?
    };
    let rest = wire.as_slice().strip_prefix(b"SSHSIG").ok_or(SshKeyError::Malformed)?;
    let rest = rest.strip_prefix(&1u32.to_be_bytes()).ok_or(SshKeyError::Malformed)?;
    let (pub_blob, rest) = read_ssh_str(rest)?;
    let (namespace, rest) = read_ssh_str(rest)?;
    let (reserved, rest) = read_ssh_str(rest)?;
    let (hash_alg, rest) = read_ssh_str(rest)?;
    let sig_blob = final_ssh_str(rest)?;

    // The preimage builder signs the empty reserved field only.
    if !reserved.is_empty() {
        return Err(SshKeyError::Malformed);
    }
    if namespace != b"git" || hash_alg != b"sha512" {
        return Err(SshKeyError::UnsupportedAlgorithm);
    }
    let (pub_alg, pub_rest) = read_ssh_str(pub_blob)?;
    let pk_bytes = final_ssh_str(pub_rest)?;
    if pub_alg != b"ssh-ed25519" || pk_bytes.len() != 32 {
        return Err(SshKeyError::UnsupportedAlgorithm);
    }
    let pk32 = crate::read_array(pk_bytes).ok_or(SshKeyError::UnsupportedAlgorithm)?;
    let (sig_alg, sig_rest) = read_ssh_str(sig_blob)?;
    let sig_bytes = final_ssh_str(sig_rest)?;
    if sig_alg != b"ssh-ed25519" || sig_bytes.len() != 64 {
        return Err(SshKeyError::UnsupportedAlgorithm);
    }
    let sig64 = crate::read_array(sig_bytes).ok_or(SshKeyError::UnsupportedAlgorithm)?;
    let preimage = with alloc = alloc { build_sshsig_preimage(prefix, suffix) }?;
    blaze_ed25519::verify(&pk32, &preimage, &sig64).map_err(|reason| match reason {
        Refused::KeyEncoding(_) | Refused::REncoding(_) | Refused::SNotBelowOrder => SshKeyError::Malformed,
        Refused::KeySmallOrder | Refused::KeyMixedOrder | Refused::RSmallOrder
        | Refused::Mismatch => SshKeyError::CheckFailed,
    })?;
    Ok(pk32)
}

/// Signs an unsigned raw Git commit body by embedding a GitHub-verifiable `gpgsig` OpenSSH
/// signature header immediately before the blank header/message separator line.
pub fn sign_git_commit_ssh(
    unsigned_commit: &[u8],
    key: &Ed25519SigningKey,
    out: &mut Vec<u8>,
) -> Result<(), SshKeyError> using alloc: Alloc<'_> {
    // Locate the blank line (`\n\n`) separating commit headers from commit message.
    let split_pos = find_header_end(unsigned_commit).ok_or(SshKeyError::Malformed)?;
    let headers = unsigned_commit.get(..split_pos).ok_or(SshKeyError::Malformed)?;
    let body = unsigned_commit.get(split_pos..).ok_or(SshKeyError::Malformed)?;
    if headers.split(|&b| b == b'\n').any(|line| line.starts_with(b"gpgsig ")) {
        return Err(SshKeyError::Malformed);
    }
    let armored = sign_sshsig_git(key, unsigned_commit)?;

    let capacity = unsigned_commit.len() + armored.len() + 32;
    if capacity > crate::slab::MAX_OBJECT_BYTES {
        return Err(SshKeyError::Malformed);
    }
    out.clear();
    out.try_reserve(capacity).map_err(SshKeyError::Allocation)?;
    out.extend_from_slice(headers);
    out.extend_from_slice(b"gpgsig ");
    for (idx, line) in armored.as_str().split('\n').enumerate() {
        if idx > 0 {
            out.push(b'\n');
            out.push(b' ');
        }
        out.extend_from_slice(line.as_bytes());
    }
    out.push(b'\n');
    out.extend_from_slice(body);
    Ok(())
}

/// Extracts and verifies the `gpgsig` SSH signature of a signed raw Git commit body, returning
/// the signer's verified 32-byte Ed25519 public key.
pub fn verify_git_commit_ssh<'a>(
    signed_commit: &[u8],
    alloc: Alloc<'a>,
) -> Result<[u8; 32], SshKeyError> {
    with alloc = alloc {
        verify_git_commit(signed_commit)
    }
}

fn verify_git_commit(signed_commit: &[u8]) -> Result<[u8; 32], SshKeyError> using alloc: Alloc<'_> {
    // Hash the two original byte ranges on either side of the folded header.
    // This keeps scratch space independent of the commit message length.
    let mut signature: Option<(usize, usize)> = None;
    let mut armored = Scratch::new();

    let mut pos = 0usize;
    while pos < signed_commit.len() {
        let rest = signed_commit.get(pos..).ok_or(SshKeyError::Malformed)?;
        let nl = memchr(b'\n', rest).map_or(signed_commit.len(), |i| pos + i);
        let line = signed_commit.get(pos..nl).ok_or(SshKeyError::Malformed)?;
        let next = if nl < signed_commit.len() { nl + 1 } else { nl };
        if line.is_empty() {
            let (start, end) = signature.ok_or(SshKeyError::Malformed)?;
            let prefix = signed_commit.get(..start).ok_or(SshKeyError::Malformed)?;
            let suffix = signed_commit.get(end..).ok_or(SshKeyError::Malformed)?;
            return verify_sshsig_parts(&armored, prefix, suffix, alloc);
        }
        if let Some((_, end)) = &mut signature {
            if *end == pos && line.starts_with(b" ") {
                let cont = line.get(1..).ok_or(SshKeyError::Malformed)?;
                if cont.len() >= MAX_SSHSIG_ARMOR - armored.len() {
                    return Err(SshKeyError::Malformed);
                }
                armored.try_reserve(1 + cont.len()).map_err(SshKeyError::Allocation)?;
                armored.push(b'\n');
                armored.extend_from_slice(cont);
                *end = next;
                pos = next;
                continue;
            }
        }
        if let Some(first) = line.strip_prefix(b"gpgsig ") {
            if signature.is_some() || first.len() > MAX_SSHSIG_ARMOR {
                return Err(SshKeyError::Malformed);
            }
            signature = Some((pos, next));
            armored.try_extend_from_slice(first).map_err(SshKeyError::Allocation)?;
        }
        pos = next;
    }
    Err(SshKeyError::Malformed)
}

/// Finds the byte index of the blank `\n` line separating Git commit headers from the message.
fn find_header_end(commit: &[u8]) -> Option<usize> {
    let mut pos = 0usize;
    while pos < commit.len() {
        let nl = memchr(b'\n', commit.get(pos..)?).map_or(commit.len(), |i| pos + i);
        if nl == pos {
            return Some(pos);
        }
        pos = if nl < commit.len() { nl + 1 } else { break };
    }
    None
}
