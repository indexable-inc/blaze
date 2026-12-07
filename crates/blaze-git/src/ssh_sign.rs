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

use blaze_base64::STANDARD;
use blaze_ed25519::sha512::Sha512;
use blaze_memchr::memchr;
use blaze_own::cap::{String, Vec};
use blaze_own::{AString, Alloc, LinearGuard};

use crate::guarded::{Scratch, guard};

// ---------------------------------------------------------------------------
// Constant-time GF(2^255 - 19) field arithmetic (five 51-bit limbs)
// ---------------------------------------------------------------------------

const MASK51: u64 = (1u64 << 51) - 1;

#[derive(Clone, Copy)]
struct Fe([u64; 5]);

#[inline]
const fn wide(x: u64) -> u128 {
    x as u128
}

#[inline]
const fn load8_le(b: &[u8; 32], at: usize) -> u64 {
    u64::from_le_bytes([
        b[at],
        b[at + 1],
        b[at + 2],
        b[at + 3],
        b[at + 4],
        b[at + 5],
        b[at + 6],
        b[at + 7],
    ])
}

#[inline]
const fn carry_wide(c: [u128; 5]) -> Fe {
    let mask = wide(MASK51);
    let c1 = c[1] + (c[0] >> 51);
    let c2 = c[2] + (c1 >> 51);
    let c3 = c[3] + (c2 >> 51);
    let c4 = c[4] + (c3 >> 51);
    let l0 = (c[0] & mask) + (c4 >> 51) * 19;
    let l1 = (c1 & mask) + (l0 >> 51);
    Fe([
        (l0 & mask) as u64,
        l1 as u64,
        (c2 & mask) as u64,
        (c3 & mask) as u64,
        (c4 & mask) as u64,
    ])
}

impl Fe {
    const ZERO: Fe = Fe([0; 5]);
    const ONE: Fe = Fe([1, 0, 0, 0, 0]);

    const fn from_bytes(bytes: &[u8; 32]) -> Fe {
        Fe([
            load8_le(bytes, 0) & MASK51,
            (load8_le(bytes, 6) >> 3) & MASK51,
            (load8_le(bytes, 12) >> 6) & MASK51,
            (load8_le(bytes, 19) >> 1) & MASK51,
            (load8_le(bytes, 24) >> 12) & MASK51,
        ])
    }

    const fn carried(&self) -> Fe {
        let mut l = self.0;
        l[1] += l[0] >> 51;
        l[0] &= MASK51;
        l[2] += l[1] >> 51;
        l[1] &= MASK51;
        l[3] += l[2] >> 51;
        l[2] &= MASK51;
        l[4] += l[3] >> 51;
        l[3] &= MASK51;
        l[0] += (l[4] >> 51) * 19;
        l[4] &= MASK51;
        l[1] += l[0] >> 51;
        l[0] &= MASK51;
        Fe(l)
    }

    const fn to_bytes(&self) -> [u8; 32] {
        let mut l = self.carried().0;
        let mut q = (l[0] + 19) >> 51;
        q = (l[1] + q) >> 51;
        q = (l[2] + q) >> 51;
        q = (l[3] + q) >> 51;
        q = (l[4] + q) >> 51;
        l[0] += 19 * q;
        l[1] += l[0] >> 51;
        l[0] &= MASK51;
        l[2] += l[1] >> 51;
        l[1] &= MASK51;
        l[3] += l[2] >> 51;
        l[2] &= MASK51;
        l[4] += l[3] >> 51;
        l[3] &= MASK51;
        l[4] &= MASK51;
        let words = [
            l[0] | (l[1] << 51),
            (l[1] >> 13) | (l[2] << 38),
            (l[2] >> 26) | (l[3] << 25),
            (l[3] >> 39) | (l[4] << 12),
        ];
        let mut out = [0u8; 32];
        let mut i = 0;
        while i < 4 {
            let b = words[i].to_le_bytes();
            out[8 * i] = b[0];
            out[8 * i + 1] = b[1];
            out[8 * i + 2] = b[2];
            out[8 * i + 3] = b[3];
            out[8 * i + 4] = b[4];
            out[8 * i + 5] = b[5];
            out[8 * i + 6] = b[6];
            out[8 * i + 7] = b[7];
            i += 1;
        }
        out
    }

    const fn add(&self, rhs: &Fe) -> Fe {
        Fe([
            self.0[0] + rhs.0[0],
            self.0[1] + rhs.0[1],
            self.0[2] + rhs.0[2],
            self.0[3] + rhs.0[3],
            self.0[4] + rhs.0[4],
        ])
        .carried()
    }

    const fn sub(&self, rhs: &Fe) -> Fe {
        // Add 4*p (each limb < 2^52) so subtraction never underflows.
        const P4_0: u64 = 4 * ((1u64 << 51) - 19);
        const P4_REST: u64 = 4 * ((1u64 << 51) - 1);
        let r = rhs.carried().0;
        Fe([
            (self.0[0] + P4_0) - r[0],
            (self.0[1] + P4_REST) - r[1],
            (self.0[2] + P4_REST) - r[2],
            (self.0[3] + P4_REST) - r[3],
            (self.0[4] + P4_REST) - r[4],
        ])
        .carried()
    }

    const fn mul(&self, rhs: &Fe) -> Fe {
        let a = self.0;
        let b = rhs.0;
        let (b1_19, b2_19, b3_19, b4_19) = (b[1] * 19, b[2] * 19, b[3] * 19, b[4] * 19);
        carry_wide([
            wide(a[0]) * wide(b[0])
                + wide(a[4]) * wide(b1_19)
                + wide(a[3]) * wide(b2_19)
                + wide(a[2]) * wide(b3_19)
                + wide(a[1]) * wide(b4_19),
            wide(a[1]) * wide(b[0])
                + wide(a[0]) * wide(b[1])
                + wide(a[4]) * wide(b2_19)
                + wide(a[3]) * wide(b3_19)
                + wide(a[2]) * wide(b4_19),
            wide(a[2]) * wide(b[0])
                + wide(a[1]) * wide(b[1])
                + wide(a[0]) * wide(b[2])
                + wide(a[4]) * wide(b3_19)
                + wide(a[3]) * wide(b4_19),
            wide(a[3]) * wide(b[0])
                + wide(a[2]) * wide(b[1])
                + wide(a[1]) * wide(b[2])
                + wide(a[0]) * wide(b[3])
                + wide(a[4]) * wide(b4_19),
            wide(a[4]) * wide(b[0])
                + wide(a[3]) * wide(b[1])
                + wide(a[2]) * wide(b[2])
                + wide(a[1]) * wide(b[3])
                + wide(a[0]) * wide(b[4]),
        ])
    }

    const fn square(&self) -> Fe {
        let a = self.0;
        let (a3_19, a4_19) = (a[3] * 19, a[4] * 19);
        let (d0, d1, d2) = (a[0] * 2, a[1] * 2, a[2] * 2);
        carry_wide([
            wide(a[0]) * wide(a[0]) + wide(d1) * wide(a4_19) + wide(d2) * wide(a3_19),
            wide(a[3]) * wide(a3_19) + wide(d0) * wide(a[1]) + wide(d2) * wide(a4_19),
            wide(a[1]) * wide(a[1]) + wide(d0) * wide(a[2]) + wide(a[4] * 2) * wide(a3_19),
            wide(a[4]) * wide(a4_19) + wide(d0) * wide(a[3]) + wide(d1) * wide(a[2]),
            wide(a[2]) * wide(a[2]) + wide(d0) * wide(a[4]) + wide(d1) * wide(a[3]),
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
        Fe([
            (if_zero.0[0] & !mask) | (if_one.0[0] & mask),
            (if_zero.0[1] & !mask) | (if_one.0[1] & mask),
            (if_zero.0[2] & !mask) | (if_one.0[2] & mask),
            (if_zero.0[3] & !mask) | (if_one.0[3] & mask),
            (if_zero.0[4] & !mask) | (if_one.0[4] & mask),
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
        let mut bit = 256usize;
        while bit > 0 {
            bit -= 1;
            acc = acc.add(&acc);
            let added = acc.add(&base);
            let b = u64::from((scalar[bit / 8] >> (bit % 8)) & 1);
            let mask = 0u64.wrapping_sub(b);
            acc = ExtPoint::ct_select(mask, &acc, &added);
        }
        acc
    }

    /// Canonical 32-byte RFC 8032 point encoding (`y` LE with `x & 1` in bit 255).
    fn encode(&self) -> [u8; 32] {
        let z_inv = self.z.invert();
        let x = self.x.mul(&z_inv).to_bytes();
        let mut y = self.y.mul(&z_inv).to_bytes();
        y[31] |= (x[0] & 1) << 7;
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
    let mut i = 0;
    while i < 4 {
        let (d1, b1) = a[i].overflowing_sub(b[i]);
        let (d2, b2) = d1.overflowing_sub(u64::from(borrow));
        out[i] = d2;
        borrow = b1 | b2;
        i += 1;
    }
    (out, borrow)
}

/// Constant-time reduction of any 512-bit little-endian integer modulo `L`.
fn reduce_512_mod_l(bytes: &[u8; 64]) -> [u64; 4] {
    let mut rem = [0u64; 4];
    let mut bit = 512usize;
    while bit > 0 {
        bit -= 1;
        let incoming = u64::from((bytes[bit / 8] >> (bit % 8)) & 1);
        rem = [
            (rem[0] << 1) | incoming,
            (rem[1] << 1) | (rem[0] >> 63),
            (rem[2] << 1) | (rem[1] >> 63),
            (rem[3] << 1) | (rem[2] >> 63),
        ];
        let (subbed, borrow) = sub_4(&rem, &SCALAR_L);
        let mask = 0u64.wrapping_sub(u64::from(!borrow));
        rem = [
            (rem[0] & !mask) | (subbed[0] & mask),
            (rem[1] & !mask) | (subbed[1] & mask),
            (rem[2] & !mask) | (subbed[2] & mask),
            (rem[3] & !mask) | (subbed[3] & mask),
        ];
    }
    rem
}

#[inline]
fn scalar_from_32(bytes: &[u8; 32]) -> [u64; 4] {
    [
        load8_le(bytes, 0),
        load8_le(bytes, 8),
        load8_le(bytes, 16),
        load8_le(bytes, 24),
    ]
}

#[inline]
fn scalar_to_32(limbs: &[u64; 4]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..4 {
        out[8 * i..8 * i + 8].copy_from_slice(&limbs[i].to_le_bytes());
    }
    out
}

/// Computes `(r + k * a) mod L` using exact 512-bit schoolbook multiplication + `reduce_512_mod_l`.
fn mul_add_mod_l(r: &[u64; 4], k: &[u64; 4], a: &[u64; 4]) -> [u8; 32] {
    let mut wide_sum = [0u64; 8];
    for i in 0..4 {
        let mut carry = 0u128;
        for j in 0..4 {
            let acc = wide(wide_sum[i + j]) + wide(k[i]) * wide(a[j]) + carry;
            wide_sum[i + j] = acc as u64;
            carry = acc >> 64;
        }
        wide_sum[i + 4] = (wide(wide_sum[i + 4]) + carry) as u64;
    }
    let mut carry = 0u128;
    for i in 0..4 {
        let acc = wide(wide_sum[i]) + wide(r[i]) + carry;
        wide_sum[i] = acc as u64;
        carry = acc >> 64;
    }
    for slot in &mut wide_sum[4..8] {
        let acc = wide(*slot) + carry;
        *slot = acc as u64;
        carry = acc >> 64;
    }
    let mut bytes64 = [0u8; 64];
    for i in 0..8 {
        bytes64[8 * i..8 * i + 8].copy_from_slice(&wide_sum[i].to_le_bytes());
    }
    scalar_to_32(&reduce_512_mod_l(&bytes64))
}

// ---------------------------------------------------------------------------
// Public Ed25519 signing key + OpenSSH key / SSHSIG v1 / Git gpgsig codecs
// ---------------------------------------------------------------------------

/// Reasons why an OpenSSH key file cannot be used for non-interactive Ed25519 commit signing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SshKeyError {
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
        write!(f, "Ed25519SigningKey(pub={:02x}{:02x}{:02x}{:02x}..)", self.public_key[0], self.public_key[1], self.public_key[2], self.public_key[3])
    }
}

impl Ed25519SigningKey {
    /// Derives a complete Ed25519 signing keypair from a 32-byte secret seed (RFC 8032 §5.1.5).
    pub fn from_seed(seed: [u8; 32]) -> Ed25519SigningKey {
        let mut h = Sha512::new();
        h.update(&seed);
        let digest = h.finalize();
        let mut clamped = [0u8; 32];
        clamped.copy_from_slice(&digest[0..32]);
        clamped[0] &= 248;
        clamped[31] &= 127;
        clamped[31] |= 64;
        let mut nonce_prefix = [0u8; 32];
        nonce_prefix.copy_from_slice(&digest[32..64]);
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
        sig[0..32].copy_from_slice(&r_point);
        sig[32..64].copy_from_slice(&s_bytes);
        sig
    }

    /// Encodes the OpenSSH public key line (`ssh-ed25519 AAAA... <comment>\n`), ready for
    /// `gh ssh-key add --type signing` and GitHub Settings -> SSH and GPG keys (Signing Key).
    pub fn encode_openssh_public_key<'a>(&self, comment: &str, alloc: Alloc<'a>) -> AString<'a> {
        with alloc = alloc {
            let mut blob = Scratch::with_capacity(51);
            push_ssh_str(&mut blob, b"ssh-ed25519");
            push_ssh_str(&mut blob, &self.public_key);
            let b64 = encode_base64(blob.as_slice());
            let mut out = guard(String::new(), alloc);
            out.0.push_str("ssh-ed25519 ");
            out.0.push_str(core::str::from_utf8(b64.as_slice()).expect("base64 ascii"));
            if !comment.is_empty() {
                out.0.push(' ');
                out.0.push_str(comment);
            }
            out.0.push('\n');
            blaze_own::String::from_str_in(out.0.as_str(), alloc)
        }
    }

    /// Encodes this unencrypted Ed25519 key in standard OpenSSH `openssh-key-v1` PEM format
    /// (`-----BEGIN OPENSSH PRIVATE KEY-----`), usable by both `bgit` and standard `ssh-keygen`.
    pub fn encode_openssh_private_key<'a>(
        &self,
        comment: &str,
        checkint: u32,
        alloc: Alloc<'a>,
    ) -> AString<'a> {
        with alloc = alloc {
            let pem = self.openssh_private_key_pem(comment, checkint);
            blaze_own::String::from_str_in(pem.0.as_str(), alloc)
        }
    }

    fn openssh_private_key_pem<'a>(
        &self,
        comment: &str,
        checkint: u32,
    ) -> crate::guarded::Guarded<'a, String> using alloc: Alloc<'a> {
        let mut pub_blob = Scratch::with_capacity(51);
        push_ssh_str(&mut pub_blob, b"ssh-ed25519");
        push_ssh_str(&mut pub_blob, &self.public_key);

        let mut priv_sec = Scratch::with_capacity(160);
        priv_sec.extend_from_slice(&checkint.to_be_bytes());
        priv_sec.extend_from_slice(&checkint.to_be_bytes());
        push_ssh_str(&mut priv_sec, b"ssh-ed25519");
        push_ssh_str(&mut priv_sec, &self.public_key);
        let mut sk64 = [0u8; 64];
        sk64[0..32].copy_from_slice(&self.seed);
        sk64[32..64].copy_from_slice(&self.public_key);
        push_ssh_str(&mut priv_sec, &sk64);
        push_ssh_str(&mut priv_sec, comment.as_bytes());
        let mut pad = 1u8;
        while priv_sec.len() % 8 != 0 {
            priv_sec.push(pad);
            pad = pad.wrapping_add(1);
        }

        let mut raw = Scratch::with_capacity(256);
        raw.extend_from_slice(b"openssh-key-v1\0");
        push_ssh_str(&mut raw, b"none");
        push_ssh_str(&mut raw, b"none");
        push_ssh_str(&mut raw, b"");
        raw.extend_from_slice(&1u32.to_be_bytes());
        push_ssh_str(&mut raw, &pub_blob);
        push_ssh_str(&mut raw, &priv_sec);

        let b64 = encode_base64(raw.as_slice());
        let mut out = guard(String::new(), alloc);
        out.0.push_str("-----BEGIN OPENSSH PRIVATE KEY-----\n");
        append_wrapped_70(b64.as_slice(), &mut out.0);
        out.0.push_str("-----END OPENSSH PRIVATE KEY-----\n");
        out
    }

    /// Parses an OpenSSH `openssh-key-v1` private key PEM file.
    ///
    /// Explicitly returns [`SshKeyError::EncryptedPassphraseRequired`] or
    /// [`SshKeyError::HardwareKeyRequiresTouch`] so callers never hang on interactive prompts!
    pub fn parse_openssh_private_key<'a>(
        pem: &[u8],
        alloc: Alloc<'a>,
    ) -> Result<Ed25519SigningKey, SshKeyError> {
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
        let (_kdfopts, rest) = read_ssh_str(rest)?;
        if rest.len() < 4 {
            return Err(SshKeyError::Malformed);
        }
        let nkeys = u32::from_be_bytes([rest[0], rest[1], rest[2], rest[3]]);
        if nkeys != 1 {
            return Err(SshKeyError::Malformed);
        }
        let (pub_blob, rest) = read_ssh_str(&rest[4..])?;
        let (pub_alg, _) = read_ssh_str(pub_blob)?;
        if pub_alg.starts_with(b"sk-") {
            return Err(SshKeyError::HardwareKeyRequiresTouch);
        }
        if cipher != b"none" || kdf != b"none" {
            return Err(SshKeyError::EncryptedPassphraseRequired);
        }
        if pub_alg != b"ssh-ed25519" {
            return Err(SshKeyError::UnsupportedAlgorithm);
        }
        let (priv_sec, _) = read_ssh_str(rest)?;
        if priv_sec.len() < 8 {
            return Err(SshKeyError::Malformed);
        }
        let c1 = u32::from_be_bytes([priv_sec[0], priv_sec[1], priv_sec[2], priv_sec[3]]);
        let c2 = u32::from_be_bytes([priv_sec[4], priv_sec[5], priv_sec[6], priv_sec[7]]);
        if c1 != c2 {
            return Err(SshKeyError::CheckFailed);
        }
        let (priv_alg, p_rest) = read_ssh_str(&priv_sec[8..])?;
        if priv_alg.starts_with(b"sk-") {
            return Err(SshKeyError::HardwareKeyRequiresTouch);
        }
        if priv_alg != b"ssh-ed25519" {
            return Err(SshKeyError::UnsupportedAlgorithm);
        }
        let (pk_bytes, p_rest) = read_ssh_str(p_rest)?;
        let (sk_bytes, _) = read_ssh_str(p_rest)?;
        if pk_bytes.len() != 32 || sk_bytes.len() != 64 {
            return Err(SshKeyError::Malformed);
        }
        let seed: [u8; 32] = sk_bytes[0..32].try_into().expect("32 bytes");
        let key = Ed25519SigningKey::from_seed(seed);
        if key.public_key != pk_bytes || &sk_bytes[32..64] != pk_bytes {
            return Err(SshKeyError::CheckFailed);
        }
        Ok(key)
    }
}

#[inline]
fn push_ssh_str(out: &mut Vec<u8>, s: &[u8]) using alloc: Alloc<'_> {
    out.extend_from_slice(&(s.len() as u32).to_be_bytes());
    out.extend_from_slice(s);
}

#[inline]
fn read_ssh_str(buf: &[u8]) -> Result<(&[u8], &[u8]), SshKeyError> {
    if buf.len() < 4 {
        return Err(SshKeyError::Malformed);
    }
    let len = u32::from_be_bytes([buf[0], buf[1], buf[2], buf[3]]) as usize;
    let body = buf.get(4..4 + len).ok_or(SshKeyError::Malformed)?;
    Ok((body, &buf[4 + len..]))
}

fn encode_base64<'a>(input: &[u8]) -> Scratch<'a, u8> using alloc: Alloc<'a> {
    let len = STANDARD.encoded_len(input.len()).expect("base64 length overflow");
    let mut out = Scratch::with_capacity(len);
    out.resize(len, 0);
    STANDARD.encode_into(input, out.as_mut_slice()).expect("base64 output sized");
    out
}

fn append_wrapped_70(bytes: &[u8], out: &mut String) using alloc: Alloc<'_> {
    let mut pos = 0usize;
    while pos < bytes.len() {
        let end = (pos + 70).min(bytes.len());
        let line = core::str::from_utf8(&bytes[pos..end]).expect("base64 ascii");
        out.push_str(line);
        out.push('\n');
        pos = end;
    }
}

fn decode_pem_block<'a>(
    pem: &[u8],
    begin_marker: &[u8],
    end_marker: &[u8],
) -> Result<Scratch<'a, u8>, SshKeyError> using alloc: Alloc<'a> {
    let start_idx = find_subslice(pem, begin_marker).ok_or(SshKeyError::Malformed)?;
    let after_begin = &pem[start_idx + begin_marker.len()..];
    let end_idx = find_subslice(after_begin, end_marker).ok_or(SshKeyError::Malformed)?;
    let inner = &after_begin[..end_idx];
    let mut clean = Scratch::with_capacity(inner.len());
    for &b in inner {
        if !matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
            clean.push(b);
        }
    }
    let mut decoded = Scratch::with_capacity(STANDARD.decoded_len_most(clean.len()));
    decoded.resize(STANDARD.decoded_len_most(clean.len()), 0);
    let len = STANDARD.decode_into(clean.as_slice(), decoded.as_mut_slice())
        .map_err(|_| SshKeyError::Malformed)?;
    decoded.truncate(len);
    Ok(decoded)
}

fn find_subslice(haystack: &[u8], needle: &[u8]) -> Option<usize> {
    if needle.is_empty() || needle.len() > haystack.len() {
        return None;
    }
    let mut i = 0usize;
    while i + needle.len() <= haystack.len() {
        if &haystack[i..i + needle.len()] == needle {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Encodes the OpenSSH wire public key blob (`string "ssh-ed25519" || string pk32`) for an
/// Ed25519 public key (51 bytes total: 4 + 11 + 4 + 32).
pub fn openssh_ed25519_public_key_blob(public_key: &[u8; 32]) -> [u8; 51] {
    let mut out = [0u8; 51];
    out[0..4].copy_from_slice(&(11u32).to_be_bytes());
    out[4..15].copy_from_slice(b"ssh-ed25519");
    out[15..19].copy_from_slice(&(32u32).to_be_bytes());
    out[19..51].copy_from_slice(public_key);
    out
}

/// Parses an OpenSSH `ssh-ed25519 <base64> [comment]` public key line into the raw 32-byte
/// Ed25519 public key.
pub fn parse_openssh_public_key<'a>(
    line: &[u8],
    alloc: Alloc<'a>,
) -> Result<[u8; 32], SshKeyError> {
    let text = core::str::from_utf8(line).map_err(|_| SshKeyError::Malformed)?.trim();
    let mut parts = text.split_ascii_whitespace();
    let alg = parts.next().ok_or(SshKeyError::Malformed)?;
    let b64 = parts.next().ok_or(SshKeyError::Malformed)?;
    if alg.starts_with("sk-") {
        return Err(SshKeyError::HardwareKeyRequiresTouch);
    }
    if alg != "ssh-ed25519" {
        return Err(SshKeyError::UnsupportedAlgorithm);
    }
    let raw = with alloc = alloc {
        let mut decoded = Scratch::with_capacity(STANDARD.decoded_len_most(b64.len()));
        decoded.resize(STANDARD.decoded_len_most(b64.len()), 0);
        let len = STANDARD
            .decode_into(b64.as_bytes(), decoded.as_mut_slice())
            .map_err(|_| SshKeyError::Malformed)?;
        decoded.truncate(len);
        decoded
    };
    let (wire_alg, rest) = read_ssh_str(raw.as_slice())?;
    let (pk_bytes, _) = read_ssh_str(rest)?;
    if wire_alg != b"ssh-ed25519" || pk_bytes.len() != 32 {
        return Err(SshKeyError::UnsupportedAlgorithm);
    }
    Ok(pk_bytes.try_into().expect("32 bytes"))
}

/// Builds the exact OpenSSH `PROTOCOL.sshsig` v1 pre-image bytes signed by Ed25519 for
/// `namespace` and `hash = "sha512"`.
fn build_sshsig_preimage<'a>(namespace: &[u8], payload: &[u8]) -> Scratch<'a, u8> using alloc: Alloc<'a> {
    let mut hash = Sha512::new();
    hash.update(payload);
    let digest = hash.finalize();

    let mut msg = Scratch::with_capacity(128 + namespace.len());
    msg.extend_from_slice(b"SSHSIG");
    push_ssh_str(&mut msg, namespace);
    push_ssh_str(&mut msg, b"");
    push_ssh_str(&mut msg, b"sha512");
    push_ssh_str(&mut msg, &digest);
    msg
}

/// Produces an armored OpenSSH `SSHSIG` v1 signature (`-----BEGIN SSH SIGNATURE-----` ...
/// `-----END SSH SIGNATURE-----`) for `payload` under `namespace` (`sha512`).
///
/// Bit-for-bit compatible with `ssh-keygen -Y sign -n <namespace>`.
pub fn sign_sshsig(
    key: &Ed25519SigningKey,
    namespace: &str,
    payload: &[u8],
) -> String using alloc: Alloc<'_> {
    let preimage = build_sshsig_preimage(namespace.as_bytes(), payload);
    let sig64 = key.sign(&preimage);

    let pub_blob = openssh_ed25519_public_key_blob(&key.public_key);

    let mut sig_blob = Scratch::with_capacity(83);
    push_ssh_str(&mut sig_blob, b"ssh-ed25519");
    push_ssh_str(&mut sig_blob, &sig64);

    let mut wire = Scratch::with_capacity(192 + namespace.len());
    wire.extend_from_slice(b"SSHSIG");
    wire.extend_from_slice(&1u32.to_be_bytes());
    push_ssh_str(&mut wire, &pub_blob);
    push_ssh_str(&mut wire, namespace.as_bytes());
    push_ssh_str(&mut wire, b"");
    push_ssh_str(&mut wire, b"sha512");
    push_ssh_str(&mut wire, &sig_blob);

    let b64 = encode_base64(wire.as_slice());
    let mut out = guard(String::new(), alloc);
    out.0.push_str("-----BEGIN SSH SIGNATURE-----\n");
    append_wrapped_70(b64.as_slice(), &mut out.0);
    out.0.push_str("-----END SSH SIGNATURE-----");
    out.dismiss().0
}

/// Explicit-allocator wrapper around [`sign_sshsig`] for callers outside `using` contexts.
pub fn sign_sshsig_in<'a>(
    key: &Ed25519SigningKey,
    namespace: &str,
    payload: &[u8],
    alloc: Alloc<'a>,
) -> AString<'a> {
    with alloc = alloc {
        let sig = guard(sign_sshsig(key, namespace, payload), alloc);
        blaze_own::String::from_str_in(sig.0.as_str(), alloc)
    }
}

/// Produces an armored OpenSSH `SSHSIG` v1 signature (`-----BEGIN SSH SIGNATURE-----` ...
/// `-----END SSH SIGNATURE-----`) for `payload` under namespace `"git"` (`sha512`).
///
/// Bit-for-bit compatible with `ssh-keygen -Y sign -n git` and GitHub's native SSH commit
/// signature verification!
pub fn sign_sshsig_git(
    key: &Ed25519SigningKey,
    payload: &[u8],
) -> String using alloc: Alloc<'_> {
    sign_sshsig(key, "git", payload)
}

/// Verifies an armored OpenSSH `SSHSIG` v1 signature over `payload` under `expected_namespace`
/// using `blaze_ed25519::verify` and returns the verified 32-byte Ed25519 public key!
pub fn verify_sshsig<'a>(
    armored_sig: &[u8],
    expected_namespace: &str,
    payload: &[u8],
    alloc: Alloc<'a>,
) -> Result<[u8; 32], SshKeyError> {
    let wire = with alloc = alloc {
        decode_pem_block(
            armored_sig,
            b"-----BEGIN SSH SIGNATURE-----",
            b"-----END SSH SIGNATURE-----",
        )?
    };
    let rest = wire.as_slice().strip_prefix(b"SSHSIG").ok_or(SshKeyError::Malformed)?;
    if rest.len() < 4 || u32::from_be_bytes([rest[0], rest[1], rest[2], rest[3]]) != 1 {
        return Err(SshKeyError::Malformed);
    }
    let (pub_blob, rest) = read_ssh_str(&rest[4..])?;
    let (namespace, rest) = read_ssh_str(rest)?;
    let (_reserved, rest) = read_ssh_str(rest)?;
    let (hash_alg, rest) = read_ssh_str(rest)?;
    let (sig_blob, _) = read_ssh_str(rest)?;

    if namespace != expected_namespace.as_bytes() || hash_alg != b"sha512" {
        return Err(SshKeyError::UnsupportedAlgorithm);
    }
    let (pub_alg, pub_rest) = read_ssh_str(pub_blob)?;
    let (pk_bytes, _) = read_ssh_str(pub_rest)?;
    if pub_alg != b"ssh-ed25519" || pk_bytes.len() != 32 {
        return Err(SshKeyError::UnsupportedAlgorithm);
    }
    let (sig_alg, sig_rest) = read_ssh_str(sig_blob)?;
    let (sig_bytes, _) = read_ssh_str(sig_rest)?;
    if sig_alg != b"ssh-ed25519" || sig_bytes.len() != 64 {
        return Err(SshKeyError::UnsupportedAlgorithm);
    }
    let pk32: [u8; 32] = pk_bytes.try_into().expect("32 bytes");
    let sig64: [u8; 64] = sig_bytes.try_into().expect("64 bytes");
    let preimage = with alloc = alloc { build_sshsig_preimage(expected_namespace.as_bytes(), payload) };
    blaze_ed25519::verify(&pk32, &preimage, &sig64).map_err(|_| SshKeyError::CheckFailed)?;
    Ok(pk32)
}

/// Verifies an armored OpenSSH `SSHSIG` v1 signature over `payload` (`namespace = "git"`) using
/// `blaze_ed25519::verify` and returns the verified 32-byte Ed25519 public key!
pub fn verify_sshsig_git<'a>(
    armored_sig: &[u8],
    payload: &[u8],
    alloc: Alloc<'a>,
) -> Result<[u8; 32], SshKeyError> {
    verify_sshsig(armored_sig, "git", payload, alloc)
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
    let armored = guard(sign_sshsig_git(key, unsigned_commit), alloc);

    out.clear();
    out.reserve(unsigned_commit.len() + armored.0.len() + 32);
    out.extend_from_slice(&unsigned_commit[..split_pos]);
    out.extend_from_slice(b"gpgsig ");
    for (idx, line) in armored.0.as_str().split('\n').enumerate() {
        if idx > 0 {
            out.push(b'\n');
            out.push(b' ');
        }
        out.extend_from_slice(line.as_bytes());
    }
    out.push(b'\n');
    out.extend_from_slice(&unsigned_commit[split_pos..]);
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
    let mut unsigned = Scratch::with_capacity(signed_commit.len());
    let mut armored = Scratch::new();
    let mut found_sig = false;

    let mut pos = 0usize;
    let mut in_sig = false;
    while pos < signed_commit.len() {
        let nl = memchr(b'\n', &signed_commit[pos..]).map_or(signed_commit.len(), |i| pos + i);
        let line = &signed_commit[pos..nl];
        let next = if nl < signed_commit.len() { nl + 1 } else { nl };
        if line.is_empty() {
            unsigned.extend_from_slice(&signed_commit[pos..]);
            break;
        }
        if in_sig {
            if let Some(cont) = line.strip_prefix(b" ") {
                armored.push(b'\n');
                armored.extend_from_slice(cont);
                pos = next;
                continue;
            }
            in_sig = false;
        }
        if let Some(first) = line.strip_prefix(b"gpgsig ") {
            found_sig = true;
            in_sig = true;
            armored.extend_from_slice(first);
        } else {
            unsigned.extend_from_slice(&signed_commit[pos..next]);
        }
        pos = next;
    }
    if !found_sig {
        return Err(SshKeyError::Malformed);
    }
    verify_sshsig_git(&armored, &unsigned, alloc)
}

/// Finds the byte index of the blank `\n` line separating Git commit headers from the message.
fn find_header_end(commit: &[u8]) -> Option<usize> {
    let mut pos = 0usize;
    while pos < commit.len() {
        let nl = memchr(b'\n', &commit[pos..]).map_or(commit.len(), |i| pos + i);
        if nl == pos {
            return Some(pos);
        }
        pos = if nl < commit.len() { nl + 1 } else { break };
    }
    None
}
