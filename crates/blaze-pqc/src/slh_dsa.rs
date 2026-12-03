//! Complete FIPS 205 (August 2024 final standard) `SLH-DSA-SHAKE-128s` stateless hash-based
//! digital signatures.
//!
//! Relies exclusively on FIPS 202 SHAKE256 — zero lattice, zero elliptic-curve, and zero integer
//! factoring assumptions. Pure `#![no_std]`, zero `unsafe`, zero heap allocation, zero recursion
//! (iterative treehash with fixed 13-entry stacks), zero integer narrowing casts, and zero
//! panicking slice indexing.
//!
//! # Parameters (`SLH-DSA-SHAKE-128s`, FIPS 205 Table 2)
//!
//! - `n = 16`, `h = 63`, `d = 7`, `h' = 9`, `a = 12`, `k = 14`, `lg_w = 4`, `w = 16`, `m = 30`.
//! - Public key: 32 bytes (`PK.seed || PK.root`).
//! - Secret key: 64 bytes (`SK.seed || SK.prf || PK.seed || PK.root`).
//! - Signature: 7856 bytes (`R (16) || SIG_FORS (2912) || SIG_HT (4928)`).

use core::fmt;

use crate::sha3::Shake256;
use crate::{ct_eq, zeroize_bytes};

/// `SLH-DSA-SHAKE-128s` public key length in bytes (`2 * n = 32`).
pub const SLH_DSA_SHAKE_128S_PK_LEN: usize = 32;
/// `SLH-DSA-SHAKE-128s` secret key length in bytes (`4 * n = 64`).
pub const SLH_DSA_SHAKE_128S_SK_LEN: usize = 64;
/// `SLH-DSA-SHAKE-128s` signature length in bytes (`16 + 2912 + 4928 = 7856`).
pub const SLH_DSA_SHAKE_128S_SIG_LEN: usize = 7856;
/// `SLH-DSA-SHAKE-128s` key generation seed length in bytes (`3 * n = 48`).
pub const SLH_DSA_SHAKE_128S_SEED_LEN: usize = 48;

const N: usize = 16;
const D: usize = 7;
const HP: usize = 9;
const A: usize = 12;
const K_FORS: usize = 14;
const WOTS_LEN1: usize = 32;
const WOTS_LEN: usize = 35;
const M_BYTES: usize = 30;

const XMSS_LEAVES: u32 = 1 << HP; // 512
const FORS_LEAVES: u32 = 1 << A; // 4096
const SIG_FORS_LEN: usize = K_FORS * (1 + A) * N; // 2912
const SIG_XMSS_LEN: usize = (WOTS_LEN + HP) * N; // 704

const ADRS_WOTS_HASH: u32 = 0;
const ADRS_WOTS_PK: u32 = 1;
const ADRS_TREE: u32 = 2;
const ADRS_FORS_TREE: u32 = 3;
const ADRS_FORS_ROOTS: u32 = 4;
const ADRS_WOTS_PRF: u32 = 5;
const ADRS_FORS_PRF: u32 = 6;

const TREE_MASK_54: u64 = (1u64 << 54) - 1;
const LEAF_MASK_9: u32 = (1u32 << HP) - 1;

/// Error returned by SLH-DSA key/signature decoding, signing, or verification.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SlhDsaError {
    /// Input slice did not match the algorithm's fixed byte length.
    InvalidLength { expected: usize, got: usize },
    /// Pure SLH-DSA context string exceeded the 255-byte FIPS 205 limit.
    ContextTooLong { len: usize },
    /// Signature did not reconstruct the public key root.
    VerificationFailed,
}

impl fmt::Display for SlhDsaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            SlhDsaError::InvalidLength { expected, got } => write!(
                f,
                "blaze-pqc::slh_dsa: invalid byte length (expected {expected}, got {got})"
            ),
            SlhDsaError::ContextTooLong { len } => write!(
                f,
                "blaze-pqc::slh_dsa: context length {len} exceeds FIPS 205 maximum of 255 bytes"
            ),
            SlhDsaError::VerificationFailed => {
                f.write_str("blaze-pqc::slh_dsa: signature verification failed")
            }
        }
    }
}

impl core::error::Error for SlhDsaError {}

// ---------------------------------------------------------------------------
// 32-byte ADRS (FIPS 205 §4.2, full ADRS for SHAKE parameter sets)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct Adrs([u8; 32]);

impl Adrs {
    const fn new() -> Self {
        Self([0u8; 32])
    }

    fn set_be32(&mut self, offset: usize, val: u32) {
        if let Some(slot) = self.0.get_mut(offset..offset + 4) {
            slot.copy_from_slice(&val.to_be_bytes());
        }
    }

    fn get_be32(&self, offset: usize) -> u32 {
        let mut arr = [0u8; 4];
        if let Some(slice) = self.0.get(offset..offset + 4) {
            arr.copy_from_slice(slice);
        }
        u32::from_be_bytes(arr)
    }

    fn set_layer_address(&mut self, layer: u32) {
        self.set_be32(0, layer);
    }

    fn set_tree_address(&mut self, tree: u64) {
        if let Some(zero_hi) = self.0.get_mut(4..8) {
            zero_hi.fill(0);
        }
        if let Some(lo) = self.0.get_mut(8..16) {
            lo.copy_from_slice(&tree.to_be_bytes());
        }
    }

    /// FIPS 205 `setTypeAndClear`: sets bytes 16..20 and clears bytes 20..32.
    fn set_type_and_clear(&mut self, ty: u32) {
        self.set_be32(16, ty);
        if let Some(tail) = self.0.get_mut(20..32) {
            tail.fill(0);
        }
    }

    fn set_key_pair_address(&mut self, kp: u32) {
        self.set_be32(20, kp);
    }

    fn get_key_pair_address(&self) -> u32 {
        self.get_be32(20)
    }

    fn set_chain_address(&mut self, chain: u32) {
        self.set_be32(24, chain);
    }

    fn set_tree_height(&mut self, height: u32) {
        self.set_be32(24, height);
    }

    fn set_hash_address(&mut self, hash: u32) {
        self.set_be32(28, hash);
    }

    fn set_tree_index(&mut self, index: u32) {
        self.set_be32(28, index);
    }
}

// ---------------------------------------------------------------------------
// FIPS 205 §11.1 SHAKE256 tweakable hash primitives
// ---------------------------------------------------------------------------

fn prf(pk_seed: &[u8; N], sk_seed: &[u8; N], adrs: &Adrs) -> [u8; N] {
    let mut xof = Shake256::new();
    xof.update(pk_seed);
    xof.update(&adrs.0);
    xof.update(sk_seed);
    let mut out = [0u8; N];
    xof.finalize_xof().read(&mut out);
    out
}

fn prf_msg(
    sk_prf: &[u8; N],
    opt_rand: &[u8; N],
    ctx_len: u8,
    ctx: &[u8],
    msg: &[u8],
) -> [u8; N] {
    let mut xof = Shake256::new();
    xof.update(sk_prf);
    xof.update(opt_rand);
    xof.update(&[0x00, ctx_len]);
    xof.update(ctx);
    xof.update(msg);
    let mut out = [0u8; N];
    xof.finalize_xof().read(&mut out);
    out
}

fn h_msg(
    r: &[u8; N],
    pk_seed: &[u8; N],
    pk_root: &[u8; N],
    ctx_len: u8,
    ctx: &[u8],
    msg: &[u8],
) -> [u8; M_BYTES] {
    let mut xof = Shake256::new();
    xof.update(r);
    xof.update(pk_seed);
    xof.update(pk_root);
    xof.update(&[0x00, ctx_len]);
    xof.update(ctx);
    xof.update(msg);
    let mut out = [0u8; M_BYTES];
    xof.finalize_xof().read(&mut out);
    out
}

fn hash_f(pk_seed: &[u8; N], adrs: &Adrs, m1: &[u8; N]) -> [u8; N] {
    let mut xof = Shake256::new();
    xof.update(pk_seed);
    xof.update(&adrs.0);
    xof.update(m1);
    let mut out = [0u8; N];
    xof.finalize_xof().read(&mut out);
    out
}

fn hash_h(pk_seed: &[u8; N], adrs: &Adrs, m1: &[u8; N], m2: &[u8; N]) -> [u8; N] {
    let mut xof = Shake256::new();
    xof.update(pk_seed);
    xof.update(&adrs.0);
    xof.update(m1);
    xof.update(m2);
    let mut out = [0u8; N];
    xof.finalize_xof().read(&mut out);
    out
}

fn hash_t_l<const L: usize>(pk_seed: &[u8; N], adrs: &Adrs, blocks: &[[u8; N]; L]) -> [u8; N] {
    let mut xof = Shake256::new();
    xof.update(pk_seed);
    xof.update(&adrs.0);
    for block in blocks {
        xof.update(block);
    }
    let mut out = [0u8; N];
    xof.finalize_xof().read(&mut out);
    out
}

// ---------------------------------------------------------------------------
// WOTS+ (FIPS 205 Algorithms 4–8)
// ---------------------------------------------------------------------------

fn chain(x: [u8; N], start: u32, steps: u32, pk_seed: &[u8; N], adrs: &mut Adrs) -> [u8; N] {
    let mut tmp = x;
    let mut j = start;
    let end = start + steps;
    while j < end {
        adrs.set_hash_address(j);
        tmp = hash_f(pk_seed, adrs, &tmp);
        j += 1;
    }
    tmp
}

/// Convert 16-byte message digest into 35 base-16 digits (32 message nibbles + 3 checksum nibbles).
fn wots_digits(msg: &[u8; N]) -> [u32; WOTS_LEN] {
    let mut digits = [0u32; WOTS_LEN];
    let mut csum = 0u32;
    for (idx, &b) in msg.iter().enumerate() {
        let hi = u32::from(b >> 4);
        let lo = u32::from(b & 0x0f);
        if let Some(s) = digits.get_mut(idx * 2) {
            *s = hi;
        }
        if let Some(s) = digits.get_mut(idx * 2 + 1) {
            *s = lo;
        }
        csum += (15 - hi) + (15 - lo);
    }
    // Checksum <= 32 * 15 = 480 < 2^12; FIPS 205 shifts left by 4 and takes 3 MSB nibbles.
    digits[WOTS_LEN1] = (csum >> 8) & 0x0f;
    digits[WOTS_LEN1 + 1] = (csum >> 4) & 0x0f;
    digits[WOTS_LEN1 + 2] = csum & 0x0f;
    digits
}

/// FIPS 205 Algorithm 6 (`wots_pkGen`).
fn wots_pk_gen(sk_seed: &[u8; N], pk_seed: &[u8; N], adrs: &mut Adrs) -> [u8; N] {
    let kp = adrs.get_key_pair_address();
    let mut sk_adrs = *adrs;
    sk_adrs.set_type_and_clear(ADRS_WOTS_PRF);
    sk_adrs.set_key_pair_address(kp);

    let mut tmp = [[0u8; N]; WOTS_LEN];
    for (i, slot) in tmp.iter_mut().enumerate() {
        let chain_idx = u32::try_from(i).unwrap_or(0);
        sk_adrs.set_chain_address(chain_idx);
        let mut sk = prf(pk_seed, sk_seed, &sk_adrs);
        adrs.set_chain_address(chain_idx);
        *slot = chain(sk, 0, 15, pk_seed, adrs);
        zeroize_bytes(&mut sk);
    }

    let mut pk_adrs = *adrs;
    pk_adrs.set_type_and_clear(ADRS_WOTS_PK);
    pk_adrs.set_key_pair_address(kp);
    hash_t_l(pk_seed, &pk_adrs, &tmp)
}

/// FIPS 205 Algorithm 7 (`wots_sign`), writing `35 * 16 = 560` bytes into `out`.
fn wots_sign(msg: &[u8; N], sk_seed: &[u8; N], pk_seed: &[u8; N], adrs: &mut Adrs, out: &mut [u8]) {
    let digits = wots_digits(msg);
    let kp = adrs.get_key_pair_address();
    let mut sk_adrs = *adrs;
    sk_adrs.set_type_and_clear(ADRS_WOTS_PRF);
    sk_adrs.set_key_pair_address(kp);

    for (i, &d) in digits.iter().enumerate() {
        let chain_idx = u32::try_from(i).unwrap_or(0);
        sk_adrs.set_chain_address(chain_idx);
        let mut sk = prf(pk_seed, sk_seed, &sk_adrs);
        adrs.set_chain_address(chain_idx);
        let sig_i = chain(sk, 0, d, pk_seed, adrs);
        zeroize_bytes(&mut sk);
        if let Some(dst) = out.get_mut(i * N..(i + 1) * N) {
            dst.copy_from_slice(&sig_i);
        }
    }
}

/// FIPS 205 Algorithm 8 (`wots_pkFromSig`).
fn wots_pk_from_sig(sig: &[u8], msg: &[u8; N], pk_seed: &[u8; N], adrs: &mut Adrs) -> [u8; N] {
    let digits = wots_digits(msg);
    let kp = adrs.get_key_pair_address();
    let mut tmp = [[0u8; N]; WOTS_LEN];

    for (i, (&d, slot)) in digits.iter().zip(tmp.iter_mut()).enumerate() {
        let chain_idx = u32::try_from(i).unwrap_or(0);
        adrs.set_chain_address(chain_idx);
        let mut sig_i = [0u8; N];
        if let Some(src) = sig.get(i * N..(i + 1) * N) {
            sig_i.copy_from_slice(src);
        }
        *slot = chain(sig_i, d, 15 - d, pk_seed, adrs);
    }

    let mut pk_adrs = *adrs;
    pk_adrs.set_type_and_clear(ADRS_WOTS_PK);
    pk_adrs.set_key_pair_address(kp);
    hash_t_l(pk_seed, &pk_adrs, &tmp)
}

// ---------------------------------------------------------------------------
// XMSS (FIPS 205 Algorithms 9–11) — iterative zero-recursion treehash
// ---------------------------------------------------------------------------

/// Compute an XMSS tree root (height `HP = 9`) and optionally record the authentication path
/// for `target_leaf` in a single pass over all 512 leaves.
fn xmss_treehash(
    sk_seed: &[u8; N],
    pk_seed: &[u8; N],
    base_adrs: Adrs,
    target_leaf: Option<u32>,
    auth_out: Option<&mut [u8]>,
) -> [u8; N] {
    let mut stack_nodes = [[0u8; N]; HP + 1];
    let mut stack_heights = [0u32; HP + 1];
    let mut sp = 0usize;
    let mut auth_buf = [[0u8; N]; HP];

    for leaf_idx in 0..XMSS_LEAVES {
        let mut adrs = base_adrs;
        adrs.set_type_and_clear(ADRS_WOTS_HASH);
        adrs.set_key_pair_address(leaf_idx);
        let mut node = wots_pk_gen(sk_seed, pk_seed, &mut adrs);
        let mut height = 0u32;
        let mut node_idx = leaf_idx;

        if let Some(target) = target_leaf {
            if node_idx == (target ^ 1) {
                auth_buf[0] = node;
            }
        }

        while sp > 0 && stack_heights.get(sp - 1).copied() == Some(height) {
            sp -= 1;
            let left = stack_nodes.get(sp).copied().unwrap_or([0u8; N]);
            height += 1;
            node_idx >>= 1;

            let mut tree_adrs = base_adrs;
            tree_adrs.set_type_and_clear(ADRS_TREE);
            tree_adrs.set_tree_height(height);
            tree_adrs.set_tree_index(node_idx);
            node = hash_h(pk_seed, &tree_adrs, &left, &node);

            if let Some(target) = target_leaf {
                let h_usize = usize::try_from(height).unwrap_or(HP);
                if h_usize < HP && node_idx == ((target >> height) ^ 1) {
                    if let Some(slot) = auth_buf.get_mut(h_usize) {
                        *slot = node;
                    }
                }
            }
        }

        if let Some(n_slot) = stack_nodes.get_mut(sp) {
            *n_slot = node;
        }
        if let Some(h_slot) = stack_heights.get_mut(sp) {
            *h_slot = height;
        }
        sp += 1;
    }

    if let Some(out) = auth_out {
        for (k, node) in auth_buf.iter().enumerate() {
            if let Some(dst) = out.get_mut(k * N..(k + 1) * N) {
                dst.copy_from_slice(node);
            }
        }
    }

    stack_nodes[0]
}

/// FIPS 205 Algorithm 10 (`xmss_sign`) + returns the XMSS tree root for the next hypertree layer.
fn xmss_sign_and_root(
    msg: &[u8; N],
    sk_seed: &[u8; N],
    idx: u32,
    pk_seed: &[u8; N],
    base_adrs: Adrs,
    sig_out: &mut [u8],
) -> [u8; N] {
    let mut wots_adrs = base_adrs;
    wots_adrs.set_type_and_clear(ADRS_WOTS_HASH);
    wots_adrs.set_key_pair_address(idx);
    if let Some(wots_dst) = sig_out.get_mut(..WOTS_LEN * N) {
        wots_sign(msg, sk_seed, pk_seed, &mut wots_adrs, wots_dst);
    }
    let auth_dst = sig_out.get_mut(WOTS_LEN * N..SIG_XMSS_LEN);
    xmss_treehash(sk_seed, pk_seed, base_adrs, Some(idx), auth_dst)
}

/// FIPS 205 Algorithm 11 (`xmss_pkFromSig`).
fn xmss_pk_from_sig(
    idx: u32,
    sig_xmss: &[u8],
    msg: &[u8; N],
    pk_seed: &[u8; N],
    base_adrs: Adrs,
) -> [u8; N] {
    let mut adrs = base_adrs;
    adrs.set_type_and_clear(ADRS_WOTS_HASH);
    adrs.set_key_pair_address(idx);
    let sig_wots = sig_xmss.get(..WOTS_LEN * N).unwrap_or(&[]);
    let mut node = wots_pk_from_sig(sig_wots, msg, pk_seed, &mut adrs);

    let mut tree_adrs = base_adrs;
    tree_adrs.set_type_and_clear(ADRS_TREE);
    let mut cur_idx = idx;
    for k in 0..HP {
        let h = u32::try_from(k + 1).unwrap_or(0);
        tree_adrs.set_tree_height(h);
        let mut auth_k = [0u8; N];
        let offset = (WOTS_LEN + k) * N;
        if let Some(src) = sig_xmss.get(offset..offset + N) {
            auth_k.copy_from_slice(src);
        }
        let is_right = (cur_idx & 1) == 1;
        cur_idx >>= 1;
        tree_adrs.set_tree_index(cur_idx);
        node = if is_right {
            hash_h(pk_seed, &tree_adrs, &auth_k, &node)
        } else {
            hash_h(pk_seed, &tree_adrs, &node, &auth_k)
        };
    }
    node
}

// ---------------------------------------------------------------------------
// FORS (FIPS 205 Algorithms 14–17) — iterative zero-recursion treehash
// ---------------------------------------------------------------------------

/// FIPS 205 Algorithm 4 (`base_2b`) specialized to `b = 12`, `out_len = 14` from 21 bytes.
fn fors_indices(md: &[u8]) -> [u32; K_FORS] {
    let mut indices = [0u32; K_FORS];
    let mut acc = 0u32;
    let mut bits = 0u32;
    let mut in_idx = 0usize;
    for slot in indices.iter_mut() {
        while bits < 12 {
            let b = md.get(in_idx).copied().unwrap_or(0);
            in_idx += 1;
            acc = (acc << 8) | u32::from(b);
            bits += 8;
        }
        bits -= 12;
        *slot = (acc >> bits) & 0x0fff;
    }
    indices
}

/// FIPS 205 Algorithms 16 & 17 combined: writes `SIG_FORS` (2912 bytes) and returns `PK_FORS`.
fn fors_sign_and_pk(
    md: &[u8],
    sk_seed: &[u8; N],
    pk_seed: &[u8; N],
    fors_adrs: Adrs,
    sig_out: &mut [u8],
) -> [u8; N] {
    let indices = fors_indices(md);
    let kp = fors_adrs.get_key_pair_address();
    let mut roots = [[0u8; N]; K_FORS];

    let mut sk_adrs = fors_adrs;
    sk_adrs.set_type_and_clear(ADRS_FORS_PRF);
    sk_adrs.set_key_pair_address(kp);

    let mut tree_adrs = fors_adrs;
    tree_adrs.set_type_and_clear(ADRS_FORS_TREE);
    tree_adrs.set_key_pair_address(kp);

    for (tree_i, (&target_local, root_slot)) in indices.iter().zip(roots.iter_mut()).enumerate() {
        let tree_u32 = u32::try_from(tree_i).unwrap_or(0);
        let base_leaf = tree_u32 * FORS_LEAVES;

        let mut stack_nodes = [[0u8; N]; A + 1];
        let mut stack_heights = [0u32; A + 1];
        let mut sp = 0usize;
        let mut auth_buf = [[0u8; N]; A];
        let mut secret_val = [0u8; N];

        for local_leaf in 0..FORS_LEAVES {
            let global_leaf = base_leaf + local_leaf;
            sk_adrs.set_tree_index(global_leaf);
            let mut sk = prf(pk_seed, sk_seed, &sk_adrs);
            if local_leaf == target_local {
                secret_val = sk;
            }

            tree_adrs.set_tree_height(0);
            tree_adrs.set_tree_index(global_leaf);
            let mut node = hash_f(pk_seed, &tree_adrs, &sk);
            zeroize_bytes(&mut sk);

            let mut height = 0u32;
            let mut node_idx = global_leaf;

            if local_leaf == (target_local ^ 1) {
                auth_buf[0] = node;
            }

            while sp > 0 && stack_heights.get(sp - 1).copied() == Some(height) {
                sp -= 1;
                let left = stack_nodes.get(sp).copied().unwrap_or([0u8; N]);
                height += 1;
                node_idx >>= 1;

                tree_adrs.set_tree_height(height);
                tree_adrs.set_tree_index(node_idx);
                node = hash_h(pk_seed, &tree_adrs, &left, &node);

                let h_usize = usize::try_from(height).unwrap_or(A);
                if h_usize < A {
                    let expected_sibling = (base_leaf >> height) + ((target_local >> height) ^ 1);
                    if node_idx == expected_sibling {
                        if let Some(slot) = auth_buf.get_mut(h_usize) {
                            *slot = node;
                        }
                    }
                }
            }

            if let Some(n_slot) = stack_nodes.get_mut(sp) {
                *n_slot = node;
            }
            if let Some(h_slot) = stack_heights.get_mut(sp) {
                *h_slot = height;
            }
            sp += 1;
        }

        let tree_sig_offset = tree_i * (1 + A) * N;
        if let Some(dst) = sig_out.get_mut(tree_sig_offset..tree_sig_offset + N) {
            dst.copy_from_slice(&secret_val);
        }
        zeroize_bytes(&mut secret_val);
        for (k, auth_node) in auth_buf.iter().enumerate() {
            let off = tree_sig_offset + (1 + k) * N;
            if let Some(dst) = sig_out.get_mut(off..off + N) {
                dst.copy_from_slice(auth_node);
            }
        }
        *root_slot = stack_nodes[0];
    }

    let mut pk_adrs = fors_adrs;
    pk_adrs.set_type_and_clear(ADRS_FORS_ROOTS);
    pk_adrs.set_key_pair_address(kp);
    hash_t_l(pk_seed, &pk_adrs, &roots)
}

/// FIPS 205 Algorithm 17 (`fors_pkFromSig`).
fn fors_pk_from_sig(sig_fors: &[u8], md: &[u8], pk_seed: &[u8; N], fors_adrs: Adrs) -> [u8; N] {
    let indices = fors_indices(md);
    let kp = fors_adrs.get_key_pair_address();
    let mut roots = [[0u8; N]; K_FORS];

    let mut tree_adrs = fors_adrs;
    tree_adrs.set_type_and_clear(ADRS_FORS_TREE);
    tree_adrs.set_key_pair_address(kp);

    for (tree_i, (&local_idx, root_slot)) in indices.iter().zip(roots.iter_mut()).enumerate() {
        let tree_u32 = u32::try_from(tree_i).unwrap_or(0);
        let mut cur_idx = tree_u32 * FORS_LEAVES + local_idx;

        let tree_sig_offset = tree_i * (1 + A) * N;
        let mut sk = [0u8; N];
        if let Some(src) = sig_fors.get(tree_sig_offset..tree_sig_offset + N) {
            sk.copy_from_slice(src);
        }

        tree_adrs.set_tree_height(0);
        tree_adrs.set_tree_index(cur_idx);
        let mut node = hash_f(pk_seed, &tree_adrs, &sk);

        for j in 0..A {
            let h = u32::try_from(j + 1).unwrap_or(0);
            let mut auth_j = [0u8; N];
            let off = tree_sig_offset + (1 + j) * N;
            if let Some(src) = sig_fors.get(off..off + N) {
                auth_j.copy_from_slice(src);
            }
            let is_right = (cur_idx & 1) == 1;
            cur_idx >>= 1;
            tree_adrs.set_tree_height(h);
            tree_adrs.set_tree_index(cur_idx);
            node = if is_right {
                hash_h(pk_seed, &tree_adrs, &auth_j, &node)
            } else {
                hash_h(pk_seed, &tree_adrs, &node, &auth_j)
            };
        }
        *root_slot = node;
    }

    let mut pk_adrs = fors_adrs;
    pk_adrs.set_type_and_clear(ADRS_FORS_ROOTS);
    pk_adrs.set_key_pair_address(kp);
    hash_t_l(pk_seed, &pk_adrs, &roots)
}

/// Split 30-byte `H_msg` digest into `(md[0..21], idx_tree: u64, idx_leaf: u32)`.
fn split_digest(digest: &[u8; M_BYTES]) -> ([u8; 21], u64, u32) {
    let mut md = [0u8; 21];
    if let Some(src) = digest.get(..21) {
        md.copy_from_slice(src);
    }
    let mut tree_be = [0u8; 8];
    if let Some(src) = digest.get(21..28) {
        if let Some(dst) = tree_be.get_mut(1..8) {
            dst.copy_from_slice(src);
        }
    }
    let idx_tree = u64::from_be_bytes(tree_be) & TREE_MASK_54;

    let mut leaf_be = [0u8; 2];
    if let Some(src) = digest.get(28..30) {
        leaf_be.copy_from_slice(src);
    }
    let idx_leaf = u32::from(u16::from_be_bytes(leaf_be)) & LEAF_MASK_9;
    (md, idx_tree, idx_leaf)
}

#[inline]
const fn low_9_bits(x: u64) -> u32 {
    let [b0, b1, ..] = x.to_le_bytes();
    u32::from(u16::from_le_bytes([b0, b1])) & LEAF_MASK_9
}

// ---------------------------------------------------------------------------
// Public SLH-DSA-SHAKE-128s types
// ---------------------------------------------------------------------------

/// FIPS 205 `SLH-DSA-SHAKE-128s` public key (`32` bytes: `PK.seed || PK.root`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SlhDsaShake128sPublicKey {
    bytes: [u8; SLH_DSA_SHAKE_128S_PK_LEN],
}

impl SlhDsaShake128sPublicKey {
    /// Decode a 32-byte `SLH-DSA-SHAKE-128s` public key.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, SlhDsaError> {
        if bytes.len() != SLH_DSA_SHAKE_128S_PK_LEN {
            return Err(SlhDsaError::InvalidLength {
                expected: SLH_DSA_SHAKE_128S_PK_LEN,
                got: bytes.len(),
            });
        }
        let mut arr = [0u8; SLH_DSA_SHAKE_128S_PK_LEN];
        arr.copy_from_slice(bytes);
        Ok(Self { bytes: arr })
    }

    /// Borrow the 32-byte wire representation.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; SLH_DSA_SHAKE_128S_PK_LEN] {
        &self.bytes
    }

    fn parts(&self) -> ([u8; N], [u8; N]) {
        let mut pk_seed = [0u8; N];
        let mut pk_root = [0u8; N];
        if let Some((a, b)) = self.bytes.split_at_checked(N) {
            pk_seed.copy_from_slice(a);
            pk_root.copy_from_slice(b);
        }
        (pk_seed, pk_root)
    }

    /// Verify a pure `SLH-DSA-SHAKE-128s` signature over `(msg, ctx)` (FIPS 205 Algorithm 24).
    pub fn verify(
        &self,
        msg: &[u8],
        ctx: &[u8],
        sig: &SlhDsaShake128sSignature,
    ) -> Result<(), SlhDsaError> {
        let ctx_len =
            u8::try_from(ctx.len()).map_err(|_| SlhDsaError::ContextTooLong { len: ctx.len() })?;
        let (pk_seed, pk_root) = self.parts();

        let mut r = [0u8; N];
        if let Some(src) = sig.bytes.get(..N) {
            r.copy_from_slice(src);
        }
        let sig_fors = sig.bytes.get(N..N + SIG_FORS_LEN).unwrap_or(&[]);
        let sig_ht = sig.bytes.get(N + SIG_FORS_LEN..SLH_DSA_SHAKE_128S_SIG_LEN).unwrap_or(&[]);

        let digest = h_msg(&r, &pk_seed, &pk_root, ctx_len, ctx, msg);
        let (md, mut idx_tree, mut idx_leaf) = split_digest(&digest);

        let mut fors_adrs = Adrs::new();
        fors_adrs.set_tree_address(idx_tree);
        fors_adrs.set_type_and_clear(ADRS_FORS_TREE);
        fors_adrs.set_key_pair_address(idx_leaf);
        let mut cur_root = fors_pk_from_sig(sig_fors, &md, &pk_seed, fors_adrs);

        // Hypertree verification across d = 7 layers (FIPS 205 Algorithm 13).
        for layer in 0..D {
            let sig_xmss = sig_ht
                .get(layer * SIG_XMSS_LEN..(layer + 1) * SIG_XMSS_LEN)
                .unwrap_or(&[]);
            let mut adrs = Adrs::new();
            adrs.set_layer_address(u32::try_from(layer).unwrap_or(0));
            adrs.set_tree_address(idx_tree);
            cur_root = xmss_pk_from_sig(idx_leaf, sig_xmss, &cur_root, &pk_seed, adrs);

            idx_leaf = low_9_bits(idx_tree);
            idx_tree >>= HP;
        }

        if ct_eq(&cur_root, &pk_root) {
            Ok(())
        } else {
            Err(SlhDsaError::VerificationFailed)
        }
    }
}

/// FIPS 205 `SLH-DSA-SHAKE-128s` secret key (`64` bytes: `SK.seed || SK.prf || PK.seed || PK.root`).
///
/// Redacts itself in `Debug` and zeroizes on `Drop`.
pub struct SlhDsaShake128sSecretKey {
    bytes: [u8; SLH_DSA_SHAKE_128S_SK_LEN],
}

impl SlhDsaShake128sSecretKey {
    /// Decode a 64-byte `SLH-DSA-SHAKE-128s` secret key.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, SlhDsaError> {
        if bytes.len() != SLH_DSA_SHAKE_128S_SK_LEN {
            return Err(SlhDsaError::InvalidLength {
                expected: SLH_DSA_SHAKE_128S_SK_LEN,
                got: bytes.len(),
            });
        }
        let mut arr = [0u8; SLH_DSA_SHAKE_128S_SK_LEN];
        arr.copy_from_slice(bytes);
        Ok(Self { bytes: arr })
    }

    /// Borrow the 64-byte wire representation.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; SLH_DSA_SHAKE_128S_SK_LEN] {
        &self.bytes
    }

    /// Extract the embedded 32-byte public key.
    #[must_use]
    pub fn public_key(&self) -> SlhDsaShake128sPublicKey {
        let mut pk = [0u8; SLH_DSA_SHAKE_128S_PK_LEN];
        if let Some(src) = self.bytes.get(2 * N..4 * N) {
            pk.copy_from_slice(src);
        }
        SlhDsaShake128sPublicKey { bytes: pk }
    }

    /// Sign `(msg, ctx)` under pure `SLH-DSA-SHAKE-128s` (FIPS 205 Algorithm 22).
    ///
    /// Pass `opt_rand = Some(rand16)` for hedged (randomized) signing or `None` for the
    /// deterministic FIPS 205 variant (which uses `PK.seed` as `addrnd`).
    pub fn sign(
        &self,
        msg: &[u8],
        ctx: &[u8],
        opt_rand: Option<[u8; N]>,
    ) -> Result<SlhDsaShake128sSignature, SlhDsaError> {
        let ctx_len =
            u8::try_from(ctx.len()).map_err(|_| SlhDsaError::ContextTooLong { len: ctx.len() })?;

        let mut sk_seed = [0u8; N];
        let mut sk_prf = [0u8; N];
        let mut pk_seed = [0u8; N];
        let mut pk_root = [0u8; N];
        if let Some(s) = self.bytes.get(0..N) {
            sk_seed.copy_from_slice(s);
        }
        if let Some(s) = self.bytes.get(N..2 * N) {
            sk_prf.copy_from_slice(s);
        }
        if let Some(s) = self.bytes.get(2 * N..3 * N) {
            pk_seed.copy_from_slice(s);
        }
        if let Some(s) = self.bytes.get(3 * N..4 * N) {
            pk_root.copy_from_slice(s);
        }

        let mut addrnd = opt_rand.unwrap_or(pk_seed);
        let r = prf_msg(&sk_prf, &addrnd, ctx_len, ctx, msg);
        zeroize_bytes(&mut addrnd);
        let digest = h_msg(&r, &pk_seed, &pk_root, ctx_len, ctx, msg);
        let (md, mut idx_tree, mut idx_leaf) = split_digest(&digest);

        let mut sig = [0u8; SLH_DSA_SHAKE_128S_SIG_LEN];
        if let Some(r_dst) = sig.get_mut(..N) {
            r_dst.copy_from_slice(&r);
        }

        let mut fors_adrs = Adrs::new();
        fors_adrs.set_tree_address(idx_tree);
        fors_adrs.set_type_and_clear(ADRS_FORS_TREE);
        fors_adrs.set_key_pair_address(idx_leaf);

        let mut cur_msg = if let Some(fors_dst) = sig.get_mut(N..N + SIG_FORS_LEN) {
            fors_sign_and_pk(&md, &sk_seed, &pk_seed, fors_adrs, fors_dst)
        } else {
            [0u8; N]
        };

        // Hypertree signing across d = 7 layers (FIPS 205 Algorithm 12).
        for layer in 0..D {
            let offset = N + SIG_FORS_LEN + layer * SIG_XMSS_LEN;
            let mut adrs = Adrs::new();
            adrs.set_layer_address(u32::try_from(layer).unwrap_or(0));
            adrs.set_tree_address(idx_tree);
            if let Some(xmss_dst) = sig.get_mut(offset..offset + SIG_XMSS_LEN) {
                cur_msg = xmss_sign_and_root(&cur_msg, &sk_seed, idx_leaf, &pk_seed, adrs, xmss_dst);
            }
            idx_leaf = low_9_bits(idx_tree);
            idx_tree >>= HP;
        }

        zeroize_bytes(&mut sk_seed);
        zeroize_bytes(&mut sk_prf);

        Ok(SlhDsaShake128sSignature { bytes: sig })
    }
}

impl fmt::Debug for SlhDsaShake128sSecretKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("SlhDsaShake128sSecretKey([REDACTED])")
    }
}

impl Drop for SlhDsaShake128sSecretKey {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.bytes);
    }
}

/// FIPS 205 `SLH-DSA-SHAKE-128s` signature (`7856` bytes).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct SlhDsaShake128sSignature {
    bytes: [u8; SLH_DSA_SHAKE_128S_SIG_LEN],
}

impl SlhDsaShake128sSignature {
    /// Decode a 7856-byte `SLH-DSA-SHAKE-128s` signature.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, SlhDsaError> {
        if bytes.len() != SLH_DSA_SHAKE_128S_SIG_LEN {
            return Err(SlhDsaError::InvalidLength {
                expected: SLH_DSA_SHAKE_128S_SIG_LEN,
                got: bytes.len(),
            });
        }
        let mut arr = [0u8; SLH_DSA_SHAKE_128S_SIG_LEN];
        arr.copy_from_slice(bytes);
        Ok(Self { bytes: arr })
    }

    /// Borrow the 7856-byte wire representation.
    #[inline]
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; SLH_DSA_SHAKE_128S_SIG_LEN] {
        &self.bytes
    }
}

/// FIPS 205 `SLH-DSA-SHAKE-128s` key pair.
pub struct SlhDsaShake128sKeyPair {
    pk: SlhDsaShake128sPublicKey,
    sk: SlhDsaShake128sSecretKey,
}

impl SlhDsaShake128sKeyPair {
    /// Deterministically generate an `SLH-DSA-SHAKE-128s` key pair from a 48-byte seed
    /// (`SK.seed (16) || SK.prf (16) || PK.seed (16)`, FIPS 205 Algorithm 18).
    #[must_use]
    pub fn generate(mut seed: [u8; SLH_DSA_SHAKE_128S_SEED_LEN]) -> Self {
        let mut sk_seed = [0u8; N];
        let mut sk_prf = [0u8; N];
        let mut pk_seed = [0u8; N];
        if let Some(s) = seed.get(0..N) {
            sk_seed.copy_from_slice(s);
        }
        if let Some(s) = seed.get(N..2 * N) {
            sk_prf.copy_from_slice(s);
        }
        if let Some(s) = seed.get(2 * N..3 * N) {
            pk_seed.copy_from_slice(s);
        }

        let mut top_adrs = Adrs::new();
        top_adrs.set_layer_address(u32::try_from(D - 1).unwrap_or(0));
        let pk_root = xmss_treehash(&sk_seed, &pk_seed, top_adrs, None, None);

        let mut pk_bytes = [0u8; SLH_DSA_SHAKE_128S_PK_LEN];
        if let Some(s) = pk_bytes.get_mut(0..N) {
            s.copy_from_slice(&pk_seed);
        }
        if let Some(s) = pk_bytes.get_mut(N..2 * N) {
            s.copy_from_slice(&pk_root);
        }

        let mut sk_bytes = [0u8; SLH_DSA_SHAKE_128S_SK_LEN];
        if let Some(s) = sk_bytes.get_mut(0..N) {
            s.copy_from_slice(&sk_seed);
        }
        if let Some(s) = sk_bytes.get_mut(N..2 * N) {
            s.copy_from_slice(&sk_prf);
        }
        if let Some(s) = sk_bytes.get_mut(2 * N..4 * N) {
            s.copy_from_slice(&pk_bytes);
        }

        zeroize_bytes(&mut seed);
        zeroize_bytes(&mut sk_seed);
        zeroize_bytes(&mut sk_prf);

        Self {
            pk: SlhDsaShake128sPublicKey { bytes: pk_bytes },
            sk: SlhDsaShake128sSecretKey { bytes: sk_bytes },
        }
    }

    /// Borrow the 32-byte public key.
    #[inline]
    #[must_use]
    pub const fn public_key(&self) -> &SlhDsaShake128sPublicKey {
        &self.pk
    }

    /// Borrow the 64-byte secret key.
    #[inline]
    #[must_use]
    pub const fn secret_key(&self) -> &SlhDsaShake128sSecretKey {
        &self.sk
    }
}

impl fmt::Debug for SlhDsaShake128sKeyPair {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SlhDsaShake128sKeyPair")
            .field("pk", &self.pk)
            .field("sk", &"[REDACTED]")
            .finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn slh_dsa_shake_128s_round_trip_and_tamper_rejection() {
        let mut seed = [0u8; SLH_DSA_SHAKE_128S_SEED_LEN];
        for (i, slot) in seed.iter_mut().enumerate() {
            *slot = u8::try_from(i).unwrap_or(0).wrapping_mul(7).wrapping_add(3);
        }
        let kp = SlhDsaShake128sKeyPair::generate(seed);
        let pk = SlhDsaShake128sPublicKey::from_bytes(kp.public_key().as_bytes()).expect("pk");
        let sk = SlhDsaShake128sSecretKey::from_bytes(kp.secret_key().as_bytes()).expect("sk");
        assert_eq!(sk.public_key(), pk);

        let msg = b"blaze post-quantum hash-based signature test";
        let ctx = b"blaze-ctx-v1";
        let sig = sk.sign(msg, ctx, None).expect("sign");
        let sig_rt = SlhDsaShake128sSignature::from_bytes(sig.as_bytes()).expect("sig");

        // Valid verification succeeds.
        assert_eq!(pk.verify(msg, ctx, &sig_rt), Ok(()));

        // Hedged (randomized) signing produces a different signature that also verifies.
        let sig_hedged = sk.sign(msg, ctx, Some([0x5au8; 16])).expect("hedged sign");
        assert_ne!(sig_hedged.as_bytes(), sig.as_bytes());
        assert_eq!(pk.verify(msg, ctx, &sig_hedged), Ok(()));

        // Tampered message fails.
        assert_eq!(
            pk.verify(b"blaze post-quantum hash-based signature tesT", ctx, &sig_rt),
            Err(SlhDsaError::VerificationFailed)
        );

        // Tampered context fails.
        assert_eq!(
            pk.verify(msg, b"blaze-ctx-v2", &sig_rt),
            Err(SlhDsaError::VerificationFailed)
        );

        // Context > 255 bytes is rejected.
        let long_ctx = [0x41u8; 256];
        assert_eq!(
            sk.sign(msg, &long_ctx, None).err(),
            Some(SlhDsaError::ContextTooLong { len: 256 })
        );
        assert_eq!(
            pk.verify(msg, &long_ctx, &sig_rt),
            Err(SlhDsaError::ContextTooLong { len: 256 })
        );

        // Tampered signature byte (in R, FORS, and HT regions) fails.
        for pos in [0usize, 16, 1000, 3000, SLH_DSA_SHAKE_128S_SIG_LEN - 1] {
            let mut tampered = *sig_rt.as_bytes();
            tampered[pos] ^= 0x01;
            let bad_sig = SlhDsaShake128sSignature::from_bytes(&tampered).expect("len");
            assert_eq!(pk.verify(msg, ctx, &bad_sig), Err(SlhDsaError::VerificationFailed));
        }

        // Wrong public key fails.
        let mut wrong_pk_bytes = *pk.as_bytes();
        wrong_pk_bytes[31] ^= 0x01;
        let wrong_pk = SlhDsaShake128sPublicKey::from_bytes(&wrong_pk_bytes).expect("wrong pk");
        assert_eq!(wrong_pk.verify(msg, ctx, &sig_rt), Err(SlhDsaError::VerificationFailed));
    }
}
