//! Pure `#![no_std]` GF(256) 2-Parity Reed-Solomon Forward Error Correction (FEC).
//!
//! Operates over $GF(2^8)$ modulo the primitive polynomial $x^8 + x^4 + x^3 + x^2 + 1$
//! (`0x11d`, low byte `0x1d`), where $\alpha = 2$ has full multiplicative order 255.
//!
//! Each stripe of $k \in [1, 64]$ equal-length data slices produces 2 parity slices:
//! - `P` (parity 0): pure XOR syndrome $P = \bigoplus_{i=0}^{k-1} D_i$.
//! - `Q` (parity 1): generator-weighted Vandermonde syndrome $Q = \bigoplus_{i=0}^{k-1} \alpha^i D_i$.
//!
//! Any 1 or 2 lost data slices per stripe recover in **0 extra RTTs** without retransmission.

#![blaze::sans_io]

use core::fmt;

/// Full 9-bit primitive polynomial $x^8 + x^4 + x^3 + x^2 + 1$ (`0x11d`) for $GF(2^8)$.
pub const GF_PRIMITIVE_POLY: u16 = 0x11d;

/// Low 8 bits of [`GF_PRIMITIVE_POLY`] used during reduction after left shift.
const GF_POLY_LOW: u8 = 0x1d;

/// Maximum number of data slices in a single FEC stripe (matches the 64-bit presence mask).
pub const MAX_STRIPE_DATA_SLICES: usize = 64;

/// Number of Reed-Solomon parity slices generated per stripe (`P` and `Q`).
pub const PARITY_SLICE_COUNT: usize = 2;

/// Cache-line block size (bytes) used during stripe recovery for L1-friendly streaming.
const RECOVERY_BLOCK_BYTES: usize = 64;

const fn build_gf_tables() -> ([u8; 512], [u8; 256]) {
    let mut exp = [0u8; 512];
    let mut log = [0u8; 256];
    let mut x: usize = 1;
    let mut i: usize = 0;
    while i < 255 {
        let [x_byte, ..] = x.to_le_bytes();
        let [i_byte, ..] = i.to_le_bytes();
        exp[i] = x_byte;
        exp[i + 255] = x_byte;
        log[x] = i_byte;
        x <<= 1;
        if (x & 0x100) != 0 {
            x ^= 0x11d;
        }
        i += 1;
    }
    exp[510] = exp[0];
    exp[511] = exp[1];
    (exp, log)
}

const GF_TABLES: ([u8; 512], [u8; 256]) = build_gf_tables();
const GF_EXP: [u8; 512] = GF_TABLES.0;
const GF_LOG: [u8; 256] = GF_TABLES.1;

/// Typed errors returned by GF(256) arithmetic and FEC encode/recover routines.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FecError {
    /// Division or inversion of zero in $GF(2^8)$.
    DivisionByZero,
    /// Stripe data slice count must be in `1..=MAX_STRIPE_DATA_SLICES`.
    InvalidStripeWidth(usize),
    /// Slice length must be non-zero.
    ZeroSliceLen,
    /// A data or parity slice did not match the stripe's slice length.
    SliceLenMismatch { expected: usize, actual: usize },
    /// Output parity slice array had fewer entries than stripes required.
    InsufficientParityBuffers { needed: usize, provided: usize },
    /// More data slices were lost than parity slices available to recover them.
    InsufficientSlices { missing: usize, parities_available: usize },
}

impl fmt::Display for FecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            FecError::DivisionByZero => f.write_str("blaze-p2p::fec: division by zero in GF(256)"),
            FecError::InvalidStripeWidth(k) => write!(
                f,
                "blaze-p2p::fec: invalid stripe width {k} (must be 1..={MAX_STRIPE_DATA_SLICES})"
            ),
            FecError::ZeroSliceLen => f.write_str("blaze-p2p::fec: slice length must be non-zero"),
            FecError::SliceLenMismatch { expected, actual } => write!(
                f,
                "blaze-p2p::fec: slice length mismatch (expected {expected} bytes, got {actual})"
            ),
            FecError::InsufficientParityBuffers { needed, provided } => write!(
                f,
                "blaze-p2p::fec: need {needed} parity stripe buffers, only {provided} provided"
            ),
            FecError::InsufficientSlices { missing, parities_available } => write!(
                f,
                "blaze-p2p::fec: cannot recover {missing} missing slices with only {parities_available} parity slices"
            ),
        }
    }
}

impl core::error::Error for FecError {}

/// Addition (and subtraction) in $GF(2^8)$: bitwise XOR.
#[inline]
#[must_use]
pub const fn gf_add(a: u8, b: u8) -> u8 {
    a ^ b
}

/// Branchless multiplication by the generator $\alpha = 2$ in $GF(2^8)$ mod `0x11d`.
#[inline]
#[must_use]
pub const fn gf_mul2(a: u8) -> u8 {
    let high_bit = a >> 7;
    let mask = 0u8.wrapping_sub(high_bit);
    (a << 1) ^ (mask & GF_POLY_LOW)
}

/// Returns $\alpha^{\text{power}} \in GF(2^8)^\times$ for `power` reduced modulo 255.
#[inline]
#[must_use]
pub fn gf_exp(power: u8) -> u8 {
    GF_EXP[usize::from(power)]
}

/// Multiplication in $GF(2^8)$ modulo `0x11d`.
#[inline]
#[must_use]
pub fn gf_mul(a: u8, b: u8) -> u8 {
    if a == 0 || b == 0 {
        return 0;
    }
    let la = usize::from(GF_LOG[usize::from(a)]);
    let lb = usize::from(GF_LOG[usize::from(b)]);
    GF_EXP[la + lb]
}

/// Multiplicative inverse in $GF(2^8)^\times$.
#[inline]
pub fn gf_inv(a: u8) -> Result<u8, FecError> {
    if a == 0 {
        return Err(FecError::DivisionByZero);
    }
    let la = usize::from(GF_LOG[usize::from(a)]);
    Ok(GF_EXP[255 - la])
}

/// Division `a / b` in $GF(2^8)$.
#[inline]
pub fn gf_div(a: u8, b: u8) -> Result<u8, FecError> {
    if b == 0 {
        return Err(FecError::DivisionByZero);
    }
    if a == 0 {
        return Ok(0);
    }
    let la = usize::from(GF_LOG[usize::from(a)]);
    let lb = usize::from(GF_LOG[usize::from(b)]);
    Ok(GF_EXP[la + 255 - lb])
}

#[inline]
fn gf_exp_index(index: usize) -> u8 {
    GF_EXP[index % 255]
}

/// Encodes one stripe of `k` equal-length data slices into 2 Reed-Solomon parity slices `P` and `Q`.
///
/// Uses pure XOR for `P` and Horner's rule over `gf_mul2` for `Q` so encoding requires zero
/// per-byte log/exp table lookups.
pub fn fec_encode_stripe(
    data_slices: &[&[u8]],
    parity_p: &mut [u8],
    parity_q: &mut [u8],
) -> Result<(), FecError> {
    let k = data_slices.len();
    if k == 0 || k > MAX_STRIPE_DATA_SLICES {
        return Err(FecError::InvalidStripeWidth(k));
    }
    let slice_len = data_slices[0].len();
    if slice_len == 0 {
        return Err(FecError::ZeroSliceLen);
    }
    for slice in data_slices {
        if slice.len() != slice_len {
            return Err(FecError::SliceLenMismatch { expected: slice_len, actual: slice.len() });
        }
    }
    if parity_p.len() != slice_len {
        return Err(FecError::SliceLenMismatch { expected: slice_len, actual: parity_p.len() });
    }
    if parity_q.len() != slice_len {
        return Err(FecError::SliceLenMismatch { expected: slice_len, actual: parity_q.len() });
    }

    parity_p.fill(0);
    parity_q.fill(0);

    // Walk in reverse order so Horner's rule computes Q = sum_{i=0}^{k-1} alpha^i * D_i.
    for slice in data_slices.iter().rev() {
        for ((p_byte, q_byte), &d_byte) in
            parity_p.iter_mut().zip(parity_q.iter_mut()).zip(slice.iter())
        {
            *p_byte ^= d_byte;
            *q_byte = gf_mul2(*q_byte) ^ d_byte;
        }
    }

    Ok(())
}

/// Splits an arbitrary artifact `payload` into stripes of `stripe_data_slices` slices (each
/// `slice_len` bytes, with the final partial slice virtually zero-padded) and encodes `P` and `Q`
/// parity slices for every stripe.
///
/// Returns the number of encoded stripes (`0` if `payload` is empty).
pub fn fec_encode_stripes(
    payload: &[u8],
    slice_len: usize,
    stripe_data_slices: usize,
    parity_p_out: &mut [&mut [u8]],
    parity_q_out: &mut [&mut [u8]],
) -> Result<usize, FecError> {
    if stripe_data_slices == 0 || stripe_data_slices > MAX_STRIPE_DATA_SLICES {
        return Err(FecError::InvalidStripeWidth(stripe_data_slices));
    }
    if slice_len == 0 {
        return Err(FecError::ZeroSliceLen);
    }
    if payload.is_empty() {
        return Ok(0);
    }

    let total_slices = payload.len().div_ceil(slice_len);
    let num_stripes = total_slices.div_ceil(stripe_data_slices);
    if parity_p_out.len() < num_stripes {
        return Err(FecError::InsufficientParityBuffers {
            needed: num_stripes,
            provided: parity_p_out.len(),
        });
    }
    if parity_q_out.len() < num_stripes {
        return Err(FecError::InsufficientParityBuffers {
            needed: num_stripes,
            provided: parity_q_out.len(),
        });
    }

    for stripe_idx in 0..num_stripes {
        let p_buf = &mut parity_p_out[stripe_idx];
        let q_buf = &mut parity_q_out[stripe_idx];
        if p_buf.len() != slice_len {
            return Err(FecError::SliceLenMismatch { expected: slice_len, actual: p_buf.len() });
        }
        if q_buf.len() != slice_len {
            return Err(FecError::SliceLenMismatch { expected: slice_len, actual: q_buf.len() });
        }
        p_buf.fill(0);
        q_buf.fill(0);

        let first_slice = stripe_idx * stripe_data_slices;
        let this_k = (total_slices - first_slice).min(stripe_data_slices);

        for local_idx in (0..this_k).rev() {
            let start = (first_slice + local_idx) * slice_len;
            let end = start.saturating_add(slice_len).min(payload.len());
            let present = &payload[start..end];
            let present_len = present.len();

            for ((p_b, q_b), &d_byte) in
                p_buf[..present_len].iter_mut().zip(q_buf[..present_len].iter_mut()).zip(present.iter())
            {
                *p_b ^= d_byte;
                *q_b = gf_mul2(*q_b) ^ d_byte;
            }
            for q_b in &mut q_buf[present_len..slice_len] {
                // Virtual zero padding contributes 0 to P and only multiplies Q by alpha.
                *q_b = gf_mul2(*q_b);
            }
        }
    }

    Ok(num_stripes)
}

/// Recovers up to 2 missing data slices in-place using `present_mask` and available `P`/`Q`
/// parity slices.
///
/// Bit `i` of `present_mask` is `1` when `data_slices[i]` already holds valid received bytes and
/// `0` when `data_slices[i]` is missing and must be reconstructed in-place.
///
/// Returns the number of data slices recovered (`0`, `1`, or `2`).
pub fn fec_recover_missing(
    data_slices: &mut [&mut [u8]],
    present_mask: u64,
    parity_p: Option<&[u8]>,
    parity_q: Option<&[u8]>,
) -> Result<usize, FecError> {
    let k = data_slices.len();
    if k == 0 || k > MAX_STRIPE_DATA_SLICES {
        return Err(FecError::InvalidStripeWidth(k));
    }
    let slice_len = data_slices[0].len();
    if slice_len == 0 {
        return Err(FecError::ZeroSliceLen);
    }
    for slice in data_slices.iter() {
        if slice.len() != slice_len {
            return Err(FecError::SliceLenMismatch { expected: slice_len, actual: slice.len() });
        }
    }
    if let Some(p) = parity_p
        && p.len() != slice_len
    {
        return Err(FecError::SliceLenMismatch { expected: slice_len, actual: p.len() });
    }
    if let Some(q) = parity_q
        && q.len() != slice_len
    {
        return Err(FecError::SliceLenMismatch { expected: slice_len, actual: q.len() });
    }

    let mut missing = [0usize; 3];
    let mut missing_count = 0usize;
    for idx in 0..k {
        if (present_mask & (1u64 << idx)) == 0 {
            if missing_count < missing.len() {
                missing[missing_count] = idx;
            }
            missing_count += 1;
        }
    }

    let parities_available = usize::from(parity_p.is_some()) + usize::from(parity_q.is_some());
    if missing_count == 0 {
        return Ok(0);
    }
    if missing_count > parities_available {
        return Err(FecError::InsufficientSlices { missing: missing_count, parities_available });
    }

    match missing_count {
        1 => {
            let x = missing[0];
            if let Some(p) = parity_p {
                recover_one_via_p(data_slices, x, p, slice_len);
                Ok(1)
            } else if let Some(q) = parity_q {
                recover_one_via_q(data_slices, x, q, slice_len);
                Ok(1)
            } else {
                Err(FecError::InsufficientSlices { missing: 1, parities_available: 0 })
            }
        }
        2 => {
            let (Some(p), Some(q)) = (parity_p, parity_q) else {
                return Err(FecError::InsufficientSlices { missing: 2, parities_available });
            };
            let x = missing[0];
            let y = missing[1];
            recover_two_via_pq(data_slices, x, y, p, q, slice_len)?;
            Ok(2)
        }
        _ => Err(FecError::InsufficientSlices { missing: missing_count, parities_available }),
    }
}

fn recover_one_via_p(data_slices: &mut [&mut [u8]], x: usize, p: &[u8], slice_len: usize) {
    let mut block = [0u8; RECOVERY_BLOCK_BYTES];
    let mut offset = 0usize;
    while offset < slice_len {
        let len = (slice_len - offset).min(RECOVERY_BLOCK_BYTES);
        block[..len].copy_from_slice(&p[offset..offset + len]);
        for (i, slice) in data_slices.iter().enumerate() {
            if i == x {
                continue;
            }
            let src = &slice[offset..offset + len];
            for (dst_b, &src_b) in block[..len].iter_mut().zip(src.iter()) {
                *dst_b ^= src_b;
            }
        }
        data_slices[x][offset..offset + len].copy_from_slice(&block[..len]);
        offset += len;
    }
}

fn recover_one_via_q(data_slices: &mut [&mut [u8]], x: usize, q: &[u8], slice_len: usize) {
    // alpha^x * D_x = Q xor Q_partial => D_x = alpha^(255 - x) * (Q xor Q_partial).
    let inv_alpha_x = GF_EXP[255 - (x % 255)];
    let mut block = [0u8; RECOVERY_BLOCK_BYTES];
    let mut offset = 0usize;
    while offset < slice_len {
        let len = (slice_len - offset).min(RECOVERY_BLOCK_BYTES);
        block[..len].copy_from_slice(&q[offset..offset + len]);
        for (i, slice) in data_slices.iter().enumerate() {
            if i == x {
                continue;
            }
            let alpha_i = gf_exp_index(i);
            let src = &slice[offset..offset + len];
            for (dst_b, &src_b) in block[..len].iter_mut().zip(src.iter()) {
                *dst_b ^= gf_mul(alpha_i, src_b);
            }
        }
        for dst_b in &mut block[..len] {
            *dst_b = gf_mul(inv_alpha_x, *dst_b);
        }
        data_slices[x][offset..offset + len].copy_from_slice(&block[..len]);
        offset += len;
    }
}

fn recover_two_via_pq(
    data_slices: &mut [&mut [u8]],
    x: usize,
    y: usize,
    p: &[u8],
    q: &[u8],
    slice_len: usize,
) -> Result<(), FecError> {
    // S_P = D_x xor D_y
    // S_Q = alpha^x * D_x xor alpha^y * D_y
    // => (alpha^x xor alpha^y) * D_y = alpha^x * S_P xor S_Q
    // => D_y = inv(alpha^x xor alpha^y) * (alpha^x * S_P xor S_Q)
    // => D_x = S_P xor D_y
    let alpha_x = gf_exp_index(x);
    let alpha_y = gf_exp_index(y);
    let inv_delta = gf_inv(alpha_x ^ alpha_y)?;
    let coeff_p = gf_mul(alpha_x, inv_delta);

    let mut sp_block = [0u8; RECOVERY_BLOCK_BYTES];
    let mut sq_block = [0u8; RECOVERY_BLOCK_BYTES];
    let mut dx_block = [0u8; RECOVERY_BLOCK_BYTES];
    let mut dy_block = [0u8; RECOVERY_BLOCK_BYTES];

    let mut offset = 0usize;
    while offset < slice_len {
        let len = (slice_len - offset).min(RECOVERY_BLOCK_BYTES);
        sp_block[..len].copy_from_slice(&p[offset..offset + len]);
        sq_block[..len].copy_from_slice(&q[offset..offset + len]);

        for (i, slice) in data_slices.iter().enumerate() {
            if i == x || i == y {
                continue;
            }
            let alpha_i = gf_exp_index(i);
            let src = &slice[offset..offset + len];
            for ((sp_b, sq_b), &d_byte) in
                sp_block[..len].iter_mut().zip(sq_block[..len].iter_mut()).zip(src.iter())
            {
                *sp_b ^= d_byte;
                *sq_b ^= gf_mul(alpha_i, d_byte);
            }
        }

        for (((&sp, &sq), dx_b), dy_b) in sp_block[..len]
            .iter()
            .zip(sq_block[..len].iter())
            .zip(dx_block[..len].iter_mut())
            .zip(dy_block[..len].iter_mut())
        {
            let dy = gf_mul(coeff_p, sp) ^ gf_mul(inv_delta, sq);
            let dx = sp ^ dy;
            *dx_b = dx;
            *dy_b = dy;
        }

        data_slices[x][offset..offset + len].copy_from_slice(&dx_block[..len]);
        data_slices[y][offset..offset + len].copy_from_slice(&dy_block[..len]);
        offset += len;
    }

    Ok(())
}

/// Contiguous-buffer counterpart to [`fec_recover_missing`]: recovers up to 2 missing slices
/// in-place inside a flat stripe buffer `stripe_buf` of length `stripe_data_slices * slice_len`.
///
/// Slice `i` occupies `stripe_buf[i * slice_len .. (i + 1) * slice_len]`. Returns the number of
/// slices reconstructed (`0`, `1`, or `2`).
pub fn fec_recover_contiguous(
    stripe_buf: &mut [u8],
    slice_len: usize,
    stripe_data_slices: usize,
    present_mask: u64,
    parity_p: Option<&[u8]>,
    parity_q: Option<&[u8]>,
) -> Result<usize, FecError> {
    if stripe_data_slices == 0 || stripe_data_slices > MAX_STRIPE_DATA_SLICES {
        return Err(FecError::InvalidStripeWidth(stripe_data_slices));
    }
    if slice_len == 0 {
        return Err(FecError::ZeroSliceLen);
    }
    let expected_total = stripe_data_slices
        .checked_mul(slice_len)
        .ok_or(FecError::InvalidStripeWidth(stripe_data_slices))?;
    if stripe_buf.len() != expected_total {
        return Err(FecError::SliceLenMismatch {
            expected: expected_total,
            actual: stripe_buf.len(),
        });
    }
    if let Some(p) = parity_p
        && p.len() != slice_len
    {
        return Err(FecError::SliceLenMismatch { expected: slice_len, actual: p.len() });
    }
    if let Some(q) = parity_q
        && q.len() != slice_len
    {
        return Err(FecError::SliceLenMismatch { expected: slice_len, actual: q.len() });
    }

    let mut missing = [0usize; 3];
    let mut missing_count = 0usize;
    for idx in 0..stripe_data_slices {
        if (present_mask & (1u64 << idx)) == 0 {
            if missing_count < missing.len() {
                missing[missing_count] = idx;
            }
            missing_count += 1;
        }
    }

    let parities_available = usize::from(parity_p.is_some()) + usize::from(parity_q.is_some());
    if missing_count == 0 {
        return Ok(0);
    }
    if missing_count > parities_available {
        return Err(FecError::InsufficientSlices { missing: missing_count, parities_available });
    }

    match missing_count {
        1 => {
            let x = missing[0];
            if let Some(p) = parity_p {
                recover_one_contiguous_p(stripe_buf, slice_len, stripe_data_slices, x, p);
                Ok(1)
            } else if let Some(q) = parity_q {
                recover_one_contiguous_q(stripe_buf, slice_len, stripe_data_slices, x, q);
                Ok(1)
            } else {
                Err(FecError::InsufficientSlices { missing: 1, parities_available: 0 })
            }
        }
        2 => {
            let (Some(p), Some(q)) = (parity_p, parity_q) else {
                return Err(FecError::InsufficientSlices { missing: 2, parities_available });
            };
            recover_two_contiguous_pq(
                stripe_buf,
                slice_len,
                stripe_data_slices,
                missing[0],
                missing[1],
                p,
                q,
            )?;
            Ok(2)
        }
        _ => Err(FecError::InsufficientSlices { missing: missing_count, parities_available }),
    }
}

fn recover_one_contiguous_p(
    stripe_buf: &mut [u8],
    slice_len: usize,
    k: usize,
    x: usize,
    p: &[u8],
) {
    let mut block = [0u8; RECOVERY_BLOCK_BYTES];
    let mut offset = 0usize;
    while offset < slice_len {
        let len = (slice_len - offset).min(RECOVERY_BLOCK_BYTES);
        block[..len].copy_from_slice(&p[offset..offset + len]);
        for i in 0..k {
            if i == x {
                continue;
            }
            let base = i * slice_len + offset;
            let src = &stripe_buf[base..base + len];
            for (dst_b, &src_b) in block[..len].iter_mut().zip(src.iter()) {
                *dst_b ^= src_b;
            }
        }
        let dst_base = x * slice_len + offset;
        stripe_buf[dst_base..dst_base + len].copy_from_slice(&block[..len]);
        offset += len;
    }
}

fn recover_one_contiguous_q(
    stripe_buf: &mut [u8],
    slice_len: usize,
    k: usize,
    x: usize,
    q: &[u8],
) {
    let inv_alpha_x = GF_EXP[255 - (x % 255)];
    let mut block = [0u8; RECOVERY_BLOCK_BYTES];
    let mut offset = 0usize;
    while offset < slice_len {
        let len = (slice_len - offset).min(RECOVERY_BLOCK_BYTES);
        block[..len].copy_from_slice(&q[offset..offset + len]);
        for i in 0..k {
            if i == x {
                continue;
            }
            let alpha_i = gf_exp_index(i);
            let base = i * slice_len + offset;
            let src = &stripe_buf[base..base + len];
            for (dst_b, &src_b) in block[..len].iter_mut().zip(src.iter()) {
                *dst_b ^= gf_mul(alpha_i, src_b);
            }
        }
        for dst_b in &mut block[..len] {
            *dst_b = gf_mul(inv_alpha_x, *dst_b);
        }
        let dst_base = x * slice_len + offset;
        stripe_buf[dst_base..dst_base + len].copy_from_slice(&block[..len]);
        offset += len;
    }
}

fn recover_two_contiguous_pq(
    stripe_buf: &mut [u8],
    slice_len: usize,
    k: usize,
    x: usize,
    y: usize,
    p: &[u8],
    q: &[u8],
) -> Result<(), FecError> {
    let alpha_x = gf_exp_index(x);
    let alpha_y = gf_exp_index(y);
    let inv_delta = gf_inv(alpha_x ^ alpha_y)?;
    let coeff_p = gf_mul(alpha_x, inv_delta);

    let mut sp_block = [0u8; RECOVERY_BLOCK_BYTES];
    let mut sq_block = [0u8; RECOVERY_BLOCK_BYTES];
    let mut dx_block = [0u8; RECOVERY_BLOCK_BYTES];
    let mut dy_block = [0u8; RECOVERY_BLOCK_BYTES];

    let mut offset = 0usize;
    while offset < slice_len {
        let len = (slice_len - offset).min(RECOVERY_BLOCK_BYTES);
        sp_block[..len].copy_from_slice(&p[offset..offset + len]);
        sq_block[..len].copy_from_slice(&q[offset..offset + len]);

        for i in 0..k {
            if i == x || i == y {
                continue;
            }
            let alpha_i = gf_exp_index(i);
            let base = i * slice_len + offset;
            let src = &stripe_buf[base..base + len];
            for ((sp_b, sq_b), &d_byte) in
                sp_block[..len].iter_mut().zip(sq_block[..len].iter_mut()).zip(src.iter())
            {
                *sp_b ^= d_byte;
                *sq_b ^= gf_mul(alpha_i, d_byte);
            }
        }

        for (((&sp, &sq), dx_b), dy_b) in sp_block[..len]
            .iter()
            .zip(sq_block[..len].iter())
            .zip(dx_block[..len].iter_mut())
            .zip(dy_block[..len].iter_mut())
        {
            let dy = gf_mul(coeff_p, sp) ^ gf_mul(inv_delta, sq);
            let dx = sp ^ dy;
            *dx_b = dx;
            *dy_b = dy;
        }

        let x_base = x * slice_len + offset;
        let y_base = y * slice_len + offset;
        stripe_buf[x_base..x_base + len].copy_from_slice(&dx_block[..len]);
        stripe_buf[y_base..y_base + len].copy_from_slice(&dy_block[..len]);
        offset += len;
    }

    Ok(())
}
