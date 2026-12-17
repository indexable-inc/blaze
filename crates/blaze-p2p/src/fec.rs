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

// Round up without overflowing even for a full-width payload length.
#[inline]
#[blaze::pure]
pub(crate) fn ceil_div(n: usize, d: usize) -> usize {
    match n.checked_div(d) {
        Some(whole) => whole + usize::from(n % d != 0),
        None => usize::MAX, // No finite number of zero-width slices suffices.
    }
}

const fn build_gf_tables() -> ([u8; 512], [u8; 256]) {
    let mut exp = [0u8; 512];
    let mut log = [0u8; 256];
    // Repeat the 255-element cycle so products need no runtime reduction.
    let mut powers: &mut [u8] = &mut exp;
    let mut x = 1;
    while let [slot, rest @ ..] = powers {
        *slot = x;
        x = gf_mul2(x);
        powers = rest;
    }
    // Invert the first cycle at compile time. Zero has no logarithm.
    let mut logs: &mut [u8] = &mut log;
    let mut value = 0u8;
    while let [slot, rest @ ..] = logs {
        let mut power = 0u8;
        let mut element = 1;
        while value != 0 && element != value {
            element = gf_mul2(element);
            power += 1;
        }
        *slot = power;
        logs = rest;
        value = value.wrapping_add(1);
    }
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
    gf_exp_index(usize::from(power))
}

#[inline]
fn gf_log(value: u8) -> usize {
    // Every byte has a slot, including the zero sentinel.
    usize::from(GF_LOG.get(usize::from(value)).copied().unwrap_or(0))
}

/// Multiplication in $GF(2^8)$ modulo `0x11d`.
#[inline]
#[must_use]
pub fn gf_mul(a: u8, b: u8) -> u8 {
    if a == 0 || b == 0 {
        return 0;
    }
    gf_exp_index(gf_log(a) + gf_log(b))
}

/// Multiplicative inverse in $GF(2^8)^\times$.
#[inline]
pub fn gf_inv(a: u8) -> Result<u8, FecError> {
    if a == 0 {
        return Err(FecError::DivisionByZero);
    }
    Ok(gf_exp_index(255 - gf_log(a)))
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
    Ok(gf_exp_index(gf_log(a) + 255 - gf_log(b)))
}

#[inline]
fn gf_exp_index(index: usize) -> u8 {
    // Log sums and differences fit in the repeated cycle. Reduce larger powers.
    let power = if index < GF_EXP.len() { index } else { index % 255 };
    GF_EXP.get(power).copied().unwrap_or(1)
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
    if k > MAX_STRIPE_DATA_SLICES {
        return Err(FecError::InvalidStripeWidth(k));
    }
    let slice_len = data_slices.first().ok_or(FecError::InvalidStripeWidth(k))?.len();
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

    let total_slices = ceil_div(payload.len(), slice_len);
    let num_stripes = ceil_div(total_slices, stripe_data_slices);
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

    // Validate every destination before modifying the first stripe.
    for (p_buf, q_buf) in parity_p_out.iter().zip(parity_q_out.iter()).take(num_stripes) {
        if p_buf.len() != slice_len {
            return Err(FecError::SliceLenMismatch { expected: slice_len, actual: p_buf.len() });
        }
        if q_buf.len() != slice_len {
            return Err(FecError::SliceLenMismatch { expected: slice_len, actual: q_buf.len() });
        }
    }

    // If a whole stripe exceeds usize, the entire payload fits in the first stripe.
    let stripe_bytes = slice_len.saturating_mul(stripe_data_slices);
    let destinations = parity_p_out.iter_mut().zip(parity_q_out.iter_mut());
    for (stripe, (p_buf, q_buf)) in payload.chunks(stripe_bytes).zip(destinations) {
        p_buf.fill(0);
        q_buf.fill(0);

        for present in stripe.chunks(slice_len).rev() {
            let present_len = present.len();

            for ((p_b, q_b), &d_byte) in
                p_buf.iter_mut().zip(q_buf.iter_mut()).zip(present.iter())
            {
                *p_b ^= d_byte;
                *q_b = gf_mul2(*q_b) ^ d_byte;
            }
            for q_b in q_buf.iter_mut().skip(present_len) {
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
/// Bit `i` of `present_mask` is `1` when slice `i` already holds valid received bytes and
/// `0` when that slice is missing and must be reconstructed in-place.
///
/// Returns the number of data slices recovered (`0`, `1`, or `2`). Erasure
/// recovery does not authenticate data. Verify the signed digest before delivery.
pub fn fec_recover_missing(
    data_slices: &mut [&mut [u8]],
    present_mask: u64,
    parity_p: Option<&[u8]>,
    parity_q: Option<&[u8]>,
) -> Result<usize, FecError> {
    let k = data_slices.len();
    if k > MAX_STRIPE_DATA_SLICES {
        return Err(FecError::InvalidStripeWidth(k));
    }
    let slice_len = data_slices.first().ok_or(FecError::InvalidStripeWidth(k))?.len();
    if slice_len == 0 {
        return Err(FecError::ZeroSliceLen);
    }
    for slice in data_slices.iter() {
        if slice.len() != slice_len {
            return Err(FecError::SliceLenMismatch { expected: slice_len, actual: slice.len() });
        }
    }
    for parity in [parity_p, parity_q].into_iter().flatten() {
        if parity.len() != slice_len {
            return Err(FecError::SliceLenMismatch { expected: slice_len, actual: parity.len() });
        }
    }

    let mut missing = (0..k).filter(|&i| present_mask & (1u64 << i) == 0);
    let Some(x) = missing.next() else {
        return Ok(0);
    };
    let y = missing.next();
    let missing_count = 1 + usize::from(y.is_some()) + missing.count();
    let parities_available = usize::from(parity_p.is_some()) + usize::from(parity_q.is_some());
    let insufficient = FecError::InsufficientSlices { missing: missing_count, parities_available };
    if missing_count > parities_available {
        return Err(insufficient);
    }

    if let Some(y) = y {
        let p = parity_p.ok_or(insufficient)?;
        let q = parity_q.ok_or(insufficient)?;
        recover_two_via_pq(data_slices, x, y, p, q)?;
    } else if let Some(p) = parity_p {
        recover_one(data_slices, x, p, None)?;
    } else {
        let q = parity_q.ok_or(insufficient)?;
        recover_one(data_slices, x, q, Some(gf_inv(gf_exp_index(x))?))?;
    }
    Ok(missing_count)
}

fn write_block(
    slices: &mut [&mut [u8]],
    index: usize,
    offset: usize,
    bytes: &[u8],
) -> Result<(), FecError> {
    let k = slices.len();
    let dst = slices.get_mut(index).ok_or(FecError::InvalidStripeWidth(k))?;
    let actual = dst.len();
    let end = offset + bytes.len();
    dst.get_mut(offset..end)
        .ok_or(FecError::SliceLenMismatch { expected: end, actual })?
        .copy_from_slice(bytes);
    Ok(())
}

// P uses unit weights. With only Q available, divide the residual by alpha^x.
fn recover_one(
    data_slices: &mut [&mut [u8]],
    x: usize,
    parity: &[u8],
    inverse_q_weight: Option<u8>,
) -> Result<(), FecError> {
    let mut scratch = [0u8; RECOVERY_BLOCK_BYTES];
    let mut offset = 0;
    for chunk in parity.chunks(RECOVERY_BLOCK_BYTES) {
        let end = offset + chunk.len();
        let block = scratch.get_mut(..chunk.len()).ok_or(FecError::SliceLenMismatch {
            expected: chunk.len(),
            actual: RECOVERY_BLOCK_BYTES,
        })?;
        block.copy_from_slice(chunk);
        for (i, slice) in data_slices.iter().enumerate() {
            if i == x {
                continue;
            }
            let src = slice.get(offset..end).ok_or(FecError::SliceLenMismatch {
                expected: parity.len(),
                actual: slice.len(),
            })?;
            if inverse_q_weight.is_some() {
                let weight = gf_exp_index(i);
                for (dst, &byte) in block.iter_mut().zip(src) {
                    *dst ^= gf_mul(weight, byte);
                }
            } else {
                for (dst, &byte) in block.iter_mut().zip(src) {
                    *dst ^= byte;
                }
            }
        }
        if let Some(weight) = inverse_q_weight {
            for byte in block.iter_mut() {
                *byte = gf_mul(weight, *byte);
            }
        }
        write_block(data_slices, x, offset, block)?;
        offset = end;
    }
    Ok(())
}

fn recover_two_via_pq(
    data_slices: &mut [&mut [u8]],
    x: usize,
    y: usize,
    p: &[u8],
    q: &[u8],
) -> Result<(), FecError> {
    // S_P = D_x xor D_y
    // S_Q = alpha^x * D_x xor alpha^y * D_y
    // => D_y = inv(alpha^x xor alpha^y) * (alpha^x * S_P xor S_Q)
    // => D_x = S_P xor D_y
    let alpha_x = gf_exp_index(x);
    let alpha_y = gf_exp_index(y);
    let inv_delta = gf_inv(alpha_x ^ alpha_y)?;
    let coeff_p = gf_mul(alpha_x, inv_delta);

    let mut sp_block = [0u8; RECOVERY_BLOCK_BYTES];
    let mut sq_block = [0u8; RECOVERY_BLOCK_BYTES];
    let mut offset = 0;
    for (pc, qc) in p.chunks(RECOVERY_BLOCK_BYTES).zip(q.chunks(RECOVERY_BLOCK_BYTES)) {
        let end = offset + pc.len();
        let error = FecError::SliceLenMismatch { expected: pc.len(), actual: RECOVERY_BLOCK_BYTES };
        let sp = sp_block.get_mut(..pc.len()).ok_or(error)?;
        let sq = sq_block.get_mut(..qc.len()).ok_or(error)?;
        sp.copy_from_slice(pc);
        sq.copy_from_slice(qc);
        for (i, slice) in data_slices.iter().enumerate() {
            if i == x || i == y {
                continue;
            }
            let alpha_i = gf_exp_index(i);
            let src = slice.get(offset..end).ok_or(FecError::SliceLenMismatch {
                expected: p.len(),
                actual: slice.len(),
            })?;
            for ((sp_b, sq_b), &d_byte) in sp.iter_mut().zip(sq.iter_mut()).zip(src) {
                *sp_b ^= d_byte;
                *sq_b ^= gf_mul(alpha_i, d_byte);
            }
        }

        // Reuse the syndrome buffers for the two recovered blocks.
        for (dx, dy) in sp.iter_mut().zip(sq.iter_mut()) {
            *dy = gf_mul(coeff_p, *dx) ^ gf_mul(inv_delta, *dy);
            *dx ^= *dy;
        }
        write_block(data_slices, x, offset, sp)?;
        write_block(data_slices, y, offset, sq)?;
        offset = end;
    }
    Ok(())
}

/// Contiguous-buffer counterpart to [`fec_recover_missing`]: recovers up to 2 missing slices
/// in-place inside a flat stripe buffer `stripe_buf` of length `stripe_data_slices * slice_len`.
///
/// Slice `i` starts at byte `i * slice_len` of `stripe_buf`. Returns the number of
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

    // The checked product guarantees exactly one disjoint chunk per slice.
    let mut slices = [(); MAX_STRIPE_DATA_SLICES].map(|_| <&mut [u8]>::default());
    let stripe = slices
        .get_mut(..stripe_data_slices)
        .ok_or(FecError::InvalidStripeWidth(stripe_data_slices))?;
    for (dst, chunk) in stripe.iter_mut().zip(stripe_buf.chunks_exact_mut(slice_len)) {
        *dst = chunk;
    }
    fec_recover_missing(stripe, present_mask, parity_p, parity_q)
}
