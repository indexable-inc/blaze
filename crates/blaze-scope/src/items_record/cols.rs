//! Columnar encoding helpers for [`super::ItemsRecord`] tables over [`blaze_columns::enc`]
//! and single-allocation [`blaze_own::cap::Soa`] column buffers (one `len`, one `capacity`, one
//! backing block per table).
//!
//! Each columnar section starts with a fixed `[u32; K]` directory of sub-column byte lengths,
//! followed by any fixed-width sorted key array (`count * 32` bytes) and the `K` encoded
//! sub-columns end to end. A sub-column whose values are all equal to its default is omitted
//! (length 0), so small crates and sparse fields pay zero bytes.

use blaze_columns::enc::{EncError, IdView, IntPolicy, IntView, encode_ids, encode_ints};
use blaze_own::Alloc;
use blaze_surface::RecordBytes;

use super::{ItemsRecordError, u32_of};

static ZERO_ID: [u8; 32] = [0u8; 32];

/// Proven worst-case byte length written by [`encode_opt_u64`] (`IntPolicy::CONSTANT`,
/// `DictUse::Never`): 5-byte header + 24-byte directory entry per 1,024-row block + at most
/// 8 bytes per row (`Scheme::For` at 64-bit width, which the chooser never exceeds) + 8-byte
/// trailing pad (`blaze_columns::enc::ints`).
pub(super) fn int_col_bound(rows: usize) -> usize {
    if rows == 0 {
        return 0;
    }
    const BLOCK: usize = 1024;
    const ENTRY: usize = 24;
    const PAD: usize = 8;
    5usize
        .saturating_add(rows.div_ceil(BLOCK).saturating_mul(ENTRY))
        .saturating_add(rows.saturating_mul(8))
        .saturating_add(PAD)
}

/// Proven worst-case byte length written by [`encode_opt_id`]: 6-byte header (`KIND_IDS`, width
/// 32, distinct count) + at most `32 * rows` bytes for the ID table (when every row is distinct)
/// + [`int_col_bound`] for the encoded codes column (`blaze_columns::enc::ids`).
pub(super) fn id_col_bound(rows: usize) -> usize {
    if rows == 0 {
        return 0;
    }
    6usize
        .saturating_add(rows.saturating_mul(32))
        .saturating_add(int_col_bound(rows))
}

// Tuple order is wire column order. Destructure each Soa::columns() once at the encoder.
pub(super) type ItemCol = (u64, u64, u64, u64, u64, u64, u64, u64, u64, u64, u64, u64);
pub(super) type MemberCol = (u64, u64, u64, u64, u64, u64);
pub(super) type ImplCol = (u64, u64, u64, u64, u64, u64, u64, [u8; 32], [u8; 32]);
pub(super) type BucketCol = (u64, [u8; 32], [u8; 32], u64);
pub(super) type VariantCol = ([u8; 32], u64);

fn map_enc(err: EncError, what: &'static str) -> ItemsRecordError {
    match err {
        EncError::TooLong { .. } | EncError::Alloc(_) => ItemsRecordError::TooBig { what },
        EncError::Corrupt { at, .. } | EncError::Buffer { index: at, .. } => ItemsRecordError::Short { what, at },
    }
}

/// Appends an optional integer column: 0 bytes when every value equals `default`, else a
/// constant-time [`IntView`] column under [`IntPolicy::CONSTANT`].
pub(super) fn encode_opt_u64(
    values: &[u64],
    default: u64,
    what: &'static str,
    alloc: Alloc<'_>,
    scratch: &mut blaze_own::Vec<u8, Alloc<'_>>,
    out: &mut RecordBytes<'_>,
) -> Result<u32, ItemsRecordError> {
    if values.iter().all(|&v| v == default) {
        return Ok(0);
    }
    scratch.clear();
    let choice = encode_ints(values, IntPolicy::CONSTANT, alloc, scratch).map_err(|e| map_enc(e, what))?;
    out.extend_from_slice(scratch.as_slice());
    u32_of(choice.bytes, what)
}

/// Appends an optional 32-byte ID column: 0 bytes when every row is zero, else a deduplicated
/// [`IdView`] column.
pub(super) fn encode_opt_id(
    rows: &[[u8; 32]],
    what: &'static str,
    alloc: Alloc<'_>,
    scratch: &mut blaze_own::Vec<u8, Alloc<'_>>,
    out: &mut RecordBytes<'_>,
) -> Result<u32, ItemsRecordError> {
    if rows.iter().all(|r| *r == ZERO_ID) {
        return Ok(0);
    }
    scratch.clear();
    let written = encode_ids::<32>(rows, alloc, scratch).map_err(|e| map_enc(e, what))?;
    out.extend_from_slice(scratch.as_slice());
    u32_of(written, what)
}

/// Writes the `[u32; K]` sub-column byte-length directory at `dir_at` of `out`.
pub(super) fn patch_dir<const K: usize>(out: &mut RecordBytes<'_>, dir_at: usize, lens: [u32; K]) {
    for (i, len) in lens.into_iter().enumerate() {
        let pos = dir_at + i * 4;
        if let Some(dst) = out.get_mut(pos..pos + 4) {
            dst.copy_from_slice(&len.to_le_bytes());
        }
    }
}

/// Slices a columnar section starting at `base` of `bytes`: `[u32; K]` directory, optional
/// `keys_bytes` slice immediately after it, and the `K` sub-column byte slices.
pub(super) fn read_dir<'a, const K: usize>(
    bytes: &'a [u8],
    base: usize,
    keys_bytes: usize,
    what: &'static str,
) -> Result<(&'a [u8], [&'a [u8]; K]), ItemsRecordError> {
    let dir_bytes = K * 4;
    let Some(dir_end) = base.checked_add(dir_bytes) else {
        return Err(ItemsRecordError::Short { what, at: base });
    };
    let Some(dir) = bytes.get(base..dir_end) else {
        return Err(ItemsRecordError::Short { what, at: base });
    };
    let mut lens = [0usize; K];
    for (i, slot) in lens.iter_mut().enumerate() {
        let Some(chunk) = dir.get(i * 4..i * 4 + 4).and_then(<[u8]>::first_chunk::<4>) else {
            return Err(ItemsRecordError::Short { what, at: base + i * 4 });
        };
        let Ok(len) = usize::try_from(u32::from_le_bytes(*chunk)) else {
            return Err(ItemsRecordError::Short { what, at: base + i * 4 });
        };
        *slot = len;
    }
    let Some(keys_end) = dir_end.checked_add(keys_bytes) else {
        return Err(ItemsRecordError::Short { what, at: dir_end });
    };
    let Some(keys) = bytes.get(dir_end..keys_end) else {
        return Err(ItemsRecordError::Short { what, at: dir_end });
    };
    let mut cols: [&'a [u8]; K] = [&[]; K];
    let mut pos = keys_end;
    for (slot, len) in cols.iter_mut().zip(lens) {
        let Some(end) = pos.checked_add(len) else {
            return Err(ItemsRecordError::Short { what, at: pos });
        };
        let Some(slice) = bytes.get(pos..end) else {
            return Err(ItemsRecordError::Short { what, at: pos });
        };
        *slot = slice;
        pos = end;
    }
    Ok((keys, cols))
}

/// An optional constant-time integer column checked once on open.
#[derive(Clone, Copy, Debug)]
pub(super) struct OptInt<'a> {
    view: Option<IntView<'a>>,
    default: u64,
}

impl<'a> OptInt<'a> {
    pub(super) const fn empty(default: u64) -> Self {
        OptInt { view: None, default }
    }

    pub(super) fn open(bytes: &'a [u8], min_len: usize, default: u64, what: &'static str, at: usize) -> Result<Self, ItemsRecordError> {
        if bytes.is_empty() {
            return Ok(OptInt { view: None, default });
        }
        let view = IntView::open(bytes).map_err(|_| ItemsRecordError::Short { what, at })?;
        if view.len() < min_len {
            return Err(ItemsRecordError::Short { what, at });
        }
        Ok(OptInt { view: Some(view), default })
    }

    #[inline]
    pub(super) fn get(&self, i: usize) -> u64 {
        match self.view {
            Some(view) => view.get(i),
            None => self.default,
        }
    }

    #[inline]
    pub(super) fn get_u32(&self, i: usize) -> u32 {
        u32::try_from(self.get(i)).unwrap_or(u32::MAX)
    }
}

/// An optional 32-byte ID dictionary column checked once on open.
#[derive(Clone, Copy, Debug)]
pub(super) struct OptId<'a> {
    view: Option<IdView<'a, 32>>,
}

impl<'a> OptId<'a> {
    pub(super) const fn empty() -> Self {
        OptId { view: None }
    }

    pub(super) fn open(bytes: &'a [u8], min_len: usize, what: &'static str, at: usize) -> Result<Self, ItemsRecordError> {
        if bytes.is_empty() {
            return Ok(OptId { view: None });
        }
        let view = IdView::<32>::open(bytes).map_err(|_| ItemsRecordError::Short { what, at })?;
        if view.len() < min_len {
            return Err(ItemsRecordError::Short { what, at });
        }
        Ok(OptId { view: Some(view) })
    }

    #[inline]
    pub(super) fn get(&self, i: usize) -> &'a [u8; 32] {
        match self.view {
            Some(view) => view.get(i),
            None => &ZERO_ID,
        }
    }
}
