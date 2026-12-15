//! Mach-O regular unwind pages for Rust records without native C image support.
//! Rust personalities and LSDAs are encoded in DWARF FDEs; these index rows use
//! either compact frame encodings or DWARF offsets and have no personality cells.

use blaze_own::{Alloc, cap::Vec};
use crate::error::ExportError;

#[derive(Clone, Copy)]
pub(crate) struct Row {
    pub start: u64,
    pub length: u32,
    pub encoding: u32,
    pub personality: Option<u64>,
    pub lsda: Option<u64>,
}

const PAGE_ENTRIES: usize = 511;
const PAGE_LEN: usize = 8 + 8 * PAGE_ENTRIES;

fn off32(at: u64) -> Result<u32, ExportError> {
    u32::try_from(at).map_err(|cause| ExportError::Integer { what: "Mach-O unwind index offset past 4 GiB", len: at, cause })
}

fn shape(rows: &[Row]) -> Result<(usize, u32), ExportError> {
    let mut entries = 0usize;
    let mut previous = None;
    let mut end = 0u32;
    for row in rows {
        let start = off32(row.start)?;
        let next_end = off32(row.start.checked_add(u64::from(row.length))
            .ok_or(ExportError::UnwindIndex { what: "function end overflow", at: row.start })?)?;
        if let Some(prev_start) = previous {
            if start <= prev_start || start < end {
                return Err(ExportError::UnwindIndex { what: "unsorted or overlapping functions", at: row.start });
            }
            entries += usize::from(start > end);
        }
        if row.personality.is_some() || row.lsda.is_some() {
            return Err(ExportError::UnwindIndex { what: "Rust index row must use DWARF for personality and LSDA", at: row.start });
        }
        entries += 1;
        previous = Some(start);
        end = next_end;
    }
    Ok((entries, end))
}

fn entries(rows: &[Row]) -> impl Iterator<Item = (u64, u32)> + '_ {
    rows.iter().enumerate().flat_map(|(i, row)| {
        let gap = rows.get(i.wrapping_sub(1)).and_then(|prev| {
            let end = prev.start + u64::from(prev.length);
            (end < row.start).then_some((end, 0))
        });
        gap.into_iter().chain(core::iter::once((row.start, row.encoding & !0x7000_0000)))
    })
}

pub(crate) fn unwind_info_len(rows: &[Row]) -> Result<usize, ExportError> {
    let (n, _) = shape(rows)?;
    let pages = n.div_ceil(PAGE_ENTRIES);
    let len = 28usize.checked_add(12usize.checked_mul(pages + 1)
        .ok_or(ExportError::UnwindIndex { what: "index size overflow", at: u64::MAX })?)
        .and_then(|base| base.checked_add(8usize.checked_mul(pages)?))
        .and_then(|base| base.checked_add(8usize.checked_mul(n)?))
        .ok_or(ExportError::UnwindIndex { what: "index size overflow", at: u64::MAX })?;
    off32(u64::try_from(len).unwrap_or(u64::MAX))?;
    Ok(len)
}

pub(crate) fn unwind_info(rows: &[Row], out: &mut Vec<u8>) -> Result<(), ExportError> using alloc: Alloc<'_> {
    let (n, end) = shape(rows)?;
    let _len = unwind_info_len(rows)?;
    let pages = n.div_ceil(PAGE_ENTRIES);
    let base = 28 + 12 * (pages + 1);
    let put = |out: &mut Vec<u8>, n: u32| {
        with alloc = alloc { out.extend_from_slice(&n.to_le_bytes()); }
    };
    for value in [1, 28, 0, 28, 0, 28, (pages + 1) as u32] { put(out, value); }
    for (k, (start, _)) in entries(rows).enumerate() {
        if k % PAGE_ENTRIES == 0 {
            put(out, off32(start)?);
            put(out, (base + (k / PAGE_ENTRIES) * PAGE_LEN) as u32);
            put(out, base as u32);
        }
    }
    for value in [end, 0, base as u32] { put(out, value); }
    for (k, (start, encoding)) in entries(rows).enumerate() {
        if k % PAGE_ENTRIES == 0 {
            put(out, 2);
            out.extend_from_slice(&8u16.to_le_bytes());
            out.extend_from_slice(&((n - k).min(PAGE_ENTRIES) as u16).to_le_bytes());
        }
        put(out, off32(start)?);
        put(out, encoding);
    }
    Ok(())
}
