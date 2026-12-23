//! A condition's portable form: what a record holds, so two builders write equal bytes (rule 25)
//! and another task's arena can take it back.
//!
//! Little-endian: `root: u32`, `rows: u32`, then `rows` rows of `key: u64, low: u32, high: u32`,
//! 16 bytes each. A reference is `row << 1 | complemented`, rows counting from 1 and 0 the
//! constant true, so `0` is true and `1` false. The rows are the diagram's nodes in its one
//! canonical order: a depth-first walk from the root, low edge first, each node after its
//! children; the root is the last row. A variable is named by its [`VarKey`](crate::VarKey),
//! never its place in a request.
//!
//! [`import`] re-interns the rows into the task's arena and refuses, by row, anything that is
//! not exactly what [`export`] writes: a reference past the rows before it, an unknown key, a
//! child at or before its parent's variable, equal edges, a complemented high edge, a repeated
//! row, rows out of the canonical order or unreachable. So a record's bytes are canonical, and
//! equal conditions are equal bytes.

#![blaze::sans_io]

use blaze_int::{Int, idx};
use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, AllocFailure, Arena, DropWith, LinearGuard, planted::Planted};

use crate::bdd::{Bdd, Cond, PlantedBdd, Var};
use crate::error::{CondError, ImportError};
use crate::plant::CondPlant;
use crate::space::{Space, VarKey};

/// Bytes of the header.
pub const HEADER: usize = 8;
/// Bytes of one row.
pub const ROW: usize = 16;

/// Writes `cond`'s portable form into `out` (cleared first). Reserved exactly before the first
/// byte, so the writes below never grow it.
pub fn export<'a>(
    arena: Arena<'a>,
    bdd: &mut PlantedBdd<'a, impl Planted<CondPlant>>,
    space: &Space<'_>,
    cond: Cond,
    out: &mut CompactVec<u8>,
) -> Result<(), CondError> using alloc: Alloc<'_> {
    out.clear();
    bdd.post_order(arena, cond)?;
    let rows = bdd.order.len();
    let bytes = rows.checked_mul(ROW).and_then(|n| n.checked_add(HEADER))
        .ok_or(AllocFailure::CapacityOverflow { what: "portable condition", len: rows, additional: HEADER })?;
    out.try_reserve_exact(bytes)?;
    out.try_extend_from_slice(&bdd.slot_ref(cond)?.to_le_bytes())?;
    out.try_extend_from_slice(&rows.narrow_or_stop::<u32>().to_le_bytes())?;
    for &n in bdd.order.iter() {
        let (var, low, high) = bdd.node_of(n)?;
        if usize::from(var) >= space.len() {
            out.clear();
            return Err(CondError::UnknownVar { var, vars: space.len().narrow_or_stop::<u16>() });
        }
        out.try_extend_from_slice(&space.key(Var::new(var)).0.to_le_bytes())?;
        out.try_extend_from_slice(&bdd.slot_ref(low)?.to_le_bytes())?;
        out.try_extend_from_slice(&bdd.slot_ref(high)?.to_le_bytes())?;
    }
    Ok(())
}

fn u32_at(bytes: &[u8], at: usize) -> Option<u32> {
    let &[a, b, c, d, ..] = bytes.get(at..)? else { return None };
    Some(u32::from_le_bytes([a, b, c, d]))
}

/// Takes a portable form back into `bdd`, whose variables are `space`'s.
pub fn import<'a>(
    arena: Arena<'a>,
    bdd: &mut PlantedBdd<'a, impl Planted<CondPlant>>,
    space: &Space<'_>,
    bytes: &[u8],
) -> Result<Cond, ImportError> {
    let len = bytes.len();
    let bad_len = ImportError::Length { len };
    let header = bytes.get(..HEADER).ok_or(bad_len)?;
    let data = bytes.get(HEADER..).ok_or(bad_len)?;
    let records = data.chunks_exact(ROW);
    let rows = records.len();
    let root = u32_at(header, 0).ok_or(bad_len)?;
    if !records.remainder().is_empty() || idx(u32_at(header, 4).ok_or(bad_len)?) != rows {
        return Err(bad_len);
    }
    let Ok(rows32) = u32::try_from(rows) else { return Err(ImportError::Length { len }) };
    if root >> 1 != rows32 {
        return Err(ImportError::NotCanonical { row: rows32 });
    }
    // Each row's condition and variable; index 0 is the constant.
    // Avoid allocating for an entire record before checking its first row.
    let alloc = arena.alloc();
    let mut made = LinearGuard::new(
        with alloc = alloc { CompactVec::<(Cond, u16)>::try_with_capacity(rows.min(256) + 1).map_err(CondError::from)? },
        move |v: CompactVec<(Cond, u16)>| v.drop_with(alloc),
    );
    with alloc = alloc { made.try_push((Cond::TRUE, u16::MAX)).map_err(|r| CondError::Alloc(r.why))? };
    for (i, record) in (1..=rows32).zip(records) {
        let &[a, b, c, d, e, f, g, h, ..] = record else { return Err(bad_len) };
        let key = u64::from_le_bytes([a, b, c, d, e, f, g, h]);
        let (low, high) = (u32_at(record, 8).ok_or(bad_len)?, u32_at(record, 12).ok_or(bad_len)?);
        for r in [low, high] {
            if r >> 1 >= i {
                return Err(ImportError::Bounds { row: i, refers: r >> 1 });
            }
        }
        if high & 1 == 1 {
            return Err(ImportError::Complemented { row: i });
        }
        if low == high {
            return Err(ImportError::Redundant { row: i });
        }
        let Some(var) = space.by_key(VarKey(key)) else { return Err(ImportError::UnknownVariable { row: i, key }) };
        let &(lc, lv) = made.get(idx(low >> 1)).ok_or(ImportError::Bounds { row: i, refers: low >> 1 })?;
        let &(hc, hv) = made.get(idx(high >> 1)).ok_or(ImportError::Bounds { row: i, refers: high >> 1 })?;
        if lv <= var.index() || hv <= var.index() {
            return Err(ImportError::Order { row: i });
        }
        let lo = if low & 1 == 1 { lc.not() } else { lc };
        let node = bdd.mk(arena, var.index(), lo, hc)?;
        with alloc = alloc { made.try_push((node, var.index())).map_err(|r| CondError::Alloc(r.why))? };
    }
    let &(rc, _) = made.last().ok_or(bad_len)?;
    let cond = if root & 1 == 1 { rc.not() } else { rc };
    // The canonical order: the arena's walk from the root visits exactly the rows, in order.
    bdd.post_order(arena, cond)?;
    let order_len = bdd.order.len();
    for (i, &(node, _)) in made.iter().enumerate().skip(1) {
        let expect = Bdd::node_raw(node);
        if bdd.order.get(i - 1).copied() != Some(expect) {
            let row = i.narrow_or_stop::<u32>();
            if made.iter().take(i).skip(1).any(|(c, _)| Bdd::node_raw(*c) == expect) {
                return Err(ImportError::Duplicate { row });
            }
            return Err(ImportError::NotCanonical { row });
        }
    }
    if order_len != rows {
        return Err(ImportError::NotCanonical { row: rows32 });
    }
    Ok(cond)
}
