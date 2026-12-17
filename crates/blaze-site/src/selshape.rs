//! Pure `#![no_std]` port of `den`'s liquid multi-line selection shape & copy-pulse animation
//! (`site/client/lib/selshape.ts`: `join_rows`, `outline` per-corner radii + inner-corner fillets,
//! 300ms copy-pulse grow + staggered light sweep).

use core::alloc::Allocator;

use blaze_ecs::guarded::guard_in;
use blaze_own::cap::Vec;
use blaze_own::{Erased, Vec as OwnVec};

use crate::error::SiteError;

#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Row {
    pub left: f32,
    pub top: f32,
    pub right: f32,
    pub bottom: f32,
}

#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Fillet {
    pub x: f32,
    pub y: f32,
    pub r: f32,
    pub towards: [f32; 2],
}

#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct PulseState {
    pub live: bool,
    pub phase: f32,
    pub scale: f32,
    pub cx: f32,
    pub cy: f32,
}

pub const PULSE_MS: f32 = 300.0;
pub const PULSE_GROW: f32 = 0.025;
pub const PULSE_RISE: f32 = 0.18;
pub const STAGGER_MS: f32 = 40.0;
pub const ROW_IN_MS: f32 = 110.0;
pub const SWEEP_ALPHA: f32 = 0.12;

/// Cubic ease-out up to `1 + PULSE_GROW` then cubic ease-back to `1.0`.
#[inline]
pub fn pulse_scale(phase: f32) -> f32 {
    let p = if phase <= PULSE_RISE {
        let u = 1.0 - phase / PULSE_RISE;
        1.0 - u * u * u
    } else {
        let u = (1.0 - (phase - PULSE_RISE) / (1.0 - PULSE_RISE)).max(0.0);
        u * u * u
    };
    1.0 + PULSE_GROW * p
}

/// Merge fragments on one visual line, then join neighboring lines within `max_gap` seamlessly.
pub fn join_rows<A: Allocator + Copy>(
    fragments: &[Row],
    max_gap: f32,
    snap: f32,
    alloc: A,
) -> Result<OwnVec<Row, A>, SiteError> {
    let storage = Erased::new(alloc);
    let scratch = storage.handle();
    let mut sorted = guard_in(Vec::new(), scratch);
    with alloc = scratch {
        sorted.0.try_reserve_exact(fragments.len().min(crate::MAX_INITIAL_CAPACITY))?;
        for &f in fragments {
            sorted.0.try_push(f).map_err(|r| SiteError::Alloc(r.why))?;
        }
    }
    // Insertion sort by (top, left) — fragments are nearly sorted already.
    fn norm_f32(v: f32) -> f32 {
        if v == 0.0 { 0.0 } else { v }
    }
    let s = sorted.0.as_mut_slice();
    let mut i = 1usize;
    while i < s.len() {
        let mut j = i;
        while j > 0 {
            let Some([prev, cur]) = s.get_mut(j - 1..=j) else {
                return Err(SiteError::InvalidModel);
            };
            if norm_f32(prev.top)
                .total_cmp(&norm_f32(cur.top))
                .then_with(|| norm_f32(prev.left).total_cmp(&norm_f32(cur.left)))
                .is_gt()
            {
                core::mem::swap(prev, cur);
                j -= 1;
            } else {
                break;
            }
        }
        i += 1;
    }

    let mut lines: OwnVec<Row, A> = OwnVec::new_in(alloc);
    for &f in sorted.0.as_slice() {
        let merged = if let Some(last) = lines.last_mut() {
            let f_mid = (f.top + f.bottom) * 0.5;
            let l_mid = (last.top + last.bottom) * 0.5;
            if (f_mid - l_mid).abs() < (last.bottom - last.top) * 0.5 {
                last.left = last.left.min(f.left);
                last.right = last.right.max(f.right);
                last.top = last.top.min(f.top);
                last.bottom = last.bottom.max(f.bottom);
                true
            } else {
                false
            }
        } else {
            false
        };
        if !merged {
            lines.try_push(f).map_err(|r| SiteError::Alloc(r.why))?;
        }
    }

    let n = lines.len();
    for idx in 1..n {
        let a_bot = lines.get(idx - 1).map_or(0.0, |r| r.bottom);
        let b_top = lines.get(idx).map_or(0.0, |r| r.top);
        if b_top - a_bot > max_gap {
            continue;
        }
        let raw_mid = (a_bot + b_top) * 0.5;
        let mid = if snap > 0.0 { gpu::math::round(raw_mid * snap) / snap } else { raw_mid };
        if let Some(a) = lines.get_mut(idx - 1) {
            a.bottom = mid;
        }
        if let Some(b) = lines.get_mut(idx) {
            b.top = mid;
        }
    }
    Ok(lines)
}

#[inline]
fn touches(a: Row, b: Row) -> bool {
    (a.bottom - b.top).abs() < 0.5
}

/// Compute per-corner radii `[tl, tr, br, bl]` for each row AND concave inner-corner fillets.
pub fn outline_rows<A: Allocator + Copy>(
    rows: &[Row],
    radius: f32,
    alloc: A,
) -> Result<(OwnVec<[f32; 4], A>, OwnVec<Fillet, A>), SiteError> {
    let mut radii: OwnVec<[f32; 4], A> =
        OwnVec::try_with_capacity_in(rows.len().min(crate::MAX_INITIAL_CAPACITY), alloc)?;
    let mut fillets = OwnVec::new_in(alloc);
    let mut previous: Option<Row> = None;
    for &b in rows {
        let bb = radius.min((b.bottom - b.top) * 0.25);
        let mut top_left = bb;
        let mut top_right = bb;
        if let Some(a) = previous.filter(|&a| touches(a, b)) {
            // Only the previous row's top corners have been adjusted so far.
            let [_, _, bottom_right, bottom_left] =
                radii.last_mut().ok_or(SiteError::InvalidModel)?;
            let ba = *bottom_left;
            let y = a.bottom;

            let dl = b.left - a.left;
            if dl.abs() <= 0.5 {
                *bottom_left = 0.0;
                top_left = 0.0;
            } else if dl > 0.0 {
                let r = bb.min(dl * 0.5);
                *bottom_left = ba.min(dl * 0.5);
                top_left = 0.0;
                fillets
                    .try_push(Fillet { x: b.left - r, y, r, towards: [-1.0, 1.0] })
                    .map_err(|e| SiteError::Alloc(e.why))?;
            } else {
                let r = ba.min((-dl) * 0.5);
                top_left = bb.min((-dl) * 0.5);
                *bottom_left = 0.0;
                fillets
                    .try_push(Fillet { x: a.left - r, y: y - r, r, towards: [-1.0, -1.0] })
                    .map_err(|e| SiteError::Alloc(e.why))?;
            }

            let dr = a.right - b.right;
            if dr.abs() <= 0.5 {
                *bottom_right = 0.0;
                top_right = 0.0;
            } else if dr > 0.0 {
                let r = bb.min(dr * 0.5);
                *bottom_right = ba.min(dr * 0.5);
                top_right = 0.0;
                fillets
                    .try_push(Fillet { x: b.right, y, r, towards: [1.0, 1.0] })
                    .map_err(|e| SiteError::Alloc(e.why))?;
            } else {
                let r = ba.min((-dr) * 0.5);
                top_right = bb.min((-dr) * 0.5);
                *bottom_right = 0.0;
                fillets
                    .try_push(Fillet { x: a.right, y: y - r, r, towards: [1.0, -1.0] })
                    .map_err(|e| SiteError::Alloc(e.why))?;
            }
        }
        radii.try_push([top_left, top_right, bb, bb]).map_err(|e| SiteError::Alloc(e.why))?;
        previous = Some(b);
    }

    Ok((radii, fillets))
}

/// Evaluate copy-pulse animation state `ms` milliseconds after copy.
pub fn shape_of(rows: &[Row], ms: f32, reduced: bool) -> PulseState {
    if rows.is_empty() {
        return PulseState { live: false, phase: 1.0, scale: 1.0, cx: 0.0, cy: 0.0 };
    }
    let mut left = f32::MAX;
    let mut top = f32::MAX;
    let mut right = f32::MIN;
    let mut bottom = f32::MIN;
    for &r in rows {
        left = left.min(r.left);
        top = top.min(r.top);
        right = right.max(r.right);
        bottom = bottom.max(r.bottom);
    }
    let live = !reduced && ms >= 0.0 && ms < PULSE_MS;
    let phase = if live { ms / PULSE_MS } else { 1.0 };
    PulseState {
        live,
        phase,
        scale: if live { pulse_scale(phase) } else { 1.0 },
        cx: (left + right) * 0.5,
        cy: (top + bottom) * 0.5,
    }
}
