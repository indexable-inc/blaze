//! Zero-copy `#![no_std]` WebGPU Draw List & Berkeley Mono OpenType Ligature text shaper.
//!
//! Produces flat 16-byte-aligned GPU buffers ready for single-call `queue.writeBuffer`:
//! - `clips: Vec<ClipRectGpu>` (rounded-rect fragment clip table — zero scissor breaks!)
//! - `rects` / `overlay_rects`: `Vec<RectInst>` (80B SDF rounded rects + borders + lines + circles + shadows)
//! - `glyphs` / `overlay_glyphs`: `Vec<GlyphInst>` (64B instanced HiDPI atlas glyphs)

use core::alloc::Allocator;

use blaze_own::cap::Vec;
use blaze_own::Erased;

use crate::components::GpuSlot;
use crate::error::UiError;
use crate::shaders::{ClipRectGpu, GlyphInst, RectInst, ViewportUniform, prim_kind};
use crate::types::{MAX_GPU_VALUE, Rect, Rgba};
use crate::virtual_list::usize_to_f32;

/// Contiguous instance patch range (`[start .. start + count)`) for partial WebGPU `writeBuffer`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct GpuPatch {
    pub start: u32,
    pub count: u32,
}

const _: () = {
    assert!(core::mem::size_of::<GpuPatch>() == 8);
};

/// Off-screen hardware-clipped `RectInst` sentinel used to pad retained slab slack with 0 fragments.
#[inline]
pub const fn culled_rect_inst() -> RectInst {
    RectInst {
        rect: [-1000.0, -1000.0, -1000.0, -1000.0],
        color: [0.0, 0.0, 0.0, 0.0],
        border_color: [0.0, 0.0, 0.0, 0.0],
        params: [0.0, 0.0, 0.0, 0.0],
        clip_info: [0, 0, 0, 0],
    }
}

/// Off-screen hardware-clipped `GlyphInst` sentinel used to pad retained slab slack with 0 fragments.
#[inline]
pub const fn culled_glyph_inst() -> GlyphInst {
    GlyphInst {
        rect: [-1000.0, -1000.0, -1000.0, -1000.0],
        uv: [0.0, 0.0, 0.0, 0.0],
        color: [0.0, 0.0, 0.0, 0.0],
        clip_info: [0, 0, 0, 0],
    }
}

/// Atlas grid dimensions matching the WebGPU Berkeley Mono HiDPI font atlas (16×8 cells).
pub const ATLAS_COLS: f32 = 16.0;
pub const ATLAS_ROWS: f32 = 8.0;
pub const ATLAS_FIRST_CHAR: u8 = 32;
pub const ATLAS_LAST_CHAR: u8 = 126;

/// Double-width OpenType ligatures baked into Row 7 of the Berkeley Mono atlas.
const LIGATURES: [(&[u8; 2], u8); 8] = [
    (b"->", 0),
    (b"=>", 1),
    (b"::", 2),
    (b"!=", 3),
    (b"==", 4),
    (b"<=", 5),
    (b">=", 6),
    (b"..", 7),
];

/// Crisp symbols baked into Row 6 of the Berkeley Mono atlas.
const ROW6_SYMBOLS: [char; 16] = [
    '·', '×', 'µ', '→', 'Δ', '…', '—', '↵', '↗', '←', '▸', '▾', '●', '○', '◆', '⤢',
];

#[inline]
fn usize_to_u32_sat(v: usize) -> u32 {
    u32::try_from(v).unwrap_or(u32::MAX)
}

fn check_gpu_values(values: &[f32]) -> Result<(), UiError> {
    if values.iter().all(|v| v.abs() <= MAX_GPU_VALUE) {
        Ok(())
    } else {
        Err(UiError::CapacityExceeded)
    }
}

pub(crate) fn checked_viewport(width: f32, height: f32, dpr: f32, time: f32) -> Result<ViewportUniform, UiError> {
    if !time.is_finite() {
        return Err(UiError::CapacityExceeded);
    }
    check_gpu_values(&[width, height, dpr])?;
    let size = [width.max(1.0), height.max(1.0)];
    let dpr = dpr.max(1.0);
    let [w, h] = size;
    check_gpu_values(&[w * dpr, h * dpr])?;
    Ok(ViewportUniform { size, dpr, time })
}

fn slot_slice<T>(slab: &mut [T], start: u32, cap: u32, len: u32) -> Option<&mut [T]> {
    if len > cap {
        return None;
    }
    slab.get_mut(blaze_int::idx(start)..blaze_int::idx(start.checked_add(cap)?))
}

// Both old and new spans are bounded by the validated slot. Entries beyond the
// new length must be explicitly culled or they remain visible on the GPU.
fn patch_instances<T: Copy + PartialEq>(
    dst: &mut [T],
    start: u32,
    old_len: u32,
    new: &[T],
    culled: T,
) -> Option<GpuPatch> {
    let span = new.len().max(blaze_int::idx(old_len));
    let mut lo = span;
    let mut hi = 0;
    for (i, cell) in dst.iter_mut().take(span).enumerate() {
        let next = new.get(i).copied().unwrap_or(culled);
        if *cell != next {
            *cell = next;
            lo = lo.min(i);
            hi = i.strict_add(1);
        }
    }
    if lo < hi {
        Some(GpuPatch { start: start.strict_add(usize_to_u32_sat(lo)), count: usize_to_u32_sat(hi.strict_sub(lo)) })
    } else {
        None
    }
}

struct ClipStack<A: Allocator + Copy> {
    ids: Vec<u32>,
    alloc: A,
}

impl<A: Allocator + Copy> ClipStack<A> {
    fn push(&mut self, id: u32) -> Result<(), UiError> {
        let storage = Erased::new(self.alloc);
        with alloc = storage.handle() { self.ids.try_push(id) }.map_err(|r| UiError::Alloc(r.why))
    }
}

impl<A: Allocator + Copy> Drop for ClipStack<A> {
    fn drop(&mut self) {
        let storage = Erased::new(self.alloc);
        with alloc = storage.handle() {
            self.ids.clear_and_free();
        }
    }
}

/// Draw list frame buffers for base UI (`layer 0`) and floating overlays (`layer 1`), supporting
/// both full-frame rebuilds and $O(\Delta)$ retained in-place GPU buffer patching.
pub struct DrawList<A: Allocator + Copy> {
    pub viewport: ViewportUniform,
    /// Monospace advance width as fraction of font height (Berkeley Mono ≈ 0.60).
    pub advance_ratio: f32,
    pub(crate) clips: Vec<ClipRectGpu>,
    pub(crate) rects: Vec<RectInst>,
    pub(crate) glyphs: Vec<GlyphInst>,
    pub(crate) overlay_rects: Vec<RectInst>,
    pub(crate) overlay_glyphs: Vec<GlyphInst>,
    /// When `true`, the host uploads the full buffers; when `false`, only `*_patches` ranges need upload.
    pub full_upload: bool,
    pub(crate) rect_patches: Vec<GpuPatch>,
    pub(crate) glyph_patches: Vec<GpuPatch>,
    pub(crate) ov_rect_patches: Vec<GpuPatch>,
    pub(crate) ov_glyph_patches: Vec<GpuPatch>,
    clip_stack: ClipStack<A>,
    overlay_mode: bool,
}

impl<A: Allocator + Copy> Drop for DrawList<A> {
    fn drop(&mut self) {
        let storage = Erased::new(self.clip_stack.alloc);
        with alloc = storage.handle() {
            self.clips.clear_and_free();
            self.rects.clear_and_free();
            self.glyphs.clear_and_free();
            self.overlay_rects.clear_and_free();
            self.overlay_glyphs.clear_and_free();
            self.rect_patches.clear_and_free();
            self.glyph_patches.clear_and_free();
            self.ov_rect_patches.clear_and_free();
            self.ov_glyph_patches.clear_and_free();
        }
    }
}

impl<A: Allocator + Copy> DrawList<A> {
    pub fn clips(&self) -> &[ClipRectGpu] {
        self.clips.as_slice()
    }

    pub fn rects(&self) -> &[RectInst] {
        self.rects.as_slice()
    }

    pub fn glyphs(&self) -> &[GlyphInst] {
        self.glyphs.as_slice()
    }

    pub fn overlay_rects(&self) -> &[RectInst] {
        self.overlay_rects.as_slice()
    }

    pub fn overlay_glyphs(&self) -> &[GlyphInst] {
        self.overlay_glyphs.as_slice()
    }

    pub fn rect_patches(&self) -> &[GpuPatch] {
        self.rect_patches.as_slice()
    }

    pub fn glyph_patches(&self) -> &[GpuPatch] {
        self.glyph_patches.as_slice()
    }

    pub fn ov_rect_patches(&self) -> &[GpuPatch] {
        self.ov_rect_patches.as_slice()
    }

    pub fn ov_glyph_patches(&self) -> &[GpuPatch] {
        self.ov_glyph_patches.as_slice()
    }
}

impl<A: Allocator + Copy> DrawList<A> {
    /// Create a new empty draw list using explicit allocator `alloc`.
    pub fn new_in(alloc: A) -> Self {
        Self {
            viewport: ViewportUniform { size: [1280.0, 800.0], dpr: 1.0, time: 0.0 },
            advance_ratio: 0.60,
            clips: Vec::new(),
            rects: Vec::new(),
            glyphs: Vec::new(),
            overlay_rects: Vec::new(),
            overlay_glyphs: Vec::new(),
            full_upload: true,
            rect_patches: Vec::new(),
            glyph_patches: Vec::new(),
            ov_rect_patches: Vec::new(),
            ov_glyph_patches: Vec::new(),
            clip_stack: ClipStack { ids: Vec::new(), alloc },
            overlay_mode: false,
        }
    }

    /// Reset buffers for a full-rebuild frame and seed clip slot `0` with the full viewport rect.
    pub fn begin_frame(&mut self, width: f32, height: f32, dpr: f32, time: f32) -> Result<(), UiError> {
        let viewport = checked_viewport(width, height, dpr, time)?;
        let storage = Erased::new(self.clip_stack.alloc);
        with alloc = storage.handle() {
            self.clips.try_reserve(1usize.saturating_sub(self.clips.len()))?;
            self.clip_stack.ids.try_reserve(1usize.saturating_sub(self.clip_stack.ids.len()))?;
        }
        self.viewport = viewport;
        let [w, h] = self.viewport.size;
        self.clips.clear();
        self.rects.clear();
        self.glyphs.clear();
        self.overlay_rects.clear();
        self.overlay_glyphs.clear();
        self.rect_patches.clear();
        self.glyph_patches.clear();
        self.ov_rect_patches.clear();
        self.ov_glyph_patches.clear();
        self.full_upload = true;
        self.clip_stack.ids.clear();
        self.overlay_mode = false;
        with alloc = storage.handle() {
            self.clips.try_push(ClipRectGpu { rect: [0.0, 0.0, w, h], params: [0.0, 0.0, 0.0, 0.0] })
        }
            .map_err(|r| UiError::Alloc(r.why))?;
        self.clip_stack.push(0)?;
        Ok(())
    }

    /// Begin an incremental patch frame preserving existing GPU buffers and clearing patch lists.
    pub fn begin_incremental_frame(&mut self, width: f32, height: f32, dpr: f32, time: f32) -> Result<(), UiError> {
        self.viewport = checked_viewport(width, height, dpr, time)?;
        self.rect_patches.clear();
        self.glyph_patches.clear();
        self.ov_rect_patches.clear();
        self.ov_glyph_patches.clear();
        self.full_upload = false;
        self.overlay_mode = false;
        Ok(())
    }

    /// Current rect & glyph counts for `layer` (`0` = base, `1` = overlay).
    #[inline]
    pub fn layer_counts(&self, layer: u8) -> (u32, u32) {
        if layer > 0 {
            (usize_to_u32_sat(self.overlay_rects.len()), usize_to_u32_sat(self.overlay_glyphs.len()))
        } else {
            (usize_to_u32_sat(self.rects.len()), usize_to_u32_sat(self.glyphs.len()))
        }
    }

    /// Append off-screen hardware-culled slack instances so future in-place edits avoid rebuilds.
    pub fn reserve_slack(&mut self, layer: u8, rect_slack: u32, glyph_slack: u32) -> Result<(), UiError> {
        let (rects, glyphs) = if layer > 0 {
            (&mut self.overlay_rects, &mut self.overlay_glyphs)
        } else {
            (&mut self.rects, &mut self.glyphs)
        };
        let storage = Erased::new(self.clip_stack.alloc);
        with alloc = storage.handle() {
            rects.try_reserve(blaze_int::idx(rect_slack))?;
            glyphs.try_reserve(blaze_int::idx(glyph_slack))?;
            for _ in 0..rect_slack {
                rects.try_push(culled_rect_inst()).map_err(|r| UiError::Alloc(r.why))?;
            }
            for _ in 0..glyph_slack {
                glyphs.try_push(culled_glyph_inst()).map_err(|r| UiError::Alloc(r.why))?;
            }
        }
        Ok(())
    }

    /// Patch `slot` in place with `new_rects` and `new_glyphs`, recording compact [`GpuPatch`]es.
    ///
    /// Returns `Ok(true)` if the new geometry fit inside `slot`'s reserved capacity, or `Ok(false)`
    /// if the entity overflowed its slack and requires a full extract pass.
    pub fn patch_slot(
        &mut self,
        slot: &mut GpuSlot,
        new_rects: &[RectInst],
        new_glyphs: &[GlyphInst],
    ) -> Result<bool, UiError> {
        let new_r_len = u32::try_from(new_rects.len())?;
        let new_g_len = u32::try_from(new_glyphs.len())?;
        if new_r_len > slot.rect_cap || new_g_len > slot.glyph_cap {
            return Ok(false);
        }
        for inst in new_rects {
            self.check_rect_inst(inst)?;
        }
        for inst in new_glyphs {
            self.check_glyph_inst(inst)?;
        }

        let (rects, glyphs, r_patches, g_patches) = if slot.layer > 0 {
            (
                &mut self.overlay_rects,
                &mut self.overlay_glyphs,
                &mut self.ov_rect_patches,
                &mut self.ov_glyph_patches,
            )
        } else {
            (
                &mut self.rects,
                &mut self.glyphs,
                &mut self.rect_patches,
                &mut self.glyph_patches,
            )
        };

        // Validate both ranges and reserve journal space before either slab changes.
        let Some(r_dst) = slot_slice(rects.as_mut_slice(), slot.rect_start, slot.rect_cap, slot.rect_len) else {
            return Ok(false);
        };
        let Some(g_dst) = slot_slice(glyphs.as_mut_slice(), slot.glyph_start, slot.glyph_cap, slot.glyph_len) else {
            return Ok(false);
        };
        let storage = Erased::new(self.clip_stack.alloc);
        if slot.rect_len.max(new_r_len) > 0 {
            with alloc = storage.handle() { r_patches.try_reserve(1) }?;
        }
        if slot.glyph_len.max(new_g_len) > 0 {
            with alloc = storage.handle() { g_patches.try_reserve(1) }?;
        }
        if let Some(patch) = patch_instances(r_dst, slot.rect_start, slot.rect_len, new_rects, culled_rect_inst()) {
            with alloc = storage.handle() { r_patches.try_push(patch) }.map_err(|r| UiError::Alloc(r.why))?;
        }
        if let Some(patch) = patch_instances(g_dst, slot.glyph_start, slot.glyph_len, new_glyphs, culled_glyph_inst()) {
            with alloc = storage.handle() { g_patches.try_push(patch) }.map_err(|r| UiError::Alloc(r.why))?;
        }

        slot.rect_len = new_r_len;
        slot.glyph_len = new_g_len;
        Ok(true)
    }

    /// Total GPU bytes scheduled for incremental patch upload in this frame.
    pub fn patched_bytes(&self) -> u32 {
        let mut total: u32 = 0;
        for p in self.rect_patches.as_slice() {
            total = total.saturating_add(p.count.saturating_mul(80));
        }
        for p in self.ov_rect_patches.as_slice() {
            total = total.saturating_add(p.count.saturating_mul(80));
        }
        for p in self.glyph_patches.as_slice() {
            total = total.saturating_add(p.count.saturating_mul(64));
        }
        for p in self.ov_glyph_patches.as_slice() {
            total = total.saturating_add(p.count.saturating_mul(64));
        }
        total
    }

    #[inline]
    pub fn set_overlay(&mut self, overlay: bool) {
        self.overlay_mode = overlay;
    }

    #[inline]
    pub fn current_clip_id(&self) -> u32 {
        self.clip_stack.ids.last().copied().unwrap_or(0)
    }

    #[inline]
    pub fn clip_rect(&self, clip_id: u32) -> Rect {
        let idx = usize::try_from(clip_id).unwrap_or(0);
        match self.clips.get(idx) {
            Some(c) => {
                let [x0, y0, x1, y1] = c.rect;
                Rect::from_min_max(x0, y0, x1, y1)
            }
            None => {
                let [width, height] = self.viewport.size;
                Rect::new(0.0, 0.0, width, height)
            }
        }
    }

    /// Register a new GPU clip entry intersected with `parent_clip_id` and return its `clip_id`.
    pub fn add_clip(&mut self, parent_clip_id: u32, rect: Rect, radius: f32) -> Result<u32, UiError> {
        self.add_or_reuse_clip(parent_clip_id, rect, radius, None)
    }

    pub(crate) fn add_or_reuse_clip(
        &mut self,
        parent_clip_id: u32,
        rect: Rect,
        radius: f32,
        previous: Option<u32>,
    ) -> Result<u32, UiError> {
        self.check_clip(parent_clip_id)?;
        check_gpu_values(&rect.to_min_max())?;
        check_gpu_values(&[radius])?;
        let parent = self.clip_rect(parent_clip_id);
        let inter = parent.intersect(rect);
        let clip = ClipRectGpu { rect: inter.to_min_max(), params: [radius.max(0.0), 0.0, 0.0, 0.0] };
        if let Some(id) = previous {
            if self.clips.get(blaze_int::idx(id)) == Some(&clip) {
                return Ok(id);
            }
        }
        let id = u32::try_from(self.clips.len())?;
        let storage = Erased::new(self.clip_stack.alloc);
        with alloc = storage.handle() { self.clips.try_push(clip) }.map_err(|r| UiError::Alloc(r.why))?;
        Ok(id)
    }

    /// Push a nested rounded clip region onto the active clip stack and return its `clip_id`.
    pub fn push_clip(&mut self, rect: Rect, radius: f32) -> Result<u32, UiError> {
        let parent_id = self.current_clip_id();
        let id = self.add_clip(parent_id, rect, radius)?;
        if let Err(err) = self.clip_stack.push(id) {
            let _ = self.clips.pop();
            return Err(err);
        }
        Ok(id)
    }

    // Both fragment shaders index the uploaded clip table directly.
    fn check_clip(&self, clip_id: u32) -> Result<(), UiError> {
        if blaze_int::idx(clip_id) >= self.clips.len() {
            return Err(UiError::CapacityExceeded);
        }
        Ok(())
    }

    /// Push an already-registered `clip_id` onto the active clip stack.
    pub fn push_clip_id(&mut self, clip_id: u32) -> Result<(), UiError> {
        self.check_clip(clip_id)?;
        self.clip_stack.push(clip_id)?;
        Ok(())
    }

    /// Pop the innermost clip region (never pops root clip `0`).
    pub fn pop_clip(&mut self) {
        if self.clip_stack.ids.len() > 1 {
            let _ = self.clip_stack.ids.pop();
        }
    }

    fn check_rect_inst(&self, inst: &RectInst) -> Result<(), UiError> {
        let [clip_id, ..] = inst.clip_info;
        self.check_clip(clip_id)?;
        check_gpu_values(&inst.rect)?;
        check_gpu_values(&inst.color)?;
        check_gpu_values(&inst.border_color)?;
        check_gpu_values(&inst.params)
    }

    fn check_glyph_inst(&self, inst: &GlyphInst) -> Result<(), UiError> {
        let [clip_id, ..] = inst.clip_info;
        self.check_clip(clip_id)?;
        check_gpu_values(&inst.rect)?;
        check_gpu_values(&inst.uv)?;
        check_gpu_values(&inst.color)
    }

    /// Push a raw `RectInst` into the active layer (`base` or `overlay`).
    #[inline]
    pub fn push_rect_inst(&mut self, inst: RectInst) -> Result<(), UiError> {
        self.check_rect_inst(&inst)?;
        let target = if self.overlay_mode { &mut self.overlay_rects } else { &mut self.rects };
        let storage = Erased::new(self.clip_stack.alloc);
        with alloc = storage.handle() { target.try_push(inst) }.map_err(|r| UiError::Alloc(r.why))
    }

    /// Push a raw `GlyphInst` into the active layer (`base` or `overlay`).
    #[inline]
    pub fn push_glyph_inst(&mut self, inst: GlyphInst) -> Result<(), UiError> {
        self.check_glyph_inst(&inst)?;
        let target = if self.overlay_mode { &mut self.overlay_glyphs } else { &mut self.glyphs };
        let storage = Erased::new(self.clip_stack.alloc);
        with alloc = storage.handle() { target.try_push(inst) }.map_err(|r| UiError::Alloc(r.why))
    }

    /// Draw a filled SDF rounded rectangle with optional integrated anti-aliased border.
    pub fn rounded_rect_bordered(
        &mut self,
        rect: Rect,
        radius: f32,
        fill: Rgba,
        border: Rgba,
        border_width: f32,
    ) -> Result<(), UiError> {
        if rect.is_empty() {
            return Ok(());
        }
        let has_fill = !fill.is_transparent();
        let has_border = border_width > 0.01 && !border.is_transparent();
        if !has_fill && !has_border {
            return Ok(());
        }
        let bw = if has_border { border_width } else { 0.0 };
        self.push_rect_inst(RectInst {
            rect: rect.to_min_max(),
            color: fill.0,
            border_color: border.0,
            params: [radius.max(0.0), bw, 0.0, prim_kind::ROUND_RECT],
            clip_info: [self.current_clip_id(), 0, 0, 0],
        })
    }

    /// Draw a filled SDF rounded rectangle (no border).
    #[inline]
    pub fn rounded_rect(&mut self, rect: Rect, radius: f32, fill: Rgba) -> Result<(), UiError> {
        self.rounded_rect_bordered(rect, radius, fill, Rgba::TRANSPARENT, 0.0)
    }

    /// Draw a crisp axis-aligned filled rectangle (`radius = 0`).
    #[inline]
    pub fn fill_rect(&mut self, rect: Rect, fill: Rgba) -> Result<(), UiError> {
        self.rounded_rect_bordered(rect, 0.0, fill, Rgba::TRANSPARENT, 0.0)
    }

    /// Draw a stroked rounded rectangle border (transparent interior).
    #[inline]
    pub fn stroke_rect(
        &mut self,
        rect: Rect,
        radius: f32,
        border: Rgba,
        border_width: f32,
    ) -> Result<(), UiError> {
        self.rounded_rect_bordered(rect, radius, Rgba::TRANSPARENT, border, border_width)
    }

    /// Draw a soft SDF drop shadow behind `rect`.
    pub fn shadow(
        &mut self,
        rect: Rect,
        radius: f32,
        blur: f32,
        offset_y: f32,
        color: Rgba,
    ) -> Result<(), UiError> {
        if rect.is_empty() || color.is_transparent() || blur <= 0.1 {
            return Ok(());
        }
        let shifted = Rect::new(rect.x, rect.y + offset_y, rect.w, rect.h);
        self.push_rect_inst(RectInst {
            rect: shifted.to_min_max(),
            color: color.0,
            border_color: [0.0; 4],
            params: [radius.max(0.0), 0.0, blur, prim_kind::SHADOW],
            clip_info: [self.current_clip_id(), 0, 0, 0],
        })
    }

    /// Draw an anti-aliased SDF line segment from `(x0, y0)` to `(x1, y1)`.
    pub fn line(
        &mut self,
        x0: f32,
        y0: f32,
        x1: f32,
        y1: f32,
        thickness: f32,
        color: Rgba,
    ) -> Result<(), UiError> {
        if color.is_transparent() || thickness <= 0.05 {
            return Ok(());
        }
        self.push_rect_inst(RectInst {
            rect: [x0, y0, x1, y1],
            color: color.0,
            border_color: [0.0; 4],
            params: [thickness, 0.0, 0.0, prim_kind::LINE],
            clip_info: [self.current_clip_id(), 0, 0, 0],
        })
    }

    /// Draw an anti-aliased SDF filled circle (when `ring_width <= 0.0`) or stroked ring.
    pub fn circle(
        &mut self,
        cx: f32,
        cy: f32,
        radius: f32,
        ring_width: f32,
        color: Rgba,
    ) -> Result<(), UiError> {
        if color.is_transparent() || radius <= 0.1 {
            return Ok(());
        }
        self.push_rect_inst(RectInst {
            rect: [cx - radius, cy - radius, cx + radius, cy + radius],
            color: color.0,
            border_color: [0.0; 4],
            params: [radius, ring_width.max(0.0), 0.0, prim_kind::CIRCLE],
            clip_info: [self.current_clip_id(), 0, 0, 0],
        })
    }

    /// Measure the advance width of `text` at `font_px` using the Berkeley Mono advance ratio.
    #[inline]
    pub fn measure_text(&self, text: &str, font_px: f32) -> f32 {
        let advance = font_px * self.advance_ratio;
        if !advance.is_finite() {
            return 0.0;
        }
        (usize_to_f32(text.chars().count()) * advance.max(1.0)).min(f32::MAX)
    }

    /// Draw single-line UTF-8 text at `(x, y)` (top-left of line box) with Berkeley Mono ligatures.
    pub fn text(&mut self, x: f32, y: f32, text: &str, font_px: f32, color: Rgba) -> Result<f32, UiError> {
        self.text_max_width(x, y, text, font_px, color, 1_000_000.0)
    }

    /// Draw single-line UTF-8 text truncated cleanly with `…` if wider than `max_w`.
    pub fn text_max_width(
        &mut self,
        x: f32,
        y: f32,
        text: &str,
        font_px: f32,
        color: Rgba,
        max_w: f32,
    ) -> Result<f32, UiError> {
        check_gpu_values(&[x, y, font_px, font_px * self.advance_ratio])?;
        if !max_w.is_finite() {
            return Err(UiError::CapacityExceeded);
        }
        if text.is_empty() || color.is_transparent() || max_w <= 2.0 {
            return Ok(0.0);
        }
        let adv = (font_px * self.advance_ratio).max(1.0);
        let cell_h = font_px * 1.42;
        let cell_w = cell_h * (24.0 / 40.0);
        let y_off = y - (cell_h - font_px) * 0.44;
        let clip_id = self.current_clip_id();

        let total_w = self.measure_text(text, font_px);
        let needs_ellipsis = total_w > max_w + 0.5;
        // Keep advances relative to the line start. Adding a single cell to
        // a large absolute x can round back to x and disable clipping.
        let limit = if needs_ellipsis { (max_w - adv).max(0.0) } else { max_w + 0.5 };
        let mut cols = 0usize;
        let mut chars = text.chars().peekable();
        while let Some(ch) = chars.next() {
            let cx = x + usize_to_f32(cols) * adv;
            let next_col = cols.checked_add(1).ok_or(UiError::CapacityExceeded)?;
            let next_w = usize_to_f32(next_col) * adv;
            if next_w > limit {
                if needs_ellipsis && next_w <= max_w + 0.5 {
                    self.emit_atlas_cell(cx, y_off, cell_w, cell_h, 5, 6, 1, color, clip_id)?;
                    cols = next_col;
                }
                break;
            }
            let x_pad = (cell_w - adv) * 0.5;
            let pair_end = next_col.checked_add(1).ok_or(UiError::CapacityExceeded)?;
            if usize_to_f32(pair_end) * adv <= limit {
                if let Some(&next) = chars.peek() {
                    if let Some((_, idx)) = LIGATURES.iter().find(|(pat, _)| {
                        let [first, second] = **pat;
                        char::from(first) == ch && char::from(second) == next
                    }) {
                        self.emit_atlas_cell(cx - x_pad * 2.0, y_off, cell_w * 2.0, cell_h, idx.checked_mul(2).ok_or(UiError::CapacityExceeded)?, 7, 2, color, clip_id)?;
                        let _ = chars.next();
                        cols = pair_end;
                        continue;
                    }
                }
            }
            if ch != ' ' {
                if let Some((col, row)) = lookup_glyph_cell(ch) {
                    self.emit_atlas_cell(cx - x_pad, y_off, cell_w, cell_h, col, row, 1, color, clip_id)?;
                }
            }
            cols = next_col;
        }
        Ok(usize_to_f32(cols) * adv)
    }

    fn emit_atlas_cell(
        &mut self,
        x: f32,
        y: f32,
        w: f32,
        h: f32,
        col: u8,
        row: u8,
        col_span: u8,
        color: Rgba,
        clip_id: u32,
    ) -> Result<(), UiError> {
        let u0 = f32::from(col) / ATLAS_COLS;
        let u1 = f32::from(col.saturating_add(col_span)) / ATLAS_COLS;
        let v0 = f32::from(row) / ATLAS_ROWS;
        let v1 = f32::from(row.saturating_add(1)) / ATLAS_ROWS;
        self.push_glyph_inst(GlyphInst {
            rect: [x, y, x + w, y + h],
            uv: [u0, v0, u1, v1],
            color: color.0,
            clip_info: [clip_id, 0, 0, 0],
        })
    }
}

fn lookup_glyph_cell(ch: char) -> Option<(u8, u8)> {
    if let Ok(code) = u8::try_from(ch) {
        if (ATLAS_FIRST_CHAR..=ATLAS_LAST_CHAR).contains(&code) {
            let idx = code.checked_sub(ATLAS_FIRST_CHAR)?;
            return Some((idx % 16, idx / 16));
        }
    }
    for (col, &sym) in (0u8..).zip(ROW6_SYMBOLS.iter()) {
        if sym == ch {
            return Some((col, 6));
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::{DrawList, GlyphInst, GpuPatch, GpuSlot, RectInst, Rgba, culled_rect_inst};

    #[test]
    fn invalid_uploads_preserve_previous_frame_and_slot() {
        let mut draw = DrawList::new_in(blaze_own::testing::heap().alloc());
        assert_eq!(draw.begin_frame(100.0, 100.0, 1.0, 0.0), Ok(()));
        assert_eq!(draw.reserve_slack(0, 1, 1), Ok(()));
        let before = draw.viewport;
        assert!(draw.begin_frame(f32::INFINITY, 1.0, 1.0, 0.0).is_err());
        assert!(draw.begin_incremental_frame(1.0, 1.0, 1.0, f32::NAN).is_err());
        assert_eq!(draw.viewport, before);
        assert!(draw.full_upload);
        let mut slot = GpuSlot { rect_cap: 1, glyph_cap: 1, ..GpuSlot::default() };
        let invalid = GlyphInst { uv: [f32::NAN; 4], ..GlyphInst::default() };
        assert!(draw.patch_slot(&mut slot, &[RectInst::default()], &[invalid]).is_err());
        assert_eq!(draw.rects.as_slice(), &[culled_rect_inst()]);
        assert!(draw.circle(f32::MAX, 0.0, f32::MAX, 0.0, Rgba::WHITE).is_err());
        assert!(draw.text(0.0, 0.0, "abc", f32::INFINITY, Rgba::WHITE).is_err());
    }

    #[test]
    fn malformed_glyph_range_does_not_partially_patch_rects() {
        let mut draw = DrawList::new_in(blaze_own::testing::heap().alloc());
        assert_eq!(draw.begin_frame(100.0, 100.0, 1.0, 0.0), Ok(()));
        assert_eq!(draw.reserve_slack(0, 1, 0), Ok(()));
        let mut slot = GpuSlot { rect_cap: 1, glyph_cap: 1, ..GpuSlot::default() };
        let inst = RectInst::default();
        assert_eq!(draw.patch_slot(&mut slot, &[inst], &[]), Ok(false));
        assert_eq!(draw.rects.as_slice(), &[culled_rect_inst()]);
        assert!(draw.rect_patches.is_empty());
        slot.glyph_cap = 0;
        assert_eq!(draw.patch_slot(&mut slot, &[inst], &[]), Ok(true));
        assert_eq!(draw.rect_patches.as_slice(), &[GpuPatch { start: 0, count: 1 }]);
        assert_eq!(draw.patch_slot(&mut slot, &[], &[]), Ok(true));
        assert_eq!(draw.rects.as_slice(), &[culled_rect_inst()]);
    }

    #[test]
    fn clipping_uses_local_advances_at_large_origins() {
        let mut draw = DrawList::new_in(blaze_own::testing::heap().alloc());
        assert_eq!(draw.begin_frame(100.0, 100.0, 1.0, 0.0), Ok(()));
        assert_eq!(draw.text_max_width(1.0e10, 0.0, "->abc", 10.0, Rgba::WHITE, 18.0), Ok(18.0));
        assert_eq!(draw.glyphs.len(), 2); // Ligature and ellipsis.
        assert_eq!(draw.measure_text("abc", 1.0), 3.0);
    }
}
