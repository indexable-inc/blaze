//! SwiftUI-style declarative ECS view primitives (`VStack`, `HStack`, `ZStack`, `Text`,
//! `ShapedText`, `Spacer`, `Divider`, `RoundedRect`, `Circle`) built directly on
//! `blaze_ecs::World` + `blaze_ui::LayoutEngine` + `gpu::slug` (`SiteInst`).
//!
//! Every primitive spawns a first-class [`blaze_ecs::Entity`] linked via `ChildOf` + [`ChildOrder`]
//! with [`LayoutStyle`], [`PaintStyle`], and text/vector data stored directly as ECS components.
//! Zero external state, zero hardcoded pixel positions, zero `unsafe`, zero recursion.

use core::alloc::Allocator;

use blaze_ecs::{ChildOf, Entity, World};
use blaze_own::{Alloc, Erased, String as OwnString, cap::Vec};
use gpu::prelude::{UVec4, Vec4, uvec4, vec4};

use crate::components::{
    ChildOrder, ComputedRect, IntrinsicSize, LabelText, ShapedGlyph, ShapedText, TextStyle,
    WidgetKind,
};
use crate::error::UiError;
use crate::slug::{FontInstanceMeta, SlugFontTable, SlugGlyphMeta};
use crate::slug_shader::{SiteInst, site_kind};
use crate::style::{Align, Direction, Justify, LayoutStyle, PaintStyle, Sizing};
use crate::types::{Edges, Rect, Rgba, Theme, Vec2};

const ZERO_V4: Vec4 = Vec4::splat(0.0);
const ZERO_U4: UVec4 = UVec4::splat(0);

/// Scoped SwiftUI-style ECS builder bound to an optional `ChildOf` parent entity.
pub struct ViewScope<'w, 'a, A: Allocator + Copy + 'static> {
    world: &'w mut World<'a>,
    parent: Option<Entity>,
    next_order: u32,
    // Layout itself is iterative, but nested builder callbacks use the native stack.
    remaining_depth: u8,
    alloc: A,
}

impl<'w, 'a, A: Allocator + Copy + 'static> ViewScope<'w, 'a, A> {
    /// Start a root-level SwiftUI ECS scope (entities spawned here have no parent).
    #[inline]
    pub fn root(world: &'w mut World<'a>, alloc: A) -> Self {
        Self { world, parent: None, next_order: 0, remaining_depth: 64, alloc }
    }

    /// Start a SwiftUI ECS scope attaching all spawned children to `parent`.
    #[inline]
    pub fn under(world: &'w mut World<'a>, parent: Entity, alloc: A) -> Self {
        let mut scope = Self::root(world, alloc);
        scope.parent = Some(parent);
        scope
    }

    /// Allocator used by this builder.
    #[inline]
    pub fn alloc(&self) -> A {
        self.alloc
    }

    fn spawn_entity(&mut self, layout: LayoutStyle, kind: WidgetKind) -> Result<Entity, UiError>
    using alloc: Alloc<'a> {
        let ent = self.world.spawn()?;
        let ord = self.next_order;
        self.next_order = self.next_order.saturating_add(1);
        self.world.set_copy(ent, layout)?;
        self.world.set_copy(ent, PaintStyle::transparent(&Theme::obsidian()))?;
        self.world.set_copy(ent, kind)?;
        self.world.set_copy(ent, ChildOrder(ord))?;
        if let Some(p) = self.parent {
            self.world.relate::<ChildOf>(ent, p)?;
        }
        Ok(ent)
    }

    fn stack<F>(&mut self, layout: LayoutStyle, build: F) -> Result<ViewNode<'_, 'a>, UiError>
    using alloc: Alloc<'a>
    where
        F: FnOnce(&mut ViewScope<'_, 'a, A>) -> Result<(), UiError>,
    {
        let remaining = self.remaining_depth.checked_sub(1).ok_or(UiError::CapacityExceeded)?;
        let ent = self.spawn_entity(layout, WidgetKind::Container)?;
        let mut child_scope = ViewScope::under(self.world, ent, self.alloc);
        child_scope.remaining_depth = remaining;
        build(&mut child_scope)?;
        Ok(ViewNode { world: self.world, entity: ent })
    }

    /// Vertical stack (`SwiftUI.VStack`): lays out `ChildOf` children top-to-bottom with `gap`.
    pub fn v_stack<F>(&mut self, gap: f32, build: F) -> Result<ViewNode<'_, 'a>, UiError>
    using alloc: Alloc<'a>
    where
        F: FnOnce(&mut ViewScope<'_, 'a, A>) -> Result<(), UiError>,
    {
        self.stack(LayoutStyle::column().gap(gap).align(Align::Start), build)
    }

    /// Horizontal stack (`SwiftUI.HStack`): lays out `ChildOf` children left-to-right with `gap`.
    pub fn h_stack<F>(&mut self, gap: f32, build: F) -> Result<ViewNode<'_, 'a>, UiError>
    using alloc: Alloc<'a>
    where
        F: FnOnce(&mut ViewScope<'_, 'a, A>) -> Result<(), UiError>,
    {
        self.stack(LayoutStyle::row().gap(gap).align(Align::Center), build)
    }

    /// Overlay stack (`SwiftUI.ZStack`): overlays `ChildOf` children inside the same content box.
    pub fn z_stack<F>(&mut self, build: F) -> Result<ViewNode<'_, 'a>, UiError>
    using alloc: Alloc<'a>
    where
        F: FnOnce(&mut ViewScope<'_, 'a, A>) -> Result<(), UiError>,
    {
        let mut layout = LayoutStyle::default();
        layout.dir = Direction::Stack;
        layout.align = Align::Start;
        layout.justify = Justify::Start;
        self.stack(layout, build)
    }

    /// Flexible spacer (`SwiftUI.Spacer`): expands to absorb remaining main-axis space.
    pub fn spacer(&mut self) -> Result<ViewNode<'_, 'a>, UiError>
    using alloc: Alloc<'a> {
        let layout = LayoutStyle::default().width(Sizing::FILL).height(Sizing::FILL);
        let ent = self.spawn_entity(layout, WidgetKind::Container)?;
        Ok(ViewNode { world: self.world, entity: ent })
    }

    /// Thin visual divider (`SwiftUI.Divider`) painted as a crisp SDF rect.
    pub fn divider(&mut self, width: f32, height: f32, color: Rgba) -> Result<ViewNode<'_, 'a>, UiError>
    using alloc: Alloc<'a> {
        let layout = LayoutStyle::default().width(Sizing::Fixed(width)).height(Sizing::Fixed(height));
        let ent = self.spawn_entity(layout, WidgetKind::Container)?;
        if let Some(p) = self.world.get_mut::<PaintStyle>(ent)? {
            p.bg = color;
        }
        Ok(ViewNode { world: self.world, entity: ent })
    }

    /// Pure SDF rounded rectangle (`SwiftUI.RoundedRectangle`).
    pub fn rounded_rect(&mut self, radius: f32) -> Result<ViewNode<'_, 'a>, UiError>
    using alloc: Alloc<'a> {
        let ent = self.spawn_entity(LayoutStyle::default(), WidgetKind::Container)?;
        if let Some(p) = self.world.get_mut::<PaintStyle>(ent)? {
            p.radius = radius;
        }
        Ok(ViewNode { world: self.world, entity: ent })
    }

    /// Pure SDF circle (`SwiftUI.Circle`) of given diameter and fill color.
    pub fn circle(&mut self, diameter: f32, color: Rgba) -> Result<ViewNode<'_, 'a>, UiError>
    using alloc: Alloc<'a> {
        let layout = LayoutStyle::default()
            .width(Sizing::Fixed(diameter))
            .height(Sizing::Fixed(diameter));
        let ent = self.spawn_entity(layout, WidgetKind::Container)?;
        if let Some(p) = self.world.get_mut::<PaintStyle>(ent)? {
            p.bg = color;
            p.radius = diameter * 0.5;
        }
        Ok(ViewNode { world: self.world, entity: ent })
    }

    /// SwiftUI-style `Text` entity storing `LabelText<A>` + `TextStyle` + Slug-measured `IntrinsicSize`.
    pub fn text(
        &mut self,
        content: &str,
        size: f32,
        family: u32,
        weight: u32,
        opsz: f32,
        color: Rgba,
        table: &SlugFontTable<A>,
    ) -> Result<ViewNode<'_, 'a>, UiError>
    using alloc: Alloc<'a> {
        let measured_w = measure_ui_slug_text(table, content, size, family, weight, opsz)?;
        if !(size * 1.24).is_finite() || color.0.iter().any(|v| !v.is_finite()) {
            return Err(UiError::CapacityExceeded);
        }
        let owned = OwnString::try_from_str_in(content, self.alloc)?;
        let ent = self.spawn_entity(LayoutStyle::default(), WidgetKind::Label)?;
        self.world.set(ent, LabelText(owned))?;
        self.world.set_copy(ent, TextStyle { size, family, weight, opsz, color })?;
        self.world.set_copy(ent, IntrinsicSize(Vec2::new(measured_w, size * 1.24)))?;
        Ok(ViewNode { world: self.world, entity: ent })
    }

    /// HarfBuzz-shaped vector text entity (`ShapedText<A>`) measured accurately in em units.
    pub fn shaped_text(
        &mut self,
        glyphs: &[ShapedGlyph],
        size: f32,
        adv_em: f32,
    ) -> Result<ViewNode<'_, 'a>, UiError>
    using alloc: Alloc<'a> {
        let advance = adv_em * size;
        let h = size * 1.24;
        if size < 0.0 || !advance.is_finite() || !h.is_finite() {
            return Err(UiError::CapacityExceeded);
        }
        let w = advance.max(0.0);
        let storage = Erased::new(self.alloc);
        let glyphs = with alloc = storage.handle() { Vec::try_from_slice(glyphs) }?;
        let shaped = ShapedText { alloc: self.alloc, glyphs, size, adv_em };
        let ent = self.spawn_entity(LayoutStyle::default(), WidgetKind::Label)?;
        self.world.set(ent, shaped)?;
        self.world.set_copy(ent, IntrinsicSize(Vec2::new(w, h)))?;
        Ok(ViewNode { world: self.world, entity: ent })
    }
}

/// Fluent SwiftUI-style modifier handle for an ECS view entity.
pub struct ViewNode<'w, 'a> {
    world: &'w mut World<'a>,
    entity: Entity,
}

impl<'w, 'a> ViewNode<'w, 'a> {
    /// Underlying ECS [`Entity`] handle.
    #[inline]
    pub fn id(&self) -> Entity {
        self.entity
    }

    /// Uniform padding around children (`SwiftUI .padding(v)`).
    pub fn padding(self, all: f32) -> Result<Self, UiError> {
        self.padding_edges(Edges::all(all))
    }

    /// Horizontal & vertical symmetric padding (`SwiftUI .padding(.horizontal/.vertical)`).
    pub fn padding_xy(self, horizontal: f32, vertical: f32) -> Result<Self, UiError> {
        self.padding_edges(Edges::xy(horizontal, vertical))
    }

    /// Explicit per-edge padding (`top`, `right`, `bottom`, `left`).
    pub fn padding_edges(self, edges: Edges) -> Result<Self, UiError> {
        if let Some(l) = self.world.get_mut::<LayoutStyle>(self.entity)? {
            l.padding = edges;
        }
        Ok(self)
    }

    /// Fixed logical width & height (`SwiftUI .frame(width:height:)`).
    pub fn frame(self, width: f32, height: f32) -> Result<Self, UiError> {
        if let Some(l) = self.world.get_mut::<LayoutStyle>(self.entity)? {
            l.width = Sizing::Fixed(width);
            l.height = Sizing::Fixed(height);
        }
        Ok(self)
    }

    /// Explicit width sizing rule.
    pub fn width(self, width: Sizing) -> Result<Self, UiError> {
        if let Some(l) = self.world.get_mut::<LayoutStyle>(self.entity)? {
            l.width = width;
        }
        Ok(self)
    }

    /// Explicit height sizing rule.
    pub fn height(self, height: Sizing) -> Result<Self, UiError> {
        if let Some(l) = self.world.get_mut::<LayoutStyle>(self.entity)? {
            l.height = height;
        }
        Ok(self)
    }

    /// Expand to fill parent width & height.
    pub fn fill(self) -> Result<Self, UiError> {
        if let Some(l) = self.world.get_mut::<LayoutStyle>(self.entity)? {
            l.width = Sizing::FILL;
            l.height = Sizing::FILL;
        }
        Ok(self)
    }

    /// Expand to fill parent width while keeping intrinsic height.
    pub fn fill_width(self) -> Result<Self, UiError> {
        if let Some(l) = self.world.get_mut::<LayoutStyle>(self.entity)? {
            l.width = Sizing::FILL;
        }
        Ok(self)
    }

    /// Cross-axis alignment (`SwiftUI alignment:`).
    pub fn alignment(self, align: Align) -> Result<Self, UiError> {
        if let Some(l) = self.world.get_mut::<LayoutStyle>(self.entity)? {
            l.align = align;
        }
        Ok(self)
    }

    /// Main-axis justification (and vertical alignment inside `ZStack`).
    pub fn justify(self, justify: Justify) -> Result<Self, UiError> {
        if let Some(l) = self.world.get_mut::<LayoutStyle>(self.entity)? {
            l.justify = justify;
        }
        Ok(self)
    }

    /// Position absolutely relative to parent's top-left corner (`SwiftUI .offset(x:y:)`).
    pub fn offset(self, x: f32, y: f32) -> Result<Self, UiError> {
        if let Some(l) = self.world.get_mut::<LayoutStyle>(self.entity)? {
            l.abs_pos = Some(Vec2::new(x, y));
        }
        Ok(self)
    }

    /// Solid SDF fill background (`SwiftUI .background(color)`).
    pub fn background(self, color: Rgba) -> Result<Self, UiError> {
        if let Some(p) = self.world.get_mut::<PaintStyle>(self.entity)? {
            p.bg = color;
        }
        Ok(self)
    }

    /// Rounded-rect corner radius (`SwiftUI .cornerRadius(r)`).
    pub fn corner_radius(self, radius: f32) -> Result<Self, UiError> {
        if let Some(p) = self.world.get_mut::<PaintStyle>(self.entity)? {
            p.radius = radius;
        }
        Ok(self)
    }

    /// Crisp SDF stroke border (`SwiftUI .overlay(RoundedRectangle().stroke(...))`).
    pub fn border(self, color: Rgba, width: f32) -> Result<Self, UiError> {
        if let Some(p) = self.world.get_mut::<PaintStyle>(self.entity)? {
            p.border = color;
            p.border_width = width;
        }
        Ok(self)
    }

    /// Attach an ECS marker tag `T` to this view entity.
    pub fn tag<T: 'static>(self) -> Result<Self, UiError>
    using alloc: Alloc<'a> {
        self.world.add_tag_typed::<T>(self.entity)?;
        Ok(self)
    }
}

// Share advances with extraction, including spaces and missing glyphs.
fn slug_cell<A: Allocator + Copy>(
    table: &SlugFontTable<A>,
    inst: &FontInstanceMeta,
    family: u32,
    ch: char,
) -> (Option<SlugGlyphMeta>, f32) {
    if ch == ' ' {
        return (None, if family == 1 { 0.56 } else { 0.28 });
    }
    let meta = table.lookup_glyph(inst, ch).and_then(|id| table.glyphs.get(blaze_int::idx(id)));
    let Some(meta) = meta else { return (None, 0.50) };
    let advance = if family == 1 {
        0.56
    } else {
        let [_, _, right, _] = meta.bbox;
        (right.max(0.30) + 0.065).clamp(0.24, 0.92)
    };
    (Some(*meta), advance)
}

/// Measure a plain UTF-8 string using `SlugFontTable` outline bounds (matches `extract_slug_insts`).
pub fn measure_ui_slug_text<A: Allocator + Copy>(
    table: &SlugFontTable<A>,
    text: &str,
    size: f32,
    family: u32,
    wght: u32,
    opsz: f32,
) -> Result<f32, UiError> {
    if !size.is_finite() || size < 0.0 || !opsz.is_finite() {
        return Err(UiError::CapacityExceeded);
    }
    let width = if let Some(inst) = table.find_instance(family, wght, opsz) {
        let mut width = 0.0;
        for ch in text.chars() {
            let (_, advance) = slug_cell(table, inst, family, ch);
            width += advance * size;
        }
        width
    } else {
        crate::virtual_list::usize_to_f32(text.chars().count()) * (size * 0.52)
    };
    if !width.is_finite() {
        return Err(UiError::CapacityExceeded);
    }
    Ok(width)
}

fn gpu_vec4(values: [f32; 4]) -> Vec4 {
    let [x, y, z, w] = values;
    vec4(x, y, z, w)
}

fn slug_quad(meta: SlugGlyphMeta, x: f32, baseline: f32, size: f32, color: Rgba) -> Result<SiteInst, UiError> {
    let pad = 1.0 / size.max(1.0);
    let [left, bottom, right, top] = meta.bbox;
    let x0 = left - pad;
    let y0 = bottom - pad;
    let x1 = right + pad;
    let y1 = top + pad;
    let rect = Rect::new(x + x0 * size, baseline - y1 * size, (x1 - x0) * size, (y1 - y0) * size);
    if !rect.is_valid() || meta.band_tf.iter().any(|v| !v.is_finite()) {
        return Err(UiError::InvalidGlyphTable);
    }
    let [gx, gy, gz, gw] = meta.gdata;
    Ok(SiteInst {
        rect: vec4(rect.x, rect.y, rect.w, rect.h),
        a: vec4(x0, y1, x1 - x0, y0 - y1),
        color: gpu_vec4(color.0),
        fx: vec4(site_kind::SLUG_GLYPH, 0.0, 0.0, 0.0),
        band_tf: gpu_vec4(meta.band_tf),
        gdata: uvec4(gx, gy, gz, gw),
    })
}

/// Extract Rust GPU Slug + SDF [`SiteInst`] quads directly from a laid-out SwiftUI ECS tree
/// (`ComputedRect` + `PaintStyle` + `ShapedText<A>` / `LabelText<A>` + `TextStyle`).
///
/// Returns the total number of Slug vector glyphs emitted.
/// Pass the allocator that owns `insts` for growth and use it for teardown.
pub fn extract_slug_insts<A: Allocator + Copy + 'static>(
    world: &World<'_>,
    paint_order: &[Entity],
    table: &SlugFontTable<A>,
    insts: &mut Vec<SiteInst>,
    alloc: A,
) -> Result<u32, UiError> {
    let storage = Erased::new(alloc);
    let mut glyph_count: u32 = 0;

    for &ent in paint_order {
        let Some(cr) = world.get::<ComputedRect>(ent)?.copied() else {
            continue;
        };
        let r = cr.rect;
        if !r.is_valid() || !cr.content_rect.is_valid() {
            return Err(UiError::InvalidEntity(ent));
        }
        if r.is_empty() {
            continue;
        }

        // 1. SDF background fill (`PLATE`) & stroke border (`RING`)
        if let Some(paint) = world.get::<PaintStyle>(ent)?.copied() {
            if !paint.is_finite() {
                return Err(UiError::InvalidEntity(ent));
            }
            let rad = paint.radius.min(r.w * 0.5).min(r.h * 0.5);
            if !paint.bg.is_transparent() {
                with alloc = storage.handle() {
                    insts.try_push(SiteInst {
                        rect: vec4(r.x, r.y, r.w, r.h),
                        a: vec4(rad, rad, rad, rad),
                        color: gpu_vec4(paint.bg.0),
                        fx: vec4(site_kind::PLATE, 0.0, 0.0, 0.0),
                        band_tf: ZERO_V4,
                        gdata: ZERO_U4,
                    })
                }.map_err(|e| UiError::Alloc(e.why))?;
            }
            if paint.border_width > 0.0 && !paint.border.is_transparent() {
                with alloc = storage.handle() {
                    insts.try_push(SiteInst {
                        rect: vec4(r.x, r.y, r.w, r.h),
                        a: vec4(rad, rad, rad, rad),
                        color: gpu_vec4(paint.border.0),
                        fx: vec4(site_kind::RING, 0.0, paint.border_width, 0.0),
                        band_tf: ZERO_V4,
                        gdata: ZERO_U4,
                    })
                }.map_err(|e| UiError::Alloc(e.why))?;
            }
        }

        // 2. HarfBuzz-shaped Slug vector text (`ShapedText<A>`)
        if let Some(shaped) = world.get::<ShapedText<A>>(ent)? {
            let size = shaped.size;
            if size < 0.0 || !(size * shaped.adv_em).is_finite() {
                return Err(UiError::InvalidEntity(ent));
            }
            let baseline_y = cr.content_rect.y + size * 0.90;
            let start_x = cr.content_rect.x;
            for g in shaped.glyphs.as_slice() {
                let gi = blaze_int::idx(g.glyph_id);
                let Some(meta) = table.glyphs.get(gi).copied() else { continue };
                if !meta.drawable {
                    continue;
                }
                let gx = start_x + g.x_em * size;
                if !gx.is_finite() || g.color.0.iter().any(|v| !v.is_finite()) {
                    return Err(UiError::InvalidEntity(ent));
                }
                with alloc = storage.handle() { insts.try_push(slug_quad(meta, gx, baseline_y, size, g.color)?) }
                    .map_err(|e| UiError::Alloc(e.why))?;
                glyph_count = glyph_count.saturating_add(1);
            }
            continue;
        }

        // 3. Plain UTF-8 `Text` entity (`LabelText<A>` + `TextStyle`)
        if let (Some(label), Some(ts)) = (world.get::<LabelText<A>>(ent)?, world.get::<TextStyle>(ent)?.copied()) {
            if !ts.size.is_finite() || ts.size < 0.0 || !ts.opsz.is_finite()
                || ts.color.0.iter().any(|v| !v.is_finite())
            {
                return Err(UiError::InvalidEntity(ent));
            }
            let Some(inst) = table.find_instance(ts.family, ts.weight, ts.opsz).copied() else {
                continue;
            };
            let size = ts.size;
            let baseline_y = cr.content_rect.y + size * 0.90;
            let mut offset = 0.0;
            for ch in label.0.as_str().chars() {
                let (meta, advance) = slug_cell(table, &inst, ts.family, ch);
                if let Some(glyph) = meta {
                    if glyph.drawable {
                        let x = cr.content_rect.x + offset;
                        with alloc = storage.handle() { insts.try_push(slug_quad(glyph, x, baseline_y, size, ts.color)?) }
                            .map_err(|e| UiError::Alloc(e.why))?;
                        glyph_count = glyph_count.saturating_add(1);
                    }
                }
                offset += advance * size;
                if !offset.is_finite() {
                    return Err(UiError::InvalidEntity(ent));
                }
            }
        }
    }

    Ok(glyph_count)
}

#[test]
fn slug_measurement_and_quad_refuse_overflow() {
    let table = SlugFontTable::empty_in(blaze_own::testing::heap().alloc());
    assert!(measure_ui_slug_text(&table, "x", f32::NAN, 0, 400, 14.0).is_err());
    assert!(measure_ui_slug_text(&table, "xx", f32::MAX, 0, 400, 14.0).is_err());
    let meta = SlugGlyphMeta { bbox: [0.0, 0.0, 2.0, 1.0], ..SlugGlyphMeta::default() };
    assert!(slug_quad(meta, 0.0, 0.0, 10.0, Rgba::WHITE).is_ok());
    assert!(slug_quad(meta, 0.0, 0.0, f32::MAX, Rgba::WHITE).is_err());
}
