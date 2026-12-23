//! Deterministic zero-recursion two-pass ECS Layout Engine.
//!
//! Traverses the `ChildOf` hierarchy ordered by [`ChildOrder`] using flat child ranges:
//! - **Pass 1 (bottom-up):** measures intrinsic `(min_w, min_h)` for `Auto`-sized widgets.
//! - **Pass 2 (top-down):** distributes `Fixed`, `Auto`, and `Flex(weight)` space along
//!   `Row` / `Column` / `Stack` containers, applies `padding`, `gap`, `align`, `justify`, and
//!   [`ScrollOffset`], registers rounded GPU clip regions in [`DrawList`], and writes
//!   [`ComputedRect`] back onto every visible UI entity.

use core::alloc::Allocator;

use blaze_ecs::{Entity, World};
use blaze_own::cap::{CompactVec, Vec};
use blaze_own::{Alloc, Erased};

use crate::components::{
    ChildOrder, ComputedRect, Hidden, IntrinsicSize, LabelText, ScrollOffset, SubText,
    TextInputState, WidgetKind,
};
use crate::draw::DrawList;
use crate::error::UiError;
use crate::style::{Align, Direction, Justify, LayoutStyle, PaintStyle, Sizing};
use crate::types::{Rect, Vec2, f64_to_f32};

/// Flattened, deterministically ordered node in the current frame's layout pass.
#[derive(Clone, Copy, Debug)]
pub struct LayoutNode {
    pub entity: Entity,
    pub parent_idx: Option<usize>,
    /// Start of this node’s contiguous child range in `LayoutEngine::nodes`.
    pub first_child: usize,
    pub child_count: usize,
    pub style: LayoutStyle,
    pub intrinsic: Vec2,
    pub rect: Rect,
    pub content_rect: Rect,
    pub clip_id: u32,
    pub child_clip_id: u32,
    pub layer: u8,
}

/// ChildOrder and original sibling index, preserving ties without copying the entity.
type SiblingKey = (u32, u32);

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<SiblingKey>() == 8);

/// Reusable scratch buffers for zero-churn per-frame layout computation.
pub struct LayoutEngine<A: Allocator + Copy> {
    nodes: Vec<LayoutNode>,
    alloc: A,
    /// Children exclude their parent from the world's 32-bit slot space.
    order: CompactVec<SiblingKey>,
    /// Entities in deterministic paint order (base layer first, then overlay layer).
    pub(crate) paint_order: Vec<Entity>,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<LayoutEngine<Alloc<'static>>>() == 72);

impl<A: Allocator + Copy> Drop for LayoutEngine<A> {
    fn drop(&mut self) {
        let storage = Erased::new(self.alloc);
        with alloc = storage.handle() {
            self.nodes.clear_and_free();
            self.order.clear_and_free();
            self.paint_order.clear_and_free();
        }
    }
}

impl<A: Allocator + Copy> LayoutEngine<A> {
    pub(crate) fn allocator(&self) -> A {
        self.alloc
    }

    pub fn nodes(&self) -> &[LayoutNode] {
        self.nodes.as_slice()
    }

    pub fn paint_order(&self) -> &[Entity] {
        self.paint_order.as_slice()
    }

    pub fn new_in(alloc: A) -> Self {
        Self {
            nodes: Vec::new(),
            alloc,
            order: CompactVec::new(),
            paint_order: Vec::new(),
        }
    }
}

impl<A: Allocator + Copy + 'static> LayoutEngine<A> {
    /// Run two-pass layout rooted at `root` inside `viewport`, populating GPU clips in `draw`,
    /// writing [`ComputedRect`] components back into `world`, and returning the number of visited
    /// layout nodes.
    pub fn compute<'a>(
        &mut self,
        world: &mut World<'a>,
        root: Entity,
        viewport: Rect,
        draw: &mut DrawList<A>,
    ) -> Result<u32, UiError>
    using alloc: Alloc<'a> {
        self.compute_with_clip(world, root, viewport, 0, draw)
    }

    /// Run localized two-pass layout on the subtree rooted at layout-boundary `root` inside
    /// `bounds` inheriting `root_clip_id`. Leaves all outside entities untouched!
    pub fn compute_with_clip<'a>(
        &mut self,
        world: &mut World<'a>,
        root: Entity,
        bounds: Rect,
        root_clip_id: u32,
        draw: &mut DrawList<A>,
    ) -> Result<u32, UiError>
    using alloc: Alloc<'a> {
        let storage = Erased::new(self.alloc);
        self.nodes.clear();
        self.paint_order.clear();

        if !world.is_alive(root) || world.has_tag_typed::<Hidden>(root)? {
            return Ok(0);
        }
        if !bounds.is_valid() || !draw.advance_ratio.is_finite() {
            return Err(UiError::InvalidEntity(root));
        }

        // Phase 0: BFS-style iterative tree flattening using O(1) `world.children_slice`.
        let root_style = get_layout_style(world, root)?;
        // A local pass may start below the overlay owner, outside this subtree.
        let inherited_overlay = !draw.full_upload
            && world.get::<ComputedRect>(root)?.map_or(false, |cr| cr.layer == 1);
        with alloc = storage.handle() {
            self.nodes.try_push(LayoutNode {
                entity: root,
                parent_idx: None,
                first_child: 0,
                child_count: 0,
                style: root_style,
                intrinsic: Vec2::ZERO,
                rect: bounds,
                content_rect: bounds.inset(root_style.padding),
                clip_id: root_clip_id,
                child_clip_id: root_clip_id,
                layer: if root_style.overlay || inherited_overlay { 1 } else { 0 },
            })
        }.map_err(|r| UiError::Alloc(r.why))?;

        let live = world.live_count();
        let mut cursor: usize = 0;
        while cursor < self.nodes.len() {
            let (parent_entity, parent_layer) = match self.nodes.get(cursor) {
                Some(n) => (n.entity, n.layer),
                None => break,
            };

            self.order.clear();
            let mut needs_sort = false;
            let mut prev_ord: u32 = 0;
            let children = world.children_slice(parent_entity);
            for (index, &ch) in children.iter().enumerate() {
                if !world.is_alive(ch) || world.has_tag_typed::<Hidden>(ch)? {
                    continue;
                }
                let ord = world.get::<ChildOrder>(ch)?.map_or(u32::MAX, |o| o.0);
                if ord < prev_ord {
                    needs_sort = true;
                }
                prev_ord = ord;
                let index = u32::try_from(index)?;
                with alloc = storage.handle() { self.order.try_push((ord, index)) }
                    .map_err(|r| UiError::Alloc(r.why))?;
            }
            if needs_sort {
                self.order.as_mut_slice().sort_unstable();
            }

            // ChildOf is exclusive. A traversal longer than the live world cannot be a tree.
            let first_child = self.nodes.len();
            let count = self.order.len();
            if count > live.saturating_sub(first_child) {
                return Err(UiError::InvalidEntity(parent_entity));
            }
            for &(_, index) in self.order.as_slice() {
                let &ch = children.get(blaze_int::idx(index)).ok_or(UiError::InvalidEntity(parent_entity))?;
                let st = get_layout_style(world, ch)?;
                let layer = if st.overlay || parent_layer > 0 { 1 } else { 0 };
                with alloc = storage.handle() {
                    self.nodes.try_push(LayoutNode {
                        entity: ch,
                        parent_idx: Some(cursor),
                        first_child: 0,
                        child_count: 0,
                        style: st,
                        intrinsic: Vec2::ZERO,
                        rect: Rect::ZERO,
                        content_rect: Rect::ZERO,
                        clip_id: 0,
                        child_clip_id: 0,
                        layer,
                    })
                }.map_err(|r| UiError::Alloc(r.why))?;
            }
            if let Some(p) = self.nodes.get_mut(cursor) {
                p.first_child = first_child;
                p.child_count = count;
            }
            cursor = cursor.strict_add(1);
        }

        // Phase 1: Bottom-up intrinsic measurement (reverse BFS guarantees children before parent).
        for idx in (0..self.nodes.len()).rev() {
            let (entity, style, first_child, child_count) = match self.nodes.get(idx) {
                Some(n) => (n.entity, n.style, n.first_child, n.child_count),
                None => continue,
            };

            let leaf_size = measure_leaf_intrinsic(world, entity, draw)?;
            if !leaf_size.x.is_finite() || !leaf_size.y.is_finite() || leaf_size.x < 0.0 || leaf_size.y < 0.0 {
                return Err(UiError::InvalidEntity(entity));
            }
            let mut content_w = leaf_size.x;
            let mut content_h = leaf_size.y;

            if child_count > 0 {
                let mut sum_w: f64 = 0.0;
                let mut max_w: f32 = 0.0;
                let mut sum_h: f64 = 0.0;
                let mut max_h: f32 = 0.0;
                let mut flow_count: usize = 0;

                let end = first_child.checked_add(child_count).ok_or(UiError::CapacityExceeded)?;
                let children = self.nodes.as_slice().get(first_child..end)
                    .ok_or(UiError::InvalidEntity(entity))?;
                for cn in children {
                    if cn.style.abs_pos.is_some() {
                        continue;
                    }
                    flow_count = flow_count.strict_add(1);
                    sum_w += f64::from(cn.intrinsic.x);
                    max_w = max_w.max(cn.intrinsic.x);
                    sum_h += f64::from(cn.intrinsic.y);
                    max_h = max_h.max(cn.intrinsic.y);
                }

                let gaps = f64::from(style.gap) * gap_count(flow_count)?;

                match style.dir {
                    Direction::Row => {
                        content_w = content_w.max(f64_to_f32(sum_w + gaps));
                        content_h = content_h.max(max_h);
                    }
                    Direction::Column => {
                        content_w = content_w.max(max_w);
                        content_h = content_h.max(f64_to_f32(sum_h + gaps));
                    }
                    Direction::Stack => {
                        content_w = content_w.max(max_w);
                        content_h = content_h.max(max_h);
                    }
                }
            }

            let raw_w = match style.width {
                Sizing::Fixed(v) => v,
                Sizing::Auto | Sizing::Flex(_) => content_w + style.padding.horizontal(),
            };
            let raw_h = match style.height {
                Sizing::Fixed(v) => v,
                Sizing::Auto | Sizing::Flex(_) => content_h + style.padding.vertical(),
            };
            if !raw_w.is_finite() || !raw_h.is_finite() {
                return Err(UiError::CapacityExceeded);
            }
            let clamped = Vec2::new(
                raw_w.clamp(style.min_w, style.max_w),
                raw_h.clamp(style.min_h, style.max_h),
            );
            if let Some(n) = self.nodes.get_mut(idx) {
                n.intrinsic = clamped;
            }
        }

        // Phase 2: Top-down rect, scroll, and rounded GPU clip assignment.
        for i in 0..self.nodes.len() {
            let (entity, style, rect, clip_id, first_child, child_count) = match self.nodes.get(i) {
                Some(n) => (n.entity, n.style, n.rect, n.clip_id, n.first_child, n.child_count),
                None => continue,
            };

            let content_rect = rect.inset(style.padding);
            if !rect.is_valid() || !content_rect.is_valid() {
                return Err(UiError::InvalidEntity(entity));
            }
            let child_clip_id = if style.clip {
                let rad = world
                    .get_inherited::<PaintStyle>(entity)?
                    .map_or(0.0, |p| p.radius);
                let previous = if draw.full_upload {
                    None
                } else {
                    world.get::<ComputedRect>(entity)?.map(|cr| cr.child_clip_id)
                };
                draw.add_or_reuse_clip(clip_id, rect, rad, previous)?
            } else {
                clip_id
            };

            if let Some(n) = self.nodes.get_mut(i) {
                n.content_rect = content_rect;
                n.child_clip_id = child_clip_id;
            }

            if child_count == 0 && !style.scrollable {
                continue;
            }
            let scroll = world.get::<ScrollOffset>(entity)?.copied().unwrap_or_default();
            if !scroll.x.is_finite() || !scroll.y.is_finite() {
                return Err(UiError::InvalidEntity(entity));
            }
            let end = first_child.checked_add(child_count).ok_or(UiError::CapacityExceeded)?;
            let children = self.nodes.as_mut_slice().get_mut(first_child..end)
                .ok_or(UiError::InvalidEntity(entity))?;
            let updated = place_children(style, rect, content_rect, child_clip_id, children, scroll)?;
            if style.scrollable {
                world.set_copy(entity, updated)?;
            }
        }

        // Phase 3: Build DFS pre-order paint list (base layer then overlay) and write `ComputedRect`.
        for pass_layer in 0u8..=1u8 {
            let mut ni = 0;
            'paint: loop {
                let node = self.nodes.get(ni).ok_or(UiError::InvalidEntity(root))?;
                if node.layer == pass_layer {
                    let paint_seq = u32::try_from(self.paint_order.len())?;
                    with alloc = storage.handle() { self.paint_order.try_push(node.entity) }
                        .map_err(|r| UiError::Alloc(r.why))?;
                    let paint_order = if draw.full_upload {
                        paint_seq
                    } else {
                        world.get::<ComputedRect>(node.entity)?.map_or(paint_seq, |cr| cr.paint_order)
                    };
                    world.set_copy(
                        node.entity,
                        ComputedRect {
                            rect: node.rect,
                            content_rect: node.content_rect,
                            clip_id: node.clip_id,
                            child_clip_id: node.child_clip_id,
                            layer: node.layer,
                            paint_order,
                        },
                    )?;
                }
                // Descend first, then climb past completed sibling ranges.
                // Each edge is followed at most once in each direction per layer.
                if node.child_count != 0 {
                    ni = node.first_child;
                    continue;
                }
                let mut parent = node.parent_idx;
                loop {
                    let Some(pi) = parent else { break 'paint };
                    let p = self.nodes.get(pi).ok_or(UiError::InvalidEntity(root))?;
                    let next = ni.checked_add(1).ok_or(UiError::CapacityExceeded)?;
                    let end = p.first_child.checked_add(p.child_count).ok_or(UiError::CapacityExceeded)?;
                    if next < end {
                        ni = next;
                        break;
                    }
                    ni = pi;
                    parent = p.parent_idx;
                }
            }
        }

        Ok(u32::try_from(self.nodes.len()).unwrap_or(u32::MAX))
    }
}

fn gap_count(count: usize) -> Result<f64, UiError> {
    let gaps = u32::try_from(count.saturating_sub(1))?;
    Ok(f64::from(gaps))
}

fn cross_size(sizing: Sizing, intrinsic: f32, available: f32, stretch: bool) -> f32 {
    match sizing {
        Sizing::Fixed(v) => v,
        Sizing::Flex(_) => available,
        Sizing::Auto => if stretch { available } else { intrinsic },
    }
}

fn cross_offset(align: Align, available: f32, size: f32) -> f64 {
    let extra = f64::from(available) - f64::from(size);
    match align {
        Align::Start | Align::Stretch => 0.0,
        Align::Center => extra * 0.5,
        Align::End => extra,
    }
}

/// Keep the running cursor in f64 until after scroll subtraction. At 2^24 CSS pixels,
/// accumulating in f32 can put arbitrarily many consecutive one-pixel children at the same x.
fn place_children(
    style: LayoutStyle,
    rect: Rect,
    content: Rect,
    clip: u32,
    children: &mut [LayoutNode],
    mut scroll: ScrollOffset,
) -> Result<ScrollOffset, UiError> {
    let mut fixed = 0.0;
    let mut flex = 0.0;
    let mut count = 0usize;
    for child in children.iter() {
        if child.style.abs_pos.is_some() {
            continue;
        }
        count = count.checked_add(1).ok_or(UiError::CapacityExceeded)?;
        let (size, measured) = match style.dir {
            Direction::Row => (child.style.width, child.intrinsic.x),
            Direction::Column => (child.style.height, child.intrinsic.y),
            Direction::Stack => continue,
        };
        match size {
            Sizing::Flex(weight) => flex += f64::from(weight),
            // Intrinsic measurement has already applied the child's min/max to Fixed.
            Sizing::Fixed(_) | Sizing::Auto => fixed += f64::from(measured),
        }
    }
    let gaps = gap_count(count)?;
    let available = match style.dir {
        Direction::Row => content.w,
        Direction::Column => content.h,
        Direction::Stack => 0.0,
    };
    let free = (f64::from(available) - fixed - f64::from(style.gap) * gaps).max(0.0);
    let main_size = |sizing: Sizing, intrinsic: f32| match sizing {
        Sizing::Fixed(_) | Sizing::Auto => intrinsic,
        Sizing::Flex(weight) => {
            if flex > 0.0 { f64_to_f32(free * f64::from(weight) / flex) } else { 0.0 }
        }
    };
    let extra = if flex > 0.0 { 0.0 } else { free };
    let gap = f64::from(style.gap);
    let (start, step) = match style.justify {
        Justify::Start => (0.0, gap),
        Justify::Center => (extra * 0.5, gap),
        Justify::End => (extra, gap),
        Justify::SpaceBetween => (0.0, if gaps > 0.0 { gap + extra / gaps } else { gap }),
    };

    // Resolve extents first so a shrinking list clamps the offset in this very frame.
    let mut cursor = start;
    let mut width = 0.0f64;
    let mut height = 0.0f64;
    for child in children.iter_mut() {
        let s = child.style;
        let abs = s.abs_pos.is_some();
        let stretch = !abs && style.align == Align::Stretch;
        let w = if !abs && style.dir == Direction::Row {
            main_size(s.width, child.intrinsic.x)
        } else {
            cross_size(s.width, child.intrinsic.x, content.w, stretch)
        };
        let h = if !abs && style.dir == Direction::Column {
            main_size(s.height, child.intrinsic.y)
        } else {
            cross_size(s.height, child.intrinsic.y, content.h, stretch)
        };
        if !w.is_finite() || !h.is_finite() {
            return Err(UiError::CapacityExceeded);
        }
        let w = w.clamp(s.min_w, s.max_w);
        let h = h.clamp(s.min_h, s.max_h);
        child.clip_id = if s.overlay { 0 } else { clip };
        if let Some(p) = s.abs_pos {
            child.rect = Rect::new(rect.x + p.x, rect.y + p.y, w, h);
            continue;
        }
        child.rect = Rect::new(0.0, 0.0, w, h);
        let w = f64::from(w);
        let h = f64::from(h);
        match style.dir {
            Direction::Row => {
                width = width.max(cursor + w);
                height = height.max(h);
                cursor += w + step;
            }
            Direction::Column => {
                width = width.max(w);
                height = height.max(cursor + h);
                cursor += h + step;
            }
            Direction::Stack => {
                width = width.max(w);
                height = height.max(h);
            }
        }
    }
    if style.scrollable {
        scroll.content_w = f64_to_f32(width);
        scroll.content_h = f64_to_f32(height);
        if !scroll.content_w.is_finite() || !scroll.content_h.is_finite() {
            return Err(UiError::CapacityExceeded);
        }
        scroll.x = scroll.x.clamp(0.0, f64_to_f32((width - f64::from(content.w)).max(0.0)));
        scroll.y = scroll.y.clamp(0.0, f64_to_f32((height - f64::from(content.h)).max(0.0)));
    }

    cursor = start;
    for child in children {
        if child.style.abs_pos.is_some() {
            continue;
        }
        let r = &mut child.rect;
        let (x, y) = match style.dir {
            Direction::Row => {
                let x = cursor;
                cursor += f64::from(r.w) + step;
                (x, cross_offset(style.align, content.h, r.h))
            }
            Direction::Column => {
                let y = cursor;
                cursor += f64::from(r.h) + step;
                (cross_offset(style.align, content.w, r.w), y)
            }
            Direction::Stack => {
                let space = f64::from(content.h) - f64::from(r.h);
                let y = match style.justify {
                    Justify::Start | Justify::SpaceBetween => 0.0,
                    Justify::Center => space * 0.5,
                    Justify::End => space,
                };
                (cross_offset(style.align, content.w, r.w), y)
            }
        };
        r.x = f64_to_f32(f64::from(content.x) + (x - f64::from(scroll.x)));
        r.y = f64_to_f32(f64::from(content.y) + (y - f64::from(scroll.y)));
    }
    Ok(scroll)
}

/// Returns `true` when `style` establishes a layout containment boundary whose outer box cannot
/// be affected by descendant intrinsic sizes.
#[inline]
pub const fn is_layout_boundary(style: LayoutStyle) -> bool {
    // Clipping or scrolling changes visibility, but an Auto ancestor still reads our intrinsic size.
    matches!(style.width, Sizing::Fixed(_)) && matches!(style.height, Sizing::Fixed(_))
}

/// Flex widths are allocated by the parent, but their intrinsic widths still
/// propagate through other flex containers into an auto-sized ancestor.
pub(crate) fn text_affects_layout<'a>(
    world: &World<'a>,
    mut entity: Entity,
) -> Result<bool, UiError>
using alloc: Alloc<'a> {
    let mut remaining = world.live_count();
    loop {
        remaining = remaining.checked_sub(1).ok_or(UiError::CapacityExceeded)?;
        let style = get_layout_style(world, entity)?;
        match style.width {
            Sizing::Fixed(_) => return Ok(false),
            Sizing::Auto => return Ok(true),
            Sizing::Flex(_) => {
                if style.abs_pos.is_some() {
                    return Ok(false);
                }
                let Some(parent) = world.parent_of(entity)? else { return Ok(false) };
                entity = parent;
            }
        }
    }
}

fn get_layout_style<'a>(
    world: &World<'a>,
    entity: Entity,
) -> Result<LayoutStyle, UiError>
using alloc: Alloc<'a> {
    let style = world.get_inherited::<LayoutStyle>(entity)?.copied().unwrap_or_default();
    if !style.is_valid() {
        return Err(UiError::InvalidEntity(entity));
    }
    Ok(style)
}

fn measure_leaf_intrinsic<'a, A: Allocator + Copy + 'static>(
    world: &World<'a>,
    entity: Entity,
    draw: &DrawList<A>,
) -> Result<Vec2, UiError>
using alloc: Alloc<'a> {
    let paint = world.get_inherited::<PaintStyle>(entity)?;
    if paint.map_or(false, |p| !p.is_finite()) {
        return Err(UiError::InvalidEntity(entity));
    }
    if let Some(intr) = world.get::<IntrinsicSize>(entity)? {
        return Ok(intr.0);
    }
    let kind = world
        .get::<WidgetKind>(entity)?
        .copied()
        .unwrap_or(WidgetKind::Container);
    let font_px = paint.map_or(12.5, |p| p.text_size);
    let label_w = world
        .get::<LabelText<A>>(entity)?
        .map_or(0.0, |l| draw.measure_text(l.0.as_str(), font_px));
    let sub_w = world
        .get::<SubText<A>>(entity)?
        .map_or(0.0, |s| draw.measure_text(s.0.as_str(), font_px * 0.92));

    Ok(match kind {
        WidgetKind::Label => Vec2::new(label_w, font_px * 1.35),
        WidgetKind::Button | WidgetKind::DockTab => {
            Vec2::new(label_w + sub_w + 18.0, (font_px * 1.4).max(24.0))
        }
        WidgetKind::Badge => Vec2::new(label_w + 12.0, (font_px * 1.25).max(18.0)),
        WidgetKind::Toggle => Vec2::new(label_w + 44.0, 24.0),
        WidgetKind::Slider => Vec2::new((label_w + 120.0).max(160.0), 26.0),
        WidgetKind::TextInput => {
            let txt_w = world
                .get::<TextInputState<A>>(entity)?
                .map_or(80.0, |s| {
                    let display = if s.text.is_empty() { s.placeholder.as_str() } else { s.text.as_str() };
                    draw.measure_text(display, font_px).max(80.0)
                });
            Vec2::new(txt_w + 16.0, 26.0)
        }
        WidgetKind::TreeRow => Vec2::new(label_w + sub_w + 28.0, 22.0),
        WidgetKind::PropertyRow => Vec2::new(label_w + sub_w + 24.0, 24.0),
        WidgetKind::Tooltip => Vec2::new(label_w + 18.0, (font_px * 1.5).max(24.0)),
        WidgetKind::Container | WidgetKind::Panel | WidgetKind::Card | WidgetKind::Toolbar
        | WidgetKind::Canvas | WidgetKind::DockSplit | WidgetKind::DockLeaf => Vec2::ZERO,
    })
}

#[test]
fn invalid_inputs_cannot_hide_behind_clamps_or_insets() {
    let style = LayoutStyle::row();
    assert!(!style.width(Sizing::Flex(f32::NAN)).is_valid());
    assert!(!style.height(Sizing::Fixed(f32::INFINITY)).is_valid());
    assert!(!style.pad(crate::Edges::all(f32::NAN)).is_valid());
    assert!(!(LayoutStyle { max_w: f32::INFINITY, ..style }).is_valid());
    assert!(!(PaintStyle { radius: f32::NAN, ..PaintStyle::default() }).is_finite());
    assert!(!Rect::new(16_777_216.0, 0.0, 1.0, 1.0).is_valid());
    assert!(!is_layout_boundary(style.scrollable(true)));
}

#[test]
fn child_positions_use_the_clamped_scroll_without_losing_small_steps() {
    let big = 16_777_216.0;
    let style = LayoutStyle::row().gap(0.0).scrollable(true);
    let bounds = Rect::new(1.0, 0.0, 2.0, 1.0);
    let child = LayoutNode {
        entity: Entity::NULL,
        parent_idx: None,
        first_child: 0,
        child_count: 0,
        style: LayoutStyle { max_w: big, ..LayoutStyle::default() },
        intrinsic: Vec2::new(1.0, 1.0),
        rect: Rect::ZERO,
        content_rect: Rect::ZERO,
        clip_id: 0,
        child_clip_id: 0,
        layer: 0,
    };
    let mut children = [child; 3];
    children[0].intrinsic.x = big;
    let scroll = ScrollOffset { x: f32::MAX, ..ScrollOffset::default() };
    let Ok(updated) = place_children(style, bounds, bounds, 0, &mut children, scroll) else {
        panic!("initial layout failed");
    };
    assert_eq!(updated.x, big);
    assert_eq!(children[1].rect.x, 1.0);
    assert_eq!(children[2].rect.x, 2.0);
    let narrow = Rect::new(0.0, 0.0, 1.0, 1.0);
    let Ok(tail) = place_children(style, narrow, narrow, 0, &mut children[..2], scroll) else {
        panic!("tail layout failed");
    };
    assert_eq!(tail.x, big);
    assert_eq!(children[1].rect.x, 0.0);
    let Ok(empty) = place_children(style, bounds, bounds, 0, &mut [], updated) else {
        panic!("empty layout failed");
    };
    assert_eq!(empty, ScrollOffset::default());
}
