//! The one layout pass, a hot-swappable module. A single system runs on every root `Node` (a node whose parent is not a
//! Node), gathers its subtree into the pure solver ([`solve`]), and writes `Laid` back where it changed; a root whose inputs
//! are what they were when it was last solved is left as it is. It keeps nothing else: text sizes come from the `Intrinsic`
//! component the host's typesetter writes ([`typeset`]), the room from the `Viewport` singleton. Overlays (`(AnchoredTo, node)`) are laid out as roots and placed against the anchor's `Laid` of the last
//! frame (one frame of lag while the anchor moves), kept in the viewport, or a `Windowed` one on the `Screen`. Every scroll gets its content's `ScrollExtent`, and its overlay
//! scroller's parts (`ScrollerPart`) are placed over it from that, its `ScrollState` and its `ScrollerState`
//! ([`harness_native_ui_layout_api::scroller_axis`]).
use std::collections::HashMap;

use blaze_hash::Fnv1a64;
use harness_native_ui_layout_api::{Align, Justify, Opens, SizeKind};
use harness_native_flecs::prelude::*;
use harness_native_ui_layout_api::{
    AlignSelf, AlignmentGuide, AnchoredTo, Aspect, Background, Centre, Collapse, FixedSize, Flex, FlexAxis, Grid, GridColumn, GridColumns, GridRow, GrowLimit, Intrinsic, Lazy,
    LaysAtRest, LazyIndex, LazyRange, LayoutPriority, NoScroller, Overlay, Padding, RestSize, SafeAreaInset, SafeAreaPadding, ScrollExtent, ScrollFed, ScrollState, Scroller,
    ScrollAxis, ScrollerPart, ScrollerState, Screen, ShrinkFirst, Side, Size, Sizing, Viewport, ViewThatFits, scroller_axis,
};
use harness_native_ui_node_api::{Clip, Hidden, Hosted, Laid, Node, Offscreen, Placed, Windowed};

pub mod solve;
pub mod typeset;
pub use solve::{GridSpec, Item, LazySpec, LimitSpec, Role, anchored, lazy_range, shift, solve};
pub use typeset::{Estimate, Measure, elide, typeset};

/// Read one node's layout components into an [`Item`] (inherited values included).
fn read(e: EntityView<'_>) -> Item {
    let size = e.try_cloned::<&Size>().unwrap_or_default();
    let pad = e.try_cloned::<&Padding>().unwrap_or_default();
    let intr = e.try_cloned::<&Intrinsic>().unwrap_or_default();
    let scroll = e.try_cloned::<&ScrollState>().unwrap_or_default();
    let fixed = e.try_cloned::<&FixedSize>().unwrap_or_default();
    let safe = e.try_cloned::<&SafeAreaInset>().unwrap_or_default();
    let safe_pad = e.try_cloned::<&SafeAreaPadding>().unwrap_or_default();
    // A scroller's part lies over its scroll out of the flow; where, `place_scrollers` says after the solve.
    let role = if e.has(Background::id()) {
        Role::Background
    } else if e.has(Overlay::id()) || e.has(ScrollerPart::id()) {
        Role::Overlay
    } else {
        Role::Flow
    };
    let grid = e.try_cloned::<&Grid>().map(|g| {
        // Its columns are the GridColumn children (not Nodes), in the order they were declared.
        let mut cols: Vec<(u64, GridColumn)> = Vec::new();
        e.each_child(|c| {
            if let Some(col) = c.try_cloned::<&GridColumn>() {
                cols.push((c.id().0, col));
            }
        });
        cols.sort_by_key(|(id, _)| *id);
        GridSpec { hgap: g.hgap, vgap: g.vgap, align: g.align, valign: g.valign, cols: cols.into_iter().map(|(_, c)| (c.align, c.w)).collect() }
    });
    Item {
        id: e.id().0,
        size: [size.w, size.h],
        flex: e.try_cloned::<&Flex>().unwrap_or_default(),
        pad: [pad.l, pad.r, pad.t, pad.b],
        aspect: e.try_cloned::<&Aspect>().map_or(0.0, |a| a.ratio),
        intrinsic: [intr.w, intr.h],
        baseline: [intr.base, intr.last],
        scroll: [scroll.x, scroll.y],
        scrolls: e.has(ScrollState::id()),
        centre: e.try_cloned::<&Centre>().map(|c| c.at),
        align_self: e.try_cloned::<&AlignSelf>().map(|a| a.align),
        guide: e.try_cloned::<&AlignmentGuide>().map_or([0.0; 2], |g| [g.dx, g.dy]),
        // `ShrinkFirst` (ui.Lead) is a priority below the default 0, unless the node says its own.
        priority: e.try_cloned::<&LayoutPriority>().map_or(if e.has(ShrinkFirst::id()) { -1.0 } else { 0.0 }, |p| p.value),
        fixed: [fixed.h, fixed.v],
        role,
        grid,
        grid_row: e.has(GridRow::id()),
        adaptive: e.try_cloned::<&GridColumns>().map(|g| [g.min, g.max]),
        lazy: e.try_cloned::<&Lazy>().map(|l| LazySpec { count: l.count, row: l.row, overscan: l.overscan }),
        lazy_index: e.try_cloned::<&LazyIndex>().map(|l| l.i),
        fits: e.has(ViewThatFits::id()),
        clip: e.has(Clip::id()),
        safe: [safe.l, safe.r, safe.t, safe.b],
        safe_pad: [safe_pad.l, safe_pad.r, safe_pad.t, safe_pad.b],
        limit: e.try_cloned::<&GrowLimit>().map(|g| LimitSpec { share: g.share, keep: g.keep, max: size.h.max }),
        rest: e.try_cloned::<&RestSize>().map(|r| r.len),
        at_rest: e.has(LaysAtRest::id()),
        ..Item::default()
    }
}

/// Gather the Node subtree under `e` into `items`, returning its index. Child order is flecs's child order, which is
/// layout order when the container carries `OrderedChildren`. A `Collapse` node (placed, so a root of its own) is a
/// stand-in here: a fixed box its laid size, `k` of it along the main axis; `ghosts` gets its index and that size.
fn gather<'a>(e: EntityView<'a>, items: &mut Vec<Item>, ghosts: &mut Vec<(usize, Laid)>, bars: &mut Vec<Bar>) -> Option<usize> {
    let at = items.len();
    let item = read(e);
    let row = item.flex.axis == FlexAxis::Row;
    items.push(item);
    let mut children = Vec::new();
    for c in harness_native_ui_node_api::children(e) {
        // A placed node is a root of its own, not a part of this flow; a collapsing one keeps a share of its spot.
        if c.has(Placed::id()) {
            let (Some(k), Some(l)) = (c.try_cloned::<&Collapse>(), c.try_cloned::<&Laid>()) else { continue };
            if c.has(Background::id()) || c.has(Overlay::id()) {
                continue;
            }
            let dims = if row { [collapsed(l.w, k.k), l.h] } else { [l.w, collapsed(l.h, k.k)] };
            let size = dims.map(Sizing::fixed);
            let i = items.len();
            ghosts.push((i, l));
            children.push(i);
            items.push(Item { id: c.id().0, size, ..Item::default() });
            continue;
        }
        let i = gather(c, items, ghosts, bars)?;
        children.push(i);
        if let Some(part) = c.try_cloned::<&ScrollerPart>() {
            bars.push(Bar::read(e, at, i, part));
        }
    }
    items.get_mut(at)?.children = children;
    Some(at)
}

/// A scroller's part (`ScrollerPart`) as layout places it: its item, its scroll's item, and what of the scroll it is placed
/// from (read before the solve, so the root's inputs cover them).
struct Bar {
    item: usize,
    scroll: usize,
    part: ScrollerPart,
    /// The scroll's `Scroller`; None (no Scroller, or `NoScroller`) keeps the part hidden.
    look: Option<Scroller>,
    /// How wide the knob is (0 thin, 1 wide), and whether the scroller shows at all.
    wide: f32,
    shown: bool,
    /// The extent its host feeds (`ScrollFed`), instead of the one layout measures.
    fed: Option<[f32; 2]>,
}

impl Bar {
    fn read(scroll: EntityView<'_>, at: usize, item: usize, part: ScrollerPart) -> Self {
        let st = scroll.try_cloned::<&ScrollerState>().unwrap_or_default();
        let look = scroll.try_cloned::<&Scroller>().filter(|_| !scroll.has(NoScroller::id()));
        let fed = scroll.has(ScrollFed::id()).then(|| scroll.try_cloned::<&ScrollExtent>().map_or([0.0; 2], |x| [x.w, x.h]));
        Self { item, scroll: at, part, look, wide: st.wide(part.axis), shown: st.shown.x > 0.01, fed }
    }

    /// The words the root's inputs take from it.
    fn words(&self) -> [u64; 9] {
        let f = |v: f32| u64::from(v.to_bits());
        let [fed_w, fed_h] = self.fed.unwrap_or([-1.0; 2]);
        let c = self.look.unwrap_or_default();
        [
            u64::try_from(self.item).unwrap_or(u64::MAX),
            u64::from(self.look.is_some()) | u64::from(self.shown) << 1 | u64::from(self.part.track) << 2 | u64::from(self.part.axis == ScrollAxis::X) << 3,
            f(self.wide),
            f(fed_w),
            f(fed_h),
            f(c.thin),
            f(c.wide),
            f(c.inset),
            f(c.min),
        ]
    }
}

/// How far a scrolling item's content reaches (`[w, h]` points, its padding included, at least its own size): its flow
/// children's laid rectangles from where its content starts unscrolled.
fn extent(items: &[Item], it: &Item) -> [f32; 2] {
    let [sx, sy] = it.scroll;
    let [_, right, _, bottom] = it.pad;
    let (ox, oy) = (it.out.x - sx, it.out.y - sy);
    let [mut w, mut h] = [it.out.w, it.out.h];
    for k in it.children.iter().filter_map(|&c| items.get(c)) {
        if k.role != Role::Flow || k.hidden {
            continue;
        }
        w = w.max(k.out.x + k.out.w - ox + right);
        h = h.max(k.out.y + k.out.h - oy + bottom);
    }
    [w, h]
}

/// After the solve: each scroll's extent, then its scroller's parts placed from it (`scroller_axis`), hidden while the
/// scroller is or where the content does not move that way. Returns the measured extents (the item and `[w, h]`).
fn place_scrollers(items: &mut [Item], bars: &[Bar]) -> Vec<(usize, [f32; 2])> {
    let extents: Vec<_> = items.iter().enumerate().filter(|(_, it)| it.scrolls).map(|(i, it)| (i, extent(items, it))).collect();
    for b in bars {
        // Extents are collected in item order.
        let measured = match extents.binary_search_by_key(&b.scroll, |&(i, _)| i) {
            Ok(at) => extents.get(at).map(|&(_, size)| size),
            Err(_) => None,
        };
        let geom = items.get(b.scroll).and_then(|s| {
            let laid = [s.out.x, s.out.y, s.out.w, s.out.h];
            scroller_axis(b.look.as_ref()?, laid, b.fed.or(measured)?, s.scroll, b.wide, b.part.axis)
        });
        let show = b.shown && (!b.part.track || b.wide > 0.01);
        if let Some(item) = items.get_mut(b.item) {
            item.hidden = !show || geom.is_none();
            if let Some(g) = geom.filter(|_| show) {
                let [x, y, w, h] = if b.part.track { g.track } else { g.knob };
                item.out = Laid { x, y, w, h };
            }
        }
    }
    extents
}

/// How long a collapsing node stands in its parent's flow: `k` (clamped to 0..1, a spring overshoots) of `len`.
fn collapsed(len: f32, k: f32) -> f32 {
    len * k.clamp(0.0, 1.0)
}

/// Fold `words` into the running hash `h`, one FNV-1a step a whole 64-bit word ([`Fnv1a64::word`], not eight byte steps:
/// every layout pass, more than one a frame, folds some 40 words of every gathered node of every root). Its value is an
/// in-process cache key (same inputs, same places).
fn mix(h: u64, words: impl IntoIterator<Item = u64>) -> u64 {
    words.into_iter().fold(Fnv1a64::from_state(h), Fnv1a64::word).get()
}

fn align_word(align: Align) -> u64 {
    match align {
        Align::Start => 0,
        Align::Center => 1,
        Align::End => 2,
        Align::Stretch => 3,
        Align::FirstBaseline => 4,
        Align::LastBaseline => 5,
    }
}

fn size_word(kind: SizeKind) -> u64 {
    match kind {
        SizeKind::Fit => 0,
        SizeKind::Grow => 1,
        SizeKind::Fixed => 2,
        SizeKind::Percent => 3,
    }
}

/// What a root's places are made from: every gathered node's inputs and the tree's shape, the room, where the root was given
/// and the anchor it opens against. The same inputs give the same places.
fn inputs(items: &[Item], room: [f32; 2], given: Option<Laid>, anchor: Option<(Laid, Side)>) -> u64 {
    let rect = |l: Laid| [l.x, l.y, l.w, l.h].map(|v| u64::from(v.to_bits()));
    let mut h = mix(blaze_hash::fnv::FNV64_OFFSET, room.map(|v| u64::from(v.to_bits())));
    h = mix(h, given.map(rect).into_iter().flatten());
    if let Some((a, side)) = anchor {
        let edge = match side.edge { Opens::Top => 0, Opens::Bottom => 1, Opens::Left => 2, Opens::Right => 3 };
        h = mix(h, rect(a).into_iter().chain([edge, u64::from(side.dx.to_bits()), u64::from(side.dy.to_bits()), align_word(side.align)]));
    }
    for it in items {
        let sizing = |s: Sizing| [size_word(s.kind), u64::from(s.value.to_bits()), u64::from(s.min.to_bits()), u64::from(s.max.to_bits())];
        let f = it.flex;
        let axis = match f.axis { FlexAxis::Row => 0, FlexAxis::Column => 1, FlexAxis::Z => 2 };
        let justify = match f.justify { Justify::Start => 0, Justify::Center => 1, Justify::End => 2, Justify::SpaceBetween => 3 };
        h = mix(h, [it.id, axis, u64::from(f.gap.to_bits()), align_word(f.align), justify, u64::from(f.wrap)]);
        h = mix(h, it.size.into_iter().flat_map(sizing));
        h = mix(h, it.pad.iter().chain(&it.intrinsic).chain(&it.scroll).chain([&it.aspect]).map(|v| u64::from(v.to_bits())));
        h = mix(h, [it.centre.map_or(u64::MAX, |c| u64::from(c.to_bits())), u64::try_from(it.children.len()).unwrap_or(u64::MAX)]);
        h = mix(h, it.children.iter().map(|&c| u64::try_from(c).unwrap_or(u64::MAX)));
        h = extras(h, it);
    }
    h
}

/// The SwiftUI-vocabulary inputs of one item (alignment, priority, grid, lazy, safe area), folded into `h` for [`inputs`]
/// in the order they were once gathered into a list, with no list: nothing is allocated per item per pass.
fn extras(h: u64, it: &Item) -> u64 {
    let f = |v: f32| u64::from(v.to_bits());
    let [dx, dy] = it.guide;
    let [horizontal, vertical] = it.fixed;
    let [first, last] = it.baseline;
    let mut h = mix(h, [
        it.align_self.map_or(u64::MAX, align_word),
        f(dx),
        f(dy),
        f(it.priority),
        u64::from(horizontal) | u64::from(vertical) << 1 | u64::from(it.grid_row) << 2 | u64::from(it.fits) << 3 | u64::from(it.clip) << 4 | u64::from(it.scrolls) << 5 | u64::from(it.at_rest) << 6,
        it.rest.map_or(u64::MAX, f),
        match it.role { Role::Flow => 0, Role::Background => 1, Role::Overlay => 2 },
        f(first),
        f(last),
        it.lazy_index.map_or(u64::MAX, u64::from),
    ]);
    h = mix(h, it.safe.iter().map(|&s| f(s)));
    h = mix(h, it.safe_pad.iter().map(|&b| u64::from(b)));
    h = mix(h, it.adaptive.into_iter().flatten().map(f));
    h = mix(h, it.limit.into_iter().flat_map(|l| [f(l.share), f(l.keep), f(l.max)]));
    h = mix(h, it.lazy.into_iter().flat_map(|l| [u64::from(l.count), f(l.row), u64::from(l.overscan)]));
    if let Some(g) = &it.grid {
        h = mix(h, [f(g.hgap), f(g.vgap), align_word(g.align), align_word(g.valign)]);
        h = mix(h, g.cols.iter().flat_map(|(a, s)| [align_word(*a), size_word(s.kind), f(s.value), f(s.min), f(s.max)]));
    }
    h
}

/// Create the layout system in the module scope; deleting that scope removes it before unloading.
pub fn install(world: WorldRef<'_>) {
    // Each root's inputs when it was last solved: a root whose inputs are the same keeps the places it has. Layout runs more
    // than once a frame (the host lays its views out again once it has synced them), and most roots are still.
    let mut solved: HashMap<u64, u64> = HashMap::new();
    // In its own phase, after everything that sizes nodes. It writes every node's Laid (and LazyRange; its Hidden tags go
    // in the same merge) through the stage; `writes` makes flecs merge them before the systems after it in the same pass
    // (hits, matched geometry, the draw pass), so none of them reads the last pass's places. Without it (and with flecs
    // ordering a phase by recycled entity ids) a zoom drew a frame of the old layout and the selection pill chased it.
    world.system_named::<&Node>("UiLayout").without(Hosted::id()).without(Offscreen::id()).phase(Phase::Layout).reads(ScrollerState::id()).writes(Laid::id()).writes(LazyRange::id()).writes(ScrollExtent::id()).each_iter(move |it, row, _| {
        let e = it.entity(row);
        let placed = e.has(Placed::id());
        if !placed && e.parent().is_some_and(|p| p.has(Node::id())) {
            return;
        }
        let w = it.world();
        let [vw, vh] = w.try_get::<&Viewport>(|v| [v.w, v.h]).unwrap_or([0.0; 2]);
        // A windowed overlay is laid out in, placed against and kept on the screen (its own window reaches past the main
        // one's edge); everything else in the viewport. A world with no screen has the viewport for one (Screen's doc).
        let area = if e.has(Windowed::id()) {
            w.try_get::<&Screen>(|s| [s.x, s.y, s.w, s.h]).unwrap_or([0.0, 0.0, vw, vh])
        } else {
            [0.0, 0.0, vw, vh]
        };
        let [ax, ay, aw, ah] = area;
        let room = [aw, ah];
        let mut items = Vec::new();
        let mut ghosts = Vec::new();
        let mut bars = Vec::new();
        let Some(root) = gather(e, &mut items, &mut ghosts, &mut bars) else { return };
        let anchor = e.target(AnchoredTo::id(), 0).and_then(|a| a.try_cloned::<&Laid>());
        // A placed node with nothing to open against keeps the place and size it was given: its children go inside it.
        let given = e.try_cloned::<&Laid>().filter(|_| placed && anchor.is_none());
        if let Some(l) = given {
            let Some(item) = items.get_mut(root) else { return };
            item.size = [Sizing::fixed(l.w), Sizing::fixed(l.h)];
        }
        let side = anchor.map(|a| (a, e.try_cloned::<&Side>().unwrap_or_default()));
        let corner = [ax, ay].map(|v| u64::from(v.to_bits()));
        let key = mix(mix(inputs(&items, room, given, side), corner), bars.iter().flat_map(Bar::words));
        if solved.get(&e.id().0) == Some(&key) {
            return;
        }
        solve(&mut items, root, room);
        if let Some(l) = given {
            shift(&mut items, root, l.x, l.y);
        }
        if let Some((anchor, side)) = side {
            let Some(item) = items.get(root) else { return };
            let [x, y] = anchored(anchor, [item.out.w, item.out.h], side, area);
            shift(&mut items, root, x, y);
        }
        // A stand-in moves its node with the flow; the node keeps its own size (its own root lays its children out in it).
        for &(i, l) in &ghosts {
            let Some(item) = items.get_mut(i) else { return };
            item.out.w = l.w;
            item.out.h = l.h;
        }
        for (i, [ew, eh]) in place_scrollers(&mut items, &bars) {
            let Some(item) = items.get(i) else { return };
            let ent = w.entity_from_id(item.id);
            let x = ScrollExtent { w: ew, h: eh };
            if !ent.has(ScrollFed::id()) && ent.try_cloned::<&ScrollExtent>() != Some(x) {
                ent.set(x);
            }
        }
        for item in &items {
            let ent = w.entity_from_id(item.id);
            if ent.try_cloned::<&Laid>() != Some(item.out) {
                ent.set(item.out);
            }
            if item.hidden != ent.has(Hidden::id()) {
                if item.hidden {
                    ent.add(Hidden::id());
                } else {
                    ent.remove(Hidden::id());
                }
            }
            if let Some((first, last)) = item.range {
                let r = LazyRange { first, last };
                if ent.try_cloned::<&LazyRange>() != Some(r) {
                    ent.set(r);
                }
            }
        }
        if solved.len() > 4096 {
            solved.clear();
        }
        solved.insert(e.id().0, key);
    });
}

harness_native_api::module!(
    "layout",
    install,
    [harness_native_api::API_LAYOUTS, harness_native_ui_node_api::API_LAYOUTS, harness_native_ui_layout_api::API_LAYOUTS, harness_native_ui_look_api::API_LAYOUTS]
);

#[cfg(test)]
mod tests {
    use super::collapsed;

    /// A spring that overshoots past 0 or 1 still stands between none and all of the node.
    #[test]
    fn collapsed_clamps_the_share() {
        assert_eq!(collapsed(28.0, 0.5), 14.0);
        assert_eq!(collapsed(28.0, -0.1), 0.0);
        assert_eq!(collapsed(28.0, 1.2), 28.0);
    }
}
