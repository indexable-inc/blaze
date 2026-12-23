//! Ergonomic high-level [`UiContext`] owning the relational ECS [`World`], glitch-free push-pull
//! [`ReactiveGraph`], `IsA` [`StylePrefabs`], incremental [`LayoutEngine`], [`DockWorkspace`],
//! [`InputState`], and retained [`DrawList`] with $O(\Delta)$ GPU slab patching.

use core::alloc::Allocator;

use blaze_ecs::guarded::{CapStringWriter, dismiss_in, guard, guard_in};
use blaze_ecs::{ChildOf, Entity, IsA, Memo, ReactiveGraph, ReadCx, Signal, World};
use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, BTreeSet, DropWith, Erased, String as OwnString};

use crate::components::{
    ActionTag, BadgeTone, CanvasBatch, ChildOrder, ComputedRect, Focusable, FrameStats,
    Interactive, LabelText, ScrollOffset, SliderState, SubText, TextInputState, ToggleState,
    TreeRowState, WidgetKind, register_ui_schema,
};
use crate::dock::{DockTab, DockWorkspace};
use crate::draw::DrawList;
use crate::error::UiError;
use crate::extract::{extract_dock_chrome, extract_entities, patch_entity_gpu};
use crate::input::{CursorHint, InputEvent, InputState, UiEvent};
use crate::layout::{LayoutEngine, is_layout_boundary};
use crate::style::{Align, Direction, LayoutStyle, PaintStyle, Sizing, StylePrefabs};
use crate::types::{Edges, Rect, Theme, ThemeKind};

pub(crate) fn write_text(out: &mut String, args: core::fmt::Arguments<'_>) -> Result<(), UiError>
using alloc: Alloc<'_> {
    let mut writer = CapStringWriter::new(out, alloc);
    let result = core::fmt::write(&mut writer, args);
    writer.finish()?;
    Ok(result?)
}

pub(crate) fn spawn_ordered<'a>(world: &mut World<'a>, name: &str, order: u32) -> Result<Entity, UiError>
using alloc: Alloc<'a> {
    if world.entity_by_name(name).is_none() {
        return Ok(world.spawn_named(name)?);
    }
    // Reserve the separator and all ten decimal digits of a u32.
    let mut unique = String::try_with_capacity(name.len().saturating_add(11))?;
    let result = write_text(&mut unique, format_args!("{name}#{order}"))
        .and_then(|()| world.spawn_named(unique.as_str()).map_err(UiError::from));
    unique.drop_with(alloc);
    result
}

#[derive(Clone, Copy)]
enum BindingMemo<A: Allocator + Copy + 'static> {
    Label(Memo<OwnString<A>>),
    SubText(Memo<OwnString<A>>),
    Toggle(Memo<bool>),
    BadgeTone(Memo<BadgeTone>),
}

impl<A: Allocator + Copy + 'static> BindingMemo<A> {
    fn node_id(self) -> blaze_ecs::NodeId {
        match self {
            Self::Label(m) | Self::SubText(m) => m.node_id(),
            Self::Toggle(m) => m.node_id(),
            Self::BadgeTone(m) => m.node_id(),
        }
    }
}

#[derive(Clone, Copy)]
struct ReactiveBinding<A: Allocator + Copy + 'static> {
    entity: Entity,
    memo: BindingMemo<A>,
    last_epoch: u64,
}

/// Complete `#![no_std]` incremental relational ECS UI context.
#[blaze::linear]
pub struct UiContext<'a, A: Allocator + Copy + 'static> {
    alloc: A,
    pub world: World<'a>,
    /// Glitch-free push-pull reactive signal/memo graph (Solid / Svelte 5 Runes runtime).
    pub reactive: ReactiveGraph<'a>,
    pub theme: Theme,
    pub prefabs: StylePrefabs,
    pub root: Entity,
    pub dock: DockWorkspace<A>,
    pub layout: LayoutEngine<A>,
    pub input: InputState<A>,
    pub draw: DrawList<A>,
    scratch_draw: DrawList<A>,
    bindings: Vec<ReactiveBinding<A>>,
    // A single style change can dirty every widget. Deduplicate without scanning all prior marks.
    dirty_layout_roots: BTreeSet<Entity, A>,
    dirty_paint: BTreeSet<Entity, A>,
    full_layout_dirty: bool,
    full_extract_dirty: bool,
    extract_epoch: u64,
    last_vp: (f32, f32, f32),
    last_dock_bounds: Option<Rect>,
    /// Exact incremental execution stats for the most recently rendered frame.
    pub last_stats: FrameStats,
    next_order: u32,
}

impl<'a, A: Allocator + Copy + 'static> DropWith<Alloc<'a>> for UiContext<'a, A> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { reactive, world, bindings, alloc: storage, .. } = self;
        bindings.drop_with(Erased::new(storage).handle());
        reactive.drop_with(alloc);
        world.drop_with(alloc);
    }
}

impl<'a, A: Allocator + Copy + 'static> UiContext<'a, A> {
    /// Construct a fresh relational ECS UI context backed by explicit allocator `storage`.
    pub fn new_in(storage: A) -> Result<Self, UiError>
    using alloc: Alloc<'a> {
        let mut guarded = guard_in(World::new()?, alloc);
        let world = &mut guarded.0;
        register_ui_schema::<A>(world)?;
        let theme = Theme::obsidian();
        let prefabs = StylePrefabs::spawn_in(world, &theme)?;

        let root = world.spawn_named("UiRoot")?;
        world.set_copy(root, WidgetKind::Container)?;
        world.set_copy(root, LayoutStyle::column().fill().gap(0.0))?;
        world.relate::<IsA>(root, prefabs.root)?;

        Ok(Self {
            alloc: storage,
            world: dismiss_in(guarded),
            reactive: ReactiveGraph::new(),
            theme,
            prefabs,
            root,
            dock: DockWorkspace::new_in(storage),
            layout: LayoutEngine::new_in(storage),
            input: InputState::new_in(storage),
            draw: DrawList::new_in(storage),
            scratch_draw: DrawList::new_in(storage),
            bindings: Vec::new(),
            dirty_layout_roots: BTreeSet::new_in(storage),
            dirty_paint: BTreeSet::new_in(storage),
            full_layout_dirty: true,
            full_extract_dirty: true,
            extract_epoch: 0,
            last_vp: (0.0, 0.0, 0.0),
            last_dock_bounds: None,
            last_stats: FrameStats::default(),
            next_order: 1,
        })
    }

    #[inline]
    pub fn alloc(&self) -> A {
        self.alloc
    }

    /// Force a full layout & extract on the next frame (e.g. structural tree change).
    #[inline]
    pub fn mark_full_dirty(&mut self) {
        self.full_layout_dirty = true;
        self.full_extract_dirty = true;
    }

    /// Mark a single entity's visuals dirty (`0` layout nodes will run — patches GPU slab in-place!).
    pub fn mark_paint_dirty(&mut self, entity: Entity) -> Result<(), UiError> {
        self.dirty_paint.try_insert(entity).map_err(|r| UiError::Alloc(r.why))?;
        Ok(())
    }

    /// Mark `entity`'s layout dirty, bubbling up `ChildOf` ONLY to the nearest layout containment
    /// boundary (fixed dimensions or tree root).
    pub fn mark_layout_dirty(&mut self, entity: Entity) -> Result<(), UiError>
    using alloc: Alloc<'a> {
        let mut cur = entity;
        let mut remaining = self.world.live_count();
        loop {
            remaining = remaining.checked_sub(1).ok_or(UiError::CapacityExceeded)?;
            let style = self
                .world
                .get_inherited::<LayoutStyle>(cur)?
                .copied()
                .unwrap_or_default();
            if cur == self.root || is_layout_boundary(style) {
                break;
            }
            match self.world.parent_of(cur)? {
                Some(parent) => cur = parent,
                None => break,
            }
        }
        if cur == self.root {
            self.full_layout_dirty = true;
            self.full_extract_dirty = true;
        } else {
            self.dirty_layout_roots.try_insert(cur).map_err(|r| UiError::Alloc(r.why))?;
        }
        Ok(())
    }

    /// Switch the active [`ThemeKind`] and cascade new [`PaintStyle`]s to every widget via `IsA`.
    pub fn set_theme(&mut self, kind: ThemeKind) -> Result<(), UiError>
    using alloc: Alloc<'a> {
        self.apply_custom_theme(Theme::from_kind(kind))
    }

    /// Apply a custom modified [`Theme`] and cascade via `IsA`.
    pub fn apply_custom_theme(&mut self, theme: Theme) -> Result<(), UiError>
    using alloc: Alloc<'a> {
        if self.theme == theme {
            return Ok(());
        }
        self.prefabs.apply_theme(&mut self.world, &theme)?;
        self.theme = theme;
        self.mark_full_dirty();
        Ok(())
    }

    /// Equality-guarded label update: returns `Ok(false)` in `< 1 µs` with **0 dirty work** if
    /// `text` matches the current `LabelText`; otherwise marks ONLY `entity` `DirtyPaint` when
    /// layout-contained (or nearest boundary `DirtyLayout` if `Auto`-sized).
    pub fn set_label_text(&mut self, entity: Entity, text: &str) -> Result<bool, UiError>
    using alloc: Alloc<'a> {
        if !self.world.is_alive(entity) {
            return Ok(false);
        }
        if let Some(existing) = self.world.get::<LabelText<A>>(entity)? {
            if existing.0.as_str() == text {
                return Ok(false);
            }
        }
        self.invalidate_text(entity)?;
        if let Some(existing) = self.world.get_mut::<LabelText<A>>(entity)? {
            existing.0.try_reserve(text.len().saturating_sub(existing.0.len()))?;
            existing.0.clear();
            existing.0.try_push_str(text)?;
        } else {
            let mut s = OwnString::new_in(self.alloc);
            s.try_push_str(text)?;
            self.world.set(entity, LabelText(s))?;
        }
        Ok(true)
    }

    fn invalidate_text(&mut self, entity: Entity) -> Result<(), UiError>
    using alloc: Alloc<'a> {
        if crate::layout::text_affects_layout(&self.world, entity)? {
            self.mark_layout_dirty(entity)
        } else {
            self.mark_paint_dirty(entity)
        }
    }

    /// Secondary text contributes to the intrinsic width of buttons and rows.
    pub fn set_sub_text(&mut self, entity: Entity, text: &str) -> Result<bool, UiError>
    using alloc: Alloc<'a> {
        if !self.world.is_alive(entity) {
            return Ok(false);
        }
        if let Some(existing) = self.world.get::<SubText<A>>(entity)? {
            if existing.0.as_str() == text {
                return Ok(false);
            }
        }
        self.invalidate_text(entity)?;
        if let Some(existing) = self.world.get_mut::<SubText<A>>(entity)? {
            existing.0.try_reserve(text.len().saturating_sub(existing.0.len()))?;
            existing.0.clear();
            existing.0.try_push_str(text)?;
        } else {
            let mut s = OwnString::new_in(self.alloc);
            s.try_push_str(text)?;
            self.world.set(entity, SubText(s))?;
        }
        Ok(true)
    }

    // Text size enters intrinsic measurement, and the layout pass stores rounded clips.
    fn invalidate_style(
        &mut self,
        entity: Entity,
        previous: Option<PaintStyle>,
        style: PaintStyle,
    ) -> Result<(), UiError>
    using alloc: Alloc<'a> {
        let resized = previous.map(|p| p.text_size) != Some(style.text_size);
        let clip_changed = previous.map_or(0.0, |p| p.radius) != style.radius
            && self.world.get_inherited::<LayoutStyle>(entity)?.map_or(false, |ls| ls.clip);
        if resized || clip_changed {
            self.mark_layout_dirty(entity)
        } else {
            self.mark_paint_dirty(entity)
        }
    }

    /// Apply a local override and invalidate only the affected layout or paint.
    pub fn set_paint_style(&mut self, entity: Entity, style: PaintStyle) -> Result<bool, UiError>
    using alloc: Alloc<'a> {
        if !style.is_finite() {
            return Err(UiError::InvalidEntity(entity));
        }
        if self.world.get::<PaintStyle>(entity)? == Some(&style) {
            return Ok(false);
        }
        let previous = self.world.get_inherited::<PaintStyle>(entity)?.copied();
        self.invalidate_style(entity, previous, style)?;
        self.world.set_copy(entity, style)?;
        Ok(true)
    }

    /// Apply a prefab change to widgets that inherit its paint.
    pub fn set_prefab_style(&mut self, prefab: Entity, style: PaintStyle) -> Result<bool, UiError>
    using alloc: Alloc<'a> {
        if !style.is_finite() {
            return Err(UiError::InvalidEntity(prefab));
        }
        if self.world.get::<PaintStyle>(prefab)? == Some(&style) {
            return Ok(false);
        }
        let previous = self.world.get_inherited::<PaintStyle>(prefab)?.copied();
        // Dirty marking never changes IsA relations. Copy one handle at a time.
        for i in 0..self.world.isa_dependents_slice(prefab).len() {
            let &dep = self.world.isa_dependents_slice(prefab).get(i)
                .ok_or(UiError::InvalidEntity(prefab))?;
            if self.world.get::<PaintStyle>(dep)?.is_none() {
                self.invalidate_style(dep, previous, style)?;
            }
        }
        self.world.set_copy(prefab, style)?;
        Ok(true)
    }

    // =========================================================================
    // Run-Once Reactive Holes (Solid / Svelte 5 Runes Style over `ReactiveGraph`)
    // =========================================================================

    /// Create a fine-grained reactive [`Signal<T>`] owned by this UI context.
    #[inline]
    pub fn signal<T: 'static>(&mut self, initial: T) -> Result<Signal<T>, UiError>
    using alloc: Alloc<'a> {
        Ok(self.reactive.signal(initial)?)
    }

    /// Equality-guarded write to a reactive [`Signal<T>`].
    #[inline]
    pub fn set_signal<T: PartialEq + 'static>(
        &mut self,
        sig: Signal<T>,
        value: T,
    ) -> Result<bool, UiError>
    using alloc: Alloc<'a> {
        Ok(self.reactive.set(sig, value)?)
    }

    /// Bind a run-once reactive label hole to `entity`: `compute` runs ONLY when a tracked
    /// signal/memo it reads changes, and writes via equality-guarded [`Self::set_label_text`].
    pub fn bind_label<F>(&mut self, entity: Entity, mut compute: F) -> Result<(), UiError>
    using alloc: Alloc<'a>
    where
        F: FnMut(&mut ReadCx<'_, 'a>, &mut OwnString<A>) + 'a,
    {
        let storage = self.alloc;
        let memo = self.reactive.memo(move |cx| {
            let mut s = OwnString::new_in(storage);
            compute(cx, &mut s);
            s
        })?;
        self.attach_binding(entity, BindingMemo::Label(memo))
    }

    /// Bind a run-once reactive `SubText` hole to `entity`.
    pub fn bind_sub_text<F>(&mut self, entity: Entity, mut compute: F) -> Result<(), UiError>
    using alloc: Alloc<'a>
    where
        F: FnMut(&mut ReadCx<'_, 'a>, &mut OwnString<A>) + 'a,
    {
        let storage = self.alloc;
        let memo = self.reactive.memo(move |cx| {
            let mut s = OwnString::new_in(storage);
            compute(cx, &mut s);
            s
        })?;
        self.attach_binding(entity, BindingMemo::SubText(memo))
    }

    /// Bind a run-once reactive [`ToggleState`] hole to `entity`.
    pub fn bind_toggle<F>(&mut self, entity: Entity, compute: F) -> Result<(), UiError>
    using alloc: Alloc<'a>
    where
        F: FnMut(&mut ReadCx<'_, 'a>) -> bool + 'a,
    {
        let memo = self.reactive.memo(compute)?;
        self.attach_binding(entity, BindingMemo::Toggle(memo))
    }

    /// Bind a run-once reactive [`BadgeTone`] hole to `entity`.
    pub fn bind_badge_tone<F>(&mut self, entity: Entity, compute: F) -> Result<(), UiError>
    using alloc: Alloc<'a>
    where
        F: FnMut(&mut ReadCx<'_, 'a>) -> BadgeTone + 'a,
    {
        let memo = self.reactive.memo(compute)?;
        self.attach_binding(entity, BindingMemo::BadgeTone(memo))
    }

    fn attach_binding(&mut self, entity: Entity, memo: BindingMemo<A>) -> Result<(), UiError>
    using alloc: Alloc<'a> {
        let mut scratch = String::new();
        let storage = Erased::new(self.alloc);
        let reserved = with alloc = storage.handle() { self.bindings.try_reserve(1) };
        let result = reserved.map_err(UiError::Alloc)
            .and_then(|()| self.apply_binding(entity, memo, &mut scratch));
        scratch.drop_with(alloc);
        if let Err(err) = result {
            self.reactive.dispose(memo.node_id());
            self.mark_full_dirty();
            return Err(err);
        }
        let binding = ReactiveBinding { entity, memo, last_epoch: self.reactive.epoch() };
        let pushed = with alloc = storage.handle() { self.bindings.try_push(binding) };
        if let Err(r) = pushed {
            self.reactive.dispose(r.value.memo.node_id());
            self.mark_full_dirty();
            return Err(UiError::Alloc(r.why));
        }
        Ok(())
    }

    fn apply_binding(
        &mut self,
        entity: Entity,
        memo: BindingMemo<A>,
        scratch: &mut String,
    ) -> Result<(), UiError>
    using alloc: Alloc<'a> {
        if !self.world.is_alive(entity) {
            return Err(UiError::InvalidEntity(entity));
        }
        match memo {
            BindingMemo::Label(m) | BindingMemo::SubText(m) => {
                if let Some(text) = self.reactive.get_memo(m)? {
                    scratch.clear();
                    scratch.try_push_str(text.as_str())?;
                    if matches!(memo, BindingMemo::Label(_)) {
                        self.set_label_text(entity, scratch.as_str())?;
                    } else {
                        self.set_sub_text(entity, scratch.as_str())?;
                    }
                }
            }
            BindingMemo::Toggle(m) => {
                if let Some(&checked) = self.reactive.get_memo(m)? {
                    if self.world.set_copy_if_changed(entity, ToggleState { checked })? {
                        self.mark_paint_dirty(entity)?;
                    }
                }
            }
            BindingMemo::BadgeTone(m) => {
                if let Some(&tone) = self.reactive.get_memo(m)? {
                    if self.world.set_copy_if_changed(entity, tone)? {
                        self.mark_paint_dirty(entity)?;
                    }
                }
            }
        }
        Ok(())
    }

    /// Flush all dirty reactive holes into ECS components, returning how many memo evaluations ran.
    pub fn flush_reactive(&mut self) -> Result<u32, UiError>
    using alloc: Alloc<'a> {
        let before = self.reactive.memo_evals;
        let _ = self.reactive.flush()?;
        let cur_epoch = self.reactive.epoch();
        let mut scratch = guard(String::new(), alloc);
        let world = &self.world;
        let reactive = &mut self.reactive;
        self.bindings.retain_mut(|binding| {
            if world.is_alive(binding.entity) {
                return true;
            }
            reactive.dispose(binding.memo.node_id());
            false
        });
        for i in 0..self.bindings.len() {
            let &binding = self.bindings.get(i).ok_or(UiError::CapacityExceeded)?;
            if binding.last_epoch != cur_epoch {
                // An error must leave this binding eligible for retry, even without a signal change.
                if let Err(err) = self.apply_binding(binding.entity, binding.memo, &mut scratch.0) {
                    self.mark_full_dirty();
                    return Err(err);
                }
                let applied = self.bindings.get_mut(i).ok_or(UiError::CapacityExceeded)?;
                applied.last_epoch = cur_epoch;
            }
        }
        Ok(u32::try_from(self.reactive.memo_evals.saturating_sub(before)).unwrap_or(u32::MAX))
    }

    // =========================================================================
    // Widget Spawners
    // =========================================================================

    /// Remove all `ChildOf` children of `parent` (cascading despawn cleanly).
    pub fn clear_children(&mut self, parent: Entity) -> Result<(), UiError>
    using alloc: Alloc<'a> {
        let children = blaze_ecs::guarded::guard(self.world.children_of(parent)?, alloc);
        let children = &children.0;
        if !children.is_empty() {
            for &c in children.as_slice() {
                if self.world.is_alive(c) {
                    self.world.despawn(c)?;
                }
            }
            self.mark_full_dirty();
        }
        Ok(())
    }

    /// Spawn a generic container attached under `parent` via `(ChildOf, parent)`.
    pub fn spawn_container(
        &mut self,
        parent: Entity,
        name: &str,
        kind: WidgetKind,
        layout: LayoutStyle,
        style_prefab: Option<Entity>,
    ) -> Result<Entity, UiError>
    using alloc: Alloc<'a> {
        let ord = ChildOrder(self.next_order);
        self.next_order = self.next_order.checked_add(1).ok_or(UiError::CapacityExceeded)?;
        let e = spawn_ordered(&mut self.world, name, ord.0)?;
        self.world.set_copy(e, kind)?;
        self.world.set_copy(e, layout)?;
        self.world.set_copy(e, ord)?;
        if layout.scrollable {
            self.world.set_copy(e, ScrollOffset::default())?;
        }
        self.world.relate::<ChildOf>(e, parent)?;
        if let Some(prefab) = style_prefab {
            self.world.relate::<IsA>(e, prefab)?;
        }
        self.mark_full_dirty();
        Ok(e)
    }

    /// Spawn a floating root-free pane container meant to live inside a [`DockWorkspace`] tab.
    pub fn spawn_pane_root(&mut self, name: &str, scrollable: bool) -> Result<Entity, UiError>
    using alloc: Alloc<'a> {
        let e = self.world.spawn_named(name)?;
        self.world.set_copy(e, WidgetKind::Panel)?;
        let mut ls = LayoutStyle::column()
            .fill()
            .pad(Edges::all(8.0))
            .gap(6.0)
            .clip(true);
        if scrollable {
            ls = ls.scrollable(true);
            self.world.set_copy(e, ScrollOffset::default())?;
        }
        self.world.set_copy(e, ls)?;
        self.mark_full_dirty();
        Ok(e)
    }

    /// Spawn a styled card container inheriting `Style::Card` via `IsA`.
    pub fn spawn_card(
        &mut self,
        parent: Entity,
        name: &str,
        layout: LayoutStyle,
    ) -> Result<Entity, UiError>
    using alloc: Alloc<'a> {
        self.spawn_container(parent, name, WidgetKind::Card, layout, Some(self.prefabs.card))
    }

    /// Spawn a toolbar container inheriting `Style::Toolbar` via `IsA`.
    pub fn spawn_toolbar(&mut self, parent: Entity, name: &str, height: f32) -> Result<Entity, UiError>
    using alloc: Alloc<'a> {
        let ls = LayoutStyle::row()
            .width(Sizing::FILL)
            .height(Sizing::Fixed(height))
            .pad(Edges::xy(10.0, 4.0))
            .gap(6.0)
            .align(Align::Center);
        self.spawn_container(parent, name, WidgetKind::Toolbar, ls, Some(self.prefabs.toolbar))
    }

    /// Spawn a text label widget.
    pub fn spawn_label(
        &mut self,
        parent: Entity,
        name: &str,
        text: &str,
        muted: bool,
    ) -> Result<Entity, UiError>
    using alloc: Alloc<'a> {
        let e = self.spawn_container(parent, name, WidgetKind::Label, LayoutStyle::row(), None)?;
        let mut s = OwnString::new_in(self.alloc);
        s.try_push_str(text)?;
        self.world.set(e, LabelText(s))?;
        if muted {
            let mut ps = PaintStyle::transparent(&self.theme);
            ps.text = self.theme.ink3;
            ps.text_size = self.theme.font_sm;
            self.world.set_copy(e, ps)?;
        }
        Ok(e)
    }

    /// Spawn a layout-contained fixed-width label (edits NEVER trigger layout!).
    pub fn spawn_fixed_label(
        &mut self,
        parent: Entity,
        name: &str,
        text: &str,
        width: f32,
        height: f32,
    ) -> Result<Entity, UiError>
    using alloc: Alloc<'a> {
        let ls = LayoutStyle::row().width(Sizing::Fixed(width)).height(Sizing::Fixed(height));
        let e = self.spawn_container(parent, name, WidgetKind::Label, ls, None)?;
        let mut s = OwnString::new_in(self.alloc);
        s.try_push_str(text)?;
        self.world.set(e, LabelText(s))?;
        Ok(e)
    }

    /// Spawn a semantic status badge pill.
    pub fn spawn_badge(
        &mut self,
        parent: Entity,
        name: &str,
        text: &str,
        tone: BadgeTone,
    ) -> Result<Entity, UiError>
    using alloc: Alloc<'a> {
        let ls = LayoutStyle::row().height(Sizing::Fixed(20.0));
        let e = self.spawn_container(parent, name, WidgetKind::Badge, ls, Some(self.prefabs.button))?;
        let mut s = OwnString::new_in(self.alloc);
        s.try_push_str(text)?;
        self.world.set(e, LabelText(s))?;
        self.world.set_copy(e, tone)?;
        Ok(e)
    }

    /// Spawn an interactive button inheriting `Style::Button` (or `Style::ButtonPrimary`) via `IsA`.
    pub fn spawn_button(
        &mut self,
        parent: Entity,
        name: &str,
        label: &str,
        action: u32,
        primary: bool,
    ) -> Result<Entity, UiError>
    using alloc: Alloc<'a> {
        let prefab = if primary { self.prefabs.button_primary } else { self.prefabs.button };
        let ls = LayoutStyle::row().height(Sizing::Fixed(24.0));
        let e = self.spawn_container(parent, name, WidgetKind::Button, ls, Some(prefab))?;
        let mut s = OwnString::new_in(self.alloc);
        s.try_push_str(label)?;
        self.world.set(e, LabelText(s))?;
        self.world.set_copy(e, ActionTag(action))?;
        self.world.add_tag_typed::<Interactive>(e)?;
        self.world.add_tag_typed::<Focusable>(e)?;
        Ok(e)
    }

    /// Spawn an interactive boolean toggle switch.
    pub fn spawn_toggle(
        &mut self,
        parent: Entity,
        name: &str,
        label: &str,
        checked: bool,
        action: u32,
    ) -> Result<Entity, UiError>
    using alloc: Alloc<'a> {
        let ls = LayoutStyle::row().width(Sizing::FILL).height(Sizing::Fixed(26.0));
        let e = self.spawn_container(parent, name, WidgetKind::Toggle, ls, Some(self.prefabs.row))?;
        let mut s = OwnString::new_in(self.alloc);
        s.try_push_str(label)?;
        self.world.set(e, LabelText(s))?;
        self.world.set_copy(e, ToggleState { checked })?;
        self.world.set_copy(e, ActionTag(action))?;
        self.world.add_tag_typed::<Interactive>(e)?;
        self.world.add_tag_typed::<Focusable>(e)?;
        Ok(e)
    }

    /// Spawn an interactive drag-to-scrub numeric slider.
    pub fn spawn_slider(
        &mut self,
        parent: Entity,
        name: &str,
        label: &str,
        state: SliderState,
        action: u32,
    ) -> Result<Entity, UiError>
    using alloc: Alloc<'a> {
        let ls = LayoutStyle::row().width(Sizing::FILL).height(Sizing::Fixed(26.0));
        let e = self.spawn_container(parent, name, WidgetKind::Slider, ls, Some(self.prefabs.row))?;
        let mut s = OwnString::new_in(self.alloc);
        s.try_push_str(label)?;
        self.world.set(e, LabelText(s))?;
        self.world.set_copy(e, state)?;
        self.world.set_copy(e, ActionTag(action))?;
        self.world.add_tag_typed::<Interactive>(e)?;
        self.world.add_tag_typed::<Focusable>(e)?;
        Ok(e)
    }

    /// Spawn an editable single-line text input inheriting `Style::Input` via `IsA`.
    pub fn spawn_text_input(
        &mut self,
        parent: Entity,
        name: &str,
        initial: &str,
        placeholder: &str,
        action: u32,
    ) -> Result<Entity, UiError>
    using alloc: Alloc<'a> {
        let ls = LayoutStyle::row().width(Sizing::FILL).height(Sizing::Fixed(26.0));
        let e = self.spawn_container(parent, name, WidgetKind::TextInput, ls, Some(self.prefabs.input))?;
        let mut text = OwnString::new_in(self.alloc);
        text.try_push_str(initial)?;
        let mut ph = OwnString::new_in(self.alloc);
        ph.try_push_str(placeholder)?;
        let cursor = text.len();
        self.world.set(e, TextInputState { text, placeholder: ph, cursor })?;
        self.world.set_copy(e, ActionTag(action))?;
        self.world.add_tag_typed::<Interactive>(e)?;
        self.world.add_tag_typed::<Focusable>(e)?;
        Ok(e)
    }

    /// Spawn a selectable tree-view row inheriting `Style::Row` via `IsA`.
    pub fn spawn_tree_row(
        &mut self,
        parent: Entity,
        name: &str,
        label: &str,
        sub: &str,
        row_state: TreeRowState,
        action: u32,
    ) -> Result<Entity, UiError>
    using alloc: Alloc<'a> {
        let ls = LayoutStyle::row().width(Sizing::FILL).height(Sizing::Fixed(22.0));
        let e = self.spawn_container(parent, name, WidgetKind::TreeRow, ls, Some(self.prefabs.row))?;
        let mut s = OwnString::new_in(self.alloc);
        s.try_push_str(label)?;
        self.world.set(e, LabelText(s))?;
        if !sub.is_empty() {
            let mut sub_s = OwnString::new_in(self.alloc);
            sub_s.try_push_str(sub)?;
            self.world.set(e, SubText(sub_s))?;
        }
        self.world.set_copy(e, row_state)?;
        self.world.set_copy(e, ActionTag(action))?;
        self.world.add_tag_typed::<Interactive>(e)?;
        Ok(e)
    }

    /// Spawn a key-value inspector property row.
    pub fn spawn_property_row(
        &mut self,
        parent: Entity,
        name: &str,
        key: &str,
        val: &str,
    ) -> Result<Entity, UiError>
    using alloc: Alloc<'a> {
        let ls = LayoutStyle::row().width(Sizing::FILL).height(Sizing::Fixed(22.0));
        let e = self.spawn_container(parent, name, WidgetKind::PropertyRow, ls, Some(self.prefabs.row))?;
        let mut k = OwnString::new_in(self.alloc);
        k.try_push_str(key)?;
        let mut v = OwnString::new_in(self.alloc);
        v.try_push_str(val)?;
        self.world.set(e, LabelText(k))?;
        self.world.set(e, SubText(v))?;
        Ok(e)
    }

    /// Spawn a hybrid dense GPU [`CanvasBatch`] entity (flamegraphs, timelines, force-graphs).
    pub fn spawn_canvas(&mut self, parent: Entity, name: &str, action: u32) -> Result<Entity, UiError>
    using alloc: Alloc<'a> {
        let ls = LayoutStyle::column().fill().clip(true);
        let e = self.spawn_container(parent, name, WidgetKind::Canvas, ls, Some(self.prefabs.panel))?;
        self.world.set(e, CanvasBatch::new_in(self.alloc))?;
        self.world.set_copy(e, ActionTag(action))?;
        self.world.add_tag_typed::<Interactive>(e)?;
        Ok(e)
    }

    /// Spawn a horizontal flex spacer (`dir = Row`, `width = Fill`) to push subsequent items right.
    pub fn spawn_spacer(&mut self, parent: Entity) -> Result<Entity, UiError>
    using alloc: Alloc<'a> {
        let ls = LayoutStyle {
            dir: Direction::Row,
            width: Sizing::FILL,
            height: Sizing::Fixed(1.0),
            ..LayoutStyle::default()
        };
        self.spawn_container(parent, "Spacer", WidgetKind::Container, ls, None)
    }

    /// Feed a sans-IO [`InputEvent`] into the UI state machine.
    pub fn handle_input(&mut self, ev: InputEvent) -> Result<(), UiError>
    using alloc: Alloc<'a> {
        self.input.handle_event(
            &mut self.world,
            self.layout.paint_order.as_slice(),
            &self.draw,
            &mut self.dock,
            ev,
        )?;
        for &e in self.input.dirty_paint.as_slice() {
            self.dirty_paint.try_insert(e).map_err(|r| UiError::Alloc(r.why))?;
        }
        self.input.dirty_paint.clear();
        if self.input.dirty_layout {
            self.input.dirty_layout = false;
            self.mark_full_dirty();
        }
        Ok(())
    }

    /// Drain all semantic [`UiEvent`]s produced since the last call.
    pub fn drain_events(&mut self, out: &mut Vec<UiEvent>) -> Result<(), UiError>
    using alloc: Alloc<'_> {
        out.try_reserve(self.input.events.len().saturating_sub(out.len()))?;
        out.clear();
        out.try_extend_from_slice(self.input.events.as_slice())?;
        self.input.events.clear();
        Ok(())
    }

    #[inline]
    pub fn cursor(&self) -> CursorHint {
        self.input.cursor
    }

    /// Run one incremental frame:
    /// 1. Flush dirty reactive holes (`Signal`/`Memo` -> ECS components).
    /// 2. If nothing changed (`!full_layout_dirty && dirty_layout_roots.is_empty() && dirty_paint.is_empty()`),
    ///    return immediately in **0 µs** with `0` layout nodes, `0` paint nodes, and `0` GPU bytes!
    /// 3. If only `dirty_paint` (or localized `dirty_layout_roots`), re-layout ONLY dirty boundaries
    ///    and patch ONLY dirty entities' retained [`GpuSlot`]s in place!
    /// 4. Fall back seamlessly to full layout + retained extract on resize, dock change, or slab overflow.
    pub fn render_frame(
        &mut self,
        width: f32,
        height: f32,
        dpr: f32,
        time: f32,
        dock_bounds: Option<Rect>,
    ) -> Result<(), UiError>
    using alloc: Alloc<'a> {
        let viewport = crate::draw::checked_viewport(width, height, dpr, time)?;
        if dock_bounds.map_or(false, |bounds| !bounds.is_valid()) {
            return Err(UiError::InvalidEntity(self.root));
        }
        let reactive_evals = self.flush_reactive()?;

        // Check if a focused TextInput needs blinking caret paint update.
        if let Some(foc) = self.input.focused {
            if self.world.is_alive(foc)
                && self.world.get::<WidgetKind>(foc)? == Some(&WidgetKind::TextInput)
            {
                self.mark_paint_dirty(foc)?;
            }
        }

        let [vp_width, vp_height] = viewport.size;
        let vp_key = (vp_width, vp_height, viewport.dpr);
        if vp_key != self.last_vp || dock_bounds != self.last_dock_bounds {
            self.last_vp = vp_key;
            self.last_dock_bounds = dock_bounds;
            self.full_layout_dirty = true;
            self.full_extract_dirty = true;
        }

        // Fast path 0: 0 µs idle frame (nothing dirty at all!).
        if !self.full_layout_dirty
            && !self.full_extract_dirty
            && self.dirty_layout_roots.is_empty()
            && self.dirty_paint.is_empty()
        {
            self.draw.begin_incremental_frame(vp_key.0, vp_key.1, vp_key.2, time)?;
            self.last_stats = FrameStats {
                full_layout: false,
                full_extract: false,
                layout_nodes_visited: 0,
                paint_nodes_visited: 0,
                rect_patches: 0,
                glyph_patches: 0,
                gpu_bytes_patched: 0,
                reactive_evals,
            };
            return Ok(());
        }

        // Fast path 1: Localized layout boundaries + in-place GPU slab patching!
        if !self.full_layout_dirty && !self.full_extract_dirty {
            self.draw.begin_incremental_frame(vp_key.0, vp_key.1, vp_key.2, time)?;
            let mut layout_visited: u32 = 0;

            if !self.dirty_layout_roots.is_empty() {
                let storage = Erased::new(self.layout.allocator());
                let mut saved_paint = blaze_ecs::guarded::guard(Vec::new(), storage.handle());
                blaze_own::swap_linear(&mut saved_paint.0, &mut self.layout.paint_order);
                let uploaded_clips = self.draw.clips.len();
                for &boundary in self.dirty_layout_roots.iter() {
                    if !self.world.is_alive(boundary) {
                        continue;
                    }
                    let Some(cr) = self.world.get::<ComputedRect>(boundary)?.copied() else {
                        self.full_layout_dirty = true;
                        self.full_extract_dirty = true;
                        break;
                    };
                    // A failed pass may already have appended clips. Keep the rebuild
                    // pending until the localized pass is known to be patchable.
                    self.full_layout_dirty = true;
                    let n = self.layout.compute_with_clip(
                        &mut self.world,
                        boundary,
                        cr.rect,
                        cr.clip_id,
                        &mut self.draw,
                    )?;
                    // Incremental patches upload only instances. Rebuild before any instance
                    // can reference an appended clip, reclaiming obsolete clips as well.
                    if self.draw.clips.len() != uploaded_clips {
                        self.full_extract_dirty = true;
                        break;
                    }
                    layout_visited = layout_visited.saturating_add(n);
                    for &e in self.layout.paint_order.as_slice() {
                        self.dirty_paint.try_insert(e).map_err(|r| UiError::Alloc(r.why))?;
                    }
                    self.full_layout_dirty = false;
                }
                blaze_own::swap_linear(&mut saved_paint.0, &mut self.layout.paint_order);
                self.dirty_layout_roots.clear();
            }

            if !self.full_layout_dirty && !self.full_extract_dirty {
                let mut paint_visited: u32 = 0;
                let mut overflowed = false;
                // A failed patch can leave CPU instances ahead of the GPU. A retry must
                // upload the full frame because those instances now compare equal.
                self.full_extract_dirty = true;
                for &ent in self.dirty_paint.iter() {
                    let ok = patch_entity_gpu(
                        &mut self.world,
                        ent,
                        &self.theme,
                        time,
                        self.extract_epoch,
                        &mut self.scratch_draw,
                        &mut self.draw,
                    )?;
                    if !ok {
                        overflowed = true;
                        break;
                    }
                    paint_visited = paint_visited.saturating_add(1);
                }

                if !overflowed {
                    self.full_extract_dirty = false;
                    self.dirty_paint.clear();
                    let r_p = u32::try_from(
                        self.draw.rect_patches.len().saturating_add(self.draw.ov_rect_patches.len()),
                    )
                    .unwrap_or(u32::MAX);
                    let g_p = u32::try_from(
                        self.draw.glyph_patches.len().saturating_add(self.draw.ov_glyph_patches.len()),
                    )
                    .unwrap_or(u32::MAX);
                    self.last_stats = FrameStats {
                        full_layout: false,
                        full_extract: false,
                        layout_nodes_visited: layout_visited,
                        paint_nodes_visited: paint_visited,
                        rect_patches: r_p,
                        glyph_patches: g_p,
                        gpu_bytes_patched: self.draw.patched_bytes(),
                        reactive_evals,
                    };
                    return Ok(());
                }
            }
        }

        // Full layout + retained full extract pass.
        self.extract_epoch = self.extract_epoch.checked_add(1).ok_or(UiError::CapacityExceeded)?;
        let ep = self.extract_epoch;
        let vp = Rect::new(0.0, 0.0, vp_key.0, vp_key.1);
        self.draw.begin_frame(vp.w, vp.h, vp_key.2, time)?;
        self.dirty_layout_roots.clear();
        self.dirty_paint.clear();

        let mut total_layout: u32 = 0;
        let mut total_paint: u32 = 0;

        total_layout = total_layout.saturating_add(self.layout.compute(
            &mut self.world,
            self.root,
            vp,
            &mut self.draw,
        )?);
        total_paint = total_paint.saturating_add(extract_entities(
            &mut self.world,
            self.layout.paint_order.as_slice(),
            &self.theme,
            time,
            ep,
            &mut self.draw,
        )?);

        if let Some(d_bounds) = dock_bounds {
            self.dock.compute_layout(&self.world, d_bounds)?;
            extract_dock_chrome(
                &self.world,
                &self.dock,
                &self.theme,
                self.input.pointer_x,
                self.input.pointer_y,
                &mut self.draw,
            )?;

            let storage = Erased::new(self.layout.allocator());
            let mut combined_paint = blaze_ecs::guarded::guard(Vec::new(), storage.handle());
            blaze_own::swap_linear(&mut combined_paint.0, &mut self.layout.paint_order);

            let leaf_count = self.dock.leaves.len();
            for li in 0..leaf_count {
                let Some(leaf_r) = self.dock.leaves.get(li).copied() else { continue };
                let Some(active_tab) = self.dock.active_tab_of(&self.world, leaf_r.leaf)? else {
                    continue;
                };
                let Some(tab_comp) = self.world.get::<DockTab>(active_tab)?.copied() else {
                    continue;
                };
                if !self.world.is_alive(tab_comp.content) {
                    continue;
                }
                total_layout = total_layout.saturating_add(self.layout.compute(
                    &mut self.world,
                    tab_comp.content,
                    leaf_r.body,
                    &mut self.draw,
                )?);
                total_paint = total_paint.saturating_add(extract_entities(
                    &mut self.world,
                    self.layout.paint_order.as_slice(),
                    &self.theme,
                    time,
                    ep,
                    &mut self.draw,
                )?);
                with alloc = storage.handle() {
                    combined_paint.0.try_extend_from_slice(self.layout.paint_order.as_slice())?;
                }
            }
            blaze_own::swap_linear(&mut combined_paint.0, &mut self.layout.paint_order);
        }

        self.full_layout_dirty = false;
        self.full_extract_dirty = false;
        // FrameStats reports a capped byte count, even when either slab exceeds 4 GiB.
        let bytes = |base: usize, overlay: usize, stride: u32| {
            u32::try_from(base.saturating_add(overlay)).unwrap_or(u32::MAX).saturating_mul(stride)
        };
        let rect_bytes = bytes(self.draw.rects.len(), self.draw.overlay_rects.len(), 80);
        let glyph_bytes = bytes(self.draw.glyphs.len(), self.draw.overlay_glyphs.len(), 64);
        let full_bytes = rect_bytes.saturating_add(glyph_bytes);
        self.last_stats = FrameStats {
            full_layout: true,
            full_extract: true,
            layout_nodes_visited: total_layout,
            paint_nodes_visited: total_paint,
            rect_patches: 0,
            glyph_patches: 0,
            gpu_bytes_patched: full_bytes,
            reactive_evals,
        };
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::{Theme, UiContext, guard_in};

    #[test]
    fn discarded_widgets_release_reactive_bindings() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let Ok(context) = UiContext::new_in(alloc) else { panic!("ui init") };
            let mut guarded = guard_in(context, alloc);
            let ui = &mut guarded.0;
            let Ok(child) = ui.spawn_label(ui.root, "child", "", false) else { panic!("spawn label") };
            assert_eq!(ui.bind_toggle(child, |_| true), Ok(()));
            assert_eq!(ui.bindings.len(), 1);
            assert_eq!(ui.clear_children(ui.root), Ok(()));
            if let Err(err) = ui.flush_reactive() {
                panic!("flush without an epoch change: {err:?}");
            }
            assert!(ui.bindings.is_empty());
        }
    }

    #[test]
    fn invalid_frames_leave_the_last_viewport_and_theme_can_be_reset() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let Ok(context) = UiContext::new_in(alloc) else { panic!("ui init") };
            let mut guarded = guard_in(context, alloc);
            let ui = &mut guarded.0;
            let original = ui.theme;
            let custom = Theme { font_md: original.font_md + 1.0, ..original };
            assert_eq!(ui.apply_custom_theme(custom), Ok(()));
            assert_eq!(ui.set_theme(original.kind), Ok(()));
            assert_eq!(ui.theme, original);
            let previous = ui.last_vp;
            assert!(ui.render_frame(40.0, 40.0, f32::INFINITY, 0.0, None).is_err());
            assert!(ui.render_frame(f32::MAX, 40.0, 2.0, 0.0, None).is_err());
            assert_eq!(ui.last_vp, previous);
        }
    }
}
