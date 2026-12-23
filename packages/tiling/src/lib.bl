//! Pure `#![no_std]`, zero-unsafe, sans-IO binary-space-partitioning (BSP) tiling window manager
//! built on `blaze-own` explicit allocators (`Alloc<'a>`, `cap::Vec`).
//!
//! Manages workspace tabs (`Cmd+T`, `Cmd+1..9`), arbitrary nested vertical/horizontal splits
//! (`Cmd+D`, `Cmd+Shift+D`), directional spatial focus (`Cmd+Opt+Arrow`/`HJKL`), pane zoom
//! (`Cmd+Shift+Enter`), split ratio resizing (mouse divider drag & keyboard nudge), and
//! safe layout computation that never panics at any viewport dimension.

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

use blaze_own::cap::Vec;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, replace_linear};

/// Axis-aligned rectangle in logical screen coordinates.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct TileRect {
    pub x0: f32,
    pub y0: f32,
    pub x1: f32,
    pub y1: f32,
}

impl TileRect {
    #[inline]
    pub const fn new(x0: f32, y0: f32, x1: f32, y1: f32) -> Self {
        Self { x0, y0, x1, y1 }
    }

    #[inline]
    pub fn width(self) -> f32 {
        (self.x1 - self.x0).max(0.0).min(f32::MAX)
    }

    #[inline]
    pub fn height(self) -> f32 {
        (self.y1 - self.y0).max(0.0).min(f32::MAX)
    }

    #[inline]
    pub fn contains(self, x: f32, y: f32) -> bool {
        x >= self.x0 && x <= self.x1 && y >= self.y0 && y <= self.y1
    }
}

/// Unique identifier for a tiled terminal/shell pane.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct PaneId(pub u32);

/// Unique identifier for a workspace tab inside a window.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TabId(pub u32);

/// Unique identifier for an internal BSP split node (used for divider hit-testing & drag resize).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SplitId(pub u32);

/// Orientation of a binary split container.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SplitAxis {
    /// Side-by-side split: `first` on left, `second` on right (`Cmd+D`).
    Vertical,
    /// Stacked split: `first` on top, `second` on bottom (`Cmd+Shift+D`).
    Horizontal,
}

/// Cardinal direction for spatial focus navigation and split resizing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FocusDir {
    Left,
    Right,
    Up,
    Down,
}

/// A BSP tree with one dense slot per divider. Links never escape this owner.
/// Parent links allow iterative traversal and constant-stack teardown even when
/// every new split is nested under the previous one.
#[blaze::linear]
pub struct TileNode {
    root: Link,
    // Avoid walking to the root on every close of a right-leaning chain.
    rightmost: PaneId,
    splits: Vec<Split>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Link {
    Leaf(PaneId),
    Branch(usize),
}

#[derive(Clone, Copy)]
struct Split {
    parent: Option<usize>,
    id: SplitId,
    axis: SplitAxis,
    ratio: f32,
    first: Link,
    second: Link,
}

impl<'a> DropWith<Alloc<'a>> for TileNode {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.splits.drop_with(alloc);
    }
}

/// One workspace tab containing a BSP tree of panes.
#[blaze::linear]
pub struct WorkspaceTab {
    pub id: TabId,
    pub root: TileNode,
    pub focused: PaneId,
    pub zoomed: bool,
}

impl<'a> DropWith<Alloc<'a>> for WorkspaceTab {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.root.drop_with(alloc);
    }
}

/// Computed screen rectangle for one visible pane.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct PaneLayout {
    pub pane: PaneId,
    pub rect: TileRect,
    pub focused: bool,
}

/// Interactive divider handle between two sibling subtrees.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SplitHandle {
    pub split: SplitId,
    pub axis: SplitAxis,
    /// Visual 1px/gap divider rect.
    pub rect: TileRect,
    /// Expanded hit target rect for effortless pointer grabbing.
    pub hit_rect: TileRect,
    /// Bounding rect of the parent split container (maps drag coordinates -> ratio).
    pub parent_rect: TileRect,
}

/// Immutable output of a layout pass. Only the layout owner can grow or replace the
/// backing vectors, so each one is always freed by its original allocator.
#[derive(Debug, PartialEq)]
#[blaze::linear]
pub struct LayoutItems<T>(Vec<T>);

impl<'a, T> DropWith<Alloc<'a>> for LayoutItems<T> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.0.drop_with(alloc);
    }
}

impl<T> core::ops::Deref for LayoutItems<T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        self.0.as_slice()
    }
}

impl<'a, T> IntoIterator for &'a LayoutItems<T> {
    type Item = &'a T;
    type IntoIter = core::slice::Iter<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

#[derive(Debug, PartialEq)]
#[blaze::linear]
pub struct TileGeometry {
    pub panes: LayoutItems<PaneLayout>,
    pub handles: LayoutItems<SplitHandle>,
    pub pane_count_in_tab: usize,
    pub is_zoomed: bool,
}

impl TileGeometry {
    fn visible_count(&self) -> usize {
        if self.is_zoomed { 1 } else { self.pane_count_in_tab }
    }
}

impl<'a> DropWith<Alloc<'a>> for TileGeometry {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        (self.panes, self.handles).drop_with(alloc);
    }
}

/// Complete layout result for the active workspace tab.
pub struct TileLayout<'a> {
    storage: LinearGuard<(TileGeometry, Alloc<'a>), for<'b> fn((TileGeometry, Alloc<'b>))>,
}

impl core::ops::Deref for TileLayout<'_> {
    type Target = TileGeometry;

    fn deref(&self) -> &Self::Target {
        &self.storage.0
    }
}

impl PartialEq for TileLayout<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.storage.0 == other.storage.0
    }
}

impl core::fmt::Debug for TileLayout<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Debug::fmt(&self.storage.0, f)
    }
}

impl<'a> TileLayout<'a> {
    /// Create an empty layout backed by `alloc`.
    pub fn empty(alloc: Alloc<'a>) -> Self {
        fn release(#[blaze::consumes] (geometry, alloc): (TileGeometry, Alloc<'_>)) {
            geometry.drop_with(alloc);
        }
        let release: for<'b> fn((TileGeometry, Alloc<'b>)) = release;
        let geometry = TileGeometry {
            panes: LayoutItems(Vec::new()),
            handles: LayoutItems(Vec::new()),
            pane_count_in_tab: 0,
            is_zoomed: false,
        };
        Self { storage: LinearGuard::new((geometry, alloc), release) }
    }
}

/// Tree-ordered pane snapshot. Iteration owns its storage even if the caller stops early.
pub struct PaneIds<'a> {
    storage: LinearGuard<(Vec<PaneId>, Alloc<'a>), for<'b> fn((Vec<PaneId>, Alloc<'b>))>,
    next: usize,
}

impl<'a> PaneIds<'a> {
    fn collect(root: &TileNode, #[blaze::consumes] buffer: Vec<PaneId>, alloc: Alloc<'a>) -> Self {
        fn release(#[blaze::consumes] (panes, alloc): (Vec<PaneId>, Alloc<'_>)) {
            panes.drop_with(alloc);
        }
        let release: for<'b> fn((Vec<PaneId>, Alloc<'b>)) = release;
        let mut storage = LinearGuard::new((buffer, alloc), release);
        with alloc = alloc {
            storage.0.extend_from_iter(root.leaves());
        }
        Self { storage, next: 0 }
    }

    pub fn as_slice(&self) -> &[PaneId] {
        self.storage.0.get(self.next..).unwrap_or_default()
    }
}

impl core::ops::Deref for PaneIds<'_> {
    type Target = [PaneId];

    fn deref(&self) -> &[PaneId] {
        self.as_slice()
    }
}

impl Iterator for PaneIds<'_> {
    type Item = PaneId;

    fn next(&mut self) -> Option<PaneId> {
        let id = *self.storage.0.get(self.next)?;
        self.next += 1;
        Some(id)
    }
}

impl PartialEq for PaneIds<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl Eq for PaneIds<'_> {}

impl core::fmt::Debug for PaneIds<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("PaneIds")
            .field("panes", &self.storage.0)
            .field("next", &self.next)
            .finish()
    }
}

/// Outcome of closing a pane or workspace tab (`Cmd+W`).
#[derive(Debug, PartialEq, Eq)]
pub enum CloseOutcome<'a> {
    PaneClosed {
        closed: PaneId,
        next_focus: PaneId,
    },
    TabClosed {
        closed_tab: TabId,
        closed_panes: PaneIds<'a>,
        next_focus: PaneId,
    },
    /// The only pane of the only workspace: closing it closes the window.
    LastPaneInLastTab,
    /// The pane or tab asked for is not in this window's active workspace; nothing closed.
    /// (Never reported as `LastPaneInLastTab`, which would close the window with panes left.)
    NotFound,
}

const MIN_RATIO: f32 = 0.15;
const MAX_RATIO: f32 = 0.85;

// Allocate monotonically until the first wrap. Thereafter even a candidate
// following a free ID may still be live. Zero stays reserved.
fn available_id(next: u32, reusing: bool, live: impl Fn(u32) -> bool) -> Option<u32> {
    if !reusing {
        return Some(next);
    }
    (next..=u32::MAX).chain(1..next).find(|&id| !live(id))
}

fn cycle_index(current: usize, delta: isize, len: usize) -> Option<usize> {
    if len <= 1 {
        return None;
    }
    let step = delta.unsigned_abs() % len;
    let forward = if delta < 0 { len - step } else { step };
    Some(current.checked_add(forward)? % len)
}

/// Complete in-window workspace & BSP tiling window manager.
pub struct TileManager<'a> {
    tabs: Vec<WorkspaceTab>,
    active_tab: usize,
    next_pane: u32,
    next_tab: u32,
    next_split: u32,
    reusing_ids: bool,
    alloc: Alloc<'a>,
}

impl Drop for TileManager<'_> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.tabs, Vec::new()).drop_with_alloc_elems(self.alloc);
    }
}

impl<'a> TileManager<'a> {
    pub fn new(alloc: Alloc<'a>) -> (Self, TabId, PaneId) {
        let tab_id = TabId(1);
        let pane_id = PaneId(1);
        let tabs = with alloc = alloc {
            let mut tabs = Vec::with_capacity(1);
            tabs.push(WorkspaceTab {
                id: tab_id,
                root: TileNode::single(pane_id),
                focused: pane_id,
                zoomed: false,
            });
            tabs
        };
        let mgr = Self {
            tabs,
            active_tab: 0,
            next_pane: 2,
            next_tab: 2,
            next_split: 1,
            reusing_ids: false,
            alloc,
        };
        (mgr, tab_id, pane_id)
    }

    pub fn allocator(&self) -> Alloc<'a> {
        self.alloc
    }

    pub fn tabs(&self) -> &[WorkspaceTab] {
        &self.tabs
    }

    pub fn active_tab_index(&self) -> usize {
        self.active_tab
    }

    pub fn active_tab(&self) -> &WorkspaceTab {
        // Construction creates a tab, selection validates the slot, and
        // close_tab refuses the final removal and repairs the active index.
        // Keep the infallible accessor total even if those invariants regress.
        // Zero is reserved and cannot identify a live tab or pane.
        const EMPTY: &WorkspaceTab = &WorkspaceTab {
            id: TabId(0),
            root: TileNode::single(PaneId(0)),
            focused: PaneId(0),
            zoomed: false,
        };
        self.tabs.get(self.active_tab).or_else(|| self.tabs.first()).unwrap_or(EMPTY)
    }

    pub fn focused_pane(&self) -> PaneId {
        self.active_tab().focused
    }

    /// All panes belonging to the currently active workspace tab (in tree order).
    pub fn active_tab_panes(&self) -> PaneIds<'a> {
        let root = &self.active_tab().root;
        let buffer = with alloc = self.alloc { Vec::with_capacity(root.leaf_count()) };
        PaneIds::collect(root, buffer, self.alloc)
    }

    fn available_pane(&self) -> Option<PaneId> {
        available_id(self.next_pane, self.reusing_ids, |id| {
            self.tabs.iter().any(|tab| tab.root.contains(PaneId(id)))
        }).map(PaneId)
    }

    /// Create a new workspace tab (`Cmd+T`) and switch to it.
    /// If every nonzero tab or pane ID is live, retain the current selection.
    pub fn new_tab(&mut self) -> (TabId, PaneId) {
        let Some(pane_id) = self.available_pane() else {
            return (self.active_tab().id, self.focused_pane());
        };
        let Some(id) = available_id(self.next_tab, self.reusing_ids, |id| {
            self.tabs.iter().any(|tab| tab.id == TabId(id))
        }) else {
            return (self.active_tab().id, self.focused_pane());
        };
        let tab_id = TabId(id);
        with alloc = self.alloc {
            self.tabs.reserve(1);
            self.tabs.push(WorkspaceTab {
                id: tab_id,
                root: TileNode::single(pane_id),
                focused: pane_id,
                zoomed: false,
            });
        }
        self.reusing_ids |= id == u32::MAX || pane_id.0 == u32::MAX;
        self.next_tab = id.wrapping_add(1).max(1);
        self.next_pane = pane_id.0.wrapping_add(1).max(1);
        self.active_tab = self.tabs.len() - 1;
        (tab_id, pane_id)
    }

    /// Switch to 1-based workspace tab index (`Cmd+1..8`, and `Cmd+9` jumps to last tab).
    pub fn select_tab_slot(&mut self, slot_1_based: usize) -> Option<PaneId> {
        let slot = if slot_1_based == 9 { self.tabs.len() } else { slot_1_based };
        self.select_index(slot.checked_sub(1)?)
    }

    fn select_index(&mut self, idx: usize) -> Option<PaneId> {
        let focused = self.tabs.get(idx)?.focused;
        self.active_tab = idx;
        Some(focused)
    }

    pub fn select_tab_by_id(&mut self, id: TabId) -> Option<PaneId> {
        let idx = self.tabs.iter().position(|t| t.id == id)?;
        self.select_index(idx)
    }

    pub fn cycle_tab(&mut self, delta: isize) -> Option<PaneId> {
        let next = cycle_index(self.active_tab, delta, self.tabs.len())?;
        self.select_index(next)
    }

    /// Split the currently focused pane along `axis` (`Cmd+D` vertical, `Cmd+Shift+D` horizontal).
    /// If every nonzero pane or split ID is live, retain the current pane.
    pub fn split_focused(&mut self, axis: SplitAxis) -> PaneId {
        let Some(new_pane) = self.available_pane() else { return self.focused_pane() };
        let Some(id) = available_id(self.next_split, self.reusing_ids, |id| {
            self.tabs.iter().any(|tab| tab.root.splits.iter().any(|s| s.id == SplitId(id)))
        }) else {
            return self.focused_pane();
        };
        let split_id = SplitId(id);
        let Some(tab) = self.tabs.get_mut(self.active_tab) else { return PaneId(0) };
        let target = tab.focused;
        let inserted = with alloc = self.alloc {
            tab.root.splits.reserve(1);
            tab.root.split_leaf(target, new_pane, split_id, axis)
        };
        if !inserted {
            return target;
        }
        self.reusing_ids |= id == u32::MAX || new_pane.0 == u32::MAX;
        self.next_pane = new_pane.0.wrapping_add(1).max(1);
        self.next_split = id.wrapping_add(1).max(1);
        tab.zoomed = false;
        tab.focused = new_pane;
        new_pane
    }

    /// Close the currently focused pane (`Cmd+W`).
    pub fn close_focused(&mut self) -> CloseOutcome<'a> {
        let target = self.focused_pane();
        self.close_pane(target)
    }

    /// Close a specific pane in the active tab (collapsing its parent split or closing the tab).
    pub fn close_pane(&mut self, target: PaneId) -> CloseOutcome<'a> {
        let Some(tab) = self.tabs.get_mut(self.active_tab) else { return CloseOutcome::NotFound };
        if tab.root.leaf_count() == 1 {
            if tab.focused != target {
                return CloseOutcome::NotFound;
            }
            let id = tab.id;
            return self.close_tab(id);
        }
        let Some(fallback_focus) = tab.root.remove_leaf(target) else {
            return CloseOutcome::NotFound;
        };
        if tab.focused == target {
            tab.focused = fallback_focus;
        }
        if tab.root.leaf_count() <= 1 {
            tab.zoomed = false;
        }
        CloseOutcome::PaneClosed {
            closed: target,
            next_focus: tab.focused,
        }
    }

    /// Close an entire workspace tab by id (e.g. clicking a tab's close button).
    pub fn close_tab(&mut self, id: TabId) -> CloseOutcome<'a> {
        let Some((idx, tab)) = self.tabs.iter().enumerate().find(|(_, t)| t.id == id) else {
            return CloseOutcome::NotFound;
        };
        if self.tabs.len() <= 1 {
            return CloseOutcome::LastPaneInLastTab;
        }
        let buffer = with alloc = self.alloc { Vec::with_capacity(tab.root.leaf_count()) };
        let closed_panes = PaneIds::collect(&tab.root, buffer, self.alloc);
        let removed = self.tabs.remove_shift(idx);
        let closed_tab = removed.id;
        removed.drop_with(self.alloc);
        if self.active_tab >= self.tabs.len() {
            self.active_tab = self.tabs.len() - 1;
        } else if idx < self.active_tab {
            self.active_tab -= 1;
        }
        CloseOutcome::TabClosed {
            closed_tab,
            closed_panes,
            next_focus: self.focused_pane(),
        }
    }

    pub fn focus_pane(&mut self, pane: PaneId) -> bool {
        let Some(tab) = self.tabs.get_mut(self.active_tab) else { return false };
        if tab.root.contains(pane) {
            let changed = tab.focused != pane;
            tab.focused = pane;
            changed
        } else {
            false
        }
    }

    /// Focus `pane` even if it lives in a different workspace tab, switching tabs and unzooming as needed.
    pub fn focus_pane_anywhere(&mut self, pane: PaneId) -> bool {
        let Some((idx, tab)) = self.tabs.iter_mut().enumerate().find(|(_, tab)| tab.root.contains(pane)) else {
            return false;
        };
        self.active_tab = idx;
        if tab.focused != pane {
            tab.zoomed = false;
        }
        tab.focused = pane;
        true
    }

    /// Cycle focus to next/previous pane in tree order (`Cmd+]` / `Cmd+[`).
    pub fn cycle_pane(&mut self, delta: isize) -> Option<PaneId> {
        let tab = self.tabs.get_mut(self.active_tab)?;
        let cur = tab.root.leaves().position(|p| p == tab.focused)?;
        let next = cycle_index(cur, delta, tab.root.leaf_count())?;
        let pane = tab.root.leaves().nth(next)?;
        tab.focused = pane;
        tab.zoomed = false;
        Some(tab.focused)
    }

    /// Move focus spatially to the nearest neighbor pane in `dir` (`Cmd+Opt+Arrow` / `HJKL`).
    pub fn focus_direction(&mut self, dir: FocusDir, area: TileRect, gap: f32) -> Option<PaneId> {
        let tab_idx = self.active_tab;
        if self.tabs.get(tab_idx)?.root.leaf_count() <= 1 {
            return None;
        }
        // The shell only redraws and resizes terminals on Some. Search the
        // full tree without changing the visible layout on a failed move.
        let layout = self.workspace_layout(area, gap, false);
        let cur = layout.panes.iter().find(|p| p.focused)?;
        let mut best: Option<(PaneId, f64)> = None;
        for cand in &layout.panes {
            // Deep splits can round both edges to the same screen coordinate.
            // Such a pane has no visible target and could match both directions.
            if cand.pane == cur.pane || cand.rect.width() == 0.0 || cand.rect.height() == 0.0 {
                continue;
            }
            // Sibling edges never cross. A gap-sized tolerance can admit a
            // pane in the opposite direction when the viewport is narrow.
            let a = cur.rect;
            let b = cand.rect;
            let (near, far, a0, a1, b0, b1) = match dir {
                FocusDir::Left => (b.x1, a.x0, a.y0, a.y1, b.y0, b.y1),
                FocusDir::Right => (a.x1, b.x0, a.y0, a.y1, b.y0, b.y1),
                FocusDir::Up => (b.y1, a.y0, a.x0, a.x1, b.x0, b.x1),
                FocusDir::Down => (a.y1, b.y0, a.x0, a.x1, b.x0, b.x1),
            };
            if near > far {
                continue;
            }
            let primary = f64::from(far) - f64::from(near);
            let overlap = a1.min(b1) > a0.max(b0);
            let perp = ((f64::from(a0) + f64::from(a1)) - (f64::from(b0) + f64::from(b1))).abs() * 0.5;
            // Strongly prefer panes sharing an edge (positive perpendicular overlap), then closest distance.
            let penalty = if overlap { 0.0 } else { 10_000.0 };
            let score = penalty + primary * 8.0 + perp;
            if best.map_or(true, |(_, bs)| score < bs) {
                best = Some((cand.pane, score));
            }
        }
        let (target, _) = best?;
        let tab = self.tabs.get_mut(tab_idx)?;
        tab.zoomed = false;
        tab.focused = target;
        Some(target)
    }

    /// Toggle zooming the focused pane to fill the workspace (`Cmd+Shift+Enter`).
    pub fn toggle_zoom(&mut self) -> bool {
        let Some(tab) = self.tabs.get_mut(self.active_tab) else { return false };
        if tab.root.leaf_count() <= 1 {
            tab.zoomed = false;
            return false;
        }
        tab.zoomed = !tab.zoomed;
        true
    }

    /// Set exact ratio of a split divider during live mouse drag.
    pub fn set_split_ratio(&mut self, split: SplitId, ratio: f32) -> bool {
        if !ratio.is_finite() {
            return false;
        }
        let clamped = ratio.clamp(MIN_RATIO, MAX_RATIO);
        let Some(tab) = self.tabs.get_mut(self.active_tab) else { return false };
        tab.root.set_ratio(split, clamped)
    }

    /// Nudge the nearest enclosing split of the focused pane along `dir` (`Cmd+Ctrl+Arrow`).
    pub fn nudge_focused_split(&mut self, dir: FocusDir, delta: f32) -> bool {
        if !delta.is_finite() {
            return false;
        }
        let axis = match dir {
            FocusDir::Left | FocusDir::Right => SplitAxis::Vertical,
            FocusDir::Up | FocusDir::Down => SplitAxis::Horizontal,
        };
        let signed = match dir {
            FocusDir::Left | FocusDir::Up => -delta.abs(),
            FocusDir::Right | FocusDir::Down => delta.abs(),
        };
        let Some(tab) = self.tabs.get_mut(self.active_tab) else { return false };
        let focused = tab.focused;
        tab.root.adjust_enclosing(focused, &|split_axis, ratio, _in_first| {
            (split_axis == axis).then(|| (ratio + signed).clamp(MIN_RATIO, MAX_RATIO))
        })
    }

    /// Grow (`delta > 0`) or shrink (`delta < 0`) the focused pane relative to its immediate
    /// enclosing split (`Cmd+` / `Cmd-` on split panes), always expanding/shrinking the focused
    /// pane regardless of whether it sits in the first or second child of the split.
    pub fn resize_focused_pane(&mut self, delta: f32) -> bool {
        if !delta.is_finite() {
            return false;
        }
        let Some(tab) = self.tabs.get_mut(self.active_tab) else { return false };
        if tab.zoomed || tab.root.leaf_count() <= 1 {
            return false;
        }
        let focused = tab.focused;
        tab.root.adjust_enclosing(focused, &|_axis, ratio, in_first| {
            let signed = if in_first { delta } else { -delta };
            let next = (ratio + signed).clamp(MIN_RATIO, MAX_RATIO);
            Some(if (next - ratio).abs() > 0.0001 { next } else { ratio })
        })
    }

    /// Reset all split ratios in the active tab to `0.5` (`Cmd+Shift+=`).
    pub fn equalize_splits(&mut self) {
        if let Some(tab) = self.tabs.get_mut(self.active_tab) {
            tab.root.equalize();
        }
    }

    /// Compute exact non-overlapping pane rects and draggable split handles for the active tab,
    /// allocating into the manager's allocator.
    pub fn layout(&self, area: TileRect, gap: f32) -> TileLayout<'a> {
        self.workspace_layout(area, gap, self.active_tab().zoomed)
    }

    // Shell layout and directional focus both require an infallible snapshot.
    fn workspace_layout(&self, area: TileRect, gap: f32, zoomed: bool) -> TileLayout<'a> {
        let alloc = self.alloc;
        let mut layout = self.prepare_layout(alloc, zoomed);
        let geometry = &mut layout.storage.0;
        let count = geometry.visible_count();
        let mut pending = LinearGuard::new(Vec::<(Link, TileRect)>::new(), |v| v.drop_with(alloc));
        with alloc = alloc {
            geometry.panes.0.reserve_exact(count);
            geometry.handles.0.reserve_exact(count - 1);
            pending.reserve_exact(count - 1);
            self.compute_layout(area, gap, geometry, &mut pending);
        }
        layout
    }

    /// Compute geometry in a caller-provided allocator (e.g. a per-frame bump arena).
    /// On failure, release both output columns and the traversal stack.
    pub fn layout_in<'b>(
        &self,
        area: TileRect,
        gap: f32,
        alloc: Alloc<'b>,
    ) -> Result<TileLayout<'b>, AllocFailure> {
        let mut layout = self.prepare_layout(alloc, self.active_tab().zoomed);
        let geometry = &mut layout.storage.0;
        let count = geometry.visible_count();
        let mut pending = LinearGuard::new(Vec::<(Link, TileRect)>::new(), |v| v.drop_with(alloc));
        with alloc = alloc {
            geometry.panes.0.try_reserve_exact(count)?;
            geometry.handles.0.try_reserve_exact(count - 1)?;
            // Every unzoomed split pushes a single deferred sibling at most once.
            pending.try_reserve_exact(count - 1)?;
            self.compute_layout(area, gap, geometry, &mut pending);
        }
        Ok(layout)
    }

    fn prepare_layout<'b>(&self, alloc: Alloc<'b>, zoomed: bool) -> TileLayout<'b> {
        let mut layout = TileLayout::empty(alloc);
        let geometry = &mut layout.storage.0;
        geometry.pane_count_in_tab = self.active_tab().root.leaf_count();
        geometry.is_zoomed = zoomed && geometry.pane_count_in_tab > 1;
        layout
    }

    fn compute_layout(
        &self,
        area: TileRect,
        gap: f32,
        geometry: &mut TileGeometry,
        pending: &mut Vec<(Link, TileRect)>,
    ) using alloc: Alloc<'_> {
        let tab = self.active_tab();
        // Preserve the logical 40px minimum. A non-finite origin has no
        // screen position and anchors at zero; an invalid end uses the minimum.
        let x0 = if area.x0.is_finite() { area.x0 } else { 0.0 };
        let y0 = if area.y0.is_finite() { area.y0 } else { 0.0 };
        let safe_area = TileRect::new(
            x0,
            y0,
            if area.x1.is_finite() { area.x1.max(x0 + 40.0) } else { x0 + 40.0 },
            if area.y1.is_finite() { area.y1.max(y0 + 40.0) } else { y0 + 40.0 },
        );
        if geometry.is_zoomed {
            geometry.panes.0.push(PaneLayout {
                pane: tab.focused,
                rect: safe_area,
                focused: true,
            });
        } else {
            tab.root.layout_into(
                safe_area,
                if gap.is_finite() { gap.max(0.0) } else { 0.0 },
                tab.focused,
                &mut geometry.panes.0,
                &mut geometry.handles.0,
                pending,
            );
        }
    }
}

impl TileNode {
    const fn single(pane: PaneId) -> Self {
        Self { root: Link::Leaf(pane), rightmost: pane, splits: Vec::new() }
    }

    pub fn leaf_count(&self) -> usize {
        self.splits.len() + 1
    }

    fn parent_of_leaf(&self, pane: PaneId) -> Option<usize> {
        // A fresh split always appends the new focused leaf's parent.
        let leaf = Link::Leaf(pane);
        self.splits.iter().rposition(|s| s.first == leaf || s.second == leaf)
    }

    pub fn contains(&self, pane: PaneId) -> bool {
        self.root == Link::Leaf(pane) || self.parent_of_leaf(pane).is_some()
    }

    /// Ascend until we reach an unvisited right sibling.
    fn successor(&self, mut child: Link, mut parent: Option<usize>) -> Option<(usize, Link)> {
        while let Some(index) = parent {
            let s = self.splits.get(index)?;
            if child == s.first {
                return Some((index, s.second));
            }
            child = Link::Branch(index);
            parent = s.parent;
        }
        None
    }

    pub fn collect_leaves(&self, out: &mut impl Extend<PaneId>) {
        out.extend(self.leaves());
    }

    fn leaves(&self) -> impl Iterator<Item = PaneId> + '_ {
        let mut cursor = Some((None, self.root));
        core::iter::from_fn(move || {
            let (mut parent, mut link) = cursor.take()?;
            loop {
                match link {
                    Link::Branch(i) => {
                        parent = Some(i);
                        link = self.splits.get(i)?.first;
                    }
                    Link::Leaf(id) => {
                        cursor = self.successor(link, parent).map(|(i, next)| (Some(i), next));
                        return Some(id);
                    }
                }
            }
        })
    }

    fn relink(&mut self, parent: Option<usize>, old: Link, new: Link) -> Option<()> {
        if let Link::Branch(i) = new {
            if Some(i) == parent || i >= self.splits.len() {
                return None;
            }
        }
        let slot = match parent {
            None => &mut self.root,
            Some(i) => {
                let s = self.splits.get_mut(i)?;
                if s.first == old { &mut s.first } else { &mut s.second }
            }
        };
        if *slot != old {
            return None;
        }
        *slot = new;
        if let Link::Branch(i) = new {
            self.splits.get_mut(i)?.parent = parent;
        }
        Some(())
    }

    fn split_leaf(
        &mut self,
        target: PaneId,
        new_pane: PaneId,
        id: SplitId,
        axis: SplitAxis,
    ) -> bool using alloc: Alloc<'_> {
        let parent = self.parent_of_leaf(target);
        let first = Link::Leaf(target);
        let index = self.splits.len();
        self.splits.push(Split {
            parent,
            id,
            axis,
            ratio: 0.5,
            first,
            second: Link::Leaf(new_pane),
        });
        if self.relink(parent, first, Link::Branch(index)).is_none() {
            let _removed = self.splits.pop();
            return false;
        }
        if self.rightmost == target {
            self.rightmost = new_pane;
        }
        true
    }

    /// Promote the sibling, then repair the incoming and outgoing links of
    /// the one split moved by dense removal. No other slot changes position.
    fn remove_leaf(&mut self, target: PaneId) -> Option<PaneId> {
        let index = self.parent_of_leaf(target)?;
        let split = *self.splits.get(index)?;
        let leaf = Link::Leaf(target);
        let sibling = if split.first == leaf { split.second } else { split.first };
        let forward = self.rightmost != target;
        let mut adjacent = if forward {
            let (_, next) = self.successor(leaf, Some(index))?;
            next
        } else {
            sibling
        };
        let next_focus = loop {
            match adjacent {
                Link::Leaf(pane) => break pane,
                Link::Branch(i) => {
                    let s = self.splits.get(i)?;
                    adjacent = if forward { s.first } else { s.second };
                }
            }
        };

        // Validate the last node's edges before committing either change.
        // Promotion can only replace an edge to the removed node with
        // its sibling or parent, both checked by relink.
        let last = self.splits.len().checked_sub(1)?;
        if index != last {
            let moved = self.splits.get(last)?;
            let incoming = Link::Branch(last);
            if let Some(parent) = moved.parent {
                let p = self.splits.get(parent)?;
                if parent == last || (p.first != incoming && p.second != incoming) {
                    return None;
                }
            } else if self.root != incoming {
                return None;
            }
            for child in [moved.first, moved.second] {
                if let Link::Branch(i) = child {
                    if i >= last || self.splits.get(i)?.parent != Some(last) {
                        return None;
                    }
                }
            }
        }
        self.relink(split.parent, Link::Branch(index), sibling)?;
        let _removed = self.splits.remove_swap(index);
        let old_last = self.splits.len();
        if index < old_last {
            let moved = *self.splits.get(index)?;
            self.relink(moved.parent, Link::Branch(old_last), Link::Branch(index))?;
            for child in [moved.first, moved.second] {
                if let Link::Branch(i) = child {
                    self.splits.get_mut(i)?.parent = Some(index);
                }
            }
        }
        if !forward {
            self.rightmost = next_focus;
        }
        Some(next_focus)
    }

    fn set_ratio(&mut self, target: SplitId, new_ratio: f32) -> bool {
        if let Some(split) = self.splits.iter_mut().find(|s| s.id == target) {
            split.ratio = new_ratio;
            true
        } else {
            false
        }
    }

    fn adjust_enclosing(
        &mut self,
        focused: PaneId,
        adjust: &impl Fn(SplitAxis, f32, bool) -> Option<f32>,
    ) -> bool {
        let mut child = Link::Leaf(focused);
        let mut parent = self.parent_of_leaf(focused);
        while let Some(i) = parent {
            let Some(s) = self.splits.get_mut(i) else { return false };
            if let Some(next) = adjust(s.axis, s.ratio, s.first == child) {
                let changed = next != s.ratio;
                s.ratio = next;
                return changed;
            }
            child = Link::Branch(i);
            parent = s.parent;
        }
        false
    }

    fn equalize(&mut self) {
        for split in self.splits.iter_mut() {
            split.ratio = 0.5;
        }
    }

    fn layout_into(
        &self,
        rect: TileRect,
        gap: f32,
        focused: PaneId,
        panes: &mut Vec<PaneLayout>,
        handles: &mut Vec<SplitHandle>,
        pending: &mut Vec<(Link, TileRect)>,
    ) using alloc: Alloc<'_> {
        let mut current = (self.root, rect);
        loop {
            let (link, rect) = current;
            match link {
                Link::Leaf(pane) => {
                    panes.push(PaneLayout { pane, rect, focused: pane == focused });
                    let Some(next) = pending.pop() else { return };
                    current = next;
                }
                Link::Branch(i) => {
                    let Some(s) = self.splits.get(i) else { return };
                    let mut first = rect;
                    let mut second = rect;
                    let mut divider = rect;
                    let mut hit = rect;
                    match s.axis {
                        SplitAxis::Vertical => {
                            let (a, b, lo, hi) = partition(rect.x0, rect.x1, gap, s.ratio);
                            first.x1 = a;
                            second.x0 = b;
                            divider.x0 = a;
                            divider.x1 = b;
                            hit.x0 = lo;
                            hit.x1 = hi;
                        }
                        SplitAxis::Horizontal => {
                            let (a, b, lo, hi) = partition(rect.y0, rect.y1, gap, s.ratio);
                            first.y1 = a;
                            second.y0 = b;
                            divider.y0 = a;
                            divider.y1 = b;
                            hit.y0 = lo;
                            hit.y1 = hi;
                        }
                    }
                    handles.push(SplitHandle {
                        split: s.id,
                        axis: s.axis,
                        rect: divider,
                        hit_rect: hit,
                        parent_rect: rect,
                    });
                    pending.push((s.second, second));
                    current = (s.first, first);
                }
            }
        }
    }
}

/// Round a coordinate to binary32, including subnormal values. Clamp in
/// binary64 first so a rounded divider cannot escape its finite parent.
fn bounded_coordinate(value: f64, start: f32, end: f32) -> f32 {
    let x = value.max(f64::from(start)).min(f64::from(end));
    let bits = x.to_bits();
    let sign = if x.is_sign_negative() { 1_u32 << 31 } else { 0 };
    let magnitude = bits & (u64::MAX >> 1);
    let exponent = magnitude >> 52;
    // Below 2^-150 even rounding up to the first subnormal is impossible.
    if exponent < 873 {
        return f32::from_bits(sign);
    }
    let (mantissa, shift) = if exponent < 897 {
        // Restore the implicit leading bit for subnormals, shifting 30..=53 bits.
        ((1_u64 << 52) | (magnitude & ((1_u64 << 52) - 1)), 926 - exponent)
    } else {
        // Rebase the exponent from bias 1023 to 127 before rounding.
        (magnitude - (896_u64 << 52), 29)
    };
    let high = mantissa >> shift;
    let remainder = mantissa & ((1_u64 << shift) - 1);
    let half = 1_u64 << (shift - 1);
    let rounded = high + u64::from(remainder > half || (remainder == half && high & 1 != 0));
    f32::from_bits(sign | u32::try_from(rounded).unwrap_or(f32::MAX.to_bits()))
}

/// Widen before subtracting opposite extremes. A subpixel parent cannot
/// promise a pixel per child, so divide its actual span proportionally.
fn partition(start: f32, end: f32, gap: f32, ratio: f32) -> (f32, f32, f32, f32) {
    let span = f64::from(end) - f64::from(start);
    let gap = f64::from(gap).min(span * 0.25);
    let available = span - gap;
    let width = available * f64::from(ratio);
    let width = if available >= 2.0 && width.is_finite() && width < 8_388_608.0 {
        let biased = width + 0.5;
        (biased - biased % 1.0).clamp(1.0, available - 1.0)
    } else {
        width
    };
    let a = f64::from(start) + width;
    let b = a + gap;
    let mid = (a + b) * 0.5;
    let bounded = |x| bounded_coordinate(x, start, end);
    (bounded(a), bounded(b), bounded(mid - 4.0), bounded(mid + 4.0))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fallible_layout_releases_every_partial_allocation() -> Result<(), blaze_own::testing::EveryFailure<AllocFailure>> {
        let base = blaze_own::testing::heap().alloc();
        let (mut wm, _, _) = TileManager::new(base);
        wm.split_focused(SplitAxis::Vertical);
        wm.split_focused(SplitAxis::Horizontal);
        let area = TileRect::new(0.0, 0.0, 800.0, 600.0);
        for zoomed in [false, true] {
            if zoomed {
                assert!(wm.toggle_zoom());
            }
            let expected = wm.layout(area, 2.0);
            let events = blaze_own::testing::every_failure(&base, |allocator| -> Result<(), AllocFailure> {
                let erased = blaze_own::Erased::new(allocator);
                let layout = wm.layout_in(area, 2.0, erased.handle())?;
                assert_eq!(layout, expected);
                Ok(())
            })?;
            assert_eq!(events, if zoomed { 1 } else { 3 });
        }
        Ok(())
    }

    #[test]
    fn teardown_after_collapse_partial_iteration_and_missing_panes() {
        let counting = blaze_own::testing::Counting::new(blaze_own::testing::heap().alloc());
        let erased = blaze_own::Erased::new(&counting);
        {
            let (mut wm, tab, first) = TileManager::new(erased.handle());
            assert_eq!(wm.close_tab(TabId(99)), CloseOutcome::NotFound);
            assert_eq!(wm.close_pane(PaneId(99)), CloseOutcome::NotFound);
            assert_eq!(wm.close_focused(), CloseOutcome::LastPaneInLastTab);
            let second = wm.split_focused(SplitAxis::Vertical);
            let third = wm.split_focused(SplitAxis::Horizontal);
            assert!(matches!(wm.close_pane(first), CloseOutcome::PaneClosed { .. }));
            let layout = wm.layout(TileRect::default(), 1.0);
            assert_eq!(layout.panes.len(), 2);
            wm.new_tab();
            let CloseOutcome::TabClosed { mut closed_panes, .. } = wm.close_tab(tab) else {
                panic!("split tab did not close");
            };
            assert_eq!(closed_panes.next(), Some(second));
            assert_eq!(closed_panes.as_slice(), &[third]);
            wm.split_focused(SplitAxis::Horizontal);
        }
        counting.assert_empty();
    }

    #[test]
    fn deep_chain_layout_and_promotion_preserve_tree_order() {
        let (mut wm, _, first) = TileManager::new(blaze_own::testing::heap().alloc());
        for _ in 0..4096 {
            wm.split_focused(SplitAxis::Vertical);
        }
        let area = TileRect::new(-f32::MAX, f32::NAN, f32::MAX, f32::INFINITY);
        let layout = wm.layout(area, f32::MAX);
        assert_eq!(layout.panes.len(), 4097);
        assert!(layout.panes.windows(2).all(|p| p[0].rect.x1 <= p[1].rect.x0));
        for pane in &layout.panes {
            let r = pane.rect;
            assert!(r.x0.is_finite() && r.x1.is_finite() && r.x0 <= r.x1);
            assert!(r.y0.is_finite() && r.y1.is_finite() && r.y0 <= r.y1);
        }
        assert!(!wm.set_split_ratio(layout.handles[0].split, f32::NAN));
        assert!(!wm.nudge_focused_split(FocusDir::Up, f32::INFINITY));
        assert!(!wm.resize_focused_pane(f32::NEG_INFINITY));
        assert!(matches!(wm.close_pane(first), CloseOutcome::PaneClosed { .. }));
        assert!(matches!(wm.close_focused(), CloseOutcome::PaneClosed { .. }));
        let ids = wm.active_tab_panes();
        assert_eq!(ids.len(), 4095);
        assert_eq!(ids[0], PaneId(2));
        assert_eq!(ids[4094], wm.focused_pane());
    }

    #[test]
    fn sidebar_targets_cannot_redirect_after_their_tab_closes() {
        let (mut wm, first_tab, first) = TileManager::new(blaze_own::testing::heap().alloc());
        let second = wm.split_focused(SplitAxis::Vertical);
        assert!(wm.toggle_zoom());
        let (other_tab, other) = wm.new_tab();
        assert!(wm.focus_pane_anywhere(first));
        assert!(!wm.active_tab().zoomed);
        assert_eq!(wm.active_tab().id, first_tab);
        assert!(matches!(wm.close_tab(first_tab), CloseOutcome::TabClosed { .. }));
        assert_eq!(wm.select_tab_by_id(first_tab), None);
        assert!(!wm.focus_pane(first));
        assert!(!wm.focus_pane_anywhere(second));
        assert_eq!(wm.focused_pane(), other);
        assert_eq!(wm.active_tab().id, other_tab);
    }

    #[test]
    fn retired_ids_cannot_target_a_promoted_split_or_a_reopened_pane() {
        let (mut wm, _, first) = TileManager::new(blaze_own::testing::heap().alloc());
        let second = wm.split_focused(SplitAxis::Vertical);
        let area = TileRect::new(0.0, 0.0, 800.0, 600.0);
        let retired = wm.layout(area, 2.0).handles[0].split;
        let third = wm.split_focused(SplitAxis::Horizontal);
        assert_eq!(
            wm.close_pane(first),
            CloseOutcome::PaneClosed { closed: first, next_focus: third }
        );
        let fourth = wm.split_focused(SplitAxis::Vertical);
        let before = wm.layout(area, 2.0);
        assert!(!wm.set_split_ratio(retired, 0.25));
        assert!(!wm.focus_pane_anywhere(first));
        assert_eq!(wm.close_pane(first), CloseOutcome::NotFound);
        assert_eq!(wm.active_tab_panes().as_slice(), &[second, third, fourth]);
        assert_eq!(wm.focused_pane(), fourth);
        assert_eq!(wm.layout(area, 2.0), before);
    }

    #[test]
    fn failed_direction_preserves_zoom_and_success_reveals_neighbor() {
        let (mut wm, _, left) = TileManager::new(blaze_own::testing::heap().alloc());
        let right = wm.split_focused(SplitAxis::Vertical);
        let area = TileRect::new(0.0, 0.0, 800.0, 600.0);
        assert!(wm.toggle_zoom());
        let before = wm.layout(area, 2.0);
        assert_eq!(wm.focus_direction(FocusDir::Right, area, 2.0), None);
        assert_eq!(wm.focused_pane(), right);
        assert_eq!(wm.layout(area, 2.0), before);
        assert_eq!(wm.focus_direction(FocusDir::Left, area, 2.0), Some(left));
        assert!(!wm.active_tab().zoomed);
        assert_eq!(wm.layout(area, 2.0).panes.len(), 2);
    }

    #[test]
    fn direction_skips_leaves_collapsed_by_rounding() {
        let (mut wm, _, _) = TileManager::new(blaze_own::testing::heap().alloc());
        for _ in 0..48 {
            wm.split_focused(SplitAxis::Vertical);
        }
        let area = TileRect::new(0.0, 0.0, 64.0, 64.0);
        let layout = wm.layout(area, 0.0);
        assert_eq!(layout.panes.last().unwrap().rect.width(), 0.0);
        assert_eq!(wm.focus_direction(FocusDir::Right, area, 0.0), None);
        let visible = layout.panes.iter().rev().find(|p| p.rect.width() > 0.0).unwrap();
        assert_eq!(wm.focus_direction(FocusDir::Left, area, 0.0), Some(visible.pane));
    }

    #[test]
    fn tile_rect_geometry() {
        let r = TileRect::new(10.0, 20.0, 110.0, 70.0);
        assert_eq!(r.width(), 100.0);
        assert_eq!(r.height(), 50.0);
        assert!(r.contains(10.0, 20.0));
        assert!(r.contains(60.0, 45.0));
        assert!(r.contains(110.0, 70.0));
        assert!(!r.contains(9.9, 45.0));
        assert!(!r.contains(60.0, 70.1));

        let inverted = TileRect::new(50.0, 50.0, 10.0, 20.0);
        assert_eq!(inverted.width(), 0.0);
        assert_eq!(inverted.height(), 0.0);
    }

    #[test]
    fn resize_focused_pane_grows_and_shrinks_both_sides() {
        let alloc = blaze_own::testing::heap().alloc();
        let (mut wm, _tab, p0) = TileManager::new(alloc);
        let p1 = wm.split_focused(SplitAxis::Vertical);
        let bounds = TileRect::new(0.0, 0.0, 1000.0, 600.0);

        let width_of = |wm: &TileManager<'_>, pid: PaneId| -> f32 {
            let l = wm.layout(bounds, 4.0);
            let r = l.panes.iter().find(|p| p.pane == pid).unwrap().rect;
            r.x1 - r.x0
        };

        // Focused on p1 (second child): +delta grows p1, -delta shrinks p1.
        assert_eq!(wm.focused_pane(), p1);
        let base_p1 = width_of(&wm, p1);
        assert!(wm.resize_focused_pane(0.10));
        let grown_p1 = width_of(&wm, p1);
        assert!(grown_p1 > base_p1, "p1 should grow: {grown_p1} > {base_p1}");
        assert!(wm.resize_focused_pane(-0.20));
        let shrunk_p1 = width_of(&wm, p1);
        assert!(shrunk_p1 < base_p1, "p1 should shrink: {shrunk_p1} < {base_p1}");

        // Equalize then focus p0 (first child): +delta grows p0, -delta shrinks p0.
        wm.equalize_splits();
        assert!(wm.focus_pane(p0));
        let base_p0 = width_of(&wm, p0);
        assert!(wm.resize_focused_pane(0.10));
        let grown_p0 = width_of(&wm, p0);
        assert!(grown_p0 > base_p0, "p0 should grow: {grown_p0} > {base_p0}");
        assert!(wm.resize_focused_pane(-0.20));
        let shrunk_p0 = width_of(&wm, p0);
        assert!(shrunk_p0 < base_p0, "p0 should shrink: {shrunk_p0} < {base_p0}");
    }

    #[test]
    fn tabs_splits_focus_zoom_and_close_lifecycle() {
        let alloc = blaze_own::testing::heap().alloc();
        let (mut wm, t1, p1) = TileManager::new(alloc);
        let bounds = TileRect::new(0.0, 0.0, 1200.0, 800.0);

        assert_eq!(wm.tabs().len(), 1);
        assert_eq!(wm.active_tab_index(), 0);
        assert_eq!(wm.active_tab().id, t1);
        assert_eq!(wm.focused_pane(), p1);
        assert!(!wm.toggle_zoom());
        assert_eq!(wm.close_focused(), CloseOutcome::LastPaneInLastTab);

        let p2 = wm.split_focused(SplitAxis::Vertical);
        let p3 = wm.split_focused(SplitAxis::Horizontal);
        assert_eq!(wm.active_tab_panes().as_slice(), &[p1, p2, p3]);
        assert_eq!(wm.focused_pane(), p3);

        // Layout has 3 panes and 2 split handles.
        let lay = wm.layout(bounds, 4.0);
        assert_eq!(lay.panes.len(), 3);
        assert_eq!(lay.handles.len(), 2);
        assert_eq!(lay.pane_count_in_tab, 3);
        assert!(!lay.is_zoomed);

        // Directional navigation: p3 (bottom-right) -> Up -> p2 (top-right) -> Left -> p1 (left).
        assert_eq!(wm.focus_direction(FocusDir::Up, bounds, 4.0), Some(p2));
        assert_eq!(wm.focus_direction(FocusDir::Left, bounds, 4.0), Some(p1));
        assert_eq!(wm.focus_direction(FocusDir::Right, bounds, 4.0), Some(p2));

        // Zoom focused pane p2.
        assert!(wm.toggle_zoom());
        let zoomed = wm.layout(bounds, 4.0);
        assert!(zoomed.is_zoomed);
        assert_eq!(zoomed.panes.len(), 1);
        assert_eq!(zoomed.panes[0].pane, p2);
        assert!(zoomed.handles.is_empty());

        // Cycle pane unzooms and wraps around.
        assert_eq!(wm.cycle_pane(1), Some(p3));
        assert!(!wm.active_tab().zoomed);

        // New tab + tab navigation + cross-tab focus.
        let (t2, p4) = wm.new_tab();
        assert_eq!(wm.tabs().len(), 2);
        assert_eq!(wm.active_tab().id, t2);
        assert_eq!(wm.focused_pane(), p4);
        assert_eq!(wm.select_tab_slot(1), Some(p3));
        assert_eq!(wm.select_tab_slot(9), Some(p4));
        assert_eq!(wm.cycle_tab(-1), Some(p3));
        assert!(wm.focus_pane_anywhere(p4));
        assert_eq!(wm.active_tab().id, t2);

        // Close tab t2 -> returns to t1.
        match wm.close_tab(t2) {
            CloseOutcome::TabClosed { closed_tab, closed_panes, next_focus } => {
                assert_eq!(closed_tab, t2);
                assert_eq!(closed_panes.as_slice(), &[p4]);
                assert_eq!(next_focus, p3);
            }
            CloseOutcome::PaneClosed { .. } | CloseOutcome::LastPaneInLastTab | CloseOutcome::NotFound => {
                panic!("expected TabClosed");
            }
        }

        // Close p3 and p2 -> leaves only p1.
        assert_eq!(
            wm.close_pane(p3),
            CloseOutcome::PaneClosed { closed: p3, next_focus: p2 }
        );
        assert_eq!(
            wm.close_focused(),
            CloseOutcome::PaneClosed { closed: p2, next_focus: p1 }
        );
        assert_eq!(wm.active_tab_panes().as_slice(), &[p1]);
        assert_eq!(wm.close_focused(), CloseOutcome::LastPaneInLastTab);
    }

    #[test]
    fn split_ratio_drag_nudge_and_tiny_viewport_never_panic() {
        let alloc = blaze_own::testing::heap().alloc();
        let (mut wm, _t1, _p1) = TileManager::new(alloc);
        let _p2 = wm.split_focused(SplitAxis::Vertical);
        let lay = wm.layout(TileRect::new(0.0, 0.0, 1000.0, 500.0), 4.0);
        let split_id = lay.handles[0].split;

        assert!(wm.set_split_ratio(split_id, 0.01));
        let clamped_low = wm.layout(TileRect::new(0.0, 0.0, 1000.0, 500.0), 4.0);
        assert!(clamped_low.panes[0].rect.width() >= 140.0);

        assert!(wm.nudge_focused_split(FocusDir::Right, 0.25));
        let nudged = wm.layout(TileRect::new(0.0, 0.0, 1000.0, 500.0), 4.0);
        assert!(nudged.panes[0].rect.width() > clamped_low.panes[0].rect.width());

        // Degenerate / tiny viewport must not panic.
        let tiny = wm.layout(TileRect::new(0.0, 0.0, 0.0, 0.0), 100.0);
        assert_eq!(tiny.panes.len(), 2);
        assert!(tiny.panes[0].rect.width() >= 1.0);
        assert!(tiny.panes[1].rect.width() >= 1.0);
    }
}
