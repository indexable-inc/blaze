//! Constant-memory [`VirtualList`] for 100,000+ rows with fixed or variable row heights.
//!
//! - Uses a Fenwick (Binary Indexed) tree over row heights so both `offset_for_row(i)` and
//!   `row_at_offset(scroll_y)` run in $O(\log N)$ (and $O(1)$ when `fixed_row_height` is used).
//! - Maintains a fixed pool of `visible_rows + overscan` ECS row entities (e.g. 24–40 entities
//!   total even for 100,000 items), recycling them via equality-guarded updates with zero entity
//!   spawn/despawn churn while scrolling!

use core::alloc::Allocator;

use blaze_ecs::Entity;
use blaze_ecs::guarded::guard;
use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, Erased};

use crate::components::{ActionTag, Hidden, TreeRowState};
use crate::error::UiError;
use crate::types::f64_to_f32;
use crate::ui::{UiContext, write_text};

/// Visible slice computed by [`VirtualList::visible_range`].
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct VisibleRange {
    pub first_row: usize,
    pub count: usize,
    pub first_row_y: f32,
    pub total_height: f32,
}

/// High-scale virtualized list controller backed by a fixed pool of reusable ECS row entities.
pub struct VirtualList<A: Allocator + Copy + 'static> {
    /// Total logical item count (e.g. 100,000).
    total_items: usize,
    /// Uniform row height when variable heights are not enabled.
    default_row_h: f32,
    rows: RowStorage<A>,
    /// Current vertical scroll offset in CSS pixels.
    pub scroll_y: f32,
    /// Fixed pool of reusable ECS row entities (`pool.len() ≈ viewport_rows + 4`).
    pub(crate) pool: Vec<Entity>,
    /// Logical row zero's action ID, retained when pool slots are recycled.
    action_base: u32,
}

impl<A: Allocator + Copy + 'static> Drop for VirtualList<A> {
    fn drop(&mut self) {
        let storage = Erased::new(self.rows.alloc);
        with alloc = storage.handle() {
            self.pool.clear_and_free();
        }
    }
}

impl<A: Allocator + Copy + 'static> VirtualList<A> {
    pub fn pool(&self) -> &[Entity] {
        self.pool.as_slice()
    }
}

// Even a usize::MAX-row list ends at index usize::MAX - 1.
const UNBOUND: usize = usize::MAX;

// Row buffers and the entity pool share one allocator.
struct RowStorage<A: Allocator + Copy> {
    alloc: A,
    /// Optional per-row heights and a 1-indexed Fenwick prefix-sum tree.
    heights: Vec<f32>,
    fenwick: Vec<f64>,
    /// Last bound logical item index per pool slot (skips re-binding unchanged rows!).
    bound_item: Vec<usize>,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<RowStorage<Alloc<'static>>>() == 80);

impl<A: Allocator + Copy> Drop for RowStorage<A> {
    fn drop(&mut self) {
        let storage = Erased::new(self.alloc);
        with alloc = storage.handle() {
            self.heights.clear_and_free();
            self.fenwick.clear_and_free();
            self.bound_item.clear_and_free();
        }
    }
}

impl<A: Allocator + Copy + 'static> VirtualList<A> {
    /// Create a fixed-height virtual list over `total_items` items (zero per-item allocation!).
    pub fn new_fixed_in(total_items: usize, row_height: f32, alloc: A) -> Self {
        Self {
            total_items,
            default_row_h: row_height.max(8.0).min(f32::MAX),
            rows: RowStorage {
                alloc,
                heights: Vec::new(),
                fenwick: Vec::new(),
                bound_item: Vec::new(),
            },
            scroll_y: 0.0,
            pool: Vec::new(),
            action_base: 0,
        }
    }

    /// Create a variable-height virtual list backed by an $O(\log N)$ Fenwick prefix-sum tree.
    pub fn new_variable_in(row_heights: &[f32], alloc: A) -> Result<Self, UiError> {
        let n = row_heights.len();
        let mut list = Self::new_fixed_in(n, 22.0, alloc);
        let storage = Erased::new(alloc);
        with alloc = storage.handle() {
            let rows = &mut list.rows;
            rows.heights.try_reserve_exact(n)?;
            rows.fenwick.try_reserve_exact(n.checked_add(1).ok_or(UiError::CapacityExceeded)?)?;
            rows.fenwick.try_push(0.0).map_err(|r| UiError::Alloc(r.why))?;
            for &h in row_heights {
                let clamped = h.max(8.0).min(f32::MAX);
                rows.heights.try_push(clamped).map_err(|r| UiError::Alloc(r.why))?;
                rows.fenwick.try_push(0.0).map_err(|r| UiError::Alloc(r.why))?;
            }
        }
        for i in 0..n {
            let h = list.rows.heights.get(i).copied().unwrap_or(22.0);
            list.fenwick_add(i.strict_add(1), f64::from(h));
        }
        Ok(list)
    }

    #[inline]
    pub const fn total_items(&self) -> usize {
        self.total_items
    }

    #[inline]
    pub fn is_variable(&self) -> bool {
        !self.rows.heights.is_empty()
    }

    /// Total scrollable content height in CSS pixels.
    pub fn total_height(&self) -> f32 {
        self.offset_of(self.total_items)
    }

    /// Update in $O(\log N)$, or $O(\log^2 N)$ when shrinking an extreme row
    /// requires recovering smaller neighbors lost to floating-point rounding.
    pub fn set_row_height(&mut self, index: usize, new_height: f32) {
        if !new_height.is_finite() {
            return;
        }
        let clamped = new_height.max(8.0);
        if let Some(slot) = self.rows.heights.get_mut(index) {
            let delta = f64::from(clamped) - f64::from(*slot);
            if delta.abs() > 1e-4 {
                *slot = clamped;
                self.fenwick_add(index.strict_add(1), delta);
            }
        }
    }

    /// Y offset of logical item `index` (`O(1)` fixed, `O(log N)` variable).
    pub fn offset_of(&self, index: usize) -> f32 {
        let clamped = index.min(self.total_items);
        if self.is_variable() {
            f64_to_f32(self.fenwick_sum(clamped))
        } else {
            usize_to_f32(clamped) * self.default_row_h
        }
        .min(f32::MAX)
    }

    /// Find the first visible row at vertical offset `scroll_y` (`O(1)` fixed, `O(log N)` variable).
    pub fn row_at_offset(&self, scroll_y: f32) -> usize {
        if self.total_items == 0 || scroll_y <= 0.0 {
            return 0;
        }
        if !self.is_variable() {
            let idx = f32_floor_usize(scroll_y / self.default_row_h);
            return idx.min(self.total_items.saturating_sub(1));
        }
        self.variable_row_at(f64::from(scroll_y))
    }

    // Use the same precision for both binary lifting and exclusive-end comparison.
    fn variable_row_at(&self, scroll_y: f64) -> usize {
        let n = self.rows.heights.len();
        let mut idx: usize = 0;
        let mut acc: f64 = 0.0;
        let mut bit: usize = 1;
        while bit <= n / 2 {
            bit <<= 1;
        }
        while bit > 0 {
            if let Some(next) = idx.checked_add(bit).filter(|&next| next <= n) {
                let v = self.rows.fenwick.get(next).copied().unwrap_or(0.0);
                if acc + v <= scroll_y {
                    acc += v;
                    idx = next;
                }
            }
            bit >>= 1;
        }
        idx.min(self.total_items.saturating_sub(1))
    }

    /// Compute the exact visible window for `viewport_h` with `overscan` extra rows.
    pub fn visible_range(&self, viewport_h: f32, overscan: usize) -> VisibleRange {
        let total_h = self.total_height();
        if self.total_items == 0 || !viewport_h.is_finite() || viewport_h <= 0.0 {
            return VisibleRange { first_row: 0, count: 0, first_row_y: 0.0, total_height: total_h };
        }
        // Adding a row to a large absolute f32 offset can leave it unchanged.
        // Locate the exclusive end directly, even for a usize::MAX-sized list.
        let (first_row, count) = if self.is_variable() {
            let height = f64::from(viewport_h);
            let max_scroll = (self.fenwick_sum(self.total_items) - height).max(0.0);
            let sy = f64::from(self.scroll_y.max(0.0)).min(max_scroll);
            let first = self.variable_row_at(sy);
            let end_y = sy + height;
            let last = self.variable_row_at(end_y);
            // variable_row_at returns an index strictly below total_items.
            let end = last.strict_add(usize::from(self.fenwick_sum(last) < end_y));
            (first, end.saturating_sub(first))
        } else {
            let sy = self.scroll_y.max(0.0).min((total_h - viewport_h).max(0.0));
            let first = self.row_at_offset(sy);
            let span = (sy - self.offset_of(first)).max(0.0) + viewport_h;
            (first, f32_floor_usize(gpu::math::ceil(span / self.default_row_h)))
        };
        let with_over = count.max(1).saturating_add(overscan).min(self.total_items.strict_sub(first_row));
        VisibleRange { first_row, count: with_over, first_row_y: self.offset_of(first_row), total_height: total_h }
    }

    /// Scroll by `delta_y` clamped cleanly to `[0, total_height - viewport_h]`.
    pub fn scroll_by(&mut self, delta_y: f32, viewport_h: f32) -> bool {
        if !delta_y.is_finite() || !viewport_h.is_finite() {
            return false;
        }
        let max_scroll = (self.total_height() - viewport_h.max(0.0)).max(0.0);
        let next = (self.scroll_y.max(0.0) + delta_y).clamp(0.0, max_scroll);
        if !next.is_nan() && (!self.scroll_y.is_finite() || (next - self.scroll_y).abs() > 0.01) {
            self.scroll_y = next;
            true
        } else {
            false
        }
    }

    /// Mount the fixed pool of `pool_size` reusable ECS row entities under `parent` ONCE.
    pub fn mount_pool<'a>(
        &mut self,
        ui: &mut UiContext<'a, A>,
        parent: Entity,
        prefix: &str,
        pool_size: usize,
        action_base: u32,
    ) -> Result<(), UiError>
    using alloc: Alloc<'a> {
        if let Some(last) = pool_size.checked_sub(1) {
            let index = u32::try_from(last)?;
            action_base.checked_add(index).ok_or(UiError::CapacityExceeded)?;
        }
        // Keep the previous bindings intact until both buffers can hold the new pool.
        let row_storage = Erased::new(self.rows.alloc);
        with alloc = row_storage.handle() {
            self.pool.try_reserve_exact(pool_size.saturating_sub(self.pool.len()))?;
            let bound = &mut self.rows.bound_item;
            bound.try_reserve_exact(pool_size.saturating_sub(bound.len()))?;
        }
        self.action_base = action_base;
        self.pool.clear();
        self.rows.bound_item.clear();
        let mut name_buf = guard(String::new(), alloc);
        for i in 0..pool_size {
            name_buf.0.clear();
            write_text(&mut name_buf.0, format_args!("{prefix}_{i}"))?;
            let index = u32::try_from(i)?;
            let act = action_base.checked_add(index).ok_or(UiError::CapacityExceeded)?;
            let row = ui.spawn_tree_row(
                parent,
                name_buf.0.as_str(),
                "",
                "",
                TreeRowState { depth: 0, has_children: false, expanded: false, target: None },
                act,
            )?;
            with alloc = row_storage.handle() { self.pool.try_push(row) }.map_err(|r| UiError::Alloc(r.why))?;
            with alloc = row_storage.handle() { self.rows.bound_item.try_push(UNBOUND) }
                .map_err(|r| UiError::Alloc(r.why))?;
        }
        Ok(())
    }

    /// Synchronize the fixed ECS row pool to the currently visible slice using `bind_row(row_idx,
    /// label_out, sub_out)`. Returns how many pooled row entities actually changed text!
    pub fn sync_visible<'a, F>(
        &mut self,
        ui: &mut UiContext<'a, A>,
        viewport_h: f32,
        mut bind_row: F,
    ) -> Result<usize, UiError>
    using alloc: Alloc<'a>
    where
        F: FnMut(usize, &mut blaze_own::String<A>, &mut blaze_own::String<A>),
    {
        let range = self.visible_range(viewport_h, 0);
        let pool_n = self.pool.len();
        let visible_n = range.count.min(pool_n);
        let storage = ui.alloc();
        let mut lbl_buf = blaze_own::String::new_in(storage);
        let mut sub_buf = blaze_own::String::new_in(storage);
        let mut updated: usize = 0;

        for slot_i in 0..pool_n {
            let Some(&row_ent) = self.pool.get(slot_i) else { continue };
            if slot_i < visible_n {
                let item_idx = range.first_row.checked_add(slot_i).ok_or(UiError::CapacityExceeded)?;
                let index = u32::try_from(item_idx)?;
                let action = self.action_base.checked_add(index).ok_or(UiError::CapacityExceeded)?;
                if ui.world.has_tag_typed::<Hidden>(row_ent)? {
                    let _ = ui.world.remove_tag_typed::<Hidden>(row_ent)?;
                    // Visibility changes the paint order and GPU slot membership.
                    ui.mark_full_dirty();
                }
                let prev = self.rows.bound_item.get(slot_i).copied();
                if prev != Some(item_idx) {
                    lbl_buf.clear();
                    sub_buf.clear();
                    bind_row(item_idx, &mut lbl_buf, &mut sub_buf);
                    let c1 = ui.set_label_text(row_ent, lbl_buf.as_str())?;
                    let c2 = ui.set_sub_text(row_ent, sub_buf.as_str())?;
                    let _ = ui.world.set_copy_if_changed(row_ent, ActionTag(action))?;
                    if let Some(b) = self.rows.bound_item.get_mut(slot_i) {
                        *b = item_idx;
                    }
                    if c1 || c2 {
                        updated = updated.strict_add(1);
                    }
                }
            } else if !ui.world.has_tag_typed::<Hidden>(row_ent)? {
                ui.world.add_tag_typed::<Hidden>(row_ent)?;
                if let Some(b) = self.rows.bound_item.get_mut(slot_i) {
                    *b = UNBOUND;
                }
                ui.mark_full_dirty();
            }
        }
        Ok(updated)
    }

    /// Force re-binding a single logical item `item_idx` if it is currently visible in the pool.
    pub fn invalidate_item(&mut self, item_idx: usize) {
        for slot in self.rows.bound_item.as_mut_slice() {
            if *slot == item_idx {
                *slot = UNBOUND;
            }
        }
    }

    fn fenwick_add(&mut self, mut i: usize, delta: f64) {
        // Both callers supply a one-based height index. The f64 backing
        // allocation bounds i well below usize::MAX / 2, so i + width fits.
        while i > 0 {
            let Some(&old) = self.rows.fenwick.get(i) else { break };
            let width = i & i.wrapping_neg();
            let mut next = old + delta;
            // A huge old row can absorb every other height in its block.
            // Re-sum from the already updated child blocks if subtraction
            // would lose more than one f32 unit of relative precision.
            if delta < 0.0 && old * f64::EPSILON > next * f64::from(f32::EPSILON) {
                let mut child = i.strict_sub(1);
                let start = i & child;
                let Some(&height) = self.rows.heights.get(child) else { return };
                next = f64::from(height);
                while child > start {
                    let Some(&sum) = self.rows.fenwick.get(child) else { return };
                    next += sum;
                    child &= child.strict_sub(1);
                }
            }
            let Some(slot) = self.rows.fenwick.get_mut(i) else { return };
            *slot = next;
            i = i.strict_add(width);
        }
    }

    fn fenwick_sum(&self, mut i: usize) -> f64 {
        let mut s = 0.0f64;
        let max_i = self.rows.fenwick.len().saturating_sub(1);
        i = i.min(max_i);
        while i > 0 {
            s += self.rows.fenwick.get(i).copied().unwrap_or(0.0);
            i &= i.strict_sub(1);
        }
        s
    }
}

#[test]
fn variable_rows_survive_a_large_prefix_and_shrink() {
    let alloc = blaze_own::testing::heap().alloc();
    let big = 268_435_456.0;
    let Ok(mut list) = VirtualList::new_variable_in(&[big, 8.0, 8.0, 8.0, 8.0], alloc) else {
        panic!("variable list initialization failed");
    };
    list.scroll_y = big;
    let visible = list.visible_range(16.0, 0);
    assert_eq!((visible.first_row, visible.count), (1, 2));
    list.set_row_height(0, 8.0);
    assert_eq!(list.total_height(), 40.0);
    list.set_row_height(2, f32::MAX);
    list.set_row_height(2, 8.0);
    assert_eq!(list.total_height(), 40.0);
    assert_eq!(list.row_at_offset(24.0), 3);
    assert_eq!(list.visible_range(f32::INFINITY, 0).count, 0);
    assert!(!list.scroll_by(f32::INFINITY, 16.0));
}

#[inline]
pub(crate) fn usize_to_f32(v: usize) -> f32 {
    v.to_be_bytes().iter().fold(0.0, |acc, &byte| acc * 256.0 + f32::from(byte))
}

fn f32_floor_usize(v: f32) -> usize {
    if !(v >= 1.0) {
        return 0;
    }
    // Positive normal values have a 24-bit significand with an implicit leading one.
    let exponent = (v.to_bits() >> 23).strict_sub(127);
    if exponent >= usize::BITS {
        return usize::MAX;
    }
    let significand = blaze_int::idx((v.to_bits() & 0x7f_ffff) | 0x80_0000);
    if exponent < 23 {
        significand.strict_shr(23u32.strict_sub(exponent))
    } else {
        significand.strict_shl(exponent.strict_sub(23))
    }
}
