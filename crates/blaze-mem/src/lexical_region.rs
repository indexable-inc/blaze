//! First-class lexical bump regions over [`Frame`] (`blaze-mem::lexical_region`).
//!
//! Replaces multi-line `Erased` / `Bump` / `ResetGuard` boilerplate with one unwind-safe lexical
//! scope backed by a compile-time invariant lifetime `'r`:
//!
//! - [`LexicalRegion<'r>`]: invariant-lifetime bump handle handing out [`Alloc`], [`Bump`],
//!   [`BBox`], and typed frame allocations that cannot escape the closure.
//! - [`with_region`]: runs a `for<'r>` closure over a [`Frame`], resetting and trimming committed
//!   memory down to `keep_committed` on exit or panic unwind via [`Frame::reset_guard`].
//! - [`with_nested_region`] & [`LexicalRegion::nested`]: exclusive sub-regions that roll back
//!   only inner allocations on exit or unwind.
//! - [`region!`]: bind `with alloc = r.alloc() { ... }` inside the region to grow
//!   [`blaze_own::cap::Vec`] and [`blaze_own::cap::String`] in its frame.

use core::{fmt, marker::PhantomData};

use blaze_own::{Alloc, BBox, Box as OwnBox, Bump};

use crate::frame::{Frame, Marker};

/// Unwind-safe guard that resets and trims `frame` via [`Frame::reset_guard`] on drop while
/// retaining exclusive access for nested marker rollbacks.
struct RegionResetGuard<'f> {
    frame: &'f mut Frame,
    keep_committed: usize,
}

impl Drop for RegionResetGuard<'_> {
    fn drop(&mut self) {
        // Delegate to `Frame::reset_guard` so reset + trim logic stays in one home (Rule 30).
        drop(self.frame.reset_guard(self.keep_committed));
    }
}

/// A lexically scoped bump region with invariant lifetime `'r`.
///
/// Created only inside higher-ranked closures ([`with_region`], [`with_nested_region`],
/// [`LexicalRegion::nested`], or [`region!`]): the invariant `'r` parameter and `for<'r>` bound
/// prove at compile time that nothing allocated through [`LexicalRegion::alloc`],
/// [`LexicalRegion::bump`], or any container helper can escape the lexical region.
pub struct LexicalRegion<'r> {
    // Frame already carries its allocator header. Reborrow it only for the handle lifetime.
    frame: &'r mut Frame,
    _invariant: PhantomData<fn(&'r ()) -> &'r ()>,
}

impl LexicalRegion<'_> {
    /// One-word erased [`Alloc`] handle bound to this lexical region.
    #[inline]
    pub fn alloc(&self) -> Alloc<'_> {
        Alloc::of(self.frame())
    }

    /// One-word [`Bump`] handle bound to this lexical region, supporting `into_bump_slice` /
    /// `into_bump_str` / `into_bump_ref`.
    #[inline]
    pub fn bump(&self) -> Bump<'_> {
        Bump::of(self.frame())
    }

    /// One-word branded [`blaze_own::Arena`] bound to this region. Its `alloc()` supplies
    /// the frame's allocation capability, and the arena itself supports bump teardown.
    #[inline]
    pub fn arena(&self) -> blaze_own::Arena<'_> {
        self.frame.arena()
    }

    /// Shared view of the underlying [`Frame`].
    #[inline]
    pub fn frame(&self) -> &Frame {
        self.frame
    }

    /// Places `value` in this region; its storage is reclaimed in bulk when the region exits.
    #[inline]
    #[track_caller]
    #[expect(
        clippy::mut_from_ref,
        reason = "each bump allocation returns fresh, disjoint memory in the frame"
    )]
    pub fn alloc_val<T>(&self, value: T) -> &mut T {
        self.frame.alloc(value)
    }

    /// Copies `values` into this region.
    #[inline]
    #[track_caller]
    #[expect(
        clippy::mut_from_ref,
        reason = "each bump allocation returns fresh, disjoint memory in the frame"
    )]
    pub fn alloc_slice_copy<T: Copy>(&self, values: &[T]) -> &mut [T] {
        self.frame.alloc_slice_copy(values)
    }

    /// Allocates `len` values initialized by `f(0)`, `f(1)`, ..., in this region.
    #[inline]
    #[track_caller]
    #[expect(
        clippy::mut_from_ref,
        reason = "each bump allocation returns fresh, disjoint memory in the frame"
    )]
    pub fn alloc_slice_fill_with<T>(&self, len: usize, f: impl FnMut(usize) -> T) -> &mut [T] {
        self.frame.alloc_slice_fill_with(len, f)
    }

    /// Copies `text` into this region.
    #[inline]
    #[track_caller]
    #[expect(
        clippy::mut_from_ref,
        reason = "each bump allocation returns fresh, disjoint memory in the frame"
    )]
    pub fn alloc_str(&self, text: &str) -> &mut str {
        self.frame.alloc_str(text)
    }

    /// Boxes `value` in this region as a [`BBox`].
    #[inline]
    pub fn boxed<T>(&self, value: T) -> BBox<'_, T> {
        OwnBox::new_in(value, self.bump())
    }

    /// Bytes currently in use in the underlying frame.
    #[inline]
    pub fn used(&self) -> usize {
        self.frame.used()
    }

    /// Committed bytes currently held by the underlying frame.
    #[inline]
    pub fn committed(&self) -> usize {
        self.frame.committed()
    }

    /// Peak bytes used in the underlying frame since its last reset.
    #[inline]
    pub fn peak(&self) -> usize {
        self.frame.peak()
    }

    /// Captures a [`Marker`] at the frame's current cursor.
    #[inline]
    pub fn mark(&self) -> Marker {
        self.frame.mark()
    }

    /// Opens a nested sub-region with an exclusive rollback guard.
    ///
    /// Every allocation made inside `f` is rolled back on return or unwind while preserving all
    /// outer allocations made before this call.
    #[inline]
    pub fn nested<R>(&mut self, f: impl for<'inner> FnOnce(LexicalRegion<'inner>) -> R) -> R {
        with_nested_region(self.frame, f)
    }
}

impl fmt::Debug for LexicalRegion<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LexicalRegion")
            .field("used", &self.used())
            .field("committed", &self.committed())
            .field("peak", &self.peak())
            .finish()
    }
}

/// Runs `f` inside a top-level lexical bump region over `frame`, resetting `frame` and trimming
/// committed bytes down to `keep_committed` on both normal return and panic unwind.
///
/// The `for<'r>` bound combined with [`LexicalRegion<'r>`]'s invariant lifetime proves at compile
/// time that no allocation or handle from `r` can escape `f`.
#[inline]
pub fn with_region<R>(
    frame: &mut Frame,
    keep_committed: usize,
    f: impl for<'r> FnOnce(LexicalRegion<'r>) -> R,
) -> R {
    let guard = RegionResetGuard { frame, keep_committed };
    let region = LexicalRegion { frame: &mut *guard.frame, _invariant: PhantomData };
    f(region)
}

/// Runs `f` inside a nested sub-region of `outer` with an exclusive rollback guard.
///
/// Exclusive `&mut Frame` access prevents the closure from capturing `outer` and leaking
/// post-marker allocations across the rollback.
/// On return or panic unwind, the cursor rolls back to the entry marker while preserving every
/// outer allocation made before this call.
#[inline]
pub fn with_nested_region<R>(
    outer: &mut Frame,
    f: impl for<'r> FnOnce(LexicalRegion<'r>) -> R,
) -> R {
    let guard = outer.marker_guard();
    let region = LexicalRegion { frame: &mut *guard.frame, _invariant: PhantomData };
    f(region)
}

/// Adapter trait powering [`region!`] so the same macro opens a resetting top-level region on a
/// [`Frame`] and a marker-rollback sub-region on an enclosing [`LexicalRegion`].
pub trait RegionOwner {
    /// Opens a lexical region (top-level reset + trim on [`Frame`], marker rollback on [`LexicalRegion`]).
    fn enter_lexical_region<R>(
        &mut self,
        keep_committed: usize,
        f: impl for<'r> FnOnce(LexicalRegion<'r>) -> R,
    ) -> R;

    /// Opens a marker-rollback nested sub-region without resetting earlier allocations.
    fn enter_nested_region<R>(
        &mut self,
        f: impl for<'r> FnOnce(LexicalRegion<'r>) -> R,
    ) -> R;
}

impl RegionOwner for Frame {
    #[inline]
    fn enter_lexical_region<R>(
        &mut self,
        keep_committed: usize,
        f: impl for<'r> FnOnce(LexicalRegion<'r>) -> R,
    ) -> R {
        with_region(self, keep_committed, f)
    }

    #[inline]
    fn enter_nested_region<R>(
        &mut self,
        f: impl for<'r> FnOnce(LexicalRegion<'r>) -> R,
    ) -> R {
        with_nested_region(self, f)
    }
}

impl RegionOwner for LexicalRegion<'_> {
    #[inline]
    fn enter_lexical_region<R>(
        &mut self,
        _keep_committed: usize,
        f: impl for<'r> FnOnce(LexicalRegion<'r>) -> R,
    ) -> R {
        self.nested(f)
    }

    #[inline]
    fn enter_nested_region<R>(
        &mut self,
        f: impl for<'r> FnOnce(LexicalRegion<'r>) -> R,
    ) -> R {
        self.nested(f)
    }
}

/// Zero-boilerplate lexical bump region macro.
///
/// # Forms
/// - `region!(frame => r { ... })`: top-level region resetting `frame` and keeping one warm
///   [`CHUNK`](crate::chunks::CHUNK) on drop/unwind; when given an enclosing `LexicalRegion`,
///   automatically opens a marker-rollback nested sub-region.
/// - `region!(frame, keep_committed => r { ... })`: top-level region with explicit
///   `keep_committed` trim watermark.
/// - `region!(nested frame => r { ... })`: explicit marker-rollback sub-region on a [`Frame`].
/// - Add `mut` before `r` (`region!(frame => mut r { ... })`) when opening inner `region!(r => ...)`
///   sub-regions inside the block.
#[macro_export]
macro_rules! region {
    (nested $owner:expr => mut $r:ident { $($body:tt)* }) => {{
        use $crate::lexical_region::RegionOwner as _;
        $owner.enter_nested_region(|mut $r: $crate::lexical_region::LexicalRegion<'_>| {
            $($body)*
        })
    }};
    (nested $owner:expr => $r:ident { $($body:tt)* }) => {{
        use $crate::lexical_region::RegionOwner as _;
        $owner.enter_nested_region(|$r: $crate::lexical_region::LexicalRegion<'_>| {
            $($body)*
        })
    }};
    ($owner:expr, $keep:expr => mut $r:ident { $($body:tt)* }) => {{
        use $crate::lexical_region::RegionOwner as _;
        $owner.enter_lexical_region($keep, |mut $r: $crate::lexical_region::LexicalRegion<'_>| {
            $($body)*
        })
    }};
    ($owner:expr, $keep:expr => $r:ident { $($body:tt)* }) => {{
        use $crate::lexical_region::RegionOwner as _;
        $owner.enter_lexical_region($keep, |$r: $crate::lexical_region::LexicalRegion<'_>| {
            $($body)*
        })
    }};
    ($owner:expr => mut $r:ident { $($body:tt)* }) => {{
        use $crate::lexical_region::RegionOwner as _;
        $owner.enter_lexical_region(
            $crate::chunks::CHUNK,
            |mut $r: $crate::lexical_region::LexicalRegion<'_>| {
                $($body)*
            },
        )
    }};
    ($owner:expr => $r:ident { $($body:tt)* }) => {{
        use $crate::lexical_region::RegionOwner as _;
        $owner.enter_lexical_region(
            $crate::chunks::CHUNK,
            |$r: $crate::lexical_region::LexicalRegion<'_>| {
                $($body)*
            },
        )
    }};
}

#[cfg(test)]
mod tests {
    use std::panic;

    use blaze_own::{DropWith, LinearGuard, cap};

    use super::{with_nested_region, with_region};
    use crate::Tag;
    use crate::chunks::CHUNK;
    use crate::frame::Frame;

    #[test]
    fn nested_region_macro_rolls_back_to_marker_preserving_outer_bytes() {
        let Ok(mut frame) = Frame::with_reserve(16 << 20, Tag::Other) else {
            panic!("failed to reserve test frame");
        };

        let total = region!(frame => mut outer {
            let outer_vals = outer.alloc_slice_copy(&[10u64, 20, 30]);
            let outer_sum: u64 = outer_vals.iter().sum();
            let used_after_outer = outer.used();
            assert!(used_after_outer > 0);

            // Inner `region!` over `outer` uses the exclusive rollback guard.
            let inner_sum = region!(outer => inner {
                with alloc = inner.alloc() {
                    let bump = inner.bump();
                    let mut v = LinearGuard::new(cap::Vec::with_capacity(64), |v| v.drop_with(bump));
                    for i in 0..64u64 {
                        v.push(i);
                    }
                    let txt = LinearGuard::new(cap::String::from_str("nested-scratch"), |s| s.drop_with(bump));
                    assert_eq!(txt.as_str(), "nested-scratch");
                    assert!(inner.used() > used_after_outer);
                    v.iter().sum::<u64>()
                }
            });

            // Marker rollback freed inner allocations while preserving outer allocations.
            assert_eq!(outer.used(), used_after_outer);

            // A second nested sub-region via explicit `nested` reuses the rolled-back space cleanly.
            let second_inner = outer.nested(|inner2| {
                let b = inner2.boxed(7u64);
                assert!(inner2.used() > used_after_outer);
                *b
            });
            assert_eq!(outer.used(), used_after_outer);

            outer_sum + inner_sum + second_inner
        });

        assert_eq!(total, 60 + (63 * 64 / 2) + 7);
        assert_eq!(frame.used(), 0);
        assert!(frame.committed() <= CHUNK);
    }

    #[test]
    fn nested_rollback_survives_public_cut_history_compaction() {
        let mut frame = Frame::new(Tag::Other).expect("reserve test frame");
        let start = frame.mark();
        frame.alloc(0u8);
        frame.reset_to(start);
        frame.alloc(1u8);
        let before = frame.used();
        with_nested_region(&mut frame, |mut outer| {
            for _ in 0..20 {
                outer.alloc_val(2u8);
                outer.nested(|inner| {
                    inner.alloc_val(3u8);
                    let _ = inner.mark();
                });
            }
        });
        assert_eq!(frame.used(), before);
    }

    #[test]
    fn with_nested_region_preserves_prior_frame_usage() {
        let Ok(mut frame) = Frame::with_reserve(16 << 20, Tag::Other) else {
            panic!("failed to reserve test frame");
        };

        let _ = frame.alloc_slice_copy(&[1u64, 2, 3, 4]);
        let before = frame.used();
        assert!(before > 0);

        let sum = with_nested_region(&mut frame, |inner| {
            with alloc = inner.alloc() {
                let bump = inner.bump();
                let mut v = LinearGuard::new(cap::Vec::with_capacity(32), |v| v.drop_with(bump));
                v.extend_from_slice(&[5u64, 15, 25]);
                assert!(inner.used() > before);
                v.iter().sum::<u64>()
            }
        });
        assert_eq!(sum, 45);
        assert_eq!(frame.used(), before);

        // Explicit `region!(nested frame => ...)` form also rolls back to `before`.
        let extra = region!(nested frame => inner {
            let s = inner.alloc_str("ephemeral");
            assert!(inner.used() > before);
            s.len()
        });
        assert_eq!(extra, 9);
        assert_eq!(frame.used(), before);
    }

    #[test]
    fn keep_committed_trims_excess_pages_on_drop() {
        let Ok(mut frame) = Frame::with_reserve(16 << 20, Tag::Other) else {
            panic!("failed to reserve test frame");
        };

        // Allocate 3 MiB burst (> 2 MiB CHUNK), then verify `keep_committed = CHUNK` trims back.
        let len = region!(frame, CHUNK => r {
            let big = r.alloc_slice_fill_with(3 << 20, |i| u8::try_from(i & 0xff).unwrap_or(0));
            assert!(r.committed() > CHUNK);
            big.len()
        });
        assert_eq!(len, 3 << 20);
        assert_eq!(frame.used(), 0);
        assert!(
            frame.committed() <= CHUNK,
            "expected committed <= {CHUNK}, got {}",
            frame.committed()
        );

        // `keep_committed = 0` trims all committed chunks back to 0 bytes on exit.
        let got = with_region(&mut frame, 0, |r| {
            let v = r.alloc_val(99u32);
            assert!(r.committed() > 0);
            *v
        });
        assert_eq!(got, 99);
        assert_eq!(frame.used(), 0);
        assert_eq!(frame.committed(), 0);
    }

    #[test]
    fn unwind_safety_rolls_back_nested_markers_and_trims_top_level_region() {
        let Ok(mut frame) = Frame::with_reserve(16 << 20, Tag::Other) else {
            panic!("failed to reserve test frame");
        };

        // 1. Panic inside a nested region rolls back only to the inner marker; outer stays alive.
        let survived = region!(frame, CHUNK => mut outer {
            let _ = outer.alloc_slice_copy(&[0xaau8; 256]);
            let before_inner = outer.used();
            assert!(before_inner >= 256);

            let caught = panic::catch_unwind(panic::AssertUnwindSafe(|| {
                region!(outer => inner {
                    let _ = inner.alloc_slice_fill_with(4096, |_| 0xbbu8);
                    assert!(inner.used() > before_inner);
                    panic!("simulated panic inside nested lexical region");
                });
            }));
            assert!(caught.is_err());
            assert_eq!(outer.used(), before_inner);
            before_inner
        });
        assert!(survived >= 256);
        assert_eq!(frame.used(), 0);

        // 2. Panic inside a top-level region with `keep_committed = 0` resets and trims to 0.
        let top_unwound = panic::catch_unwind(panic::AssertUnwindSafe(|| {
            region!(frame, 0 => r {
                let _ = r.alloc_slice_fill_with(3 << 20, |_| 0xccu8);
                assert!(r.used() > 0);
                assert!(r.committed() > CHUNK);
                panic!("simulated panic inside top-level lexical region");
            });
        }));
        assert!(top_unwound.is_err());
        assert_eq!(frame.used(), 0);
        assert_eq!(frame.committed(), 0);
    }

    #[test]
    fn arena_handle_supports_cap_containers_with_rollback() {
        let Ok(mut frame) = Frame::with_reserve(8 << 20, Tag::Other) else {
            panic!("failed to reserve test frame");
        };

        let total = region!(frame, 0 => r {
            let arena = r.arena();
            with alloc = arena.alloc() {
                let mut v = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(arena));
                for i in 0..64u64 {
                    v.push(i);
                }
                let mut s = LinearGuard::new(cap::String::from_str("region:"), |s| s.drop_with(arena));
                s.push_str("arena");
                assert_eq!(s.as_str(), "region:arena");
                v.iter().copied().sum::<u64>()
            }
        });
        assert_eq!(total, (0..64u64).sum::<u64>());
        assert_eq!(frame.used(), 0);
        assert_eq!(frame.committed(), 0);
    }
}
