//! Iris/Coq-proved branded token cells: [`GhostToken<'id>`] and [`GhostCell<'id, T>`]
//! (`#![no_std]`, 0 bytes extra size, 0 ns runtime checks).
//!
//! # Why `GhostToken` + `GhostCell` delete `unsafe` in graphs and intrusive lists
//!
//! Traditional shared-mutation data structures (doubly-linked lists, parent-pointer trees, cyclic
//! graphs) either reach for `unsafe` raw pointers or pay runtime borrow-flag overhead and panics
//! with `RefCell<T>`.
//!
//! `GhostCell` (Yanovski, Dang, Jung, Dreyer — ICFP 2021, proved sound in Iris/Coq) separates:
//! - **Pointer identity** (`&GhostCell<'id, T>`): freely copyable, aliasable, and cyclic.
//! - **Access permission** (`GhostToken<'id>`): linear, unique, zero-sized, invariant in `'id`.
//!
//! Borrowing `&GhostToken<'id>` grants simultaneous shared `&T` access to any number of
//! `'id`-branded cells. Borrowing `&mut GhostToken<'id>` grants exclusive `&mut T` access to a
//! single cell via [`GhostCell::borrow_mut`], or simultaneous exclusive `[&mut T; N]` access to
//! `N` provably non-overlapping cells via [`GhostCell::borrow_mut_disjoint`].
//!
//! # Zero-overhead layout
//!
//! - `size_of::<GhostToken<'_>>() == 0`
//! - `size_of::<GhostCell<'_, T>>() == size_of::<T>()`
//! - `align_of::<GhostCell<'_, T>>() == align_of::<T>()`
//!
//! # Compile-time brand isolation & aliasing rejection
//!
//! ```compile_fail
//! use blaze_own::ghost::{GhostCell, GhostToken};
//!
//! GhostToken::new(|tok_a| {
//!     let cell = GhostCell::new(10u32);
//!     GhostToken::new(|tok_b| {
//!         let _ = cell.borrow(&tok_b);
//!     });
//!     let _ = cell.borrow(&tok_a);
//! });
//! ```
//!
//! ```compile_fail,E0499
//! use blaze_own::ghost::{GhostCell, GhostToken};
//!
//! GhostToken::new(|mut tok| {
//!     let a = GhostCell::new(1u32);
//!     let b = GhostCell::new(2u32);
//!     let ra = a.borrow_mut(&mut tok);
//!     let rb = b.borrow_mut(&mut tok);
//!     *ra += *rb;
//! });
//! ```

use core::{
    cell::UnsafeCell,
    fmt,
    marker::PhantomData,
    mem::{align_of, size_of},
};

use crate::Brand;

/// Unique, unforgeable zero-sized permission token governing every [`GhostCell<'id, T>`] carrying
/// the same invariant lifetime brand `'id`.
///
/// Constructible only via [`GhostToken::new`], which mints a fresh higher-ranked `'id` that cannot
/// unify with any other token's brand. Because `GhostToken` is neither `Copy` nor `Clone`:
/// - `&GhostToken<'id>` permits arbitrary simultaneous [`GhostCell::borrow`] shared reads.
/// - `&mut GhostToken<'id>` permits exclusive [`GhostCell::borrow_mut`] writes or checked-disjoint
///   multi-node writes via [`GhostCell::borrow_mut_disjoint`].
pub struct GhostToken<'id> {
    _brand: PhantomData<fn(&'id ()) -> &'id ()>,
}

const _: () = assert!(size_of::<GhostToken<'_>>() == 0);

impl fmt::Debug for GhostToken<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("GhostToken")
    }
}

impl GhostToken<'_> {
    /// Creates a fresh, unforgeable [`GhostToken<'id>`] for the duration of `f`.
    ///
    /// The higher-ranked `for<'id>` bound guarantees that two calls to `GhostToken::new` produce
    /// distinct invariant lifetime brands that the type checker can never unify, and neither the
    /// token nor any `'id`-branded [`GhostCell`] can escape `f`.
    #[inline]
    pub fn new<R>(f: impl for<'id> FnOnce(GhostToken<'id>) -> R) -> R {
        f(GhostToken { _brand: PhantomData })
    }
}

impl<'id> GhostToken<'id> {
    /// Restores a [`GhostToken<'id>`] when consuming an exclusive `Perm<'id, T>` of the same brand.
    ///
    /// # Safety
    ///
    /// The caller must consume the sole exclusive permission for `'id` (ensuring no duplicate
    /// token or `SharedPerm` exists for `'id`).
    #[inline]
    pub(crate) const unsafe fn from_exclusive_brand() -> Self {
        Self { _brand: PhantomData }
    }

    /// Returns the copyable invariant [`Brand<'id>`] identifying this token's scope.
    ///
    /// `Brand<'id>` carries lifetime identity only and grants no read or write access to any cell.
    #[inline]
    pub const fn brand(&self) -> Brand<'id> {
        Brand::PHANTOM
    }

    /// Shared read of `cell` using `&self`.
    #[inline]
    pub fn borrow<'a, T: ?Sized>(&'a self, cell: &'a GhostCell<'id, T>) -> &'a T {
        cell.borrow(self)
    }

    /// Exclusive mutable borrow of `cell` using `&mut self`.
    #[inline]
    pub fn borrow_mut<'a, T: ?Sized>(&'a mut self, cell: &'a GhostCell<'id, T>) -> &'a mut T {
        cell.borrow_mut(self)
    }

    /// Simultaneous exclusive mutable borrows of `N` distinct cells using `&mut self`.
    ///
    /// Returns `None` if any two entries in `cells` alias or overlap in memory.
    #[inline]
    pub fn borrow_mut_disjoint<'a, T, const N: usize>(
        &'a mut self,
        cells: [&'a GhostCell<'id, T>; N],
    ) -> Option<[&'a mut T; N]> {
        GhostCell::borrow_mut_disjoint(cells, self)
    }
}

/// A `#[repr(transparent)]` branded cell whose runtime layout is identical to `T` (**0 bytes**
/// overhead), governed statically by the unique [`GhostToken<'id>`] of brand `'id`.
///
/// Unlike `core::cell::RefCell`, borrow checking happens entirely at compile time through the
/// external token: multiple `&GhostCell<'id, T>` aliases (doubly-linked list `prev`/`next`
/// links, parent-pointer trees, or cyclic graph edges) may coexist freely while mutation remains
/// statically exclusive and branch-free.
#[repr(transparent)]
pub struct GhostCell<'id, T: ?Sized> {
    _brand: PhantomData<fn(&'id ()) -> &'id ()>,
    value: UnsafeCell<T>,
}

const _: () = {
    assert!(size_of::<GhostCell<'_, u64>>() == size_of::<u64>());
    assert!(align_of::<GhostCell<'_, u64>>() == align_of::<u64>());
    assert!(size_of::<GhostCell<'_, [u8; 32]>>() == 32);
};

// SAFETY (Iris/GhostCell Send invariant):
// Owning a `GhostCell<'id, T>` by value confers exclusive ownership of its `T` (just like `T`
// itself), and no `&GhostCell` alias can exist while moving `GhostCell` by value. Therefore
// sending `GhostCell<'id, T>` across threads is sound whenever `T: Send`.
unsafe impl<T: ?Sized + Send> Send for GhostCell<'_, T> {}

// SAFETY (Iris/GhostCell Sync invariant):
// A shared `&GhostCell<'id, T>` can only be dereferenced by presenting a token of the unique
// invariant brand `'id`:
// - Shared access (`borrow` via `&GhostToken<'id>`, `&Perm<'id, T>`, or `SharedPerm<'id, T>`)
//   yields `&T` concurrently across threads, which is sound when `T: Sync`.
// - Exclusive access (`borrow_mut` / `borrow_mut_disjoint` via `&mut GhostToken<'id>` or
//   `&mut Perm<'id, T>`) yields `&mut T` on whichever thread holds the unique token, allowing
//   values of `T` to be swapped or replaced across threads, which is sound when `T: Send`.
// Combined, `T: Send + Sync` is both necessary and sufficient for `GhostCell<'id, T>: Sync`.
unsafe impl<T: ?Sized + Send + Sync> Sync for GhostCell<'_, T> {}

impl<T> GhostCell<'_, T> {
    /// Wraps `value` in a [`GhostCell`] with zero runtime overhead.
    #[inline]
    pub const fn new(value: T) -> Self {
        Self { _brand: PhantomData, value: UnsafeCell::new(value) }
    }

    /// Consumes the cell and returns the contained value.
    #[inline]
    pub fn into_inner(self) -> T {
        self.value.into_inner()
    }
}

impl<'id, T> GhostCell<'id, T> {
    /// Reinterprets an exclusive `&mut T` as `&mut GhostCell<'id, T>` in place.
    #[inline]
    pub fn from_mut(t: &mut T) -> &mut Self {
        let ptr: *mut Self = (&raw mut *t).cast();
        // SAFETY: `GhostCell<'id, T>` is `#[repr(transparent)]` over `UnsafeCell<T>`, which is
        // `#[repr(transparent)]` over `T`. `t` is a valid, uniquely borrowed `&mut T`, and the
        // returned lifetime is tied to `t` (which also enforces `'id: '_` by well-formedness).
        unsafe { &mut *ptr }
    }

    /// Reinterprets a mutable slice `&mut [T]` as `&mut [GhostCell<'id, T>]` in place.
    #[inline]
    pub fn from_slice_mut(slice: &mut [T]) -> &mut [Self] {
        let ptr: *mut Self = slice.as_mut_ptr().cast();
        let len = slice.len();
        // SAFETY: `GhostCell<'id, T>` is `#[repr(transparent)]` over `T` with identical size and
        // alignment; `slice` is a valid, uniquely borrowed mutable slice of `len` elements.
        unsafe { core::slice::from_raw_parts_mut(ptr, len) }
    }

    /// Simultaneously borrows `N` distinct `GhostCell<'id, T>` nodes mutably through one
    /// `&mut GhostToken<'id>`.
    ///
    /// Returns `Some([&mut T; N])` if and only if all `N` cell references are pairwise distinct
    /// and non-overlapping in memory; returns `None` if any two entries alias or overlap.
    #[inline]
    pub fn borrow_mut_disjoint<'a, const N: usize>(
        cells: [&'a Self; N],
        _token: &'a mut GhostToken<'id>,
    ) -> Option<[&'a mut T; N]> {
        let size = size_of::<T>();
        for i in 0..N {
            let addr_i = (cells[i] as *const Self).addr();
            for j in (i + 1)..N {
                let addr_j = (cells[j] as *const Self).addr();
                let overlaps = if size == 0 {
                    addr_i == addr_j
                } else {
                    addr_i.abs_diff(addr_j) < size
                };
                if overlaps {
                    return None;
                }
            }
        }

        // SAFETY:
        // 1. Holding `&'a mut GhostToken<'id>` proves exclusive access across all `'id`-branded
        //    cells for the entire borrow lifetime `'a`: no other `&T` or `&mut T` into any `'id`
        //    cell can exist while `'a` is active.
        // 2. The pairwise check above proves every pair `(i, j)` with `i != j` points to
        //    non-overlapping `T` storage (and distinct addresses even for ZSTs), so the `N`
        //    returned `&'a mut T` references never alias one another.
        // 3. Each `cells[k]` is a valid `&'a GhostCell<'id, T>`, so `cells[k].value.get()` is
        //    properly aligned, dereferenceable, and initialized for `'a`.
        Some(cells.map(|cell| unsafe { &mut *cell.value.get() }))
    }

    /// Replaces the contained value using exclusive `&mut GhostToken<'id>`, returning the old one.
    #[inline]
    pub fn replace(&self, value: T, token: &mut GhostToken<'id>) -> T {
        core::mem::replace(self.borrow_mut(token), value)
    }

    /// Takes the contained value, replacing it with `T::default()`.
    #[inline]
    pub fn take(&self, token: &mut GhostToken<'id>) -> T
    where
        T: Default,
    {
        core::mem::take(self.borrow_mut(token))
    }
}

impl<'id, T: ?Sized> GhostCell<'id, T> {
    /// Returns a shared reference `&T`, proven alias-free against writers by `&GhostToken<'id>`.
    #[inline]
    pub fn borrow<'a>(&'a self, _token: &'a GhostToken<'id>) -> &'a T {
        let ptr = self.value.get();
        // SAFETY: Holding `&'a GhostToken<'id>` proves no `&mut GhostToken<'id>` or
        // `&mut Perm<'id, _>` exists for `'a` (the `'id` token is unique and non-Copy), so no
        // mutable reference can alias `ptr` during `'a`.
        unsafe { &*ptr }
    }

    /// Returns an exclusive mutable reference `&mut T`, proven unique by `&mut GhostToken<'id>`.
    #[inline]
    pub fn borrow_mut<'a>(&'a self, _token: &'a mut GhostToken<'id>) -> &'a mut T {
        let ptr = self.value.get();
        // SAFETY: Holding `&'a mut GhostToken<'id>` proves exclusive access across all
        // `'id`-branded cells for `'a`; no other `&T` or `&mut T` to `ptr` can exist.
        unsafe { &mut *ptr }
    }

    /// Returns an exclusive reference `&mut T` when the cell itself is uniquely borrowed.
    #[inline]
    pub fn get_mut(&mut self) -> &mut T {
        self.value.get_mut()
    }

    /// Returns the raw pointer to the inner value.
    #[inline]
    pub const fn as_ptr(&self) -> *mut T {
        self.value.get()
    }
}

impl<T> From<T> for GhostCell<'_, T> {
    #[inline]
    fn from(value: T) -> Self {
        Self::new(value)
    }
}

impl<T: Default> Default for GhostCell<'_, T> {
    #[inline]
    fn default() -> Self {
        Self::new(T::default())
    }
}

impl<T: ?Sized> fmt::Debug for GhostCell<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("GhostCell { .. }")
    }
}

// =================================================================================================
// 100% Safe User-Code Tests (`#![forbid(unsafe_code)]`)
// =================================================================================================

#[cfg(test)]
mod tests {
    #![forbid(unsafe_code)]

    use core::mem::{align_of, size_of};

    use blaze_sim::Config;

    use super::{GhostCell, GhostToken};

    fn assert_send<T: Send>() {}
    fn assert_sync<T: Sync>() {}

    #[test]
    fn zero_overhead_layout_and_send_sync_bounds() {
        assert_eq!(size_of::<GhostToken<'_>>(), 0);
        assert_eq!(size_of::<GhostCell<'_, u8>>(), size_of::<u8>());
        assert_eq!(size_of::<GhostCell<'_, u64>>(), size_of::<u64>());
        assert_eq!(align_of::<GhostCell<'_, u64>>(), align_of::<u64>());
        assert_eq!(size_of::<GhostCell<'_, [u32; 7]>>(), size_of::<[u32; 7]>());

        assert_send::<GhostToken<'static>>();
        assert_sync::<GhostToken<'static>>();
        assert_send::<GhostCell<'static, u64>>();
        assert_sync::<GhostCell<'static, u64>>();
        assert_send::<GhostCell<'static, core::cell::Cell<u32>>>();
    }

    #[test]
    fn from_mut_into_inner_replace_take_and_disjoint_edge_cases() {
        let mut plain = 41u32;
        GhostToken::new(|mut token| {
            let cell = GhostCell::from_mut(&mut plain);
            *cell.borrow_mut(&mut token) += 1;
            assert_eq!(*cell.borrow(&token), 42);
            assert_eq!(cell.replace(99, &mut token), 42);
            assert_eq!(cell.take(&mut token), 99);
            assert_eq!(*cell.borrow(&token), 0);
            *cell.borrow_mut(&mut token) = 77;
        });
        assert_eq!(plain, 77);

        let owned = GhostCell::new(1234u64);
        assert_eq!(owned.into_inner(), 1234);

        // Disjoint N=0, N=1, N=2, N=3, duplicate rejection, and ZST duplicate rejection.
        GhostToken::new(|mut token| {
            let empty = GhostCell::<u32>::borrow_mut_disjoint([], &mut token);
            assert!(empty.is_some());

            let a = GhostCell::new(10u32);
            let b = GhostCell::new(20u32);
            let c = GhostCell::new(30u32);

            let one = GhostCell::borrow_mut_disjoint([&a], &mut token);
            assert!(one.is_some());
            if let Some([ra]) = one {
                *ra = 11;
            }

            // Duplicate aliases MUST be rejected with `None`.
            assert!(GhostCell::borrow_mut_disjoint([&a, &a], &mut token).is_none());
            assert!(GhostCell::borrow_mut_disjoint([&a, &b, &a], &mut token).is_none());
            assert!(GhostCell::borrow_mut_disjoint([&b, &c, &c], &mut token).is_none());

            // Distinct cells succeed simultaneously.
            let three = token.borrow_mut_disjoint([&a, &b, &c]);
            let Some([ra, rb, rc]) = three else {
                panic!("distinct cells must yield simultaneous mutable borrows");
            };
            core::mem::swap(ra, rc);
            *rb += *ra + *rc;
            assert_eq!((*a.borrow(&token), *b.borrow(&token), *c.borrow(&token)), (30, 61, 11));

            // ZST aliasing check.
            let z = GhostCell::new(());
            assert!(GhostCell::borrow_mut_disjoint([&z, &z], &mut token).is_none());
            assert!(GhostCell::borrow_mut_disjoint([&z], &mut token).is_some());
        });
    }

    /// 100% `#![forbid(unsafe_code)]` doubly-linked list proving zero-overhead safe mutation,
    /// O(1) splicing, and simultaneous multi-node updates via `borrow_mut_disjoint`.
    #[test]
    fn forbid_unsafe_doubly_linked_list_and_disjoint_splice() {
        struct Node<'a, 'id> {
            val: u32,
            prev: Option<&'a GhostCell<'id, Node<'a, 'id>>>,
            next: Option<&'a GhostCell<'id, Node<'a, 'id>>>,
        }

        impl<'a, 'id> Node<'a, 'id> {
            const fn new(val: u32) -> Self {
                Self { val, prev: None, next: None }
            }
        }

        assert_eq!(size_of::<GhostCell<'_, Node<'_, '_>>>(), size_of::<Node<'_, '_>>());

        fn walk_fwd<'a, 'id>(
            head: &'a GhostCell<'id, Node<'a, 'id>>,
            token: &GhostToken<'id>,
        ) -> [u32; 4] {
            let mut out = [0u32; 4];
            let mut cur = Some(head);
            let mut i = 0;
            while let Some(node) = cur {
                let n = node.borrow(token);
                out[i] = n.val;
                i += 1;
                cur = n.next;
            }
            assert_eq!(i, 4);
            out
        }

        fn walk_bwd<'a, 'id>(
            tail: &'a GhostCell<'id, Node<'a, 'id>>,
            token: &GhostToken<'id>,
        ) -> [u32; 4] {
            let mut out = [0u32; 4];
            let mut cur = Some(tail);
            let mut i = 0;
            while let Some(node) = cur {
                let n = node.borrow(token);
                out[i] = n.val;
                i += 1;
                cur = n.prev;
            }
            assert_eq!(i, 4);
            out
        }

        GhostToken::new(|mut token| {
            let n0 = GhostCell::new(Node::new(10));
            let n1 = GhostCell::new(Node::new(20));
            let n2 = GhostCell::new(Node::new(30));
            let n3 = GhostCell::new(Node::new(40));

            // Link all 4 nodes in one simultaneous disjoint borrow!
            {
                let Some([a, b, c, d]) = GhostCell::borrow_mut_disjoint([&n0, &n1, &n2, &n3], &mut token) else {
                    panic!("4 distinct list nodes must borrow disjointly");
                };
                a.next = Some(&n1);
                b.prev = Some(&n0);
                b.next = Some(&n2);
                c.prev = Some(&n1);
                c.next = Some(&n3);
                d.prev = Some(&n2);
            }

            assert_eq!(walk_fwd(&n0, &token), [10, 20, 30, 40]);
            assert_eq!(walk_bwd(&n3, &token), [40, 30, 20, 10]);

            // Swap payloads of `n1` and `n2` simultaneously while unlinking `n2` and re-inserting at tail:
            // Order becomes: n0(10) <-> n1(30) <-> n3(40) <-> n2(20).
            {
                let Some([b, c, d]) = GhostCell::borrow_mut_disjoint([&n1, &n2, &n3], &mut token) else {
                    panic!("3 distinct list nodes must borrow disjointly");
                };
                core::mem::swap(&mut b.val, &mut c.val);
                // Splice `c` (n2) out between `b` (n1) and `d` (n3), then append after `d` (n3).
                b.next = Some(&n3);
                d.prev = Some(&n1);
                d.next = Some(&n2);
                c.prev = Some(&n3);
                c.next = None;
            }

            assert_eq!(walk_fwd(&n0, &token), [10, 30, 40, 20]);
            assert_eq!(walk_bwd(&n2, &token), [20, 40, 30, 10]);
        });
    }

    /// 100% `#![forbid(unsafe_code)]` cyclic graph + parent-pointer mutation proving safe cycles
    /// with zero `unsafe` and zero `RefCell` overhead.
    #[test]
    fn forbid_unsafe_cyclic_graph_and_parent_tree() {
        struct Vertex<'a, 'id> {
            label: u8,
            weight: i32,
            parent: Option<&'a GhostCell<'id, Vertex<'a, 'id>>>,
            edges: [Option<&'a GhostCell<'id, Vertex<'a, 'id>>>; 2],
        }

        impl<'a, 'id> Vertex<'a, 'id> {
            const fn new(label: u8, weight: i32) -> Self {
                Self { label, weight, parent: None, edges: [None, None] }
            }
        }

        assert_eq!(size_of::<GhostCell<'_, Vertex<'_, '_>>>(), size_of::<Vertex<'_, '_>>());

        GhostToken::new(|mut token| {
            // Build a directed 3-cycle A -> B -> C -> A plus a self-loop on C and parent pointers.
            let a = GhostCell::new(Vertex::new(b'A', 100));
            let b = GhostCell::new(Vertex::new(b'B', 200));
            let c = GhostCell::new(Vertex::new(b'C', 300));

            {
                let Some([va, vb, vc]) = GhostCell::borrow_mut_disjoint([&a, &b, &c], &mut token) else {
                    panic!("distinct graph vertices must borrow disjointly");
                };
                va.edges = [Some(&b), None];
                vb.parent = Some(&a);
                vb.edges = [Some(&c), Some(&a)];
                vc.parent = Some(&b);
                vc.edges = [Some(&a), Some(&c)]; // cycle back to A + self-loop C -> C
            }

            // Traverse the cycle A -> B -> C -> A using simultaneous shared borrows.
            let mut cur = &a;
            let mut visited = [0u8; 4];
            for slot in &mut visited {
                let v = cur.borrow(&token);
                *slot = v.label;
                cur = v.edges[0].expect("cycle edge must exist");
            }
            assert_eq!(visited, *b"ABCA");

            // Self-loop detection: attempting disjoint mutable borrow on `(c, c.edges[1])` MUST return `None`.
            let self_neighbor = c.borrow(&token).edges[1].expect("self-loop must exist");
            assert!(GhostCell::borrow_mut_disjoint([&c, self_neighbor], &mut token).is_none());

            // Relax weights across a non-self edge (B -> C) simultaneously: transfer 50 from C to B.
            let neighbor = b.borrow(&token).edges[0].expect("B -> C edge must exist");
            let Some([vb, vc]) = GhostCell::borrow_mut_disjoint([&b, neighbor], &mut token) else {
                panic!("distinct edge endpoints B and C must borrow disjointly");
            };
            vc.weight -= 50;
            vb.weight += 50;

            // Walk parent chain C -> B -> A and verify updated weights.
            let c_ref = c.borrow(&token);
            let b_ref = c_ref.parent.expect("C parent").borrow(&token);
            let a_ref = b_ref.parent.expect("B parent").borrow(&token);
            assert_eq!((a_ref.weight, b_ref.weight, c_ref.weight), (100, 250, 250));
            assert!(a_ref.parent.is_none());
        });
    }

    /// Property test (`blaze-sim`): random cyclic swaps & disjoint mutations over an 8-node
    /// `GhostCell` ring match a plain sequential `[i32; 8]` reference model across 256 seeds.
    #[test]
    fn ghost_disjoint_ring_matches_reference_model() {
        blaze_sim::check(Config::cases(256), |tape| {
            let mut model = [0i32; 8];
            for (i, slot) in model.iter_mut().enumerate() {
                *slot = i as i32 * 17 - 40;
            }

            let ops = tape.int_in(1..=32, "ops") as usize;
            let mut plan = [(0usize, 0usize, 0i32); 32];
            for step in plan.iter_mut().take(ops) {
                let i = tape.below(8, "node_a") as usize;
                let j = tape.below(8, "node_b") as usize;
                let delta = tape.int_in(-100..=100, "delta") as i32;
                *step = (i, j, delta);
            }

            GhostToken::new(|mut token| {
                let mut backing = model;
                let cells: &[GhostCell<'_, i32>] = GhostCell::from_slice_mut(&mut backing);

                for &(i, j, delta) in plan.iter().take(ops) {
                    if i == j {
                        assert!(GhostCell::borrow_mut_disjoint([&cells[i], &cells[j]], &mut token).is_none());
                        *cells[i].borrow_mut(&mut token) = cells[i].borrow(&token).wrapping_add(delta);
                        model[i] = model[i].wrapping_add(delta);
                    } else {
                        let Some([a, b]) = GhostCell::borrow_mut_disjoint([&cells[i], &cells[j]], &mut token) else {
                            panic!("distinct indices {i} and {j} must borrow disjointly");
                        };
                        core::mem::swap(a, b);
                        *a = a.wrapping_add(delta);
                        *b = b.wrapping_sub(delta);

                        model.swap(i, j);
                        model[i] = model[i].wrapping_add(delta);
                        model[j] = model[j].wrapping_sub(delta);
                    }
                }

                for k in 0..8 {
                    assert_eq!(*cells[k].borrow(&token), model[k]);
                }
            });
        });
    }
}
