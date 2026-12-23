#![expect(unsafe_code, reason = "Scratch forwards allocations and deallocations to System")]

use std::{
    alloc::{Allocator, Global},
    cell::Cell,
    panic::{AssertUnwindSafe, catch_unwind},
};

use blaze_sim::{Config, Tape};

#[cfg(target_pointer_width = "64")]
use super::targets;
use super::{Csr, CsrError};
#[cfg(panic = "unwind")]
use super::group_into;

/// [`Csr::build_in`] with its columns and cursors on the test's heap (the counted global one).
fn build<T, I>(rows: usize, pairs: I) -> Csr<T, Global>
where
    I: IntoIterator<Item = (u32, T)>,
    I::IntoIter: Clone,
{
    match Csr::build_in(rows, pairs, Global, Global) {
        Ok(csr) => csr,
        Err(error) => panic!("valid row pairs: {error:?}"),
    }
}

/// [`Csr::graph_in`] on the test's heap.
fn graph<I>(nodes: usize, edges: I) -> Csr<u32, Global>
where
    I: IntoIterator<Item = (u32, u32)>,
    I::IntoIter: Clone,
{
    match Csr::graph_in(nodes, edges, Global, Global) {
        Ok(csr) => csr,
        Err(error) => panic!("valid graph edges: {error:?}"),
    }
}

/// The spec: `blaze-link`'s `Csr::build` (`native.rs`) as it was before it moved here, the
/// plainest of the copies (count, prefix sum, place with the starts as cursors, shift back).
fn reference(rows: usize, pairs: &[(u32, u32)]) -> (Vec<u32>, Vec<u32>) {
    let mut at = vec![0u32; rows + 1];
    for (row, _) in pairs {
        let Ok(row) = usize::try_from(*row) else {
            panic!("test row exceeds usize");
        };
        at[row + 1] += 1;
    }
    for row in 0..rows {
        at[row + 1] += at[row];
    }
    let mut items = vec![0; pairs.len()];
    for (row, item) in pairs {
        let Ok(row) = usize::try_from(*row) else {
            panic!("test row exceeds usize");
        };
        let slot = &mut at[row];
        let Ok(index) = usize::try_from(*slot) else {
            panic!("test slot exceeds usize");
        };
        items[index] = *item;
        *slot += 1;
    }
    for row in (1..=rows).rev() {
        at[row] = at[row - 1];
    }
    at[0] = 0;
    (at, items)
}

/// Rows and pairs with every row below them, some rows empty and some with many pairs.
fn rows_and_pairs(tape: &Tape) -> (usize, Vec<(u32, u32)>) {
    let rows: usize = tape.int_in(1..=79, "rows");
    let Ok(last) = u32::try_from(rows - 1) else {
        panic!("expected at most 79 rows");
    };
    let pairs = tape.vec(0..=399, "pairs", |tape| {
        (tape.int_in(0..=last, "row"), tape.int::<u32>("item"))
    });
    (rows, pairs)
}

#[test]
fn build_is_the_reference_counting_sort() {
    blaze_sim::check(Config::DEFAULT, |tape| {
        let (rows, pairs) = rows_and_pairs(tape);
        let csr = build(rows, pairs.iter().copied());
        let (starts, items) = reference(rows, &pairs);
        assert_eq!(csr.starts(), &starts[..]);
        assert_eq!(csr.items(), &items[..]);
        assert_eq!(csr.rows(), rows);
        for row in 0..rows {
            let want: Vec<u32> =
                pairs.iter().filter(|it| usize::try_from(it.0) == Ok(row)).map(|it| it.1).collect();
            assert_eq!(csr.row(row), &want[..]);
            assert_eq!(csr.get(row), Some(&want[..]));
        }
        assert_eq!(csr.get(rows), None);
    });
}

#[test]
fn a_rebuild_is_a_build() {
    blaze_sim::check(Config::DEFAULT, |tape| {
        let (rows, pairs) = rows_and_pairs(tape);
        let (rows2, pairs2) = rows_and_pairs(tape);
        let mut csr = build(rows, pairs.iter().copied());
        let mut cursors = Vec::new();
        csr.rebuild(rows2, pairs2.iter().copied(), &mut cursors);
        assert_eq!(csr, build(rows2, pairs2.iter().copied()));
    });
}

#[test]
fn a_graph_is_its_edges_sorted() {
    blaze_sim::check(Config::DEFAULT, |tape| {
        let (nodes, pairs) = rows_and_pairs(tape);
        let Ok(bound) = u32::try_from(nodes) else {
            panic!("expected at most 79 nodes");
        };
        let edges: Vec<(u32, u32)> = pairs.iter().map(|&(s, t)| (s, t % bound)).collect();
        let graph = graph(nodes, edges.iter().copied());
        let mut sorted = edges.clone();
        sorted.sort_unstable();
        let (starts, _) = reference(nodes, &sorted);
        assert_eq!(graph.starts(), &starts[..]);
        assert!(graph.items().iter().eq(sorted.iter().map(|it| &it.1)));

        let mut set = graph;
        set.dedup_rows();
        sorted.dedup();
        let (starts, _) = reference(nodes, &sorted);
        assert_eq!(set.starts(), &starts[..]);
        assert!(set.items().iter().eq(sorted.iter().map(|it| &it.1)));
    });
}

#[test]
fn no_rows_and_no_pairs() {
    let none: Csr<u8, Global> = Csr::new_in(Global);
    assert_eq!((none.rows(), none.len(), none.starts()), (0, 0, &[][..]));
    assert_eq!(none.get(0), None);
    let empty = build::<u8, _>(0, std::iter::empty());
    assert_eq!((empty.rows(), empty.starts()), (0, &[0][..]));
    assert_eq!(none, empty);
    let blank = build::<u8, _>(3, std::iter::empty());
    assert_ne!(none, blank);
    assert_eq!(blank.starts(), &[0, 0, 0, 0]);
    assert!(blank.row(2).is_empty());
    let (starts, items) = blank.into_parts();
    let restored = match Csr::from_parts(starts, items) {
        Ok(csr) => csr,
        Err(error) => panic!("valid empty rows: {error:?}"),
    };
    assert_eq!(restored.rows(), 3);
    assert_eq!(restored.range(2), Some(0..0));
    assert_eq!(restored.range(3), None);
    assert_eq!(restored.range(usize::MAX), None);
}

#[test]
fn items_that_are_not_copy_are_placed_once() {
    let words = ["b", "a", "c", "d"];
    let csr = build(2, (0u32..).zip(words).map(|(at, it)| (at % 2, it.to_string())));
    assert_eq!(csr.row(0), ["b", "c"]);
    assert_eq!(csr.row(1), ["a", "d"]);
}

#[test]
fn rejects_invalid_rows_and_edge_endpoints() {
    assert!(matches!(
        Csr::build_in(2, [(0, ()), (2, ())], Global, Global),
        Err(CsrError::InvalidRow { row: 2, rows: 2 })
    ));
    for edge in [(0, 2), (2, 0)] {
        assert!(matches!(
            Csr::graph_in(2, [edge], Global, Global),
            Err(CsrError::InvalidRow { row: 2, rows: 2 })
        ));
    }
}

#[test]
fn parts_that_are_not_a_csr_are_refused() {
    for starts in [vec![0, 2, 1], vec![1, 1], vec![0, 0]] {
        assert!(matches!(Csr::from_parts(starts, vec![1u8]), Err(CsrError::InvalidParts)));
    }
}

/// Pairs whose second walk moves one pair to another row: each would leave a place
/// unwritten, so reject the incomplete result.
#[test]
fn a_second_walk_with_other_rows_is_refused() {
    for (first, second) in [(0u32, 1u32), (1, 0), (2, 0)] {
        let walks = Cell::new(0usize);
        let pairs = (0..6u32).map(|at| {
            if at == 0 {
                walks.set(walks.get() + 1);
            }
            let row = if at == 3 { if walks.get() == 1 { first } else { second } } else { at % 3 };
            (row, at)
        });
        let result = Csr::build_in(3, pairs, Global, Global);
        assert!(matches!(result, Err(CsrError::ChangedRows)), "{first} then {second}");
    }
    let walks = Cell::new(0usize);
    let shorter = (0..6u32)
        .inspect(|&at| {
            if at == 0 {
                walks.set(walks.get() + 1);
            }
        })
        .take_while(|&at| walks.get() == 1 || at < 5)
        .map(|at| (at % 2, at));
    assert!(matches!(
        Csr::build_in(2, shorter, Global, Global),
        Err(CsrError::ChangedRows)
    ));
}

#[test]
fn unwind_drops_only_placed_items_and_resets_the_columns() {
    struct Item<'a>(&'a Cell<usize>);

    impl Drop for Item<'_> {
        fn drop(&mut self) {
            self.0.set(self.0.get() + 1);
        }
    }

    let drops = Cell::new(0usize);
    let calls = Cell::new(0usize);
    let mut csr = Csr::new_in(Global);
    let mut cursors = Vec::new();
    let pairs = [2u32, 0, 0, 2].into_iter().map(|row| {
        calls.set(calls.get() + 1);
        assert_ne!(calls.get(), 7, "panic after two noncontiguous writes");
        (row, Item(&drops))
    });
    let caught = catch_unwind(AssertUnwindSafe(|| csr.rebuild(3, pairs, &mut cursors)));
    assert!(caught.is_err());
    assert_eq!(drops.get(), 6);
    assert_eq!((csr.rows(), csr.len()), (0, 0));
    drop(csr);
    assert_eq!(drops.get(), 6);
}

#[cfg(panic = "unwind")]
#[test]
fn failed_placement_drops_every_prefix_when_a_destructor_panics() {
    struct Item<'a>(&'a Cell<usize>, bool);

    impl Drop for Item<'_> {
        fn drop(&mut self) {
            self.0.set(self.0.get() + 1);
            assert!(!self.1, "first placed item failed to drop");
        }
    }

    let calls = Cell::new(0usize);
    let drops = Cell::new(0usize);
    // Count two items per row, then leave a hole before the second row.
    let pairs = [0u32, 1, 1, 0].into_iter().filter_map(|row| {
        let call = calls.get() + 1;
        calls.set(call);
        if call == 8 { None } else { Some((row, Item(&drops, call == 5))) }
    });
    let mut starts = Vec::new();
    let mut items = Vec::new();
    let caught = catch_unwind(AssertUnwindSafe(|| {
        group_into(2, pairs, &mut starts, &mut items, &mut Vec::new())
    }));
    assert!(caught.is_err());
    assert!(starts.is_empty() && items.is_empty());
    assert_eq!(drops.get(), 7);
}

#[test]
fn failed_count_preserves_the_previous_rows() {
    let mut csr = build(2, [(1, 5u32)]);
    let caught = catch_unwind(AssertUnwindSafe(|| {
        csr.rebuild(1, [(0, 7), (1, 9)], &mut Vec::new());
    }));
    assert!(caught.is_err());
    assert_eq!(csr.row(1), [5]);
}

#[test]
fn rejects_overflowing_boundary_count_before_allocating() {
    assert!(matches!(
        Csr::<(), Global>::build_in(usize::MAX, std::iter::empty(), Global, Global),
        Err(CsrError::RowCountOverflow)
    ));
    assert!(matches!(
        Csr::<(), Global>::build_in(usize::MAX - 1, std::iter::empty(), Global, Global),
        Err(CsrError::Reserve(_))
    ));
}

#[cfg(target_pointer_width = "64")]
#[test]
fn a_full_u32_graph_still_visits_targets() {
    assert_eq!(targets(1usize << 32).next(), Some(0));
}

#[test]
fn dedup_keeps_unread_items_in_their_rows_on_panic() {
    #[derive(Clone, Copy)]
    struct Item(u32);

    impl PartialEq for Item {
        fn eq(&self, other: &Self) -> bool {
            assert_ne!(self.0, 3, "comparison failed");
            self.0 == other.0
        }
    }

    let mut csr = build(4, [(0, Item(1)), (0, Item(1)), (1, Item(2)), (1, Item(3)), (3, Item(4))]);
    let caught = catch_unwind(AssertUnwindSafe(|| csr.dedup_rows()));
    assert!(caught.is_err());
    assert_eq!(csr.starts(), &[0, 1, 3, 3, 4]);
    assert!(csr.items().iter().map(|item| item.0).eq([1, 2, 3, 4]));
}

#[test]
fn dedup_keeps_each_rows_first_of_a_run() {
    let mut csr = build(3, [(0, 1u32), (0, 1), (0, 2), (2, 2), (2, 2), (0, 1)]);
    csr.dedup_rows();
    assert_eq!(csr.row(0), [1, 2, 1]);
    assert!(csr.row(1).is_empty());
    assert_eq!(csr.row(2), [2]);
    assert_eq!(csr.len(), 4);
}

/// Once its columns and cursors have the room, a rebuild (and a graph's) allocates nothing.
#[test]
fn a_warm_rebuild_allocates_nothing() {
    let pairs: Vec<(u32, u32)> =
        (0..10_000u32).map(|at| (at.wrapping_mul(2_654_435_761) % 500, at)).collect();
    let (mut csr, mut cursors) = (Csr::new_in(Global), Vec::new());
    csr.rebuild(500, pairs.iter().copied(), &mut cursors);
    let (mut graph, mut by_target) = (Csr::new_in(Global), Csr::new_in(Global));
    if let Err(error) = graph.rebuild_graph(
        500,
        pairs.iter().map(|&(s, t)| (s, t % 500)),
        &mut by_target,
        &mut cursors,
    ) {
        panic!("graph rebuild failed: {error:?}");
    }
    blaze_alloc_count::assert_at_most(0, "a warm CSR rebuild", || {
        for round in 0..20u32 {
            csr.rebuild(
                500,
                pairs.iter().map(|&(row, it)| ((row + round) % 500, it)),
                &mut cursors,
            );
            if let Err(error) = graph.rebuild_graph(
                500,
                pairs.iter().map(|&(s, t)| (s, (t + round) % 500)),
                &mut by_target,
                &mut cursors,
            ) {
                panic!("graph rebuild failed: {error:?}");
            }
        }
    });
    assert_eq!(csr.len(), pairs.len());
    assert_eq!(graph.len(), pairs.len());
}

/// `System`, past the counted global allocator, with a count of what it is asked for.
#[derive(Clone, Copy)]
struct Scratch<'a>(&'a Cell<usize>);

// SAFETY: every call is `System`'s, which upholds `Allocator`'s contract; the count is a side
// table that no block depends on.
unsafe impl Allocator for Scratch<'_> {
    fn allocate(
        &self,
        layout: std::alloc::Layout,
    ) -> Result<std::ptr::NonNull<[u8]>, std::alloc::AllocError> {
        self.0.set(self.0.get() + 1);
        std::alloc::System.allocate(layout)
    }

    /// # Safety
    ///
    /// `ptr` must be a live allocation from this allocator, and `layout` must fit that block.
    unsafe fn deallocate(&self, ptr: std::ptr::NonNull<u8>, layout: std::alloc::Layout) {
        // SAFETY: Scratch forwards all allocations unchanged to System, so
        // the caller's live block and fitting layout meet System's contract.
        unsafe { std::alloc::System.deallocate(ptr, layout) }
    }
}

/// `build_in` with the cursors (one block) in the scratch puts only the two columns on the
/// heap, and builds what it builds with both on the heap.
#[test]
fn build_in_puts_the_cursors_in_the_scratch() {
    let pairs: Vec<(u32, u32)> =
        (0..2_000u32).map(|at| (at.wrapping_mul(2_654_435_761) % 300, at)).collect();
    let asked = Cell::new(0);
    let csr = blaze_alloc_count::assert_at_most(2, "a CSR built with scratch cursors", || {
        match Csr::build_in(300, pairs.iter().copied(), Global, Scratch(&asked)) {
            Ok(csr) => csr,
            Err(error) => panic!("valid row pairs: {error:?}"),
        }
    });
    assert_eq!(asked.get(), 1);
    assert_eq!(csr, build(300, pairs.iter().copied()));
}

/// A CSR and a graph with their columns, scratch and cursors all in an allocator of their own
/// are the global ones, and ask the heap for nothing.
#[test]
fn a_csr_in_an_allocator_is_the_global_one() {
    let pairs: Vec<(u32, u32)> =
        (0..2_000u32).map(|at| (at.wrapping_mul(2_654_435_761) % 300, at)).collect();
    let asked = Cell::new(0);
    let (csr, graph) = blaze_alloc_count::assert_at_most(0, "a CSR in its own allocator", || {
        let mut cursors = Vec::new_in(Scratch(&asked));
        let mut csr = Csr::new_in(Scratch(&asked));
        csr.rebuild(300, pairs.iter().copied(), &mut cursors);
        let (mut graph, mut by_target) =
            (Csr::new_in(Scratch(&asked)), Csr::new_in(Scratch(&asked)));
        if let Err(error) = graph.rebuild_graph(
            300,
            pairs.iter().map(|&(s, t)| (s, t % 300)),
            &mut by_target,
            &mut cursors,
        ) {
            panic!("graph rebuild failed: {error:?}");
        }
        graph.dedup_rows();
        (csr, graph)
    });
    assert!(asked.get() >= 5, "the columns, by-target columns and cursors were not in the scratch");
    assert_eq!(csr, build(300, pairs.iter().copied()));
    let mut global = self::graph(300, pairs.iter().map(|&(s, t)| (s, t % 300)));
    global.dedup_rows();
    assert_eq!(graph, global);
    let (starts, items) = csr.into_parts();
    let restored = match Csr::from_parts(starts, items) {
        Ok(csr) => csr,
        Err(error) => panic!("parts from a valid CSR: {error:?}"),
    };
    assert_eq!(restored, build(300, pairs.iter().copied()));
}
