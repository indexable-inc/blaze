//! The root heap ([`crate::root`]): its classes, every alignment the tree asks for through a
//! give and take and resize, a vector grown to 1 MiB in place and given back to nothing live,
//! eight threads on one shared handle, a leak caught at the root's drop, a full reservation
//! refused by name, and the same offsets for the same calls on two roots.
//!
//! Expected (`cargo test -p blaze-mem --lib -- root_tests`): 9 passed (8 in a release build,
//! which has no leak check).

use core::{
    alloc::{Allocator, Layout},
    fmt::Write,
};
use std::thread;

use blaze_alloc_count::measure;
use blaze_own::{Alloc, Box, DropWith, LinearGuard, SharedSegs, cap::Vec};

use crate::{
    MemError, Root, RootOpts, Tag, page_size,
    root::{CLASSES, GRAIN, LARGEST, MAX_ALIGN, class_align, class_of, class_size},
};

/// Pair each test vector with its owning root for teardown, including on unwind.
fn guarded_vec<'a, T>(alloc: Alloc<'a>, capacity: usize) -> LinearGuard<Vec<T>, impl FnOnce(Vec<T>) + 'a> {
    let values = with alloc = alloc { Vec::<T>::with_capacity(capacity) };
    LinearGuard::new(values, move |values| values.drop_with(alloc))
}

/// The test's root, made at its top.
fn root() -> Root {
    Root::new(RootOpts::TEST).unwrap_or_else(|e| panic!("the test's root: {e}"))
}

/// Writes `len` bytes of a pattern seeded by `seed` at `at`.
fn fill(at: core::ptr::NonNull<u8>, len: usize, seed: u8) {
    for i in 0..len {
        // SAFETY: each test owns this live layout-sized prefix exclusively. Raw writes
        // initialize fresh allocation bytes without forming references to uninitialized u8s.
        unsafe { at.as_ptr().add(i).write(seed.wrapping_add(i.to_le_bytes()[0])) };
    }
}

/// Whether the first `len` bytes at `at` hold `fill`'s pattern for `seed`.
fn holds(at: core::ptr::NonNull<u8>, len: usize, seed: u8) -> bool {
    // SAFETY: the caller's block has at least `len` bytes, live, initialized by `fill`.
    let bytes = unsafe { core::slice::from_raw_parts(at.as_ptr(), len) };
    bytes.iter().enumerate().all(|(i, &byte)| byte == seed.wrapping_add(i.to_le_bytes()[0]))
}

/// Each class is the smallest that holds its own size; sizes rise; an alignment divides its
/// size; the small classes step by the grain and the rest by under a fifth of themselves.
#[test]
fn every_class_is_the_smallest_holding_its_size() {
    let mut last = 0;
    for class in 0..CLASSES {
        let size = class_size(class);
        assert!(size > last, "class {class}: {size} after {last}");
        assert_eq!(class_of(size), Some(class), "class {class} of {size} bytes");
        assert_eq!(class_of(last + 1), Some(class), "one past class {} is class {class}", class.wrapping_sub(1));
        assert!(size % class_align(class) == 0 && class_align(class) >= GRAIN && class_align(class) <= MAX_ALIGN);
        if size > 128 {
            assert!((size - last) * 5 <= size, "class {class} of {size} wastes at most a fifth past {last}");
        } else {
            assert_eq!(size - last, GRAIN);
        }
        last = size;
    }
    assert_eq!(last, LARGEST);
    assert_eq!(class_of(LARGEST + 1), None);
    assert_eq!(class_of(0), Some(0));
}

/// A take, a growth, a shrink and a give, for each alignment the tree uses (16, 64, a page) and
/// sizes across the classes: every block aligned as asked, its bytes kept through each resize,
/// and nothing live at the end.
#[test]
fn alloc_grow_shrink_dealloc_keep_bytes_at_every_alignment() {
    let root = root();
    let alloc = root.alloc();
    for align in [16, 64, page_size()] {
        for (n, size) in [1usize, 16, 17, 100, 129, 4096, 70_000, 300_000].into_iter().enumerate() {
            let seed = u8::try_from(n).expect("small index");
            let small = Layout::from_size_align(size, align).expect("a layout");
            let big = Layout::from_size_align(size * 3, align).expect("a layout");
            let block = alloc.allocate(small).expect("a block");
            let at = block.cast::<u8>();
            assert_eq!(at.as_ptr().addr() % align, 0, "{size} bytes aligned to {align}");
            assert_eq!(block.len(), size);
            fill(at, size, seed);
            // A second block after it, so the growth below cannot always stay in place.
            let other = alloc.allocate(Layout::from_size_align(48, 16).expect("a layout")).expect("a block");
            // SAFETY: `at` is live, made with `small`; `big` is larger, same alignment.
            let grown = unsafe { alloc.grow(at, small, big) }.expect("grown").cast::<u8>();
            assert_eq!(grown.as_ptr().addr() % align, 0, "grown {size} aligned to {align}");
            assert!(holds(grown, size, seed), "{size} bytes aligned to {align} kept through growth");
            fill(grown, size * 3, seed);
            // SAFETY: `grown` is live, made with `big`; `small` is smaller, same alignment.
            let shrunk = unsafe { alloc.shrink(grown, big, small) }.expect("shrunk").cast::<u8>();
            assert_eq!(shrunk.as_ptr().addr() % align, 0);
            assert!(holds(shrunk, size, seed), "{size} bytes aligned to {align} kept through shrinking");
            // SAFETY: each is live, made with the layout named.
            unsafe {
                alloc.deallocate(shrunk, small);
            }
            // SAFETY: `other` remains live with its original 48-byte, 16-aligned layout.
            unsafe { alloc.deallocate(other.cast(), Layout::from_size_align(48, 16).expect("a layout")) };
        }
    }
    let used = root.used();
    assert_eq!((used.live_blocks, used.live_bytes), (0, 0), "{used:?}");
}

/// A block given back that is not the last carved is the next of its class taken (its list);
/// the last carved one is uncarved, so the end moves back.
#[test]
fn a_given_block_is_reused_and_the_last_is_uncarved() {
    let root = root();
    let alloc = root.alloc();
    let layout = Layout::from_size_align(64, 16).expect("a layout");
    let first = alloc.allocate(layout).expect("a block").cast::<u8>();
    let second = alloc.allocate(layout).expect("a block").cast::<u8>();
    assert_eq!((root.offset_of(first), root.offset_of(second)), (Some(0), Some(64)));
    // SAFETY: live, made with `layout`.
    unsafe { alloc.deallocate(first, layout) };
    let again = alloc.allocate(layout).expect("a block").cast::<u8>();
    assert_eq!(again, first, "the free block of its class is taken again");
    // SAFETY: both live, made with `layout`; `second` ends the carved part.
    unsafe { alloc.deallocate(second, layout) };
    assert_eq!(root.used().carved, 64, "the last block is uncarved");
    // SAFETY: live, made with `layout`; now the last.
    unsafe { alloc.deallocate(again, layout) };
    assert_eq!(root.used().carved, 0);
}

/// A vector grown to 1 MiB alone in the root grows in place (one take in all, nothing copied
/// to a second block) and leaves nothing live when dropped; the same again, on pages already
/// committed, asks the global allocator for nothing.
#[test]
fn a_vec_grown_to_a_mebibyte_and_dropped_leaves_nothing_live() {
    let root = root();
    let push_mib = || {
        let mut bytes = guarded_vec::<u8>(root.alloc(), 0);
        for i in 0..(1usize << 20) {
            with alloc = root.alloc() { bytes.push(i.to_le_bytes()[0]) };
        }
        assert!(bytes.as_slice().iter().enumerate().all(|(i, &b)| b == i.to_le_bytes()[0]), "every byte kept through each growth");
        let used = root.used();
        assert_eq!(used.live_blocks, 1);
        assert!(used.live_bytes >= 1 << 20, "{used:?}");
        assert!(used.carved < 2 << 20, "grown in place, not left behind: {used:?}");
    };
    let before = root.used().allocations;
    push_mib();
    let used = root.used();
    // At most 2 takes: 1 initial small block (growing in place up to 16 KiB) + 1 promotion into
    // the large-extent upper half at 32 KiB (then growing in place all the way to 1 MiB).
    assert!(used.allocations - before <= 2, "grows in place within each zone: {used:?}");
    assert_eq!((used.live_blocks, used.live_bytes, used.carved), (0, 0, 0), "{used:?}");
    let ((), global) = measure(push_mib);
    assert_eq!(global.allocations, 0, "a warm root asks the global allocator for nothing");
    assert_eq!(root.used().live_blocks, 0);
    // Starting in the large zone grows all the way to 1 MiB in a single allocation.
    let before_large = root.used().allocations;
    {
        let mut big = guarded_vec::<u8>(root.alloc(), 32 << 10);
        for i in 0..(1usize << 20) {
            with alloc = root.alloc() { big.push(i.to_le_bytes()[0]) };
        }
        assert!(big.as_slice().iter().enumerate().all(|(i, &b)| b == i.to_le_bytes()[0]));
    }
    let after_large = root.used();
    assert_eq!(after_large.allocations - before_large, 1, "large Vec grows purely in place: {after_large:?}");
    assert_eq!((after_large.live_blocks, after_large.live_bytes, after_large.carved), (0, 0, 0), "{after_large:?}");
    root.verify_large_invariants();
}

/// Eight threads on one `SharedAlloc`: each grows a vector of 10,000 values and churns boxes of
/// sizes across the classes, then appends its values to one shared append-only vector. Every
/// value is where it was put, the shared vector holds all 80,000 once, and nothing is live after.
#[test]
#[expect(
    clippy::disallowed_methods,
    reason = "eight plain threads on one root are the test (blaze_graph's pool sits above this crate); the appender wait is bounded by its count"
)]
fn eight_threads_share_one_root() {
    const THREADS: u64 = 8;
    const EACH: u64 = 10_000;
    let root = root();
    let shared = root.shared();
    let all: SharedSegs<u64, _> = SharedSegs::new_in(shared);
    thread::scope(|s| {
        for t in 0..THREADS {
            let all = &all;
            s.spawn(move || {
                let mut mine = guarded_vec::<u64>(Alloc::from(shared), 0);
                for i in 0..EACH {
                    with alloc = Alloc::from(shared) { mine.push(t * EACH + i) };
                    if i % 7 == 0 {
                        let sized = (usize::try_from(i).expect("bounded index") % 5 + 1) * 40;
                        let mut churn = guarded_vec::<u8>(Alloc::from(shared), sized);
                        with alloc = Alloc::from(shared) { churn.resize(sized, u8::try_from(t).expect("small index")) };
                        let boxed = Box::new_in([t; 4], shared);
                        assert!(churn.as_slice().iter().all(|&b| b == u8::try_from(t).expect("small index")) && *boxed == [t; 4]);
                    }
                }
                assert!(mine.as_slice().iter().enumerate().all(|(i, &v)| v == t * EACH + u64::try_from(i).expect("fits u64")), "thread {t}'s values");
                // One appender at a time: bounded, the others each hold it for 10,000 pushes.
                let mut tries = 0u32;
                loop {
                    if let Some(mut appender) = all.appender() {
                        for &v in mine.as_slice() {
                            appender.push(v);
                        }
                        break;
                    }
                    tries += 1;
                    assert!(tries < 50_000_000, "thread {t} never got the appender");
                    thread::yield_now();
                }
            });
        }
    });
    assert_eq!(u64::try_from(all.len()).expect("fits u64"), THREADS * EACH);
    let mut seen = guarded_vec::<bool>(root.alloc(), 0);
    with alloc = root.alloc() { seen.resize(usize::try_from(THREADS * EACH).expect("small workload"), false) };
    for i in 0..all.len() {
        let v = usize::try_from(*all.get(i).expect("published")).expect("published index");
        assert!(!seen[v], "value {v} appended once");
        seen[v] = true;
    }
    drop(seen);
    drop(all);
    let used = root.used();
    assert_eq!((used.live_blocks, used.live_bytes), (0, 0), "{used:?}");
}

/// A root dropped with a block still live is a test's failure, naming the count.
#[test]
#[cfg(debug_assertions)]
#[should_panic(expected = "dropped with 1 blocks (")]
fn a_root_dropped_with_a_live_block_names_it() {
    let root = root();
    let _live = root.alloc().allocate(Layout::new::<[u64; 3]>()).expect("a live block");
    drop(root);
}

/// A take past the reservation is refused to its caller (never an abort), and the root names
/// the reservation and what was wanted; it goes on giving what fits.
#[test]
fn a_full_reservation_is_a_typed_refusal_naming_it() {
    let root = Root::new(RootOpts { reserve: 1 << 20, tag: Tag::Other, live_at_drop: crate::LiveAtDrop::Refused }).unwrap_or_else(|e| panic!("{e}"));
    assert!(root.refused_why().is_none());
    assert!(blaze_own::alloc_ref::Describe::refusal(&root).is_none(), "no refusal, no Full");
    let alloc = root.alloc();
    let too_big = Layout::from_size_align(2 << 20, 16).expect("a layout");
    assert!(alloc.allocate(too_big).is_err());
    match root.refused_why() {
        Some(MemError::Exhausted { tag: Tag::Other, reserved, wanted }) => {
            assert_eq!((reserved, wanted), (1 << 20, 2 << 20));
        }
        other => panic!("refused as {other:?}"),
    }
    // The one account every allocator gives (`Describe`), read through the handle too: who it
    // is (its tag's name, made in this file), its bound, what it wanted.
    for full in [blaze_own::alloc_ref::Describe::refusal(&root), blaze_own::alloc_ref::Describe::refusal(&alloc)] {
        let full = full.expect("a full root says so");
        assert_eq!((full.bound, full.wanted, full.who.parent), (1 << 20, 2 << 20, None));
        assert_eq!(full.who.name, Tag::Other.name());
        assert!(full.who.at.file().ends_with("root_tests.rs"), "made here: {}", full.who.at);
    }
    let refusal = root.refused_why().expect("refused");
    let mut said = blaze_own::String::new_in(alloc);
    write!(said, "{refusal}").expect("written");
    assert!(said.as_str().contains("1048576 reserved bytes"), "{}", said.as_str());
    // Through a collection: its typed error, nothing aborted.
    let mut bytes = guarded_vec::<u8>(alloc, 0);
    let refused = with alloc = alloc { bytes.try_reserve(4 << 20) };
    assert!(refused.is_err());
    // An alignment past a root's is refused by name too.
    assert!(alloc.allocate(Layout::from_size_align(16, MAX_ALIGN * 2).expect("a layout")).is_err());
    assert!(matches!(root.refused_why(), Some(MemError::TooLarge { wanted, .. }) if wanted == MAX_ALIGN * 2));
    // A size past its classes is no exhaustion: no `Full` (the control of the loop above).
    assert!(blaze_own::alloc_ref::Describe::refusal(&root).is_none());
    // What fits is still given.
    with alloc = alloc { bytes.push(1) };
    assert_eq!(bytes.as_slice(), [1]);
}

/// The same calls on two roots give the same offsets within each (rule 25: nothing keyed by
/// address order can differ between two runs), on one thread.
#[test]
fn the_same_calls_give_the_same_offsets() {
    fn run(root: &Root) -> LinearGuard<Vec<usize>, impl FnOnce(Vec<usize>) + '_> {
        let alloc = root.alloc();
        let mut offsets = guarded_vec::<usize>(alloc, 64);
        let mut live = guarded_vec::<(core::ptr::NonNull<u8>, Layout)>(alloc, 64);
        let mut state = 0x9E37_79B9_7F4A_7C15u64;
        for _ in 0..48 {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            if state % 3 == 0 && !live.is_empty() {
                let idx = crate::tests::low_word(state) / 3 % live.len();
                let (at, layout) = live.remove_swap(idx);
                // SAFETY: live, made with `layout`.
                unsafe { alloc.deallocate(at, layout) };
                continue;
            }
            let size = crate::tests::low_word(state >> 8) % 5000 + 1;
            let align = [16, 64, 4096][crate::tests::low_word(state >> 40) % 3];
            let layout = Layout::from_size_align(size, align).expect("a layout");
            let at = alloc.allocate(layout).expect("a block").cast::<u8>();
            with alloc = alloc { offsets.push(root.offset_of(at).expect("in the root")) };
            with alloc = alloc { live.push((at, layout)) };
        }
        for (at, layout) in live.as_slice().iter().copied() {
            // SAFETY: live, made with `layout`.
            unsafe { alloc.deallocate(at, layout) };
        }
        drop(live);
        offsets
    }
    let (one, two) = (root(), root());
    let (first, second) = (run(&one), run(&two));
    assert_eq!(first.as_slice(), second.as_slice());
    assert!(!first.is_empty(), "the sequence took blocks");
}

/// The one named form for an entry point that demands `'static` handles: the root moved into
/// its own pages for good, its handles `'static`, its counts still kept.
#[test]
fn a_leaked_root_gives_static_handles() {
    let root = Root::new(RootOpts { reserve: 1 << 20, tag: Tag::Other, live_at_drop: crate::LiveAtDrop::Refused }).unwrap_or_else(|e| panic!("{e}"));
    let leaked: &'static Root = Root::leak(root).unwrap_or_else(|e| panic!("{e}"));
    let alloc: blaze_own::Alloc<'static> = leaked.alloc();
    let mut values = guarded_vec::<u32>(alloc, 0);
    with alloc = alloc { values.extend_from_slice(&[1, 2, 3]) };
    assert_eq!(leaked.used().live_blocks, 1);
    drop(values);
    assert_eq!(leaked.used().live_blocks, 0);
    assert!(leaked.used().carved >= size_of::<Root>(), "the root's own block is carved");
}

/// Resetting a root returns every committed page to the kernel while keeping the virtual
/// reservation intact so the next phase reuses the same base address without `munmap`/`mmap`.
#[test]
fn root_reset_decommits_and_reuses_reservation() {
    let mut r = root();
    let first_offset = {
        let mut buf = guarded_vec::<u8>(r.alloc(), 0);
        with alloc = r.alloc() { buf.resize(2 << 20, 0x5A) };
        let at = r.offset_of(core::ptr::NonNull::from(&buf[0])).expect("inside root");
        assert!(r.used().committed >= (2 << 20));
        at
    };
    let returned = r.reset();
    assert!(returned >= (2 << 20), "reset returned committed bytes: {returned}");
    let after = r.used();
    assert_eq!(after.committed, 0, "all committed pages returned");
    assert_eq!(after.carved, 0);
    assert_eq!(after.live_blocks, 0);
    assert_eq!(after.allocations, 0);
    // Reusing the reset root starts at the exact same offset (same reservation).
    {
        let mut buf = guarded_vec::<u8>(r.alloc(), 0);
        with alloc = r.alloc() { buf.resize(2 << 20, 0xA5) };
        let at = r.offset_of(core::ptr::NonNull::from(&buf[0])).expect("inside root");
        assert_eq!(at, first_offset);
        assert_eq!(buf[(2 << 20) - 1], 0xA5);
    }
    r.verify_large_invariants();
}

/// Splitting, left/right/3-way coalescing, in-place grow into a trailing free neighbor, in-place
/// shrink releasing trailing pages, cross-zone Small <-> Large resize, and 64 KiB alignment.
#[test]
fn large_extents_split_coalesce_and_extend_in_place() {
    let r = root();
    let alloc = r.alloc();
    let page = page_size();
    let l1m = Layout::from_size_align(1 << 20, page).expect("1 MiB");
    let l256k = Layout::from_size_align(256 << 10, page).expect("256 KiB");
    let l512k = Layout::from_size_align(512 << 10, page).expect("512 KiB");
    let l64k = Layout::from_size_align(64 << 10, MAX_ALIGN).expect("64 KiB");

    // Pin a trailing block so freeing `big` does not simply uncarve the tail.
    let big = alloc.allocate(l1m).expect("big").cast::<u8>();
    let pin = alloc.allocate(l64k).expect("pin").cast::<u8>();
    assert_eq!(pin.as_ptr().addr() % MAX_ALIGN, 0);
    let carved_after_pin = r.large_stats().0;
    fill(big, 1 << 20, 0x11);
    fill(pin, 64 << 10, 0x22);

    // Free `big` -> sits as 1 free extent of 1 MiB.
    // SAFETY: `big` is live, made with `l1m`.
    unsafe { alloc.deallocate(big, l1m) };
    r.verify_large_invariants();
    assert_eq!(r.large_stats(), (carved_after_pin, 1 << 20, 0, 1));

    // Split the 1 MiB free extent into 256 KiB + 256 KiB + 512 KiB with zero carved growth.
    let a = alloc.allocate(l256k).expect("a").cast::<u8>();
    let b = alloc.allocate(l256k).expect("b").cast::<u8>();
    let c = alloc.allocate(l512k).expect("c").cast::<u8>();
    assert_eq!(r.large_stats().0, carved_after_pin, "split reused 1 MiB without carving");
    assert_eq!(r.large_stats().3, 0, "exact split left zero fragments");
    fill(a, 256 << 10, 0x33);
    fill(b, 256 << 10, 0x44);
    fill(c, 512 << 10, 0x55);
    r.verify_large_invariants();

    // Free `b` (middle) so `a` has a trailing free neighbor, then grow `a` from 256 KiB -> 512 KiB in place!
    // SAFETY: `b` is live, made with `l256k`.
    unsafe { alloc.deallocate(b, l256k) };
    r.verify_large_invariants();
    let allocs_before = r.used().allocations;
    // SAFETY: `a` is live, made with `l256k`; `l512k` is larger, same alignment.
    let a_grown = unsafe { alloc.grow(a, l256k, l512k) }.expect("grow in place").cast::<u8>();
    assert_eq!(a_grown, a, "grew in place into trailing free neighbor");
    assert_eq!(r.used().allocations, allocs_before, "in-place grow performs zero new allocations");
    assert!(holds(a_grown, 256 << 10, 0x33), "prefix bytes preserved on in-place grow");
    r.verify_large_invariants();

    // Shrink `a_grown` from 512 KiB -> 256 KiB in place; trailing 256 KiB returns to free tree.
    // SAFETY: `a_grown` is live, made with `l512k`; `l256k` is smaller, same alignment.
    let a_shrunk = unsafe { alloc.shrink(a_grown, l512k, l256k) }.expect("shrink in place").cast::<u8>();
    assert_eq!(a_shrunk, a_grown, "shrunk in place");
    assert!(holds(a_shrunk, 256 << 10, 0x33));
    assert_eq!(r.large_stats().1, 256 << 10, "shrunk tail returned to warm free tree");
    r.verify_large_invariants();

    // Free `a_shrunk` (left) and `c` (right) -> 3-way coalescing with the middle 256 KiB back into 1 MiB!
    // SAFETY: live blocks with matching layouts.
    unsafe {
        alloc.deallocate(a_shrunk, l256k);
        alloc.deallocate(c, l512k);
    }
    r.verify_large_invariants();
    assert_eq!(r.large_stats(), (carved_after_pin, 1 << 20, 0, 1), "3-way coalesce restored single 1 MiB extent");

    // Cross-zone Small (8 KiB) -> Large (64 KiB) -> Small (4 KiB), plus tiny 64 KiB-aligned block.
    let l8k = Layout::from_size_align(8 << 10, 64).expect("8 KiB");
    let l64k_64 = Layout::from_size_align(64 << 10, 64).expect("64 KiB");
    let l4k = Layout::from_size_align(4 << 10, 64).expect("4 KiB");
    let s = alloc.allocate(l8k).expect("small").cast::<u8>();
    fill(s, 8 << 10, 0x66);
    // SAFETY: `s` is live with `l8k`.
    let promoted = unsafe { alloc.grow(s, l8k, l64k_64) }.expect("promote").cast::<u8>();
    assert!(holds(promoted, 8 << 10, 0x66));
    fill(promoted, 64 << 10, 0x77);
    // SAFETY: `promoted` is live with `l64k_64`.
    let demoted = unsafe { alloc.shrink(promoted, l64k_64, l4k) }.expect("demote").cast::<u8>();
    assert!(holds(demoted, 4 << 10, 0x77));
    // SAFETY: `demoted` is live with `l4k`.
    unsafe { alloc.deallocate(demoted, l4k) };

    let tiny_64k_align = Layout::from_size_align(16, MAX_ALIGN).expect("16 B @ 64 KiB");
    let aligned_ptr = alloc.allocate(tiny_64k_align).expect("aligned").cast::<u8>();
    assert_eq!(aligned_ptr.as_ptr().addr() % MAX_ALIGN, 0);
    fill(aligned_ptr, 16, 0x88);
    assert!(holds(aligned_ptr, 16, 0x88));
    // SAFETY: `aligned_ptr` is live with `tiny_64k_align`.
    unsafe { alloc.deallocate(aligned_ptr, tiny_64k_align) };

    // Freeing the pin uncarves the coalesced 1 MiB + 64 KiB tail all the way back to 0!
    assert!(holds(pin, 64 << 10, 0x22));
    // SAFETY: `pin` is live with `l64k`.
    unsafe { alloc.deallocate(pin, l64k) };
    r.verify_large_invariants();
    let end = r.used();
    assert_eq!((end.live_blocks, end.live_bytes), (0, 0), "{end:?}");
    assert_eq!(r.large_stats(), (0, 0, 0, 0), "all large extents uncarved cleanly");
}

/// Alignment gaps skipped while carving small/medium blocks (`<= 16 KiB`) are decomposed into
/// naturally aligned power-of-two blocks and recycled into free lists with zero hole loss.
#[test]
fn small_gap_recycling_eliminates_alignment_holes() {
    let r = root();
    let alloc = r.alloc();
    let l16 = Layout::from_size_align(16, 16).expect("16 B");
    let l16k = Layout::from_size_align(16 << 10, 16 << 10).expect("16 KiB");

    // 16 B at offset 0, then 16 KiB at offset 16 KiB -> gap `[16, 16384)` recycled into
    // `[16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192]` free lists!
    let first = alloc.allocate(l16).expect("16 B").cast::<u8>();
    let big = alloc.allocate(l16k).expect("16 KiB").cast::<u8>();
    let carved_before = r.used().carved;
    assert_eq!(carved_before, 32 << 10);

    let mut reclaimed: [Option<(core::ptr::NonNull<u8>, Layout)>; 10] = [None; 10];
    for (slot, shift) in reclaimed.iter_mut().zip(4..=13u32) {
        let size = 1usize << shift;
        let layout = Layout::from_size_align(size, size).expect("pow2");
        let ptr = alloc.allocate(layout).expect("recycled").cast::<u8>();
        assert_eq!(ptr.as_ptr().addr() % size, 0);
        let off = r.offset_of(ptr).expect("in root");
        assert!(off >= 16 && off + size <= (16 << 10), "block of {size} B came from recycled gap: off={off}");
        *slot = Some((ptr, layout));
    }
    assert_eq!(r.used().carved, carved_before, "every gap byte was reclaimed without growing carved");

    for entry in reclaimed {
        if let Some((ptr, layout)) = entry {
            // SAFETY: live blocks from `alloc`.
            unsafe { alloc.deallocate(ptr, layout) };
        }
    }
    // SAFETY: live blocks from `alloc`.
    unsafe {
        alloc.deallocate(big, l16k);
        alloc.deallocate(first, l16);
    }
    let end = r.used();
    assert_eq!((end.live_blocks, end.live_bytes), (0, 0), "{end:?}");
}

/// Repeated `Vec` doubling churn interleaved with pinned anchors (reproducing the `16.35 GB`
/// `Tag::Api` blowup) stays bounded via coalescing + splitting + purging excess `>= 256 KiB`
/// extents above the 64 MiB warm budget, and restores `tag::snapshot().purged` on reuse, reset,
/// and drop.
#[test]
fn large_vec_doubling_churn_coalesces_and_purges_bounded_resident_bytes() {
    let mut r = root();
    let page = page_size();
    let pin_layout = Layout::from_size_align(64 << 10, page).expect("pin");
    let big_layout = Layout::from_size_align(4 << 20, page).expect("4 MiB");

    // 1. Interleave 24 × 4 MiB blocks (= 96 MiB) with tiny pins, then free the 4 MiB blocks so
    //    warm free bytes cross the 64 MiB warm budget and trigger `purge_batch`.
    let mut pins = guarded_vec::<core::ptr::NonNull<u8>>(r.alloc(), 0);
    let mut bigs = guarded_vec::<core::ptr::NonNull<u8>>(r.alloc(), 0);
    for i in 0..24usize {
        let b = r.alloc().allocate(big_layout).expect("4 MiB").cast::<u8>();
        // Touch first and last page so physical pages are faulted in before purge.
        fill(b, page.min(big_layout.size()), i.to_le_bytes()[0]);
        // SAFETY: `b` is 4 MiB long, live.
        unsafe { b.as_ptr().add((4 << 20) - 1).write(i.to_le_bytes()[0]) };
        let p = r.alloc().allocate(pin_layout).expect("pin").cast::<u8>();
        fill(p, 64 << 10, (i.to_le_bytes()[0]).wrapping_add(0x50));
        with alloc = r.alloc() { bigs.push(b) };
        with alloc = r.alloc() { pins.push(p) };
    }
    r.verify_large_invariants();

    for b in bigs.as_slice().iter().copied() {
        // SAFETY: `b` is live, made with `big_layout`.
        unsafe { r.alloc().deallocate(b, big_layout) };
    }
    r.verify_large_invariants();
    let (_carved, warm_after_purge, cold_after_purge, _extents) = r.large_stats();
    #[cfg(any(unix, windows))]
    {
        assert!(
            warm_after_purge <= (64 << 20),
            "warm free bytes must stay bounded after purge sweep: warm={warm_after_purge}, cold={cold_after_purge}"
        );
        assert!(
            cold_after_purge >= (32 << 20) && r.purged() == cold_after_purge,
            "excess >= 256 KiB freed extents were purged: cold={cold_after_purge}, purged={}",
            r.purged()
        );
    }

    // 2. Repeated `Vec` doubling churn up to 4 MiB across 32 rounds while pins stay live:
    //    must reuse warm + purged extents with bounded carved peak (never linear in rounds!).
    let carved_before_churn = r.large_stats().0;
    for round in 0..32u8 {
        let mut v = guarded_vec::<u8>(r.alloc(), 0);
        let target = 2usize << 20;
        with alloc = r.alloc() { v.reserve_exact(32 << 10) };
        for chunk in 0..(target / (64 << 10)) {
            let start = v.len();
            with alloc = r.alloc() { v.resize(start + (64 << 10), round.wrapping_add(chunk.to_le_bytes()[0])) };
        }
        assert_eq!(v.len(), target);
        assert_eq!(v[0], round);
        assert_eq!(v[target - 1], round.wrapping_add(u8::try_from(target / (64 << 10) - 1).expect("chunk index")));
    }
    r.verify_large_invariants();
    let carved_after_churn = r.large_stats().0;
    assert!(
        carved_after_churn <= carved_before_churn + (8 << 20),
        "32 rounds of Vec doubling reused extents instead of growing monotonically: before={carved_before_churn}, after={carved_after_churn}"
    );

    // 3. Verify every pin's bytes survived purging and churn untouched, then free all pins.
    for (i, p) in pins.as_slice().iter().copied().enumerate() {
        assert!(holds(p, 64 << 10, (i.to_le_bytes()[0]).wrapping_add(0x50)), "pin {i} corrupted");
        // SAFETY: `p` is live, made with `pin_layout`.
        unsafe { r.alloc().deallocate(p, pin_layout) };
    }
    drop(bigs);
    drop(pins);
    r.verify_large_invariants();
    assert_eq!((r.used().live_blocks, r.used().live_bytes), (0, 0));

    // 4. `Root::reset` clears all purged accounting (`purged_sub`) and returns all committed pages.
    let _ = r.reset();
    assert_eq!(r.purged(), 0, "reset cleared root purged counter");
    assert_eq!(r.used().committed, 0, "reset discarded all committed pages");
    r.verify_large_invariants();

    // 5. Dropping a root that still holds purged extents must also subtract its purged bytes cleanly.
    let r2 = root();
    {
        let mut p2 = guarded_vec::<core::ptr::NonNull<u8>>(r2.alloc(), 0);
        let mut b2 = guarded_vec::<core::ptr::NonNull<u8>>(r2.alloc(), 0);
        for _ in 0..20 {
            with alloc = r2.alloc() { b2.push(r2.alloc().allocate(big_layout).expect("4 MiB").cast::<u8>()) };
            with alloc = r2.alloc() { p2.push(r2.alloc().allocate(pin_layout).expect("pin").cast::<u8>()) };
        }
        for b in b2.as_slice().iter().copied() {
            // SAFETY: live 4 MiB block.
            unsafe { r2.alloc().deallocate(b, big_layout) };
        }
        for p in p2.as_slice().iter().copied() {
            // SAFETY: live 64 KiB pin.
            unsafe { r2.alloc().deallocate(p, pin_layout) };
        }
    }
    r2.verify_large_invariants();
    drop(r2);
}

/// Deterministic Simulation / Property Test (Rule 43): randomized mixed small/medium/large
/// allocate/grow/shrink/free/coalesce/split/purge/reset sequences checked against a full
/// non-overlap, byte-integrity, byte-conservation, AVL/bin-invariant, and determinism oracle.
#[test]
fn dst_mixed_small_large_alloc_grow_shrink_free_coalesce_purge_reset() {
    struct Entry {
        ptr: core::ptr::NonNull<u8>,
        offset: usize,
        layout: Layout,
        seed: u8,
    }

    fn stamp(ptr: core::ptr::NonNull<u8>, len: usize, seed: u8) {
        if len == 0 {
            return;
        }
        // Stamp head, middle, and tail windows (bounded work even for 1 MiB blocks).
        let head = len.min(64);
        fill(ptr, head, seed);
        if len >= 192 {
            let mid = len / 2;
            let mid_ptr = core::ptr::NonNull::new(ptr.as_ptr().wrapping_add(mid)).expect("inside block");
            fill(mid_ptr, 32, seed.wrapping_add(17));
        }
        if len > 64 {
            let tail = (len - 64).min(64);
            let tail_off = len - tail;
            let tail_ptr = core::ptr::NonNull::new(ptr.as_ptr().wrapping_add(tail_off)).expect("inside block");
            fill(tail_ptr, tail, seed.wrapping_add(31));
        }
    }

    fn verify_stamp(ptr: core::ptr::NonNull<u8>, len: usize, seed: u8) {
        if len == 0 {
            return;
        }
        let head = len.min(64);
        assert!(holds(ptr, head, seed), "head corrupted for len={len}");
        if len >= 192 {
            let mid = len / 2;
            let mid_ptr = core::ptr::NonNull::new(ptr.as_ptr().wrapping_add(mid)).expect("inside block");
            assert!(holds(mid_ptr, 32, seed.wrapping_add(17)), "mid corrupted for len={len}");
        }
        if len > 64 {
            let tail = (len - 64).min(64);
            let tail_off = len - tail;
            let tail_ptr = core::ptr::NonNull::new(ptr.as_ptr().wrapping_add(tail_off)).expect("inside block");
            assert!(holds(tail_ptr, tail, seed.wrapping_add(31)), "tail corrupted for len={len}");
        }
    }

    fn next_rng(state: &mut u64) -> u64 {
        let mut x = *state;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        *state = x;
        x
    }

    fn pick_layout(rng: &mut u64) -> Layout {
        let bucket = next_rng(rng) % 10;
        let size = match bucket {
            0..=2 => crate::tests::low_word(next_rng(rng)) % 512 + 1,
            3..=4 => crate::tests::low_word(next_rng(rng)) % 4096 + 513,
            5 => crate::tests::low_word(next_rng(rng)) % (12 << 10) + (4 << 10) + 1,
            6..=8 => crate::tests::low_word(next_rng(rng)) % (512 << 10) + (16 << 10) + 1,
            _ => crate::tests::low_word(next_rng(rng)) % (2 << 20) + (512 << 10),
        };
        let aligns = [1usize, 8, 16, 64, 512, 4096, 16384, MAX_ALIGN];
        let align = aligns[crate::tests::low_word(next_rng(rng)) % aligns.len()];
        Layout::from_size_align(size, align).expect("valid layout")
    }

    fn execute_sequence(r: &mut Root, seed: u64, steps: usize, trace_out: &mut [usize]) -> usize {
        let oracle_root = root();
        let mut live = guarded_vec::<Entry>(oracle_root.alloc(), 256);
        let mut rng = seed;
        let mut live_bytes_oracle = 0usize;
        let mut trace_len = 0usize;

        for step in 0..steps {
            let op = next_rng(&mut rng) % 10;
            if live.is_empty() || (op < 5 && live.len() < 160) {
                // Allocate
                let layout = pick_layout(&mut rng);
                let ptr = r.alloc().allocate(layout).expect("dst alloc").cast::<u8>();
                assert_eq!(ptr.as_ptr().addr() % layout.align(), 0, "step {step} align mismatch");
                let offset = r.offset_of(ptr).expect("in root");
                // Zero-overlap oracle check against all live entries.
                let end = offset + layout.size();
                for existing in live.as_slice() {
                    let ex_end = existing.offset + existing.layout.size();
                    assert!(
                        end <= existing.offset || ex_end <= offset,
                        "step {step} overlap: [{offset}..{end}) vs [{}..{ex_end})",
                        existing.offset
                    );
                }
                let byte_seed = next_rng(&mut rng).to_le_bytes()[0];
                stamp(ptr, layout.size(), byte_seed);
                with alloc = oracle_root.alloc() { live.push(Entry { ptr, offset, layout, seed: byte_seed }) };
                live_bytes_oracle += layout.size();
                if trace_len < trace_out.len() {
                    trace_out[trace_len] = offset;
                    trace_len += 1;
                }
            } else if op < 7 {
                // Grow or Shrink (including cross-zone Small <-> Large!)
                let idx = crate::tests::low_word(next_rng(&mut rng)) % live.len();
                let (old_ptr, old_layout, old_seed) = {
                    let e = &live[idx];
                    (e.ptr, e.layout, e.seed)
                };
                verify_stamp(old_ptr, old_layout.size(), old_seed);
                let new_layout = pick_layout(&mut rng);
                let keep_prefix = old_layout.size().min(new_layout.size()).min(64);
                let new_ptr = if new_layout.size() >= old_layout.size() {
                    // SAFETY: `old_ptr` is live with `old_layout`, `new_layout.size() >= old`.
                    unsafe { r.alloc().grow(old_ptr, old_layout, new_layout) }.expect("dst grow").cast::<u8>()
                } else {
                    // SAFETY: `old_ptr` is live with `old_layout`, `new_layout.size() < old`.
                    unsafe { r.alloc().shrink(old_ptr, old_layout, new_layout) }.expect("dst shrink").cast::<u8>()
                };
                assert_eq!(new_ptr.as_ptr().addr() % new_layout.align(), 0);
                assert!(holds(new_ptr, keep_prefix, old_seed), "step {step} prefix lost on resize");
                let new_off = r.offset_of(new_ptr).expect("in root");
                let new_end = new_off + new_layout.size();
                for (j, other) in live.as_slice().iter().enumerate() {
                    if j == idx {
                        continue;
                    }
                    let o_end = other.offset + other.layout.size();
                    assert!(
                        new_end <= other.offset || o_end <= new_off,
                        "step {step} resize overlap: [{new_off}..{new_end}) vs [{}..{o_end})",
                        other.offset
                    );
                }
                live_bytes_oracle = live_bytes_oracle - old_layout.size() + new_layout.size();
                let new_seed = next_rng(&mut rng).to_le_bytes()[0];
                stamp(new_ptr, new_layout.size(), new_seed);
                live[idx] = Entry { ptr: new_ptr, offset: new_off, layout: new_layout, seed: new_seed };
                if trace_len < trace_out.len() {
                    trace_out[trace_len] = new_off;
                    trace_len += 1;
                }
            } else {
                // Deallocate
                let idx = crate::tests::low_word(next_rng(&mut rng)) % live.len();
                let entry = live.remove_swap(idx);
                verify_stamp(entry.ptr, entry.layout.size(), entry.seed);
                // SAFETY: `entry.ptr` is live with `entry.layout`.
                unsafe { r.alloc().deallocate(entry.ptr, entry.layout) };
                live_bytes_oracle -= entry.layout.size();
            }

            // Byte conservation + AVL/bin invariant oracle every step.
            let used = r.used();
            assert_eq!(used.live_blocks, live.len(), "step {step} live_blocks drift");
            assert_eq!(used.live_bytes, live_bytes_oracle, "step {step} live_bytes drift");
            if step % 8 == 0 {
                r.verify_large_invariants();
            }

            // Mid-run full drain + reset check.
            if step == steps / 2 {
                for entry in live.as_slice() {
                    verify_stamp(entry.ptr, entry.layout.size(), entry.seed);
                    // SAFETY: each live block is visited once with its current layout.
                    unsafe { r.alloc().deallocate(entry.ptr, entry.layout) };
                }
                live.clear();
                live_bytes_oracle = 0;
                r.verify_large_invariants();
                let _ = r.reset();
                assert_eq!(r.purged(), 0);
                let after = r.used();
                assert_eq!((after.live_blocks, after.live_bytes, after.carved, after.committed), (0, 0, 0, 0));
                r.verify_large_invariants();
            }
        }

        for entry in live.as_slice() {
            verify_stamp(entry.ptr, entry.layout.size(), entry.seed);
            // SAFETY: each live block is visited once with its current layout.
            unsafe { r.alloc().deallocate(entry.ptr, entry.layout) };
        }
        r.verify_large_invariants();
        let end = r.used();
        assert_eq!((end.live_blocks, end.live_bytes), (0, 0), "{end:?}");
        trace_len
    }

    // Run 3 distinct deterministic seeds across 400 steps each.
    let mut trace_a = [0usize; 512];
    let mut trace_b = [0usize; 512];
    for &seed in &[0x9E37_79B9_7F4A_7C15u64, 0xD1B5_4A32_D192_ED03u64, 0x517C_C1B7_2722_0A95u64] {
        let mut r1 = root();
        let len_a = execute_sequence(&mut r1, seed, 400, &mut trace_a);
        // Verify exact determinism: a second root executes the identical sequence and yields the
        // exact same logical offsets across both small and large zones.
        if seed == 0x9E37_79B9_7F4A_7C15u64 {
            let mut r2 = root();
            let len_b = execute_sequence(&mut r2, seed, 400, &mut trace_b);
            assert_eq!(len_a, len_b);
            assert_eq!(&trace_a[..len_a], &trace_b[..len_b], "mixed small/large offsets must be deterministic");
        }
    }
}

/// Multi-threaded concurrent churn across small (`<= 4 KiB`), medium (`5–16 KiB`), and large
/// (`20 KiB – 1 MiB`) extents, including concurrent grow/shrink and purging above 64 MiB.
#[test]
fn dst_multithread_mixed_small_medium_large_churn_and_purge() {
    let r = root();
    let shared = r.shared();
    const WORKERS: usize = 8;

    thread::scope(|scope| {
        for tid in 0..WORKERS {
            scope.spawn(move || {
                let mut state = 0xA076_1D64_78BD_642Fu64 ^ (crate::tag::as_u64(tid) + 1).wrapping_mul(0xE703_7ED1_A0B4_28DBu64);
                let mut next = || {
                    state ^= state << 13;
                    state ^= state >> 7;
                    state ^= state << 17;
                    state
                };
                let mut held = guarded_vec::<(core::ptr::NonNull<u8>, Layout, u8)>(Alloc::from(shared), 64);
                let sizes = [
                    16usize, 128, 512, 1024, 2048, 4096, 8192, 16384, 32 << 10, 128 << 10, 512 << 10, 1 << 20,
                ];
                let aligns = [16usize, 64, 4096, MAX_ALIGN];

                for step in 0..160usize {
                    let op = next() % 10;
                    if held.is_empty() || (op < 6 && held.len() < 32) {
                        let size = sizes[crate::tests::low_word(next()) % sizes.len()];
                        let align = aligns[crate::tests::low_word(next()) % aligns.len()];
                        let layout = Layout::from_size_align(size, align).expect("layout");
                        let ptr = shared.allocate(layout).expect("alloc").cast::<u8>();
                        assert_eq!(ptr.as_ptr().addr() % align, 0);
                        let seed = (tid ^ step).to_le_bytes()[0];
                        // Reserve a separate last byte even for the 16-byte class.
                        let head = (size - 1).min(64);
                        fill(ptr, head, seed);
                        // SAFETY: last byte is inside live block of `size` bytes.
                        unsafe { ptr.as_ptr().add(size - 1).write(seed.wrapping_add(0x7F)) };
                        with alloc = Alloc::from(shared) { held.push((ptr, layout, seed)) };
                    } else if op < 8 {
                        let idx = crate::tests::low_word(next()) % held.len();
                        let (ptr, old_layout, seed) = held[idx];
                        let old_head = (old_layout.size() - 1).min(64);
                        assert!(holds(ptr, old_head, seed));
                        let new_size = sizes[crate::tests::low_word(next()) % sizes.len()];
                        let new_layout = Layout::from_size_align(new_size, old_layout.align()).expect("layout");
                        let keep = old_head.min(new_size);
                        let new_ptr = if new_size >= old_layout.size() {
                            // SAFETY: live block, `new_size >= old_size`.
                            unsafe { shared.grow(ptr, old_layout, new_layout) }.expect("grow").cast::<u8>()
                        } else {
                            // SAFETY: live block, `new_size < old_size`.
                            unsafe { shared.shrink(ptr, old_layout, new_layout) }.expect("shrink").cast::<u8>()
                        };
                        assert!(holds(new_ptr, keep, seed));
                        let new_seed = seed.wrapping_add(3);
                        fill(new_ptr, (new_size - 1).min(64), new_seed);
                        // SAFETY: last byte is inside live block of `new_size` bytes.
                        unsafe { new_ptr.as_ptr().add(new_size - 1).write(new_seed.wrapping_add(0x7F)) };
                        held[idx] = (new_ptr, new_layout, new_seed);
                    } else {
                        let idx = crate::tests::low_word(next()) % held.len();
                        let (ptr, layout, seed) = held.remove_swap(idx);
                        assert!(holds(ptr, (layout.size() - 1).min(64), seed));
                        // SAFETY: allocation and every resize stamp the live final byte before insertion.
                        let last = unsafe { ptr.as_ptr().add(layout.size() - 1).read() };
                        assert_eq!(last, seed.wrapping_add(0x7F));
                        // SAFETY: live block from `shared`.
                        unsafe { shared.deallocate(ptr, layout) };
                    }
                }
                for (ptr, layout, seed) in held.as_slice().iter().copied() {
                    assert!(holds(ptr, (layout.size() - 1).min(64), seed));
                    // SAFETY: live block from `shared`.
                    unsafe { shared.deallocate(ptr, layout) };
                }
            });
        }
    });

    r.verify_large_invariants();
    let end = r.used();
    assert_eq!((end.live_blocks, end.live_bytes), (0, 0), "after multithread churn: {end:?}");
}
