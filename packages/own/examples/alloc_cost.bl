//! What the allocator handle costs: nanoseconds per `push` into a growing vector and per small
//! allocation (a box made and dropped), through a bump allocator named directly (as a hot loop
//! names `&Frame`), through an `Alloc` handle over the same bump allocator, and through the
//! global allocator, directly and through a handle.
//!
//! Then the fast paths of `blaze_own::spec`, each against the generic way (values behind a
//! wrapper that is not `TrivialClone`, an iterator behind one that is not `TrustedLen`).
//!
//! The handles pass through `black_box`, so the compiler cannot see which table they point at
//! and every call is the indirect call a function taking `Alloc<'_>` makes.
//!
//! It names `std` on purpose: std's `Vec`, `String`, `PathBuf` and `HashSet`, the global heap
//! and a host's files and threads are the baseline each of this crate's types is measured
//! against. A measurement that never ships (D170's exemption for tools), not code to move.

#![feature(allocator_ext)]

use std::{
    alloc::{AllocError, Allocator, Global, Layout},
    cell::Cell,
    hint::black_box,
    ptr::NonNull,
    time::Instant,
};

use blaze_own::{
    Alloc, AllocFailure, Box, CloneIn, CollectIn, Erased, Vec, VecDeque, cap,
};

/// A bump allocator over one buffer, like a task's frame: the newest block is freed, grown and
/// shrunk in place; older blocks remain reserved until the buffer is dropped.
struct Bump {
    base: NonNull<u8>,
    layout: Layout,
    top: Cell<usize>,
}

const BUMP_ALIGN: usize = 4096;

impl Bump {
    fn new(cap: usize) -> Bump {
        let layout = Layout::from_size_align(cap, BUMP_ALIGN).expect("valid bump buffer layout");
        let base = Global.allocate(layout)
            .unwrap_or_else(|_| std::alloc::handle_alloc_error(layout))
            .cast();
        Bump { base, layout, top: Cell::new(0) }
    }

    #[inline(always)]
    fn offset(&self, ptr: NonNull<u8>) -> usize {
        ptr.addr().get() - self.base.addr().get()
    }

    #[inline(always)]
    fn block(&self, start: usize, size: usize) -> NonNull<[u8]> {
        assert!(start <= self.layout.size());
        // SAFETY: start lies in the live buffer or one past its end.
        NonNull::slice_from_raw_parts(unsafe { self.base.add(start) }, size)
    }
}

impl Drop for Bump {
    fn drop(&mut self) {
        // SAFETY: all borrowers are gone and this is the original Global allocation and layout.
        unsafe { Global.deallocate(self.base, self.layout) };
    }
}

// SAFETY: blocks are disjoint ranges of the buffer below `top`, within the buffer.
// Only deallocation or shrinking of the top block reclaims space. Offsets are aligned to powers
// of two no larger than the alignment of the base, including during in-place resizing.
unsafe impl Allocator for &Bump {
    #[inline(always)]
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if layout.align() > BUMP_ALIGN {
            return Err(AllocError);
        }
        // Layout alignment is a nonzero power of two.
        let mask = layout.align() - 1;
        let start = self.top.get().checked_add(mask).ok_or(AllocError)? & !mask;
        let end = start.checked_add(layout.size()).ok_or(AllocError)?;
        if end > self.layout.size() {
            return Err(AllocError);
        }
        self.top.set(end);
        Ok(self.block(start, layout.size()))
    }

    #[inline(always)]
    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        let start = self.offset(ptr);
        if start + layout.size() == self.top.get() {
            self.top.set(start);
        }
    }

    #[inline(always)]
    unsafe fn grow(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Result<NonNull<[u8]>, AllocError> {
        let start = self.offset(ptr);
        if new.align() > BUMP_ALIGN {
            return Err(AllocError);
        }
        if start + old.size() == self.top.get()
            && start % new.align() == 0
            && new.size() <= self.layout.size() - start
        {
            self.top.set(start + new.size());
            return Ok(self.block(start, new.size()));
        }
        let block = self.allocate(new)?;
        // SAFETY: the old block has `old.size()` bytes, the new one at least as many, disjoint.
        unsafe { ptr.copy_to_nonoverlapping(block.cast(), old.size()) };
        Ok(block)
    }

    #[inline(always)]
    unsafe fn shrink(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Result<NonNull<[u8]>, AllocError> {
        let start = self.offset(ptr);
        if new.align() > BUMP_ALIGN || start % new.align() != 0 {
            return Err(AllocError);
        }
        if start + old.size() == self.top.get() {
            self.top.set(start + new.size());
        }
        Ok(self.block(start, new.size()))
    }
}

/// Pushes per measurement, whatever the vector's final length.
const PUSHES: usize = 1 << 25;
/// Small allocations per measurement.
const BOXES: usize = 1 << 24;

/// Nanoseconds per push: vectors of `len` built from empty, `PUSHES / len` times.
#[inline(never)]
fn per_push<A: Allocator + Copy>(alloc: A, len: usize) -> f64 {
    assert!((1..=PUSHES).contains(&len));
    let rounds = PUSHES / len;
    let start = Instant::now();
    for _ in 0..rounds {
        let mut v = Vec::new_in(alloc);
        for i in 0..len {
            v.push(black_box(i as u64));
        }
        black_box(v.as_slice());
        // The only live allocation grows in place, so dropping it restores the bump top.
    }
    per_n(start, rounds * len)
}

/// Nanoseconds per box of `BYTES` made and dropped.
#[inline(never)]
fn per_box<A: Allocator + Copy, const BYTES: usize>(alloc: A) -> f64 {
    let start = Instant::now();
    for _ in 0..BOXES {
        let b = Box::new_in(black_box([7u8; BYTES]), alloc);
        black_box(&*b);
    }
    per_n(start, BOXES)
}

/// Same allocation loop as the direct baseline, with the allocator supplied by the caller.
#[inline(never)]
fn per_cap_box<const BYTES: usize>() -> f64 using alloc: Alloc<'_> {
    let start = Instant::now();
    for _ in 0..BOXES {
        let b = cap::Box::new(black_box([7u8; BYTES]));
        black_box(&*b);
        b.free();
    }
    per_n(start, BOXES)
}

/// A value as it is, but not `TrivialClone`, so the collections take it the generic way.
#[derive(Clone, PartialEq)]
struct Plain<T>(T);

impl<T: Clone, B: Allocator> CloneIn<B> for Plain<T> {
    type In = Plain<T>;

    fn try_clone_in(&self, _alloc: B) -> Result<Plain<T>, AllocFailure> {
        Ok(self.clone())
    }
}

/// An iterator as it is, but not `TrustedLen`.
struct Hidden<I>(I);

impl<I: Iterator> Iterator for Hidden<I> {
    type Item = I::Item;

    fn next(&mut self) -> Option<I::Item> {
        self.0.next()
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
}

/// Values per call in the fast-path table.
const VALUES: usize = 4096;
/// Calls per measurement in the fast-path table.
const CALLS: usize = 4096;

/// Nanoseconds per value: `CALLS` calls of `call`, each over `VALUES` values.
#[inline(never)]
fn per_value(call: impl Fn()) -> f64 {
    let start = Instant::now();
    for _ in 0..CALLS {
        call();
    }
    per_n(start, CALLS * VALUES)
}

/// The fast paths of `blaze_own::spec` against the generic way, which `Plain` and `Hidden` force.
fn fast_paths() {
    let values = u32::try_from(VALUES).expect("workload fits in u32");
    let words: std::vec::Vec<u32> = (0..values).collect();
    let plain_words: std::vec::Vec<Plain<u32>> = words.iter().copied().map(Plain).collect();
    let bytes = std::vec![7u8; VALUES];
    let plain_bytes: std::vec::Vec<Plain<u8>> = bytes.iter().copied().map(Plain).collect();
    let fast_vec = Vec::from_slice_in(&words, Global);
    let plain_vec = Vec::from_slice_in(&plain_words, Global);
    let byte_vec = Vec::from_slice_in(&bytes, Global);
    let plain_byte_vec = Vec::from_slice_in(&plain_bytes, Global);

    println!();
    println!("ns per value, fast path against the generic way ({VALUES} values a call, Global)");
    println!("{:>34} {:>10} {:>10}", "path", "fast", "generic");
    let row = |path: &str, fast: f64, generic: f64| println!("{path:>34} {fast:>10.3} {generic:>10.3}");
    // Reused across calls, so the extends measure the copy, not the allocation.
    let into = std::cell::RefCell::new(Vec::with_capacity_in(VALUES, Global));
    let plain_into = std::cell::RefCell::new(Vec::with_capacity_in(VALUES, Global));
    row(
        "extend_from_slice, u32",
        best(|| per_value(|| {
            let mut v = into.borrow_mut();
            v.clear();
            v.extend_from_slice(black_box(&words));
            black_box(v.as_slice());
        })),
        best(|| per_value(|| {
            let mut v = plain_into.borrow_mut();
            v.clear();
            v.extend_from_slice(black_box(&plain_words));
            black_box(v.as_slice());
        })),
    );
    row(
        "extend(&[T]), u32",
        best(|| per_value(|| {
            let mut v = into.borrow_mut();
            v.clear();
            v.extend(black_box(&words).iter());
            black_box(v.as_slice());
        })),
        best(|| per_value(|| {
            let mut v = into.borrow_mut();
            v.clear();
            v.extend(Hidden(black_box(&words).iter()));
            black_box(v.as_slice());
        })),
    );
    row(
        "insert_many at 0 of 4096, u32",
        best(|| per_value(|| {
            let mut v = into.borrow_mut();
            v.clear();
            v.insert_slice_shift(0, black_box(&words));
            black_box(v.as_slice());
        })),
        best(|| per_value(|| {
            let mut v = plain_into.borrow_mut();
            v.clear();
            v.insert_slice_shift(0, black_box(&plain_words));
            black_box(v.as_slice());
        })),
    );
    row(
        "clone_in (alloc + copy), u32",
        best(|| per_value(|| drop(black_box(black_box(&fast_vec).clone_in(Global))))),
        best(|| per_value(|| drop(black_box(black_box(&plain_vec).clone_in(Global))))),
    );
    row(
        "collect_in from map(range), u32",
        best(|| per_value(|| drop(black_box((0..black_box(values)).map(|i| i * 3).collect_in(Global))))),
        best(|| per_value(|| drop(black_box(Hidden((0..black_box(values)).map(|i| i * 3)).collect_in(Global))))),
    );
    row(
        "position of an absent byte",
        best(|| per_value(|| { let _ = black_box(black_box(&byte_vec).scan_for(&3)); })),
        best(|| per_value(|| { let _ = black_box(black_box(&plain_byte_vec).scan_for(&Plain(3))); })),
    );
    let erased = Erased::new(Global);
    with alloc = erased.handle() {
        row(
            "cap::Vec from_slice, u32",
            best(|| per_value(|| {
                let copy = cap::Vec::from_slice(black_box(&words));
                black_box(copy.as_slice());
                copy.free();
            })),
            best(|| per_value(|| {
                let copy = cap::Vec::from_slice(black_box(&plain_words));
                black_box(copy.as_slice());
                copy.free();
            })),
        );
        let text = core::str::from_utf8(&bytes).expect("the byte workload is ASCII");
        row(
            "cap::String copy vs push, ASCII",
            best(|| per_value(|| {
                let copy = cap::String::from_str(black_box(text));
                black_box(copy.as_str());
                copy.free();
            })),
            best(|| per_value(|| {
                let mut copy = cap::String::with_capacity(VALUES);
                for ch in black_box(text).chars() {
                    copy.push(ch);
                }
                black_box(copy.as_str());
                copy.free();
            })),
        );
        let mut fast_rows: cap::Soa<(u8, u32)> = cap::Soa::new();
        let mut plain_rows: cap::Soa<(Plain<u8>, u32)> = cap::Soa::new();
        for k in 0..values {
            let byte = k.to_le_bytes()[0];
            fast_rows.push((byte, k));
            plain_rows.push((Plain(byte), k));
        }
        row(
            "cap::Soa<(u8, u32)> clone_in",
            best(|| per_value(|| {
                let copy = black_box(&fast_rows).clone_in();
                black_box(&copy);
                copy.free();
            })),
            best(|| per_value(|| {
                let copy = black_box(&plain_rows).clone_in();
                black_box(&copy);
                copy.free();
            })),
        );
        fast_rows.free();
        plain_rows.free();
    }
    let ring = std::cell::RefCell::new((VecDeque::with_capacity_in(VALUES, Global), VecDeque::with_capacity_in(VALUES, Global)));
    ring.borrow_mut().0.extend(words.iter().copied());
    row(
        "VecDeque append (runs vs per value)",
        best(|| per_value(|| {
            let (a, b) = &mut *ring.borrow_mut();
            b.append(a);
            core::mem::swap(a, b);
            black_box(&*a);
        })),
        best(|| per_value(|| {
            let (a, b) = &mut *ring.borrow_mut();
            while let Some(value) = a.pop_front() {
                b.push_back(value);
            }
            core::mem::swap(a, b);
            black_box(&*a);
        })),
    );
}

/// The best of three runs of `measure`, after one to warm up.
fn best(measure: impl Fn() -> f64) -> f64 {
    measure();
    (0..3).map(|_| measure()).fold(f64::MAX, f64::min)
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("arc") {
        return arc_contention();
    }
    let bump = Bump::new(64 << 20);
    let bump_erased = Erased::new(&bump);
    let global_erased = Erased::new(Global);
    // Hidden from the optimizer: each call through these is a real indirect call.
    let bump_handle: Alloc<'_> = black_box(bump_erased.handle());
    let global_handle: Alloc<'_> = black_box(global_erased.handle());

    println!("ns per push into a growing Vec<u64> (from empty to the length)");
    println!("{:>10} {:>12} {:>12} {:>12} {:>12}", "length", "bump", "bump Alloc", "global", "global Alloc");
    for len in [16usize, 1024, 65536] {
        println!(
            "{len:>10} {:>12.2} {:>12.2} {:>12.2} {:>12.2}",
            best(|| per_push(&bump, len)),
            best(|| per_push(bump_handle, len)),
            best(|| per_push(Global, len)),
            best(|| per_push(global_handle, len)),
        );
    }

    println!();
    println!("ns per small allocation (a Box of the size made and dropped)");
    println!("{:>10} {:>12} {:>12} {:>12} {:>12}", "bytes", "bump", "bump cap", "global", "global cap");
    let row = |bytes: usize, measures: [f64; 4]| {
        println!("{bytes:>10} {:>12.2} {:>12.2} {:>12.2} {:>12.2}", measures[0], measures[1], measures[2], measures[3]);
    };
    row(16, [
        best(|| per_box::<_, 16>(&bump)),
        best(|| with alloc = bump_handle { per_cap_box::<16>() }),
        best(|| per_box::<_, 16>(Global)),
        best(|| with alloc = global_handle { per_cap_box::<16>() }),
    ]);
    row(128, [
        best(|| per_box::<_, 128>(&bump)),
        best(|| with alloc = bump_handle { per_cap_box::<128>() }),
        best(|| per_box::<_, 128>(Global)),
        best(|| with alloc = global_handle { per_cap_box::<128>() }),
    ]);
    row(1024, [
        best(|| per_box::<_, 1024>(&bump)),
        best(|| with alloc = bump_handle { per_cap_box::<1024>() }),
        best(|| per_box::<_, 1024>(Global)),
        best(|| with alloc = global_handle { per_cap_box::<1024>() }),
    ]);

    fast_paths();
}

/// `Arc` clone and drop from 1, 6, 12 and 18 threads: on one value all threads share (every
/// count change on one cache line), on a value per thread, and a borrow from a scope (no count).
/// Each thread runs `PAIRS` clone-and-drop pairs; the figure is wall time over each thread's
/// pairs, so a flat line is perfect scaling.
fn arc_contention() {
    const PAIRS: usize = 2_000_000;
    let cores = std::thread::available_parallelism().map_or(0, usize::from);
    println!("Arc clone+drop, ns per pair per thread ({PAIRS} pairs a thread; {cores} hardware threads)");
    println!("{:>8} {:>12} {:>12} {:>12} {:>9}", "threads", "one shared", "per thread", "scope borrow", "shared/own");
    for threads in [1usize, 6, 12, 18] {
        let shared = blaze_own::Arc::new_in(7u64, Global);
        let one = best(|| {
            let start = Instant::now();
            std::thread::scope(|scope| {
                for _ in 0..threads {
                    scope.spawn(|| {
                        for _ in 0..PAIRS {
                            drop(black_box(blaze_own::Arc::clone(black_box(&shared))));
                        }
                    });
                }
            });
            per_n(start, PAIRS)
        });
        let own = best(|| {
            let start = Instant::now();
            std::thread::scope(|scope| {
                for _ in 0..threads {
                    scope.spawn(|| {
                        // Aligned to its own cache line (128 bytes on Apple's cores): unpadded,
                        // the threads' small blocks shared lines and this column measured false
                        // sharing (31.6 ns at 6 threads).
                        let mine = blaze_own::Arc::new_in(Line { _value: 7 }, Global);
                        for _ in 0..PAIRS {
                            drop(black_box(blaze_own::Arc::clone(black_box(&mine))));
                        }
                    });
                }
            });
            per_n(start, PAIRS)
        });
        let value = 7u64;
        let borrow = best(|| {
            let start = Instant::now();
            std::thread::scope(|scope| {
                for _ in 0..threads {
                    scope.spawn(|| {
                        let mut sum = 0u64;
                        for _ in 0..PAIRS {
                            sum = sum.wrapping_add(*black_box(&value));
                        }
                        black_box(sum);
                    });
                }
            });
            per_n(start, PAIRS)
        });
        let ratio = if own > 0.0 { format!("{:.1}", one / own) } else { String::from("n/a") };
        println!("{threads:>8} {one:>12.2} {own:>12.2} {borrow:>12.2} {ratio:>9}");
    }
}

/// A value alone on its cache line.
#[repr(align(128))]
struct Line {
    _value: u64,
}

fn per_n(start: Instant, n: usize) -> f64 {
    assert!(n > 0);
    start.elapsed().as_secs_f64() * 1e9 / n as f64
}
