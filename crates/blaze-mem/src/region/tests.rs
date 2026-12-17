//! A sparse region counted by ranges, as the store's buffer pool uses it:
//! the pool's reservation of terabytes, the kernel's
//! give-back of its pages, and its tag following every reuse and eviction.

#[cfg(any(target_os = "linux", target_os = "macos", windows))]
use std::ops::Range;

#[cfg(any(target_os = "linux", target_os = "macos", windows))]
use blaze_sim::{Config, Tape};

use crate::{Region, Tag};
#[cfg(any(target_os = "linux", target_os = "macos", windows))]
use crate::{racy, tag};

/// The pool's page (`pool::PAGE` in blaze-cas): 64 KiB, a whole number of base pages on every
/// system blaze runs on.
const PAGE: usize = 64 << 10;

/// The pool's default reservation: 4 TiB, 4096 windows of 1 GiB.
#[cfg(all(target_pointer_width = "64", any(target_os = "linux", target_os = "macos")))]
const POOL_RESERVATION: usize = 4 << 40;

#[cfg(any(target_os = "linux", target_os = "macos", windows))]
fn write_page(region: &Region, at: usize, byte: u8) {
    assert!(region.sparse && at <= region.reserved() - PAGE);
    let bytes = vec![byte; PAGE]; // alloc: a test's page of bytes
    // SAFETY: `[at, at + PAGE)` is a page of the live sparse region this test reused and
    // nothing else references.
    unsafe { racy::copy_in(region.at(at).as_ptr(), &bytes) };
}

#[cfg(any(target_os = "linux", target_os = "macos", windows))]
/// The page's first and last word, read atomically.
fn ends_of(region: &Region, at: usize) -> [u8; 16] {
    assert!(region.sparse && at <= region.reserved() - PAGE);
    let mut out = [0; 16];
    // SAFETY: callers read freshly zeroed pages, initialized held pages, or (on
    // Linux) zero-filled evicted pages. Both reads are in bounds, disjoint from out.
    unsafe { racy::copy_out(region.at(at).as_ptr(), &mut out[..8]) };
    // SAFETY: the final eight bytes are in the same readable, writable page.
    unsafe { racy::copy_out(region.at(at + PAGE - 8).as_ptr(), &mut out[8..]) };
    out
}

/// Which of the base pages of `[at, at + len)` are resident, by `mincore`.
#[cfg(target_os = "linux")]
fn resident(region: &Region, at: usize, len: usize) -> usize {
    let page = crate::page_size();
    assert!(at % page == 0 && len % page == 0 && len <= region.reserved());
    assert!(at <= region.reserved() - len);
    let mut pages = vec![0u8; len / page]; // alloc: a test's residency vector
    // SAFETY: the range is page-aligned inside the live region; `pages` holds one byte a page.
    unsafe {
        blaze_sys::posix::io::mincore(
            region.at(at),
            len,
            &mut pages,
        )
    }
    .expect("mincore");
    pages.iter().filter(|&&it| it & 1 != 0).count()
}

/// The pool's reservation is granted, costs nothing until touched, and its pages anywhere in it
/// (the first, one 2 TiB in, the last) are made the process's, hold what is written, and go back
/// in one call. Run on macOS and Linux, where the pool reserves this much at the store's open.
#[cfg(all(target_pointer_width = "64", any(target_os = "linux", target_os = "macos")))]
#[test]
fn the_pools_four_tib_reservation_is_granted_and_gives_pages_back() {
    let region = Region::reserve_sparse(POOL_RESERVATION, Tag::Other)
        .unwrap_or_else(|error| panic!("the store pool's 4 TiB reservation: {error}"));
    assert_eq!(region.reserved(), POOL_RESERVATION);
    assert_eq!((region.committed(), region.held()), (0, 0), "a reservation holds nothing");
    let pages = [0, POOL_RESERVATION / 2, POOL_RESERVATION - PAGE];
    for (n, &at) in pages.iter().enumerate() {
        assert_eq!(ends_of(&region, at), [0; 16], "untouched reads zero");
        region.reuse(at, PAGE).expect("reuse a page of the reservation");
        write_page(&region, at, u8::try_from(n).expect("small index") + 1);
    }
    assert_eq!(region.held(), 3 * PAGE);
    for (n, &at) in pages.iter().enumerate() {
        assert_eq!(ends_of(&region, at), [u8::try_from(n).expect("small index") + 1; 16], "page at {at} keeps its bytes");
    }
    #[cfg(target_os = "linux")]
    for &at in &pages {
        assert_eq!(resident(&region, at, PAGE), PAGE / crate::page_size(), "written, resident");
    }
    let ranges: Vec<Range<usize>> = pages.iter().map(|&at| at..at + PAGE).collect(); // alloc: a test's ranges
    // SAFETY: the three pages this test reused, which nothing references.
    let given = unsafe { region.evict(&ranges) }.expect("this kernel gives pages back");
    assert_eq!(given, 3 * PAGE, "every page given back");
    assert_eq!(region.held(), 0);
    #[cfg(target_os = "linux")]
    for &at in &pages {
        assert_eq!(resident(&region, at, PAGE), 0, "MADV_DONTNEED dropped the page at {at}");
        assert_eq!(ends_of(&region, at), [0; 16], "a page given back reads zeros on Linux");
    }
}

/// The kernel takes the pool's give-back of its own pages: on Linux `process_madvise` of this
/// process with `MADV_DONTNEED` (6.13 for any advice to the caller's own process, 6.14 for
/// `PIDFD_SELF_THREAD_GROUP`), on macOS `MADV_FREE_REUSABLE`. A kernel that refuses fails here
/// naming the call and its release, as the store's open would.
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn the_kernel_gives_a_sparse_regions_pages_back() {
    if let Err(why) = crate::os::check_evict() {
        panic!("{why}");
    }
    let region = Region::reserve_sparse(64 * PAGE, Tag::Other).expect("reserve");
    // Two runs with a gap, one call: the batch the evictor hands the kernel.
    region.reuse(0, 4 * PAGE).expect("reuse");
    region.reuse(8 * PAGE, 2 * PAGE).expect("reuse");
    for at in (0..4).chain(8..10) {
        write_page(&region, at * PAGE, 0x5A);
    }
    let end = region.reserved();
    // SAFETY: the pages just reused, which nothing references. The empty
    // ranges at either boundary own no pages.
    let given = unsafe { region.evict(&[0..0, 0..4 * PAGE, end..end, 8 * PAGE..10 * PAGE]) }.expect("evict");
    assert_eq!(given, 6 * PAGE);
    #[cfg(target_os = "linux")]
    {
        assert_eq!(resident(&region, 0, 10 * PAGE), 0, "the batch left the resident set");
        assert_eq!(ends_of(&region, 0), [0; 16]);
    }
}

#[cfg(all(target_os = "linux", target_pointer_width = "64"))]
#[test]
fn sparse_eviction_keeps_whole_ranges_across_linux_iovec_limit() {
    // Two 1 GiB ranges together exceed MAX_RW_COUNT. The third exceeds
    // it by itself. Touch only the last page of each sparse range.
    let gib = 1usize << 30;
    let region = Region::reserve_sparse(4 * gib, Tag::Other).expect("reserve");
    let ranges = [0..gib, gib..2 * gib, 2 * gib..4 * gib];
    for range in &ranges {
        region.reuse(range.start, range.len()).expect("reuse");
        write_page(&region, range.end - PAGE, 0x5a);
    }
    // SAFETY: these disjoint, whole, held ranges have no live references.
    let given = unsafe { region.evict(&ranges) }.expect("evict");
    assert_eq!(given, 4 * gib);
    assert_eq!(region.held(), 0);
    for range in &ranges {
        assert_eq!(ends_of(&region, range.end - PAGE), [0; 16]);
    }
}

#[cfg(any(target_os = "linux", target_os = "macos", windows))]
/// One step of [`the_tag_follows_reuses_and_evictions`].
#[derive(Debug)]
enum Step {
    /// Reuse the run of unheld pages from `page`, at most `len` of them.
    Reuse { page: usize, len: usize },
    /// Evict every held page in `[page, page + len)`, merged into runs, in one call.
    Evict { page: usize, len: usize },
}

#[cfg(any(target_os = "linux", target_os = "macos", windows))]
const PAGES: usize = 48;

#[cfg(any(target_os = "linux", target_os = "macos", windows))]
fn step(tape: &Tape) -> Step {
    let page = tape.index(PAGES, "page");
    let len = tape.int_in(1..=12usize, "len");
    if tape.bool("reuse") { Step::Reuse { page, len } } else { Step::Evict { page, len } }
}

#[cfg(any(target_os = "linux", target_os = "macos", windows))]
/// Every reuse adds its bytes to the region's tag and every eviction takes off what the kernel
/// gave back, so the tag holds the held pages plus any initial Windows commit. Held pages
/// keep their bytes across other pages' evictions; on Linux a page given back reads zeros; and
/// dropping the region takes the rest off. The only test that moves `Tag::Pool`.
#[test]
fn the_tag_follows_reuses_and_evictions() {
    blaze_sim::check(Config::cases(64), |tape| the_tag_follows(tape))
}

#[cfg(any(target_os = "linux", target_os = "macos", windows))]
fn the_tag_follows(tape: &Tape) {
    let before = tag::snapshot().get(Tag::Pool).live;
    let region = Region::reserve_sparse(PAGES * PAGE, Tag::Pool).expect("reserve");
    let initial = if cfg!(windows) { crate::tag::as_u64(region.reserved()) } else { 0 };
    let mut held: [Option<u8>; PAGES] = [None; PAGES];
    let steps = tape.vec(0..=40, "steps", step);
    for (n, step) in steps.into_iter().enumerate() {
        match step {
            Step::Reuse { page, len } => {
                let run = (page..(page + len).min(PAGES)).take_while(|&it| held[it].is_none()).count();
                if run == 0 {
                    continue;
                }
                region.reuse(page * PAGE, run * PAGE).expect("reuse");
                let byte = u8::try_from(n % 250).expect("remainder") + 1;
                for it in page..page + run {
                    write_page(&region, it * PAGE, byte);
                    held[it] = Some(byte);
                }
            }
            Step::Evict { page, len } => {
                let mut ranges: Vec<Range<usize>> = Vec::new(); // alloc: a test's ranges
                for it in page..(page + len).min(PAGES) {
                    if held[it].is_none() {
                        continue;
                    }
                    match ranges.last_mut() {
                        Some(last) if last.end == it * PAGE => last.end += PAGE,
                        Some(_) | None => ranges.push(it * PAGE..(it + 1) * PAGE),
                    }
                    held[it] = None;
                }
                let asked: usize = ranges.iter().map(Range::len).sum();
                // SAFETY: each range is pages this test reused and has not given back, which
                // nothing references.
                let given = unsafe { region.evict(&ranges) }.expect("evict");
                assert_eq!(given, asked, "the kernel gave back every page of {ranges:?}");
            }
        }
        let holds = held.iter().filter(|it| it.is_some()).count() * PAGE;
        assert_eq!(region.held(), holds, "the region's held bytes after {n} steps");
        assert_eq!(
            tag::snapshot().get(Tag::Pool).live,
            before + initial + u64::try_from(holds).expect("fits u64"),
            "Tag::Pool after {n} steps"
        );
        for (it, byte) in held.iter().enumerate() {
            match byte {
                Some(byte) => assert_eq!(ends_of(&region, it * PAGE), [*byte; 16], "page {it}"),
                None if cfg!(target_os = "linux") => {
                    assert_eq!(ends_of(&region, it * PAGE), [0; 16], "page {it}, not held");
                }
                None => {}
            }
        }
    }
    drop(region);
    assert_eq!(tag::snapshot().get(Tag::Pool).live, before, "dropping the region takes its pages off");
}

#[test]
fn sparse_prefix_cannot_be_purged_behind_ensure() {
    let region = Region::reserve_sparse(PAGE, Tag::Other).expect("reserve");
    region.ensure(PAGE).expect("commit");
    // SAFETY: no reference or data is held in the page, which is never read.
    assert_eq!(unsafe { region.purge(0, PAGE) }, 0);
    // SAFETY: the page remains unused and the range descriptor lives on the stack.
    assert_eq!(unsafe { region.purge_batch(&[0..PAGE]) }, 0);
}

#[test]
#[should_panic(expected = "counted both")]
fn a_sparse_region_counted_by_its_prefix_refuses_a_range() {
    let region = Region::reserve_sparse(16 * PAGE, Tag::Other).expect("reserve");
    region.ensure(100).expect("commit a prefix");
    region.reuse(4 * PAGE, PAGE).expect("the invariant must panic before returning");
}

#[test]
#[should_panic(expected = "counted both")]
fn a_sparse_region_counted_by_ranges_refuses_a_prefix() {
    let region = Region::reserve_sparse(16 * PAGE, Tag::Other).expect("reserve");
    region.reuse(4 * PAGE, PAGE).expect("reuse");
    region.ensure(100).expect("the invariant must panic before returning");
}

#[test]
#[should_panic(expected = "must be whole pages")]
fn a_range_not_of_whole_pages_is_refused() {
    let region = Region::reserve_sparse(16 * PAGE, Tag::Other).expect("reserve");
    region.reuse(100, PAGE).expect("the invariant must panic before returning");
}

#[test]
#[should_panic(expected = "never reused")]
fn evicting_more_than_is_held_is_refused() {
    let region = Region::reserve_sparse(16 * PAGE, Tag::Other).expect("reserve");
    region.reuse(0, PAGE).expect("reuse");
    // SAFETY: nothing references the region; the call panics before the kernel sees it.
    unsafe { region.evict(&[0..2 * PAGE]) }.expect("the invariant must panic before returning");
}

#[test]
#[should_panic(expected = "not sparse")]
fn evicting_from_a_region_that_is_not_sparse_is_refused() {
    let region = Region::reserve(16 * PAGE, Tag::Other).expect("reserve");
    region.ensure(PAGE).expect("commit");
    // SAFETY: nothing references the region; the call panics before the kernel sees it.
    unsafe { region.evict(&[0..PAGE]) }.expect("the invariant must panic before returning");
}

#[cfg(target_os = "macos")]
fn phys_footprint() -> u64 {
    blaze_sys::macos::process_usage().expect("process_usage").1.footprint()
}

/// `discard_after` drops footprint with 0 `MAP_FIXED` and 0 `mprotect` on regrow, issuing
/// `MADV_FREE_REUSE` (metered under `Kind::Reuse`) on macOS only below `purged_hwm`.
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn discard_after_drops_footprint_with_zero_map_fixed_and_zero_mprotect() {
    use blaze_meter::{Call, Meter};
    #[cfg(target_os = "macos")]
    use crate::syscalls::{Kind, snapshot};

    let page = crate::page_size();
    let mut region = Region::reserve(96 << 20, Tag::Other).expect("reserve");

    // 1. Fresh growth: 0 `mprotect` on macOS and Linux, and 0 `madvise` on macOS.
    let before_grow = Meter::now();
    region.ensure(64 << 20).expect("initial commit");
    let grow_used = Meter::now().since(&before_grow).expect("same thread");
    assert_eq!(grow_used.calls(Call::Mprotect).0, 0, "fresh growth issues 0 mprotect");
    assert_eq!(grow_used.calls(Call::Mmap).0, 0, "fresh growth issues 0 mmap");
    #[cfg(target_os = "macos")]
    assert_eq!(grow_used.calls(Call::Other).0, 0, "fresh growth on macOS needs 0 madvise");

    // Touch every page of `[0, 64 MiB)` so the kernel allocates and charges them.
    let committed = region.committed();
    assert!(committed >= 64 << 20);
    for off in (0..64 << 20).step_by(page) {
        // SAFETY: `off` is inside the committed prefix owned exclusively by this test.
        unsafe { region.at(off).as_ptr().write_volatile(0x5C) };
    }

    #[cfg(target_os = "macos")]
    let fp_before = phys_footprint();
    #[cfg(target_os = "linux")]
    assert_eq!(resident(&region, 1 << 20, 63 << 20), (63 << 20) / page, "touched pages resident");

    // 2. `discard_after(1 MiB)`: 0 `MAP_FIXED`, 0 `mprotect`, single `madvise`, drops footprint.
    let before_discard = Meter::now();
    region.discard_after(1 << 20).expect("discard_after");
    let discard_used = Meter::now().since(&before_discard).expect("same thread");
    assert_eq!(region.committed(), 1 << 20);
    assert_eq!(discard_used.calls(Call::Mmap).0, 0, "discard_after issues 0 MAP_FIXED");
    assert_eq!(discard_used.calls(Call::Mprotect).0, 0, "discard_after issues 0 mprotect");
    assert_eq!(discard_used.calls(Call::Other).0, 1, "discard_after issues one madvise");

    #[cfg(target_os = "macos")]
    {
        let fp_after = phys_footprint();
        assert!(
            fp_after + (32 << 20) <= fp_before,
            "discard_after must drop phys_footprint: before={fp_before} after={fp_after}"
        );
    }
    #[cfg(target_os = "linux")]
    assert_eq!(resident(&region, 1 << 20, 63 << 20), 0, "discard_after dropped Linux pages");

    // Kept prefix `[0, 1 MiB)` stays intact.
    for off in (0..1 << 20).step_by(page) {
        // SAFETY: `off` is inside the kept committed prefix `[0, 1 MiB)`.
        assert_eq!(unsafe { region.at(off).as_ptr().read_volatile() }, 0x5C);
    }

    // 3. Regrow below `purged_hwm`: 0 `mprotect`, 0 `MAP_FIXED`, and `Kind::Reuse` on macOS.
    let before_regrow = Meter::now();
    region.ensure(16 << 20).expect("regrow below purged_hwm");
    let regrow_used = Meter::now().since(&before_regrow).expect("same thread");
    assert_eq!(regrow_used.calls(Call::Mprotect).0, 0, "regrow issues 0 mprotect");
    assert_eq!(regrow_used.calls(Call::Mmap).0, 0, "regrow issues 0 mmap");
    #[cfg(target_os = "macos")]
    {
        assert_eq!(regrow_used.calls(Call::Other).0, 1, "regrow below purged_hwm issues one reuse");
        let reuse_calls = snapshot().into_iter().find(|(k, _)| *k == Kind::Reuse).map_or(0, |(_, c)| c.calls);
        assert!(reuse_calls > 0, "Kind::Reuse must be metered in syscalls::snapshot()");
    }
    // Writable and retains new data.
    for off in (1 << 20..16 << 20).step_by(page) {
        // SAFETY: `off` is inside the re-committed prefix owned by this test.
        unsafe { region.at(off).as_ptr().write_volatile(0xA3) };
    }
    // SAFETY: byte was written immediately above.
    assert_eq!(unsafe { region.at(8 << 20).as_ptr().read_volatile() }, 0xA3);

    // 4. Grow past `purged_hwm`, then grow further strictly above `purged_hwm`: 0 reuse syscalls.
    region.ensure(72 << 20).expect("grow past purged_hwm");
    let above_before = Meter::now();
    region.ensure(90 << 20).expect("grow strictly above purged_hwm");
    let above_used = Meter::now().since(&above_before).expect("same thread");
    assert_eq!(above_used.calls(Call::Mprotect).0, 0, "growth above hwm issues 0 mprotect");
    assert_eq!(above_used.calls(Call::Mmap).0, 0, "growth above hwm issues 0 mmap");
    #[cfg(target_os = "macos")]
    assert_eq!(above_used.calls(Call::Other).0, 0, "growth strictly above purged_hwm issues 0 reuse");

    // 5. Sub-granule `keep` rounds up to `page`, not 64 KiB, and sparse regions refuse discard.
    region.discard_after(1).expect("discard to one page");
    assert_eq!(region.committed(), page, "discard_after aligns keep up to page size");
    let mut sparse = Region::reserve_sparse(8 * PAGE, Tag::Other).expect("reserve_sparse");
    assert!(sparse.discard_after(0).is_err(), "a sparse region refuses discard_after");
}

/// `purge_batch` sorts and coalesces adjacent/overlapping ranges into minimal syscalls, ignores
/// empty/sub-page inputs, preserves untouched pages, handles >256-entry batches, and raises
/// `purged_hwm` so macOS reuse tracking stays sound.
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn purge_batch_coalesces_adjacent_ranges() {
    use blaze_meter::{Call, Meter};
    use std::sync::atomic::Ordering;

    let page = crate::page_size();
    let bytes = (8usize << 20).max(320 * page);
    let region = Region::reserve(bytes, Tag::Other).expect("reserve");
    region.ensure(bytes).expect("commit");
    for off in (0..bytes).step_by(page) {
        // SAFETY: `off` is inside the committed prefix owned by this test.
        unsafe { region.at(off).as_ptr().write_volatile(0x3E) };
    }

    // Two disjoint runs (4 pages + 3 pages) supplied unsorted and overlapping, plus empty/sub-page.
    let ranges = [
        2 * page..3 * page,
        0..page,
        page..2 * page,
        2 * page..4 * page,
        12 * page..13 * page,
        10 * page..12 * page,
        5 * page..5 * page,
        6 * page + 100..6 * page + 200,
    ];
    let before = Meter::now();
    // SAFETY: no live references point into the purged ranges; untouched pages lie outside them.
    let given = unsafe { region.purge_batch(&ranges) };
    let used = Meter::now().since(&before).expect("same thread");

    assert_eq!(given, 7 * page, "coalesced bytes without double-counting overlap");
    assert_eq!(used.calls(Call::Mmap).0, 0, "purge_batch issues 0 mmap");
    assert_eq!(used.calls(Call::Mprotect).0, 0, "purge_batch issues 0 mprotect");
    #[cfg(target_os = "macos")]
    assert_eq!(used.calls(Call::Other).0, 2, "6 overlapping/adjacent ranges coalesce to 2 madvise calls");
    #[cfg(target_os = "linux")]
    {
        assert_eq!(used.calls(Call::Other).0, 1, "2 coalesced runs issue 1 process_madvise call");
        assert_eq!(resident(&region, 0, 4 * page), 0, "run 1 dropped");
        assert_eq!(resident(&region, 10 * page, 3 * page), 0, "run 2 dropped");
        assert_eq!(resident(&region, 4 * page, 6 * page), 6, "untouched middle pages stay resident");
    }
    assert!(
        region.purged_hwm.load(Ordering::Acquire) >= 13 * page,
        "purge_batch must raise purged_hwm"
    );

    // Untouched middle pages `[4*page, 10*page)` retain their bytes.
    for p in 4..10 {
        // SAFETY: page p was written above and remains committed. The sub-page
        // input on page 6 rounds inward to an empty range.
        assert_eq!(unsafe { region.at(p * page).as_ptr().read_volatile() }, 0x3E);
    }

    // Reuse purged run and verify it can be written and read back.
    region.reuse(0, 4 * page).expect("reuse run 1");
    // SAFETY: `[0, 4*page)` was reused above and is owned by this test.
    unsafe { region.at(0).as_ptr().write_volatile(0x77) };
    // SAFETY: written immediately above.
    assert_eq!(unsafe { region.at(0).as_ptr().read_volatile() }, 0x77);

    // >256 adjacent single-page ranges coalesce across the stack buffer into one syscall.
    let many: Vec<Range<usize>> = (20..320).map(|p| p * page..(p + 1) * page).collect(); // alloc: test input
    let before_many = Meter::now();
    // SAFETY: pages `20..320` are committed and unreferenced.
    let many_given = unsafe { region.purge_batch(&many) };
    let many_used = Meter::now().since(&before_many).expect("same thread");
    assert_eq!(many_given, 300 * page);
    assert_eq!(many_used.calls(Call::Other).0, 1, "300 adjacent pages coalesce into 1 syscall");
}

#[cfg(any(target_os = "linux", target_os = "macos", windows))]
#[test]
fn purge_batch_counts_each_page_once_across_flushes() {
    let page = crate::page_size();
    let runs = crate::os::EVICT_BATCH + 1;
    let bytes = 2 * runs * page;
    let region = Region::reserve(bytes, Tag::Other).expect("reserve");
    region.ensure(bytes).expect("commit");
    let mut ranges: Vec<Range<usize>> =
        (0..runs).map(|i| 2 * i * page..(2 * i + 1) * page).collect();
    ranges.push(0..page);
    ranges.push(2 * page..5 * page);
    // SAFETY: the mapping is unreferenced throughout and is never touched again.
    let given = unsafe { region.purge_batch(&ranges) };
    assert_eq!(given, (runs + 1) * page);
}

/// `decommit_after` still zeroes bytes on recommit, and regrow issues 0 `mprotect`.
#[test]
fn decommit_after_still_zeroes_bytes() {
    use blaze_meter::{Call, Meter};

    let mut region = Region::reserve(16 << 20, Tag::Other).expect("reserve");
    region.ensure(4 << 20).expect("commit");
    // SAFETY: `[0, 4 MiB)` is committed and exclusively owned by this test.
    unsafe { region.at(0).as_ptr().write_bytes(0xA5, 4 << 20) };

    region.decommit_after(1 << 20).expect("decommit_after");
    assert_eq!(region.committed(), 1 << 20);
    // Kept prefix retains its bytes.
    // SAFETY: the first MiB of this private mapping was initialized above, stays
    // committed, and is only read until this borrow ends before regrowth.
    let kept = unsafe { core::slice::from_raw_parts(region.base().as_ptr(), 1 << 20) };
    assert_eq!(kept.first(), Some(&0xA5));
    assert_eq!(kept.last(), Some(&0xA5));

    let before_regrow = Meter::now();
    region.ensure(4 << 20).expect("recommit");
    let regrow_used = Meter::now().since(&before_regrow).expect("same thread");
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    assert_eq!(regrow_used.calls(Call::Mprotect).0, 0, "recommit after decommit_after issues 0 mprotect");
    let _ = regrow_used;

    // SAFETY: this 3 MiB suffix is one contiguous, freshly zero-filled mapping
    // owned exclusively by the test. No writer overlaps the shared borrow.
    let recommitted = unsafe { core::slice::from_raw_parts(region.at(1 << 20).as_ptr(), 3 << 20) };
    assert!(recommitted.iter().all(|&b| b == 0), "decommit_after must zero-fill on recommit");
}

/// `decommit_zeroed` zeroes interior pages and unaligned edges, using `MADV_DONTNEED` (0
/// `MAP_FIXED`) on Linux.
#[test]
fn decommit_zeroed_zeroes_edges_and_pages() {
    use blaze_meter::{Call, Meter};

    let page = crate::page_size();
    let len = 4 * page;
    let region = Region::reserve(len, Tag::Other).expect("reserve");
    region.ensure(len).expect("commit");
    // SAFETY: one private zero-filled mapping covers len bytes, bounded by the
    // region's isize limit. Only this slice accesses them until the test ends.
    let whole = unsafe { core::slice::from_raw_parts_mut(region.at(0).as_ptr(), len) };
    whole.fill(0xDD);

    let start = 17;
    let end = 3 * page + 19;
    let before = Meter::now();
    // SAFETY: the test exclusively owns this committed private anonymous read/write region.
    unsafe { crate::decommit_zeroed(&mut whole[start..end]) }.expect("decommit_zeroed");
    let used = Meter::now().since(&before).expect("same thread");
    #[cfg(target_os = "linux")]
    {
        assert_eq!(used.calls(Call::Mmap).0, 0, "Linux decommit_zeroed issues 0 MAP_FIXED");
        assert_eq!(used.calls(Call::Other).0, 1, "Linux decommit_zeroed uses MADV_DONTNEED");
    }
    let _ = used;

    assert!(whole[..start].iter().all(|&b| b == 0xDD), "bytes before slice untouched");
    assert!(whole[start..end].iter().all(|&b| b == 0), "slice zeroed");
    assert!(whole[end..].iter().all(|&b| b == 0xDD), "bytes after slice untouched");
}
