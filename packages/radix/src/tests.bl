#![expect(unsafe_code, reason = "Test pools implement the Workers join and exclusivity contract")]

use std::{
    mem::MaybeUninit,
    panic::{AssertUnwindSafe, catch_unwind},
    sync::atomic::{AtomicU64, AtomicUsize, Ordering},
};

use blaze_rng::SplitMix64 as Rng;

use super::{
    Key, MAX_DIGITS, PARALLEL, Plan, Radix, RadixError, SMALL, STACK_COUNTERS, Serial, WIDE,
    Workers, chunk_range, low_word, next_shift, on, pack_32, pack_64, plan, set_ambient,
    signed_32, signed_64, sort, sort_by_key, sort_copy_by_key, sort_copy_by_key_in, sort_pairs,
};

/// Says it has `self.0` threads and runs the jobs in turn: the parallel path on one thread.
struct Pretend(usize);

// SAFETY: as `Serial`'s.
unsafe impl Workers for Pretend {
    fn threads(&self) -> usize {
        self.0
    }

    fn run(&self, jobs: usize, job: &(dyn Fn(usize) + Sync)) {
        (0..jobs).for_each(job);
    }
}

/// `self.0` threads, each taking the next job until none is left.
struct Threads(usize);

// SAFETY: each fetch_add returns a distinct index even including one final
// out-of-range fetch per thread. The scope publishes the inputs and joins
// every worker on both normal return and unwind.
unsafe impl Workers for Threads {
    fn threads(&self) -> usize {
        self.0
    }

    fn run(&self, jobs: usize, job: &(dyn Fn(usize) + Sync)) {
        assert!(self.0 > 0 && jobs <= usize::MAX - self.0, "invalid radix job count");
        let next = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            for _ in 0..self.0 {
                scope.spawn(|| {
                    loop {
                        let at = next.fetch_add(1, Ordering::Relaxed);
                        if at >= jobs {
                            break;
                        }
                        job(at);
                    }
                });
            }
        });
    }
}

/// The shapes of input a sort meets: random, few distinct keys (where stability shows), only
/// some high bits set (skipped low digits), constant, in order, reversed, nearly in order.
fn keys(rng: &mut Rng, n: usize, shape: u64) -> Vec<u64> {
    let Ok(limit) = u64::try_from(n) else {
        panic!("test length exceeds u64");
    };
    let mut keys: Vec<u64> = match shape {
        0 => (0..n).map(|_| rng.next_u64()).collect(),
        1 => (0..n).map(|_| rng.below(7)).collect(),
        2 => (0..n).map(|_| rng.below(1 << 12) << 40).collect(),
        3 => vec![rng.next_u64(); n],
        4 => (0..limit).map(|it| it * 3).collect(),
        5 => (0..limit).rev().collect(),
        6 => (0..n).map(|_| rng.below(1 << 20) | (rng.below(4) << 62)).collect(),
        _ => {
            let mut it: Vec<u64> = (0..limit).collect();
            for _ in 0..(n / 50 + 1).min(n) {
                let (Ok(a), Ok(b)) =
                    (usize::try_from(rng.below(limit)), usize::try_from(rng.below(limit)))
                else {
                    panic!("swap index exceeds usize");
                };
                it.swap(a, b);
            }
            it
        }
    };
    keys.truncate(n);
    keys
}

const SHAPES: u64 = 8;

fn sizes() -> Vec<usize> {
    let mut sizes: Vec<usize> = (0..=2 * SMALL + 3).collect();
    sizes.extend([200, 1000, 4097, WIDE - 1, WIDE, WIDE + 17]);
    sizes
}

fn pairs_of(keys: &[u64]) -> Vec<(u64, u32)> {
    keys.iter()
        .enumerate()
        .map(|(at, &key)| {
            let Ok(index) = u32::try_from(at) else {
                panic!("test index {at} exceeds u32");
            };
            (key, index)
        })
        .collect()
}

fn stable(pairs: &[(u64, u32)]) -> Vec<(u64, u32)> {
    let mut it = pairs.to_vec();
    it.sort_by_key(|it| it.0);
    it
}

#[test]
fn pairs_sort_as_the_standard_stable_sort() {
    let mut rng = Rng::new(1);
    for n in sizes() {
        for shape in 0..SHAPES {
            let pairs = pairs_of(&keys(&mut rng, n, shape));
            let mut got = pairs.clone();
            if let Err(error) = sort_pairs(&mut got) {
                panic!("radix sort: {error:?}");
            }
            assert_eq!(got, stable(&pairs), "n {n}, shape {shape}");
        }
    }
}

#[test]
fn digits_zero_extend_and_keep_the_low_word_after_shifting() {
    assert_eq!(u8::MAX.digit(0, usize::MAX), 255);
    assert_eq!(u128::MAX.digit(0, usize::MAX), usize::MAX);
    assert_eq!((1u128 << usize::BITS).digit(0, usize::MAX), 0);
    assert_eq!((1u128 << usize::BITS).digit(1, usize::MAX), 1usize << (usize::BITS - 1));
    assert_eq!(0x1234_5678u32.digit(8, 0xF0F), 0x406);
}

#[test]
fn keys_of_every_width_sort_as_the_standard_sort() {
    fn check<T: Key + core::fmt::Debug>(
        wide: &[u64],
        shape: u64,
        convert: impl Fn(u64) -> T,
    ) {
        let mut got: Vec<T> = wide.iter().copied().map(convert).collect();
        let mut want = got.clone();
        want.sort_unstable();
        if let Err(error) = sort(&mut got) {
            panic!("radix sort: {error:?}");
        }
        assert_eq!(got, want, "{} n {}, shape {shape}", core::any::type_name::<T>(), wide.len());
    }

    let mut rng = Rng::new(2);
    for n in sizes() {
        for shape in 0..SHAPES {
            let wide = keys(&mut rng, n, shape);
            check(&wide, shape, |x| x.to_le_bytes()[0]);
            check(&wide, shape, |x| {
                let [a, b, ..] = x.to_le_bytes();
                u16::from_le_bytes([a, b])
            });
            check(&wide, shape, |x| {
                let [a, b, c, d, ..] = x.to_le_bytes();
                u32::from_le_bytes([a, b, c, d])
            });
            check(&wide, shape, |x| x);
            check(&wide, shape, |x| low_word(x.to_le_bytes()));
            check(&wide, shape, |x| u128::from(x) << 64 | u128::from(x.rotate_left(17)));
        }
    }
}

#[test]
fn sort_by_key_moves_owned_items_stably_and_keys_each_once() {
    let mut rng = Rng::new(3);
    for n in [0, 1, 2, 5, SMALL, SMALL + 1, 1000, WIDE + 3] {
        for shape in 0..SHAPES {
            let items: Vec<(u64, String)> = keys(&mut rng, n, shape)
                .into_iter()
                .enumerate()
                .map(|(at, key)| (key, format!("item {at}")))
                .collect();
            let mut want = items.clone();
            want.sort_by_key(|it| it.0);
            let mut got = items;
            let calls = AtomicUsize::new(0);
            sort_by_key(&mut got, |it| {
                calls.fetch_add(1, Ordering::Relaxed);
                it.0
            });
            assert_eq!(got, want, "n {n}, shape {shape}");
            assert_eq!(calls.into_inner(), n, "one key per item");
        }
    }
}

#[test]
fn cached_keys_visit_each_zst_and_order_signed_extremes() {
    let mut calls = 0usize;
    let mut units = [(); SMALL + 1];
    if let Err(error) = Radix::SERIAL.sort_by_key(&mut units, |_| {
        calls += 1;
        calls
    }) {
        panic!("zero-sized items: {error:?}");
    }
    assert_eq!(calls, units.len());

    let mut keys = [0i64; SMALL + 2];
    keys[0] = i64::MAX;
    keys[SMALL + 1] = i64::MIN;
    if let Err(error) = Radix::SERIAL.sort_by_key(&mut keys, |&key| signed_64(key)) {
        panic!("signed keys: {error:?}");
    }
    assert_eq!(keys[0], i64::MIN);
    assert!(keys[1..=SMALL].iter().all(|&key| key == 0));
    assert_eq!(keys[SMALL + 1], i64::MAX);
}

#[test]
fn copy_by_key_sorts_by_a_packed_tuple() {
    let mut rng = Rng::new(4);
    for n in [3, 100, 5000] {
        let items: Vec<(u32, i32, u16)> = (0..n)
            .map(|_| {
                let Ok(group) = u32::try_from(rng.below(5)) else {
                    panic!("group index exceeds u32");
                };
                let [a, b, c, d, ..] = rng.next_u64().to_le_bytes();
                let [e, f, ..] = rng.next_u64().to_le_bytes();
                (group, i32::from_le_bytes([a, b, c, d]) % 9, u16::from_le_bytes([e, f]))
            })
            .collect();
        let mut want = items.clone();
        want.sort_by_key(|it| (it.0, it.1));
        let mut got = items;
        sort_copy_by_key(&mut got, |it| pack_32(it.0, signed_32(it.1)));
        assert_eq!(got, want, "n {n}");
    }
}

#[test]
fn the_parallel_path_is_the_same_on_any_thread_count() {
    let mut rng = Rng::new(5);
    for n in [PARALLEL, PARALLEL + 12_345, 250_000] {
        for shape in [0, 1, 2, 5, 6, 7] {
            let pairs = pairs_of(&keys(&mut rng, n, shape));
            let want = stable(&pairs);
            let pools: [&dyn Workers; 5] =
                [&Pretend(2), &Pretend(7), &Pretend(64), &Threads(3), &Threads(8)];
            for workers in pools {
                let mut got = pairs.clone();
                if let Err(error) = on(workers).sort_pairs(&mut got) {
                    panic!("radix sort: {error:?}");
                }
                assert_eq!(got, want, "n {n}, shape {shape}, {} threads", workers.threads());
            }
            let mut got: Vec<u64> = pairs.iter().map(|it| it.0).collect();
            if let Err(error) = on(&Threads(4)).sort(&mut got) {
                panic!("radix sort: {error:?}");
            }
            assert!(
                got.iter().copied().eq(want.iter().map(|it| it.0)),
                "keys, n {n}, shape {shape}"
            );
        }
    }
    let mut got = vec![7u32; PARALLEL];
    if let Err(error) = on(&Threads(4)).sort(&mut got) {
        panic!("radix sort: {error:?}");
    }
    assert!(got.iter().all(|&it| it == 7));
}

#[test]
fn one_thread_takes_the_serial_path_from_parallel_sizes() {
    let mut rng = Rng::new(6);
    let pairs = pairs_of(&keys(&mut rng, PARALLEL + 1, 0));
    let mut got = pairs.clone();
    if let Err(error) = on(&Serial).sort_pairs(&mut got) {
        panic!("radix sort: {error:?}");
    }
    assert_eq!(got, stable(&pairs));
}

#[test]
fn a_key_with_seventeen_varying_bytes_orders_the_high_byte_last() {
    #[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
    struct Wide(u8, u128);

    impl Key for Wide {
        const BITS: u32 = 136;
        const ZERO: Self = Self(0, 0);

        fn and(self, rhs: Self) -> Self {
            Self(self.0 & rhs.0, self.1 & rhs.1)
        }
        fn or(self, rhs: Self) -> Self {
            Self(self.0 | rhs.0, self.1 | rhs.1)
        }
        fn xor(self, rhs: Self) -> Self {
            Self(self.0 ^ rhs.0, self.1 ^ rhs.1)
        }
        fn digit(self, shift: u32, mask: usize) -> usize {
            if shift >= 128 {
                return (usize::from(self.0) >> (shift - 128)) & mask;
            }
            let low = low_word((self.1 >> shift).to_le_bytes());
            let high = usize::from(self.0).checked_shl(128 - shift).unwrap_or(0);
            (low | high) & mask
        }
    }

    let mut keys = [Wide(0, u128::MAX); SMALL + 2];
    keys[0] = Wide(1, 0);
    keys[1] = Wide::ZERO;
    if let Err(error) = Radix::SERIAL.sort(&mut keys) {
        panic!("radix sort: {error:?}");
    }
    assert!(keys.windows(2).all(|pair| pair[0] <= pair[1]));
    assert_eq!(keys[0], Wide::ZERO);
    assert_eq!(keys[SMALL + 1], Wide(1, 0));
}

#[test]
fn a_partial_digit_at_the_maximum_key_width_terminates() {
    for bits in [8u32, 11] {
        let last = ((u32::MAX - 1) / bits) * bits;
        assert_eq!(next_shift(last - bits, bits), last);
        assert_eq!(next_shift(last, bits), u32::MAX);
    }
}

#[test]
fn rounded_chunks_cover_a_maximal_zst_slice() {
    let n = usize::MAX;
    let chunk = n / 2 + n % 2;
    assert_eq!(chunk_range(n, chunk, 0), 0..chunk);
    assert_eq!(chunk_range(n, chunk, 1), chunk..n);
}

#[test]
fn a_pool_failure_during_copy_back_preserves_the_permutation() {
    struct FailCopy(AtomicUsize);

    // SAFETY: jobs run serially once each on success. No job is running
    // when the pool itself fails between jobs.
    unsafe impl Workers for FailCopy {
        fn threads(&self) -> usize {
            2
        }

        fn run(&self, jobs: usize, job: &(dyn Fn(usize) + Sync)) {
            // Survey, count, scatter, then copy back.
            if jobs > 0 && self.0.fetch_add(1, Ordering::Relaxed) == 3 {
                job(0);
                panic!("pool failed to start the second copy");
            }
            (0..jobs).for_each(job);
        }
    }

    let mut items = vec![1u8; PARALLEL];
    items[PARALLEL / 2..].fill(0);
    let pool = FailCopy(AtomicUsize::new(0));
    let result = catch_unwind(AssertUnwindSafe(|| on(&pool).sort(&mut items)));
    assert!(result.is_err());
    assert_eq!(items.iter().filter(|&&item| item == 1).count(), PARALLEL / 2);
}

#[test]
fn a_pool_that_catches_panics_cannot_publish_partial_scratch() {
    struct Catching;

    // SAFETY: each job runs once in turn and completes or unwinds before return.
    unsafe impl Workers for Catching {
        fn threads(&self) -> usize {
            2
        }

        fn run(&self, jobs: usize, job: &(dyn Fn(usize) + Sync)) {
            for at in 0..jobs {
                let _ = catch_unwind(AssertUnwindSafe(|| job(at)));
            }
        }
    }

    // First survey, then count, then scatter. The one varying bit takes one pass.
    for fail in [1, PARALLEL + 1, 2 * PARALLEL + 1] {
        let calls = AtomicUsize::new(0);
        let mut items = vec![MaybeUninit::<u32>::uninit(); PARALLEL];
        let mut scratch = Vec::new();
        let result = on(&Catching).sort_copy_by_key_in(
            &mut items,
            |_| {
                let call = calls.fetch_add(1, Ordering::Relaxed);
                assert_ne!(call, fail);
                call & 1
            },
            &mut scratch,
        );
        assert!(matches!(
            result,
            Err(RadixError::IncompleteSurvey | RadixError::IncompleteCount | RadixError::IncompleteScatter)
        ));
        assert!(scratch.is_empty());
    }
}

static ASKED: AtomicUsize = AtomicUsize::new(0);

fn three_threads(with: &mut dyn FnMut(&dyn Workers)) -> bool {
    ASKED.fetch_add(1, Ordering::Relaxed);
    with(&Threads(3));
    true
}

/// The only test that sorts [`PARALLEL`] elements without `on`, so the count is its own.
#[test]
fn a_large_sort_runs_on_the_ambient_workers() {
    set_ambient(three_threads);
    let pairs = pairs_of(&keys(&mut Rng::new(8), PARALLEL + 5, 0));
    let mut got = pairs.clone();
    if let Err(error) = sort_pairs(&mut got) {
        panic!("radix sort: {error:?}");
    }
    assert_eq!(got, stable(&pairs));
    assert_eq!(ASKED.load(Ordering::Relaxed), 1);
    let mut small = pairs[..PARALLEL - 1].to_vec();
    if let Err(error) = sort_pairs(&mut small) {
        panic!("radix sort: {error:?}");
    }
    assert_eq!(small, stable(&pairs[..PARALLEL - 1]));
    assert_eq!(ASKED.load(Ordering::Relaxed), 1, "below PARALLEL no hook is asked");
}

#[test]
fn digits_every_key_shares_are_skipped() {
    let shifts = |plan: Plan| plan.shifts().copied().collect::<Vec<_>>();
    let all = usize::MAX;
    assert_eq!(shifts(plan(0u64, 1000, all)), Vec::<u32>::new());
    assert_eq!(shifts(plan(0xFFu64 << 40, 1000, all)), [40]);
    assert_eq!(shifts(plan(0x1_0000_0001u64, 1000, all)), [0, 32]);
    assert_eq!(shifts(plan(u32::MAX, 1000, all)), [0, 8, 16, 24], "8 bits below WIDE");
    assert_eq!(shifts(plan(u32::MAX, WIDE, all)), [0, 11, 22], "11 bits from WIDE, a pass fewer");
    assert_eq!(shifts(plan(0xFFFFu32, WIDE, all)), [0, 8], "two passes of 8 bits, as many of 11");
    assert_eq!(plan(u64::MAX, WIDE, all).len, 6);
    assert_eq!(plan(u128::MAX, 10, all).len, 16);
    assert_eq!(plan(u128::MAX, WIDE, all).len, 12);
}

#[test]
fn the_stack_counters_hold_every_plan_they_are_given() {
    assert_eq!(plan(u64::MAX, WIDE, STACK_COUNTERS).len, 6, "a u64's 11-bit plan fits");
    assert_eq!(plan(u128::MAX, WIDE, STACK_COUNTERS).mask, 255, "a u128's 12 wide passes don't");
    assert_eq!(plan(u128::MAX, WIDE, STACK_COUNTERS).len, 16);
    assert!((MAX_DIGITS + 1) * 256 <= STACK_COUNTERS);
}

#[test]
fn sorting_in_a_given_scratch_is_the_same_sort() {
    let mut rng = Rng::new(9);
    let mut scratch = Vec::new();
    for n in sizes() {
        for shape in 0..SHAPES {
            let pairs = pairs_of(&keys(&mut rng, n, shape));
            let want = stable(&pairs);
            let mut got = pairs.clone();
            sort_copy_by_key_in(&mut got, |it| it.0, &mut scratch);
            assert_eq!(got, want, "n {n}, shape {shape}");
        }
    }
    let Ok(width) = u32::try_from(WIDE) else {
        panic!("test width exceeds u32");
    };
    let wide: Vec<(u128, u32)> = (0..width + 7)
        .map(|at| (pack_64(rng.next_u64(), rng.next_u64()), at))
        .collect();
    let mut want = wide.clone();
    want.sort_by_key(|it| it.0);
    let mut got = wide;
    let mut wide_scratch = Vec::new();
    sort_copy_by_key_in(&mut got, |it| it.0, &mut wide_scratch);
    assert_eq!(got, want, "u128 keys from WIDE take 8-bit digits on the stack");
}

/// A scratch left longer than the next sort, from the serial or the parallel path, is reused
/// by both.
#[test]
fn a_reused_scratch_sorts_the_same_on_workers() {
    let mut rng = Rng::new(12);
    let mut scratch = Vec::new();
    for n in [PARALLEL + 777, 5000, PARALLEL, SMALL + 1] {
        for shape in [0, 1, 6] {
            let pairs = pairs_of(&keys(&mut rng, n, shape));
            let want = stable(&pairs);
            let pools: [&dyn Workers; 3] = [&Serial, &Pretend(5), &Threads(4)];
            for workers in pools {
                let mut got = pairs.clone();
                if let Err(error) =
                    on(workers).sort_copy_by_key_in(&mut got, |it| it.0, &mut scratch)
                {
                    panic!("radix sort: {error:?}");
                }
                assert_eq!(got, want, "n {n}, shape {shape}, {} threads", workers.threads());
            }
        }
    }
}

#[global_allocator]
static ALLOC: blaze_alloc_count::Counting = blaze_alloc_count::Counting;

#[test]
fn a_sort_in_a_scratch_with_room_allocates_nothing() {
    let mut rng = Rng::new(10);
    for n in [SMALL + 1, 5000, WIDE + 3] {
        let items: Vec<u64> = keys(&mut rng, n, 0);
        let mut scratch = Vec::with_capacity(n);
        let mut got = items.clone();
        let ((), used) =
            blaze_alloc_count::measure(|| sort_copy_by_key_in(&mut got, |it| *it, &mut scratch));
        assert_eq!(used.allocations, 0, "n {n}");
        let mut want = items;
        want.sort();
        assert_eq!(got, want, "n {n}");
    }
}

#[test]
fn order_helpers_keep_order() {
    let mut rng = Rng::new(7);
    for _ in 0..10_000 {
        let (x, y) = (rng.next_u64(), rng.next_u64());
        let (a, b) = (i64::from_ne_bytes(x.to_ne_bytes()), i64::from_ne_bytes(y.to_ne_bytes()));
        assert_eq!(a.cmp(&b), signed_64(a).cmp(&signed_64(b)));
        let low = |value: u64| {
            let [a, b, c, d, ..] = value.to_le_bytes();
            i32::from_le_bytes([a, b, c, d])
        };
        let (c, d) = (low(x), low(y));
        assert_eq!(c.cmp(&d), signed_32(c).cmp(&signed_32(d)));
        let (c, d) = (u32::from_ne_bytes(c.to_ne_bytes()), u32::from_ne_bytes(d.to_ne_bytes()));
        let (Ok(e), Ok(f)) = (u32::try_from(rng.below(3)), u32::try_from(rng.below(3))) else {
            panic!("group index exceeds u32");
        };
        assert_eq!((e, c).cmp(&(f, d)), pack_32(e, c).cmp(&pack_32(f, d)));
        let (g, h) = (rng.below(3), rng.below(3));
        assert_eq!((g, x).cmp(&(h, y)), pack_64(g, x).cmp(&pack_64(h, y)));
    }
    for edge in [i64::MIN, -1, 0, 1, i64::MAX] {
        assert!(signed_64(edge) <= signed_64(i64::MAX) && signed_64(edge) >= signed_64(i64::MIN));
    }
}

/// A key that changes as it is read can fail a scatter. Even then the input
/// must remain a permutation.
#[test]
fn a_key_that_changes_between_reads_preserves_the_permutation() {
    let cases: [(usize, &dyn Workers); 3] =
        [(5000, &Serial), (PARALLEL + 1, &Serial), (PARALLEL + 1, &Pretend(4))];
    for (n, workers) in cases {
        let Ok(limit) = u64::try_from(n) else {
            panic!("test length exceeds u64");
        };
        let items: Vec<u64> = (0..limit).rev().collect();
        let calls = AtomicU64::new(0);
        let mut got = items.clone();
        let result = on(workers).sort_copy_by_key(&mut got, |it| {
            *it ^ (calls.fetch_add(1, Ordering::Relaxed) & 0x0F0F)
        });
        assert!(matches!(result, Ok(()) | Err(RadixError::IncompleteScatter)));
        got.sort_unstable();
        let mut want = items;
        want.sort_unstable();
        assert_eq!(got, want, "n {n}, {} threads", workers.threads());
    }
}
