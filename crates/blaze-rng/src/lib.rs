//! A seeded SplitMix64 (Steele, Lea and Flood, "Fast splittable pseudorandom number
//! generators", 2014): the same numbers from one seed on every machine, for tests, simulations
//! and jitter. Not for keys or anything an attacker may predict.
//!
//! The one copy: `blaze_ids::rng` re-exports it, and `blaze-core`'s simulator and
//! `blaze-check`'s random schedules use it directly. It is its own crate, with no dependencies,
//! because both of those sit below `blaze-ids` (`blaze-core` stays below `blake3`, and
//! `blaze-ids` checks its lock-free code with `blaze-check`).

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
// The core module is marked `#![blaze::sans_io]`, not the crate root: a tool attribute on the
// crate root makes `#[macro_export]` macros macro-expanded, which rustc forbids naming by
// `$crate::` path (agents/annoyances/crate-root-tool-attribute-hides-macros.json).
#![deny(blaze::sans_io_core, blaze::std_use, blaze::implicit_allocator, blaze::process_static)]
#![forbid(unsafe_code)]

// The tests use growable buffers.
#[cfg(test)]
extern crate std;

mod rng {
    #![blaze::sans_io]

    /// The Weyl increment, `2^64 / φ` rounded to odd.
    pub const GAMMA: u64 = 0x9e37_79b9_7f4a_7c15;

    /// SplitMix64's finalizer: a bijection on `u64` that spreads every input bit over the output.
    #[inline]
    pub const fn mix(z: u64) -> u64 {
        let z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// One SplitMix64 stream: its state is the seed plus `GAMMA` once per draw.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct SplitMix64(u64);

impl SplitMix64 {
    pub const fn new(seed: u64) -> SplitMix64 {
        SplitMix64(seed)
    }

    /// The state, which [`SplitMix64::new`] of it continues from.
    pub const fn state(&self) -> u64 {
        self.0
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(GAMMA);
        mix(self.0)
    }

    /// The high half of a draw, the better mixed one.
    #[inline]
    pub fn next_u32(&mut self) -> u32 {
        let [_, _, _, _, a, b, c, d] = self.next_u64().to_le_bytes();
        u32::from_le_bytes([a, b, c, d])
    }

    /// Uniform below `n` by rejection sampling. A zero bound consumes one draw and returns 0.
    #[inline]
    pub fn below(&mut self, n: u64) -> u64 {
        let mut draw = self.next_u64();
        if n == 0 {
            return 0;
        }
        // Skip the first 2^64 mod n values so each residue has equally many representatives.
        if draw < n {
            let threshold = n.wrapping_neg() % n;
            while draw < threshold {
                draw = self.next_u64();
            }
        }
        draw % n
    }

    /// [`SplitMix64::below`] for an index into something `len` long.
    #[inline]
    pub fn index(&mut self, len: usize) -> usize {
        // Zero-extend the pointer-sized bound on 16-, 32- and 64-bit targets.
        let mut bound = [0; 8];
        for (dst, src) in bound.iter_mut().zip(len.to_le_bytes()) {
            *dst = src;
        }
        // The draw is below len (or zero), so any higher bytes are zero.
        let draw = self.below(u64::from_le_bytes(bound));
        let mut index = 0usize.to_le_bytes();
        for (dst, src) in index.iter_mut().zip(draw.to_le_bytes()) {
            *dst = src;
        }
        usize::from_le_bytes(index)
    }

    /// In `start..end`, or `start` when the range is empty.
    #[inline]
    pub fn range(&mut self, range: core::ops::Range<u64>) -> u64 {
        range.start + self.below(range.end.saturating_sub(range.start))
    }

    /// True once in `n` draws on average; never when `n` is 0.
    #[inline]
    pub fn one_in(&mut self, n: u64) -> bool {
        n != 0 && self.below(n) == 0
    }

    /// True with probability `p`: never at `p <= 0` and always at `p >= 1`, neither drawing.
    #[inline]
    pub fn chance(&mut self, p: f64) -> bool {
        if p <= 0.0 {
            false
        } else if p >= 1.0 {
            true
        } else {
            self.unit_f64() < p
        }
    }

    /// The low bit of a draw.
    #[inline]
    pub fn coin(&mut self) -> bool {
        self.next_u64() & 1 == 1
    }

    /// Uniform in `[0, 1)`, from the high 53 bits of a draw.
    #[inline]
    pub fn unit_f64(&mut self) -> f64 {
        // Scale the upper 32 and next 21 bits separately. Their sum fits exactly
        // in the 53-bit significand, including the draw just below 1.
        let [a, b, c, d, e, f, g, h] = self.next_u64().to_le_bytes();
        let hi = u32::from_le_bytes([e, f, g, h]);
        let lo = u32::from_le_bytes([a, b, c, d]) >> 11;
        f64::from(hi) * (1.0 / 4_294_967_296.0) + f64::from(lo) * (1.0 / 9_007_199_254_740_992.0)
    }

    /// One of `items`, `None` when it is empty.
    #[inline]
    pub fn pick<'a, T>(&mut self, items: &'a [T]) -> Option<&'a T> {
        if items.is_empty() { None } else { items.get(self.index(items.len())) }
    }

    /// `out` filled with draws, each little-endian, the last cut to fit.
    pub fn fill(&mut self, out: &mut [u8]) {
        for chunk in out.chunks_mut(8) {
            for (dest, byte) in chunk.iter_mut().zip(self.next_u64().to_le_bytes()) {
                *dest = byte;
            }
        }
    }

    /// `items` in an order of the seed's (Fisher-Yates, from the back).
    pub fn shuffle<T>(&mut self, items: &mut [T]) {
        let mut remaining = items;
        while let Some((last, prefix)) = remaining.split_last_mut() {
            if prefix.is_empty() {
                break;
            }
            // Selecting the last element is the identity permutation.
            if let Some(other) = prefix.get_mut(self.index(prefix.len() + 1)) {
                core::mem::swap(last, other);
            }
            remaining = prefix;
        }
    }

    /// Which arm [`choose!`] takes: the position in `open` of one of its `true`s, each as
    /// likely; `None` when there is none.
    pub fn arm(&mut self, open: &[bool]) -> Option<usize> {
        let at = self.index(open.iter().filter(|it| **it).count());
        open.iter().enumerate().filter(|(_, it)| **it).nth(at).map(|(arm, _)| arm)
    }
}
}

pub use rng::{GAMMA, SplitMix64, mix};

/// One of the arms, evaluated, drawn from `rng` (a [`SplitMix64`]): each arm whose condition
/// holds is as likely as the others. `if cond => arm` gives an arm a condition; an arm without
/// one always can be taken. An arm that is an `if` expression goes in braces.
///
/// The list is all the bookkeeping: no count beside it and no number on an arm, so two
/// changes that each add an arm merge without renumbering. With an unconditional arm this returns its
/// arm type `T`. With only guarded arms this returns `Option<T>`, with `None` when all are closed.
///
/// It is for other crates: its rules call each other through `$crate::choose!`, which rustc
/// refuses where the call is inside blaze-rng (`macro_expanded_macro_exports_accessed_by_absolute_paths`:
/// the crate-root `#![blaze::sans_io]` makes the crate's exported macros count as
/// macro-expanded; annoyance crate-root-tool-attribute-hides-macros), and the recursion cannot go, since one matcher cannot tell an `if` arm from an `if`
/// expression. Its test is tests/choose.rs.
#[macro_export]
macro_rules! choose {
    // Keep the first unconditional arm as the final expression, retaining its slot
    // in the draw order. With only guards, wrap each result and use None instead.
    (@arms $rng:expr; []; [$($open:expr),+]; [$([$arm:expr]),+];) => {
        $crate::choose!(@arms $rng; [::core::option::Option::None]; [$($open),+];
            [$([::core::option::Option::Some($arm)]),+];)
    };
    (@arms $rng:expr; [$default:expr]; [$($open:expr),+]; [$([$($arm:expr)?]),+];) => {
        'chosen: {
            let open = [$($open),+];
            let _selection = $rng.arm(&open);
            let mut arms = 0usize..;
            $(
                let _position = arms.next();
                $(
                    if _position == _selection {
                        break 'chosen $arm;
                    }
                )?
            )+
            break 'chosen $default;
        }
    };
    (@arms $rng:expr; $default:tt; [$($open:expr),*]; [$($arm:tt),*];
        if $can:expr => $next:expr $(, $($rest:tt)*)?) => {
        $crate::choose!(@arms $rng; $default; [$($open,)* $can]; [$($arm,)* [$next]]; $($($rest)*)?)
    };
    (@arms $rng:expr; []; [$($open:expr),*]; [$($arm:tt),*]; $next:expr $(, $($rest:tt)*)?) => {
        $crate::choose!(@arms $rng; [$next]; [$($open,)* true]; [$($arm,)* []]; $($($rest)*)?)
    };
    (@arms $rng:expr; $default:tt; [$($open:expr),*]; [$($arm:tt),*]; $next:expr $(, $($rest:tt)*)?) => {
        $crate::choose!(@arms $rng; $default; [$($open,)* true]; [$($arm,)* [$next]]; $($($rest)*)?)
    };
    ($rng:expr; $($arms:tt)+) => {
        $crate::choose!(@arms $rng; []; []; []; $($arms)+)
    };
}

#[cfg(test)]
mod tests {
    use std::{vec, vec::Vec};

    use blaze_sim::Config;

    use super::*;

    /// The reference: a copy of the loop every crate carried before this module.
    fn reference(state: &mut u64) -> u64 {
        *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = *state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// Simulator-style draws with an independent full-width sampling calculation.
    struct Kept(u64);

    impl Kept {
        fn next_u64(&mut self) -> u64 {
            reference(&mut self.0)
        }

        fn below(&mut self, n: u64) -> u64 {
            if n == 0 {
                self.next_u64();
                return 0;
            }
            let threshold = (1u128 << 64) % u128::from(n);
            loop {
                let draw = self.next_u64();
                if u128::from(draw) >= threshold {
                    return draw % n;
                }
            }
        }

        fn one_in(&mut self, n: u32) -> bool {
            n != 0 && self.below(u64::from(n)) == 0
        }

        fn shuffle<T>(&mut self, items: &mut [T]) {
            for at in (1..items.len()).rev() {
                let other = self.below(at as u64 + 1) as usize;
                items.swap(at, other);
            }
        }
    }

    #[test]
    fn known_outputs_from_zero() {
        let mut rng = SplitMix64::new(0);
        assert_eq!(rng.next_u64(), 0xe220_a839_7b1d_cdaf);
        assert_eq!(rng.next_u64(), 0x6e78_9e6a_a1b9_65f4);
        assert_eq!(rng.next_u64(), 0x06c4_5d18_8009_454f);
    }

    #[test]
    fn one_seed_one_stream() {
        let draws = |seed| {
            (0..8).scan(SplitMix64::new(seed), |rng, _| Some(rng.next_u64())).collect::<Vec<_>>()
        };
        assert_eq!(draws(7), draws(7));
        assert_ne!(draws(7), draws(8));
    }

    #[test]
    fn rejection_consumes_only_the_incomplete_prefix() {
        // The first draw is mix(0), the second is the first known output from seed zero.
        for n in [3, (1u64 << 63) + 1, u64::MAX] {
            let mut rng = SplitMix64::new(GAMMA.wrapping_neg());
            assert_eq!(rng.below(n), 0xe220_a839_7b1d_cdafu64 % n);
            assert_eq!(rng.state(), GAMMA);
        }
        for n in [0, 1, 1u64 << 63] {
            let mut rng = SplitMix64::new(GAMMA.wrapping_neg());
            assert_eq!(rng.below(n), 0);
            assert_eq!(rng.state(), 0);
        }
    }

    #[test]
    fn bounded_draws_stay_in_bounds() {
        let mut rng = SplitMix64::new(1);
        assert!((0..1000).all(|_| rng.below(3) < 3));
        assert_eq!(rng.below(0), 0);
        assert!((0..1000).all(|_| (10..13).contains(&rng.range(10..13))));
        assert_eq!(rng.range(5..5), 5);
        assert!(!(0..1000).any(|_| rng.one_in(0)));
        assert!((0..1000).all(|_| rng.one_in(1)));
        assert!((0..1000).all(|_| (0.0..1.0).contains(&rng.unit_f64())));
        let before = rng.state();
        assert!(!rng.chance(0.0) && !rng.chance(-1.0) && rng.chance(1.0) && rng.chance(2.0));
        assert_eq!(rng.state(), before, "the certain cases draw nothing");
        let hits = (0..10_000).filter(|_| rng.chance(0.25)).count();
        assert!((2000..3000).contains(&hits), "{hits} of 10000 at 0.25");
        assert_eq!(rng.pick::<u8>(&[]), None);
        assert_eq!(rng.pick(&[9]), Some(&9));
    }

    // `choose!`'s test is tests/choose.rs: an exported macro that calls itself through
    // `$crate::choose!` is refused inside its own crate (see the macro).

    #[test]
    fn shuffle_permutes() {
        let mut items: Vec<u32> = (0..100).collect();
        SplitMix64::new(3).shuffle(&mut items);
        assert_ne!(items, (0..100).collect::<Vec<_>>());
        items.sort_unstable();
        assert_eq!(items, (0..100).collect::<Vec<_>>());
    }

    #[test]
    fn draws_allocate_nothing() {
        let mut rng = SplitMix64::new(5);
        let mut out = [0u8; 37];
        let mut items = [1, 2, 3, 4, 5];
        blaze_alloc_count::assert_at_most(0, "SplitMix64 draws", || {
            rng.next_u64();
            rng.below(17);
            rng.fill(&mut out);
            rng.shuffle(&mut items);
        });
    }

    #[test]
    fn matches_the_reference() {
        blaze_sim::check(Config::DEFAULT, |tape| {
            let seed: u64 = tape.int("seed");
            let n: u64 = tape.int("n");
            let len: usize = tape.int_in(0..=39, "len");
            let mut state = seed;
            let mut rng = SplitMix64::new(seed);
            for _ in 0..16 {
                assert_eq!(rng.next_u64(), reference(&mut state));
            }
            let mut expected_rng = Kept(state);
            assert_eq!(rng.below(n), expected_rng.below(n));
            state = expected_rng.0;
            assert_eq!(rng.next_u32(), (reference(&mut state) >> 32) as u32);
            let unit = (reference(&mut state) >> 11) as f64 * (1.0 / (1u64 << 53) as f64);
            assert_eq!(rng.unit_f64().to_bits(), unit.to_bits());
            assert_eq!(rng.state(), state);
            assert_eq!(mix(seed), reference(&mut seed.wrapping_sub(GAMMA)));

            let mut bytes = vec![0u8; len];
            rng.fill(&mut bytes);
            let mut expected = Vec::new();
            while expected.len() < len {
                expected.extend_from_slice(&reference(&mut state).to_le_bytes());
            }
            expected.truncate(len);
            assert_eq!(bytes, expected);
        });
    }

    /// Simulator and model checker operations consume the same draws as the reference.
    #[test]
    fn matches_the_kept_copy() {
        blaze_sim::check(Config::DEFAULT, |tape| {
            let seed: u64 = tape.int("seed");
            let bounds: Vec<u64> =
                tape.vec(0..=31, "bounds", |tape| tape.int_in(1..=(1 << 40) - 1, "bound"));
            let ones: Vec<u32> = tape.vec(0..=31, "ones", |tape| tape.int_in(0..=7, "one in"));
            let len: usize = tape.int_in(0..=63, "len");
            let (mut new, mut old) = (SplitMix64::new(seed), Kept(seed));
            for n in bounds {
                assert_eq!(new.below(n), old.below(n));
            }
            for n in ones {
                assert_eq!(new.one_in(u64::from(n)), old.one_in(n));
            }
            let mut a: Vec<usize> = (0..len).collect();
            let mut b = a.clone();
            new.shuffle(&mut a);
            old.shuffle(&mut b);
            assert_eq!(a, b);
            assert_eq!(new.next_u64(), old.next_u64());
        });
    }
}
