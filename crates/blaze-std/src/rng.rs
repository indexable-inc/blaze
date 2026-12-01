//! Random numbers (docs/v2/plan/design/std.md, `Rng`): blaze's one SplitMix64, forked from
//! the world's generator. Seeded in the simulation; on a real driver by one `Effect::Random`
//! of the system's secure source at the first ask ([`crate::io::Io::rng`]). Not for keys or
//! anything an attacker may predict: every output inverts to the generator's state, and every
//! generator of a world forks from one stream. A hash key is [`crate::io::Io::sip_key`].
//!
//! The generator itself is re-exported as it is ([`SplitMix64`], its [`mix`] and [`GAMMA`]),
//! for a sans-IO core that is handed a seed rather than the capability.

use core::num::NonZero;

pub use blaze_rng::{GAMMA, SplitMix64, mix};

pub mod req;

/// A generator of its own. Not `Clone`: a copy would draw the same numbers; [`Rng::fork`]
/// makes another that draws others.
#[blaze::capability]
pub struct Rng {
    draws: SplitMix64,
}

impl Rng {
    #[blaze::pure]
    #[blaze::nopanic]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub(crate) fn new(seed: u64) -> Rng {
        Rng { draws: SplitMix64::new(seed) }
    }

    /// Another generator, seeded from this one's next number.
    #[blaze::pure]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn fork(&mut self) -> Rng {
        Rng::new(self.draws.next_u64())
    }

    #[blaze::pure]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn next_u64(&mut self) -> u64 {
        self.draws.next_u64()
    }

    /// A number in `0..n`. An empty range cannot be asked for: `n` is not zero (it was once
    /// answered 0, a number not in the range, unsaid).
    #[blaze::pure]
    #[blaze::noalloc]
    #[blaze::nonblocking]
    pub fn below(&mut self, n: NonZero<u64>) -> u64 {
        self.draws.below(n.get())
    }

    #[blaze::pure(trusted = "SplitMix64::fill writes little-endian u64 draws into out without blocking, suspending, or ambient state")]
    #[blaze::noalloc(trusted = "SplitMix64::fill writes directly into out and never allocates")]
    #[blaze::nonblocking(trusted = "SplitMix64::fill is in-memory PRNG arithmetic and never blocks")]
    pub fn fill(&mut self, out: &mut [u8]) {
        self.draws.fill(out);
    }
}

impl core::fmt::Debug for Rng {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("Rng")
    }
}
