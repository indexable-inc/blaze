//! [`Promote`]: from sampled heat to optimized code in the hot region (docs/plan/design/
//! backend-next.md, D97 point 3 as decided by D100 points 4 and 13).
//!
//! **Heat by samples.** The launcher's sampler and its attribution (blaze-launch-rt
//! sample/attribute.rs) give, per sampling pass, piece 0's profile: samples by function and
//! sampled call edges, by symbol. The parent maps each symbol to the slot it declared for it and
//! hands the rows here by slot ([`SlotSamples`], [`SlotEdge`]): this crate is below blaze-tier and
//! does not see its types. A slot's samples add up over the run; the first pass at which they
//! reach [`heat::Config::bound`] hands the slot to [`Heat::reached`], which queues it once for the
//! run however often it is reached again: the same once-only the count stubs had, with nothing
//! counted in the function's code.
//!
//! **The hot region.** The optimizing tier ([`crate::tier::Tier`]) makes each hot slot's record;
//! each record made is [`Promote::ready`]. [`Promote::place`] then lays the ready batch out in the
//! hot region, a range of the code area of its own, in the order the sampled call edges give
//! (opt-a64-architecture.md's code layout, as blaze-link's layout.rs does it for a whole link: densest first, a
//! function joins its heaviest caller's cluster unless that call is no more than a tenth of its own
//! weight, the cluster would pass the maximum, or the merge would leave the cluster under an eighth
//! of its caller cluster's density; clusters densest first; every tie by slot). Each
//! [`Placement`] is then published by [`crate::slots::Slots::publish`] in the order given: one
//! store of the slot word names the new body (D100 point 13: no code is patched). A record laid
//! out in an earlier batch keeps its place: an edge to it orders nothing in a later batch.
//!
//! **Not shared.** A record optimized for a slot found hot by this run's samples was offered its
//! callees by an observed profile: its key holds the offer set's digest and it stays in the
//! private layer (D100 point 8; blaze-tier key.rs `OptimizedKeyIn::observed`), which is the
//! optimizer's to key, not this machine's.

#![blaze::sans_io]

use core::fmt;

use blaze_own::blaze_int::{Cast, idx};
use blaze_own::cap::{BTreeMap, Vec};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard};

use crate::guarded::{Guard, GuardedVec, guard};
use crate::heat::{self, Heat};
#[cfg(test)]
use crate::Plant;
use crate::{CodeRef, SlotId};

/// One slot's samples in one pass.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SlotSamples {
    pub slot: SlotId,
    pub samples: u32,
}

/// One sampled call edge in one pass.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SlotEdge {
    pub caller: SlotId,
    pub callee: SlotId,
    pub samples: u32,
}

/// The hot region's parameters: the caller's, never a constant inside.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Config {
    /// The hot region's length in bytes.
    pub hot_bytes: u64,
    /// Each record's alignment in it: a power of two.
    pub align: u64,
    /// The most bytes one cluster of callers and callees may hold (opt-a64-architecture.md: 1 MiB).
    pub max_cluster: u64,
}

/// One optimized record laid out: publish it at `at` (bytes from the hot region's start), in the
/// order given.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Placement {
    pub slot: SlotId,
    pub code: CodeRef,
    pub at: u64,
    pub len: u64,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Error {
    Config { what: &'static str, value: u64 },
    NoSlot { slot: SlotId, slots: u32 },
    /// A record made ready for a slot already laid out or already ready: the tier publishes once.
    Twice { slot: SlotId },
    /// A record of no bytes.
    Empty { slot: SlotId },
    /// The batch does not fit what is left of the hot region.
    HotFull { want: u64, left: u64 },
    Heat(heat::Error),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Error::Config { what, value } => write!(f, "promotion's config: {what} ({value})"),
            Error::NoSlot { slot, slots } => {
                write!(f, "promotion was told of slot {}, past the table's {slots}", slot.0)
            }
            Error::Twice { slot } => write!(f, "slot {}'s optimized record was made ready twice: promoted twice", slot.0),
            Error::Empty { slot } => write!(f, "slot {}'s optimized record holds no code", slot.0),
            Error::HotFull { want, left } => {
                write!(f, "the hot region has {left} bytes left and the batch wants {want} (D100 point 13)")
            }
            Error::Heat(error) => write!(f, "promotion's heat: {error}"),
        }
    }
}

impl core::error::Error for Error {}

impl From<heat::Error> for Error {
    fn from(error: heat::Error) -> Error {
        Error::Heat(error)
    }
}

/// A record made, waiting for the next [`Promote::place`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Ready {
    slot: SlotId,
    code: CodeRef,
    len: u64,
}

/// One program's promotion. See the module's documentation.
pub struct Promote<'a> {
    config: Config,
    heat: Heat<'a>,
    /// Samples a slot, summed over the run.
    samples: GuardedVec<'a, u64>,
    /// Sampled edges summed over the run, keyed (callee, caller): a callee's callers are one range.
    edges: Guard<'a, BTreeMap<(SlotId, SlotId), u64>>,
    ready: GuardedVec<'a, Ready>,
    /// Membership is permanent from admission, including batches refused by `place`.
    admitted: GuardedVec<'a, bool>,
    /// The hot region's next free byte.
    next: u64,
    #[cfg(test)]
    pub(crate) plant: Plant,
}

impl<'a> Promote<'a> {
    pub fn new(slots: u32, heat: heat::Config, config: Config) -> Result<Promote<'a>, Error> using alloc: Alloc<'a> {
        if config.align == 0 || !config.align.is_power_of_two() {
            return Err(Error::Config { what: "the alignment is not a power of two", value: config.align });
        }
        if config.hot_bytes == 0 {
            return Err(Error::Config { what: "a hot region of no bytes", value: 0 });
        }
        if config.max_cluster == 0 {
            return Err(Error::Config { what: "a cluster maximum of no bytes", value: 0 });
        }
        let count = idx(slots);
        let heat = Heat::new(slots, heat)?;
        let mut samples = GuardedVec::new_in(alloc);
        let mut admitted = GuardedVec::new_in(alloc);
        samples.try_reserve(count).map_err(|cause| Error::Config {
            what: match cause {
                AllocFailure::CapacityOverflow { .. } => "sample table exceeds address space",
                AllocFailure::Refused { .. } => "allocator refused sample table",
            },
            value: u64::from(slots),
        })?;
        admitted.try_reserve(count).map_err(|cause| Error::Config {
            what: match cause {
                AllocFailure::CapacityOverflow { .. } => "admission table exceeds address space",
                AllocFailure::Refused { .. } => "allocator refused admission table",
            },
            value: u64::from(slots),
        })?;
        samples.resize(count, 0);
        admitted.resize(count, false);
        Ok(Promote {
            config,
            heat,
            samples,
            edges: guard(BTreeMap::new(), alloc),
            ready: GuardedVec::new(),
            admitted,
            next: 0,
            #[cfg(test)]
            plant: Plant::None,
        })
    }

    /// The bytes of the hot region laid out so far.
    pub fn used(&self) -> u64 {
        self.next
    }

    /// A slot's samples so far.
    pub fn samples(&self, slot: SlotId) -> Option<u64> {
        self.samples.get(slot.index()).copied()
    }

    fn check(&self, slot: SlotId) -> Result<(), Error> {
        if slot.index() >= self.samples.len() {
            let slots = u32::try_from(self.samples.len()).unwrap_or(u32::MAX);
            return Err(Error::NoSlot { slot, slots });
        }
        Ok(())
    }

    /// One sampling pass's rows and edges. Pushes to `hot` each slot that becomes hot, once for the
    /// run; give each to the optimizing tier (`tier::Tier::hot`). Every slot is checked before
    /// anything is counted, so a refused pass changes nothing.
    pub fn sampled(&mut self, rows: &[SlotSamples], edges: &[SlotEdge], hot: &mut GuardedVec<'_, SlotId>) -> Result<(), Error> {
        for row in rows {
            self.check(row.slot)?;
        }
        for edge in edges {
            self.check(edge.caller)?;
            self.check(edge.callee)?;
        }
        let bound = u64::from(self.heat.bound());
        let slots = u32::try_from(self.samples.len()).unwrap_or(u32::MAX);
        for row in rows {
            let count = self.samples.get_mut(row.slot.index()).ok_or(Error::NoSlot { slot: row.slot, slots })?;
            *count = count.saturating_add(u64::from(row.samples));
            if *count >= bound {
                // Heat queues the slot the first time only.
                self.heat.reached(row.slot, hot)?;
            }
        }
        for edge in edges {
            let key = (edge.callee, edge.caller);
            let samples = u64::from(edge.samples);
            if let Some(sum) = self.edges.0.get_mut(&key) {
                *sum = sum.saturating_add(samples);
            } else {
                with alloc = self.edges.1 { self.edges.0.insert(key, samples); }
            }
        }
        Ok(())
    }

    /// The optimizing tier made `code`, `len` bytes, for `slot` (its `Effect::Publish`): laid out
    /// at the next [`Promote::place`].
    pub fn ready(&mut self, slot: SlotId, code: CodeRef, len: u64) -> Result<(), Error> {
        self.check(slot)?;
        if len == 0 {
            return Err(Error::Empty { slot });
        }
        let slots = u32::try_from(self.admitted.len()).unwrap_or(u32::MAX);
        let admitted = self.admitted.get_mut(slot.index()).ok_or(Error::NoSlot { slot, slots })?;
        if *admitted {
            return Err(Error::Twice { slot });
        }
        self.ready.push(Ready { slot, code, len });
        *admitted = true;
        Ok(())
    }

    /// Lays the ready batch out in the hot region in the sampled edges' order and pushes each
    /// [`Placement`] to `out`, in the order to publish them. All or nothing: a batch that does not
    /// fit is refused whole and stays ready.
    pub fn place(&mut self, out: &mut GuardedVec<'_, Placement>) -> Result<(), Error> {
        let invalid = Error::Config {
            what: "invalid promotion cluster for batch size",
            value: Cast::<usize, u64>::widen(self.ready.len()),
        };
        let batch;
        let order: &[usize] = match self.ready.len() {
            0 => return Ok(()),
            1 => &[0],
            _ => {
                batch = with alloc = self.edges.1 { self.order().ok_or(invalid)? };
                batch.as_slice()
            }
        };
        // Offsets first, committed only once the whole batch fits.
        let mut next = self.next;
        let mut laid = GuardedVec::with_capacity_in(order.len(), self.edges.1);
        for &at in order.iter() {
            let &Ready { slot, code, len } = self.ready.get(at).ok_or(invalid)?;
            let end = next.checked_next_multiple_of(self.config.align)
                .and_then(|start| start.checked_add(len))
                .filter(|&end| end <= self.config.hot_bytes);
            let Some(end) = end else {
                let want = self.ready.iter().fold(0u64, |sum, it| sum.saturating_add(it.len));
                return Err(Error::HotFull { want, left: self.config.hot_bytes.saturating_sub(self.next) });
            };
            laid.push(Placement { slot, code, at: end - len, len });
            next = end;
        }
        out.extend_from_slice(laid.as_slice());
        self.next = next;
        #[cfg(test)]
        let promote_twice = self.plant == Plant::PromoteTwice;
        #[cfg(not(test))]
        let promote_twice = false;
        if !promote_twice {
            self.ready.clear();
        }
        Ok(())
    }

    /// The ready batch's order, as indices into `ready` (see the module's documentation).
    fn order(&self) -> Option<GuardedVec<'a, usize>> using alloc: Alloc<'a> {
        let count = self.ready.len();
        // The head stays at its leader's original index. Keep each cluster's
        // density with its tail so sorting never dereferences a table index.
        #[derive(Clone, Copy)]
        struct Cluster {
            head: usize,
            tail: usize,
            slot: SlotId,
            weight: u64,
            bytes: u64,
        }
        let densest_first = |a: &Cluster, b: &Cluster| {
            denser((b.weight, b.bytes), (a.weight, a.bytes)).then(a.slot.cmp(&b.slot))
        };
        let mut clusters = GuardedVec::with_capacity(count);
        for (at, record) in self.ready.iter().enumerate() {
            let weight = self.samples(record.slot)?;
            clusters.push(Cluster { head: at, tail: at, slot: record.slot, weight, bytes: record.len });
        }
        // Without sampled calls each cluster stays a singleton.
        if self.edges.0.is_empty() {
            clusters.sort_unstable_by(densest_first);
            let mut order = GuardedVec::with_capacity(count);
            for cluster in clusters.iter() {
                order.push(cluster.head);
            }
            return Some(order);
        }
        // The batch's slots, sorted: an edge's caller is found in the batch by a search.
        let mut by_slot = LinearGuard::new(Vec::with_capacity(count), |v: Vec<(SlotId, usize)>| v.drop_with(alloc));
        by_slot.extend_from_iter(self.ready.iter().enumerate().map(|(at, it)| (it.slot, at)));
        by_slot.sort_unstable();
        let mut nodes = GuardedVec::from_slice(clusters.as_slice());
        nodes.sort_unstable_by(densest_first);
        let mut leader = LinearGuard::new(Vec::with_capacity(count), |v: Vec<usize>| v.drop_with(alloc));
        leader.extend_from_iter(0..count);
        let mut next = LinearGuard::new(Vec::from_elem(None, count), |v: Vec<Option<usize>>| v.drop_with(alloc));
        for node in nodes.iter() {
            let callee = node.slot;
            // The heaviest caller in the batch; ties to the lower slot (the range is by caller).
            let mut best: Option<(u64, usize)> = None;
            for (&(_, caller), &samples) in self.edges.0.range((callee, SlotId(0))..=(callee, SlotId(u32::MAX))) {
                if caller == callee {
                    continue;
                }
                let Ok(found) = by_slot.binary_search_by_key(&caller, |&(slot, _)| slot) else { continue };
                let at = by_slot.get(found)?.1;
                if best.is_none_or(|(most, _)| samples > most) {
                    best = Some((samples, at));
                }
            }
            let Some((call, caller)) = best else { continue };
            // A call no more than a tenth of the callee's own weight does not pull it.
            if u128::from(call) * 10 <= u128::from(node.weight) {
                continue;
            }
            let into = leader_of(&mut leader, caller)?;
            let from = leader_of(&mut leader, node.head)?;
            if into == from {
                continue;
            }
            let source = *clusters.get(from)?;
            let target = clusters.get_mut(into)?;
            let Some(merged) = target.bytes.checked_add(source.bytes) else { continue };
            if merged > self.config.max_cluster {
                continue;
            }
            // The merged density under an eighth of the caller cluster's: (Wc + Wm) / (Sc + Sm) <
            // Wc / (8 Sc), compared as exact products.
            let merged_weight = u128::from(target.weight) + u128::from(source.weight);
            // Round the right side up before comparing. An overflowing left product
            // necessarily exceeds any right product of two u64 values.
            let threshold = (u128::from(target.weight) * u128::from(merged)).div_ceil(8);
            if merged_weight.saturating_mul(u128::from(target.bytes)) < threshold {
                continue;
            }
            *next.get_mut(target.tail)? = Some(source.head);
            target.tail = source.tail;
            target.bytes = merged;
            target.weight = target.weight.saturating_add(source.weight);
            *leader.get_mut(from)? = into;
        }
        nodes.clear();
        for (&cluster, &root) in clusters.iter().zip(leader.iter()) {
            if cluster.head == root {
                nodes.push(cluster);
            }
        }
        nodes.sort_unstable_by(densest_first);
        let mut order = GuardedVec::with_capacity(count);
        for cluster in nodes.iter() {
            let mut at = Some(cluster.head);
            while let Some(member) = at {
                order.push(member);
                at = *next.get(member)?;
            }
        }
        (order.len() == count).then_some(order)
    }
}

/// `a`'s density (weight over bytes) against `b`'s, as exact products.
fn denser(a: (u64, u64), b: (u64, u64)) -> core::cmp::Ordering {
    (u128::from(a.0) * u128::from(b.1)).cmp(&(u128::from(b.0) * u128::from(a.1)))
}

/// The leader of `at`'s cluster: a merged leader points at the cluster it joined, compressed on
/// lookup so repeated unions stay effectively O(1) amortized.
fn leader_of(leader: &mut [usize], mut at: usize) -> Option<usize> {
    let mut root = at;
    loop {
        let parent = *leader.get(root)?;
        if parent == root {
            break;
        }
        root = parent;
    }
    loop {
        let parent = leader.get_mut(at)?;
        if *parent == root {
            return Some(root);
        }
        at = core::mem::replace(parent, root);
    }
}

#[cfg(test)]
#[test]
fn saturated_profile_weights_cannot_wrap_the_density_comparison() {
    use crate::test_support::must_ok;
    let heap = blaze_own::testing::heap().alloc();
    let config = Config { hot_bytes: u64::MAX, align: 1, max_cluster: u64::MAX };
    let mut promote = with alloc = heap { must_ok(Promote::new(2, heat::Config { bound: 1 }, config), "promotion") };
    let caller = SlotId(0);
    let callee = SlotId(1);
    promote.samples[0] = u64::MAX;
    promote.samples[1] = u64::MAX;
    with alloc = heap { promote.edges.0.insert((callee, caller), u64::MAX); }
    must_ok(promote.ready(caller, CodeRef([1; 32]), u64::MAX - 1), "caller");
    must_ok(promote.ready(callee, CodeRef([2; 32]), 1), "callee");
    let mut out = GuardedVec::new_in(heap);
    must_ok(promote.place(&mut out), "exact fit");
    assert_eq!(out[0].slot, caller);
    assert_eq!(out[1].slot, callee);
    assert_eq!(promote.used(), u64::MAX);
}
