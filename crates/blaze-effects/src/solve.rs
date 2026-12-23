//! Scans to summaries, bottom-up over the call graph's strongly connected components.
//!
//! A callee is settled before its callers; the bodies of one cycle are settled together, each
//! starting from its own scan and taking its callees' rows and `state` through their parameters
//! until nothing grows. A recursive edge adds `diverge` unless a termination measure covers it.
//!
//! Tarjan's explicit stack pauses at the exact edge that needs another record. Within a cycle,
//! each word and each parameter mode propagates only to calls that depend on it.
#![blaze::sans_io]

use blaze_own::cap::{BTreeMap, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard, replace_linear};
use blaze_ty::effect_ty::{EFFECT_BITS, EffectSet};

use crate::facts::{Answer, Unseen};
use crate::guard;
use crate::scan::{Cause, RecursionMeasure, Root, Scan, Sub, Via, Witness};

/// What a body instance's summary says: its words with the first site of each, and `state`
/// reached through each parameter (judged at the root by the parameter's type).
#[blaze::linear]
pub struct Summary<I> {
    /// The words, `state` here meaning memory no parameter hands in (global).
    pub row: EffectSet,
    pub witness: [Option<Witness<I>>; EFFECT_BITS],
    pub via: Vec<Via<I>>,
    /// Each parameter's first hop (`None` for one passed by value): what the root judges by.
    pub hops: Vec<Option<crate::facts::Mode>>,
}

impl<I: Copy> Summary<I> {
    /// A body unavailable for scanning still needs witnesses at packed word indices.
    pub fn unseen(row: EffectSet, reason: Unseen) -> Self {
        let mut summary = Self {
            row: EffectSet::PURE,
            witness: [None; EFFECT_BITS],
            via: Vec::new(),
            hops: Vec::new(),
        };
        summary.word(row, Witness { at: blaze_air::Span::default(), cause: Cause::Unseen(reason) });
        summary
    }

    fn word(&mut self, word: EffectSet, w: Witness<I>) -> bool {
        w.record(word, &mut self.row, &mut self.witness)
    }
}

impl<I> DropWith<Alloc<'_>> for Summary<I> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.via.drop_with(alloc);
        self.hops.drop_with(alloc);
    }
}

/// What the source knows of an instance.
#[blaze::linear]
pub enum Known<I> {
    /// Its body, scanned: the solver settles it.
    Scan(Scan<I>),
    /// Its summary, already recorded (an `EffectSummary` record read back).
    Summary(Summary<I>),
}

impl<I> DropWith<Alloc<'_>> for Known<I> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        match self {
            Self::Scan(s) => s.drop_with(alloc),
            Self::Summary(s) => s.drop_with(alloc),
        }
    }
}

/// Where the solver gets each instance's scan or recorded summary.
pub trait Source {
    type Inst: Copy + Ord + core::fmt::Debug;
    type Need: Copy + core::fmt::Debug;
    type Error: core::fmt::Debug;

    fn ask(
        &mut self,
        inst: Self::Inst,
    ) -> Result<Answer<Known<Self::Inst>, Self::Need>, Self::Error> using alloc: Alloc<'_>;
}

/// Why a solve failed.
#[derive(Debug)]
pub enum SolveError<E> {
    /// The source failed.
    Source(E),
    /// The solver could not allocate or address its instance tables.
    TooManyInstances,
}

#[blaze::linear]
struct Node<I> {
    inst: I,
    mark: Option<Mark>,
    // A recorded summary moves directly to Solver::settled.
    scan: Option<Scan<I>>,
}

impl<I> DropWith<Alloc<'_>> for Node<I> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.scan.drop_with(alloc);
    }
}

/// Tarjan's numbers of one node in the current walk.
#[derive(Clone, Copy)]
struct Mark {
    index: u32,
    low: u32,
}

/// The kept scans and settled summaries, and the walk over them.
/// Use the same allocator for each solve, including retries, and for teardown.
#[blaze::linear]
pub struct Solver<I> {
    /// Append-only node IDs survive source suspension and out-of-order discovery.
    nodes: Vec<Node<I>>,
    by_inst: BTreeMap<I, u32>,
    via_slot: BTreeMap<(u32, u32), usize>,
    stack: Vec<u32>,
    walk: Vec<(u32, usize)>,
    counter: u32,
    /// The settled summaries by node (`None` until its component is settled).
    settled: Vec<Option<Summary<I>>>,
}

impl<I> DropWith<Alloc<'_>> for Solver<I> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.nodes.drop_with_alloc_elems(alloc);
        self.by_inst.drop_with(alloc);
        self.via_slot.drop_with(alloc);
        self.stack.drop_with(alloc);
        self.walk.drop_with(alloc);
        self.settled.drop_with_alloc_elems(alloc);
    }
}

impl<I: Copy + Ord + core::fmt::Debug> Solver<I> {
    pub fn new() -> Solver<I> {
        Solver {
            nodes: Vec::new(),
            by_inst: BTreeMap::new(),
            via_slot: BTreeMap::new(),
            stack: Vec::new(),
            walk: Vec::new(),
            counter: 0,
            settled: Vec::new(),
        }
    }

    /// The settled summary of `inst`, if a solve reached it.
    pub fn summary(&self, inst: I) -> Option<&Summary<I>> {
        let n = self.find(inst)?;
        self.settled.get(usize_of(n))?.as_ref()
    }

    /// The bounded-parameter call arguments recorded in `inst`'s scan, if `inst` was scanned.
    pub fn bound_args(&self, inst: I) -> &[crate::scan::BoundArg<I>] {
        let node = self.find(inst).and_then(|n| self.nodes.get(usize_of(n)));
        match node.and_then(|node| node.scan.as_ref()) {
            Some(s) => &s.bound_args,
            None => &[],
        }
    }

    /// Loads `inst` (its scan or recorded summary) into this solver without solving its callees.
    pub fn ensure_known<S: Source<Inst = I>>(
        &mut self,
        inst: I,
        source: &mut S,
    ) -> Result<Answer<(), S::Need>, SolveError<S::Error>> using alloc: Alloc<'_> {
        match self.node(inst, source)? {
            Answer::Have(_) => Ok(Answer::Have(())),
            Answer::Need(n) => Ok(Answer::Need(n)),
        }
    }

    fn find(&self, inst: I) -> Option<u32> {
        self.by_inst.get(&inst).copied()
    }

    /// The node of `inst`, asking the source the first time it is met.
    fn node<S: Source<Inst = I>>(
        &mut self,
        inst: I,
        source: &mut S,
    ) -> Result<Answer<u32, S::Need>, SolveError<S::Error>> using alloc: Alloc<'_> {
        if let Some(n) = self.find(inst) {
            return Ok(Answer::Have(n));
        }
        let Ok(n) = blaze_int::Cast::<usize, u32>::narrow(self.nodes.len()) else {
            return Err(SolveError::TooManyInstances);
        };
        if n == u32::MAX {
            return Err(SolveError::TooManyInstances);
        }
        let mut known = guard(match source.ask(inst).map_err(SolveError::Source)? {
            Answer::Have(k) => k,
            Answer::Need(n) => return Ok(Answer::Need(n)),
        }, alloc);
        // Reserve both columns before publishing the instance ID. No growth
        // can fail between transferring ownership and committing the node.
        if self.nodes.try_reserve(1).is_err() || self.settled.try_reserve(1).is_err() {
            return Err(SolveError::TooManyInstances);
        }
        if self.by_inst.try_insert(inst, n).is_err() {
            return Err(SolveError::TooManyInstances);
        }
        // A source may enumerate equivalent sites or parameters in any order.
        // Normalize ties before taking the first witness of each strongest mode.
        let via = match &mut *known {
            Known::Scan(s) => {
                s.normalize_calls();
                s.bound_args.sort_unstable_by_key(|a| (a.at.lo, a.at.hi, a.arg, a.bound, a.value));
                &mut s.via
            }
            Known::Summary(s) => &mut s.via,
        };
        via.sort_unstable_by_key(|v| crate::check::via_key(*v));
        let mut last = None;
        via.retain_mut(|v| last.replace(v.param) != Some(v.param));
        if let Known::Summary(s) = &*known {
            for (index, v) in s.via.iter().enumerate() {
                if self.via_slot.try_insert((n, v.param), index).is_err() {
                    // A retry may give n to a different instance.
                    for prior in s.via.iter().take(index) {
                        let _removed = self.via_slot.remove(&(n, prior.param));
                    }
                    let _removed = self.by_inst.remove(&inst);
                    return Err(SolveError::TooManyInstances);
                }
            }
        }
        let (scan, settled) = match LinearGuard::dismiss(known) {
            Known::Scan(s) => (Some(s), None),
            Known::Summary(s) => (None, Some(s)),
        };
        self.nodes.push(Node { inst, mark: None, scan });
        self.settled.push(settled);
        Ok(Answer::Have(n))
    }

    /// Settles `root` and every instance it reaches, or says what must be made first.
    pub fn solve<S: Source<Inst = I>>(
        &mut self,
        root: I,
        source: &mut S,
    ) -> Result<Answer<(), S::Need>, SolveError<S::Error>> using alloc: Alloc<'_> {
        let r = match self.node(root, source)? {
            Answer::Have(r) => r,
            Answer::Need(n) => return Ok(Answer::Need(n)),
        };
        if self.settled.get(usize_of(r)).ok_or(SolveError::TooManyInstances)?.is_some() {
            return Ok(Answer::Have(()));
        }
        if self.walk.first().map(|&(n, _)| n) != Some(r) {
            // A different request interrupted a pending walk. Keep all completed components.
            while let Some(n) = self.stack.pop() {
                self.nodes.get_mut_at(usize_of(n)).ok_or(SolveError::TooManyInstances)?.mark = None;
            }
            self.walk.clear();
            self.counter = 0;
            self.enter(r).ok_or(SolveError::TooManyInstances)?;
        }
        while let Some(&(n, k)) = self.walk.last() {
            let node = self.nodes.get(usize_of(n)).ok_or(SolveError::TooManyInstances)?;
            let Some(scan) = &node.scan else {
                return Err(SolveError::TooManyInstances);
            };
            if let Some(callee) = scan.calls.get(k).map(|call| call.target) {
                let c = match self.node(callee, source)? {
                    Answer::Have(c) => c,
                    Answer::Need(need) => return Ok(Answer::Need(need)),
                };
                let parent = self.walk.len().checked_sub(1).ok_or(SolveError::TooManyInstances)?;
                if self.settled.get(usize_of(c)).ok_or(SolveError::TooManyInstances)?.is_none() {
                    let mark = self.nodes.get(usize_of(c)).ok_or(SolveError::TooManyInstances)?.mark;
                    match mark {
                        None => self.enter(c),
                        Some(m) => self.lower(n, m.index),
                    }
                    .ok_or(SolveError::TooManyInstances)?;
                }
                // A failed enter must leave the caller poised at this edge.
                let frame = self.walk.get_mut(parent).ok_or(SolveError::TooManyInstances)?;
                frame.1 = k.checked_add(1).ok_or(SolveError::TooManyInstances)?;
            } else {
                let mn = node.mark.ok_or(SolveError::TooManyInstances)?;
                if mn.low == mn.index {
                    let start = self.stack.iter().rposition(|&id| id == n)
                        .ok_or(SolveError::TooManyInstances)?;
                    let component = self.stack.get(start..).ok_or(SolveError::TooManyInstances)?;
                    let Ok(members) = Vec::try_from_slice(component) else {
                        return Err(SolveError::TooManyInstances);
                    };
                    let mut members = guard(members, alloc);
                    members.reverse();
                    self.stack.truncate(start);
                    if self.settle(&members).is_none() {
                        // Discard the whole component on allocation or index failure.
                        self.walk.clear();
                        for &member in members.iter() {
                            if let Some(node) = self.nodes.get_mut_at(usize_of(member)) {
                                node.mark = None;
                            }
                            if let Some(slot) = self.settled.get_mut(usize_of(member)) {
                                replace_linear(slot, None).drop_with(alloc);
                            }
                        }
                        let settled = &self.settled;
                        self.via_slot.retain(|&(id, _), _| {
                            matches!(settled.get(usize_of(id)), Some(Some(_)))
                        });
                        return Err(SolveError::TooManyInstances);
                    }
                }
                self.walk.pop().ok_or(SolveError::TooManyInstances)?;
                if let Some(&(parent, _)) = self.walk.last() {
                    self.lower(parent, mn.low).ok_or(SolveError::TooManyInstances)?;
                }
            }
        }
        Ok(Answer::Have(()))
    }

    fn enter(&mut self, n: u32) -> Option<()> using alloc: Alloc<'_> {
        if self.stack.try_reserve(1).is_err() || self.walk.try_reserve(1).is_err() {
            return None;
        }
        let index = self.counter;
        self.counter = index.checked_add(1)?;
        self.nodes.get_mut_at(usize_of(n))?.mark = Some(Mark { index, low: index });
        self.stack.push(n);
        self.walk.push((n, 0));
        Some(())
    }

    fn lower(&mut self, n: u32, to: u32) -> Option<()> {
        let mark = self.nodes.get_mut_at(usize_of(n))?.mark.as_mut()?;
        mark.low = mark.low.min(to);
        Some(())
    }

    /// Even a single body needs one measure across all its recursive calls.
    /// Otherwise a step on one parameter could reset the one decreased by the next call.
    fn uniform_decrease(&self, members: &[u32]) -> Option<bool> {
        let mut common = None;
        for &n in members {
            let scan = self.nodes.get(usize_of(n))?.scan.as_ref()?;
            for call in scan.calls.iter() {
                let callee = self.find(call.target)?;
                if self.nodes.get(usize_of(callee))?.mark.is_some() {
                    // A body ranking has no identity outside its own self-edges.
                    // Shared IDs and parameter positions have distinct namespaces.
                    let previous = common.unwrap_or(call.measure);
                    common = Some(match call.measure {
                        RecursionMeasure::None => return Some(false),
                        RecursionMeasure::StrictlySmallerParams(call_mask) => {
                            let RecursionMeasure::StrictlySmallerParams(mask) = previous else {
                                return Some(false);
                            };
                            let intersection = mask & call_mask;
                            if intersection == 0 {
                                return Some(false);
                            }
                            RecursionMeasure::StrictlySmallerParams(intersection)
                        }
                        RecursionMeasure::ExplicitDecreases if members.len() != 1 || callee != n => {
                            return Some(false);
                        }
                        RecursionMeasure::ExplicitDecreases | RecursionMeasure::SharedMeasure(_) => {
                            if previous != call.measure {
                                return Some(false);
                            }
                            call.measure
                        }
                    });
                }
            }
        }
        Some(common.is_some())
    }

    /// Every outgoing edge now points to a settled node or to this component. A mark is
    /// still present exactly for the latter among those targets (Tarjan's root condition).
    /// A host callee's own `ItemRow::Trusted` settles its summary because it promises `bound` to callers (see `marks.rs`).
    /// A `DEVICE` body cannot mask `DEVICE_FORBIDDEN` effects from its scan or its callees' settled summaries.
    fn settle(&mut self, members: &[u32]) -> Option<()> using alloc: Alloc<'_> {
        let decreasing = self.uniform_decrease(members)?;
        let mut edges = guard(Vec::<Dependency>::new(), alloc);
        for &n in members {
            let scan = self.nodes.get(usize_of(n))?.scan.as_ref()?;
            let mask = if scan.row.contains(EffectSet::DEVICE) {
                scan.trusted.difference(EffectSet::DEVICE_FORBIDDEN)
            } else {
                scan.trusted
            };
            let mut witness = scan.witness;
            for (slot, (_, one)) in witness.iter_mut().zip(EffectSet::WORDS.iter()) {
                if mask.contains(*one) {
                    *slot = None;
                }
            }
            let Ok(hops) = Vec::try_from_slice(&scan.hops) else { return None };
            let mut summary = guard(Summary {
                row: scan.row.difference(mask),
                witness,
                via: Vec::new(),
                hops,
            }, alloc);
            if !mask.contains(EffectSet::STATE) {
                for &v in scan.via.iter() {
                    let _grew = add_via(&mut self.via_slot, n, &mut summary, v)?;
                }
            }
            for (site, call) in scan.calls.iter().enumerate() {
                let callee = self.find(call.target)?;
                if !decreasing
                    && self.nodes.get(usize_of(callee))?.mark.is_some()
                    && !mask.contains(EffectSet::DIVERGE)
                {
                    let w = Witness { at: call.at, cause: Cause::Recursion { callee: call.target } };
                    let _grew = summary.word(EffectSet::DIVERGE, w);
                }
                if edges.try_push(Dependency { callee, caller: n, site, sub: None }).is_err() {
                    return None;
                }
                if !call.allocator && !mask.contains(EffectSet::STATE) {
                    let subs = scan.subs_of(call)?;
                    if edges.try_reserve(subs.len()).is_err() {
                        return None;
                    }
                    for &sub in subs {
                        edges.push(Dependency { callee, caller: n, site, sub: Some(sub) });
                    }
                }
            }
            let slot = self.settled.get_mut(usize_of(n))?;
            let previous = replace_linear(slot, Some(LinearGuard::dismiss(summary)));
            previous.drop_with(alloc);
        }

        // Node IDs depend on which root was asked for first. Order competing
        // witnesses by instance and site instead, including ties at one span.
        edges.sort_unstable_by_key(|e| e.order(&self.nodes));
        let mut pending = guard(Vec::<Change>::new(), alloc);
        for &edge in edges.iter() {
            self.propagate(edge, &mut pending)?;
        }
        edges.retain_mut(|e| {
            self.nodes.get(usize_of(e.callee)).is_some_and(|node| node.mark.is_some())
        });
        edges.sort_unstable_by_key(|e| (e.input(), e.order(&self.nodes)));
        let mut next = 0usize;
        while let Some(&change) = pending.get(next) {
            next = next.checked_add(1)?;
            let start = edges.partition_point(|e| e.input() < change);
            for &edge in edges.get(start..)? {
                if edge.input() != change {
                    break;
                }
                self.propagate(edge, &mut pending)?;
            }
        }
        for &n in members {
            self.nodes.get_mut_at(usize_of(n))?.mark = None;
            let summary = self.settled.get_mut(usize_of(n))?.as_mut()?;
            summary.via.sort_unstable_by_key(|v| v.param);
            for (slot, v) in summary.via.iter().enumerate() {
                *self.via_slot.get_mut(&(n, v.param))? = slot;
            }
        }
        Some(())
    }

    /// One edge reads either the row or one parameter. Each row grows at most EFFECT_BITS
    /// times and each parameter twice, even on a self-call that permutes the parameters.
    fn propagate(&mut self, edge: Dependency, pending: &mut Vec<Change>) -> Option<()>
    using alloc: Alloc<'_> {
        let Dependency { caller, callee, site, sub } = edge;
        let scan = self.nodes.get(usize_of(caller))?.scan.as_ref()?;
        let call = scan.calls.get(site)?;
        let w = Witness {
            at: call.at,
            cause: Cause::Call { callee: call.target, via: sub.map(|s| s.arg) },
        };
        let source = self.settled.get(usize_of(callee))?.as_ref()?;
        let words = match sub {
            None => {
                let caller_row = self.settled.get(usize_of(caller))?.as_ref()?.row;
                let has_device = scan.row.contains(EffectSet::DEVICE)
                    || source.row.contains(EffectSet::DEVICE)
                    || caller_row.contains(EffectSet::DEVICE);
                let mut mask = scan.trusted;
                if call.allocator {
                    mask = mask.union(EffectSet::STATE);
                }
                if has_device {
                    mask = mask.difference(EffectSet::DEVICE_FORBIDDEN);
                }
                let words = source.row.difference(mask);
                let hidden = scan.trusted.intersection(EffectSet::DEVICE_FORBIDDEN);
                if words.contains(EffectSet::DEVICE)
                    && !caller_row.contains(EffectSet::DEVICE)
                    && !hidden.is_pure()
                {
                    // The first device edge invalidates earlier masking. Restore local
                    // witnesses first, then revisit calls once, including settled siblings.
                    // Adding DEVICE below queues the entire change for the caller.
                    let target = self.settled.get_mut(usize_of(caller))?.as_mut()?;
                    let local = scan.row.intersection(hidden);
                    target.row = target.row.union(local);
                    let sites = target.witness.iter_mut().zip(scan.witness.iter());
                    for ((slot, site), (_, one)) in sites.zip(EffectSet::WORDS.iter()) {
                        if local.contains(*one) {
                            *slot = *site;
                        }
                    }
                    for sibling in scan.calls.iter() {
                        let host = self.summary(sibling.target)?.row.intersection(hidden);
                        if !host.is_pure() {
                            let witness = Witness {
                                at: sibling.at,
                                cause: Cause::Call { callee: sibling.target, via: None },
                            };
                            let target = self.settled.get_mut(usize_of(caller))?.as_mut()?;
                            let _grew = target.word(host, witness);
                        }
                    }
                }
                words
            }
            Some(s) => {
                let Some(&slot) = self.via_slot.get(&(callee, s.arg)) else { return Some(()) };
                let mode = source.via.get(slot)?.mode.join(s.floor);
                match s.root {
                    Root::Global => EffectSet::STATE,
                    Root::Param(param) => {
                        let target = self.settled.get_mut(usize_of(caller))?.as_mut()?;
                        let via = Via { param, mode, witness: w };
                        if add_via(&mut self.via_slot, caller, target, via)?
                            && pending.try_push((caller, Some(param))).is_err()
                        {
                            return None;
                        }
                        return Some(());
                    }
                }
            }
        };
        let target = self.settled.get_mut(usize_of(caller))?.as_mut()?;
        if target.word(words, w) && pending.try_push((caller, None)).is_err() {
            return None;
        }
        Some(())
    }
}

/// A node's row (None) or the strongest mode of one parameter.
type Change = (u32, Option<u32>);

#[derive(Clone, Copy)]
struct Dependency {
    callee: u32,
    caller: u32,
    site: usize,
    sub: Option<Sub>,
}

impl Dependency {
    fn order<I: Copy>(
        self,
        nodes: &[Node<I>],
    ) -> Option<(I, u32, u32, I, bool, RecursionMeasure, Option<Sub>)> {
        let node = nodes.get(usize_of(self.caller))?;
        let scan = node.scan.as_ref()?;
        let c = scan.calls.get(self.site)?;
        Some((node.inst, c.at.lo, c.at.hi, c.target, c.allocator, c.measure, self.sub))
    }

    fn input(self) -> Change {
        (self.callee, self.sub.map(|s| s.arg))
    }
}

fn add_via<I: Copy>(
    slots: &mut BTreeMap<(u32, u32), usize>,
    node: u32,
    summary: &mut Summary<I>,
    v: Via<I>,
) -> Option<bool> using alloc: Alloc<'_> {
    let key = (node, v.param);
    match slots.get(&key) {
        Some(&slot) => {
            let current = summary.via.get_mut(slot)?;
            if current.mode >= v.mode {
                return Some(false);
            }
            *current = v;
        }
        None => {
            if summary.via.try_reserve(1).is_err() || slots.try_insert(key, summary.via.len()).is_err() {
                return None;
            }
            summary.via.push(v);
        }
    }
    Some(true)
}

fn usize_of(n: u32) -> usize {
    blaze_int::Cast::<u32, usize>::widen(n)
}
