//! Scans to summaries, bottom-up over the call graph's strongly connected components.
//!
//! A callee is settled before its callers; the bodies of one cycle are settled together, each
//! starting from its own scan and taking its callees' rows and `state` through their parameters
//! until nothing grows. A call inside a cycle is `diverge`: it may be entered again before it
//! returns, and no measure is proved.
//!
//! Tarjan's explicit stack pauses at the exact edge that needs another record. Within a cycle,
//! each word and each parameter mode propagates only to calls that depend on it.
#![blaze::sans_io]

use blaze_own::cap::{BTreeMap, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard, replace_linear};
use blaze_ty::effect_ty::{EFFECT_BITS, EffectSet};

use crate::facts::Answer;
use crate::guard;
use crate::scan::{Cause, Root, Scan, Sub, Via, Witness};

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
    fn word(&mut self, word: EffectSet, w: Witness<I>) -> bool {
        let mut grew = false;
        for (i, (_, one)) in EffectSet::WORDS.iter().enumerate() {
            if word.contains(*one) && !self.row.contains(*one) {
                self.row = self.row.union(*one);
                self.witness[i] = Some(w);
                grew = true;
            }
        }
        grew
    }

    /// The summary's copy in `alloc`.
    pub fn copy_in(&self) -> Summary<I> using alloc: Alloc<'_> {
        Summary {
            row: self.row,
            witness: self.witness,
            via: Vec::from_slice(&self.via),
            hops: Vec::from_slice(&self.hops),
        }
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
    /// One solve met more than `u32::MAX` instances.
    TooManyInstances,
}

#[blaze::linear]
struct Node<I> {
    inst: I,
    mark: Option<Mark>,
    known: Known<I>,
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
        self.nodes.drop_with_fn(alloc, |node| node.known.drop_with(alloc));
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
        self.settled[usize_of(n)].as_ref()
    }

    /// The bounded-parameter call arguments recorded in `inst`'s scan, if `inst` was scanned.
    pub fn bound_args(&self, inst: I) -> &[crate::scan::BoundArg<I>] {
        match self.find(inst).map(|n| &self.nodes[usize_of(n)].known) {
            Some(Known::Scan(s)) => &s.bound_args,
            Some(Known::Summary(_)) | None => &[],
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
        let n = blaze_int::Cast::<usize, u32>::narrow(self.nodes.len())
            .map_err(|_| SolveError::TooManyInstances)?;
        if n == u32::MAX {
            return Err(SolveError::TooManyInstances);
        }
        let mut known = guard(match source.ask(inst).map_err(SolveError::Source)? {
            Answer::Have(k) => k,
            Answer::Need(n) => return Ok(Answer::Need(n)),
        }, alloc);
        // A source may enumerate equivalent sites or parameters in any order.
        // Normalize ties before taking the first witness of each strongest mode.
        let via = match &mut *known {
            Known::Scan(s) => {
                s.calls.sort_unstable_by_key(|c| (c.at.lo, c.at.hi, c.target, c.allocator));
                s.bound_args.sort_unstable_by_key(|a| (a.at.lo, a.at.hi, a.arg, a.bound, a.value));
                &mut s.via
            }
            Known::Summary(s) => &mut s.via,
        };
        via.sort_unstable_by_key(|v| {
            (v.param, v.witness.at.lo, v.witness.at.hi, v.witness.cause)
        });
        let settled = match &*known {
            Known::Summary(s) => {
                let mut summary = Summary {
                    row: s.row,
                    witness: s.witness,
                    via: Vec::with_capacity(s.via.len()),
                    hops: Vec::from_slice(&s.hops),
                };
                for &v in s.via.iter() {
                    add_via(&mut self.via_slot, n, &mut summary, v);
                }
                Some(summary)
            }
            Known::Scan(_) => None,
        };
        self.nodes.push(Node { inst, mark: None, known: LinearGuard::dismiss(known) });
        self.settled.push(settled);
        self.by_inst.insert(inst, n);
        Ok(Answer::Have(n))
    }

    /// The callees of node `n` (none for a recorded summary).
    fn callee(&self, n: u32, k: usize) -> Option<I> {
        match &self.nodes[usize_of(n)].known {
            Known::Scan(s) => s.calls.get(k).map(|c| c.target),
            Known::Summary(_) => None,
        }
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
        if self.settled[usize_of(r)].is_some() {
            return Ok(Answer::Have(()));
        }
        if self.walk.first().map(|&(n, _)| n) != Some(r) {
            // A different request interrupted a pending walk. Keep all completed components.
            while let Some(n) = self.stack.pop() {
                self.nodes[usize_of(n)].mark = None;
            }
            self.walk.clear();
            self.counter = 0;
            self.enter(r);
        }
        while let Some(&(n, k)) = self.walk.last() {
            if let Some(callee) = self.callee(n, k) {
                let c = match self.node(callee, source)? {
                    Answer::Have(c) => c,
                    Answer::Need(need) => return Ok(Answer::Need(need)),
                };
                self.walk.last_mut().expect("active caller").1 += 1;
                if self.settled[usize_of(c)].is_none() {
                    match self.nodes[usize_of(c)].mark {
                        None => self.enter(c),
                        Some(m) => self.lower(n, m.index),
                    }
                }
            } else {
                self.walk.pop();
                let mn = self.nodes[usize_of(n)].mark.expect("active node");
                if let Some(&(parent, _)) = self.walk.last() {
                    self.lower(parent, mn.low);
                }
                if mn.low == mn.index {
                    let mut members = guard(Vec::<u32>::new(), alloc);
                    while let Some(m) = self.stack.pop() {
                        members.push(m);
                        if m == n {
                            break;
                        }
                    }
                    self.settle(&members);
                }
            }
        }
        Ok(Answer::Have(()))
    }

    fn enter(&mut self, n: u32) using alloc: Alloc<'_> {
        let index = self.counter;
        self.counter += 1;
        self.nodes[usize_of(n)].mark = Some(Mark { index, low: index });
        self.stack.push(n);
        self.walk.push((n, 0));
    }

    fn lower(&mut self, n: u32, to: u32) {
        let mark = self.nodes[usize_of(n)].mark.as_mut().expect("active parent");
        mark.low = mark.low.min(to);
    }

    /// Every outgoing edge now points to a settled node or to this component. A mark is
    /// still present exactly for the latter among those targets (Tarjan's root condition).
    fn settle(&mut self, members: &[u32]) using alloc: Alloc<'_> {
        let mut edges = guard(Vec::<Dependency>::new(), alloc);
        for &n in members {
            let Known::Scan(scan) = &self.nodes[usize_of(n)].known else {
                unreachable!("recorded summaries never enter the walk")
            };
            let mask = scan.trusted;
            let mut witness = scan.witness;
            for (i, (_, one)) in EffectSet::WORDS.iter().enumerate() {
                if mask.contains(*one) {
                    witness[i] = None;
                }
            }
            let mut summary = Summary {
                row: scan.row.difference(mask),
                witness,
                via: Vec::new(),
                hops: Vec::from_slice(&scan.hops),
            };
            if !mask.contains(EffectSet::STATE) {
                for &v in scan.via.iter() {
                    add_via(&mut self.via_slot, n, &mut summary, v);
                }
            }
            // A scan appends each substitution once. Check the complete expansion
            // before visiting any range so overlapping ranges from a custom source
            // cannot multiply the work or make the result depend on call order.
            let valid_ranges = scan.calls.iter().try_fold(scan.subs.len(), |left, call| {
                left.checked_sub(scan.subs_of(call)?.len())
            }).is_some();
            for (site, call) in scan.calls.iter().enumerate() {
                let callee = self.find(call.target).expect("walked call");
                if self.nodes[usize_of(callee)].mark.is_some() && !mask.contains(EffectSet::DIVERGE) {
                    let w = Witness { at: call.at, cause: Cause::Recursion { callee: call.target } };
                    summary.word(EffectSet::DIVERGE, w);
                }
                edges.push(Dependency { callee, caller: n, site, sub: None });
                if !call.allocator && !mask.contains(EffectSet::STATE) {
                    match scan.subs_of(call).filter(|_| valid_ranges) {
                        Some(subs) => {
                            for &sub in subs {
                                edges.push(Dependency { callee, caller: n, site, sub: Some(sub) });
                            }
                        }
                        None => {
                            // A malformed source lost the argument roots. Charge global
                            // state rather than assuming the caller owns that memory.
                            let cause = Cause::Call { callee: call.target, via: None };
                            summary.word(EffectSet::STATE, Witness { at: call.at, cause });
                        }
                    }
                }
            }
            let previous = replace_linear(&mut self.settled[usize_of(n)], Some(summary));
            previous.drop_with(alloc);
        }

        // Node IDs depend on which root was asked for first. Order competing
        // witnesses by instance and site instead, including ties at one span.
        edges.sort_unstable_by_key(|e| e.order(&self.nodes));
        let mut pending = guard(Vec::<Change>::new(), alloc);
        for &edge in edges.iter() {
            self.propagate(edge, &mut pending);
        }
        edges.retain_mut(|e| self.nodes[usize_of(e.callee)].mark.is_some());
        edges.sort_unstable_by_key(|e| (e.input(), e.order(&self.nodes)));
        let mut next = 0;
        while let Some(&change) = pending.get(next) {
            next += 1;
            let start = edges.partition_point(|e| e.input() < change);
            for &edge in &edges[start..] {
                if edge.input() != change {
                    break;
                }
                self.propagate(edge, &mut pending);
            }
        }
        for &n in members {
            self.nodes[usize_of(n)].mark = None;
            let summary = self.settled[usize_of(n)].as_mut().expect("settled member");
            summary.via.sort_unstable_by_key(|v| v.param);
            for (slot, v) in summary.via.iter().enumerate() {
                self.via_slot.insert((n, v.param), slot);
            }
        }
    }

    /// One edge reads either the row or one parameter. Each row grows at most EFFECT_BITS
    /// times and each parameter twice, even on a self-call that permutes the parameters.
    fn propagate(&mut self, edge: Dependency, pending: &mut Vec<Change>) using alloc: Alloc<'_> {
        let Dependency { caller, callee, site, sub } = edge;
        let Known::Scan(scan) = &self.nodes[usize_of(caller)].known else {
            unreachable!("only scans have calls")
        };
        let call = scan.calls[site];
        let w = Witness {
            at: call.at,
            cause: Cause::Call { callee: call.target, via: sub.map(|s| s.arg) },
        };
        let source = self.settled[usize_of(callee)].as_ref().expect("initialized callee");
        let words = match sub {
            None => {
                let mask = if call.allocator { scan.trusted.union(EffectSet::STATE) } else { scan.trusted };
                source.row.difference(mask)
            }
            Some(s) => {
                let Some(&slot) = self.via_slot.get(&(callee, s.arg)) else { return };
                let mode = source.via[slot].mode.join(s.floor);
                match s.root {
                    Root::Global => EffectSet::STATE,
                    Root::Param(param) => {
                        let target = self.settled[usize_of(caller)].as_mut().expect("initialized caller");
                        let via = Via { param, mode, witness: w };
                        if add_via(&mut self.via_slot, caller, target, via) {
                            pending.push((caller, Some(param)));
                        }
                        return;
                    }
                }
            }
        };
        let target = self.settled[usize_of(caller)].as_mut().expect("initialized caller");
        if target.word(words, w) {
            pending.push((caller, None));
        }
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
    fn order<I: Copy>(self, nodes: &[Node<I>]) -> (I, u32, u32, I, bool, Option<Sub>) {
        let node = &nodes[usize_of(self.caller)];
        let Known::Scan(scan) = &node.known else {
            unreachable!("only scans have calls")
        };
        let c = scan.calls[self.site];
        (node.inst, c.at.lo, c.at.hi, c.target, c.allocator, self.sub)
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
) -> bool using alloc: Alloc<'_> {
    let key = (node, v.param);
    match slots.get(&key) {
        Some(&slot) => {
            if summary.via[slot].mode >= v.mode {
                return false;
            }
            summary.via[slot] = v;
        }
        None => {
            slots.insert(key, summary.via.len());
            summary.via.push(v);
        }
    }
    true
}

fn usize_of(n: u32) -> usize {
    blaze_int::Cast::<u32, usize>::widen(n)
}
