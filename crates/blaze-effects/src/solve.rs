//! Scans to summaries, bottom-up over the call graph's strongly connected components.
//!
//! A callee is settled before its callers; the bodies of one cycle are settled together, each
//! starting from its own scan and taking its callees' rows and `state` through their parameters
//! until nothing grows (the row only gains words and a parameter's mode only goes from `Excl` to
//! `Shared`, so the loop ends within `5 + 2 * params` rounds a member). A call inside a cycle is
//! `diverge`: it may be entered again before it returns, and no measure is proved.
//!
//! The walk is Tarjan's, kept on an explicit stack. When the [`Source`] cannot answer yet (a
//! callee's record is not made) the solve returns the need; the scans and summaries it has are
//! kept, and the next [`Solver::solve`] starts over from the root on top of them (rule 21: a
//! summary is a per-instance answer keyed by its body, the callees' summaries in `beyond`).
#![blaze::sans_io]

use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith, LinearGuard, replace_linear};
use blaze_ty::effect_ty::{EFFECT_BITS, EffectSet};

use crate::guard;
use crate::facts::Answer;
use crate::scan::{Cause, Root, Scan, Via, Witness, add_via};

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
    known: Known<I>,
}

/// Tarjan's numbers of one node in the current walk.
#[derive(Clone, Copy)]
struct Mark {
    index: u32,
    low: u32,
    on_stack: bool,
}

/// The kept scans and settled summaries, and the walk over them.
/// Use the same allocator for each solve, including retries, and for teardown.
#[blaze::linear]
pub struct Solver<I> {
    /// Every instance met, its scan or summary; sorted by instance (`by_inst`).
    nodes: Vec<Node<I>>,
    by_inst: Vec<(I, u32)>,
    /// The settled summaries by node (`None` until its component is settled).
    settled: Vec<Option<Summary<I>>>,
}

impl<I> DropWith<Alloc<'_>> for Solver<I> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.nodes.drop_with_fn(alloc, |node| node.known.drop_with(alloc));
        self.by_inst.drop_with(alloc);
        self.settled.drop_with_alloc_elems(alloc);
    }
}

impl<I: Copy + Ord + core::fmt::Debug> Solver<I> {
    pub fn new() -> Solver<I> {
        Solver { nodes: Vec::new(), by_inst: Vec::new(), settled: Vec::new() }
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
        self.by_inst.binary_search_by(|(i, _)| i.cmp(&inst)).ok().map(|at| self.by_inst[at].1)
    }

    /// The node of `inst`, asking the source the first time it is met.
    fn node<S: Source<Inst = I>>(
        &mut self,
        inst: I,
        source: &mut S,
    ) -> Result<Answer<u32, S::Need>, SolveError<S::Error>> using alloc: Alloc<'_> {
        let at = match self.by_inst.binary_search_by(|(i, _)| i.cmp(&inst)) {
            Ok(at) => return Ok(Answer::Have(self.by_inst[at].1)),
            Err(at) => at,
        };
        let known = guard(match source.ask(inst).map_err(SolveError::Source)? {
            Answer::Have(k) => k,
            Answer::Need(n) => return Ok(Answer::Need(n)),
        }, alloc);
        let n = blaze_int::Cast::<usize, u32>::narrow(self.nodes.len()).map_err(|_| SolveError::TooManyInstances)?;
        let settled = match &*known {
            Known::Summary(s) => Some(s.copy_in()),
            Known::Scan(_) => None,
        };
        self.nodes.push(Node { inst, known: LinearGuard::dismiss(known) });
        self.settled.push(settled);
        self.by_inst.insert_shift(at, (inst, n));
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
        let mut marks = guard(Vec::<Option<Mark>>::new(), alloc);
        let mut stack = guard(Vec::<u32>::new(), alloc);
        // (node, next call to look at)
        let mut walk = guard(Vec::<(u32, usize)>::new(), alloc);
        let mut counter = 0u32;
        mark(&mut marks, r, &mut counter);
        stack.push(r);
        walk.push((r, 0));

        while let Some(&(n, k)) = walk.last() {
            if let Some(callee) = self.callee(n, k) {
                if let Some(top) = walk.last_mut() {
                    top.1 += 1;
                }
                let c = match self.node(callee, source)? {
                    Answer::Have(c) => c,
                    Answer::Need(need) => return Ok(Answer::Need(need)),
                };
                if self.settled[usize_of(c)].is_some() {
                    continue;
                }
                let seen = marks.get(usize_of(c)).copied().flatten();
                match seen {
                    None => {
                        mark(&mut marks, c, &mut counter);
                        stack.push(c);
                        walk.push((c, 0));
                    }
                    Some(m) if m.on_stack => lower(&mut marks, n, m.index),
                    Some(_) => {}
                }
                continue;
            }
            walk.pop();
            let Some(mn) = marks[usize_of(n)] else { continue };
            if let Some(&(parent, _)) = walk.last() {
                lower(&mut marks, parent, mn.low);
            }
            if mn.low == mn.index {
                let mut members = guard(Vec::<u32>::new(), alloc);
                while let Some(m) = stack.pop() {
                    if let Some(mk) = marks[usize_of(m)].as_mut() {
                        mk.on_stack = false;
                    }
                    members.push(m);
                    if m == n {
                        break;
                    }
                }
                self.settle(&members);
            }
        }
        Ok(Answer::Have(()))
    }

    /// Settles one strongly connected component: every member's callees outside it are settled.
    fn settle(&mut self, members: &[u32]) using alloc: Alloc<'_> {
        let mut work = LinearGuard::new(Vec::<Summary<I>>::with_capacity(members.len()), |v| {
            v.drop_with_alloc_elems(alloc);
        });
        for &m in members {
            let Known::Scan(s) = &self.nodes[usize_of(m)].known else { continue };
            let mask = s.trusted;
            let row = s.row.difference(mask);
            let mut witness = s.witness;
            if !mask.is_pure() {
                for (i, (_, one)) in EffectSet::WORDS.iter().enumerate() {
                    if mask.contains(*one) {
                        witness[i] = None;
                    }
                }
            }
            let mut via = Vec::new();
            if !mask.contains(EffectSet::STATE) {
                via.extend_from_slice(&s.via);
            }
            let hops = Vec::from_slice(&s.hops);
            work.push(Summary { row, witness, via, hops });
        }
        let in_component = |inst: I, nodes: &[Node<I>]| members.iter().position(|&m| nodes[usize_of(m)].inst == inst);
        loop {
            let mut grew = false;
            for (wi, &m) in members.iter().enumerate() {
                let Known::Scan(scan) = &self.nodes[usize_of(m)].known else { continue };
                let mask = scan.trusted;
                for call in scan.calls.iter() {
                    let at = call.at;
                    let peer = in_component(call.target, &self.nodes);
                    if peer.is_some() && !mask.contains(EffectSet::DIVERGE) {
                        let w = Witness { at, cause: Cause::Recursion { callee: call.target } };
                        grew |= work[wi].word(EffectSet::DIVERGE, w);
                    }
                    // The callee's summary: settled outside, or this round's inside.
                    let (row, via): (EffectSet, &[Via<I>]) = match peer {
                        Some(p) => (work[p].row, &[]),
                        None => match self.find(call.target).and_then(|c| self.settled[usize_of(c)].as_ref()) {
                            Some(s) => (s.row, &s.via),
                            None => continue,
                        },
                    };
                    // A peer's via is read below through a copy (it is in `work`, which grows).
                    let mut peer_via = guard(Vec::<Via<I>>::new(), alloc);
                    if let Some(p) = peer {
                        peer_via.extend_from_slice(&work[p].via);
                    }
                    let via: &[Via<I>] = if peer.is_some() { &peer_via } else { via };
                    let hide = if call.allocator { mask.union(EffectSet::STATE) } else { mask };
                    let words = row.difference(hide);
                    let cw = Witness { at, cause: Cause::Call { callee: call.target, via: None } };
                    grew |= work[wi].word(words, cw);
                    if call.allocator || mask.contains(EffectSet::STATE) {
                        continue;
                    }
                    for v in via {
                        let w = Witness { at, cause: Cause::Call { callee: call.target, via: Some(v.param) } };
                        for sub in scan.subs_of(call).iter().filter(|s| s.arg == v.param) {
                            match sub.root {
                                Root::Global => grew |= work[wi].word(EffectSet::STATE, w),
                                Root::Param(j) => {
                                    let mode = sub.floor.join(v.mode);
                                    grew |= add_via(&mut work[wi].via, Via { param: j, mode, witness: w });
                                }
                            }
                        }
                    }
                }
            }
            if !grew {
                break;
            }
        }
        // `work` holds the scanned members in order: hand them out from the back.
        for &m in members.iter().rev() {
            if matches!(self.nodes[usize_of(m)].known, Known::Scan(_)) {
                let previous = replace_linear(&mut self.settled[usize_of(m)], work.pop());
                previous.drop_with(alloc);
            }
        }
    }
}

/// Numbers node `n` and puts it on the stack's marks.
fn mark(marks: &mut Vec<Option<Mark>>, n: u32, counter: &mut u32) using alloc: Alloc<'_> {
    while marks.len() <= usize_of(n) {
        marks.push(None);
    }
    marks[usize_of(n)] = Some(Mark { index: *counter, low: *counter, on_stack: true });
    *counter += 1;
}

fn lower(marks: &mut Vec<Option<Mark>>, n: u32, to: u32) {
    if let Some(m) = marks[usize_of(n)].as_mut() {
        if to < m.low {
            m.low = to;
        }
    }
}

fn usize_of(n: u32) -> usize {
    blaze_int::Cast::<u32, usize>::widen(n)
}
