//! The move check (flow.md section 2): maybe-initialized and maybe-uninitialized as forward
//! bitset dataflows over the places, the three findings, and the drop kind drop elaboration reads.
//!
//! The rule (the Reference, "Moved and copied types"): "After moving out of a place expression
//! that evaluates to a local variable, the location is deinitialized and cannot be read from
//! again until it is reinitialized", and "Only the following place expressions may be moved out
//! of: ... Fields of a place expression which can be moved out of and don't implement `Drop`.
//! The result of dereferencing an expression with type `Box<T>` ...".
#![blaze::sans_io]

use blaze_own::{DropWith, Erased, LinearGuard, Vec, cap::Soa};
use core::alloc::Allocator;

use crate::bits::{self, BitWorklist, BlockBits};
use crate::ScratchVec;
use crate::flow::{Block, BorrowKind, Bound, Flow, Local, Operand, Place, Point, Proj, Span, Stmt, StmtKind, Value};
use crate::record::Plant;

/// Why a place may not be moved out of.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum MoveOut {
    /// Through a reference or raw pointer: a borrow.
    Deref,
    Index,
    /// A field of a type that implements `Drop`.
    DropField,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum MoveFindingKind {
    /// A read, move or borrow of a place that may be (partly) uninitialized.
    UseOfMoved,
    MoveOut(MoveOut),
    /// An assignment to a part of a place that may be uninitialized.
    AssignToMovedPart,
}

/// A move finding: what, which place, where (an item-relative range).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct MoveFinding {
    pub at: Point,
    pub place: Place,
    pub kind: MoveFindingKind,
    pub span: Span,
}

/// What drop elaboration does at a `Drop p` (flow.md section 2).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DropKind {
    /// Initialized on every path: drop it.
    Static,
    /// Initialized on no path: nothing.
    Nothing,
    /// Initialized on some paths: a drop behind a flag.
    Flag,
    /// Initialized but a part moved out: drop the initialized parts.
    Open,
}

/// Compact DFS Euler-tour index of the place forest, built once in `O(P)`:
/// `order[enter[p]..exit[p]]` is `p` followed by all strict descendants of `p`.
pub(crate) struct PlaceSubtrees<A: Allocator> {
    enter: ScratchVec<u32, A>,
    exit: ScratchVec<u32, A>,
    order: ScratchVec<u32, A>,
}

impl<A: Allocator + Copy> PlaceSubtrees<A> {
    pub(crate) fn new_in<B: Allocator>(flow: &Flow<B>, alloc: A) -> Self {
        let m = flow.places.len();
        let mut enter = ScratchVec::with_capacity_in(m, alloc);
        enter.resize(m, 0u32);
        let mut exit = ScratchVec::with_capacity_in(m, alloc);
        exit.resize(m, 0u32);
        let mut order = ScratchVec::with_capacity_in(m, alloc);
        if m == 0 {
            return Self { enter, exit, order };
        }
        // Build CSR of direct children for each place.
        let mut child_off = ScratchVec::with_capacity_in(m + 1, alloc);
        child_off.resize(m + 1, 0u32);
        for row in flow.places.iter() {
            if let Some(par) = row.parent {
                child_off[par.index()] += 1;
            }
        }
        let mut end = 0u32;
        for c in child_off[..m].iter_mut() {
            end += *c;
            *c = end;
        }
        child_off[m] = end;
        let mut children = ScratchVec::with_capacity_in(crate::wide(end), alloc);
        children.resize(crate::wide(end), 0u32);
        for q in (0..m).rev() {
            if let Some(par) = flow.places[q].parent {
                let p = par.index();
                child_off[p] -= 1;
                children[crate::wide(child_off[p])] = crate::low32(q);
            }
        }
        // Iterative DFS over all roots (`parent == None`).
        let mut stack = ScratchVec::with_capacity_in(m, alloc);
        for root in 0..m {
            if flow.places[root].parent.is_some() {
                continue;
            }
            enter[root] = crate::low32(order.len());
            order.push(crate::low32(root));
            stack.push((crate::low32(root), child_off[root]));
            while let Some((node, next)) = stack.last_mut() {
                let u = crate::wide(*node);
                if *next < child_off[u + 1] {
                    let c = crate::wide(children[crate::wide(*next)]);
                    *next += 1;
                    enter[c] = crate::low32(order.len());
                    order.push(crate::low32(c));
                    stack.push((crate::low32(c), child_off[c]));
                } else {
                    exit[u] = crate::low32(order.len());
                    stack.pop();
                }
            }
        }
        Self { enter, exit, order }
    }
}

impl<A: Allocator> PlaceSubtrees<A> {
    #[inline]
    pub(crate) fn subtree(&self, p: Place) -> &[u32] {
        let i = p.index();
        &self.order[crate::wide(self.enter[i])..crate::wide(self.exit[i])]
    }

    #[inline]
    pub(crate) fn descendants(&self, p: Place) -> &[u32] {
        let i = p.index();
        &self.order[crate::wide(self.enter[i]) + 1..crate::wide(self.exit[i])]
    }

    /// An out pointer is a value distinct from the caller's memory. Moving it or
    /// ending its storage lifetime leaves the pointee obligation unchanged.
    #[inline]
    pub(crate) fn value_places<B: Allocator>(&self, flow: &Flow<B>, p: Place) -> &[u32] {
        let places = self.subtree(p);
        if flow.is_out_root(p) { &places[..1] } else { places }
    }

    /// Whether `a` is `b` or an ancestor of `b` in the place forest, in `O(1)`.
    #[inline]
    pub(crate) fn is_prefix(&self, a: Place, b: Place) -> bool {
        let ea = self.enter[a.index()];
        let eb = self.enter[b.index()];
        ea <= eb && eb < self.exit[a.index()]
    }
}

/// Sparse reaching definitions. An absent local is plain, *not* an unreachable
/// predecessor. A mutable escape survives replacement within one storage lifetime.
#[derive(Clone, Copy, PartialEq, Eq)]
enum OutDef {
    Plain,
    Target(Place),
    Ambiguous,
    EscapedPlain,
    EscapedOut,
}

impl OutDef {
    fn escaped(self) -> bool {
        matches!(self, Self::EscapedPlain | Self::EscapedOut)
    }

    fn value(self) -> Self {
        match self {
            Self::EscapedPlain => Self::Plain,
            Self::EscapedOut => Self::Ambiguous,
            Self::Plain | Self::Target(_) | Self::Ambiguous => self,
        }
    }

    fn escape(self) -> Self {
        if self.value() == Self::Plain { Self::EscapedPlain } else { Self::EscapedOut }
    }

    fn join(self, other: Self) -> Self {
        if self == other {
            self
        } else if self.escaped() || other.escaped() {
            if self.value() == Self::Plain && other.value() == Self::Plain {
                Self::EscapedPlain
            } else {
                Self::EscapedOut
            }
        } else {
            Self::Ambiguous
        }
    }
}

type OutRow<A> = ScratchVec<(Local, OutDef), A>;

fn out_def(row: &[(Local, OutDef)], local: Local) -> OutDef {
    match row.binary_search_by_key(&local, |e| e.0) {
        Ok(i) => row[i].1,
        Err(_) => OutDef::Plain,
    }
}

fn set_out<A: Allocator>(row: &mut OutRow<A>, local: Local, def: OutDef) {
    match row.binary_search_by_key(&local, |e| e.0) {
        Ok(i) => {
            if row[i].1.escaped() {
                row[i].1 = row[i].1.join(def);
            } else if def == OutDef::Plain {
                row.remove_shift(i);
            } else {
                row[i].1 = def;
            }
        }
        Err(i) => {
            if def != OutDef::Plain {
                row.insert_shift(i, (local, def));
            }
        }
    }
}

/// Only retain facts queried by a call or projection, keyed by statement and local.
pub(crate) struct OutTargets<A: Allocator> {
    uses: ScratchVec<OutRow<A>, A>,
    /// Interned projections ordered by (parent, projection), for rebasing alias suffixes.
    projections: ScratchVec<Place, A>,
}

impl<A: Allocator + Copy> OutTargets<A> {
    pub(crate) fn new_in<B: Allocator>(flow: &Flow<B>, alloc: A) -> Self {
        let mut uses: ScratchVec<OutRow<A>, A> = ScratchVec::new_in(alloc);
        let mut projections = ScratchVec::new_in(alloc);
        if flow.blocks.is_empty() || (!flow.out_params.iter().any(|l| l.0 > 0 && l.0 <= flow.args)
            && !flow.loans.iter().any(|l| l.kind == BorrowKind::Out))
        {
            return Self { uses, projections };
        }
        uses.reserve(flow.stmts.len());
        for _ in 0..flow.stmts.len() {
            uses.push(ScratchVec::new_in(alloc));
        }
        let mut entries: ScratchVec<OutRow<A>, A> = ScratchVec::new_in(alloc);
        entries.reserve(flow.blocks.len());
        for _ in 0..flow.blocks.len() {
            entries.push(ScratchVec::new_in(alloc));
        }
        let index_suffixes = flow.places.iter().any(|p| p.depth > 1);
        for (i, p) in flow.places.iter().enumerate() {
            if index_suffixes && p.parent.is_some() {
                projections.push(Place(crate::low32(i)));
            }
            if p.depth == 1 && p.proj == Some(Proj::Deref) && flow.is_out_root(flow.local_place(p.local)) {
                set_out(&mut entries[0], p.local, OutDef::Target(Place(crate::low32(i))));
            }
        }
        projections.sort_unstable_by_key(|&p| {
            let row = flow.place(p);
            (row.parent, row.proj)
        });
        let mut reached = ScratchVec::new_in(alloc);
        reached.resize(flow.blocks.len(), false);
        reached[0] = true;
        let mut work = BitWorklist::new_in(flow.blocks.len(), alloc);
        work.push(0);
        let mut row: OutRow<A> = ScratchVec::new_in(alloc);
        // After first reach each entry fact can only lose uniqueness or gain escape.
        while let Some(b) = work.pop_min() {
            row.clear();
            row.extend_from_slice(&entries[b]);
            let block = flow.blocks[b];
            for si in block.start..block.end {
                let facts = &mut uses[crate::wide(si)];
                facts.clear();
                let mut observe = |p: Place| {
                    let local = flow.place(p).local;
                    let def = out_def(&row, local);
                    if def != OutDef::Plain {
                        set_out(facts, local, def);
                    }
                    def.value()
                };
                let mut read = |op: Operand| match op {
                    Operand::Const => OutDef::Plain,
                    Operand::Move(p) | Operand::Copy(p) => {
                        let def = observe(p);
                        // A call may pass the stored reference directly as *r.
                        // Retain the slot's provenance even without a temporary.
                        if let OutDef::Target(slot) = def {
                            if flow.deref_below(p, 0) {
                                observe(slot);
                            }
                        }
                        if flow.place(p).parent.is_some() && def != OutDef::Plain {
                            OutDef::EscapedOut
                        } else {
                            def
                        }
                    }
                };
                let kill = |row: &mut OutRow<A>, p: Place| {
                    let r = flow.place(p);
                    if r.parent.is_none() {
                        set_out(row, r.local, OutDef::Plain);
                    }
                };
                match flow.stmt(Stmt(si)).kind {
                    StmtKind::Assign { dest, value } => {
                        let raw = flow.raw_address(Stmt(si));
                        let def = match value {
                            Value::Use(op) => read(op),
                            Value::Aggregate(ops) => {
                                let mut aggregate = OutDef::Plain;
                                if let Some((place, _)) = raw {
                                    // Raw pointers can escape but never designate definite out arguments.
                                    if observe(place) != OutDef::Plain {
                                        aggregate = OutDef::EscapedOut;
                                    }
                                } else {
                                    for &op in flow.ops(ops) {
                                        // Observe every operand, even after finding an out reference.
                                        if read(op) != OutDef::Plain {
                                            aggregate = OutDef::EscapedOut;
                                        }
                                    }
                                }
                                aggregate
                            }
                            Value::Borrow { place, kind, .. } => {
                                let src = observe(place);
                                let p = flow.place(place);
                                if kind != BorrowKind::Out {
                                    if src == OutDef::Plain {
                                        OutDef::Plain
                                    } else if !flow.deref_below(place, 0) {
                                        OutDef::EscapedOut
                                    } else if let OutDef::Target(slot) = src {
                                        if observe(slot) != OutDef::Plain {
                                            OutDef::EscapedOut
                                        } else {
                                            OutDef::Plain
                                        }
                                    } else {
                                        OutDef::EscapedOut
                                    }
                                } else if p.depth == 1 && p.proj == Some(Proj::Deref) && src != OutDef::Plain {
                                    src
                                } else if p.parent.is_some() && src != OutDef::Plain {
                                    OutDef::Ambiguous
                                } else {
                                    OutDef::Target(place)
                                }
                            }
                        };
                        // Resolve the address before consuming any moved operands.
                        let address = observe(dest);
                        let writable = match value {
                            Value::Borrow {
                                kind: BorrowKind::Mut | BorrowKind::TwoPhase | BorrowKind::Out, place, ..
                            } => Some(place),
                            Value::Aggregate(_) => raw.and_then(|(place, mutable)| mutable.then_some(place)),
                            Value::Use(_) | Value::Borrow { kind: BorrowKind::Shared | BorrowKind::Shallow, .. } => None,
                        };
                        if let Some(place) = writable {
                            let p = flow.place(place);
                            if p.parent.is_none() {
                                let escaped = out_def(&row, p.local).escape();
                                set_out(&mut row, p.local, escaped);
                            }
                        }
                        if raw.is_none() {
                            for_each_operand(flow, value, |o| {
                                if let Operand::Move(p) = o {
                                    kill(&mut row, p);
                                }
                            });
                        }
                        let d = flow.place(dest);
                        if d.parent.is_none() {
                            set_out(&mut row, d.local, def);
                        } else if def != OutDef::Plain {
                            if !flow.deref_below(dest, 0) {
                                set_out(&mut row, d.local, OutDef::EscapedOut);
                            } else if let OutDef::Target(slot) = address {
                                set_out(&mut row, flow.place(slot).local, OutDef::EscapedOut);
                            } else {
                                // An unknown pointer can replace any address-taken slot.
                                for (_, slot) in row.iter_mut() {
                                    if slot.escaped() {
                                        *slot = OutDef::EscapedOut;
                                    }
                                }
                            }
                        }
                    }
                    StmtKind::Call { args, dest } => {
                        for &op in flow.ops(args) {
                            read(op);
                        }
                        observe(dest);
                        for &op in flow.ops(args) {
                            if let Operand::Move(p) = op {
                                kill(&mut row, p);
                            }
                        }
                        kill(&mut row, dest);
                    }
                    StmtKind::StorageLive(l) | StmtKind::StorageDead(l) => {
                        // The slot itself expires, including any escape of its address.
                        if let Ok(i) = row.binary_search_by_key(&l, |e| e.0) {
                            row.remove_shift(i);
                        }
                    }
                    StmtKind::Drop(p) => {
                        observe(p);
                        kill(&mut row, p);
                    }
                    StmtKind::Mention(p) | StmtKind::Switch { on: p, .. } => {
                        observe(p);
                    }
                    StmtKind::Activate(_) | StmtKind::Goto(_) | StmtKind::Return
                    | StmtKind::Unreachable | StmtKind::Suspend { .. } => {}
                }
            }
            flow.for_each_block_succ(Block(crate::low32(b)), |succ| {
                let i = succ.index();
                let entry = &mut entries[i];
                if !reached[i] {
                    reached[i] = true;
                    entry.extend_from_slice(&row);
                    work.push(i);
                } else {
                    let mut changed = false;
                    for (l, old) in entry.iter_mut() {
                        let new = old.join(out_def(&row, *l));
                        changed |= new != *old;
                        *old = new;
                    }
                    for &(l, def) in row.iter() {
                        if out_def(entry, l) == OutDef::Plain {
                            set_out(entry, l, OutDef::Plain.join(def));
                            changed = true;
                        }
                    }
                    if changed {
                        work.push(i);
                    }
                }
            });
        }
        Self { uses, projections }
    }
}

impl<A: Allocator> OutTargets<A> {
    fn at(&self, s: Stmt, l: Local) -> OutDef {
        self.uses.get(s.index()).map_or(OutDef::Plain, |row| out_def(row, l).value())
    }

    /// A plain argument has no output effect. An unresolved output cannot
    /// establish definite initialization or rule out a linear obligation.
    pub(crate) fn for_operand<B: Allocator>(
        &self, flow: &Flow<B>, s: Stmt, o: Operand,
    ) -> Result<Option<Place>, ()> {
        let p = match o {
            Operand::Move(p) | Operand::Copy(p) => p,
            Operand::Const => return Ok(None),
        };
        let row = flow.place(p);
        match self.at(s, row.local) {
            OutDef::Target(target) if row.parent.is_none() => Ok(Some(target)),
            OutDef::Target(slot) if flow.deref_below(p, 0)
                && self.at(s, flow.place(slot).local) != OutDef::Plain => Err(()),
            OutDef::Target(_) | OutDef::Plain | OutDef::EscapedPlain => Ok(None),
            OutDef::Ambiguous | OutDef::EscapedOut => Err(()),
        }
    }

    pub(crate) fn alias_target<B: Allocator>(
        &self, flow: &Flow<B>, s: Stmt, p: Place,
    ) -> Result<Option<Place>, ()> {
        let row = flow.place(p);
        if self.uses.is_empty() || row.parent.is_none() || flow.is_out_root(flow.local_place(row.local)) {
            return Ok(None);
        }
        let mut target = match self.at(s, row.local) {
            OutDef::Plain | OutDef::EscapedPlain => return Ok(None),
            OutDef::Target(target) => target,
            OutDef::Ambiguous | OutDef::EscapedOut => {
                // Includes a dereference directly through an aggregate field.
                return if flow.deref_below(p, 0) { Err(()) } else { Ok(None) };
            }
        };
        if flow.place(flow.ancestor(p, 1)).proj != Some(Proj::Deref) {
            return Ok(None);
        }
        // Only *r denotes the whole target. Without a matching interned
        // subplace we cannot represent the effect safely.
        for depth in 2..=row.depth {
            let proj = flow.place(flow.ancestor(p, depth)).proj;
            let i = self.projections.binary_search_by_key(&(Some(target), proj), |&q| {
                let child = flow.place(q);
                (child.parent, child.proj)
            }).map_err(|_| ())?;
            target = self.projections[i];
        }
        Ok(Some(target))
    }

    /// Read the current pointer and the canonical storage it names. A projected
    /// bit under the alias can be stale after a write through a different alias.
    pub(crate) fn read_uninit<B: Allocator>(
        &self, flow: &Flow<B>, s: Stmt, p: Place,
        pointer_uninit: impl FnOnce(Place) -> bool,
        overlaps_uninit: impl FnOnce(Place) -> bool,
    ) -> bool {
        let root = flow.local_place(flow.place(p).local);
        match self.alias_target(flow, s, p) {
            Err(()) => true,
            Ok(Some(target)) => pointer_uninit(root) || overlaps_uninit(target),
            Ok(None) => (flow.is_out_root(root) && pointer_uninit(root)) || overlaps_uninit(p),
        }
    }

    /// A field write may replace a dropped field, but requires a live container.
    pub(crate) fn alias_parent<B: Allocator>(
        &self, flow: &Flow<B>, s: Stmt, p: Place,
    ) -> Result<Option<Place>, ()> {
        let target = self.alias_target(flow, s, p)?;
        if flow.place(p).depth <= 1 {
            return Ok(None);
        }
        Ok(target.and_then(|q| flow.place(q).parent))
    }

    /// An inner dereference also reads the pointer stored in the target.
    /// Stop at *r: the old owner of the out pointer may itself have moved.
    pub(crate) fn for_each_pointer_prefix<B: Allocator>(
        &self, flow: &Flow<B>, s: Stmt, p: Place, mut f: impl FnMut(Place),
    ) {
        let mut mapped = None;
        for_each_pointer_prefix(flow, p, |q| {
            f(q);
            if flow.place(q).depth > 0 {
                if let Some(target) = mapped {
                    mapped = flow.place(target).parent;
                } else if let Ok(Some(target)) = self.alias_target(flow, s, q) {
                    mapped = Some(target);
                }
                if let Some(target) = mapped {
                    f(target);
                }
            }
        });
    }
}

/// In evaluation order, report the value writes (true) and kills (false).
/// Normal-return writes through out arguments follow all operand moves.
#[inline]
pub(crate) fn for_each_init_effect<B: Allocator, C: Allocator>(
    flow: &Flow<B>,
    out_targets: &OutTargets<C>,
    s: Stmt,
    mut effect: impl FnMut(Place, bool),
) {
    let dest = match flow.stmt(s).kind {
        StmtKind::Assign { dest, value } => {
            if flow.raw_address(s).is_none() {
                for_each_operand(flow, value, |o| {
                    if let Operand::Move(p) = o {
                        effect(p, false);
                    }
                });
            }
            dest
        }
        StmtKind::Call { args, dest } => {
            for &o in flow.ops(args) {
                if let Operand::Move(p) = o {
                    effect(p, false);
                }
            }
            for &o in flow.ops(args) {
                if let Ok(Some(target)) = out_targets.for_operand(flow, s, o) {
                    effect(target, true);
                }
            }
            dest
        }
        StmtKind::StorageLive(l) | StmtKind::StorageDead(l) => return effect(flow.local_place(l), false),
        StmtKind::Drop(p) => {
            effect(p, false);
            if let Ok(Some(target)) = out_targets.alias_target(flow, s, p) {
                effect(target, false);
            }
            return;
        }
        StmtKind::Activate(_) | StmtKind::Mention(_) | StmtKind::Goto(_)
        | StmtKind::Switch { .. } | StmtKind::Return | StmtKind::Unreachable
        | StmtKind::Suspend { .. } => return,
    };
    effect(dest, true);
    if let Ok(Some(target)) = out_targets.alias_target(flow, s, dest) {
        effect(target, true);
    }
}

/// Calls `f` on each local whose initialization state statement `s` observes (reads, borrows,
/// switches on, drops, or assigns into a proper part of).
#[inline]
fn for_each_observed_local<B: Allocator, C: Allocator>(
    flow: &Flow<B>,
    out_targets: &OutTargets<C>,
    s: Stmt,
    mut f: impl FnMut(Local),
) {
    let mut observe = |p: Place| {
        f(flow.place(p).local);
        if let Ok(Some(target)) = out_targets.alias_target(flow, s, p) {
            f(flow.place(target).local);
        }
    };
    match flow.stmt(s).kind {
        StmtKind::Assign { dest, value } => {
            if let Some(place) = flow.addressed_place(s) {
                observe(place);
            } else {
                for_each_operand(flow, value, |o| {
                    if let Operand::Copy(p) | Operand::Move(p) = o {
                        observe(p);
                    }
                });
            }
            if flow.place(dest).depth > 0 {
                observe(dest);
            }
        }
        StmtKind::Call { args, dest } => {
            for &o in flow.ops(args) {
                if let Operand::Copy(p) | Operand::Move(p) = o {
                    observe(p);
                }
            }
            if flow.place(dest).depth > 0 {
                observe(dest);
            }
        }
        StmtKind::Drop(p) => observe(p),
        StmtKind::Switch { on, .. } => observe(on),
        StmtKind::Return => {
            f(Local(0));
            for &l in &flow.out_params {
                if l.0 >= 1 && l.0 <= flow.args {
                    f(l);
                }
            }
        }
        StmtKind::StorageLive(_) | StmtKind::StorageDead(_) | StmtKind::Activate(_)
        | StmtKind::Mention(_) | StmtKind::Goto(_) | StmtKind::Unreachable
        | StmtKind::Suspend { .. } => {}
    }
}

/// Compact CSR mapping each `Local` to the sorted (non-decreasing) `Stmt` indices in the body
/// that initialize or deinitialize any place of that local. Built once in `O(S + ops)`.
pub(crate) struct LocalMods<A: Allocator> {
    offsets: ScratchVec<usize, A>,
    stmts: ScratchVec<Stmt, A>,
}

impl<A: Allocator + Copy> LocalMods<A> {
    fn new_in<B: Allocator, C: Allocator>(flow: &Flow<B>, out_targets: &OutTargets<C>, alloc: A) -> Result<Self, Bound> {
        let locals = usize::try_from(flow.locals).unwrap_or(0);
        let n = flow.stmts.len();
        let mut offsets = ScratchVec::with_capacity_in(locals + 1, alloc);
        offsets.resize(locals + 1, 0usize);
        if locals == 0 || n == 0 {
            return Ok(Self { offsets, stmts: ScratchVec::new_in(alloc) });
        }
        for s in 0..n {
            for_each_init_effect(flow, out_targets, Stmt(crate::low32(s)), |p, _| {
                let count = &mut offsets[flow.place(p).local.index()];
                *count = count.saturating_add(1);
            });
        }
        let mut total = 0usize;
        for c in offsets[..locals].iter_mut() {
            let max_entries = (usize::MAX / 2) / core::mem::size_of::<Stmt>();
            total = total.checked_add(*c).filter(|&n| n <= max_entries).ok_or(Bound::Passes {
                what: "move statement entries",
                limit: crate::count64(max_entries),
            })?;
            *c = total;
        }
        offsets[locals] = total;
        let mut stmts = ScratchVec::with_capacity_in(total, alloc);
        stmts.resize(total, Stmt(0));
        // Iterate statements in reverse so decrementing CSR cursors leaves each row sorted ascending.
        for s in (0..n).rev() {
            let stmt = Stmt(crate::low32(s));
            for_each_init_effect(flow, out_targets, stmt, |p, _| {
                let li = flow.place(p).local.index();
                offsets[li] -= 1;
                stmts[offsets[li]] = stmt;
            });
        }
        Ok(Self { offsets, stmts })
    }
}

impl<A: Allocator> LocalMods<A> {
    #[inline]
    fn row(&self, l: Local) -> Option<&[Stmt]> {
        let i = l.index();
        let start = *self.offsets.get(i)?;
        let end = *self.offsets.get(i.checked_add(1)?)?;
        self.stmts.get(start..end)
    }
}

/// Encoded per-place tracking class in [`Inits::place_slot`]:
/// - `SLOT_DEFAULT`: place never exits any reachable block (with successors) in a non-default
///   state, so its entry state at every reachable block is `(is_arg, !is_arg)`.
/// - `slot < SLOT_SINGLE_BASE`: cross-block tracked place at column `slot` in `alt` / `killed`.
/// - `SLOT_SINGLE_BASE <= slot < SLOT_DEFAULT`: single-block escape place modified only in
///   `Block(slot - SLOT_SINGLE_BASE)` and never observed outside that block.
const SLOT_DEFAULT: u32 = u32::MAX;
pub(crate) const SLOT_SINGLE_BASE: u32 = 1u32 << 31;

/// The two dataflows' entry states, one row per basic block, stored in compact delta-from-default
/// coordinates `(alt, killed)` over only genuinely cross-block places:
/// - For non-args (`default = (init=0, uninit=1)`): `init = alt`, `uninit = !killed`.
/// - For args (`default = (init=1, uninit=0)`): `init = !killed`, `uninit = alt`.
///
/// Every place in its entry-default state has `(alt, killed) = (0, 0)`, so both tables stay
/// sparse when `blocks * tracked_words` exceeds [`crate::bits::DENSE_WORD_LIMIT`].
pub struct Inits<A: Allocator> {
    alt: BlockBits<A>,
    killed: BlockBits<A>,
    place_slot: ScratchVec<u32, A>,
    pub reached: Vec<bool, A>,
    in_cycle: ScratchVec<bool, A>,
    eb_blk: Block,
    pub(crate) subtrees: PlaceSubtrees<A>,
    pub(crate) local_mods: LocalMods<A>,
    pub(crate) out_targets: OutTargets<A>,
}

impl<A: Allocator> Inits<A> {
    #[cfg(test)]
    pub(crate) fn is_sparse(&self) -> bool {
        self.alt.is_sparse() || self.killed.is_sparse()
    }

    #[cfg(test)]
    pub(crate) fn tracked_places(&self) -> usize {
        self.place_slot.iter().filter(|&&s| s < SLOT_SINGLE_BASE).count()
    }

    /// Returns `(maybe_init, maybe_uninit)` for place `q` on entry to basic block `b`.
    #[inline]
    pub fn block_entry_state<B: Allocator>(&self, flow: &Flow<B>, b: Block, q: Place) -> (bool, bool) {
        if q.index() >= flow.places.len() || q.index() >= self.place_slot.len() {
            return (true, true);
        }
        if !self.reached.get(b.index()).copied().unwrap_or(false) {
            return (false, false);
        }
        let is_arg = flow.is_entry_initialized(q);
        let slot = self.place_slot.get(q.index()).copied().unwrap_or(SLOT_DEFAULT);
        if slot == SLOT_DEFAULT {
            return (is_arg, !is_arg);
        }
        if slot < SLOT_SINGLE_BASE {
            let col = crate::wide(slot);
            let alt = self.alt.get(b, col);
            let killed = self.killed.get(b, col);
            return if is_arg { (!killed, alt) } else { (alt, !killed) };
        }
        let b0 = Block(slot - SLOT_SINGLE_BASE);
        if b == b0 {
            let cyc = self.in_cycle.get(b0.index()).copied().unwrap_or(false);
            return if cyc { (true, true) } else { (is_arg, !is_arg) };
        }
        self.single_block_entry_state(flow, b0, b, is_arg)
    }

    /// Exact off-block entry state for a Class-1 place whose sole modifying block (with outgoing
    /// edges) is `b0` under union (`Plant::None`). Only reached if a caller queries `q` in a block
    /// `b != b0` that never observes `q`.
    #[cold]
    fn single_block_entry_state<B: Allocator>(
        &self,
        flow: &Flow<B>,
        b0: Block,
        b: Block,
        is_arg: bool,
    ) -> (bool, bool) {
        let nb = flow.blocks.len();
        if self.reached.len() != nb || self.eb_blk.index() >= nb || flow.validate().is_err() {
            return (true, true);
        }
        let alloc = self.reached.allocator();
        let mut seen = ScratchVec::with_capacity_in(nb, alloc);
        seen.resize(nb, false);
        let mut stack = ScratchVec::new_in(alloc);

        // `alt`: exists a path of length >= 1 from `b0` to `b`.
        let mut alt = false;
        flow.for_each_block_succ(b0, |s| {
            let si = s.index();
            if !seen[si] {
                seen[si] = true;
                stack.push(s);
            }
        });
        while let Some(u) = stack.pop() {
            if u == b {
                alt = true;
                break;
            }
            flow.for_each_block_succ(u, |v| {
                let vi = v.index();
                if !seen[vi] {
                    seen[vi] = true;
                    stack.push(v);
                }
            });
        }

        // `default_present`: exists a path from `self.eb_blk` to `b` that traverses no outgoing
        // edge of `b0`.
        seen.fill(false);
        stack.clear();
        let mut default_present = false;
        if self.eb_blk == b {
            default_present = true;
        } else if self.eb_blk != b0 {
            seen[self.eb_blk.index()] = true;
            stack.push(self.eb_blk);
            while let Some(u) = stack.pop() {
                if u == b {
                    default_present = true;
                    break;
                }
                if u == b0 {
                    continue;
                }
                flow.for_each_block_succ(u, |v| {
                    let vi = v.index();
                    if !seen[vi] {
                        seen[vi] = true;
                        stack.push(v);
                    }
                });
            }
        }

        if is_arg { (default_present, alt) } else { (alt, default_present) }
    }

    /// Materializes block `b`'s full `(init, uninit)` bit vectors across `0..flow.places.len()`.
    pub fn copy_block_entry<B: Allocator>(
        &self,
        flow: &Flow<B>,
        b: Block,
        init_out: &mut [u64],
        uninit_out: &mut [u64],
    ) {
        init_out.fill(0);
        uninit_out.fill(0);
        if !self.reached.get(b.index()).copied().unwrap_or(false) {
            return;
        }
        for q in 0..flow.places.len() {
            let (i, u) = self.block_entry_state(flow, b, Place(crate::low32(q)));
            if i {
                bits::put(init_out, q, true);
            }
            if u {
                bits::put(uninit_out, q, true);
            }
        }
    }

    /// Returns `(maybe_init, maybe_uninit)` for place `q` on entry to statement `s` inside
    /// reachable basic block `b`.
    ///
    /// Because intra-block transfer only overwrites each place independently with `(true, false)`
    /// or `(false, true)`, the latest statement in `block.start..s` whose target or moved operand
    /// is a prefix of `q` determines `q`'s state; if none does, block `b`'s entry state holds.
    pub fn place_state_at<B: Allocator>(&self, flow: &Flow<B>, b: Block, s: Stmt, q: Place) -> (bool, bool) {
        let Some(block) = flow.blocks.get(b.index()) else { return (true, true) };
        if s.0 < block.start || s.0 > block.end || q.index() >= flow.places.len() || q.index() >= self.place_slot.len() {
            return (true, true);
        }
        let start = block.start;
        if s.0 > start {
            let Some(mods) = self.local_mods.row(flow.place(q).local) else { return (true, true) };
            let end = mods.partition_point(|&t| t < s);
            let mut prev = u32::MAX;
            for &t in mods[..end].iter().rev() {
                if t.0 < start {
                    break;
                }
                if t.0 == prev {
                    continue;
                }
                prev = t.0;
                if t.index() >= flow.stmts.len() {
                    return (true, true);
                }
                let mut last = None;
                for_each_init_effect(flow, &self.out_targets, t, |p, on| {
                    if p == q || (self.subtrees.is_prefix(p, q) && !flow.is_out_root(p)) {
                        last = Some((on, !on));
                    }
                });
                if let Some(state) = last {
                    return state;
                }
            }
        }
        self.block_entry_state(flow, b, q)
    }

    /// `drop p` at `s` may run a destructor: `s` is reached and some part of `p` (itself or a
    /// place below it) may be initialized on entry to it. A drop of a place moved out on every
    /// path is no use of it (drop elaboration removes it; RFC 2094, "liveness": a variable is
    /// drop-live only where it may be initialized).
    pub fn drop_may_run<B: Allocator>(&self, flow: &Flow<B>, s: Stmt, p: Place) -> bool {
        let Some(&b) = flow.stmt_block.get(s.index()) else { return true };
        if p.index() >= flow.places.len() || p.index() >= self.place_slot.len() || b.index() >= self.reached.len() {
            return true;
        }
        if !self.reached[b.index()] {
            return false;
        }
        let target = match self.out_targets.alias_target(flow, s, p) {
            Ok(Some(target)) => target,
            Ok(None) => p,
            Err(()) => return true,
        };
        self.subtrees.value_places(flow, target).iter().any(|&q| self.place_state_at(flow, b, s, Place(q)).0)
    }
}

/// Visits structural operands. Handle raw addresses before calling this:
/// their aggregate edge is for reachability only.
pub fn for_each_operand<A: Allocator>(flow: &Flow<A>, value: Value, mut f: impl FnMut(Operand)) {
    match value {
        Value::Use(o) => f(o),
        Value::Borrow { .. } => {}
        Value::Aggregate(ops) => {
            for o in flow.ops(ops) {
                f(*o);
            }
        }
    }
}

/// The transfer of one statement on (init, uninit).
pub fn transfer<A: Allocator>(flow: &Flow<A>, s: Stmt, init: &mut [u64], uninit: &mut [u64]) {
    if flow.validate().is_err() || s.index() >= flow.stmts.len() {
        init.fill(u64::MAX);
        uninit.fill(u64::MAX);
        return;
    }
    let out_targets = OutTargets::new_in(flow, flow.stmts.allocator());
    for_each_init_effect(flow, &out_targets, s, |p, on| {
        if flow.is_out_root(p) {
            bits::put(init, p.index(), on);
            bits::put(uninit, p.index(), !on);
        } else {
            for q in 0..flow.places.len() {
                if flow.is_prefix(p, Place(crate::low32(q))) {
                    bits::put(init, q, on);
                    bits::put(uninit, q, !on);
                }
            }
        }
    });
}

/// Computes the exact net exit effect (`1 = GenInit`, `2 = GenDeinit`) of block `blk` for every
/// place it modifies, recording each distinct modified place once in `touched`.
fn summarize_block_mods<A: Allocator, B: Allocator>(
    flow: &Flow<A>,
    subtrees: &PlaceSubtrees<B>,
    out_targets: &OutTargets<B>,
    blk: Block,
    last_eff: &mut [u8],
    touched: &mut ScratchVec<u32, B>,
) {
    let range = flow.blocks[blk.index()];
    let mut mark = |p: Place, on: bool| {
        for &q in subtrees.value_places(flow, p) {
            let qi = crate::wide(q);
            if last_eff[qi] == 0 {
                touched.push(q);
            }
            last_eff[qi] = if on { 1 } else { 2 };
        }
    };
    for s in range.start..range.end {
        for_each_init_effect(flow, out_targets, Stmt(s), &mut mark);
    }
}

/// Iterative Tarjan SCC over reachable blocks `rpo`, returning `in_cycle[b] == true` iff block `b`
/// can reach itself in `>= 1` CFG edges (self-loop or SCC of size `>= 2`).
fn compute_in_cycle<A: Allocator + Copy>(
    flow: &Flow<A>,
    rpo: &[u32],
    alloc: A,
) -> ScratchVec<bool, A> {
    let nb = flow.blocks.len();
    let mut in_cycle = ScratchVec::with_capacity_in(nb, alloc);
    in_cycle.resize(nb, false);
    let mut index_of = ScratchVec::with_capacity_in(nb, alloc);
    index_of.resize(nb, u32::MAX);
    let mut lowlink = ScratchVec::with_capacity_in(nb, alloc);
    lowlink.resize(nb, 0u32);
    let mut on_stack = ScratchVec::with_capacity_in(nb, alloc);
    on_stack.resize(nb, false);
    let mut tarjan_stack: ScratchVec<u32, A> = ScratchVec::with_capacity_in(rpo.len(), alloc);
    let mut dfs: ScratchVec<(u32, u32), A> = ScratchVec::with_capacity_in(rpo.len(), alloc);
    let mut next_index = 0u32;

    for &start in rpo {
        if index_of[crate::wide(start)] != u32::MAX {
            continue;
        }
        index_of[crate::wide(start)] = next_index;
        lowlink[crate::wide(start)] = next_index;
        next_index += 1;
        tarjan_stack.push(start);
        on_stack[crate::wide(start)] = true;
        dfs.push((start, 0));

        while let Some(&(u, succ_idx)) = dfs.last() {
            if let Some(v_blk) = flow.nth_block_succ(Block(u), succ_idx) {
                if let Some(top) = dfs.last_mut() {
                    top.1 += 1;
                }
                let v = v_blk.0;
                let vi = crate::wide(v);
                let ui = crate::wide(u);
                if v == u {
                    in_cycle[ui] = true;
                }
                if index_of[vi] == u32::MAX {
                    index_of[vi] = next_index;
                    lowlink[vi] = next_index;
                    next_index += 1;
                    tarjan_stack.push(v);
                    on_stack[vi] = true;
                    dfs.push((v, 0));
                } else if on_stack[vi] && index_of[vi] < lowlink[ui] {
                    lowlink[ui] = index_of[vi];
                }
            } else {
                dfs.pop();
                let ui = crate::wide(u);
                if let Some(&(parent, _)) = dfs.last() {
                    let pi = crate::wide(parent);
                    if lowlink[ui] < lowlink[pi] {
                        lowlink[pi] = lowlink[ui];
                    }
                }
                if lowlink[ui] == index_of[ui] {
                    if tarjan_stack.last() == Some(&u) {
                        tarjan_stack.pop();
                        on_stack[ui] = false;
                    } else {
                        while let Some(w) = tarjan_stack.pop() {
                            on_stack[crate::wide(w)] = false;
                            in_cycle[crate::wide(w)] = true;
                            if w == u {
                                break;
                            }
                        }
                    }
                }
            }
        }
    }
    in_cycle
}

/// Applies sorted distinct block effects (`(col << 1) | to_non_default`) to a sorted non-zero
/// sparse row `(cur_idx, cur_val)`, writing the normalized result into `(next_idx, next_val)` in
/// `O(cur_idx.len() + effects.len())`.
fn apply_sorted_effects_sparse<A: Allocator>(
    cur_idx: &[usize],
    cur_val: &[u64],
    effects: &[u32],
    next_idx: &mut ScratchVec<usize, A>,
    next_val: &mut ScratchVec<u64, A>,
) {
    next_idx.clear();
    next_val.clear();
    let (mut i, mut e) = (0usize, 0usize);
    while e < effects.len() {
        let ew = crate::wide((effects[e] >> 1) / 64);
        let (mut set_m, mut clr_m) = (0u64, 0u64);
        while e < effects.len() {
            let entry = effects[e];
            let col = entry >> 1;
            if crate::wide(col / 64) != ew {
                break;
            }
            let bit = 1u64 << (col % 64);
            if (entry & 1) != 0 {
                set_m |= bit;
            } else {
                clr_m |= bit;
            }
            e += 1;
        }
        while i < cur_idx.len() && cur_idx[i] < ew {
            next_idx.push(cur_idx[i]);
            next_val.push(cur_val[i]);
            i += 1;
        }
        let base = if i < cur_idx.len() && cur_idx[i] == ew {
            let v = cur_val[i];
            i += 1;
            v
        } else {
            0u64
        };
        let out = (base & !clr_m) | set_m;
        if out != 0 {
            next_idx.push(ew);
            next_val.push(out);
        }
    }
    while i < cur_idx.len() {
        next_idx.push(cur_idx[i]);
        next_val.push(cur_val[i]);
        i += 1;
    }
}

/// The two forward dataflows, join = union, solved at basic-block grain with an RPO worklist over
/// reachable blocks. Bound: every pop corresponds to initial reach or at least one monotone bit
/// change in a block's entry row, so pops are at most `2 * blocks * tracked + blocks + 1`.
pub fn inits<A: Allocator + Copy>(flow: &Flow<A>, plant: Plant, alloc: A) -> Result<Inits<A>, Bound> {
    inits_with_sparse(flow, plant, false, alloc)
}

pub(crate) fn inits_with_sparse<A: Allocator + Copy>(
    flow: &Flow<A>,
    plant: Plant,
    force_sparse: bool,
    alloc: A,
) -> Result<Inits<A>, Bound> {
    flow.validate()?;
    let (nb, n, m) = (flow.blocks.len(), flow.stmts.len(), flow.places.len());
    // One bit tags single-block slots and sparse effects. Reserve the all-ones sentinel.
    if nb >= crate::wide(SLOT_SINGLE_BASE) || m > crate::wide(SLOT_SINGLE_BASE) {
        return Err(Bound::Passes { what: "move slot encoding", limit: u64::from(SLOT_SINGLE_BASE - 1) });
    }
    let subtrees = PlaceSubtrees::new_in(flow, alloc);
    let out_targets = OutTargets::new_in(flow, alloc);
    let local_mods = LocalMods::new_in(flow, &out_targets, alloc)?;
    let mut reached = Vec::with_capacity_in(nb, alloc);
    reached.resize(nb, false);
    let mut place_slot = ScratchVec::with_capacity_in(m, alloc);
    place_slot.resize(m, SLOT_DEFAULT);
    if n == 0 || nb == 0 || flow.blocks[0].end <= flow.blocks[0].start {
        return Ok(Inits {
            alt: BlockBits::empty_in(alloc),
            killed: BlockBits::empty_in(alloc),
            place_slot,
            reached,
            in_cycle: ScratchVec::new_in(alloc),
            eb_blk: Block(0),
            subtrees,
            local_mods,
            out_targets,
        });
    }
    let eb_blk = flow.stmt_block[flow.entry().index()];
    let eb = eb_blk.index();
    // Compute RPO of basic blocks reachable from `eb` via iterative DFS before allocating any
    // dataflow bitsets.
    // Single SoA slab holds `(rpo_buf, rank, seen)` for all `nb` blocks.
    let erased = Erased::new(alloc);
    let cap = erased.handle();
    let mut block_rpo = LinearGuard::new(
        with alloc = cap { Soa::from_elem((0u32, u32::MAX, 0u8), nb) },
        move |s| s.drop_with(cap),
    );
    let (rpo_buf, rank, seen) = block_rpo.columns_mut();
    let mut k = 0usize;
    let mut dfs = ScratchVec::with_capacity_in(nb, alloc);
    seen[eb] = 1;
    dfs.push((crate::low32(eb), 0u32));
    while let Some((node, next)) = dfs.last_mut() {
        let b = Block(*node);
        if let Some(t) = flow.nth_block_succ(b, *next) {
            *next += 1;
            let ti = t.index();
            if seen[ti] == 0 {
                seen[ti] = 1;
                dfs.push((t.0, 0u32));
            }
        } else {
            if let Some(slot) = rpo_buf.get_mut(k) {
                *slot = *node;
                k += 1;
            }
            dfs.pop();
        }
    }
    drop(dfs);
    let rpo = match rpo_buf.get_mut(..k) {
        Some(s) => s,
        None => &mut [],
    };
    rpo.reverse();
    for (r, &b) in rpo.iter().enumerate() {
        rank[crate::wide(b)] = crate::low32(r);
    }

    // Pass 1 (O(S + ops + P)): classify each place by its net exit effects across reachable blocks
    // with successors, and record which block(s) observe each local.
    const MOD_NONE: u32 = u32::MAX;
    const MOD_MULTI: u32 = u32::MAX - 1;
    const MOD_DEFAULT_ONLY: u32 = u32::MAX - 2;
    const OBS_NONE: u32 = u32::MAX;
    const OBS_MULTI: u32 = u32::MAX - 1;

    let locals = usize::try_from(flow.locals).unwrap_or(0);
    let mut local_obs_block = ScratchVec::with_capacity_in(locals, alloc);
    local_obs_block.resize(locals, OBS_NONE);
    if locals > 0 {
        local_obs_block[0] = OBS_MULTI;
    }
    // Any local that carries an origin AND has a reachable `Drop` is queried across every block
    // by `loans::init_tracked_block`: keep it out of Class-1 (`SLOT_SINGLE_BASE`) so
    // `block_entry_state` answers in O(1) via `BlockBits` instead of triggering O(B + E)
    // `single_block_entry_state` DFS traversals per `(block, place)` pair (`O(B^2 * |dl|)`).
    let mut has_origin_words: ScratchVec<u64, A> = ScratchVec::new_in(alloc);
    if !flow.local_origins.is_empty() && locals > 0 {
        has_origin_words.resize(crate::bits::words_for(locals), 0u64);
        for &(l, _) in &flow.local_origins {
            let li = l.index();
            if li < locals {
                bits::put(&mut has_origin_words, li, true);
            }
        }
    }
    let mut mod_state = ScratchVec::with_capacity_in(m, alloc);
    mod_state.resize(m, MOD_NONE);
    let mut last_eff = ScratchVec::with_capacity_in(m, alloc);
    last_eff.resize(m, 0u8);
    let mut touched: ScratchVec<u32, A> = ScratchVec::new_in(alloc);

    for &b_u32 in rpo.iter() {
        let blk = Block(b_u32);
        let range = flow.blocks[blk.index()];
        for s in range.start..range.end {
            let stmt = Stmt(s);
            let drop = !has_origin_words.is_empty() && matches!(flow.stmt(stmt).kind, StmtKind::Drop(_));
            for_each_observed_local(flow, &out_targets, stmt, |l| {
                let li = l.index();
                if let Some(obs) = local_obs_block.get_mut(li) {
                    if drop && bits::test(&has_origin_words, li) {
                        *obs = OBS_MULTI;
                    } else if *obs == OBS_NONE {
                        *obs = b_u32;
                    } else if *obs != b_u32 {
                        *obs = OBS_MULTI;
                    }
                }
            });
        }
        if flow.nth_block_succ(blk, 0).is_none() {
            continue;
        }
        summarize_block_mods(flow, &subtrees, &out_targets, blk, &mut last_eff, &mut touched);
        for &q in &touched {
            let qi = crate::wide(q);
            let eff = last_eff[qi];
            last_eff[qi] = 0;
            let is_arg = flow.is_entry_initialized(Place(q));
            let to_non_default = (eff == 1) != is_arg;
            let ms = &mut mod_state[qi];
            if *ms == MOD_NONE {
                *ms = if to_non_default { b_u32 } else { MOD_DEFAULT_ONLY };
            } else if *ms == MOD_DEFAULT_ONLY {
                if to_non_default {
                    *ms = MOD_MULTI;
                }
            } else {
                *ms = MOD_MULTI;
            }
        }
        touched.clear();
    }

    let mut tracked_count = 0usize;
    let mut has_class1 = false;
    for q in 0..m {
        let ms = mod_state[q];
        if ms == MOD_NONE || ms == MOD_DEFAULT_ONLY {
            place_slot[q] = SLOT_DEFAULT;
        } else if ms < MOD_DEFAULT_ONLY
            && plant == Plant::None
            && {
                let li = flow.places[q].local.index();
                let obs = local_obs_block.get(li).copied().unwrap_or(OBS_MULTI);
                obs == OBS_NONE || obs == ms
            }
        {
            place_slot[q] = SLOT_SINGLE_BASE + ms;
            has_class1 = true;
        } else {
            place_slot[q] = crate::low32(tracked_count);
            tracked_count += 1;
        }
    }
    drop(mod_state);
    drop(local_obs_block);

    let in_cycle = if has_class1 {
        compute_in_cycle(flow, rpo, alloc)
    } else {
        ScratchVec::new_in(alloc)
    };

    if tracked_count == 0 {
        for &b_u32 in rpo.iter() {
            reached[crate::wide(b_u32)] = true;
        }
        return Ok(Inits {
            alt: BlockBits::empty_in(alloc),
            killed: BlockBits::empty_in(alloc),
            place_slot,
            reached,
            in_cycle,
            eb_blk,
            subtrees,
            local_mods,
            out_targets,
        });
    }

    #[cfg(test)]
    let (mut alt, mut killed) = if force_sparse {
        (
            BlockBits::new_sparse_in(flow, tracked_count, alloc),
            BlockBits::new_sparse_in(flow, tracked_count, alloc),
        )
    } else {
        (
            BlockBits::new_in(flow, tracked_count, alloc),
            BlockBits::new_in(flow, tracked_count, alloc),
        )
    };
    #[cfg(not(test))]
    let (mut alt, mut killed) = {
        let _ = force_sparse;
        (
            BlockBits::new_in(flow, tracked_count, alloc),
            BlockBits::new_in(flow, tracked_count, alloc),
        )
    };

    reached[eb] = true;
    let mut worklist = BitWorklist::new_in(k, alloc);
    if flow.nth_block_succ(eb_blk, 0).is_some() {
        worklist.push(crate::wide(rank[eb]));
    }

    let limit = crate::count64(nb)
        .saturating_mul(crate::count64(tracked_count))
        .saturating_mul(2)
        .saturating_add(crate::count64(nb))
        .saturating_add(1);
    let mut pops = 0u64;
    if !alt.is_sparse() {
        drop(last_eff);
        drop(touched);
        let w = alt.words();
        let mut cur = LinearGuard::new(
            with alloc = cap { Soa::from_elem((0u64, 0u64), w) },
            move |s| s.drop_with(cap),
        );
        let (cur_alt, cur_killed) = cur.columns_mut();
        while let Some(r) = worklist.pop_min() {
            pops += 1;
            if pops > limit {
                return Err(Bound::Passes { what: "move dataflow passes", limit });
            }
            let blk = Block(rpo[r]);
            let range = flow.blocks[blk.index()];
            cur_alt.copy_from_slice(alt.dense_row(blk));
            cur_killed.copy_from_slice(killed.dense_row(blk));
            let mut apply_sub = |p: Place, is_init: bool| {
                for &q in subtrees.value_places(flow, p) {
                    let qi = crate::wide(q);
                    let slot = place_slot[qi];
                    if slot < SLOT_SINGLE_BASE {
                        let is_arg = flow.is_entry_initialized(Place(q));
                        let on = is_init != is_arg;
                        bits::put(cur_alt, crate::wide(slot), on);
                        bits::put(cur_killed, crate::wide(slot), on);
                    }
                }
            };
            for s in range.start..range.end {
                for_each_init_effect(flow, &out_targets, Stmt(s), &mut apply_sub);
            }
            flow.for_each_block_succ(blk, |tb| {
                let t = tb.index();
                let changed = if !reached[t] {
                    reached[t] = true;
                    alt.write_row_from(tb, &*cur_alt);
                    killed.write_row_from(tb, &*cur_killed);
                    true
                } else if plant == Plant::MovesIntersect {
                    alt.intersect_row_from(tb, &*cur_alt)
                        | killed.union_row_from(tb, &*cur_killed)
                } else {
                    alt.union_row_from(tb, &*cur_alt)
                        | killed.intersect_row_from(tb, &*cur_killed)
                };
                if changed && flow.nth_block_succ(tb, 0).is_some() {
                    worklist.push(crate::wide(rank[t]));
                }
            });
        }
    } else {
        // Sparse mode: pre-count per-block tracked effects to allocate the CSR once (zero bump
        // growth waste), then solve directly over sorted sparse rows.
        let mut eff_off = ScratchVec::with_capacity_in(nb + 1, alloc);
        eff_off.resize(nb + 1, 0usize);
        let mut total_eff = 0usize;
        for b in 0..nb {
            eff_off[b] = total_eff;
            if rank[b] == u32::MAX {
                continue;
            }
            let blk = Block(crate::low32(b));
            if flow.nth_block_succ(blk, 0).is_none() {
                continue;
            }
            summarize_block_mods(flow, &subtrees, &out_targets, blk, &mut last_eff, &mut touched);
            for &q in &touched {
                let qi = crate::wide(q);
                last_eff[qi] = 0;
                if place_slot[qi] < SLOT_SINGLE_BASE {
                    let max_entries = (usize::MAX / 2) / core::mem::size_of::<u32>();
                    total_eff = total_eff.checked_add(1).filter(|&n| n <= max_entries).ok_or(Bound::Passes {
                        what: "move sparse effects",
                        limit: crate::count64(max_entries),
                    })?;
                }
            }
            touched.clear();
        }
        eff_off[nb] = total_eff;

        let mut eff_entries: ScratchVec<u32, A> = ScratchVec::with_capacity_in(total_eff, alloc);
        for b in 0..nb {
            if eff_off[b] == eff_off[b + 1] {
                continue;
            }
            let blk = Block(crate::low32(b));
            summarize_block_mods(flow, &subtrees, &out_targets, blk, &mut last_eff, &mut touched);
            let start = eff_entries.len();
            for &q in &touched {
                let qi = crate::wide(q);
                let eff = last_eff[qi];
                last_eff[qi] = 0;
                let slot = place_slot[qi];
                if slot < SLOT_SINGLE_BASE {
                    let is_arg = flow.is_entry_initialized(Place(q));
                    let to_non_default = (eff == 1) != is_arg;
                    eff_entries.push((slot << 1) | u32::from(to_non_default));
                }
            }
            touched.clear();
            if eff_entries.len() - start > 1 {
                eff_entries[start..].sort_unstable();
            }
        }
        drop(last_eff);
        drop(touched);

        let mut cur_alt_idx: ScratchVec<usize, A> = ScratchVec::new_in(alloc);
        let mut cur_alt_val: ScratchVec<u64, A> = ScratchVec::new_in(alloc);
        let mut cur_kill_idx: ScratchVec<usize, A> = ScratchVec::new_in(alloc);
        let mut cur_kill_val: ScratchVec<u64, A> = ScratchVec::new_in(alloc);
        let mut next_idx: ScratchVec<usize, A> = ScratchVec::new_in(alloc);
        let mut next_val: ScratchVec<u64, A> = ScratchVec::new_in(alloc);

        while let Some(r) = worklist.pop_min() {
            pops += 1;
            if pops > limit {
                return Err(Bound::Passes { what: "move dataflow passes", limit });
            }
            let blk = Block(rpo[r]);
            let bi = blk.index();
            let effects = &eff_entries[eff_off[bi]..eff_off[bi + 1]];

            cur_alt_idx.clear();
            cur_alt_val.clear();
            {
                let (ai, av) = alt.sparse_row(blk);
                cur_alt_idx.extend_from_slice(ai);
                cur_alt_val.extend_from_slice(av);
            }
            cur_kill_idx.clear();
            cur_kill_val.clear();
            {
                let (ki, kv) = killed.sparse_row(blk);
                cur_kill_idx.extend_from_slice(ki);
                cur_kill_val.extend_from_slice(kv);
            }
            if !effects.is_empty() {
                apply_sorted_effects_sparse(
                    &cur_alt_idx,
                    &cur_alt_val,
                    effects,
                    &mut next_idx,
                    &mut next_val,
                );
                core::mem::swap(&mut cur_alt_idx, &mut next_idx);
                core::mem::swap(&mut cur_alt_val, &mut next_val);

                apply_sorted_effects_sparse(
                    &cur_kill_idx,
                    &cur_kill_val,
                    effects,
                    &mut next_idx,
                    &mut next_val,
                );
                core::mem::swap(&mut cur_kill_idx, &mut next_idx);
                core::mem::swap(&mut cur_kill_val, &mut next_val);
            }

            flow.for_each_block_succ(blk, |tb| {
                let t = tb.index();
                let changed = if !reached[t] {
                    reached[t] = true;
                    alt.write_sparse_row(tb, &cur_alt_idx, &cur_alt_val);
                    killed.write_sparse_row(tb, &cur_kill_idx, &cur_kill_val);
                    true
                } else if plant == Plant::MovesIntersect {
                    alt.intersect_sparse_slice(tb, &cur_alt_idx, &cur_alt_val)
                        | killed.union_sparse_slice(tb, &cur_kill_idx, &cur_kill_val)
                } else {
                    alt.union_sparse_slice(tb, &cur_alt_idx, &cur_alt_val)
                        | killed.intersect_sparse_slice(tb, &cur_kill_idx, &cur_kill_val)
                };
                if changed && flow.nth_block_succ(tb, 0).is_some() {
                    worklist.push(crate::wide(rank[t]));
                }
            });
        }
    }
    Ok(Inits { alt, killed, place_slot, reached, in_cycle, eb_blk, subtrees, local_mods, out_targets })
}

#[inline]
fn is_index_or_slice_proj(proj: Option<Proj>) -> bool {
    matches!(proj, Some(Proj::Index | Proj::ConstantIndex { .. } | Proj::Subslice { .. }))
}

fn has_index_or_slice_proj<A: Allocator>(flow: &Flow<A>, mut q: Place) -> bool {
    loop {
        let row = flow.place(q);
        if is_index_or_slice_proj(row.proj) {
            return true;
        }
        let Some(parent) = row.parent else {
            return false;
        };
        q = parent;
    }
}

/// True when `a` and `b` are non-prefix sibling places of the same local whose first diverging
/// projection is an index/slice projection (`Index` / `ConstantIndex` / `Subslice`) on both sides
/// and [`crate::loans::overlap`] reports they may overlap (e.g. `ConstantIndex` moved out by
/// `let [row] = arr;` vs `Index` in `&mut arr[0]`).
fn index_slice_sibling_overlap<A: Allocator>(flow: &Flow<A>, a: Place, b: Place) -> bool {
    let (ra, rb) = (flow.place(a), flow.place(b));
    if ra.local != rb.local {
        return false;
    }
    for d in 1..=ra.depth.min(rb.depth) {
        let (pa, pb) = (flow.ancestor(a, d), flow.ancestor(b, d));
        if pa == pb {
            continue;
        }
        return is_index_or_slice_proj(flow.place(pa).proj)
            && is_index_or_slice_proj(flow.place(pb).proj)
            && crate::loans::overlap(flow, a, false, b, false);
    }
    false
}

/// `q`, a prefix of `q`, a part of `q`, or an overlapping index/slice sibling of `q`
/// (e.g., `ConstantIndex` moved out by `let [row] = arr;` vs `Index` in `&mut arr[0]`)
/// may be uninitialized in `uninit`.
pub fn maybe_uninit<A: Allocator>(flow: &Flow<A>, uninit: &[u64], q: Place) -> bool {
    if q.index() >= flow.places.len() || uninit.len() < crate::bits::words_for(flow.places.len()) || flow.validate().is_err() {
        return true;
    }
    (0..flow.places.len()).any(|r| {
        let r = Place(crate::low32(r));
        bits::test(uninit, r.index())
            && (flow.is_prefix(r, q)
                || flow.is_prefix(q, r)
                || index_slice_sibling_overlap(flow, r, q))
    })
}

/// Why `p` may not be moved out of, nearest projection first; `None` if it may.
pub fn move_out<A: Allocator>(flow: &Flow<A>, mut p: Place) -> Option<MoveOut> {
    loop {
        let row = flow.places.get(p.index())?;
        match row.proj {
            Some(Proj::Deref) => return Some(MoveOut::Deref),
            Some(Proj::Index) => return Some(MoveOut::Index),
            // An element or a subslice of an unsized `[T]` (the lowering marks the row
            // `of_slice`; an array's is moved out of freely): E0508.
            Some(Proj::ConstantIndex { .. } | Proj::Subslice { .. }) if row.of_slice => return Some(MoveOut::Index),
            // Structural borrow AIR encodes overlapping union fields as subslices.
            Some(Proj::Field(_) | Proj::Subslice { .. }) if row.of_drop_type => return Some(MoveOut::DropField),
            Some(Proj::Field(_) | Proj::Fields(_) | Proj::ConstantIndex { .. }
                | Proj::Subslice { .. } | Proj::DerefBox | Proj::Downcast(_)) | None => {}
        }
        let parent = row.parent?;
        if parent.index() >= p.index() {
            return None;
        }
        p = parent;
    }
}

/// The move check's findings, in statement order, then operand order, then the destination.
pub fn check_moves<A: Allocator + Copy>(flow: &Flow<A>, alloc: A) -> Result<Vec<MoveFinding, A>, Bound> {
    check_moves_planted(flow, Plant::None, alloc)
}

/// Whether `p`, a descendant of `p`, an ancestor of `p`, or an overlapping index/slice sibling of
/// `p` (e.g. `ConstantIndex` moved out by `let [row] = arr;` vs `Index` in `&mut arr[0]`) may be
/// uninitialized on entry to statement `stmt` in reachable block `blk`.
#[inline]
fn maybe_uninit_at<A: Allocator>(flow: &Flow<A>, st: &Inits<A>, blk: Block, stmt: Stmt, p: Place) -> bool {
    st.out_targets.read_uninit(flow, stmt, p,
        |root| st.place_state_at(flow, blk, stmt, root).1,
        |q| storage_uninit_at(flow, st, blk, stmt, q, true))
}

fn storage_uninit_at<A: Allocator>(
    flow: &Flow<A>, st: &Inits<A>, blk: Block, stmt: Stmt, p: Place, deep: bool,
) -> bool {
    for &r in st.subtrees.subtree(p) {
        if st.place_state_at(flow, blk, stmt, Place(r)).1
            && (deep || flow.last_deref_depth(Place(r)) <= flow.place(p).depth)
        {
            return true;
        }
    }
    let mut cur = p;
    while let Some(parent) = flow.place(cur).parent {
        // Caller storage survives moving the original parameter pointer.
        if !flow.is_out_root(parent) && st.place_state_at(flow, blk, stmt, parent).1 {
            return true;
        }
        cur = parent;
    }
    moved_index_sibling(flow, st, blk, stmt, p, deep)
}

fn moved_index_sibling<A: Allocator>(
    flow: &Flow<A>, st: &Inits<A>, blk: Block, stmt: Stmt, p: Place, deep: bool,
) -> bool {
    // Guard against overlapping sibling projections (`ConstantIndex` / `Subslice` vs `Index`,
    // e.g. `let [row] = arr; &mut arr[0][...]`): check all uninitialized places of the same local
    // using `loans::overlap` so a moved-out array/slice element cannot be accessed via `Index`.
    if has_index_or_slice_proj(flow, p) {
        let root = flow.local_place(flow.place(p).local);
        for &r in st.subtrees.subtree(root) {
            let rp = Place(r);
            if st.place_state_at(flow, blk, stmt, rp).1
                && index_slice_sibling_overlap(flow, rp, p)
                && (deep || flow.last_deref_depth(rp) <= flow.place(p).depth)
            {
                return true;
            }
        }
    }
    false
}

/// Computing an address reads every prefix above a dereference, even for
/// a conditional drop or an out borrow that does not read the pointee.
pub(crate) fn for_each_pointer_prefix<B: Allocator>(
    flow: &Flow<B>, mut p: Place, mut f: impl FnMut(Place),
) {
    let mut through = false;
    while let Some(parent) = flow.place(p).parent {
        through |= matches!(flow.place(p).proj, Some(Proj::Deref | Proj::DerefBox));
        if through {
            f(parent);
        }
        p = parent;
    }
}

/// Checks one statement `stmt` in reachable block `blk` against `st` and appends any findings to
/// `out`, tracking intra-statement moved operands without copying full-place bitsets.
fn check_stmt<A: Allocator>(
    flow: &Flow<A>,
    st: &Inits<A>,
    blk: Block,
    stmt: Stmt,
    plant: Plant,
    moved_in_stmt: &mut ScratchVec<Place, A>,
    moved_epoch: &mut ScratchVec<u32, A>,
    epoch: &mut u32,
    out: &mut Vec<MoveFinding, A>,
) {
    const INLINE_MOVE_CAP: usize = 16;
    let (at, span) = (Point::start(stmt), flow.stmt(stmt).span);
    moved_in_stmt.clear();
    let mut use_epoch = false;

    let mut found =
        |place: Place, kind: MoveFindingKind| out.push(MoveFinding { at, place, kind, span });

    let mut operand = |o: Operand, found: &mut dyn FnMut(Place, MoveFindingKind)| match o {
        Operand::Copy(p) | Operand::Move(p) => {
            let moved_earlier = if plant == Plant::OperandsAtEntry {
                false
            } else if !use_epoch {
                moved_in_stmt.iter().any(|&mp| {
                    st.subtrees.is_prefix(mp, p)
                        || st.subtrees.is_prefix(p, mp)
                        || index_slice_sibling_overlap(flow, mp, p)
                })
            } else {
                let ep = *epoch;
                let mut hit = st.subtrees.subtree(p).iter().any(|&r| moved_epoch[crate::wide(r)] == ep);
                if !hit {
                    let mut cur = p;
                    while let Some(parent) = flow.place(cur).parent {
                        if moved_epoch[parent.index()] == ep {
                            hit = true;
                            break;
                        }
                        cur = parent;
                    }
                }
                if !hit && has_index_or_slice_proj(flow, p) {
                    let root = flow.local_place(flow.place(p).local);
                    hit = st.subtrees.subtree(root).iter().any(|&r| {
                        moved_epoch[crate::wide(r)] == ep
                            && index_slice_sibling_overlap(flow, Place(r), p)
                    });
                }
                hit
            };
            // Forwarding the reference reads only the pointer. The separate
            // pointee obligation survives until a write or a returning call.
            let uninit = if flow.is_out_root(p) || matches!(st.out_targets.for_operand(flow, stmt, o), Ok(Some(_))) {
                st.place_state_at(flow, blk, stmt, p).1
            } else {
                maybe_uninit_at(flow, st, blk, stmt, p)
            };
            if moved_earlier || uninit {
                found(p, MoveFindingKind::UseOfMoved);
            }
            if let (Operand::Move(_), Some(why)) = (o, move_out(flow, p)) {
                found(p, MoveFindingKind::MoveOut(why));
            }
            if matches!(o, Operand::Move(_)) && plant != Plant::OperandsAtEntry {
                if !use_epoch && moved_in_stmt.len() < INLINE_MOVE_CAP {
                    moved_in_stmt.push(p);
                } else {
                    if !use_epoch {
                        if moved_epoch.is_empty() {
                            moved_epoch.resize(flow.places.len(), 0);
                        }
                        *epoch = epoch.wrapping_add(1);
                        if *epoch == 0 {
                            moved_epoch.fill(0);
                            *epoch = 1;
                        }
                        let ep = *epoch;
                        for &mp in moved_in_stmt.iter() {
                            for &r in st.subtrees.subtree(mp) {
                                moved_epoch[crate::wide(r)] = ep;
                            }
                        }
                        use_epoch = true;
                    }
                    let ep = *epoch;
                    for &r in st.subtrees.subtree(p) {
                        moved_epoch[crate::wide(r)] = ep;
                    }
                }
            }
        }
        Operand::Const => {}
    };

    // Forming an address loads the pointers along its path. A move at a
    // different index can invalidate a pointer without killing its exact bit.
    let check_address = |place: Place, found: &mut dyn FnMut(Place, MoveFindingKind)| {
        let mut bad_prefix = false;
        st.out_targets.for_each_pointer_prefix(flow, stmt, place, |parent| {
            if st.place_state_at(flow, blk, stmt, parent).1 {
                bad_prefix = true;
                found(parent, MoveFindingKind::UseOfMoved);
            }
        });
        if !bad_prefix {
            for pointer in flow.deref_pointers(place) {
                if st.out_targets.read_uninit(flow, stmt, pointer,
                    |root| st.place_state_at(flow, blk, stmt, root).1,
                    |q| storage_uninit_at(flow, st, blk, stmt, q, false))
                {
                    found(pointer, MoveFindingKind::UseOfMoved);
                }
            }
        }
    };
    let dest = match flow.stmt(stmt).kind {
        StmtKind::Assign { dest, value } => {
            if let Some((place, mutable)) = flow.raw_address(stmt) {
                // The target may be uninitialized, but each pointer traversed
                // to reach it must be initialized, including rebased aliases.
                if (mutable && flow.is_out_root(place))
                    || st.out_targets.alias_target(flow, stmt, place).is_err()
                {
                    found(place, MoveFindingKind::UseOfMoved);
                }
                check_address(place, &mut found);
            } else {
                for_each_operand(flow, value, |o| operand(o, &mut found));
            }
            if let Value::Borrow { kind, place, .. } = value {
                if (flow.is_out_root(place)
                    && matches!(kind, BorrowKind::Mut | BorrowKind::TwoPhase | BorrowKind::Out))
                    || (kind != BorrowKind::Out && maybe_uninit_at(flow, st, blk, stmt, place))
                {
                    found(place, MoveFindingKind::UseOfMoved);
                }
                // An out borrow need not read its target, but computing the
                // address must still read every pointer on the path.
                if kind == BorrowKind::Out {
                    let invalid = match st.out_targets.alias_target(flow, stmt, place) {
                        Err(()) => true,
                        Ok(None) => false,
                        Ok(Some(target)) => flow.place(place).depth > 1
                            && storage_uninit_at(flow, st, blk, stmt, target, true),
                    };
                    if invalid {
                        found(place, MoveFindingKind::UseOfMoved);
                    }
                    check_address(place, &mut found);
                }
            }
            Some(dest)
        }
        StmtKind::Call { args, dest } => {
            for o in flow.ops(args) {
                operand(*o, &mut found);
            }
            Some(dest)
        }
        StmtKind::Switch { on, .. } => {
            if maybe_uninit_at(flow, st, blk, stmt, on) {
                found(on, MoveFindingKind::UseOfMoved);
            }
            None
        }
        StmtKind::Return => {
            if maybe_uninit_at(flow, st, blk, stmt, Place(0)) {
                found(Place(0), MoveFindingKind::UseOfMoved);
            }
            for &l in &flow.out_params {
                if l.0 == 0 || l.0 > flow.args {
                    continue;
                }
                let root = flow.local_place(l);
                let mut has_pointee = false;
                for &q in st.subtrees.descendants(root) {
                    let p = Place(q);
                    let row = flow.place(p);
                    has_pointee |= row.depth == 1 && row.proj == Some(Proj::Deref);
                    if st.place_state_at(flow, blk, stmt, p).1 {
                        found(p, MoveFindingKind::UseOfMoved);
                    }
                }
                if !has_pointee {
                    found(root, MoveFindingKind::UseOfMoved);
                }
            }
            None
        }
        StmtKind::Drop(p) => {
            check_address(p, &mut found);
            if st.out_targets.alias_target(flow, stmt, p).is_err() {
                found(p, MoveFindingKind::UseOfMoved);
            }
            None
        }
        StmtKind::StorageLive(_) | StmtKind::StorageDead(_)
        | StmtKind::Activate(_) | StmtKind::Mention(_) | StmtKind::Goto(_)
        | StmtKind::Unreachable | StmtKind::Suspend { .. } => None,
    };

    // An assignment into a part: each proper prefix that may be uninitialized is a finding,
    // a use of the moved pointer when a deref lies between it and the destination, else one
    // assignment to a moved-from part. Each is "on some path", so none hides another.
    if let Some(dest) = dest {
        // Rebinding this pointer would detach subsequent writes from the
        // original caller's storage.
        let invalid_alias = match st.out_targets.alias_parent(flow, stmt, dest) {
            Ok(Some(parent)) => st.place_state_at(flow, blk, stmt, parent).1,
            Ok(None) => false,
            Err(()) => true,
        };
        if flow.is_out_root(dest) || invalid_alias {
            found(dest, MoveFindingKind::UseOfMoved);
        }
        let (mut cur, mut through, mut part) = (dest, false, false);
        while let Some(parent) = flow.place(cur).parent {
            let load = matches!(flow.place(cur).proj, Some(Proj::Deref | Proj::DerefBox));
            through |= load;
            cur = parent;
            let moved = if use_epoch {
                moved_epoch[cur.index()] == *epoch
            } else {
                moved_in_stmt.iter().any(|&mp| st.subtrees.is_prefix(mp, cur))
            };
            let moved_sibling = load && has_index_or_slice_proj(flow, cur) && {
                let overlaps = |mp| flow.last_deref_depth(mp) <= flow.place(cur).depth
                    && index_slice_sibling_overlap(flow, mp, cur);
                if use_epoch {
                    let root = flow.local_place(flow.place(cur).local);
                    st.subtrees.subtree(root).iter().any(|&r| {
                        moved_epoch[crate::wide(r)] == *epoch && overlaps(Place(r))
                    })
                } else {
                    moved_in_stmt.iter().copied().any(overlaps)
                }
            };
            let cur_uninit = moved || moved_sibling || st.place_state_at(flow, blk, stmt, cur).1
                || (load && moved_index_sibling(flow, st, blk, stmt, cur, false));
            if cur_uninit {
                if through {
                    found(cur, MoveFindingKind::UseOfMoved);
                } else {
                    part = true;
                }
            }
        }
        if part {
            found(dest, MoveFindingKind::AssignToMovedPart);
        }
    }
}

/// The move check's findings from a precomputed [`Inits`], in statement order, then operand order,
/// then the destination.
pub(crate) fn check_moves_with_inits<A: Allocator + Copy>(
    flow: &Flow<A>,
    st: &Inits<A>,
    plant: Plant,
    alloc: A,
) -> Vec<MoveFinding, A> {
    // A statement's operands are read in order, each after the moves of those before it (the
    // Reference, "Evaluation order of operands": left to right; MIR borrowck checks `(move p,
    // move p)` operand by operand, E0382). Checked all against the statement's entry state,
    // `(p, p)` and `h(p, p)` of a non-`Copy` `p` were clean (lane B11's `twice_p`).
    let mut moved_in_stmt: ScratchVec<Place, A> = ScratchVec::new_in(alloc);
    let mut moved_epoch: ScratchVec<u32, A> = ScratchVec::new_in(alloc);
    let mut epoch = 0u32;
    let mut out = Vec::new_in(alloc);
    // Walk blocks in statement order (`flow.stmts` is partitioned into contiguous block ranges).
    let mut s = 0usize;
    while s < flow.stmts.len() {
        let blk = flow.stmt_block[s];
        let b = blk.index();
        let range = flow.blocks[b];
        if st.reached[b] && range.start < range.end {
            for stmt_idx in range.start..range.end {
                let stmt = Stmt(stmt_idx);
                check_stmt(
                    flow,
                    st,
                    blk,
                    stmt,
                    plant,
                    &mut moved_in_stmt,
                    &mut moved_epoch,
                    &mut epoch,
                    &mut out,
                );
            }
        }
        s = crate::wide(range.end).max(s + 1);
    }
    out
}

#[doc(hidden)]
pub fn check_moves_planted<A: Allocator + Copy>(
    flow: &Flow<A>,
    plant: Plant,
    alloc: A,
) -> Result<Vec<MoveFinding, A>, Bound> {
    let st = inits(flow, plant, alloc)?;
    Ok(check_moves_with_inits(flow, &st, plant, alloc))
}

/// What drop elaboration does at statement `s` for `p`, from the same dataflows.
pub fn drop_kind<A: Allocator>(flow: &Flow<A>, st: &Inits<A>, s: Stmt, p: Place) -> DropKind {
    let Some(&b) = flow.stmt_block.get(s.index()) else { return DropKind::Flag };
    if p.index() >= flow.places.len() || p.index() >= st.place_slot.len() || b.index() >= st.reached.len() {
        return DropKind::Flag;
    }
    if !st.reached[b.index()] {
        return DropKind::Nothing;
    }
    let p = match st.out_targets.alias_target(flow, s, p) {
        Ok(Some(target)) => target,
        Ok(None) => p,
        Err(()) => return DropKind::Flag,
    };
    let (i, u) = st.place_state_at(flow, b, s, p);
    match (i, u) {
        (false, _) => DropKind::Nothing,
        (true, true) => DropKind::Flag,
        (true, false) => {
            if !flow.is_out_root(p)
                && st.subtrees.descendants(p).iter().any(|&q| st.place_state_at(flow, b, s, Place(q)).1)
            {
                DropKind::Open
            } else {
                DropKind::Static
            }
        }
    }
}
