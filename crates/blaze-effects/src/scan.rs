//! One body to a [`Scan`]: what the body does itself (each word with the site that has it), and
//! for each call the callee and what memory each argument reaches, so [`crate::solve`] can
//! carry the callee's `state` into the caller without the callee's body.
//!
//! **The reach walk.** `state` is about whose memory a mutation lands in. Every local holds a
//! set of pointer facts ([`Fact`]): a pointer into a local of this body, or into memory reached
//! from a root (a parameter `j`, or [`Root::Global`]) with the [`Mode`] of the hops taken to it.
//! A parameter's own pointer value is `Whole` (its first hop is its type's, which the caller or
//! the root decides); a pointer read out of memory is `Opaque` (its hop is its type's, applied
//! where it is dereferenced: by Rust's typing a `&mut` slot can only ever hold an exclusive
//! pointer, so the type of the slot bounds what a store through it put there); a pointer made in
//! the body by a borrow is `Exact` (it points where the borrowed place is). Each reachable row
//! contributes flow edges once. The worklist joins new facts along those edges, with at most
//! `2 * (params + 1) * 3 + locals` facts per slot.
//!
//! **The primitives** ([`Op`]), each a site of the body:
//! - a shared pointer made mutable (`PtrToPtr` or `Transmute` from `&T`/`*const T` to `*mut T`
//!   or `&mut T`): `state` in the memory the source points to. This is `UnsafeCell::get`'s body,
//!   so every `Cell`, `RefCell`, `OnceCell`, atomic and lock reaches it, and no type is named;
//! - the address of a `static mut` or of a `static` that is not `Freeze`: `state` (global);
//! - a thread-local's address: `state` (global);
//! - a pointer made from an integer (`from_exposed_addr`, a transmute of a non-pointer to a
//!   pointer, a transmute between two types that may hold pointers): `state` (global);
//! - an `Assert` the body keeps (not one whose condition is a constant that holds), and
//!   `terminate`: `panic`;
//! - a cycle of the control-flow graph: `diverge` (no loop is proved to end yet:
//!   effects.md's counted-`while` rule is the next one);
//! - inline assembly, and a call the facts call [`Target::Unseen`]: every host word.
//!
//! A write through a raw pointer read out of a parameter is taken as the parameter's owned
//! memory (a `Vec`'s or a `Box`'s buffer), not as `state`: Rust gives a raw pointer no
//! ownership, so a library that shares raw-pointer memory without an `UnsafeCell` is not seen
//! (effect-check.md, "Not seen").
#![blaze::sans_io]

use blaze_air::{
    AggregateKind, AirBodyView, AirTy, BinOp, Block, Callee, CalleeId, CastKind, ConstKind, Local,
    LocalKind, Operand, PlaceId, PortableTy, Proj, Range, Span, StmtKind, SuspendKind, UnOp,
    Value, VerifiedAirBody, air_stmt_succs,
};
use blaze_ids::Fingerprint;
use blaze_int::Cast;
use blaze_own::cap::{BTreeSet, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_ty::effect_ty::{EFFECT_BITS, EffectSet};

use crate::guard;
use crate::facts::{
    Answer, DropStyle, EffectFacts, Mode, RowFrom, Shape, StaticKind, Target, Unseen,
};

/// Where memory reached by a pointer begins.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Root {
    /// Memory reached from the body's parameter `j` (0-based).
    Param(u32),
    /// Memory no parameter hands in: a static's, a thread-local's, an address made of an integer.
    Global,
}

/// Memory reached from a root, and how it is held.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Region {
    pub root: Root,
    pub mode: Mode,
}

/// A primitive the body does itself.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Op {
    /// A shared pointer made mutable: the one way into an `UnsafeCell`.
    SharedToMut,
    /// The address of a `static mut`.
    MutableStatic(Fingerprint),
    /// The address of a `static` that is not `Freeze`.
    InteriorStatic(Fingerprint),
    /// The address of a `#[thread_local]` static.
    ThreadLocal,
    /// A pointer made from an integer.
    IntToPtr,
    /// A transmute between two types that may hold pointers.
    Transmute,
    /// A check that panics when it fails.
    Assert,
    /// An abort (`terminate`).
    Abort,
    /// A cycle of the control-flow graph.
    Loop,
    /// A coroutine suspension point (`suspend`).
    Suspend,
}

/// Why a summary has a word.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Cause<I> {
    /// The body does it itself.
    Op(Op),
    /// A call of `callee`, whose summary has the word; for `state` reached through one of the
    /// callee's parameters, `via` is that parameter (its witness is the next step of the chain).
    Call { callee: I, via: Option<u32> },
    /// A call taken at a row (a foreign function, an intrinsic, a fn pointer type's row, a bound).
    Row(RowFrom),
    /// A call the check cannot see.
    Unseen(Unseen),
    /// `callee` is in a cycle of calls with this body (it can be called again before it returns).
    Recursion { callee: I },
}

/// Where a word comes from: the body-relative span of the site, and why.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Witness<I> {
    pub at: Span,
    pub cause: Cause<I>,
}

impl<I: Copy> Witness<I> {
    /// Preserve the first site for each packed bit, including legacy capability slots.
    pub(crate) fn record(
        self,
        word: EffectSet,
        row: &mut EffectSet,
        slots: &mut [Option<Self>; EFFECT_BITS],
    ) -> bool {
        let added = word.difference(*row);
        if added.is_pure() {
            return false;
        }
        for (slot, (_, one)) in slots.iter_mut().zip(EffectSet::WORDS.iter()) {
            if added.contains(*one) {
                *slot = Some(self);
            }
        }
        *row = row.union(added);
        true
    }
}

/// `state` reached through parameter `param`, by hops of `mode` after the parameter's own first
/// hop (which the root judges by the parameter's type: [`crate::check::judge`]).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Via<I> {
    pub param: u32,
    pub mode: Mode,
    pub witness: Witness<I>,
}

/// One substitution at a call: argument `arg`'s reach includes memory of `root` held at least
/// as `floor`. A callee's `state` through its parameter `arg` by hops `m` becomes the caller's
/// through `root` by `floor.join(m)`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Sub {
    /// Index among the callee's source parameters, with contextual parameters first.
    pub arg: u32,
    pub root: Root,
    pub floor: Mode,
}

/// A call whose callee has a summary: the callee, and the substitutions of its arguments
/// (`subs[subs_start..subs_end]` of the scan).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Call<I> {
    pub at: Span,
    pub target: I,
    /// An `Allocator` method: its `state` is its own bookkeeping, not the caller's.
    pub allocator: bool,
    pub subs_start: u32,
    pub subs_end: u32,
}

/// A value passed to a parameter that demands a row of it (`#[blaze::pure] F`): checked at this
/// call against what calling the value does ([`crate::check::check_bound_args`]).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct BoundArg<I> {
    pub at: Span,
    pub arg: u32,
    pub bound: EffectSet,
    /// What calling the value calls (a closure's body, a fn item's, a row, unseen).
    pub value: Target<I>,
}

/// What one body does itself and whom it calls.
#[blaze::linear]
pub struct Scan<I> {
    /// The words the body has by its own sites (and by rows and unseen calls), with the first
    /// site of each.
    pub row: EffectSet,
    pub witness: [Option<Witness<I>>; EFFECT_BITS],
    /// `state` by its own sites through each parameter, the strongest mode once a parameter.
    pub via: Vec<Via<I>>,
    /// Each parameter's first hop: `Some` for a pointer parameter (its type's hop), `None` for
    /// one passed by value.
    pub hops: Vec<Option<Mode>>,
    pub calls: Vec<Call<I>>,
    pub subs: Vec<Sub>,
    pub bound_args: Vec<BoundArg<I>>,
    /// Effect words exempted by a `trusted = "<reason>"` mark on this body's item; masked out of
    /// its settled summary in [`crate::solve::Solver`].
    pub trusted: EffectSet,
}

impl<I> DropWith<Alloc<'_>> for Scan<I> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.via.drop_with(alloc);
        self.hops.drop_with(alloc);
        self.calls.drop_with(alloc);
        self.subs.drop_with(alloc);
        self.bound_args.drop_with(alloc);
    }
}

impl<I: Copy> Scan<I> {
    /// A custom source may reorder sites. Each substitution must still
    /// belong to exactly one call. A duplicate slice can hide a lost root
    /// even when the sum of all lengths matches the table size.
    pub(crate) fn normalize_calls(&mut self)
    where
        I: Ord,
    {
        self.calls.sort_unstable_by_key(|c| (c.subs_start, c.subs_end));
        let covered = self.calls.iter().try_fold(0, |end, c| {
            // An empty range owns no rows, even inside another call's slice.
            if c.subs_start == c.subs_end {
                return (idx(c.subs_end) <= self.subs.len()).then_some(end);
            }
            (c.subs_start == end && c.subs_end > end).then_some(c.subs_end)
        });
        self.calls.sort_unstable_by_key(|c| (c.at.lo, c.at.hi, c.target, c.allocator));
        if covered.map(idx) != Some(self.subs.len()) {
            // Preserve row dependencies and recursion. With the mapping
            // lost, any non-allocator call may reach global state.
            if let Some(call) = self.calls.iter().copied().find(|c| !c.allocator) {
                let cause = Cause::Call { callee: call.target, via: None };
                self.word(EffectSet::STATE, Witness { at: call.at, cause });
            }
            self.subs.clear();
            for call in self.calls.iter_mut() {
                call.subs_start = 0;
                call.subs_end = 0;
            }
        }
    }

    /// The substitutions of `call`, or `None` for an invalid range.
    pub fn subs_of(&self, call: &Call<I>) -> Option<&[Sub]> {
        self.subs.get(idx(call.subs_start)..idx(call.subs_end))
    }
}

/// Why a body could not be scanned.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ScanError<E> {
    /// The driver's facts failed.
    Fact(E),
    /// A place dereferences a value whose type the facts say is no pointer.
    DerefOfNonPointer { place: PlaceId, ty: AirTy },
    /// A place indexes a value whose type the facts say is no array or slice.
    IndexOfNonArray { place: PlaceId, ty: AirTy },
    /// A scan table could not be allocated or indexed, or alias expansion
    /// exceeded the per-body work budget. No partial summary is returned.
    TooManySubs,
}

/// How a pointer fact's own hop is decided.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
enum How {
    /// Made in the body by a borrow: it points exactly where the borrowed place is.
    Exact,
    /// A parameter's own pointer value: its first hop is judged at the root, or by the caller.
    Whole,
    /// Read out of memory: its hop is its type's, applied where it is dereferenced.
    Opaque,
}

/// One thing a value's pointers may point to.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
enum Fact {
    /// The bytes of this body's local.
    Local(u32),
    Region {
        root: Root,
        mode: Mode,
        how: How,
    },
}

const STATIC_ADDRESS: Fact =
    Fact::Region { root: Root::Global, mode: Mode::Excl, how: How::Exact };

enum Exit<N, E> {
    Need(N),
    Err(ScanError<E>),
}

impl<N, E> Exit<N, E> {
    const LIMIT: Self = Self::Err(ScanError::TooManySubs);
}

type Step<T, F> = Result<T, Exit<<F as EffectFacts>::Need, <F as EffectFacts>::Error>>;

fn append<T: Copy, N, E>(rows: &mut Vec<T>, value: T) -> Result<(), Exit<N, E>>
using alloc: Alloc<'_> {
    match rows.try_push(value) {
        Ok(()) => Ok(()),
        Err(_) => Err(Exit::LIMIT),
    }
}

fn need_or<T, N, E>(r: Result<Answer<T, N>, E>) -> Result<T, Exit<N, E>> {
    match r {
        Ok(Answer::Have(v)) => Ok(v),
        Ok(Answer::Need(n)) => Err(Exit::Need(n)),
        Err(e) => Err(Exit::Err(ScanError::Fact(e))),
    }
}

fn finish_got<T, N, E>(r: Result<T, Exit<N, E>>) -> Result<Answer<T, N>, ScanError<E>> {
    match r {
        Ok(v) => Ok(Answer::Have(v)),
        Err(Exit::Need(n)) => Ok(Answer::Need(n)),
        Err(Exit::Err(e)) => Err(e),
    }
}

fn idx(n: u32) -> usize {
    Cast::<u32, usize>::widen(n)
}

/// Edges consume each new fact once. A dereference discovers further copy edges
/// when its address becomes known, including addresses discovered through cycles.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Flow {
    Copy(usize),
    Deref(usize, Mode),
    Load(usize),
    Store(usize),
    Argument(usize),
    DropWriteBack(usize),
}

#[derive(Clone, Copy)]
struct Location {
    address: usize,
    value: usize,
}

/// All local targets of an exposed slot share contents. Only the first
/// needs to travel along its outgoing edges.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Exposure {
    Private,
    NoLocal,
    HasLocal,
}

#[blaze::linear]
struct Slot {
    parent: usize,
    size: usize,
    exposure: Exposure,
    values: Vec<Fact>,
    readers: Vec<Flow>,
}

impl DropWith<Alloc<'_>> for Slot {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.values.drop_with(alloc);
        self.readers.drop_with(alloc);
    }
}

#[blaze::linear]
struct Walker<'b, 'f, F: EffectFacts> {
    body: AirBodyView<'b>,
    facts: &'f F,
    // The first slots are local contents. Projection prefixes share their slots.
    slots: Vec<Slot>,
    // Explicit writes through borrowed memory can store pointers back into
    // this frame. Distinct external pointers may alias the same storage.
    external: usize,
    remaining: usize,
    places: Vec<Option<Location>>,
    known: BTreeSet<(usize, Fact)>,
    edges: BTreeSet<(usize, Flow)>,
    pending: Vec<(Flow, Fact)>,
    drops: Vec<Option<Target<F::Inst>>>,
}

impl<F: EffectFacts> DropWith<Alloc<'_>> for Walker<'_, '_, F> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.slots.drop_with_alloc_elems(alloc);
        self.places.drop_with(alloc);
        self.known.drop_with(alloc);
        self.edges.drop_with(alloc);
        self.pending.drop_with(alloc);
        self.drops.drop_with(alloc);
    }
}

impl<'b, 'f, F: EffectFacts> Walker<'b, 'f, F> {
    fn shape(&self, ty: AirTy) -> Step<Shape, F> {
        need_or(self.facts.shape(ty))
    }

    fn slot(&mut self) -> Step<usize, F> using alloc: Alloc<'_> {
        let id = self.slots.len();
        if self.slots.try_reserve(1).is_err() {
            return Err(Exit::LIMIT);
        }
        self.slots.push(Slot {
            parent: id,
            size: 1,
            exposure: Exposure::Private,
            values: Vec::new(),
            readers: Vec::new(),
        });
        Ok(id)
    }

    fn root(&self, mut id: usize) -> Step<usize, F> {
        loop {
            let parent = self.slots.get(id).ok_or(Exit::LIMIT)?.parent;
            if parent == id {
                return Ok(id);
            }
            id = parent;
        }
    }

    fn values(&self, id: usize) -> Step<&[Fact], F> {
        Ok(&self.slots.get(self.root(id)?).ok_or(Exit::LIMIT)?.values)
    }

    fn charge(&mut self, count: usize) -> Step<(), F> {
        self.remaining = self.remaining.checked_sub(count).ok_or(Exit::LIMIT)?;
        Ok(())
    }

    fn insert(&mut self, id: usize, fact: Fact) -> Step<(), F> using alloc: Alloc<'_> {
        let id = self.root(id)?;
        let Ok(fresh) = self.known.try_insert((id, fact)) else { return Err(Exit::LIMIT) };
        if fresh {
            let exposure = self.slots.get(id).ok_or(Exit::LIMIT)?.exposure;
            if exposure != Exposure::Private {
                self.charge(1)?;
                append(&mut self.pending, (Flow::Argument(id), fact))?;
                if let Fact::Local(_) = fact {
                    if exposure == Exposure::HasLocal {
                        return Ok(());
                    }
                    self.slots.get_mut(id).ok_or(Exit::LIMIT)?.exposure = Exposure::HasLocal;
                }
            }
            let count = self.slots.get(id).ok_or(Exit::LIMIT)?.readers.len();
            self.charge(count)?;
            let slot = self.slots.get_mut(id).ok_or(Exit::LIMIT)?;
            append(&mut slot.values, fact)?;
            for &edge in slot.readers.iter() {
                append(&mut self.pending, (edge, fact))?;
            }
        }
        Ok(())
    }

    fn link(&mut self, id: usize, edge: Flow) -> Step<(), F> using alloc: Alloc<'_> {
        let id = self.root(id)?;
        let Ok(fresh) = self.edges.try_insert((id, edge)) else { return Err(Exit::LIMIT) };
        if fresh {
            let count = self.slots.get(id).ok_or(Exit::LIMIT)?.values.len();
            self.charge(count)?;
            let slot = self.slots.get_mut(id).ok_or(Exit::LIMIT)?;
            append(&mut slot.readers, edge)?;
            for &fact in slot.values.iter() {
                append(&mut self.pending, (edge, fact))?;
            }
        }
        Ok(())
    }

    /// A call can copy any reachable pointer into every reachable local.
    /// Their contents therefore have the same closure. Union by size shares
    /// that closure instead of materializing a local-by-pointer product.
    fn expose(&mut self, pool: usize, local: u32) -> Step<(), F> using alloc: Alloc<'_> {
        let mut a = self.root(pool)?;
        let mut b = self.root(idx(local))?;
        if a == b {
            return Ok(());
        }
        // Prefer the local on ties so its existing facts precede write-back.
        let size_a = self.slots.get(a).ok_or(Exit::LIMIT)?.size;
        let size_b = self.slots.get(b).ok_or(Exit::LIMIT)?.size;
        if size_a <= size_b {
            core::mem::swap(&mut a, &mut b);
        }
        let child = self.slots.get_mut(b).ok_or(Exit::LIMIT)?;
        child.parent = a;
        let values = child.values.len();
        let readers = child.readers.len();
        let parent = self.slots.get_mut(a).ok_or(Exit::LIMIT)?;
        parent.size = size_a.checked_add(size_b).ok_or(Exit::LIMIT)?;
        if parent.exposure == Exposure::Private {
            let count = parent.values.len();
            self.charge(count)?;
            let parent = self.slots.get_mut(a).ok_or(Exit::LIMIT)?;
            for &fact in parent.values.iter() {
                append(&mut self.pending, (Flow::Argument(a), fact))?;
            }
            let mut exposure = Exposure::NoLocal;
            parent.values.retain_mut(|fact| match *fact {
                Fact::Region { .. } => true,
                Fact::Local(_) if exposure == Exposure::NoLocal => {
                    exposure = Exposure::HasLocal;
                    true
                }
                Fact::Local(_) => false,
            });
            parent.exposure = exposure;
        }
        for i in 0..values {
            let fact = *self.slots.get(b).and_then(|s| s.values.get(i)).ok_or(Exit::LIMIT)?;
            self.insert(a, fact)?;
        }
        for i in 0..readers {
            let edge = *self.slots.get(b).and_then(|s| s.readers.get(i)).ok_or(Exit::LIMIT)?;
            self.link(a, edge)?;
        }
        let child = self.slots.get_mut(b).ok_or(Exit::LIMIT)?;
        child.values.clear();
        child.readers.clear();
        Ok(())
    }

    fn drain(&mut self) -> Step<(), F> using alloc: Alloc<'_> {
        let mut next = 0;
        while let Some(&(edge, fact)) = self.pending.get(next) {
            next += 1;
            match edge {
                Flow::Copy(to) => self.insert(to, fact)?,
                Flow::Deref(to, hop) => {
                    let address = match fact {
                        Fact::Local(_) => fact,
                        Fact::Region { root, mode, how } => {
                            let mode = if how == How::Opaque { mode.join(hop) } else { mode };
                            Fact::Region { root, mode, how: How::Exact }
                        }
                    };
                    self.insert(to, address)?;
                }
                Flow::Load(to) => match fact {
                    Fact::Local(m) => self.link(idx(m), Flow::Copy(to))?,
                    Fact::Region { .. } => {
                        self.insert(to, opaque(fact))?;
                        self.link(self.external, Flow::Copy(to))?;
                    }
                },
                Flow::Store(from) => match fact {
                    Fact::Local(m) => self.link(from, Flow::Copy(self.root(idx(m))?))?,
                    Fact::Region { .. } => self.link(from, Flow::Copy(self.external))?,
                },
                Flow::Argument(pool) => {
                    match fact {
                        Fact::Local(m) => self.expose(pool, m)?,
                        Fact::Region { .. } => self.link(self.external, Flow::Argument(pool))?,
                    }
                    self.insert(pool, opaque(fact))?;
                }
                Flow::DropWriteBack(pool) => {
                    // The destination of a destructor write may itself
                    // be external, observed later via a different alias.
                    if let Fact::Region { .. } = fact {
                        self.link(pool, Flow::Copy(self.external))?;
                    }
                }
            }
        }
        self.pending.clear();
        Ok(())
    }

    fn location(&mut self, place: PlaceId) -> Step<Location, F> using alloc: Alloc<'_> {
        let mut path = guard(Vec::new(), alloc);
        let mut at = place;
        let mut loc = loop {
            if let Some(loc) = *self.places.get(at.index()).ok_or(Exit::LIMIT)? {
                break loc;
            }
            let row = *self.body.places.get(at.index()).ok_or(Exit::LIMIT)?;
            match (row.parent, row.projection) {
                (Some(parent), Some(proj)) => {
                    let ty = self.body.places.get(parent.index()).ok_or(Exit::LIMIT)?.ty;
                    append(&mut path, (at, ty, proj))?;
                    at = parent;
                }
                (None, None) => {
                    let address = self.slot()?;
                    self.insert(address, Fact::Local(row.local.0))?;
                    let loc = Location { address, value: row.local.index() };
                    *self.places.get_mut(at.index()).ok_or(Exit::LIMIT)? = Some(loc);
                    break loc;
                }
                (Some(_), None) | (None, Some(_)) => return Err(Exit::LIMIT),
            }
        };
        while let Some((id, ty, proj)) = path.pop() {
            match proj {
                Proj::Field(_) | Proj::Fields(_) | Proj::Downcast(_) | Proj::Subslice { .. } => {}
                Proj::Index(_) | Proj::ConstIndex { .. } => {
                    if !matches!(self.shape(ty)?, Shape::Elem(_)) {
                        return Err(Exit::Err(ScanError::IndexOfNonArray { place, ty }));
                    }
                }
                Proj::Deref | Proj::DerefBox => {
                    let Some(hop) = self.shape(ty)?.hop() else {
                        return Err(Exit::Err(ScanError::DerefOfNonPointer { place, ty }));
                    };
                    let hop = if matches!(proj, Proj::DerefBox) { Mode::Excl } else { hop };
                    let address = self.slot()?;
                    let value = self.slot()?;
                    self.link(loc.value, Flow::Deref(address, hop))?;
                    self.link(address, Flow::Load(value))?;
                    loc = Location { address, value };
                }
            }
            *self.places.get_mut(id.index()).ok_or(Exit::LIMIT)? = Some(loc);
        }
        Ok(loc)
    }

    fn operand(&mut self, op: Operand, into: usize) -> Step<(), F> using alloc: Alloc<'_> {
        // Reused ranges still cost work when the operand has no facts.
        self.charge(1)?;
        match op {
            Operand::Copy(p) | Operand::Move(p) => {
                let value = self.location(p)?.value;
                self.link(value, Flow::Copy(into))?;
            }
            Operand::Const(c) => {
                if let ConstKind::StaticAddr(_) = self.body.consts.get(c.index()).ok_or(Exit::LIMIT)?.kind {
                    self.insert(into, STATIC_ADDRESS)?;
                }
            }
        }
        Ok(())
    }

    fn operand_facts(&self, op: Operand) -> Step<&[Fact], F> {
        match op {
            Operand::Copy(p) | Operand::Move(p) => {
                let loc = self.places.get(p.index()).copied().flatten().ok_or(Exit::LIMIT)?;
                self.values(loc.value)
            }
            Operand::Const(c) => match self.body.consts.get(c.index()).ok_or(Exit::LIMIT)?.kind {
                ConstKind::StaticAddr(_) => Ok(&[STATIC_ADDRESS]),
                ConstKind::Scalar { .. } | ConstKind::Item { .. } | ConstKind::Param(_)
                | ConstKind::Bytes(_) | ConstKind::Promoted(_) | ConstKind::FnItem { .. }
                | ConstKind::Anon(_) | ConstKind::CStr(_) => Ok(&[]),
            },
        }
    }

    /// Whether a transmute or cast from `src` to `dst` makes a pointer the walk cannot follow.
    fn makes_pointer_from_nothing(&self, src: Shape, dst: Shape) -> Step<bool, F> {
        let holds_pointers = |s: Shape| -> Step<bool, F> {
            Ok(match s {
                Shape::Scalar => false,
                Shape::Elem(e) => !matches!(self.shape(e)?, Shape::Scalar),
                Shape::Ref { .. } | Shape::Ptr { .. } | Shape::Boxed { .. } | Shape::Other => true,
            })
        };
        if dst.hop().is_some() {
            // A pointer from a value that is no pointer: an address made of an integer.
            return Ok(src.hop().is_none());
        }
        // A non-pointer aggregate may hide a fabricated pointer, even if
        // the source was just an integer or an array of bytes.
        holds_pointers(dst)
    }

    fn value_flows(&mut self, value: Value, into: usize) -> Step<(), F> using alloc: Alloc<'_> {
        match value {
            Value::Use(op) | Value::Repeat { operand: op, .. } => {
                self.operand(op, into)?
            }
            Value::RawAddress { place, .. } => {
                let address = self.location(place)?.address;
                self.link(address, Flow::Copy(into))?;
            }
            Value::Cast { kind, operand, ty } => {
                self.operand(operand, into)?;
                let made_up = match kind {
                    CastKind::FromExposedAddr => true,
                    CastKind::Transmute => {
                        let src = self.shape(operand_ty(self.body, operand).ok_or(Exit::LIMIT)?)?;
                        let dst = self.shape(ty)?;
                        self.makes_pointer_from_nothing(src, dst)?
                    }
                    CastKind::IntToInt | CastKind::IntToFloat | CastKind::FloatToInt
                    | CastKind::FloatToFloat | CastKind::PtrToPtr | CastKind::FnPtrToPtr
                    | CastKind::ExposeAddr | CastKind::Unsize | CastKind::ReifyFnPointer
                    | CastKind::ClosureFnPointer | CastKind::UnsafeFnPointer
                    | CastKind::MutToConstPointer | CastKind::ArrayToPointer => false,
                };
                if made_up {
                    self.insert(
                        into,
                        Fact::Region { root: Root::Global, mode: Mode::Shared, how: How::Exact },
                    )?;
                }
            }
            Value::Aggregate { operands, .. } | Value::FormatArgs { args: operands, .. } => {
                let body = self.body;
                for op in self::operands(body, operands)? {
                    self.operand(op, into)?;
                }
            }
            Value::Binary { op: BinOp::Offset, lhs, .. } => self.operand(lhs, into)?,
            Value::ThreadLocalAddr(_) => {
                self.insert(
                    into,
                    Fact::Region { root: Root::Global, mode: Mode::Shared, how: How::Exact },
                )?;
            }
            Value::Binary { .. }
            | Value::CheckedBinary { .. }
            | Value::Unary { .. }
            | Value::Len(_)
            | Value::Discriminant(_)
            | Value::SizeOf(_)
            | Value::AlignOf(_)
            | Value::OffsetOf { .. } => {}
        }
        Ok(())
    }

    fn store(&mut self, dest: PlaceId, from: usize) -> Step<(), F> using alloc: Alloc<'_> {
        let address = self.location(dest)?.address;
        self.link(address, Flow::Store(from))?;
        Ok(())
    }

    fn call_flows(
        &mut self,
        callee: Option<CalleeId>,
        args: impl Iterator<Item = Operand>,
        dest: Option<PlaceId>,
    ) -> Step<(), F> using alloc: Alloc<'_> {
        let inputs = self.slot()?;
        if let Some(id) = callee {
            if let Callee::Value(op) = *self.body.callees.get(id.index()).ok_or(Exit::LIMIT)? {
                self.operand(op, inputs)?;
            }
        }
        for op in args {
            self.operand(op, inputs)?;
        }
        let pool = self.slot()?;
        self.slots.get_mut(pool).ok_or(Exit::LIMIT)?.exposure = Exposure::NoLocal;
        self.link(inputs, Flow::Argument(pool))?;
        if let Some(d) = dest {
            self.store(d, pool)?;
        }
        Ok(())
    }

    /// Resolve once. Both the write-back analysis and the emitted call must
    /// agree about elision, the receiver address and the contextual argument.
    fn drop_flows(
        &mut self,
        place: PlaceId,
        context: Option<Local>,
        style: DropStyle,
    ) -> Step<(), F> using alloc: Alloc<'_> {
        let ty = self.body.places.get(place.index()).ok_or(Exit::LIMIT)?.ty;
        let target = need_or(self.facts.drop_glue(ty, style))?;
        append(&mut self.drops, target)?;
        if target.is_some() {
            let pool = self.slot()?;
            self.slots.get_mut(pool).ok_or(Exit::LIMIT)?.exposure = Exposure::NoLocal;
            self.link(pool, Flow::DropWriteBack(pool))?;
            let address = self.location(place)?.address;
            self.link(address, Flow::Argument(pool))?;
            if let Some(ctx) = context {
                self.link(ctx.index(), Flow::Argument(pool))?;
            }
        }
        Ok(())
    }

    fn settle(&mut self, reachable: &[bool]) -> Step<(), F> using alloc: Alloc<'_> {
        let body = self.body;
        for (block, &live) in body.blocks.iter().zip(reachable) {
            if !live {
                continue;
            }
            for row in body.statements.get(block.stmts.range()).ok_or(Exit::LIMIT)? {
                if let Some((dest, value)) = assignment(body, row.kind)? {
                    let from = self.slot()?;
                    self.value_flows(value, from)?;
                    self.store(dest, from)?;
                } else {
                    match row.kind {
                        StmtKind::BorrowPlace { dest, place, .. } => {
                            let address = self.location(place)?.address;
                            self.store(dest, address)?;
                        }
                        StmtKind::CallPoly { callee, witness_args, using_args, args, dest, .. } => {
                            let args = operands(body, witness_args)?
                                .chain(operands(body, using_args)?)
                                .chain(operands(body, args)?);
                            self.call_flows(Some(callee), args, dest)?;
                        }
                        StmtKind::Intrinsic { callee, args, dest, .. } => {
                            self.call_flows(Some(callee), operands(body, args)?, dest)?
                        }
                        StmtKind::TailCall { callee, args } => {
                            self.call_flows(Some(callee), operands(body, args)?, None)?
                        }
                        StmtKind::Suspend { kind: SuspendKind::Do { operand, dest }, .. } => {
                            self.call_flows(None, core::iter::once(operand), Some(dest))?;
                        }
                        StmtKind::DropPlace { place, .. } => {
                            self.drop_flows(place, None, DropStyle::Ordinary)?;
                        }
                        StmtKind::DropWith { place, ctx, is_bump_alloc, needs_drop, .. } => {
                            let style = DropStyle::Contextual {
                                context: body.locals.get(ctx.index()).ok_or(Exit::LIMIT)?.ty,
                                is_bump_alloc,
                                needs_drop,
                            };
                            self.drop_flows(place, Some(ctx), style)?;
                        }
                        StmtKind::Nop | StmtKind::Assign { .. } | StmtKind::TwoPhaseActivate(_)
                        | StmtKind::LoadPlace { .. } | StmtKind::StorePlace { .. }
                        | StmtKind::MovePlace { .. } | StmtKind::StorageLive(_)
                        | StmtKind::StorageDead(_) | StmtKind::MakeClosure { .. }
                        | StmtKind::Suspend { kind: SuspendKind::Await, .. }
                        | StmtKind::SwitchInt { .. } | StmtKind::Goto(_) | StmtKind::Return
                        | StmtKind::Resume | StmtKind::Unreachable | StmtKind::InlineAsm { .. }
                        | StmtKind::Assert { .. } | StmtKind::Assume(_) | StmtKind::RefineCheck { .. }
                        | StmtKind::SetDiscriminant { .. } | StmtKind::Cancelled | StmtKind::Terminate
                        | StmtKind::FakeRead(_) | StmtKind::Deinit(_) | StmtKind::Defer(_) => {}
                    }
                }
                // Drain in statement order for deterministic first-seen witnesses.
                self.drain()?;
            }
        }
        Ok(())
    }
}

fn assignment<N, E>(
    body: AirBodyView<'_>,
    stmt: StmtKind,
) -> Result<Option<(PlaceId, Value)>, Exit<N, E>> {
    Ok(match stmt {
        StmtKind::Assign { dest, value } => Some((dest, value)),
        StmtKind::LoadPlace { dest, place } => Some((dest, Value::Use(Operand::Copy(place)))),
        StmtKind::MovePlace { dest, place } => Some((dest, Value::Use(Operand::Move(place)))),
        StmtKind::StorePlace { place, value } => Some((place, Value::Use(value))),
        StmtKind::MakeClosure { dest, captures, .. } => Some((
            dest,
            Value::Aggregate {
                kind: AggregateKind::Closure,
                ty: body.places.get(dest.index()).ok_or(Exit::LIMIT)?.ty,
                operands: captures,
            },
        )),
        StmtKind::Nop | StmtKind::BorrowPlace { .. } | StmtKind::TwoPhaseActivate(_)
        | StmtKind::DropPlace { .. } | StmtKind::DropWith { .. } | StmtKind::StorageLive(_)
        | StmtKind::StorageDead(_) | StmtKind::CallPoly { .. } | StmtKind::Suspend { .. }
        | StmtKind::SwitchInt { .. } | StmtKind::Goto(_) | StmtKind::Return | StmtKind::Resume
        | StmtKind::Unreachable | StmtKind::InlineAsm { .. } | StmtKind::Intrinsic { .. }
        | StmtKind::Assert { .. } | StmtKind::Assume(_) | StmtKind::RefineCheck { .. }
        | StmtKind::SetDiscriminant { .. } | StmtKind::Cancelled | StmtKind::Terminate
        | StmtKind::FakeRead(_) | StmtKind::Deinit(_) | StmtKind::Defer(_)
        | StmtKind::TailCall { .. } => None,
    })
}

fn operands<'a, N, E>(
    body: AirBodyView<'a>,
    range: Range,
) -> Result<impl ExactSizeIterator<Item = Operand> + 'a, Exit<N, E>> {
    Ok(body.operands.get(range.range()).ok_or(Exit::LIMIT)?.iter().copied())
}

fn opaque(f: Fact) -> Fact {
    match f {
        Fact::Local(m) => Fact::Local(m),
        Fact::Region { root, mode, .. } => Fact::Region { root, mode, how: How::Opaque },
    }
}

impl<I: Copy> Scan<I> {
    fn word(&mut self, word: EffectSet, w: Witness<I>) {
        w.record(word, &mut self.row, &mut self.witness);
    }

    fn state_in<N, E>(
        &mut self,
        region: Region,
        w: Witness<I>,
        slots: &mut [Option<usize>],
    ) -> Result<(), Exit<N, E>> using alloc: Alloc<'_> {
        match region.root {
            Root::Global => self.word(EffectSet::STATE, w),
            Root::Param(param) => {
                let v = Via { param, mode: region.mode, witness: w };
                let slot = slots.get_mut(idx(param)).ok_or(Exit::LIMIT)?;
                match *slot {
                    Some(i) => {
                        let current = self.via.get_mut(i).ok_or(Exit::LIMIT)?;
                        if current.mode < v.mode {
                            *current = v;
                        }
                    }
                    None => {
                        *slot = Some(self.via.len());
                        append(&mut self.via, v)?;
                    }
                }
            }
        }
        Ok(())
    }
}

/// Scans one verified Stage A body with facts in that body's type and item namespaces.
pub fn scan<F: EffectFacts>(
    body: VerifiedAirBody<'_>,
    facts: &F,
) -> Result<Answer<Scan<F::Inst>, F::Need>, ScanError<F::Error>> using alloc: Alloc<'_> {
    finish_got(scan_inner(body, facts))
}

fn scan_inner<F: EffectFacts>(
    body: VerifiedAirBody<'_>,
    facts: &F,
) -> Step<Scan<F::Inst>, F> using alloc: Alloc<'_> {
    let body = body.view();
    let locals = body.locals.len();
    // Bound the edge × fact and argument × root products separately. Allow
    // 128 visits per AIR row for projections, hop variants and write-back.
    let budget = locals.saturating_add(body.places.len())
        .saturating_add(body.statements.len())
        .saturating_add(body.operands.len())
        .saturating_add(body.cases.len())
        .saturating_add(body.asm_outputs.len())
        .saturating_mul(128);
    let slot_count = locals.checked_add(1).ok_or(Exit::LIMIT)?;
    let Ok(places) = Vec::try_from_elem(None, body.places.len()) else {
        return Err(Exit::LIMIT);
    };
    let places = guard(places, alloc);
    let Ok(slots) = Vec::try_with_capacity(slot_count) else {
        return Err(Exit::LIMIT);
    };
    let mut w = guard(Walker {
        body,
        facts,
        slots,
        external: locals,
        remaining: budget,
        places: LinearGuard::dismiss(places),
        known: BTreeSet::new(),
        edges: BTreeSet::new(),
        pending: Vec::new(),
        drops: Vec::new(),
    }, alloc);
    for expected in 0..slot_count {
        if w.slot()? != expected {
            return Err(Exit::LIMIT);
        }
    }

    // Parameters: a pointer parameter's value is its own first hop; one passed by value holds
    // pointers into memory its caller hands in, each hop its type's.
    let mut hops = guard(Vec::new(), alloc);
    for (local, decl) in body.locals.iter().enumerate().skip(1) {
        let LocalKind::Param(j) = decl.kind else { break };
        let shape = w.shape(decl.ty)?;
        append(&mut hops, shape.hop())?;
        let fact = match shape {
            Shape::Scalar => None,
            Shape::Ref { .. } | Shape::Ptr { .. } | Shape::Boxed { .. } => {
                Some(Fact::Region { root: Root::Param(j), mode: Mode::Excl, how: How::Whole })
            }
            Shape::Elem(_) | Shape::Other => {
                Some(Fact::Region { root: Root::Param(j), mode: Mode::Excl, how: How::Opaque })
            }
        };
        if let Some(f) = fact {
            w.insert(local, f)?;
        }
    }
    // Verified ranges need not be disjoint. Charge ranges walked outside
    // operand flow before either constant folding or CFG traversal sees them.
    for row in body.statements {
        if let StmtKind::SwitchInt { cases, .. } = row.kind {
            w.charge(idx(cases.len()))?;
        }
        if let StmtKind::Assert { msg, .. } = row.kind {
            w.charge(idx(msg.len()))?;
        }
        if let StmtKind::InlineAsm { operands, outputs, .. } = row.kind {
            w.charge(idx(operands.len()))?;
            w.charge(idx(outputs.len()))?;
        }
    }
    let ssa = guard(build_ssa_consts::<F>(body)?, alloc);
    let cfg = guard(compute_reachable(body, facts, &ssa)?, alloc);
    w.settle(&cfg.reachable)?;

    let mut drops = w.drops.iter().copied();
    let Ok(via_slots) = Vec::try_from_elem(None, hops.len()) else {
        return Err(Exit::LIMIT);
    };
    let mut via_slots = guard(via_slots, alloc);
    let roots = hops.len().checked_add(1).ok_or(Exit::LIMIT)?;
    let Ok(latest) = Vec::try_from_elem(0usize, roots) else {
        return Err(Exit::LIMIT);
    };
    let mut subs = guard(SubBuf {
        remaining: budget,
        rows: Vec::new(),
        latest,
    }, alloc);
    let mut out = guard(Scan {
        hops: LinearGuard::dismiss(hops),
        trusted: EffectSet::PURE,
        row: EffectSet::PURE,
        witness: [None; EFFECT_BITS],
        via: Vec::new(),
        calls: Vec::new(),
        subs: Vec::new(),
        bound_args: Vec::new(),
    }, alloc);

    for (block, &is_reachable) in body.blocks.iter().zip(cfg.reachable.iter()) {
        if !is_reachable {
            continue;
        }
        for row in body.statements.get(block.stmts.range()).ok_or(Exit::LIMIT)? {
            let at = row.span;
            if let Some((_, value)) = assignment(body, row.kind)? {
                value_events(&w, value, at, &mut out, &mut via_slots, &mut subs.remaining)?;
                continue;
            }
            match row.kind {
                StmtKind::CallPoly { callee, witness_args, using_args, args, .. } => {
                    let args = CallOperands {
                        witness: witness_args,
                        contextual: using_args,
                        explicit: args,
                    };
                    call_events(&w, callee, args, at, &mut subs, &mut out)?;
                }
                StmtKind::Intrinsic { callee, args, .. } | StmtKind::TailCall { callee, args } => {
                    let args = CallOperands {
                        witness: Range::EMPTY,
                        contextual: Range::EMPTY,
                        explicit: args,
                    };
                    call_events(&w, callee, args, at, &mut subs, &mut out)?;
                }
                StmtKind::DropPlace { place, .. } => {
                    let target = drops.next().ok_or(Exit::LIMIT)?;
                    drop_events(&w, place, None, target, at, &mut subs, &mut out)?;
                }
                StmtKind::DropWith { place, ctx, .. } => {
                    let target = drops.next().ok_or(Exit::LIMIT)?;
                    drop_events(&w, place, Some(ctx), target, at, &mut subs, &mut out)?;
                }
                StmtKind::Assert { cond, expected, msg, .. } => {
                    operand_events(&w, cond, at, &mut out)?;
                    let holds = eval_const_bool(body, facts, &ssa, cond, 0)?
                        .is_some_and(|v| v == expected);
                    if !holds {
                        for op in operands(body, msg)? {
                            operand_events(&w, op, at, &mut out)?;
                        }
                        out.word(EffectSet::PANIC, Witness { at, cause: Cause::Op(Op::Assert) });
                    }
                }
                StmtKind::RefineCheck { cond, .. } => {
                    operand_events(&w, cond, at, &mut out)?;
                    if eval_const_bool(body, facts, &ssa, cond, 0)? != Some(true) {
                        out.word(EffectSet::PANIC, Witness { at, cause: Cause::Op(Op::Assert) });
                    }
                }
                StmtKind::SwitchInt { on, .. } | StmtKind::Assume(on) => {
                    operand_events(&w, on, at, &mut out)?
                }
                StmtKind::Terminate => {
                    out.word(EffectSet::PANIC, Witness { at, cause: Cause::Op(Op::Abort) })
                }
                StmtKind::InlineAsm { operands: inputs, .. } => {
                    for op in operands(body, inputs)? {
                        operand_events(&w, op, at, &mut out)?;
                    }
                    let w = Witness { at, cause: Cause::Unseen(Unseen::Asm) };
                    out.word(EffectSet::HOST_ALL, w);
                }
                StmtKind::Suspend { kind, .. } => {
                    if let SuspendKind::Do { operand, .. } = kind {
                        operand_events(&w, operand, at, &mut out)?;
                    }
                    out.word(EffectSet::SUSPEND, Witness { at, cause: Cause::Op(Op::Suspend) });
                }
                StmtKind::Nop
                | StmtKind::Assign { .. }
                | StmtKind::BorrowPlace { .. }
                | StmtKind::LoadPlace { .. }
                | StmtKind::StorePlace { .. }
                | StmtKind::MovePlace { .. }
                | StmtKind::MakeClosure { .. }
                | StmtKind::StorageLive(_)
                | StmtKind::StorageDead(_)
                | StmtKind::TwoPhaseActivate(_)
                | StmtKind::FakeRead(_)
                | StmtKind::SetDiscriminant { .. }
                | StmtKind::Deinit(_)
                | StmtKind::Defer(_)
                | StmtKind::Goto(_)
                | StmtKind::Cancelled
                | StmtKind::Return
                | StmtKind::Unreachable
                | StmtKind::Resume => {}
            }
        }
    }

    if let Some(at) = first_cycle::<F>(body, &cfg)? {
        out.word(EffectSet::DIVERGE, Witness { at, cause: Cause::Op(Op::Loop) });
    }

    out.via.sort_unstable_by_key(|via| via.param);
    Ok(LinearGuard::dismiss(out))
}

struct CallOperands {
    witness: Range,
    contextual: Range,
    explicit: Range,
}

fn call_events<F: EffectFacts>(
    w: &Walker<'_, '_, F>,
    callee: CalleeId,
    args: CallOperands,
    at: Span,
    subs: &mut SubBuf,
    out: &mut Scan<F::Inst>,
) -> Step<(), F> using alloc: Alloc<'_> {
    let callee = *w.body.callees.get(callee.index()).ok_or(Exit::LIMIT)?;
    let target = match callee {
        Callee::Value(op) => {
            operand_events(w, op, at, out)?;
            need_or(w.facts.callable(operand_ty(w.body, op).ok_or(Exit::LIMIT)?))?
        }
        Callee::WitnessMethod { witness, .. } => {
            operand_events(w, witness, at, out)?;
            need_or(w.facts.callee(callee))?
        }
        Callee::FnItem { .. } | Callee::Method { .. } | Callee::Intrinsic { .. } => {
            need_or(w.facts.callee(callee))?
        }
    };
    for op in operands(w.body, args.witness)? {
        operand_events(w, op, at, out)?;
    }
    subs.rows.clear();
    // A closure's environment is parameter zero. For a generic callable the
    // portable type can hide whether the resolved body takes an environment.
    // Keep both layouts in that case. Adjacent arguments still form one
    // contiguous group per parameter for push_sub.
    let needs_subs = matches!(target, Target::Body(_) | Target::Allocator(_));
    let mut offsets = 0..=0;
    let mut bound_callee = callee;
    if let Callee::Value(op) = callee {
        let ty = w.body.tys.get(operand_ty(w.body, op).ok_or(Exit::LIMIT)?);
        // A function item keeps its identity when called through a local.
        // The driver's parameter bounds are keyed by that item.
        if let Some(PortableTy::FnDef { item, args }) = ty {
            bound_callee = Callee::FnItem { item, args };
        }
        if needs_subs && !matches!(ty, Some(PortableTy::FnDef { .. } | PortableTy::FnPtr { .. })) {
            let first = u32::from(matches!(ty, Some(PortableTy::Closure { .. })));
            offsets = first..=1;
            arg_subs_of(w, op, 0, subs)?;
        }
    }
    let contextual = operands(w.body, args.contextual)?.map(|op| (op, None));
    let explicit = operands(w.body, args.explicit)?.zip(0u32..).map(|(op, i)| (op, Some(i)));
    for (index, (op, explicit_arg)) in contextual.chain(explicit).enumerate() {
        operand_events(w, op, at, out)?;
        let Ok(param) = Cast::<usize, u32>::narrow(index) else {
            return Err(Exit::LIMIT);
        };
        if needs_subs {
            for offset in offsets.clone() {
                let arg = param.checked_add(offset).ok_or(Exit::LIMIT)?;
                arg_subs_of(w, op, arg, subs)?;
            }
        }
        if let Some(arg) = explicit_arg {
            if let Some(bound) = need_or(w.facts.bound(bound_callee, arg))? {
                let value = need_or(w.facts.callable(operand_ty(w.body, op).ok_or(Exit::LIMIT)?))?;
                append(&mut out.bound_args, BoundArg { at, arg, bound, value })?;
            }
        }
    }
    subs.rows.sort_unstable();
    record_target(target, at, &subs.rows, out).map_err(Exit::Err)
}

fn drop_events<F: EffectFacts>(
    w: &Walker<'_, '_, F>,
    place: PlaceId,
    context: Option<Local>,
    target: Option<Target<F::Inst>>,
    at: Span,
    subs: &mut SubBuf,
    out: &mut Scan<F::Inst>,
) -> Step<(), F> using alloc: Alloc<'_> {
    if let Some(target) = target {
        if matches!(target, Target::Row { .. } | Target::Unseen(_)) {
            return record_target(target, at, &[], out).map_err(Exit::Err);
        }
        let address = w.places.get(place.index()).copied().flatten().ok_or(Exit::LIMIT)?.address;
        subs.rows.clear();
        subs_from_facts(w, w.values(address)?, 0, Some(Mode::Excl), subs)?;
        if let Some(local) = context {
            let hop = w.shape(w.body.locals.get(local.index()).ok_or(Exit::LIMIT)?.ty)?.hop();
            subs_from_facts(w, w.values(local.index())?, 1, hop, subs)?;
        }
        subs.rows.sort_unstable();
        record_target(target, at, &subs.rows, out).map_err(Exit::Err)?;
    }
    Ok(())
}

/// Writes a call's target: a summary to substitute, or a row, or every word.
fn record_target<I: Copy, E>(
    target: Target<I>,
    at: Span,
    arg_subs: &[Sub],
    out: &mut Scan<I>,
) -> Result<(), ScanError<E>> using alloc: Alloc<'_> {
    match target {
        Target::Body(i) | Target::Allocator(i) => {
            let Ok(subs_start) = Cast::<usize, u32>::narrow(out.subs.len()) else {
                return Err(ScanError::TooManySubs);
            };
            let Ok(count) = Cast::<usize, u32>::narrow(arg_subs.len()) else {
                return Err(ScanError::TooManySubs);
            };
            let subs_end = subs_start.checked_add(count).ok_or(ScanError::TooManySubs)?;
            if out.calls.try_reserve(1).is_err() || out.subs.try_extend_from_slice(arg_subs).is_err() {
                return Err(ScanError::TooManySubs);
            }
            let allocator = matches!(target, Target::Allocator(_));
            out.calls.push(Call { at, target: i, allocator, subs_start, subs_end });
        }
        Target::Row { row, from } => out.word(row, Witness { at, cause: Cause::Row(from) }),
        Target::Unseen(why) => {
            out.word(EffectSet::HOST_ALL, Witness { at, cause: Cause::Unseen(why) })
        }
    }
    Ok(())
}

/// The substitutions of one argument: the memory its value reaches.
fn arg_subs_of<F: EffectFacts>(
    w: &Walker<'_, '_, F>,
    op: Operand,
    arg: u32,
    into: &mut SubBuf,
) -> Step<(), F> using alloc: Alloc<'_> {
    let f = w.operand_facts(op)?;
    let hop = w.shape(operand_ty(w.body, op).ok_or(Exit::LIMIT)?)?.hop();
    subs_from_facts(w, f, arg, hop, into)
}

/// Substitutions from a value's pointer facts, `hop` the value's own pointer hop (`None` for a
/// value that is no pointer): a pointer read out of memory lands where its hop says; one into
/// a local reaches what that local holds.
fn subs_from_facts<F: EffectFacts>(
    w: &Walker<'_, '_, F>,
    facts: &[Fact],
    arg: u32,
    hop: Option<Mode>,
    into: &mut SubBuf,
) -> Step<(), F> using alloc: Alloc<'_> {
    into.remaining = into.remaining.checked_sub(facts.len()).ok_or(Exit::LIMIT)?;
    let mut local = None;
    let mut external = false;
    for f in facts {
        match *f {
            Fact::Local(m) => {
                let group = w.root(idx(m))?;
                if local.is_some_and(|previous| previous != group) {
                    return Err(Exit::LIMIT);
                }
                local = Some(group);
            }
            Fact::Region { root, mode, how: How::Exact | How::Whole } => {
                external = true;
                push_sub(into, Sub { arg, root, floor: mode })?
            }
            Fact::Region { root, mode, how: How::Opaque } => {
                external = true;
                // A pointer read out of memory: its own hop is its type's (a value that is no
                // pointer holds pointers whose hops the callee's walk takes).
                let floor = match hop {
                    Some(h) => mode.join(h),
                    None => mode,
                };
                push_sub(into, Sub { arg, root, floor })?;
            }
        }
    }
    if let Some(m) = local {
        // All transitively reachable locals were unified at this call.
        let contents = w.values(m)?;
        into.remaining = into.remaining.checked_sub(contents.len()).ok_or(Exit::LIMIT)?;
        for f in contents {
            if let Fact::Region { root, mode, .. } = *f {
                external = true;
                push_sub(into, Sub { arg, root, floor: mode })?;
            }
        }
    }
    if external {
        let contents = w.values(w.external)?;
        into.remaining = into.remaining.checked_sub(contents.len()).ok_or(Exit::LIMIT)?;
        let mut reached = None;
        for &fact in contents {
            match fact {
                Fact::Region { root, mode, .. } => push_sub(into, Sub { arg, root, floor: mode })?,
                Fact::Local(m) => {
                    let group = w.root(idx(m))?;
                    if reached.is_some_and(|previous| previous != group) {
                        return Err(Exit::LIMIT);
                    }
                    reached = Some(group);
                }
            }
        }
        if let Some(group) = reached {
            if Some(group) != local {
                let values = w.values(group)?;
                into.remaining = into.remaining.checked_sub(values.len()).ok_or(Exit::LIMIT)?;
                for &fact in values {
                    if let Fact::Region { root, mode, .. } = fact {
                        push_sub(into, Sub { arg, root, floor: mode })?;
                    }
                }
            }
        }
    }
    Ok(())
}

/// Calls and drops each emit one contiguous group per argument, so only the latest
/// row per root can match. Verified parameters are dense, with slot zero reserved for Global.
#[blaze::linear]
struct SubBuf {
    remaining: usize,
    rows: Vec<Sub>,
    latest: Vec<usize>,
}

impl DropWith<Alloc<'_>> for SubBuf {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.rows.drop_with(alloc);
        self.latest.drop_with(alloc);
    }
}

/// Validate both keys because clearing rows between calls leaves stale indices.
fn push_sub<N, E>(into: &mut SubBuf, s: Sub) -> Result<(), Exit<N, E>> using alloc: Alloc<'_> {
    let slot = match s.root {
        Root::Global => 0,
        Root::Param(j) => idx(j).checked_add(1).ok_or(Exit::LIMIT)?,
    };
    let latest = into.latest.get_mut(slot).ok_or(Exit::LIMIT)?;
    if let Some(row) = into.rows.get_mut(*latest) {
        if row.arg == s.arg && row.root == s.root {
            row.floor = row.floor.join(s.floor);
            return Ok(());
        }
    }
    *latest = into.rows.len();
    append(&mut into.rows, s)
}

fn operand_events<F: EffectFacts>(
    w: &Walker<'_, '_, F>,
    op: Operand,
    at: Span,
    out: &mut Scan<F::Inst>,
) -> Step<(), F> {
    if let Operand::Const(c) = op {
        if let ConstKind::StaticAddr(item) = w.body.consts.get(c.index()).ok_or(Exit::LIMIT)?.kind {
            let key = w.body.refs.get(item.index()).ok_or(Exit::LIMIT)?.fingerprint();
            let cause = match need_or(w.facts.static_kind(item))? {
                StaticKind::Frozen => None,
                StaticKind::Interior => Some(Op::InteriorStatic(key)),
                StaticKind::Mutable => Some(Op::MutableStatic(key)),
            };
            if let Some(op) = cause {
                out.word(EffectSet::STATE, Witness { at, cause: Cause::Op(op) });
            }
        }
    }
    Ok(())
}

fn value_events<F: EffectFacts>(
    w: &Walker<'_, '_, F>,
    value: Value,
    at: Span,
    out: &mut Scan<F::Inst>,
    via_slots: &mut [Option<usize>],
    remaining: &mut usize,
) -> Step<(), F> using alloc: Alloc<'_> {
    match value {
        Value::Use(op) | Value::Repeat { operand: op, .. } | Value::Unary { operand: op, .. } => {
            operand_events(w, op, at, out)?;
        }
        Value::Binary { lhs, rhs, .. } | Value::CheckedBinary { lhs, rhs, .. } => {
            operand_events(w, lhs, at, out)?;
            operand_events(w, rhs, at, out)?;
        }
        Value::Aggregate { operands: args, .. } | Value::FormatArgs { args, .. } => {
            for op in operands(w.body, args)? {
                operand_events(w, op, at, out)?;
            }
        }
        Value::ThreadLocalAddr(_) => {
            out.word(EffectSet::STATE, Witness { at, cause: Cause::Op(Op::ThreadLocal) })
        }
        Value::Cast { kind, operand, ty } => {
            operand_events(w, operand, at, out)?;
            let src = w.shape(operand_ty(w.body, operand).ok_or(Exit::LIMIT)?)?;
            let dst = w.shape(ty)?;
            match kind {
                CastKind::FromExposedAddr => {
                    out.word(EffectSet::STATE, Witness { at, cause: Cause::Op(Op::IntToPtr) })
                }
                CastKind::PtrToPtr | CastKind::Transmute
                    if src.is_shared_pointer() && dst.is_mut_pointer() =>
                {
                    // The primitive: memory behind a shared pointer made writable.
                    let f = w.operand_facts(operand)?;
                    *remaining = remaining.checked_sub(f.len()).ok_or(Exit::LIMIT)?;
                    // The source is a shared pointer (the guard): its hop is `Shared`.
                    let hop = Mode::Shared;
                    let wit = Witness { at, cause: Cause::Op(Op::SharedToMut) };
                    for fact in f.iter() {
                        match *fact {
                            // Into this body's own local: memory it owns, not `state`.
                            Fact::Local(_) => {}
                            Fact::Region { root, mode, how: How::Exact | How::Whole } => {
                                out.state_in(Region { root, mode }, wit, via_slots)?
                            }
                            Fact::Region { root, mode, how: How::Opaque } => {
                                out.state_in(Region { root, mode: mode.join(hop) }, wit, via_slots)?;
                            }
                        }
                    }
                }
                CastKind::Transmute => {
                    if w.makes_pointer_from_nothing(src, dst)? {
                        let op = if dst.hop().is_some() { Op::IntToPtr } else { Op::Transmute };
                        out.word(EffectSet::STATE, Witness { at, cause: Cause::Op(op) });
                    }
                }
                CastKind::IntToInt | CastKind::IntToFloat | CastKind::FloatToInt
                | CastKind::FloatToFloat | CastKind::PtrToPtr | CastKind::FnPtrToPtr
                | CastKind::ExposeAddr | CastKind::Unsize | CastKind::ReifyFnPointer
                | CastKind::ClosureFnPointer | CastKind::UnsafeFnPointer
                | CastKind::MutToConstPointer | CastKind::ArrayToPointer => {}
            }
        }
        Value::RawAddress { .. }
        | Value::Len(_)
        | Value::Discriminant(_)
        | Value::SizeOf(_)
        | Value::AlignOf(_)
        | Value::OffsetOf { .. } => {}
    }
    Ok(())
}

impl DropWith<Alloc<'_>> for Reachable {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.reachable.drop_with(alloc);
        self.selected.drop_with(alloc);
    }
}

#[blaze::linear]
struct Reachable {
    reachable: Vec<bool>,
    selected: Vec<Option<Block>>,
}

/// Computes blocks reachable from `Block(0)`, pruning statically dead arms of `StmtKind::SwitchInt`
/// whose discriminant folds to a compile-time constant (`debug_assert!(CONST_TRUE)`,
/// `if EMULATE_ATOMIC_BOOL`, `if cfg!(feature = ...)`) and unwind edges of `StmtKind::Assert` /
/// `StmtKind::RefineCheck` statically proven to succeed.
fn compute_reachable<F: EffectFacts>(
    body: AirBodyView<'_>,
    facts: &F,
    ssa: &[Option<Option<Value>>],
) -> Step<Reachable, F> using alloc: Alloc<'_> {
    let blocks = body.blocks.len();
    let Ok(reachable) = Vec::try_from_elem(false, blocks) else {
        return Err(Exit::LIMIT);
    };
    let reachable = guard(reachable, alloc);
    let Ok(selected) = Vec::try_from_elem(None, blocks) else {
        return Err(Exit::LIMIT);
    };
    let mut cfg = guard(Reachable {
        reachable: LinearGuard::dismiss(reachable),
        selected,
    }, alloc);
    if blocks == 0 {
        return Ok(LinearGuard::dismiss(cfg));
    }
    let mut work = guard(Vec::new(), alloc);
    *cfg.reachable.first_mut().ok_or(Exit::LIMIT)? = true;
    append(&mut work, Block(0))?;
    while let Some(block) = work.pop() {
        let rows = body.blocks.get(block.index())
            .and_then(|b| body.statements.get(b.stmts.range()))
            .ok_or(Exit::LIMIT)?;
        let term = rows.last().ok_or(Exit::LIMIT)?.kind;
        let selected = match term {
            StmtKind::SwitchInt { on, cases, otherwise } => {
                let cases = body.cases.get(cases.range()).ok_or(Exit::LIMIT)?;
                eval_const_scalar(body, facts, ssa, on, 0)?.and_then(|val| {
                    match cases.binary_search_by_key(&val, |case| case.value) {
                        Ok(index) => cases.get(index).map(|case| case.target),
                        Err(_) => Some(otherwise),
                    }
                })
            }
            StmtKind::Assert { cond, expected, next, .. } => {
                if eval_const_bool(body, facts, ssa, cond, 0)?.is_some_and(|v| v == expected) {
                    Some(next)
                } else {
                    None
                }
            }
            StmtKind::RefineCheck { cond, next, .. } => {
                if eval_const_bool(body, facts, ssa, cond, 0)? == Some(true) {
                    Some(next)
                } else {
                    None
                }
            }
            StmtKind::Nop
            | StmtKind::Assign { .. }
            | StmtKind::BorrowPlace { .. }
            | StmtKind::TwoPhaseActivate(_)
            | StmtKind::LoadPlace { .. }
            | StmtKind::StorePlace { .. }
            | StmtKind::MovePlace { .. }
            | StmtKind::DropPlace { .. }
            | StmtKind::DropWith { .. }
            | StmtKind::StorageLive(_)
            | StmtKind::StorageDead(_)
            | StmtKind::CallPoly { .. }
            | StmtKind::MakeClosure { .. }
            | StmtKind::Suspend { .. }
            | StmtKind::Goto(_)
            | StmtKind::Return
            | StmtKind::Resume
            | StmtKind::Unreachable
            | StmtKind::InlineAsm { .. }
            | StmtKind::Intrinsic { .. }
            | StmtKind::Assume(_)
            | StmtKind::SetDiscriminant { .. }
            | StmtKind::Cancelled
            | StmtKind::Terminate
            | StmtKind::FakeRead(_)
            | StmtKind::Deinit(_)
            | StmtKind::Defer(_)
            | StmtKind::TailCall { .. } => None,
        };
        *cfg.selected.get_mut(block.index()).ok_or(Exit::LIMIT)? = selected;
        let mut status: Step<(), F> = Ok(());
        let mut visit = |to: Block| {
            let Some(seen) = cfg.reachable.get_mut(to.index()) else {
                status = Err(Exit::LIMIT);
                return;
            };
            if !*seen {
                *seen = true;
                if work.try_push(to).is_err() {
                    status = Err(Exit::LIMIT);
                }
            }
        };
        if let Some(chosen) = selected {
            visit(chosen);
        } else {
            air_stmt_succs(body.cases, term, |id, _| visit(Block(id)));
        }
        for row in rows {
            if let StmtKind::Defer(target) = row.kind {
                visit(target);
            }
        }
        status?;
    }
    Ok(LinearGuard::dismiss(cfg))
}

/// The first statement of the block a reachable back edge returns to.
/// Unwinding can loop in cleanup or return through a catch to retry the operation.
fn first_cycle<F: EffectFacts>(
    body: AirBodyView<'_>,
    cfg: &Reachable,
) -> Step<Option<Span>, F> using alloc: Alloc<'_> {
    // Iterative depth-first search: 0 unseen, 1 on the path, 2 done.
    let blocks = body.blocks.len();
    let Ok(color) = Vec::try_from_elem(0u8, blocks) else {
        return Err(Exit::LIMIT);
    };
    let mut color = guard(color, alloc);
    let Ok(table) = Vec::<Vec<usize>>::try_with_capacity(blocks) else {
        return Err(Exit::LIMIT);
    };
    let mut succs = LinearGuard::new(table, |v| {
        v.drop_with_alloc_elems(alloc);
    });
    for (b, row) in body.blocks.iter().enumerate() {
        let mut next = guard(Vec::new(), alloc);
        if *cfg.reachable.get(b).ok_or(Exit::LIMIT)? {
            let rows = body.statements.get(row.stmts.range()).ok_or(Exit::LIMIT)?;
            if let Some(chosen) = *cfg.selected.get(b).ok_or(Exit::LIMIT)? {
                append(&mut next, chosen.index())?;
            } else {
                let term = rows.last().ok_or(Exit::LIMIT)?.kind;
                let mut status: Step<(), F> = Ok(());
                air_stmt_succs(body.cases, term, |id, _| {
                    if status.is_ok() {
                        status = append(&mut next, idx(id));
                    }
                });
                status?;
            }
            // Defer is a nonterminator. Its cleanup can return to the
            // registering block even when the terminator has no successors.
            for stmt in rows {
                if let StmtKind::Defer(target) = stmt.kind {
                    append(&mut next, target.index())?;
                }
            }
        }
        succs.push(LinearGuard::dismiss(next));
    }
    let mut stack = guard(Vec::<(usize, usize)>::new(), alloc);
    for (start, &reachable) in cfg.reachable.iter().enumerate() {
        let start_color = color.get_mut(start).ok_or(Exit::LIMIT)?;
        if !reachable || *start_color != 0 {
            continue;
        }
        *start_color = 1;
        append(&mut stack, (start, 0))?;
        while let Some((block, cursor)) = stack.last_mut() {
            let b = *block;
            let next = succs.get(b).ok_or(Exit::LIMIT)?.get(*cursor).copied();
            match next {
                Some(to) => {
                    *cursor += 1;
                    let target = color.get_mut(to).ok_or(Exit::LIMIT)?;
                    match *target {
                        0 => {
                            *target = 1;
                            append(&mut stack, (to, 0))?;
                        }
                        1 => {
                            let first = body.blocks.get(to)
                                .and_then(|block| body.statements.get(block.stmts.range()))
                                .and_then(|rows| rows.first())
                                .ok_or(Exit::LIMIT)?;
                            return Ok(Some(first.span));
                        }
                        2.. => {}
                    }
                }
                None => {
                    *color.get_mut(b).ok_or(Exit::LIMIT)? = 2;
                    stack.pop().ok_or(Exit::LIMIT)?;
                }
            }
        }
    }
    Ok(None)
}

/// Maximum recursion depth when folding single-assignment constant assert conditions (rule 18).
const MAX_CONST_ASSERT_DEPTH: usize = 8;

/// Single-assignment value map for constant-assert folding: `Some(Some(val))` means the local is
/// assigned whole exactly once, is not a parameter, and never has its address taken; `Some(None)`
/// means it was assigned more than once or had its address taken (never folded).
fn build_ssa_consts<F: EffectFacts>(
    body: AirBodyView<'_>,
) -> Step<Vec<Option<Option<Value>>>, F> using alloc: Alloc<'_> {
    let locals = body.locals.len();
    let Ok(defs) = Vec::try_from_elem(None, locals) else {
        return Err(Exit::LIMIT);
    };
    let mut defs = guard(defs, alloc);
    // Parameters are caller-provided, never constant.
    for (local, slot) in body.locals.iter().zip(defs.iter_mut()) {
        if matches!(local.kind, LocalKind::Param(_)) {
            *slot = Some(None);
        }
    }
    let invalidate = |defs: &mut Vec<Option<Option<Value>>>, p: PlaceId| -> Step<(), F> {
        let place = body.places.get(p.index()).ok_or(Exit::LIMIT)?;
        *defs.get_mut(place.local.index()).ok_or(Exit::LIMIT)? = Some(None);
        Ok(())
    };
    for row in body.statements {
        if let Some((dest, value)) = assignment(body, row.kind)? {
            let place = body.places.get(dest.index()).ok_or(Exit::LIMIT)?;
            let slot = defs.get_mut(place.local.index()).ok_or(Exit::LIMIT)?;
            *slot = if place.parent.is_none() && slot.is_none() {
                Some(Some(value))
            } else {
                Some(None)
            };
            if let Value::RawAddress { place, .. } = value {
                invalidate(&mut defs, place)?;
            }
            continue;
        }
        match row.kind {
            StmtKind::BorrowPlace { dest, place, .. } => {
                invalidate(&mut defs, dest)?;
                invalidate(&mut defs, place)?;
            }
            StmtKind::CallPoly { dest: Some(p), .. }
            | StmtKind::Intrinsic { dest: Some(p), .. }
            | StmtKind::Suspend { kind: SuspendKind::Do { dest: p, .. }, .. }
            | StmtKind::Deinit(p)
            | StmtKind::SetDiscriminant { place: p, .. } => invalidate(&mut defs, p)?,
            StmtKind::InlineAsm { outputs, .. } => {
                let outputs = body.asm_outputs.get(outputs.range()).ok_or(Exit::LIMIT)?;
                for &place in outputs.iter().flatten() {
                    invalidate(&mut defs, place)?;
                }
            }
            StmtKind::Nop | StmtKind::Assign { .. } | StmtKind::TwoPhaseActivate(_)
            | StmtKind::LoadPlace { .. } | StmtKind::StorePlace { .. }
            | StmtKind::MovePlace { .. } | StmtKind::DropPlace { .. } | StmtKind::DropWith { .. }
            | StmtKind::StorageLive(_) | StmtKind::StorageDead(_)
            | StmtKind::CallPoly { dest: None, .. } | StmtKind::MakeClosure { .. }
            | StmtKind::Suspend { kind: SuspendKind::Await, .. } | StmtKind::SwitchInt { .. }
            | StmtKind::Goto(_) | StmtKind::Return | StmtKind::Resume | StmtKind::Unreachable
            | StmtKind::Intrinsic { dest: None, .. } | StmtKind::Assert { .. }
            | StmtKind::Assume(_) | StmtKind::RefineCheck { .. } | StmtKind::Cancelled
            | StmtKind::Terminate | StmtKind::FakeRead(_) | StmtKind::Defer(_)
            | StmtKind::TailCall { .. } => {}
        }
    }
    Ok(LinearGuard::dismiss(defs))
}

fn operand_ty(body: AirBodyView<'_>, op: Operand) -> Option<AirTy> {
    match op {
        Operand::Const(c) => Some(body.consts.get(c.index())?.ty),
        Operand::Copy(p) | Operand::Move(p) => Some(body.places.get(p.index())?.ty),
    }
}

/// Constant folding has only a u128 carrier. Unsupported widths must not
/// prune effects or enter sign extension with an invalid shift count.
fn scalar_width<F: EffectFacts>(facts: &F, ty: AirTy) -> Option<(bool, u32)> {
    facts.int_width(ty).filter(|&(_, width)| (1..=128).contains(&width))
}

fn eval_const_bool<F: EffectFacts>(
    body: AirBodyView<'_>,
    facts: &F,
    ssa: &[Option<Option<Value>>],
    op: Operand,
    depth: usize,
) -> Step<Option<bool>, F> {
    Ok(eval_const_scalar(body, facts, ssa, op, depth)?.map(|bits| bits != 0))
}

fn eval_const_scalar<F: EffectFacts>(
    body: AirBodyView<'_>,
    facts: &F,
    ssa: &[Option<Option<Value>>],
    op: Operand,
    depth: usize,
) -> Step<Option<u128>, F> {
    if depth >= MAX_CONST_ASSERT_DEPTH {
        return Ok(None);
    }
    match op {
        Operand::Const(c) => {
            let decl = body.consts.get(c.index()).ok_or(Exit::LIMIT)?;
            let raw = match decl.kind {
                ConstKind::Scalar { bits } => Some(bits),
                ConstKind::Item { item, .. } => need_or(facts.const_item_scalar(item))?,
                ConstKind::Param(ix) => facts.const_param_scalar(ix),
                ConstKind::Bytes(_) | ConstKind::Promoted(_) | ConstKind::FnItem { .. }
                | ConstKind::StaticAddr(_) | ConstKind::Anon(_) | ConstKind::CStr(_) => None,
            };
            // Signed constants may arrive sign-extended. Equality and switch
            // dispatch both operate on the declared width's bit pattern.
            match facts.int_width(decl.ty) {
                Some((_, width @ 1..=127)) => Ok(raw.map(|bits| bits & ((1u128 << width) - 1))),
                Some((_, 128)) | None => Ok(raw),
                Some((_, 0 | 129..)) => Ok(None),
            }
        }
        Operand::Copy(p) | Operand::Move(p) => {
            let row = body.places.get(p.index()).ok_or(Exit::LIMIT)?;
            if let (Some(parent), Some(Proj::Field(1))) = (row.parent, row.projection) {
                let prow = body.places.get(parent.index()).ok_or(Exit::LIMIT)?;
                if prow.parent.is_some() {
                    return Ok(None);
                }
                if let Some(Some(Value::CheckedBinary { op: bop, lhs, rhs })) =
                    ssa.get(idx(prow.local.0)).copied().flatten()
                {
                    return Ok(
                        eval_checked_overflow(body, facts, ssa, bop, lhs, rhs, depth + 1)?
                            .map(u128::from),
                    );
                }
                return Ok(None);
            }
            if row.parent.is_some() {
                return Ok(None);
            }
            let Some(val) = ssa.get(idx(row.local.0)).copied().flatten().flatten() else {
                return Ok(None);
            };
            match val {
                Value::Use(inner) => eval_const_scalar(body, facts, ssa, inner, depth + 1),
                Value::SizeOf(ty) => Ok(facts.type_size(ty).map(u128::from)),
                Value::Unary { op: UnOp::Not, operand } => {
                    let Some(v) = eval_const_scalar(body, facts, ssa, operand, depth + 1)?
                    else {
                        return Ok(None);
                    };
                    let ty = operand_ty(body, operand).ok_or(Exit::LIMIT)?;
                    let out = if let Some((_, bits)) = scalar_width(facts, ty) {
                        let mask = if bits >= 128 { u128::MAX } else { (1u128 << bits) - 1 };
                        (!v) & mask
                    } else if body.tys.get(ty) == Some(PortableTy::Bool) {
                        u128::from(v == 0)
                    } else {
                        return Ok(None);
                    };
                    Ok(Some(out))
                }
                Value::Cast { kind: CastKind::IntToInt, operand, ty } => {
                    let Some(mut v) =
                        eval_const_scalar(body, facts, ssa, operand, depth + 1)?
                    else {
                        return Ok(None);
                    };
                    let src = operand_ty(body, operand).ok_or(Exit::LIMIT)?;
                    if let Some((signed, bits)) = scalar_width(facts, src) {
                        if signed {
                            v = u128::from_ne_bytes(sign_extend(v, bits).to_ne_bytes());
                        }
                    } else if !matches!(body.tys.get(src), Some(PortableTy::Bool | PortableTy::Char)) {
                        return Ok(None);
                    }
                    let Some((_, dst_bits)) = scalar_width(facts, ty) else {
                        return Ok(None);
                    };
                    let mask = if dst_bits >= 128 { u128::MAX } else { (1u128 << dst_bits) - 1 };
                    Ok(Some(v & mask))
                }
                Value::Binary { op: bop, lhs, rhs } => {
                    let l = eval_const_scalar(body, facts, ssa, lhs, depth + 1)?;
                    let r = eval_const_scalar(body, facts, ssa, rhs, depth + 1)?;
                    let res = match bop {
                        BinOp::BitAnd => {
                            if l == Some(0) || r == Some(0) {
                                Some(0)
                            } else {
                                l.zip(r).map(|(a, b)| a & b)
                            }
                        }
                        BinOp::BitOr => l.zip(r).map(|(a, b)| a | b),
                        BinOp::BitXor => l.zip(r).map(|(a, b)| a ^ b),
                        BinOp::Eq | BinOp::Ne => l.zip(r).and_then(|(a, b)| {
                            // Raw bits disagree with float equality for signed zero and NaN.
                            let ty = operand_ty(body, lhs)?;
                            let can_compare_bits = scalar_width(facts, ty).is_some()
                                || matches!(
                                    body.tys.get(ty),
                                    Some(PortableTy::Bool | PortableTy::Char)
                                );
                            if !can_compare_bits {
                                return None;
                            }
                            let result = if matches!(bop, BinOp::Eq) { a == b } else { a != b };
                            Some(u128::from(result))
                        }),
                        BinOp::Lt => l.zip(r).and_then(|(a, b)| {
                            let (signed, bits) = scalar_width(facts, operand_ty(body, lhs)?)?;
                            Some(u128::from(cmp_ints(a, b, signed, bits).is_lt()))
                        }),
                        BinOp::Le => l.zip(r).and_then(|(a, b)| {
                            let (signed, bits) = scalar_width(facts, operand_ty(body, lhs)?)?;
                            Some(u128::from(cmp_ints(a, b, signed, bits).is_le()))
                        }),
                        BinOp::Gt => l.zip(r).and_then(|(a, b)| {
                            let (signed, bits) = scalar_width(facts, operand_ty(body, lhs)?)?;
                            Some(u128::from(cmp_ints(a, b, signed, bits).is_gt()))
                        }),
                        BinOp::Ge => l.zip(r).and_then(|(a, b)| {
                            let (signed, bits) = scalar_width(facts, operand_ty(body, lhs)?)?;
                            Some(u128::from(cmp_ints(a, b, signed, bits).is_ge()))
                        }),
                        BinOp::Add | BinOp::Sub | BinOp::Mul => l.zip(r).and_then(|(a, b)| {
                            let (_, bits) = scalar_width(facts, operand_ty(body, lhs)?)?;
                            let mask = if bits >= 128 { u128::MAX } else { (1u128 << bits) - 1 };
                            let v = if matches!(bop, BinOp::Add) {
                                a.wrapping_add(b)
                            } else if matches!(bop, BinOp::Sub) {
                                a.wrapping_sub(b)
                            } else {
                                a.wrapping_mul(b)
                            };
                            Some(v & mask)
                        }),
                        BinOp::Div | BinOp::Rem => l.zip(r).and_then(|(a, b)| {
                            let (signed, bits) = scalar_width(facts, operand_ty(body, lhs)?)?;
                            let mask = if bits >= 128 { u128::MAX } else { (1u128 << bits) - 1 };
                            if signed {
                                let sa = sign_extend(a, bits);
                                let sb = sign_extend(b, bits);
                                // The i128 carrier can represent a narrow MIN / -1,
                                // but the source operation (including %) overflows.
                                if sb == -1 && a & mask == 1u128 << (bits - 1) {
                                    return None;
                                }
                                let out = if matches!(bop, BinOp::Div) {
                                    sa.checked_div(sb)?
                                } else {
                                    sa.checked_rem(sb)?
                                };
                                Some(u128::from_ne_bytes(out.to_ne_bytes()) & mask)
                            } else {
                                let ua = a & mask;
                                let ub = b & mask;
                                if ub == 0 {
                                    return None;
                                }
                                Some(if matches!(bop, BinOp::Div) { ua / ub } else { ua % ub })
                            }
                        }),
                        BinOp::Shl | BinOp::Shr | BinOp::Cmp | BinOp::Offset => None,
                    };
                    Ok(res)
                }
                Value::RawAddress { .. } | Value::CheckedBinary { .. }
                | Value::Unary { op: UnOp::Neg | UnOp::PtrMetadata, .. }
                | Value::Cast { kind: CastKind::IntToFloat | CastKind::FloatToInt | CastKind::FloatToFloat
                      | CastKind::PtrToPtr | CastKind::FnPtrToPtr | CastKind::ExposeAddr
                      | CastKind::Unsize | CastKind::ReifyFnPointer | CastKind::ClosureFnPointer
                      | CastKind::UnsafeFnPointer | CastKind::MutToConstPointer
                      | CastKind::ArrayToPointer | CastKind::Transmute | CastKind::FromExposedAddr, .. }
                | Value::Aggregate { .. } | Value::Repeat { .. } | Value::Len(_)
                | Value::Discriminant(_) | Value::AlignOf(_) | Value::ThreadLocalAddr(_)
                | Value::OffsetOf { .. } | Value::FormatArgs { .. } => Ok(None),
            }
        }
    }
}

fn sign_extend(bits_val: u128, width: u32) -> i128 {
    if width >= 128 {
        i128::from_ne_bytes(bits_val.to_ne_bytes())
    } else {
        let shift = 128 - width;
        i128::from_ne_bytes((bits_val << shift).to_ne_bytes()) >> shift
    }
}

fn cmp_ints(a: u128, b: u128, signed: bool, width: u32) -> core::cmp::Ordering {
    if signed {
        sign_extend(a, width).cmp(&sign_extend(b, width))
    } else {
        let mask = if width >= 128 { u128::MAX } else { (1u128 << width) - 1 };
        (a & mask).cmp(&(b & mask))
    }
}

fn eval_checked_overflow<F: EffectFacts>(
    body: AirBodyView<'_>,
    facts: &F,
    ssa: &[Option<Option<Value>>],
    bop: BinOp,
    lhs: Operand,
    rhs: Operand,
    depth: usize,
) -> Step<Option<bool>, F> {
    let Some((signed, bits)) = operand_ty(body, lhs).and_then(|ty| scalar_width(facts, ty)) else {
        return Ok(None);
    };
    match bop {
        BinOp::Shl | BinOp::Shr => {
            // Shift overflow depends ONLY on the shift amount `rhs`, not on `lhs`.
            let Some(r) = eval_const_scalar(body, facts, ssa, rhs, depth)? else {
                return Ok(None);
            };
            let Some((signed, width)) = operand_ty(body, rhs).and_then(|ty| scalar_width(facts, ty)) else {
                return Ok(None);
            };
            if signed && sign_extend(r, width) < 0 {
                return Ok(Some(true));
            }
            Ok(Some(r >= u128::from(bits)))
        }
        BinOp::Add | BinOp::Sub | BinOp::Mul => {
            let Some(l) = eval_const_scalar(body, facts, ssa, lhs, depth)? else {
                return Ok(None);
            };
            let Some(r) = eval_const_scalar(body, facts, ssa, rhs, depth)? else {
                return Ok(None);
            };
            if signed {
                let sa = sign_extend(l, bits);
                let sb = sign_extend(r, bits);
                let (min, max) = if bits >= 128 {
                    (i128::MIN, i128::MAX)
                } else {
                    (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1)
                };
                let res = if matches!(bop, BinOp::Add) {
                    sa.checked_add(sb)
                } else if matches!(bop, BinOp::Sub) {
                    sa.checked_sub(sb)
                } else {
                    sa.checked_mul(sb)
                };
                Ok(Some(res.map_or(true, |v| v < min || v > max)))
            } else {
                let mask = if bits >= 128 { u128::MAX } else { (1u128 << bits) - 1 };
                let a = l & mask;
                let b = r & mask;
                let overflow = if matches!(bop, BinOp::Add) {
                    a.checked_add(b).map_or(true, |v| v > mask)
                } else if matches!(bop, BinOp::Sub) {
                    a < b
                } else {
                    a.checked_mul(b).map_or(true, |v| v > mask)
                };
                Ok(Some(overflow))
            }
        }
        BinOp::Div | BinOp::Rem | BinOp::BitXor | BinOp::BitAnd | BinOp::BitOr | BinOp::Eq
        | BinOp::Lt | BinOp::Le | BinOp::Ne | BinOp::Ge | BinOp::Gt | BinOp::Cmp | BinOp::Offset => Ok(None),
    }
}
