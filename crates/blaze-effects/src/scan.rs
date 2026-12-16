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
//! the body by a borrow is `Exact` (it points where the borrowed place is). The facts are joined
//! over every row of the body until nothing grows (flow-insensitive; the domain is finite: at
//! most `2 * (params + 1) * 3 + locals` facts a local, so the loop ends).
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
//! - inline assembly, and a call the facts call [`Target::Unseen`]: every word.
//!
//! A write through a raw pointer read out of a parameter is taken as the parameter's owned
//! memory (a `Vec`'s or a `Box`'s buffer), not as `state`: Rust gives a raw pointer no
//! ownership, so a library that shares raw-pointer memory without an `UnsafeCell` is not seen
//! (effect-check.md, "Not seen").
#![blaze::sans_io]

use blaze_typeck::typed_body::{
    AirBodyView, AirTy, BinOp, Block, BlockKind, Callee, CalleeId, CastKind, ConstKind, Local,
    LocalKind, Operand, Place, PlaceId, PortableTy, Proj, Range, Span, StmtKind, SuspendKind, UnOp,
    Unwind, Value, VerifiedAirBody,
};
use blaze_ids::Fingerprint;
use blaze_int::Cast;
use blaze_own::cap::Vec;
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
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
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
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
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
    /// The substitutions of `call`.
    pub fn subs_of(&self, call: &Call<I>) -> &[Sub] {
        &self.subs
            [Cast::<u32, usize>::widen(call.subs_start)..Cast::<u32, usize>::widen(call.subs_end)]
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
    /// The scan's substitution table passed `u32::MAX` rows.
    TooManySubs,
}

/// How a pointer fact's own hop is decided.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum How {
    /// Made in the body by a borrow: it points exactly where the borrowed place is.
    Exact,
    /// A parameter's own pointer value: its first hop is judged at the root, or by the caller.
    Whole,
    /// Read out of memory: its hop is its type's, applied where it is dereferenced.
    Opaque,
}

/// One thing a value's pointers may point to.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Fact {
    /// The bytes of this body's local.
    Local(u32),
    Region {
        root: Root,
        mode: Mode,
        how: How,
    },
}

/// Memory a place designates.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Tgt {
    Local(u32),
    Region(Region),
}

/// A walked place: the local whose own bytes it is in (no deref on the way), or the memory the
/// last deref reached; and its type.
#[blaze::linear]
enum Walked {
    Own { local: u32 },
    Mem { targets: Vec<Tgt> },
}

impl DropWith<Alloc<'_>> for Walked {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        if let Self::Mem { targets } = self {
            targets.drop_with(alloc);
        }
    }
}

enum Exit<N, E> {
    Need(N),
    Err(ScanError<E>),
}

type Step<T, F> = Result<T, Exit<<F as EffectFacts>::Need, <F as EffectFacts>::Error>>;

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

fn push_once<T: PartialEq>(into: &mut Vec<T>, item: T) -> bool using alloc: Alloc<'_> {
    if into.iter().any(|x| *x == item) {
        return false;
    }
    into.push(item);
    true
}

fn idx(n: u32) -> usize {
    Cast::<u32, usize>::widen(n)
}

#[blaze::linear]
struct Walker<'b, 'f, F: EffectFacts> {
    body: AirBodyView<'b>,
    facts: &'f F,
    /// Each local's pointer facts.
    ptrs: Vec<Vec<Fact>>,
}

impl<F: EffectFacts> DropWith<Alloc<'_>> for Walker<'_, '_, F> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.ptrs.drop_with_alloc_elems(alloc);
    }
}

impl<'b, 'f, F: EffectFacts> Walker<'b, 'f, F> {
    fn shape(&self, ty: AirTy) -> Step<Shape, F> {
        need_or(self.facts.shape(ty))
    }

    /// The projections of `place` from its local up, in order.
    fn chain(&self, place: PlaceId) -> (u32, Vec<(Place, Proj)>) using alloc: Alloc<'_> {
        let mut projs = Vec::new();
        let mut at = place;
        loop {
            let row = self.body.places[at.index()];
            match (row.parent, row.projection) {
                (Some(parent), Some(proj)) => {
                    projs.push((self.body.places[parent.index()], proj));
                    at = parent;
                }
                (None, _) | (Some(_), None) => {
                    projs.reverse();
                    return (row.local.0, projs);
                }
            }
        }
    }

    /// The memory behind a pointer stored in local `l`'s bytes, dereferenced with hop `hop`.
    fn from_local_bytes(&self, l: u32, hop: Mode, into: &mut Vec<Tgt>) using alloc: Alloc<'_> {
        for f in self.ptrs[idx(l)].iter() {
            let t = match *f {
                Fact::Local(m) => Tgt::Local(m),
                Fact::Region { root, mode, how: How::Exact | How::Whole } => {
                    Tgt::Region(Region { root, mode })
                }
                Fact::Region { root, mode, how: How::Opaque } => {
                    Tgt::Region(Region { root, mode: mode.join(hop) })
                }
            };
            push_once(into, t);
        }
    }

    fn walk(&self, place: PlaceId) -> Step<Walked, F> using alloc: Alloc<'_> {
        let (local, projs) = self.chain(place);
        let projs = guard(projs, alloc);
        let mut cur = guard(Walked::Own { local }, alloc);
        for &(parent, proj) in projs.iter() {
            match proj {
                Proj::Field(_) | Proj::Fields(_) | Proj::Downcast(_) | Proj::Subslice { .. } => {}
                Proj::Index(_) | Proj::ConstIndex { .. } => {
                    if !matches!(self.shape(parent.ty)?, Shape::Elem(_)) {
                        return Err(Exit::Err(ScanError::IndexOfNonArray { place, ty: parent.ty }));
                    }
                }
                Proj::Deref | Proj::DerefBox => {
                    let Some(hop) = self.shape(parent.ty)?.hop() else {
                        return Err(Exit::Err(ScanError::DerefOfNonPointer { place, ty: parent.ty }));
                    };
                    let hop = if matches!(proj, Proj::DerefBox) { Mode::Excl } else { hop };
                    let mut targets = Vec::new();
                    match &*cur {
                        Walked::Own { local, .. } => {
                            self.from_local_bytes(*local, hop, &mut targets)
                        }
                        Walked::Mem { targets: before, .. } => {
                            for t in before.iter() {
                                match *t {
                                    Tgt::Local(m) => self.from_local_bytes(m, hop, &mut targets),
                                    Tgt::Region(r) => {
                                        push_once(
                                            &mut targets,
                                            Tgt::Region(Region {
                                                root: r.root,
                                                mode: r.mode.join(hop),
                                            }),
                                        );
                                    }
                                }
                            }
                        }
                    }
                    cur = guard(Walked::Mem { targets }, alloc);
                }
            };
        }
        Ok(LinearGuard::dismiss(cur))
    }

    /// The pointer facts of the value stored at `place`.
    fn value_ptrs(&self, place: PlaceId, into: &mut Vec<Fact>) -> Step<(), F> using alloc: Alloc<'_> {
        match &*guard(self.walk(place)?, alloc) {
            Walked::Own { local, .. } => {
                for f in self.ptrs[idx(*local)].iter() {
                    push_once(into, *f);
                }
            }
            Walked::Mem { targets, .. } => {
                for t in targets.iter() {
                    match *t {
                        Tgt::Local(m) => {
                            for f in self.ptrs[idx(m)].iter() {
                                push_once(into, *f);
                            }
                        }
                        Tgt::Region(r) => {
                            push_once(
                                into,
                                Fact::Region { root: r.root, mode: r.mode, how: How::Opaque },
                            );
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// The facts of a pointer to `place` (a borrow, a raw address).
    fn address_of(&self, place: PlaceId, into: &mut Vec<Fact>) -> Step<(), F> using alloc: Alloc<'_> {
        match &*guard(self.walk(place)?, alloc) {
            Walked::Own { local, .. } => {
                push_once(into, Fact::Local(*local));
            }
            Walked::Mem { targets, .. } => {
                for t in targets.iter() {
                    let f = match *t {
                        Tgt::Local(m) => Fact::Local(m),
                        Tgt::Region(r) => {
                            Fact::Region { root: r.root, mode: r.mode, how: How::Exact }
                        }
                    };
                    push_once(into, f);
                }
            }
        }
        Ok(())
    }

    fn operand_facts(&self, op: Operand, into: &mut Vec<Fact>) -> Step<(), F> using alloc: Alloc<'_> {
        match op {
            Operand::Copy(p) | Operand::Move(p) => self.value_ptrs(p, into),
            Operand::Const(c) => {
                if let ConstKind::StaticAddr(_) = self.body.consts[c.index()].kind {
                    push_once(
                        into,
                        Fact::Region { root: Root::Global, mode: Mode::Excl, how: How::Exact },
                    );
                }
                Ok(())
            }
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
        // Two non-pointer types that may each hold pointers: what is inside is not followed.
        Ok(holds_pointers(src)? && holds_pointers(dst)?)
    }

    fn value_facts(&self, value: Value, into: &mut Vec<Fact>) -> Step<(), F> using alloc: Alloc<'_> {
        match value {
            Value::Use(op) | Value::Repeat { operand: op, .. } => {
                self.operand_facts(op, into)?
            }
            Value::RawAddress { place, .. } => self.address_of(place, into)?,
            Value::Cast { kind, operand, ty } => {
                self.operand_facts(operand, into)?;
                let made_up = match kind {
                    CastKind::FromExposedAddr => true,
                    CastKind::Transmute => {
                        let src = self.shape(operand_ty(self.body, operand))?;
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
                    push_once(
                        into,
                        Fact::Region { root: Root::Global, mode: Mode::Shared, how: How::Exact },
                    );
                }
            }
            Value::Aggregate { operands, .. } | Value::FormatArgs { args: operands, .. } => {
                for op in self.body.operands[operands.range()].iter().copied() {
                    self.operand_facts(op, into)?;
                }
            }
            Value::Binary { op: BinOp::Offset, lhs, .. } => self.operand_facts(lhs, into)?,
            Value::ThreadLocalAddr(_) => {
                push_once(
                    into,
                    Fact::Region { root: Root::Global, mode: Mode::Shared, how: How::Exact },
                );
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

    /// Adds `facts` to what `dest` holds: its local's facts, or a local the store lands in. A
    /// store into memory of a root is not kept: a load from there is `Opaque`, bounded by the
    /// slot's type.
    fn store(&mut self, dest: PlaceId, facts: &[Fact]) -> Step<bool, F> using alloc: Alloc<'_> {
        let mut grew = false;
        match &*guard(self.walk(dest)?, alloc) {
            Walked::Own { local, .. } => {
                for f in facts {
                    grew |= push_once(&mut self.ptrs[idx(*local)], *f);
                }
            }
            Walked::Mem { targets, .. } => {
                for t in targets.iter() {
                    if let Tgt::Local(m) = *t {
                        for f in facts {
                            grew |= push_once(&mut self.ptrs[idx(m)], *f);
                        }
                    }
                }
            }
        }
        Ok(grew)
    }

    /// The locals reachable from `facts` through what the locals hold.
    fn reachable_locals(&self, facts: &[Fact], into: &mut Vec<u32>) using alloc: Alloc<'_> {
        let mut work = guard(Vec::new(), alloc);
        for f in facts {
            if let Fact::Local(m) = *f {
                if push_once(into, m) {
                    work.push(m);
                }
            }
        }
        while let Some(m) = work.pop() {
            for f in self.ptrs[idx(m)].iter() {
                if let Fact::Local(n) = *f {
                    if push_once(into, n) {
                        work.push(n);
                    }
                }
            }
        }
    }

    /// A callee may return, or store through any argument, any pointer the arguments reach: the
    /// call's destination and every local the arguments reach hold them all, read as `Opaque`.
    fn call_flows(
        &mut self,
        args: impl Iterator<Item = Operand>,
        dest: Option<PlaceId>,
    ) -> Step<bool, F> using alloc: Alloc<'_> {
        let mut all = guard(Vec::new(), alloc);
        for op in args {
            self.operand_facts(op, &mut all)?;
        }
        let mut seen = guard(Vec::new(), alloc);
        self.reachable_locals(&all, &mut seen);
        let mut flowed = guard(Vec::new(), alloc);
        for f in all.iter() {
            push_once(&mut flowed, opaque(*f));
        }
        for m in seen.iter() {
            for f in self.ptrs[idx(*m)].iter() {
                push_once(&mut flowed, opaque(*f));
            }
        }
        let mut grew = false;
        for m in seen.iter() {
            for f in flowed.iter() {
                grew |= push_once(&mut self.ptrs[idx(*m)], *f);
            }
        }
        if let Some(d) = dest {
            grew |= self.store(d, &flowed)?;
        }
        Ok(grew)
    }

    /// Joins every row's facts until nothing grows.
    fn settle(&mut self, reachable: &[bool]) -> Step<(), F> using alloc: Alloc<'_> {
        loop {
            let mut grew = false;
            let body = self.body;
            let rows = body
                .blocks
                .iter()
                .zip(reachable)
                .filter(|(_, live)| **live)
                .flat_map(|(block, _)| &body.statements[block.stmts.range()]);
            for row in rows {
                if let Some((dest, value)) = assignment(body, row.kind) {
                    let mut f = guard(Vec::new(), alloc);
                    self.value_facts(value, &mut f)?;
                    grew |= self.store(dest, &f)?;
                    continue;
                }
                match row.kind {
                    StmtKind::BorrowPlace { dest, place, .. } => {
                        let mut f = guard(Vec::new(), alloc);
                        self.address_of(place, &mut f)?;
                        grew |= self.store(dest, &f)?;
                    }
                    StmtKind::CallPoly { witness_args, using_args, args, dest, .. } => {
                        let args = operands(body, witness_args)
                            .chain(operands(body, using_args))
                            .chain(operands(body, args));
                        grew |= self.call_flows(args, dest)?;
                    }
                    StmtKind::Intrinsic { args, dest, .. } => {
                        grew |= self.call_flows(operands(body, args), dest)?
                    }
                    StmtKind::TailCall { args, .. } => {
                        grew |= self.call_flows(operands(body, args), None)?
                    }
                    StmtKind::Suspend { kind: SuspendKind::Do { operand, dest }, .. } => {
                        grew |= self.call_flows(core::iter::once(operand), Some(dest))?;
                    }
                    StmtKind::Nop | StmtKind::Assign { .. } | StmtKind::TwoPhaseActivate(_)
                    | StmtKind::LoadPlace { .. } | StmtKind::StorePlace { .. }
                    | StmtKind::MovePlace { .. } | StmtKind::DropPlace { .. }
                    | StmtKind::DropWith { .. } | StmtKind::StorageLive(_)
                    | StmtKind::StorageDead(_) | StmtKind::MakeClosure { .. }
                    | StmtKind::Suspend { kind: SuspendKind::Await, .. }
                    | StmtKind::SwitchInt { .. } | StmtKind::Goto(_) | StmtKind::Return
                    | StmtKind::Resume | StmtKind::Unreachable | StmtKind::InlineAsm { .. }
                    | StmtKind::Assert { .. } | StmtKind::Assume(_) | StmtKind::RefineCheck { .. }
                    | StmtKind::SetDiscriminant { .. } | StmtKind::Cancelled | StmtKind::Terminate
                    | StmtKind::FakeRead(_) | StmtKind::Deinit(_) | StmtKind::Defer(_) => {}
                }
            }
            if !grew {
                return Ok(());
            }
        }
    }
}

fn assignment(body: AirBodyView<'_>, stmt: StmtKind) -> Option<(PlaceId, Value)> {
    match stmt {
        StmtKind::Assign { dest, value } => Some((dest, value)),
        StmtKind::LoadPlace { dest, place } => Some((dest, Value::Use(Operand::Copy(place)))),
        StmtKind::MovePlace { dest, place } => Some((dest, Value::Use(Operand::Move(place)))),
        StmtKind::StorePlace { place, value } => Some((place, Value::Use(value))),
        StmtKind::MakeClosure { dest, captures, .. } => Some((
            dest,
            Value::Aggregate {
                kind: blaze_typeck::typed_body::AggregateKind::Closure,
                ty: body.places[dest.index()].ty,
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
    }
}

fn operands(body: AirBodyView<'_>, range: Range) -> impl ExactSizeIterator<Item = Operand> + '_ {
    body.operands[range.range()].iter().copied()
}

fn opaque(f: Fact) -> Fact {
    match f {
        Fact::Local(m) => Fact::Local(m),
        Fact::Region { root, mode, .. } => Fact::Region { root, mode, how: How::Opaque },
    }
}

impl<I: Copy> Scan<I> {
    fn word(&mut self, word: EffectSet, w: Witness<I>) {
        for (i, (_, one)) in EffectSet::WORDS.iter().enumerate() {
            if word.contains(*one) && !self.row.contains(*one) {
                self.row = self.row.union(*one);
                self.witness[i] = Some(w);
            }
        }
    }

    fn state_in(&mut self, region: Region, w: Witness<I>) using alloc: Alloc<'_> {
        match region.root {
            Root::Global => self.word(EffectSet::STATE, w),
            Root::Param(param) => {
                add_via(&mut self.via, Via { param, mode: region.mode, witness: w });
            }
        }
    }
}

/// Adds `v` to `via`, keeping one entry a parameter at its strongest mode (the witness of the
/// strongest: the one that makes it count). Whether it grew.
pub(crate) fn add_via<I: Copy>(via: &mut Vec<Via<I>>, v: Via<I>) -> bool using alloc: Alloc<'_> {
    match via.iter_mut().find(|x| x.param == v.param) {
        Some(x) if x.mode >= v.mode => false,
        Some(x) => {
            *x = v;
            true
        }
        None => {
            via.push(v);
            true
        }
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
    let mut ptrs = Vec::with_capacity(locals);
    for _ in 0..locals {
        ptrs.push(Vec::new());
    }
    let mut w = guard(Walker { body, facts, ptrs }, alloc);

    // Parameters: a pointer parameter's value is its own first hop; one passed by value holds
    // pointers into memory its caller hands in, each hop its type's.
    let mut hops = guard(Vec::new(), alloc);
    for (local, decl) in body.locals.iter().enumerate().skip(1) {
        let LocalKind::Param(j) = decl.kind else { break };
        let shape = w.shape(decl.ty)?;
        hops.push(shape.hop());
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
            w.ptrs[local].push(f);
        }
    }
    let ssa = guard(build_ssa_consts(body), alloc);
    let cfg = guard(compute_reachable(body, facts, &ssa)?, alloc);
    w.settle(&cfg.reachable)?;

    let mut subs = guard(SubBuf {
        rows: Vec::new(),
        latest: Vec::from_elem(0usize, hops.len() + 1),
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
        for row in &body.statements[block.stmts.range()] {
            let at = row.span;
            if let Some((_, value)) = assignment(body, row.kind) {
                value_events(&w, value, at, &mut out)?;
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
                    drop_events(&w, place, None, DropStyle::Ordinary, at, &mut subs, &mut out)?;
                }
                StmtKind::DropWith { place, ctx, is_bump_alloc, needs_drop, .. } => {
                    let style = DropStyle::Contextual {
                        context: body.locals[ctx.index()].ty,
                        is_bump_alloc,
                        needs_drop,
                    };
                    drop_events(&w, place, Some(ctx), style, at, &mut subs, &mut out)?;
                }
                StmtKind::Assert { cond, expected, msg, .. } => {
                    operand_events(&w, cond, at, &mut out)?;
                    let holds = eval_const_bool(body, facts, &ssa, cond, 0)?
                        .is_some_and(|v| v == expected);
                    if !holds {
                        for op in operands(body, msg) {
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
                    for op in operands(body, inputs) {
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

    if let Some(at) = first_cycle(body, &cfg) {
        out.word(EffectSet::DIVERGE, Witness { at, cause: Cause::Op(Op::Loop) });
    }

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
    let callee = w.body.callees[callee.index()];
    let target = match callee {
        Callee::Value(op) => {
            operand_events(w, op, at, out)?;
            need_or(w.facts.callable(operand_ty(w.body, op)))?
        }
        Callee::WitnessMethod { witness, .. } => {
            operand_events(w, witness, at, out)?;
            need_or(w.facts.callee(callee))?
        }
        Callee::FnItem { .. } | Callee::Method { .. } | Callee::Intrinsic { .. } => {
            need_or(w.facts.callee(callee))?
        }
    };
    for op in operands(w.body, args.witness) {
        operand_events(w, op, at, out)?;
    }
    subs.rows.clear();
    for (op, arg) in operands(w.body, args.contextual).zip(0u32..) {
        operand_events(w, op, at, out)?;
        arg_subs_of(w, op, arg, subs)?;
    }
    for (op, arg) in operands(w.body, args.explicit).zip(0u32..) {
        operand_events(w, op, at, out)?;
        let param = args.contextual.len()
            .checked_add(arg)
            .ok_or(Exit::Err(ScanError::TooManySubs))?;
        arg_subs_of(w, op, param, subs)?;
        if !matches!(callee, Callee::Value(_)) {
            if let Some(bound) = need_or(w.facts.bound(callee, arg))? {
                let value = need_or(w.facts.callable(operand_ty(w.body, op)))?;
                out.bound_args.push(BoundArg { at, arg, bound, value });
            }
        }
    }
    record_target(target, at, &subs.rows, out).map_err(Exit::Err)
}

fn drop_events<F: EffectFacts>(
    w: &Walker<'_, '_, F>,
    place: PlaceId,
    context: Option<Local>,
    style: DropStyle,
    at: Span,
    subs: &mut SubBuf,
    out: &mut Scan<F::Inst>,
) -> Step<(), F> using alloc: Alloc<'_> {
    let ty = w.body.places[place.index()].ty;
    if let Some(target) = need_or(w.facts.drop_glue(ty, style))? {
        let mut f = guard(Vec::new(), alloc);
        w.address_of(place, &mut f)?;
        subs.rows.clear();
        subs_from_facts(w, &f, 0, Some(Mode::Excl), subs);
        if let Some(local) = context {
            let hop = w.shape(w.body.locals[local.index()].ty)?.hop();
            subs_from_facts(w, &w.ptrs[local.index()], 1, hop, subs);
        }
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
            let subs_start =
                Cast::<usize, u32>::narrow(out.subs.len()).map_err(|_| ScanError::TooManySubs)?;
            out.subs.extend_from_slice(arg_subs);
            let subs_end =
                Cast::<usize, u32>::narrow(out.subs.len()).map_err(|_| ScanError::TooManySubs)?;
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
    let mut f = guard(Vec::new(), alloc);
    w.operand_facts(op, &mut f)?;
    let hop = w.shape(operand_ty(w.body, op))?.hop();
    subs_from_facts(w, &f, arg, hop, into);
    Ok(())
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
) using alloc: Alloc<'_> {
    let mut locals = guard(Vec::new(), alloc);
    w.reachable_locals(facts, &mut locals);
    for f in facts {
        match *f {
            Fact::Local(_) => {}
            Fact::Region { root, mode, how: How::Exact | How::Whole } => {
                push_sub(into, Sub { arg, root, floor: mode })
            }
            Fact::Region { root, mode, how: How::Opaque } => {
                // A pointer read out of memory: its own hop is its type's (a value that is no
                // pointer holds pointers whose hops the callee's walk takes).
                let floor = match hop {
                    Some(h) => mode.join(h),
                    None => mode,
                };
                push_sub(into, Sub { arg, root, floor });
            }
        }
    }
    for m in locals.iter() {
        for f in w.ptrs[idx(*m)].iter() {
            if let Fact::Region { root, mode, .. } = *f {
                push_sub(into, Sub { arg, root, floor: mode });
            }
        }
    }
}

/// Calls and drops each emit one contiguous group per argument, so only the latest
/// row per root can match. Verified parameters are dense, with slot zero reserved for Global.
#[blaze::linear]
struct SubBuf {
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
fn push_sub(into: &mut SubBuf, s: Sub) using alloc: Alloc<'_> {
    let slot = match s.root {
        Root::Global => 0,
        Root::Param(j) => idx(j) + 1,
    };
    if let Some(row) = into.rows.get_mut(into.latest[slot]) {
        if row.arg == s.arg && row.root == s.root {
            row.floor = row.floor.join(s.floor);
            return;
        }
    }
    into.latest[slot] = into.rows.len();
    into.rows.push(s);
}

fn operand_events<F: EffectFacts>(
    w: &Walker<'_, '_, F>,
    op: Operand,
    at: Span,
    out: &mut Scan<F::Inst>,
) -> Step<(), F> {
    if let Operand::Const(c) = op {
        if let ConstKind::StaticAddr(item) = w.body.consts[c.index()].kind {
            let key = w.body.refs[item.index()].fingerprint();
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
) -> Step<(), F> using alloc: Alloc<'_> {
    match value {
        Value::Use(op) | Value::Repeat { operand: op, .. } | Value::Unary { operand: op, .. } => {
            operand_events(w, op, at, out)?;
        }
        Value::Binary { lhs, rhs, .. } | Value::CheckedBinary { lhs, rhs, .. } => {
            operand_events(w, lhs, at, out)?;
            operand_events(w, rhs, at, out)?;
        }
        Value::Aggregate { operands, .. } | Value::FormatArgs { args: operands, .. } => {
            for op in w.body.operands[operands.range()].iter().copied() {
                operand_events(w, op, at, out)?;
            }
        }
        Value::ThreadLocalAddr(_) => {
            out.word(EffectSet::STATE, Witness { at, cause: Cause::Op(Op::ThreadLocal) })
        }
        Value::Cast { kind, operand, ty } => {
            operand_events(w, operand, at, out)?;
            let src = w.shape(operand_ty(w.body, operand))?;
            let dst = w.shape(ty)?;
            match kind {
                CastKind::FromExposedAddr => {
                    out.word(EffectSet::STATE, Witness { at, cause: Cause::Op(Op::IntToPtr) })
                }
                CastKind::PtrToPtr | CastKind::Transmute
                    if src.is_shared_pointer() && dst.is_mut_pointer() =>
                {
                    // The primitive: memory behind a shared pointer made writable.
                    let mut f = guard(Vec::new(), alloc);
                    w.operand_facts(operand, &mut f)?;
                    // The source is a shared pointer (the guard): its hop is `Shared`.
                    let hop = Mode::Shared;
                    let wit = Witness { at, cause: Cause::Op(Op::SharedToMut) };
                    for fact in f.iter() {
                        match *fact {
                            // Into this body's own local: memory it owns, not `state`.
                            Fact::Local(_) => {}
                            Fact::Region { root, mode, how: How::Exact | How::Whole } => {
                                out.state_in(Region { root, mode }, wit)
                            }
                            Fact::Region { root, mode, how: How::Opaque } => {
                                out.state_in(Region { root, mode: mode.join(hop) }, wit);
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum Edge {
    Normal,
    Unwind,
}

fn for_each_edge(body: AirBodyView<'_>, term: StmtKind, mut visit: impl FnMut(Block, Edge)) {
    let (next, unwind) = match term {
        StmtKind::Goto(next) => (Some(next), Unwind::Continue),
        StmtKind::SwitchInt { cases, otherwise, .. } => {
            for case in &body.cases[cases.range()] {
                visit(case.target, Edge::Normal);
            }
            (Some(otherwise), Unwind::Continue)
        }
        StmtKind::Suspend { resume, drop, .. } => {
            visit(resume, Edge::Normal);
            (Some(drop), Unwind::Continue)
        }
        StmtKind::CallPoly { next, unwind, .. }
        | StmtKind::Intrinsic { next, unwind, .. }
        | StmtKind::InlineAsm { next, unwind, .. } => (next, unwind),
        StmtKind::DropPlace { next, unwind, .. }
        | StmtKind::DropWith { next, unwind, .. }
        | StmtKind::Assert { next, unwind, .. }
        | StmtKind::RefineCheck { next, unwind, .. } => (Some(next), unwind),
        StmtKind::Nop
        | StmtKind::Assign { .. }
        | StmtKind::BorrowPlace { .. }
        | StmtKind::TwoPhaseActivate(_)
        | StmtKind::LoadPlace { .. }
        | StmtKind::StorePlace { .. }
        | StmtKind::MovePlace { .. }
        | StmtKind::StorageLive(_)
        | StmtKind::StorageDead(_)
        | StmtKind::MakeClosure { .. }
        | StmtKind::Return
        | StmtKind::Resume
        | StmtKind::Unreachable
        | StmtKind::Assume(_)
        | StmtKind::SetDiscriminant { .. }
        | StmtKind::Cancelled
        | StmtKind::Terminate
        | StmtKind::FakeRead(_)
        | StmtKind::Deinit(_)
        | StmtKind::Defer(_)
        | StmtKind::TailCall { .. } => return,
    };
    if let Some(next) = next {
        visit(next, Edge::Normal);
    }
    if let Unwind::Cleanup(cleanup) = unwind {
        visit(cleanup, Edge::Unwind);
    }
}

fn terminator(body: AirBodyView<'_>, block: Block) -> StmtKind {
    body.statements[idx(body.blocks[block.index()].stmts.end) - 1].kind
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
/// `if EMULATE_ATOMIC_BOOL`, `if cfg!(feature = ...)`).
fn compute_reachable<F: EffectFacts>(
    body: AirBodyView<'_>,
    facts: &F,
    ssa: &[Option<Option<Value>>],
) -> Step<Reachable, F> using alloc: Alloc<'_> {
    let blocks = body.blocks.len();
    let mut cfg = guard(Reachable {
        reachable: Vec::from_elem(false, blocks),
        selected: Vec::from_elem(None, blocks),
    }, alloc);
    if blocks == 0 {
        return Ok(LinearGuard::dismiss(cfg));
    }
    let mut work = guard(Vec::new(), alloc);
    cfg.reachable[0] = true;
    work.push(Block(0));
    while let Some(block) = work.pop() {
        let term = terminator(body, block);
        let selected = if let StmtKind::SwitchInt { on, cases, otherwise } = term {
            eval_const_scalar(body, facts, ssa, on, 0)?.map(|val| {
                let cases = &body.cases[cases.range()];
                cases.binary_search_by_key(&val, |case| case.value)
                    .map_or(otherwise, |index| cases[index].target)
            })
        } else {
            None
        };
        cfg.selected[block.index()] = selected;
        let mut visit = |to: Block, _| {
            if !cfg.reachable[to.index()] {
                cfg.reachable[to.index()] = true;
                work.push(to);
            }
        };
        if let Some(chosen) = selected {
            visit(chosen, Edge::Normal);
        } else {
            for_each_edge(body, term, &mut visit);
        }
        for row in &body.statements[body.blocks[block.index()].stmts.range()] {
            if let StmtKind::Defer(target) = row.kind {
                visit(target, Edge::Normal);
            }
        }
    }
    Ok(LinearGuard::dismiss(cfg))
}

/// The span of a block on a cycle of the control-flow graph (normal edges, ordinary blocks),
/// if there is one: the first statement of the block a back edge returns to.
fn first_cycle(body: AirBodyView<'_>, cfg: &Reachable) -> Option<Span> using alloc: Alloc<'_> {
    // Iterative depth-first search: 0 unseen, 1 on the path, 2 done.
    let blocks = body.blocks.len();
    let mut color = guard(Vec::from_elem(0u8, blocks), alloc);
    let mut succs = LinearGuard::new(Vec::<Vec<usize>>::with_capacity(blocks), |v| {
        v.drop_with_alloc_elems(alloc);
    });
    for (b, row) in body.blocks.iter().enumerate() {
        let mut next = Vec::new();
        if cfg.reachable[b] && row.kind == BlockKind::Normal {
            let mut visit = |to: Block, edge| {
                if edge == Edge::Normal && body.blocks[to.index()].kind == BlockKind::Normal {
                    next.push(to.index());
                }
            };
            if let Some(chosen) = cfg.selected[b] {
                visit(chosen, Edge::Normal);
            } else {
                let term = body.statements[idx(row.stmts.end) - 1].kind;
                for_each_edge(body, term, visit);
            }
        }
        succs.push(next);
    }
    let mut stack = guard(Vec::<(usize, usize)>::new(), alloc);
    for start in 0..blocks {
        if !cfg.reachable[start] || color[start] != 0 {
            continue;
        }
        color[start] = 1;
        stack.push((start, 0));
        while let Some(&(b, i)) = stack.last() {
            let next = succs[b].get(i).copied();
            match next {
                Some(to) => {
                    if let Some(top) = stack.last_mut() {
                        top.1 += 1;
                    }
                    match color[to] {
                        0 => {
                            color[to] = 1;
                            stack.push((to, 0));
                        }
                        1 => {
                            let first = body.blocks[to].stmts.start;
                            return Some(body.statements[idx(first)].span);
                        }
                        2.. => {}
                    }
                }
                None => {
                    color[b] = 2;
                    stack.pop();
                }
            }
        }
    }
    None
}

/// Maximum recursion depth when folding single-assignment constant assert conditions (rule 18).
const MAX_CONST_ASSERT_DEPTH: usize = 8;

/// Single-assignment value map for constant-assert folding: `Some(Some(val))` means the local is
/// assigned whole exactly once, is not a parameter, and never has its address taken; `Some(None)`
/// means it was assigned more than once or had its address taken (never folded).
fn build_ssa_consts(
    body: AirBodyView<'_>,
) -> Vec<Option<Option<Value>>> using alloc: Alloc<'_> {
    let locals = body.locals.len();
    let mut defs = Vec::from_elem(None, locals);
    // Parameters are caller-provided, never constant.
    for (local, slot) in body.locals.iter().zip(defs.iter_mut()) {
        if matches!(local.kind, LocalKind::Param(_)) {
            *slot = Some(None);
        }
    }
    let invalidate = |defs: &mut Vec<Option<Option<Value>>>, p: PlaceId| {
        defs[body.places[p.index()].local.index()] = Some(None);
    };
    for row in body.statements {
        if let Some((dest, value)) = assignment(body, row.kind) {
            let place = body.places[dest.index()];
            let slot = &mut defs[place.local.index()];
            *slot = if place.parent.is_none() && slot.is_none() {
                Some(Some(value))
            } else {
                Some(None)
            };
            if let Value::RawAddress { place, .. } = value {
                invalidate(&mut defs, place);
            }
            continue;
        }
        match row.kind {
            StmtKind::BorrowPlace { dest, place, .. } => {
                invalidate(&mut defs, dest);
                invalidate(&mut defs, place);
            }
            StmtKind::CallPoly { dest: Some(p), .. }
            | StmtKind::Intrinsic { dest: Some(p), .. }
            | StmtKind::Suspend { kind: SuspendKind::Do { dest: p, .. }, .. }
            | StmtKind::Deinit(p)
            | StmtKind::SetDiscriminant { place: p, .. } => invalidate(&mut defs, p),
            StmtKind::InlineAsm { outputs, .. } => {
                for &place in body.asm_outputs[outputs.range()].iter().flatten() {
                    invalidate(&mut defs, place);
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
    defs
}

fn operand_ty(body: AirBodyView<'_>, op: Operand) -> AirTy {
    match op {
        Operand::Const(c) => body.consts[c.index()].ty,
        Operand::Copy(p) | Operand::Move(p) => body.places[p.index()].ty,
    }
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
        Operand::Const(c) => match body.consts[c.index()].kind {
            ConstKind::Scalar { bits } => Ok(Some(bits)),
            ConstKind::Item { item, .. } => need_or(facts.const_item_scalar(item)),
            ConstKind::Param(ix) => Ok(facts.const_param_scalar(ix)),
            ConstKind::Bytes(_) | ConstKind::Promoted(_) | ConstKind::FnItem { .. }
            | ConstKind::StaticAddr(_) | ConstKind::Anon(_) | ConstKind::CStr(_) => Ok(None),
        },
        Operand::Copy(p) | Operand::Move(p) => {
            let row = body.places[p.index()];
            if let (Some(parent), Some(Proj::Field(1))) = (row.parent, row.projection) {
                let prow = body.places[parent.index()];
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
                    let ty = operand_ty(body, operand);
                    let out = if let Some((_, bits)) = facts.int_width(ty) {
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
                    if let Some((true, src_bits)) = facts.int_width(operand_ty(body, operand)) {
                        v = sign_extend(v, src_bits).cast_unsigned();
                    }
                    let Some((_, dst_bits)) = facts.int_width(ty) else {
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
                            let ty = operand_ty(body, lhs);
                            let can_compare_bits = facts.int_width(ty).is_some()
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
                            let (signed, bits) = facts.int_width(operand_ty(body, lhs))?;
                            Some(u128::from(cmp_ints(a, b, signed, bits).is_lt()))
                        }),
                        BinOp::Le => l.zip(r).and_then(|(a, b)| {
                            let (signed, bits) = facts.int_width(operand_ty(body, lhs))?;
                            Some(u128::from(cmp_ints(a, b, signed, bits).is_le()))
                        }),
                        BinOp::Gt => l.zip(r).and_then(|(a, b)| {
                            let (signed, bits) = facts.int_width(operand_ty(body, lhs))?;
                            Some(u128::from(cmp_ints(a, b, signed, bits).is_gt()))
                        }),
                        BinOp::Ge => l.zip(r).and_then(|(a, b)| {
                            let (signed, bits) = facts.int_width(operand_ty(body, lhs))?;
                            Some(u128::from(cmp_ints(a, b, signed, bits).is_ge()))
                        }),
                        BinOp::Add | BinOp::Sub | BinOp::Mul => l.zip(r).and_then(|(a, b)| {
                            let (_, bits) = facts.int_width(operand_ty(body, lhs))?;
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
                            let (signed, bits) = facts.int_width(operand_ty(body, lhs))?;
                            let mask = if bits >= 128 { u128::MAX } else { (1u128 << bits) - 1 };
                            if signed {
                                let sa = sign_extend(a, bits);
                                let sb = sign_extend(b, bits);
                                let out = if matches!(bop, BinOp::Div) {
                                    sa.checked_div(sb)?
                                } else {
                                    sa.checked_rem(sb)?
                                };
                                Some(out.cast_unsigned() & mask)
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
        bits_val.cast_signed()
    } else {
        let shift = 128 - width;
        (bits_val << shift).cast_signed() >> shift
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
    let Some((signed, bits)) = facts.int_width(operand_ty(body, lhs)) else {
        return Ok(None);
    };
    match bop {
        BinOp::Shl | BinOp::Shr => {
            // Shift overflow depends ONLY on the shift amount `rhs`, not on `lhs`.
            let Some(r) = eval_const_scalar(body, facts, ssa, rhs, depth)? else {
                return Ok(None);
            };
            if facts.int_width(operand_ty(body, rhs))
                .is_some_and(|(signed, width)| signed && sign_extend(r, width) < 0)
            {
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
                Ok(Some(res.is_none_or(|v| v < min || v > max)))
            } else {
                let mask = if bits >= 128 { u128::MAX } else { (1u128 << bits) - 1 };
                let a = l & mask;
                let b = r & mask;
                let overflow = if matches!(bop, BinOp::Add) {
                    a.checked_add(b).is_none_or(|v| v > mask)
                } else if matches!(bop, BinOp::Sub) {
                    a < b
                } else {
                    a.checked_mul(b).is_none_or(|v| v > mask)
                };
                Ok(Some(overflow))
            }
        }
        BinOp::Div | BinOp::Rem | BinOp::BitXor | BinOp::BitAnd | BinOp::BitOr | BinOp::Eq
        | BinOp::Lt | BinOp::Le | BinOp::Ne | BinOp::Ge | BinOp::Gt | BinOp::Cmp | BinOp::Offset => Ok(None),
    }
}
