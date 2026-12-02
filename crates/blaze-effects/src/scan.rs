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

use blaze_body::body::{ItemKey, PTy};
use blaze_body::{
    BinOp, Block, BlockKind, Callee, CastKind, ConstKind, Edge, Local, Operand, Place, Proj, Span, StmtKind,
    UnOp, Value, Verified,
};
use blaze_int::Cast;
use blaze_own::{AVec, Alloc, Vec};
use blaze_ty::effect_ty::{EFFECT_BITS, EffectSet};

use crate::facts::{Answer, EffectFacts, Mode, RowFrom, Shape, StaticKind, Target, Unseen};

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
    MutableStatic(ItemKey),
    /// The address of a `static` that is not `Freeze`.
    InteriorStatic(ItemKey),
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
pub struct Scan<'a, I> {
    /// The words the body has by its own sites (and by rows and unseen calls), with the first
    /// site of each.
    pub row: EffectSet,
    pub witness: [Option<Witness<I>>; EFFECT_BITS],
    /// `state` by its own sites through each parameter, the strongest mode once a parameter.
    pub via: AVec<'a, Via<I>>,
    /// Each parameter's first hop: `Some` for a pointer parameter (its type's hop), `None` for
    /// one passed by value.
    pub hops: AVec<'a, Option<Mode>>,
    pub calls: AVec<'a, Call<I>>,
    pub subs: AVec<'a, Sub>,
    pub bound_args: AVec<'a, BoundArg<I>>,
    /// Effect words exempted by a `trusted = "<reason>"` mark on this body's item; masked out of
    /// its settled summary in [`crate::solve::Solver`].
    pub trusted: EffectSet,
}

impl<I: Copy> Scan<'_, I> {
    /// The substitutions of `call`.
    pub fn subs_of(&self, call: &Call<I>) -> &[Sub] {
        &self.subs[Cast::<u32, usize>::widen(call.subs_start)..Cast::<u32, usize>::widen(call.subs_end)]
    }
}

/// Why a body could not be scanned.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ScanError<E> {
    /// The driver's facts failed.
    Fact(E),
    /// A place dereferences a value whose type the facts say is no pointer.
    DerefOfNonPointer { place: Place, ty: PTy },
    /// A place indexes a value whose type the facts say is no array or slice.
    IndexOfNonArray { place: Place, ty: PTy },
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
    Region { root: Root, mode: Mode, how: How },
}

/// Memory a place designates.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Tgt {
    Local(u32),
    Region(Region),
}

/// A walked place: the local whose own bytes it is in (no deref on the way), or the memory the
/// last deref reached; and its type.
enum Walked<'a> {
    Own { local: u32, projected: bool, ty: PTy },
    Mem { targets: AVec<'a, Tgt>, ty: PTy },
}

impl Walked<'_> {
    fn ty(&self) -> PTy {
        match self {
            Walked::Own { ty, .. } | Walked::Mem { ty, .. } => *ty,
        }
    }
}

type Got<T, F> = Result<Answer<T, <F as EffectFacts>::Need>, ScanError<<F as EffectFacts>::Error>>;

/// The value of an `Answer` result, or the need or the error returned from the function.
macro_rules! have {
    ($e:expr) => {
        match $e {
            Ok(Answer::Have(v)) => v,
            Ok(Answer::Need(n)) => return Ok(Answer::Need(n)),
            Err(e) => return Err(e),
        }
    };
}

/// A facts call as a [`Got`].
macro_rules! ask {
    ($e:expr) => {
        have!($e.map_err(ScanError::Fact))
    };
}

fn push_once<T: PartialEq>(into: &mut AVec<'_, T>, item: T) -> bool {
    if into.iter().any(|x| *x == item) {
        return false;
    }
    into.push(item);
    true
}

fn idx(n: u32) -> usize {
    Cast::<u32, usize>::widen(n)
}

struct Walker<'b, 'f, 'a, F: EffectFacts> {
    body: Verified<'b>,
    facts: &'f F,
    alloc: Alloc<'a>,
    /// Each local's pointer facts.
    ptrs: AVec<'a, AVec<'a, Fact>>,
}

impl<'b, 'f, 'a, F: EffectFacts> Walker<'b, 'f, 'a, F> {
    fn shape(&self, ty: PTy) -> Got<Shape, F> {
        Ok(Answer::Have(ask!(self.facts.shape(ty))))
    }

    /// The projections of `place` from its local up, in order.
    fn chain(&self, place: Place) -> (u32, AVec<'a, Proj>) {
        let mut projs = Vec::new_in(self.alloc);
        let mut at = place;
        loop {
            let row = self.body.place(at);
            match (row.parent, row.proj) {
                (Some(parent), Some(proj)) => {
                    projs.push(proj);
                    at = parent;
                }
                _ => break,
            }
        }
        projs.reverse();
        (self.body.place(at).local.0, projs)
    }

    /// The memory behind a pointer stored in local `l`'s bytes, dereferenced with hop `hop`.
    fn from_local_bytes(&self, l: u32, hop: Mode, into: &mut AVec<'a, Tgt>) {
        for f in self.ptrs[idx(l)].iter() {
            let t = match *f {
                Fact::Local(m) => Tgt::Local(m),
                Fact::Region { root, mode, how: How::Exact | How::Whole } => Tgt::Region(Region { root, mode }),
                Fact::Region { root, mode, how: How::Opaque } => Tgt::Region(Region { root, mode: mode.join(hop) }),
            };
            push_once(into, t);
        }
    }

    fn walk(&self, place: Place) -> Got<Walked<'a>, F> {
        let (local, projs) = self.chain(place);
        let mut cur = Walked::Own { local, projected: false, ty: self.body.local(Local(local)).ty };
        for proj in projs.iter() {
            cur = match (*proj, cur) {
                (Proj::Field { ty, .. }, Walked::Own { local, .. }) => Walked::Own { local, projected: true, ty },
                (Proj::Field { ty, .. }, Walked::Mem { targets, .. }) => Walked::Mem { targets, ty },
                (Proj::Downcast(_) | Proj::Subslice { .. }, Walked::Own { local, ty, .. }) => {
                    Walked::Own { local, projected: true, ty }
                }
                (Proj::Downcast(_) | Proj::Subslice { .. }, mem @ Walked::Mem { .. }) => mem,
                (Proj::Index(_) | Proj::ConstIndex { .. }, walked) => {
                    let ty = walked.ty();
                    let elem = match have!(self.shape(ty)) {
                        Shape::Elem(e) => e,
                        _ => return Err(ScanError::IndexOfNonArray { place, ty }),
                    };
                    match walked {
                        Walked::Own { local, .. } => Walked::Own { local, projected: true, ty: elem },
                        Walked::Mem { targets, .. } => Walked::Mem { targets, ty: elem },
                    }
                }
                (Proj::Deref | Proj::DerefBox, walked) => {
                    let ty = walked.ty();
                    let shape = have!(self.shape(ty));
                    let (Some(hop), Some(pointee)) = (shape.hop(), shape.pointee()) else {
                        return Err(ScanError::DerefOfNonPointer { place, ty });
                    };
                    let hop = if matches!(*proj, Proj::DerefBox) { Mode::Excl } else { hop };
                    let mut targets = Vec::new_in(self.alloc);
                    match walked {
                        Walked::Own { local, .. } => self.from_local_bytes(local, hop, &mut targets),
                        Walked::Mem { targets: before, .. } => {
                            for t in before.iter() {
                                match *t {
                                    Tgt::Local(m) => self.from_local_bytes(m, hop, &mut targets),
                                    Tgt::Region(r) => {
                                        push_once(&mut targets, Tgt::Region(Region { root: r.root, mode: r.mode.join(hop) }));
                                    }
                                }
                            }
                        }
                    }
                    Walked::Mem { targets, ty: pointee }
                }
            };
        }
        Ok(Answer::Have(cur))
    }

    /// The pointer facts of the value stored at `place`.
    fn value_ptrs(&self, place: Place, into: &mut AVec<'a, Fact>) -> Got<(), F> {
        match have!(self.walk(place)) {
            Walked::Own { local, .. } => {
                for f in self.ptrs[idx(local)].iter() {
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
                            push_once(into, Fact::Region { root: r.root, mode: r.mode, how: How::Opaque });
                        }
                    }
                }
            }
        }
        Ok(Answer::Have(()))
    }

    /// The facts of a pointer to `place` (a borrow, a raw address).
    fn address_of(&self, place: Place, into: &mut AVec<'a, Fact>) -> Got<(), F> {
        match have!(self.walk(place)) {
            Walked::Own { local, .. } => {
                push_once(into, Fact::Local(local));
            }
            Walked::Mem { targets, .. } => {
                for t in targets.iter() {
                    let f = match *t {
                        Tgt::Local(m) => Fact::Local(m),
                        Tgt::Region(r) => Fact::Region { root: r.root, mode: r.mode, how: How::Exact },
                    };
                    push_once(into, f);
                }
            }
        }
        Ok(Answer::Have(()))
    }

    fn operand_ty(&self, op: Operand) -> Got<PTy, F> {
        match op {
            Operand::Copy(p) | Operand::Move(p) => Ok(Answer::Have(have!(self.walk(p)).ty())),
            Operand::Const(c) => Ok(Answer::Have(self.body.konst(c).ty)),
        }
    }

    fn operand_facts(&self, op: Operand, into: &mut AVec<'a, Fact>) -> Got<(), F> {
        match op {
            Operand::Copy(p) | Operand::Move(p) => self.value_ptrs(p, into),
            Operand::Const(c) => {
                if let ConstKind::StaticAddr(_) = self.body.konst(c).kind {
                    push_once(into, Fact::Region { root: Root::Global, mode: Mode::Excl, how: How::Exact });
                }
                Ok(Answer::Have(()))
            }
        }
    }

    /// Whether a transmute or cast from `src` to `dst` makes a pointer the walk cannot follow.
    fn makes_pointer_from_nothing(&self, src: Shape, dst: Shape) -> Got<bool, F> {
        let holds_pointers = |s: Shape| -> Got<bool, F> {
            Ok(Answer::Have(match s {
                Shape::Scalar => false,
                Shape::Elem(e) => !matches!(have!(self.shape(e)), Shape::Scalar),
                Shape::Ref { .. } | Shape::Ptr { .. } | Shape::Boxed { .. } | Shape::Other => true,
            }))
        };
        if dst.hop().is_some() {
            // A pointer from a value that is no pointer: an address made of an integer.
            return Ok(Answer::Have(src.hop().is_none()));
        }
        // Two non-pointer types that may each hold pointers: what is inside is not followed.
        Ok(Answer::Have(have!(holds_pointers(src)) && have!(holds_pointers(dst))))
    }

    fn value_facts(&self, value: Value, into: &mut AVec<'a, Fact>) -> Got<(), F> {
        match value {
            Value::Use(op) | Value::Repeat { operand: op, .. } => have!(self.operand_facts(op, into)),
            Value::Borrow { place, .. } | Value::RawAddr { place, .. } => have!(self.address_of(place, into)),
            Value::Cast { kind, operand, ty } => {
                have!(self.operand_facts(operand, into));
                let made_up = match kind {
                    CastKind::FromExposedAddr => true,
                    CastKind::Transmute => {
                        let src = have!(self.shape(have!(self.operand_ty(operand))));
                        let dst = have!(self.shape(ty));
                        have!(self.makes_pointer_from_nothing(src, dst))
                    }
                    _ => false,
                };
                if made_up {
                    push_once(into, Fact::Region { root: Root::Global, mode: Mode::Shared, how: How::Exact });
                }
            }
            Value::Aggregate { operands, .. } | Value::FormatArgs { args: operands, .. } => {
                for op in self.body.ops(operands) {
                    have!(self.operand_facts(op, into));
                }
            }
            Value::Binary { op: BinOp::Offset, lhs, .. } => have!(self.operand_facts(lhs, into)),
            Value::ThreadLocalAddr(_) => {
                push_once(into, Fact::Region { root: Root::Global, mode: Mode::Shared, how: How::Exact });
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
        Ok(Answer::Have(()))
    }

    /// Adds `facts` to what `dest` holds: its local's facts, or a local the store lands in. A
    /// store into memory of a root is not kept: a load from there is `Opaque`, bounded by the
    /// slot's type.
    fn store(&mut self, dest: Place, facts: &[Fact]) -> Got<bool, F> {
        let mut grew = false;
        match have!(self.walk(dest)) {
            Walked::Own { local, .. } => {
                for f in facts {
                    grew |= push_once(&mut self.ptrs[idx(local)], *f);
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
        Ok(Answer::Have(grew))
    }

    /// The locals reachable from `facts` through what the locals hold.
    fn reachable_locals(&self, facts: &[Fact], into: &mut AVec<'a, u32>) {
        let mut work: AVec<'a, u32> = Vec::new_in(self.alloc);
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
    fn call_flows(&mut self, args: blaze_body::Ops, dest: Option<Place>) -> Got<bool, F> {
        let mut all = Vec::new_in(self.alloc);
        for op in self.body.ops(args) {
            have!(self.operand_facts(op, &mut all));
        }
        let mut seen = Vec::new_in(self.alloc);
        self.reachable_locals(&all, &mut seen);
        let mut flowed = Vec::new_in(self.alloc);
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
            grew |= have!(self.store(d, &flowed));
        }
        Ok(Answer::Have(grew))
    }

    /// Joins every row's facts until nothing grows.
    fn settle(&mut self) -> Got<(), F> {
        loop {
            let mut grew = false;
            for s in 0..self.body.stmts() {
                let row = self.body.stmt(blaze_body::Stmt(s));
                match row.kind {
                    StmtKind::Assign { dest, value } => {
                        let mut f = Vec::new_in(self.alloc);
                        have!(self.value_facts(value, &mut f));
                        grew |= have!(self.store(dest, &f));
                    }
                    StmtKind::Call { args, dest, .. } => grew |= have!(self.call_flows(args, dest)),
                    StmtKind::TailCall { args, .. } => grew |= have!(self.call_flows(args, None)),
                    StmtKind::InlineAsm { asm, .. } => {
                        // What the assembly writes is unseen: any output holds global pointers.
                        let row = self.body.asm(asm);
                        for i in row.ops.start..row.ops.end {
                            if let Some(out) = self.body.asm_op(i).out_place {
                                let g = [Fact::Region { root: Root::Global, mode: Mode::Shared, how: How::Exact }];
                                grew |= have!(self.store(out, &g));
                            }
                        }
                    }
                    _ => {}
                }
            }
            if !grew {
                return Ok(Answer::Have(()));
            }
        }
    }
}

fn opaque(f: Fact) -> Fact {
    match f {
        Fact::Local(m) => Fact::Local(m),
        Fact::Region { root, mode, .. } => Fact::Region { root, mode, how: How::Opaque },
    }
}

/// What the events pass writes.
struct Out<'a, I> {
    row: EffectSet,
    witness: [Option<Witness<I>>; EFFECT_BITS],
    via: AVec<'a, Via<I>>,
}

impl<I: Copy> Out<'_, I> {
    fn word(&mut self, word: EffectSet, w: Witness<I>) {
        for (i, (_, one)) in EffectSet::WORDS.iter().enumerate() {
            if word.contains(*one) && !self.row.contains(*one) {
                self.row = self.row.union(*one);
                self.witness[i] = Some(w);
            }
        }
    }

    fn state_in(&mut self, region: Region, w: Witness<I>) {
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
pub(crate) fn add_via<I: Copy>(via: &mut AVec<'_, Via<I>>, v: Via<I>) -> bool {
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

/// Scans one verified body with `facts`, in `alloc`.
pub fn scan<'a, F: EffectFacts>(body: Verified<'_>, facts: &F, alloc: Alloc<'a>) -> Got<Scan<'a, F::Inst>, F> {
    let locals = body.locals();
    let mut ptrs = Vec::new_in(alloc);
    for _ in 0..locals {
        ptrs.push(Vec::new_in(alloc));
    }
    let mut w = Walker { body, facts, alloc, ptrs };

    // Parameters: a pointer parameter's value is its own first hop; one passed by value holds
    // pointers into memory its caller hands in, each hop its type's.
    let mut hops = Vec::new_in(alloc);
    for j in 0..body.args() {
        let ty = body.local(Local(j + 1)).ty;
        let shape = have!(w.shape(ty));
        hops.push(shape.hop());
        let fact = match shape {
            Shape::Scalar => None,
            Shape::Ref { .. } | Shape::Ptr { .. } | Shape::Boxed { .. } => {
                Some(Fact::Region { root: Root::Param(j), mode: Mode::Excl, how: How::Whole })
            }
            Shape::Elem(_) | Shape::Other => Some(Fact::Region { root: Root::Param(j), mode: Mode::Excl, how: How::Opaque }),
        };
        if let Some(f) = fact {
            w.ptrs[idx(j + 1)].push(f);
        }
    }
    have!(w.settle());

    let mut out = Out { row: EffectSet::PURE, witness: [None; EFFECT_BITS], via: Vec::new_in(alloc) };
    let mut calls = Vec::new_in(alloc);
    let mut subs = Vec::new_in(alloc);
    let mut bound_args = Vec::new_in(alloc);
    let ssa = build_ssa_consts(body, alloc);
    let reachable = have!(compute_reachable(body, facts, &ssa, alloc));

    for b in 0..body.blocks() {
        if !reachable[idx(b)] {
            continue;
        }
        let range = body.block(Block(b)).stmts;
        for s in range.start..range.end {
            let row = body.stmt(blaze_body::Stmt(s));
            let at = row.span;
            match row.kind {
                StmtKind::Assign { value, .. } => have!(value_events(&w, value, at, &mut out)),
                StmtKind::Call { callee, args, .. } | StmtKind::TailCall { callee, args } => {
                    let callee = body.callee(callee);
                    for op in body.ops(args) {
                        have!(operand_events(&w, op, at, &mut out));
                    }
                    let target = match callee {
                        Callee::Value(op) => {
                            have!(operand_events(&w, op, at, &mut out));
                            ask!(facts.callable(have!(w.operand_ty(op))))
                        }
                        _ => ask!(facts.callee(callee)),
                    };
                    let mut arg_subs: AVec<'a, Sub> = Vec::new_in(alloc);
                    for (op, arg) in body.ops(args).zip(0u32..) {
                        have!(arg_subs_of(&w, op, arg, &mut arg_subs));
                        if !matches!(callee, Callee::Value(_)) {
                            if let Some(bound) = ask!(facts.bound(callee, arg)) {
                                let value = ask!(facts.callable(have!(w.operand_ty(op))));
                                bound_args.push(BoundArg { at, arg, bound, value });
                            }
                        }
                    }
                    record_target(target, at, arg_subs, &mut out, &mut calls, &mut subs)?;
                }
                StmtKind::Drop { place, .. } => {
                    let ty = have!(w.walk(place)).ty();
                    if let Some(target) = ask!(facts.drop_glue(ty)) {
                        // The glue takes `&mut place`: its reach is the place's memory, exclusively.
                        let mut f = Vec::new_in(alloc);
                        have!(w.address_of(place, &mut f));
                        let mut arg_subs = Vec::new_in(alloc);
                        subs_from_facts(&w, &f, 0, Some(Mode::Excl), &mut arg_subs);
                        record_target(target, at, arg_subs, &mut out, &mut calls, &mut subs)?;
                    }
                }
                StmtKind::Assert { cond, expected, .. } => {
                    let holds = have!(eval_const_bool(body, facts, &ssa, cond, 0)).is_some_and(|v| v == expected);
                    if !holds {
                        out.word(EffectSet::PANIC, Witness { at, cause: Cause::Op(Op::Assert) });
                    }
                }
                StmtKind::Switch { on, .. } => have!(operand_events(&w, on, at, &mut out)),
                StmtKind::Do { operand, .. } => have!(operand_events(&w, operand, at, &mut out)),
                StmtKind::Terminate => out.word(EffectSet::PANIC, Witness { at, cause: Cause::Op(Op::Abort) }),
                StmtKind::InlineAsm { .. } => {
                    let w = Witness { at, cause: Cause::Unseen(Unseen::Asm) };
                    out.word(EffectSet::HOST_ALL, w);
                }
                StmtKind::Suspend { .. } => {
                    out.word(EffectSet::SUSPEND, Witness { at, cause: Cause::Op(Op::Suspend) });
                }
                StmtKind::StorageLive(_)
                | StmtKind::StorageDead(_)
                | StmtKind::Activate(_)
                | StmtKind::FakeRead(_)
                | StmtKind::SetDiscriminant { .. }
                | StmtKind::Deinit(_)
                | StmtKind::Defer(_)
                | StmtKind::Assume(_)
                | StmtKind::Goto(_)
                | StmtKind::Cancelled
                | StmtKind::Return
                | StmtKind::Unreachable
                | StmtKind::Resume => {}
            }
        }
    }

    if let Some(at) = first_cycle(body, &reachable, alloc) {
        out.word(EffectSet::DIVERGE, Witness { at, cause: Cause::Op(Op::Loop) });
    }

    Ok(Answer::Have(Scan {
        row: out.row,
        witness: out.witness,
        via: out.via,
        hops,
        calls,
        subs,
        bound_args,
        trusted: EffectSet::PURE,
    }))
}

/// Writes a call's target: a summary to substitute, or a row, or every word.
fn record_target<'a, I: Copy, E>(
    target: Target<I>,
    at: Span,
    arg_subs: AVec<'a, Sub>,
    out: &mut Out<'a, I>,
    calls: &mut AVec<'a, Call<I>>,
    subs: &mut AVec<'a, Sub>,
) -> Result<(), ScanError<E>> {
    match target {
        Target::Body(i) | Target::Allocator(i) => {
            let subs_start = Cast::<usize, u32>::narrow(subs.len()).map_err(|_| ScanError::TooManySubs)?;
            for s in arg_subs.iter() {
                subs.push(*s);
            }
            let subs_end = Cast::<usize, u32>::narrow(subs.len()).map_err(|_| ScanError::TooManySubs)?;
            let allocator = matches!(target, Target::Allocator(_));
            calls.push(Call { at, target: i, allocator, subs_start, subs_end });
        }
        Target::Row { row, from } => out.word(row, Witness { at, cause: Cause::Row(from) }),
        Target::Unseen(why) => out.word(EffectSet::HOST_ALL, Witness { at, cause: Cause::Unseen(why) }),
    }
    Ok(())
}

/// The substitutions of one argument: the memory its value reaches.
fn arg_subs_of<F: EffectFacts>(w: &Walker<'_, '_, '_, F>, op: Operand, arg: u32, into: &mut AVec<'_, Sub>) -> Got<(), F> {
    let mut f = Vec::new_in(w.alloc);
    have!(w.operand_facts(op, &mut f));
    let hop = have!(w.shape(have!(w.operand_ty(op)))).hop();
    subs_from_facts(w, &f, arg, hop, into);
    Ok(Answer::Have(()))
}

/// Substitutions from a value's pointer facts, `hop` the value's own pointer hop (`None` for a
/// value that is no pointer): a pointer read out of memory lands where its hop says; one into
/// a local reaches what that local holds.
fn subs_from_facts<F: EffectFacts>(w: &Walker<'_, '_, '_, F>, facts: &[Fact], arg: u32, hop: Option<Mode>, into: &mut AVec<'_, Sub>) {
    let mut locals = Vec::new_in(w.alloc);
    w.reachable_locals(facts, &mut locals);
    for f in facts {
        match *f {
            Fact::Local(_) => {}
            Fact::Region { root, mode, how: How::Exact | How::Whole } => push_sub(into, Sub { arg, root, floor: mode }),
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

/// Adds `s`, one row an (argument, root) at the weakest hold (`Shared` wins).
fn push_sub(into: &mut AVec<'_, Sub>, s: Sub) {
    match into.iter_mut().find(|x| x.arg == s.arg && x.root == s.root) {
        Some(x) => x.floor = x.floor.join(s.floor),
        None => into.push(s),
    }
}

fn operand_events<F: EffectFacts>(w: &Walker<'_, '_, '_, F>, op: Operand, at: Span, out: &mut Out<'_, F::Inst>) -> Got<(), F> {
    if let Operand::Const(c) = op {
        if let ConstKind::StaticAddr(key) = w.body.konst(c).kind {
            let cause = match ask!(w.facts.static_kind(key)) {
                StaticKind::Frozen => None,
                StaticKind::Interior => Some(Op::InteriorStatic(key)),
                StaticKind::Mutable => Some(Op::MutableStatic(key)),
            };
            if let Some(op) = cause {
                out.word(EffectSet::STATE, Witness { at, cause: Cause::Op(op) });
            }
        }
    }
    Ok(Answer::Have(()))
}

fn value_events<F: EffectFacts>(w: &Walker<'_, '_, '_, F>, value: Value, at: Span, out: &mut Out<'_, F::Inst>) -> Got<(), F> {
    match value {
        Value::Use(op) | Value::Repeat { operand: op, .. } | Value::Unary { operand: op, .. } => {
            have!(operand_events(w, op, at, out));
        }
        Value::Binary { lhs, rhs, .. } | Value::CheckedBinary { lhs, rhs, .. } => {
            have!(operand_events(w, lhs, at, out));
            have!(operand_events(w, rhs, at, out));
        }
        Value::Aggregate { operands, .. } | Value::FormatArgs { args: operands, .. } => {
            for op in w.body.ops(operands) {
                have!(operand_events(w, op, at, out));
            }
        }
        Value::ThreadLocalAddr(_) => out.word(EffectSet::STATE, Witness { at, cause: Cause::Op(Op::ThreadLocal) }),
        Value::Cast { kind, operand, ty } => {
            have!(operand_events(w, operand, at, out));
            let src = have!(w.shape(have!(w.operand_ty(operand))));
            let dst = have!(w.shape(ty));
            match kind {
                CastKind::FromExposedAddr => out.word(EffectSet::STATE, Witness { at, cause: Cause::Op(Op::IntToPtr) }),
                CastKind::PtrToPtr | CastKind::Transmute if src.is_shared_pointer() && dst.is_mut_pointer() => {
                    // The primitive: memory behind a shared pointer made writable.
                    let mut f = Vec::new_in(w.alloc);
                    have!(w.operand_facts(operand, &mut f));
                    // The source is a shared pointer (the guard): its hop is `Shared`.
                    let hop = Mode::Shared;
                    let wit = Witness { at, cause: Cause::Op(Op::SharedToMut) };
                    for fact in f.iter() {
                        match *fact {
                            // Into this body's own local: memory it owns, not `state`.
                            Fact::Local(_) => {}
                            Fact::Region { root, mode, how: How::Exact | How::Whole } => out.state_in(Region { root, mode }, wit),
                            Fact::Region { root, mode, how: How::Opaque } => {
                                out.state_in(Region { root, mode: mode.join(hop) }, wit);
                            }
                        }
                    }
                }
                CastKind::Transmute => {
                    if have!(w.makes_pointer_from_nothing(src, dst)) {
                        let op = if dst.hop().is_some() { Op::IntToPtr } else { Op::Transmute };
                        out.word(EffectSet::STATE, Witness { at, cause: Cause::Op(op) });
                    }
                }
                _ => {}
            }
        }
        Value::Borrow { .. }
        | Value::RawAddr { .. }
        | Value::Len(_)
        | Value::Discriminant(_)
        | Value::SizeOf(_)
        | Value::AlignOf(_)
        | Value::OffsetOf { .. } => {}
    }
    Ok(Answer::Have(()))
}

/// Computes blocks reachable from `Block(0)`, pruning statically dead arms of `StmtKind::Switch`
/// whose discriminant folds to a compile-time constant (`debug_assert!(CONST_TRUE)`,
/// `if EMULATE_ATOMIC_BOOL`, `if cfg!(feature = ...)`).
fn compute_reachable<'a, F: EffectFacts>(
    body: Verified<'_>,
    facts: &F,
    ssa: &[Option<Option<Value>>],
    alloc: Alloc<'a>,
) -> Got<AVec<'a, bool>, F> {
    let blocks = idx(body.blocks());
    let mut reachable: AVec<'a, bool> = Vec::with_capacity_in(blocks, alloc);
    reachable.resize(blocks, false);
    if blocks == 0 {
        return Ok(Answer::Have(reachable));
    }
    let mut work: AVec<'a, u32> = Vec::new_in(alloc);
    reachable[0] = true;
    work.push(0);
    while let Some(b) = work.pop() {
        let term = body.stmt(body.terminator(Block(b))).kind;
        if let StmtKind::Switch { on, cases, otherwise } = term
            && let Some(val) = have!(eval_const_scalar(body, facts, ssa, on, 0))
        {
            let mut chosen = otherwise;
            for (case_val, target) in body.cases(cases) {
                if case_val == val {
                    chosen = target;
                    break;
                }
            }
            let to = chosen.0;
            if !reachable[idx(to)] {
                reachable[idx(to)] = true;
                work.push(to);
            }
            continue;
        }
        body.for_each_edge(&term, |to, _edge| {
            let n = to.0;
            if !reachable[idx(n)] {
                reachable[idx(n)] = true;
                work.push(n);
            }
        });
    }
    Ok(Answer::Have(reachable))
}

/// The span of a block on a cycle of the control-flow graph (normal edges, ordinary blocks),
/// if there is one: the first statement of the block a back edge returns to.
fn first_cycle(body: Verified<'_>, reachable: &[bool], alloc: Alloc<'_>) -> Option<Span> {
    // Iterative depth-first search: 0 unseen, 1 on the path, 2 done.
    let blocks = idx(body.blocks());
    let mut color: AVec<'_, u8> = Vec::new_in(alloc);
    for _ in 0..blocks {
        color.push(0);
    }
    let mut succs: AVec<'_, AVec<'_, u32>> = Vec::new_in(alloc);
    for b in 0..body.blocks() {
        let mut next = Vec::new_in(alloc);
        let row = body.block(Block(b));
        if reachable[idx(b)] && row.kind == BlockKind::Normal {
            let term = body.stmt(body.terminator(Block(b))).kind;
            body.for_each_edge(&term, |to, edge| {
                if edge == Edge::Normal && reachable[idx(to.0)] && body.block(to).kind == BlockKind::Normal {
                    next.push(to.0);
                }
            });
        }
        succs.push(next);
    }
    let mut stack: AVec<'_, (u32, usize)> = Vec::new_in(alloc);
    for start in 0..body.blocks() {
        if !reachable[idx(start)] || color[idx(start)] != 0 {
            continue;
        }
        color[idx(start)] = 1;
        stack.push((start, 0));
        while let Some(&(b, i)) = stack.last() {
            let next = succs[idx(b)].get(i).copied();
            match next {
                Some(to) => {
                    if let Some(top) = stack.last_mut() {
                        top.1 += 1;
                    }
                    match color[idx(to)] {
                        0 => {
                            color[idx(to)] = 1;
                            stack.push((to, 0));
                        }
                        1 => {
                            let first = body.block(Block(to)).stmts.start;
                            return Some(body.stmt(blaze_body::Stmt(first)).span);
                        }
                        _ => {}
                    }
                }
                None => {
                    color[idx(b)] = 2;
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
fn build_ssa_consts<'a>(body: Verified<'_>, alloc: Alloc<'a>) -> AVec<'a, Option<Option<Value>>> {
    let locals = idx(body.locals());
    let mut defs: AVec<'a, Option<Option<Value>>> = Vec::with_capacity_in(locals, alloc);
    defs.resize(locals, None);
    // Parameters are caller-provided, never constant.
    for j in 0..body.args() {
        if let Some(slot) = defs.get_mut(idx(j + 1)) {
            *slot = Some(None);
        }
    }
    let invalidate = |defs: &mut AVec<'a, Option<Option<Value>>>, p: Place| {
        let l = body.place(p).local.0;
        if let Some(slot) = defs.get_mut(idx(l)) {
            *slot = Some(None);
        }
    };
    for s in 0..body.stmts() {
        match body.stmt(blaze_body::Stmt(s)).kind {
            StmtKind::Assign { dest, value } => {
                let prow = body.place(dest);
                if prow.parent.is_some() {
                    invalidate(&mut defs, dest);
                } else if let Some(slot) = defs.get_mut(idx(prow.local.0)) {
                    match *slot {
                        None => *slot = Some(Some(value)),
                        Some(_) => *slot = Some(None),
                    }
                }
                match value {
                    Value::Borrow { place, .. } | Value::RawAddr { place, .. } => invalidate(&mut defs, place),
                    _ => {}
                }
            }
            StmtKind::Call { dest: Some(p), .. }
            | StmtKind::Do { dest: p, .. }
            | StmtKind::SetDiscriminant { place: p, .. } => invalidate(&mut defs, p),
            StmtKind::InlineAsm { operands, .. } => {
                for op in body.ops(operands) {
                    if let Operand::Copy(p) | Operand::Move(p) = op {
                        invalidate(&mut defs, p);
                    }
                }
            }
            _ => {}
        }
    }
    defs
}

fn operand_local_ty(body: Verified<'_>, op: Operand) -> Option<PTy> {
    match op {
        Operand::Const(c) => Some(body.konst(c).ty),
        Operand::Copy(p) | Operand::Move(p) => {
            let row = body.place(p);
            if row.parent.is_none() {
                Some(body.local(row.local).ty)
            } else if let Some(Proj::Field { ty, .. }) = row.proj {
                Some(ty)
            } else {
                None
            }
        }
    }
}

fn eval_const_bool<F: EffectFacts>(
    body: Verified<'_>,
    facts: &F,
    ssa: &[Option<Option<Value>>],
    op: Operand,
    depth: usize,
) -> Got<Option<bool>, F> {
    Ok(Answer::Have(have!(eval_const_scalar(body, facts, ssa, op, depth)).map(|bits| bits != 0)))
}

fn eval_const_scalar<F: EffectFacts>(
    body: Verified<'_>,
    facts: &F,
    ssa: &[Option<Option<Value>>],
    op: Operand,
    depth: usize,
) -> Got<Option<u128>, F> {
    if depth >= MAX_CONST_ASSERT_DEPTH {
        return Ok(Answer::Have(None));
    }
    match op {
        Operand::Const(c) => match body.konst(c).kind {
            ConstKind::Scalar { bits } => Ok(Answer::Have(Some(bits))),
            ConstKind::Item { key, .. } => Ok(Answer::Have(ask!(facts.const_item_scalar(key)))),
            ConstKind::Param(ix) => Ok(Answer::Have(facts.const_param_scalar(ix))),
            _ => Ok(Answer::Have(None)),
        },
        Operand::Copy(p) | Operand::Move(p) => {
            let row = body.place(p);
            if let (Some(parent), Some(Proj::Field { index: 1, .. })) = (row.parent, row.proj) {
                let prow = body.place(parent);
                if prow.parent.is_none()
                    && let Some(Some(Value::CheckedBinary { op: bop, lhs, rhs })) = ssa.get(idx(prow.local.0)).copied().flatten()
                {
                    return Ok(Answer::Have(
                        have!(eval_checked_overflow(body, facts, ssa, bop, lhs, rhs, depth + 1)).map(u128::from),
                    ));
                }
                return Ok(Answer::Have(None));
            }
            if row.parent.is_some() {
                return Ok(Answer::Have(None));
            }
            let Some(val) = ssa.get(idx(row.local.0)).copied().flatten().flatten() else {
                return Ok(Answer::Have(None));
            };
            match val {
                Value::Use(inner) => eval_const_scalar(body, facts, ssa, inner, depth + 1),
                Value::SizeOf(ty) => Ok(Answer::Have(facts.type_size(ty).map(u128::from))),
                Value::Unary { op: UnOp::Not, operand } => {
                    let Some(v) = have!(eval_const_scalar(body, facts, ssa, operand, depth + 1)) else {
                        return Ok(Answer::Have(None));
                    };
                    let out = if let Some((_, bits)) = operand_local_ty(body, operand).and_then(|t| facts.int_width(t)) {
                        let mask = if bits >= 128 { u128::MAX } else { (1u128 << bits) - 1 };
                        (!v) & mask
                    } else {
                        u128::from(v == 0)
                    };
                    Ok(Answer::Have(Some(out)))
                }
                Value::Cast { kind: CastKind::IntToInt, operand, ty } => {
                    let Some(mut v) = have!(eval_const_scalar(body, facts, ssa, operand, depth + 1)) else {
                        return Ok(Answer::Have(None));
                    };
                    if let Some((true, src_bits)) = operand_local_ty(body, operand).and_then(|t| facts.int_width(t)) {
                        v = sign_extend(v, src_bits) as u128;
                    }
                    let Some((_, dst_bits)) = facts.int_width(ty) else {
                        return Ok(Answer::Have(None));
                    };
                    let mask = if dst_bits >= 128 { u128::MAX } else { (1u128 << dst_bits) - 1 };
                    Ok(Answer::Have(Some(v & mask)))
                }
                Value::Binary { op: bop, lhs, rhs } => {
                    let l = have!(eval_const_scalar(body, facts, ssa, lhs, depth + 1));
                    let r = have!(eval_const_scalar(body, facts, ssa, rhs, depth + 1));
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
                        BinOp::Eq => l.zip(r).map(|(a, b)| u128::from(a == b)),
                        BinOp::Ne => l.zip(r).map(|(a, b)| u128::from(a != b)),
                        BinOp::Lt => l.zip(r).and_then(|(a, b)| {
                            let (signed, bits) = operand_local_ty(body, lhs).and_then(|t| facts.int_width(t))?;
                            Some(u128::from(cmp_ints(a, b, signed, bits).is_lt()))
                        }),
                        BinOp::Le => l.zip(r).and_then(|(a, b)| {
                            let (signed, bits) = operand_local_ty(body, lhs).and_then(|t| facts.int_width(t))?;
                            Some(u128::from(cmp_ints(a, b, signed, bits).is_le()))
                        }),
                        BinOp::Gt => l.zip(r).and_then(|(a, b)| {
                            let (signed, bits) = operand_local_ty(body, lhs).and_then(|t| facts.int_width(t))?;
                            Some(u128::from(cmp_ints(a, b, signed, bits).is_gt()))
                        }),
                        BinOp::Ge => l.zip(r).and_then(|(a, b)| {
                            let (signed, bits) = operand_local_ty(body, lhs).and_then(|t| facts.int_width(t))?;
                            Some(u128::from(cmp_ints(a, b, signed, bits).is_ge()))
                        }),
                        BinOp::Add | BinOp::Sub | BinOp::Mul => l.zip(r).and_then(|(a, b)| {
                            let (_, bits) = operand_local_ty(body, lhs).and_then(|t| facts.int_width(t))?;
                            let mask = if bits >= 128 { u128::MAX } else { (1u128 << bits) - 1 };
                            let v = match bop {
                                BinOp::Add => a.wrapping_add(b),
                                BinOp::Sub => a.wrapping_sub(b),
                                BinOp::Mul => a.wrapping_mul(b),
                                _ => return None,
                            };
                            Some(v & mask)
                        }),
                        BinOp::Div | BinOp::Rem => l.zip(r).and_then(|(a, b)| {
                            let (signed, bits) = operand_local_ty(body, lhs).and_then(|t| facts.int_width(t))?;
                            let mask = if bits >= 128 { u128::MAX } else { (1u128 << bits) - 1 };
                            if signed {
                                let sa = sign_extend(a, bits);
                                let sb = sign_extend(b, bits);
                                let out = if matches!(bop, BinOp::Div) { sa.checked_div(sb)? } else { sa.checked_rem(sb)? };
                                Some((out as u128) & mask)
                            } else {
                                let ua = a & mask;
                                let ub = b & mask;
                                if ub == 0 {
                                    return None;
                                }
                                Some(if matches!(bop, BinOp::Div) { ua / ub } else { ua % ub })
                            }
                        }),
                        _ => None,
                    };
                    Ok(Answer::Have(res))
                }
                _ => Ok(Answer::Have(None)),
            }
        }
    }
}

fn sign_extend(bits_val: u128, width: u32) -> i128 {
    if width >= 128 {
        bits_val as i128
    } else {
        let shift = 128 - width;
        ((bits_val << shift) as i128) >> shift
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
    body: Verified<'_>,
    facts: &F,
    ssa: &[Option<Option<Value>>],
    bop: BinOp,
    lhs: Operand,
    rhs: Operand,
    depth: usize,
) -> Got<Option<bool>, F> {
    let Some((signed, bits)) = operand_local_ty(body, lhs).and_then(|t| facts.int_width(t)) else {
        return Ok(Answer::Have(None));
    };
    match bop {
        BinOp::Shl | BinOp::Shr => {
            // Shift overflow depends ONLY on the shift amount `rhs`, not on `lhs`.
            let Some(r) = have!(eval_const_scalar(body, facts, ssa, rhs, depth)) else {
                return Ok(Answer::Have(None));
            };
            if let Some((rhs_signed, rhs_bits)) = operand_local_ty(body, rhs).and_then(|t| facts.int_width(t))
                && rhs_signed
                && sign_extend(r, rhs_bits) < 0
            {
                return Ok(Answer::Have(Some(true)));
            }
            Ok(Answer::Have(Some(r >= u128::from(bits))))
        }
        BinOp::Add | BinOp::Sub | BinOp::Mul => {
            let Some(l) = have!(eval_const_scalar(body, facts, ssa, lhs, depth)) else {
                return Ok(Answer::Have(None));
            };
            let Some(r) = have!(eval_const_scalar(body, facts, ssa, rhs, depth)) else {
                return Ok(Answer::Have(None));
            };
            if signed {
                let sa = sign_extend(l, bits);
                let sb = sign_extend(r, bits);
                let (min, max) = if bits >= 128 {
                    (i128::MIN, i128::MAX)
                } else {
                    (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1)
                };
                let res = match bop {
                    BinOp::Add => sa.checked_add(sb),
                    BinOp::Sub => sa.checked_sub(sb),
                    BinOp::Mul => sa.checked_mul(sb),
                    _ => return Ok(Answer::Have(None)),
                };
                Ok(Answer::Have(Some(res.is_none_or(|v| v < min || v > max))))
            } else {
                let mask = if bits >= 128 { u128::MAX } else { (1u128 << bits) - 1 };
                let a = l & mask;
                let b = r & mask;
                let overflow = match bop {
                    BinOp::Add => a.checked_add(b).is_none_or(|v| v > mask),
                    BinOp::Sub => a < b,
                    BinOp::Mul => a.checked_mul(b).is_none_or(|v| v > mask),
                    _ => return Ok(Answer::Have(None)),
                };
                Ok(Answer::Have(Some(overflow)))
            }
        }
        _ => Ok(Answer::Have(None)),
    }
}
