//! The seam: what the walk asks of the type table and the resolver. The crate names no front
//! end; a driver implements [`EffectFacts`] for one body instance (its type arguments applied:
//! a `Param` type is answered as the instance's argument), over the checked record's type table
//! and the trait solver.
//!
//! Every answer is `Result<Answer<T, Need>, Error>`: the error is the driver's, terminal and
//! reported; the need says a record is not made yet (the driver makes it and scans again), and
//! is never read as "no". The shape is blaze-query's `Answer` (query-answers.md, D225) without
//! its absent channel, which no fact here has; when blaze-query is a workspace member this
//! `Answer` is that one (a `tools/switches.txt` row).
#![blaze::sans_io]

use core::fmt;

use blaze_body::Callee;
use blaze_body::body::{ItemKey, Mutbl, PTy};
use blaze_ty::effect_ty::EffectSet;

/// A fact, or what must be made before it is known.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Answer<T, N> {
    Have(T),
    Need(N),
}

/// How memory is held along a path of pointers from a root: `Excl` when every hop is owned, a
/// `&mut` or a `Box`; `Shared` once a hop is a `&T` or a raw pointer. Joined by `max`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Mode {
    Excl,
    Shared,
}

impl Mode {
    /// Both hops: shared if either is.
    pub fn join(self, other: Mode) -> Mode {
        if self >= other { self } else { other }
    }
}

/// What a type is to the reach walk.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Shape {
    /// `&T` or `&mut T`.
    Ref { mutbl: Mutbl, pointee: PTy },
    /// `*const T` or `*mut T`.
    Ptr { mutbl: Mutbl, pointee: PTy },
    /// `Box<T>` (its deref is the body's `DerefBox` projection): an owned hop.
    Boxed { pointee: PTy },
    /// An array or a slice, and its element type.
    Elem(PTy),
    /// A value that holds no pointer: an integer, a float, `bool`, `char`, `!`, a fn item, `()`.
    Scalar,
    /// Anything else (an ADT, a tuple, a closure, a fn pointer, a `dyn`): may hold pointers in
    /// its fields.
    Other,
}

impl Shape {
    /// The hop a deref through this type makes; `None` for a type that is no pointer.
    pub fn hop(self) -> Option<Mode> {
        match self {
            Shape::Ref { mutbl: Mutbl::Mut, .. } | Shape::Boxed { .. } => Some(Mode::Excl),
            Shape::Ref { mutbl: Mutbl::Not, .. } | Shape::Ptr { .. } => Some(Mode::Shared),
            Shape::Elem(_) | Shape::Scalar | Shape::Other => None,
        }
    }

    /// The type a deref through this type reaches; `None` for a type that is no pointer.
    pub fn pointee(self) -> Option<PTy> {
        match self {
            Shape::Ref { pointee, .. } | Shape::Ptr { pointee, .. } | Shape::Boxed { pointee } => Some(pointee),
            Shape::Elem(_) | Shape::Scalar | Shape::Other => None,
        }
    }

    /// A shared pointer (`&T`, `*const T`): what the shared-to-mutable primitive starts from.
    pub fn is_shared_pointer(self) -> bool {
        matches!(self, Shape::Ref { mutbl: Mutbl::Not, .. } | Shape::Ptr { mutbl: Mutbl::Not, .. })
    }

    /// A mutable pointer (`&mut T`, `*mut T`): what the shared-to-mutable primitive makes.
    pub fn is_mut_pointer(self) -> bool {
        matches!(self, Shape::Ref { mutbl: Mutbl::Mut, .. } | Shape::Ptr { mutbl: Mutbl::Mut, .. })
    }
}

/// What a `static` is to `state`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum StaticKind {
    /// A `static` whose type is `Freeze`: its bytes never change, so reading it is not `state`.
    Frozen,
    /// A `static` whose type is not `Freeze` (an atomic, a lock, a `Cell` inside): every use of
    /// its address is `state`.
    Interior,
    /// A `static mut`: every use of its address is `state`.
    Mutable,
}

/// What a call calls, as far as effects go.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Target<I> {
    /// A body whose summary is asked: a fn item or a method resolved at the instance's
    /// arguments, a closure's body, drop glue.
    Body(I),
    /// A method of an `Allocator` impl: its summary without `state` (an allocator's bookkeeping
    /// is its own; what it does to its caller is `alloc` or nothing, by its own body).
    Allocator(I),
    /// A row taken as written: a foreign function by the foreign table, an intrinsic by the
    /// intrinsic table, a fn pointer or `dyn` method whose type declares a row, a generic
    /// bound's declared row, a `trusted` list.
    Row { row: EffectSet, from: RowFrom },
    /// What the check cannot see: it may do anything (every word, `state` through any memory).
    Unseen(Unseen),
}

/// Where a [`Target::Row`] came from, for the refusal's words.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum RowFrom {
    Foreign,
    Intrinsic,
    FnPtrType,
    DynMethod,
    Bound,
    Trusted,
}

/// Why a call is unseen.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Unseen {
    /// A foreign function the foreign table does not know.
    Foreign,
    /// A call through a fn pointer whose type declares no row.
    FnPtr,
    /// A call through a `dyn` whose method declares no row.
    Dyn,
    /// A callee with no body to walk (a body that did not lower).
    NoBody,
    /// Inline assembly.
    Asm,
    /// A method of a type parameter whose bound declares no row.
    Generic,
}

impl fmt::Display for Unseen {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Unseen::Foreign => "a foreign function the foreign table does not know",
            Unseen::FnPtr => "a call through a fn pointer whose type declares no `expect(..)` row",
            Unseen::Dyn => "a call through a `dyn` whose method declares no `expect(..)` row",
            Unseen::NoBody => "a callee whose body did not lower",
            Unseen::Asm => "inline assembly",
            Unseen::Generic => "a method of a type parameter whose bound declares no `expect(..)` row",
        })
    }
}

/// What the walk asks, for one body instance.
pub trait EffectFacts {
    /// A body instance: an item at ground arguments, or a generic body at its own parameters.
    type Inst: Copy + Ord + fmt::Debug;
    /// What must be made before a fact is known.
    type Need: Copy + fmt::Debug;
    /// The driver's own failure.
    type Error: fmt::Debug;

    /// What type `ty` (a handle of the body's table) is to the walk.
    fn shape(&self, ty: PTy) -> Result<Answer<Shape, Self::Need>, Self::Error>;

    /// What the static `key` is to `state`.
    fn static_kind(&self, key: ItemKey) -> Result<Answer<StaticKind, Self::Need>, Self::Error>;

    /// What a call of a fn item, a method or an intrinsic calls (a [`Callee::Value`] is asked
    /// through [`Self::callable`] with the value's type).
    fn callee(&self, callee: Callee) -> Result<Answer<Target<Self::Inst>, Self::Need>, Self::Error>;

    /// What calling a value of type `ty` calls: a closure's body, a fn item's, a fn pointer's
    /// declared row, or unseen.
    fn callable(&self, ty: PTy) -> Result<Answer<Target<Self::Inst>, Self::Need>, Self::Error>;

    /// The drop glue of `ty`; `None` when dropping it runs nothing.
    fn drop_glue(&self, ty: PTy) -> Result<Answer<Option<Target<Self::Inst>>, Self::Need>, Self::Error>;

    /// The row the callee's parameter `arg` (0-based, in call order) demands of the value passed
    /// to it: the `#[blaze::pure]` or `#[blaze::expect(..)]` on the type parameter it is of
    /// (effect-check.md, "The bound a library writes"); `None` when it demands none.
    fn bound(&self, callee: Callee, arg: u32) -> Result<Answer<Option<EffectSet>, Self::Need>, Self::Error>;
}
