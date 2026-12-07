//! The walk: one work stack of tasks (an expression to evaluate, or the continuation of one
//! whose operands are done) and one stack of the values evaluated, so a body of any depth is
//! built in constant native stack.

use core::alloc::Allocator;

use blaze_lir::builder::{MemAttrs, Param, Variadic};
use blaze_lir::func::{BlockKind, Conv, Ext, ParamFactsRec, RefId, RefKind, SlotId, SlotKind};
use blaze_lir::{Block, Builder, Flags, Full, IntCond, Op, Ty, Value};
use blaze_code::record::{SUBJECT_SHOWN, Subject, TrapKind, TrapSource};
use blaze_own::{Alloc, BrandedAlloc, DropWith, LinearGuard, with_brand};
use blaze_own::cap::Vec as CapVec;
use crate::guarded::{Guarded, guard};
use blaze_typeck::{
    AdjustKind, AdtKind, BinOp, BodyView, Checked, CtorKind, Def, Edition, Expr, ExprId, FnSig, IntTy, ItemKey, LangItem, List, Lit, Mutbl,
    Name, PNode, PTy, PTys, Pat, PatId, PortableTys, Stmt, StmtId, UintTy, UnOp, UsingPassMode,
};

use crate::abi::Pass;
use crate::cabi::{self, CAbiError, Class};
use crate::data::DataRead;
use crate::intrinsics::{self, Arg, Call, GenericArg, IntrinsicCx, IntrinsicError, Out, Which};
use crate::layout::{LayoutCx, LayoutError, LayoutId, Layouts, Prim, Refusal, Tail, Variants};
use crate::vtable::ObjectRead;
use crate::{Abi, Adts, BuildError, Built, Instance, Intrinsic, Subst, ground};

#[path = "closure.rs"]
mod closure;
pub(crate) use closure::{
    build_builtin_clone, build_builtin_fn_ptr, build_builtin_from, build_ctor_fn, build_fn_shim, build_reify_shim,
    build_test_report_shim, build_vtable_shim, build_witness_trampoline, closures_in,
};
#[cfg(test)]
pub(crate) use closure::{empty_record as empty_record_for_tests, empty_view as empty_view_for_tests};
#[path = "coroutine.rs"]
pub(crate) mod coroutine;

pub(crate) mod arith_checks;
mod asm;
mod c_variadic;
mod tail_call;
mod casts;
mod const_scalar;
mod fmt;
#[cfg(test)]
pub(crate) use fmt::encode_text as fmt_encode_text_for_tests;
mod discard;
mod uncaptured;
mod index;
mod lets;
mod matches;
pub(crate) mod mono_outline;
mod halfquad;
mod numbers;
mod operators;
mod promote;
mod moves;
mod slice_glue;
mod strs;
mod super_let;
mod target_intr;
mod temps;
mod unsize_nested;
mod unsized_tail;
mod nounwind;
mod coroutine_panics;
mod unwind;
mod unwind_ladder;
mod unwind_share;
mod val_stack;
mod await_spill;
mod state_names;
mod validity;
mod witness_enum;
mod witness_ptr;
mod wide_cmp;
mod track_caller;

/// The target's pointer width: the ladder runs on AArch64.
const PTR_BITS: u32 = 64;

/// The lang item an index past an array's end calls.
const BOUNDS_FN: &str = "panic_bounds_check";

/// The lang item fn a drop calls; its instance at `T` is built as `T`'s drop glue.
const DROP_FN: &str = "drop_in_place";

/// No parent expression, or no declaring block (a parameter), in the flag scan.
const NO_EXPR: u32 = u32::MAX;

/// A record type not grounded yet, in `Walk::grounded`.
const UNGROUNDED: PTy = PTy(u32::MAX);

/// Internal ABI pass classification inside `walk.rs`, extending [`Pass`] with AAPCS64 HFAs
/// (`1..=4` contiguous `f32`/`f64` lanes flattened to scalar float args in `s0..s7` / `d0..d7`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum WalkPass {
    Plain(Pass),
    Hfa { ty: Ty, count: u8 },
}

/// How a Rust type is held.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Repr {
    /// `()`, `!`, a fn item, a zero-sized aggregate with no drop glue in it: no value. Never a
    /// type that needs drop (`Layout::placed`).
    None,
    Int { ty: Ty, signed: bool },
    /// An `f32` or `f64` (walk/numbers.rs).
    Float(Ty),
    /// An `i8` of 0 or 1.
    Bool,
    Ptr,
    /// An aggregate held in memory (a struct, a tuple, an array), by its row of `layouts`: one
    /// of a non-zero size, or a zero-sized one that is `Layout::placed`.
    Agg(u32),
}

impl Repr {
    /// The LIR type of a scalar.
    fn scalar(self) -> Option<Ty> {
        match self.kept() {
            Kept::Scalar(ty) => Some(ty),
            Kept::None | Kept::Agg(_) => None,
        }
    }

    /// How a value of this repr is kept, three ways: a match on it has the scalar's LIR type
    /// in hand, with no default for "not a scalar" (rule 3).
    fn kept(self) -> Kept {
        match self {
            Repr::None => Kept::None,
            Repr::Agg(l) => Kept::Agg(l),
            Repr::Int { ty, .. } | Repr::Float(ty) => Kept::Scalar(ty),
            Repr::Bool => Kept::Scalar(Ty::I8),
            Repr::Ptr => Kept::Scalar(Ty::PTR),
        }
    }
}

/// A [`Repr`] by how it is kept ([`Repr::kept`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kept {
    None,
    /// An aggregate in memory, by its row of `layouts`.
    Agg(u32),
    /// A scalar of this LIR type.
    Scalar(Ty),
}

/// At most this many scalar leaves are copied unrolled; an array of more is copied in a loop.
const UNROLL_LEAVES: u64 = 16;

/// An evaluated expression.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum V {
    /// No value: a type without one, or an expression that diverged.
    None,
    Scalar(Value),
    /// A place: a pointer and a byte offset from it.
    Place(Value, i32),
    /// The place of an unsized value (`*s` of `s: &[T]`, `&str`, `*const dyn Tr`), held as the
    /// memory of the wide pointer that reaches it, a pointer and a byte offset: the Reference,
    /// "Dynamically Sized Types": a pointer to one carries its metadata, and a place of one is
    /// only borrowed (`&*s` is the pointer again) or indexed, never copied.
    Unsized(Value, i32),
}

/// A type outside the subset, or a type the record should not hold, before it is placed.
enum TyErr {
    Unsupported(&'static str),
    Malformed(&'static str),
    /// Grounding refused it with an error of its own.
    Other(BuildError),
}

/// Grounding's refusals as type errors, to be placed where the type was met.
fn ground_err(error: BuildError) -> TyErr {
    match error {
        BuildError::UnsupportedSig { what } => TyErr::Unsupported(what),
        BuildError::Malformed { what } => TyErr::Malformed(what),
        other => TyErr::Other(other),
    }
}

fn signature_error(error: TyErr) -> BuildError {
    match error {
        TyErr::Unsupported(what) => BuildError::UnsupportedSig { what },
        TyErr::Malformed(what) => malformed(what),
        TyErr::Other(error) => error,
    }
}

/// Layout's refusals as type errors (`Layouts` is the one layout: rule 30).
fn layout_err(error: LayoutError) -> TyErr {
    let ty = error.ty;
    match error.why {
        Refusal::UnsizeTailsPast { limit } => TyErr::Other(BuildError::UnsizeTailsPast { ty, limit }),
        Refusal::Unsupported(what) => TyErr::Unsupported(what),
        Refusal::Malformed(what) => TyErr::Malformed(what),
        Refusal::Recursive => TyErr::Malformed("an aggregate that contains itself by value"),
        Refusal::TooLarge => TyErr::Unsupported("a type larger than `isize::MAX` bytes"),
        Refusal::NoAdt(adt) => TyErr::Other(BuildError::NoAdt { adt }),
        Refusal::NoClosure { owner, ordinal } => TyErr::Other(BuildError::ClosureOwnerUnchecked { owner, ordinal }),
        Refusal::NoCoroutine { owner, ordinal } => TyErr::Other(BuildError::CoroutineOwnerUnchecked { owner, ordinal }),
        Refusal::Ground(error) | Refusal::FieldGround { error, .. } => ground_err(error),
        Refusal::Missing(m) => TyErr::Other(BuildError::MissingRecord { item: m.item }),
        // A clean check never holds an extern type by value (it is not `Sized`).
        Refusal::NoSize(_) => TyErr::Malformed("an extern type held by value: it has no size"),
    }
}

/// The LIR type of a layout primitive (a pointer niche is a `ptr`).
fn prim_ty(prim: Prim) -> Ty {
    crate::intrinsics::lir(prim).0
}

/// An aggregate's walk row at its arguments: what `Layouts` says of it (size, alignment,
/// offsets, stride), with how each part is held (`Repr`) and whether it needs drop.
struct Layout {
    id: LayoutId,
    /// The aggregate's type, of the ground table.
    ty: PTy,
    size: u32,
    /// log2 of the alignment.
    align: u8,
    /// How many scalars a copy moves (saturating).
    leaves: u64,
    shape: Shape,
    /// It needs drop: it has a `Drop` impl, or a part that needs drop.
    needs_drop: bool,
    /// It is held in memory whatever its size: it needs drop, or a part of it is `placed` (a
    /// `ManuallyDrop<Guard>`, a union of one). Whether a value needs drop is a fact of its type,
    /// never of its size (the Reference, `[destructors.intro]`: "When an initialized variable
    /// or temporary goes out of scope, its destructor is run"), and a destructor takes the
    /// value's address: so a zero-sized type with drop glue is an aggregate of no bytes
    /// (`Repr::Agg`), which every path that carries an aggregate's drop carries too.
    placed: bool,
    /// Its `Drop` impl's fn, as the `Drop` trait's `drop` (a call at `[ty]` runs the impl's).
    drop_fn: Option<ItemKey>,
    /// A union: its `Fields` overlap at offset 0, and its glue drops none of them.
    is_union: bool,
}

/// A binding whose type needs drop: its ground type, its drop flag if it has one, and its
/// field flags if a `match` may move fields out of it (codegen.md, "A `match` by value on an
/// enum that needs drop"): a 64-bit word, bit `field_bit` set while that field is held.
#[derive(Clone, Copy)]
struct Owned {
    ty: PTy,
    flag: Option<SlotId>,
    rest: Option<SlotId>,
}

/// Ownership state of a binding in this body: dropping bindings live in `scope_pats`, while
/// non-dropping owned bindings (`!needs_drop`, e.g. `ManuallyDrop<T>`) never drop at scope end
/// yet own their place and may hold a field-flags word for `assign_over` when a dropping part
/// moves out (`partial`).
#[derive(Clone, Copy)]
enum LocalOwn {
    /// Not owned by this body (not yet bound, or a borrowed / non-`FnOnce` capture).
    None,
    /// Owned by this body and its type needs drop (lives in `scope_pats`).
    Drop(Owned),
    /// Owned by this body, its type needs no drop, no field flags needed.
    Kept,
    /// Owned by this body, its type needs no drop, with field-flags word `SlotId`.
    KeptFlags(SlotId),
}

impl LocalOwn {
    fn as_drop(self) -> Option<Owned> {
        match self {
            LocalOwn::Drop(o) => Some(o),
            LocalOwn::None | LocalOwn::Kept | LocalOwn::KeptFlags(_) => None,
        }
    }
}

/// An entry of a drop scope: a binding, or what an arm of a `match` by value on a temporary
/// left of it (`variant` the arm's, `moved` the `field_bit`s it moved out; `None`: nothing
/// moved, the whole value), dropped at the arm's end, after the arm's bindings.
#[derive(Clone, Copy)]
enum Held {
    Pat(PatId),
    Rest { at: (Value, i32), l: u32, variant: Option<u32>, moved: moves::FieldBits },
    /// A temporary scrutinee of a match by tests that moves out of it (walk/moves.rs): of
    /// ground type `g` at `at`, what its word `mask` says is held, dropped at its statement's
    /// end like `Rest`.
    Moved { at: (Value, i32), g: PTy, mask: SlotId },
    /// An extended temporary (walk/temps.rs `hold_temp`): its `let`'s block's, dropped with its
    /// locals; made under a branch, `flag` is its drop flag and the slot holding its address.
    Temp { at: (Value, i32), l: u32, flag: Option<(SlotId, SlotId)> },
    /// A by-value field of the environment an `FnOnce` body or an `async` block owns, a place
    /// below its binding whose type needs drop (walk/moves/env_places.rs `bind_env_place`): the
    /// field's index, dropped with the body's outermost scope unless moved out.
    EnvPlace(u32),
}

/// Who owns a `match`'s scrutinee while its arms move out of it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Owner {
    /// Nothing to own: no drop, or matched through a reference.
    None,
    /// A local, matched in place: its moves clear its field flags.
    Local(PatId),
    /// A temporary: each arm holds its rest (`Held::Rest`).
    Temp,
}

#[derive(Clone, Copy)]
enum Shape {
    /// A struct's or tuple's fields (a wide pointer's address and length), in
    /// `layout_fields[first..first + len]`.
    Fields { first: u32, len: u32 },
    /// `len` elements of `elem`, `stride` bytes apart.
    Array { elem: Repr, len: u32, stride: u32 },
    /// An enum (lib.rs, "Enums"): its layout `id` in `ls` (the tag, its encoding, the
    /// discriminants), its variants' fields in `layout_variants[first..first + len]`, each a
    /// range of `layout_fields` at their offsets in the enum.
    Enum { id: LayoutId, first: u32, len: u32 },
    /// Phase 3 by-value witness-erased generic parameter (`param_index` into `witness_params`):
    /// runtime `size` at `witness + 8`, runtime `align` at `witness + 16`, nullable `drop_in_place`
    /// at `witness + 0`. Allocated with `Op::DynAlloca`, copied with `Op::Memcpy`, dropped via
    /// `dyn_glue`.
    WitnessByVal { param_index: u32 },
    /// Two variants sharing the concrete Rust ABI, with tag operations in the payload witness.
    WitnessSinglePayloadEnum { first: u32, param_index: u32, payload_variant: u32 },
    /// Two variants sharing a dynamic payload area after one byte of explicit tag.
    WitnessMultiPayloadEnum { first: u32, payloads: [witness_enum::PayloadLayout; 2] },
}

impl Shape {
    fn enum_rows(self) -> Option<(u32, u32)> {
        match self {
            Self::Enum { first, len, .. } => Some((first, len)),
            Self::WitnessSinglePayloadEnum { first, .. } | Self::WitnessMultiPayloadEnum { first, .. } => Some((first, 2)),
            _ => None,
        }
    }

    fn witness_enum(self) -> bool {
        matches!(self, Self::WitnessSinglePayloadEnum { .. } | Self::WitnessMultiPayloadEnum { .. })
    }

    fn dynamic(self) -> bool {
        matches!(self, Self::WitnessByVal { .. }) || self.witness_enum()
    }
}

/// Where a binding lives: its own slot, or memory it was given (a caller's copy of an
/// aggregate argument, the temporary an aggregate expression was built in).
#[derive(Clone, Copy)]
enum Home {
    Slot(SlotId),
    At(Value, i32),
    /// A capture-by-reference home in a coroutine/closure environment: `(env, off)` holds the
    /// immutable pointer to the captured variable, reloaded on demand so it never crosses a
    /// coroutine suspension point.
    Indirect(Value, i32),
}

/// Saved path-sensitive `definitely_uninit` slices in `Walk::du_pool` for an open `if` or `match`.
#[derive(Clone, Copy)]
struct BranchDu {
    /// Start index in `Walk::du_pool` of the branch-entry snapshot (`body.pats.len()` bools).
    entry: usize,
    /// Start index in `Walk::du_pool` of the running join intersection (`body.pats.len()` bools).
    join: usize,
    /// Whether at least one live branch has folded into `join`.
    any_live: bool,
}

/// What `break` and `continue` reach: a loop, or a block a `break` leaves.
#[derive(Clone, Copy)]
struct Target {
    expr: ExprId,
    /// The loop's head; `None` for a block.
    header: Option<Block>,
    exit: Block,
    repr: Repr,
    /// Shared result slot for an aggregate exit (instead of a pointer block param).
    res: Option<SlotId>,
    /// The drop scopes open outside it: leaving it drops every scope from this depth on.
    depth: u32,
    /// The temporary scopes open outside it: leaving it also drops every temporary scope
    /// opened inside it (a `loop` body's temporary scope opens before its block's drop scope).
    temp_depth: u32,
}

/// A match being built: its arms' blocks are `arm_blocks[first..first + arms + 1]`, the last
/// the block no arm matched (unreachable: the checker proved the arms exhaustive).
#[derive(Clone, Copy)]
struct MatchState {
    expr: ExprId,
    /// The value switched on: the scrutinee, or an enum scrutinee's tag.
    scrutinee: Value,
    width: u32,
    /// An enum scrutinee: its place and its walk row, which its arms' variant patterns bind
    /// from, and its layout in `ls`, whose discriminants the arms' variants are.
    of_enum: Option<((Value, i32), u32, LayoutId)>,
    join: Block,
    repr: Repr,
    /// Shared result slot for an aggregate join (instead of a pointer block param).
    res: Option<SlotId>,
    first: u32,
    arms: u32,
    /// Some arm has a guard: the arms are tested in turn rather than by one `switch`.
    guarded: bool,
    /// The scrutinee was a reference the arms' patterns matched through (the reference's
    /// "Binding modes": the default binding mode becomes `ref`): `Some(raw)` holds the
    /// original un-dereferenced reference scalar (so a top-level catch-all `other => ..` arm
    /// binds that reference directly, while variant arms bind fields by address without moving
    /// or dropping).
    by_ref: Option<Value>,
    /// By value on an enum that needs drop: who holds what the arms do not move.
    owner: Owner,
    /// A match by tests (walk/matches.rs): the scrutinee's place each arm tests and binds from.
    tested: Option<matches::At>,
}

#[derive(Clone, Copy)]
enum Task {
    /// Evaluate, then apply the expression's adjustments.
    Eval(ExprId),
    /// Evaluate without the adjustments.
    Raw(ExprId),
    /// Apply `e`'s value adjustments from its `n`th on (a coercion: an unsizing, a reified
    /// fn, `!` to any) to the value on top.
    Adjust(ExprId, u32),
    /// Step `n` of `e`'s adjustments, an overloaded dereference: the pointer on top (to the
    /// `Self` of `Deref`) is replaced by what `Deref::deref` (or `deref_mut`) returns.
    DerefCall(ExprId, u32),
    /// Load the value of the type after `e`'s adjustment `n` from the place on top.
    LoadAdjusted(ExprId, u32),
    /// Keep `e`'s adjusted value on top in a temporary of its own, as a place.
    SpillAdjusted(ExprId),
    /// Evaluate as a place.
    Place(ExprId),
    /// Evaluate as a place, after `n` builtin dereferences of its value and no other
    /// adjustment (the place an autoref borrows).
    PlaceDerefs(ExprId, u32),
    /// Build intrinsic call `e` in place, its arguments on top.
    Intrinsic(ExprId, Intrinsic),
    Stmt(StmtId),
    Discard,
    /// Discard the value on top, of expression `e`: dropped when its type needs drop (the end
    /// of an expression statement, `let _ = <value>`).
    DropValue(ExprId),
    /// The end of a drop scope: its bindings dropped under its value. `adjusted` is true when
    /// `expr` has already been evaluated through `Task::Eval` (including its adjustments: a match
    /// arm's body, an `if let` consequent, a `let`-guard body), and false when `expr` is the
    /// enclosing block or single-arm match whose own `Task::Adjust` runs after this task.
    ScopeEnd { expr: ExprId, adjusted: bool },
    /// The end of a statement: its borrowed temporaries dropped (walk/temps.rs).
    TempEnd,
    /// The end of temporary scope `anchor` (an `if` condition, a lazy operand, an arm's body, an
    /// `if let` condition's region...): its temporaries dropped under the adjusted value of
    /// `value` on top of the value stack (walk/temps.rs `temp_close`).
    TempScopeEnd { anchor: ExprId, value: ExprId },
    PushNone,
    /// Call outlined monomorphic region `index` from `self.mono_plan`, passing its concrete
    /// live-in locals and pushing its returned value onto `self.vals`.
    CallMonoOutline(u32),
    /// Bind the value on top to the pattern; the expression it is of, for an aggregate built
    /// in a temporary of its own, which becomes the binding's home.
    Let(PatId, Option<ExprId>),
    BlockExit(ExprId),
    If { expr: ExprId, then: ExprId, else_: Option<ExprId> },
    IfThen { expr: ExprId, else_: Option<ExprId>, else_block: Block, join: Block, res: Option<SlotId> },
    IfElse { expr: ExprId, join: Block, res: Option<SlotId> },
    /// A `let` link of an `if` condition (walk/lets.rs): `let` expression `expr`, its
    /// scrutinee on top; a failed test to `fail`.
    LetLink { expr: ExprId, fail: Block, no_read: bool },
    /// A `bool` link of an `if` condition holding a `let`, its value on top; false to the
    /// block given.
    CondLink(Block),
    /// `let`-`else` statement (walk/lets.rs), its scrutinee on top (`bool`: non-reading uncaptured
    /// outer place).
    LetElse(StmtId, bool),
    /// The end of a `let`-`else`'s diverging block: the statement goes on in the block given,
    /// its entries set aside for the `else` block (`let_else_held` from the index) put back;
    /// the `else` block last.
    LetElseEnd(Block, u32, ExprId),
    LoopEnd(ExprId),
    Break(ExprId, bool),
    Return(bool),
    Match(ExprId, bool),
    Arm { m: u32, i: u32 },
    Guard { m: u32, i: u32 },
    /// The guard of an arm whose pattern holds or-patterns (walk/matches/alts.rs): a false
    /// guard goes on at the alternative after the one that matched, numbered in `word`.
    GuardAlts { word: SlotId, chains: u32, n: u32 },
    /// A guarded arm's guard passed: the moves its bindings held from `from` on are made
    /// (walk/moves.rs `Pending`); with `alts`, per-expansion moves are dispatched by `alts.word`.
    ArmMoves { from: u32, alts: Option<moves::AltMoves> },
    ArmEnd { m: u32 },
    MatchEnd,
    Call(ExprId),
    /// `become <call_expr>` (RFC 3407): emits `Op::TailCall` / `Op::TailCallIndirect` when
    /// eligible (after running all scope drops), or falls back to a normal call + return.
    BecomeCall(ExprId),
    /// The call of an operator the check recorded a callee for, its operands on the value
    /// stack (walk/operators.rs).
    OpCall(ExprId),
    Unary(ExprId, UnOp),
    Deref(ExprId),
    Binary(ExprId, BinOp),
    Short { expr: ExprId, op: BinOp, rhs: ExprId },
    ShortEnd(Block),
    Assign(ExprId),
    AssignOp(ExprId, BinOp),
    Cast(ExprId),
    /// Store the value on top into the aggregate place under it, `off` bytes in.
    InitAt { off: u32, repr: Repr },
    /// Every part of the aggregate literal on top (laid out as row `l`) is stored: it is one
    /// value from now on, owned whole (walk/val_stack.rs `literal_built`).
    LitBuilt { l: u32 },
    /// Builds an aggregate ctor call / struct / tuple / array after all its operands have been
    /// evaluated onto the value stack (in coroutine bodies, so the aggregate's own slot is never
    /// allocated before an operand's `.await`).
    BuildAgg { expr: ExprId, l: u32, variant: u32 },
    /// Base-less struct expression `e` (`S { a: 1, .. }`, RFC 3681), its place on top, every
    /// written field stored: each unwritten field stored from its default's value.
    InitDefaults(ExprId),
    /// Struct update `e`'s base place on top, its new value's place under it: the fields it
    /// does not name taken from the base (walk/moves/struct_update.rs).
    StructBase(ExprId),
    Field(ExprId),
    FieldPlace(ExprId),
    /// The place under the index on top: the element, after the bounds check.
    IndexPlace(ExprId),
    /// Call `Index::index` for overloaded index `e` with `&base` and the index on top
    /// (walk/index.rs); leaves the reference it returns.
    IndexCall(ExprId),
    /// Load the value of expression `e` from the place on top.
    LoadPlace(ExprId),
    DerefPlace,
    Spill(ExprId),
    /// Copy the aggregate argument on top into the caller's copy for the call.
    ArgCopy(ExprId),
    /// Fill the array literal `[x; N]` from the value on top.
    Repeat(ExprId),
    Ref,
    /// Build `format_args!` `e` from its arguments' references on top (walk/fmt.rs).
    FormatArgs(ExprId),
    /// Evaluates a dual-use `format_args!` argument through only its initial shared borrow `&T`.
    FmtBorrow(ExprId),
    /// The poll loop of `.await` `e`, its operand's value on top (coroutine.rs `await_poll`).
    Await(ExprId),
    /// One-shot `.do` suspension `e`, its request operand's value on top (coroutine.rs `do_suspend`).
    DoSuspend(ExprId),
    /// Build `asm!` `e` from its operands' values and places on top (walk/asm.rs `asm_done`).
    Asm(ExprId),
    /// An `asm!`'s `label` block `block`: its body `body`, then a jump to `join`.
    AsmLabel { block: Block, body: ExprId, join: Block },
    /// The end of an `asm!`'s label block: its value dropped, a jump to the join.
    AsmLabelEnd(Block),
    /// The code after an `asm!` with `label` operands, at its join.
    AsmJoin(Block),
}

/// Packed per-pattern boolean flags stored in [`PatStateSoa`].
const PAT_NEEDS_FLAG: u8 = 1 << 0;
const PAT_PARTIAL: u8 = 1 << 1;
const PAT_ASSIGNED: u8 = 1 << 2;
const PAT_INIT: u8 = 1 << 3;
const PAT_BODY_BOUND: u8 = 1 << 4;

blaze_own::soa! {
    unmanaged
    /// Per-pattern walk state packed into one single-slab SoA (4 columns replacing 8 `Vec`s).
    #[derive(Clone, Copy)]
    struct PatStateRow, PatStateSoa, PatStateRef {
        slot: Option<(Home, Repr)> => slots / slots_mut,
        owned: LocalOwn => owned / owned_mut,
        ssa: Option<V> => ssa_locals / ssa_locals_mut,
        flags: u8 => flags / flags_mut,
    }
}

/// Packed per-expression boolean flags stored in [`ExprStateSoa`].
const EXPR_BREAK_TARGET: u8 = 1 << 0;
const EXPR_PARENT_COND: u8 = 1 << 1;

blaze_own::soa! {
    unmanaged
    /// Per-expression walk state packed into one single-slab SoA (`parent`, `temp_here`, flags).
    #[derive(Clone, Copy)]
    struct ExprStateRow, ExprStateSoa, ExprStateRef {
        parent: u32 => parents / parents_mut,
        temp_here: u8 => temp_heres / temp_heres_mut,
        flags: u8 => flags / flags_mut,
    }
}

/// A pre-allocated aggregate destination slot for an expression constructed directly in place,
/// keyed by the exact [`ExprId`] so nested sub-expressions can never consume it.
#[derive(Clone, Copy)]
struct DestSlot {
    expr: ExprId,
    slot: SlotId,
    off: i32,
    repr: Repr,
}

#[blaze::linear]
struct Walk<'x, 'c, 't, 'id, A: Allocator + Copy> {
    body: &'x BodyView<'x>,
    checked: &'x Checked<'c>,
    /// The record's types: generic, read only to be grounded (and for the shape of a node,
    /// which the check fixed for every instance).
    types: PTys<'x>,
    /// The instance's arguments, types of `ground`.
    args: &'x [PTy],
    /// The program's ground table: every type the walk lays out is one of it.
    ground: &'x mut PortableTys<'t>,
    scratch: Alloc<'x>,
    cap_alloc: Alloc<'x>,
    /// Per record type: its ground type, or `UNGROUNDED`.
    grounded: Guarded<'x, CapVec<PTy>>,
    adts: &'x dyn Adts,
    alloc: A,
    b: Builder<A, Full>,
    refs: Vec<Instance, A>,
    /// By `Static` reference place: the static item.
    statics: Vec<ItemKey, A>,
    /// By `Tls` reference place: the thread-local static item.
    thread_locals: Vec<ItemKey, A>,
    /// By `Vtable` reference place: the table.
    vtables: Vec<crate::vtable::VtableRef, A>,
    /// Each `unreachable` written to end a construct ([`Walk::unreachable_of`]), in order.
    trap_marks: Guarded<'x, CapVec<TrapMark>>,
    /// The LIR instructions [`Walk::copy`] wrote (`Built::copy_insts`).
    copy_insts: u64,
    /// The expression of the task being stepped (`walk_root`), the body's root after the last:
    /// the site of an `unreachable` a step writes with no expression of its own (an enum
    /// copy's no-variant arm, `copy`), so a trap row names where in the text the copy is.
    task_at: Option<ExprId>,
    /// The one layout of every type (rule 30): the walk's rows read their sizes, alignments,
    /// offsets, strides, tags and niches from it.
    ls: Layouts<A>,
    layouts: Guarded<'x, CapVec<Layout>>,
    layout_fields: Guarded<'x, CapVec<(Name, u32, Repr)>>,
    /// Row for row with `layout_fields`: each field's ground type at the aggregate's arguments
    /// (walk/matches.rs follows a pattern into a field by it).
    layout_field_tys: Guarded<'x, CapVec<PTy>>,
    /// Per enum variant laid out: its fields' range of `layout_fields` (first, len).
    layout_variants: Guarded<'x, CapVec<(u32, u32)>>,
    /// The rows of `layouts` that are a struct or tuple whose last field is unsized (a slice
    /// or `str` tail: walk/unsized_tail.rs); never held by value.
    unsized_tails: Guarded<'x, CapVec<u32>>,
    /// Per pattern: `slots`, `owned`, `ssa_locals`, and packed `flags` (`PAT_NEEDS_FLAG`,
    /// `PAT_PARTIAL`, `PAT_ASSIGNED`, `PAT_INIT`, `PAT_BODY_BOUND`) in one SoA slab.
    pat_state: PatStateSoa<'id>,
    /// Pending in-place destination slots for fresh aggregate initializers (LIFO stack, keyed by
    /// the exact `ExprId` of the constructor expression).
    dest_slots: Guarded<'x, CapVec<DestSlot>>,
    /// Per block made: whether a reachable edge leads to it.
    reached: Guarded<'x, CapVec<bool>>,
    /// Whether the code being built is reachable.
    live: bool,
    /// Whether this function is `#[unsafe(naked)]`: no parameter slot setup, no `TrapSource` on
    /// trailing `unreachable` (`naked_asm!` is the entire machine-code body).
    is_naked: bool,
    /// Per expression: `parent`, `temp_here`, and packed `flags` (`EXPR_BREAK_TARGET`,
    /// `EXPR_PARENT_COND`) in one SoA slab.
    expr_state: ExprStateSoa<'id>,
    /// Whether `scan_flags` has populated `expr_state`'s parent links.
    expr_parent_scanned: bool,
    /// Planned monomorphic outlined regions for a generic `Kind::Body` walk (`None` for
    /// non-generic bodies, closures, drop glue, and while building an outlined helper itself).
    mono_plan: Option<mono_outline::MonoOutlinePlan<A>>,
    work: Guarded<'x, CapVec<Task>>,
    vals: Guarded<'x, CapVec<V>>,
    /// Beside each of `vals`, pushed and popped with it (walk/val_stack.rs): what the walk owns
    /// of it that needs drop.
    val_tys: Guarded<'x, CapVec<val_stack::Owns>>,
    /// The parts stored so far that need drop of the aggregate literals being built, each
    /// `(offset in the literal, ground type)`, one LIFO list for all (walk/val_stack.rs).
    lit_parts: Guarded<'x, CapVec<(u32, PTy)>>,
    targets: Guarded<'x, CapVec<Target>>,
    matches: Guarded<'x, CapVec<MatchState>>,
    arm_blocks: Guarded<'x, CapVec<Block>>,
    ret: Repr,
    /// How the result leaves: in registers, or through `sret`.
    ret_pass: Pass,
    /// The hidden result pointer of a fn returning an aggregate.
    sret: Option<Value>,
    /// Incoming caller-owned `Pass::Ref` parameter buffers `(ptr, size, align_log2)`: reusable
    /// as outgoing `Pass::Ref` argument buffers in `Op::TailCall` / `Op::TailCallIndirect` once
    /// the current frame's locals have been dropped.
    ref_params: Guarded<'x, CapVec<(Value, u32, u8)>>,
    /// Per statement being built: where its temporaries start in `scope_pats`.
    temp_marks: Guarded<'x, CapVec<u32>>,
    /// A `let`-`else` statement's own entries of `scope_pats` (its temporaries, its bindings),
    /// set aside while its `else` block is built (walk/lets.rs `let_else_test`), innermost last.
    let_else_held: Guarded<'x, CapVec<Held>>,
    /// Per open temporary scope, beside `temp_marks`: the expression it is of and how many
    /// drop scopes were open when it began (walk/temps.rs).
    temp_scopes: Guarded<'x, CapVec<(u32, u32)>>,
    /// Non-dropping temporary slots (`SlotKind::Temp`) whose storage ends when their temporary
    /// scope closes (`(temp_scope_index, slot, expr)`, walk/temps.rs). `expr` is `Some(e)` for
    /// `hold_copy_temp` temporaries (which `end_dead_slots_before_await` may end early when
    /// unsaved by the flow), and `None` for `super let` binding slots.
    temp_slots: Guarded<'x, CapVec<(usize, SlotId, Option<ExprId>)>>,
    /// Extended non-dropping temporary and local slots whose storage ends when their block's drop
    /// scope closes (`(scope_depth, slot, expr)`, walk/temps.rs).
    scope_slots: Guarded<'x, CapVec<(usize, SlotId, Option<ExprId>)>>,
    /// Per extending borrow under a branch, of a `let` being built: its temporary's drop flag
    /// (walk/temps.rs `ext_flags_for`).
    ext_flags: Guarded<'x, CapVec<(u32, SlotId)>>,
    /// `super let` bindings owned by a temporary scope (not extended): `temp_end` drops them
    /// (walk/super_let.rs).
    super_temps: Guarded<'x, CapVec<PatId>>,
    /// Packed 64-bit word bitset per pattern: whether a flagged binding is definitely uninitialized
    /// on every path reaching the current block (path-sensitively saved/restored/intersected
    /// across branches, matches, short-circuits, `let`-`else`, and break targets, and cleared at
    /// loop headers), so subsequent drops and `.await`s skip redundant flag checks and end dead
    /// slots.
    definitely_uninit: Guarded<'x, CapVec<u64>>,
    /// Flat LIFO backing pool of packed `u64` words for path-sensitive `definitely_uninit` snapshots.
    du_pool: Guarded<'x, CapVec<u64>>,
    if_du: Guarded<'x, CapVec<BranchDu>>,
    match_du: Guarded<'x, CapVec<BranchDu>>,
    short_du: Guarded<'x, CapVec<usize>>,
    let_else_du: Guarded<'x, CapVec<(usize, usize)>>,
    /// Parallel to `targets`: running word-wise `&=` intersection of `definitely_uninit` across
    /// `break` edges reaching `targets[i].exit` (`None` until a live `break` jumps to that target).
    target_du: Guarded<'x, CapVec<Option<Guarded<'x, CapVec<u64>>>>>,
    /// What needs drop, in declaration order, of every open drop scope.
    scope_pats: Guarded<'x, CapVec<Held>>,
    /// Per open drop scope (a fn's parameters first, then each block): where its bindings
    /// start in `scope_pats`.
    scope_marks: Guarded<'x, CapVec<u32>>,
    /// Lexical `defer` bodies registered in open drop scopes: `(scope_depth, body_expr)` where
    /// `scope_depth` is `self.scope_marks.len()` when `Expr::Defer(body)` ran. Non-decreasing in
    /// `scope_depth`, so popping entries with `depth >= target_depth` runs them in strict LIFO
    /// order (innermost scopes first, last-registered first within a scope).
    defer_scopes: Guarded<'x, CapVec<(usize, ExprId)>>,
    /// The parts matches by tests moved out of their scrutinees (walk/moves.rs).
    moves: moves::Moves<'x>,
    /// The fields of the environment of the closure being built when one holds a captured
    /// place below its binding (walk/moves/env_places.rs).
    env_places: moves::env_places::EnvPlaces<'x>,
    /// Each whole binding the closure or coroutine being built captures, bound at its
    /// capture's home ([`Walk::bind_capture_at`]): a binding of an enclosing body, which this
    /// body owns only when `own` says so (a by-value capture of an `FnOnce` body).
    captured: Guarded<'x, CapVec<PatId>>,
    /// The closure or `async` block whose body is being built (`None` for a fn body or drop glue);
    /// patterns bound inside it are marked via `PAT_BODY_BOUND` in `pat_state.flags`.
    owner_expr: Option<ExprId>,
    /// `Some` while a coroutine's body is built (coroutine.rs `run_coroutine`).
    co: Option<coroutine::Co>,
    /// `Some` while a one-shot lexical `.do` machine body is built (coroutine.rs `run_do_machine`).
    do_co: Option<coroutine::DoCo>,
    /// `true` while emitting a coroutine cancel block (refuses nested `.do` suspension).
    in_cancel: bool,
    /// `Some` while a coroutine's body is built into a state laid from types: the flow's table
    /// of identities and what the walk named (walk/state_names.rs; ASYNC.md P8).
    names: Option<state_names::Names<'x>>,
    /// While a landing block's drops are built (walk/unwind.rs): their calls are plain.
    cleanup: bool,
    /// Whether the body may not unwind (walk/nounwind.rs `mark_nounwind`).
    nounwind: bool,
    /// The body's one `terminate` landing block, once a call needed it (walk/nounwind.rs).
    terminate: Option<Block>,
    /// The drops a ladder's landing built now owes after the current step, performed last
    /// pushed first (walk/unwind_ladder.rs).
    owed: Guarded<'x, CapVec<unwind_ladder::DropStep>>,
    /// Where a drop call made now goes (walk/unwind_ladder.rs `drop_call`).
    rung: unwind_ladder::Rung,
    /// Suffix-DAG cleanup sharing cache for unwind landing pads and chains (walk/unwind_share.rs).
    cleanup_share: unwind_share::CleanupShare<'x>,
    /// What the body was given of its caller's place (walk/track_caller.rs).
    track: track_caller::Track,
    /// Active hidden `*const PolyWitness` parameters `(bound, ssa_value)` while building a 1×
    /// witness-parameterized generic body (`build_witness_body`); empty for all other builds.
    witness_params: Guarded<'x, CapVec<(crate::vtable::PolyWitnessBound, Value)>>,
    /// Witness bounds declared for the current `build_witness_body` (populated before signature
    /// lowering so `repr`/`pass`/`needs_drop` can recognize `WitnessByVal` params before `entry`).
    witness_bounds_spec: Guarded<'x, CapVec<crate::vtable::PolyWitnessBound>>,
}

fn unsupported(expr: ExprId, what: &'static str) -> BuildError {
    BuildError::Unsupported { expr, what }
}

fn malformed(what: &'static str) -> BuildError {
    BuildError::Malformed { what }
}

/// Unwinding permission is separate from the machine signature of a C-family pointer.
fn pointer_abi(abi: blaze_typeck::Abi) -> Option<Abi> {
    match abi {
        blaze_typeck::Abi::Rust
        | blaze_typeck::Abi::RustCold
        | blaze_typeck::Abi::RustPreserveNone
        | blaze_typeck::Abi::RustTail => Some(Abi::Rust),
        blaze_typeck::Abi::C | blaze_typeck::Abi::CUnwind => Some(Abi::C),
        blaze_typeck::Abi::RustCall => Some(Abi::RustCall),
        _ => None,
    }
}

fn int_ty(i: IntTy) -> Result<Ty, TyErr> {
    Ok(match i {
        IntTy::I8 => Ty::I8,
        IntTy::I16 => Ty::I16,
        IntTy::I32 => Ty::I32,
        IntTy::I64 | IntTy::Isize => Ty::I64,
        IntTy::I128 => Ty::I128,
    })
}

fn uint_ty(u: UintTy) -> Result<Ty, TyErr> {
    Ok(match u {
        UintTy::U8 => Ty::I8,
        UintTy::U16 => Ty::I16,
        UintTy::U32 => Ty::I32,
        UintTy::U64 | UintTy::Usize => Ty::I64,
        UintTy::U128 => Ty::I128,
    })
}

fn align_up(at: u32, align: u8) -> Option<u32> {
    let a = 1u32 << align;
    at.checked_add(a - 1).map(|it| it & !(a - 1))
}

fn mask(value: u128, bits: u32) -> u128 {
    if bits >= 128 { value } else { value & ((1u128 << bits) - 1) }
}

/// The integer types of 1, 2, 4 and 8 bytes, by log2 of the size.
const WIDTHS: [Ty; 4] = [Ty::I8, Ty::I16, Ty::I32, Ty::I64];


/// What a call calls.
#[derive(Clone, Copy)]
enum Callee {
    Direct(RefId),
    /// A fn pointer's value.
    Pointer(Value),
}

/// What a build makes of a fn.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Kind {
    /// Its written body.
    Body,
    /// The drop glue of its one type argument (`drop_in_place`'s instance).
    DropGlue,
    /// The instance of trait method `FnTrait` at the closure at this expression (closure.rs):
    /// its body when the trait is the closure's kind, else a thin entry over the body; the
    /// body view's root and parameters are the closure's.
    Closure(ExprId, crate::FnTrait),
    /// Standalone monomorphic helper for outlined region `region_index` of a generic body
    /// (walk/mono_outline.rs), built with zero generic arguments (`subst.args = &[]`).
    MonoOutline(u32),
}

pub(crate) fn build<A: Allocator + Copy>(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    sig: &FnSig<'_>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    kind: Kind,
    alloc: A,
) -> Result<Built<A>, BuildError> {
    with_brand(|brand| {
        let erased = blaze_own::Erased::new(alloc);
        let balloc = BrandedAlloc::new(alloc, brand);
        let mut w = LinearGuard::new(
            Walk::new(body, checked, subst, adts, alloc, erased.handle(), &balloc),
            move |w| w.free(&balloc),
        );
        match kind {
            Kind::Body => {
                w.scan_flags()?;
                w.run(sig, kind)?;
            }
            Kind::DropGlue => w.run(sig, kind)?,
            Kind::Closure(closure, which) => {
                w.scan_flags()?;
                w.run_closure(closure, which)?;
            }
            Kind::MonoOutline(region_index) => {
                w.run_mono_outline(sig, region_index)?;
            }
        }
        LinearGuard::dismiss(w).into_built(&balloc)
    })
}

/// Builds the 1× witness-parameterized generic body of `body` taking `bounds.len()` hidden
/// trailing `*const PolyWitness` parameters (`subst.args` must hold `OpaqueThin` at every
/// witness-erased parameter index).
pub(crate) fn build_witness_body<A: Allocator + Copy>(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    sig: &FnSig<'_>,
    bounds: &[crate::vtable::PolyWitnessBound],
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
) -> Result<Built<A>, BuildError> {
    with_brand(|brand| {
        let erased = blaze_own::Erased::new(alloc);
        let balloc = BrandedAlloc::new(alloc, brand);
        let mut w = LinearGuard::new(
            Walk::new(body, checked, subst, adts, alloc, erased.handle(), &balloc),
            move |w| w.free(&balloc),
        );
        w.scan_flags()?;
        w.run_witness_body(sig, bounds)?;
        LinearGuard::dismiss(w).into_built(&balloc)
    })
}

/// One `unreachable` a walk wrote to end a construct: its instruction, kind, site and subject
/// (the enum an enum copy's switch read the discriminant of).
type TrapMark = (u32, TrapKind, Option<(u128, u32)>, Option<Subject>);

impl<'id, A: Allocator + Copy> Walk<'_, '_, '_, 'id, A> {
    /// An `unreachable` ending the construct of `kind` at expression `at`, and its row of the
    /// trap table: its site is `at`'s first byte from its item's (`Adts::caller_site`, for one
    /// in a macro's expansion its outermost call's; rule 71), `None` when the world does not
    /// say or there is no expression.
    pub(crate) fn unreachable_of(&mut self, kind: TrapKind, at: Option<ExprId>) {
        let inst = self.b.unreachable_inst();
        self.mark_trap(inst.0, kind, at, None);
    }

    /// [`Walk::unreachable_of`] for the no-variant arm of an enum copy's switch on the
    /// discriminant of enum layout `id`: its row also names the enum and its discriminants as
    /// the switch compares them ([`Walk::subject_of`]).
    fn unreachable_of_enum(&mut self, id: LayoutId, len: u32, at: Option<ExprId>) -> Result<(), BuildError> {
        let subject = self.subject_of(id, len)?;
        let inst = self.b.unreachable_inst();
        self.mark_trap(inst.0, TrapKind::Discriminant, at, subject);
        Ok(())
    }

    /// The enum of layout `id` as a trap row names it: its item and the first discriminants of
    /// the `len` variants the copy's switch compares (`discriminant_case`, the same values).
    /// `None` when its type is no ADT (an enum layout of another type has no item to name).
    fn subject_of(&self, id: LayoutId, len: u32) -> Result<Option<Subject>, BuildError> {
        let Ok(PNode::Adt(item, _)) = self.ground_node(self.ls.get(id).ty) else { return Ok(None) };
        let mut discriminants = [0u64; SUBJECT_SHOWN];
        for (v, d) in discriminants.iter_mut().enumerate().take(len as usize) {
            *d = self.discriminant_case(id, v as u32)? as u64;
        }
        Ok(Some(Subject { item: item.0, count: len, discriminants }))
    }

    /// [`Walk::unreachable_of`] for the `unreachable` just written by another lowering (the
    /// intrinsic's, intrinsics.rs): the function's last instruction must be it.
    pub(crate) fn mark_last_unreachable(&mut self, kind: TrapKind, at: Option<ExprId>) -> Result<(), BuildError> {
        let ops = &self.b.func().ops;
        let last = ops.len().checked_sub(1).filter(|&i| ops[i] == Op::Unreachable as u8);
        let inst = last.ok_or(malformed("a diverging lowering that did not end in `unreachable` (a build bug)"))?;
        self.mark_trap(inst as u32, kind, at, None);
        Ok(())
    }

    fn mark_trap(&mut self, inst: u32, kind: TrapKind, at: Option<ExprId>, subject: Option<Subject>) {
        let site = at.and_then(|e| self.adts.expr_site(self.body.owner, e)).map(|offset| (self.body.owner.0, offset));
        with alloc = self.cap_alloc {
            self.trap_marks.0.push((inst, kind, site, subject));
        }
    }

    /// Consumes the walk and frees its linear SoA slabs (`pat_state`, `expr_state`).
    #[blaze::consumes]
    pub(crate) fn free(self, balloc: &BrandedAlloc<'id, A>) {
        let Walk { pat_state, expr_state, .. } = self;
        let _g = LinearGuard::new(expr_state, |e| e.free(balloc));
        pat_state.free(balloc);
    }

    /// The walk's function, finished and verified, with its tables: every walk ends here.
    #[blaze::consumes]
    pub(crate) fn into_built(self, balloc: &BrandedAlloc<'id, A>) -> Result<Built<A>, BuildError> {
        let Walk { b, refs, statics, thread_locals, vtables, trap_marks, alloc, copy_insts, pat_state, expr_state, .. } = self;
        {
            let _g = LinearGuard::new(expr_state, |e| e.free(balloc));
            pat_state.free(balloc);
        }
        let func = b.finish().map_err(|error| match error {
            blaze_lir::BuildError::Verify(v) => BuildError::Verify(v),
            other => BuildError::Lir(other),
        })?;
        let traps = trap_sources(&func, &trap_marks.0, alloc)?;
        // The one verification of the walk's function: its proof travels in `Built` to the
        // emitter, which takes it and checks nothing again (D163).
        let func = blaze_lir::VerifiedFunc::new(func).map_err(BuildError::Verify)?;
        Ok(Built { func, refs, statics, thread_locals, vtables, traps, copy_insts })
    }
}

impl<'a, 'id, A: Allocator + Copy> DropWith<&'a BrandedAlloc<'id, A>> for Walk<'_, '_, '_, 'id, A> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// The walk's marks as the trap table: each `unreachable`'s ordinal among the function's
/// `unreachable` instructions in layout order (what the emitter counts them by).
fn trap_sources<A: Allocator + Copy>(func: &blaze_lir::Func<A>, marks: &[TrapMark], alloc: A) -> Result<Vec<TrapSource, A>, BuildError> {
    let unreachable = Op::Unreachable as u8;
    let mut out = Vec::with_capacity_in(marks.len(), alloc);
    let (mut ordinal, mut next) = (0u32, 0usize);
    for &(inst, kind, site, subject) in marks {
        let at = inst as usize;
        if at < next || func.ops.get(at) != Some(&unreachable) {
            return Err(BuildError::Malformed { what: "a trap mark that is not the function's next `unreachable`" });
        }
        ordinal += func.ops[next..at].iter().filter(|&&op| op == unreachable).count() as u32;
        out.push(TrapSource { ordinal, kind, site, subject });
        ordinal += 1;
        next = at + 1;
    }
    Ok(out)
}

/// An unsizing adjustment's types: the pointer before and after, its pointee before and after.
#[derive(Clone, Copy)]
struct UnsizeEnds {
    from: PTy,
    to: PTy,
}

/// A dynamic call's vtable slot: the principal trait, the slot index (after the header), and
/// whether the slot holds a by-value `self` `VTableShim` (`MethodDispatch::ByValueShim`).
#[derive(Clone, Copy)]
struct DynSlot {
    principal: ItemKey,
    slot: u32,
    by_value: bool,
}

/// What the instance `subst` names of `body` reads of trait shapes, in expression order: the
/// part of its record's key the world's trait facts give ([`crate::vtable::record_key`]). Walks
/// the checked body's calls and unsizings without building code.
pub(crate) fn object_reads<A: Allocator + Copy>(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
) -> Result<Vec<ObjectRead, A>, BuildError> {
    let mut out = Vec::new_in(alloc);
    with_brand(|brand| {
        let erased = blaze_own::Erased::new(alloc);
        let balloc = BrandedAlloc::new(alloc, brand);
        let mut w = LinearGuard::new(
            Walk::new(body, checked, subst, adts, alloc, erased.handle(), &balloc),
            move |w| w.free(&balloc),
        );
        w.object_reads(&mut out)?;
        Ok(out)
    })
}

impl<'x, 'c, 't, 'id, A: Allocator + Copy> Walk<'x, 'c, 't, 'id, A> {
    fn new(
        body: &'x BodyView<'x>,
        checked: &'x Checked<'c>,
        subst: &'x mut Subst<'_, 't>,
        adts: &'x dyn Adts,
        alloc: A,
        cap_alloc: Alloc<'x>,
        balloc: &BrandedAlloc<'id, A>,
    ) -> Self {
    let grounded = with alloc = cap_alloc {
        guard(CapVec::from_elem(UNGROUNDED, checked.types.len()), cap_alloc)
    };
    let mut expr_state = LinearGuard::new(
        ExprStateSoa::from_elem_in(
            balloc,
            ExprStateRow { parent: NO_EXPR, temp_here: temps::NOT_SCOPE, flags: 0 },
            body.exprs.len(),
        ),
        |e| e.free(balloc),
    );
    for e in body.exprs {
        if let Expr::Break { target, .. } = *e
            && let Some(Expr::Block { .. }) = body.exprs.get(target.ix())
            && let Some(flag) = expr_state.flags_mut().get_mut(target.ix())
        {
            *flag |= EXPR_BREAK_TARGET;
        }
    }
    let pat_state = LinearGuard::new(
        PatStateSoa::from_elem_in(
            balloc,
            PatStateRow { slot: None, owned: LocalOwn::None, ssa: None, flags: 0 },
            body.pats.len(),
        ),
        |p| p.free(balloc),
    );
    let du_words = body.pats.len().div_ceil(64);
    let definitely_uninit = with alloc = cap_alloc {
        guard(CapVec::from_elem(0u64, du_words), cap_alloc)
    };
    Walk {
        body,
        checked,
        types: checked.types.view(),
        args: subst.args,
        ground: &mut *subst.ground,
        scratch: subst.scratch,
        cap_alloc,
        grounded,
        adts,
        alloc,
        b: Builder::new_in(PTR_BITS, alloc),
        refs: Vec::new_in(alloc),
        statics: Vec::new_in(alloc),
        thread_locals: Vec::new_in(alloc),
        vtables: Vec::new_in(alloc),
        trap_marks: guard(CapVec::new(), cap_alloc),
        copy_insts: 0,
        task_at: None,
        ls: Layouts::new_in(alloc),
        layouts: guard(CapVec::new(), cap_alloc),
        layout_fields: guard(CapVec::new(), cap_alloc),
        layout_field_tys: guard(CapVec::new(), cap_alloc),
        layout_variants: guard(CapVec::new(), cap_alloc),
        unsized_tails: guard(CapVec::new(), cap_alloc),
        pat_state: LinearGuard::dismiss(pat_state),
        dest_slots: guard(CapVec::new(), cap_alloc),
        reached: guard(CapVec::new(), cap_alloc),
        live: true,
        is_naked: false,
        expr_state: LinearGuard::dismiss(expr_state),
        expr_parent_scanned: false,
        mono_plan: None,
        work: guard(CapVec::new(), cap_alloc),
        vals: guard(CapVec::new(), cap_alloc),
        val_tys: guard(CapVec::new(), cap_alloc),
        lit_parts: guard(CapVec::new(), cap_alloc),
        targets: guard(CapVec::new(), cap_alloc),
        matches: guard(CapVec::new(), cap_alloc),
        arm_blocks: guard(CapVec::new(), cap_alloc),
        ret: Repr::None,
        ret_pass: Pass::Ignore,
        sret: None,
        ref_params: guard(CapVec::new(), cap_alloc),
        temp_marks: guard(CapVec::new(), cap_alloc),
        let_else_held: guard(CapVec::new(), cap_alloc),
        temp_scopes: guard(CapVec::new(), cap_alloc),
        temp_slots: guard(CapVec::new(), cap_alloc),
        scope_slots: guard(CapVec::new(), cap_alloc),
        ext_flags: guard(CapVec::new(), cap_alloc),
        super_temps: guard(CapVec::new(), cap_alloc),
        definitely_uninit,
        du_pool: guard(CapVec::new(), cap_alloc),
        if_du: guard(CapVec::new(), cap_alloc),
        match_du: guard(CapVec::new(), cap_alloc),
        short_du: guard(CapVec::new(), cap_alloc),
        let_else_du: guard(CapVec::new(), cap_alloc),
        target_du: guard(CapVec::new(), cap_alloc),
        scope_pats: guard(CapVec::new(), cap_alloc),
        scope_marks: guard(CapVec::new(), cap_alloc),
        defer_scopes: guard(CapVec::new(), cap_alloc),
        moves: moves::Moves::new_in(cap_alloc),
        env_places: moves::env_places::EnvPlaces::new_in(cap_alloc),
        captured: guard(CapVec::new(), cap_alloc),
        owner_expr: None,
        co: None,
        do_co: None,
        in_cancel: false,
        names: None,
        cleanup: false,
        nounwind: false,
        terminate: None,
        owed: guard(CapVec::new(), cap_alloc),
        rung: unwind_ladder::Rung::Off,
        cleanup_share: unwind_share::CleanupShare::new_in(cap_alloc),
        track: track_caller::Track::No,
        witness_params: guard(CapVec::new(), cap_alloc),
        witness_bounds_spec: guard(CapVec::new(), cap_alloc),
    }
    }

    /// Pushes onto `out` each [`ObjectRead`] of the body, in expression order: a dynamic call's
    /// (principal, method, slot), then the expression's upcasts off the first supertrait chain
    /// (or along it). The same facts `call` and `unsize` read, asked before the build.
    fn object_reads(&mut self, out: &mut Vec<ObjectRead, A>) -> Result<(), BuildError> {
        for i in 0..self.body.exprs.len() {
            let e = ExprId(u32::try_from(i).map_err(|_| malformed("an expression index past u32"))?);
            let instance = match self.expr(e)? {
                Expr::Call { callee, .. } => {
                    let t = self.adjusted_ty(callee)?;
                    match self.node_at(callee, t)? {
                        PNode::FnDef(item, args) => Some(Instance { item, args }),
                        _ if self.checked.callees.column::<0>().contains(&e) => Some(self.method_callee(e)?),
                        _ => None,
                    }
                }
                Expr::MethodCall { .. } => Some(self.method_callee(e)?),
                _ => None,
            };
            if let Some(instance) = instance
                && let Some(DynSlot { principal, slot, .. }) = self.dyn_slot(e, instance)?
            {
                out.push(ObjectRead::Call { principal, method: instance.item, slot });
            }
            let rows = self.adjust_rows(e);
            for n in 0..rows.len() {
                match self.checked.adjusts.column::<1>().get(rows.start + n).copied() {
                    Some(AdjustKind::Deref { overloaded: Some(m) }) => {
                        let self_t = self.ty_before(e, n)?;
                        let g_self = self.ground_ty(self_t).map_err(|error| Self::ty_err(e, error))?;
                        if !matches!(self.ground_node(g_self).map_err(|error| Self::ty_err(e, error))?, PNode::Dynamic(_)) {
                            continue;
                        }
                        let Some(item) = self.adts.deref_fn(m) else {
                            continue;
                        };
                        let args = self.ground.intern_list(&[g_self]).map_err(|_| malformed("the ground table is full"))?;
                        if let Some(DynSlot { principal, slot, .. }) = self.dyn_slot(e, Instance { item, args })? {
                            out.push(ObjectRead::Call { principal, method: item, slot });
                        }
                    }
                    Some(AdjustKind::Unsize) => {
                        let UnsizeEnds { from, to, .. } = self.unsize_ends(e, n)?;
                        let node = |w: &Self, t: PTy| w.ground_node(t).map_err(|error| Self::ty_err(e, error));
                        if !matches!((node(self, from)?, node(self, to)?), (PNode::Dynamic(_), PNode::Dynamic(_))) {
                            continue;
                        }
                        let (Some((a, _)), Some((b, _))) = (self.principal(e, from)?, self.principal(e, to)?) else {
                            continue;
                        };
                        if a == b {
                            continue;
                        }
                        let shape = crate::vtable::Shape::of(a, |t| self.adts.object_trait(t), self.scratch)
                            .map_err(|error| BuildError::Vtable { at: Some(e), error })?;
                        let slot = match shape.upcast(b) {
                            Some(crate::vtable::Upcast::Prefix) => None,
                            Some(crate::vtable::Upcast::Load(slot)) => Some(slot),
                            None => return Err(malformed("an upcast to a trait that is not a supertrait")),
                        };
                        out.push(ObjectRead::Upcast { from: a, to: b, slot });
                    }
                    _ => continue,
                }
            }
        }
        Ok(())
    }
}

impl<'x, 'c, 't, A: Allocator + Copy> Walk<'x, 'c, 't, '_, A> {
    // Types.

    /// `t` of table `from` (a signature's, a struct's), grounded at the instance's arguments.
    fn ground_in(&mut self, from: PTys<'_>, t: PTy) -> Result<PTy, TyErr> {
        crate::instance::ground(from, t, self.args, self.ground, self.scratch, self.adts.facts()).map_err(ground_err)
    }

    /// Type `t` of the record, grounded at the instance's arguments, once per type.
    fn ground_ty(&mut self, t: PTy) -> Result<PTy, TyErr> {
        let at = t.0 as usize;
        let found = *self.grounded.0.get(at).ok_or(TyErr::Malformed("a type past its table"))?;
        if found != UNGROUNDED {
            return Ok(found);
        }
        let types = self.types;
        // An `async` block of this body, still named by its expression: its identity here
        // (coroutine.rs `own_block`), at the top or inside another type (a callee's `Fut`
        // argument, a closure returning the block); every other node as `ground` maps it.
        let g = match coroutine::own_block(types, t) {
            Some(block) => self.own_coroutine_ty(block)?,
            None => crate::instance::ground_own(types, t, self.args, self.body, self.ground, self.scratch, self.adts.facts()).map_err(ground_err)?,
        };
        self.grounded.0[at] = g;
        Ok(g)
    }

    /// The node of ground type `g`.
    fn ground_node(&self, g: PTy) -> Result<PNode, TyErr> {
        self.ground.view().node(g).map_err(|_| TyErr::Malformed("a type past the ground table"))
    }

    /// The value of ground array length `n` (a `ConstValue` once grounded).
    fn ground_len(&self, n: PTy) -> Result<u64, TyErr> {
        self.ground.view().value_u64(n).ok_or(TyErr::Malformed("an array length that is not a value"))
    }

    /// The ground node of record type `t`, met at `e`.
    fn node_at(&mut self, e: ExprId, t: PTy) -> Result<PNode, BuildError> {
        let g = self.ground_ty(t).map_err(|error| Self::ty_err(e, error))?;
        self.ground_node(g).map_err(|error| Self::ty_err(e, error))
    }

    fn find_layout(&self, ty: PTy) -> Option<u32> {
        self.layouts.0.iter().position(|l| l.ty == ty).map(|it| it as u32)
    }

    fn pattern_base(&self, mut g: PTy) -> Result<PTy, TyErr> {
        for _ in 0..=self.ground.view().len() {
            match self.ground_node(g)? {
                PNode::Pat(base, _) => g = base,
                _ => return Ok(g),
            }
        }
        Err(TyErr::Malformed("a cycle in the base types of a pattern type"))
    }

    /// How ground type `g` is held.
    fn repr(&mut self, mut g: PTy) -> Result<Repr, TyErr> {
        let node = loop {
            g = self.pattern_base(g)?;
            match self.ground_node(g)? {
                PNode::Union(l) if l.len == 1 => {
                    let only = self
                        .ground
                        .view()
                        .list(l)
                        .ok()
                        .and_then(|xs| xs.first().copied())
                        .ok_or(TyErr::Malformed("a union list past the ground table"))?;
                    if only.0 >= g.0 {
                        return Err(TyErr::Malformed("a cycle in a single-member union"));
                    }
                    g = only;
                }
                other => break other,
            }
        };
        Ok(match node {
            PNode::Pat(..) => return Err(TyErr::Malformed("a pattern type still wrapped after finding its base")),
            PNode::Bool => Repr::Bool,
            PNode::Int(i) => Repr::Int { ty: int_ty(i)?, signed: true },
            PNode::Uint(u) => Repr::Int { ty: uint_ty(u)?, signed: false },
            PNode::Never | PNode::FnDef(..) => Repr::None,
            PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) if l.len == 0 => Repr::None,
            PNode::Future(..) => {
                return Err(TyErr::Unsupported(
                    "an async block's future named by its expression in a ground type (only its identity, `PNode::Coroutine`, crosses a body: coroutine.rs)",
                ));
            }
            // A closure: a struct of one field, its environment (closure.rs). A coroutine: its
            // state, whose first bytes are its upvars (coroutine.rs).
            PNode::Adt(..) | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_) | PNode::Array(..) | PNode::Closure { .. } | PNode::Coroutine { .. } => {
                let l = self.layout(g)?;
                // An unsized tail's struct is only ever behind a pointer (walk/unsized_tail.rs).
                if self.has_unsized_tail(l) {
                    return Err(TyErr::Unsupported(unsized_tail::UNSIZED_BY_VALUE));
                }
                // No bytes and no destructor to hand an address to: no value. A zero-sized
                // type that is `placed` (it, or a part of it, has drop glue) stays an aggregate.
                let row = &self.layouts.0[l as usize];
                if row.size == 0 && !row.placed { Repr::None } else { Repr::Agg(l) }
            }
            // A wide pointer (lib.rs, "Wide pointers") when its pointee is unsized, by `ls`.
            PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..) => {
                if self.is_agg(g)? {
                    Repr::Agg(self.layout(g)?)
                } else {
                    Repr::Ptr
                }
            }
            // A fn pointer is the code's address (lib.rs, "Fn pointers").
            PNode::FnPtr(..) => Repr::Ptr,
            // strs.rs: "`char` ... has the same size and alignment as `u32`" (the Reference).
            PNode::Char => Repr::Int { ty: Ty::I32, signed: false },
            PNode::Float(f) => numbers::float_repr(f)?,
            PNode::Str => return Err(TyErr::Unsupported("str")),
            PNode::Slice(_) => return Err(TyErr::Unsupported("a slice")),
            PNode::Dynamic(_) => return Err(TyErr::Unsupported("a trait object (`dyn`)")),
            // Unsized with no metadata: only ever behind a (thin) pointer, except Phase 3
            // by-value witness-erased generic parameters (`Shape::WitnessByVal`).
            PNode::Foreign(key) => {
                if let Some(param_index) = crate::vtable::witness_byval_param_index(key)
                    && self.has_witness_bound_for(param_index)
                {
                    Repr::Agg(self.witness_byval_layout(g, param_index))
                } else {
                    return Err(TyErr::Malformed("an extern type held by value: it has no size"));
                }
            }
            PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_) => {
                return Err(TyErr::Malformed("a trait object's predicate row as a type"));
            }
            PNode::Param(_) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error => {
                return Err(TyErr::Malformed("a type the ground table does not hold"));
            }
            PNode::ConstValue { .. } | PNode::ConstParam(_) => {
                return Err(TyErr::Malformed("a const generic argument where a value's type is"));
            }
        })
    }

    /// Size and log2 alignment.
    fn size_align(&self, repr: Repr) -> (u32, u8) {
        match repr {
            Repr::None => (0, 0),
            Repr::Bool => (1, 0),
            Repr::Ptr => (PTR_BITS / 8, 3),
            // "Type layout": each primitive's alignment is its size on this target (`u128` and
            // `i128` 16 since the 1.77 toolchains, `f64` 8).
            Repr::Int { ty, .. } | Repr::Float(ty) => {
                let bytes = ty.bits(PTR_BITS) / 8;
                (bytes, bytes.trailing_zeros() as u8)
            }
            Repr::Agg(l) => {
                let l = &self.layouts.0[l as usize];
                (l.size, l.align)
            }
        }
    }

    /// How many scalars a copy of `repr` moves.
    fn leaves(&self, repr: Repr) -> u64 {
        match repr {
            Repr::None => 0,
            Repr::Agg(l) => self.layouts.0[l as usize].leaves,
            Repr::Int { .. } | Repr::Float(_) | Repr::Bool | Repr::Ptr => 1,
        }
    }

    /// Ground type `g`'s layout in `ls`, the one layout (rule 30).
    fn ls_of(&mut self, g: PTy) -> Result<LayoutId, TyErr> {
        let adts = self.adts;
        let mut cx = LayoutCx { ground: &mut *self.ground, facts: adts.facts(), scratch: self.scratch };
        self.ls.of(g, &mut cx).map_err(layout_err)
    }

    /// Whether ground type `g` is laid out as an aggregate: an ADT, an array, a non-empty
    /// tuple, or a wide pointer (a pointer `ls` lays out as an address and a length).
    fn is_agg(&mut self, mut g: PTy) -> Result<bool, TyErr> {
        let node = loop {
            match self.ground_node(g)? {
                PNode::Union(l) if l.len == 1 => {
                    let only = self
                        .ground
                        .view()
                        .list(l)
                        .ok()
                        .and_then(|xs| xs.first().copied())
                        .ok_or(TyErr::Malformed("a union list past the ground table"))?;
                    if only.0 >= g.0 {
                        return Err(TyErr::Malformed("a cycle in a single-member union"));
                    }
                    g = only;
                }
                other => break other,
            }
        };
        Ok(match node {
            // A coroutine's state holds its tag at least (coroutine.rs).
            PNode::Adt(..) | PNode::Array(..) | PNode::Coroutine { .. } => true,
            PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) => l.len > 0,
            // Its environment is a tuple: an aggregate when it captures something.
            PNode::Closure { .. } => {
                let env = self.closure_parts(g)?.env;
                match self.ground_node(env)? {
                    PNode::Tuple(l) => l.len > 0,
                    _ => return Err(TyErr::Malformed("a closure's environment that is not a tuple")),
                }
            }
            PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..) => {
                let id = self.ls_of(g)?;
                self.ls.get(id).pair.is_some()
            }
            PNode::Foreign(key) => {
                crate::vtable::witness_byval_param_index(key).is_some_and(|p| self.has_witness_bound_for(p))
            }
            _ => false,
        })
    }

    /// The layout of an enum variant `variant` of enum layout `l`: its fields' range of
    /// `layout_fields`, and the enum's layout in `ls` (whose `tag_write` makes the variant). A
    /// struct or tuple is its own variant 0, with no tag.
    pub(super) fn variant_rows(&self, l: u32, variant: u32) -> Result<(u32, u32, Option<LayoutId>), BuildError> {
        match self.layouts.0[l as usize].shape {
            Shape::Fields { first, len } if variant == 0 => Ok((first, len, None)),
            Shape::Enum { id, first, len } if variant < len => {
                let (f, n) = self.layout_variants.0[(first + variant) as usize];
                Ok((f, n, Some(id)))
            }
            Shape::WitnessSinglePayloadEnum { first, .. } | Shape::WitnessMultiPayloadEnum { first, .. } if variant < 2 => {
                let (f, n) = self.layout_variants.0[(first + variant) as usize];
                Ok((f, n, None))
            }
            _ => Err(malformed("a variant past its type's variants")),
        }
    }

    /// Field `j` (by DECLARATION index) of variant `variant` of layout `l`: its offset, its row
    /// in `layout_fields` and the enum's id when `l` is an enum. The one lookup of a field by
    /// index. THE PROMISE it rests on, checked here on every lookup: `layout` pushes the rows
    /// in declaration order (`for (j, ..) in parts.iter().enumerate()`), each at `ls`'s offset
    /// for index `j` (a `repr(Rust)` aggregate's OFFSETS are reordered by alignment, never its
    /// rows), so the row is `first + j` and carries the declared field's name: an ADT's field
    /// `j` of that variant, and `Name(j)` for a tuple, a closure's environment, a coroutine's
    /// one field and a wide pointer's two words. A row of another name is
    /// [`BuildError::FieldOrder`], never an offset read from the wrong field.
    fn decl_field(&self, l: u32, variant: u32, j: u32) -> Result<(u32, u32, Option<LayoutId>), BuildError> {
        let (first, len, id) = self.variant_rows(l, variant)?;
        if j >= len {
            return Err(malformed("a field past its aggregate's fields"));
        }
        let row = first + j;
        let &(found, off, _) = self.layout_fields.0.get(row as usize).ok_or(malformed("a layout's fields past their table"))?;
        let node = self.ground.view().node(self.layouts.0[l as usize].ty).map_err(|_| malformed("a layout's type past the ground table"))?;
        let declared = match node {
            PNode::Adt(k, _) => {
                let adt = self.adts.adt(k).ok_or(BuildError::NoAdt { adt: k })?;
                let v = adt.variants.get(variant as usize).ok_or(malformed("a variant past its ADT's variants"))?;
                let fields = adt.fields.get(v.fields.range()).ok_or(malformed("an ADT's fields past their column"))?;
                fields.get(j as usize).ok_or(malformed("a field past its ADT's fields"))?.name
            }
            PNode::Record(schema, _) => {
                let idx = usize::try_from(j).ok();
                self.ground
                    .view()
                    .record_names(schema)
                    .or_else(|| self.checked.types.view().record_names(schema))
                    .and_then(|ns| idx.and_then(|i| ns.get(i).copied()))
                    .unwrap_or(Name(u64::from(j)))
            }
            _ => Name(u64::from(j)),
        };
        if found != declared {
            return Err(BuildError::FieldOrder { ty: node, field: j, found });
        }
        Ok((off, row, id))
    }

    /// Makes variant `variant` of the enum of layout `id` at `at`: stores what `ls.tag_write`
    /// says (nothing for a struct, an enum of one present variant, or a niche encoding's
    /// untagged variant, whose own fields hold valid values there).
    pub(super) fn write_tag(&mut self, id: Option<LayoutId>, variant: u32, at: (Value, i32)) {
        if id.is_some_and(|id| self.ls.is_tbi_ptr_variant(id, variant)) {
            // The payload store initializes the whole word.
            return;
        }
        let Some(w) = id.and_then(|id| self.ls.tag_write(id, variant)) else { return };
        let v = match w.scalar.prim {
            // A pointer niche: null, or an address that is no allocation's.
            Prim::Ptr if w.value == 0 => self.b.null(),
            Prim::Ptr => {
                let x = self.b.iconst(Ty::I64, w.value);
                self.b.convert(Op::FromExposed, Flags::NONE, Ty::PTR, x)
            }
            p => self.b.iconst(prim_ty(p), w.value),
        };
        let attrs = MemAttrs::aligned(w.scalar.prim.align());
        self.b.store(Flags::NONE, v, at.0, at.1 + w.offset as i32, attrs);
    }

    fn tbi_field(&self, id: Option<LayoutId>, variant: u32, repr: Repr) -> bool {
        self.size_align(repr).0 != 0 && id.is_some_and(|id| self.ls.is_tbi_ptr_variant(id, variant))
    }

    fn store_variant_field(
        &mut self, id: Option<LayoutId>, variant: u32, v: V, repr: Repr, at: (Value, i32),
    ) -> Result<(), BuildError> {
        if !self.tbi_field(id, variant, repr) {
            return self.store(v, repr, at);
        }
        let ptr = match repr {
            Repr::Agg(_) => {
                let src = self.place(v, repr)?;
                self.b.load(Ty::I64, Flags::NONE, src.0, src.1, MemAttrs::aligned(3))
            }
            _ => self.scalar(v, Ty::PTR)?,
        };
        let bits = crate::intrinsics::pack_tbi_ptr(&mut self.b, ptr, variant);
        self.b.store(Flags::NONE, bits, at.0, at.1, MemAttrs::aligned(3));
        Ok(())
    }

    fn load_tbi_field(&mut self, at: (Value, i32)) -> Value {
        let bits = self.b.load(Ty::I64, Flags::NONE, at.0, at.1, MemAttrs::aligned(3));
        crate::intrinsics::strip_tbi_ptr(&mut self.b, bits)
    }

    fn canonical_tbi_field(&mut self, repr: Repr, at: (Value, i32)) -> (Value, i32) {
        let ptr = self.load_tbi_field(at);
        let to = self.temp(repr);
        self.b.store(Flags::NONE, ptr, to.0, to.1, MemAttrs::aligned(3));
        to
    }

    fn canonical_variant_field(&mut self, id: Option<LayoutId>, variant: u32, repr: Repr, at: (Value, i32)) -> (Value, i32) {
        if self.tbi_field(id, variant, repr) { self.canonical_tbi_field(repr, at) } else { at }
    }

    fn load_variant_field(&mut self, id: Option<LayoutId>, variant: u32, repr: Repr, at: (Value, i32)) -> V {
        if self.tbi_field(id, variant, repr) {
            match repr {
                Repr::Agg(_) => {
                    let (p, off) = self.canonical_tbi_field(repr, at);
                    V::Place(p, off)
                }
                _ => V::Scalar(self.load_tbi_field(at)),
            }
        } else {
            self.load(repr, at)
        }
    }

    /// The discriminant of the enum of layout `id` at `at`, as an `i64` (the tag decoded by
    /// the shared decoder, `intrinsics::read_discriminant`).
    fn read_discriminant(&mut self, id: LayoutId, at: (Value, i32)) -> Result<Value, BuildError> {
        crate::intrinsics::read_discriminant(&mut self.b, &self.ls, id, Some(at), Ty::I64)
            .ok_or(malformed("an enum's tag past an `i32` offset"))
    }

    /// The value a `switch` on `read_discriminant` matches for variant `v` of enum layout `id`.
    fn discriminant_case(&self, id: LayoutId, v: u32) -> Result<u128, BuildError> {
        let d = self.ls.discriminant(id, v).ok_or(malformed("a variant past its enum's discriminants"))?;
        Ok(mask(d as u128, 64))
    }

    /// The layout of ground aggregate type `g` (a struct, a tuple, an array, an enum, a wide
    /// pointer) at its arguments, the aggregates it holds first, by a work list. Its size,
    /// alignment, offsets and stride are `ls`'s; the row adds each part's `Repr` and whether
    /// it needs drop.
    fn layout(&mut self, g: PTy) -> Result<u32, TyErr> {
        if let Some(found) = self.find_layout(g) {
            return Ok(found);
        }
        if let PNode::Foreign(key) = self.ground_node(g)?
            && let Some(param_index) = crate::vtable::witness_byval_param_index(key)
            && self.has_witness_bound_for(param_index)
        {
            return Ok(self.witness_byval_layout(g, param_index));
        }
        let too_big = || TyErr::Unsupported("an aggregate of 2 GiB or more");
        let mut todo = guard(CapVec::new(), self.cap_alloc);
        let mut args = guard(CapVec::new(), self.cap_alloc);
        // The parts: a struct's or tuple's fields, or an array's element.
        let mut parts = guard(CapVec::new(), self.cap_alloc);
        // An enum's variants: where each one's fields end in `parts`.
        let mut variant_ends = guard(CapVec::new(), self.cap_alloc);
        with alloc = self.cap_alloc {
            todo.0.push(g);
        }
        while let Some(&t) = todo.0.last() {
            if self.find_layout(t).is_some() {
                todo.0.pop();
                continue;
            }
            if let PNode::Foreign(key) = self.ground_node(t)?
                && let Some(param_index) = crate::vtable::witness_byval_param_index(key)
                && self.has_witness_bound_for(param_index)
            {
                self.witness_byval_layout(t, param_index);
                todo.0.pop();
                continue;
            }
            parts.0.clear();
            variant_ends.0.clear();
            let mut is_enum = false;
            let mut is_union = false;
            let mut array_len = None;
            let mut drop_fn = None;
            // `ManuallyDrop<T>` (core's `#[lang = "manually_drop"]`): its field is never dropped.
            let mut keeps_fields = false;
            // `repr(packed(n))`'s log2 of `n`: the most alignment a part's access may claim.
            let mut packed: Option<u8> = None;
            let mut witness_enum = false;
            match self.ground_node(t)? {
                PNode::Adt(k, l) => {
                    args.0.clear();
                    with alloc = self.cap_alloc {
                        args.0.extend_from_slice(
                            self.ground.view().list(l).map_err(|_| TyErr::Malformed("a list past the ground table"))?,
                        );
                    }
                    let adts = self.adts;
                    // A packed struct's or union's parts may sit below their alignment: `ls`
                    // places them (layout.rs `univariant`), and once the row is made every
                    // plain access of this function claims at most the cap (below).
                    let attrs = adts.facts().repr(k).map_err(|m| TyErr::Other(BuildError::NoAdt { adt: m.item }))?;
                    packed = attrs.packed;
                    drop_fn = adts.drop_impl(t, self.ground).map_err(TyErr::Other)?;
                    keeps_fields = adts.lang_adt(LangItem::ManuallyDrop) == Some(k);
                    let adt = adts.adt(k).ok_or(TyErr::Other(BuildError::NoAdt { adt: k }))?;
                    match adt.kind {
                        AdtKind::Struct => {
                            if adt.variants.len() != 1 {
                                return Err(TyErr::Malformed("a struct without exactly one variant"));
                            }
                        }
                        // The Reference, `[layout.repr.alignment.intro]`: "The align and packed
                        // modifiers can be used to respectively raise or lower the alignment of
                        // structs and unions": a packed enum is no Rust program's.
                        AdtKind::Enum if packed.is_some() => return Err(TyErr::Malformed("a `repr(packed)` enum")),
                        AdtKind::Enum => {
                            is_enum = true;
                            if attrs == crate::layout::ReprAttrs::RUST && adt.variants.len() == 2 && drop_fn.is_none() {
                                witness_enum = true;
                                for variant in 0..2 {
                                    let discriminant = adts.facts().discriminant(k, variant)
                                        .map_err(|m| TyErr::Other(BuildError::NoAdt { adt: m.item }))?;
                                    witness_enum &= discriminant.is_none_or(|d| d == i128::from(variant));
                                }
                            }
                        }
                        // Every field at offset 0 (`ls`'s); a copy copies each field's leaves,
                        // so every byte some field holds; its fields are never dropped.
                        AdtKind::Union => {
                            if adt.variants.len() != 1 {
                                return Err(TyErr::Malformed("a union without exactly one variant"));
                            }
                            is_union = true;
                        }
                    }
                    if adt.generics as usize != args.0.len() {
                        return Err(TyErr::Malformed("an ADT type whose argument count is not its ADT's generic count"));
                    }
                    for variant in adt.variants {
                        let fields = adt
                            .fields
                            .get(variant.fields.range())
                            .ok_or(TyErr::Malformed("an ADT's fields past their column"))?;
                        for f in fields {
                            let ft = ground(adt.types, f.ty, &args.0, self.ground, self.scratch, self.adts.facts()).map_err(ground_err)?;
                            with alloc = self.cap_alloc {
                                parts.0.push((f.name, ft));
                            }
                        }
                        with alloc = self.cap_alloc {
                            variant_ends.0.push(parts.0.len() as u32);
                        }
                    }
                }
                // A wide pointer: its address and its length (lib.rs, "Wide pointers").
                PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..) => {
                    let byte = self.ground.intern(PNode::Uint(UintTy::U8)).map_err(|_| TyErr::Malformed("the ground table is full"))?;
                    let ptr = self.ground.intern(PNode::Ptr(Mutbl::Not, byte)).map_err(|_| TyErr::Malformed("the ground table is full"))?;
                    let len = self.ground.intern(PNode::Uint(UintTy::Usize)).map_err(|_| TyErr::Malformed("the ground table is full"))?;
                    with alloc = self.cap_alloc {
                        parts.0.push((Name(0), ptr));
                    }
                    with alloc = self.cap_alloc {
                        parts.0.push((Name(1), len));
                    }
                }
                PNode::Tuple(l) => {
                    let elems = self.ground.view().list(l).map_err(|_| TyErr::Malformed("a list past the ground table"))?;
                    for (i, &et) in elems.iter().enumerate() {
                        with alloc = self.cap_alloc {
                            parts.0.push((Name(u64::try_from(i).map_err(|_| TyErr::Malformed("too many fields"))?), et));
                        }
                    }
                }
                PNode::Record(schema, l) => {
                    let elems = self.ground.view().list(l).map_err(|_| TyErr::Malformed("a list past the ground table"))?;
                    let names = self
                        .ground
                        .view()
                        .record_names(schema)
                        .or_else(|| self.checked.types.view().record_names(schema));
                    for (i, &et) in elems.iter().enumerate() {
                        let nm = match names.and_then(|ns| ns.get(i).copied()) {
                            Some(nm) => nm,
                            None => Name(u64::try_from(i).map_err(|_| TyErr::Malformed("too many fields"))?),
                        };
                        with alloc = self.cap_alloc {
                            parts.0.push((nm, et));
                        }
                    }
                }
                PNode::Union(l) => {
                    let elems = self.ground.view().list(l).map_err(|_| TyErr::Malformed("a list past the ground table"))?;
                    is_enum = true;
                    for &et in elems.iter() {
                        with alloc = self.cap_alloc {
                            parts.0.push((Name(0), et));
                        }
                        let end = u32::try_from(parts.0.len()).map_err(|_| TyErr::Malformed("too many union variants"))?;
                        with alloc = self.cap_alloc {
                            variant_ends.0.push(end);
                        }
                    }
                }
                PNode::Array(et, n) => {
                    with alloc = self.cap_alloc {
                        parts.0.push((Name(0), et));
                    }
                    array_len = Some(self.ground_len(n)?);
                }
                // A closure: a struct of one field, its environment (closure.rs).
                PNode::Closure { .. } => {
                    let env = self.closure_parts(t)?.env;
                    with alloc = self.cap_alloc {
                        parts.0.push((Name(0), env));
                    }
                }
                // A coroutine: one field, its upvars, in the state's size (coroutine.rs).
                PNode::Coroutine { .. } => {
                    let env = self.coroutine_parts(t)?.env;
                    with alloc = self.cap_alloc {
                        parts.0.push((Name(0), env));
                    }
                }
                _ => return Err(TyErr::Malformed("a layout asked of other than an aggregate")),
            }
            let mut missing = None;
            for &(_, pt) in parts.0.iter() {
                // A pattern type is held as its base (`repr`): a wide pointer under one
                // (core's `NonNull<dyn T>` holds `pattern_type!(*const dyn T is !null)`) is laid
                // out first too, so no row is made between this row's fields below.
                let held = self.pattern_base(pt)?;
                // Every part whose `repr` makes a layout row is laid out first: an aggregate,
                // and a closure that captures nothing (not an aggregate, but `repr` lays it out
                // to see it is zero-sized). One laid out below, between this row's fields, would
                // put its own fields inside this row's (core's `read_separator`: a `move`
                // closure holding a captureless closure, census class 66).
                let lays_out = self.is_agg(held)? || matches!(self.ground_node(held)?, PNode::Closure { .. });
                if lays_out && self.find_layout(held).is_none() {
                    missing = Some(held);
                    break;
                }
            }
            if let Some(inner) = missing {
                if todo.0.contains(&inner) {
                    return Err(TyErr::Malformed("an aggregate that contains itself by value"));
                }
                with alloc = self.cap_alloc {
                    todo.0.push(inner);
                }
                continue;
            }
            if parts.0.iter().any(|&(_, part)| self.find_layout(part).is_some_and(|l| self.layouts.0[l as usize].shape.dynamic())) {
                if !witness_enum {
                    return Err(TyErr::Unsupported("a witness-erased payload in an unsupported aggregate"));
                }
                self.layout_witness_enum(t, &parts.0, &variant_ends.0)?;
                todo.0.pop();
                continue;
            }
            // Every aggregate part is laid out by now: whether one needs drop is known.
            // A coroutine always needs drop (core's `needs_drop`: it "may return `true` for types
            // that don't actually need to be dropped"): its drop is the pass's `drop`, which
            // reads the tag (coroutine.rs).
            let mut needs_drop = drop_fn.is_some() || matches!(self.ground_node(t)?, PNode::Coroutine { .. });
            // A union's fields are never dropped (the reference, "Unions"): only its own
            // `Drop` impl runs. Nor are `ManuallyDrop`'s.
            for &(_, pt) in parts.0.iter().filter(|_| !is_union && !keeps_fields) {
                if !self.is_agg(pt)? {
                    continue;
                }
                let at = self.find_layout(pt).ok_or(TyErr::Malformed("a part whose layout was not made"))?;
                let part = &self.layouts.0[at as usize];
                needs_drop |= part.needs_drop;
            }
            // Held in memory (`Layout::placed`): by its own drop, or by a part's, kept or not.
            let mut placed = needs_drop;
            for &(_, pt) in parts.0.iter() {
                if placed || !self.is_agg(pt)? {
                    continue;
                }
                let at = self.find_layout(pt).ok_or(TyErr::Malformed("a part whose layout was not made"))?;
                placed = self.layouts.0[at as usize].placed;
            }
            // A packed struct or union (the Reference, `[layout.repr.alignment.packed-fields]`:
            // "The alignments of each field, for the purpose of positioning fields, is the
            // smaller of the specified alignment and the alignment of the field's type"): when
            // some part's alignment is above the cap, a part may sit below its own alignment,
            // so from here on every plain access this function makes claims at most the cap
            // (`Builder::cap_access_align`). The carrier is the function, not the place: places
            // are `(Value, i32)` everywhere and offsets are read from rows at dozens of sites; a
            // per-place cap one of them forgot would claim too much (a miscompile), while a
            // lowered claim is never wrong. No access through such a part can come before
            // this: its offset is read from this row, made here.
            if let Some(cap) = packed {
                let mut most = 0u8;
                for &(_, pt) in parts.0.iter() {
                    let align = if self.is_agg(pt)? {
                        let at = self.find_layout(pt).ok_or(TyErr::Malformed("a part whose layout was not made"))?;
                        let part = &self.layouts.0[at as usize];
                        // Its drop takes `&mut` to the part (the Reference, "Destructors"), a
                        // reference that must be aligned: rustc moves such a part to an aligned
                        // place first; the walk does not yet.
                        if part.needs_drop && part.align > cap && !is_union {
                            return Err(TyErr::Unsupported(
                                "a `repr(packed)` struct with a part that needs drop above the packed alignment",
                            ));
                        }
                        part.align
                    } else {
                        if matches!(self.ground_node(pt)?, PNode::Slice(_) | PNode::Str | PNode::Dynamic(_)) {
                            return Err(TyErr::Unsupported("a `repr(packed)` struct with an unsized tail"));
                        }
                        let repr = self.repr(pt)?;
                        self.size_align(repr).1
                    };
                    most = most.max(align);
                }
                if most > cap {
                    self.b.cap_access_align(cap);
                }
            }
            // The size, alignment and every offset are `ls`'s (rule 30: one layout).
            let id = self.ls_of(t)?;
            let lt = *self.ls.get(id);
            // A struct or tuple ending in a slice or `str` (walk/unsized_tail.rs): a row of its
            // fields at `ls`'s offsets, the tail's with no representation; `repr` refuses it by
            // value. A `dyn` tail's row holds the prefix's end, rounded up to the vtable's
            // alignment where the tail is reached (crate::dyn_tail).
            let unsized_tail = match lt.tail {
                Tail::Sized => false,
                Tail::Slice { .. } | Tail::Dyn if !is_enum && !is_union && array_len.is_none() => true,
                Tail::Slice { .. } | Tail::Dyn => return Err(TyErr::Malformed("an enum, union or array with an unsized tail")),
            };
            let size = u32::try_from(lt.size).ok().filter(|&s| s <= i32::MAX as u32).ok_or_else(too_big)?;
            let align = lt.align;
            let offset = |at: Option<u64>| -> Result<u32, TyErr> {
                u32::try_from(at.ok_or(TyErr::Malformed("a part `ls` gives no offset"))?).map_err(|_| too_big())
            };
            let layout = match array_len {
                // An enum (lib.rs, "Enums"): each variant's fields at their offsets in the enum,
                // as `ls` placed them (its tag, niche and field order are its own).
                None if is_enum => {
                    let n = variant_ends.0.len();
                    let vfirst = self.layout_variants.0.len() as u32;
                    if let Variants::Multiple { .. } = lt.variants {
                        // The walk switches on the discriminant's 64-bit pattern (`read_discriminant`
                        // reads an `i64`; `discriminant_case` masks each case to 64 bits), so any
                        // discriminant of a primitive representation of 64 bits or less fits, signed
                        // or unsigned: the Reference, `[layout.repr.primitive.enum]`, "primitive
                        // representations set the size and alignment to be the same as the primitive
                        // type of the same name": a `repr(usize)` discriminant is any `usize`, e.g.
                        // core's `AlignmentEnum::_Align1Shl63 = 1 << 63`.
                        for v in 0..n as u32 {
                            let d = self.ls.discriminant(id, v).ok_or(TyErr::Malformed("an enum without its discriminants"))?;
                            if i64::try_from(d).is_err() && u64::try_from(d).is_err() {
                                return Err(TyErr::Unsupported(
                                    "an enum discriminant that needs more than 64 bits (a `repr(u128)` or `repr(i128)` value)",
                                ));
                            }
                        }
                    }
                    let mut most = 0u64;
                    let mut from = 0usize;
                    for vi in 0..n {
                        let to = variant_ends.0[vi] as usize;
                        let first = self.layout_fields.0.len() as u32;
                        // No offset: a variant `ls` dropped (uninhabited, of zero-sized fields
                        // only, which no value is ever of).
                        let vid = self.ls.variant(id, vi as u32);
                        let mut leaves = 0u64;
                        for (j, &(name, pt)) in parts.0[from..to].iter().enumerate() {
                            let repr = self.repr(pt)?;
                            let at = match (vid.and_then(|v| self.ls.field_offset(v, j as u32)), repr) {
                                (Some(o), _) => offset(Some(o))?,
                                (None, Repr::None) => 0,
                                (None, _) => return Err(TyErr::Malformed("a variant `ls` dropped with a part that has a value")),
                            };
                            with alloc = self.cap_alloc {
                                self.layout_fields.0.push((name, at, repr));
                                self.layout_field_tys.0.push(pt);
                            }
                            leaves = leaves.saturating_add(self.leaves(repr));
                        }
                        with alloc = self.cap_alloc {
                            self.layout_variants.0.push((first, (to - from) as u32));
                        }
                        most = most.max(leaves);
                        from = to;
                    }
                    // Uninhabited: it never has a value to copy.
                    let leaves = if lt.uninhabited { 0 } else { most.saturating_add(1) };
                    let shape = Shape::Enum { id, first: vfirst, len: n as u32 };
                    Layout { id, ty: t, size, align, leaves, shape, needs_drop, placed, drop_fn, is_union }
                }
                Some(n) => {
                    let elem = self.repr(parts.0[0].1)?;
                    let crate::layout::Fields::Array { stride, .. } = lt.fields else {
                        return Err(TyErr::Malformed("an array `ls` does not lay out as one"));
                    };
                    let stride = u32::try_from(stride).map_err(|_| too_big())?;
                    let len = u32::try_from(n).map_err(|_| TyErr::Unsupported("an array of 2^32 elements or more"))?;
                    let leaves = self.leaves(elem).saturating_mul(n);
                    Layout { id, ty: t, size, align, leaves, shape: Shape::Array { elem, len, stride }, needs_drop, placed, drop_fn, is_union }
                }
                // A struct's or tuple's fields at `ls`'s offsets (a `repr(Rust)` one reordered by
                // decreasing alignment), by declaration index.
                None => {
                    let first = self.layout_fields.0.len() as u32;
                    let mut leaves = 0u64;
                    for (j, &(name, pt)) in parts.0.iter().enumerate() {
                        // The unsized tail has no representation of its own: it is reached
                        // only as an unsized place (walk/unsized_tail.rs).
                        let repr = if unsized_tail && j + 1 == parts.0.len() { Repr::None } else { self.repr(pt)? };
                        let at = offset(self.ls.field_offset(id, j as u32))?;
                        with alloc = self.cap_alloc {
                            self.layout_fields.0.push((name, at, repr));
                            self.layout_field_tys.0.push(pt);
                        }
                        leaves = leaves.saturating_add(self.leaves(repr));
                    }
                    let len = parts.0.len() as u32;
                    // A row's fields are contiguous: no part's `repr` made a row between them
                    // (the pre-pass above lays out every part that has one).
                    if self.layout_fields.0.len() as u32 != first + len {
                        return Err(TyErr::Malformed("a part laid out between its aggregate's fields (a row's fields not contiguous)"));
                    }
                    if unsized_tail {
                        with alloc = self.cap_alloc {
                            self.unsized_tails.0.push(self.layouts.0.len() as u32);
                        }
                    }
                    Layout { id, ty: t, size, align, leaves, shape: Shape::Fields { first, len }, needs_drop, placed, drop_fn, is_union }
                }
            };
            with alloc = self.cap_alloc {
                self.layouts.0.push(layout);
            }
            todo.0.pop();
        }
        self.find_layout(g).ok_or(TyErr::Malformed("an aggregate whose layout was not made"))
    }

    fn ty_err(e: ExprId, error: TyErr) -> BuildError {
        match error {
            TyErr::Unsupported(what) => BuildError::UnsupportedType { expr: e, what },
            TyErr::Malformed(what) => malformed(what),
            TyErr::Other(error) => error,
        }
    }

    /// How a type of the record is held in this instance, met at `e`.
    fn repr_at(&mut self, e: ExprId, t: PTy) -> Result<Repr, BuildError> {
        self.ground_ty(t).and_then(|g| self.repr(g)).map_err(|error| Self::ty_err(e, error))
    }

    fn expr(&self, e: ExprId) -> Result<Expr, BuildError> {
        self.body.exprs.get(e.ix()).copied().ok_or(malformed("an expression past `exprs`"))
    }

    fn pat(&self, p: PatId) -> Result<Pat, BuildError> {
        self.body.pats.get(p.ix()).copied().ok_or(malformed("a pattern past `pats`"))
    }

    /// What path or struct expression `e` resolved to, as the check recorded it.
    fn expr_def(&self, e: ExprId) -> Option<Def> {
        let col = self.checked.expr_defs.column::<0>();
        col.binary_search(&e).ok().map(|at| self.checked.expr_defs.column::<1>()[at])
    }

    /// What path, tuple-struct or struct pattern `p` resolved to, as the check recorded it.
    fn pat_def(&self, p: PatId) -> Option<Def> {
        let col = self.checked.pat_defs.column::<0>();
        col.binary_search(&p).ok().map(|at| self.checked.pat_defs.column::<1>()[at])
    }

    /// The variant a definition makes: a variant's index, a struct's 0.
    fn def_variant(def: Option<Def>) -> Option<u32> {
        match def? {
            Def::Ctor { variant, .. } => Some(variant),
            Def::Adt(_) => Some(0),
            _ => None,
        }
    }

    fn expr_ty(&self, e: ExprId) -> Result<PTy, BuildError> {
        self.checked.expr_ty.get(e.ix()).copied().ok_or(malformed("an expression without a type in the record"))
    }

    /// The rows of `e`'s adjustments: `start..end` of the record's `adjusts`.
    pub(super) fn adjust_rows(&self, e: ExprId) -> core::ops::Range<usize> {
        let col = self.checked.adjusts.column::<0>();
        let start = col.partition_point(|&x| x < e);
        let len = col[start..].iter().take_while(|&&x| x == e).count();
        start..start + len
    }

    /// Whether `e`'s last adjustment is an overloaded dereference: the operand of an overloaded
    /// `*e`, where the check records the dereference on the operand.
    fn deref_on_operand(&self, e: ExprId) -> bool {
        let rows = self.adjust_rows(e);
        matches!(self.checked.adjusts.column::<1>()[rows].last(), Some(AdjustKind::Deref { overloaded: Some(_) }))
    }

    /// `e`'s type after its adjustments.
    fn adjusted_ty(&self, e: ExprId) -> Result<PTy, BuildError> {
        let rows = self.adjust_rows(e);
        match rows.end.checked_sub(1).filter(|&last| last >= rows.start) {
            Some(last) => Ok(self.checked.adjusts.column::<2>()[last]),
            None => self.expr_ty(e),
        }
    }

    fn expr_repr(&mut self, e: ExprId) -> Result<Repr, BuildError> {
        let t = self.expr_ty(e)?;
        self.repr_at(e, t)
    }

    fn adjusted_repr(&mut self, e: ExprId) -> Result<Repr, BuildError> {
        let t = self.adjusted_ty(e)?;
        self.repr_at(e, t)
    }

    // Blocks.

    fn create(&mut self) -> Block {
        let block = self.b.create_block(BlockKind::Normal);
        with alloc = self.cap_alloc {
            self.reached.0.push(false);
        }
        block
    }

    fn begin(&mut self, block: Block) {
        self.b.begin(block);
        self.live = self.reached.0[block.index()];
    }

    fn reach(&mut self, block: Block) {
        if self.live {
            self.reached.0[block.index()] = true;
        }
    }

    fn jump(&mut self, to: Block, args: &[Value]) {
        self.reach(to);
        self.b.jump((to, args));
    }

    fn br(&mut self, cond: Value, then: (Block, &[Value]), otherwise: (Block, &[Value])) {
        self.reach(then.0);
        self.reach(otherwise.0);
        self.b.br(Flags::NONE, cond, then, otherwise);
    }

    /// After a terminator that leaves the expression: a block no edge reaches, for the code
    /// that follows it.
    fn dead_block(&mut self) {
        let block = self.create();
        self.begin(block);
    }

    // Values.

    fn pop(&mut self) -> Result<V, BuildError> {
        if self.vals.0.is_empty() {
            return Err(malformed("the value stack ran out (a build bug)"));
        }
        Ok(self.pop_val())
    }

    /// The scalar of `v`, of type `ty`; in unreachable code a value that diverged is `uninit`.
    fn scalar(&mut self, v: V, ty: Ty) -> Result<Value, BuildError> {
        match v {
            V::Scalar(x) => Ok(x),
            V::None if !self.live => Ok(self.b.uninit(ty)),
            V::None => Err(malformed("an expression with no value where its type has one")),
            V::Place(..) => Err(malformed("a place where a scalar was expected")),
            V::Unsized(..) => Err(malformed("an unsized place where a scalar was expected")),
        }
    }

    /// The place of `v`, a struct; in unreachable code a value that diverged is a fresh slot.
    fn place(&mut self, v: V, repr: Repr) -> Result<(Value, i32), BuildError> {
        match v {
            V::Place(p, off) => Ok((p, off)),
            V::None if !self.live => {
                if self.dynamic_repr(repr) {
                    return Ok((self.b.null(), 0));
                }
                let (size, align) = self.size_align(repr);
                let slot = self.b.slot(size, align, SlotKind::Temp);
                Ok((self.b.slot_addr(slot), 0))
            }
            V::None => Err(malformed("an expression with no value where its type has one")),
            V::Scalar(_) => Err(malformed("a scalar where a place was expected")),
            V::Unsized(..) => Err(malformed("an unsized place where a sized one was expected")),
        }
    }

    fn address(&mut self, (p, off): (Value, i32)) -> Value {
        if off == 0 {
            return p;
        }
        let by = self.b.iconst(Ty::I64, off as i64 as u128);
        self.b.ptr_add(Flags::NONE, p, by)
    }

    /// What an edge passes for `v` of `repr`: nothing, the scalar, or the aggregate's address.
    fn arg(&mut self, v: V, repr: Repr) -> Result<Option<Value>, BuildError> {
        Ok(match repr {
            Repr::None => None,
            Repr::Agg(_) => {
                let at = self.place(v, repr)?;
                Some(self.address(at))
            }
            scalar => {
                let ty = scalar.scalar().ok_or(malformed("a scalar of no type"))?;
                Some(self.scalar(v, ty)?)
            }
        })
    }

    /// A join's parameter for a value of `repr`, as a value.
    fn join_param(&mut self, repr: Repr) -> V {
        match repr.kept() {
            Kept::None => V::None,
            Kept::Agg(_) => V::Place(self.b.param(Ty::PTR), 0),
            Kept::Scalar(ty) => V::Scalar(self.b.param(ty)),
        }
    }

    /// Allocates a shared temporary slot for an aggregate join (`match`, `if`, labeled block,
    /// `loop`), so each branch copies into it and ends its own temporary slot, and the join
    /// produces a real `SlotAddr` instead of hiding the slot behind a block parameter.
    fn join_slot(&mut self, repr: Repr) -> Option<SlotId> {
        let Repr::Agg(_) = repr else { return None };
        if self.dynamic_repr(repr) {
            return None;
        }
        let (size, align) = self.size_align(repr);
        let slot = self.b.slot(size, align, SlotKind::Temp);
        self.name_temp(slot);
        Some(slot)
    }

    /// Jumps to join block `join` with branch value `v` (of `repr`), copying into shared slot
    /// `res` and ending `v`'s temporary slot for aggregate joins. In unreachable code
    /// (`!self.live`), emits `unreachable` instead of allocating a dummy slot or adding a dead
    /// edge to `join`.
    fn join_jump(&mut self, v: V, repr: Repr, res: Option<SlotId>, join: Block) -> Result<(), BuildError> {
        if !self.live {
            self.b.unreachable();
            return Ok(());
        }
        match res {
            Some(slot) => {
                let to = (self.b.slot_addr(slot), 0);
                self.store(v, repr, to)?;
                self.end_temp_val(v);
                self.jump(join, &[]);
            }
            None => {
                let arg = self.arg(v, repr)?;
                self.jump(join, arg.as_slice());
            }
        }
        Ok(())
    }

    /// The value at a join block after `self.begin(join)`.
    fn join_value(&mut self, repr: Repr, res: Option<SlotId>) -> V {
        if !self.live {
            return V::None;
        }
        match res {
            Some(slot) => V::Place(self.b.slot_addr(slot), 0),
            None => self.join_param(repr),
        }
    }

    fn mem(&self, repr: Repr) -> MemAttrs {
        MemAttrs::aligned(self.size_align(repr).1)
    }

    fn load(&mut self, repr: Repr, (p, off): (Value, i32)) -> V {
        match repr.kept() {
            Kept::None => V::None,
            Kept::Agg(_) => V::Place(p, off),
            Kept::Scalar(ty) => {
                let attrs = self.mem(repr);
                V::Scalar(self.b.load(ty, Flags::NONE, p, off, attrs))
            }
        }
    }

    /// Whether two places name the exact same `(slot, offset)` or `(value, offset)`.
    fn same_place(&self, a: (Value, i32), b: (Value, i32)) -> bool {
        if a == b {
            return true;
        }
        a.1 == b.1 && self.value_slot(a.0).is_some_and(|s| self.value_slot(b.0) == Some(s))
    }

    fn store(&mut self, v: V, repr: Repr, to: (Value, i32)) -> Result<(), BuildError> {
        match repr {
            Repr::None => Ok(()),
            Repr::Agg(_) => {
                let from = self.place(v, repr)?;
                if !self.same_place(from, to) {
                    self.copy(repr, from, to)?;
                }
                Ok(())
            }
            scalar => {
                let ty = scalar.scalar().ok_or(malformed("a scalar of no type"))?;
                let x = self.scalar(v, ty)?;
                let attrs = self.mem(scalar);
                self.b.store(Flags::NONE, x, to.0, to.1, attrs);
                Ok(())
            }
        }
    }

    /// Whether `[from, from + size)` and `[to, to + size)` are statically provably disjoint.
    fn copy_disjoint(&self, from: (Value, i32), to: (Value, i32), size: u32) -> bool {
        let view = self.b.func().view();
        let slot_of = |v: Value| {
            let ix = v.index();
            (ix < view.len() && view.op(ix) == Op::SlotAddr).then(|| view.operands(ix).slot())
        };
        let is_non_slot_disjoint = |v: Value| {
            let ix = v.index();
            self.sret == Some(v) || (ix < view.len() && matches!(view.op(ix), Op::DataAddr | Op::TlsAddr))
        };
        match (slot_of(from.0), slot_of(to.0)) {
            (Some(a), Some(b)) => a != b || i64::from(from.1).abs_diff(i64::from(to.1)) >= u64::from(size),
            (Some(_), None) => is_non_slot_disjoint(to.0),
            (None, Some(_)) => is_non_slot_disjoint(from.0),
            (None, None) => false,
        }
    }

    /// Copies layout `l`'s `size` bytes from one place to another, whatever they hold, as one
    /// `memcpy` (when statically disjoint) or `memmove` (otherwise). LIR's bulk copy preserves
    /// both uninitialised/padding bytes and pointer provenance ("Bytes keep their provenance"),
    /// avoids exploding nested enums into exponential per-variant switch trees, and lets LIR's
    /// `sroa`/`memssa` and the backends lower small constant-length copies to loads and stores.
    fn copy_bytes(&mut self, l: u32, from: (Value, i32), to: (Value, i32)) {
        if self.layouts.0[l as usize].shape.dynamic() {
            if self.same_place(from, to) {
                return;
            }
            let Some((size, _)) = self.runtime_size_align(Repr::Agg(l)) else {
                return;
            };
            // Skip memcpy completely for ZSTs (size == 0).
            let zero = self.b.iconst(Ty::I64, 0);
            let non_zero = self.b.icmp(IntCond::Ne, size, zero);
            let do_copy = self.create();
            let done = self.create();
            self.br(non_zero, (do_copy, &[]), (done, &[]));
            self.begin(do_copy);
            let (src, dst) = (self.address(from), self.address(to));
            self.b.bulk(Op::Memmove, Flags::NONE, dst, src, size, MemAttrs::aligned(0));
            self.jump(done, &[]);
            self.begin(done);
            return;
        }
        // The walk's `Layout::size` is a `u32`; its `align` and `MemAttrs::align` are both log2
        // of the alignment in bytes.
        let (size, align) = (self.layouts.0[l as usize].size, self.layouts.0[l as usize].align);
        if size == 0 || self.same_place(from, to) {
            return;
        }
        let op = if self.copy_disjoint(from, to, size) { Op::Memcpy } else { Op::Memmove };
        let (src, dst) = (self.address(from), self.address(to));
        let len = self.b.iconst(Ty::I64, u128::from(size));
        let mut attrs = MemAttrs::aligned(align);
        attrs.src_align = align;
        self.b.bulk(op, Flags::NONE, dst, src, len, attrs);
    }

    /// Copies a value of `repr` from one place to another: scalars as load+store, aggregates as
    /// one byte-and-provenance-preserving bulk copy (`Op::Memcpy` / `Op::Memmove`).
    fn copy(&mut self, repr: Repr, from: (Value, i32), to: (Value, i32)) -> Result<(), BuildError> {
        let before = self.b.func().ops.len();
        match repr.kept() {
            Kept::None => {}
            Kept::Scalar(ty) => {
                if from != to {
                    let attrs = self.mem(repr);
                    let x = self.b.load(ty, Flags::NONE, from.0, from.1, attrs);
                    self.b.store(Flags::NONE, x, to.0, to.1, attrs);
                }
            }
            Kept::Agg(l) => self.copy_bytes(l, from, to),
        }
        self.copy_insts += (self.b.func().ops.len() - before) as u64;
        Ok(())
    }

    /// Ends the block with a switch on `x`: to each case's block on its value, else `default`.
    fn switch(&mut self, x: Value, default: Block, cases: &[(u128, Block)]) {
        let mut tos = with alloc = self.cap_alloc {
            guard(CapVec::with_capacity(cases.len()), self.cap_alloc)
        };
        for &(v, block) in cases {
            self.reach(block);
            with alloc = self.cap_alloc {
                tos.0.push((v, (block, &[] as &[Value])));
            }
        }
        self.reach(default);
        self.b.switch(x, (default, &[]), &tos.0);
    }

    /// Opens a loop over the `len` elements of two arrays, `stride` apart: the index, the two
    /// elements' addresses, the loop's head and its exit. The body is built next; it ends by
    /// adding 1 to the index and jumping to the head, after which the exit is begun.
    fn array_loop(
        &mut self,
        len: u32,
        stride: u32,
        from: (Value, i32),
        to: (Value, i32),
    ) -> (Value, Value, Value, Block, Block) {
        let header = self.create();
        let body = self.create();
        let exit = self.create();
        let zero = self.b.iconst(Ty::I64, 0);
        let (from, to) = (self.address(from), self.address(to));
        self.jump(header, &[zero]);
        self.begin(header);
        let i = self.b.param(Ty::I64);
        let n = self.b.iconst(Ty::I64, u128::from(len));
        let more = self.b.icmp(IntCond::Ult, i, n);
        self.br(more, (body, &[]), (exit, &[]));
        self.begin(body);
        let s = self.b.iconst(Ty::I64, u128::from(stride));
        let off = self.b.binary(Op::Mul, Flags::NONE, i, s);
        let fp = self.b.ptr_add(Flags::NONE, from, off);
        let tp = self.b.ptr_add(Flags::NONE, to, off);
        (i, fp, tp, header, exit)
    }

    /// A fresh slot, or `Op::DynAlloca` scratch for a witness-sized value.
    fn temp(&mut self, repr: Repr) -> (Value, i32) {
        if self.dynamic_repr(repr) {
            let ptr = match self.runtime_size_align(repr) {
                Some((size, align)) => self.b.dyn_alloca(size, align),
                None => self.b.null(),
            };
            return (ptr, 0);
        }
        let (size, align) = self.size_align(repr);
        let slot = self.b.slot(size, align, SlotKind::Temp);
        self.name_temp(slot);
        (self.b.slot_addr(slot), 0)
    }

    /// Consumes the pending in-place destination slot registered for exact expression `e` and
    /// representation `repr`, returning `(slot_addr, off)` in the current block.
    fn take_dest(&mut self, e: ExprId, repr: Repr) -> Option<(Value, i32)> {
        let i = self.dest_slots.0.iter().rposition(|d| d.expr == e)?;
        let dest = self.dest_slots.0.remove_shift(i);
        if dest.repr != repr {
            return None;
        }
        Some((self.b.slot_addr(dest.slot), dest.off))
    }

    /// Removes any unconsumed destination slot entries targeting `slot`.
    fn clear_dest_slot(&mut self, slot: SlotId) {
        let mut i = self.dest_slots.0.len();
        while i > 0 {
            i -= 1;
            if self.dest_slots.0.get(i).is_some_and(|d| d.slot == slot) {
                self.dest_slots.0.remove_shift(i);
            }
        }
    }

    /// Returns the exact inner constructor [`ExprId`] of `e` when `e` can be safely constructed
    /// directly in place into a fresh, uninitialized destination of `repr` (`Repr::Agg(l)` with
    /// `size > 0`):
    /// - `Expr::Repeat { .. }` is always safe into a fresh uninitialized slot (its element
    ///   evaluates first and cannot read the uninitialized binding),
    /// - `Expr::Array`, `Expr::Tuple`, `Expr::Struct`/`Expr::Record` (without `..base`), and
    ///   tuple struct/variant ctors are safe when the aggregate has no drop glue (`!needs_drop &&
    ///   !placed`), so a mid-construction panic cannot leak partially initialized elements.
    fn dest_target(&mut self, e: ExprId, repr: Repr) -> Result<Option<ExprId>, BuildError> {
        if !self.live || self.co.is_some() {
            return Ok(None);
        }
        let Repr::Agg(l) = repr else {
            return Ok(None);
        };
        let Ok(l_ix) = usize::try_from(l) else {
            return Ok(None);
        };
        let Some(layout) = self.layouts.0.get(l_ix) else {
            return Ok(None);
        };
        let (size, no_drop) = (layout.size, !layout.needs_drop && !layout.placed);
        if size == 0 {
            return Ok(None);
        }
        let mut cur = e;
        loop {
            if !self.adjust_rows(cur).is_empty() {
                return Ok(None);
            }
            if let Expr::Paren(inner) = self.expr(cur)? {
                cur = inner;
                continue;
            }
            break;
        }
        if self.expr_repr(cur)? != repr {
            return Ok(None);
        }
        match self.expr(cur)? {
            Expr::Repeat { .. } => Ok(Some(cur)),
            Expr::Array { .. }
            | Expr::Tuple { .. }
            | Expr::Struct { base: blaze_typeck::StructBase::None | blaze_typeck::StructBase::Defaults, .. }
            | Expr::Record { base: blaze_typeck::StructBase::None | blaze_typeck::StructBase::Defaults, .. }
                if no_drop =>
            {
                Ok(Some(cur))
            }
            Expr::Call { callee, .. } if no_drop => {
                if matches!(self.expr_def(callee), Some(Def::Ctor { kind: CtorKind::Tuple, .. })) {
                    let t = self.adjusted_ty(callee)?;
                    if matches!(self.node_at(callee, t)?, PNode::FnDef(..)) {
                        return Ok(Some(cur));
                    }
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    #[inline]
    fn pat_flag(&self, ix: usize, bit: u8) -> Option<bool> {
        self.pat_state.flags().get(ix).map(|&f| (f & bit) != 0)
    }

    #[inline]
    fn set_pat_flag(&mut self, ix: usize, bit: u8, val: bool) -> Option<()> {
        let f = self.pat_state.flags_mut().get_mut(ix)?;
        if val {
            *f |= bit;
        } else {
            *f &= !bit;
        }
        Some(())
    }

    #[inline]
    fn is_du(&self, ix: usize) -> bool {
        self.definitely_uninit.0
            .get(ix >> 6)
            .is_some_and(|&w| ((w >> (ix & 63)) & 1) != 0)
    }

    #[inline]
    fn set_du(&mut self, ix: usize, val: bool) {
        if let Some(w) = self.definitely_uninit.0.get_mut(ix >> 6) {
            let mask = 1u64 << (ix & 63);
            if val {
                *w |= mask;
            } else {
                *w &= !mask;
            }
        }
    }

    #[inline]
    fn expr_parent_of(&self, ix: usize) -> Option<(u32, bool)> {
        if !self.expr_parent_scanned {
            return None;
        }
        let &up = self.expr_state.parents().get(ix)?;
        let &flags = self.expr_state.flags().get(ix)?;
        Some((up, (flags & EXPR_PARENT_COND) != 0))
    }

    #[inline]
    fn is_break_target(&self, ix: usize) -> bool {
        self.expr_state.flags().get(ix).is_some_and(|&f| (f & EXPR_BREAK_TARGET) != 0)
    }

    /// Pre-allocates the named local slot for a fresh uninitialized `Stmt::Let` binding `pat` and
    /// registers it as the in-place destination for `init` when `init` is a supported direct
    /// constructor, eliminating the intermediate `SlotKind::Temp` and `Op::Memcpy`.
    fn try_let_dest(&mut self, pat: PatId, init: ExprId) -> Result<(), BuildError> {
        if !self.live || self.co.is_some() {
            return Ok(());
        }
        let Pat::Bind { ann, sub: None, .. } = self.pat(pat)? else {
            return Ok(());
        };
        if ann.by_ref.is_some() {
            return Ok(());
        }
        if self.pat_state.slots().get(pat.ix()).copied().flatten().is_some() {
            return Ok(());
        }
        let local_repr = self.local_repr(pat)?;
        let Some(target) = self.dest_target(init, local_repr)? else {
            return Ok(());
        };
        let (Home::Slot(slot), _) = self.bind(pat)? else {
            return Ok(());
        };
        self.b.slot_live(slot);
        with alloc = self.cap_alloc {
            self.dest_slots.0.push(DestSlot { expr: target, slot, off: 0, repr: local_repr });
        }
        Ok(())
    }

    /// Registers a sub-field/element destination `(slot, base_off + field_off)` for `expr` inside
    /// a freshly constructed non-dropping aggregate when `expr` is a direct in-place constructor
    /// and the sub-place satisfies alignment and bounds within `slot`.
    fn try_sub_dest(
        &mut self,
        expr: ExprId,
        slot: SlotId,
        base_off: i32,
        field_off: u32,
        frepr: Repr,
    ) -> Result<(), BuildError> {
        let Some(target) = self.dest_target(expr, frepr)? else {
            return Ok(());
        };
        let Ok(field_off_i32) = i32::try_from(field_off) else {
            return Ok(());
        };
        let Some(total_off) = base_off.checked_add(field_off_i32) else {
            return Ok(());
        };
        if total_off < 0 {
            return Ok(());
        }
        let (fsize, falign) = self.size_align(frepr);
        let Ok(fsize_i32) = i32::try_from(fsize) else {
            return Ok(());
        };
        if total_off.checked_add(fsize_i32).is_none() {
            return Ok(());
        }
        let Ok(total_off_u32) = u32::try_from(total_off) else {
            return Ok(());
        };
        let aligned = self.b.func().view().slots.get(slot.index()).is_some_and(|s| {
            falign <= s.align
                && total_off_u32.trailing_zeros() >= u32::from(falign)
                && total_off_u32.checked_add(fsize).is_some_and(|end| end <= s.size)
        });
        if !aligned {
            return Ok(());
        }
        with alloc = self.cap_alloc {
            self.dest_slots.0.push(DestSlot { expr: target, slot, off: total_off, repr: frepr });
        }
        Ok(())
    }

    /// A `bool` (`i8`) as an `i1` to branch on.
    fn cond(&mut self, v: V) -> Result<Value, BuildError> {
        let x = self.scalar(v, Ty::I8)?;
        let zero = self.b.iconst(Ty::I8, 0);
        Ok(self.b.icmp(IntCond::Ne, x, zero))
    }

    // Bindings.

    /// The place a binding's home is.
    fn home(&mut self, home: Home) -> (Value, i32) {
        match home {
            Home::Slot(slot) => (self.b.slot_addr(slot), 0),
            Home::At(p, off) => (p, off),
            Home::Indirect(env, off) => {
                let ptr = self.b.load(Ty::PTR, Flags::NONE, env, off, MemAttrs::aligned(3));
                (ptr, 0)
            }
        }
    }

    /// How a binding's type is held.
    fn local_repr(&mut self, p: PatId) -> Result<Repr, BuildError> {
        let t = *self.checked.local_ty.get(p.ix()).ok_or(malformed("a binding without a type in the record"))?;
        self.ground_ty(t).and_then(|g| self.repr(g)).map_err(|error| Self::pat_ty_err(p, error))
    }

    fn pat_ty_err(p: PatId, error: TyErr) -> BuildError {
        match error {
            TyErr::Unsupported(what) => BuildError::UnsupportedPat { pat: p, what },
            TyErr::Malformed(what) => malformed(what),
            TyErr::Other(error) => error,
        }
    }

    /// Checks `p` is a plain binding (no `ref`, no subpattern).
    fn plain_binding(&self, p: PatId) -> Result<(), BuildError> {
        match self.pat(p)? {
            Pat::Bind { ann, sub: None, .. } if ann.by_ref.is_none() => Ok(()),
            Pat::Bind { .. } => Err(BuildError::UnsupportedPat { pat: p, what: "a `ref` binding or a binding with a subpattern" }),
            _ => Err(BuildError::UnsupportedPat { pat: p, what: "a pattern other than a binding or `_`" }),
        }
    }

    /// Binding pattern `p` lives at `at`, memory it owns (a caller's copy, a temporary).
    fn bind_at(&mut self, p: PatId, at: (Value, i32)) -> Result<(), BuildError> {
        self.plain_binding(p)?;
        if self.pat_state.slots()[p.ix()].is_some() {
            return Err(malformed("a binding bound twice"));
        }
        let repr = self.local_repr(p)?;
        let home = match self.whole_slot(at) {
            Some(slot) => Home::Slot(slot),
            None => Home::At(at.0, at.1),
        };
        if let Some(entry) = self.pat_state.slots_mut().get_mut(p.ix()) {
            *entry = Some((home, repr));
        }
        self.name_at(at, blaze_typeck::borrow_air::identity::Identity::Binding(p));
        Ok(())
    }

    /// Captured variable `p` (a closure's or an async block's upvar) lives at `at`. Any
    /// binding: a capture names the variable, whatever its pattern was in the enclosing body
    /// (`ref x`, `r @ 0..=99`: chrono's `Parsed::to_naive_date::resolve_year` captures
    /// `Some(r @ 0..=99)`'s `r` in `|v| v.checked_add(r)`); its subpattern was tested there.
    fn bind_capture_at(&mut self, p: PatId, at: (Value, i32)) -> Result<(), BuildError> {
        if !matches!(self.pat(p)?, Pat::Bind { .. }) {
            return Err(malformed("a capture of other than a binding"));
        }
        if self.pat_state.slots()[p.ix()].is_some() {
            return Err(malformed("a binding bound twice"));
        }
        let repr = self.local_repr(p)?;
        self.pat_state.slots_mut()[p.ix()] = Some((Home::At(at.0, at.1), repr));
        with alloc = self.cap_alloc {
            self.captured.0.push(p);
        }
        Ok(())
    }

    /// Captured variable `p` held by reference at environment field `at`: the pointer stored in
    /// `at` is reloaded on demand ([`Home::Indirect`]) so the pointer value never crosses a
    /// coroutine suspension point.
    fn bind_capture_indirect(&mut self, p: PatId, at: (Value, i32)) -> Result<(), BuildError> {
        if !matches!(self.pat(p)?, Pat::Bind { .. }) {
            return Err(malformed("a capture of other than a binding"));
        }
        if self.pat_state.slots().get(p.ix()).copied().flatten().is_some() {
            return Err(malformed("a binding bound twice"));
        }
        let repr = self.local_repr(p)?;
        let Some(slot) = self.pat_state.slots_mut().get_mut(p.ix()) else {
            return Err(malformed("a capture past `slots`"));
        };
        *slot = Some((Home::Indirect(at.0, at.1), repr));
        with alloc = self.cap_alloc {
            self.captured.0.push(p);
        }
        Ok(())
    }

    /// The slot of binding pattern `p`, made on first use.
    fn bind(&mut self, p: PatId) -> Result<(Home, Repr), BuildError> {
        self.plain_binding(p)?;
        if let Some(found) = self.pat_state.slots()[p.ix()] {
            return Ok(found);
        }
        let repr = self.local_repr(p)?;
        if self.dynamic_repr(repr) {
            let ptr = self.dyn_alloc_witness(repr)?;
            let home = Home::At(ptr, 0);
            self.pat_state.slots_mut()[p.ix()] = Some((home, repr));
            return Ok((home, repr));
        }
        let (size, align) = self.size_align(repr);
        let slot = self.b.slot(size, align, SlotKind::Named);
        self.name_slot(slot, blaze_typeck::borrow_air::identity::Identity::Binding(p));
        self.pat_state.slots_mut()[p.ix()] = Some((Home::Slot(slot), repr));
        self.track_local_slot(p);
        Ok((Home::Slot(slot), repr))
    }

    /// Whether irrefutable pattern `p` peels references off the type it is matched against
    /// (the Reference, "Binding modes": "each time a reference is matched using a
    /// non-reference pattern, it will automatically dereference the value"): a tuple, a
    /// struct or tuple-struct, a slice or a path pattern. The check records such a pattern at
    /// its peeled type (blaze-typeck rules/pat.rs `step_pat`).
    fn peels_refs(&self, p: PatId) -> Result<bool, BuildError> {
        Ok(matches!(
            self.pat(p)?,
            Pat::Tuple { .. } | Pat::TupleStruct { .. } | Pat::Struct { .. } | Pat::Record { .. } | Pat::Slice { .. } | Pat::Path(_)
        ))
    }

    /// Binds `v`, a value of ground type `g` (its binder's: a `let` initializer's adjusted
    /// type, a parameter's, a field's), to pattern `p`. A pattern that peels references off a
    /// reference `g` is the irrefutable binder's at `g` (`let Ending { fw, stream } = &*p;`,
    /// `let World { driver, .. } = &mut *world;`): its recorded type is the peeled one, which
    /// is not the value's. Every other pattern's recorded type is `g`: [`Self::bind_value`].
    fn bind_value_of(&mut self, p: PatId, v: V, g: PTy) -> Result<(), BuildError> {
        if matches!(v, V::Unsized(..))
            || (self.peels_refs(p)? && matches!(self.ground_node(g).map_err(|error| Self::pat_ty_err(p, error))?, PNode::Ref(..)))
        {
            return self.bind_irrefutable_at(p, v, g);
        }
        self.bind_value(p, v)
    }

    /// Whether plain binding `p` can live purely in an SSA value (`self.ssa_locals`) in a
    /// zero-`Pin` `.do` machine body without allocating a stack slot: immutable, non-dropping
    /// scalar or ZST, never assigned, never borrowed or used in a place context, and never
    /// captured by a closure or async block.
    fn can_ssa_local(&mut self, p: PatId) -> Result<bool, BuildError> {
        let Pat::Bind { ann, sub: None, .. } = self.pat(p)? else {
            return Ok(false);
        };
        if ann.by_ref.is_some()
            || self.pat_state.slots().get(p.ix()).copied().flatten().is_some()
            || self.pat_state.flags().get(p.ix()).map_or(true, |&f| {
                (f & (PAT_ASSIGNED | PAT_NEEDS_FLAG | PAT_PARTIAL)) != 0
            })
        {
            return Ok(false);
        }
        let repr = self.local_repr(p)?;
        if repr != Repr::None && repr.scalar().is_none() {
            return Ok(false);
        }
        if self.checked.captures.column::<1>().contains(&p) {
            return Ok(false);
        }
        // Any binding borrowed as an implicit `using` argument (including `Provide::provide(&local)`)
        // needs a stack slot for its address.
        if self
            .checked
            .call_using_args
            .iter()
            .any(|a| {
                a.binding == p
                    && matches!(
                        a.pass,
                        UsingPassMode::Borrow { .. } | UsingPassMode::Convert { reborrow: false, .. }
                    )
            })
        {
            return Ok(false);
        }
        for (i, &expr) in self.body.exprs.iter().enumerate() {
            if expr != Expr::Local(p) {
                continue;
            }
            let eid = ExprId(u32::try_from(i).map_err(|_| malformed("an expression index past u32"))?);
            let rows = self.adjust_rows(eid);
            if self
                .checked
                .adjusts
                .column::<1>()
                .get(rows)
                .is_some_and(|ks| ks.iter().any(|k| matches!(k, AdjustKind::Borrow { .. })))
            {
                return Ok(false);
            }
            let mut cur = eid.0;
            while let Some((up, _)) = usize::try_from(cur).ok().and_then(|ix| self.expr_parent_of(ix)) {
                if up == NO_EXPR {
                    break;
                }
                let Some(&up_expr) = usize::try_from(up).ok().and_then(|ix| self.body.exprs.get(ix)) else {
                    break;
                };
                match up_expr {
                    Expr::Paren(_) => cur = up,
                    Expr::Ref { .. } | Expr::RawRef { .. } | Expr::Asm { .. } => return Ok(false),
                    Expr::Assign { lhs, .. } | Expr::AssignOp { lhs, .. } if lhs.0 == cur => return Ok(false),
                    Expr::Field { base, .. }
                    | Expr::TupleField { base, .. }
                    | Expr::Index { base, .. }
                        if base.0 == cur =>
                    {
                        return Ok(false);
                    }
                    Expr::Match { scrutinee, .. } if scrutinee.0 == cur => return Ok(false),
                    Expr::Let { init, .. } if init.0 == cur => return Ok(false),
                    _ => break,
                }
            }
            for stmt in self.body.stmts {
                if let Stmt::Let { pat, init: Some(init), .. } = *stmt
                    && init.0 == cur
                    && self.pat_has_ref(pat)?
                {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// Binds `v` to pattern `p`: a binding (the value stored into its slot), `_` (dropped), a
    /// tuple pattern or an array pattern (`[a, _, b]`) taken apart from the aggregate's place,
    /// by a work list; every other irrefutable pattern (a struct or only-variant pattern, `&p`,
    /// an array with `..`, a tuple over a reference) by walk/matches/irrefutable.rs.
    fn bind_value(&mut self, p: PatId, v: V) -> Result<(), BuildError> {
        let mut todo = guard(CapVec::new(), self.cap_alloc);
        let mut parts = guard(CapVec::new(), self.cap_alloc);
        with alloc = self.cap_alloc {
            todo.0.push((p, v));
        }
        while let Some((p, v)) = todo.0.pop() {
            let (elems, rest) = match self.pat(p)? {
                Pat::Wild => {
                    let t = *self.checked.pat_ty.get(p.ix()).ok_or(malformed("a pattern without a type in the record"))?;
                    let g = self.ground_ty(t).map_err(|error| Self::pat_ty_err(p, error))?;
                    if self.needs_drop(g).map_err(|error| Self::pat_ty_err(p, error))? {
                        return Err(BuildError::UnsupportedPat { pat: p, what: "a `_` pattern over a value that needs drop" });
                    }
                    continue;
                }
                Pat::Bind { sub: None, .. } => {
                    if self.do_co.is_some()
                        && matches!(v, V::Scalar(_) | V::None)
                        && self.can_ssa_local(p)?
                    {
                        let slot = self.pat_state.ssa_locals_mut().get_mut(p.ix()).ok_or(malformed("a pattern index past `ssa_locals`"))?;
                        *slot = Some(v);
                        continue;
                    }
                    let (home, repr) = self.bind(p)?;
                    let at = self.home(home);
                    self.store(v, repr, at)?;
                    continue;
                }
                Pat::Bind { sub: Some(_), .. } => {
                    self.bind_irrefutable(p, v)?;
                    continue;
                }
                Pat::Tuple { elems, rest } => (elems, rest),
                Pat::Slice { elems, rest: None } => (elems, None),
                // An array with `..`, a struct or only-variant pattern, `&p`: the irrefutable
                // binder, by the match builder's projection.
                Pat::Slice { rest: Some(_), .. }
                | Pat::Struct { .. }
                | Pat::Record { .. }
                | Pat::TupleStruct { .. }
                | Pat::Ref { .. }
                | Pat::Path(_) => {
                    self.bind_irrefutable(p, v)?;
                    continue;
                }
                _ => {
                    return Err(BuildError::UnsupportedPat {
                        pat: p,
                        what: "a pattern other than a binding, `_`, a tuple, an array, a struct, a variant, a path or a `&` pattern",
                    });
                }
            };
            let subs = self.body.pat_lists.get(elems.range()).ok_or(malformed("a pattern's elements past `pat_lists`"))?;
            let t = *self.checked.pat_ty.get(p.ix()).ok_or(malformed("a pattern without a type in the record"))?;
            let g = self.ground_ty(t).map_err(|error| Self::pat_ty_err(p, error))?;
            let node = self.ground_node(g).map_err(|error| Self::pat_ty_err(p, error))?;
            let repr = self.repr(g).map_err(|error| Self::pat_ty_err(p, error))?;
            let tuple = matches!(self.pat(p)?, Pat::Tuple { .. });
            match (node, tuple) {
                (PNode::Tuple(_), true) | (PNode::Array(..), false) => {}
                (PNode::Slice(_), false) => {
                    return Err(BuildError::UnsupportedPat { pat: p, what: "a slice pattern of a slice" });
                }
                // Over a reference ("Binding modes": dereferenced, bindings by `ref`).
                (PNode::Ref(..), _) => {
                    self.bind_irrefutable(p, v)?;
                    continue;
                }
                _ => return Err(malformed("a tuple or array pattern of a type of another shape")),
            }
            // Each part's offset and representation, in element order.
            parts.0.clear();
            match repr {
                // A zero-sized aggregate: no part has a value.
                Repr::None => {
                    let n = match node {
                        PNode::Tuple(l) => l.len,
                        PNode::Array(_, n) => {
                            let n = self.ground_len(n).map_err(|error| Self::pat_ty_err(p, error))?;
                            u32::try_from(n).map_err(|_| malformed("an array of 2^32 elements or more"))?
                        }
                        // The match above let through only a tuple or an array.
                        _ => return Err(malformed("a zero-sized tuple or array pattern of another type")),
                    };
                    with alloc = self.cap_alloc {
                        parts.0.resize(n as usize, (0u32, Repr::None));
                    }
                }
                Repr::Agg(l) => match self.layouts.0[l as usize].shape {
                    Shape::Fields { first, len } => {
                        for i in first..first + len {
                            let (_, off, r) = self.layout_fields.0[i as usize];
                            with alloc = self.cap_alloc {
                                parts.0.push((off, r));
                            }
                        }
                    }
                    Shape::Array { elem, len, stride } => {
                        for i in 0..len {
                            with alloc = self.cap_alloc {
                                parts.0.push((i * stride, elem));
                            }
                        }
                    }
                    Shape::Enum { .. } | Shape::WitnessByVal { .. } | Shape::WitnessSinglePayloadEnum { .. } | Shape::WitnessMultiPayloadEnum { .. } => {
                        return Err(malformed("a tuple or array pattern of an enum or witness type"))
                    }
                },
                _ => return Err(malformed("a tuple or array pattern of a scalar")),
            }
            let n = parts.0.len();
            let fits = match rest {
                Some(_) => subs.len() <= n,
                None => subs.len() == n,
            };
            if !fits {
                return Err(match (tuple, rest) {
                    (false, _) => BuildError::UnsupportedPat { pat: p, what: "an array pattern with `..` or of another length" },
                    _ => malformed("a tuple pattern of another arity than its type"),
                });
            }
            if let Some(r) = rest {
                let skipped = r as usize..r as usize + (n - subs.len());
                if parts.0[skipped].iter().any(|&(_, r)| self.repr_needs_drop(r)) {
                    return Err(BuildError::UnsupportedPat { pat: p, what: "a `..` pattern over a part that needs drop" });
                }
            }
            let at = match repr {
                Repr::Agg(_) => Some(self.place(v, repr)?),
                _ => None,
            };
            for (j, &sub) in subs.iter().enumerate().rev() {
                let k = match rest {
                    Some(r) if j >= r as usize => n - (subs.len() - j),
                    _ => j,
                };
                let (off, r) = parts.0[k];
                let part = match at {
                    Some((base, at)) => {
                        let at = (base, at + off as i32);
                        self.load(r, at)
                    }
                    None => V::None,
                };
                // A part whose pattern peels references off it (`let (Foo { a }, n) = (&foo, 1);`,
                // including wide references held as `Repr::Agg`) is bound at the part's own type
                // (`bind_irrefutable_at`).
                if matches!(r, Repr::Ptr | Repr::Agg(_)) && self.peels_refs(sub)? {
                    let pg = match (repr, node) {
                        (Repr::Agg(l), PNode::Tuple(_)) => match self.layouts.0[l as usize].shape {
                            Shape::Fields { first, .. } => self.layout_field_tys.0[first as usize + k],
                            _ => return Err(malformed("a tuple not laid out as fields")),
                        },
                        (_, PNode::Array(elem, _)) => elem,
                        _ => return Err(malformed("a tuple or array pattern of a type of another shape")),
                    };
                    if matches!(self.ground_node(pg).map_err(|error| Self::pat_ty_err(sub, error))?, PNode::Ref(..)) {
                        self.bind_irrefutable_at(sub, part, pg)?;
                        continue;
                    }
                }
                with alloc = self.cap_alloc {
                    todo.0.push((sub, part));
                }
            }
        }
        Ok(())
    }

    // Drops (lib.rs, "Drops").

    /// Whether ground type `g` needs drop.
    fn needs_drop(&mut self, mut g: PTy) -> Result<bool, TyErr> {
        // A trait object's concrete destructor is only known at run time; a coroutine's drop is
        // its pass's `drop` reading the state tag; a slice `[U]` drops iff `U` drops (drop_facts.rs).
        for _ in 0..64 {
            match self.ground_node(g)? {
                PNode::Dynamic(_) | PNode::Coroutine { .. } => return Ok(true),
                PNode::Foreign(key)
                    if crate::vtable::witness_byval_param_index(key)
                        .is_some_and(|p| self.has_witness_bound_for(p)) =>
                {
                    return Ok(true);
                }
                PNode::Slice(elem) => g = elem,
                _ => break,
            }
        }
        if !self.is_agg(g)? {
            return Ok(false);
        }
        let l = self.layout(g)?;
        Ok(self.layouts.0[l as usize].needs_drop)
    }

    /// Whether a value of `repr` needs drop: its type's answer, read from the type's own row.
    /// `Repr::None` is never a type that needs drop (`repr` holds those as `Agg`, whatever
    /// their size), so this equals `needs_drop` of the type for every type `repr` accepts.
    fn repr_needs_drop(&self, repr: Repr) -> bool {
        match repr {
            Repr::Agg(l) => self.layouts.0[l as usize].needs_drop,
            _ => false,
        }
    }

    /// Calls the drop glue of ground type `g` on the value at `at`: `drop_in_place::<g>`.
    /// Drop glue (`Kind::DropGlue`) always takes the plain one-pointer ABI `(ptr) -> ()`
    /// with no hidden `Location` parameter. Elides the call statically when `!needs_drop::<g>()`.
    fn drop_at(&mut self, g: PTy, at: (Value, i32)) -> Result<(), BuildError> {
        if let Ok(PNode::Foreign(key)) = self.ground_node(g)
            && let Some(param_index) = crate::vtable::witness_byval_param_index(key)
            && self.has_witness_bound_for(param_index)
        {
            let witness = self.witness_val_for(param_index)?;
            let p = self.address(at);
            return self.dyn_glue(p, witness);
        }
        if !self.needs_drop(g).map_err(|error| match error {
            TyErr::Unsupported(what) => BuildError::UnsupportedSig { what },
            TyErr::Malformed(what) => malformed(what),
            TyErr::Other(error) => error,
        })? {
            return Ok(());
        }
        if let Some(l) = self.find_layout(g)
            && self.layouts.0[l as usize].shape.witness_enum()
        {
            let p = self.address(at);
            return self.drop_parts(l as usize, p);
        }
        let item = self.adts.lang_fn(DROP_FN).ok_or(BuildError::NoLangFn { expr: None, name: DROP_FN })?;
        let args = self.ground.intern_list(&[g]).map_err(|_| malformed("the ground table is full"))?;
        let p = self.address(at);
        self.call_ptr(Instance { item, args }, p)
    }

    /// A drop-glue call of `instance` (`drop_in_place::<T>`), always one pointer parameter and
    /// no result, with `p`: plain, or an `invoke` when an unwind ladder says so
    /// (walk/unwind_ladder.rs `drop_call`).
    fn call_ptr(&mut self, instance: Instance, p: Value) -> Result<(), BuildError> {
        let place = self.ref_place(instance);
        let reference = self.b.reference(RefKind::Func, place);
        let sig = self.b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
        self.drop_call(Callee::Direct(reference), sig, &[p])
    }

    /// Calls a type's `Drop::drop` impl (`instance`) on `p`, appending the hidden
    /// `&'static Location<'static>` parameter last when `instance` is `#[track_caller]`.
    fn call_drop_impl(&mut self, instance: Instance, p: Value) -> Result<(), BuildError> {
        let loc = self.drop_caller_arg(instance)?;
        let place = self.ref_place(instance);
        let reference = self.b.reference(RefKind::Func, place);
        match loc {
            Some(loc) => {
                let sig = self.b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
                self.drop_call(Callee::Direct(reference), sig, &[p, loc])
            }
            None => {
                let sig = self.b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
                self.drop_call(Callee::Direct(reference), sig, &[p])
            }
        }
    }

    /// Binding `p`, just bound (`init`) or declared without a value, joins the innermost drop
    /// scope if its type needs drop; a binding with a flag has it set here, at its `let`,
    /// which every use of the binding comes after.
    fn own(&mut self, p: PatId, init: bool) -> Result<(), BuildError> {
        let t = *self.checked.local_ty.get(p.ix()).ok_or(malformed("a binding without a type in the record"))?;
        let g = self.ground_ty(t).map_err(|error| Self::pat_ty_err(p, error))?;
        if !self.needs_drop(g).map_err(|error| Self::pat_ty_err(p, error))? {
            self.own_kept(p, init);
            return Ok(());
        }
        let (_, repr) = self.pat_state.slots()[p.ix()].ok_or(malformed("a binding owned before it has a home"))?;
        // `repr` holds every type that needs drop in memory (`Layout::placed`), whatever its size.
        if repr == Repr::None {
            return Err(malformed("a binding whose type needs drop held as no value"));
        }
        if self.pat_state.owned().get(p.ix()).copied().and_then(LocalOwn::as_drop).is_some() {
            return Err(malformed("a binding owned twice"));
        }
        let flag = if self.pat_flag(p.ix(), PAT_NEEDS_FLAG).unwrap_or(false) {
            let slot = self.b.slot(1, 0, SlotKind::Named);
            self.name_flag(slot, blaze_typeck::borrow_air::identity::Identity::Binding(p));
            let at = self.b.slot_addr(slot);
            let v = self.b.iconst(Ty::I8, u128::from(init));
            self.b.store(Flags::NONE, v, at, 0, MemAttrs::aligned(0));
            Some(slot)
        } else {
            None
        };
        let rest = if self.pat_flag(p.ix(), PAT_PARTIAL).unwrap_or(false) {
            let slot = self.alloc_mask_slot();
            self.name_rest(slot, blaze_typeck::borrow_air::identity::Identity::Binding(p));
            self.record_mask_decl_loop(slot);
            Some(slot)
        } else {
            None
        };
        self.pat_state.owned_mut()[p.ix()] = LocalOwn::Drop(Owned { ty: g, flag, rest });
        if let Some(slot) = rest {
            self.preregister_local_parts(p, g, slot)?;
        }
        self.hold_all(p);
        self.set_pat_flag(p.ix(), PAT_INIT, init);
        self.set_du(p.ix(), !init);
        with alloc = self.cap_alloc {
            self.scope_pats.0.push(Held::Pat(p));
        }
        Ok(())
    }

    /// Registers a non-dropping local binding `p`'s slot (if any) in `scope_slots` at the
    /// current drop scope depth so coroutine lowering ends its storage when the scope closes.
    pub(in crate::walk) fn track_local_slot(&mut self, p: PatId) {
        if self.co.is_none() || self.captured_whole(p) {
            return;
        }
        let depth = self.scope_marks.0.len();
        if depth == 0 {
            return;
        }
        let Some((home, _)) = self.pat_state.slots().get(p.ix()).copied().flatten() else { return };
        let slot = match home {
            Home::Slot(s) => Some(s),
            Home::At(v, off) => self.whole_slot((v, off)),
            Home::Indirect(..) => None,
        };
        if let Some(s) = slot
            && !self.scope_slots.0.contains(&(depth, s, None))
        {
            with alloc = self.cap_alloc {
                self.scope_slots.0.push((depth, s, None));
            }
        }
    }

    /// Marks binding `p` whose type needs no drop (e.g. `ManuallyDrop<T>`) as owned by this body,
    /// allocating its field-flags word when a dropping part moves out of it (`partial`).
    fn own_kept(&mut self, p: PatId, init: bool) {
        self.track_local_slot(p);
        let Some(&existing) = self.pat_state.owned().get(p.ix()) else { return };
        if !self.pat_flag(p.ix(), PAT_PARTIAL).unwrap_or(false) {
            self.pat_state.owned_mut()[p.ix()] = LocalOwn::Kept;
            return;
        }
        let slot = match existing {
            LocalOwn::KeptFlags(slot) => slot,
            LocalOwn::None | LocalOwn::Kept | LocalOwn::Drop(_) => {
                let slot = self.alloc_mask_slot();
                self.pat_state.owned_mut()[p.ix()] = LocalOwn::KeptFlags(slot);
                self.record_mask_decl_loop(slot);
                slot
            }
        };
        self.name_rest(slot, blaze_typeck::borrow_air::identity::Identity::Binding(p));
        if self.co.is_some() {
            let depth = self.scope_marks.0.len();
            if depth > 0 && !self.scope_slots.0.contains(&(depth, slot, None)) {
                with alloc = self.cap_alloc {
                    self.scope_slots.0.push((depth, slot, None));
                }
            }
        }
        self.store_mask_words(slot, if init { u64::MAX } else { 0 });
    }

    /// The field-flags word of binding `p`, whether its type needs drop (`Owned::rest`) or not
    /// (`LocalOwn::KeptFlags`, e.g. `ManuallyDrop<T>`).
    fn field_mask(&self, p: PatId) -> Option<SlotId> {
        match self.pat_state.owned().get(p.ix()).copied() {
            Some(LocalOwn::Drop(o)) => o.rest,
            Some(LocalOwn::KeptFlags(slot)) => Some(slot),
            Some(LocalOwn::None | LocalOwn::Kept) | None => None,
        }
    }

    /// Whether binding `p` is owned by this body (not a borrowed or non-`FnOnce` capture),
    /// whether its own type needs drop or not (`ManuallyDrop<T>`).
    fn local_is_owned(&self, p: PatId) -> bool {
        !matches!(self.pat_state.owned().get(p.ix()).copied(), None | Some(LocalOwn::None))
    }

    /// Whether binding `p` is owned by this body and its type needs drop.
    fn local_drops(&self, p: PatId) -> bool {
        self.pat_state.owned().get(p.ix()).copied().and_then(LocalOwn::as_drop).is_some()
    }

    /// Sets every field flag of binding `p`, if it has them: it holds all of its value again
    /// (its `let`, an assignment over it).
    fn hold_all(&mut self, p: PatId) {
        if let Some(slot) = self.field_mask(p) {
            self.store_mask_words(slot, u64::MAX);
        }
    }

    /// The bit of field `j` of variant `variant` of enum layout `l` in a field-flag bitset:
    /// variants share `0..max_variant_fields` because an enum holds one active variant at runtime
    /// (switched on by discriminant before testing bits, and `hold_all` resets on overwrite);
    /// `None` at or past `REST_BITS`.
    fn field_bit(&self, l: u32, variant: u32, j: u32) -> Result<Option<u32>, BuildError> {
        let Some((first, len)) = self.layouts.0[l as usize].shape.enum_rows() else {
            return Err(malformed("field flags of other than an enum"));
        };
        if variant >= len {
            return Err(malformed("a variant index past its enum's variants"));
        }
        let fl = self.layout_variants.0[(first + variant) as usize].1;
        if j >= fl {
            return Err(malformed("a field index past its variant's fields"));
        }
        Ok(Some(j).filter(|&b| b < crate::coroutine_state::REST_BITS))
    }

    /// Drops what the binding of ground type `g` at `at` holds: all of it, or with field flags
    /// `rest`, each field of the live variant whose flag is set, in declaration order.
    fn drop_owned(&mut self, g: PTy, at: (Value, i32), rest: Option<SlotId>) -> Result<(), BuildError> {
        let Some(slot) = rest else { return self.drop_at(g, at) };
        // A match by tests moved parts out of it (walk/moves.rs), or it is not an enum.
        if self.moves_take(g, slot)? {
            return self.drop_moved(g, at, slot, true);
        }
        let l = self.layout(g).map_err(|_| malformed("a binding with field flags and no layout"))?;
        let Some((first, len)) = self.layouts.0[l as usize].shape.enum_rows() else {
            return Err(malformed("field flags on other than an enum"));
        };
        let exit = self.create();
        let mut cases = with alloc = self.cap_alloc {
            guard(CapVec::with_capacity(len as usize), self.cap_alloc)
        };
        let mut bodies = with alloc = self.cap_alloc {
            guard(CapVec::with_capacity(len as usize), self.cap_alloc)
        };
        for v in 0..len {
            let (ff, fl) = self.layout_variants.0[(first + v) as usize];
            if !self.fields_need_drop(ff, fl) {
                continue;
            }
            let block = self.create();
            with alloc = self.cap_alloc {
                cases.0.push((self.variant_case(l, v)?, block));
            }
            with alloc = self.cap_alloc {
                bodies.0.push((block, v, ff, fl));
            }
        }
        let d = self.read_variant_discriminant(l, at)?;
        self.switch(d, exit, &cases.0);
        for &(block, v, ff, fl) in bodies.0.iter() {
            self.begin(block);
            let (_, _, tag) = self.variant_rows(l, v)?;
            for j in 0..fl {
                let (_, _, repr) = self.layout_fields.0[(ff + j) as usize];
                let Repr::Agg(fr) = repr else { continue };
                if !self.layouts.0[fr as usize].needs_drop {
                    continue;
                }
                let ft = self.layouts.0[fr as usize].ty;
                // A field past `REST_BITS` is never moved (`arm` refuses it), so always held.
                let Some(bit) = self.field_bit(l, v, j)? else {
                    let part = self.variant_field_place(l, ff + j, at)?;
                    let part = self.canonical_variant_field(tag, v, repr, part);
                    self.drop_at(ft, part)?;
                    continue;
                };
                let set = self.test_bit(slot, bit);
                let yes = self.create();
                let next = self.create();
                self.br(set, (yes, &[]), (next, &[]));
                self.begin(yes);
                let part = self.variant_field_place(l, ff + j, at)?;
                let part = self.canonical_variant_field(tag, v, repr, part);
                self.drop_at(ft, part)?;
                self.jump(next, &[]);
                self.begin(next);
            }
            self.jump(exit, &[]);
        }
        self.begin(exit);
        Ok(())
    }

    /// Drops what an arm left of a temporary scrutinee (`Held::Rest`): its variant is known,
    /// so its fields not moved out are dropped with no flag; nothing moved, the whole value.
    fn drop_rest(&mut self, at: (Value, i32), l: u32, variant: Option<u32>, moved: moves::FieldBits) -> Result<(), BuildError> {
        let Some(v) = variant else {
            let g = self.layouts.0[l as usize].ty;
            return self.drop_at(g, at);
        };
        let (ff, fl, tag) = self.variant_rows(l, v)?;
        for j in 0..fl {
            let (_, off, repr) = self.layout_fields.0[(ff + j) as usize];
            let Repr::Agg(fr) = repr else { continue };
            // A field past `REST_BITS` is never moved (`arm` refuses it).
            let gone = self.field_bit(l, v, j)?.is_some_and(|bit| moved.contains(bit));
            if self.layouts.0[fr as usize].needs_drop && !gone {
                let ft = self.layouts.0[fr as usize].ty;
                let part = self.canonical_variant_field(tag, v, repr, (at.0, at.1 + off as i32));
                self.drop_at(ft, part)?;
            }
        }
        Ok(())
    }

    /// Drops drop-scope entry `h`: a binding (`drop_local`), or an arm's rest.
    fn drop_held(&mut self, h: Held, kill: bool) -> Result<(), BuildError> {
        match h {
            Held::Pat(p) => self.drop_local(p, kill),
            Held::Rest { at, l, variant, moved } => self.drop_rest(at, l, variant, moved),
            Held::Moved { at, g, mask } => self.drop_moved(g, at, mask, false),
            Held::Temp { at, l, flag } => self.drop_temp(at, l, flag),
            Held::EnvPlace(j) => self.drop_env_place(j, kill),
        }
    }

    /// Every binding of pattern `p`, just bound, joins the innermost drop scope, in order.
    fn own_pat(&mut self, p: PatId) -> Result<(), BuildError> {
        let mut todo = guard(CapVec::new(), self.cap_alloc);
        with alloc = self.cap_alloc {
            todo.0.push(p);
        }
        while let Some(p) = todo.0.pop() {
            let subs = match self.pat(p)? {
                Pat::Bind { sub, .. } => {
                    self.own(p, true)?;
                    with alloc = self.cap_alloc {
                        todo.0.extend_from_iter(sub);
                    }
                    continue;
                }
                Pat::Ref { inner, .. } => {
                    with alloc = self.cap_alloc {
                        todo.0.push(inner);
                    }
                    continue;
                }
                Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                    let fps = self.body.field_pats.get(fields.range()).ok_or(malformed("a struct pattern's fields past `field_pats`"))?;
                    with alloc = self.cap_alloc {
                        todo.0.extend_from_iter(fps.iter().rev().map(|fp| fp.pat));
                    }
                    continue;
                }
                Pat::Tuple { elems, .. } | Pat::TupleStruct { elems, .. } | Pat::Slice { elems, .. } => elems,
                _ => continue,
            };
            let subs = self.body.pat_lists.get(subs.range()).ok_or(malformed("a pattern's elements past `pat_lists`"))?;
            with alloc = self.cap_alloc {
                todo.0.extend_from_iter(subs.iter().rev().copied());
            }
        }
        Ok(())
    }

    /// Emits `slot_dead` on any binding slots allocated for `p` (e.g. on a match guard's
    /// false edge before jumping to the next arm, where `own_pat` never ran and `ScopeEnd`
    /// will not execute).
    fn end_pat_slots(&mut self, p: PatId) -> Result<(), BuildError> {
        let mut todo = guard(CapVec::new(), self.cap_alloc);
        with alloc = self.cap_alloc {
            todo.0.push(p);
        }
        while let Some(p) = todo.0.pop() {
            let subs = match self.pat(p)? {
                Pat::Bind { sub, .. } => {
                    if let Some((home, _)) = self.pat_state.slots().get(p.ix()).copied().flatten() {
                        let slot = match home {
                            Home::Slot(s) => Some(s),
                            Home::At(val, off) => self.whole_slot((val, off)),
                            Home::Indirect(..) => None,
                        };
                        if let Some(s) = slot && !self.vals_use_slot(s) {
                            self.b.slot_dead(s);
                        }
                    }
                    with alloc = self.cap_alloc {
                        todo.0.extend_from_iter(sub);
                    }
                    continue;
                }
                Pat::Ref { inner, .. } => {
                    with alloc = self.cap_alloc {
                        todo.0.push(inner);
                    }
                    continue;
                }
                Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                    let fps = self.body.field_pats.get(fields.range()).ok_or(malformed("a struct pattern's fields past `field_pats`"))?;
                    with alloc = self.cap_alloc {
                        todo.0.extend_from_iter(fps.iter().rev().map(|fp| fp.pat));
                    }
                    continue;
                }
                Pat::Or { alts } => alts,
                Pat::Tuple { elems, .. } | Pat::TupleStruct { elems, .. } | Pat::Slice { elems, .. } => elems,
                _ => continue,
            };
            let subs = self.body.pat_lists.get(subs.range()).ok_or(malformed("a pattern's elements past `pat_lists`"))?;
            with alloc = self.cap_alloc {
                todo.0.extend_from_iter(subs.iter().rev().copied());
            }
        }
        Ok(())
    }

    /// Whether binding `p` is owned by this body, needs drop, and has a runtime drop flag slot.
    fn has_drop_flag(&self, p: PatId) -> bool {
        matches!(self.pat_state.owned().get(p.ix()).copied().and_then(LocalOwn::as_drop), Some(Owned { flag: Some(_), .. }))
    }

    /// Stores `on` into binding `p`'s flag, if it has one.
    fn set_flag(&mut self, p: PatId, on: bool) {
        if on {
            self.set_du(p.ix(), false);
        }
        if let Some(Owned { flag: Some(slot), .. }) = self.pat_state.owned().get(p.ix()).copied().and_then(LocalOwn::as_drop) {
            let at = self.b.slot_addr(slot);
            let v = self.b.iconst(Ty::I8, u128::from(on));
            self.b.store(Flags::NONE, v, at, 0, MemAttrs::aligned(0));
        }
    }

    /// Drops binding `p` if it is initialized: statically, or by its flag (cleared on the way,
    /// so a scope entered again starts clean). `kill`: its scope ends, it is not initialized
    /// after (an early exit leaves the state of the code that follows it as it was).
    fn drop_local(&mut self, p: PatId, kill: bool) -> Result<(), BuildError> {
        let Some(o) = self.pat_state.owned().get(p.ix()).copied().and_then(LocalOwn::as_drop) else { return Ok(()) };
        let (home, _) = self.pat_state.slots()[p.ix()].ok_or(malformed("an owned binding without a home"))?;
        match o.flag {
            None => {
                if self.pat_flag(p.ix(), PAT_INIT).unwrap_or(false) {
                    let at = self.home(home);
                    self.drop_owned(o.ty, at, o.rest)?;
                }
                if kill {
                    self.set_pat_flag(p.ix(), PAT_INIT, false);
                }
            }
            Some(slot) => {
                if self.is_du(p.ix()) {
                    return Ok(());
                }
                let fa = self.b.slot_addr(slot);
                let f = self.b.load(Ty::I8, Flags::NONE, fa, 0, MemAttrs::aligned(0));
                let zero = self.b.iconst(Ty::I8, 0);
                let set = self.b.icmp(IntCond::Ne, f, zero);
                let yes = self.create();
                let join = self.create();
                self.br(set, (yes, &[]), (join, &[]));
                self.begin(yes);
                let at = self.home(home);
                self.drop_owned(o.ty, at, o.rest)?;
                self.set_flag(p, false);
                self.jump(join, &[]);
                self.begin(join);
                if kill {
                    self.set_du(p.ix(), true);
                }
            }
        }
        Ok(())
    }

    /// Where leaving `t` (`break` or `continue`) starts dropping in `scope_pats`: the earliest
    /// drop scope or temporary scope opened inside `t` (a `loop` body's temporary scope opens
    /// before its block's drop scope, so `insert_held` places its temporaries before
    /// `scope_marks[t.depth]`).
    fn target_start(&self, t: Target) -> Result<usize, BuildError> {
        let scope_depth = usize::try_from(t.depth).map_err(|_| malformed("a target depth past `usize`"))?;
        let temp_depth = usize::try_from(t.temp_depth).map_err(|_| malformed("a target temporary depth past `usize`"))?;
        let scope = match self.scope_marks.0.get(scope_depth) {
            Some(&m) => usize::try_from(m).map_err(|_| malformed("a scope mark past `usize`"))?,
            None => self.scope_pats.0.len(),
        };
        let temp = match self.temp_marks.0.get(temp_depth) {
            Some(&m) => usize::try_from(m).map_err(|_| malformed("a temporary mark past `usize`"))?,
            None => self.scope_pats.0.len(),
        };
        Ok(scope.min(temp))
    }

    /// Whether a binding from `start` of `scope_pats` on may be dropped here.
    fn pending_from(&self, start: usize) -> bool {
        self.scope_pats.0[start..].iter().any(|&h| self.held_pending(h))
    }

    /// Whether any `defer` block is registered at or inside drop scope `min_depth`.
    fn has_defers_from(&self, min_depth: usize) -> bool {
        self.defer_scopes.0.last().is_some_and(|&(d, _)| d >= min_depth)
    }

    /// Evaluates one popped `defer` body `body` iteratively on `self.work`, discarding (and
    /// dropping if needed) its result. `body` has already been popped from `self.defer_scopes`
    /// so nested defers inside `body` run cleanly in their own inner scope without looping.
    fn eval_defer_body(&mut self, body: ExprId) -> Result<(), BuildError> {
        if !self.live {
            return Ok(());
        }
        let work_base = self.work.0.len();
        let vals_base = self.vals.0.len();
        let saved_task_at = self.task_at;
        with alloc = self.cap_alloc {
            self.work.0.push(Task::DropValue(body));
            self.work.0.push(Task::Eval(body));
        }
        while self.work.0.len() > work_base {
            let Some(task) = self.work.0.pop() else { break };
            self.note_task(&task);
            if let Some(e) = state_names::task_expr(&task) {
                self.task_at = Some(e);
            }
            self.step(task)?;
        }
        self.task_at = saved_task_at;
        if self.vals.0.len() != vals_base {
            return Err(malformed("a `defer` body left values on the stack"));
        }
        Ok(())
    }

    /// Pops and runs all `defer` bodies registered at `scope_depth >= min_depth` in strict LIFO
    /// order for a scope that is closing (`Task::ScopeEnd`). Even in unreachable code, dead
    /// entries are popped so they never leak into sibling branches.
    fn run_defers_closing(&mut self, min_depth: usize) -> Result<(), BuildError> {
        const MAX_DEFER_STEPS: usize = 4096;
        let mut steps = 0usize;
        while self.defer_scopes.0.last().is_some_and(|&(d, _)| d >= min_depth) {
            let Some((_, body)) = self.defer_scopes.0.pop() else { break };
            if self.live {
                steps += 1;
                if steps > MAX_DEFER_STEPS {
                    return Err(malformed("too many nested `defer` executions in one scope exit"));
                }
                self.eval_defer_body(body)?;
            }
        }
        Ok(())
    }

    /// Runs all `defer` bodies registered at `scope_depth >= min_depth` in strict LIFO order for
    /// a non-closing exit (`return`, `break`, `continue`, or coroutine cancel). Restores the
    /// popped `defer_scopes` suffix and static `init` vector afterward so sibling branches and
    /// enclosing normal exits still see their registered defers intact.
    pub(super) fn run_defers_leaving(&mut self, min_depth: usize) -> Result<(), BuildError> {
        if !self.live || !self.has_defers_from(min_depth) {
            return Ok(());
        }
        let keep = self.defer_scopes.0.partition_point(|&(d, _)| d < min_depth);
        let mut saved_defers = with alloc = self.cap_alloc {
            guard(CapVec::with_capacity(self.defer_scopes.0.len() - keep), self.cap_alloc)
        };
        if let Some(tail) = self.defer_scopes.0.get(keep..) {
            with alloc = self.cap_alloc {
                saved_defers.0.extend_from_slice(tail);
            }
        }
        let mut saved_init = with alloc = self.cap_alloc {
            guard(CapVec::with_capacity(self.pat_state.len()), self.cap_alloc)
        };
        with alloc = self.cap_alloc {
            saved_init.0.extend_from_slice(self.pat_state.flags());
        }
        let result = self.run_defers_closing(min_depth);
        self.defer_scopes.0.truncate(keep);
        with alloc = self.cap_alloc {
            self.defer_scopes.0.extend_from_slice(&saved_defers.0);
        }
        for (dst, &src) in self.pat_state.flags_mut().iter_mut().zip(saved_init.0.iter()) {
            *dst = (*dst & !PAT_INIT) | (src & PAT_INIT);
        }
        result
    }

    /// Drops the entries from `start` of `scope_pats` on, last declared first, for an exit
    /// that leaves their scopes (`break`, `continue`, `return`), each with its unwind ladder
    /// (walk/unwind_ladder.rs `drop_scope`).
    fn drop_from(&mut self, start: usize) -> Result<(), BuildError> {
        self.drop_scope(start, false)
    }

    /// A value about to outlive the drops of the bindings from `start` on: an aggregate place is
    /// copied out first, as it may be one of theirs (a field of a binding the drop changes).
    /// Settles `v` (of `repr`) leaving drop scope `(mark, depth)`: copies an aggregate place into
    /// a fresh temporary slot when the scope has pending drops (`pending_from(mark)`), pending
    /// `defer`s (`has_defers_from(depth)`), or, in a coroutine body, when `v` is backed by a slot
    /// owned by this closing scope, so the scope's local slot can end (`slot_dead`) and the
    /// outgoing value lives in a `SlotKind::Temp`.
    fn settle_scope(&mut self, v: V, repr: Repr, mark: usize, depth: usize) -> Result<V, BuildError> {
        let in_closing_scope = self.live
            && self.co.is_some()
            && matches!(repr, Repr::Agg(_))
            && match v {
                V::Place(p, _) => self.value_slot(p).is_some_and(|s| {
                    self.scope_slots.0.iter().any(|&(d, x, _)| d >= depth && x == s)
                        || self.scope_pats.0.get(mark..).is_some_and(|held| {
                            held.iter().any(|&h| match h {
                                Held::Pat(pat) => match self.pat_state.slots().get(pat.ix()).copied().flatten() {
                                    Some((Home::Slot(x), _)) => x == s,
                                    Some((Home::At(val, off), _)) => self.whole_slot((val, off)) == Some(s),
                                    Some((Home::Indirect(..), _)) | None => false,
                                },
                                _ => false,
                            })
                        })
                }),
                _ => false,
            };
        if !in_closing_scope && !self.pending_from(mark) && !self.has_defers_from(depth) {
            return Ok(v);
        }
        match (v, repr) {
            (V::Place(..), Repr::Agg(_)) => {
                let at = self.temp(repr);
                self.store(v, repr, at)?;
                self.end_temp_val(v);
                Ok(V::Place(at.0, at.1))
            }
            _ => Ok(v),
        }
    }

    fn settle(&mut self, v: V, repr: Repr, start: usize) -> Result<V, BuildError> {
        if !self.pending_from(start) {
            return Ok(v);
        }
        match (v, repr) {
            (V::Place(..), Repr::Agg(_)) => {
                let at = self.temp(repr);
                self.store(v, repr, at)?;
                self.end_temp_val(v);
                Ok(V::Place(at.0, at.1))
            }
            _ => Ok(v),
        }
    }

    fn settle_leaving(&mut self, v: V, repr: Repr, start: usize, defer_depth: usize) -> Result<V, BuildError> {
        if !self.pending_from(start) && !self.has_defers_from(defer_depth) {
            return Ok(v);
        }
        match (v, repr) {
            (V::Place(..), Repr::Agg(_)) => {
                let at = self.temp(repr);
                self.store(v, repr, at)?;
                self.end_temp_val(v);
                Ok(V::Place(at.0, at.1))
            }
            _ => Ok(v),
        }
    }

    /// Pushes a copy of `self.definitely_uninit` onto `self.du_pool` and returns its start index.
    fn du_push(&mut self) -> usize {
        let start = self.du_pool.0.len();
        with alloc = self.cap_alloc {
            self.du_pool.0.extend_from_slice(&self.definitely_uninit.0);
        }
        start
    }

    /// Pushes an all-ones identity slice (the top of the `&` meet lattice) onto `self.du_pool`.
    fn du_push_true(&mut self) -> usize {
        let start = self.du_pool.0.len();
        let n = self.definitely_uninit.0.len();
        with alloc = self.cap_alloc {
            self.du_pool.0.resize(start + n, u64::MAX);
        }
        start
    }

    /// Restores `self.definitely_uninit` from the slice at `start` in `self.du_pool`.
    fn du_restore(&mut self, start: usize) {
        let n = self.definitely_uninit.0.len();
        if let Some(src) = self.du_pool.0.get(start..start + n) {
            self.definitely_uninit.0.copy_from_slice(src);
        }
    }

    /// Intersects `self.definitely_uninit` into the slice at `dst_start` in `self.du_pool`.
    fn du_intersect_into(&mut self, dst_start: usize) {
        let n = self.definitely_uninit.0.len();
        if let Some(dst) = self.du_pool.0.get_mut(dst_start..dst_start + n) {
            for (d, &s) in dst.iter_mut().zip(self.definitely_uninit.0.iter()) {
                *d &= s;
            }
        }
    }

    /// Opens a `BranchDu` frame on `self.if_du` for an `if` or `if let`.
    fn du_if_enter(&mut self) {
        let entry = self.du_push();
        let join = self.du_push_true();
        with alloc = self.cap_alloc {
            self.if_du.0.push(BranchDu { entry, join, any_live: false });
        }
    }

    /// Opens a `BranchDu` frame on `self.match_du` for a `match`.
    pub(super) fn du_match_enter(&mut self) {
        let entry = self.du_push();
        let join = self.du_push_true();
        with alloc = self.cap_alloc {
            self.match_du.0.push(BranchDu { entry, join, any_live: false });
        }
    }

    /// Before a condition link or match guard may branch to `else` / next arm: conservatively
    /// intersect the current `definitely_uninit` into the innermost open `if` / `match` entry
    /// snapshot so any local initialized inside the condition/guard is not falsely treated as
    /// uninitialized on the failure branch.
    fn du_intersect_open_entries(&mut self) {
        if let Some(&top) = self.if_du.0.last() {
            self.du_intersect_into(top.entry);
        }
        if let Some(&top) = self.match_du.0.last() {
            self.du_intersect_into(top.entry);
        }
    }

    /// Folds the current `definitely_uninit` into the `break` join state of `self.targets[ti]`.
    fn du_record_break(&mut self, ti: usize) {
        let Some(slot) = self.target_du.0.get_mut(ti) else { return };
        match slot {
            Some(acc) => {
                for (a, &cur) in acc.0.iter_mut().zip(self.definitely_uninit.0.iter()) {
                    *a &= cur;
                }
            }
            None => {
                *slot = Some(with alloc = self.cap_alloc {
                    guard(CapVec::from_slice(self.definitely_uninit.0.as_slice()), self.cap_alloc)
                });
            }
        }
    }

    /// Binding `p` is used by value: a move, when its type needs drop.
    fn moved(&mut self, e: ExprId, p: PatId) -> Result<(), BuildError> {
        let Some(o) = self.pat_state.owned().get(p.ix()).copied().and_then(LocalOwn::as_drop) else { return Ok(()) };
        if o.flag.is_some() {
            self.set_flag(p, false);
            if self.live {
                self.set_du(p.ix(), true);
            }
            return Ok(());
        }
        if !self.pat_flag(p.ix(), PAT_INIT).unwrap_or(false) && self.live {
            return Err(unsupported(e, "a use of a value already moved or never assigned (borrowck's E0382)"));
        }
        self.set_pat_flag(p.ix(), PAT_INIT, false);
        Ok(())
    }

    /// The binding place expression `e` names, through parentheses.
    fn local_of(&self, e: ExprId) -> Result<Option<PatId>, BuildError> {
        let mut e = e;
        loop {
            match self.expr(e)? {
                Expr::Paren(inner) => e = inner,
                Expr::Local(p) => return Ok(Some(p)),
                _ => return Ok(None),
            }
        }
    }

    /// Whether binding `p` is a WHOLE binding the closure or coroutine this walk builds
    /// captures (an environment field with no projection, bound by [`Walk::bind_capture_at`]),
    /// so its home is the capture's, not a slot of this body.
    fn captured_whole(&self, p: PatId) -> bool {
        self.captured.0.contains(&p)
    }

    /// Whether `e` is a place expression (a local, a field, an index, a dereference), through
    /// parentheses.
    fn is_place_expr(&self, e: ExprId) -> Result<bool, BuildError> {
        let mut e = e;
        loop {
            match self.expr(e)? {
                Expr::Paren(inner) => e = inner,
                Expr::Local(_) | Expr::Field { .. } | Expr::TupleField { .. } | Expr::Index { .. } => return Ok(true),
                Expr::Unary { op: UnOp::Deref, .. } => return Ok(true),
                Expr::Path(_) => return Ok(matches!(self.expr_def(e), Some(Def::Static(..)))),
                _ => return Ok(false),
            }
        }
    }

    /// Which bindings get a drop flag: those with a state change (a use by value, an
    /// assignment) under a branch or a loop between it and the block that declares the
    /// binding. A use is by value unless its context is a place's (a borrow, a field's or an
    /// index's base, a compound assignment's left side, an autoref'd receiver); a context not
    /// known to be a place's counts, so the scan errs toward a flag, never away from one.
    fn scan_flags(&mut self) -> Result<(), BuildError> {
        self.scan_flags_in(None)
    }

    fn scan_flags_in(&mut self, region: Option<(&[u8], Option<(ExprId, usize)>)>) -> Result<(), BuildError> {
        let in_region = region.map(|(mask, _)| mask);
        let block_split = region.and_then(|(_, split)| split);
        let body = self.body;
        // Per expression: reset parent links and conditional-edge flags in `expr_state`.
        self.expr_state.parents_mut().fill(NO_EXPR);
        for f in self.expr_state.flags_mut() {
            *f &= !EXPR_PARENT_COND;
        }
        let mut decl = with alloc = self.cap_alloc {
            guard(CapVec::with_capacity(body.pats.len()), self.cap_alloc)
        };
        with alloc = self.cap_alloc {
            decl.0.resize(body.pats.len(), NO_EXPR);
        }
        let mut kids: Vec<(ExprId, bool), A> = Vec::new_in(self.alloc);
        let mut pats: Vec<PatId, A> = Vec::new_in(self.alloc);
        let list = |l: List| body.expr_lists.get(l.range()).ok_or(malformed("a list past `expr_lists`"));
        for (i, x) in body.exprs.iter().enumerate() {
            if in_region.is_some_and(|m| m.get(i).copied().unwrap_or(0) == 0) {
                continue;
            }
            kids.clear();
            pats.clear();
            match *x {
                Expr::Missing | Expr::Lit(_) | Expr::Local(_) | Expr::Path(_) | Expr::Continue { .. } => {}
                Expr::Paren(c) | Expr::Loop { body: c } => kids.push((c, matches!(x, Expr::Loop { .. }))),
                Expr::Block { stmts, tail, .. } => {
                    let ss = body.stmt_lists.get(stmts.range()).ok_or(malformed("a block's statements past `stmt_lists`"))?;
                    let start = match block_split {
                        Some((b, s)) if b.ix() == i => s.min(ss.len()),
                        _ => 0,
                    };
                    for &s in &ss[start..] {
                        match body.stmts.get(s.ix()).copied().ok_or(malformed("a statement past `stmts`"))? {
                            Stmt::Let { pat, init, else_, .. } => {
                                kids.extend(init.map(|c| (c, false)));
                                kids.extend(else_.map(|c| (c, true)));
                                pats.push(pat);
                                // A `let`-`else`, and a `let` that owns its initializer's parts
                                // (matches/irrefutable.rs `let_owns_parts`), owns its scrutinee as
                                // a match does: a local, or a field of one, gets the local's field
                                // flags (walk/moves.rs `scan_local_scrutinee`,
                                // walk/moves/field_scrutinee.rs).
                                if let Some(i) = init
                                    && (else_.is_some() || self.let_owns_parts(pat, i)?)
                                {
                                    self.scan_field_scrutinee(i, pat)?;
                                    self.scan_local_scrutinee(i, pat)?;
                                }
                            }
                            Stmt::Expr { expr, .. } => kids.push((expr, false)),
                            Stmt::Item => {}
                        }
                    }
                    kids.extend(tail.map(|c| (c, false)));
                }
                Expr::If { cond, then, else_ } => {
                    kids.push((cond, false));
                    kids.push((then, true));
                    kids.extend(else_.map(|c| (c, true)));
                }
                // As a `let` statement: its initializer, then its pattern's bindings. A field
                // of an owned local as its scrutinee gets the local's field flags, as a
                // `let`-`else`'s does (walk/moves/field_scrutinee.rs; walk/lets.rs `let_link`).
                Expr::Let { pat, init } => {
                    kids.push((init, false));
                    pats.push(pat);
                    self.scan_field_scrutinee(init, pat)?;
                    self.scan_local_scrutinee(init, pat)?;
                }
                Expr::Match { scrutinee, arms } => {
                    kids.push((scrutinee, false));
                    // A local scrutinee: an arm binding all of it moves it (a flag); an arm
                    // binding a variant's field by value moves that field (field flags).
                    let mut s = scrutinee;
                    while let Some(&Expr::Paren(inner)) = body.exprs.get(s.ix()) {
                        s = inner;
                    }
                    let local = match body.exprs.get(s.ix()) {
                        Some(&Expr::Local(p)) => Some(p),
                        _ => None,
                    };
                    for arm in body.arms.get(arms.range()).ok_or(malformed("a match's arms past `arms`"))? {
                        if let Some(x) = local {
                            let by_value = |p: PatId| matches!(body.pats.get(p.ix()), Some(Pat::Bind { ann, .. }) if ann.by_ref.is_none());
                            if self.binds_whole_by_value(arm.pat)? {
                                self.set_pat_flag(x.ix(), PAT_NEEDS_FLAG, true);
                            }
                            let subs: &[PatId] = match body.pats.get(arm.pat.ix()) {
                                Some(&Pat::TupleStruct { elems, .. }) => {
                                    body.pat_lists.get(elems.range()).ok_or(malformed("a pattern's elements past `pat_lists`"))?
                                }
                                _ => &[],
                            };
                            let fields_by_value = match body.pats.get(arm.pat.ix()) {
                                Some(&Pat::Struct { fields, .. }) => body
                                    .field_pats
                                    .get(fields.range())
                                    .ok_or(malformed("a struct pattern's fields past `field_pats`"))?
                                    .iter()
                                    .any(|fp| by_value(fp.pat)),
                                _ => false,
                            };
                            // A deeper by-value binding moves through a match by tests
                            // (walk/moves.rs), by the same field flags.
                            if fields_by_value || subs.iter().any(|&p| by_value(p)) || self.moves_deep(arm.pat)? {
                                self.set_pat_flag(x.ix(), PAT_PARTIAL, true);
                            }
                        }
                        // A field of a local (`match self.failed`): field flags when an arm
                        // may move a part out (walk/moves/field_scrutinee.rs).
                        self.scan_field_scrutinee(scrutinee, arm.pat)?;
                        kids.extend(arm.guard.map(|g| (g, true)));
                        kids.push((arm.body, true));
                        // An arm's bindings are declared by its body (a use in its guard
                        // crosses the arm's edge and counts as conditional: a flag, safely).
                        self.mark_decl(arm.pat, arm.body.0, &mut decl.0)?;
                    }
                }
                Expr::Break { value, .. } | Expr::Return { value } => kids.extend(value.map(|c| (c, false))),
                Expr::Become { value } => kids.push((value, false)),
                Expr::Call { callee, args } => {
                    kids.push((callee, false));
                    kids.extend(list(args)?.iter().map(|&c| (c, false)));
                }
                Expr::MethodCall { receiver, args, .. } => {
                    kids.push((receiver, false));
                    kids.extend(list(args)?.iter().map(|&c| (c, false)));
                }
                Expr::Field { base: c, .. }
                | Expr::TupleField { base: c, .. }
                | Expr::Unary { operand: c, .. }
                | Expr::Ref { operand: c, .. }
                | Expr::OutRef { operand: c }
                | Expr::Cast { operand: c, .. }
                | Expr::Repeat { elem: c, .. } => kids.push((c, false)),
                Expr::Binary { op, lhs, rhs } => {
                    kids.push((lhs, false));
                    kids.push((rhs, matches!(op, BinOp::And | BinOp::Or)));
                }
                Expr::Assign { lhs, rhs } | Expr::AssignOp { lhs, rhs, .. } | Expr::Index { base: lhs, index: rhs } => {
                    kids.push((lhs, false));
                    kids.push((rhs, false));
                }
                Expr::Tuple { elems } | Expr::Array { elems } => kids.extend(list(elems)?.iter().map(|&c| (c, false))),
                Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
                    let inits = body.field_inits.get(fields.range()).ok_or(malformed("a struct literal's fields past `field_inits`"))?;
                    kids.extend(inits.iter().map(|f| (f.expr, false)));
                    kids.extend(base.expr().map(|c| (c, false)));
                }
                Expr::Closure { body: c, .. } => kids.push((c, true)),
                Expr::FormatArgs { args, .. } => kids.extend(list(args)?.iter().map(|&c| (c, false))),
                Expr::Asm { operands, .. } => asm::asm_kids(body, operands, &mut kids)?,
                Expr::Await(c) | Expr::Do(c) => kids.push((c, false)),
                Expr::Defer(c) => kids.push((c, true)),
                Expr::AsyncBlock { body: c, .. } => kids.push((c, true)),
                Expr::Underscore | Expr::OffsetOf { .. } => {}
                Expr::RawRef { operand: c, .. } => kids.push((c, false)),
                // An inline constant is its own body: its value, not its code, is this one's.
                Expr::ConstBlock { .. } => {}
            }
            {
                let (parents, _, flags) = self.expr_state.columns_mut();
                for &(c, cond) in kids.iter() {
                    let ix = c.ix();
                    *parents.get_mut(ix).ok_or(malformed("an expression past `exprs`"))? = i as u32;
                    if cond {
                        *flags.get_mut(ix).ok_or(malformed("an expression past `exprs`"))? |= EXPR_PARENT_COND;
                    }
                }
            }
            for &p in pats.iter() {
                self.mark_decl(p, i as u32, &mut decl.0)?;
            }
        }
        self.expr_parent_scanned = true;
        for (i, x) in body.exprs.iter().enumerate() {
            if in_region.is_some_and(|m| m.get(i).copied().unwrap_or(0) == 0) {
                continue;
            }
            let Expr::Local(p) = *x else { continue };
            // Mark any local reachable on the LHS of an assignment so loop headers conservatively
            // clear `definitely_uninit[p]` for bindings a back-edge can re-initialize, while
            // preserving `definitely_uninit[p]` across loops for move-once bindings like `on_ready`.
            if let Ok(mut cur) = u32::try_from(i) {
                while cur != NO_EXPR {
                    let Some((up, _)) = usize::try_from(cur).ok().and_then(|ix| self.expr_parent_of(ix)) else {
                        break;
                    };
                    if up == NO_EXPR {
                        break;
                    }
                    let Some(up_expr) = usize::try_from(up).ok().and_then(|ix| body.exprs.get(ix)) else {
                        break;
                    };
                    match *up_expr {
                        Expr::Assign { lhs, .. } | Expr::AssignOp { lhs, .. } if lhs.0 == cur => {
                            self.set_pat_flag(p.ix(), PAT_ASSIGNED, true);
                            break;
                        }
                        Expr::Paren(_) | Expr::Field { .. } | Expr::Tuple { .. } | Expr::Struct { .. } | Expr::Array { .. } => {
                            cur = up;
                        }
                        _ => break,
                    }
                }
            }
            // The context: the parent of the outermost parenthesis around the use.
            let mut c = i as u32;
            while let Some((up, _)) = self.expr_parent_of(c as usize)
                && up != NO_EXPR
                && let Expr::Paren(_) = body.exprs[up as usize]
            {
                c = up;
            }
            let up = self.expr_state.parents()[c as usize];
            if self.use_keeps_state(c, up) {
                continue;
            }
            let home = *decl.0.get(p.ix()).ok_or(malformed("a local past `pats`"))?;
            let mut c = i as u32;
            while c != home {
                let (up, cond) = self.expr_parent_of(c as usize).unwrap_or((NO_EXPR, false));
                if cond {
                    self.set_pat_flag(p.ix(), PAT_NEEDS_FLAG, true);
                    break;
                }
                if up == NO_EXPR {
                    break;
                }
                c = up;
            }
        }
        // A part moved out by a place expression (a field, a box's contents) gives its local
        // field flags (walk/moves/boxes.rs).
        self.scan_part_moves(in_region)?;
        // A binding or part moved out by a closure's / async block's by-value capture gives its
        // local a drop flag (whole binding under a branch/loop) or field flags (partial place)
        // (walk/moves/env_places.rs).
        self.scan_env_moves(&decl.0, in_region)?;
        // A field taken out of a struct update's base likewise (walk/moves/struct_update.rs).
        self.scan_update_moves(in_region)?;
        self.scan_temp_scopes()
    }

    /// Whether the use of place expression `c` (the outermost parenthesis around it), whose
    /// parent is `up` (`NO_EXPR`: none), keeps the place's drop state: a first adjustment that
    /// borrows it (an autoref, an overloaded dereference's `&self`), wherever it stands, or a
    /// parent that takes a place (a borrow, a field's or an index's base, a compound
    /// assignment's left side, a comparison's operand, a `match` or `let` scrutinee, a struct
    /// update's base). Anything else changes it: a move, and an assignment's left side (which
    /// makes it held). The rule of a drop flag: `scan_flags` (a local's) and
    /// walk/moves/env_places.rs (an owned environment field's). Not walk/moves/boxes.rs
    /// `used_in_place`, which asks whether a use MOVES a part (an assignment's left side does
    /// not; adjustments are its caller's).
    fn use_keeps_state(&self, c: u32, up: u32) -> bool {
        let rows = self.adjust_rows(ExprId(c));
        let borrowed_first = matches!(
            self.checked.adjusts.column::<1>().get(rows.start).filter(|_| !rows.is_empty()),
            Some(AdjustKind::Borrow { .. } | AdjustKind::Deref { overloaded: Some(_) })
        );
        borrowed_first
            || up != NO_EXPR
                && match self.body.exprs[up as usize] {
                    Expr::Ref { operand, .. } | Expr::RawRef { operand, .. } => operand.0 == c,
                    Expr::Field { base, .. } | Expr::TupleField { base, .. } | Expr::Index { base, .. } => base.0 == c,
                    Expr::AssignOp { lhs, .. } => lhs.0 == c,
                    // [expr.cmp.place]: a comparison's operands are borrowed in place.
                    Expr::Binary { op, lhs, rhs } if operators::comparison(op) => lhs.0 == c || rhs.0 == c,
                    // A place expression: matched in place, its arms' moves are marked below.
                    Expr::Match { scrutinee, .. } => scrutinee.0 == c,
                    // A `let` condition's scrutinee likewise (walk/lets.rs: nothing moves out).
                    Expr::Let { init, .. } => init.0 == c,
                    // A struct update's base: a place, only its taken fields move
                    // (walk/moves/struct_update.rs).
                    Expr::Struct { base: blaze_typeck::StructBase::Expr(b), .. } => b.0 == c,
                    _ => false,
                }
    }

    /// Every binding of pattern `p` is declared by expression `by`.
    fn mark_decl(&self, p: PatId, by: u32, decl: &mut [u32]) -> Result<(), BuildError> {
        let mut todo = guard(CapVec::new(), self.cap_alloc);
        with alloc = self.cap_alloc {
            todo.0.push(p);
        }
        while let Some(p) = todo.0.pop() {
            *decl.get_mut(p.ix()).ok_or(malformed("a pattern past `pats`"))? = by;
            let subs = match self.pat(p)? {
                Pat::Bind { sub, .. } => {
                    with alloc = self.cap_alloc {
                        todo.0.extend_from_iter(sub);
                    }
                    continue;
                }
                Pat::Ref { inner, .. } => {
                    with alloc = self.cap_alloc {
                        todo.0.push(inner);
                    }
                    continue;
                }
                Pat::Tuple { elems, .. } | Pat::TupleStruct { elems, .. } | Pat::Slice { elems, .. } | Pat::Or { alts: elems } => elems,
                Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                    let fps = self.body.field_pats.get(fields.range()).ok_or(malformed("a struct pattern's fields past `field_pats`"))?;
                    with alloc = self.cap_alloc {
                        todo.0.extend_from_iter(fps.iter().map(|f| f.pat));
                    }
                    continue;
                }
                Pat::Missing | Pat::Wild | Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_) | Pat::Range { .. } => continue,
            };
            with alloc = self.cap_alloc {
                todo.0.extend_from_slice(self.body.pat_lists.get(subs.range()).ok_or(malformed("a pattern's elements past `pat_lists`"))?);
            }
        }
        Ok(())
    }

    /// The body of `drop_in_place::<T>`, `T` the instance's argument, its parameter `p`: `T`'s
    /// drop glue (lib.rs, "Drops").
    fn glue(&mut self, p: Value) -> Result<(), BuildError> {
        let g = *self.args.first().ok_or(malformed("`drop_in_place` without its type argument"))?;
        let sig_err = |error: TyErr| match error {
            TyErr::Unsupported(what) => BuildError::UnsupportedSig { what },
            TyErr::Malformed(what) => malformed(what),
            TyErr::Other(error) => error,
        };
        // A coroutine's drop is the pass's `drop` of its split body, never glue over fields.
        if coroutine::coroutine_of(self.ground.view(), g).is_some() {
            return Err(BuildError::UnsupportedSig { what: "a coroutine's drop glue asked of `build_drop_glue` (it is `build_coroutine`'s `drop`)" });
        }
        if !self.needs_drop(g).map_err(sig_err)? {
            return Ok(());
        }
        let l = self.layout(g).map_err(sig_err)? as usize;
        // A `Box<T>`'s contents go first, then its `Drop` impl (the library's, which frees)
        // and its own fields: that second half alone is the drop of a box whose contents moved
        // out (walk/moves/boxes.rs `drop_box_free`).
        if let PNode::Adt(k, list) = self.ground_node(g).map_err(sig_err)?
            && self.adts.lang_adt(LangItem::OwnedBox) == Some(k)
        {
            // The contents, then the free: the free is owed if the contents' glue unwinds
            // (walk/unwind_ladder.rs).
            return self.drops_with_ladder(
                &[unwind_ladder::DropStep::BoxContents { list, p }, unwind_ladder::DropStep::BoxFree { g, p }],
                false,
            );
        }
        // Its own `Drop`, then its parts (fields; the live variant's fields; elements), each
        // with its unwind ladder (walk/unwind_ladder.rs `drop_impl_then_parts`, `drop_parts`).
        self.drop_impl_then_parts(g, l, p)
    }

    /// The contents of the `Box<T>` at `p` (`list` its arguments), dropped by its glue before
    /// the `Box`'s own `Drop` impl, which frees the allocation (std's `Box`: "the compiler drops
    /// the contents, then calls `Drop::drop`", which deallocates by `Layout::for_value_raw`, so
    /// a zero-sized `T`, never allocated, is never freed). The box's first word is the data
    /// pointer (its pointer field, nested or not, is at offset 0); for `T = dyn Tr` the second
    /// is the table, whose word 0 is `T`'s glue ([`Self::dyn_glue`]). For `T = [U]` or `str`
    /// the box is the wide pointer itself (data at 0, length at 8): its elements' glue, first to
    /// last (walk/slice_glue.rs; nothing for `str` or a `U` that needs no drop); the box's
    /// `Drop` then frees `len * size_of::<U>()` bytes, as std's does by `Layout::for_value_raw`.
    fn drop_box_contents(&mut self, list: List, p: Value) -> Result<(), BuildError> {
        let sig_err = |error: TyErr| match error {
            TyErr::Unsupported(what) => BuildError::UnsupportedSig { what },
            TyErr::Malformed(what) => malformed(what),
            TyErr::Other(error) => error,
        };
        let t = *self
            .ground
            .view()
            .list(list)
            .map_err(|_| malformed("a `Box`'s arguments past the ground table"))?
            .first()
            .ok_or(malformed("a `Box` without its type argument"))?;
        match self.ground_node(t).map_err(sig_err)? {
            PNode::Dynamic(_) => {
                let data = self.b.load(Ty::PTR, Flags::NONE, p, 0, MemAttrs::aligned(3));
                let vt = self.b.load(Ty::PTR, Flags::NONE, p, 8, MemAttrs::aligned(3));
                self.dyn_glue(data, vt)?;
            }
            PNode::Slice(_) | PNode::Str => self.slice_glue(t, p)?,
            _ => {
                if self.needs_drop(t).map_err(sig_err)? {
                    let data = self.b.load(Ty::PTR, Flags::NONE, p, 0, MemAttrs::aligned(3));
                    self.drop_at(t, (data, 0))?;
                }
            }
        }
        Ok(())
    }

    /// The drop of the trait object at `data` whose table is `vt` (vtable.rs: word 0 is the
    /// concrete type's `drop_in_place`, 0 when it needs none): a call of word 0 with `data`,
    /// skipped when the word is 0.
    fn dyn_glue(&mut self, data: Value, vt: Value) -> Result<(), BuildError> {
        let word = self.b.load(Ty::I64, Flags::NONE, vt, 0, MemAttrs::aligned(3));
        let zero = self.b.iconst(Ty::I64, 0);
        let set = self.b.icmp(IntCond::Ne, word, zero);
        let yes = self.create();
        let next = self.create();
        self.br(set, (yes, &[]), (next, &[]));
        self.begin(yes);
        let f = self.b.load(Ty::PTR, Flags::NONE, vt, 0, MemAttrs::aligned(3));
        let sig = self.b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
        self.drop_call(Callee::Pointer(f), sig, &[data])?;
        self.jump(next, &[]);
        self.begin(next);
        Ok(())
    }

    /// Whether any of `layout_fields[first..first + len]` needs drop.
    fn fields_need_drop(&self, first: u32, len: u32) -> bool {
        self.layout_fields.0[first as usize..(first + len) as usize].iter().any(|&(_, _, repr)| self.repr_needs_drop(repr))
    }

    // The function.

    fn run(&mut self, sig: &FnSig<'_>, kind: Kind) -> Result<(), BuildError> {
        self.run_with_witness(sig, kind, &[])
    }

    fn run_witness_body(
        &mut self,
        sig: &FnSig<'_>,
        bounds: &[crate::vtable::PolyWitnessBound],
    ) -> Result<(), BuildError> {
        self.run_with_witness(sig, Kind::Body, bounds)
    }

    fn run_with_witness(
        &mut self,
        sig: &FnSig<'_>,
        kind: Kind,
        witness_bounds: &[crate::vtable::PolyWitnessBound],
    ) -> Result<(), BuildError> {
        let owner = self.body.owner;
        self.witness_bounds_spec.0.clear();
        with alloc = self.cap_alloc {
            self.witness_bounds_spec.0.extend_from_slice(witness_bounds);
        }
        let c_variadic = kind == Kind::Body && self.adts.c_variadic(owner).is_some();
        // A method's `self` is its first input and its body's first parameter, like any other.
        // A C-variadic fn definition carries one extra body parameter (`mut rest: ...` -> `VaList`).
        if sig.inputs.len() + usize::from(c_variadic) != self.body.params.len() {
            return Err(malformed("a signature and a body with other numbers of parameters"));
        }
        let sig_err = |error: TyErr| match error {
            TyErr::Unsupported(what) => BuildError::UnsupportedSig { what },
            TyErr::Malformed(what) => malformed(what),
            TyErr::Other(error) => error,
        };
        // Drop glue is of the Rust ABI; a body is of its fn's.
        let abi = match kind {
            Kind::DropGlue | Kind::MonoOutline(_) => Abi::Rust,
            Kind::Body => self.adts.abi(owner).ok_or(BuildError::NoAbi { item: owner })?,
            Kind::Closure(..) => return Err(malformed("a closure's body built as a fn's (closure.rs builds it)")),
        };
        let mut reprs = with alloc = self.cap_alloc {
            guard(CapVec::with_capacity(sig.inputs.len()), self.cap_alloc)
        };
        let mut passes = with alloc = self.cap_alloc {
            guard(CapVec::with_capacity(sig.inputs.len()), self.cap_alloc)
        };
        let mut ptr_facts = with alloc = self.cap_alloc {
            guard(CapVec::with_capacity(sig.inputs.len()), self.cap_alloc)
        };
        // "rust-call": the last parameter, a tuple, arrives as its fields (lib.rs `Abi`).
        let mut spread = Vec::new_in(self.alloc);
        for (i, &t) in sig.inputs.iter().enumerate() {
            let g = self.ground_in(sig.types, t).map_err(sig_err)?;
            let repr = self.repr(g).map_err(sig_err)?;
            with alloc = self.cap_alloc {
                reprs.0.push(repr);
            }
            if abi == Abi::RustCall && i + 1 == sig.inputs.len() && kind == Kind::Body {
                spread = self.rust_call_fields(repr)?;
                for &(_, frepr) in spread.iter() {
                    with alloc = self.cap_alloc {
                        with alloc = self.cap_alloc {
                            passes.0.push(self.rust_pass(frepr)?);
                        }
                        ptr_facts.0.push(0);
                    }
                }
            } else {
                let pass = self.pass(g, repr, abi, Some(owner))?;
                // Witness-erased `&T` may point to concrete types containing `UnsafeCell`
                // (interior mutability), so never assert `READONLY`/`NOALIAS` on witness-body params.
                let pf = if witness_bounds.is_empty() {
                    ptr_facts_for_rust_ty(self.ground.view(), g)
                } else {
                    0
                };
                with alloc = self.cap_alloc {
                    passes.0.push(pass);
                    ptr_facts.0.push(pf);
                }
            }
        }
        // An `async fn` returns its coroutine, whatever its signature writes (coroutine.rs).
        let g = match self.async_fn_output()? {
            Some(g) => g,
            None => self.ground_in(sig.types, sig.output).map_err(sig_err)?,
        };
        self.ret = self.repr(g).map_err(sig_err)?;
        self.ret_pass = self.pass(g, self.ret, abi, Some(owner))?;
        // A `#[track_caller]` fn's hidden last parameter, its caller's `Location`
        // (walk/track_caller.rs); no parameter of the body binds it.
        let tracked = kind == Kind::Body && self.own_tracked()?;
        if tracked {
            with alloc = self.cap_alloc {
                with alloc = self.cap_alloc {
                    passes.0.push(track_caller::PASS);
                }
                ptr_facts.0.push(0);
            }
        }
        // Hidden trailing `*const PolyWitness` pointers (Phase 2 witness-table generics).
        for _ in witness_bounds {
            let pass = self.rust_pass(Repr::Ptr)?;
            with alloc = self.cap_alloc {
                passes.0.push(pass);
                ptr_facts.0.push(0);
            }
        }
        crate::abi::check_c_hfa_args(&passes.0).map_err(|why| BuildError::CAbi { item: Some(owner), why })?;
        let (params, rets) = self.sig_of_with_ptr_facts(&passes.0, &ptr_facts.0, self.ret_pass);
        let variadic = if c_variadic { Variadic::Yes } else { Variadic::No };
        let own = self.b.sig(Conv::C, variadic, &params.0, &rets.0);
        self.b.set_signature(own);
        self.mark_nounwind(owner, abi, kind == Kind::Body)?;
        self.is_naked = kind == Kind::Body
            && (self.adts.fn_attrs(owner).0 & blaze_lir::func::FnAttrs::NAKED) != 0;
        let entry = self.create();
        self.reached.0[entry.index()] = true;
        self.begin(entry);
        let mut values = with alloc = self.cap_alloc {
            guard(CapVec::with_capacity(params.0.len()), self.cap_alloc)
        };
        for p in params.0.iter() {
            with alloc = self.cap_alloc {
                values.0.push(self.b.param(p.ty));
            }
        }
        if !witness_bounds.is_empty() {
            let start = values
                .0
                .len()
                .checked_sub(witness_bounds.len())
                .ok_or(malformed("a witness body missing its hidden witness parameters"))?;
            self.witness_params.0.clear();
            with alloc = self.cap_alloc {
                for (&bound, &val) in witness_bounds.iter().zip(values.0[start..].iter()) {
                    self.witness_params.0.push((bound, val));
                }
            }
        }
        if tracked {
            let loc_idx = values
                .0
                .len()
                .checked_sub(1 + witness_bounds.len())
                .ok_or(malformed("a `#[track_caller]` fn without its location parameter"))?;
            self.track = track_caller::Track::Passed(values.0[loc_idx]);
        }
        let mut next = values.0.iter().copied();
        if let Pass::Ref | Pass::Memory { .. } = self.ret_pass {
            self.sret = Some(next.next().ok_or(malformed("a result pointer without its value"))?);
        }
        if kind == Kind::DropGlue {
            // Reconstitute the wide pointer exactly as for an ordinary parameter.
            let g = *self.args.first().ok_or(malformed("`drop_in_place` without its type argument"))?;
            if let (&[repr @ Repr::Agg(_)], &[pass], Repr::None) = (reprs.0.as_slice(), passes.0.as_slice(), self.ret) {
                let value = self.take_passed(repr, pass, &mut next)?;
                let at = self.place(value, repr)?;
                let q = self.address(at);
                if matches!(self.ground_node(g).map_err(sig_err)?, PNode::Dynamic(_)) {
                    let data = self.b.load(Ty::PTR, Flags::NONE, q, 0, MemAttrs::aligned(3));
                    let vt = self.b.load(Ty::PTR, Flags::NONE, q, 8, MemAttrs::aligned(3));
                    self.dyn_glue(data, vt)?;
                } else if self.is_slice_pointee(g)? {
                    self.slice_glue(g, q)?;
                } else {
                    let l = self.layout(g).map_err(sig_err)?;
                    if !self.has_unsized_tail(l) {
                        return Err(malformed("a wide drop-glue parameter without an unsized pointee"));
                    }
                    if self.needs_drop(g).map_err(sig_err)? {
                        return Err(BuildError::UnsupportedSig {
                            what: "the drop glue of a struct or tuple with an unsized tail that needs drop (its prefix fields, then its slice tail's elements or its `dyn` tail at the vtable's alignment)",
                        });
                    }
                }
                self.b.ret(&[]);
                if let Some(error) = self.b.error() {
                    return Err(BuildError::Lir(error.clone()));
                }
                return Ok(());
            }
            let (&[Repr::Ptr], Repr::None, &[p]) = (reprs.0.as_slice(), self.ret, values.0.as_slice()) else {
                return Err(malformed("a `drop_glue` parameter that is neither a thin pointer, a slice, `str` nor `dyn`"));
            };
            self.glue(p)?;
            self.b.ret(&[]);
            if let Some(error) = self.b.error() {
                return Err(BuildError::Lir(error.clone()));
            }
            return Ok(());
        }
        // The parameters' drop scope, the outermost. A `#[unsafe(naked)]` function cannot bind
        // parameters into stack slots (`naked_asm!` only takes `sym`/`const` operands and emits
        // the entire machine-code body with no prologue or stack frame).
        with alloc = self.cap_alloc {
            self.scope_marks.0.push(0);
        }
        if self.is_naked {
            return self.walk_root();
        }
        for (i, &repr) in reprs.0.iter().enumerate() {
            let p = self.body.params[i];
            if abi == Abi::RustCall && i + 1 == reprs.0.len() {
                // The tuple is put back together in a slot of its own from its fields: each
                // field's register is stored, an aggregate field copied from the caller's copy.
                let v = if spread.is_empty() {
                    V::None
                } else {
                    let at = self.temp(repr);
                    for (j, &(off, frepr)) in spread.iter().enumerate() {
                        let fv = self.take_passed(frepr, passes.0[i + j], &mut next)?;
                        self.store(fv, frepr, (at.0, at.1 + off as i32))?;
                    }
                    V::Place(at.0, at.1)
                };
                match v {
                    V::Place(at, off) if matches!(self.pat(p)?, Pat::Bind { sub: None, .. }) => {
                        self.bind_at(p, (at, off))?;
                        self.own_pat(p)?;
                    }
                    // walk/matches/irrefutable.rs `bind_param`: binds and owns.
                    v => {
                        let g = self.ground_in(sig.types, sig.inputs[i]).map_err(sig_err)?;
                        self.bind_param(p, v, g)?
                    }
                }
                continue;
            }
            // The caller's copy (or the one a C parameter's registers are written to) is the
            // callee's to keep: a binding lives in it.
            let &pass = passes.0.get(i).ok_or(malformed("parameter pass missing"))?;
            let passed = self.take_passed(repr, pass, &mut next)?;
            if matches!(pass, Pass::Ref | Pass::Memory { .. })
                && let V::Place(at, 0) = passed
                && !self.dynamic_repr(repr)
            {
                let (size, align) = self.size_align(repr);
                with alloc = self.cap_alloc {
                    self.ref_params.0.push((at, size, align));
                }
            }
            match passed {
                V::Place(at, off) if matches!(self.pat(p)?, Pat::Bind { sub: None, .. }) => {
                    self.bind_at(p, (at, off))?;
                    self.own_pat(p)?;
                }
                v => {
                    // The parameter's own type: a pattern that peels a reference
                    // (`fn f(Foo { a }: &Foo)`) is recorded at the peeled one. Bound and
                    // owned by walk/matches/irrefutable.rs `bind_param` (`_: String` too).
                    let g = self.ground_in(sig.types, sig.inputs[i]).map_err(sig_err)?;
                    self.bind_param(p, v, g)?
                }
            }
        }
        if c_variadic {
            let &p = self.body.params.get(sig.inputs.len()).ok_or(malformed("a C-variadic function missing its trailing `...` parameter"))?;
            let pt = *self.checked.pat_ty.get(p.ix()).ok_or(malformed("a C-variadic parameter missing its type"))?;
            let g = self.ground_ty(pt).map_err(sig_err)?;
            let repr = self.repr(g).map_err(sig_err)?;
            let va_id = self.ls_of(g).map_err(sig_err)?;
            let l = *self.ls.get(va_id);
            let Some(va_kind) = intrinsics::va_list_kind(l) else {
                return Err(BuildError::UnsupportedSig {
                    what: "a C-variadic definition whose `VaList` layout is neither a single pointer nor an AAPCS64 register save area",
                });
            };
            let v = match va_kind {
                intrinsics::VaListKind::Ptr => {
                    let va_sig = self.b.sig(Conv::C, Variadic::No, &[], &[blaze_lir::builder::Param::of(Ty::PTR)]);
                    let va_intr = self.b.intrinsic("blaze.va_start", va_sig);
                    let va_ptr = self.b.target_intrinsic(va_intr, &[]);
                    match repr {
                        Repr::Ptr => V::Scalar(va_ptr),
                        Repr::Agg(_) => {
                            let at = self.temp(repr);
                            self.b.store(Flags::NONE, va_ptr, at.0, at.1, MemAttrs::aligned(3));
                            V::Place(at.0, at.1)
                        }
                        _ => return Err(malformed("a pointer-sized `VaList` with a non-pointer representation")),
                    }
                }
                intrinsics::VaListKind::Aapcs64 => {
                    let at = self.temp(repr);
                    let dst = self.address(at);
                    let va_sig = self.b.sig(Conv::C, Variadic::No, &[blaze_lir::builder::Param::of(Ty::PTR)], &[]);
                    let va_intr = self.b.intrinsic("blaze.va_start_aapcs64", va_sig);
                    let _ = self.b.target_intrinsic(va_intr, &[dst]);
                    V::Place(at.0, at.1)
                }
            };
            match v {
                V::Place(at, off) if matches!(self.pat(p)?, Pat::Bind { sub: None, .. }) => {
                    self.bind_at(p, (at, off))?;
                    self.own_pat(p)?;
                }
                v => self.bind_param(p, v, g)?,
            }
        }
        // Plan general monomorphic region outlining once for generic Rust-ABI functions
        // (Phase 1A): zero hardcoded trait names; preserves exact drop order & unwind cleanup.
        if kind == Kind::Body
            && witness_bounds.is_empty()
            && !self.args.is_empty()
            && abi == Abi::Rust
            && !tracked
            && !self.is_naked
            && !c_variadic
            && self.body.coroutine.is_none()
            && self.body.super_lets.is_empty()
        {
            let opts = blaze_body::OutlineOpts::for_generic(self.args.len() as u32);
            let plan = mono_outline::plan_mono_outlines(self.body, self.checked, sig, &opts, self.alloc);
            if !plan.regions.is_empty() {
                self.mono_plan = Some(plan);
            }
        }
        self.walk_root()
    }

    /// Builds standalone monomorphic helper `region_index` of `self.body` with zero generic
    /// arguments (`self.args` is empty): binds only the concrete live-in parameters in order,
    /// walks the outlined region (`BlockSuffix` or `ColdExpr`), and returns its concrete result.
    fn run_mono_outline(&mut self, sig: &FnSig<'_>, region_index: u32) -> Result<(), BuildError> {
        let generics = sig
            .parent_count
            .checked_add(sig.own_count)
            .ok_or(malformed("a generic count past u32"))?;
        let opts = blaze_body::OutlineOpts::for_generic(generics);
        let plan = mono_outline::plan_mono_outlines(self.body, self.checked, sig, &opts, self.alloc);
        let region_kind = plan
            .regions
            .get(region_index as usize)
            .ok_or(malformed("a monomorphic outlined region index past the plan"))?
            .kind;
        let region_mask = mono_outline::region_expr_mask(self.body, region_kind, self.alloc);
        let block_split = match region_kind {
            mono_outline::MonoRegionKind::BlockSuffix { block, split_stmt } => Some((block, split_stmt)),
            mono_outline::MonoRegionKind::ColdExpr { .. } => None,
        };
        self.scan_flags_in(Some((region_mask.as_slice(), block_split)))?;
        let Some(region) = plan.regions.get(region_index as usize) else {
            return Err(malformed("a monomorphic outlined region index past the plan"));
        };
        let sig_err = |error: TyErr| match error {
            TyErr::Unsupported(what) => BuildError::UnsupportedSig { what },
            TyErr::Malformed(what) => malformed(what),
            TyErr::Other(error) => error,
        };
        let mut reprs = with alloc = self.cap_alloc {
            guard(CapVec::with_capacity(region.live_ins.len()), self.cap_alloc)
        };
        let mut passes = with alloc = self.cap_alloc {
            guard(CapVec::with_capacity(region.live_ins.len()), self.cap_alloc)
        };
        let mut ptr_facts = with alloc = self.cap_alloc {
            guard(CapVec::with_capacity(region.live_ins.len()), self.cap_alloc)
        };
        let mut param_ground = with alloc = self.cap_alloc {
            guard(CapVec::with_capacity(region.live_ins.len()), self.cap_alloc)
        };
        for li in region.live_ins.iter() {
            let g = self.ground_ty(li.ty).map_err(sig_err)?;
            let repr = self.repr(g).map_err(sig_err)?;
            with alloc = self.cap_alloc {
                reprs.0.push(repr);
                with alloc = self.cap_alloc {
                    passes.0.push(self.rust_pass(repr)?);
                }
                ptr_facts.0.push(ptr_facts_for_rust_ty(self.ground.view(), g));
            }
            with alloc = self.cap_alloc {
                param_ground.0.push(g);
            }
        }
        let ret_g = if region.ret_from_sig {
            self.ground_in(sig.types, region.ret_ty).map_err(sig_err)?
        } else {
            self.ground_ty(region.ret_ty).map_err(sig_err)?
        };
        self.ret = self.repr(ret_g).map_err(sig_err)?;
        self.ret_pass = self.rust_pass(self.ret)?;

        let (params, rets) = self.sig_of_with_ptr_facts(&passes.0, &ptr_facts.0, self.ret_pass);
        let own = self.b.sig(Conv::C, Variadic::No, &params.0, &rets.0);
        self.b.set_signature(own);
        let entry = self.create();
        self.reached.0[entry.index()] = true;
        self.begin(entry);

        let mut values = Vec::with_capacity_in(params.0.len(), self.alloc);
        for p in params.0.iter() {
            values.push(self.b.param(p.ty));
        }
        let mut next = values.iter().copied();
        if let Pass::Ref | Pass::Memory { .. } = self.ret_pass {
            self.sret = Some(next.next().ok_or(malformed("a result pointer without its value"))?);
        }
        with alloc = self.cap_alloc {
            self.scope_marks.0.push(0);
        }
        for (i, li) in region.live_ins.iter().enumerate() {
            let repr = reprs.0[i];
            let pass = passes.0[i];
            let passed = self.take_passed(repr, pass, &mut next)?;
            if matches!(pass, Pass::Ref | Pass::Memory { .. })
                && let V::Place(at, 0) = passed
                && !self.dynamic_repr(repr)
            {
                let (size, align) = self.size_align(repr);
                with alloc = self.cap_alloc {
                    self.ref_params.0.push((at, size, align));
                }
            }
            match passed {
                V::Place(at, off) if matches!(self.pat(li.pat)?, Pat::Bind { sub: None, .. }) => {
                    self.bind_at(li.pat, (at, off))?;
                    self.own_pat(li.pat)?;
                }
                v => self.bind_param(li.pat, v, param_ground.0[i])?,
            }
        }

        match region.kind {
            mono_outline::MonoRegionKind::BlockSuffix { block, split_stmt } => {
                let Expr::Block { stmts, tail, .. } = self.expr(block)? else {
                    return Err(malformed("a BlockSuffix region on a non-Block expression"));
                };
                let list = self
                    .body
                    .stmt_lists
                    .get(stmts.range())
                    .ok_or(malformed("a block's statements past `stmt_lists`"))?;
                let tail_slice = list
                    .get(split_stmt..)
                    .ok_or(malformed("a BlockSuffix split index past block statements"))?;
                with alloc = self.cap_alloc {
                    self.scope_marks.0.push(self.scope_pats.0.len() as u32);
                    self.work.0.push(Task::ScopeEnd { expr: block, adjusted: false });
                }
                match tail {
                    Some(t) => with alloc = self.cap_alloc { self.work.0.push(Task::Eval(t)) },
                    None => with alloc = self.cap_alloc { self.work.0.push(Task::PushNone) },
                }
                for &s in tail_slice.iter().rev() {
                    with alloc = self.cap_alloc {
                        self.work.0.push(Task::Stmt(s));
                    }
                }
            }
            mono_outline::MonoRegionKind::ColdExpr { expr } => {
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::Eval(expr));
                }
            }
        }

        while let Some(task) = self.work.0.pop() {
            self.note_task(&task);
            if let Some(e) = state_names::task_expr(&task) {
                self.task_at = Some(e);
            }
            self.step(task)?;
        }
        self.task_at = Some(self.body.root);
        let v = self.pop()?;
        if !self.vals.0.is_empty() {
            return Err(malformed("values left on the stack at the end of a mono outline helper"));
        }
        if self.live {
            self.ret_value(v)?;
        } else {
            self.unreachable_of(TrapKind::BodyEnd, Some(self.body.root));
        }
        if let Some(error) = self.b.error() {
            return Err(BuildError::Lir(error.clone()));
        }
        Ok(())
    }

    /// Emits the call from the generic entry thunk to outlined monomorphic region `region_index`.
    fn call_mono_outline(&mut self, region_index: u32) -> Result<(), BuildError> {
        let Some(plan) = self.mono_plan.as_ref() else {
            return Err(malformed("Task::CallMonoOutline without a mono_plan"));
        };
        let Some(reg) = plan.regions.get(region_index as usize) else {
            return Err(malformed("Task::CallMonoOutline index past mono_plan"));
        };
        let region_key = reg.key;
        let ret_ty = reg.ret_ty;
        let ret_from_sig = reg.ret_from_sig;
        let is_cold = reg.is_cold_suffix;
        let anchor = match reg.kind {
            mono_outline::MonoRegionKind::BlockSuffix { block, .. } => block,
            mono_outline::MonoRegionKind::ColdExpr { expr } => expr,
        };
        let mut live_ins = with alloc = self.cap_alloc {
            guard(CapVec::with_capacity(reg.live_ins.len()), self.cap_alloc)
        };
        with alloc = self.cap_alloc {
            live_ins.0.extend_from_slice(&reg.live_ins);
        }

        let mut reprs = with alloc = self.cap_alloc {
            guard(CapVec::with_capacity(live_ins.0.len()), self.cap_alloc)
        };
        let mut passes = with alloc = self.cap_alloc {
            guard(CapVec::with_capacity(live_ins.0.len()), self.cap_alloc)
        };
        for li in live_ins.0.iter() {
            let g = self.ground_ty(li.ty).map_err(|error| Self::ty_err(anchor, error))?;
            let repr = self.repr(g).map_err(|error| Self::ty_err(anchor, error))?;
            with alloc = self.cap_alloc {
                reprs.0.push(repr);
                with alloc = self.cap_alloc {
                    passes.0.push(self.rust_pass(repr)?);
                }
            }

            if let Some(v) = self.pat_state.ssa_locals().get(li.pat.ix()).copied().flatten() {
                self.push_val(v, None);
            } else if let Some((home, slot_repr)) = self.pat_state.slots().get(li.pat.ix()).copied().flatten() {
                if !li.is_copy {
                    self.moved(anchor, li.pat)?;
                }
                let at = self.home(home);
                let v = self.load(slot_repr, at);
                self.push_val(v, None);
            } else if repr == Repr::None {
                self.push_val(V::None, None);
            } else {
                return Err(malformed("a monomorphic outline live-in used before its binding"));
            }
        }

        let target = crate::MonoOutlineTarget { owner: self.body.owner, region_index, region_key };
        let instance = crate::mono_outline_instance(target, self.ground)?;
        let ret_g = if ret_from_sig {
            // `BlockSuffix` on `body.root`: use the function's own grounded return repr/pass.
            let _ = ret_ty;
            let place = self.ref_place(instance);
            let reference = self.b.reference(RefKind::Func, place);
            let rrepr = self.ret;
            let rpass = self.rust_pass(rrepr)?;
            self.emit_call_from(Callee::Direct(reference), &reprs.0, &passes.0, None, false, rrepr, rpass)?;
            if is_cold {
                self.pop_val();
                self.unreachable_of(TrapKind::AfterDivergingCall, Some(anchor));
                self.dead_block();
                self.push_val(V::None, None);
            }
            return Ok(());
        } else {
            self.ground_ty(ret_ty).map_err(|error| Self::ty_err(anchor, error))?
        };
        let rrepr = self.repr(ret_g).map_err(|error| Self::ty_err(anchor, error))?;
        let rpass = self.rust_pass(rrepr)?;
        let place = self.ref_place(instance);
        let reference = self.b.reference(RefKind::Func, place);
        self.emit_call_from(Callee::Direct(reference), &reprs.0, &passes.0, None, false, rrepr, rpass)?;
        if is_cold || matches!(self.ground_node(ret_g), Ok(PNode::Never)) {
            self.pop_val();
            self.unreachable_of(TrapKind::AfterDivergingCall, Some(anchor));
            self.dead_block();
            self.push_val(V::None, None);
        }
        Ok(())
    }

    /// Walks the body's root to its value and returns it: the rest of a fn after its parameters
    /// are bound (`run`, closure.rs `run_closure`).
    fn walk_root(&mut self) -> Result<(), BuildError> {
        with alloc = self.cap_alloc {
            self.work.0.push(Task::Eval(self.body.root));
        }
        while let Some(task) = self.work.0.pop() {
            self.note_task(&task);
            if let Some(e) = state_names::task_expr(&task) {
                self.task_at = Some(e);
            }
            self.step(task)?;
        }
        // The result's copy out is the root's.
        self.task_at = Some(self.body.root);
        let v = self.pop()?;
        if !self.vals.0.is_empty() {
            return Err(malformed("values left on the stack at the end (a build bug)"));
        }
        if self.live {
            self.ret_value(v)?;
        } else if self.is_naked {
            self.b.unreachable();
        } else {
            self.unreachable_of(TrapKind::BodyEnd, Some(self.body.root));
        }
        if let Some(error) = self.b.error() {
            return Err(BuildError::Lir(error.clone()));
        }
        Ok(())
    }

    /// Adapt the walk's value storage to the layout's call convention.
    fn rust_pass(&self, repr: Repr) -> Result<Pass, BuildError> {
        Ok(match repr {
            Repr::None => Pass::Ignore,
            Repr::Agg(row) => {
                let row = &self.layouts.0[row as usize];
                if row.shape.dynamic() {
                    return Ok(Pass::Ref);
                }
                self.ls.get(row.id).rust_pass(self.ground.view())
                    .map_err(|why| signature_error(layout_err(LayoutError { ty: row.ty, why })))?
            }
            _ => {
                let ty = repr.scalar().ok_or(malformed("a scalar of no type"))?;
                crate::layout::rust_scalar(ty, matches!(repr, Repr::Int { signed: true, .. }), false)
            }
        })
    }

    /// The fields of a "rust-call" fn's last parameter, a tuple held as `repr`, by their
    /// offsets and reprs (codegen.md, "Closures and the Fn traits"). A zero-sized tuple has
    /// none: it crosses the call as nothing.
    fn rust_call_fields(&self, repr: Repr) -> Result<Vec<(u32, Repr), A>, BuildError> {
        let mut out = Vec::new_in(self.alloc);
        let l = match repr {
            Repr::None => return Ok(out),
            Repr::Agg(l) => l,
            _ => return Err(malformed("a \"rust-call\" fn's last parameter is not a tuple")),
        };
        let Shape::Fields { first, len } = self.layouts.0[l as usize].shape else {
            return Err(malformed("a \"rust-call\" fn's last parameter is not a tuple"));
        };
        out.reserve(len as usize);
        for j in first..first + len {
            let (_, off, repr) = *self.layout_fields.0.get(j as usize).ok_or(malformed("a tuple's field past its layout"))?;
            out.push((off, repr));
        }
        Ok(out)
    }

    /// A call of a "rust-call" fn whose last argument is written as one tuple value (core's
    /// `(**self).call(args)`): that value, on top of the stack, is replaced by its fields, and
    /// its repr and pass in `reprs` and `passes` by theirs. A field of an aggregate is passed by
    /// its address inside the tuple: the tuple is the caller's copy already.
    fn spread_tuple(&mut self, reprs: &mut CapVec<Repr>, passes: &mut CapVec<Pass>) -> Result<(), BuildError> {
        let lost = || malformed("a \"rust-call\" call without its tuple of arguments");
        let repr = reprs.pop().ok_or_else(lost)?;
        passes.pop().ok_or_else(lost)?;
        if self.vals.0.is_empty() {
            return Err(lost());
        }
        let v = self.pop_val();
        let fields = self.rust_call_fields(repr)?;
        if fields.is_empty() {
            return Ok(());
        }
        let at = self.place(v, repr)?;
        for &(off, frepr) in fields.iter() {
            let to = (at.0, at.1 + off as i32);
            let fv = match frepr {
                Repr::None => V::None,
                Repr::Agg(_) => V::Place(to.0, to.1),
                _ => self.load(frepr, to),
            };
            self.push_val(fv, None);
            with alloc = self.cap_alloc {
                reprs.push(frepr);
                passes.push(self.rust_pass(frepr)?);
            }
        }
        Ok(())
    }

    /// How a value of ground type `g`, held as `repr`, crosses a call of `abi`, extending [`Pass`]
    /// with AAPCS64 homogeneous float aggregates (`1..=4` contiguous `f32`/`f64` lanes).
    fn pass_with_hfa(&mut self, g: PTy, repr: Repr, abi: Abi, item: Option<ItemKey>) -> Result<WalkPass, BuildError> {
        // "rust-call" passes each parameter (its tuple's fields too) as the Rust ABI does.
        if let Abi::Rust | Abi::RustCall = abi {
            return self.rust_pass(repr).map(WalkPass::Plain);
        }
        let refuse = |why| BuildError::CAbi { item, why };
        let adts = self.adts;
        let (layout_size, layout_align, class) = {
            let mut cx = LayoutCx { ground: &mut *self.ground, facts: adts.facts(), scratch: self.scratch };
            self.ls
                .of(g, &mut cx)
                .map_err(CAbiError::Layout)
                .and_then(|id| {
                    let l = *self.ls.get(id);
                    let base = l.call_ty;
                    cabi::class_of(&mut self.ls, base, &mut cx, self.alloc).map(|c| (l.size, l.align, c))
                })
                .map_err(|error| match error {
                    CAbiError::Layout(error) => match layout_err(error) {
                        TyErr::Unsupported(why) | TyErr::Malformed(why) => refuse(why),
                        TyErr::Other(error) => error,
                    },
                    CAbiError::Refused { why, .. } => refuse(why),
                    CAbiError::TooLarge => refuse("more than 2 GiB of stacked arguments"),
                })?
        };
        Ok(match class {
            Class::Ignore => WalkPass::Plain(Pass::Ignore),
            Class::Int { size: 16, .. } => return Err(refuse("a 128-bit integer (a register pair)")),
            // A scalar, or a one-scalar aggregate (a newtype) read and written at offset 0;
            // Apple widens an integer under 32 bits (`cabi::Ext`).
            Class::Int { size, signed } => {
                let ext = match (size < 4, signed) {
                    (true, true) => Ext::Sext,
                    (true, false) => Ext::Zext,
                    (false, _) => Ext::None,
                };
                match repr {
                    Repr::Agg(_) => {
                        let id = self.ls_of(g).map_err(|error| match error {
                            TyErr::Unsupported(why) | TyErr::Malformed(why) => refuse(why),
                            TyErr::Other(error) => error,
                        })?;
                        let s = self.ls.get(id).scalar.ok_or(malformed("a C integer class of a type with no scalar"))?;
                        WalkPass::Plain(Pass::Scalar { ty: prim_ty(s.prim), ext, agg: true })
                    }
                    _ => {
                        let ty = repr.scalar().ok_or(malformed("a scalar of no type"))?;
                        WalkPass::Plain(Pass::Scalar { ty, ext, agg: false })
                    }
                }
            }
            // AAPCS64 6.8 C.1 and 6.9: a float (half, single, double or quad precision) takes
            // one SIMD register, `v[NSRN]`, which the LIR float scalar of its type stands for
            // at the call; a one-float newtype is its float, read and written at offset 0.
            Class::Float { .. } => match repr {
                Repr::Agg(_) => {
                    let id = self.ls_of(g).map_err(|error| match error {
                        TyErr::Unsupported(why) | TyErr::Malformed(why) => refuse(why),
                        TyErr::Other(error) => error,
                    })?;
                    let s = self.ls.get(id).scalar.ok_or(malformed("a C float class of a type with no scalar"))?;
                    WalkPass::Plain(Pass::Scalar { ty: prim_ty(s.prim), ext: Ext::None, agg: true })
                }
                _ => {
                    let ty = repr.scalar().ok_or(malformed("a scalar of no type"))?;
                    WalkPass::Plain(Pass::Scalar { ty, ext: Ext::None, agg: false })
                }
            },
            Class::Hfa { count, size } => {
                let (ty, elem_align) = match size {
                    4 => (Ty::F32, 2u8),
                    8 => (Ty::F64, 3u8),
                    _ => return Err(refuse("a non-f32/f64 homogeneous float aggregate")),
                };
                if !(1..=4).contains(&count) {
                    return Err(refuse("a homogeneous float aggregate outside 1..=4 lanes"));
                }
                if layout_size != u64::from(count) * u64::from(size) || layout_align < elem_align {
                    return Err(refuse("a padded or over-aligned homogeneous float aggregate"));
                }
                WalkPass::Hfa { ty, count }
            }
            Class::Composite { size, align } if size > 16 => {
                let size = u32::try_from(size).map_err(|_| refuse("a composite past 4 GiB"))?;
                WalkPass::Plain(Pass::Memory { size, align })
            }
            // AAPCS64 C.8 starts it at an even register, which a run of `i64`s cannot say.
            Class::Composite { align: 4.., .. } => return Err(refuse("a 16-byte-aligned composite (an even register pair)")),
            Class::Composite { size, .. } => match self.rust_pass(repr)? {
                wide @ Pass::Wide { .. } => WalkPass::Plain(wide),
                _ => WalkPass::Plain(Pass::Words { size: size as u32 }),
            },
        })
    }

    /// How a value of ground type `g`, held as `repr`, crosses a call of `abi` (lib.rs, "Rust
    /// ABI" and "The C ABI"); `item` is the fn a C refusal names (`None` through a pointer).
    fn pass(&mut self, g: PTy, repr: Repr, abi: Abi, item: Option<ItemKey>) -> Result<Pass, BuildError> {
        match self.pass_with_hfa(g, repr, abi, item)? {
            WalkPass::Plain(p) => Ok(p),
            WalkPass::Hfa { ty, count } => Ok(Pass::Hfa { ty, count }),
        }
    }

    /// The lowered signature of passes `inputs` and `ret`: a result pointer first (Rust's plain
    /// pointer, C's `sret`), then each input's registers.
    fn sig_of(&self, inputs: &[Pass], ret: Pass) -> (Guarded<'x, CapVec<Param>>, Guarded<'x, CapVec<Param>>) {
        crate::abi::sig_scratch(inputs, &[], ret, self.cap_alloc)
    }

    /// The lowered signature of passes `inputs` and `ret` with per-input pointer facts
    /// `ptr_facts`: a result pointer first (Rust's plain pointer, C's `sret`), then each input's
    /// registers.
    fn sig_of_with_ptr_facts(
        &self,
        inputs: &[Pass],
        ptr_facts: &[u8],
        ret: Pass,
    ) -> (Guarded<'x, CapVec<Param>>, Guarded<'x, CapVec<Param>>) {
        crate::abi::sig_scratch(inputs, ptr_facts, ret, self.cap_alloc)
    }

    /// The `size` (1 to 8) bytes at `at`, `start` bytes into a value aligned to `align`, as a
    /// zero-extended `i64`: loads of falling powers of two inside the size, so no byte past
    /// the value is read (12 bytes are an `i64`, then an `i32`).
    fn read_word(&mut self, at: (Value, i32), start: u32, size: u32, align: u8) -> Result<Value, BuildError> {
        let mut word = None;
        let mut off = 0u32;
        while off < size {
            let log = (31 - (size - off).leading_zeros()).min(3);
            let ty = WIDTHS[log as usize];
            let a = align.min(log as u8).min((start + off).trailing_zeros().min(7) as u8);
            let x = self.b.load(ty, Flags::NONE, at.0, at.1 + (start + off) as i32, MemAttrs::aligned(a));
            let mut x = self.resize(x, ty, Ty::I64, false);
            if off > 0 {
                let by = self.b.iconst(Ty::I64, u128::from(off * 8));
                x = self.b.binary(Op::Shl, Flags::NONE, x, by);
            }
            word = Some(match word {
                None => x,
                Some(w) => self.b.binary(Op::Or, Flags::NONE, w, x),
            });
            off += 1 << log;
        }
        word.ok_or(malformed("a C register of no bytes"))
    }

    /// Writes the low `size` (1 to 8) bytes of `i64` `word` at `at`, `start` bytes into a value
    /// aligned to `align`, in stores of falling powers of two inside the size.
    fn write_word(&mut self, word: Value, at: (Value, i32), start: u32, size: u32, align: u8) {
        let mut off = 0u32;
        while off < size {
            let log = (31 - (size - off).leading_zeros()).min(3);
            let ty = WIDTHS[log as usize];
            let a = align.min(log as u8).min((start + off).trailing_zeros().min(7) as u8);
            let mut x = word;
            if off > 0 {
                let by = self.b.iconst(Ty::I64, u128::from(off * 8));
                x = self.b.binary(Op::Lshr, Flags::NONE, x, by);
            }
            let x = self.resize(x, Ty::I64, ty, false);
            self.b.store(Flags::NONE, x, at.0, at.1 + (start + off) as i32, MemAttrs::aligned(a));
            off += 1 << log;
        }
    }

    /// The argument values of `v`, held as `repr`, passed as `p`, into `out`.
    /// Returns the fresh `SlotId` when `self.place` had to allocate a temporary slot for a
    /// non-place `v`, so the caller can end it right after the call.
    fn pass_arg(&mut self, v: V, repr: Repr, p: Pass, out: &mut Vec<Value, A>) -> Result<Option<SlotId>, BuildError> {
        self.pass_arg_into(v, repr, p, |x| out.push(x))
    }

    /// The argument values of `v`, held as `repr`, passed as `p`, handed to `push`.
    fn pass_arg_into(&mut self, v: V, repr: Repr, p: Pass, mut push: impl FnMut(Value)) -> Result<Option<SlotId>, BuildError> {
        let mut made = None;
        let fresh = |v: V| !matches!(v, V::Place(..));
        match p {
            Pass::Ignore => {}
            Pass::Scalar { ty, agg: false, .. } => push(self.scalar(v, ty)?),
            Pass::Scalar { ty, agg: true, .. } => {
                let at = self.place(v, repr)?;
                if fresh(v) {
                    made = self.whole_slot(at);
                }
                let attrs = self.mem(repr);
                push(self.b.load(ty, Flags::NONE, at.0, at.1, attrs));
            }
            // `ArgCopy` made the caller's copy; a `byval` one is copied again by the call.
            Pass::Ref | Pass::Memory { .. } => {
                let at = self.place(v, repr)?;
                if fresh(v) {
                    made = self.whole_slot(at);
                }
                push(self.address(at));
            }
            Pass::Wide { metadata } => {
                let (ptr, off) = self.place(v, repr)?;
                if fresh(v) {
                    made = self.whole_slot((ptr, off));
                }
                let attrs = self.mem(repr);
                push(self.b.load(Ty::PTR, Flags::NONE, ptr, off, attrs));
                push(self.b.load(metadata, Flags::NONE, ptr, off + 8, attrs));
            }
            Pass::Words { size } => {
                let at = self.place(v, repr)?;
                if fresh(v) {
                    made = self.whole_slot(at);
                }
                let align = self.size_align(repr).1;
                for k in 0..size.div_ceil(8) {
                    push(self.read_word(at, k * 8, (size - k * 8).min(8), align)?);
                }
            }
            Pass::Hfa { ty, count } => {
                let at = self.place(v, repr)?;
                if fresh(v) {
                    made = self.whole_slot(at);
                }
                let elem_bytes = i32::try_from(Pass::hfa_elem_bytes(ty)).unwrap_or(8);
                let elem_align = Pass::hfa_elem_align(ty);
                for k in 0..i32::from(count) {
                    push(self.b.load(ty, Flags::NONE, at.0, at.1 + k * elem_bytes, MemAttrs::aligned(elem_align)));
                }
            }
        }
        Ok(made)
    }

    /// A value of `repr`, passed as `p`, from the values `next` yields: a parameter in the
    /// callee, or a call's results in the caller.
    fn take_passed(&mut self, repr: Repr, p: Pass, next: &mut dyn Iterator<Item = Value>) -> Result<V, BuildError> {
        let mut one = || next.next().ok_or(malformed("a passed value without its register"));
        Ok(match p {
            Pass::Ignore if matches!(repr, Repr::Agg(_)) => {
                // A ZST with a destructor still needs an aligned place in this frame.
                let (ptr, off) = self.temp(repr);
                V::Place(ptr, off)
            }
            Pass::Ignore => V::None,
            Pass::Scalar { agg: false, .. } => V::Scalar(one()?),
            Pass::Scalar { agg: true, .. } => {
                let x = one()?;
                let at = self.temp(repr);
                let attrs = self.mem(repr);
                self.b.store(Flags::NONE, x, at.0, at.1, attrs);
                V::Place(at.0, at.1)
            }
            Pass::Ref | Pass::Memory { .. } => V::Place(one()?, 0),
            Pass::Wide { .. } => {
                let (ptr, off) = self.temp(repr);
                let attrs = self.mem(repr);
                self.b.store(Flags::NONE, one()?, ptr, off, attrs);
                self.b.store(Flags::NONE, one()?, ptr, off + 8, attrs);
                V::Place(ptr, off)
            }
            Pass::Words { size } => {
                let at = self.temp(repr);
                let align = self.size_align(repr).1;
                for k in 0..size.div_ceil(8) {
                    let w = one()?;
                    self.write_word(w, at, k * 8, (size - k * 8).min(8), align);
                }
                V::Place(at.0, at.1)
            }
            Pass::Hfa { ty, count } => {
                let at = self.temp(repr);
                let elem_bytes = i32::try_from(Pass::hfa_elem_bytes(ty)).unwrap_or(8);
                let elem_align = Pass::hfa_elem_align(ty);
                for k in 0..i32::from(count) {
                    let lane = one()?;
                    self.b.store(Flags::NONE, lane, at.0, at.1 + k * elem_bytes, MemAttrs::aligned(elem_align));
                }
                V::Place(at.0, at.1)
            }
        })
    }

    /// Calls `callee` (a fn reference, or a pointer value) with the values `n` on top of the
    /// stack, of `reprs` passed as `passes`, for a result of `rrepr` passed as `rpass`; pushes
    /// the result.
    fn emit_call(&mut self, callee: Callee, reprs: &[Repr], passes: &[Pass], rrepr: Repr, rpass: Pass) -> Result<(), BuildError> {
        self.emit_call_from(callee, reprs, passes, None, false, rrepr, rpass)
    }

    /// Returns `v` from the function: as the one result, through the result pointer, or as
    /// nothing; the value is made first, then every open scope's `defer`s and drops run,
    /// parameters last.
    fn ret_value(&mut self, v: V) -> Result<(), BuildError> {
        // A coroutine's body returns `Poll::Ready(v)` (coroutine.rs).
        if self.co.is_some() {
            return self.coroutine_return(v);
        }
        // A `.do` machine body writes its result to `out` and returns `(DO_STATUS_DONE, 0)`.
        if self.do_co.is_some() {
            return self.do_machine_return(v);
        }
        let ret = self.ret;
        let mut xs = Vec::with_capacity_in(4, self.alloc);
        match self.ret_pass {
            Pass::Ref | Pass::Memory { .. } => {
                let to = self.sret.ok_or(malformed("an aggregate result without its pointer"))?;
                self.store(v, ret, (to, 0))?;
            }
            p => {
                let _ = self.pass_arg(v, ret, p, &mut xs)?;
            }
        }
        self.run_defers_leaving(0)?;
        self.drop_from(0)?;
        if self.live {
            self.b.ret(&xs);
        } else {
            self.b.unreachable();
        }
        Ok(())
    }

    /// Whether building place `e` runs no code that could write memory: locals, fields,
    /// dereferences and indexes by a local or a literal.
    fn effect_free_place(&self, e: ExprId) -> Result<bool, BuildError> {
        let mut todo = guard(CapVec::new(), self.cap_alloc);
        with alloc = self.cap_alloc {
            todo.0.push(e);
        }
        while let Some(e) = todo.0.pop() {
            match self.expr(e)? {
                Expr::Local(_) | Expr::Lit(_) => {}
                Expr::Paren(x) | Expr::Field { base: x, .. } | Expr::TupleField { base: x, .. } => with alloc = self.cap_alloc { todo.0.push(x) },
                Expr::Unary { op: UnOp::Deref, operand } => with alloc = self.cap_alloc { todo.0.push(operand) },
                // An overloaded index calls `Index::index`, which may write (walk/index.rs).
                Expr::Index { .. } if !self.index_builtin(e)? => return Ok(false),
                Expr::Index { base, index } => {
                    with alloc = self.cap_alloc {
                        todo.0.push(base);
                    }
                    with alloc = self.cap_alloc {
                        todo.0.push(index);
                    }
                }
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    /// Whether `e` builds its aggregate value in a temporary of its own, which a binding or a
    /// call may then take as is: a call (a method call too), a literal.
    fn is_fresh(&self, e: ExprId) -> Result<bool, BuildError> {
        let mut e = e;
        loop {
            if !self.adjust_rows(e).is_empty() {
                return Ok(false);
            }
            match self.expr(e)? {
                Expr::Paren(inner) => e = inner,
                // A method call is a call (`raw`'s `Expr::MethodCall` arm: `Task::Call`), its
                // result in the slot the call made: the Reference, "Place Expressions and Value
                // Expressions", a value expression as a call is. Not here: an `Index` (a place,
                // `*index(&a, i)`), a `?` (its value is a place in the matched temporary), and,
                // until a test shows the slot left alive, an `.await`'s result and an overloaded
                // operator's call.
                Expr::Call { .. }
                | Expr::MethodCall { .. }
                | Expr::Tuple { .. }
                | Expr::Array { .. }
                | Expr::Repeat { .. }
                | Expr::Struct { .. }
                | Expr::Record { .. } => {
                    return Ok(true);
                }
                _ => return Ok(false),
            }
        }
    }

    fn step(&mut self, task: Task) -> Result<(), BuildError> {
        match task {
            Task::Eval(e) => {
                // A temporary scope of its own: opened around its evaluation (walk/temps.rs).
                if self.temp_enter(e)? {
                    return Ok(());
                }
                let rows = self.adjust_rows(e);
                if rows.is_empty() {
                    return self.raw(e);
                }
                self.eval_adjusted(e, rows)?;
            }
            Task::Raw(e) => self.raw(e)?,
            Task::Adjust(e, from) => self.adjust(e, from as usize)?,
            Task::DerefCall(e, n) => self.deref_call(e, n as usize)?,
            Task::LoadAdjusted(e, n) => {
                let v = self.pop()?;
                let at = self.place_any(v)?;
                let t = self.checked.adjusts.column::<2>()[self.adjust_rows(e).start + n as usize];
                let repr = self.repr_at(e, t)?;
                if self.repr_needs_drop(repr) {
                    // A move out of a `Box`'s contents (walk/moves/boxes.rs); any other
                    // dereference is refused there by name.
                    let v = self.move_box_contents(e, n, at, repr)?;
                    self.push_val(v, None);
                    return Ok(());
                }
                let v = self.load(repr, at);
                self.push_val(v, None);
            }
            Task::SpillAdjusted(e) => {
                let v = self.pop()?;
                let repr = self.adjusted_repr(e)?;
                let drop = self.repr_needs_drop(repr);
                let at = match v {
                    V::Place(p, off) if !drop || self.is_fresh(e)? => (p, off),
                    _ => {
                        let at = self.temp(repr);
                        self.store(v, repr, at)?;
                        self.end_temp_val(v);
                        at
                    }
                };
                // Dropped at its statement's end (walk/temps.rs).
                if drop && self.live {
                    self.hold_temp(e, at, repr)?;
                    self.note_temp_spill(e, at);
                } else if !drop && self.live {
                    self.hold_copy_temp(e, at)?;
                }
                self.push_val(V::Place(at.0, at.1), None);
            }
            Task::Place(e) => self.place_of(e)?,
            Task::PlaceDerefs(e, n) => self.place_derefs(e, n)?,
            Task::Intrinsic(e, which) => self.intrinsic(e, which)?,
            Task::Stmt(s) => self.stmt(s)?,
            Task::Discard => {
                let v = self.pop()?;
                self.end_temp_val(v);
            }
            Task::DropValue(e) => {
                let v = self.pop()?;
                let repr = self.adjusted_repr(e)?;
                if self.live && self.repr_needs_drop(repr) {
                    let Repr::Agg(l) = repr else { return Err(malformed("a value that needs drop not held as an aggregate")) };
                    let at = self.place(v, repr)?;
                    let g = self.layouts.0[l as usize].ty;
                    self.drop_at(g, at)?;
                }
                self.end_temp_val(v);
            }
            Task::ScopeEnd { expr, adjusted } => {
                let v = self.pop()?;
                let depth = self.scope_marks.0.len();
                let mark_u32 = *self.scope_marks.0.last().ok_or(malformed("a block's drop scope out of order"))?;
                let mark = usize::try_from(mark_u32).map_err(|_| malformed("a block's drop scope mark past usize"))?;
                let repr = if adjusted { self.adjusted_repr(expr)? } else { self.expr_repr(expr)? };
                let v = self.settle_scope(v, repr, mark, depth)?;
                // Run this scope's registered `defer` bodies in strict LIFO order BEFORE running
                // the scope's value drops (keeping `scope_marks` intact while defers execute so
                // nested blocks and early returns inside a defer still drop this scope's locals).
                self.run_defers_closing(depth)?;
                self.scope_marks.0.pop().ok_or(malformed("a block's drop scope out of order"))?;
                // Last declared first, each with its unwind ladder (walk/unwind_ladder.rs); each
                // binding's own drop reads only its own `owned`, so they are cleared after.
                self.drop_scope(mark, true)?;
                self.end_scope_slots(mark, depth, v);
                for i in mark..self.scope_pats.0.len() {
                    if let Held::Pat(p) = self.scope_pats.0[i] {
                        self.pat_state.owned_mut()[p.ix()] = LocalOwn::None;
                    }
                }
                self.scope_pats.0.truncate(mark);
                self.push_val(v, None);
            }
            Task::TempEnd => self.temp_end()?,
            Task::TempScopeEnd { anchor, value } => self.temp_close(anchor, value)?,
            Task::PushNone => self.push_val(V::None, None),
            Task::CallMonoOutline(region_index) => self.call_mono_outline(region_index)?,
            // The same answer `stmt` had: `v` is the initializer as a scrutinee, owned with its
            // parts (walk/matches/irrefutable.rs `let_owns_parts`); the bindings own themselves.
            Task::Let(p, Some(init)) if self.let_owns_parts(p, init)? => {
                let v = self.pop()?;
                let from = self.bind_let_owned(p, init, v)?;
                self.place_super_let(p, from)?;
            }
            Task::Let(p, init) => {
                let v = self.pop()?;
                // The same answer `stmt` had: `v` is the initializer's place (walk/matches/ref_bind.rs).
                let borrows_place = match init {
                    Some(e) => self.let_borrows_place(p, e)?,
                    None => false,
                };
                let borrows_value = !borrows_place && init.is_some() && self.pat_has_ref_bind(p)?;
                let prebound_slot = match self.pat_state.slots().get(p.ix()).copied().flatten() {
                    Some((Home::Slot(slot), _)) => Some(slot),
                    _ => None,
                };
                if let Some(slot) = prebound_slot {
                    self.clear_dest_slot(slot);
                }
                let already_in_place = !borrows_place
                    && !borrows_value
                    && match (prebound_slot, v, self.pat(p)?) {
                        (Some(slot), V::Place(at, off), Pat::Bind { ann, sub: None, .. }) if ann.by_ref.is_none() => {
                            self.whole_slot((at, off)) == Some(slot)
                        }
                        _ => false,
                    };
                let fresh = match (init, v, self.pat(p)?) {
                    _ if borrows_place || borrows_value || prebound_slot.is_some() => None,
                    (Some(e), V::Place(at, off), Pat::Bind { sub: None, .. }) if self.live && self.is_fresh(e)? => Some((at, off)),
                    _ => None,
                };
                if !already_in_place {
                    match fresh {
                        Some(at) => self.bind_at(p, at)?,
                        None if borrows_place => {
                            let e = init.ok_or(malformed("a `let` place ref binding without an initializer"))?;
                            self.bind_let_place(p, e, v)?;
                        }
                        None if borrows_value => {
                            let e = init.ok_or(malformed("a `let` value ref binding without an initializer"))?;
                            self.bind_let_value_ref(p, e, v)?;
                        }
                        // The initializer's own type: a pattern that peels a reference is recorded
                        // at the peeled one (`bind_value_of`).
                        None => {
                            match init {
                                Some(e) => {
                                    let t = self.adjusted_ty(e)?;
                                    let g = self.ground_ty(t).map_err(|error| Self::ty_err(e, error))?;
                                    self.bind_value_of(p, v, g)?
                                }
                                None => self.bind_value(p, v)?,
                            }
                            self.end_temp_val(v);
                        }
                    }
                }
                let from = self.scope_pats.0.len();
                self.own_pat(p)?;
                self.place_super_let(p, from)?;
            }
            Task::BlockExit(e) => {
                let v = self.pop()?;
                let t = self.targets.0.pop().filter(|t| t.expr == e).ok_or(malformed("a block's break target out of order"))?;
                let exit_du = self.target_du.0.pop().flatten();
                let fall_live = self.live;
                self.join_jump(v, t.repr, t.res, t.exit)?;
                self.begin(t.exit);
                match (fall_live, exit_du) {
                    (true, Some(acc)) => {
                        for (d, &a) in self.definitely_uninit.0.iter_mut().zip(acc.0.iter()) {
                            *d &= a;
                        }
                    }
                    (true, None) => {}
                    (false, Some(acc)) => self.definitely_uninit.0.copy_from_slice(acc.0.as_slice()),
                    (false, None) => self.definitely_uninit.0.fill(0),
                }
                let v = self.join_value(t.repr, t.res);
                self.push_val(v, None);
            }
            Task::If { expr, then, else_ } => {
                let c = self.pop()?;
                let c = self.cond(c)?;
                let repr = self.expr_repr(expr)?;
                let res = self.join_slot(repr);
                let then_block = self.create();
                let else_block = self.create();
                let join = self.create();
                self.du_if_enter();
                self.br(c, (then_block, &[]), (else_block, &[]));
                self.begin(then_block);
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::IfThen { expr, else_, else_block, join, res });
                    self.work.0.push(Task::Eval(then));
                }
            }
            Task::IfThen { expr, else_, else_block, join, res } => {
                let v = self.pop()?;
                let repr = self.expr_repr(expr)?;
                if self.live
                    && let Some(top) = self.if_du.0.last_mut()
                {
                    let dst = top.join;
                    top.any_live = true;
                    self.du_intersect_into(dst);
                }
                self.join_jump(v, repr, res, join)?;
                self.begin(else_block);
                if let Some(&top) = self.if_du.0.last() {
                    self.du_restore(top.entry);
                }
                match else_ {
                    Some(x) => {
                        with alloc = self.cap_alloc {
                            self.work.0.push(Task::IfElse { expr, join, res });
                            self.work.0.push(Task::Eval(x));
                        }
                    }
                    None => {
                        if repr != Repr::None {
                            return Err(malformed("an `if` without `else` whose type has a value"));
                        }
                        if let Some(mut top) = self.if_du.0.pop() {
                            if self.live {
                                self.du_intersect_into(top.join);
                                top.any_live = true;
                            }
                            if top.any_live {
                                self.du_restore(top.join);
                            } else {
                                self.definitely_uninit.0.fill(0);
                            }
                            self.du_pool.0.truncate(top.entry);
                        }
                        self.jump(join, &[]);
                        self.begin(join);
                        self.push_val(V::None, None);
                    }
                }
            }
            Task::IfElse { expr, join, res } => {
                let v = self.pop()?;
                let repr = self.expr_repr(expr)?;
                if let Some(mut top) = self.if_du.0.pop() {
                    if self.live {
                        self.du_intersect_into(top.join);
                        top.any_live = true;
                    }
                    self.join_jump(v, repr, res, join)?;
                    self.begin(join);
                    if top.any_live {
                        self.du_restore(top.join);
                    } else {
                        self.definitely_uninit.0.fill(0);
                    }
                    self.du_pool.0.truncate(top.entry);
                } else {
                    self.join_jump(v, repr, res, join)?;
                    self.begin(join);
                }
                let v = self.join_value(repr, res);
                self.push_val(v, None);
            }
            Task::LetLink { expr, fail, no_read } => {
                self.du_intersect_open_entries();
                self.let_link(expr, fail, no_read)?;
            }
            Task::CondLink(fail) => {
                self.du_intersect_open_entries();
                self.cond_link(fail)?;
            }
            Task::LetElse(s, no_read) => {
                let pre = self.du_push();
                self.let_else_test(s, no_read)?;
                let post_pass = self.du_push();
                self.du_restore(pre);
                with alloc = self.cap_alloc {
                    self.let_else_du.0.push((pre, post_pass));
                }
            }
            Task::LetElseEnd(cont, from, els) => {
                self.let_else_end(cont, from, els)?;
                if let Some((pre, post_pass)) = self.let_else_du.0.pop() {
                    self.du_restore(post_pass);
                    self.du_pool.0.truncate(pre);
                }
            }
            Task::LoopEnd(e) => {
                let t = self.targets.0.pop().filter(|t| t.expr == e).ok_or(malformed("a loop's target out of order"))?;
                let exit_du = self.target_du.0.pop().flatten();
                let header = t.header.ok_or(malformed("a loop without its head"))?;
                if self.live {
                    self.jump(header, &[]);
                } else {
                    self.b.unreachable();
                }
                self.begin(t.exit);
                if let Some(acc) = exit_du {
                    self.definitely_uninit.0.copy_from_slice(acc.0.as_slice());
                } else {
                    self.definitely_uninit.0.fill(0);
                }
                let v = self.join_value(t.repr, t.res);
                self.push_val(v, None);
            }
            Task::Break(target, has_value) => {
                let v = if has_value { self.pop()? } else { V::None };
                let ti = self
                    .targets.0
                    .iter()
                    .rposition(|t| t.expr == target)
                    .ok_or(malformed("a `break` whose target is not around it"))?;
                let Some(&t) = self.targets.0.get(ti) else {
                    return Err(malformed("a `break` whose target is not around it"));
                };
                if !self.live {
                    self.b.unreachable();
                    self.dead_block();
                    self.push_val(V::None, None);
                    return Ok(());
                }
                self.du_record_break(ti);
                let start = self.target_start(t)?;
                let scope_depth = usize::try_from(t.depth).map_err(|_| malformed("a target depth past `usize`"))?.saturating_add(1);
                let temp_depth = usize::try_from(t.temp_depth).map_err(|_| malformed("a target temporary depth past `usize`"))?;
                match t.res {
                    Some(slot) => {
                        let to = (self.b.slot_addr(slot), 0);
                        self.store(v, t.repr, to)?;
                        self.end_temp_val(v);
                        self.run_defers_leaving(scope_depth)?;
                        self.drop_from(start)?;
                        self.end_scope_slots_peek_except(start, scope_depth, Some(temp_depth), Some(slot));
                        if self.live {
                            self.jump(t.exit, &[]);
                        } else {
                            self.b.unreachable();
                        }
                    }
                    None => {
                        let v = self.settle_leaving(v, t.repr, start, scope_depth)?;
                        let arg = self.arg(v, t.repr)?;
                        let kept = arg.and_then(|p| self.value_slot(p));
                        self.run_defers_leaving(scope_depth)?;
                        self.drop_from(start)?;
                        self.end_scope_slots_peek_except(start, scope_depth, Some(temp_depth), kept);
                        if self.live {
                            self.jump(t.exit, arg.as_slice());
                        } else {
                            self.b.unreachable();
                        }
                    }
                }
                self.dead_block();
                self.push_val(V::None, None);
            }
            Task::Return(has_value) => {
                let v = if has_value { self.pop()? } else { V::None };
                self.ret_value(v)?;
                self.dead_block();
                self.push_val(V::None, None);
            }
            Task::Match(e, no_read) => self.match_dispatch(e, no_read)?,
            Task::Arm { m, i } => self.arm(m, i)?,
            Task::Guard { m, i } => {
                let g = self.pop()?;
                let c = self.cond(g)?;
                self.du_intersect_open_entries();
                let st = self.matches.0[m as usize];
                let next = self.arm_blocks.0[(st.first + i + 1) as usize];
                let body = self.create();
                let arm = match self.expr(st.expr) {
                    Ok(Expr::Match { arms, .. }) => self
                        .body
                        .arms
                        .get(arms.range())
                        .and_then(|l| usize::try_from(i).ok().and_then(|ix| l.get(ix)))
                        .copied(),
                    _ => None,
                };
                if self.co.is_some() && let Some(arm) = arm {
                    let miss = self.create();
                    self.br(c, (body, &[]), (miss, &[]));
                    self.begin(miss);
                    self.end_pat_slots(arm.pat)?;
                    self.jump(next, &[]);
                } else {
                    self.br(c, (body, &[]), (next, &[]));
                }
                self.begin(body);
                if let Some(arm) = arm
                    && !self.pat_has_ref(arm.pat)?
                {
                    let scrut_slot = if let Some(at) = st.tested {
                        (!at.by_ref).then(|| self.whole_slot(at.at)).flatten()
                    } else if st.by_ref.is_none() && matches!(st.owner, Owner::None) {
                        st.of_enum.and_then(|(at, ..)| self.whole_slot(at))
                    } else {
                        None
                    };
                    if let Some(slot) = scrut_slot {
                        self.end_temp_slot(slot);
                    }
                }
            }
            Task::GuardAlts { word, chains, n } => {
                self.du_intersect_open_entries();
                self.guard_alts(word, chains, n)?;
            }
            Task::ArmMoves { from, alts } => self.arm_moves(from, alts)?,
            Task::ArmEnd { m } => {
                let v = self.pop()?;
                let st = self.matches.0[m as usize];
                if self.live
                    && let Some(top) = self.match_du.0.last_mut()
                {
                    let dst = top.join;
                    top.any_live = true;
                    self.du_intersect_into(dst);
                }
                self.join_jump(v, st.repr, st.res, st.join)?;
            }
            Task::MatchEnd => {
                let st = self.matches.0.pop().ok_or(malformed("a match's state out of order"))?;
                let none = self.arm_blocks.0[(st.first + st.arms) as usize];
                self.begin(none);
                if let Some((_, _, id)) = st.of_enum
                    && let Variants::Multiple { count, .. } = self.ls.get(id).variants
                {
                    self.unreachable_of_enum(id, count, Some(st.expr))?;
                } else {
                    self.unreachable_of(TrapKind::MatchNoArm, Some(st.expr));
                }
                self.arm_blocks.0.truncate(st.first as usize);
                self.begin(st.join);
                if let Some(top) = self.match_du.0.pop() {
                    if top.any_live {
                        self.du_restore(top.join);
                    } else {
                        self.definitely_uninit.0.fill(0);
                    }
                    self.du_pool.0.truncate(top.entry);
                }
                let v = self.join_value(st.repr, st.res);
                self.push_val(v, None);
            }
            Task::Call(e) => self.call(e)?,
            Task::BecomeCall(e) => self.become_call(e)?,
            Task::OpCall(e) => self.operator_call(e)?,
            Task::Unary(e, op) => {
                let v = self.pop()?;
                let repr = self.expr_repr(e)?;
                let r = match (op, repr) {
                    (UnOp::Neg, Repr::Int { ty, signed }) => {
                        let x = self.scalar(v, ty)?;
                        // [expr.operator.int-overflow]: `-MIN` overflows "unless the operand
                        // is a literal expression (or a literal expression standing alone
                        // inside one or more grouped expressions)".
                        let Expr::Unary { mut operand, .. } = self.expr(e)? else {
                            return Err(malformed("a unary task on another expression"));
                        };
                        while let Expr::Paren(inner) = self.expr(operand)? {
                            operand = inner;
                        }
                        if signed && self.adts.overflow_checks().on() && !matches!(self.expr(operand)?, Expr::Lit(_)) {
                            self.checked_neg(e, x, ty)?
                        } else {
                            self.b.unary(Op::Neg, Flags::NONE, x)
                        }
                    }
                    (UnOp::Not, Repr::Int { ty, .. }) => {
                        let x = self.scalar(v, ty)?;
                        self.b.unary(Op::Not, Flags::NONE, x)
                    }
                    (UnOp::Neg, Repr::Float(ty)) => {
                        let x = self.scalar(v, ty)?;
                        self.b.unary(Op::Fneg, Flags::NONE, x)
                    }
                    (UnOp::Not, Repr::Bool) => {
                        let x = self.scalar(v, Ty::I8)?;
                        let one = self.b.iconst(Ty::I8, 1);
                        self.b.binary(Op::Xor, Flags::NONE, x, one)
                    }
                    _ => return Err(unsupported(e, "this unary operator on this type")),
                };
                self.push_val(V::Scalar(r), None);
            }
            Task::Deref(e) => {
                let v = self.pop()?;
                let p = self.scalar(v, Ty::PTR)?;
                let repr = self.expr_repr(e)?;
                // A builtin `*` of a reference or raw pointer read as a value. Every place
                // expression context (a scrutinee, a borrow's or field's operand, an assignment's
                // left side, a `let` initializer bound by `ref`) builds `*p` by `Task::Place`; a
                // `Box`'s `*` is the check's overloaded dereference (walk/moves/boxes.rs), never
                // this task. So a needs-drop value here is a move out of a place behind a pointer,
                // which the check refuses (E0507; the Reference, [expr.move.movable-place]).
                if self.repr_needs_drop(repr) {
                    return Err(malformed("a move out of a dereference whose type needs drop, which the check refuses (E0507)"));
                }
                let v = self.load(repr, (p, 0));
                self.push_val(v, None);
            }
            Task::Binary(e, op) => self.binary(e, op)?,
            Task::Short { expr, op, rhs } => {
                let l = self.pop()?;
                let c = self.cond(l)?;
                let rhs_block = self.create();
                let join = self.create();
                let entry = self.du_push();
                with alloc = self.cap_alloc {
                    self.short_du.0.push(entry);
                }
                match op {
                    BinOp::And => {
                        let no = self.b.iconst(Ty::I8, 0);
                        self.br(c, (rhs_block, &[]), (join, &[no]));
                    }
                    BinOp::Or => {
                        let yes = self.b.iconst(Ty::I8, 1);
                        self.br(c, (join, &[yes]), (rhs_block, &[]));
                    }
                    _ => return Err(unsupported(expr, "a short-circuit operator other than `&&` and `||`")),
                }
                self.begin(rhs_block);
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::ShortEnd(join));
                    self.work.0.push(Task::Eval(rhs));
                }
            }
            Task::ShortEnd(join) => {
                let r = self.pop()?;
                let r = self.scalar(r, Ty::I8)?;
                let rhs_live = self.live;
                if let Some(entry) = self.short_du.0.pop() {
                    if rhs_live {
                        self.du_intersect_into(entry);
                    }
                    self.du_restore(entry);
                    self.du_pool.0.truncate(entry);
                }
                self.jump(join, &[r]);
                self.begin(join);
                let p = self.b.param(Ty::I8);
                self.push_val(V::Scalar(p), None);
            }
            Task::Assign(e) => {
                let to = self.pop()?;
                let v = self.pop()?;
                let Expr::Assign { lhs, .. } = self.expr(e)? else { return Err(malformed("an assignment's task on another expression")) };
                let repr = self.expr_repr(lhs)?;
                let at = self.place(to, repr)?;
                if self.live && self.repr_needs_drop(repr) {
                    // The old value is dropped before the store, the new one held apart from
                    // anything the drop could write.
                    let v = match v {
                        V::Place(..) => {
                            let tmp = self.temp(repr);
                            self.store(v, repr, tmp)?;
                            self.end_temp_val(v);
                            V::Place(tmp.0, tmp.1)
                        }
                        other => other,
                    };
                    match self.local_of(lhs)? {
                        Some(p) if self.local_drops(p) => {
                            self.note_whole_assign(e, p);
                            self.drop_local(p, false)?;
                            self.store(v, repr, at)?;
                            self.set_flag(p, true);
                            self.hold_all(p);
                            self.set_pat_flag(p.ix(), PAT_INIT, true);
                        }
                        // A whole binding this closure captures and does not own: by reference
                        // (its home is the enclosing body's binding, behind the field's pointer:
                        // closure.rs `bind_capture_at`), or by value in an `Fn`/`FnMut` body
                        // (the environment's field, borrowed with the environment). The
                        // Reference, "Assignment expressions": "It then has the effect of first
                        // dropping the value at the assigned place, unless the place is an
                        // uninitialized local variable or an uninitialized field of a local
                        // variable", then moving the value in. A captured binding is
                        // initialized (a capture reads it: E0381), and its owner, the
                        // enclosing body or the environment, drops what this store leaves
                        // there. tempo consensus-config `read_secret_inner`'s closure 0
                        // (`read_result = Err(..)` through a `&mut` capture), t1530.
                        Some(p) if self.captured_whole(p) => {
                            let Repr::Agg(l) = repr else { return Err(malformed("a value that needs drop not held as an aggregate")) };
                            let g = self.layouts.0[l as usize].ty;
                            self.drop_at(g, at)?;
                            self.store(v, repr, at)?;
                        }
                        Some(_) => return Err(malformed("an assignment to a binding that needs drop and is not owned")),
                        None => {
                            let Repr::Agg(l) = repr else { return Err(malformed("a value that needs drop not held as an aggregate")) };
                            let g = self.layouts.0[l as usize].ty;
                            // An owned field of a closure body's environment drops by its state
                            // (walk/moves/env_places.rs); a field of a local with field flags by
                            // its bits (walk/moves.rs).
                            if !self.assign_env_place(lhs, at, v, repr)? {
                                self.assign_over(lhs, g, at, v, repr)?;
                            }
                        }
                    }
                    self.end_temp_val(v);
                } else {
                    self.store(v, repr, at)?;
                    self.end_temp_val(v);
                    if self.live {
                        if let Some(p) = self.local_of(lhs)? {
                            self.note_whole_assign(e, p);
                            self.hold_all(p);
                        } else if let Repr::Agg(l) = repr
                            && let Ok(ix) = usize::try_from(l)
                            && self.layouts.0.get(ix).is_some_and(|row| row.placed)
                        {
                            self.reinit_field_bits(lhs)?;
                        }
                    }
                }
                self.push_val(V::None, None);
            }
            Task::AssignOp(e, op) => {
                let to = self.pop()?;
                let r = self.pop()?;
                let Expr::AssignOp { lhs, rhs, .. } = self.expr(e)? else {
                    return Err(malformed("an assignment's task on another expression"));
                };
                let lrepr = self.expr_repr(lhs)?;
                let rrepr = self.adjusted_repr(rhs)?;
                let ty = lrepr.scalar().ok_or(unsupported(e, "a compound assignment to a non-scalar"))?;
                let (p, off) = self.place(to, lrepr)?;
                let l = self.load(lrepr, (p, off));
                let l = self.scalar(l, ty)?;
                let rty = rrepr.scalar().ok_or(unsupported(e, "a compound assignment of a non-scalar"))?;
                let r = self.scalar(r, rty)?;
                // The Reference, "Compound assignment expressions": for primitive types `a op= b`
                // is `a = a op b` once, so a float's is its IEEE operator (walk/numbers.rs), as
                // core's `impl DivAssign for f32` (`*self /= other`) needs.
                let x = match lrepr {
                    Repr::Float(_) => self.float_binary(e, op, l, r)?,
                    _ => self.arith(e, op, l, r, lrepr, rrepr)?,
                };
                self.store(V::Scalar(x), lrepr, (p, off))?;
                self.push_val(V::None, None);
            }
            Task::Cast(e) => self.cast(e)?,
            Task::InitAt { off, repr } => {
                let v = self.pop()?;
                let V::Place(p, at) = *self.vals.0.last().ok_or(malformed("an aggregate literal without its place"))? else {
                    return Err(malformed("an aggregate literal without its place"));
                };
                let off_i32 = i32::try_from(off).map_err(|_| malformed("an aggregate literal field offset past `i32`"))?;
                let dst_off = at.checked_add(off_i32).ok_or(malformed("an aggregate literal field offset overflow"))?;
                let dst = (p, dst_off);
                let already = match v {
                    V::Place(vp, voff) => self.same_place((vp, voff), dst),
                    _ => false,
                };
                if !already {
                    self.store(v, repr, dst)?;
                    self.end_temp_val(v);
                }
                // The literal owns it now (walk/val_stack.rs).
                self.stored_part(off, repr)?;
            }
            Task::LitBuilt { l } => self.literal_built(l)?,
            Task::BuildAgg { expr, l, variant } => self.build_agg(expr, l, variant)?,
            Task::StructBase(e) => self.struct_update_base(e)?,
            Task::InitDefaults(e) => self.init_defaults(e)?,
            // A field of an unsized place: of a struct ending in a slice or `str`, reached
            // through its wide pointer (walk/unsized_tail.rs).
            Task::Field(e) | Task::FieldPlace(e) if matches!(self.vals.0.last(), Some(V::Unsized(..))) => {
                self.unsized_field(e, matches!(task, Task::FieldPlace(_)))?;
            }
            Task::Field(_) | Task::FieldPlace(_) if !self.live && matches!(self.vals.0.last(), Some(V::None)) => {
                let _ = self.pop()?;
                self.push_val(V::None, None);
            }
            Task::Field(e) | Task::FieldPlace(e) => {
                let (field_off, repr) = self.field(e)?;
                let src = self.pop()?;
                let (p, off) = self.place_any(src)?;
                let at = (p, off + field_off as i32);
                let v = match task {
                    // A partial move out of a local (walk/moves.rs).
                    Task::Field(_) if self.repr_needs_drop(repr) => self.move_field(e, at, repr)?,
                    Task::Field(_) => self.load(repr, at),
                    _ => V::Place(at.0, at.1),
                };
                self.push_val(v, None);
                self.end_temp_val(src);
            }
            Task::IndexPlace(e) => self.index_place(e)?,
            Task::IndexCall(e) => self.index_call(e)?,
            Task::LoadPlace(e) => {
                let src = self.pop()?;
                if !self.live && matches!(src, V::None) {
                    self.push_val(V::None, None);
                    return Ok(());
                }
                let at = self.place_any(src)?;
                let repr = self.expr_repr(e)?;
                if self.repr_needs_drop(repr) {
                    return Err(unsupported(e, "a move out of an indexed element whose type needs drop"));
                }
                let v = self.load(repr, at);
                self.push_val(v, None);
                self.end_temp_val(src);
            }
            Task::DerefPlace => {
                // A thin pointer is a scalar (`repr`); a wide one is an aggregate whose
                // dereference is an unsized place, kept as the pointer's own memory.
                // In unreachable code (`!self.live`), a diverged pointer value is `V::None`
                // without carrying thin vs wide; keep `V::None` so a following `Task::Ref`
                // (reborrow) does not turn a dead wide reference into a thin `V::Scalar`.
                let v = match self.pop()? {
                    V::Place(p, off) => V::Unsized(p, off),
                    V::None if !self.live => V::None,
                    v => V::Place(self.scalar(v, Ty::PTR)?, 0),
                };
                self.push_val(v, None);
            }
            Task::Spill(e) => {
                let v = self.pop()?;
                let repr = self.expr_repr(e)?;
                let drop = self.repr_needs_drop(repr);
                let at = match v {
                    V::Place(p, off) if !drop || self.is_fresh(e)? => (p, off),
                    _ => {
                        let at = self.temp(repr);
                        self.store(v, repr, at)?;
                        self.end_temp_val(v);
                        at
                    }
                };
                // Dropped at its statement's end (walk/temps.rs).
                if drop && self.live {
                    self.hold_temp(e, at, repr)?;
                    self.note_temp_spill(e, at);
                } else if !drop && self.live {
                    self.hold_copy_temp(e, at)?;
                }
                self.push_val(V::Place(at.0, at.1), None);
            }
            Task::ArgCopy(a) => {
                let v = self.pop()?;
                let repr = self.adjusted_repr(a)?;
                let v = match v {
                    V::Place(..) if self.is_fresh(a)? => v,
                    _ => {
                        let at = self.temp(repr);
                        self.store(v, repr, at)?;
                        self.end_temp_val(v);
                        self.name_temp_at(at, a);
                        V::Place(at.0, at.1)
                    }
                };
                // The caller's copy is the walk's own until the call takes it: a call that
                // unwinds before then drops it (walk/val_stack.rs).
                let owned = self.owned_arg(repr);
                self.push_val(v, owned);
            }
            Task::Repeat(e) => self.repeat(e)?,
            Task::FormatArgs(e) => self.format_args_done(e)?,
            Task::FmtBorrow(a) => self.format_args_borrow(a)?,
            Task::Await(e) => self.await_poll(e)?,
            Task::DoSuspend(e) => self.do_suspend(e)?,
            Task::Asm(e) => self.asm_done(e)?,
            Task::AsmLabel { block, body, join } => self.asm_label(block, body, join),
            Task::AsmLabelEnd(join) => self.asm_label_end(join)?,
            Task::AsmJoin(join) => self.asm_join(join),
            Task::Ref => {
                let v = match self.pop()? {
                    // A borrow of an unsized place is the wide pointer that reached it.
                    V::Unsized(p, off) => V::Place(p, off),
                    // In unreachable code (`!self.live`), a dead place expression (`V::None`) may
                    // be sized or unsized; preserve `V::None` so consumers materialize it at their
                    // expected `Repr` (`scalar` vs `place`) instead of producing a thin `V::Scalar`
                    // where a wide `V::Place` is expected.
                    V::None if !self.live => V::None,
                    v => {
                        let at = self.place_any(v)?;
                        V::Scalar(self.address(at))
                    }
                };
                self.push_val(v, None);
            }
        }
        Ok(())
    }

    /// Pushes the tasks that evaluate `e` and apply its adjustments `rows` (lib.rs,
    /// "Adjustments"): the leading dereferences and the borrow as a pointer to the place they
    /// reach (never a copy of the value), a dereference with no borrow as a load from that
    /// place, then the coercions as value steps.
    fn eval_adjusted(&mut self, e: ExprId, rows: core::ops::Range<usize>) -> Result<(), BuildError> {
        let kinds = &self.checked.adjusts.column::<1>()[rows];
        let lead = kinds.iter().take_while(|k| matches!(k, AdjustKind::Deref { .. })).count();
        let borrow = matches!(kinds.get(lead), Some(AdjustKind::Borrow { .. }));
        // A `&mut` autoref or reborrow is a mutable place context (walk/index.rs).
        if matches!(kinds.get(lead), Some(AdjustKind::Borrow { mutbl: Mutbl::Mut, .. })) {
            self.refuse_mut_through_overloaded_index(e)?;
        }
        let from = lead + usize::from(borrow);
        if kinds[from..].iter().any(|k| matches!(k, AdjustKind::Deref { .. } | AdjustKind::Borrow { .. })) {
            return Err(unsupported(e, "a dereference or a borrow after a coercion in one adjustment list"));
        }
        if from < kinds.len() {
            with alloc = self.cap_alloc {
                self.work.0.push(Task::Adjust(e, from as u32));
            }
        }
        match (lead, borrow) {
            (0, false) => self.raw(e)?,
            // An autoref promoted to a `'static` slot (walk/promote.rs — shared autorefs and
            // mutable empty-array autorefs like `[].iter_mut()`): the address of `e`'s constant
            // row, never a frame temporary; any coercions after it (e.g. `Unsize`) were already
            // pushed above as `Task::Adjust(e, 1)`. An `Expr::Ref` listed in `Checked::promoted`
            // promotes its own `&operand`, not a further autoref of it.
            (0, true)
                if !matches!(self.expr(e)?, Expr::Ref { .. } | Expr::Index { .. })
                    && matches!(kinds[0], AdjustKind::Borrow { raw: false, .. })
                    && self.is_promoted(e) =>
            {
                self.promoted_ref(e)?;
            }
            // An autoref: the address of `e`'s own place.
            (0, true) => {
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::Ref);
                    self.work.0.push(Task::PlaceDerefs(e, 0));
                }
            }
            // A reborrow: the pointer to the place the dereferences reach is the borrow.
            (_, true) => self.push_deref_chain(e, lead)?,
            // A dereference with no borrow: a copy out of the place.
            (_, false) => {
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::LoadAdjusted(e, (lead - 1) as u32));
                    self.work.0.push(Task::DerefPlace);
                }
                self.push_deref_chain(e, lead)?;
            }
        }
        Ok(())
    }

    /// Count of leading adjustments of `e` (within the first `lead`) that are dereferences of a
    /// reference, raw pointer, array-to-slice, or `Box` (never a user `Deref::deref` call).
    fn leading_place_derefs(&mut self, e: ExprId, lead: usize) -> Result<usize, BuildError> {
        let rows = self.adjust_rows(e);
        let mut n = 0usize;
        for i in 0..lead {
            let kind = *self
                .checked
                .adjusts
                .column::<1>()
                .get(rows.start + i)
                .ok_or(malformed("an adjustment row past `adjusts`"))?;
            match kind {
                AdjustKind::Deref { overloaded: None } => n += 1,
                AdjustKind::Deref { overloaded: Some(_) } => {
                    let t = self.ty_before(e, i)?;
                    let g = self.ground_ty(t).map_err(|error| Self::ty_err(e, error))?;
                    if self.box_arg(g).map_err(|error| Self::ty_err(e, error))?.is_some() {
                        n += 1;
                    } else {
                        break;
                    }
                }
                _ => break,
            }
        }
        Ok(n)
    }

    /// Pushes the tasks that leave a pointer to the place `e`'s first `lead` adjustments (all
    /// dereferences) reach: a builtin one loads the next pointer from the place, an overloaded
    /// one calls `Deref::deref` with the pointer to its `Self` (`DerefCall`).
    fn push_deref_chain(&mut self, e: ExprId, lead: usize) -> Result<(), BuildError> {
        let place_n = self.leading_place_derefs(e, lead)?;
        let place_u32 = u32::try_from(place_n).map_err(|_| malformed("dereference adjustments past u32"))?;
        let rows = self.adjust_rows(e);
        let kinds = &self.checked.adjusts.column::<1>()[rows.start..rows.start + lead];
        // The tasks run first to last, so they are pushed last to first.
        for i in (place_n.max(1)..lead).rev() {
            match kinds[i] {
                AdjustKind::Deref { overloaded: Some(_) } => with alloc = self.cap_alloc { self.work.0.push(Task::DerefCall(e, i as u32)) },
                // The pointer step `i` dereferences is the place step `i - 1` reached, loaded
                // at its own type: a wide pointer whole (rule 76: never as a thin one).
                _ => {
                    with alloc = self.cap_alloc {
                        self.work.0.push(Task::LoadAdjusted(e, (i - 1) as u32));
                        self.work.0.push(Task::DerefPlace);
                    }
                }
            }
        }
        if place_n > 0 {
            // Leading builtin and `Box` dereferences go through `PlaceDerefs` so a closure body
            // whose environment holds a place below its binding (`*r`, `**r`, `*b`: env_places.rs)
            // reads the captured place rather than the un-dereferenced root.
            with alloc = self.cap_alloc {
                self.work.0.push(Task::Ref);
                self.work.0.push(Task::PlaceDerefs(e, place_u32));
            }
        } else {
            // `e` is the `Self`: borrowed in place, or a promoted `'static` slot when listed in
            // `Checked::promoted` (e.g. `&*TEST_DATA` on a `Freeze` non-drop `const`).
            with alloc = self.cap_alloc {
                self.work.0.push(Task::DerefCall(e, 0));
            }
            if !matches!(self.expr(e)?, Expr::Ref { .. } | Expr::Index { .. })
                && matches!(kinds[0], AdjustKind::Deref { overloaded: Some(Mutbl::Not) })
                && self.is_promoted(e)
            {
                self.promoted_ref(e)?;
            } else {
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::Ref);
                    self.work.0.push(Task::PlaceDerefs(e, 0));
                }
            }
        }
        Ok(())
    }

    /// The type `e` has before its adjustment `n`: its own for the first, else the one the
    /// adjustment before it made.
    fn ty_before(&self, e: ExprId, n: usize) -> Result<PTy, BuildError> {
        match n {
            0 => self.expr_ty(e),
            _ => Ok(self.checked.adjusts.column::<2>()[self.adjust_rows(e).start + n - 1]),
        }
    }

    /// Adjustment `n` of `e`, an overloaded dereference: calls `Deref::deref` (or
    /// `DerefMut::deref_mut`) at `[Self]` with the pointer on top, and leaves the reference it
    /// returns. A reference to an unsized target (`String` to `str`, `W` to `[u8]`) is a wide
    /// pointer, left as the place of its own memory (`emit_call` puts an aggregate result in a
    /// temporary); the `DerefPlace` after makes that the target's unsized place (`V::Unsized`),
    /// exactly as for the builtin `*r` of `r: &[T]`. The Reference, "The dereference operator":
    /// "On non-pointer types *x is equivalent to *std::ops::Deref::deref(&x) in an immutable
    /// place expression context". Its consumers are the unsized place's: a borrow, a field of
    /// an unsized tail, an index (`push_index_base`) and a pattern (walk/matches.rs).
    fn deref_call(&mut self, e: ExprId, n: usize) -> Result<(), BuildError> {
        let rows = self.adjust_rows(e);
        let kinds = &self.checked.adjusts.column::<1>()[rows.start..rows.end];
        let AdjustKind::Deref { overloaded: Some(m) } = kinds[n] else {
            return Err(malformed("a deref call on an adjustment that is not an overloaded dereference"));
        };
        let mut_after = kinds[n + 1..].iter().any(|k| matches!(k, AdjustKind::Borrow { mutbl: Mutbl::Mut, .. }));
        let self_t = self.ty_before(e, n)?;
        let target_t = self.checked.adjusts.column::<2>()[rows.start + n];
        let g_self = self.ground_ty(self_t).map_err(|error| Self::ty_err(e, error))?;
        let g_target = self.ground_ty(target_t).map_err(|error| Self::ty_err(e, error))?;
        // A `Box`'s dereference is the builtin one (walk/moves/boxes.rs): alloc's
        // `Deref::deref` for a box is `&**self`, which would call itself.
        if self.box_arg(g_self).map_err(|error| Self::ty_err(e, error))?.is_some() {
            return self.box_deref_builtin(e, m, g_self, g_target);
        }
        // A place borrowed `&mut` through `Deref::deref` would be written through a shared
        // reference: the check must record `DerefMut` there (rustc's
        // `convert_place_derefs_to_mutable`), and the build never upgrades it on its own.
        if m == Mutbl::Not && mut_after {
            return Err(unsupported(e, "a `&mut` borrow through an overloaded dereference the check recorded as `Deref::deref`, not `DerefMut::deref_mut`"));
        }
        let name = match m {
            Mutbl::Not => "deref",
            Mutbl::Mut => "deref_mut",
        };
        let item = self.adts.deref_fn(m).ok_or(BuildError::NoLangFn { expr: Some(e), name })?;
        let g_arg = self.ground.intern(PNode::Ref(m, g_self)).map_err(|_| malformed("the ground table is full"))?;
        let g_ret = self.ground.intern(PNode::Ref(m, g_target)).map_err(|_| malformed("the ground table is full"))?;
        let arepr = self.repr(g_arg).map_err(|error| Self::ty_err(e, error))?;
        // A wide `rrepr` (an aggregate) comes back as `V::Place` of its temporary: the memory
        // `DerefPlace` keeps as the unsized place (`take_passed`, every aggregate pass).
        let rrepr = self.repr(g_ret).map_err(|error| Self::ty_err(e, error))?;
        let abi = self.adts.abi(item).ok_or(BuildError::NoAbi { item })?;
        let rpass = self.pass(g_ret, rrepr, abi, Some(item))?;
        let args = self.ground.intern_list(&[g_self]).map_err(|_| malformed("the ground table is full"))?;
        let instance = Instance { item, args };
        // `dyn Deref` or a trait object whose supertrait chain includes `Deref` / `DerefMut`:
        // dispatch dynamically through the vtable slot with the thin data pointer.
        if let Some(DynSlot { slot, by_value, .. }) = self.dyn_slot(e, instance)? {
            self.refuse_tracked_slot(e, instance)?;
            if by_value {
                return Err(malformed("a `Deref` or `DerefMut` vtable slot marked by-value"));
            }
            let v = self.pop()?;
            let place = self.place(v, arepr)?;
            let data = self.load(Repr::Ptr, place);
            let data = self.scalar(data, Ty::PTR)?;
            let vt = self.load(Repr::Ptr, (place.0, place.1 + 8));
            let vt = self.scalar(vt, Ty::PTR)?;
            self.end_temp_val(v);
            let thin = self.thin_receiver(e, g_arg)?;
            let trepr = self.repr(thin).map_err(|error| Self::ty_err(e, error))?;
            let tpass = self.pass(thin, trepr, abi, Some(item))?;
            self.push_val(V::Scalar(data), None);
            let off = 8 * (crate::vtable::HEADER_WORDS + slot);
            let off = i32::try_from(off).map_err(|_| malformed("a vtable slot past 2^31 bytes"))?;
            let f = self.b.load(Ty::PTR, Flags::NONE, vt, off, MemAttrs::aligned(3));
            return self.emit_call(Callee::Pointer(f), &[trepr], &[tpass], rrepr, rpass);
        }
        // An unsized `Self` (`struct Bytes([u8])` with `impl Deref for Bytes`, winnow's
        // `SliceLen for &Bytes`, or `impl Deref for dyn Other`): `&Self` is a wide pointer, an
        // aggregate, on top as the place of its memory (`Task::Ref` of the unsized place, or the
        // loaded pointer of the step before). It is passed as every aggregate argument is, from
        // the caller's own copy (`Task::ArgCopy`'s rule), so the callee's parameter is never the
        // place it came from.
        match arepr {
            Repr::Ptr => {}
            Repr::Agg(_) => {
                let v = self.pop()?;
                let at = self.temp(arepr);
                self.store(v, arepr, at)?;
                self.push_val(V::Place(at.0, at.1), None);
            }
            _ => return Err(malformed("a reference to a `Deref` `Self` that is neither a thin nor a wide pointer")),
        }
        let apass = self.pass(g_arg, arepr, abi, Some(item))?;
        self.call_instance(Some(e), instance, &[arepr], &[apass], None, rrepr, rpass)
    }

    /// Applies `e`'s adjustments from its `from`th on, all coercions, to the value on top, in
    /// order. A step the build has no form for is refused by name, never skipped.
    fn adjust(&mut self, e: ExprId, from: usize) -> Result<(), BuildError> {
        let rows = self.adjust_rows(e);
        for n in from..rows.len() {
            let kind = self.checked.adjusts.column::<1>()[rows.start + n];
            let t = self.checked.adjusts.column::<2>()[rows.start + n];
            match kind {
                AdjustKind::NeverToAny => {
                    let repr = self.repr_at(e, t)?;
                    let v = self.pop()?;
                    // core's primitive_docs.rs, the `!` type: "`!` represents the type of
                    // diverging computations -- computations which never resolve to any value",
                    // and "since `!` has no values (since it is uninhabited), it is a marker for
                    // unreachable code". A `!` value reached in live code (a read of a `!`
                    // place: `*self` of `self: &!`, core's `impl Debug for !`) means control
                    // never gets here: the block ends, and the coerced value below is built in
                    // the dead block after it (a call returning `!` already ended its block).
                    if self.live {
                        self.unreachable_of(TrapKind::NeverValue, Some(e));
                        self.dead_block();
                    }
                    let v = match repr.kept() {
                        Kept::None => V::None,
                        Kept::Agg(_) => {
                            let (p, off) = self.place(v, repr)?;
                            V::Place(p, off)
                        }
                        Kept::Scalar(ty) => V::Scalar(self.scalar(v, ty)?),
                    };
                    self.push_val(v, None);
                }
                // A raw pointer's mutability, a fn pointer's `unsafe`: the same bits.
                AdjustKind::MutToConstPointer | AdjustKind::UnsafeFnPointer => {}
                // A fn item to a pointer (lib.rs, "Fn pointers"): the address of its instance.
                AdjustKind::ReifyFnPointer => {
                    self.pop()?;
                    let before = self.ty_before(e, n)?;
                    let PNode::FnDef(item, args) = self.node_at(e, before)? else {
                        return Err(malformed("a fn pointer made of other than a fn item"));
                    };
                    let p = self.reify_addr(e, Instance { item, args })?;
                    self.push_val(V::Scalar(p), None);
                }
                AdjustKind::Unsize => self.unsize(e, n)?,
                // A closure that captures nothing to a pointer: its `call_once` (closure.rs
                // `closure_fn_addr`).
                AdjustKind::ClosureFnPointer => {
                    self.pop()?;
                    let before = self.ty_before(e, n)?;
                    let p = self.closure_fn_addr(e, before)?;
                    self.push_val(V::Scalar(p), None);
                }
                AdjustKind::Deref { .. } | AdjustKind::Borrow { .. } => {
                    return Err(malformed("a dereference or a borrow among the value adjustments"));
                }
                AdjustKind::UnionInject { variant } => self.union_inject(e, t, variant)?,
                AdjustKind::UnionWiden => self.union_widen(e, n, t)?,
                AdjustKind::RecordProject => self.record_project(e, n, t)?,
                AdjustKind::UniformityWiden => {}
            }
        }
        Ok(())
    }

    /// Projects a wider structural record on top to a narrower structural record `dst_t`
    /// (`{ host, port, tls } -> { host }`), copying retained fields by canonical field name and
    /// dropping any unused source fields that need drop.
    fn record_project(&mut self, e: ExprId, n: usize, dst_t: PTy) -> Result<(), BuildError> {
        let src_t = self.ty_before(e, n)?;
        let src_g = self.ground_ty(src_t).map_err(|error| Self::ty_err(e, error))?;
        let dst_g = self.ground_ty(dst_t).map_err(|error| Self::ty_err(e, error))?;
        if src_g == dst_g {
            return Ok(());
        }
        let PNode::Record(src_schema, src_list) = self.ground_node(src_g).map_err(|error| Self::ty_err(e, error))? else {
            return Err(malformed("a record projection from other than a structural record"));
        };
        let PNode::Record(dst_schema, dst_list) = self.ground_node(dst_g).map_err(|error| Self::ty_err(e, error))? else {
            return Err(malformed("a record projection to other than a structural record"));
        };
        let mut src_names = guard(CapVec::new(), self.cap_alloc);
        let mut dst_names = guard(CapVec::new(), self.cap_alloc);
        let mut src_fields = guard(CapVec::new(), self.cap_alloc);
        let mut dst_fields = guard(CapVec::new(), self.cap_alloc);
        {
            let gv = self.ground.view();
            let cv = self.checked.types.view();
            let s_ns = gv
                .record_names(src_schema)
                .or_else(|| cv.record_names(src_schema))
                .ok_or(malformed("a projected source record missing schema names"))?;
            let d_ns = gv
                .record_names(dst_schema)
                .or_else(|| cv.record_names(dst_schema))
                .ok_or(malformed("a projected target record missing schema names"))?;
            with alloc = self.cap_alloc {
                src_names.0.extend_from_slice(s_ns);
                dst_names.0.extend_from_slice(d_ns);
                src_fields.0.extend_from_slice(gv.list(src_list).map_err(|_| malformed("a source record's fields past the ground table"))?);
                dst_fields.0.extend_from_slice(gv.list(dst_list).map_err(|_| malformed("a target record's fields past the ground table"))?);
            }
        }
        let v = self.pop()?;
        let src_repr = self.repr(src_g).map_err(|error| Self::ty_err(e, error))?;
        let dst_repr = self.repr(dst_g).map_err(|error| Self::ty_err(e, error))?;
        if !self.live {
            match dst_repr {
                Repr::None => self.push_val(V::None, None),
                Repr::Agg(_) => {
                    let dst_at = self.temp(dst_repr);
                    self.push_val(V::Place(dst_at.0, dst_at.1), None);
                }
                _ => return Err(malformed("a structural record not held as an aggregate")),
            }
            return Ok(());
        }
        let src_at = match src_repr {
            Repr::None => None,
            Repr::Agg(src_l) => Some((src_l, self.place(v, src_repr)?)),
            _ => return Err(malformed("a structural record not held as an aggregate")),
        };
        let out_val = match dst_repr {
            Repr::None => V::None,
            Repr::Agg(dst_l) => {
                let dst_at = self.temp(dst_repr);
                let Some((src_l, sat)) = src_at else {
                    return Err(malformed("a non-ZST record projected from a ZST record"));
                };
                for (di, &nm) in dst_names.0.iter().enumerate() {
                    let si = src_names.0
                        .iter()
                        .position(|&sn| sn == nm)
                        .ok_or(malformed("a projected record missing a target field in source"))?;
                    let ft = *dst_fields.0.get(di).ok_or(malformed("a target record field past its list"))?;
                    let frepr = self.repr(ft).map_err(|error| Self::ty_err(e, error))?;
                    if frepr == Repr::None {
                        continue;
                    }
                    let soff = self.field_offset(src_l, si)?;
                    let doff = self.field_offset(dst_l, di)?;
                    let soff_i32 = i32::try_from(soff).map_err(|_| malformed("a record field offset past `i32`"))?;
                    let doff_i32 = i32::try_from(doff).map_err(|_| malformed("a record field offset past `i32`"))?;
                    let fv = self.load(frepr, (sat.0, sat.1 + soff_i32));
                    self.store(fv, frepr, (dst_at.0, dst_at.1 + doff_i32))?;
                }
                V::Place(dst_at.0, dst_at.1)
            }
            _ => return Err(malformed("a structural record not held as an aggregate")),
        };
        for (si, &sn) in src_names.0.iter().enumerate() {
            if dst_names.0.iter().any(|&dn| dn == sn) {
                continue;
            }
            let ft = *src_fields.0.get(si).ok_or(malformed("a source record field past its list"))?;
            if !self.needs_drop(ft).map_err(|error| Self::ty_err(e, error))? {
                continue;
            }
            let at = match src_at {
                Some((src_l, sat)) => {
                    let soff = self.field_offset(src_l, si)?;
                    let soff_i32 = i32::try_from(soff).map_err(|_| malformed("a record field offset past `i32`"))?;
                    (sat.0, sat.1 + soff_i32)
                }
                None => {
                    let slot = self.b.slot(0, 1, SlotKind::Temp);
                    (self.b.slot_addr(slot), 0)
                }
            };
            self.drop_at(ft, at)?;
        }
        let owns = self.repr_needs_drop(dst_repr).then_some(dst_g);
        self.push_val(out_val, owns);
        Ok(())
    }

    /// Injects the value on top into structural union type `dst_t` at member `variant`.
    fn union_inject(&mut self, e: ExprId, dst_t: PTy, variant: u32) -> Result<(), BuildError> {
        let v = self.pop()?;
        let dst_g = self.ground_ty(dst_t).map_err(|error| Self::ty_err(e, error))?;
        if let PNode::Union(ul) = self.ground_node(dst_g).map_err(|error| Self::ty_err(e, error))?
            && ul.len == 1
        {
            if variant != 0 {
                return Err(malformed("a single-member union injection at a non-zero variant"));
            }
            let owns = self.needs_drop(dst_g).map_err(|error| Self::ty_err(e, error))?.then_some(dst_g);
            self.push_val(v, owns);
            return Ok(());
        }
        let dst_repr = self.repr(dst_g).map_err(|error| Self::ty_err(e, error))?;
        match dst_repr {
            Repr::None => {
                self.push_val(V::None, None);
                Ok(())
            }
            Repr::Agg(dst_l) => {
                let (first, len, tag) = self.variant_rows(dst_l, variant)?;
                if len != 1 {
                    return Err(malformed("a union variant without exactly one payload field"));
                }
                let first_idx = usize::try_from(first).map_err(|_| malformed("a union field index past `usize`"))?;
                let &(_, field_off, field_repr) = self
                    .layout_fields.0
                    .get(first_idx)
                    .ok_or(malformed("a union variant's field past `layout_fields`"))?;
                let field_off_i32 = i32::try_from(field_off).map_err(|_| malformed("a union field offset past `i32`"))?;
                let dst_at = self.temp(dst_repr);
                self.write_tag(tag, variant, dst_at);
                self.store(v, field_repr, (dst_at.0, dst_at.1 + field_off_i32))?;
                let owns = self.repr_needs_drop(dst_repr).then_some(dst_g);
                self.push_val(V::Place(dst_at.0, dst_at.1), owns);
                Ok(())
            }
            _ => Err(malformed("a multi-member union not held as an aggregate")),
        }
    }

    /// Widens the structural union value on top (`A | B -> A | B | C`).
    fn union_widen(&mut self, e: ExprId, n: usize, dst_t: PTy) -> Result<(), BuildError> {
        let src_t = self.ty_before(e, n)?;
        let src_g = self.ground_ty(src_t).map_err(|error| Self::ty_err(e, error))?;
        let dst_g = self.ground_ty(dst_t).map_err(|error| Self::ty_err(e, error))?;
        if src_g == dst_g {
            return Ok(());
        }
        let PNode::Union(src_l_list) = self.ground_node(src_g).map_err(|error| Self::ty_err(e, error))? else {
            return Err(malformed("a union widening from other than a structural union"));
        };
        let PNode::Union(dst_l_list) = self.ground_node(dst_g).map_err(|error| Self::ty_err(e, error))? else {
            return Err(malformed("a union widening to other than a structural union"));
        };
        let mut src_members = guard(CapVec::new(), self.cap_alloc);
        with alloc = self.cap_alloc {
            src_members.0.extend_from_slice(
                self.ground
                    .view()
                    .list(src_l_list)
                    .map_err(|_| malformed("a source union's members past the ground table"))?,
            );
        }
        let mut dst_members = guard(CapVec::new(), self.cap_alloc);
        with alloc = self.cap_alloc {
            dst_members.0.extend_from_slice(
                self.ground
                    .view()
                    .list(dst_l_list)
                    .map_err(|_| malformed("a target union's members past the ground table"))?,
            );
        }
        if let [only] = src_members.0.as_slice() {
            let j = dst_members.0
                .iter()
                .position(|dm| dm == only)
                .ok_or(malformed("a widened union missing a source member"))?;
            let j = u32::try_from(j).map_err(|_| malformed("a union variant index past `u32`"))?;
            return self.union_inject(e, dst_t, j);
        }
        let v = self.pop()?;
        let src_repr = self.repr(src_g).map_err(|error| Self::ty_err(e, error))?;
        let dst_repr = self.repr(dst_g).map_err(|error| Self::ty_err(e, error))?;
        if dst_repr == Repr::None {
            self.push_val(V::None, None);
            return Ok(());
        }
        let Repr::Agg(dst_l) = dst_repr else {
            return Err(malformed("a widened union not held as an aggregate"));
        };
        let dst_at = self.temp(dst_repr);
        if !self.live {
            self.push_val(V::Place(dst_at.0, dst_at.1), None);
            return Ok(());
        }
        let Repr::Agg(src_l) = src_repr else {
            return Err(malformed("a multi-member source union not held as an aggregate"));
        };
        let src_at = self.place(v, src_repr)?;
        self.remap_union(Some(e), src_l, src_at, &src_members.0, dst_l, dst_at, &dst_members.0)?;
        let owns = self.repr_needs_drop(dst_repr).then_some(dst_g);
        self.push_val(V::Place(dst_at.0, dst_at.1), owns);
        Ok(())
    }

    /// Copies the active member of source union `src_l` at `src_at` into target union `dst_l` at
    /// `dst_at`, switching on the source discriminant across every source member that appears in
    /// `dst_members` (shared by `AdjustKind::UnionWiden` and `UnionPat::Residual`).
    pub(super) fn remap_union(
        &mut self,
        at_expr: Option<ExprId>,
        src_l: u32,
        src_at: (Value, i32),
        src_members: &[PTy],
        dst_l: u32,
        dst_at: (Value, i32),
        dst_members: &[PTy],
    ) -> Result<(), BuildError> {
        let src_l_idx = usize::try_from(src_l).map_err(|_| malformed("a layout index past `usize`"))?;
        let Some(&Shape::Enum { id: src_id, len: src_len, .. }) = self.layouts.0.get(src_l_idx).map(|row| &row.shape) else {
            return Err(malformed("a multi-member union not laid out as an enum"));
        };
        let copy_one = |w: &mut Self, i: u32, j: u32| -> Result<(), BuildError> {
            let (sfirst, slen, _) = w.variant_rows(src_l, i)?;
            let (dfirst, dlen, dtag) = w.variant_rows(dst_l, j)?;
            if slen != 1 || dlen != 1 {
                return Err(malformed("a union variant without exactly one payload field"));
            }
            let sfirst_idx = usize::try_from(sfirst).map_err(|_| malformed("a union field index past `usize`"))?;
            let dfirst_idx = usize::try_from(dfirst).map_err(|_| malformed("a union field index past `usize`"))?;
            let &(_, soff, srepr) = w
                .layout_fields.0
                .get(sfirst_idx)
                .ok_or(malformed("a source union variant's field past `layout_fields`"))?;
            let &(_, doff, drepr) = w
                .layout_fields.0
                .get(dfirst_idx)
                .ok_or(malformed("a target union variant's field past `layout_fields`"))?;
            let soff_i32 = i32::try_from(soff).map_err(|_| malformed("a union field offset past `i32`"))?;
            let doff_i32 = i32::try_from(doff).map_err(|_| malformed("a union field offset past `i32`"))?;
            w.write_tag(dtag, j, dst_at);
            let pv = w.load(srepr, (src_at.0, src_at.1 + soff_i32));
            w.store(pv, drepr, (dst_at.0, dst_at.1 + doff_i32))
        };
        match self.ls.get(src_id).variants {
            Variants::Single { index } if index < src_len => {
                let idx = usize::try_from(index).map_err(|_| malformed("a union variant past `usize`"))?;
                let sm = *src_members.get(idx).ok_or(malformed("a union variant past its members"))?;
                let j = dst_members
                    .iter()
                    .position(|&dm| dm == sm)
                    .ok_or(malformed("a remapped union missing the single present source member"))?;
                let j = u32::try_from(j).map_err(|_| malformed("a union variant index past `u32`"))?;
                copy_one(self, index, j)?;
                Ok(())
            }
            Variants::Single { .. } => Ok(()),
            Variants::Multiple { .. } => {
                let d = self.read_discriminant(src_id, src_at)?;
                let join = self.create();
                let none = self.create();
                let mut cases = guard(CapVec::new(), self.cap_alloc);
                let mut arms = guard(CapVec::new(), self.cap_alloc);
                for (i_idx, &sm) in src_members.iter().enumerate() {
                    let Some(j_idx) = dst_members.iter().position(|&dm| dm == sm) else {
                        continue;
                    };
                    let i = u32::try_from(i_idx).map_err(|_| malformed("a union variant index past `u32`"))?;
                    let j = u32::try_from(j_idx).map_err(|_| malformed("a union variant index past `u32`"))?;
                    let case = self.discriminant_case(src_id, i)?;
                    let block = self.create();
                    with alloc = self.cap_alloc {
                        cases.0.push((case, block));
                        arms.0.push((block, i, j));
                    }
                }
                self.switch(d, none, &cases.0);
                for &(block, i, j) in arms.0.iter() {
                    self.begin(block);
                    copy_one(self, i, j)?;
                    self.jump(join, &[]);
                }
                self.begin(none);
                self.unreachable_of_enum(src_id, src_len, at_expr)?;
                self.begin(join);
                Ok(())
            }
        }
    }

    /// Adjustment `n` of `e`, an unsizing of the value on top (lib.rs, "Wide pointers";
    /// codegen.md, "Trait objects"): a pointer, or a struct holding one at any depth (`Box<T>`,
    /// `Pin<Box<T>>`, a user `Wrap<T>(u32, Box<T>)`), followed by structure with the other
    /// fields moved to their offsets in the target: walk/unsize_nested.rs.
    fn unsize(&mut self, e: ExprId, n: usize) -> Result<(), BuildError> {
        self.unsize_nested(e, n)
    }

    /// Adjustment `n` of `e`, an unsizing: the pointee before and after, past every struct
    /// around the pointer and every struct tail of the pointee (walk/unsize_nested.rs).
    fn unsize_ends(&mut self, e: ExprId, n: usize) -> Result<UnsizeEnds, BuildError> {
        let before = self.ty_before(e, n)?;
        let after = self.checked.adjusts.column::<2>()[self.adjust_rows(e).start + n];
        let gb = self.ground_ty(before).map_err(|error| Self::ty_err(e, error))?;
        let ga = self.ground_ty(after).map_err(|error| Self::ty_err(e, error))?;
        if gb == ga {
            return Ok(UnsizeEnds { from: gb, to: ga });
        }
        let unsize_nested::UnsizeWalk { from, to, .. } = self.unsize_walk(e, gb, ga, None)?;
        Ok(UnsizeEnds { from, to })
    }

    /// The principal trait of ground trait object `t` and its arguments after `Self` (its first
    /// predicate when that is an `ExTrait`: the one form puts it first), `None` for `dyn Send`.
    fn principal(&self, e: ExprId, t: PTy) -> Result<Option<(ItemKey, List)>, BuildError> {
        let view = self.ground.view();
        let PNode::Dynamic(l) = view.node(t).map_err(|_| malformed("a type past the ground table"))? else {
            return Err(malformed("a trait object's principal asked of another type"));
        };
        let preds = view.list(l).map_err(|_| malformed("a trait object's predicates past the ground table"))?;
        let Some(&first) = preds.first() else {
            return Err(unsupported(e, "a trait object with no predicates"));
        };
        Ok(match view.node(first).map_err(|_| malformed("a type past the ground table"))? {
            PNode::ExTrait(k, args) => Some((k, args)),
            _ => None,
        })
    }

    /// The offset and representation of field expression `e`'s field.
    fn field(&mut self, e: ExprId) -> Result<(u32, Repr), BuildError> {
        let base = match self.expr(e)? {
            Expr::Field { base, .. } | Expr::TupleField { base, .. } => base,
            _ => return Err(malformed("a field's task on another expression")),
        };
        let col = self.checked.fields.column::<0>();
        let row = col.binary_search(&e).map_err(|_| malformed("a field access without its record row"))?;
        let at = self.checked.fields.column::<2>()[row];
        let repr = self.adjusted_repr(base)?;
        let l = match repr {
            Repr::Agg(l) => l,
            // A field of a zero-sized aggregate is zero-sized.
            Repr::None => return Ok((0, Repr::None)),
            _ => return Err(unsupported(e, "a field of a value that is not a struct or a tuple")),
        };
        let Shape::Fields { first, len } = self.layouts.0[l as usize].shape else {
            return Err(malformed("a field of an array"));
        };
        if at >= len {
            return Err(malformed("a field index past its aggregate's fields"));
        }
        let (_, off, repr) = self.layout_fields.0[(first + at) as usize];
        Ok((off, repr))
    }

    /// The place `v` is; in unreachable code a value that diverged is any pointer.
    fn place_any(&mut self, v: V) -> Result<(Value, i32), BuildError> {
        match v {
            V::Place(p, off) => Ok((p, off)),
            V::None if !self.live => Ok((self.b.uninit(Ty::PTR), 0)),
            V::None => Err(malformed("an expression with no value where a place was expected")),
            V::Scalar(_) => Err(malformed("a scalar where a place was expected")),
            V::Unsized(..) => Err(malformed("an unsized place where a sized one was expected")),
        }
    }

    /// The element place of index expression `e`, from the index on top and the array's place
    /// under it: the index is compared with the length, and out of range the program's
    /// `panic_bounds_check` is called with both (it never returns).
    /// Pushes the tasks that leave the base of index expression `base[..]`: an array's place,
    /// or for a slice reached through a reference (`w[i]` with `w: &[T]`, autoderef's last
    /// step builtin) the wide pointer itself, whose address and length `index_place` reads
    /// (lib.rs, "Wide pointers": a place carries no length, the pointer does).
    fn push_index_base(&mut self, base: ExprId) -> Result<(), BuildError> {
        let t = self.adjusted_ty(base)?;
        if !matches!(self.node_at(base, t)?, PNode::Slice(_)) {
            with alloc = self.cap_alloc {
                self.work.0.push(Task::Place(base));
            }
            return Ok(());
        }
        let rows = self.adjust_rows(base);
        let kinds = &self.checked.adjusts.column::<1>()[rows];
        // A slice place written out with no adjustment: a struct's slice tail (`p.body[i]`,
        // `body: [u8]` last; walk/unsized_tail.rs), or an explicit dereference of a wide pointer
        // (`(*slice)[i]` with `slice: &mut [T]`, core's `SliceIndex<[T]> for usize`). An
        // unsized type is never a value, so the base is a place expression (the Reference,
        // "Index expressions": "For other types an index expression `a[b]` is equivalent to
        // `*std::ops::Index::index(&a, b)`" applies only past the builtin `[T]`), and its place
        // is held as its wide pointer (`V::Unsized`).
        if kinds.is_empty() && self.is_place_expr(base)? {
            with alloc = self.cap_alloc {
                self.work.0.push(Task::Place(base));
            }
            return Ok(());
        }
        let lead = kinds.iter().take_while(|k| matches!(k, AdjustKind::Deref { .. })).count();
        if lead == 0 || lead != kinds.len() {
            return Err(unsupported(base, "indexing a slice not reached by a dereference of a wide pointer"));
        }
        // `w[i]` with `W: Deref<Target = [T]>`: the last step calls `Deref::deref`, and the
        // slice's place is the unsized place behind the wide reference it returns (`place_of`:
        // the chain, then `DerefPlace`; `deref_call`).
        if matches!(kinds[lead - 1], AdjustKind::Deref { overloaded: Some(_) }) {
            with alloc = self.cap_alloc {
                self.work.0.push(Task::Place(base));
            }
            return Ok(());
        }
        if lead == 1 {
            self.raw(base)?;
        } else {
            with alloc = self.cap_alloc {
                self.work.0.push(Task::LoadAdjusted(base, (lead - 2) as u32));
                self.work.0.push(Task::DerefPlace);
            }
            self.push_deref_chain(base, lead - 1)?;
        }
        Ok(())
    }

    fn index_place(&mut self, e: ExprId) -> Result<(), BuildError> {
        let Expr::Index { base, .. } = self.expr(e)? else { return Err(malformed("an index task on another expression")) };
        let i = self.pop()?;
        let i = self.scalar(i, Ty::I64)?;
        let v = self.pop()?;
        let t = self.adjusted_ty(base)?;
        let elem = self.expr_repr(e)?;
        let (at, n) = match self.node_at(base, t)? {
            PNode::Array(_, len) => {
                let len = self.ground_len(len).map_err(|error| Self::ty_err(base, error))?;
                (self.place_any(v)?, self.b.iconst(Ty::I64, u128::from(len)))
            }
            // `v` is the wide pointer (`push_index_base`), or the slice's place, which is held
            // as its wide pointer (`V::Unsized`): its address at 0, length at 8.
            PNode::Slice(_) => {
                let w = match v {
                    V::Unsized(p, off) => (p, off),
                    v => self.place_any(v)?,
                };
                let p = self.b.load(Ty::PTR, Flags::NONE, w.0, w.1, MemAttrs::aligned(3));
                let len = self.b.load(Ty::I64, Flags::NONE, w.0, w.1 + 8, MemAttrs::aligned(3));
                ((p, 0), len)
            }
            _ => return Err(unsupported(e, "an overloaded index (`Index::index`)")),
        };
        let inside = self.b.icmp(IntCond::Ult, i, n);
        if self.checked.is_bounds_elided(e) {
            self.b.assume(inside);
        } else {
            let bounds = self.adts.lang_fn(BOUNDS_FN).ok_or(BuildError::NoLangFn { expr: Some(e), name: BOUNDS_FN })?;
            let ok = self.create();
            let fail = self.create();
            self.br(inside, (ok, &[]), (fail, &[]));
            self.begin(fail);
            let callee = Instance { item: bounds, args: List::EMPTY };
            let usize_ = Param::of(Ty::I64);
            // core's `panic_bounds_check` is `#[track_caller]`: the location is passed last.
            let (sig, values) = self.lang_call_sig(Some(e), callee, &[usize_, usize_], &[i, n])?;
            let place = self.ref_place(callee);
            let reference = self.b.reference(RefKind::Func, place);
            // In this block `i` and `n` are the values the branch compared. The panic may unwind:
            // called as every unwinding call is, so the live values are dropped on the way out
            // (walk/unwind.rs; the Reference, "Panic": unwinding runs destructors).
            self.call_unwinding(Callee::Direct(reference), sig, &values)?;
            self.unreachable_of(TrapKind::AfterPanic, Some(e));
            self.begin(ok);
        }
        let stride = self.runtime_size_align(elem).map(|(size, _)| size).or_else(|| {
            let (size, _) = self.size_align(elem);
            (size != 0).then(|| self.b.iconst(Ty::I64, u128::from(size)))
        });
        let v = if let Some(s) = stride {
            let off = self.b.binary(Op::Mul, Flags::NONE, i, s);
            let p = self.b.ptr_add(Flags::NONE, at.0, off);
            V::Place(p, at.1)
        } else {
            V::Place(at.0, at.1)
        };
        self.push_val(v, None);
        Ok(())
    }

    /// Pushes the tasks of ctor call `e` of variant `variant` with arguments `args`: the tag,
    /// then each field from its argument, in a temporary (lib.rs, "Enums").
    fn construct(&mut self, e: ExprId, variant: u32, args: &[ExprId]) -> Result<(), BuildError> {
        match self.expr_repr(e)? {
            // Zero-sized: the arguments run for their effects.
            Repr::None => {
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::PushNone);
                }
                for &a in args.iter().rev() {
                    with alloc = self.cap_alloc {
                        self.work.0.push(Task::Discard);
                        self.work.0.push(Task::Eval(a));
                    }
                }
            }
            repr @ Repr::Agg(l) => {
                let (first, len, tag) = self.variant_rows(l, variant)?;
                if args.len() != len as usize {
                    return Err(malformed("a ctor call whose arguments are not its variant's fields"));
                }
                if self.co.is_some()
                    || self.layouts.0[l as usize].shape.witness_enum()
                    || tag.is_some_and(|id| self.ls.is_tbi_top_byte(id))
                {
                    with alloc = self.cap_alloc {
                        self.work.0.push(Task::BuildAgg { expr: e, l, variant });
                    }
                    for &a in args.iter().rev() {
                        if let Repr::Agg(_) = self.adjusted_repr(a)? {
                            with alloc = self.cap_alloc {
                                self.work.0.push(Task::ArgCopy(a));
                            }
                        }
                        with alloc = self.cap_alloc {
                            self.work.0.push(Task::Eval(a));
                        }
                    }
                    return Ok(());
                }
                let at = match self.take_dest(e, repr) {
                    Some(dest) => dest,
                    None => self.temp(repr),
                };
                self.write_tag(tag, variant, at);
                // Partly built while its arguments run, owned part by part (walk/val_stack.rs).
                self.push_literal(at);
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::LitBuilt { l });
                }
                let at_slot = self.value_slot(at.0);
                let l_ix = usize::try_from(l).map_err(|_| malformed("a layout index past `usize`"))?;
                let can_sub_dest = self.live
                    && at_slot.is_some()
                    && self.layouts.0.get(l_ix).is_some_and(|row| !row.needs_drop && !row.placed);
                let first_ix = usize::try_from(first).map_err(|_| malformed("a variant's field index past `usize`"))?;
                for (i, &a) in args.iter().enumerate().rev() {
                    let row_ix = first_ix.checked_add(i).ok_or(malformed("a ctor field index overflow"))?;
                    let &(_, off, frepr) = self.layout_fields.0.get(row_ix).ok_or(malformed("a ctor field past `layout_fields`"))?;
                    if can_sub_dest
                        && let Some(slot) = at_slot
                    {
                        self.try_sub_dest(a, slot, at.1, off, frepr)?;
                    }
                    with alloc = self.cap_alloc {
                        self.work.0.push(Task::InitAt { off, repr: frepr });
                        self.work.0.push(Task::Eval(a));
                    }
                }
            }
            _ => return Err(malformed("a ctor call of a type held as a scalar")),
        }
        Ok(())
    }

    /// `Task::BuildAgg`: constructs an aggregate ctor call, struct/record literal, tuple, or
    /// array from its already-evaluated operands on top of `self.vals`.
    fn build_agg(&mut self, e: ExprId, l: u32, variant: u32) -> Result<(), BuildError> {
        let repr = Repr::Agg(l);
        match self.expr(e)? {
            Expr::Call { args, .. } => {
                let list = self.body.expr_lists.get(args.range()).ok_or(malformed("a call's arguments past `expr_lists`"))?;
                let n = list.len();
                let base = self.vals.0.len().checked_sub(n).ok_or(malformed("a ctor call's arguments missing from the value stack"))?;
                let slice = self.vals.0.get(base..).ok_or(malformed("a ctor call's arguments past `vals`"))?;
                let mut vs = with alloc = self.cap_alloc {
                    guard(CapVec::with_capacity(n), self.cap_alloc)
                };
                with alloc = self.cap_alloc {
                    vs.0.extend_from_slice(slice);
                }
                self.truncate_vals(base);
                if !self.live {
                    self.push_val(V::None, None);
                    return Ok(());
                }
                let (first, _, tag) = self.variant_rows(l, variant)?;
                let first_ix = usize::try_from(first).map_err(|_| malformed("a variant's field index past `usize`"))?;
                let at = self.take_dest(e, repr).unwrap_or_else(|| self.temp(repr));
                let witness_enum = self.layouts.0[l as usize].shape.witness_enum();
                if !witness_enum {
                    self.write_tag(tag, variant, at);
                }
                for (i, &v) in vs.0.iter().enumerate() {
                    let row_ix = first_ix.checked_add(i).ok_or(malformed("a ctor field index overflow"))?;
                    let &(_, _, frepr) = self.layout_fields.0.get(row_ix).ok_or(malformed("a ctor field past `layout_fields`"))?;
                    let field = self.variant_field_place(l, row_ix as u32, at)?;
                    self.store_variant_field(tag, variant, v, frepr, field)?;
                    self.end_temp_val(v);
                }
                if witness_enum {
                    self.write_variant_tag(l, tag, variant, at)?;
                }
                let owned = self.owned_arg(repr);
                self.push_val(V::Place(at.0, at.1), owned);
            }
            Expr::Struct { fields, .. } | Expr::Record { fields, .. } => {
                let inits = self.body.field_inits.get(fields.range()).ok_or(malformed("a struct literal's fields past `field_inits`"))?;
                let n = inits.len();
                let base = self.vals.0.len().checked_sub(n).ok_or(malformed("a struct literal's fields missing from the value stack"))?;
                let slice = self.vals.0.get(base..).ok_or(malformed("a struct literal's fields past `vals`"))?;
                let mut vs = with alloc = self.cap_alloc {
                    guard(CapVec::with_capacity(n), self.cap_alloc)
                };
                with alloc = self.cap_alloc {
                    vs.0.extend_from_slice(slice);
                }
                self.truncate_vals(base);
                if !self.live {
                    self.push_val(V::None, None);
                    return Ok(());
                }
                let (first, len, tag) = self.variant_rows(l, variant)?;
                let at = self.take_dest(e, repr).unwrap_or_else(|| self.temp(repr));
                let witness_enum = self.layouts.0[l as usize].shape.witness_enum();
                if !witness_enum {
                    self.write_tag(tag, variant, at);
                }
                for (init, &v) in inits.iter().zip(vs.0.iter()) {
                    let row = (first..first.saturating_add(len))
                        .find(|&i| usize::try_from(i).ok().and_then(|ix| self.layout_fields.0.get(ix)).is_some_and(|f| f.0 == init.name))
                        .ok_or(malformed("a struct literal naming a field its struct lacks"))?;
                    let row_ix = usize::try_from(row).map_err(|_| malformed("a field row past `usize`"))?;
                    let &(_, _, frepr) = self.layout_fields.0.get(row_ix).ok_or(malformed("a struct field past `layout_fields`"))?;
                    let field = self.variant_field_place(l, row, at)?;
                    self.store_variant_field(tag, variant, v, frepr, field)?;
                    self.end_temp_val(v);
                }
                if witness_enum {
                    self.write_variant_tag(l, tag, variant, at)?;
                }
                let owned = self.owned_arg(repr);
                self.push_val(V::Place(at.0, at.1), owned);
            }
            Expr::Tuple { elems } | Expr::Array { elems } => {
                let list = self.body.expr_lists.get(elems.range()).ok_or(malformed("a literal's elements past `expr_lists`"))?;
                let n = list.len();
                let base = self.vals.0.len().checked_sub(n).ok_or(malformed("a literal's elements missing from the value stack"))?;
                let slice = self.vals.0.get(base..).ok_or(malformed("a literal's elements past `vals`"))?;
                let mut vs = with alloc = self.cap_alloc {
                    guard(CapVec::with_capacity(n), self.cap_alloc)
                };
                with alloc = self.cap_alloc {
                    vs.0.extend_from_slice(slice);
                }
                self.truncate_vals(base);
                if !self.live {
                    self.push_val(V::None, None);
                    return Ok(());
                }
                let l_ix = usize::try_from(l).map_err(|_| malformed("a layout index past `usize`"))?;
                let shape = self.layouts.0.get(l_ix).ok_or(malformed("a layout past `layouts`"))?.shape;
                let at = self.temp(repr);
                for (i, &v) in vs.0.iter().enumerate() {
                    let i_u32 = u32::try_from(i).map_err(|_| malformed("a literal element index past `u32`"))?;
                    let (off, frepr) = match shape {
                        Shape::Fields { first, len } if i_u32 < len => {
                            let row_ix = usize::try_from(first.saturating_add(i_u32)).map_err(|_| malformed("a tuple field index past `usize`"))?;
                            let &(_, off, frepr) = self.layout_fields.0.get(row_ix).ok_or(malformed("a tuple field past `layout_fields`"))?;
                            (off, frepr)
                        }
                        Shape::Array { elem, len, stride } if i_u32 < len => {
                            let off = i_u32.checked_mul(stride).ok_or(malformed("an array element offset overflow"))?;
                            (off, elem)
                        }
                        _ => return Err(malformed("a literal with more elements than its type")),
                    };
                    let off_i32 = i32::try_from(off).map_err(|_| malformed("a field offset past `i32`"))?;
                    self.store(v, frepr, (at.0, at.1 + off_i32))?;
                    self.end_temp_val(v);
                }
                let owned = self.owned_arg(repr);
                self.push_val(V::Place(at.0, at.1), owned);
            }
            _ => return Err(malformed("`BuildAgg` on another expression")),
        }
        Ok(())
    }

    /// `const_eval_select::<ARG, F, G, RET>(arg, const_fn, rt_fn)` at run time: a call of
    /// `G`'s fn item with the fields of the tuple `arg`, in order (`gl` the call's generic
    /// arguments, its `n` arguments on top of the value stack).
    fn const_eval_select(&mut self, e: ExprId, gl: List, n: usize) -> Result<(), BuildError> {
        let gs = self.ground.view().list(gl).map_err(|_| malformed("a list past the ground table"))?;
        let (&[g_arg, _, g_rt, g_ret], 3) = (gs, n) else {
            return Err(malformed("a `const_eval_select` call not of four generic arguments and three arguments"));
        };
        let PNode::FnDef(item, args) = self.ground_node(g_rt).map_err(|error| Self::ty_err(e, error))? else {
            return Err(unsupported(e, "`const_eval_select` of a run-time fn that is not a fn item"));
        };
        let PNode::Tuple(fl) = self.ground_node(g_arg).map_err(|error| Self::ty_err(e, error))? else {
            return Err(malformed("`const_eval_select`'s argument is not a tuple"));
        };
        let base = self.vals.0.len().checked_sub(n).ok_or(malformed("an intrinsic's arguments missing from the value stack (a build bug)"))?;
        let tuple = self.vals.0[base];
        self.truncate_vals(base);
        let trepr = self.repr(g_arg).map_err(|error| Self::ty_err(e, error))?;
        let at = match trepr {
            Repr::Agg(_) => Some(self.place(tuple, trepr)?),
            _ => None,
        };
        let fields = self.ground.view().list(fl).map_err(|_| malformed("a list past the ground table"))?.len();
        let abi = self.adts.abi(item).ok_or(BuildError::NoAbi { item })?;
        let mut reprs = with alloc = self.cap_alloc {
            guard(CapVec::with_capacity(fields), self.cap_alloc)
        };
        let mut passes = with alloc = self.cap_alloc {
            guard(CapVec::with_capacity(fields), self.cap_alloc)
        };
        for i in 0..fields {
            let ft = self.ground.view().list(fl).map_err(|_| malformed("a list past the ground table"))?[i];
            let repr = self.repr(ft).map_err(|error| Self::ty_err(e, error))?;
            let v = match (trepr, at) {
                (Repr::Agg(l), Some(at)) => {
                    let Shape::Fields { first, .. } = self.layouts.0[l as usize].shape else {
                        return Err(malformed("a tuple not laid out as fields"));
                    };
                    let (_, off, frepr) = self.layout_fields.0[first as usize + i];
                    self.load(frepr, (at.0, at.1 + off as i32))
                }
                // A zero-sized tuple: no field holds a value. A tuple is never a scalar (`repr`).
                (Repr::None, _) => V::None,
                _ => return Err(malformed("`const_eval_select`'s argument tuple held as a scalar")),
            };
            self.push_val(v, None);
            with alloc = self.cap_alloc {
                with alloc = self.cap_alloc {
                    passes.0.push(self.pass(ft, repr, abi, Some(item))?);
                }
                reprs.0.push(repr);
            }
        }
        let rrepr = self.repr(g_ret).map_err(|error| Self::ty_err(e, error))?;
        let rpass = self.pass(g_ret, rrepr, abi, Some(item))?;
        self.call_instance(Some(e), Instance { item, args }, &reprs.0, &passes.0, None, rrepr, rpass)
    }

    /// Intrinsic call `e`, its arguments on top (lib.rs, "Intrinsics").
    fn intrinsic(&mut self, e: ExprId, which: Intrinsic) -> Result<(), BuildError> {
        let Expr::Call { callee, args } = self.expr(e)? else { return Err(malformed("an intrinsic's task on another expression")) };
        let list = self.body.expr_lists.get(args.range()).ok_or(malformed("a call's arguments past `expr_lists`"))?;
        let which = match which {
            Intrinsic::Table(which) => which,
            // A target intrinsic (THREADS.md D1, INTRINSICS.md P7b): a barrier or hint, or a
            // generic float function (walk/target_intr.rs).
            Intrinsic::Target(t) => return self.target_intrinsic(e, list, t),
        };
        // The generic arguments, grounded: a type stays a type; a const argument is a
        // `ConstValue` (portable.rs) and reaches `build` as its value (intrinsics.rs, "The
        // seam"): a `bool`, integer or `char` as its bits; a fieldless enum's value (under
        // `adt_const_params`, core's `AtomicOrdering`: "These values must match the compiler's
        // `AtomicOrdering`") is its VARIANT INDEX in the ground table and becomes the variant's
        // discriminant through the one discriminant table (`ls`, rule 30).
        let t = self.expr_ty(callee)?;
        let PNode::FnDef(_, gl) = self.node_at(callee, t)? else { return Err(malformed("an intrinsic call whose callee is not a fn item")) };
        if which == Which::ConstEvalSelect {
            return self.const_eval_select(e, gl, list.len());
        }
        if which == Which::CatchUnwind {
            return self.catch_unwind(e, list.len());
        }
        // Decided here by `T`'s layout: nothing, or the `panic_nounwind` call (walk/validity.rs).
        if let Some(check) = intrinsics::validity::Check::of(which) {
            return self.validity_check(e, which, check, gl, list.len());
        }
        let mut generics = guard(CapVec::new(), self.cap_alloc);
        let n_generics = self.ground.view().list(gl).map_err(|_| malformed("a list past the ground table"))?.len();
        for i in 0..n_generics {
            let g = *self.ground.view().list(gl).map_err(|_| malformed("a list past the ground table"))?.get(i).ok_or(malformed("a list past the ground table"))?;
            let arg = match self.ground_node(g).map_err(|error| Self::ty_err(callee, error))? {
                PNode::ConstValue { ty, bits } => match self.ground_node(ty).map_err(|error| Self::ty_err(callee, error))? {
                    PNode::Bool | PNode::Int(_) | PNode::Uint(_) | PNode::Char => GenericArg::Const(bits),
                    PNode::Adt(..) => {
                        let id = self.ls_of(ty).map_err(|error| Self::ty_err(callee, error))?;
                        let variant = u32::try_from(bits).map_err(|_| malformed("an enum const argument whose variant index passes 32 bits"))?;
                        let d = self.ls.discriminant(id, variant).ok_or(BuildError::Intrinsic {
                            expr: e,
                            which,
                            why: "a const generic argument of an ADT type that is not a fieldless enum's variant",
                            unsupported: true,
                        })?;
                        // Two's complement in 128 bits: `build` reads an ordering as 0..=4 and
                        // refuses any other value by name.
                        GenericArg::Const(d as u128)
                    }
                    _ => {
                        return Err(BuildError::Intrinsic {
                            expr: e,
                            which,
                            why: "a const generic argument of a type that is not `bool`, an integer, `char` or a fieldless enum",
                            unsupported: true,
                        });
                    }
                },
                PNode::ConstParam(_) => return Err(malformed("a const generic parameter left in an intrinsic call's grounded arguments")),
                _ => GenericArg::Ty(g),
            };
            with alloc = self.cap_alloc {
                generics.0.push(arg);
            }
        }
        // The arguments as `build` takes them: a value `ls` lays out as one scalar is that
        // scalar (a newtype's too), any other aggregate its address.
        let n = list.len();
        let base = self.vals.0.len().checked_sub(n).ok_or(malformed("an intrinsic's arguments missing from the value stack (a build bug)"))?;
        let mut cargs = with alloc = self.cap_alloc {
            guard(CapVec::with_capacity(n), self.cap_alloc)
        };
        let mut arg_temps = guard(CapVec::new(), self.cap_alloc);
        let mut va_list = intrinsics::VaListKind::Ptr;
        for (i, &a) in list.iter().enumerate() {
            let v = self.vals.0[base + i];
            if let V::Place(p, off) = v
                && let Some(slot) = self.whole_slot((p, off))
            {
                with alloc = self.cap_alloc {
                    arg_temps.0.push(slot);
                }
            }
            let at = self.adjusted_ty(a)?;
            let g = self.ground_ty(at).map_err(|error| Self::ty_err(a, error))?;
            if which == Which::VaArg && i == 0 {
                let PNode::Ref(_, va_ty) = self.ground_node(g).map_err(|error| Self::ty_err(a, error))? else {
                    return Err(BuildError::Intrinsic { expr: e, which, why: "`va_arg` whose argument is not `&mut VaList`", unsupported: false });
                };
                let va_id = self.ls_of(va_ty).map_err(|error| Self::ty_err(a, error))?;
                let va_l = *self.ls.get(va_id);
                let Some(kind) = intrinsics::va_list_kind(va_l) else {
                    return Err(BuildError::Intrinsic { expr: e, which, why: "an unsupported `VaList` layout", unsupported: true });
                };
                va_list = kind;
            }
            let repr = self.repr_at(a, at)?;
            // `simd_shuffle`'s indices ("`U` must be a **const** vector of `u32`s", stdarch's
            // `const { SimdShuffleIdx(..) }`): the address of the constant's own data row, which
            // intrinsics/simd_vec.rs reads them from, never the copy the operand was built as.
            if which == Which::Simd(intrinsics::simd::SimdOp::Shuffle) && i == 2 {
                if let Some(row) = self.const_operand_row(a)? {
                    with alloc = self.cap_alloc {
                        cargs.0.push(Arg::Place(row));
                    }
                    continue;
                }
            }
            with alloc = self.cap_alloc {
                cargs.0.push(match repr {
                    Repr::None => Arg::None,
                    Repr::Agg(_) => {
                        let place = self.place(v, repr)?;
                        if let Repr::Agg(l) = repr && self.layouts.0[l as usize].shape.dynamic() {
                            Arg::Place(self.address(place))
                        } else {
                            let id = self.ls_of(g).map_err(|error| Self::ty_err(a, error))?;
                            let l = *self.ls.get(id);
                            match l.scalar {
                                Some(s) => Arg::Scalar(self.b.load(prim_ty(s.prim), Flags::NONE, place.0, place.1, MemAttrs::aligned(l.align))),
                                None => Arg::Place(self.address(place)),
                            }
                        }
                    }
                    scalar => Arg::Scalar(self.scalar(v, scalar.scalar().ok_or(malformed("a scalar of no type"))?)?),
                });
            }
        }
        self.truncate_vals(base);
        let rt = self.expr_ty(e)?;
        let ret = self.ground_ty(rt).map_err(|error| Self::ty_err(e, error))?;
        let rrepr = self.repr_at(e, rt)?;
        // Only `needs_drop` asks: answered before the call, by the walk's drop rules.
        let answer = match (which, generics.0.first()) {
            (Which::NeedsDrop, Some(&GenericArg::Ty(t0))) => {
                // Prevent-by-construction: `core::mem::needs_drop::<T>()` is a compile-time
                // boolean constant that depends on concrete `T` and MUST NEVER silently fold to
                // `true` on an erased `WitnessByVal` foreign placeholder.
                if matches!(
                    self.ground_node(t0).map_err(|error| Self::ty_err(e, error))?,
                    PNode::Foreign(key) if crate::vtable::witness_byval_param_index(key).is_some()
                ) {
                    return Err(BuildError::Malformed {
                        what: "`core::mem::needs_drop::<T>()` requires concrete `T`, not `WitnessByVal`",
                    });
                }
                self.needs_drop(t0).map_err(|error| Self::ty_err(e, error))?
            }
            _ => false,
        };
        let needs_drop = move |_: PTy| answer;
        // `caller_location`: the location this fn was passed, or one of this call's place
        // (walk/track_caller.rs); its result is `&'static Location<'static>`.
        let site = match which {
            Which::CallerLocation => match self.ground_node(ret).map_err(|error| Self::ty_err(e, error))? {
                PNode::Ref(_, loc_ty) => Some((self.caller_location_site(e)?, loc_ty)),
                _ => return Err(BuildError::Intrinsic { expr: e, which, why: "`caller_location` whose result is not a reference", unsupported: false }),
            },
            _ => None,
        };
        let call = Call { which, generics: &generics.0, args: &cargs.0, ret, site };
        let runtime = if let Some((ty, slice)) = intrinsics::runtime_layout_type(&call, self.ground.view()) {
            self.witness_memory_layout(e, ty)?.map(|(_, size, align)| intrinsics::RuntimeLayout { size, align, slice })
        } else {
            None
        };
        let owned = if which == Which::ReadViaCopy && runtime.is_some() { self.owned_arg(rrepr) } else { None };
        let adts = self.adts;
        let built = {
            let mut lcx = LayoutCx { ground: &mut *self.ground, facts: adts.facts(), scratch: self.scratch };
            let mut icx = IntrinsicCx { layouts: &mut self.ls, cx: &mut lcx, needs_drop: &needs_drop, ub_checks: adts.ub_checks(), overflow_checks: adts.overflow_checks(), va_list };
            intrinsics::build_with_runtime_layout(&mut self.b, &call, &mut icx, runtime)
        };
        let out = built.map_err(|error| match error {
            IntrinsicError::Shape { which, why } => BuildError::Intrinsic { expr: e, which, why, unsupported: false },
            IntrinsicError::Unsupported { which, why } => BuildError::Intrinsic { expr: e, which, why, unsupported: true },
            IntrinsicError::Layout(error) => Self::ty_err(e, layout_err(error)),
        })?;
        if which == Which::Unreachable {
            self.mark_last_unreachable(TrapKind::Intrinsic, Some(e))?;
        }
        let v = match out {
            // No value (intrinsics.rs `Out::None`: `()`, or a zero-sized result). A zero-sized
            // result that `repr` holds in memory (`Layout::placed`: a part needs drop, as core's
            // `transmute_unchecked::<[T; 0], [MaybeUninit<T>; 0]>` in `<[T; N] as
            // IntoIterator>::into_iter` at a `T` that needs drop, clap's `Id`, t1545) is still a
            // value the body binds and moves: a fresh zero-sized temporary, of which the
            // intrinsic writes no byte (it has none). A result with bytes, or a scalar, with no
            // value in live code is refused here, by name, not at the later read (rule 3).
            Out::None => match rrepr {
                Repr::None => V::None,
                _ if !self.live => V::None,
                Repr::Agg(l) if self.layouts.0[l as usize].size == 0 => {
                    let at = self.temp(rrepr);
                    V::Place(at.0, at.1)
                }
                Repr::Agg(_) => return Err(malformed("an intrinsic with no value whose result type has bytes")),
                _ => return Err(malformed("an intrinsic with no value whose result type is a scalar")),
            },
            Out::Diverges => {
                self.dead_block();
                V::None
            }
            Out::Scalar(x) => match rrepr {
                Repr::None => V::None,
                // A newtype of a scalar: the scalar at its offset 0.
                Repr::Agg(_) => {
                    let at = self.temp(rrepr);
                    let attrs = self.mem(rrepr);
                    self.b.store(Flags::NONE, x, at.0, at.1, attrs);
                    V::Place(at.0, at.1)
                }
                _ => V::Scalar(x),
            },
            // A `(T, bool)`: written at the tuple's offsets.
            Out::Pair(x, flag) => {
                let Repr::Agg(l) = rrepr else { return Err(malformed("an intrinsic's pair result of a type not held as a tuple")) };
                let Shape::Fields { first, len: 2 } = self.layouts.0[l as usize].shape else {
                    return Err(malformed("an intrinsic's pair result of a type not of two fields"));
                };
                let at = self.temp(rrepr);
                for (i, part) in [x, flag].into_iter().enumerate() {
                    let (_, off, repr) = self.layout_fields.0[first as usize + i];
                    self.store(V::Scalar(part), repr, (at.0, at.1 + off as i32))?;
                }
                V::Place(at.0, at.1)
            }
            // The value at an address (a transmuted argument's own memory): copied into a
            // temporary of its own, which a binding may take as its home.
            Out::At(addr) => match rrepr {
                Repr::None => V::None,
                Repr::Agg(_) => {
                    let to = self.temp(rrepr);
                    self.copy(rrepr, (addr, 0), to)?;
                    V::Place(to.0, to.1)
                }
                scalar => self.load(scalar, (addr, 0)),
            },
        };
        let kept_out = match v {
            V::Place(p, _) | V::Unsized(p, _) | V::Scalar(p) => self.value_slot(p),
            V::None => None,
        };
        for slot in arg_temps.0.iter().copied() {
            if Some(slot) != kept_out {
                self.end_temp_slot(slot);
            }
        }
        self.push_val(v, owned);
        Ok(())
    }

    /// The value of const `item`, named by path `e`, at the arguments the check recorded for the
    /// path (`Checked::const_args_of`: `[Self, trait args..]` of `<T as Tr>::C`, the impl's of an
    /// inherent impl's constant, none for a free `const`) grounded at this instance's: the
    /// Reference, "Associated Items", "Associated Constants": `<T as Tr>::C` at `T = u8` is
    /// `u8`'s impl's value, so `size_of::<u8>` and `size_of::<u64>` read different records.
    pub(super) fn const_value(&mut self, e: ExprId, item: ItemKey) -> Result<V, BuildError> {
        let args = self.const_path_args(e)?;
        let adts = self.adts;
        let record = adts.const_record(item, &args[..]).ok_or(BuildError::NoConstValue { expr: e, item })?;
        self.const_record_value(e, record)
    }

    /// The value of const generic parameter `index` of the body's item, named by path `e` (the
    /// Reference, "Const generics": "const parameters may be used ... as a standalone
    /// expression"; core's `as_chunks::<N>` reads `N != 0`). It is the instance's argument at
    /// that index, a `ConstValue` of the ground table: a `bool`, integer or `char` is its bits
    /// as a scalar constant. A fieldless enum's value (`adt_const_params`) is refused by name.
    fn const_param_value(&mut self, e: ExprId, index: u32) -> Result<V, BuildError> {
        let g = *self.args.get(index as usize).ok_or(malformed("a const parameter past the instance's arguments"))?;
        let PNode::ConstValue { bits, .. } = self.ground_node(g).map_err(|error| Self::ty_err(e, error))? else {
            return Err(malformed("a const parameter's argument that is not a value in the ground table"));
        };
        match self.expr_repr(e)? {
            Repr::None => Ok(V::None),
            Repr::Agg(_) => Err(unsupported(e, "a const generic parameter of an enum type (`adt_const_params`) as a value")),
            scalar => {
                let ty = scalar.scalar().ok_or(malformed("a scalar of no type"))?;
                // The bits past the type's width are 0 (`const_scalar`): a negative value
                // written sign-extended is cut to the type.
                let width = ty.bits(PTR_BITS);
                let value = if width >= 128 { bits } else { bits & ((1u128 << width) - 1) };
                Ok(V::Scalar(self.const_scalar(ty, value)?))
            }
        }
    }

    /// The generic arguments the check recorded for constant path `e`, grounded at this
    /// instance's arguments (as [`Self::method_callee`] grounds a callee's); empty for a path
    /// with no row (a constant with no generics).
    fn const_path_args(&mut self, e: ExprId) -> Result<Vec<PTy, A>, BuildError> {
        let Some(list) = self.checked.const_args_of(e) else {
            return Ok(Vec::new_in(self.alloc));
        };
        let tys = self.types.list(list).map_err(|_| malformed("a constant path's arguments past the record's types"))?;
        let mut grounded = Vec::with_capacity_in(tys.len(), self.alloc);
        for &t in tys {
            grounded.push(self.ground_ty(t).map_err(|error| Self::ty_err(e, error))?);
        }
        Ok(grounded)
    }

    /// The address of the data row of the constant operand `e` (parentheses peeled): a
    /// `const { .. }` block's record or a constant path's, as `Expr::ConstBlock` and
    /// [`Self::const_value`] read them. `None` for any other expression.
    fn const_operand_row(&mut self, e: ExprId) -> Result<Option<Value>, BuildError> {
        let mut x = e;
        while let Expr::Paren(inner) = self.expr(x)? {
            x = inner;
        }
        let adts = self.adts;
        let record = match self.expr(x)? {
            Expr::ConstBlock { .. } => {
                let owner = self.body.owner;
                adts.const_block_record(owner, x, self.args).ok_or(BuildError::NoConstBlockValue { expr: x, owner })?
            }
            Expr::Path(_) => match self.expr_def(x) {
                Some(Def::Const(item)) => {
                    let args = self.const_path_args(x)?;
                    adts.const_record(item, &args[..]).ok_or(BuildError::NoConstValue { expr: x, item })?
                }
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        Ok(Some(self.data_rows(x, record)?))
    }

    /// The value of expression `e` from evaluated record `record` (lib.rs, "Consts"): a constant
    /// path's or a `const { .. }` block's (one home for both): a scalar is a constant of the
    /// root's bytes, little-endian at the type's width; anything else is the place of the root's
    /// data row, its relocations to the record's other allocations (each a data row of its own),
    /// to statics and to fns.
    pub(super) fn const_record_value(&mut self, e: ExprId, record: &dyn DataRead) -> Result<V, BuildError> {
        let repr = self.expr_repr(e)?;
        self.const_record_value_as(e, repr, record)
    }

    /// [`Self::const_record_value`] of a value held as `repr` (a field default's, the field's
    /// representation), read for expression `e`.
    fn const_record_value_as(&mut self, e: ExprId, repr: Repr, record: &dyn DataRead) -> Result<V, BuildError> {
        let bad = |why| BuildError::Malformed { what: why };
        record.check().map_err(|_| bad("a const's record that breaks the data form"))?;
        let root = record.alloc(0).ok_or(bad("a const's record with no allocation"))?;
        match repr {
            Repr::None => return Ok(V::None),
            Repr::Agg(_) => {}
            scalar => {
                let ty = scalar.scalar().ok_or(malformed("a scalar of no type"))?;
                if !root.relocs.is_empty() {
                    // A pointer to data: the root's own row holds it, read as any place.
                    let at = self.data_rows(e, record)?;
                    return Ok(self.load(scalar, (at, 0)));
                }
                let width = (ty.bits(PTR_BITS) / 8) as usize;
                let bytes = root.bytes.get(..width).ok_or(bad("a const's bytes shorter than its type"))?;
                let mut value = 0u128;
                for (i, &byte) in bytes.iter().enumerate() {
                    value |= u128::from(byte) << (8 * i);
                }
                return Ok(V::Scalar(self.const_scalar(ty, value)?));
            }
        }
        let at = self.data_rows(e, record)?;
        // A copy, as any use of a const is a fresh value: its row is never written.
        let to = self.temp(repr);
        self.copy(repr, (at, 0), to)?;
        Ok(V::Place(to.0, to.1))
    }

    /// `Task::InitDefaults(e)`: the place of base-less struct expression `e` (RFC 3681) on
    /// top, its written fields stored. Each field it does not write (`Checked::default_fields`)
    /// is stored from its default: a constant over the ADT's generics, whose value at the
    /// expression's type's ground arguments was pulled before the walk (front2 const_at.rs
    /// `needs_of`) and is read as a constant path's is ([`Adts::const_value`]).
    fn init_defaults(&mut self, e: ExprId) -> Result<(), BuildError> {
        let Some(&V::Place(p, at)) = self.vals.0.last() else {
            return Err(malformed("a struct expression's defaults without its place"));
        };
        let Repr::Agg(l) = self.expr_repr(e)? else {
            return Err(malformed("a struct expression's defaults of a value held as other than an aggregate"));
        };
        let t = self.expr_ty(e)?;
        let g = self.ground_ty(t).map_err(|error| Self::ty_err(e, error))?;
        let mut args = guard(CapVec::new(), self.cap_alloc);
        let variant = match self.ground_node(g).map_err(|error| Self::ty_err(e, error))? {
            PNode::Adt(_, list) => {
                with alloc = self.cap_alloc {
                    args.0.extend_from_slice(self.ground.view().list(list).map_err(|_| malformed("an ADT's arguments past the ground table"))?);
                }
                Self::def_variant(self.expr_def(e)).ok_or(malformed("a struct literal the check did not resolve to a struct or variant"))?
            }
            PNode::Record(..) => 0,
            _ => return Err(malformed("a struct expression with defaults of a type that is not an ADT or record")),
        };
        let (first, len, tag) = self.variant_rows(l, variant)?;
        let checked: &'x Checked<'c> = self.checked;
        let adts = self.adts;
        let (idx, keys) = checked.default_fields_of(e);
        for (&i, &key) in idx.iter().zip(keys.iter()) {
            if i >= len {
                return Err(malformed("a field default past its variant's fields"));
            }
            let (_, off, frepr) = self.layout_fields.0[(first + i) as usize];
            let record = adts.const_record(key, &args.0[..]).ok_or(BuildError::NoConstValue { expr: e, item: key })?;
            let v = self.const_record_value_as(e, frepr, record)?;
            self.store_variant_field(tag, variant, v, frepr, (p, at + off as i32))?;
        }
        Ok(())
    }

    /// The address of the static path `e` names (lib.rs, "Statics"): `data_addr` of its
    /// `Static` reference, or `tls_addr` of its `Tls` one for a `#[thread_local]`.
    fn static_addr(&mut self, e: ExprId) -> Result<Value, BuildError> {
        let Some(Def::Static(item, _)) = self.expr_def(e) else { return Err(malformed("a static's address of a path to other than a static")) };
        let s = self.adts.static_item(item).ok_or(BuildError::NoStatic { expr: e, item })?;
        let place = self.static_place(item, s.thread_local)?;
        Ok(match s.thread_local {
            true => {
                let r = self.b.reference(RefKind::Tls, place);
                self.b.tls_addr(r)
            }
            false => {
                let r = self.b.reference(RefKind::Static, place);
                self.b.data_addr(r)
            }
        })
    }

    /// Static `item`'s reference place: its index in `thread_locals` or `statics`.
    fn static_place(&mut self, item: ItemKey, thread_local: bool) -> Result<u32, BuildError> {
        let list = match thread_local {
            true => &mut self.thread_locals,
            false => &mut self.statics,
        };
        let place = match list.iter().position(|&k| k == item) {
            Some(at) => at,
            None => {
                list.push(item);
                list.len() - 1
            }
        };
        u32::try_from(place).map_err(|_| malformed("more than 2^32 statics"))
    }

    /// The address of `instance`'s code: `func_addr` of its `Func` reference.
    fn fn_addr(&mut self, instance: Instance) -> Value {
        let place = self.ref_place(instance);
        let r = self.b.reference(RefKind::Func, place);
        self.b.func_addr(r)
    }

    /// The place of `table` in `self.vtables`, one place per table.
    pub(super) fn vtable_place(&mut self, table: crate::vtable::VtableRef) -> Result<u32, BuildError> {
        let place = match self.vtables.iter().position(|&t| t == table) {
            Some(at) => at,
            None => {
                self.vtables.push(table);
                self.vtables.len() - 1
            }
        };
        u32::try_from(place).map_err(|_| malformed("more than 2^32 vtables"))
    }

    /// The address of `table`: `data_addr` of its `Vtable` reference, one place per table. The
    /// unsizing to `dyn` (codegen.md, "Trait objects") pairs it with the data pointer.
    fn vtable_addr(&mut self, table: crate::vtable::VtableRef) -> Result<Value, BuildError> {
        let place = self.vtable_place(table)?;
        let r = self.b.reference(RefKind::Vtable, place);
        Ok(self.b.data_addr(r))
    }

    fn ref_place(&mut self, instance: Instance) -> u32 {
        match self.refs.iter().position(|&k| k == instance) {
            Some(at) => at as u32,
            None => {
                self.refs.push(instance);
                (self.refs.len() - 1) as u32
            }
        }
    }

    /// If `v` is a scalar constant whose exact `stride`-byte representation consists of a single
    /// repeated byte, returns that byte so `[v; N]` lowers to one `Op::Memset`.
    fn repeat_byte_fill(&self, v: V, elem: Repr, stride: u32) -> Option<u8> {
        let elem_ty = elem.scalar()?;
        let width = elem_ty.bits(self.b.ptr_bits());
        if stride == 0 || width != stride.checked_mul(8)? {
            return None;
        }
        let bytes_len = usize::try_from(stride).ok()?;
        let V::Scalar(val) = v else {
            return None;
        };
        let view = self.b.func().view();
        let ix = val.index();
        if ix >= view.len() || view.ty(val) != elem_ty {
            return None;
        }
        let uniform_byte = |bytes: &[u8]| -> Option<u8> {
            let (&first, rest) = bytes.split_first()?;
            rest.iter().all(|&b| b == first).then_some(first)
        };
        match view.op(ix) {
            Op::Null => Some(0),
            Op::Iconst => {
                let word = *view.data.get(ix)?;
                let bytes = if width <= 32 {
                    u128::from(word).to_le_bytes()
                } else {
                    i128::from(i32::from_le_bytes(word.to_le_bytes())).to_le_bytes()
                };
                uniform_byte(bytes.get(..bytes_len)?)
            }
            Op::Fconst => {
                let word = *view.data.get(ix)?;
                let bytes = word.to_le_bytes();
                uniform_byte(bytes.get(..bytes_len)?)
            }
            Op::IconstWide | Op::FconstWide => {
                let words_len = usize::try_from(elem_ty.const_words()).ok()?;
                if words_len == 0 || words_len.checked_mul(4) != Some(bytes_len) {
                    return None;
                }
                let start = usize::try_from(*view.data.get(ix)?).ok()?;
                let end = start.checked_add(words_len)?;
                let words = view.extra.get(start..end)?;
                let first = words.first()?.to_le_bytes()[0];
                let uniform = u32::from_le_bytes([first; 4]);
                words.iter().all(|&w| w == uniform).then_some(first)
            }
            _ => None,
        }
    }

    /// `[x; N]`: the value on top stored `N` times into the array's temporary under it,
    /// unrolled up to `UNROLL_LEAVES` leaves, as a single `Op::Memset` for uniform-byte scalar
    /// constants beyond that, and in a loop otherwise.
    fn repeat(&mut self, e: ExprId) -> Result<(), BuildError> {
        let v = self.pop()?;
        let repr = self.expr_repr(e)?;
        let Repr::Agg(l) = repr else {
            // A zero-sized array: the element was evaluated, and has nowhere to go.
            self.push_val(V::None, None);
            return Ok(());
        };
        let (elem, len, stride, leaves, align) = match &self.layouts.0[l as usize] {
            Layout { shape: Shape::Array { elem, len, stride }, leaves, align, .. } => {
                (*elem, *len, *stride, *leaves, *align)
            }
            _ => return Err(malformed("an array literal of a type that is not an array")),
        };
        let to = match self.take_dest(e, repr) {
            Some(dest) => dest,
            None => self.temp(repr),
        };
        if leaves <= UNROLL_LEAVES {
            for i in 0..len {
                let off = i
                    .checked_mul(stride)
                    .and_then(|o| i32::try_from(o).ok())
                    .and_then(|o| to.1.checked_add(o))
                    .ok_or(malformed("an array repeat element offset past `i32`"))?;
                self.store(v, elem, (to.0, off))?;
            }
        } else if let Some(byte) = self.repeat_byte_fill(v, elem, stride)
            && let Some(total) = u64::from(len).checked_mul(u64::from(stride))
            && total > 0
        {
            let dst = self.address(to);
            let fill = self.b.iconst(Ty::I8, u128::from(byte));
            let bytes = self.b.iconst(Ty::I64, u128::from(total));
            let attrs = MemAttrs::aligned(align);
            self.b.bulk(Op::Memset, Flags::NONE, dst, fill, bytes, attrs);
        } else {
            // The loop's source is the element itself: the same place at every index.
            let (i, _, tp, header, exit) = self.array_loop(len, stride, to, to);
            self.store(v, elem, (tp, 0))?;
            let one = self.b.iconst(Ty::I64, 1);
            let next = self.b.binary(Op::Add, Flags::NONE, i, one);
            self.jump(header, &[next]);
            self.begin(exit);
        }
        self.end_temp_val(v);
        self.push_val(V::Place(to.0, to.1), None);
        Ok(())
    }

    /// Pushes the tasks that evaluate `e` as a place.
    fn place_of(&mut self, e: ExprId) -> Result<(), BuildError> {
        let rows = self.adjust_rows(e);
        let len = rows.len();
        // An autoderef of builtin or `Box` steps only: `*`, once per step, consulting `env_use`.
        if self.leading_place_derefs(e, len)? == len {
            let n = u32::try_from(len).map_err(|_| malformed("dereference adjustments past u32"))?;
            return self.place_derefs(e, n);
        }
        let kinds = self
            .checked
            .adjusts
            .column::<1>()
            .get(rows.start..rows.end)
            .ok_or(malformed("adjustment rows past `adjusts`"))?;
        // Dereferences, some overloaded: the place the pointer they leave points to.
        if kinds.iter().all(|k| matches!(k, AdjustKind::Deref { .. })) {
            with alloc = self.cap_alloc {
                self.work.0.push(Task::DerefPlace);
            }
            self.push_deref_chain(e, len)?;
            return Ok(());
        }
        // A borrow or a coercion makes a new value: its place is a temporary of its own.
        with alloc = self.cap_alloc {
            self.work.0.push(Task::SpillAdjusted(e));
        }
        self.eval_adjusted(e, rows)
    }

    /// Pushes the tasks that evaluate `e` as a place after `n` builtin or `Box` dereferences of
    /// its value; its own adjustments are the caller's.
    fn place_derefs(&mut self, e: ExprId, n: u32) -> Result<(), BuildError> {
        // A closure body's use of a place its environment holds (walk/moves/env_places.rs).
        if self.env_use(e, n, false)? {
            return Ok(());
        }
        if n > 0 {
            // Step down one dereference at a time so `env_use` is checked at every intermediate
            // deref depth (e.g. `r: &mut &S` captured as `*r` or `b: Box<Box<S>>` as `*b`).
            let step = usize::try_from(n - 1).map_err(|_| malformed("dereference index past usize"))?;
            let kind = *self
                .checked
                .adjusts
                .column::<1>()
                .get(self.adjust_rows(e).start + step)
                .ok_or(malformed("an adjustment row past `adjusts`"))?;
            if matches!(kind, AdjustKind::Deref { overloaded: Some(_) }) {
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::DerefPlace);
                    self.work.0.push(Task::DerefCall(e, n - 1));
                    self.work.0.push(Task::Ref);
                    self.work.0.push(Task::PlaceDerefs(e, n - 1));
                }
            } else {
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::DerefPlace);
                }
                if n == 1 {
                    with alloc = self.cap_alloc {
                        self.work.0.push(Task::Raw(e));
                    }
                } else {
                    with alloc = self.cap_alloc {
                        self.work.0.push(Task::LoadAdjusted(e, n - 2));
                        self.work.0.push(Task::PlaceDerefs(e, n - 1));
                    }
                }
            }
            return Ok(());
        }
        match self.expr(e)? {
            Expr::Local(p) => match self.pat_state.slots().get(p.ix()).copied().flatten() {
                Some((home, _)) => {
                    let at = self.home(home);
                    self.push_val(V::Place(at.0, at.1), None);
                }
                None if self.is_outer_local(p)? && self.local_repr(p)? == Repr::None => {
                    let at = self.uncaptured_zst_place(p)?;
                    self.push_val(V::Place(at.0, at.1), None);
                }
                None => return Err(malformed("a local used before its binding")),
            },
            Expr::Path(_) if matches!(self.expr_def(e), Some(Def::Static(item, _)) if !self.adts.static_item(item).is_some_and(|s| s.extern_weak)) => {
                let at = self.static_addr(e)?;
                self.push_val(V::Place(at, 0), None);
            }
            Expr::Paren(inner) => with alloc = self.cap_alloc { self.work.0.push(Task::Place(inner)) },
            Expr::Field { base, .. } | Expr::TupleField { base, .. } => {
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::FieldPlace(e));
                    self.work.0.push(Task::Place(base));
                }
            }
            // The builtin element or an overloaded index's place (walk/index.rs).
            Expr::Index { .. } => self.push_index(e, false)?,
            // `*x` overloaded: the check put the dereference on `x` itself, so `x`'s adjusted
            // place is the place.
            Expr::Unary { op: UnOp::Deref, operand } if self.deref_on_operand(operand) => {
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::Place(operand));
                }
            }
            Expr::Unary { op: UnOp::Deref, operand } => {
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::DerefPlace);
                    self.work.0.push(Task::Eval(operand));
                }
            }
            _ => {
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::Spill(e));
                    self.work.0.push(Task::Raw(e));
                }
            }
        }
        Ok(())
    }

    fn stmt(&mut self, s: StmtId) -> Result<(), BuildError> {
        let stmt = self.body.stmts.get(s.ix()).copied().ok_or(malformed("a statement past `stmts`"))?;
        self.super_let_form(s, stmt)?;
        // A statement is a temporary scope: its end drops its borrowed temporaries, after its
        // own value and its `let`'s binding (walk/temps.rs).
        self.stmt_temps(stmt)?;
        match stmt {
            // `let P = e else { .. };`: walk/lets.rs.
            Stmt::Let { init: Some(init), else_: Some(_), .. } => self.let_else(s, init)?,
            Stmt::Let { init: None, else_: Some(_), .. } => return Err(malformed("a `let`-`else` without an initializer")),
            // `let _ = <place>` reads nothing and moves nothing; `let _ = <value>` drops the
            // value at once.
            Stmt::Let { pat, init: Some(init), else_: None, .. } if matches!(self.pat(pat)?, Pat::Wild) => {
                self.discard(init)?;
            }
            Stmt::Let { pat, init: Some(init), else_: None, .. } => {
                if self.is_uncaptured_outer_place(init)? {
                    let t = self.adjusted_ty(init)?;
                    let g = self.ground_ty(t).map_err(|error| Self::ty_err(init, error))?;
                    if self.pat_does_not_read(pat, g)? {
                        return self.discard_uncaptured_place_effects(init);
                    }
                }
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::Let(pat, Some(init)));
                }
                // `let ref x = <place>;`: a `let` initializer is a place expression context
                // (the Reference, "Place Expressions and Value Expressions"): its place, not its
                // value (walk/matches/ref_bind.rs).
                if self.let_borrows_place(pat, init)? {
                    with alloc = self.cap_alloc {
                        self.work.0.push(Task::Place(init));
                    }
                } else if self.let_owns_parts(pat, init)? {
                    // A pattern leaving a part that needs drop unbound (`let (a, _) = pair;`):
                    // the initializer as a scrutinee, a local in place (walk/lets.rs
                    // `push_scrutinee`; walk/matches/irrefutable.rs `bind_let_owned`).
                    self.push_scrutinee(init)?;
                } else if self.is_place_expr(init)? && self.is_unsized_expr(init)? {
                    // An unsized place (`let Packet { tag, .. } = *p;`): never loaded by value.
                    with alloc = self.cap_alloc {
                        self.work.0.push(Task::Place(init));
                    }
                } else {
                    self.try_let_dest(pat, init)?;
                    with alloc = self.cap_alloc {
                        self.work.0.push(Task::Eval(init));
                    }
                }
            }
            // `let x;`, `let (a, b);`: walk/matches/irrefutable.rs `declare_let`.
            Stmt::Let { pat, init: None, else_: None, .. } => {
                let from = self.scope_pats.0.len();
                self.declare_let(pat)?;
                self.place_super_let(pat, from)?;
            }
            // An expression statement's value is a temporary dropped at its end.
            Stmt::Expr { expr, .. } => {
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::DropValue(expr));
                    self.work.0.push(Task::Eval(expr));
                }
            }
            Stmt::Item => {}
        }
        Ok(())
    }

    /// Pushes the tasks of `e` (its adjustments are the caller's), or evaluates a leaf.
    fn raw(&mut self, e: ExprId) -> Result<(), BuildError> {
        // A closure body's use of a place its environment holds (walk/moves/env_places.rs).
        if self.env_use(e, 0, true)? {
            return Ok(());
        }
        // Outlined cold diverging concrete sub-expression (walk/mono_outline.rs).
        if let Some(r_idx) = self.mono_plan.as_ref().and_then(|p| p.cold_expr(e)) {
            with alloc = self.cap_alloc {
                self.work.0.push(Task::CallMonoOutline(r_idx as u32));
            }
            return Ok(());
        }
        match self.expr(e)? {
            Expr::Missing => return Err(unsupported(e, "a missing expression")),
            Expr::Lit(lit) => self.lit(e, lit)?,
            Expr::Local(p) => {
                if let Some(v) = self.pat_state.ssa_locals().get(p.ix()).copied().flatten() {
                    self.push_val(v, None);
                } else {
                    match self.pat_state.slots().get(p.ix()).copied().flatten() {
                        Some((home, repr)) => {
                            // A use by value: a move, when its type needs drop (its memory is read where
                            // the value lands, before anything else runs that could drop it).
                            self.moved(e, p)?;
                            let at = self.home(home);
                            let v = self.load(repr, at);
                            self.push_val(v, None);
                        }
                        None if self.is_outer_local(p)? && self.local_repr(p)? == Repr::None => {
                            self.push_val(V::None, None);
                        }
                        None => return Err(malformed("a local used before its binding")),
                    }
                }
            }
            Expr::Path(_) => {
                let t = self.expr_ty(e)?;
                match (self.node_at(e, t)?, self.expr_def(e)) {
                    (PNode::FnDef(..), _) => self.push_val(V::None, None),
                    (_, Some(Def::Const(item))) => {
                        let v = self.const_value(e, item)?;
                        self.push_val(v, None);
                    }
                    // A const generic parameter: the instance's argument.
                    (_, Some(Def::TyParam(index))) => {
                        let v = self.const_param_value(e, index)?;
                        self.push_val(v, None);
                    }
                    // A static by value: a copy read from its memory (except foreign
                    // `#[linkage = "extern_weak"]`, which evaluates to the symbol's address
                    // directly — e.g. `Option<fn>` or `*mut u8` — never dereferencing `*(&sym)`).
                    (_, Some(Def::Static(item, _))) => {
                        let at = self.static_addr(e)?;
                        let repr = self.expr_repr(e)?;
                        let v = if self.adts.static_item(item).is_some_and(|s| s.extern_weak) {
                            match repr {
                                Repr::Agg(_) => {
                                    let to = self.temp(repr);
                                    self.store(V::Scalar(at), Repr::Ptr, to)?;
                                    V::Place(to.0, to.1)
                                }
                                _ => V::Scalar(at),
                            }
                        } else {
                            match repr {
                                Repr::Agg(_) => {
                                    let to = self.temp(repr);
                                    self.copy(repr, (at, 0), to)?;
                                    V::Place(to.0, to.1)
                                }
                                _ => self.load(repr, (at, 0)),
                            }
                        };
                        self.push_val(v, None);
                    }
                    // A unit struct or unit variant: its tag, if it has one, in a temporary.
                    (PNode::Adt(..), Some(def @ (Def::Ctor { kind: CtorKind::Unit, .. } | Def::Adt(_)))) => {
                        let variant = match def {
                            Def::Ctor { variant, .. } => variant,
                            // A unit struct: its only variant.
                            Def::Adt(_) => 0,
                            _ => return Err(malformed("a unit value's path naming neither a ctor nor an ADT")),
                        };
                        match self.expr_repr(e)? {
                            Repr::Agg(l) => {
                                let (_, _, tag) = self.variant_rows(l, variant)?;
                                let at = self.temp(Repr::Agg(l));
                                self.write_variant_tag(l, tag, variant, at)?;
                                self.push_val(V::Place(at.0, at.1), None);
                            }
                            Repr::None => self.push_val(V::None, None),
                            _ => return Err(malformed("a unit struct or variant held as a scalar")),
                        }
                    }
                    _ => return Err(unsupported(e, "a path to other than a fn item, a unit struct or a unit variant (a const, a static)")),
                }
            }
            Expr::Paren(inner) => with alloc = self.cap_alloc { self.work.0.push(Task::Eval(inner)) },
            Expr::Block { stmts, tail, .. } => {
                let list = self.body.stmt_lists.get(stmts.range()).ok_or(malformed("a block's statements past `stmt_lists`"))?;
                if let Some((r_idx, split_stmt)) = self.mono_plan.as_ref().and_then(|p| {
                    let idx = p.block_suffix(e)?;
                    match p.regions[idx].kind {
                        mono_outline::MonoRegionKind::BlockSuffix { split_stmt, .. } => Some((idx as u32, split_stmt)),
                        mono_outline::MonoRegionKind::ColdExpr { .. } => None,
                    }
                }) {
                    with alloc = self.cap_alloc {
                        self.scope_marks.0.push(self.scope_pats.0.len() as u32);
                        self.work.0.push(Task::ScopeEnd { expr: e, adjusted: false });
                        self.work.0.push(Task::CallMonoOutline(r_idx));
                    }
                    for &s in list[..split_stmt].iter().rev() {
                        with alloc = self.cap_alloc {
                            self.work.0.push(Task::Stmt(s));
                        }
                    }
                    return Ok(());
                }
                let depth = self.scope_marks.0.len() as u32;
                let temp_depth = u32::try_from(self.temp_marks.0.len()).map_err(|_| malformed("temporary scope depth past `u32`"))?;
                if self.is_break_target(e.ix()) {
                    let repr = self.expr_repr(e)?;
                    let res = self.join_slot(repr);
                    let exit = self.create();
                    with alloc = self.cap_alloc {
                        self.targets.0.push(Target { expr: e, header: None, exit, repr, res, depth, temp_depth });
                        self.target_du.0.push(None);
                        self.work.0.push(Task::BlockExit(e));
                    }
                }
                // The block's drop scope: its bindings are dropped after its value is made.
                with alloc = self.cap_alloc {
                    self.scope_marks.0.push(self.scope_pats.0.len() as u32);
                    self.work.0.push(Task::ScopeEnd { expr: e, adjusted: false });
                }
                match tail {
                    Some(t) => with alloc = self.cap_alloc { self.work.0.push(Task::Eval(t)) },
                    None => with alloc = self.cap_alloc { self.work.0.push(Task::PushNone) },
                }
                for &s in list.iter().rev() {
                    with alloc = self.cap_alloc {
                        self.work.0.push(Task::Stmt(s));
                    }
                }
            }
            // A condition holding a `let` (`if let`, `while let`, a let chain): walk/lets.rs.
            Expr::If { cond, then, else_ } if self.cond_has_let(cond)? => {
                self.du_if_enter();
                self.if_let(e, cond, then, else_)?;
            }
            Expr::If { cond, then, else_ } => {
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::If { expr: e, then, else_ });
                    self.work.0.push(Task::Eval(cond));
                }
            }
            // A `let` is built as a link of its `if` condition or its match guard (walk/lets.rs
            // `if_let`, `let_guard`), never evaluated alone; reaching one here (a `let` under
            // `||`, `!` or parentheses, which Rust refuses) is refused by name.
            Expr::Let { .. } => return Err(unsupported(e, "`let` outside an `if` or `while` condition")),
            // walk/fmt.rs: the arguments, then `Task::FormatArgs`.
            Expr::FormatArgs { args, uses } => self.format_args(e, args, uses)?,
            // coroutine.rs: the operand, then `Task::Await` / `Task::DoSuspend`.
            Expr::Await(operand) => self.await_operand(e, operand)?,
            Expr::Do(operand) => self.do_operand(e, operand)?,
            Expr::Defer(body) => {
                if self.live {
                    let depth = self.scope_marks.0.len();
                    with alloc = self.cap_alloc {
                        self.defer_scopes.0.push((depth, body));
                    }
                }
                self.push_val(V::None, None);
            }
            Expr::AsyncBlock { .. } => self.coroutine_value(e)?,
            // walk/asm.rs: the operands' values and places, then `Task::Asm`.
            Expr::Asm { .. } => self.asm_operands(e)?,
            // `_ = e` is built by its assignment (walk/discard.rs); `_` anywhere else is the
            // check's `UnderscoreExpr` error.
            Expr::Underscore => return Err(malformed("`_` outside the whole left side of an assignment (the check's `UnderscoreExpr`)")),
            Expr::RawRef { mutbl, operand } => self.push_raw_ref(e, mutbl, operand)?,
            // The Reference, "Block expressions", "Const blocks": the block is evaluated at compile
            // time with the enclosing generics in scope, its value the expression's; one value
            // per instance (`size_of::<T>()` in it differs at `u8` and `u64`): the front's
            // record of it at this instance's ground arguments, read as a constant path's is.
            Expr::ConstBlock { .. } => {
                let adts = self.adts;
                let owner = self.body.owner;
                let record = adts.const_block_record(owner, e, self.args).ok_or(BuildError::NoConstBlockValue { expr: e, owner })?;
                let v = self.const_record_value(e, record)?;
                self.push_val(v, None);
            }
            // Its value is the container's layout: a field's offset, which the code builder
            // does not compute yet.
            Expr::OffsetOf { ty, fields } => {
                let v = self.offset_of(e, ty, fields)?;
                self.push_val(v, None);
            }
            Expr::Match { scrutinee, arms } => {
                if self.is_uncaptured_outer_place(scrutinee)? && self.match_arms_do_not_read(scrutinee, arms)? {
                    with alloc = self.cap_alloc {
                        self.work.0.push(Task::Match(e, true));
                        self.work.0.push(Task::PushNone);
                    }
                    self.discard_uncaptured_place_effects(scrutinee)?;
                    return Ok(());
                }
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::Match(e, false));
                }
                // A local that needs drop is a place expression: matched in place, not moved
                // (codegen.md, "A `match` by value on an enum that needs drop").
                let mut s = scrutinee;
                while let Expr::Paren(inner) = self.expr(s)? {
                    s = inner;
                }
                match self.expr(s)? {
                    Expr::Local(p) if self.local_drops(p) && self.adjust_rows(scrutinee).is_empty() => {
                        with alloc = self.cap_alloc {
                            self.work.0.push(Task::Place(s));
                        }
                    }
                    // An unsized scrutinee (`match *w { [a, .., d] => .. }`, `w: Deref<Target =
                    // [u8]>`, `*s` of `s: &[u8]`, or `*p` of `p: &Packet`): the Reference, "Match
                    // expressions": "A match behaves differently depending on whether or not the
                    // scrutinee expression is a place expression"; an unsized value is never
                    // copied, so its place (`V::Unsized`, the wide pointer's memory) is what is
                    // tested.
                    _ if self.is_place_expr(scrutinee)? && self.is_unsized_expr(scrutinee)? => {
                        with alloc = self.cap_alloc {
                            self.work.0.push(Task::Place(scrutinee));
                        }
                    }
                    // A place behind a pointer whose type needs drop (`matches!(*self, Ok(_))`,
                    // `match self.kind { .. }` with `self: &S`): matched in place; only a by-value
                    // binding would move (walk/moves.rs `scrutinee_in_place`).
                    _ if self.scrutinee_in_place(scrutinee)? => with alloc = self.cap_alloc { self.work.0.push(Task::Place(scrutinee)) },
                    // A field of an owned local that needs drop (`match self.failed`, `self:
                    // Held`): a place the local owns, tested where it is; a by-value binding
                    // moves its part by the local's field flags (walk/moves/field_scrutinee.rs).
                    _ if self.owned_field_scrutinee(scrutinee)?.is_some() => with alloc = self.cap_alloc { self.work.0.push(Task::Place(scrutinee)) },
                    _ => with alloc = self.cap_alloc { self.work.0.push(Task::Eval(scrutinee)) },
                }
            }
            Expr::Loop { body } => {
                let repr = self.expr_repr(e)?;
                let res = self.join_slot(repr);
                let header = self.create();
                let exit = self.create();
                self.jump(header, &[]);
                self.begin(header);
                // A back-edge may re-initialize any outer flagged binding that is assigned in the
                // body; bindings never assigned stay `definitely_uninit` across the loop so
                // already-moved parameters/locals never emit dead drop-flag reads after `.await`.
                for (ix, &flags) in self.pat_state.flags().iter().enumerate() {
                    if (flags & PAT_ASSIGNED) != 0
                        && let Some(w) = self.definitely_uninit.0.get_mut(ix >> 6)
                    {
                        *w &= !(1u64 << (ix & 63));
                    }
                }
                let depth = self.scope_marks.0.len() as u32;
                let temp_depth = u32::try_from(self.temp_marks.0.len()).map_err(|_| malformed("temporary scope depth past `u32`"))?;
                with alloc = self.cap_alloc {
                    self.targets.0.push(Target { expr: e, header: Some(header), exit, repr, res, depth, temp_depth });
                    self.target_du.0.push(None);
                    self.work.0.push(Task::LoopEnd(e));
                    self.work.0.push(Task::Discard);
                    self.work.0.push(Task::Eval(body));
                }
            }
            Expr::Break { value, target } => {
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::Break(target, value.is_some()));
                }
                if let Some(v) = value {
                    with alloc = self.cap_alloc {
                        self.work.0.push(Task::Eval(v));
                    }
                }
            }
            Expr::Continue { target } => {
                let t = *self
                    .targets.0
                    .iter()
                    .rev()
                    .find(|t| t.expr == target)
                    .ok_or(malformed("a `continue` whose loop is not around it"))?;
                let header = t.header.ok_or(malformed("a `continue` of a block"))?;
                let start = self.target_start(t)?;
                let scope_depth = usize::try_from(t.depth).map_err(|_| malformed("a target depth past `usize`"))?.saturating_add(1);
                let temp_depth = usize::try_from(t.temp_depth).map_err(|_| malformed("a target temporary depth past `usize`"))?;
                self.run_defers_leaving(scope_depth)?;
                self.drop_from(start)?;
                self.end_scope_slots_peek_except(start, scope_depth, Some(temp_depth), None);
                if self.live {
                    self.jump(header, &[]);
                } else {
                    self.b.unreachable();
                }
                self.dead_block();
                self.push_val(V::None, None);
            }
            Expr::Return { value } => {
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::Return(value.is_some()));
                }
                if let Some(v) = value {
                    with alloc = self.cap_alloc {
                        self.work.0.push(Task::Eval(v));
                    }
                }
            }
            Expr::Become { value } => self.eval_become(value)?,
            Expr::Call { callee, args } => {
                let list = self.body.expr_lists.get(args.range()).ok_or(malformed("a call's arguments past `expr_lists`"))?;
                let t = self.adjusted_ty(callee)?;
                let (item, fn_args) = match self.node_at(callee, t)? {
                    PNode::FnDef(item, fn_args) => (item, fn_args),
                    // Through a fn pointer: its value first, then the arguments, then the call
                    // (lib.rs, "Fn pointers").
                    PNode::FnPtr(..) => {
                        with alloc = self.cap_alloc {
                            self.work.0.push(Task::Call(e));
                        }
                        for &a in list.iter().rev() {
                            if let Repr::Agg(_) = self.adjusted_repr(a)? {
                                with alloc = self.cap_alloc {
                                    self.work.0.push(Task::ArgCopy(a));
                                }
                            }
                            with alloc = self.cap_alloc {
                                self.work.0.push(Task::Eval(a));
                            }
                        }
                        with alloc = self.cap_alloc {
                            self.work.0.push(Task::Eval(callee));
                        }
                        return Ok(());
                    }
                    // A closure called directly: a call of its body, the instance of its kind's
                    // `Fn*` method, with its environment as `self` (closure.rs).
                    PNode::Closure { .. } if !self.through_fn_trait(e) => return self.push_closure_call(e, callee, list),
                    // An overloaded call through `Fn*` (the checker's callee row): the callee is
                    // `self`, evaluated with its adjustments (the borrow of `call`/`call_mut`),
                    // then the arguments, each a field of the method's tuple (lib.rs
                    // `Abi::RustCall`).
                    _ if self.checked.callees.column::<0>().contains(&e) => {
                        let instance = self.method_callee(e)?;
                        let by_value_dyn = matches!(self.dyn_slot(e, instance)?, Some(DynSlot { by_value: true, .. }));
                        with alloc = self.cap_alloc {
                            self.work.0.push(Task::Call(e));
                        }
                        for &a in list.iter().rev() {
                            if let Repr::Agg(_) = self.adjusted_repr(a)? {
                                with alloc = self.cap_alloc {
                                    self.work.0.push(Task::ArgCopy(a));
                                }
                            }
                            with alloc = self.cap_alloc {
                                self.work.0.push(Task::Eval(a));
                            }
                        }
                        if by_value_dyn {
                            with alloc = self.cap_alloc {
                                self.work.0.push(Task::Place(callee));
                            }
                        } else {
                            if let Repr::Agg(_) = self.adjusted_repr(callee)? {
                                with alloc = self.cap_alloc {
                                    self.work.0.push(Task::ArgCopy(callee));
                                }
                            }
                            with alloc = self.cap_alloc {
                                self.work.0.push(Task::Eval(callee));
                            }
                        }
                        return Ok(());
                    }
                    _ => return Err(unsupported(e, "a call of other than a fn item, a fn pointer or a `Fn*` impl")),
                };
                // A tuple struct's or tuple variant's ctor: the value built in place.
                if let Some(Def::Ctor { variant, kind: CtorKind::Tuple, .. }) = self.expr_def(callee) {
                    return self.construct(e, variant, list);
                }
                if let Some(which) = self.adts.intrinsic(item) {
                    with alloc = self.cap_alloc {
                        self.work.0.push(Task::Intrinsic(e, which));
                    }
                    for &a in list.iter().rev() {
                        with alloc = self.cap_alloc {
                            self.work.0.push(Task::Eval(a));
                        }
                    }
                    return Ok(());
                }
                // A `#[rustc_legacy_const_generics]` argument is the callee's const generic, not a
                // value it is passed (`Self::legacy_listed`).
                let listed = self.legacy_listed(callee, item, list.len())?;
                let by_value_dyn = matches!(self.dyn_slot(e, Instance { item, args: fn_args })?, Some(DynSlot { by_value: true, .. }));
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::Call(e));
                }
                for (k, &a) in list.iter().enumerate().rev() {
                    if listed.contains(&(k as u32)) {
                        continue;
                    }
                    if k == 0 && by_value_dyn {
                        with alloc = self.cap_alloc {
                            self.work.0.push(Task::Place(a));
                        }
                        continue;
                    }
                    // An aggregate argument gets its caller's copy at once, before the next
                    // argument runs.
                    if let Repr::Agg(_) = self.adjusted_repr(a)? {
                        with alloc = self.cap_alloc {
                            self.work.0.push(Task::ArgCopy(a));
                        }
                    }
                    with alloc = self.cap_alloc {
                        self.work.0.push(Task::Eval(a));
                    }
                }
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::Discard);
                    self.work.0.push(Task::Eval(callee));
                }
            }
            // A method call is a call of the method the check picked, the receiver (with its
            // adjustments: the autoderef, the autoref) its first argument.
            Expr::MethodCall { receiver, args, .. } => {
                let list = self.body.expr_lists.get(args.range()).ok_or(malformed("a call's arguments past `expr_lists`"))?;
                let instance = self.method_callee(e)?;
                let by_value_dyn = matches!(self.dyn_slot(e, instance)?, Some(DynSlot { by_value: true, .. }));
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::Call(e));
                }
                for &a in list.iter().rev() {
                    if let Repr::Agg(_) = self.adjusted_repr(a)? {
                        with alloc = self.cap_alloc {
                            self.work.0.push(Task::ArgCopy(a));
                        }
                    }
                    with alloc = self.cap_alloc {
                        self.work.0.push(Task::Eval(a));
                    }
                }
                if by_value_dyn {
                    with alloc = self.cap_alloc {
                        self.work.0.push(Task::Place(receiver));
                    }
                } else {
                    if let Repr::Agg(_) = self.adjusted_repr(receiver)? {
                        with alloc = self.cap_alloc {
                            self.work.0.push(Task::ArgCopy(receiver));
                        }
                    }
                    with alloc = self.cap_alloc {
                        self.work.0.push(Task::Eval(receiver));
                    }
                }
            }
            Expr::Field { base, .. } | Expr::TupleField { base, .. } => {
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::Field(e));
                    self.work.0.push(Task::Place(base));
                }
            }
            // `*x` overloaded: the dereference is `x`'s own last adjustment, so the value of `*x`
            // is `x`'s adjusted value.
            Expr::Unary { op: UnOp::Deref, operand } if self.deref_on_operand(operand) => {
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::Eval(operand));
                }
            }
            Expr::Unary { op: UnOp::Deref, operand } => {
                let t = self.adjusted_ty(operand)?;
                match self.node_at(operand, t)? {
                    PNode::Ptr(..) | PNode::Ref(..) => {}
                    _ => return Err(malformed("a dereference of other than a pointer with no overloaded dereference recorded")),
                }
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::Deref(e));
                    self.work.0.push(Task::Eval(operand));
                }
            }
            // walk/operators.rs: an operator with the check's callee row is that call; one
            // with none is the builtin operator, on its builtin scalar types only.
            Expr::Unary { op, operand } => {
                if self.push_overloaded(e)? {
                    return Ok(());
                }
                self.builtin_unary(e, op, operand)?;
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::Unary(e, op));
                    self.work.0.push(Task::Eval(operand));
                }
            }
            Expr::Binary { op: op @ (BinOp::And | BinOp::Or), lhs, rhs } => {
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::Short { expr: e, op, rhs });
                    self.work.0.push(Task::Eval(lhs));
                }
            }
            Expr::Binary { op, lhs, rhs } => {
                if self.push_overloaded(e)? {
                    return Ok(());
                }
                self.builtin_binary(e, op, lhs, rhs, false)?;
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::Binary(e, op));
                    self.work.0.push(Task::Eval(rhs));
                    self.work.0.push(Task::Eval(lhs));
                }
            }
            // `_ = rhs` is `{ let _ = rhs; }` (the Reference, "Destructuring assignments";
            // walk/discard.rs), its value `()`.
            Expr::Assign { lhs, rhs } if self.assigns_to_underscore(lhs)? => {
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::PushNone);
                }
                self.discard(rhs)?;
            }
            // The right side first, then the place: Rust's order for a primitive assignment.
            Expr::Assign { lhs, rhs } => {
                self.refuse_mut_through_overloaded_index(lhs)?;
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::Assign(e));
                    self.work.0.push(Task::Place(lhs));
                }
                // An aggregate right side is a place read late, at the store: copied first when
                // building the left side's place could write it (`a[f()] = b`).
                if let Repr::Agg(_) = self.adjusted_repr(rhs)?
                    && !self.effect_free_place(lhs)?
                {
                    with alloc = self.cap_alloc {
                        self.work.0.push(Task::ArgCopy(rhs));
                    }
                }
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::Eval(rhs));
                }
            }
            Expr::AssignOp { op, lhs, rhs } => {
                self.refuse_mut_through_overloaded_index(lhs)?;
                if self.push_overloaded(e)? {
                    return Ok(());
                }
                self.builtin_binary(e, op, lhs, rhs, true)?;
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::AssignOp(e, op));
                    self.work.0.push(Task::Place(lhs));
                    self.work.0.push(Task::Eval(rhs));
                }
            }
            // The Reference, "Constant promotion": a borrow the checker promoted is of a
            // `'static` slot: the address of the value's constant row (walk/promote.rs).
            Expr::Ref { .. } if self.is_promoted(e) => self.promoted_ref(e)?,
            Expr::Ref { operand, mutbl } => {
                if mutbl == Mutbl::Mut {
                    self.refuse_mut_through_overloaded_index(operand)?;
                }
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::Ref);
                    self.work.0.push(Task::Place(operand));
                }
            }
            Expr::OutRef { operand } => {
                self.refuse_mut_through_overloaded_index(operand)?;
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::Ref);
                    self.work.0.push(Task::Place(operand));
                }
            }
            Expr::Cast { operand, .. } => {
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::Cast(e));
                    self.work.0.push(Task::Eval(operand));
                }
            }
            Expr::Struct { base: blaze_typeck::StructBase::Expr(_), .. }
            | Expr::Record { base: blaze_typeck::StructBase::Expr(_), .. } => self.struct_update(e)?,
            // `S { a: 1, .. }` (RFC 3681) is built as `S { a: 1, b: B_DEFAULT }` would be: the
            // written fields in written order, then each unwritten field from its default's
            // value at this instance (`Task::InitDefaults`: `Checked::default_fields`, each a
            // constant pulled before the walk by front2 const_at.rs `needs_of`).
            Expr::Struct { fields, base: base @ (blaze_typeck::StructBase::None | blaze_typeck::StructBase::Defaults), .. }
            | Expr::Record { fields, base: base @ (blaze_typeck::StructBase::None | blaze_typeck::StructBase::Defaults) } => {
                let defaults = base == blaze_typeck::StructBase::Defaults
                    || !self.checked.default_fields_of(e).0.is_empty();
                let is_record = matches!(self.expr(e)?, Expr::Record { .. });
                let repr = self.expr_repr(e)?;
                let inits = self.body.field_inits.get(fields.range()).ok_or(malformed("a struct literal's fields past `field_inits`"))?;
                match repr {
                    // A zero-sized struct: its fields are evaluated, in order, for their effects.
                    Repr::None => {
                        with alloc = self.cap_alloc {
                            self.work.0.push(Task::PushNone);
                        }
                        for init in inits.iter().rev() {
                            with alloc = self.cap_alloc {
                                self.work.0.push(Task::Discard);
                                self.work.0.push(Task::Eval(init.expr));
                            }
                        }
                    }
                    Repr::Agg(l) => {
                        let variant = if is_record {
                            0
                        } else {
                            Self::def_variant(self.expr_def(e))
                                .ok_or(malformed("a struct literal the check did not resolve to a struct or variant"))?
                        };
                        let (first, len, tag) = self.variant_rows(l, variant)?;
                        // A union literal names exactly one field (the reference, "Unions").
                        let named = if self.layouts.0[l as usize].is_union { 1 } else { len as usize };
                        // With defaults: the fields written and those taken from defaults.
                        let taken = if defaults { self.checked.default_fields_of(e).0.len() } else { 0 };
                        if inits.len() + taken != named {
                            return Err(malformed("a struct literal that does not name every field, or a union literal not one"));
                        }
                        if self.co.is_some()
                            || self.layouts.0[l as usize].shape.witness_enum()
                            || tag.is_some_and(|id| self.ls.is_tbi_top_byte(id))
                        {
                            if defaults {
                                with alloc = self.cap_alloc {
                                    self.work.0.push(Task::InitDefaults(e));
                                }
                            }
                            with alloc = self.cap_alloc {
                                self.work.0.push(Task::BuildAgg { expr: e, l, variant });
                            }
                            for init in inits.iter().rev() {
                                if let Repr::Agg(_) = self.adjusted_repr(init.expr)? {
                                    with alloc = self.cap_alloc {
                                        self.work.0.push(Task::ArgCopy(init.expr));
                                    }
                                }
                                with alloc = self.cap_alloc {
                                    self.work.0.push(Task::Eval(init.expr));
                                }
                            }
                            return Ok(());
                        }
                        let at = match self.take_dest(e, repr) {
                            Some(dest) => dest,
                            None => self.temp(repr),
                        };
                        self.write_tag(tag, variant, at);
                        // Partly built while its fields run, owned part by part
                        // (walk/val_stack.rs); one value once the last is stored.
                        self.push_literal(at);
                        with alloc = self.cap_alloc {
                            self.work.0.push(Task::LitBuilt { l });
                        }
                        // Runs last: the defaults are constants, stored once every written
                        // field's expression has run (as their operands are in MIR).
                        if defaults {
                            with alloc = self.cap_alloc {
                                self.work.0.push(Task::InitDefaults(e));
                            }
                        }
                        let at_slot = self.value_slot(at.0);
                        let l_ix = usize::try_from(l).map_err(|_| malformed("a layout index past `usize`"))?;
                        let can_sub_dest = self.live
                            && at_slot.is_some()
                            && self.layouts.0.get(l_ix).is_some_and(|row| !row.needs_drop && !row.placed);
                        for init in inits.iter().rev() {
                            let row = (first..first + len)
                                .find(|&i| self.layout_fields.0[i as usize].0 == init.name)
                                .ok_or(malformed("a struct literal naming a field its struct lacks"))?;
                            let row_ix = usize::try_from(row).map_err(|_| malformed("a field row past `usize`"))?;
                            let &(_, off, frepr) = self.layout_fields.0.get(row_ix).ok_or(malformed("a struct field past `layout_fields`"))?;
                            if can_sub_dest
                                && let Some(slot) = at_slot
                            {
                                self.try_sub_dest(init.expr, slot, at.1, off, frepr)?;
                            }
                            with alloc = self.cap_alloc {
                                self.work.0.push(Task::InitAt { off, repr: frepr });
                                self.work.0.push(Task::Eval(init.expr));
                            }
                        }
                    }
                    _ => return Err(unsupported(e, "a struct literal of other than a struct")),
                }
            }
            Expr::Tuple { elems } | Expr::Array { elems } => {
                let list = self.body.expr_lists.get(elems.range()).ok_or(malformed("a literal's elements past `expr_lists`"))?;
                let repr = self.expr_repr(e)?;
                match repr {
                    // `()` or a zero-sized aggregate: the elements are evaluated for their effects.
                    Repr::None => {
                        with alloc = self.cap_alloc {
                            self.work.0.push(Task::PushNone);
                        }
                        for &x in list.iter().rev() {
                            with alloc = self.cap_alloc {
                                self.work.0.push(Task::Discard);
                                self.work.0.push(Task::Eval(x));
                            }
                        }
                    }
                    Repr::Agg(l) => {
                        if self.co.is_some() {
                            with alloc = self.cap_alloc {
                                self.work.0.push(Task::BuildAgg { expr: e, l, variant: 0 });
                            }
                            for &x in list.iter().rev() {
                                if let Repr::Agg(_) = self.adjusted_repr(x)? {
                                    with alloc = self.cap_alloc {
                                        self.work.0.push(Task::ArgCopy(x));
                                    }
                                }
                                with alloc = self.cap_alloc {
                                    self.work.0.push(Task::Eval(x));
                                }
                            }
                            return Ok(());
                        }
                        let l_ix = usize::try_from(l).map_err(|_| malformed("a layout index past `usize`"))?;
                        let (shape, no_drop) = match self.layouts.0.get(l_ix) {
                            Some(row) => (row.shape, !row.needs_drop && !row.placed),
                            None => return Err(malformed("a layout past `layouts`")),
                        };
                        let at = match self.take_dest(e, repr) {
                            Some(dest) => dest,
                            None => self.temp(repr),
                        };
                        // Partly built while its elements run, owned element by element
                        // (walk/val_stack.rs).
                        self.push_literal(at);
                        with alloc = self.cap_alloc {
                            self.work.0.push(Task::LitBuilt { l });
                        }
                        let at_slot = self.value_slot(at.0);
                        let can_sub_dest = self.live && at_slot.is_some() && no_drop;
                        for (i, &x) in list.iter().enumerate().rev() {
                            let i_u32 = u32::try_from(i).map_err(|_| malformed("a literal element index past `u32`"))?;
                            let (off, frepr) = match shape {
                                Shape::Fields { first, len } if i_u32 < len => {
                                    let row_ix = usize::try_from(first.saturating_add(i_u32)).map_err(|_| malformed("a tuple field index past `usize`"))?;
                                    let &(_, off, frepr) = self.layout_fields.0.get(row_ix).ok_or(malformed("a tuple field past `layout_fields`"))?;
                                    (off, frepr)
                                }
                                Shape::Array { elem, len, stride } if i_u32 < len => {
                                    let off = i_u32.checked_mul(stride).ok_or(malformed("an array element offset overflow"))?;
                                    (off, elem)
                                }
                                _ => return Err(malformed("a literal with more elements than its type")),
                            };
                            if can_sub_dest
                                && let Some(slot) = at_slot
                            {
                                self.try_sub_dest(x, slot, at.1, off, frepr)?;
                            }
                            with alloc = self.cap_alloc {
                                self.work.0.push(Task::InitAt { off, repr: frepr });
                                self.work.0.push(Task::Eval(x));
                            }
                        }
                    }
                    _ => return Err(malformed("a tuple or array literal of a scalar type")),
                }
            }
            Expr::Repeat { elem, .. } => {
                with alloc = self.cap_alloc {
                    self.work.0.push(Task::Repeat(e));
                    self.work.0.push(Task::Eval(elem));
                }
            }
            Expr::Index { .. } => self.push_index(e, true)?,
            // Its environment, built from the captured bindings (closure.rs).
            Expr::Closure { .. } => self.closure_value(e)?,
        }
        Ok(())
    }

    pub(super) fn str_lit(&mut self, e: ExprId) -> Result<V, BuildError> {
        let text = self.adts.str_lit(self.body.owner, e).ok_or(BuildError::NoLiteralValue { expr: e })?;
        let len = u128::try_from(text.len()).unwrap_or(u128::MAX);
        let data = self.b.data(text.as_bytes(), 0, &[]);
        let p = self.b.data_addr(data);
        let repr = self.expr_repr(e)?;
        let at = self.temp(repr);
        self.b.store(Flags::NONE, p, at.0, at.1, MemAttrs::aligned(3));
        let n = self.b.iconst(Ty::I64, len);
        self.b.store(Flags::NONE, n, at.0, at.1 + 8, MemAttrs::aligned(3));
        Ok(V::Place(at.0, at.1))
    }

    fn lit(&mut self, e: ExprId, lit: Lit) -> Result<(), BuildError> {
        let v = match lit {
            Lit::Bool(b) => self.b.iconst(Ty::I8, u128::from(b)),
            Lit::Int(_) => {
                let Repr::Int { ty, .. } = self.expr_repr(e)? else {
                    return Err(unsupported(e, "an integer literal of a non-integer type"));
                };
                let value = self.adts.int_lit(self.body.owner, e).ok_or(BuildError::NoLiteralValue { expr: e })?;
                if mask(value, ty.bits(PTR_BITS)) != value {
                    return Err(unsupported(e, "an integer literal past its type's width"));
                }
                self.b.iconst(ty, value)
            }
            Lit::ByteStr(len) => {
                let bytes = self.adts.byte_str(self.body.owner, e).ok_or(BuildError::NoLiteralValue { expr: e })?;
                if bytes.len() as u64 != len {
                    return Err(malformed("a byte string whose bytes are not its length"));
                }
                let data = self.b.data(bytes, 0, &[]);
                self.b.data_addr(data)
            }
            // Its bytes as data, and the pair of their address and length (lib.rs, "Wide pointers").
            Lit::Str => {
                let v = self.str_lit(e)?;
                self.push_val(v, None);
                return Ok(());
            }
            // strs.rs: a wide pointer over the bytes and their nul; a `char` as its `u32`.
            Lit::CStr | Lit::Char => {
                let v = if matches!(lit, Lit::CStr) { self.c_str_lit(e)? } else { self.char_lit(e)? };
                self.push_val(v, None);
                return Ok(());
            }
            Lit::Float(_) => {
                let v = self.float_lit(e)?;
                self.push_val(v, None);
                return Ok(());
            }
        };
        self.push_val(V::Scalar(v), None);
        Ok(())
    }

    /// An arithmetic or bitwise operation by the Reference (walk/arith_checks.rs): division and
    /// remainder checked in every build, `+ - *` and shifts checked when
    /// [`Adts::overflow_checks`] says so and wrapping otherwise; a shift's amount is brought to
    /// the left side's width first.
    fn arith(&mut self, e: ExprId, op: BinOp, l: Value, r: Value, lrepr: Repr, rrepr: Repr) -> Result<Value, BuildError> {
        let (ty, signed) = match lrepr {
            Repr::Int { ty, signed } => (ty, signed),
            Repr::Bool if matches!(op, BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor) => (Ty::I8, false),
            _ => return Err(unsupported(e, "arithmetic on this type (a pointer, a bool)")),
        };
        let checks = matches!(lrepr, Repr::Int { .. }) && self.adts.overflow_checks().on();
        match op {
            BinOp::Div | BinOp::Rem if matches!(lrepr, Repr::Int { .. }) => return self.checked_div(e, op, l, r, ty, signed),
            BinOp::Add | BinOp::Sub | BinOp::Mul if checks => return self.checked_add_sub_mul(e, op, l, r, signed),
            BinOp::Shl | BinOp::Shr if checks => {
                let Repr::Int { ty: rty, .. } = rrepr else { return Err(unsupported(e, "a shift by a non-integer")) };
                self.check_shift(e, op, r, rty, ty)?;
            }
            _ => {}
        }
        let o = match op {
            BinOp::Add => Op::Add,
            BinOp::Sub => Op::Sub,
            BinOp::Mul => Op::Mul,
            BinOp::Div => {
                if signed {
                    Op::Sdiv
                } else {
                    Op::Udiv
                }
            }
            BinOp::Rem => {
                if signed {
                    Op::Srem
                } else {
                    Op::Urem
                }
            }
            BinOp::BitAnd => Op::And,
            BinOp::BitOr => Op::Or,
            BinOp::BitXor => Op::Xor,
            BinOp::Shl | BinOp::Shr => {
                let Repr::Int { ty: rty, .. } = rrepr else { return Err(unsupported(e, "a shift by a non-integer")) };
                let (from, to) = (rty.bits(PTR_BITS), ty.bits(PTR_BITS));
                let amount = if from > to {
                    self.b.convert(Op::Trunc, Flags::NONE, ty, r)
                } else if from < to {
                    self.b.convert(Op::Zext, Flags::NONE, ty, r)
                } else {
                    r
                };
                let o = match (op, signed) {
                    (BinOp::Shl, _) => Op::Shl,
                    (_, true) => Op::Ashr,
                    (_, false) => Op::Lshr,
                };
                return Ok(self.b.binary(o, Flags::NONE, l, amount));
            }
            _ => return Err(unsupported(e, "this operator in arithmetic")),
        };
        Ok(self.b.binary(o, Flags::NONE, l, r))
    }

    fn binary(&mut self, e: ExprId, op: BinOp) -> Result<(), BuildError> {
        let r = self.pop()?;
        let l = self.pop()?;
        let Expr::Binary { lhs, rhs, .. } = self.expr(e)? else { return Err(malformed("a binary task on another expression")) };
        let lrepr = self.adjusted_repr(lhs)?;
        let rrepr = self.adjusted_repr(rhs)?;
        // Of the operands a builtin binary operator takes, only a wide raw pointer is an
        // aggregate (walk/wide_cmp.rs: `==` and `!=` word by word).
        if matches!(lrepr, Repr::Agg(_)) || matches!(rrepr, Repr::Agg(_)) {
            let v = self.wide_ptr_binary(e, op, lhs, (l, lrepr), (r, rrepr))?;
            self.push_val(v, None);
            return Ok(());
        }
        let lty = lrepr.scalar().ok_or(unsupported(e, "a binary operator on an operand of no value"))?;
        let rty = rrepr.scalar().ok_or(unsupported(e, "a binary operator on an operand of no value"))?;
        let l = self.scalar(l, lty)?;
        let r = self.scalar(r, rty)?;
        // walk/numbers.rs: IEEE comparisons and arithmetic.
        if let Repr::Float(_) = lrepr {
            let v = self.float_binary(e, op, l, r)?;
            self.push_val(V::Scalar(v), None);
            return Ok(());
        }
        let signed = matches!(lrepr, Repr::Int { signed: true, .. });
        let cond = match op {
            BinOp::Eq => Some(IntCond::Eq),
            BinOp::Ne => Some(IntCond::Ne),
            BinOp::Lt => Some(if signed { IntCond::Slt } else { IntCond::Ult }),
            BinOp::Le => Some(if signed { IntCond::Sle } else { IntCond::Ule }),
            BinOp::Gt => Some(if signed { IntCond::Sgt } else { IntCond::Ugt }),
            BinOp::Ge => Some(if signed { IntCond::Sge } else { IntCond::Uge }),
            _ => None,
        };
        let v = match cond {
            Some(c) => {
                if lty != rty {
                    return Err(malformed("a comparison of two types"));
                }
                let bit = self.b.icmp(c, l, r);
                self.b.convert(Op::Zext, Flags::NONE, Ty::I8, bit)
            }
            None => self.arith(e, op, l, r, lrepr, rrepr)?,
        };
        self.push_val(V::Scalar(v), None);
        Ok(())
    }

    fn cast(&mut self, e: ExprId) -> Result<(), BuildError> {
        let v = self.pop()?;
        let Expr::Cast { operand, .. } = self.expr(e)? else { return Err(malformed("a cast task on another expression")) };
        let from = self.adjusted_repr(operand)?;
        let to = self.expr_repr(e)?;
        let out = match (from, to) {
            (Repr::None, Repr::None) => V::None,
            (Repr::Int { ty: fty, signed }, Repr::Int { ty, .. }) => {
                let x = self.scalar(v, fty)?;
                V::Scalar(self.resize(x, fty, ty, signed))
            }
            // `bool as int` is 0 or 1, zero-extended (the Reference, "Numeric cast"): an `i8`.
            (Repr::Bool, Repr::Int { ty, .. }) => {
                let x = self.scalar(v, Ty::I8)?;
                V::Scalar(self.resize(x, Ty::I8, ty, false))
            }
            (Repr::Bool, Repr::Bool) => V::Scalar(self.scalar(v, Ty::I8)?),
            (Repr::Ptr, Repr::Ptr) => V::Scalar(self.scalar(v, Ty::PTR)?),
            (Repr::Ptr, Repr::Int { ty, .. }) => {
                let x = self.scalar(v, Ty::PTR)?;
                let addr = self.b.convert(Op::Expose, Flags::NONE, Ty::I64, x);
                V::Scalar(self.resize(addr, Ty::I64, ty, false))
            }
            (Repr::Int { ty, signed }, Repr::Ptr) => {
                let x = self.scalar(v, ty)?;
                let addr = self.resize(x, ty, Ty::I64, signed);
                V::Scalar(self.b.convert(Op::FromExposed, Flags::NONE, Ty::PTR, addr))
            }
            (Repr::Float(_), _) | (_, Repr::Float(_)) => self.float_cast(e, v, from, to)?,
            // A wide pointer, an enum, a fn item (walk/casts.rs).
            _ => self.cast_other(e, operand, v, from, to)?,
        };
        self.push_val(out, None);
        Ok(())
    }

    /// An integer to another width: truncated, or extended by the source's signedness.
    fn resize(&mut self, x: Value, from: Ty, to: Ty, signed: bool) -> Value {
        let (f, t) = (from.bits(PTR_BITS), to.bits(PTR_BITS));
        if f == t {
            x
        } else if f > t {
            self.b.convert(Op::Trunc, Flags::NONE, to, x)
        } else if signed {
            self.b.convert(Op::Sext, Flags::NONE, to, x)
        } else {
            self.b.convert(Op::Zext, Flags::NONE, to, x)
        }
    }

    /// The positions of the arguments of call `callee(..)` (`n` of them, of fn item `item`)
    /// that are the callee's own const generic arguments under
    /// `#[rustc_legacy_const_generics(i, ..)]` (`Adts::legacy_const_generics`): the checker's
    /// test (blaze-typeck rules/legacy_const.rs `legacy_sig`) on the callee as written, a path
    /// with no qualified-self anchor and no lang item, naming `item` itself, whose last segment
    /// writes no generic arguments, with every listed position below `n`. Empty when the rule
    /// does not apply: the call then passes every argument. A listed argument is a constant
    /// (a literal, a const parameter, a constant item), so leaving it unevaluated drops no
    /// effect.
    fn legacy_listed(&self, callee: ExprId, item: ItemKey, n: usize) -> Result<&'x [u32], BuildError> {
        let adts: &'x dyn Adts = self.adts;
        let listed = adts.legacy_const_generics(item);
        if listed.is_empty() {
            return Ok(&[]);
        }
        let Expr::Path(p) = self.expr(callee)? else { return Ok(&[]) };
        let path = *self.body.paths.get(p.0 as usize).ok_or(malformed("a callee's path past `paths`"))?;
        if path.anchor.is_some() || path.lang.is_some() || self.expr_def(callee) != Some(Def::Fn(item)) {
            return Ok(&[]);
        }
        let segs = self.body.segments.get(path.segments.range()).ok_or(malformed("a callee's path segments past `segments`"))?;
        match segs.last() {
            Some(last) if !last.has_args => {}
            _ => return Ok(&[]),
        }
        if listed.iter().any(|&i| i as usize >= n) {
            return Ok(&[]);
        }
        Ok(listed)
    }

    fn call(&mut self, e: ExprId) -> Result<(), BuildError> {
        // The arguments in order (a method's receiver first) and the callee instance: its item
        // and its call's arguments, grounded at this instance's.
        let mut list = guard(CapVec::new(), self.cap_alloc);
        // An overloaded call (`f(x)` through `Fn*`): its arguments are written apart already,
        // the fields of the trait method's tuple, so none is spread.
        let mut overloaded = false;
        let instance = match self.expr(e)? {
            Expr::Call { callee, args } => {
                let written = self.body.expr_lists.get(args.range()).ok_or(malformed("a call's arguments past `expr_lists`"))?;
                let t = self.adjusted_ty(callee)?;
                match self.node_at(callee, t)? {
                    PNode::FnDef(item, args) => {
                        // Only the value arguments: the listed ones were not evaluated (`expr`'s
                        // `Expr::Call` arm), they are in `args` as const generics.
                        let listed = self.legacy_listed(callee, item, written.len())?;
                        with alloc = self.cap_alloc {
                            list.0.extend_from_iter(written.iter().enumerate().filter(|&(k, _)| !listed.contains(&(k as u32))).map(|(_, &a)| a));
                        }
                        Instance { item, args }
                    }
                    PNode::FnPtr(sig_list, header) => {
                        with alloc = self.cap_alloc {
                            list.0.extend_from_slice(written);
                        }
                        let declared = if header.c_variadic {
                            let len = self.ground.view().list(sig_list).map_err(|_| malformed("a fn pointer past the ground table"))?.len();
                            Some(len.saturating_sub(1))
                        } else {
                            None
                        };
                        return self.call_pointer(e, &list.0, header.abi, declared);
                    }
                    // A closure called directly (closure.rs `push_closure_call`).
                    PNode::Closure { .. } if !self.through_fn_trait(e) => return self.closure_call(e, callee, written),
                    // The checker's `Fn*::call*` at `[callee's type, tuple of the arguments]`,
                    // the callee (adjusted: borrowed for `call` and `call_mut`) its `self`.
                    _ => {
                        overloaded = true;
                        with alloc = self.cap_alloc {
                            list.0.push(callee);
                        }
                        with alloc = self.cap_alloc {
                            list.0.extend_from_slice(written);
                        }
                        self.method_callee(e)?
                    }
                }
            }
            Expr::MethodCall { receiver, args, .. } => {
                with alloc = self.cap_alloc {
                    list.0.push(receiver);
                }
                with alloc = self.cap_alloc {
                    list.0.extend_from_slice(self.body.expr_lists.get(args.range()).ok_or(malformed("a call's arguments past `expr_lists`"))?);
                }
                self.method_callee(e)?
            }
            _ => return Err(malformed("a call task on another expression")),
        };
        if let Some((witness_val, slot)) = self.witness_call_slot(e, instance)? {
            return self.witness_call(e, instance, &list.0, witness_val, slot, overloaded);
        }
        if let Some(DynSlot { slot, by_value, .. }) = self.dyn_slot(e, instance)? {
            self.refuse_tracked_slot(e, instance)?;
            // A "rust-call" method called with its tuple written whole (`(**self).call_mut(args)`
            // in core's `impl FnMut<A> for &mut F` at `F = dyn FnMut(..)`): the slot's fn takes
            // the tuple's fields apart, as a direct call does (`spread_tuple`).
            let spread = !overloaded && self.adts.abi(instance.item) == Some(Abi::RustCall);
            return self.dyn_call(e, instance, &list.0, slot, spread, by_value);
        }
        let item = instance.item;
        if !self.witness_bounds_spec.0.is_empty()
            && let Some(builtin) = self.adts.witness_builtin(item)
            && self.witness_builtin_call(e, instance, &list.0, builtin)?
        {
            return Ok(());
        }
        // Direct call to `drop_glue::<T>` / `drop_in_place::<T>` when `!needs_drop::<T>()`:
        // elide statically (zero LIR call instructions, zero `built.refs` entries). The pointer
        // argument was already evaluated onto `self.vals` (preserving any side effects in the
        // pointer expression); pop it and yield `()`.
        if self.adts.lang_fn(DROP_FN) == Some(item)
            && list.0.len() == 1
            && self.checked.call_using_args_of(e).is_empty()
            && let Ok(&[g]) = self.ground.view().list(instance.args)
            && !self.needs_drop(g).map_err(|error| Self::ty_err(e, error))?
        {
            self.pop_val();
            self.push_val(V::None, None);
            return Ok(());
        }
        let abi = self.adts.abi(item).ok_or(BuildError::NoAbi { item })?;
        let n = list.0.len();
        let mut reprs = with alloc = self.cap_alloc {
            guard(CapVec::with_capacity(n), self.cap_alloc)
        };
        let mut passes = with alloc = self.cap_alloc {
            guard(CapVec::with_capacity(n), self.cap_alloc)
        };
        // A C-variadic callee: its declared count splits the arguments (walk/c_variadic.rs).
        let declared = self.adts.c_variadic(item).map(|d| d as usize);
        if declared.is_some() {
            Self::c_variadic_abi(e, abi, self.adts.nounwind(item))?;
        }
        for (k, &a) in list.0.iter().enumerate() {
            let t = self.adjusted_ty(a)?;
            let g = self.ground_ty(t).map_err(|error| Self::ty_err(a, error))?;
            let repr = self.repr_at(a, t)?;
            with alloc = self.cap_alloc {
                reprs.0.push(repr);
            }
            let pass = match declared {
                Some(d) if k >= d => self.unnamed_c_pass(a, g, repr)?,
                _ => self.pass(g, repr, abi, Some(item))?,
            };
            with alloc = self.cap_alloc {
                passes.0.push(pass);
            }
        }
        if abi == Abi::RustCall && !overloaded {
            self.spread_tuple(&mut reprs.0, &mut passes.0)?;
        }
        self.emit_call_using_args(e, item, abi, &mut reprs.0, &mut passes.0)?;
        let ty = self.expr_ty(e)?;
        let g = self.ground_ty(ty).map_err(|error| Self::ty_err(e, error))?;
        let rrepr = self.repr_at(e, ty)?;
        let rpass = self.pass(g, rrepr, abi, Some(item))?;
        self.call_instance(Some(e), instance, &reprs.0, &passes.0, declared, rrepr, rpass)?;
        if let PNode::Never = self.node_at(e, ty)? {
            self.pop_val();
            self.unreachable_of(TrapKind::AfterDivergingCall, Some(e));
            self.dead_block();
            self.push_val(V::None, None);
        }
        Ok(())
    }

    /// Emits any resolved trailing `using` capability arguments for call or dynamic call `e`
    /// onto `self.vals`, appending their representations and ABI passes to `reprs` and `passes`.
    fn emit_call_using_args(
        &mut self,
        e: ExprId,
        item: ItemKey,
        abi: Abi,
        reprs: &mut CapVec<Repr>,
        passes: &mut CapVec<Pass>,
    ) -> Result<(), BuildError> {
        let using_args_slice = self.checked.call_using_args_of(e);
        if using_args_slice.is_empty() {
            return Ok(());
        }
        let mut using_args = Vec::with_capacity_in(using_args_slice.len(), self.alloc);
        using_args.extend_from_slice(using_args_slice);
        for arg in using_args {
            match arg.pass {
                UsingPassMode::CopyLocal => {
                    if let Some(v) = self.pat_state.ssa_locals().get(arg.binding.ix()).copied().flatten() {
                        self.push_val(v, None);
                    } else if let Some((home, repr)) = self.pat_state.slots().get(arg.binding.ix()).copied().flatten() {
                        self.moved(e, arg.binding)?;
                        let at = self.home(home);
                        let v = self.load(repr, at);
                        self.push_val(v, None);
                    } else if self.is_outer_local(arg.binding)? && self.local_repr(arg.binding)? == Repr::None {
                        self.push_val(V::None, None);
                    } else {
                        return Err(malformed("a `using` capability local used before its binding"));
                    }
                }
                UsingPassMode::Borrow { .. } => {
                    if let Some((home, _)) = self.pat_state.slots().get(arg.binding.ix()).copied().flatten() {
                        let at = self.home(home);
                        let addr = self.address(at);
                        self.push_val(V::Scalar(addr), None);
                    } else if self.is_outer_local(arg.binding)? && self.local_repr(arg.binding)? == Repr::None {
                        let at = self.uncaptured_zst_place(arg.binding)?;
                        let addr = self.address(at);
                        self.push_val(V::Scalar(addr), None);
                    } else {
                        return Err(malformed("a borrowed `using` capability local without a stack slot"));
                    }
                }
                UsingPassMode::Reborrow { .. } => {
                    if let Some(v) = self.pat_state.ssa_locals().get(arg.binding.ix()).copied().flatten() {
                        self.push_val(v, None);
                    } else if let Some((home, repr)) = self.pat_state.slots().get(arg.binding.ix()).copied().flatten() {
                        let at = self.home(home);
                        let v = self.load(repr, at);
                        self.push_val(v, None);
                    } else {
                        return Err(malformed("a reborrowed `using` capability local used before its binding"));
                    }
                }
                UsingPassMode::Convert { fn_key, reborrow } => {
                    let binding_ty = self
                        .checked
                        .local_ty
                        .get(arg.binding.ix())
                        .copied()
                        .ok_or(malformed("a `using` capability local past `local_ty`"))?;
                    let g_binding = self.ground_ty(binding_ty).map_err(|error| Self::ty_err(e, error))?;
                    let g_provider = if reborrow {
                        match self.ground_node(g_binding).map_err(|error| Self::ty_err(e, error))? {
                            PNode::Ref(_, inner) => inner,
                            _ => return Err(malformed("a reborrowed `Provide` capability local that is not a reference")),
                        }
                    } else {
                        g_binding
                    };
                    if reborrow {
                        if let Some(v) = self.pat_state.ssa_locals().get(arg.binding.ix()).copied().flatten() {
                            self.push_val(v, None);
                        } else if let Some((home, repr)) = self.pat_state.slots().get(arg.binding.ix()).copied().flatten() {
                            let at = self.home(home);
                            let v = self.load(repr, at);
                            self.push_val(v, None);
                        } else {
                            return Err(malformed("a reborrowed `Provide` capability local used before its binding"));
                        }
                    } else if let Some((home, _)) = self.pat_state.slots().get(arg.binding.ix()).copied().flatten() {
                        let at = self.home(home);
                        let addr = self.address(at);
                        self.push_val(V::Scalar(addr), None);
                    } else if self.is_outer_local(arg.binding)? && self.local_repr(arg.binding)? == Repr::None {
                        let at = self.uncaptured_zst_place(arg.binding)?;
                        let addr = self.address(at);
                        self.push_val(V::Scalar(addr), None);
                    } else {
                        return Err(malformed("a `Provide` capability local without a stack slot"));
                    }
                    let g_target = self.ground_ty(arg.target_ty).map_err(|error| Self::ty_err(e, error))?;
                    let g_ref_provider = self
                        .ground
                        .intern(PNode::Ref(Mutbl::Not, g_provider))
                        .map_err(|_| malformed("the ground table is full"))?;
                    let arepr = self.repr(g_ref_provider).map_err(|error| Self::ty_err(e, error))?;
                    let rrepr = self.repr(g_target).map_err(|error| Self::ty_err(e, error))?;
                    let p_abi = self.adts.abi(fn_key).ok_or(BuildError::NoAbi { item: fn_key })?;
                    let apass = self.pass(g_ref_provider, arepr, p_abi, Some(fn_key))?;
                    let rpass = self.pass(g_target, rrepr, p_abi, Some(fn_key))?;
                    let p_args = self
                        .ground
                        .intern_list(&[g_provider, g_target])
                        .map_err(|_| malformed("the ground table is full"))?;
                    self.call_instance(
                        Some(e),
                        Instance { item: fn_key, args: p_args },
                        &[arepr],
                        &[apass],
                        None,
                        rrepr,
                        rpass,
                    )?;
                }
            }
            let g = self.ground_ty(arg.target_ty).map_err(|error| Self::ty_err(e, error))?;
            let repr = self.repr_at(e, arg.target_ty)?;
            with alloc = self.cap_alloc {
                reprs.push(repr);
                passes.push(self.pass(g, repr, abi, Some(item))?);
            }
        }
        Ok(())
    }

    /// The slot of `instance` when it is a dynamic call: a method of the object's principal or
    /// of a trait above it, with `Self` (its first argument) a trait object. The checker records
    /// no other mark (codegen.md, "Trait objects"). A trait implemented for a `dyn` type by an
    /// impl, or a generic fn at `T = dyn Tr`, has no slot there: an ordinary call.
    /// Returns `true` iff `param_index` has at least one active `*const PolyWitness` bound in
    /// this `build_witness_body` session.
    fn has_witness_bound_for(&self, param_index: u32) -> bool {
        self.witness_bounds_spec.0.iter().any(|b| b.param_index == param_index)
    }

    /// Returns the hidden `*const PolyWitness` SSA value for `param_index` in the current
    /// witness-parameterized body.
    fn witness_val_for_opt(&self, param_index: u32) -> Option<Value> {
        self.witness_params.0.iter().find(|&&(b, _)| b.param_index == param_index).map(|&(_, v)| v)
    }

    fn witness_val_for(&self, param_index: u32) -> Result<Value, BuildError> {
        self.witness_val_for_opt(param_index)
            .ok_or(malformed("a by-value witness parameter missing its hidden witness table"))
    }

    /// If `repr` is a Phase 3 by-value witness-erased generic parameter (`Shape::WitnessByVal`),
    /// returns its `param_index`.
    fn witness_byval_param(&self, repr: Repr) -> Option<u32> {
        let Repr::Agg(l) = repr else { return None };
        match self.layouts.0[l as usize].shape {
            Shape::WitnessByVal { param_index } => Some(param_index),
            _ => None,
        }
    }

    /// Interns a dynamic-size `Shape::WitnessByVal` layout row for ground type `g` and
    /// `param_index`.
    fn witness_byval_layout(&mut self, g: PTy, param_index: u32) -> u32 {
        if let Some(found) = self.find_layout(g) {
            return found;
        }
        let idx = self.layouts.0.len() as u32;
        with alloc = self.cap_alloc {
            self.layouts.0.push(Layout {
                id: LayoutId(u32::MAX),
                ty: g,
                size: 0,
                align: 0,
                leaves: u64::MAX,
                shape: Shape::WitnessByVal { param_index },
                needs_drop: true,
                placed: true,
                drop_fn: None,
                is_union: false,
            });
        }
        idx
    }

    fn dyn_alloc_witness(&mut self, repr: Repr) -> Result<Value, BuildError> {
        let (size, align) = self.runtime_size_align(repr).ok_or(malformed("a dynamic layout missing its witness"))?;
        Ok(self.b.dyn_alloca(size, align))
    }

    /// Resolves a trait method call inside a 1× witness-parameterized generic body (`build_witness_body`)
    /// to `(hidden_witness_ptr, vtable_slot)`. Returns `Ok(None)` for ordinary non-witness calls.
    fn witness_call_slot(&mut self, e: ExprId, instance: Instance) -> Result<Option<(Value, u32)>, BuildError> {
        if self.witness_params.0.is_empty() {
            return Ok(None);
        }
        let ungrounded_list = if let Some(at) = self.checked.callees.column::<0>().iter().position(|&x| x == e) {
            self.checked.callees.column::<2>()[at]
        } else if let Expr::Call { callee, .. } = self.expr(e)? {
            let t = self.adjusted_ty(callee)?;
            match self.types.node(t) {
                Ok(PNode::FnDef(_, generic)) => generic,
                _ => return Ok(None),
            }
        } else {
            return Ok(None);
        };
        let ungrounded = self
            .types
            .list(ungrounded_list)
            .map_err(|_| malformed("a witness call's generic arguments past the record's types"))?;
        let Some(&self_ty) = ungrounded.first() else {
            return Ok(None);
        };
        let Ok(PNode::Param(param_idx)) = self.types.node(self_ty) else {
            return Ok(None);
        };
        let mut grounded_tail = with alloc = self.cap_alloc {
            guard(CapVec::with_capacity(ungrounded.len().saturating_sub(1)), self.cap_alloc)
        };
        for &arg in ungrounded.iter().skip(1) {
            let g = self.ground_ty(arg).map_err(|error| Self::ty_err(e, error))?;
            with alloc = self.cap_alloc {
                grounded_tail.0.push(g);
            }
        }
        let adts = self.adts;
        for &(bound, witness_val) in self.witness_params.0.iter() {
            if bound.param_index != param_idx {
                continue;
            }
            let bound_args = self
                .ground
                .view()
                .list(bound.args)
                .map_err(|_| malformed("a poly-witness bound's arguments past the ground table"))?;
            if bound_args != grounded_tail.0.as_slice() {
                continue;
            }
            let shape = crate::vtable::Shape::of(bound.principal, |t| adts.object_trait(t), self.scratch)
                .map_err(|error| BuildError::Vtable { at: Some(e), error })?;
            if let Some((slot, false)) = shape.slot_info(instance.item) {
                return Ok(Some((witness_val, slot)));
            }
        }
        Ok(None)
    }

    /// Lowers a witness-table indirect trait method call inside a 1× witness-parameterized generic
    /// body: loads the concrete method fn pointer from `witness_val + 8 * (WITNESS_HEADER_WORDS + slot)`
    /// and invokes it via existing `Op::CallIndirect` (`emit_call(Callee::Pointer(f), ...)`).
    fn witness_call(
        &mut self,
        e: ExprId,
        instance: Instance,
        list: &[ExprId],
        witness_val: Value,
        slot: u32,
        overloaded: bool,
    ) -> Result<(), BuildError> {
        let item = instance.item;
        let abi = self.adts.abi(item).ok_or(BuildError::NoAbi { item })?;
        let n = list.len();
        let mut reprs = with alloc = self.cap_alloc {
            guard(CapVec::with_capacity(n), self.cap_alloc)
        };
        let mut passes = with alloc = self.cap_alloc {
            guard(CapVec::with_capacity(n), self.cap_alloc)
        };
        for &a in list.iter() {
            let t = self.adjusted_ty(a)?;
            let g = self.ground_ty(t).map_err(|error| Self::ty_err(a, error))?;
            let repr = self.repr_at(a, t)?;
            let pass = self.pass(g, repr, abi, Some(item))?;
            with alloc = self.cap_alloc {
                reprs.0.push(repr);
                passes.0.push(pass);
            }
        }
        if abi == Abi::RustCall && !overloaded {
            self.spread_tuple(&mut reprs.0, &mut passes.0)?;
        }
        self.emit_call_using_args(e, item, abi, &mut reprs.0, &mut passes.0)?;
        let ty = self.expr_ty(e)?;
        let g = self.ground_ty(ty).map_err(|error| Self::ty_err(e, error))?;
        let rrepr = self.repr_at(e, ty)?;
        let rpass = self.pass(g, rrepr, abi, Some(item))?;
        let off = crate::vtable::PolyWitness::method_offset(slot)?;
        let f = self.b.load(Ty::PTR, Flags::NONE, witness_val, off, MemAttrs::aligned(3));
        self.emit_call(Callee::Pointer(f), &reprs.0, &passes.0, rrepr, rpass)?;
        if let PNode::Never = self.node_at(e, ty)? {
            self.pop_val();
            self.unreachable_of(TrapKind::AfterDivergingCall, Some(e));
            self.dead_block();
            self.push_val(V::None, None);
        }
        Ok(())
    }

    fn dyn_slot(&mut self, e: ExprId, instance: Instance) -> Result<Option<DynSlot>, BuildError> {
        let view = self.ground.view();
        let Some(&self_ty) = view.list(instance.args).map_err(|_| malformed("a callee's arguments past the ground table"))?.first() else {
            return Ok(None);
        };
        if !matches!(self.ground_node(self_ty).map_err(|error| Self::ty_err(e, error))?, PNode::Dynamic(_)) {
            return Ok(None);
        }
        let Some((principal, _)) = self.principal(e, self_ty)? else {
            return Ok(None);
        };
        let adts = self.adts;
        let shape = crate::vtable::Shape::of(principal, |t| adts.object_trait(t), self.scratch)
            .map_err(|error| BuildError::Vtable { at: Some(e), error })?;
        if let Some((slot, by_value)) = shape.slot_info(instance.item) {
            return Ok(Some(DynSlot { principal, slot, by_value }));
        }
        // No slot. A method of a trait on the object's own tree (the principal or a supertrait)
        // with `Self` the object is still a dynamic call by the Reference ("Trait objects"; no
        // impl of such a trait for the object type can be written, E0371): built as a direct
        // call it would run the trait's default body, not the concrete type's. Such a method
        // has no slot when the world marks it not dispatchable (`where Self: Sized`, generic,
        // or a non-dispatchable `self` by value): refused by name. A method of another trait
        // (`impl Other for dyn Tr`) is an ordinary call.
        let traits = shape.prefix.iter().copied().chain(shape.words.iter().filter_map(|w| match *w {
            crate::vtable::Word::Super { trait_, .. } => Some(trait_),
            crate::vtable::Word::Method { .. } => None,
        }));
        for t in traits {
            let o = adts.object_trait(t).ok_or(BuildError::Vtable { at: Some(e), error: crate::vtable::VtableError::NoTrait(t) })?;
            if o.methods.iter().any(|m| m.item == instance.item) {
                return Err(unsupported(e, "a method of the object's own trait with no vtable slot (`self` by value, `where Self: Sized` or generic) called on a trait object"));
            }
        }
        Ok(None)
    }

    /// Dynamic call `e` of `instance` at vtable `slot` (codegen.md, "Trait objects"): the
    /// receiver, a wide pointer (or an unsized place `V::Unsized` when `by_value` is true, e.g.
    /// `Box<dyn FnOnce>::call_once`), is the `list.len()`-th value from the top; `f = load
    /// [vtable + 8 * (3 + slot)]`, then `f(data, args..)`. For `by_value`, the slot holds a
    /// `VTableShim` taking `data: *mut Self`, and the caller clears the owning `Box`'s `[Deref]`
    /// drop bit right before the call so the box's drop frees the allocation without
    /// double-dropping the consumed trait object. With `spread`, the last argument is a
    /// "rust-call" method's tuple written whole, passed as its fields.
    fn dyn_call(&mut self, e: ExprId, instance: Instance, list: &[ExprId], slot: u32, spread: bool, by_value: bool) -> Result<(), BuildError> {
        let item = instance.item;
        let abi = self.adts.abi(item).ok_or(BuildError::NoAbi { item })?;
        let n = list.len();
        let mut reprs = with alloc = self.cap_alloc {
            guard(CapVec::with_capacity(n), self.cap_alloc)
        };
        let mut passes = with alloc = self.cap_alloc {
            guard(CapVec::with_capacity(n), self.cap_alloc)
        };
        let mut wide = Repr::None;
        for (i, &a) in list.iter().enumerate() {
            if i == 0 && by_value {
                with alloc = self.cap_alloc {
                    reprs.0.push(Repr::Ptr);
                    passes.0.push(self.rust_pass(Repr::Ptr)?);
                }
                continue;
            }
            let t = self.adjusted_ty(a)?;
            let mut g = self.ground_ty(t).map_err(|error| Self::ty_err(a, error))?;
            if i == 0 {
                wide = self.repr_at(a, t)?;
                g = self.thin_receiver(a, g)?;
            }
            let repr = self.repr(g).map_err(|error| Self::ty_err(a, error))?;
            with alloc = self.cap_alloc {
                reprs.0.push(repr);
                passes.0.push(self.pass(g, repr, abi, Some(item))?);
            }
        }
        let ty = self.expr_ty(e)?;
        let g = self.ground_ty(ty).map_err(|error| Self::ty_err(e, error))?;
        let rrepr = self.repr_at(e, ty)?;
        let rpass = self.pass(g, rrepr, abi, Some(item))?;
        let at = self.vals.0.len().checked_sub(n).ok_or(malformed("a dynamic call's receiver missing from the value stack (a build bug)"))?;
        if spread {
            if n < 2 {
                return Err(malformed("a \"rust-call\" method of a trait object called without its tuple of arguments"));
            }
            self.spread_tuple(&mut reprs.0, &mut passes.0)?;
        }
        let recv_slot = self.vals.0.get_mut(at).ok_or(malformed("a dynamic call's receiver missing from the value stack (a build bug)"))?;
        let v = core::mem::replace(recv_slot, V::None);
        let (data, vt) = if by_value {
            let V::Unsized(p, off) = v else {
                return Err(malformed("a by-value dynamic call's receiver is not an unsized place"));
            };
            let data = self.load(Repr::Ptr, (p, off));
            let data = self.scalar(data, Ty::PTR)?;
            let vt = self.load(Repr::Ptr, (p, off + 8));
            let vt = self.scalar(vt, Ty::PTR)?;
            if let Some(slot) = self.vals.0.get_mut(at) {
                *slot = V::Scalar(data);
            }
            // Clear the owning `Box`'s `[Deref]` bit right before entering the call so an unwind
            // in an earlier argument still drops `*self`, while normal return or unwind inside
            // the call frees the box without running `dyn_glue` on the moved-out object.
            let recv_expr = *list.first().ok_or(malformed("a by-value dynamic call without a receiver expression"))?;
            self.move_unsized_box_contents(recv_expr)?;
            (data, vt)
        } else {
            let place = self.place(v, wide)?;
            let data = self.load(Repr::Ptr, place);
            let data = self.scalar(data, Ty::PTR)?;
            let vt = self.load(Repr::Ptr, (place.0, place.1 + 8));
            let vt = self.scalar(vt, Ty::PTR)?;
            let r0 = *reprs.0.first().ok_or(malformed("a dynamic call without a receiver representation"))?;
            let recv_val = match r0 {
                Repr::Ptr => V::Scalar(data),
                Repr::Agg(_) => {
                    let to = self.temp(r0);
                    self.b.store(Flags::NONE, data, to.0, to.1, MemAttrs::aligned(3));
                    V::Place(to.0, to.1)
                }
                _ => return Err(malformed("a thin receiver held as other than a pointer or an aggregate")),
            };
            if let Some(slot) = self.vals.0.get_mut(at) {
                *slot = recv_val;
            }
            (data, vt)
        };
        let _ = data;
        // G5: Thread any resolved `using` capability arguments through the `dyn Trait` vtable call.
        self.emit_call_using_args(e, item, abi, &mut reprs.0, &mut passes.0)?;
        let off = 8 * (crate::vtable::HEADER_WORDS + slot);
        let off = i32::try_from(off).map_err(|_| malformed("a vtable slot past 2^31 bytes"))?;
        let f = self.b.load(Ty::PTR, Flags::NONE, vt, off, MemAttrs::aligned(3));
        self.emit_call(Callee::Pointer(f), &reprs.0, &passes.0, rrepr, rpass)?;
        if let PNode::Never = self.node_at(e, ty)? {
            self.pop_val();
            self.unreachable_of(TrapKind::AfterDivergingCall, Some(e));
            self.dead_block();
            self.push_val(V::None, None);
        }
        Ok(())
    }

    /// The thin ABI type of a dynamic receiver. A transparent receiver such as
    /// `Pin<&mut Self>` inherits its pointer field before metadata is removed.
    fn thin_receiver(&mut self, a: ExprId, g: PTy) -> Result<PTy, BuildError> {
        let full = |_| malformed("the ground table is full");
        let unit = self.ground.intern(PNode::Tuple(List::EMPTY)).map_err(full)?;
        let id = self.ls_of(g).map_err(|error| Self::ty_err(a, error))?;
        let g = self.ls.get(id).call_ty;
        let node = match self.ground_node(g).map_err(|error| Self::ty_err(a, error))? {
            PNode::Ref(m, _) => PNode::Ref(m, unit),
            PNode::Ptr(m, _) => PNode::Ptr(m, unit),
            PNode::Adt(k, l) if self.adts.lang_adt(LangItem::OwnedBox) == Some(k) => {
                let view = self.ground.view();
                let mut args = guard(CapVec::new(), self.cap_alloc);
                for &t in view.list(l).map_err(|_| malformed("a type's arguments past the ground table"))? {
                    with alloc = self.cap_alloc {
                        args.0.push(match view.node(t) {
                            Ok(PNode::Dynamic(_)) => unit,
                            _ => t,
                        });
                    }
                }
                PNode::Adt(k, self.ground.intern_list(&args.0).map_err(full)?)
            }
            _ => return Err(unsupported(a, "a dynamic receiver whose ABI field is neither a pointer nor the owned box")),
        };
        self.ground.intern(node).map_err(full)
    }

    /// The declared C parameters use `pass`. The ellipsis requires a promoted
    /// scalar, including one stored at offset zero in a transparent argument.
    fn unnamed_c_pass(&mut self, e: ExprId, ty: PTy, repr: Repr) -> Result<Pass, BuildError> {
        if let Repr::Agg(_) = repr {
            let id = self.ls_of(ty).map_err(|error| Self::ty_err(e, error))?;
            let base = self.ls.get(id).call_ty;
            if base != ty {
                let inner = self.repr(base).map_err(|error| Self::ty_err(e, error))?;
                let Pass::Scalar { ty, ext, .. } = Self::vararg_pass(e, inner)? else {
                    return Err(malformed("a promoted C variable argument without a scalar pass"));
                };
                return Ok(Pass::Scalar { ty, ext, agg: true });
            }
        }
        Self::vararg_pass(e, repr)
    }

    /// Call `e` through a fn pointer of ABI `abi`: the pointer under the arguments `list` on
    /// the stack; the signature lowered from the arguments' and the result's types, by the
    /// pointer's ABI (lib.rs, "Fn pointers"). AAPCS64 HFA arguments (`1..=4` `f32`/`f64` lanes,
    /// `<= 8` total FP registers) are flattened into consecutive scalar float LIR operands so they
    /// land directly in `s0..s7` / `d0..d7`.
    fn call_pointer(&mut self, e: ExprId, list: &[ExprId], raw_abi: blaze_typeck::Abi, declared: Option<usize>) -> Result<(), BuildError> {
        let abi = pointer_abi(raw_abi).ok_or_else(|| unsupported(e, "a fn pointer outside the Rust, rust-call and C-family calling conventions"))?;
        let nounwind = matches!(raw_abi, blaze_typeck::Abi::C | blaze_typeck::Abi::System);
        if declared.is_some() {
            Self::c_variadic_abi(e, abi, Some(nounwind))?;
        }
        let n = list.len();
        let mut reprs = with alloc = self.cap_alloc {
            guard(CapVec::with_capacity(n), self.cap_alloc)
        };
        let mut wpasses = with alloc = self.cap_alloc {
            guard(CapVec::with_capacity(n), self.cap_alloc)
        };
        let mut has_hfa = false;
        let mut nsrn = 0u8;
        for (i, &a) in list.iter().enumerate() {
            let t = self.adjusted_ty(a)?;
            let g = self.ground_ty(t).map_err(|error| Self::ty_err(a, error))?;
            let repr = self.repr_at(a, t)?;
            with alloc = self.cap_alloc {
                reprs.0.push(repr);
            }
            let wp = if declared.is_some_and(|d| i >= d) {
                WalkPass::Plain(Self::vararg_pass(a, repr)?)
            } else {
                self.pass_with_hfa(g, repr, abi, None)?
            };
            match wp {
                WalkPass::Plain(Pass::Scalar { ty: Ty::F16 | Ty::F32 | Ty::F64 | Ty::F128, .. }) => {
                    if declared.is_none_or(|d| i < d) {
                        nsrn = nsrn.saturating_add(1).min(8);
                    }
                }
                WalkPass::Plain(_) => {}
                WalkPass::Hfa { count, .. } => {
                    if nsrn.saturating_add(count) > 8 {
                        return Err(BuildError::CAbi {
                            item: None,
                            why: "a homogeneous float aggregate past the 8 floating-point argument registers (d0..d7 / s0..s7)",
                        });
                    }
                    nsrn += count;
                    has_hfa = true;
                }
            }
            with alloc = self.cap_alloc {
                wpasses.0.push(wp);
            }
        }
        let ty = self.expr_ty(e)?;
        let g = self.ground_ty(ty).map_err(|error| Self::ty_err(e, error))?;
        let rrepr = self.repr_at(e, ty)?;
        let rpass = match self.pass_with_hfa(g, rrepr, abi, None)? {
            WalkPass::Plain(p) => p,
            WalkPass::Hfa { ty, count } => Pass::Hfa { ty, count },
        };
        if !has_hfa {
            let mut passes = with alloc = self.cap_alloc {
                guard(CapVec::with_capacity(wpasses.0.len()), self.cap_alloc)
            };
            for wp in wpasses.0.iter().copied() {
                if let WalkPass::Plain(p) = wp {
                    with alloc = self.cap_alloc {
                        passes.0.push(p);
                    }
                }
            }
            if abi == Abi::RustCall {
                self.spread_tuple(&mut reprs.0, &mut passes.0)?;
            }
            // The pointer is under the arguments: taken out, so the arguments are the top ones.
            let at = self.vals.0.len().checked_sub(reprs.0.len() + 1).ok_or(malformed("a call's pointer missing from the value stack (a build bug)"))?;
            let p = self.remove_val(at);
            let p = self.scalar(p, Ty::PTR)?;
            self.emit_call_from(Callee::Pointer(p), &reprs.0, &passes.0, declared, nounwind, rrepr, rpass)?;
        } else {
            // Flatten HFA arguments into `1..=4` consecutive scalar float loads on `self.vals`
            // so `emit_call_from` assigns them to the exact AAPCS64 `s0..s7` / `d0..d7` lanes.
            let ptr_at = self.vals.0.len().checked_sub(n + 1).ok_or(malformed("a call's pointer missing from the value stack (a build bug)"))?;
            let base = ptr_at + 1;
            let mut raw_vals = with alloc = self.cap_alloc {
                guard(CapVec::with_capacity(n), self.cap_alloc)
            };
            let arg_slice = self.vals.0.get(base..).ok_or(malformed("a call's arguments missing from the value stack (a build bug)"))?;
            with alloc = self.cap_alloc {
                raw_vals.0.extend_from_slice(arg_slice);
            }
            self.truncate_vals(base);
            let p = self.pop_val();
            let p = self.scalar(p, Ty::PTR)?;
            let mut flat_reprs = with alloc = self.cap_alloc {
                guard(CapVec::with_capacity(n + 4), self.cap_alloc)
            };
            let mut flat_passes = with alloc = self.cap_alloc {
                guard(CapVec::with_capacity(n + 4), self.cap_alloc)
            };
            let mut flat_declared = declared;
            for (i, ((v, repr), wp)) in raw_vals.0.iter().copied().zip(reprs.0.iter().copied()).zip(wpasses.0.iter().copied()).enumerate() {
                match wp {
                    WalkPass::Plain(pass) => {
                        self.push_val(v, None);
                        with alloc = self.cap_alloc {
                            flat_reprs.0.push(repr);
                            flat_passes.0.push(pass);
                        }
                    }
                    WalkPass::Hfa { ty, count } => {
                        if let Some(d) = flat_declared.as_mut()
                            && declared.is_some_and(|orig| i < orig)
                        {
                            *d += usize::from(count).saturating_sub(1);
                        }
                        let at = self.place(v, repr)?;
                        let align = self.size_align(repr).1;
                        let (stride, elem_align) = if ty.0 == Ty::F32.0 { (4i32, 2u8) } else { (8i32, 3u8) };
                        let lane_align = align.min(elem_align);
                        for k in 0..count {
                            let lane = self.b.load(ty, Flags::NONE, at.0, at.1 + i32::from(k) * stride, MemAttrs::aligned(lane_align));
                            self.push_val(V::Scalar(lane), None);
                            with alloc = self.cap_alloc {
                                flat_reprs.0.push(Repr::Float(ty));
                                flat_passes.0.push(Pass::Scalar { ty, ext: Ext::None, agg: false });
                            }
                        }
                        if let Some(slot) = self.whole_slot(at) {
                            self.end_temp_slot(slot);
                        }
                    }
                }
            }
            self.emit_call_from(Callee::Pointer(p), &flat_reprs.0, &flat_passes.0, flat_declared, nounwind, rrepr, rpass)?;
        }
        if let PNode::Never = self.node_at(e, ty)? {
            self.pop_val();
            self.unreachable_of(TrapKind::AfterDivergingCall, Some(e));
            self.dead_block();
            self.push_val(V::None, None);
        }
        Ok(())
    }

    /// The method that method call `e` calls, as the check resolved it, its arguments grounded at
    /// this instance's.
    fn method_callee(&mut self, e: ExprId) -> Result<Instance, BuildError> {
        let at = self.checked.callees.column::<0>().iter().position(|&x| x == e).ok_or(malformed("a method call with no callee in the record"))?;
        let item = self.checked.callees.column::<1>()[at];
        let generic = self.checked.callees.column::<2>()[at];
        let tys = self.types.list(generic).map_err(|_| malformed("a callee's arguments past the record's types"))?;
        let mut grounded = with alloc = self.cap_alloc {
            guard(CapVec::with_capacity(tys.len()), self.cap_alloc)
        };
        for &t in tys {
            with alloc = self.cap_alloc {
                grounded.0.push(self.ground_ty(t).map_err(|error| Self::ty_err(e, error))?);
            }
        }
        let args = self.ground.intern_list(&grounded.0).map_err(|_| malformed("the ground table is full"))?;
        Ok(Instance { item, args })
    }

    // Match.

    /// The values pattern `p` matches, into `out`; `true` when it matches every value. Over an
    /// enum of layout `of_enum`, a variant is its discriminant, as `read_discriminant` reads it.
    fn pat_values(&mut self, p: PatId, width: u32, of_enum: Option<LayoutId>, out: &mut Vec<u128, A>) -> Result<bool, BuildError> {
        let refuse = |what| BuildError::UnsupportedPat { pat: p, what };
        let one = |w: &mut Self, alt: PatId, out: &mut Vec<u128, A>| -> Result<bool, BuildError> {
            match w.pat(alt)? {
                Pat::Wild => Ok(true),
                Pat::Lit(Lit::Bool(b)) => {
                    out.push(u128::from(b));
                    Ok(false)
                }
                Pat::Lit(Lit::Int(_) | Lit::Char) | Pat::NegLit(Lit::Int(_)) => {
                    let v = w.adts.int_pat(w.body.owner, alt).ok_or(BuildError::NoPatValue { pat: alt })?;
                    if mask(v, width) != v {
                        return Err(BuildError::UnsupportedPat { pat: alt, what: "an integer literal past its type's width" });
                    }
                    let v = match w.pat(alt)? {
                        Pat::NegLit(_) => mask(0u128.wrapping_sub(v), width),
                        _ => v,
                    };
                    out.push(v);
                    Ok(false)
                }
                // A variant: its discriminant (lib.rs, "Enums").
                Pat::TupleStruct { .. } | Pat::Path(_) | Pat::Struct { .. } => {
                    let v = Self::def_variant(w.pat_def(alt)).ok_or(BuildError::UnsupportedPat {
                        pat: alt,
                        what: "a path pattern to other than a struct or a variant (a const)",
                    })?;
                    let id = of_enum.ok_or(BuildError::UnsupportedPat { pat: alt, what: "a variant pattern over other than an enum" })?;
                    out.push(w.discriminant_case(id, v)?);
                    Ok(false)
                }
                _ => Err(BuildError::UnsupportedPat {
                    pat: alt,
                    what: "a pattern other than a literal, a variant, a binding or `_`",
                }),
            }
        };
        match self.pat(p)? {
            Pat::Bind { ann, sub: None, .. } if ann.by_ref.is_none() => Ok(true),
            Pat::Bind { .. } => Err(refuse("a `ref` binding or a binding with a subpattern")),
            Pat::Or { alts } => {
                let list = self.body.pat_lists.get(alts.range()).ok_or(malformed("an or-pattern past `pat_lists`"))?;
                let mut always = false;
                for &alt in list {
                    always |= one(self, alt, out)?;
                }
                Ok(always)
            }
            _ => one(self, p, out),
        }
    }

    /// Binds the fields of variant pattern `p` (`V(a, b)`, `V { x, .. }`) from the enum of layout
    /// `l` at `at`, each by copy. Its subpatterns must be irrefutable (`bind_value` refuses the
    /// rest by name). A field that needs drop is moved out by a binding (its `field_bit` in
    /// the result) and left in place by `_`; nothing deeper is built.
    /// `own`: each by-value binding joins the drop scope here; else the caller owns them
    /// (a guarded arm, once its guard passed: walk/moves.rs `Pending`).
    fn bind_variant(&mut self, p: PatId, at: (Value, i32), l: u32, by_ref: bool, own: bool) -> Result<moves::FieldBits, BuildError> {
        let variant = Self::def_variant(self.pat_def(p)).ok_or(malformed("a variant pattern the check did not resolve"))?;
        let (first, len, tag) = self.variant_rows(l, variant)?;
        let n = len as usize;
        // (field row, subpattern) pairs.
        let mut binds = guard(CapVec::new(), self.cap_alloc);
        let mut moved = moves::FieldBits::EMPTY;
        match self.pat(p)? {
            Pat::TupleStruct { elems, rest, .. } => {
                let subs = self.body.pat_lists.get(elems.range()).ok_or(malformed("a pattern's elements past `pat_lists`"))?;
                let fits = match rest {
                    Some(_) => subs.len() <= n,
                    None => subs.len() == n,
                };
                if !fits {
                    return Err(malformed("a variant pattern of another arity than its variant"));
                }
                for (j, &sub) in subs.iter().enumerate() {
                    let k = match rest {
                        Some(r) if j >= r as usize => n - (subs.len() - j),
                        _ => j,
                    };
                    with alloc = self.cap_alloc {
                        binds.0.push((first as usize + k, sub));
                    }
                }
            }
            Pat::Struct { fields, .. } => {
                let fps = self.body.field_pats.get(fields.range()).ok_or(malformed("a struct pattern's fields past `field_pats`"))?;
                for fp in fps {
                    let row = (first..first + len)
                        .find(|&i| self.layout_fields.0[i as usize].0 == fp.name)
                        .ok_or(malformed("a struct pattern naming a field its variant lacks"))?;
                    with alloc = self.cap_alloc {
                        binds.0.push((row as usize, fp.pat));
                    }
                }
            }
            _ => return Err(malformed("a variant's fields bound from a pattern of another kind")),
        }
        for &(row, sub) in binds.0.iter() {
            let (_, off, repr) = self.layout_fields.0[row];
            let part = (at.0, at.1 + off as i32);
            let explicit_ref = match self.pat(sub)? {
                Pat::Bind { ann, .. } if self.tbi_field(tag, variant, repr) => ann.by_ref,
                _ => None,
            };
            if by_ref || explicit_ref.is_some() {
                // Through a reference: a binding is `&field` (its address), `_` reads nothing.
                match self.pat(sub)? {
                    Pat::Wild => {}
                    Pat::Bind { sub: None, .. } => {
                        let part = if self.tbi_field(tag, variant, repr) {
                            if explicit_ref == Some(Mutbl::Mut) {
                                return Err(BuildError::UnsupportedPat { pat: sub, what: "a mutable borrow of a TBI enum payload" });
                            }
                            self.canonical_tbi_field(repr, part)
                        } else {
                            part
                        };
                        let a = self.address(part);
                        self.bind_value(sub, V::Scalar(a))?;
                    }
                    _ => {
                        return Err(BuildError::UnsupportedPat {
                            pat: sub,
                            what: "a pattern other than a binding or `_` inside a variant matched through a reference",
                        });
                    }
                }
                continue;
            }
            if self.repr_needs_drop(repr) {
                match self.pat(sub)? {
                    // Left in place: the scrutinee's owner drops it.
                    Pat::Wild => continue,
                    Pat::Bind { ann, sub: None, .. } if ann.by_ref.is_none() => {
                        let bit = self.field_bit(l, variant, row as u32 - first)?.ok_or(BuildError::UnsupportedPat {
                            pat: sub,
                            what: "a move out of a field past an enum variant's 256th (its field flags are 256 bits)",
                        })?;
                        moved.set(bit);
                    }
                    _ => {
                        return Err(BuildError::UnsupportedPat {
                            pat: sub,
                            what: "a pattern other than a binding or `_` over a field that needs drop, in a `match` by value (a move path deeper than one field)",
                        });
                    }
                }
            }
            let v = self.load_variant_field(tag, variant, repr, part);
            // The field's own type: a subpattern that peels a reference field
            // (`Some(Foo { a })` over `Option<&Foo>`) is recorded at the peeled one.
            let g = self.layout_field_tys.0[row];
            self.bind_value_of(sub, v, g)?;
            if own {
                self.own_pat(sub)?;
            }
        }
        Ok(moved)
    }

    fn match_dispatch(&mut self, e: ExprId, no_read: bool) -> Result<(), BuildError> {
        let Expr::Match { scrutinee, arms } = self.expr(e)? else { return Err(malformed("a match task on another expression")) };
        let mut s = self.pop()?;
        if no_read {
            return self.match_tested_no_read(e, scrutinee, arms);
        }
        // An unsized scrutinee's place (`match *w`, pushed as a place by `Expr::Match`) has no
        // repr of its own: it is tested in place by its ground type (`tested_place` takes a
        // `V::Unsized` as the wide pointer's memory, walk/matches.rs reads a slice's elements
        // and length through it), never held as a value.
        if let V::Unsized(..) = s {
            return self.match_tested(e, scrutinee, arms, s, Repr::None);
        }
        if self.try_match_whole_bind(e, scrutinee, arms, s)? {
            return Ok(());
        }
        let mut srepr = self.adjusted_repr(scrutinee)?;
        // A place behind a pointer that needs drop, matched in place (`Expr::Match` pushed its
        // place): by tests, whose bindings refuse a move out with no owner (walk/moves.rs
        // `scrutinee_in_place`); the switch below would own it as a temporary.
        // A field of an owned local that needs drop alike: the match by tests owns it by the
        // local's field flags (walk/moves.rs `own_scrutinee`); the switch would not.
        if !self.switch_takes(scrutinee, arms, srepr)?
            || self.scrutinee_in_place(scrutinee)?
            || self.owned_field_scrutinee(scrutinee)?.is_some()
        {
            return self.match_tested(e, scrutinee, arms, s, srepr);
        }
        // A reference to an enum, matched by variant patterns: the default binding mode (the
        // reference, "Binding modes"): the references are followed to the enum's place.
        let mut by_ref: Option<Value> = None;
        // The enum's ground type when the references were followed to it.
        let mut pointee: Option<PTy> = None;
        let mut owner = Owner::None;
        if srepr == Repr::Ptr {
            let t = self.adjusted_ty(scrutinee)?;
            let mut g = self.ground_ty(t).map_err(|error| Self::ty_err(scrutinee, error))?;
            let mut depth = 0u32;
            while let PNode::Ref(_, inner) = self.ground_node(g).map_err(|error| Self::ty_err(scrutinee, error))? {
                g = inner;
                depth += 1;
            }
            let list = self.body.arms.get(arms.range()).ok_or(malformed("a match's arms past `arms`"))?;
            let mut variant_pats = false;
            for arm in list.iter() {
                match self.pat(arm.pat)? {
                    Pat::Ref { .. } => {
                        return Err(BuildError::UnsupportedPat { pat: arm.pat, what: "a `&` pattern in a match on a reference" });
                    }
                    Pat::TupleStruct { .. } | Pat::Struct { .. } | Pat::Path(..) | Pat::Or { .. } => variant_pats = true,
                    _ => {}
                }
            }
            let is_enum = match self.ground_node(g).map_err(|error| Self::ty_err(scrutinee, error))? {
                PNode::Adt(..) => true,
                PNode::Union(l) => l.len != 1,
                _ => false,
            } && self.is_agg(g).map_err(|error| Self::ty_err(scrutinee, error))?;
            if variant_pats && depth > 0 && is_enum {
                let raw = self.scalar(s, Ty::PTR)?;
                let mut p = raw;
                for _ in 1..depth {
                    p = self.b.load(Ty::PTR, Flags::NONE, p, 0, MemAttrs::aligned(3));
                }
                srepr = self.repr(g).map_err(|error| Self::ty_err(scrutinee, error))?;
                s = V::Place(p, 0);
                by_ref = Some(raw);
                pointee = Some(g);
            }
        }
        // An enum's walk row, a zero-sized one's too (no place, a constant discriminant): by
        // value, or through references (`match self` in a derived `Debug` of `enum E { A }`).
        let enum_row = match srepr {
            Repr::Agg(l) => Some(l),
            Repr::None => {
                let g = match pointee {
                    Some(g) => g,
                    None => {
                        let t = self.adjusted_ty(scrutinee)?;
                        self.ground_ty(t).map_err(|error| Self::ty_err(scrutinee, error))?
                    }
                };
                match self.ground_node(g).map_err(|error| Self::ty_err(scrutinee, error))? {
                    PNode::Adt(..) => Some(self.layout(g).map_err(|error| Self::ty_err(scrutinee, error))?),
                    PNode::Union(l) if l.len != 1 => Some(self.layout(g).map_err(|error| Self::ty_err(scrutinee, error))?),
                    _ => None,
                }
            }
            _ => None,
        }
        .filter(|&l| matches!(self.layouts.0[l as usize].shape, Shape::Enum { .. }));
        let (x, width, of_enum) = match (srepr, enum_row) {
            (Repr::Int { ty, .. }, _) => (self.scalar(s, ty)?, ty.bits(PTR_BITS), None),
            (Repr::Bool, _) => (self.scalar(s, Ty::I8)?, 8, None),
            // An enum: its discriminant, decoded once from the tag by `ls`'s encoding, as an
            // `i64` (lib.rs, "Enums").
            (_, Some(l)) => {
                let Shape::Enum { id, .. } = self.layouts.0[l as usize].shape else {
                    return Err(malformed("an enum's layout changed shape"));
                };
                // By value, what no arm moves is dropped at the scrutinee's end: a local's
                // field flags, or a temporary's rest per arm (codegen.md, "A `match` by value
                // on an enum that needs drop"); through a reference nothing moves.
                if self.layouts.0[l as usize].needs_drop && by_ref.is_none() {
                    owner = match self.local_of(scrutinee)? {
                        // As `Expr::Match` evaluated it: in place.
                        Some(p) if self.local_drops(p) && self.adjust_rows(scrutinee).is_empty() => Owner::Local(p),
                        // A temporary: held in its temporary scope like every temporary
                        // (walk/temps.rs `hold_temp`, as `Held::Moved` with its word: "The
                        // scrutinee of a `match` expression is not a temporary scope"), wherever
                        // the match stands (a statement, or inside a larger expression such as
                        // `a()?.b()?`), and dropped at that scope's end minus what an arm moved.
                        // One drop point for every temporary: the match by tests owns it.
                        _ => return self.match_tested(e, scrutinee, arms, s, srepr),
                    };
                }
                let at = match srepr {
                    Repr::Agg(_) => self.place(s, srepr)?,
                    // Zero-sized: nothing is read through the place.
                    _ => (self.b.uninit(Ty::PTR), 0),
                };
                let d = self.read_discriminant(id, at)?;
                (d, 64, Some((at, l, id)))
            }
            _ => return Err(unsupported(e, "a match on other than an integer, a bool or an enum")),
        };
        let list = self.body.arms.get(arms.range()).ok_or(malformed("a match's arms past `arms`"))?;
        let repr = self.expr_repr(e)?;
        let guarded = list.iter().any(|a| a.guard.is_some());
        let first = self.arm_blocks.0.len() as u32;
        for _ in 0..=list.len() {
            let block = self.create();
            with alloc = self.cap_alloc {
                self.arm_blocks.0.push(block);
            }
        }
        let join = self.create();
        let n = list.len() as u32;
        if guarded {
            let to = self.arm_blocks.0[first as usize];
            self.jump(to, &[]);
        } else {
            let mut values = Vec::new_in(self.alloc);
            let mut cases = guard(CapVec::new(), self.cap_alloc);
            let mut default = self.arm_blocks.0[(first + n) as usize];
            for (i, arm) in list.iter().enumerate() {
                values.clear();
                let always = self.pat_values(arm.pat, width, of_enum.map(|o| o.2), &mut values)?;
                let block = self.arm_blocks.0[first as usize + i];
                for &v in values.iter() {
                    if !cases.0.iter().any(|&(c, _)| c == v) {
                        with alloc = self.cap_alloc {
                            cases.0.push((v, block));
                        }
                    }
                }
                if always {
                    default = block;
                    break;
                }
            }
            self.switch(x, default, &cases.0);
        }
        let res = self.join_slot(repr);
        with alloc = self.cap_alloc {
            self.matches.0.push(MatchState { expr: e, scrutinee: x, width, of_enum, join, repr, res, first, arms: n, guarded, by_ref, owner, tested: None });
        }
        self.du_match_enter();
        let m = (self.matches.0.len() - 1) as u32;
        with alloc = self.cap_alloc {
            self.work.0.push(Task::MatchEnd);
        }
        for i in (0..n).rev() {
            with alloc = self.cap_alloc {
                self.work.0.push(Task::Arm { m, i });
            }
        }
        Ok(())
    }

    fn arm(&mut self, m: u32, i: u32) -> Result<(), BuildError> {
        if let Some(&top) = self.match_du.0.last() {
            self.du_restore(top.entry);
        }
        let st = self.matches.0[m as usize];
        let Expr::Match { arms, .. } = self.expr(st.expr)? else { return Err(malformed("a match's state on another expression")) };
        let arm = *self.body.arms.get(arms.range()).and_then(|l| l.get(i as usize)).ok_or(malformed("an arm past `arms`"))?;
        let block = self.arm_blocks.0[(st.first + i) as usize];
        let next = self.arm_blocks.0[(st.first + i + 1) as usize];
        if let Some(at) = st.tested {
            return self.arm_tested(m, i, arm, at, block, next);
        }
        self.begin(block);
        if st.guarded {
            let mut values = Vec::new_in(self.alloc);
            let always = self.pat_values(arm.pat, st.width, st.of_enum.map(|o| o.2), &mut values)?;
            if !always {
                let ty = Ty::int(st.width).ok_or(malformed("a scrutinee of no integer width"))?;
                let mut c = None;
                for &v in values.iter() {
                    let k = self.b.iconst(ty, v);
                    let hit = self.b.icmp(IntCond::Eq, st.scrutinee, k);
                    c = Some(match c {
                        Some(prev) => self.b.binary(Op::Or, Flags::NONE, prev, hit),
                        None => hit,
                    });
                }
                let c = c.ok_or(malformed("an or-pattern of no alternatives"))?;
                let pass = self.create();
                self.br(c, (pass, &[]), (next, &[]));
                self.begin(pass);
            }
        }
        // The arm's drop scope: its bindings drop at its end. (A temporary scrutinee that needs
        // drop is never the switch's: the match by tests holds it in its temporary scope.)
        with alloc = self.cap_alloc {
            self.scope_marks.0.push(self.scope_pats.0.len() as u32);
        }
        let mut whole = false;
        // A guarded arm's bindings are stored before its guard, which reads them, but own
        // their parts and take them from the scrutinee only once it passed (walk/moves.rs
        // `Pending`, applied by `Task::ArmMoves`): a false guard leaves the scrutinee whole.
        let hold = arm.guard.is_some();
        let from = self.pending_mark();
        match (self.pat(arm.pat)?, st.of_enum) {
            (Pat::Bind { .. }, None) => self.bind_value(arm.pat, V::Scalar(st.scrutinee))?,
            (Pat::Bind { .. }, Some((at, _, _))) => {
                // Top-level identifier bindings do not peel references (Reference, "Binding
                // modes"): in a match on `&E` / `&mut E` / `&&E`, `existing => ..` binds the
                // original reference scalar, not the dereferenced enum place.
                let bound = match st.by_ref {
                    Some(ptr) => V::Scalar(ptr),
                    None => V::Place(at.0, at.1),
                };
                self.bind_value(arm.pat, bound)?;
                if st.owner != Owner::None {
                    self.arm_effect(moves::Pending::OwnPat(arm.pat), hold)?;
                    whole = true;
                }
            }
            (Pat::TupleStruct { .. } | Pat::Struct { .. }, Some((at, l, _))) => {
                let moved = self.bind_variant(arm.pat, at, l, st.by_ref.is_some(), !hold)?;
                if hold && st.by_ref.is_none() {
                    self.arm_effect(moves::Pending::OwnPat(arm.pat), true)?;
                }
                if !moved.is_empty() {
                    let _variant = Self::def_variant(self.pat_def(arm.pat)).ok_or(malformed("a variant pattern the check did not resolve"))?;
                    if self.layouts.0[l as usize].drop_fn.is_some() {
                        return Err(BuildError::UnsupportedPat {
                            pat: arm.pat,
                            what: "a move out of an enum that implements `Drop` (E0509)",
                        });
                    }
                    match st.owner {
                        Owner::Local(x) => {
                            let slot = self
                                .field_mask(x)
                                .ok_or(malformed("a match moving fields out of a local without field flags"))?;
                            self.arm_effect(moves::Pending::Clear { mask: slot, bits: moved }, hold)?;
                        }
                        Owner::Temp | Owner::None => return Err(malformed("a field that needs drop moved out of a scrutinee the switch does not own")),
                    }
                }
            }
            (Pat::Or { alts }, Some(_)) => {
                let list = self.body.pat_lists.get(alts.range()).ok_or(malformed("an or-pattern past `pat_lists`"))?;
                for &alt in list {
                    if let Pat::TupleStruct { elems, .. } = self.pat(alt)?
                        && elems.len > 0
                    {
                        return Err(BuildError::UnsupportedPat { pat: alt, what: "an or-pattern of variants with fields" });
                    }
                    if let Pat::Struct { .. } = self.pat(alt)? {
                        return Err(BuildError::UnsupportedPat { pat: alt, what: "an or-pattern of variants with fields" });
                    }
                }
            }
            _ => {}
        }
        if whole {
            match st.owner {
                Owner::Local(x) => self.arm_effect(moves::Pending::Moved { expr: st.expr, x }, hold)?,
                Owner::Temp => return Err(malformed("a switch owning a temporary scrutinee (the match by tests owns those)")),
                Owner::None => {}
            }
        }
        if arm.guard.is_none()
            && st.by_ref.is_none()
            && matches!(st.owner, Owner::None)
            && let Some((at, ..)) = st.of_enum
            && !self.pat_has_ref(arm.pat)?
            && let Some(slot) = self.whole_slot(at)
        {
            self.end_temp_slot(slot);
        }
        with alloc = self.cap_alloc {
            self.work.0.push(Task::ArmEnd { m });
            self.work.0.push(Task::ScopeEnd { expr: arm.body, adjusted: true });
        }
        // An `if let` guard (walk/lets.rs `let_guard`): its links, each failure to `next`.
        if let Some(g) = arm.guard
            && self.cond_has_let(g)?
        {
            return self.let_guard(g, arm.body, next, from, None);
        }
        with alloc = self.cap_alloc {
            self.work.0.push(Task::Eval(arm.body));
        }
        if let Some(g) = arm.guard {
            with alloc = self.cap_alloc {
                self.work.0.push(Task::ArmMoves { from, alts: None });
                self.work.0.push(Task::Guard { m, i });
                self.work.0.push(Task::Eval(g));
            }
        }
        Ok(())
    }
}

/// Whether `node` is a primitive type with no interior mutability (`Freeze`, zero `UnsafeCell`).
fn is_plain_freeze_prim(node: PNode) -> bool {
    matches!(
        node,
        PNode::Bool
            | PNode::Char
            | PNode::Int(_)
            | PNode::Uint(_)
            | PNode::Float(_)
            | PNode::Ptr(..)
            | PNode::FnPtr(..)
    )
}

/// [`ParamFactsRec`] bitmask implied by Rust's reference aliasing and non-null rules for a
/// parameter of ground type `ty` (attached to the parameter's `Ty::PTR` register when lowering the
/// function's own LIR signature).
fn ptr_facts_for_rust_ty(ground: PTys<'_>, ty: PTy) -> u8 {
    let Ok(node) = ground.node(ty) else {
        return 0;
    };
    match node {
        // Every `&mut T` / `&mut [T]` / `&mut dyn Trait` and `&out T` is unique and non-null,
        // even if `T` contains `UnsafeCell`.
        PNode::Ref(Mutbl::Mut, _) | PNode::OutRef(_) => ParamFactsRec::NOALIAS | ParamFactsRec::NONNULL,
        // Every `&T` / `&[T]` / `&str` / `&dyn Trait` is non-null; when the pointee is a plain
        // primitive, `str`, or slice/array of plain primitives (no `UnsafeCell`), it is also
        // `noalias readonly` (matching `rustc_codegen_llvm`).
        PNode::Ref(Mutbl::Not, inner) => {
            let freeze_readonly = match ground.node(inner) {
                Ok(PNode::Str) => true,
                Ok(PNode::Slice(elem) | PNode::Array(elem, _)) => ground.node(elem).is_ok_and(is_plain_freeze_prim),
                Ok(other) => is_plain_freeze_prim(other),
                Err(_) => false,
            };
            if freeze_readonly {
                ParamFactsRec::NOALIAS | ParamFactsRec::NONNULL | ParamFactsRec::READONLY
            } else {
                ParamFactsRec::NONNULL
            }
        }
        _ => 0,
    }
}
