//! Code: a body compiled once, at one ground instance, into a flat list of operations over
//! numbered registers (consteval.md, "Comptime on the item layer", decision 1). Here, once:
//! every type is grounded, every adjustment becomes an operation, every literal is parsed, and
//! every offset, tag, constant's key and callee is resolved. A run then reads none of the body
//! form. A local whose address is never taken is a register; any other local is an
//! allocation, as a temporary is.
//!
//! What compiling meets that the language refuses, or a record not made yet, becomes an
//! operation that stops the run when it is reached (`Op::Late`), never the compile: a branch
//! not taken refuses nothing. A stop that names what a later step supplies (a need, a missing
//! definition, an unanswered projection) is PENDING and makes the code incomplete: the next
//! evaluation that asks for it compiles that body again (machine/late.rs).
//! The compiler is an explicit work stack, as the run is: no recursion on the input.

use core::alloc::Allocator;
use core::cell::Cell;

use blaze_hash::HashMap;
use blaze_ids::ContentId;
use blaze_own::{DropWith, Erased, LenIdx, LinearGuard, cap, replace_linear};
use blaze_ty::unified::{ConstValId, InternPool, MonoKeyId};
use blaze_typeck::{
    AdjustKind, AdtKind, BinOp, Def, Expr, ExprId, FloatTy, ItemKey, Lit, List, Mutbl, Name, PNode, PTy, PTys, Pat, PatId,
    Range, RecordSchema, Stmt, StmtId, UnOp, UnionPat,
};

use super::late::Late;
use super::portable::{Imports, ValueKind, intern_bits, intern_portable_args, intern_portable_ty, list_range, node, type_list, value_kind};
use super::{Machine, Mode, Need, NeedKind, R, Repr, Stop, Work, malformed, mask, scratch_vec, unsupported};
use crate::arith::int_info_for_layout;
use crate::error::Refusal;
use crate::layout::{self, Layout, TargetLayout};
use crate::lit;
use crate::record::{ConstFn, ConstVtable, RecordKey};
use crate::soft::Format;
use crate::{ConstWorld, FnKind, FnTraitMethod, Intrinsic, Typed, host_index};

// `let` in a condition: `if let`, `while let`, let chains (machine/lets.rs).
#[path = "lets.rs"]
mod lets;

/// A register of a frame, by number.
pub(super) type Reg = u32;

/// How a scalar read at a type is checked ("Behavior considered undefined": invalid values).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Valid {
    /// A pointer, or anything else a pointer may be.
    Any,
    /// An integer or a float: no pointer.
    Num,
    Bool,
    Char,
    /// The non-null data word of a thin or wide reference.
    Ref,
    /// The entry address of a live function allocation.
    FnPtr,
}

/// What a type's value is, for the operations that read, write and make it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct TyInfo {
    pub(super) ty: PTy,
    pub(super) repr: Repr,
    pub(super) size: u64,
    pub(super) align: u8,
    pub(super) valid: Valid,
}

/// An operand type of arithmetic, packed into one byte so `Op::Binary` and `Op::StoreOp` fit in 16 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Num {
    I8,
    I16,
    I32,
    I64,
    I128,
    U8,
    U16,
    U32,
    U64,
    U128,
    Bool,
    F16,
    F32,
    F64,
    F128,
    /// Not a number: refused once the values are seen to be no pointers.
    Other,
}

const _: () = assert!(core::mem::size_of::<Num>() == 1);

impl Num {
    #[inline(always)]
    pub(super) fn int(self) -> Option<(u32, bool)> {
        Some(match self {
            Num::I8 => (8, true),
            Num::I16 => (16, true),
            Num::I32 => (32, true),
            Num::I64 => (64, true),
            Num::I128 => (128, true),
            Num::U8 => (8, false),
            Num::U16 => (16, false),
            Num::U32 => (32, false),
            Num::U64 => (64, false),
            Num::U128 => (128, false),
            Num::Bool | Num::F16 | Num::F32 | Num::F64 | Num::F128 | Num::Other => return None,
        })
    }

    #[inline(always)]
    pub(super) fn float(self) -> Option<FloatTy> {
        Some(match self {
            Num::F16 => FloatTy::F16,
            Num::F32 => FloatTy::F32,
            Num::F64 => FloatTy::F64,
            Num::F128 => FloatTy::F128,
            Num::I8 | Num::I16 | Num::I32 | Num::I64 | Num::I128
            | Num::U8 | Num::U16 | Num::U32 | Num::U64 | Num::U128
            | Num::Bool | Num::Other => return None,
        })
    }
}

/// How a borrow treats a place's length and validity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Meta {
    /// `&x`: a safe reference, keeping the place's length as it is.
    Keep,
    /// An autoref to a sized pointee: no length.
    Drop,
    /// An autoref of an unsized place: it must have its length.
    Need,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum BorrowKind {
    Mutable,
    Shared,
    /// A shared borrow whose temporary is independent of this frame.
    SharedPromoted,
    /// A pattern can bind disjoint parts by `ref` and `ref mut` at once.
    SharedBinding,
}

/// One operation, packed to 16 bytes. Immediates live in the unit pool.
#[derive(Clone, Copy, Debug)]
pub(super) enum Op {
    /// Typed immutable immediate shared across all bodies of the unit.
    Imm { dst: Reg, value: ConstValId },
    /// Share the bytes, preserving allocation identity per instruction.
    Str { dst: Reg, value: ConstValId, kind: StrKind },
    Move { dst: Reg, src: Reg },
    /// The place of a local held in memory, allocated when first used.
    Local { dst: Reg, slot: u32, ty: u32 },
    /// The place of a constant's value, by its record (`Code::consts`).
    Const { dst: Reg, k: u32, ty: PTy },
    /// The place of a static (`Code::statics[k]`).
    Static { dst: Reg, k: u32 },
    /// A place's value (a value stays as it is).
    Load { dst: Reg, src: Reg, ty: u32 },
    /// A value's place: a temporary holding it (a place stays as it is).
    Spill { dst: Reg, src: Reg, ty: u32 },
    /// The place a pointer value points to.
    Deref { dst: Reg, src: Reg, align: u8 },
    /// Safe borrows carry the projected pointee, independently of the base pointer.
    Borrow { dst: Reg, src: Reg, meta: Meta, pointee: PTy, align: u8, kind: BorrowKind },
    RawBorrow { dst: Reg, src: Reg },
    /// A pointer to an array made a slice's pointer and length (`n` fits in `u32`).
    Unsize { dst: Reg, src: Reg, n: u32 },
    /// A pointer to an array made a slice's pointer and length (`Code::u64s[k]`).
    UnsizeWide { dst: Reg, src: Reg, k: u32 },
    /// A thin pointer unsized to a trait object (`Code::vtables[k]`).
    UnsizeDyn { dst: Reg, src: Reg, k: u32 },
    /// A trait-object wide pointer upcast to a supertrait (`Code::dyn_upcasts[k]`).
    UnsizeDynUpcast { dst: Reg, src: Reg, k: u32 },
    /// A fn pointer to `Code::fns[k]`.
    FnPtr { dst: Reg, k: u32 },
    Unary { dst: Reg, src: Reg, op: UnOp, num: Num },
    Binary { dst: Reg, l: Reg, r: Reg, op: BinOp, num: Num, rnum: Num },
    /// Scalar/pointer cast (`Code::casts[k]` holds `(from, to)`).
    Cast { dst: Reg, src: Reg, k: u32 },
    /// The discriminant of the enum (`Code::discr_ops[k]`).
    Discr { dst: Reg, src: Reg, k: u32 },
    /// Static field offset. An unsized tail inherits the base's length or vtable,
    /// which supplies the remaining alignment for a dynamic offset at execution.
    Field { dst: Reg, src: Reg, off: u32, tail: bool },
    /// A field's place with offset `Code::u64s[k]`.
    FieldWide { dst: Reg, src: Reg, k: u32, tail: bool },
    /// An element's place (`Code::indexes[k]`).
    Index { dst: Reg, k: u32 },
    /// A struct, variant, tuple or array value made of parts (`Code::builds[k]`).
    Build { dst: Reg, k: u32 },
    /// A struct expression with a base: the base's value with some fields set.
    Update { dst: Reg, base: Reg, k: u32 },
    /// `[v; n]`: `Code::repeats[k]`.
    Repeat { dst: Reg, src: Reg, k: u32 },
    /// `*place = value`.
    Store { place: Reg, src: Reg, ty: u32 },
    /// `place op= value` on a local in memory or any other place.
    StoreOp { place: Reg, src: Reg, ty: u32, op: BinOp, num: Num, rnum: Num },
    Jump { to: u32 },
    /// Jump when the `bool` in `cond` is `when`.
    Branch { cond: Reg, when: bool, to: u32 },
    /// A `const fn` call (`Code::calls[k]`).
    Call { dst: Reg, k: u32 },
    Intrinsic { dst: Reg, k: u32 },
    /// A panic with the call's arguments as its message (`Code::calls[k]`'s registers).
    Panic { k: u32 },
    ConstTryFail { place: Reg, ty: PTy, expr: ExprId },
    Ret { src: Reg },
    /// The temporaries live at a statement's start, in `dst`; `Kill` ends those made since.
    Mark { dst: Reg },
    Kill { mark: Reg },
    /// Nothing (a `Mark` whose statement made no temporary).
    Nop,
    /// Jump unless the enum value at `place` (`Code::if_variants[k]` = `(e, variant)`) matches.
    IfVariant { place: Reg, k: u32, fail: u32 },
    /// Jump unless two values (`Code::if_sames[k]`) are equal.
    IfSame { k: u32, fail: u32 },
    /// Jump unless the slice at `place` matches length (`Code::if_lens[k]` = `(len, at_least)`).
    IfLen { place: Reg, k: u32, fail: u32 },
    /// The place of the element `back` from the end (`Code::slice_ops[k]`).
    FromEnd { dst: Reg, src: Reg, k: u32 },
    /// The subslice without its first `from` and last `back` elements (`Code::slice_ops[k]`).
    Subslice { dst: Reg, src: Reg, k: u32 },
    /// A binding by value into memory, typed by `Code::tys[ty]`.
    Copy { dst: Reg, src: Reg, ty: u32 },
    /// Stop: `Code::lates[k]`.
    Late { k: u32 },
}

const _: () = assert!(core::mem::size_of::<Op>() <= 16);

#[derive(Clone, Copy, Debug)]
pub(super) enum StrKind {
    /// A thin pointer (`&[u8; N]`).
    Thin,
    /// A wide pointer (`&str`, `&[u8]`, `&CStr`): `(ptr, len)`.
    Wide,
    /// An array value in memory (`[u8; N]`, `N > 0`).
    Mem,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct DiscrOp {
    pub(super) e: u32,
    pub(super) ty: u32,
    pub(super) bits: u32,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct IndexOp {
    pub(super) base: Reg,
    pub(super) index: Reg,
    pub(super) size: u64,
    pub(super) len: Option<u64>,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct IfSameOp {
    pub(super) a: Reg,
    pub(super) b: Reg,
    pub(super) ty: PTy,
    pub(super) konst: bool,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct SliceOp {
    pub(super) size: u64,
    pub(super) from: u64,
    pub(super) back: u64,
}

/// A made value's parts: each a register stored at an offset.
#[derive(Clone, Copy, Debug)]
pub(super) struct Build {
    pub(super) ty: u32,
    /// A fully constant initializer. Scalar parts then index its declaration-order
    /// children. Nested aggregates still use the temporary built for their register.
    pub(super) value: Option<ConstValId>,
    /// `Code::parts`.
    pub(super) parts: (u32, u32),
    pub(super) tag: Option<crate::TagWrite>,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Part {
    pub(super) src: Reg,
    pub(super) off: u64,
    pub(super) ty: u32,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Repeat {
    pub(super) ty: u32,
    pub(super) elem: u32,
    pub(super) n: u64,
}

/// A call: its callee and arguments, their registers and types, and the callee's code once
/// linked (`u32::MAX`: not yet).
#[derive(Clone, Debug)]
pub(super) struct Call {
    pub(super) item: ItemKey,
    pub(super) args: List,
    /// `Code::regs_of`: the argument registers, and each one's type.
    pub(super) regs: (u32, u32),
    pub(super) link: Cell<u32>,
    pub(super) intrinsic: Option<Intrinsic>,
    /// The call's type (an intrinsic's result).
    pub(super) ret: PTy,
}


/// One body compiled at one instance.
pub(super) struct Code<A: Allocator + Clone> {
    alloc: Erased<A>,
    pub(super) item: ItemKey,
    /// The body text's hash: what every evaluation that runs it read.
    pub(super) hash: ContentId,
    /// The item's code identity: part of its record key.
    pub(super) code_id: ContentId,
    pub(super) ops: cap::Vec<Op>,
    /// Each operation's site: the item-relative range of its expression (rule 71).
    pub(super) at: cap::Vec<Range>,
    pub(super) regs: u32,
    /// Parameters: the first registers, each an argument.
    pub(super) params: u32,
    /// Locals held in memory.
    pub(super) slots: u32,
    /// The body's value's type.
    pub(super) ret: PTy,
    pub(super) tys: cap::Vec<TyInfo>,
    pub(super) casts: cap::Vec<(PTy, PTy)>,
    pub(super) discr_ops: cap::Vec<DiscrOp>,
    pub(super) indexes: cap::Vec<IndexOp>,
    pub(super) if_variants: cap::Vec<(u32, u32)>,
    pub(super) if_sames: cap::Vec<IfSameOp>,
    pub(super) if_lens: cap::Vec<(u64, bool)>,
    pub(super) slice_ops: cap::Vec<SliceOp>,
    pub(super) u64s: cap::Vec<u64>,
    pub(super) statics: cap::Vec<(ItemKey, bool, PTy)>,
    /// The constants it reads: item, arguments, record key.
    pub(super) consts: cap::Vec<(ItemKey, List, RecordKey)>,
    /// The fn pointers it makes: each one's key and the instance it was made from.
    pub(super) fns: cap::Vec<ConstFn>,
    /// The trait-object vtables it names (`Op::UnsizeDyn`).
    pub(super) vtables: cap::Vec<ConstVtable>,
    /// Source and target objects, including all bounds (`Op::UnsizeDynUpcast`).
    pub(super) dyn_upcasts: cap::Vec<(PTy, PTy)>,
    pub(super) calls: cap::Vec<Call>,
    /// Argument registers of calls and their types.
    pub(super) regs_of: cap::Vec<(Reg, PTy)>,
    pub(super) builds: cap::Vec<Build>,
    pub(super) parts: cap::Vec<Part>,
    pub(super) repeats: cap::Vec<Repeat>,
    pub(super) lates: cap::Vec<Late>,
    /// The enums its operations read, each checked once when compiled (`Op::Discr`,
    /// `Op::IfVariant`).
    pub(super) enums: cap::Vec<EnumFacts>,
    /// Their discriminants: `EnumFacts::at` indexes it.
    pub(super) discrs: cap::Vec<i128>,
    /// The records compiling read (explicit discriminants): every run reads them too.
    pub(super) reads: cap::Vec<ContentId>,
    /// No `Late::Pending` in it (machine/late.rs): kept for every later evaluation. Incomplete
    /// code is compiled again by the first later evaluation that asks for it.
    pub(super) complete: bool,
    /// The evaluation (`CodeTable::evaluation`) that compiled it: incomplete code is reused within
    /// it, since the world does not change while an evaluation runs.
    pub(super) compiled_in: u64,
    /// How many times this body at this instance was compiled (the tests' counter).
    #[cfg(test)]
    pub(super) compiles: u32,
}

impl<A: Allocator + Clone> Drop for Code<A> {
    fn drop(&mut self) {
        let alloc = self.alloc.handle();
        replace_linear(&mut self.reads, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.discrs, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.enums, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.lates, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.repeats, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.parts, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.builds, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.regs_of, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.calls, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.dyn_upcasts, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.vtables, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.fns, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.consts, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.statics, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.u64s, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.slice_ops, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.if_lens, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.if_sames, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.if_variants, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.indexes, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.discr_ops, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.casts, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.tys, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.at, cap::Vec::new()).drop_with(alloc);
        replace_linear(&mut self.ops, cap::Vec::new()).drop_with(alloc);
    }
}

/// What a run needs to know of an enum, found once when its code is compiled (rule 74): where
/// its tag is and how the tag decodes (the layout's [`layout::Tag`]), and its discriminants,
/// each checked to fit the enum's integer, `n` of them from `at` in `Code::discrs`. Only
/// `Compiler::enum_facts` makes one, so an operation holding its index needs no layout lookup
/// and no check: `match`, `as` and `discriminant_value` all read through it. A type that is
/// not an enum has `n` 0 and the discriminant 0.
#[derive(Clone, Copy, Debug)]
pub(super) struct EnumFacts {
    ty: PTy,
    tag: layout::Tag,
    at: u32,
    n: u32,
}

impl EnumFacts {
    /// Where the tag is read (offset, size); `None`: nothing to read.
    pub(super) fn tag_at(&self) -> Option<(u64, u64)> {
        self.tag.at
    }

    /// The variant whose tag reads `bits`.
    pub(super) fn variant(&self, bits: u128, discrs: &[i128]) -> Result<u32, Refusal<'static>> {
        self.tag.variant(bits, self.discrs(discrs)?)
    }

    /// The variant when the tag slot holds a non-null pointer with provenance.
    pub(super) fn ptr_variant(&self) -> Option<u32> {
        self.tag.ptr_variant()
    }

    /// Variant `v`'s discriminant.
    pub(super) fn discriminant(&self, v: u32, discrs: &[i128]) -> Result<i128, Refusal<'static>> {
        if self.n == 0 {
            return Ok(0);
        }
        self.discrs(discrs)?.get(host_index(v)).copied().ok_or(Refusal::Malformed { what: "a variant past its enum" })
    }

    fn discrs<'d>(&self, discrs: &'d [i128]) -> Result<&'d [i128], Refusal<'static>> {
        let end = self.at.checked_add(self.n).ok_or(Refusal::Malformed { what: "an enum's discriminant range overflows" })?;
        discrs.get(host_index(self.at)..host_index(end)).ok_or(Refusal::Malformed { what: "an enum's discriminants past their code" })
    }
}

/// The compiled bodies of a unit, separated from `Work` so `Machine` can borrow `&mut Work`
/// and `&mut CodeTable` simultaneously with zero moves.
pub(super) struct CodeTable<A: Allocator + Copy> {
    pub(super) list: cap::Vec<Code<A>>,
    pub(super) by: HashMap<MonoKeyId, u32, A>,
    pub(super) pool: InternPool<A>,
    imports: Imports<A>,
    pub(super) alloc: A,
    /// Compiled operations embed the target's pointer width.
    pub(super) target: Option<TargetLayout>,
    /// The evaluations begun on this table.
    pub(super) evaluation: u64,
}

impl<A: Allocator + Copy> Drop for CodeTable<A> {
    fn drop(&mut self) {
        let storage = Erased::new(self.alloc);
        replace_linear(&mut self.list, cap::Vec::new()).drop_with(storage.handle());
    }
}

/// The code of a unit's bodies, by item and ground arguments: compiled once, run by every
/// evaluation in the unit. It lives as long as the unit's ground table and layouts, whose ids
/// it holds.
pub struct Codes<A: Allocator + Copy> {
    pub(super) table: CodeTable<A>,
    /// The machine's working vectors, kept for the next evaluation of the unit and borrowed
    /// in place (`&mut Work`) with zero struct moves.
    pub(super) work: Work<A>,
}

impl<A: Allocator + Copy> Codes<A> {
    pub fn new_in(alloc: A) -> Codes<A> {
        Codes {
            table: CodeTable {
                list: cap::Vec::new(),
                by: HashMap::new_in(alloc),
                pool: InternPool::new_in(alloc),
                imports: Imports::new_in(alloc),
                alloc: alloc.clone(),
                target: None,
                evaluation: 0,
            },
            work: Work::new_in(alloc),
        }
    }

    /// Bodies compiled.
    pub fn len(&self) -> usize {
        self.table.list.len()
    }

    pub fn is_empty(&self) -> bool {
        self.table.list.is_empty()
    }
}

/// Where a binding lives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Home {
    None,
    Reg(Reg),
    Slot(u32),
}

/// What a register holds while compiling.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    V,
    Constant(ConstValId),
    P,
    /// A register local's own register (a value): read it through a copy.
    Local(PatId),
}

/// A `break` or `continue` target: its expression, its value's register, the jumps to its
/// end (a fixup list) and a loop's start.
#[derive(Clone, Copy, Debug)]
struct Target {
    e: ExprId,
    dst: Reg,
    ends: u32,
    start: Option<u32>,
}

/// A compile task: an expression to compile in a mode, or the step after its operands.
#[derive(Clone, Copy, Debug)]
enum C {
    Eval(ExprId, Mode),
    Adjust(ExprId, Mode),
    Unary(ExprId),
    Binary(ExprId),
    Cast(ExprId),
    Ref(ExprId, ExprId, Mutbl),
    RawRef(ExprId),
    Deref(ExprId),
    Field(ExprId),
    Index(ExprId),
    Aggregate(ExprId),
    Repeat(ExprId),
    Struct(ExprId),
    Call(ExprId),
    Assign(ExprId),
    AssignOp(ExprId),
    IfCond(ExprId),
    IfThen { e: ExprId, dst: Reg, jump: u32 },
    IfElse { e: ExprId, dst: Reg, jump: u32 },
    Logic(ExprId),
    LogicEnd { e: ExprId, dst: Reg, jump: u32 },
    Block { e: ExprId, next: u32 },
    BlockEnd(ExprId),
    StmtEnd { e: ExprId, mark: Reg, at: u32 },
    Let { e: ExprId, s: StmtId },
    LetElse { e: ExprId, jump: u32 },
    LoopBody(ExprId),
    LoopEnd(ExprId),
    Break(ExprId),
    Return(ExprId),
    ConstTryFail { e: ExprId, residual: ExprId },
    Match(ExprId),
    Arm { e: ExprId, arm: u32, place: Reg, ty: PTy, dst: Reg, ends: u32 },
    Guard { e: ExprId, arm: u32, place: Reg, ty: PTy, dst: Reg, ends: u32, fail: u32 },
    ArmBody { e: ExprId, arm: u32, place: Reg, ty: PTy, dst: Reg, ends: u32, fail: u32 },
    /// A link of an `if` condition compiled by links (machine/lets.rs): an `&&`, a `let` or a
    /// `bool`; every failure to fixup list `fail` (the `else` block).
    CondLink { e: ExprId, fail: u32 },
    /// A condition `let` after its scrutinee: its pattern's tests, failures to `fail`.
    CondLet { e: ExprId, fail: u32 },
    /// A condition `bool` link after its value: false to `fail`.
    CondBool { e: ExprId, fail: u32 },
    /// An `if` by links after its consequent: the `else` block at `fail`.
    IfLetEnd { e: ExprId, dst: Reg, fail: u32 },
}

impl C {
    fn expr(self) -> ExprId {
        match self {
            C::Eval(e, _)
            | C::Adjust(e, _)
            | C::Unary(e)
            | C::Binary(e)
            | C::Cast(e)
            | C::Ref(e, ..)
            | C::RawRef(e)
            | C::Deref(e)
            | C::Field(e)
            | C::Index(e)
            | C::Aggregate(e)
            | C::Repeat(e)
            | C::Struct(e)
            | C::Call(e)
            | C::Assign(e)
            | C::AssignOp(e)
            | C::IfCond(e)
            | C::IfThen { e, .. }
            | C::IfElse { e, .. }
            | C::Logic(e)
            | C::LogicEnd { e, .. }
            | C::Block { e, .. }
            | C::BlockEnd(e)
            | C::StmtEnd { e, .. }
            | C::Let { e, .. }
            | C::LetElse { e, .. }
            | C::LoopBody(e)
            | C::LoopEnd(e)
            | C::Break(e)
            | C::Return(e)
            | C::ConstTryFail { e, .. }
            | C::Match(e)
            | C::Arm { e, .. }
            | C::Guard { e, .. }
            | C::ArmBody { e, .. }
            | C::CondLink { e, .. }
            | C::CondLet { e, .. }
            | C::CondBool { e, .. }
            | C::IfLetEnd { e, .. } => e,
        }
    }
}

/// A pattern compile item: a pattern at a place, or an or-pattern's next alternative.
#[derive(Clone, Copy, Debug)]
enum P {
    Pat { p: PatId, place: Reg, ty: PTy, fail: u32 },
    Alt { alts: List, i: u32, place: Reg, ty: PTy, fail: u32, join: u32 },
    AltEnd { alts: List, i: u32, place: Reg, ty: PTy, fail: u32, join: u32, next: u32 },
    Join { join: u32 },
}

/// Only values independent of machine allocations can enter the unit pool.
#[derive(Clone, Copy)]
enum Constant<'a> {
    Bits(u128),
    Bytes(&'a [u8]),
    Zst,
    Aggregate(u32, &'a [ConstValId]),
}

// Cc borrows the unit pool for one compile, independently of the scratch allocator.
trait Constants {
    fn intern(&mut self, tys: PTys<'_>, t: PTy, value: Constant<'_>) -> Result<ConstValId, Refusal<'static>>;
}

impl<A: Allocator + Copy> Constants for CodeTable<A> {
    fn intern(&mut self, tys: PTys<'_>, t: PTy, value: Constant<'_>) -> Result<ConstValId, Refusal<'static>> {
        let ty = intern_portable_ty(&mut self.pool, tys, t, &mut self.imports)?;
        let node = node(tys, t)?;
        Ok(match value {
            Constant::Bits(bits) => intern_bits(&mut self.pool, ty, node, bits),
            Constant::Bytes(bytes) => self.pool.intern_bytes(ty, bytes),
            Constant::Zst => match value_kind(node) {
                ValueKind::FnDef(item, args) => {
                    let mono = intern_portable_args(&mut self.pool, tys, item, args, &mut self.imports)?;
                    self.pool.intern_fn_item(ty, mono)
                }
                ValueKind::Bool | ValueKind::Float | ValueKind::Array | ValueKind::Tuple
                | ValueKind::Struct | ValueKind::Other => self.pool.intern_zst(ty),
            },
            Constant::Aggregate(variant, fields) => {
                let list = self.pool.intern_const_list(fields);
                match value_kind(node) {
                    ValueKind::Array => self.pool.intern_array(ty, list),
                    ValueKind::Tuple => self.pool.intern_tuple(ty, list),
                    ValueKind::Struct => self.pool.intern_struct(ty, variant, list),
                    ValueKind::FnDef(..) | ValueKind::Bool | ValueKind::Float | ValueKind::Other => {
                        return Err(Refusal::Malformed { what: "a pooled initializer of a non-aggregate type" });
                    }
                }
            }
        })
    }
}

#[cfg(test)]
mod pooled_tests {
    use super::{Codes, Constant, Constants};
    use blaze_ty::unified::{ConstValId, ConstValRef, InternPoolView, InternTag};
    use blaze_typeck::{FloatTy, ItemKey, List, PNode, PortableTys, UintTy};
    use crate::error::Refusal;
    use crate::machine::Val;

    #[test]
    fn immutable_values_share_rows_and_retain_exact_bits() -> Result<(), alloc::string::String> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut codes = Codes::new_in(alloc);
        let mut ground = PortableTys::new_in(alloc);
        let setup = |err: blaze_typeck::CheckError| alloc::format!("{err:?}");
        let refusal = |err: Refusal<'static>| alloc::format!("{err:?}");
        let int = ground.intern(PNode::Uint(UintTy::U128)).map_err(setup)?;
        let float = ground.intern(PNode::Float(FloatTy::F64)).map_err(setup)?;
        let boolean = ground.intern(PNode::Bool).map_err(setup)?;
        let string = ground.intern(PNode::Str).map_err(setup)?;
        let unit = ground.intern(PNode::Tuple(List::EMPTY)).map_err(setup)?;
        let args = ground.intern_list(&[int, boolean]).map_err(setup)?;
        let tuple = ground.intern(PNode::Tuple(args)).map_err(setup)?;
        let adt = ground.intern(PNode::Adt(ItemKey(7), args)).map_err(setup)?;
        let function = ground.intern(PNode::FnDef(ItemKey(8), args)).map_err(setup)?;
        let usize_ty = ground.intern(PNode::Uint(UintTy::Usize)).map_err(setup)?;
        let two = ground.intern(PNode::ConstValue { ty: usize_ty, bits: 2 }).map_err(setup)?;
        let array = ground.intern(PNode::Array(int, two)).map_err(setup)?;
        let table = &mut codes.table;
        let mut check = |t, input: Constant<'_>, tag| -> Result<ConstValId, alloc::string::String> {
            let id = table.intern(ground.view(), t, input).map_err(refusal)?;
            let rows = table.pool.len();
            assert_eq!(table.pool.tag(id.intern_id()), tag);
            assert_eq!(table.intern(ground.view(), t, input).map_err(refusal)?, id);
            assert_eq!(table.pool.len(), rows);
            Ok(id)
        };
        let wide = check(int, Constant::Bits(u128::MAX), InternTag::Int)?;
        let yes = check(boolean, Constant::Bits(1), InternTag::Bool)?;
        let zero = check(float, Constant::Bits(0), InternTag::Float)?;
        let negative = check(float, Constant::Bits(1 << 63), InternTag::Float)?;
        let nan = check(float, Constant::Bits(0x7ff8_0000_0000_0001), InternTag::Float)?;
        assert_ne!(zero, negative);
        assert_ne!(nan, check(float, Constant::Bits(0x7ff8_0000_0000_0002), InternTag::Float)?);
        let blob = check(string, Constant::Bytes(b"abcde"), InternTag::Bytes)?;
        let f = check(function, Constant::Zst, InternTag::FnItem)?;
        let z = check(unit, Constant::Zst, InternTag::Zst)?;
        let fields = [wide, yes];
        let record = check(adt, Constant::Aggregate(0, &fields), InternTag::Struct)?;
        assert_ne!(record, check(adt, Constant::Aggregate(1, &fields), InternTag::Struct)?);
        check(tuple, Constant::Aggregate(0, &fields), InternTag::Tuple)?;
        check(array, Constant::Aggregate(0, &[wide, wide]), InternTag::Array)?;

        let (bytes, remap) = table.pool.encode_snapshot_with_remap(alloc);
        let view = InternPoolView::from_bytes(&bytes).map_err(|err| alloc::format!("{err:?}"))?;
        let mapped = |id: ConstValId| ConstValId::from_raw(remap[id.index()].raw());
        for (id, v) in [(wide, Val::int(u128::MAX)), (yes, Val::Int(1)),
                        (negative, Val::Int(1 << 63)), (nan, Val::Int(0x7ff8_0000_0000_0001)),
                        (f, Val::Zst), (z, Val::Zst)] {
            assert_eq!(Val::immediate(view.const_val(mapped(id))).map_err(refusal)?, v);
        }
        let ConstValRef::Struct { fields, .. } = view.const_val(mapped(record)) else { panic!("expected struct") };
        assert_eq!(view.const_list(fields).get(0), Some(mapped(wide).raw()));
        assert_eq!(view.const_list(fields).get(1), Some(mapped(yes).raw()));
        let ConstValRef::Bytes { bytes, .. } = view.const_val(mapped(blob)) else { panic!("expected bytes") };
        let mut mem = crate::mem::Memory::new_in(10, alloc);
        let first = mem.literal(bytes).map_err(refusal)?;
        let second = mem.literal(bytes).map_err(refusal)?;
        assert_ne!(first, second);
        assert_eq!(mem.bytes(first).map_err(refusal)?, b"abcde");
        assert_eq!(mem.bytes(second).map_err(refusal)?, b"abcde");
        Ok(())
    }
}

/// One body's compile.
struct Cc<'w, 's> {
    constants: &'s mut dyn Constants,
    typed: Typed<'w>,
    args: &'s [PTy],
    /// By body type: its ground type, once made (`u32::MAX`: not yet).
    tys: &'s mut cap::Vec<u32>,
    /// By pattern.
    homes: &'s mut [Home],
    /// Secondary `Pat::Bind` inside a `Pat::Or` -> the first binding of the same name in that
    /// outermost `Pat::Or` (empty until a `Pat::Or` is met).
    or_canon: &'s mut cap::Vec<PatId>,
    /// By pattern: a local whose address is taken, held in memory.
    addressed: &'s [bool],
    /// By expression: a resolved const fn or constructor call, or a checked shared reference.
    promotion: &'s mut [bool],
    /// By register.
    kinds: &'s mut cap::Vec<Kind>,
    tasks: &'s mut cap::Vec<C>,
    rs: &'s mut cap::Vec<Reg>,
    targets: &'s mut cap::Vec<Target>,
    /// Jumps to patch: fixup list, operation.
    fix: &'s mut cap::Vec<(u32, u32)>,
    lists: u32,
    /// Operations that make a temporary, so far.
    temps: usize,
    at: Range,
    /// A register local whose address turned out to be taken: compile again with it in memory.
    restart: Option<PatId>,
}

fn rows<K: Ord + Copy>(col: &[K], key: K) -> core::ops::Range<usize> {
    let lo = col.partition_point(|&k| k < key);
    let hi = col.partition_point(|&k| k <= key);
    lo..hi
}

/// Resolve word-sized arithmetic without changing the portable type's identity.
fn numeric_node(n: PNode, target: TargetLayout) -> Num {
    match n {
        PNode::Bool => Num::Bool,
        PNode::Float(FloatTy::F16) => Num::F16,
        PNode::Float(FloatTy::F32) => Num::F32,
        PNode::Float(FloatTy::F64) => Num::F64,
        PNode::Float(FloatTy::F128) => Num::F128,
        PNode::Int(_) | PNode::Uint(_) | PNode::Char => match int_info_for_layout(n, target) {
            Some((8, true)) => Num::I8,
            Some((16, true)) => Num::I16,
            Some((32, true)) => Num::I32,
            Some((64, true)) => Num::I64,
            Some((128, true)) => Num::I128,
            Some((8, false)) => Num::U8,
            Some((16, false)) => Num::U16,
            Some((32, false)) => Num::U32,
            Some((64, false)) => Num::U64,
            Some((128, false)) => Num::U128,
            Some((_, _)) | None => Num::Other,
        },
        PNode::Str | PNode::Never | PNode::Tuple(_) | PNode::Record(..)
        | PNode::Union(_) | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..)
        | PNode::Array(..) | PNode::Slice(_) | PNode::Pat(..) | PNode::Adt(..)
        | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..)
        | PNode::Coroutine { .. } | PNode::Param(_) | PNode::Alias { .. } | PNode::Opaque(..)
        | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(_)
        | PNode::Dynamic(_) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_)
        | PNode::Foreign(_) => Num::Other,
    }
}


impl Refusal<'_> {
    /// A refusal with no owned parts, as code keeps it; one with parts never arises while
    /// compiling.
    pub(super) fn detach<'b>(self) -> Refusal<'b> {
        match self {
            Refusal::Overflow { op } => Refusal::Overflow { op },
            Refusal::DivByZero => Refusal::DivByZero,
            Refusal::RemByZero => Refusal::RemByZero,
            Refusal::ShiftTooFar { amount, bits } => Refusal::ShiftTooFar { amount, bits },
            Refusal::IndexOutOfBounds { index, len } => Refusal::IndexOutOfBounds { index, len },
            Refusal::Uninit { offset } => Refusal::Uninit { offset },
            Refusal::OutOfBounds { offset, size, len } => Refusal::OutOfBounds { offset, size, len },
            Refusal::Misaligned { required_log2, actual_log2 } => Refusal::Misaligned { required_log2, actual_log2 },
            Refusal::Dangling => Refusal::Dangling,
            Refusal::PointerAsInt => Refusal::PointerAsInt,
            Refusal::IntAsPointer => Refusal::IntAsPointer,
            Refusal::PartialPointer { offset } => Refusal::PartialPointer { offset },
            Refusal::PointerCompare => Refusal::PointerCompare,
            Refusal::WriteToImmutable => Refusal::WriteToImmutable,
            Refusal::MutableStatic { item } => Refusal::MutableStatic { item },
            Refusal::NotConstFn { item } => Refusal::NotConstFn { item },
            Refusal::UnstableConstFn { item, feature } => Refusal::UnstableConstFn { item, feature },
            Refusal::UnknownIntrinsic { item } => Refusal::UnknownIntrinsic { item },
            Refusal::FnFact { item, fact } => Refusal::FnFact { item, fact },
            Refusal::InvalidBool { value } => Refusal::InvalidBool { value },
            Refusal::InvalidChar { value } => Refusal::InvalidChar { value },
            Refusal::InvalidTag { bits } => Refusal::InvalidTag { bits },
            Refusal::InvalidRange { value, start, end } => Refusal::InvalidRange { value, start, end },
            Refusal::TransmuteSize { from, to } => Refusal::TransmuteSize { from, to },
            Refusal::Unreachable => Refusal::Unreachable,
            Refusal::NonzeroOnZero { name } => Refusal::NonzeroOnZero { name },
            Refusal::DiscriminantOverflow { variant } => Refusal::DiscriminantOverflow { variant },
            Refusal::StepLimit { limit } => Refusal::StepLimit { limit },
            Refusal::MemoryLimit { limit } => Refusal::MemoryLimit { limit },
            Refusal::CallDepth { limit } => Refusal::CallDepth { limit },
            Refusal::Unsupported { what } => Refusal::Unsupported { what },
            Refusal::Malformed { what } => Refusal::Malformed { what },
            Refusal::Literal(e) => Refusal::Literal(e),
            Refusal::Missing { what, item } => Refusal::Missing { what, item },
            Refusal::NeedsDrop { what } => Refusal::NeedsDrop { what },
            Refusal::Projection { trait_, name } => Refusal::Projection { trait_, name },
            Refusal::FieldGround { adt, field, name, projection } => Refusal::FieldGround { adt, field, name, projection },
            Refusal::NoSize { item } => Refusal::NoSize { item },
            Refusal::Panic { .. } | Refusal::Cycle { .. } => Refusal::Malformed { what: "a refusal with parts kept in code" },
        }
    }

    /// A kept refusal, for a run.
    pub(super) fn attach<'b>(&self) -> Refusal<'b> {
        match self {
            Refusal::Unsupported { what } => Refusal::Unsupported { what },
            Refusal::Malformed { what } => Refusal::Malformed { what },
            Refusal::Missing { what, item } => Refusal::Missing { what, item: *item },
            Refusal::NeedsDrop { what } => Refusal::NeedsDrop { what },
            Refusal::Projection { trait_, name } => Refusal::Projection { trait_: *trait_, name: *name },
            Refusal::FieldGround { adt, field, name, projection } => Refusal::FieldGround { adt: *adt, field: *field, name: *name, projection: *projection },
            Refusal::NoSize { item } => Refusal::NoSize { item: *item },
            Refusal::MutableStatic { item } => Refusal::MutableStatic { item: *item },
            Refusal::NotConstFn { item } => Refusal::NotConstFn { item: *item },
            Refusal::UnstableConstFn { item, feature } => Refusal::UnstableConstFn { item: *item, feature: *feature },
            Refusal::UnknownIntrinsic { item } => Refusal::UnknownIntrinsic { item: *item },
            Refusal::Literal(e) => Refusal::Literal(*e),
            Refusal::Unreachable => Refusal::Unreachable,
            Refusal::DiscriminantOverflow { variant } => Refusal::DiscriminantOverflow { variant: *variant },
            Refusal::InvalidTag { bits } => Refusal::InvalidTag { bits: *bits },
            Refusal::InvalidRange { value, start, end } => Refusal::InvalidRange { value: *value, start: *start, end: *end },
            Refusal::Overflow { op } => Refusal::Overflow { op: *op },
            Refusal::DivByZero
            | Refusal::RemByZero
            | Refusal::ShiftTooFar { .. }
            | Refusal::IndexOutOfBounds { .. }
            | Refusal::Uninit { .. }
            | Refusal::OutOfBounds { .. }
            | Refusal::Misaligned { .. }
            | Refusal::Dangling
            | Refusal::PointerAsInt
            | Refusal::IntAsPointer
            | Refusal::PartialPointer { .. }
            | Refusal::PointerCompare
            | Refusal::WriteToImmutable
            | Refusal::FnFact { .. }
            | Refusal::InvalidBool { .. }
            | Refusal::InvalidChar { .. }
            | Refusal::TransmuteSize { .. }
            | Refusal::NonzeroOnZero { .. }
            | Refusal::Panic { .. }
            | Refusal::StepLimit { .. }
            | Refusal::MemoryLimit { .. }
            | Refusal::CallDepth { .. }
            | Refusal::Cycle { .. } => Refusal::Malformed { what: "a kept refusal of a kind compiling does not make" },
        }
    }
}

impl<'w, 'l, 'g, 't, 'wk, 'a, W: ConstWorld, L: Layout, K: Allocator + Copy> Machine<'w, 'l, 'g, 't, 'wk, 'a, W, L, K> {
    /// The code of `item` at ground arguments `args`: the unit's, or compiled now.
    pub(super) fn code<A: Allocator + Copy>(&mut self, codes: &mut CodeTable<A>, item: ItemKey, args: List, param_tys: &[PTy]) -> R<'a, u32> {
        let key = intern_portable_args(&mut codes.pool, self.ground.view(), item, args, &mut codes.imports)?;
        let old = codes.by.get(&key).copied();
        if let Some(i) = old {
            let c = codes.list.get(host_index(i)).ok_or(malformed("a cached code index past the table"))?;
            if c.complete || c.compiled_in == codes.evaluation {
                return Ok(i);
            }
        }
        let world: &'w W = self.world;
        let typed = match world.body(item) {
            Err(_) => return Err(Stop::Need(Need { kind: NeedKind::Body, item, args })),
            Ok(None) => return Err(Stop::Refused(Refusal::Missing { what: "body", item })),
            Ok(Some(t)) => t,
        };
        if !typed.columns_valid() {
            return Err(malformed("checked body columns have different lengths"));
        }
        let params = u32::from_usize(typed.body.params.len()).ok_or(malformed("too many parameters"))?;
        let alloc = self.alloc;
        let addressed = with alloc = alloc { cap::Vec::try_from_elem(false, typed.body.pats.len()) }?;
        let mut addressed = LinearGuard::new(addressed, move |v| v.drop_with(alloc));
        // Grounding can move the table. Keep one snapshot across all restarts.
        let args = type_list(self.ground.view(), args).ok_or(malformed("arguments past the ground table"))?;
        let args = with alloc = alloc { cap::Vec::try_from_slice(args) }?;
        let args = LinearGuard::new(args, move |v| v.drop_with(alloc));
        let code = loop {
            let mut code = Code {
                alloc: Erased::new(codes.alloc),
                item,
                hash: typed.hash,
                code_id: world.code_id(item),
                ops: cap::Vec::new(),
                at: cap::Vec::new(),
                regs: 0,
                params,
                slots: 0,
                ret: PTy(0),
                tys: cap::Vec::new(),
                casts: cap::Vec::new(),
                discr_ops: cap::Vec::new(),
                indexes: cap::Vec::new(),
                if_variants: cap::Vec::new(),
                if_sames: cap::Vec::new(),
                if_lens: cap::Vec::new(),
                slice_ops: cap::Vec::new(),
                u64s: cap::Vec::new(),
                statics: cap::Vec::new(),
                consts: cap::Vec::new(),
                fns: cap::Vec::new(),
                vtables: cap::Vec::new(),
                dyn_upcasts: cap::Vec::new(),
                calls: cap::Vec::new(),
                regs_of: cap::Vec::new(),
                builds: cap::Vec::new(),
                parts: cap::Vec::new(),
                repeats: cap::Vec::new(),
                lates: cap::Vec::new(),
                enums: cap::Vec::new(),
                discrs: cap::Vec::new(),
                reads: cap::Vec::new(),
                complete: true,
                compiled_in: codes.evaluation,
                #[cfg(test)]
                compiles: 1,
            };
            let homes = with alloc = alloc { cap::Vec::try_from_elem(Home::None, typed.body.pats.len()) }?;
            let mut homes = LinearGuard::new(homes, move |v| v.drop_with(alloc));
            let promotion = with alloc = alloc { cap::Vec::try_from_elem(false, typed.body.exprs.len()) }?;
            let mut promotion = LinearGuard::new(promotion, move |v| v.drop_with(alloc));
            let mut tys = scratch_vec::<u32>(alloc);
            let mut or_canon = scratch_vec::<PatId>(alloc);
            let mut targets = scratch_vec::<Target>(alloc);
            let mut kinds = scratch_vec(alloc);
            let mut tasks = scratch_vec(alloc);
            let mut rs = scratch_vec(alloc);
            let mut fix = scratch_vec(alloc);
            let mut cc = Cc {
                constants: codes,
                typed,
                args: args.as_slice(),
                tys: &mut tys,
                homes: homes.as_mut_slice(),
                or_canon: &mut or_canon,
                addressed: addressed.as_slice(),
                promotion: promotion.as_mut_slice(),
                kinds: &mut kinds,
                tasks: &mut tasks,
                rs: &mut rs,
                targets: &mut targets,
                fix: &mut fix,
                lists: 0,
                temps: 0,
                at: Range::default(),
                restart: None,
            };
            self.body(&mut cc, &mut code, param_tys)?;
            let restart = cc.restart;
            drop(cc);
            match restart {
                Some(p) => {
                    let slot = addressed.get_mut(p.ix()).ok_or(malformed("a pattern past the body"))?;
                    if *slot {
                        return Err(malformed("a local taken by address twice"));
                    }
                    *slot = true;
                }
                None => break code,
            }
        };
        Ok(match old {
            Some(i) => {
                // Compiled again in place: callers' links to `i` stay valid, and no frame runs
                // the old code (it was compiled in an earlier evaluation, and this is the first
                // ask for it in this one).
                #[cfg(test)]
                let code = {
                    let mut code = code;
                    code.compiles = codes.list[host_index(i)].compiles.saturating_add(1);
                    code
                };
                self.charge_recompile(item, code.ops.len())?;
                *codes.list.get_mut(host_index(i)).ok_or(malformed("a cached code index past the table"))? = code;
                i
            }
            None => {
                // u32::MAX is the unlinked sentinel in Call::link.
                let i = u32::from_usize(codes.list.len()).ok_or(malformed("the code table is full"))?;
                if i == u32::MAX {
                    return Err(malformed("the code table is full"));
                }
                let storage = Erased::new(codes.alloc);
                codes.by.try_reserve(1)?;
                with alloc = storage.handle() { codes.list.try_push(code)?; }
                let previous = codes.by.insert(key, i);
                if previous.is_some() {
                    return Err(malformed("a duplicate code table entry"));
                }
                i
            }
        })
    }

    /// When `cand` peels through one or more `PNode::Ref` layers down to `peeled`, returns `cand`
    /// (the unpeeled type for default-binding-mode patterns like `fn f(Label(a, b): &Label)` or
    /// `let Label(a, b) = &label;`, where `typeck` records `pat_ty` at the peeled type);
    /// otherwise returns `peeled`.
    fn unpeeled_ref_ty(&self, cand: PTy, peeled: PTy) -> R<'a, PTy> {
        let mut cur = cand;
        // Acyclic reference chains visit each ground type at most once.
        for _ in 0..self.ground.len() {
            if cur == peeled {
                return Ok(cand);
            }
            let PNode::Ref(_, inner) = self.node(cur)? else { return Ok(peeled) };
            cur = inner;
        }
        Err(malformed("a cyclic reference type in a binding"))
    }

    /// Compiles the whole body: the parameters' bindings, then its expression, then `Ret`.
    fn body<A: Allocator + Clone>(&mut self, cc: &mut Cc<'w, '_>, code: &mut Code<A>, param_tys: &[PTy]) -> R<'a, ()> {
        let typed = cc.typed;
        let body = typed.body;
        // The arguments arrive in registers 0..n.
        for _ in body.params.iter() {
            self.reg(cc, Kind::V)?;
        }
        for (ix, &pat) in body.params.iter().enumerate() {
            // code.params was checked against u32 when opening this body.
            let i = code_index(ix)?;
            let t_pat = match self.cg(cc, *typed.pat_ty.get(pat.ix()).ok_or(malformed("a pattern with no type"))?) {
                Ok(t) => t,
                Err(s) => {
                    self.late(code, cc, s)?;
                    continue;
                }
            };
            let t = match param_tys.get(ix).copied() {
                Some(arg_ty) => self.unpeeled_ref_ty(arg_ty, t_pat)?,
                None => t_pat,
            };
            let param = body.pats.get(pat.ix()).ok_or(malformed("a parameter past the pattern column"))?;
            if let Pat::Bind { ann: blaze_typeck::BindAnn { by_ref: None, .. }, sub: None, .. } = param {
                if self.union_pat_c(cc, pat).is_none() && self.reg_home(cc, pat, t)? {
                    *cc.homes.get_mut(pat.ix()).ok_or(malformed("a pattern past the body"))? = Home::Reg(i);
                    *cc.kinds.get_mut(ix).ok_or(malformed("a missing parameter register"))? = Kind::Local(pat);
                    continue;
                }
            }
            let r = (|| -> R<'a, ()> {
                let ty = self.ty(code, t)?;
                let place = self.reg(cc, Kind::P)?;
                self.emit(code, cc, Op::Spill { dst: place, src: i, ty })?;
                let fail = self.list(cc);
                self.pattern(cc, code, pat, place, t, fail)?;
                let ok = self.jump(code, cc)?;
                self.patch(code, cc, fail)?;
                let k = self.keep_late(code, Late::Final(Refusal::Malformed { what: "a refutable parameter pattern" }))?;
                self.emit(code, cc, Op::Late { k })?;
                self.patch_one(code, ok)?;
                Ok(())
            })();
            if let Err(s) = r {
                if cc.restart.is_some() {
                    return Ok(());
                }
                self.late(code, cc, s)?;
            }
        }
        code.ret = match self.final_ty_c(cc, body.root) {
            Ok(t) => t,
            Err(s) => {
                self.late(code, cc, s)?;
                PTy(0)
            }
        };
        // Bound expansion of cyclic or shared input independently of interpreter fuel:
        // the latter must be identical whether or not the body was cached.
        let rows = [body.exprs.len(), body.expr_lists.len(), body.stmt_lists.len(), body.arms.len(),
                    body.field_inits.len(), typed.adjusts.0.len()];
        let mut remaining = rows.iter().fold(1usize, |total, &n| total.saturating_add(n)).saturating_mul(32);
        with alloc = self.alloc { cc.tasks.try_push(C::Eval(body.root, Mode::Value))?; }
        while let Some(task) = cc.tasks.pop() {
            remaining = remaining.checked_sub(1).ok_or(malformed("cyclic or excessively expanded expression graph"))?;
            if cc.tasks.len() > remaining {
                return Err(malformed("expression worklist exceeds the body expansion bound"));
            }
            if let Some(r) = typed.body.expr_ranges.get(task.expr().ix()) {
                cc.at = *r;
            }
            let (rs, ts, tg) = (cc.rs.len(), cc.tasks.len(), cc.targets.len());
            if let Err(s) = self.c(cc, code, task) {
                if cc.restart.is_some() {
                    return Ok(());
                }
                let (consumes, produces) = shape(task, &typed)?;
                cc.rs.truncate(rs.saturating_sub(host_index(consumes)));
                cc.tasks.truncate(ts);
                cc.targets.truncate(tg);
                self.late(code, cc, s)?;
                if produces {
                    let d = self.reg(cc, Kind::V)?;
                    with alloc = self.alloc { cc.rs.try_push(d)?; }
                }
            }
        }
        let v = cc.rs.pop().ok_or(malformed("the body left no value"))?;
        self.emit(code, cc, Op::Ret { src: v })?;
        // Check final column lengths as well as the indices emitted above.
        code.regs = code_index(cc.kinds.len())?;
        code_index(code.ops.len())?;
        code_index(code.u64s.len())?;
        code_index(code.lates.len())?;
        if cc.lists == u32::MAX {
            return Err(malformed("too many jump lists"));
        }
        Ok(())
    }

    // ---- Compile helpers ----

    fn reg(&self, cc: &mut Cc<'w, '_>, k: Kind) -> R<'a, Reg> {
        let i = code_index(cc.kinds.len())?;
        with alloc = self.alloc { cc.kinds.try_push(k)?; }
        Ok(i)
    }

    fn emit<A: Allocator + Clone>(&self, code: &mut Code<A>, cc: &mut Cc<'w, '_>, op: Op) -> R<'a, u32> {
        let i = code_index(code.ops.len())?;
        with alloc = code.alloc.handle() {
            code.at.try_reserve(1)?;
            code.ops.try_push(op)?;
            code.at.try_push(cc.at)?;
        }
        if matches!(op, Op::Spill { .. } | Op::Discr { .. } | Op::Load { .. } | Op::Build { .. } | Op::Update { .. } | Op::Repeat { .. } | Op::Call { .. } | Op::Intrinsic { .. } | Op::Borrow { .. } | Op::RawBorrow { .. }) {
            cc.temps += 1;
        }
        Ok(i)
    }

    fn emit_imm<A: Allocator + Clone>(&self, code: &mut Code<A>, cc: &mut Cc<'w, '_>, dst: Reg, t: PTy, input: Constant<'_>) -> R<'a, ()> {
        let value = cc.constants.intern(self.ground.view(), t, input)?;
        *cc.kinds.get_mut(host_index(dst)).ok_or(malformed("a missing destination register"))? = Kind::Constant(value);
        self.emit(code, cc, Op::Imm { dst, value })?;
        Ok(())
    }

    fn emit_unit<A: Allocator + Clone>(&mut self, code: &mut Code<A>, cc: &mut Cc<'w, '_>, dst: Reg) -> R<'a, ()> {
        let unit = self.ground.intern(PNode::Tuple(List::EMPTY)).map_err(super::ground_failure)?;
        self.emit_imm(code, cc, dst, unit, Constant::Zst)
    }

    fn emit_field<A: Allocator + Clone>(&self, code: &mut Code<A>, cc: &mut Cc<'w, '_>, dst: Reg, src: Reg, off: u64, tail: bool) -> R<'a, u32> {
        let op = match u32::try_from(off) {
            Ok(off) => Op::Field { dst, src, off, tail },
            Err(_) => {
                let k = code_index(code.u64s.len())?;
                with alloc = code.alloc.handle() { code.u64s.try_push(off)?; }
                Op::FieldWide { dst, src, k, tail }
            }
        };
        self.emit(code, cc, op)
    }

    fn emit_unsize<A: Allocator + Clone>(&self, code: &mut Code<A>, cc: &mut Cc<'w, '_>, dst: Reg, src: Reg, n: u64) -> R<'a, u32> {
        let op = match u32::try_from(n) {
            Ok(n) => Op::Unsize { dst, src, n },
            Err(_) => {
                let k = code_index(code.u64s.len())?;
                with alloc = code.alloc.handle() { code.u64s.try_push(n)?; }
                Op::UnsizeWide { dst, src, k }
            }
        };
        self.emit(code, cc, op)
    }

    pub(super) fn vtable_predicate(&self, t: PTy) -> R<'a, (ItemKey, List, List)> {
        self.object_principal(t)?.ok_or(unsupported("a trait object without a principal trait"))
    }

    /// PortableTys orders the principal before projections and auto traits.
    /// An auto-only object is a valid reflection query but has no table.
    pub(super) fn object_principal(&self, t: PTy) -> R<'a, Option<(ItemKey, List, List)>> {
        let view = self.ground.view();
        let PNode::Dynamic(l) = view.get(t).copied().ok_or(malformed("a type past the ground table"))? else {
            return Err(malformed("a trait object's principal asked of another type"));
        };
        let preds = type_list(view, l).ok_or(malformed("a trait object's predicates past the ground table"))?;
        let Some((&predicate, bounds)) = preds.split_first() else {
            return Err(unsupported("a trait object without a principal trait"));
        };
        let PNode::ExTrait(k, args) = self.node(predicate)? else {
            for &bound in preds {
                if !matches!(self.node(bound)?, PNode::ExAuto(_)) {
                    return Err(unsupported("a trait object without a principal trait"));
                }
            }
            return Ok(None);
        };
        for &bound in bounds {
            if !matches!(self.node(bound)?, PNode::ExAuto(_) | PNode::ExProj { .. }) {
                return Err(malformed("a trait object with an invalid additional predicate"));
            }
        }
        Ok(Some((k, args, l)))
    }

    /// Walks pointees `f` and `g` through matching struct tails (the Reference, "Unsized
    /// coercions": a struct whose last field involves `T`), returning the pair whose metadata
    /// the unsized wide pointer carries.
    fn unsize_tails_c(&mut self, mut f: PTy, mut g: PTy) -> R<'a, (PTy, PTy)> {
        const UNSIZE_DEPTH: u32 = 16;
        for _ in 0..UNSIZE_DEPTH {
            if f == g {
                return Ok((f, g));
            }
            let (PNode::Adt(k, _), PNode::Adt(k2, _)) = (self.node(f)?, self.node(g)?) else {
                return Ok((f, g));
            };
            if k != k2 {
                return Ok((f, g));
            }
            let adt = self.world.adt(k).ok_or(Stop::Refused(Refusal::Missing { what: "ADT definition", item: k }))?;
            if adt.kind != AdtKind::Struct || adt.variants.len() != 1 {
                return Err(unsupported("an unsizing of a pointee that is an enum or a union"));
            }
            let last = adt.variants.first().and_then(|v| v.fields.len.checked_sub(1))
                .ok_or(unsupported("an unsizing of a pointee struct without fields"))?;
            f = self.field_ty(f, 0, last)?;
            g = self.field_ty(g, 0, last)?;
        }
        Err(unsupported("an unsizing whose pointee passes through more struct tails than the bound"))
    }

    /// Unsizing coercion from ground type `ty` to `next` (array-to-slice, concrete-to-`dyn`,
    /// `dyn` upcast, pointee struct-tail unsizing, and nested `CoerceUnsized` structs such as
    /// `NonNull<T>` or `Pin<&T>`), peeled iteratively up to `UNSIZE_DEPTH` wrappers.
    fn unsize_c<A: Allocator + Clone>(&mut self, cc: &mut Cc<'w, '_>, code: &mut Code<A>, mut out: Reg, mut ty: PTy, mut next: PTy) -> R<'a, Reg> {
        const UNSIZE_DEPTH: u32 = 16;
        enum Wrap {
            Pat(PTy),
            Adt { next: PTy, coerced_fi: u32, coerced_ty: PTy, start: usize },
        }
        let mut wraps = scratch_vec::<Wrap>(self.alloc);
        let mut parts = scratch_vec::<(u32, Reg, PTy)>(self.alloc);
        let mut cur = None;
        for _ in 0..UNSIZE_DEPTH {
            if ty == next {
                cur = Some(out);
                break;
            }
            let pair = (self.node(ty)?, self.node(next)?);
            if let (PNode::Ref(_, f) | PNode::Ptr(_, f), PNode::Ref(_, g) | PNode::Ptr(_, g)) = pair {
                let (from, to) = self.unsize_tails_c(f, g)?;
                let tails = (self.node(from)?, self.node(to)?);
                let leaf = if let (PNode::Array(_, n), PNode::Slice(_)) = tails {
                    let src = self.as_value(cc, code, out, ty)?;
                    let n = self.len(n)?;
                    let dst = self.reg(cc, Kind::V)?;
                    self.emit_unsize(code, cc, dst, src, n)?;
                    dst
                } else if let (PNode::Dynamic(_), PNode::Dynamic(_)) = tails {
                    let src = self.as_value(cc, code, out, ty)?;
                    let k = u32::from_usize(code.dyn_upcasts.len()).ok_or(malformed("more trait-object upcasts than fit u32"))?;
                    with alloc = code.alloc.handle() { code.dyn_upcasts.try_push((from, to))?; }
                    let dst = self.reg(cc, Kind::V)?;
                    self.emit(code, cc, Op::UnsizeDynUpcast { dst, src, k })?;
                    dst
                } else if matches!(tails.1, PNode::Dynamic(_)) {
                    let src = self.as_value(cc, code, out, ty)?;
                    let k = u32::from_usize(code.vtables.len()).ok_or(malformed("more trait-object vtables than fit u32"))?;
                    with alloc = code.alloc.handle() { code.vtables.try_push(self.const_vtable(from, to)?)?; }
                    let dst = self.reg(cc, Kind::V)?;
                    self.emit(code, cc, Op::UnsizeDyn { dst, src, k })?;
                    dst
                } else if from == to {
                    self.as_value(cc, code, out, ty)?
                } else {
                    return Err(unsupported("an unsizing coercion other than to a slice or a trait object"));
                };
                cur = Some(leaf);
                break;
            } else if let (PNode::Pat(bs, ps), PNode::Pat(bt, pt)) = pair {
                let view = self.ground.view();
                let lps = type_list(view, ps).ok_or(malformed("a pattern type's ranges past the ground table"))?;
                let lpt = type_list(view, pt).ok_or(malformed("a pattern type's ranges past the ground table"))?;
                if lps != lpt {
                    return Err(unsupported("an unsizing between two pattern types of different patterns"));
                }
                out = self.as_place(cc, code, out, ty)?;
                with alloc = self.alloc { wraps.try_push(Wrap::Pat(bt))?; }
                ty = bs;
                next = bt;
            } else if let (PNode::Adt(k, _), PNode::Adt(k2, _)) = pair {
                if k != k2 {
                    return Err(unsupported("an unsizing coercion between distinct structs"));
                }
                let adt = self.world.adt(k).ok_or(Stop::Refused(Refusal::Missing { what: "ADT definition", item: k }))?;
                if adt.kind != AdtKind::Struct || adt.variants.len() != 1 {
                    return Err(unsupported("an unsizing coercion through an enum or a union"));
                }
                let nfields = self.variant_fields(ty, 0)?;
                let src_pl = self.as_place(cc, code, out, ty)?;
                // Do not reserve from a declared field count until the field rows have been read.
                let start = parts.len();
                let mut next_step: Option<(u32, Reg, PTy, PTy)> = None;
                for fi in 0..nfields {
                    let fty_s = self.field_ty(ty, 0, fi)?;
                    let fty_t = self.field_ty(next, 0, fi)?;
                    if fty_s == fty_t {
                        if self.size_align(fty_s)?.0 == 0 {
                            continue;
                        }
                        let soff = self.field_offset(ty, 0, fi)?;
                        let fpl = self.reg(cc, Kind::P)?;
                        self.emit_field(code, cc, fpl, src_pl, soff, false)?;
                        with alloc = self.alloc { parts.try_push((fi, fpl, fty_t))?; }
                    } else if self.size_align(fty_s)?.0 == 0 && self.size_align(fty_t)?.0 == 0 {
                        continue;
                    } else {
                        if next_step.is_some() {
                            return Err(unsupported("an unsizing coercion through a struct where more than one field differs"));
                        }
                        let soff = self.field_offset(ty, 0, fi)?;
                        let fpl = self.reg(cc, Kind::P)?;
                        self.emit_field(code, cc, fpl, src_pl, soff, false)?;
                        next_step = Some((fi, fpl, fty_s, fty_t));
                    }
                }
                let Some((coerced_fi, fpl, fty_s, fty_t)) = next_step else {
                    return Err(unsupported("an unsizing coercion through a struct where no field holding bytes differs"));
                };
                with alloc = self.alloc { wraps.try_push(Wrap::Adt { next, coerced_fi, coerced_ty: fty_t, start })?; }
                out = fpl;
                ty = fty_s;
                next = fty_t;
            } else {
                return Err(unsupported("an unsizing coercion of a value that is not a pointer or a struct holding one"));
            }
        }
        let Some(mut cur) = cur else {
            return Err(unsupported("an unsizing coercion through more nested structs than the bound"));
        };
        while let Some(wrap) = wraps.pop() {
            cur = match wrap {
                Wrap::Pat(bt) => self.as_place(cc, code, cur, bt)?,
                Wrap::Adt { next, coerced_fi, coerced_ty, start } => {
                    with alloc = self.alloc { parts.try_push((coerced_fi, cur, coerced_ty))?; }
                    let fields = parts.get(start..).ok_or(malformed("unsize fields past scratch storage"))?;
                    let built = self.build(cc, code, next, 0, fields, false)?;
                    parts.truncate(start);
                    built
                }
            };
        }
        Ok(cur)
    }

    /// Fn item type `ty`'s value as a fn pointer: the one reification, for the checker's
    /// `ReifyFnPointer` adjustment and for an `as` cast of a fn item (`id::<T> as fn(T) -> T`)
    /// alike. The record names the instance ([`ConstFn`]).
    fn reify<A: Allocator + Clone>(&mut self, code: &mut Code<A>, cc: &mut Cc<'w, '_>, ty: PTy) -> R<'a, Reg> {
        let PNode::FnDef(item, args) = self.node(ty)? else { return Err(malformed("a fn pointer made of a value that is not a fn item")) };
        let (item, args) = self.resolve(item, args)?;
        let key = self.instance(item, args)?;
        let k = u32::from_usize(code.fns.len()).ok_or(malformed("too many reified functions"))?;
        with alloc = code.alloc.handle() { code.fns.try_push(ConstFn { key, instance: blaze_build::Instance { item, args } })?; }
        let dst = self.reg(cc, Kind::V)?;
        self.emit(code, cc, Op::FnPtr { dst, k })?;
        Ok(dst)
    }

    fn late<A: Allocator + Clone>(&self, code: &mut Code<A>, cc: &mut Cc<'w, '_>, s: Stop<'a>) -> R<'a, ()> {
        // Storage availability is transient. Never publish it as an instruction
        // in a cached body, even if the current path would skip that instruction.
        if matches!(&s, Stop::Refused(Refusal::Unsupported {
            what: super::SCRATCH_CAPACITY | super::SCRATCH_REFUSED,
        })) {
            return Err(s);
        }
        let k = self.keep_late(code, Late::of(s))?;
        self.emit(code, cc, Op::Late { k })?;
        Ok(())
    }

    /// Keeps a stop in the code; a pending one makes the code incomplete (machine/late.rs).
    fn keep_late<A: Allocator + Clone>(&self, code: &mut Code<A>, l: Late) -> R<'a, u32> {
        let i = code_index(code.lates.len())?;
        if l.makes_incomplete(self.plant) {
            code.complete = false;
        }
        with alloc = code.alloc.handle() { code.lates.try_push(l)?; }
        Ok(i)
    }

    fn list(&self, cc: &mut Cc<'w, '_>) -> u32 {
        cc.lists = cc.lists.saturating_add(1);
        cc.lists
    }

    /// A jump to be patched later: its operation's index.
    fn jump<A: Allocator + Clone>(&self, code: &mut Code<A>, cc: &mut Cc<'w, '_>) -> R<'a, u32> {
        self.emit(code, cc, Op::Jump { to: u32::MAX })
    }

    /// Adds jump `op` to fixup list `list`.
    fn to_list(&self, cc: &mut Cc<'w, '_>, list: u32, op: u32) -> R<'a, ()> {
        with alloc = self.alloc { cc.fix.try_push((list, op))?; }
        Ok(())
    }

    /// Points every jump of `list` here.
    fn patch<A: Allocator + Clone>(&self, code: &mut Code<A>, cc: &mut Cc<'w, '_>, list: u32) -> R<'a, ()> {
        let mut i = 0;
        while let Some(&(owner, op)) = cc.fix.get(i) {
            if owner == list {
                self.patch_one(code, op)?;
                cc.fix.remove_swap(i);
            } else {
                i += 1;
            }
        }
        Ok(())
    }

    fn patch_one<A: Allocator + Clone>(&self, code: &mut Code<A>, op: u32) -> R<'a, ()> {
        let here = code_index(code.ops.len())?;
        let jump = code.ops.get_mut(host_index(op)).ok_or(malformed("a jump past the code"))?;
        set_target(jump, here);
        Ok(())
    }

    /// `t` of the body's type table, at the instance's arguments, in the ground table.
    fn cg(&mut self, cc: &mut Cc<'w, '_>, t: PTy) -> R<'a, PTy> {
        if let Some(&c) = cc.tys.get(host_index(t.0)) {
            if c != u32::MAX {
                return Ok(PTy(c));
            }
        }
        // Missing owner facts and unanswered projections can be retried (machine/late.rs).
        let out = blaze_build::ground(cc.typed.types, t, cc.args, self.ground, self.alloc, self.world).map_err(|e| {
            Stop::Refused(layout::ground_refusal(&e, None, Refusal::Unsupported {
                what: "a type with no ground form (an alias, an opaque type, a closure)",
            }))
        })?;
        if cc.tys.len() <= host_index(t.0) {
            let len = host_index(t.0).checked_add(1).ok_or(malformed("type index overflows host size"))?;
            with alloc = self.alloc { cc.tys.try_resize(len, u32::MAX)?; }
        }
        *cc.tys.get_mut(host_index(t.0)).ok_or(malformed("a type past the ground cache"))? = out.0;
        Ok(out)
    }

    fn ety_c(&mut self, cc: &mut Cc<'w, '_>, e: ExprId) -> R<'a, PTy> {
        let t = *cc.typed.expr_ty.get(e.ix()).ok_or(malformed("an expression with no type"))?;
        self.cg(cc, t)
    }

    fn final_ty_c(&mut self, cc: &mut Cc<'w, '_>, e: ExprId) -> R<'a, PTy> {
        let typed = cc.typed;
        let r = typed.adjust_rows(e);
        match r.end.checked_sub(1).filter(|&l| l >= r.start) {
            Some(last) => self.cg(cc, *typed.adjusts.2.get(last).ok_or(malformed("a missing adjustment type"))?),
            None => self.ety_c(cc, e),
        }
    }

    fn expr_c(&self, cc: &Cc<'w, '_>, e: ExprId) -> R<'a, Expr> {
        cc.typed.body.exprs.get(e.ix()).copied().ok_or(malformed("an expression past the body"))
    }

    fn expr_def_c(&self, cc: &Cc<'w, '_>, e: ExprId) -> R<'a, Option<Def>> {
        let t = &cc.typed;
        rows(t.expr_defs.0, e).next()
            .map(|i| t.expr_defs.1.get(i).copied().ok_or(malformed("a missing expression definition")))
            .transpose()
    }

    /// The ground arguments a value path gives the constant it names, when the path itself
    /// says them: `<Q as Trait<A..>>::NAME` with ONE segment after the anchor. The Reference,
    /// "Paths", "Qualified paths": "Fully qualified paths allow for disambiguating the path
    /// for trait implementations and for specifying canonical paths": the constant is
    /// `Trait`'s own `NAME` (the checker records `Def::Const` of the TRAIT's item:
    /// blaze-typeck rules/lit_path.rs `anchored_value`) at `Self = Q` followed by the
    /// arguments written on the trait's path. So the list is `[Q, A..]`, each grounded at
    /// this instance's arguments, and the caller asks [`ConstWorld::resolve`] for the impl's
    /// item, as for a call (the pinned core, library/core/src/mem/mod.rs: `size_of::<T>()`
    /// is `<T as SizedTypeProperties>::SIZE`, which has a value only at a ground `T`).
    ///
    /// Called only when the checker recorded no arguments. Every other path gives `List::EMPTY`.
    /// A trait parameter after `Self` that the path does not write (a default, or one the
    /// checker inferred) is not in the list: the world's `resolve` is asked with what is
    /// written and refuses a list it cannot select by, never a guessed impl.
    fn qualified_const_args(&mut self, cc: &Cc<'w, '_>, p: blaze_typeck::PathIdx) -> R<'a, List> {
        let body = cc.typed.body;
        let bp = body.paths.get(p.ix()).copied().ok_or(malformed("a path past the body"))?;
        let Some(anchor) = bp.anchor else { return Ok(List::EMPTY) };
        let Some(trait_path) = anchor.trait_ else { return Ok(List::EMPTY) };
        if bp.segments.len != 1 {
            return Ok(List::EMPTY);
        }
        let tp = body.paths.get(trait_path.ix()).copied().ok_or(malformed("a trait's path past the body"))?;
        let segments = body.segments.get(checked_range(tp.segments)?).ok_or(malformed("a trait path's segments past the body"))?;
        let written: &[PTy] = match segments.last() {
            Some(s) => body.type_lists.get(checked_range(s.generic_args)?).ok_or(malformed("a trait path's arguments past the body"))?,
            None => &[],
        };
        let no_ground = "a qualified constant path `<T as Trait>::NAME` whose type has no ground form (a hole `_`, an alias, an opaque type)";
        let mut all = scratch_vec::<PTy>(self.alloc);
        with alloc = self.alloc { all.try_push(blaze_build::ground(body.types, anchor.ty, cc.args, self.ground, self.alloc, self.world)
            .map_err(|e| Stop::Refused(layout::ground_refusal(&e, None, Refusal::Unsupported { what: no_ground })))?)?; }
        for &t in written {
            with alloc = self.alloc { all.try_push(blaze_build::ground(body.types, t, cc.args, self.ground, self.alloc, self.world)
                .map_err(|e| Stop::Refused(layout::ground_refusal(&e, None, Refusal::Unsupported { what: no_ground })))?)?; }
        }
        self.ground.intern_list(&all).map_err(|error| Stop::Refused(super::ground_failure(error)))
    }

    /// Expression and pattern paths must name the same instance after substitution.
    /// The checker records inferred arguments as well as those written on the path.
    fn const_path<A: Allocator + Clone>(
        &mut self, cc: &mut Cc<'w, '_>, code: &mut Code<A>, item: ItemKey,
        path: blaze_typeck::PathIdx, recorded: List, ty: PTy,
    ) -> R<'a, Reg> {
        let args = if recorded.len == 0 {
            self.qualified_const_args(cc, path)?
        } else {
            let types = cc.typed.types;
            let recorded = type_list(types, recorded).ok_or(malformed("a constant path's arguments past the record's types"))?;
            let no_ground = "a constant path's recorded arguments with no ground form (a hole `_`, an alias, an opaque type)";
            let mut all = scratch_vec::<PTy>(self.alloc);
            for &arg in recorded {
                with alloc = self.alloc { all.try_push(blaze_build::ground(types, arg, cc.args, self.ground, self.alloc, self.world)
                    .map_err(|e| Stop::Refused(layout::ground_refusal(&e, None, Refusal::Unsupported { what: no_ground })))?)?; }
            }
            self.ground.intern_list(&all).map_err(super::ground_failure)?
        };
        let (item, args) = if args.len == 0 { (item, List::EMPTY) } else { self.resolve(item, args)? };
        let key = RecordKey::for_target_layout(self.instance(item, args)?, self.target);
        let k = code_index(code.consts.len())?;
        with alloc = code.alloc.handle() { code.consts.try_push((item, args, key))?; }
        let dst = self.reg(cc, Kind::P)?;
        self.emit(code, cc, Op::Const { dst, k, ty })?;
        Ok(dst)
    }

    /// The value of const generic parameter `i` at this instance: its ground argument, a
    /// `ConstValue` whose bits are the scalar (blaze-typeck portable.rs: little-endian as
    /// this evaluator writes them). An argument that is not a value is malformed: the
    /// evaluation runs at ground arguments, and the checker typed the path as a value only
    /// for a const parameter.
    fn const_param_value(&mut self, cc: &Cc<'w, '_>, i: u32) -> R<'a, u128> {
        let arg = *cc.args.get(host_index(i)).ok_or(malformed("a const parameter past the instance's arguments"))?;
        let PNode::ConstValue { ty, bits } = self.node(arg)? else {
            return Err(malformed("a const parameter whose argument at the instance is not a value"));
        };
        let node = self.node(ty)?;
        Ok(match node {
            PNode::Bool | PNode::Char => bits,
            PNode::Int(_) | PNode::Uint(_) => {
                let (width, _) = int_info_for_layout(node, self.target).ok_or(malformed("a const parameter's integer type with no size"))?;
                mask(bits, width)
            }
            // Under `adt_const_params` the bits are a fieldless enum's variant index, not its
            // stored tag: building that value is not written yet.
            PNode::Adt(..) => return Err(unsupported("a const parameter of an enum type (`adt_const_params`) as a value in a constant")),
            PNode::Float(_) | PNode::Str | PNode::Never | PNode::Tuple(_) | PNode::Record(..)
            | PNode::Union(_) | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..)
            | PNode::Array(..) | PNode::Slice(_) | PNode::Pat(..)
            | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..)
            | PNode::Coroutine { .. } | PNode::Param(_) | PNode::Alias { .. } | PNode::Opaque(..)
            | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(_)
            | PNode::Dynamic(_) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_)
            | PNode::Foreign(_) => return Err(malformed("a const parameter's value of a type that is not bool, char, an integer or an enum")),
        })
    }

    fn pat_def_c(&self, cc: &Cc<'w, '_>, p: PatId) -> R<'a, Option<Def>> {
        let t = &cc.typed;
        rows(t.pat_defs.0, p).next()
            .map(|i| t.pat_defs.1.get(i).copied().ok_or(malformed("a missing pattern definition")))
            .transpose()
    }

    fn union_pat_c(&self, cc: &Cc<'w, '_>, p: PatId) -> Option<UnionPat> {
        let t = &cc.typed;
        let i = t.union_pats.0.binary_search(&p).ok()?;
        t.union_pats.1.get(i).copied()
    }

    fn record_names_c(&self, cc: &Cc<'w, '_>, schema: RecordSchema) -> R<'a, cap::Vec<Name>> {
        let names = self
            .ground
            .view()
            .record_names(schema)
            .or_else(|| cc.typed.types.record_names(schema))
            .ok_or(malformed("a structural record schema missing its field names"))?;
        Ok(with alloc = self.alloc { cap::Vec::try_from_slice(names) }?)
    }

    fn record_field_index_c(&self, cc: &Cc<'w, '_>, schema: RecordSchema, name: Name) -> R<'a, u32> {
        self.ground
            .view()
            .record_field_index(schema, name)
            .or_else(|| cc.typed.types.record_field_index(schema, name))
            .ok_or(malformed("a structural record field name its schema lacks"))
    }

    /// Binds pattern `p` (of binding type `lt`, by reference when `by_ref`) from place `pl`.
    fn bind_at<A: Allocator + Clone>(&mut self, cc: &mut Cc<'w, '_>, code: &mut Code<A>, p: PatId, pl: Reg, lt: PTy, by_ref: bool) -> R<'a, ()> {
        let target = if by_ref {
            let PNode::Ref(mutbl, pointee) = self.node(lt)? else {
                return Err(malformed("a by-reference binding without a reference type"));
            };
            let kind = match mutbl {
                Mutbl::Mut => BorrowKind::Mutable,
                Mutbl::Not => BorrowKind::SharedBinding,
            };
            Some((kind, pointee))
        } else {
            None
        };
        match self.home(cc, &mut code.slots, p)? {
            Home::Reg(r) => {
                if let Some((kind, pointee)) = target {
                    self.emit_borrow(code, cc, r, pl, Meta::Keep, pointee, kind)?;
                } else {
                    let ty = self.ty(code, lt)?;
                    self.emit(code, cc, Op::Load { dst: r, src: pl, ty })?;
                }
            }
            Home::Slot(_) => {
                let local = self.local_place(cc, code, p)?;
                if let Some((kind, pointee)) = target {
                    let b = self.reg(cc, Kind::V)?;
                    self.emit_borrow(code, cc, b, pl, Meta::Keep, pointee, kind)?;
                    let ty = self.ty(code, lt)?;
                    self.emit(code, cc, Op::Store { place: local, src: b, ty })?;
                } else {
                    let ty = self.ty(code, lt)?;
                    self.emit(code, cc, Op::Copy { dst: local, src: pl, ty })?;
                }
            }
            Home::None => return Err(malformed("a binding with no home")),
        }
        Ok(())
    }

    /// Remaps a structural union at place `src_pl` (of ground type `src_ty`) into a value of
    /// ground union type `dst_ty`, copying whichever member appears in both. When `on_miss` is
    /// `Some(fail)`, a source variant absent from `dst_ty` jumps to fixup list `fail`
    /// (`UnionPat::Residual`); when `None`, it stops with `Refusal::Unreachable`
    /// (`AdjustKind::UnionWiden`).
    fn remap_union<A: Allocator + Clone>(
        &mut self,
        cc: &mut Cc<'w, '_>,
        code: &mut Code<A>,
        src_pl: Reg,
        src_ty: PTy,
        dst_ty: PTy,
        on_miss: Option<u32>,
    ) -> R<'a, Reg> {
        if src_ty == dst_ty {
            return self.as_value(cc, code, src_pl, src_ty);
        }
        let PNode::Union(src_l) = self.node(src_ty)? else {
            return Err(malformed("a union remap from a type that is not a structural union"));
        };
        let PNode::Union(dst_l) = self.node(dst_ty)? else {
            return Err(malformed("a union remap to a type that is not a structural union"));
        };
        let alloc = self.alloc;
        let view = self.ground.view();
        let src = type_list(view, src_l).ok_or(malformed("a source union's members past the ground table"))?;
        let dst = type_list(view, dst_l).ok_or(malformed("a target union's members past the ground table"))?;
        let src_members = with alloc = alloc { cap::Vec::try_from_slice(src) }?;
        let src_members = LinearGuard::new(src_members, move |v| v.drop_with(alloc));
        let dst_members = with alloc = alloc { cap::Vec::try_from_slice(dst) }?;
        let dst_members = LinearGuard::new(dst_members, move |v| v.drop_with(alloc));
        if let [only] = src_members.as_slice() {
            let Some(j_idx) = dst_members.iter().position(|dm| dm == only) else {
                let dst = self.reg(cc, Kind::V)?;
                match on_miss {
                    Some(fail) => {
                        let jmp = self.jump(code, cc)?;
                        self.to_list(cc, fail, jmp)?;
                    }
                    None => {
                        let k = self.keep_late(code, Late::Final(Refusal::Unreachable))?;
                        self.emit(code, cc, Op::Late { k })?;
                    }
                }
                return Ok(dst);
            };
            let j = u32::from_usize(j_idx).ok_or(malformed("a union variant index past `u32`"))?;
            let soff = self.field_offset(src_ty, 0, 0)?;
            let fpl = self.reg(cc, Kind::P)?;
            self.emit_field(code, cc, fpl, src_pl, soff, false)?;
            return self.build(cc, code, dst_ty, j, &[(0, fpl, *only)], false);
        }
        let src_e = self.enum_facts(code, src_ty)?;
        let facts = *code
            .enums
            .get(host_index(src_e))
            .ok_or(malformed("an enum past its code"))?;
        if facts.tag_at().is_none() {
            let index = facts.variant(0, &code.discrs)?;
            let idx_usize = host_index(index);
            let found = src_members
                .get(idx_usize)
                .copied()
                .and_then(|sm| dst_members.iter().position(|&dm| dm == sm).map(|j| (sm, j)));
            let Some((sm, j_idx)) = found else {
                let dst = self.reg(cc, Kind::V)?;
                match on_miss {
                    Some(fail) => {
                        let jmp = self.jump(code, cc)?;
                        self.to_list(cc, fail, jmp)?;
                    }
                    None => {
                        let k = self.keep_late(code, Late::Final(Refusal::Unreachable))?;
                        self.emit(code, cc, Op::Late { k })?;
                    }
                }
                return Ok(dst);
            };
            let j = u32::from_usize(j_idx).ok_or(malformed("a union variant index past `u32`"))?;
            let soff = self.field_offset(src_ty, index, 0)?;
            let fpl = self.reg(cc, Kind::P)?;
            self.emit_field(code, cc, fpl, src_pl, soff, false)?;
            return self.build(cc, code, dst_ty, j, &[(0, fpl, sm)], false);
        }
        let dst = self.reg(cc, Kind::V)?;
        let done = self.list(cc);
        for (i_idx, &sm) in src_members.iter().enumerate() {
            let Some(j_idx) = dst_members.iter().position(|&dm| dm == sm) else { continue };
            let i = u32::from_usize(i_idx).ok_or(malformed("a union variant index past `u32`"))?;
            let j = u32::from_usize(j_idx).ok_or(malformed("a union variant index past `u32`"))?;
            let next_arm = self.list(cc);
            self.if_variant(cc, code, src_pl, src_ty, i, next_arm)?;
            let soff = self.field_offset(src_ty, i, 0)?;
            let fpl = self.reg(cc, Kind::P)?;
            self.emit_field(code, cc, fpl, src_pl, soff, false)?;
            let built = self.build(cc, code, dst_ty, j, &[(0, fpl, sm)], false)?;
            self.emit(code, cc, Op::Move { dst, src: built })?;
            let jmp = self.jump(code, cc)?;
            self.to_list(cc, done, jmp)?;
            self.patch(code, cc, next_arm)?;
        }
        match on_miss {
            Some(fail) => {
                let jmp = self.jump(code, cc)?;
                self.to_list(cc, fail, jmp)?;
            }
            None => {
                let k = self.keep_late(code, Late::Final(Refusal::Unreachable))?;
                self.emit(code, cc, Op::Late { k })?;
            }
        }
        self.patch(code, cc, done)?;
        Ok(dst)
    }

    pub(super) fn pointee_align(&mut self, pointee: PTy) -> R<'a, u8> {
        if matches!(self.node(pointee)?, PNode::Foreign(..)) {
            return Ok(0);
        }
        let (mut cx, layout) = self.cx();
        Ok(layout.place_align(pointee, &mut cx)?)
    }

    fn emit_borrow<A: Allocator + Clone>(
        &mut self, code: &mut Code<A>, cc: &mut Cc<'w, '_>, dst: Reg, src: Reg, meta: Meta, pointee: PTy, kind: BorrowKind,
    ) -> R<'a, ()> {
        let align = self.pointee_align(pointee)?;
        self.emit(code, cc, Op::Borrow { dst, src, meta, pointee, align, kind })?;
        Ok(())
    }

    /// A projection must retain the alignment of the dereferenced type.
    fn emit_deref<A: Allocator + Clone>(
        &mut self, code: &mut Code<A>, cc: &mut Cc<'w, '_>, dst: Reg, src: Reg, pointee: PTy,
    ) -> R<'a, ()> {
        let align = self.pointee_align(pointee)?;
        self.emit(code, cc, Op::Deref { dst, src, align })?;
        Ok(())
    }

    /// The type facts of `t`, kept in the code's table.
    fn ty<A: Allocator + Clone>(&mut self, code: &mut Code<A>, t: PTy) -> R<'a, u32> {
        let info = self.tyinfo(t)?;
        if let Some(i) = code.tys.iter().position(|x| *x == info) {
            return code_index(i);
        }
        let index = code_index(code.tys.len())?;
        with alloc = code.alloc.handle() { code.tys.try_push(info)?; }
        Ok(index)
    }

    /// Whether binding `p` of type `t` can be a register: never taken by address, and not an
    /// aggregate.
    fn reg_home(&mut self, cc: &mut Cc<'w, '_>, p: PatId, t: PTy) -> R<'a, bool> {
        if cc.addressed.get(p.ix()).copied().unwrap_or(true) {
            return Ok(false);
        }
        Ok(!matches!(self.repr(t), Ok(Repr::Mem(_)) | Err(_)))
    }

    /// Canonical binding `PatId` for `p`: maps a secondary `Pat::Bind` inside a `Pat::Or`
    /// to the first binding of the same name within that enclosing outermost `Pat::Or`.
    fn canon(cc: &Cc<'w, '_>, p: PatId) -> PatId {
        cc.or_canon.get(p.ix()).copied().unwrap_or(p)
    }

    /// Maps every secondary `Pat::Bind` inside any `Pat::Or` under `top` to the first binding
    /// of the same name within its enclosing outermost `Pat::Or` (pre-order, left to right),
    /// matching Rust's rule that every alternative of an or-pattern binds the same variable.
    fn record_or_bindings(&self, cc: &mut Cc<'w, '_>, top: PatId) -> R<'a, ()> {
        let body = cc.typed.body;
        let mut todo = scratch_vec::<PatId>(self.alloc);
        with alloc = self.alloc { todo.try_push(top)?; }
        let push_children = |pat: Pat, out: &mut cap::Vec<PatId>| -> R<'a, ()> {
            match pat {
                Pat::Bind { sub: Some(s), .. } => with alloc = self.alloc { out.try_push(s)?; },
                Pat::Ref { inner, .. } => with alloc = self.alloc { out.try_push(inner)?; },
                Pat::Tuple { elems, .. } | Pat::TupleStruct { elems, .. } | Pat::Slice { elems, .. } | Pat::Or { alts: elems } => {
                    let ps = body.pat_lists.get(checked_range(elems)?).ok_or(malformed("patterns past their column"))?;
                    for &s in ps.iter().rev() {
                        with alloc = self.alloc { out.try_push(s)?; }
                    }
                }
                Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                    let fps = body.field_pats.get(checked_range(fields)?).ok_or(malformed("field patterns past their column"))?;
                    for fp in fps.iter().rev() {
                        with alloc = self.alloc { out.try_push(fp.pat)?; }
                    }
                }
                Pat::Bind { sub: None, .. } | Pat::Missing | Pat::Wild | Pat::Lit(_)
                | Pat::NegLit(_) | Pat::Path(_) | Pat::Range { .. } | Pat::Regex { .. } => {}
            }
            Ok(())
        };
        let mut steps = 0usize;
        while let Some(q) = todo.pop() {
            steps += 1;
            if steps > body.pats.len() + 1 || todo.len() > body.pats.len() {
                return Err(malformed("a cyclic pattern"));
            }
            let pat = body.pats.get(q.ix()).copied().ok_or(malformed("a pattern past the body"))?;
            if matches!(pat, Pat::Or { .. }) {
                if cc.or_canon.is_empty() {
                    with alloc = self.alloc { cc.or_canon.try_reserve(body.pats.len())?; }
                    for i in 0..body.pats.len() {
                        with alloc = self.alloc { cc.or_canon.try_push(PatId(u32::from_usize(i).ok_or(malformed("pattern count past u32"))?))?; }
                    }
                }
                let mut firsts = scratch_vec::<(Name, PatId)>(self.alloc);
                let mut or_todo = scratch_vec::<PatId>(self.alloc);
                with alloc = self.alloc { or_todo.try_push(q)?; }
                let mut or_steps = 0usize;
                while let Some(oq) = or_todo.pop() {
                    or_steps += 1;
                    if or_steps > body.pats.len() + 1 || or_todo.len() > body.pats.len() {
                        return Err(malformed("a cyclic or-pattern"));
                    }
                    let opat = body.pats.get(oq.ix()).copied().ok_or(malformed("a pattern past the body"))?;
                    if let Pat::Bind { name, .. } = opat {
                        match firsts.iter().find(|&&(n, _)| n == name) {
                            Some(&(_, first)) => {
                                if let Some(slot) = cc.or_canon.get_mut(oq.ix()) {
                                    *slot = first;
                                }
                            }
                            None => with alloc = self.alloc { firsts.try_push((name, oq))?; },
                        }
                    }
                    push_children(opat, &mut or_todo)?;
                }
                continue;
            }
            push_children(pat, &mut todo)?;
        }
        Ok(())
    }

    /// Binding `p`'s home, made when first asked.
    fn home(&mut self, cc: &mut Cc<'w, '_>, code_slots: &mut u32, p: PatId) -> R<'a, Home> {
        let p = Self::canon(cc, p);
        let h = *cc.homes.get(p.ix()).ok_or(malformed("a pattern past the body"))?;
        if h != Home::None {
            return Ok(h);
        }
        let lt = *cc.typed.local_ty.get(p.ix()).ok_or(malformed("a pattern with no type"))?;
        let t = self.cg(cc, lt)?;
        let simple = matches!(cc.typed.body.pats.get(p.ix()), Some(Pat::Bind { ann: blaze_typeck::BindAnn { by_ref: None, .. }, .. }));
        let h = if simple && self.reg_home(cc, p, t)? {
            let r = self.reg(cc, Kind::Local(p))?;
            Home::Reg(r)
        } else {
            *code_slots = code_slots.checked_add(1).ok_or(malformed("too many local slots"))?;
            Home::Slot(*code_slots - 1)
        };
        *cc.homes.get_mut(p.ix()).ok_or(malformed("a pattern past the body"))? = h;
        Ok(h)
    }

    /// The place of a memory local, or a restart when it is a register.
    fn local_place<A: Allocator + Clone>(&mut self, cc: &mut Cc<'w, '_>, code: &mut Code<A>, p: PatId) -> R<'a, Reg> {
        let p = Self::canon(cc, p);
        match self.home(cc, &mut code.slots, p)? {
            Home::Slot(slot) => {
                let lt = *cc.typed.local_ty.get(p.ix()).ok_or(malformed("a local with no type"))?;
                let t = self.cg(cc, lt)?;
                let ty = self.ty(code, t)?;
                let dst = self.reg(cc, Kind::P)?;
                self.emit(code, cc, Op::Local { dst, slot, ty })?;
                Ok(dst)
            }
            Home::None | Home::Reg(_) => {
                cc.restart = Some(p);
                Err(malformed("a register local taken by address"))
            }
        }
    }

    /// Register `r` as a value (a copy of a register local's).
    fn as_value<A: Allocator + Clone>(&mut self, cc: &mut Cc<'w, '_>, code: &mut Code<A>, r: Reg, t: PTy) -> R<'a, Reg> {
        Ok(match *cc.kinds.get(host_index(r)).ok_or(malformed("a value register past the frame"))? {
            Kind::V | Kind::Constant(_) => r,
            Kind::Local(_) => {
                let dst = self.reg(cc, Kind::V)?;
                self.emit(code, cc, Op::Move { dst, src: r })?;
                dst
            }
            Kind::P => {
                let ty = self.ty(code, t)?;
                let dst = self.reg(cc, Kind::V)?;
                self.emit(code, cc, Op::Load { dst, src: r, ty })?;
                dst
            }
        })
    }

    /// Register `r` as a place.
    fn as_place<A: Allocator + Clone>(&mut self, cc: &mut Cc<'w, '_>, code: &mut Code<A>, r: Reg, t: PTy) -> R<'a, Reg> {
        Ok(match *cc.kinds.get(host_index(r)).ok_or(malformed("a place register past the frame"))? {
            Kind::P => r,
            Kind::Local(p) => {
                cc.restart = Some(p);
                return Err(malformed("a register local taken by address"));
            }
            Kind::V | Kind::Constant(_) => {
                let ty = self.ty(code, t)?;
                let dst = self.reg(cc, Kind::P)?;
                self.emit(code, cc, Op::Spill { dst, src: r, ty })?;
                dst
            }
        })
    }

    fn pop_r(&self, cc: &mut Cc<'w, '_>) -> R<'a, Reg> {
        cc.rs.pop().ok_or(malformed("the value stack ran out"))
    }

    /// Whether `e`, through parentheses, is a local kept in a register, with no adjustment.
    fn reg_local(&self, cc: &Cc<'w, '_>, mut e: ExprId) -> Option<Reg> {
        for _ in 0..cc.typed.body.exprs.len() {
            if !cc.typed.adjust_rows(e).is_empty() {
                return None;
            }
            let expr = cc.typed.body.exprs.get(e.ix())?;
            if let Expr::Paren(i) = expr {
                e = *i;
                continue;
            }
            let Expr::Local(p) = expr else { return None };
            let p = Self::canon(cc, *p);
            return match cc.homes.get(p.ix())? {
                Home::Reg(r) => Some(*r),
                Home::None | Home::Slot(_) => None,
            };
        }
        None
    }

    /// Check the operand before allowing a temporary to outlive its frame. An inline const
    /// cannot capture locals. Nested references and call targets were checked during lowering.
    fn borrow_kind(&self, cc: &Cc<'w, '_>, operand: ExprId, mutbl: Mutbl) -> R<'a, BorrowKind> {
        if mutbl == Mutbl::Mut {
            return Ok(BorrowKind::Mutable);
        }
        let body = cc.typed.body;
        let mut work = scratch_vec::<ExprId>(self.alloc);
        with alloc = self.alloc { work.try_push(operand)?; }
        let mut fuel = body.exprs.len();
        while let Some(e) = work.pop() {
            fuel = fuel.checked_sub(1).ok_or(malformed("cyclic promotion operand"))?;
            let expr = self.expr_c(cc, e)?;
            let calls = matches!(expr, Expr::Call { .. } | Expr::MethodCall { .. }) || !rows(cc.typed.callees.0, e).is_empty();
            if calls && cc.promotion.get(e.ix()) != Some(&true) {
                return Ok(BorrowKind::Shared);
            }
            for i in cc.typed.adjust_rows(e) {
                let adj = cc.typed.adjusts.1.get(i).ok_or(malformed("a missing adjustment kind"))?;
                if matches!(adj, AdjustKind::Borrow { mutbl: Mutbl::Mut, .. } | AdjustKind::Deref { overloaded: Some(Mutbl::Mut) }) {
                    return Ok(BorrowKind::Shared);
                }
            }
            with alloc = self.alloc {
                match expr {
                    Expr::Lit(_) | Expr::ConstBlock { .. } => {}
                    Expr::Path(_) => {
                        if !matches!(self.expr_def_c(cc, e)?, Some(Def::Const(_) | Def::TyParam(_) | Def::Ctor { .. })) {
                            return Ok(BorrowKind::Shared);
                        }
                    }
                    Expr::Paren(x) | Expr::Unary { operand: x, .. } | Expr::Cast { operand: x, .. }
                    | Expr::Field { base: x, .. } | Expr::TupleField { base: x, .. } => work.try_push(x)?,
                    // The count is a separate constant context, already part of the ground type.
                    Expr::Repeat { elem, .. } => work.try_push(elem)?,
                    Expr::Binary { lhs, rhs, .. } | Expr::Index { base: lhs, index: rhs } => {
                        work.try_push(lhs)?;
                        work.try_push(rhs)?;
                    }
                    Expr::Tuple { elems } | Expr::Array { elems } | Expr::Call { args: elems, .. } | Expr::MethodCall { args: elems, .. } => {
                        if let Expr::Call { mut callee, .. } = expr {
                            while let Expr::Paren(inner) = self.expr_c(cc, callee)? {
                                fuel = fuel.checked_sub(1).ok_or(malformed("cyclic callee parentheses"))?;
                                callee = inner;
                            }
                            if !matches!(self.expr_c(cc, callee)?, Expr::Path(_)) {
                                return Ok(BorrowKind::Shared);
                            }
                        } else if let Expr::MethodCall { receiver, .. } = expr {
                            work.try_push(receiver)?;
                        }
                        work.try_extend_from_slice(body.expr_lists.get(checked_range(elems)?).ok_or(malformed("a list past `expr_lists`"))?)?;
                    }
                    Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
                        if let Some(b) = base.expr() {
                            work.try_push(b)?;
                        }
                        for fi in body.field_inits.get(checked_range(fields)?).ok_or(malformed("field inits past their column"))? {
                            work.try_push(fi.expr)?;
                        }
                    }
                    Expr::Ref { mutbl: Mutbl::Not, .. } if cc.promotion.get(e.ix()) == Some(&true) => {}
                    Expr::Missing | Expr::Local(_) | Expr::Block { .. } | Expr::If { .. } | Expr::Let { .. }
                    | Expr::Match { .. } | Expr::Loop { .. } | Expr::Break { .. } | Expr::Continue { .. }
                    | Expr::Return { .. } | Expr::Become { .. } | Expr::Assign { .. } | Expr::AssignOp { .. }
                    | Expr::Ref { .. } | Expr::RawRef { .. } | Expr::OutRef { .. } | Expr::Closure { .. }
                    | Expr::FormatArgs { .. } | Expr::Await(_) | Expr::Do(_) | Expr::Defer(_) | Expr::AsyncBlock { .. }
                    | Expr::Underscore | Expr::OffsetOf { .. } | Expr::Asm { .. } => return Ok(BorrowKind::Shared),
                }
            }
            if work.len() > fuel {
                return Err(malformed("an oversized promotion worklist"));
            }
        }
        Ok(BorrowKind::SharedPromoted)
    }

    /// Whether `e` is a place expression (the Reference, "Place Expressions and Value Expressions").
    fn natural_c(&self, cc: &Cc<'w, '_>, mut e: ExprId) -> R<'a, Mode> {
        for _ in 0..cc.typed.body.exprs.len() {
            let expr = self.expr_c(cc, e)?;
            if let Expr::Paren(i) = expr {
                e = i;
                continue;
            }
            let place = matches!(expr, Expr::Local(_) | Expr::Field { .. } | Expr::TupleField { .. }
                | Expr::Index { .. } | Expr::Unary { op: UnOp::Deref, .. })
                || (matches!(expr, Expr::Path(_)) && matches!(self.expr_def_c(cc, e)?, Some(Def::Static(..) | Def::Const(_))));
            return Ok(if place { Mode::Place } else { Mode::Value });
        }
        Err(malformed("cyclic parentheses"))
    }

    /// A literal's value at type `t` as an operation; `neg`: under a unary minus.
    fn lit_op<A: Allocator + Clone>(&mut self, cc: &mut Cc<'w, '_>, code: &mut Code<A>, l: Lit, src: &str, t: PTy, neg: bool) -> R<'a, Reg> {
        let dst = self.reg(cc, Kind::V)?;
        let node = self.node(t)?;
        let v = match l {
            Lit::Bool(b) => u128::from(b),
            Lit::Int(_) => {
                let v = lit::int(src).map_err(Refusal::Literal)?;
                if let PNode::Float(f) = node {
                    // Rounded once from the integer, at every float width.
                    Format::of(f).from_int(neg, v)
                } else {
                    // The overflowing_literals lint is separate. The unary minus on a literal
                    // uses the target bit pattern, including the signed minimum.
                    let (bits, _) = int_info_for_layout(node, self.target).ok_or(malformed("an integer literal of a type that is not an integer"))?;
                    mask(if neg { v.wrapping_neg() } else { v }, bits)
                }
            }
            Lit::Float(_) => {
                let PNode::Float(f) = node else { return Err(malformed("a float literal of a type that is not a float")) };
                let fm = Format::of(f);
                let bits = match f {
                    FloatTy::F32 if src.len() <= lit::FLOAT_BUF_LEN => u128::from(lit::float(src, false).map_err(Refusal::Literal)?),
                    FloatTy::F64 if src.len() <= lit::FLOAT_BUF_LEN => u128::from(lit::float(src, true).map_err(Refusal::Literal)?),
                    // The host parser's token buffer has a fixed capacity.
                    FloatTy::F16 | FloatTy::F32 | FloatTy::F64 | FloatTy::F128 => fm.parse(src, self.alloc)?,
                };
                let sign = if neg { fm.sign() } else { 0 };
                bits ^ sign
            }
            Lit::Char => u128::from(lit::char(src).map_err(Refusal::Literal)?),
            Lit::Str | Lit::ByteStr(_) | Lit::CStr => {
                let bytes = lit::bytes(src, self.alloc, matches!(l, Lit::CStr))?;
                let kind = if matches!(l, Lit::Str | Lit::CStr) {
                    StrKind::Wide
                } else if let PNode::Ref(_, inner) = node {
                    if matches!(self.node(inner)?, PNode::Slice(_)) { StrKind::Wide } else { StrKind::Thin }
                } else if matches!(node, PNode::Array(..)) {
                    if bytes.is_empty() {
                        self.emit_imm(code, cc, dst, t, Constant::Zst)?;
                        return Ok(dst);
                    }
                    StrKind::Mem
                } else {
                    StrKind::Thin
                };
                let value = cc.constants.intern(self.ground.view(), t, Constant::Bytes(&bytes))?;
                if matches!(kind, StrKind::Mem) {
                    *cc.kinds.get_mut(host_index(dst)).ok_or(malformed("a missing destination register"))? = Kind::Constant(value);
                }
                self.emit(code, cc, Op::Str { dst, value, kind })?;
                return Ok(dst);
            }
        };
        self.emit_imm(code, cc, dst, t, Constant::Bits(v))?;
        Ok(dst)
    }

    /// The parts of a value of `t` (variant `variant`) built of `(field, register)` pairs.
    fn build<A: Allocator + Clone>(&mut self, cc: &mut Cc<'w, '_>, code: &mut Code<A>, t: PTy, variant: u32, fields: &[(u32, Reg, PTy)], array: bool) -> R<'a, Reg> {
        let ty = self.ty(code, t)?;
        let dst = self.reg(cc, Kind::V)?;
        let repr = code.tys.get(host_index(ty)).ok_or(malformed("a type past the code"))?.repr;
        if repr == Repr::Zst {
            self.emit_imm(code, cc, dst, t, Constant::Zst)?;
            return Ok(dst);
        }
        if !matches!(repr, Repr::Mem(_)) {
            return Err(malformed("an ADT held as a scalar"));
        }
        let first = u32::from_usize(code.parts.len()).ok_or(malformed("an aggregate part index past u32"))?;
        let count = u32::from_usize(fields.len()).ok_or(malformed("an aggregate field count past u32"))?;
        if first.checked_add(count).is_none() {
            return Err(malformed("an aggregate part range past u32"));
        }
        for &(f, src, _) in fields {
            let ft = self.field_ty(t, variant, f)?;
            let off = if array {
                self.size_align(ft)?.0.checked_mul(u64::from(f)).ok_or(malformed("array field offset overflow"))?
            } else {
                self.field_offset(t, variant, f)?
            };
            let fty = self.ty(code, ft)?;
            let src = self.as_value(cc, code, src, ft)?;
            with alloc = code.alloc.handle() { code.parts.try_push(Part { src, off, ty: fty })?; }
        }
        let node = self.node(t)?;
        let tag = if array || matches!(node, PNode::Tuple(_) | PNode::Record(..)) {
            None
        } else {
            let (mut cx, l) = self.cx();
            l.tag_write(t, variant, &mut cx)?
        };
        // Fields are evaluated and stored in source order, but structural identity
        // uses declaration order. A partial initializer (e.g. a union) is not a list
        // of all the fields and must keep its original register and offset.
        let parts = code.parts.get_mut(host_index(first)..).ok_or(malformed("aggregate parts past the code"))?;
        let constant = fields.iter().all(|&(f, src, _)| {
            host_index(f) < fields.len() && matches!(cc.kinds.get(host_index(src)), Some(Kind::Constant(_)))
        });
        let complete = constant && (!matches!(node, PNode::Adt(..)) || self.variant_fields(t, variant)? == count);
        let value = if complete {
            // The pool reserves u32::MAX, so every slot must be filled exactly once.
            let vacant = ConstValId::from_raw(u32::MAX);
            let alloc = self.alloc;
            let ids = with alloc = alloc { cap::Vec::try_from_elem(vacant, parts.len()) }?;
            let mut ids = LinearGuard::new(ids, move |v| v.drop_with(alloc));
            // Scatter from the original registers, so named fields can occur in
            // any order without reordering stores. Only scalar fields read the list.
            for (&(field, _, _), part) in fields.iter().zip(parts.iter_mut()) {
                let Some(&Kind::Constant(id)) = cc.kinds.get(host_index(part.src)) else {
                    return Err(malformed("a pooled field lost its register"));
                };
                let slot = ids.get_mut(host_index(field)).ok_or(malformed("a pooled field past the aggregate"))?;
                if *slot != vacant {
                    return Err(malformed("a pooled initializer writes a field twice"));
                }
                *slot = id;
                let field_ty = code.tys.get(host_index(part.ty)).ok_or(malformed("a type past the code"))?;
                if !matches!(field_ty.repr, Repr::Mem(_)) {
                    part.src = field;
                }
            }
            let id = cc.constants.intern(self.ground.view(), t, Constant::Aggregate(variant, ids.as_slice()))?;
            *cc.kinds.get_mut(host_index(dst)).ok_or(malformed("a missing destination register"))? = Kind::Constant(id);
            Some(id)
        } else {
            None
        };
        let k = u32::from_usize(code.builds.len()).ok_or(malformed("an aggregate index past u32"))?;
        with alloc = code.alloc.handle() { code.builds.try_push(Build { ty, value, parts: (first, count), tag })?; }
        self.emit(code, cc, Op::Build { dst, k })?;
        Ok(dst)
    }

    /// A call's argument registers as values, kept in the code: their range.
    fn arg_regs<A: Allocator + Clone>(&mut self, cc: &mut Cc<'w, '_>, code: &mut Code<A>, regs: &[(Reg, PTy)]) -> R<'a, (u32, u32)> {
        let first = code_index(code.regs_of.len())?;
        let count = code_index(regs.len())?;
        first.checked_add(count).ok_or(malformed("argument register range overflow"))?;
        for &(r, t) in regs {
            let v = self.as_value(cc, code, r, t)?;
            with alloc = code.alloc.handle() { code.regs_of.try_push((v, t))?; }
        }
        Ok((first, count))
    }

    // ---- Compile steps ----

    fn c<A: Allocator + Clone>(&mut self, cc: &mut Cc<'w, '_>, code: &mut Code<A>, task: C) -> R<'a, ()> {
        let typed = cc.typed;
        let body = typed.body;
        match task {
            C::Eval(e, mode) => {
                with alloc = self.alloc { cc.tasks.try_push(C::Adjust(e, mode))?; }
                self.raw(cc, code, e)?;
            }
            C::Adjust(e, mode) => self.adjust(cc, code, e, mode)?,
            C::Unary(e) => {
                let Expr::Unary { op, operand } = self.expr_c(cc, e)? else { return Err(malformed("a unary task")) };
                let t = self.final_ty_c(cc, operand)?;
                let src = self.pop_r(cc)?;
                let num = numeric_node(self.node(t)?, self.target);
                let dst = self.reg(cc, Kind::V)?;
                self.emit(code, cc, Op::Unary { dst, src, op, num })?;
                with alloc = self.alloc { cc.rs.try_push(dst)?; }
            }
            C::Binary(e) => {
                let Expr::Binary { op, lhs, rhs } = self.expr_c(cc, e)? else { return Err(malformed("a binary task")) };
                let (lt, rt) = (self.final_ty_c(cc, lhs)?, self.final_ty_c(cc, rhs)?);
                let r = self.pop_r(cc)?;
                let l = self.pop_r(cc)?;
                let (num, rnum) = (numeric_node(self.node(lt)?, self.target), numeric_node(self.node(rt)?, self.target));
                let dst = self.reg(cc, Kind::V)?;
                self.emit(code, cc, Op::Binary { dst, l, r, op, num, rnum })?;
                with alloc = self.alloc { cc.rs.try_push(dst)?; }
            }
            C::Logic(e) => {
                let Expr::Binary { op, rhs, .. } = self.expr_c(cc, e)? else { return Err(malformed("a logic task")) };
                let l = self.pop_r(cc)?;
                let dst = self.reg(cc, Kind::V)?;
                self.emit(code, cc, Op::Move { dst, src: l })?;
                let jump = self.emit(code, cc, Op::Branch { cond: dst, when: op == BinOp::Or, to: u32::MAX })?;
                with alloc = self.alloc {
                    cc.tasks.try_push(C::LogicEnd { e, dst, jump })?;
                    cc.tasks.try_push(C::Eval(rhs, Mode::Value))?;
                }
            }
            C::LogicEnd { dst, jump, .. } => {
                let r = self.pop_r(cc)?;
                self.emit(code, cc, Op::Move { dst, src: r })?;
                self.patch_one(code, jump)?;
                with alloc = self.alloc { cc.rs.try_push(dst)?; }
            }
            C::Cast(e) => {
                let Expr::Cast { operand, .. } = self.expr_c(cc, e)? else { return Err(malformed("a cast task")) };
                let from = self.final_ty_c(cc, operand)?;
                let to = self.ety_c(cc, e)?;
                let src = self.pop_r(cc)?;
                let cast = (self.node(from)?, self.node(to)?);
                // A fn item cast to a fn pointer (`id::<T> as fn(T) -> T`) where the checker
                // left the operand a fn item: reified as the adjustment is. Its value is
                // zero-sized, so `src` holds nothing to read. To a raw pointer
                // (`detect as *mut ()`) it is the same word: a fn pointer cast to a raw
                // pointer keeps its value (`Machine::cast`).
                if let (PNode::FnDef(..), PNode::FnPtr(..) | PNode::Ptr(..)) = cast {
                    let dst = self.reify(code, cc, from)?;
                    with alloc = self.alloc { cc.rs.try_push(dst)?; }
                    return Ok(());
                }
                // A fn pointer to a fn pointer type (the operand already reified by its
                // adjustment): the same word, which names its instance in the record. Never
                // a numeric cast (`Machine::cast` would read the pointer as an integer).
                if let (PNode::FnPtr(..), PNode::FnPtr(..)) = cast {
                    with alloc = self.alloc { cc.rs.try_push(src)?; }
                    return Ok(());
                }
                let dst = self.reg(cc, Kind::V)?;
                if let PNode::Adt(..) = self.node(from)? {
                    // A fieldless enum to its discriminant.
                    let (bits, _) = int_info_for_layout(self.node(to)?, self.target).ok_or(malformed("an enum cast to a type that is not an integer"))?;
                    let e = self.enum_facts(code, from)?;
                    let ty = self.ty(code, from)?;
                    let k = code_index(code.discr_ops.len())?;
                    with alloc = code.alloc.handle() { code.discr_ops.try_push(DiscrOp { e, ty, bits })?; }
                    self.emit(code, cc, Op::Discr { dst, src, k })?;
                } else {
                    let k = code_index(code.casts.len())?;
                    with alloc = code.alloc.handle() { code.casts.try_push((from, to))?; }
                    self.emit(code, cc, Op::Cast { dst, src, k })?;
                }
                with alloc = self.alloc { cc.rs.try_push(dst)?; }
            }
            C::Ref(e, operand, mutbl) => {
                let pointee = self.final_ty_c(cc, operand)?;
                let src = self.pop_r(cc)?;
                let dst = self.reg(cc, Kind::V)?;
                let kind = self.borrow_kind(cc, operand, mutbl)?;
                self.emit_borrow(code, cc, dst, src, Meta::Keep, pointee, kind)?;
                if matches!(kind, BorrowKind::SharedPromoted) && matches!(self.expr_c(cc, e)?, Expr::Ref { .. }) {
                    *cc.promotion.get_mut(e.ix()).ok_or(malformed("a reference past the body"))? = true;
                }
                with alloc = self.alloc { cc.rs.try_push(dst)?; }
            }
            C::RawRef(_) => {
                let src = self.pop_r(cc)?;
                let dst = self.reg(cc, Kind::V)?;
                self.emit(code, cc, Op::RawBorrow { dst, src })?;
                with alloc = self.alloc { cc.rs.try_push(dst)?; }
            }
            C::Deref(e) => {
                let Expr::Unary { operand, .. } = self.expr_c(cc, e)? else { return Err(malformed("a deref task")) };
                let t = self.final_ty_c(cc, operand)?;
                let (PNode::Ref(_, pointee) | PNode::Ptr(_, pointee)) = self.node(t)? else {
                    return Err(unsupported("an overloaded `*` in a constant (a const trait)"));
                };
                let src = self.pop_r(cc)?;
                let dst = self.reg(cc, Kind::P)?;
                self.emit_deref(code, cc, dst, src, pointee)?;
                with alloc = self.alloc { cc.rs.try_push(dst)?; }
            }
            C::Field(e) => {
                let src = self.pop_r(cc)?;
                let (base, variant, field) = match self.expr_c(cc, e)? {
                    Expr::TupleField { base, index } => (base, 0, index),
                    Expr::Field { base, .. } => {
                        let i = rows(typed.fields.0, e).next().ok_or(malformed("a field access with no resolution"))?;
                        let variant = *typed.fields.1.get(i).ok_or(malformed("a missing field variant"))?;
                        let field = *typed.fields.2.get(i).ok_or(malformed("a missing field index"))?;
                        (base, variant, field)
                    }
                    Expr::Missing | Expr::Lit(..) | Expr::Local(..) | Expr::Path(..) | Expr::Paren(..)
                    | Expr::Block { .. } | Expr::If { .. } | Expr::Let { .. } | Expr::Match { .. }
                    | Expr::Loop { .. } | Expr::Break { .. } | Expr::Continue { .. } | Expr::Return { .. }
                    | Expr::Become { .. } | Expr::Call { .. } | Expr::MethodCall { .. } | Expr::Unary { .. }
                    | Expr::Binary { .. } | Expr::Assign { .. } | Expr::AssignOp { .. } | Expr::Ref { .. }
                    | Expr::Cast { .. } | Expr::Tuple { .. } | Expr::Array { .. } | Expr::Repeat { .. }
                    | Expr::Struct { .. } | Expr::Record { .. } | Expr::Index { .. } | Expr::Closure { .. }
                    | Expr::FormatArgs { .. } | Expr::Await(..) | Expr::Do(..) | Expr::Defer(..)
                    | Expr::AsyncBlock { .. } | Expr::Underscore | Expr::OffsetOf { .. } | Expr::RawRef { .. }
                    | Expr::OutRef { .. } | Expr::ConstBlock { .. } | Expr::Asm { .. } => return Err(malformed("a field task")),
                };
                let bt = self.final_ty_c(cc, base)?;
                let off = self.field_offset(bt, variant, field)?;
                let ft = self.field_ty(bt, variant, field)?;
                let tail = layout::is_unsized(self.world, self.ground, ft, self.alloc)?;
                let dst = self.reg(cc, Kind::P)?;
                self.emit_field(code, cc, dst, src, off, tail)?;
                with alloc = self.alloc { cc.rs.try_push(dst)?; }
            }
            C::Index(e) => {
                let Expr::Index { base, .. } = self.expr_c(cc, e)? else { return Err(malformed("an index task")) };
                let index = self.pop_r(cc)?;
                let b = self.pop_r(cc)?;
                let bt = self.final_ty_c(cc, base)?;
                let (elem, len) = match self.node(bt)? {
                    PNode::Array(el, n) => (el, Some(self.len(n)?)),
                    PNode::Slice(el) => (el, None),
                    PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
                    | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..)
                    | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..)
                    | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
                    | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
                    | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::Dynamic(..)
                    | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => return Err(unsupported("an overloaded `Index` in a constant (a const trait)")),
                };
                let (size, _) = self.size_align(elem)?;
                let dst = self.reg(cc, Kind::P)?;
                let k = code_index(code.indexes.len())?;
                with alloc = code.alloc.handle() { code.indexes.try_push(IndexOp { base: b, index, size, len })?; }
                self.emit(code, cc, Op::Index { dst, k })?;
                with alloc = self.alloc { cc.rs.try_push(dst)?; }
            }
            C::Aggregate(e) => {
                let (Expr::Tuple { elems } | Expr::Array { elems }) = self.expr_c(cc, e)? else {
                    return Err(malformed("an aggregate task"));
                };
                let t = self.ety_c(cc, e)?;
                let n = host_index(elems.len);
                let at = cc.rs.len().checked_sub(n).ok_or(malformed("the value stack ran out"))?;
                let mut fields = scratch_vec::<(u32, Reg, PTy)>(self.alloc);
                let array = matches!(self.node(t)?, PNode::Array(..));
                let regs = cc.rs.get(at..).ok_or(malformed("the value stack ran out"))?;
                for (k, &r) in regs.iter().enumerate() {
                    with alloc = self.alloc { fields.try_push((code_index(k)?, r, PTy(0)))?; }
                }
                cc.rs.truncate(at);
                let dst = self.build(cc, code, t, 0, &fields, array)?;
                with alloc = self.alloc { cc.rs.try_push(dst)?; }
            }
            C::Repeat(e) => {
                let t = self.ety_c(cc, e)?;
                let PNode::Array(el, n) = self.node(t)? else { return Err(malformed("a repeat of a type that is not an array")) };
                let n = self.len(n)?;
                let src = self.pop_r(cc)?;
                let ty = self.ty(code, t)?;
                let elem = self.ty(code, el)?;
                let dst = self.reg(cc, Kind::V)?;
                if code.tys.get(host_index(ty)).ok_or(malformed("a type past the code"))?.repr == Repr::Zst {
                    self.emit_imm(code, cc, dst, t, Constant::Zst)?;
                } else {
                    with alloc = code.alloc.handle() { code.repeats.try_push(Repeat { ty, elem, n })?; }
                    let k = code_index(code.repeats.len() - 1)?;
                    self.emit(code, cc, Op::Repeat { dst, src, k })?;
                }
                with alloc = self.alloc { cc.rs.try_push(dst)?; }
            }
            C::Struct(e) => {
                let (Expr::Struct { fields, base, .. } | Expr::Record { fields, base }) = self.expr_c(cc, e)? else {
                    return Err(malformed("a struct task"));
                };
                if blaze_typeck::zir::multi_spread_bases(&body, e, base).is_some() {
                    return Err(Stop::Refused(Refusal::Unsupported {
                        what: "multi-spread record literals in const evaluation",
                    }));
                }
                let t = self.ety_c(cc, e)?;
                let base_r = match base {
                    blaze_typeck::StructBase::Expr(_) => Some(self.pop_r(cc)?),
                    // `S { a: 1, .. }` / `S { a: 1 }` / `.{ a: 1 }` (RFC 3681 / Blaze edition):
                    // builds as a literal; its unwritten fields are added below from their defaults.
                    blaze_typeck::StructBase::None | blaze_typeck::StructBase::Defaults => None,
                };
                let inits = body.field_inits.get(checked_range(fields)?).ok_or(malformed("field inits past their column"))?;
                let at = cc.rs.len().checked_sub(inits.len()).ok_or(malformed("the value stack ran out"))?;
                let mut vals = scratch_vec::<(u32, Reg, PTy)>(self.alloc);
                let (variant, field_count, default_args) = match self.node(t)? {
                    PNode::Record(schema, flist) => {
                        let slice = cc.rs.get(at..).ok_or(malformed("the value stack ran out"))?;
                        for (fi, &r) in inits.iter().zip(slice.iter()) {
                            let idx = self.record_field_index_c(cc, schema, fi.name)?;
                            with alloc = self.alloc { vals.try_push((idx, r, PTy(0)))?; }
                        }
                        let count = host_index(flist.len);
                        (0u32, count, List::EMPTY)
                    }
                    PNode::Adt(key, args) => {
                        let adt = self.world.adt(key).ok_or(Stop::Refused(Refusal::Missing { what: "ADT definition", item: key }))?;
                        let variant = match self.expr_def_c(cc, e)? {
                            Some(Def::Ctor { variant, .. }) => variant,
                            None | Some(Def::Fn(_) | Def::Const(_) | Def::Static(..) | Def::Adt(_) | Def::Trait(_)
                              | Def::TyParam(_) | Def::Prim(_) | Def::SelfTy | Def::Alias(_)) => 0,
                        };
                        let v = adt.variants.get(host_index(variant)).ok_or(malformed("a variant past its ADT"))?;
                        let names = adt.fields.get(checked_range(v.fields)?).ok_or(malformed("fields past their ADT"))?;
                        if adt.kind == AdtKind::Union && inits.len() != 1 {
                            return Err(malformed("a union expression of other than one field"));
                        }
                        let slice = cc.rs.get(at..).ok_or(malformed("the value stack ran out"))?;
                        for (fi, &r) in inits.iter().zip(slice.iter()) {
                            let idx = names.iter().position(|f| f.name == fi.name).ok_or(malformed("a field name its variant lacks"))?;
                            let idx = u32::from_usize(idx).ok_or(malformed("a field index past `u32`"))?;
                            with alloc = self.alloc { vals.try_push((idx, r, PTy(0)))?; }
                        }
                        (variant, names.len(), args)
                    }
                    PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
                    | PNode::Never | PNode::Tuple(..) | PNode::Union(..) | PNode::Ref(..) | PNode::OutRef(..)
                    | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..) | PNode::FnDef(..)
                    | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
                    | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
                    | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::Dynamic(..)
                    | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => return Err(malformed("a struct or record expression of a type that is not an ADT or structural record")),
                };
                cc.rs.truncate(at);
                // RFC 3681: each field `S { a: 1, .. }` does not write is its default
                // (`Typed::default_fields`), a constant of the field's type over the ADT's
                // generics (or empty args for a structural record), read at this expression's
                // type's ground arguments as a constant path is read (`Op::Const`).
                if base_r.is_none() {
                    let typed = cc.typed;
                    for i in rows(typed.default_fields.0, e) {
                        let Some(&idx) = typed.default_fields.1.get(i) else { return Err(malformed("a field default past its column")) };
                        let Some(&k) = typed.default_fields.2.get(i) else { return Err(malformed("a field default past its column")) };
                        let idx_usize = host_index(idx);
                        if idx_usize >= field_count || vals.iter().any(|&(f, _, _)| f == idx) {
                            return Err(malformed("a field default past its variant, or of a field the expression writes"));
                        }
                        let key = RecordKey::for_target_layout(self.instance(k, default_args)?, self.target);
                        with alloc = code.alloc.handle() { code.consts.try_push((k, default_args, key))?; }
                        let dst = self.reg(cc, Kind::P)?;
                        let ck = u32::from_usize(code.consts.len() - 1).ok_or(malformed("const table past `u32`"))?;
                        let ty = self.field_ty(t, variant, idx)?;
                        self.emit(code, cc, Op::Const { dst, k: ck, ty })?;
                        with alloc = self.alloc { vals.try_push((idx, dst, PTy(0)))?; }
                    }
                }
                let dst = match base_r {
                    Some(b) => {
                        let ty = self.ty(code, t)?;
                        let first = code_index(code.parts.len())?;
                        for &(f, src, _) in vals.iter() {
                            let ft = self.field_ty(t, variant, f)?;
                            let off = self.field_offset(t, variant, f)?;
                            let fty = self.ty(code, ft)?;
                            let src = self.as_value(cc, code, src, ft)?;
                            with alloc = code.alloc.handle() { code.parts.try_push(Part { src, off, ty: fty })?; }
                        }
                        with alloc = code.alloc.handle() { code.builds.try_push(Build { ty, value: None, parts: (first, code_index(code.parts.len())? - first), tag: None })?; }
                        let k = code_index(code.builds.len() - 1)?;
                        let dst = self.reg(cc, Kind::V)?;
                        self.emit(code, cc, Op::Update { dst, base: b, k })?;
                        dst
                    }
                    None => self.build(cc, code, t, variant, &vals, false)?,
                };
                with alloc = self.alloc { cc.rs.try_push(dst)?; }
            }
            C::IfCond(e) => {
                let Expr::If { then, .. } = self.expr_c(cc, e)? else { return Err(malformed("an if task")) };
                let cond = self.pop_r(cc)?;
                let dst = self.reg(cc, Kind::V)?;
                let jump = self.emit(code, cc, Op::Branch { cond, when: false, to: u32::MAX })?;
                with alloc = self.alloc {
                    cc.tasks.try_push(C::IfThen { e, dst, jump })?;
                    cc.tasks.try_push(C::Eval(then, Mode::Value))?;
                }
            }
            C::IfThen { e, dst, jump } => {
                let Expr::If { else_, .. } = self.expr_c(cc, e)? else { return Err(malformed("an if task")) };
                let t = self.pop_r(cc)?;
                self.emit(code, cc, Op::Move { dst, src: t })?;
                let end = self.jump(code, cc)?;
                self.patch_one(code, jump)?;
                match else_ {
                    Some(x) => {
                        with alloc = self.alloc {
                            cc.tasks.try_push(C::IfElse { e, dst, jump: end })?;
                            cc.tasks.try_push(C::Eval(x, Mode::Value))?;
                        }
                    }
                    None => {
                        self.emit_unit(code, cc, dst)?;
                        self.patch_one(code, end)?;
                        with alloc = self.alloc { cc.rs.try_push(dst)?; }
                    }
                }
            }
            C::IfElse { dst, jump, .. } => {
                let x = self.pop_r(cc)?;
                self.emit(code, cc, Op::Move { dst, src: x })?;
                self.patch_one(code, jump)?;
                with alloc = self.alloc { cc.rs.try_push(dst)?; }
            }
            C::Block { e, next } => {
                let (Expr::Block { stmts, tail, .. } | Expr::ConstBlock { stmts, tail, .. }) = self.expr_c(cc, e)? else { return Err(malformed("a block task")) };
                let l = body.stmt_lists.get(checked_range(stmts)?).ok_or(malformed("statements past their column"))?;
                match l.get(host_index(next)) {
                    Some(&s) => {
                        with alloc = self.alloc { cc.tasks.try_push(C::Block { e, next: next + 1 })?; }
                        match body.stmts.get(s.ix()).copied().ok_or(malformed("a statement past the body"))? {
                            Stmt::Let { init: Some(init), pat, .. } => {
                                with alloc = self.alloc { cc.tasks.try_push(C::Let { e, s })?; }
                                // A plain binding into a register takes the value; any other
                                // pattern matches the place.
                                let simple = matches!(body.pats.get(pat.ix()), Some(Pat::Bind { ann: blaze_typeck::BindAnn { by_ref: None, .. }, sub: None, .. }))
                                    && self.union_pat_c(cc, pat).is_none();
                                let reg = simple && {
                                    let t = self.cg(cc, *typed.pat_ty.get(pat.ix()).ok_or(malformed("a pattern with no type"))?)?;
                                    self.reg_home(cc, pat, t)?
                                };
                                with alloc = self.alloc { cc.tasks.try_push(C::Eval(init, if reg { Mode::Value } else { Mode::Place }))?; }
                            }
                            Stmt::Let { init: None, .. } | Stmt::Item => {}
                            Stmt::Expr { expr, .. } => {
                                let mark = self.reg(cc, Kind::V)?;
                                let at = self.emit(code, cc, Op::Mark { dst: mark })?;
                                cc.temps = 0;
                                with alloc = self.alloc {
                                    cc.tasks.try_push(C::StmtEnd { e, mark, at })?;
                                    cc.tasks.try_push(C::Eval(expr, Mode::Value))?;
                                }
                            }
                        }
                    }
                    None => match tail {
                        Some(t) => with alloc = self.alloc { cc.tasks.try_push(C::Eval(t, Mode::Value))?; },
                        None => {
                            let d = self.reg(cc, Kind::V)?;
                            self.emit_unit(code, cc, d)?;
                            with alloc = self.alloc { cc.rs.try_push(d)?; }
                        }
                    },
                }
            }
            C::StmtEnd { mark, at, .. } => {
                self.pop_r(cc)?;
                // An expression statement's temporaries end with it (the Reference,
                // "Temporary scopes"); a statement that made none needs no mark.
                if cc.temps == 0 {
                    *code.ops.get_mut(host_index(at)).ok_or(malformed("a mark past the code"))? = Op::Nop;
                } else {
                    self.emit(code, cc, Op::Kill { mark })?;
                }
                cc.temps = 1;
            }
            C::BlockEnd(e) => {
                let v = self.pop_r(cc)?;
                let t = cc.targets.pop().ok_or(malformed("a block with no target"))?;
                if t.e != e {
                    return Err(malformed("targets out of order"));
                }
                self.emit(code, cc, Op::Move { dst: t.dst, src: v })?;
                self.patch(code, cc, t.ends)?;
                with alloc = self.alloc { cc.rs.try_push(t.dst)?; }
            }
            C::Let { s, e } => {
                let Stmt::Let { pat, init: Some(init_expr), else_, .. } = body.stmts.get(s.ix()).copied().ok_or(malformed("a statement past the body"))? else {
                    return Err(malformed("a let task"));
                };
                let init = self.pop_r(cc)?;
                let t_pat = self.cg(cc, *typed.pat_ty.get(pat.ix()).ok_or(malformed("a pattern with no type"))?)?;
                let init_ty = self.final_ty_c(cc, init_expr)?;
                let t = self.unpeeled_ref_ty(init_ty, t_pat)?;
                if *cc.kinds.get(host_index(init)).ok_or(malformed("a missing initializer register"))? != Kind::P {
                    // A plain binding kept in a register.
                    let Home::Reg(r) = self.home(cc, &mut code.slots, pat)? else { return Err(malformed("a value for a binding in memory")) };
                    let v = self.as_value(cc, code, init, t)?;
                    self.emit(code, cc, Op::Move { dst: r, src: v })?;
                    return Ok(());
                }
                let fail = self.list(cc);
                self.pattern(cc, code, pat, init, t, fail)?;
                match else_ {
                    Some(x) => {
                        let ok = self.jump(code, cc)?;
                        self.patch(code, cc, fail)?;
                        with alloc = self.alloc {
                            cc.tasks.try_push(C::LetElse { e, jump: ok })?;
                            cc.tasks.try_push(C::Eval(x, Mode::Value))?;
                        }
                    }
                    None => {
                        let ok = self.jump(code, cc)?;
                        self.patch(code, cc, fail)?;
                        let k = self.keep_late(code, Late::Final(Refusal::Malformed { what: "a refutable `let` with no `else`" }))?;
                        self.emit(code, cc, Op::Late { k })?;
                        self.patch_one(code, ok)?;
                    }
                }
            }
            C::LetElse { jump, .. } => {
                self.pop_r(cc)?;
                self.patch_one(code, jump)?;
            }
            C::LoopBody(e) => {
                self.pop_r(cc)?;
                let t = *cc.targets.iter().rev().find(|t| t.e == e).ok_or(malformed("a loop with no target"))?;
                self.emit(code, cc, Op::Jump { to: t.start.ok_or(malformed("a loop target with no start"))? })?;
            }
            C::LoopEnd(e) => {
                let t = cc.targets.pop().ok_or(malformed("a loop with no target"))?;
                if t.e != e {
                    return Err(malformed("targets out of order"));
                }
                self.patch(code, cc, t.ends)?;
                with alloc = self.alloc { cc.rs.try_push(t.dst)?; }
            }
            C::Break(e) => {
                let Expr::Break { target, .. } = self.expr_c(cc, e)? else { return Err(malformed("a break task")) };
                let v = self.pop_r(cc)?;
                let t = *cc.targets.iter().rev().find(|t| t.e == target).ok_or(malformed("a `break` with no target"))?;
                self.emit(code, cc, Op::Move { dst: t.dst, src: v })?;
                let j = self.jump(code, cc)?;
                self.to_list(cc, t.ends, j)?;
                let d = self.reg(cc, Kind::V)?;
                with alloc = self.alloc { cc.rs.try_push(d)?; }
            }
            C::Return(_) => {
                let v = self.pop_r(cc)?;
                self.emit(code, cc, Op::Ret { src: v })?;
                let d = self.reg(cc, Kind::V)?;
                with alloc = self.alloc { cc.rs.try_push(d)?; }
            }
            C::Call(e) => self.call_c(cc, code, e)?,
            C::CondLink { .. } | C::CondLet { .. } | C::CondBool { .. } | C::IfLetEnd { .. } => self.let_c(cc, code, task)?,
            C::ConstTryFail { e, residual } => {
                let r = self.pop_r(cc)?;
                let ty = self.final_ty_c(cc, residual)?;
                let place = self.as_place(cc, code, r, ty)?;
                self.emit(code, cc, Op::ConstTryFail { place, ty, expr: e })?;
                // Like Return, leave a dead result for the enclosing arm.
                let d = self.reg(cc, Kind::V)?;
                with alloc = self.alloc { cc.rs.try_push(d)?; }
            }
            C::Match(e) => {
                let Expr::Match { scrutinee, .. } = self.expr_c(cc, e)? else { return Err(malformed("a match task")) };
                let s = self.pop_r(cc)?;
                let ty = self.final_ty_c(cc, scrutinee)?;
                let place = self.as_place(cc, code, s, ty)?;
                let dst = self.reg(cc, Kind::V)?;
                let ends = self.list(cc);
                with alloc = self.alloc { cc.tasks.try_push(C::Arm { e, arm: 0, place, ty, dst, ends })?; }
            }
            C::Arm { e, arm, place, ty, dst, ends } => {
                let Expr::Match { arms, .. } = self.expr_c(cc, e)? else { return Err(malformed("an arm task")) };
                let l = body.arms.get(checked_range(arms)?).ok_or(malformed("arms past their column"))?;
                match l.get(host_index(arm)) {
                    None => {
                        let k = self.keep_late(code, Late::Final(Refusal::Unreachable))?;
                        self.emit(code, cc, Op::Late { k })?;
                        self.patch(code, cc, ends)?;
                        with alloc = self.alloc { cc.rs.try_push(dst)?; }
                    }
                    Some(a) => {
                        let fail = self.list(cc);
                        self.pattern(cc, code, a.pat, place, ty, fail)?;
                        match a.guard {
                            Some(g) => {
                                with alloc = self.alloc {
                                    cc.tasks.try_push(C::Guard { e, arm, place, ty, dst, ends, fail })?;
                                    cc.tasks.try_push(C::Eval(g, Mode::Value))?;
                                }
                            }
                            None => {
                                with alloc = self.alloc {
                                    cc.tasks.try_push(C::ArmBody { e, arm, place, ty, dst, ends, fail })?;
                                    // Ordinary propagation still has a FromResidual callee.
                                    let discharged = blaze_typeck::const_try::detect_desugared_try_match(&body, e)
                                        .filter(|site| site.break_arm == arm
                                            && rows(typed.callees.0, site.residual_call).next().is_none());
                                    if let Some(site) = discharged {
                                        for id in [site.break_body, site.residual_call] {
                                            let node = typed.expr_ty.get(id.ix()).and_then(|&ty| typed.types.get(ty));
                                            if !matches!(node, Some(PNode::Never)) {
                                                return Err(malformed("missing FromResidual callee without both never types"));
                                            }
                                        }
                                        let residual = site.residual_operand(&body)
                                            .ok_or(malformed("a const try without a residual operand"))?;
                                        cc.tasks.try_push(C::ConstTryFail { e, residual })?;
                                        // Spill register locals only on failure, without restarting compilation.
                                        let mode = if self.reg_local(cc, residual).is_some() { Mode::Value } else { Mode::Place };
                                        cc.tasks.try_push(C::Eval(residual, mode))?;
                                    } else {
                                        cc.tasks.try_push(C::Eval(a.body, Mode::Value))?;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            C::Guard { e, arm, place, ty, dst, ends, fail } => {
                let Expr::Match { arms, .. } = self.expr_c(cc, e)? else { return Err(malformed("a guard task")) };
                let a = *body.arms.get(checked_range(arms)?).and_then(|l| l.get(host_index(arm))).ok_or(malformed("arms past their column"))?;
                let g = self.pop_r(cc)?;
                let j = self.emit(code, cc, Op::Branch { cond: g, when: false, to: u32::MAX })?;
                self.to_list(cc, fail, j)?;
                with alloc = self.alloc {
                    cc.tasks.try_push(C::ArmBody { e, arm, place, ty, dst, ends, fail })?;
                    cc.tasks.try_push(C::Eval(a.body, Mode::Value))?;
                }
            }
            C::ArmBody { e, arm, place, ty, dst, ends, fail } => {
                let b = self.pop_r(cc)?;
                self.emit(code, cc, Op::Move { dst, src: b })?;
                let j = self.jump(code, cc)?;
                self.to_list(cc, ends, j)?;
                self.patch(code, cc, fail)?;
                with alloc = self.alloc { cc.tasks.try_push(C::Arm { e, arm: arm + 1, place, ty, dst, ends })?; }
            }
            C::Assign(e) => {
                let Expr::Assign { lhs, .. } = self.expr_c(cc, e)? else { return Err(malformed("an assign task")) };
                let t = self.final_ty_c(cc, lhs)?;
                match self.reg_local(cc, lhs) {
                    Some(r) => {
                        let v = self.pop_r(cc)?;
                        let v = self.as_value(cc, code, v, t)?;
                        self.emit(code, cc, Op::Move { dst: r, src: v })?;
                    }
                    None => {
                        let place = self.pop_r(cc)?;
                        let v = self.pop_r(cc)?;
                        let src = self.as_value(cc, code, v, t)?;
                        let ty = self.ty(code, t)?;
                        self.emit(code, cc, Op::Store { place, src, ty })?;
                    }
                }
                let d = self.reg(cc, Kind::V)?;
                self.emit_unit(code, cc, d)?;
                with alloc = self.alloc { cc.rs.try_push(d)?; }
            }
            C::AssignOp(e) => {
                let Expr::AssignOp { op, lhs, rhs } = self.expr_c(cc, e)? else { return Err(malformed("an assign-op task")) };
                let (lt, rt) = (self.final_ty_c(cc, lhs)?, self.final_ty_c(cc, rhs)?);
                let (num, rnum) = (numeric_node(self.node(lt)?, self.target), numeric_node(self.node(rt)?, self.target));
                match self.reg_local(cc, lhs) {
                    Some(r) => {
                        let v = self.pop_r(cc)?;
                        let v = self.as_value(cc, code, v, rt)?;
                        self.emit(code, cc, Op::Binary { dst: r, l: r, r: v, op, num, rnum })?;
                    }
                    None => {
                        let place = self.pop_r(cc)?;
                        let v = self.pop_r(cc)?;
                        let src = self.as_value(cc, code, v, rt)?;
                        let ty = self.ty(code, lt)?;
                        self.emit(code, cc, Op::StoreOp { place, src, ty, op, num, rnum })?;
                    }
                }
                let d = self.reg(cc, Kind::V)?;
                self.emit_unit(code, cc, d)?;
                with alloc = self.alloc { cc.rs.try_push(d)?; }
            }
        }
        Ok(())
    }

    /// Starts expression `e` in its natural mode: its operation, or the tasks that make it.
    fn raw<A: Allocator + Clone>(&mut self, cc: &mut Cc<'w, '_>, code: &mut Code<A>, e: ExprId) -> R<'a, ()> {
        let typed = cc.typed;
        let body = typed.body;
        let list = |l: List| body.expr_lists.get(checked_range(l)?).ok_or(malformed("a list past `expr_lists`"));
        match self.expr_c(cc, e)? {
            Expr::Missing => return Err(malformed("a missing expression")),
            Expr::Lit(l) => {
                let t = self.ety_c(cc, e)?;
                let src = typed.lits.expr(e).ok_or(malformed("a literal expression with no written text"))?;
                let r = self.lit_op(cc, code, l, src, t, false)?;
                with alloc = self.alloc { cc.rs.try_push(r)?; }
            }
            Expr::Local(p) => match self.home(cc, &mut code.slots, p)? {
                Home::Reg(r) => with alloc = self.alloc { cc.rs.try_push(r)?; },
                Home::None | Home::Slot(_) => {
                    let r = self.local_place(cc, code, p)?;
                    with alloc = self.alloc { cc.rs.try_push(r)?; }
                }
            },
            Expr::Path(p) => {
                let t = self.ety_c(cc, e)?;
                match self.expr_def_c(cc, e)? {
                    Some(Def::Const(k)) => {
                        let (ids, args) = typed.const_args;
                        let recorded = match rows(ids, e).next() {
                            Some(i) => *args.get(i).ok_or(malformed("missing constant expression arguments"))?,
                            None => List::EMPTY,
                        };
                        let dst = self.const_path(cc, code, k, p, recorded, t)?;
                        with alloc = self.alloc { cc.rs.try_push(dst)?; }
                    }
                    Some(Def::Static(k, m)) => {
                        let sk = code_index(code.statics.len())?;
                        with alloc = code.alloc.handle() { code.statics.try_push((k, m == Mutbl::Mut, t))?; }
                        let dst = self.reg(cc, Kind::P)?;
                        self.emit(code, cc, Op::Static { dst, k: sk })?;
                        with alloc = self.alloc { cc.rs.try_push(dst)?; }
                    }
                    Some(Def::Ctor { variant, kind: blaze_typeck::CtorKind::Unit, .. }) => {
                        let r = self.build(cc, code, t, variant, &[], false)?;
                        with alloc = self.alloc { cc.rs.try_push(r)?; }
                    }
                    // A const generic parameter as a value (the Reference, "Const generics":
                    // "const parameters may be used ... as a standalone expression"): its
                    // value is this instance's argument at the parameter's index, a ground
                    // `ConstValue` (`CAP` in `const LAP: usize = CAP + 1` of
                    // `impl<T, const CAP: usize>`, `N` in a const block of a fn generic over
                    // `const N`).
                    Some(Def::TyParam(i)) => {
                        let v = self.const_param_value(cc, i)?;
                        let dst = self.reg(cc, Kind::V)?;
                        self.emit_imm(code, cc, dst, t, Constant::Bits(v))?;
                        with alloc = self.alloc { cc.rs.try_push(dst)?; }
                    }
                    None | Some(Def::Fn(_) | Def::Adt(_) | Def::Trait(_) | Def::Prim(_) | Def::SelfTy | Def::Alias(_)
                      | Def::Ctor { kind: blaze_typeck::CtorKind::Tuple | blaze_typeck::CtorKind::Braces, .. }) => match self.node(t)? {
                        PNode::FnDef(..) => {
                            let dst = self.reg(cc, Kind::V)?;
                            self.emit_imm(code, cc, dst, t, Constant::Zst)?;
                            with alloc = self.alloc { cc.rs.try_push(dst)?; }
                        }
                        PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..)
                        | PNode::Str | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..)
                        | PNode::Ref(..) | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..)
                        | PNode::Slice(..) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnPtr(..)
                        | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
                        | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer
                        | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::Dynamic(..)
                        | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => return Err(malformed("a path with no definition")),
                    },
                }
            }
            Expr::Paren(i) => {
                let mode = self.natural_c(cc, i)?;
                with alloc = self.alloc { cc.tasks.try_push(C::Eval(i, mode))?; }
            }
            // The Reference, "Block expressions", "Const blocks": "A const block is a variant of a
            // block expression whose body evaluates at compile-time instead of at runtime", with
            // the enclosing generic parameters in scope. Inside an evaluation (already compile
            // time, at the evaluation's arguments) its value is its block's; it is also the root
            // of a const block's own evaluation (blaze-ladder front2/const_at.rs).
            Expr::Block { .. } | Expr::ConstBlock { .. } => {
                let dst = self.reg(cc, Kind::V)?;
                let ends = self.list(cc);
                with alloc = self.alloc { cc.targets.try_push(Target { e, dst, ends, start: None })?; }
                with alloc = self.alloc {
                    cc.tasks.try_push(C::BlockEnd(e))?;
                    cc.tasks.try_push(C::Block { e, next: 0 })?;
                }
            }
            Expr::If { cond, .. } if self.cond_by_links(cc, cond)? => self.if_let(cc, e, cond)?,
            Expr::If { cond, .. } => {
                with alloc = self.alloc {
                    cc.tasks.try_push(C::IfCond(e))?;
                    cc.tasks.try_push(C::Eval(cond, Mode::Value))?;
                }
            }
            Expr::Match { scrutinee, arms } => {
                with alloc = self.alloc { cc.tasks.try_push(C::Match(e))?; }
                // A scrutinee kept in a register is matched through a copy unless an arm binds
                // by reference.
                let by_ref = body.arms.get(checked_range(arms)?).is_some_and(|l| l.iter().any(|a| self.binds_by_ref(cc, a.pat)));
                let mode = if !by_ref && self.reg_local(cc, scrutinee).is_some() { Mode::Value } else { Mode::Place };
                with alloc = self.alloc { cc.tasks.try_push(C::Eval(scrutinee, mode))?; }
            }
            Expr::Loop { body: b } => {
                let dst = self.reg(cc, Kind::V)?;
                let ends = self.list(cc);
                let start = code_index(code.ops.len())?;
                with alloc = self.alloc { cc.targets.try_push(Target { e, dst, ends, start: Some(start) })?; }
                with alloc = self.alloc {
                    cc.tasks.try_push(C::LoopEnd(e))?;
                    cc.tasks.try_push(C::LoopBody(e))?;
                    cc.tasks.try_push(C::Eval(b, Mode::Value))?;
                }
            }
            Expr::Break { value, .. } => {
                with alloc = self.alloc { cc.tasks.try_push(C::Break(e))?; }
                match value {
                    Some(v) => with alloc = self.alloc { cc.tasks.try_push(C::Eval(v, Mode::Value))?; },
                    None => {
                        let d = self.reg(cc, Kind::V)?;
                        self.emit_unit(code, cc, d)?;
                        with alloc = self.alloc { cc.rs.try_push(d)?; }
                    }
                }
            }
            Expr::Continue { target } => {
                let t = *cc.targets.iter().rev().find(|t| t.e == target).ok_or(malformed("a `continue` with no target"))?;
                self.emit(code, cc, Op::Jump { to: t.start.ok_or(malformed("a `continue` whose target is no loop"))? })?;
                let d = self.reg(cc, Kind::V)?;
                with alloc = self.alloc { cc.rs.try_push(d)?; }
            }
            Expr::Return { value } => {
                with alloc = self.alloc { cc.tasks.try_push(C::Return(e))?; }
                match value {
                    Some(v) => with alloc = self.alloc { cc.tasks.try_push(C::Eval(v, Mode::Value))?; },
                    None => {
                        let d = self.reg(cc, Kind::V)?;
                        self.emit_unit(code, cc, d)?;
                        with alloc = self.alloc { cc.rs.try_push(d)?; }
                    }
                }
            }
            Expr::Call { args, .. } => {
                with alloc = self.alloc { cc.tasks.try_push(C::Call(e))?; }
                for &a in list(args)?.iter().rev() {
                    with alloc = self.alloc { cc.tasks.try_push(C::Eval(a, Mode::Value))?; }
                }
            }
            Expr::MethodCall { receiver, args, .. } => {
                with alloc = self.alloc { cc.tasks.try_push(C::Call(e))?; }
                for &a in list(args)?.iter().rev() {
                    with alloc = self.alloc { cc.tasks.try_push(C::Eval(a, Mode::Value))?; }
                }
                with alloc = self.alloc { cc.tasks.try_push(C::Eval(receiver, Mode::Value))?; }
            }
            Expr::Field { base, .. } | Expr::TupleField { base, .. } => {
                with alloc = self.alloc {
                    cc.tasks.try_push(C::Field(e))?;
                    cc.tasks.try_push(C::Eval(base, Mode::Place))?;
                }
            }
            // `*x` overloaded: the dereference is `x`'s own last adjustment (rules/op.rs), so
            // `*x`'s place is `x`'s adjusted place, never dereferenced a second time.
            Expr::Unary { op: UnOp::Deref, operand } if self.deref_on_operand(cc, operand) => {
                with alloc = self.alloc { cc.tasks.try_push(C::Eval(operand, Mode::Place))?; }
            }
            Expr::Unary { op: UnOp::Deref, operand } => {
                with alloc = self.alloc {
                    cc.tasks.try_push(C::Deref(e))?;
                    cc.tasks.try_push(C::Eval(operand, Mode::Value))?;
                }
            }
            Expr::Unary { op: UnOp::Neg, operand } if matches!(self.expr_c(cc, operand)?, Expr::Lit(Lit::Int(_) | Lit::Float(_))) => {
                let Expr::Lit(l) = self.expr_c(cc, operand)? else { return Err(malformed("a literal")) };
                let t = self.ety_c(cc, e)?;
                let src = typed.lits.expr(operand).ok_or(malformed("a literal expression with no written text"))?;
                let r = self.lit_op(cc, code, l, src, t, true)?;
                with alloc = self.alloc { cc.rs.try_push(r)?; }
            }
            Expr::Unary { operand, .. } => {
                if rows(typed.callees.0, e).next().is_some() {
                    with alloc = self.alloc { cc.tasks.try_push(C::Call(e))?; }
                } else {
                    with alloc = self.alloc { cc.tasks.try_push(C::Unary(e))?; }
                }
                with alloc = self.alloc { cc.tasks.try_push(C::Eval(operand, Mode::Value))?; }
            }
            Expr::Binary { op: BinOp::And | BinOp::Or, lhs, .. } => {
                with alloc = self.alloc {
                    cc.tasks.try_push(C::Logic(e))?;
                    cc.tasks.try_push(C::Eval(lhs, Mode::Value))?;
                }
            }
            Expr::Binary { op, lhs, rhs } => {
                if rows(typed.callees.0, e).next().is_some() {
                    with alloc = self.alloc { cc.tasks.try_push(C::Call(e))?; }
                    if matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) {
                        // [expr.cmp.place]: comparison operators implicitly borrow both operands.
                        with alloc = self.alloc {
                            cc.tasks.try_push(C::Ref(e, rhs, Mutbl::Not))?;
                            cc.tasks.try_push(C::Eval(rhs, Mode::Place))?;
                            cc.tasks.try_push(C::Ref(e, lhs, Mutbl::Not))?;
                            cc.tasks.try_push(C::Eval(lhs, Mode::Place))?;
                        }
                    } else {
                        with alloc = self.alloc {
                            cc.tasks.try_push(C::Eval(rhs, Mode::Value))?;
                            cc.tasks.try_push(C::Eval(lhs, Mode::Value))?;
                        }
                    }
                } else {
                    with alloc = self.alloc {
                        cc.tasks.try_push(C::Binary(e))?;
                        cc.tasks.try_push(C::Eval(rhs, Mode::Value))?;
                        cc.tasks.try_push(C::Eval(lhs, Mode::Value))?;
                    }
                }
            }
            Expr::Assign { lhs, rhs } => {
                // The right operand first, then the place (the Reference, "Assignment expressions").
                with alloc = self.alloc { cc.tasks.try_push(C::Assign(e))?; }
                if self.reg_local(cc, lhs).is_none() {
                    with alloc = self.alloc { cc.tasks.try_push(C::Eval(lhs, Mode::Place))?; }
                }
                with alloc = self.alloc { cc.tasks.try_push(C::Eval(rhs, Mode::Value))?; }
            }
            Expr::AssignOp { lhs, rhs, .. } => {
                if rows(typed.callees.0, e).next().is_some() {
                    // [expr.compound-assign.trait]: `a += b` is `AddAssign::add_assign(&mut a, b)`.
                    with alloc = self.alloc {
                        cc.tasks.try_push(C::Call(e))?;
                        cc.tasks.try_push(C::Eval(rhs, Mode::Value))?;
                        cc.tasks.try_push(C::Ref(e, lhs, Mutbl::Mut))?;
                        cc.tasks.try_push(C::Eval(lhs, Mode::Place))?;
                    }
                } else {
                    // Both primitive: the modifying operand first (the Reference, "Compound assignment").
                    with alloc = self.alloc { cc.tasks.try_push(C::AssignOp(e))?; }
                    if self.reg_local(cc, lhs).is_none() {
                        with alloc = self.alloc { cc.tasks.try_push(C::Eval(lhs, Mode::Place))?; }
                    }
                    with alloc = self.alloc { cc.tasks.try_push(C::Eval(rhs, Mode::Value))?; }
                }
            }
            Expr::Ref { operand, mutbl } => {
                with alloc = self.alloc {
                    cc.tasks.try_push(C::Ref(e, operand, mutbl))?;
                    cc.tasks.try_push(C::Eval(operand, Mode::Place))?;
                }
            }
            Expr::OutRef { operand } => {
                with alloc = self.alloc {
                    cc.tasks.try_push(C::Ref(e, operand, Mutbl::Mut))?;
                    cc.tasks.try_push(C::Eval(operand, Mode::Place))?;
                }
            }
            Expr::Cast { operand, .. } => {
                with alloc = self.alloc {
                    cc.tasks.try_push(C::Cast(e))?;
                    cc.tasks.try_push(C::Eval(operand, Mode::Value))?;
                }
            }
            Expr::Tuple { elems } | Expr::Array { elems } => {
                with alloc = self.alloc { cc.tasks.try_push(C::Aggregate(e))?; }
                for &a in list(elems)?.iter().rev() {
                    with alloc = self.alloc { cc.tasks.try_push(C::Eval(a, Mode::Value))?; }
                }
            }
            Expr::Repeat { elem, .. } => {
                with alloc = self.alloc {
                    cc.tasks.try_push(C::Repeat(e))?;
                    cc.tasks.try_push(C::Eval(elem, Mode::Value))?;
                }
            }
            Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
                if blaze_typeck::zir::multi_spread_bases(&body, e, base).is_some() {
                    return Err(Stop::Refused(Refusal::Unsupported {
                        what: "multi-spread record literals in const evaluation",
                    }));
                }
                with alloc = self.alloc { cc.tasks.try_push(C::Struct(e))?; }
                if let Some(b) = base.expr() {
                    with alloc = self.alloc { cc.tasks.try_push(C::Eval(b, Mode::Place))?; }
                }
                let inits = body.field_inits.get(checked_range(fields)?).ok_or(malformed("field inits past their column"))?;
                for fi in inits.iter().rev() {
                    with alloc = self.alloc { cc.tasks.try_push(C::Eval(fi.expr, Mode::Value))?; }
                }
            }
            Expr::Index { base, index } => {
                with alloc = self.alloc {
                    cc.tasks.try_push(C::Index(e))?;
                    cc.tasks.try_push(C::Eval(index, Mode::Value))?;
                    cc.tasks.try_push(C::Eval(base, Mode::Place))?;
                }
            }
            // A closure's value is its environment, one field per capture (codegen.md,
            // "Closures and the Fn traits"). One the checker coerced to a fn pointer captures
            // nothing (the Reference, "Type coercions": "Non capturing closures to `fn`
            // pointers"; rules/coerce.rs makes `ClosureFnPointer` only then), so its value is
            // zero-sized and its adjustment (`Self::adjust`) makes the pointer; that needs no
            // closure facts of the world (`thread_local!`'s `LocalKey::new(const { |_| .. })`).
            // Any other closure is zero-sized exactly when its layout says so, and a zero-sized
            // value has no bytes to make. A closure holding bytes of a capture would need the
            // captured bindings, which `Typed` does not carry: refused by name.
            Expr::Closure { is_async, .. } => {
                if is_async {
                    return Err(unsupported("an `async` closure in a constant"));
                }
                let coerced = typed.adjusts.1.get(typed.adjust_rows(e))
                    .ok_or(malformed("missing closure adjustments"))?.contains(&AdjustKind::ClosureFnPointer);
                let t = self.ety_c(cc, e)?;
                if !coerced {
                    let ty = self.ty(code, t)?;
                    if code.tys.get(host_index(ty)).ok_or(malformed("a type past the code"))?.repr != Repr::Zst {
                        return Err(unsupported("a closure whose captures hold bytes in a constant"));
                    }
                }
                let dst = self.reg(cc, Kind::V)?;
                self.emit_imm(code, cc, dst, t, Constant::Zst)?;
                with alloc = self.alloc { cc.rs.try_push(dst)?; }
            }
            // An `if` condition's `let` links are compiled by machine/lets.rs; a `let` reached
            // here is not a condition operand (inside parentheses, under `||`).
            Expr::Let { .. } => return Err(unsupported("`let` outside an `if` or `while` condition's `&&` chain")),
            Expr::FormatArgs { .. } => return Err(unsupported("`format_args!` in a constant")),
            Expr::Await(_) | Expr::AsyncBlock { .. } => return Err(unsupported("`async` in a constant")),
            Expr::Do(_) => return Err(unsupported("`.do` in a constant")),
            Expr::Defer(_) => return Err(unsupported("`defer` in a constant")),
            Expr::Underscore => return Err(unsupported("`_` (`_ = e`) in a constant")),
            // The Reference, inline-assembly: "asm! ... cannot be used in const contexts".
            Expr::Asm { .. } => return Err(unsupported("inline assembly in a constant")),
            Expr::Become { .. } => return Err(unsupported("`become` in a constant")),
            Expr::RawRef { operand, .. } => {
                with alloc = self.alloc {
                    cc.tasks.try_push(C::RawRef(e))?;
                    cc.tasks.try_push(C::Eval(operand, Mode::Place))?;
                }
            }
            // `offset_of!(T, a.0.b)`: a `usize`, the sum of each step's offset in the layout
            // ([`Self::offset_of`]). core's `ptr::read_unaligned` asserts
            // `mem::offset_of!(Unaligned::<T>, 0) == 0` in a `const { .. }` block at every `T`.
            Expr::OffsetOf { ty, fields } => {
                let off = self.offset_of(cc, ty, fields)?;
                let dst = self.reg(cc, Kind::V)?;
                let t = self.ety_c(cc, e)?;
                self.emit_imm(code, cc, dst, t, Constant::Bits(u128::from(off)))?;
                with alloc = self.alloc { cc.rs.try_push(dst)?; }
            }
        }
        Ok(())
    }

    /// The value of `offset_of!(ty, fields..)` at this instance: the sum of each step's offset
    /// in the layout this evaluator lays types out with (blaze-build's `Layouts`, the build's
    /// own rows, so the value equals what blaze-build walk/strs.rs `offset_of` builds at run
    /// time). The Reference, "Type layout": a field's offset is its container's layout's
    /// (`repr(C)`, `packed` and `align` included); core's `mem::offset_of!`: "Expands to the
    /// offset in bytes of a field from the beginning of the given type", nested fields allowed
    /// (`a.0.b`). A tuple's or tuple struct's step is named by its digits (`Name::of_index`), a
    /// struct's or union's by its field name, and an enum variant (`offset_of_enum`) by the
    /// variant's name followed by its field name or tuple index.
    fn offset_of(&mut self, cc: &mut Cc<'w, '_>, ty: PTy, fields: List) -> R<'a, u64> {
        let body = cc.typed.body;
        let steps = body.segments.get(checked_range(fields)?).ok_or(malformed("an `offset_of!` path past the body's segments"))?;
        if steps.is_empty() {
            return Err(malformed("an `offset_of!` with no field"));
        }
        // `ty` is the body's WRITTEN type (`BodyView::types`: the checker lowers it with
        // `lower_body_ty`, blaze-typeck rules/field.rs `expr_offset_of`), not a row of the
        // record's table `cc.typed.types` that [`Self::cg`] grounds: an index read in the wrong
        // table is another type (here one with no ground form). Grounded at this instance's
        // arguments as blaze-build walk/strs.rs `offset_of` does at run time.
        let mut t = blaze_build::ground(body.types, ty, cc.args, self.ground, self.alloc, self.world).map_err(|e| {
            Stop::Refused(layout::ground_refusal(&e, None, Refusal::Unsupported {
                what: "an `offset_of!` type with no ground form at the instance (an alias, an opaque type, a closure)",
            }))
        })?;
        let mut total: u64 = 0;
        // The variant the step before named, when traversing an enum (`offset_of_enum`), matching
        // `blaze-typeck` `rules/field.rs` `expr_offset_of`.
        let mut variant: Option<u32> = None;
        for step in steps {
            let (vi, index) = match self.node(t)? {
                PNode::Tuple(l) if variant.is_none() => {
                    let n = code_index(type_list(self.ground.view(), l).ok_or(malformed("a tuple's list past the ground table"))?.len())?;
                    (0, (0..n).find(|&i| blaze_typeck::Name::of_index(i) == step.name))
                }
                PNode::Record(schema, _) if variant.is_none() => (
                    0,
                    self.ground
                        .view()
                        .record_field_index(schema, step.name)
                        .or_else(|| cc.typed.types.record_field_index(schema, step.name)),
                ),
                PNode::Adt(key, _) => {
                    let adt = self.world.adt(key).ok_or(Stop::Refused(Refusal::Missing { what: "ADT definition", item: key }))?;
                    if adt.kind == AdtKind::Enum && variant.is_none() {
                        let vi = adt
                            .variants
                            .iter()
                            .position(|v| v.name == step.name)
                            .ok_or(malformed("an `offset_of!` step naming a variant its enum lacks"))?;
                        variant = Some(u32::from_usize(vi).ok_or(malformed("an `offset_of!` variant past `u32`"))?);
                        continue;
                    }
                    let vi = variant.take().unwrap_or(0);
                    let vi_usize = host_index(vi);
                    let v = adt.variants.get(vi_usize).ok_or(malformed("an `offset_of!` variant past its ADT"))?;
                    let own = adt.fields.get(checked_range(v.fields)?).ok_or(malformed("a variant's fields past its ADT"))?;
                    (vi, own.iter().position(|f| f.name == step.name).map(code_index).transpose()?)
                }
                PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
                | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..)
                | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..)
                | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..)
                | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..)
                | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..)
                | PNode::Dynamic(..) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..)
                | PNode::Foreign(..) => return Err(unsupported("`offset_of!` through a field of a type with no fields")),
            };
            let index = index.ok_or(malformed("an `offset_of!` step naming a field its container lacks"))?;
            let off = self.field_offset(t, vi, index)?;
            total = total.checked_add(off).filter(|&n| i64::try_from(n).is_ok())
                .ok_or(malformed("an `offset_of!` past isize::MAX"))?;
            t = self.field_ty(t, vi, index)?;
        }
        if variant.is_some() {
            return Err(malformed("an `offset_of!` ending on an enum variant with no field"));
        }
        Ok(total)
    }

    /// Whether `operand`'s last adjustment is an overloaded dereference: the checker records
    /// overloaded `*x` on `x` itself (rules/op.rs `expr_unary`), so `x`'s adjusted place IS `*x`.
    fn deref_on_operand(&self, cc: &Cc<'w, '_>, operand: ExprId) -> bool {
        cc.typed
            .adjust_rows(operand)
            .last()
            .and_then(|i| cc.typed.adjusts.1.get(i))
            .is_some_and(|k| matches!(k, AdjustKind::Deref { overloaded: Some(_) }))
    }

    /// An overloaded dereference adjustment (`*x` or autoderef through `Deref::deref` /
    /// `DerefMut::deref_mut`): borrows `out` (of ground type `ty`) as `&Self` / `&mut Self`,
    /// resolves the trait method at `[Self]` and calls it, then dereferences the returned
    /// `&Target` / `&mut Target` into a place of type `next`.
    fn overloaded_deref<A: Allocator + Clone>(
        &mut self,
        cc: &mut Cc<'w, '_>,
        code: &mut Code<A>,
        e: ExprId,
        out: Reg,
        ty: PTy,
        next: PTy,
        mutbl: Mutbl,
    ) -> R<'a, Reg> {
        let method = match self.world.deref_method(mutbl) {
            FnTraitMethod::Found(item) => item,
            FnTraitMethod::Absent => {
                return Err(unsupported(
                    "an overloaded `Deref` in a constant in a world that names no `Deref::deref` (ConstWorld::deref_method)",
                ));
            }
            FnTraitMethod::Pending { trait_ } => {
                return Err(Stop::Refused(Refusal::Missing {
                    what: "the trait members for `Deref` (ConstWorld::deref_method)",
                    item: trait_,
                }));
            }
        };
        let self_args = self.ground.intern_list(&[ty]).map_err(super::ground_failure)?;
        let (item, args) = self.resolve(method, self_args)?;
        enum DerefCall {
            Const,
            Panic,
            Intrinsic(Intrinsic),
        }
        let call_kind = match crate::call_kind(self.world, code.item, item) {
            FnKind::Const => {
                if let Some(feature) = self.world.const_unstable_denied(code.item, item) {
                    return Err(Stop::Refused(Refusal::UnstableConstFn { item, feature }));
                }
                DerefCall::Const
            }
            FnKind::Panic => DerefCall::Panic,
            FnKind::Intrinsic(i) => {
                if let Some(feature) = self.world.const_unstable_denied(code.item, item) {
                    return Err(Stop::Refused(Refusal::UnstableConstFn { item, feature }));
                }
                DerefCall::Intrinsic(i)
            }
            FnKind::NotConst => return Err(Stop::Refused(Refusal::NotConstFn { item })),
            FnKind::UnknownIntrinsic => return Err(Stop::Refused(Refusal::UnknownIntrinsic { item })),
            FnKind::Missing(fact) => return Err(Stop::Refused(Refusal::FnFact { item, fact })),
            FnKind::Ctor { .. } => return Err(malformed("a `Deref` impl that is a constructor")),
        };
        let self_ref_ty = self.ground.intern(PNode::Ref(mutbl, ty)).map_err(super::ground_failure)?;
        let ret_ref_ty = self.ground.intern(PNode::Ref(mutbl, next)).map_err(super::ground_failure)?;
        let place = self.as_place(cc, code, out, ty)?;
        let unsized_ = matches!(self.node(ty)?, PNode::Str | PNode::Slice(_));
        let thin = !layout::is_unsized(self.world, self.ground, ty, self.alloc)?;
        let meta = if thin {
            Meta::Drop
        } else if unsized_ {
            Meta::Need
        } else {
            Meta::Keep
        };
        let self_ref = self.reg(cc, Kind::V)?;
        let kind = self.borrow_kind(cc, e, mutbl)?;
        self.emit_borrow(code, cc, self_ref, place, meta, ty, kind)?;
        let regs = self.arg_regs(cc, code, &[(self_ref, self_ref_ty)])?;
        let k = u32::from_usize(code.calls.len()).ok_or(malformed("too many calls in a constant"))?;
        let ret_ref = match call_kind {
            DerefCall::Const => {
                with alloc = code.alloc.handle() { code.calls.try_push(Call { item, args, regs, link: Cell::new(u32::MAX), intrinsic: None, ret: ret_ref_ty })?; }
                let dst = self.reg(cc, Kind::V)?;
                self.emit(code, cc, Op::Call { dst, k })?;
                dst
            }
            DerefCall::Panic => {
                with alloc = code.alloc.handle() { code.calls.try_push(Call { item, args, regs, link: Cell::new(u32::MAX), intrinsic: None, ret: ret_ref_ty })?; }
                self.emit(code, cc, Op::Panic { k })?;
                self.reg(cc, Kind::V)?
            }
            DerefCall::Intrinsic(i) => {
                with alloc = code.alloc.handle() { code.calls.try_push(Call { item, args, regs, link: Cell::new(u32::MAX), intrinsic: Some(i), ret: ret_ref_ty })?; }
                let dst = self.reg(cc, Kind::V)?;
                self.emit(code, cc, Op::Intrinsic { dst, k })?;
                dst
            }
        };
        let dst = self.reg(cc, Kind::P)?;
        self.emit_deref(code, cc, dst, ret_ref, next)?;
        Ok(dst)
    }

    /// Whether pattern `top` binds anything by reference (`ref`, `ref mut`).
    fn binds_by_ref(&self, cc: &Cc<'w, '_>, top: PatId) -> bool {
        // Patterns are numbered after their parts: a pattern's subpatterns are below it, so the
        // ones from the lowest part up to `top` cover its tree (and maybe more: only `true`
        // costs, never correctness).
        let pats = cc.typed.body.pats;
        pats.get(..=top.ix()).map_or(true, |ps| ps.iter().any(|p| matches!(p, Pat::Bind { ann: blaze_typeck::BindAnn { by_ref: Some(_), .. }, .. })))
    }

    /// Applies `e`'s adjustments to its raw result and gives it in `mode`.
    fn adjust<A: Allocator + Clone>(&mut self, cc: &mut Cc<'w, '_>, code: &mut Code<A>, e: ExprId, mode: Mode) -> R<'a, ()> {
        let typed = cc.typed;
        let mut out = self.pop_r(cc)?;
        let mut ty = self.ety_c(cc, e)?;
        for i in typed.adjust_rows(e) {
            let next = self.cg(cc, *typed.adjusts.2.get(i).ok_or(malformed("a missing adjustment type"))?)?;
            out = match *typed.adjusts.1.get(i).ok_or(malformed("a missing adjustment kind"))? {
                // A fn pointer's safety, like a raw pointer's mutability: the same value.
                AdjustKind::NeverToAny | AdjustKind::MutToConstPointer | AdjustKind::UnsafeFnPointer => out,
                AdjustKind::Deref { overloaded: None } => {
                    let src = match *cc.kinds.get(host_index(out)).ok_or(malformed("a missing adjustment register"))? {
                        Kind::Local(_) => out,
                        Kind::V | Kind::P | Kind::Constant(_) => self.as_value(cc, code, out, ty)?,
                    };
                    let dst = self.reg(cc, Kind::P)?;
                    self.emit_deref(code, cc, dst, src, next)?;
                    dst
                }
                AdjustKind::Deref { overloaded: Some(mutbl) } => self.overloaded_deref(cc, code, e, out, ty, next, mutbl)?,
                AdjustKind::Borrow { raw: true, .. } => {
                    let src = self.as_place(cc, code, out, ty)?;
                    let dst = self.reg(cc, Kind::V)?;
                    self.emit(code, cc, Op::RawBorrow { dst, src })?;
                    dst
                }
                AdjustKind::Borrow { raw: false, .. } => {
                    let src = self.as_place(cc, code, out, ty)?;
                    let unsized_ = matches!(self.node(ty)?, PNode::Str | PNode::Slice(_));
                    let (PNode::Ref(mutbl, pointee) | PNode::Ptr(mutbl, pointee)) = self.node(next)? else {
                        return Err(malformed("a borrow adjustment without a pointer type"));
                    };
                    let thin = !layout::is_unsized(self.world, self.ground, pointee, self.alloc)?;
                    let meta = if thin {
                        Meta::Drop
                    } else if unsized_ {
                        Meta::Need
                    } else {
                        Meta::Keep
                    };
                    let dst = self.reg(cc, Kind::V)?;
                    let kind = self.borrow_kind(cc, e, mutbl)?;
                    self.emit_borrow(code, cc, dst, src, meta, pointee, kind)?;
                    dst
                }
                AdjustKind::ReifyFnPointer => self.reify(code, cc, ty)?,
                // The pointer is the closure's `FnOnce::call_once` at `[C, (A..)]`, the one
                // instance blaze-build's `closure_fn_addr` takes for the same coercion, so the
                // record's fn word names the function the build makes. The arguments' tuple is
                // the target pointer's inputs: the checker unified that pointer with the
                // closure's signature (rules/coerce.rs), so no closure facts are read. The
                // trait method is a trait's, never resolved: a closure has no impl to select.
                AdjustKind::ClosureFnPointer => {
                    let PNode::Closure { owner, .. } = self.node(ty)? else {
                        return Err(malformed("a closure's fn pointer made of a value that is not a closure"));
                    };
                    let PNode::FnPtr(sig, _) = self.node(next)? else { return Err(malformed("a closure coerced to a type that is not a fn pointer")) };
                    let call_once = match self.world.fn_trait_method(blaze_build::FnTrait::FnOnce) {
                        FnTraitMethod::Found(item) => item,
                        FnTraitMethod::Absent => return Err(unsupported(
                            "a closure as a fn pointer in a world that names no `FnOnce::call_once` (ConstWorld::fn_trait_method)",
                        )),
                        FnTraitMethod::Pending { trait_ } => return Err(Stop::Refused(Refusal::Missing {
                            what: "the trait members for `FnOnce::call_once` (ConstWorld::fn_trait_method)",
                            item: trait_,
                        })),
                    };
                    let all = type_list(self.ground.view(), sig).ok_or(malformed("a list past the ground table"))?;
                    let (_, ins) = all.split_last().ok_or(malformed("a fn pointer type without its output"))?;
                    let alloc = self.alloc;
                    let inputs = with alloc = alloc { cap::Vec::try_from_slice(ins) }?;
                    let inputs = LinearGuard::new(inputs, move |v| v.drop_with(alloc));
                    let list = self.ground.intern_list(inputs.as_slice()).map_err(super::ground_failure)?;
                    let tuple = self.ground.intern(PNode::Tuple(list)).map_err(super::ground_failure)?;
                    // Keyed over the owner's code identity by the one form the run keys a
                    // closure's method instance by (`blaze_build::closure_method_key_args`), so
                    // the image's fill finds the slot the run built.
                    let own = self.ground.intern_list(&[ty, tuple]).map_err(super::ground_failure)?;
                    let method = blaze_build::Instance { item: call_once, args: own };
                    let args = blaze_build::closure_method_key_args(method, self.ground, self.alloc)
                        .map_err(super::key_failure)?;
                    let key = self.instance(owner, args)?;
                    // The record names the method instance the build calls, under the key the
                    // run's slot of it has.
                    with alloc = code.alloc.handle() { code.fns.try_push(ConstFn { key, instance: method })?; }
                    let dst = self.reg(cc, Kind::V)?;
                    let k = code_index(code.fns.len() - 1)?;
                    self.emit(code, cc, Op::FnPtr { dst, k })?;
                    dst
                }
                AdjustKind::Unsize => self.unsize_c(cc, code, out, ty, next)?,
                AdjustKind::UnionInject { variant } => {
                    let PNode::Union(ul) = self.node(next)? else {
                        return Err(malformed("a union injection to a type that is not a structural union"));
                    };
                    if variant >= ul.len {
                        return Err(malformed("a union injection variant past its union"));
                    }
                    self.build(cc, code, next, variant, &[(0, out, ty)], false)?
                }
                AdjustKind::UnionWiden => {
                    if ty == next {
                        out
                    } else {
                        let src_pl = self.as_place(cc, code, out, ty)?;
                        self.remap_union(cc, code, src_pl, ty, next, None)?
                    }
                }
                AdjustKind::UniformityWiden => out,
                AdjustKind::RecordProject => {
                    if ty == next {
                        out
                    } else {
                        let PNode::Record(src_schema, _) = self.node(ty)? else {
                            return Err(malformed("a record projection from a type that is not a structural record"));
                        };
                        let PNode::Record(dst_schema, _) = self.node(next)? else {
                            return Err(malformed("a record projection to a type that is not a structural record"));
                        };
                        let dst_ty = self.ty(code, next)?;
                        let dst_is_zst = code
                            .tys
                            .get(host_index(dst_ty))
                            .is_some_and(|info| info.repr == Repr::Zst);
                        if dst_is_zst {
                            let dst = self.reg(cc, Kind::V)?;
                            self.emit_imm(code, cc, dst, next, Constant::Zst)?;
                            dst
                        } else {
                            let src_pl = self.as_place(cc, code, out, ty)?;
                            let alloc = self.alloc;
                            let src_names = LinearGuard::new(self.record_names_c(cc, src_schema)?, move |v| v.drop_with(alloc));
                            let dst_names = LinearGuard::new(self.record_names_c(cc, dst_schema)?, move |v| v.drop_with(alloc));
                            let mut parts = scratch_vec::<(u32, Reg, PTy)>(self.alloc);
                            for (di_idx, &nm) in dst_names.iter().enumerate() {
                                let si_idx = src_names
                                    .iter()
                                    .position(|&sn| sn == nm)
                                    .ok_or(malformed("a projected record missing a target field in source"))?;
                                let di = u32::from_usize(di_idx).ok_or(malformed("a record field index past `u32`"))?;
                                let si = u32::from_usize(si_idx).ok_or(malformed("a record field index past `u32`"))?;
                                let ft = self.field_ty(ty, 0, si)?;
                                let soff = self.field_offset(ty, 0, si)?;
                                let fpl = self.reg(cc, Kind::P)?;
                                self.emit_field(code, cc, fpl, src_pl, soff, false)?;
                                with alloc = self.alloc { parts.try_push((di, fpl, ft))?; }
                            }
                            self.build(cc, code, next, 0, &parts, false)?
                        }
                    }
                }
            };
            ty = next;
        }
        let out = match mode {
            Mode::Value => self.as_value(cc, code, out, ty)?,
            Mode::Place => self.as_place(cc, code, out, ty)?,
        };
        with alloc = self.alloc { cc.rs.try_push(out)?; }
        Ok(())
    }

    /// A call: a `const fn`, a constructor, a panic entry or an intrinsic.
    fn call_c<A: Allocator + Clone>(&mut self, cc: &mut Cc<'w, '_>, code: &mut Code<A>, e: ExprId) -> R<'a, ()> {
        let typed = cc.typed;
        let body = typed.body;
        let mut exprs = scratch_vec::<ExprId>(self.alloc);
        let mut vals = scratch_vec::<(Reg, PTy)>(self.alloc);
        match self.expr_c(cc, e)? {
            Expr::Call { args, .. } => {
                with alloc = self.alloc { exprs.try_extend_from_slice(body.expr_lists.get(checked_range(args)?).ok_or(malformed("a list past `expr_lists`"))?)?; }
                let at = cc.rs.len().checked_sub(exprs.len()).ok_or(malformed("the value stack ran out"))?;
                for (k, &x) in exprs.iter().enumerate() {
                    let r = *cc.rs.get(at + k).ok_or(malformed("the value stack ran out"))?;
                    with alloc = self.alloc { vals.try_push((r, self.final_ty_c(cc, x)?))?; }
                }
                cc.rs.truncate(at);
            }
            Expr::MethodCall { receiver, args, .. } => {
                with alloc = self.alloc { exprs.try_push(receiver)?; }
                with alloc = self.alloc { exprs.try_extend_from_slice(body.expr_lists.get(checked_range(args)?).ok_or(malformed("a list past `expr_lists`"))?)?; }
                let at = cc.rs.len().checked_sub(exprs.len()).ok_or(malformed("the value stack ran out"))?;
                for (k, &x) in exprs.iter().enumerate() {
                    let r = *cc.rs.get(at + k).ok_or(malformed("the value stack ran out"))?;
                    with alloc = self.alloc { vals.try_push((r, self.final_ty_c(cc, x)?))?; }
                }
                cc.rs.truncate(at);
            }
            Expr::Unary { operand, .. } => {
                with alloc = self.alloc { exprs.try_push(operand)?; }
                let r = cc.rs.pop().ok_or(malformed("the value stack ran out"))?;
                with alloc = self.alloc { vals.try_push((r, self.final_ty_c(cc, operand)?))?; }
            }
            Expr::Binary { op, lhs, rhs } => {
                with alloc = self.alloc { exprs.try_push(lhs)?; }
                with alloc = self.alloc { exprs.try_push(rhs)?; }
                let rr = cc.rs.pop().ok_or(malformed("the value stack ran out"))?;
                let lr = cc.rs.pop().ok_or(malformed("the value stack ran out"))?;
                let (mut lt, mut rt) = (self.final_ty_c(cc, lhs)?, self.final_ty_c(cc, rhs)?);
                if matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) {
                    lt = self.ground.intern(PNode::Ref(Mutbl::Not, lt)).map_err(super::ground_failure)?;
                    rt = self.ground.intern(PNode::Ref(Mutbl::Not, rt)).map_err(super::ground_failure)?;
                }
                with alloc = self.alloc { vals.try_push((lr, lt))?; }
                with alloc = self.alloc { vals.try_push((rr, rt))?; }
            }
            Expr::AssignOp { lhs, rhs, .. } => {
                with alloc = self.alloc { exprs.try_push(lhs)?; }
                with alloc = self.alloc { exprs.try_push(rhs)?; }
                let rr = cc.rs.pop().ok_or(malformed("the value stack ran out"))?;
                let lr = cc.rs.pop().ok_or(malformed("the value stack ran out"))?;
                let lt = self.final_ty_c(cc, lhs)?;
                let lt = self.ground.intern(PNode::Ref(Mutbl::Mut, lt)).map_err(super::ground_failure)?;
                let rt = self.final_ty_c(cc, rhs)?;
                with alloc = self.alloc { vals.try_push((lr, lt))?; }
                with alloc = self.alloc { vals.try_push((rr, rt))?; }
            }
            Expr::Missing | Expr::Lit(..) | Expr::Local(..) | Expr::Path(..) | Expr::Paren(..)
            | Expr::Block { .. } | Expr::If { .. } | Expr::Let { .. } | Expr::Match { .. } | Expr::Loop { .. }
            | Expr::Break { .. } | Expr::Continue { .. } | Expr::Return { .. } | Expr::Become { .. }
            | Expr::Field { .. } | Expr::TupleField { .. } | Expr::Assign { .. } | Expr::Ref { .. }
            | Expr::Cast { .. } | Expr::Tuple { .. } | Expr::Array { .. } | Expr::Repeat { .. }
            | Expr::Struct { .. } | Expr::Record { .. } | Expr::Index { .. } | Expr::Closure { .. }
            | Expr::FormatArgs { .. } | Expr::Await(..) | Expr::Do(..) | Expr::Defer(..)
            | Expr::AsyncBlock { .. } | Expr::Underscore | Expr::OffsetOf { .. } | Expr::RawRef { .. }
            | Expr::OutRef { .. } | Expr::ConstBlock { .. } | Expr::Asm { .. } => return Err(malformed("a call task")),
        }
        let row = rows(typed.callees.0, e).next();
        let (item, args) = match row {
            Some(i) => {
                let args = *typed.callees.2.get(i).ok_or(malformed("missing callee arguments"))?;
                let src = type_list(typed.types, args).ok_or(malformed("a list past the body's types"))?;
                let mut out = scratch_vec::<PTy>(self.alloc);
                for &t in src {
                    with alloc = self.alloc { out.try_push(self.cg(cc, t)?)?; }
                }
                let l = self.ground.intern_list(&out).map_err(super::ground_failure)?;
                (*typed.callees.1.get(i).ok_or(malformed("a missing callee item"))?, l)
            }
            None => {
                let Expr::Call { callee, .. } = self.expr_c(cc, e)? else { return Err(malformed("a method call with no callee")) };
                let ct = self.final_ty_c(cc, callee)?;
                match self.node(ct)? {
                    PNode::FnDef(k, l) => (k, l),
                    // Only a `const` closure may be called in a constant (E0015 otherwise; the
                    // unstable `const_closures`): its body is part of its owner's, compiled
                    // with its captures as the environment's fields, which is not built.
                    PNode::Closure { .. } => return Err(unsupported("a call of a `const` closure in a constant")),
                    PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
                    | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..)
                    | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..)
                    | PNode::Adt(..) | PNode::FnPtr(..) | PNode::Future(..) | PNode::Coroutine { .. }
                    | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
                    | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::Dynamic(..)
                    | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => return Err(unsupported("a call through a fn pointer in a constant")),
                }
            }
        };
        let (item, args) = self.resolve(item, args)?;
        let ret = self.ety_c(cc, e)?;
        let kind = crate::call_kind(self.world, code.item, item);
        let dst = match kind {
            FnKind::Const => {
                if let Some(feature) = self.world.const_unstable_denied(code.item, item) {
                    return Err(Stop::Refused(Refusal::UnstableConstFn { item, feature }));
                }
                let regs = self.arg_regs(cc, code, &vals)?;
                with alloc = code.alloc.handle() { code.calls.try_push(Call { item, args, regs, link: Cell::new(u32::MAX), intrinsic: None, ret })?; }
                let dst = self.reg(cc, Kind::V)?;
                let k = code_index(code.calls.len() - 1)?;
                self.emit(code, cc, Op::Call { dst, k })?;
                dst
            }
            FnKind::NotConst => return Err(Stop::Refused(Refusal::NotConstFn { item })),
            FnKind::UnknownIntrinsic => return Err(Stop::Refused(Refusal::UnknownIntrinsic { item })),
            FnKind::Missing(fact) => return Err(Stop::Refused(Refusal::FnFact { item, fact })),
            FnKind::Ctor { variant, .. } => {
                let mut fields = scratch_vec::<(u32, Reg, PTy)>(self.alloc);
                for (k, &(r, t)) in vals.iter().enumerate() {
                    with alloc = self.alloc { fields.try_push((code_index(k)?, r, t))?; }
                }
                self.build(cc, code, ret, variant, &fields, false)?
            }
            FnKind::Panic => {
                let regs = self.arg_regs(cc, code, &vals)?;
                with alloc = code.alloc.handle() { code.calls.try_push(Call { item, args, regs, link: Cell::new(u32::MAX), intrinsic: None, ret })?; }
                let k = code_index(code.calls.len() - 1)?;
                self.emit(code, cc, Op::Panic { k })?;
                self.reg(cc, Kind::V)?
            }
            FnKind::Intrinsic(Intrinsic::ConstEvalSelect) => {
                if let Some(feature) = self.world.const_unstable_denied(code.item, item) {
                    return Err(Stop::Refused(Refusal::UnstableConstFn { item, feature }));
                }
                // `const_eval_select(args, const_fn, rt_fn)`: the const fn, called with the
                // tuple's fields.
                let (&(tuple, tt), &f) = (vals.first().ok_or(malformed("`const_eval_select` arguments"))?, exprs.get(1).ok_or(malformed("`const_eval_select` arguments"))?);
                let ft = self.final_ty_c(cc, f)?;
                let PNode::FnDef(k, l) = self.node(ft)? else { return Err(malformed("`const_eval_select` of a value that is not a fn item")) };
                let PNode::Tuple(parts) = self.node(tt)? else { return Err(malformed("`const_eval_select` arguments that are not a tuple")) };
                let place = self.as_place(cc, code, tuple, tt)?;
                let mut inner = scratch_vec::<(Reg, PTy)>(self.alloc);
                for k in 0..parts.len {
                    let ft = self.field_ty(tt, 0, k)?;
                    let off = self.field_offset(tt, 0, k)?;
                    let tail = layout::is_unsized(self.world, self.ground, ft, self.alloc)?;
                    let fp = self.reg(cc, Kind::P)?;
                    self.emit_field(code, cc, fp, place, off, tail)?;
                    with alloc = self.alloc { inner.try_push((fp, ft))?; }
                }
                let (k, l) = self.resolve(k, l)?;
                if let Some(feature) = self.world.const_unstable_denied(code.item, k) {
                    return Err(Stop::Refused(Refusal::UnstableConstFn { item: k, feature }));
                }
                let regs = self.arg_regs(cc, code, &inner)?;
                with alloc = code.alloc.handle() { code.calls.try_push(Call { item: k, args: l, regs, link: Cell::new(u32::MAX), intrinsic: None, ret })?; }
                let dst = self.reg(cc, Kind::V)?;
                let k = code_index(code.calls.len() - 1)?;
                self.emit(code, cc, Op::Call { dst, k })?;
                dst
            }
            FnKind::Intrinsic(Intrinsic::DiscriminantValue) => {
                if let Some(feature) = self.world.const_unstable_denied(code.item, item) {
                    return Err(Stop::Refused(Refusal::UnstableConstFn { item, feature }));
                }
                // `discriminant_value(&v)`: the referent's discriminant, read through its
                // enum's facts as `as` reads it.
                let &(v, t) = vals.first().ok_or(malformed("`discriminant_value` argument"))?;
                let PNode::Ref(_, et) = self.node(t)? else { return Err(malformed("`discriminant_value` of a value that is not a reference")) };
                let (bits, _) = int_info_for_layout(self.node(ret)?, self.target).ok_or(malformed("a discriminant that is not an integer"))?;
                let e = self.enum_facts(code, et)?;
                let ty = self.ty(code, et)?;
                let place = self.reg(cc, Kind::P)?;
                self.emit_deref(code, cc, place, v, et)?;
                let dst = self.reg(cc, Kind::V)?;
                let k = code_index(code.discr_ops.len())?;
                with alloc = code.alloc.handle() { code.discr_ops.try_push(DiscrOp { e, ty, bits })?; }
                self.emit(code, cc, Op::Discr { dst, src: place, k })?;
                dst
            }
            FnKind::Intrinsic(i) => {
                if let Some(feature) = self.world.const_unstable_denied(code.item, item) {
                    return Err(Stop::Refused(Refusal::UnstableConstFn { item, feature }));
                }
                let regs = self.arg_regs(cc, code, &vals)?;
                with alloc = code.alloc.handle() { code.calls.try_push(Call { item, args, regs, link: Cell::new(u32::MAX), intrinsic: Some(i), ret })?; }
                let dst = self.reg(cc, Kind::V)?;
                let k = code_index(code.calls.len() - 1)?;
                self.emit(code, cc, Op::Intrinsic { dst, k })?;
                dst
            }
        };
        if matches!(kind, FnKind::Const | FnKind::Ctor { .. }) {
            *cc.promotion.get_mut(e.ix()).ok_or(malformed("a call past the body"))? = true;
        }
        with alloc = self.alloc { cc.rs.try_push(dst)?; }
        Ok(())
    }

    // ---- Patterns ----

    /// Compiles a match of `top` against the value at `place` of type `ty`, binding its
    /// bindings; a mismatch jumps to fixup list `fail`. An explicit work list; an or-pattern
    /// tries its alternatives in order, the first that matches binds.
    fn pattern<A: Allocator + Clone>(&mut self, cc: &mut Cc<'w, '_>, code: &mut Code<A>, top: PatId, place: Reg, ty: PTy, fail: u32) -> R<'a, ()> {
        self.record_or_bindings(cc, top)?;
        let typed = cc.typed;
        let body = typed.body;
        let mut work = scratch_vec::<P>(self.alloc);
        with alloc = self.alloc { work.try_push(P::Pat { p: top, place, ty, fail })?; }
        // Allow alternative fixups. The budget
        // belongs to compilation, independent of whether a body is cached.
        let mut fuel = body.pats.len().saturating_mul(8).saturating_add(256);
        while let Some(w) = work.pop() {
            fuel = fuel.checked_sub(1).ok_or(malformed("cyclic or excessively nested pattern"))?;
            if work.len() > fuel {
                return Err(malformed("an oversized pattern worklist"));
            }
            let (p, mut pl, mut t, fail) = match w {
                P::Pat { p, place, ty, fail } => (p, place, ty, fail),
                P::Alt { alts, i, place, ty, fail, join } => {
                    let alt = *body.pat_lists.get(checked_range(alts)?).and_then(|ps| ps.get(host_index(i))).ok_or(malformed("an or-pattern's alternative past its column"))?;
                    if i + 1 < alts.len {
                        let next = self.list(cc);
                        with alloc = self.alloc { work.try_push(P::AltEnd { alts, i, place, ty, fail, join, next })?; }
                        with alloc = self.alloc { work.try_push(P::Pat { p: alt, place, ty, fail: next })?; }
                    } else {
                        with alloc = self.alloc { work.try_push(P::Join { join })?; }
                        with alloc = self.alloc { work.try_push(P::Pat { p: alt, place, ty, fail })?; }
                    }
                    continue;
                }
                P::AltEnd { alts, i, place, ty, fail, join, next } => {
                    let j = self.jump(code, cc)?;
                    self.to_list(cc, join, j)?;
                    self.patch(code, cc, next)?;
                    with alloc = self.alloc { work.try_push(P::Alt { alts, i: i + 1, place, ty, fail, join })?; }
                    continue;
                }
                P::Join { join } => {
                    self.patch(code, cc, join)?;
                    continue;
                }
            };
            let pat = body.pats.get(p.ix()).copied().ok_or(malformed("a pattern past the body"))?;
            let mut node = self.node(t)?;
            // Default binding modes: a non-reference pattern against a reference matches
            // through it. The type depth is independent of the number of patterns.
            if matches!(node, PNode::Ref(..)) {
                let through = match pat {
                    Pat::Tuple { .. } | Pat::TupleStruct { .. } | Pat::Struct { .. } | Pat::Record { .. } | Pat::Slice { .. } | Pat::Range { .. } => true,
                    Pat::Bind { .. } => self.union_pat_c(cc, p).is_some(),
                    Pat::Lit(l) | Pat::NegLit(l) => !matches!(l, Lit::Str | Lit::ByteStr(_) | Lit::CStr),
                    Pat::Path(_) => matches!(self.pat_def_c(cc, p)?, Some(Def::Ctor { .. })),
                    Pat::Missing | Pat::Wild | Pat::Ref { .. } | Pat::Or { .. } | Pat::Regex { .. } => false,
                };
                if through {
                    let mut remaining = self.ground.len();
                    while let PNode::Ref(_, inner) = node {
                        remaining = remaining.checked_sub(1).ok_or(malformed("a cyclic reference type in a pattern"))?;
                        let v = self.as_value(cc, code, pl, t)?;
                        pl = self.reg(cc, Kind::P)?;
                        self.emit_deref(code, cc, pl, v, inner)?;
                        t = inner;
                        node = self.node(t)?;
                    }
                }
            }
            match pat {
                Pat::Missing => return Err(malformed("a missing pattern")),
                Pat::Wild => {}
                Pat::Bind { ann, sub, .. } => {
                    let lt = self.cg(cc, *typed.local_ty.get(p.ix()).ok_or(malformed("a binding with no type"))?)?;
                    match self.union_pat_c(cc, p) {
                        None => {
                            let by_ref = ann.by_ref.is_some() || (lt != t && matches!(self.node(lt)?, PNode::Ref(_, i) if i == t));
                            self.bind_at(cc, code, p, pl, lt, by_ref)?;
                            if let Some(s) = sub {
                                with alloc = self.alloc { work.try_push(P::Pat { p: s, place: pl, ty: t, fail })?; }
                            }
                        }
                        Some(UnionPat::Variant(v)) => {
                            let PNode::Union(ul) = node else {
                                return Err(malformed("a union variant pattern over a type that is not a structural union"));
                            };
                            if v >= ul.len {
                                return Err(malformed("a union variant pattern past its union"));
                            }
                            if ul.len > 1 {
                                self.if_variant(cc, code, pl, t, v, fail)?;
                            }
                            let ft = self.field_ty(t, v, 0)?;
                            let off = self.field_offset(t, v, 0)?;
                            let fpl = self.reg(cc, Kind::P)?;
                            self.emit_field(code, cc, fpl, pl, off, false)?;
                            let by_ref = ann.by_ref.is_some() || (lt != ft && matches!(self.node(lt)?, PNode::Ref(_, i) if i == ft));
                            self.bind_at(cc, code, p, fpl, lt, by_ref)?;
                            if let Some(s) = sub {
                                with alloc = self.alloc { work.try_push(P::Pat { p: s, place: fpl, ty: ft, fail })?; }
                            }
                        }
                        Some(UnionPat::Residual) => {
                            let (by_ref, dst_ty) = match self.node(lt)? {
                                PNode::Ref(_, inner) if matches!(self.node(inner)?, PNode::Union(_)) => (true, inner),
                                PNode::Union(_) => (ann.by_ref.is_some(), lt),
                                PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..)
                                | PNode::Str | PNode::Never | PNode::Tuple(..) | PNode::Record(..)
                                | PNode::Ref(..) | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..)
                                | PNode::Slice(..) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..)
                                | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..)
                                | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. }
                                | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. }
                                | PNode::ConstParam(..) | PNode::Dynamic(..) | PNode::ExTrait(..)
                                | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => return Err(malformed("a union residual binding whose type is not a structural union")),
                            };
                            let narrowed = self.remap_union(cc, code, pl, t, dst_ty, Some(fail))?;
                            let npl = self.as_place(cc, code, narrowed, dst_ty)?;
                            self.bind_at(cc, code, p, npl, lt, by_ref)?;
                            if let Some(s) = sub {
                                with alloc = self.alloc { work.try_push(P::Pat { p: s, place: npl, ty: dst_ty, fail })?; }
                            }
                        }
                    }
                }
                Pat::Ref { inner, .. } => {
                    let (PNode::Ref(_, it) | PNode::Ptr(_, it)) = node else { return Err(malformed("a reference pattern of a type that is not a reference")) };
                    let v = self.as_value(cc, code, pl, t)?;
                    let q = self.reg(cc, Kind::P)?;
                    self.emit_deref(code, cc, q, v, it)?;
                    with alloc = self.alloc { work.try_push(P::Pat { p: inner, place: q, ty: it, fail })?; }
                }
                Pat::Lit(_) | Pat::NegLit(_) => {
                    let want = self.pat_value(cc, code, p, t)?;
                    let have = self.as_value(cc, code, pl, t)?;
                    let k = code_index(code.if_sames.len())?;
                    with alloc = code.alloc.handle() { code.if_sames.try_push(IfSameOp { a: want, b: have, ty: t, konst: false })?; }
                    let j = self.emit(code, cc, Op::IfSame { k, fail: u32::MAX })?;
                    self.to_list(cc, fail, j)?;
                }
                Pat::Path(_) => match self.pat_def_c(cc, p)? {
                    Some(Def::Ctor { variant, .. }) => self.if_variant(cc, code, pl, t, variant, fail)?,
                    Some(Def::Const(_)) => {
                        let want = self.pat_value(cc, code, p, t)?;
                        let have = self.as_value(cc, code, pl, t)?;
                        let k = code_index(code.if_sames.len())?;
                        with alloc = code.alloc.handle() { code.if_sames.try_push(IfSameOp { a: want, b: have, ty: t, konst: true })?; }
                        let j = self.emit(code, cc, Op::IfSame { k, fail: u32::MAX })?;
                        self.to_list(cc, fail, j)?;
                    }
                    None | Some(Def::Fn(..) | Def::Static(..) | Def::Adt(..) | Def::Trait(..) | Def::TyParam(..)
                    | Def::Prim(..) | Def::SelfTy | Def::Alias(..)) => return Err(malformed("a path pattern with no definition")),
                },
                // `lo..=hi`, `lo..hi`, `lo..`, `..=hi`: the value compared with each bound
                // written, a jump to `fail` on the first it is outside.
                Pat::Range { lo, hi, inclusive } => {
                    let have = self.as_value(cc, code, pl, t)?;
                    let n = numeric_node(node, self.target);
                    let upper = if inclusive { BinOp::Le } else { BinOp::Lt };
                    for (bound, op) in [(lo, BinOp::Ge), (hi, upper)] {
                        let Some(b) = bound else { continue };
                        let want = self.pat_value(cc, code, b, t)?;
                        let within = self.reg(cc, Kind::V)?;
                        self.emit(code, cc, Op::Binary { dst: within, l: have, r: want, op, num: n, rnum: n })?;
                        let j = self.emit(code, cc, Op::Branch { cond: within, when: false, to: u32::MAX })?;
                        self.to_list(cc, fail, j)?;
                    }
                }
                Pat::Regex { .. } => return Err(unsupported("a regex pattern (`re\"...\"`) in a constant")),
                Pat::TupleStruct { elems, rest, .. } => {
                    let Some(Def::Ctor { variant, .. }) = self.pat_def_c(cc, p)? else { return Err(malformed("a tuple-struct pattern with no constructor")) };
                    self.if_variant(cc, code, pl, t, variant, fail)?;
                    let pats = body.pat_lists.get(checked_range(elems)?).ok_or(malformed("patterns past their column"))?;
                    let count = self.variant_fields(t, variant)?;
                    self.row(cc, code, &mut work, pats, rest, count, pl, t, variant, fail)?;
                }
                Pat::Tuple { elems, rest } => {
                    let PNode::Tuple(l) = node else { return Err(malformed("a tuple pattern of a type that is not a tuple")) };
                    let pats = body.pat_lists.get(checked_range(elems)?).ok_or(malformed("patterns past their column"))?;
                    self.row(cc, code, &mut work, pats, rest, l.len, pl, t, 0, fail)?;
                }
                Pat::Struct { fields, .. } => {
                    let variant = match self.pat_def_c(cc, p)? {
                        Some(Def::Ctor { variant, .. }) => variant,
                        None | Some(Def::Fn(_) | Def::Const(_) | Def::Static(..) | Def::Adt(_) | Def::Trait(_)
                          | Def::TyParam(_) | Def::Prim(_) | Def::SelfTy | Def::Alias(_)) => 0,
                    };
                    self.if_variant(cc, code, pl, t, variant, fail)?;
                    let PNode::Adt(key, _) = node else { return Err(malformed("a struct pattern of a type that is not an ADT")) };
                    let adt = self.world.adt(key).ok_or(Stop::Refused(Refusal::Missing { what: "ADT definition", item: key }))?;
                    let v = adt.variants.get(host_index(variant)).ok_or(malformed("a variant past its ADT"))?;
                    let names = adt.fields.get(checked_range(v.fields)?).ok_or(malformed("fields past their ADT"))?;
                    let fps = body.field_pats.get(checked_range(fields)?).ok_or(malformed("field patterns past their column"))?;
                    for fp in fps.iter().rev() {
                        let idx = names.iter().position(|f| f.name == fp.name).ok_or(malformed("a field name its variant lacks"))?;
                        let idx = code_index(idx)?;
                        let ft = self.field_ty(t, variant, idx)?;
                        let off = self.field_offset(t, variant, idx)?;
                        let tail = layout::is_unsized(self.world, self.ground, ft, self.alloc)?;
                        let fpl = self.reg(cc, Kind::P)?;
                        self.emit_field(code, cc, fpl, pl, off, tail)?;
                        with alloc = self.alloc { work.try_push(P::Pat { p: fp.pat, place: fpl, ty: ft, fail })?; }
                    }
                }
                Pat::Record { fields, .. } => {
                    let PNode::Record(schema, _) = node else {
                        return Err(malformed("a record pattern of a type that is not a structural record"));
                    };
                    let fps = body.field_pats.get(checked_range(fields)?).ok_or(malformed("field patterns past their column"))?;
                    for fp in fps.iter().rev() {
                        let idx = self.record_field_index_c(cc, schema, fp.name)?;
                        let ft = self.field_ty(t, 0, idx)?;
                        let off = self.field_offset(t, 0, idx)?;
                        let tail = layout::is_unsized(self.world, self.ground, ft, self.alloc)?;
                        let fpl = self.reg(cc, Kind::P)?;
                        self.emit_field(code, cc, fpl, pl, off, tail)?;
                        with alloc = self.alloc { work.try_push(P::Pat { p: fp.pat, place: fpl, ty: ft, fail })?; }
                    }
                }
                // The Reference, "Slice patterns": the elements before a `..` at their index,
                // those after it counted from the end, and the `..` itself (a wildcard, or the
                // pattern a `rest @ ..` binding is over) the part between, of the checker's type
                // for it: `[T]` over a slice, `[T; n - k]` over an array of `n` with `k` other
                // elements.
                Pat::Slice { elems, rest } => {
                    let (el, len) = match node {
                        PNode::Array(el, n) => (el, Some(self.len(n)?)),
                        PNode::Slice(el) => (el, None),
                        PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..)
                        | PNode::Str | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..)
                        | PNode::Ref(..) | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Pat(..) | PNode::Adt(..)
                        | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..)
                        | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..)
                        | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..)
                        | PNode::Dynamic(..) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..)
                        | PNode::Foreign(..) => return Err(malformed("a slice pattern of a type that is not an array or slice")),
                    };
                    let count = u64::from(elems.len);
                    let rest = rest.map(u64::from);
                    if rest.is_some_and(|r| r >= count) {
                        return Err(malformed("a slice pattern's `..` past its elements"));
                    }
                    let fixed = count - u64::from(rest.is_some());
                    match len {
                        Some(n) if n < fixed || (rest.is_none() && n != fixed) => {
                            let j = self.jump(code, cc)?;
                            self.to_list(cc, fail, j)?;
                            continue;
                        }
                        Some(_) => {}
                        None => {
                            let k = code_index(code.if_lens.len())?;
                            with alloc = code.alloc.handle() { code.if_lens.try_push((fixed, rest.is_some()))?; }
                            let j = self.emit(code, cc, Op::IfLen { place: pl, k, fail: u32::MAX })?;
                            self.to_list(cc, fail, j)?;
                        }
                    }
                    let (size, _) = self.size_align(el)?;
                    let offset = |i: u64| size.checked_mul(i).filter(|&n| i64::try_from(n).is_ok())
                        .ok_or(malformed("a slice pattern offset past isize::MAX"));
                    let pats = body.pat_lists.get(checked_range(elems)?).ok_or(malformed("patterns past their column"))?;
                    for (k, &sp) in pats.iter().enumerate().rev() {
                        let k = u64::from(code_index(k)?);
                        let q = self.reg(cc, Kind::P)?;
                        let ty = match rest {
                            Some(r) if k == r => {
                                let back = count - 1 - r;
                                match len {
                                    Some(_) => { self.emit_field(code, cc, q, pl, offset(k)?, false)?; }
                                    None => {
                                        let sk = code_index(code.slice_ops.len())?;
                                        with alloc = code.alloc.handle() { code.slice_ops.try_push(SliceOp { size, from: k, back })?; }
                                        self.emit(code, cc, Op::Subslice { dst: q, src: pl, k: sk })?;
                                    }
                                };
                                self.cg(cc, *typed.pat_ty.get(sp.ix()).ok_or(malformed("a pattern with no type"))?)?
                            }
                            Some(r) if k > r => {
                                let back = count - k;
                                match len {
                                    Some(n) => { self.emit_field(code, cc, q, pl, offset(n - back)?, false)?; }
                                    None => {
                                        let sk = code_index(code.slice_ops.len())?;
                                        with alloc = code.alloc.handle() { code.slice_ops.try_push(SliceOp { size, from: 0, back })?; }
                                        self.emit(code, cc, Op::FromEnd { dst: q, src: pl, k: sk })?;
                                    }
                                };
                                el
                            }
                            Some(_) | None => {
                                self.emit_field(code, cc, q, pl, offset(k)?, false)?;
                                el
                            }
                        };
                        with alloc = self.alloc { work.try_push(P::Pat { p: sp, place: q, ty, fail })?; }
                    }
                }
                Pat::Or { alts } => {
                    if alts.len == 0 {
                        return Err(malformed("an or-pattern with no alternatives"));
                    }
                    let join = self.list(cc);
                    with alloc = self.alloc { work.try_push(P::Alt { alts, i: 0, place: pl, ty: t, fail, join })?; }
                }
            }
        }
        Ok(())
    }

    /// The value a literal, negated literal or constant pattern `p` of type `t` stands for: a
    /// literal or constant pattern's, and each bound of a range pattern.
    fn pat_value<A: Allocator + Clone>(&mut self, cc: &mut Cc<'w, '_>, code: &mut Code<A>, p: PatId, t: PTy) -> R<'a, Reg> {
        let typed = cc.typed;
        match typed.body.pats.get(p.ix()).copied().ok_or(malformed("a pattern past the body"))? {
            pat @ (Pat::Lit(l) | Pat::NegLit(l)) => {
                let neg = matches!(pat, Pat::NegLit(_));
                let src = typed.lits.pat(p).ok_or(malformed("a literal pattern with no written text"))?;
                // `- 5` is one pattern: the literal is after the minus and its whitespace.
                let src = if neg { src.trim_start().strip_prefix('-').ok_or(malformed("a negative literal pattern with no minus"))?.trim_start() } else { src };
                self.lit_op(cc, code, l, src, t, neg)
            }
            Pat::Path(path) => {
                let Some(Def::Const(k)) = self.pat_def_c(cc, p)? else { return Err(malformed("a pattern's value that is not a constant")) };
                let (ids, args) = typed.pat_const_args;
                let recorded = match rows(ids, p).next() {
                    Some(i) => *args.get(i).ok_or(malformed("missing constant pattern arguments"))?,
                    None => List::EMPTY,
                };
                let cp = self.const_path(cc, code, k, path, recorded, t)?;
                self.as_value(cc, code, cp, t)
            }
            Pat::Missing | Pat::Wild | Pat::Bind { .. } | Pat::Tuple { .. } | Pat::Ref { .. }
            | Pat::TupleStruct { .. } | Pat::Struct { .. } | Pat::Record { .. } | Pat::Or { .. }
            | Pat::Slice { .. } | Pat::Range { .. } | Pat::Regex { .. } => Err(malformed("a range pattern's bound that is not a literal or a constant")),
        }
    }

    /// A jump to `fail` unless the value at `place` is variant `variant` (a type with one
    /// variant and no tag is variant 0).
    fn if_variant<A: Allocator + Clone>(&mut self, cc: &mut Cc<'w, '_>, code: &mut Code<A>, place: Reg, ty: PTy, variant: u32, fail: u32) -> R<'a, ()> {
        let e = self.enum_facts(code, ty)?;
        let facts = *code.enums.get(host_index(e)).ok_or(malformed("missing enum facts"))?;
        let j = match facts.tag_at() {
            Some(_) => {
                let k = code_index(code.if_variants.len())?;
                with alloc = code.alloc.handle() { code.if_variants.try_push((e, variant))?; }
                self.emit(code, cc, Op::IfVariant { place, k, fail: u32::MAX })?
            }
            // No tag: the one variant the layout names, known now.
            None if facts.variant(0, &code.discrs)? == variant => return Ok(()),
            None => self.jump(code, cc)?,
        };
        self.to_list(cc, fail, j)?;
        Ok(())
    }

    /// The index in `code.enums` of type `t`'s facts, found and checked the first time this
    /// code asks ([`EnumFacts`]); the explicit discriminants' records it reads join
    /// `code.reads`.
    fn enum_facts<A: Allocator + Clone>(&mut self, code: &mut Code<A>, t: PTy) -> R<'a, u32> {
        if let Some(k) = code.enums.iter().position(|f| f.ty == t) {
            return code_index(k);
        }
        let tag = {
            let (mut cx, l) = self.cx();
            l.tag(t, &mut cx)?
        };
        let at = code_index(code.discrs.len())?;
        let n = match self.node(t)? {
            PNode::Adt(adt, _) => {
                let def = self.world.adt(adt).ok_or(Stop::Refused(Refusal::Missing { what: "ADT definition", item: adt }))?;
                if def.kind == AdtKind::Enum {
                    let n = code_index(def.variants.len())?;
                    let mut reads = scratch_vec::<ContentId>(self.alloc);
                    super::discriminants_planted(self.world, self.target, adt, n, |d| {
                        with alloc = code.alloc.handle() { code.discrs.try_push(d)?; }
                        Ok(())
                    }, &mut reads, self.alloc, self.plant)?;
                    with alloc = code.alloc.handle() { code.reads.try_extend_from_slice(&reads)?; }
                    n
                } else {
                    0
                }
            }
            PNode::Union(l) => {
                type_list(self.ground.view(), l).ok_or(malformed("union variants past their type table"))?;
                for v in 0..l.len {
                    with alloc = code.alloc.handle() { code.discrs.try_push(i128::from(v))?; }
                }
                l.len
            }
            PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
            | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Ref(..) | PNode::OutRef(..)
            | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..) | PNode::FnDef(..)
            | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
            | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
            | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::Dynamic(..) | PNode::ExTrait(..)
            | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => 0,
        };
        with alloc = code.alloc.handle() { code.enums.try_push(EnumFacts { ty: t, tag, at, n })?; }
        code_index(code.enums.len() - 1)
    }

    /// The patterns of a row (a tuple's or a variant's fields) with an optional `..` at `rest`.
    fn row<A: Allocator + Clone>(
        &mut self,
        cc: &mut Cc<'w, '_>,
        code: &mut Code<A>,
        work: &mut cap::Vec<P>,
        pats: &[PatId],
        rest: Option<u32>,
        count: u32,
        pl: Reg,
        t: PTy,
        variant: u32,
        fail: u32,
    ) -> R<'a, ()> {
        let n = code_index(pats.len())?;
        if n > count || rest.is_some_and(|r| r > n) {
            return Err(malformed("tuple patterns past their fields"));
        }
        for (k, &sp) in pats.iter().enumerate().rev() {
            let k = code_index(k)?;
            let field = match rest {
                Some(r) if k >= r => count - (n - k),
                Some(_) | None => k,
            };
            let ft = self.field_ty(t, variant, field)?;
            let off = self.field_offset(t, variant, field)?;
            let tail = layout::is_unsized(self.world, self.ground, ft, self.alloc)?;
            let q = self.reg(cc, Kind::P)?;
            self.emit_field(code, cc, q, pl, off, tail)?;
            with alloc = self.alloc { work.try_push(P::Pat { p: sp, place: q, ty: ft, fail })?; }
        }
        Ok(())
    }
}

/// Validate a side column before adding its 32-bit start and length.
fn checked_range<'a>(list: List) -> R<'a, core::ops::Range<usize>> {
    list_range(list).ok_or(malformed("a side column range past u32"))
}

/// Code columns encode both positions and lengths in 32 bits.
fn code_index<'a>(index: usize) -> R<'a, u32> {
    u32::from_usize(index).ok_or(malformed("a code column past `u32`"))
}

/// Points a jump at `to`.
fn set_target(op: &mut Op, to: u32) {
    match op {
        Op::Jump { to: t }
        | Op::Branch { to: t, .. }
        | Op::IfVariant { fail: t, .. }
        | Op::IfSame { fail: t, .. }
        | Op::IfLen { fail: t, .. } => *t = to,
        Op::Imm { .. } | Op::Str { .. } | Op::Move { .. } | Op::Local { .. } | Op::Const { .. }
        | Op::Static { .. } | Op::Load { .. } | Op::Spill { .. } | Op::Deref { .. } | Op::Borrow { .. }
        | Op::RawBorrow { .. } | Op::Unsize { .. } | Op::UnsizeWide { .. } | Op::UnsizeDyn { .. }
        | Op::UnsizeDynUpcast { .. } | Op::FnPtr { .. } | Op::Unary { .. } | Op::Binary { .. }
        | Op::Cast { .. } | Op::Discr { .. } | Op::Field { .. } | Op::FieldWide { .. } | Op::Index { .. }
        | Op::Build { .. } | Op::Update { .. } | Op::Repeat { .. } | Op::Store { .. } | Op::StoreOp { .. }
        | Op::Call { .. } | Op::Intrinsic { .. } | Op::Panic { .. } | Op::ConstTryFail { .. } | Op::Ret { .. } | Op::Mark { .. }
        | Op::Kill { .. } | Op::Nop | Op::FromEnd { .. } | Op::Subslice { .. } | Op::Copy { .. }
        | Op::Late { .. } => {}
    }
}

/// How many results a task takes from the stack, and whether it leaves one.
fn shape<'a>(task: C, typed: &Typed<'_>) -> R<'a, (u32, bool)> {
    let body = typed.body;
    let expr = |e: ExprId| body.exprs.get(e.ix()).copied().ok_or(malformed("an expression past the body"));
    Ok(match task {
        C::Eval(..) | C::Block { .. } | C::LoopEnd(_) | C::Arm { .. } => (0, true),
        C::Adjust(..)
        | C::Unary(_)
        | C::Cast(_)
        | C::Ref(..)
        | C::RawRef(_)
        | C::Deref(_)
        | C::Field(_)
        | C::Repeat(_)
        | C::IfCond(_)
        | C::IfThen { .. }
        | C::IfElse { .. }
        | C::Logic(_)
        | C::LogicEnd { .. }
        | C::BlockEnd(_)
        | C::Break(_)
        | C::Return(_)
        | C::ConstTryFail { .. }
        | C::Match(_)
        | C::Guard { .. }
        | C::ArmBody { .. } => (1, true),
        C::Binary(_) | C::Index(_) => (2, true),
        C::StmtEnd { .. } | C::Let { .. } | C::LetElse { .. } | C::LoopBody(_) => (1, false),
        C::CondLink { .. } => (0, false),
        C::CondLet { .. } | C::CondBool { .. } => (1, false),
        C::IfLetEnd { .. } => (1, true),
        C::Aggregate(e) => {
            let (Expr::Tuple { elems } | Expr::Array { elems }) = expr(e)? else {
                return Err(malformed("an aggregate task"));
            };
            (elems.len, true)
        }
        C::Struct(e) => {
            let (Expr::Struct { fields, base, .. } | Expr::Record { fields, base }) = expr(e)? else {
                return Err(malformed("a struct task"));
            };
            let n = fields.len.checked_add(u32::from(base.expr().is_some())).ok_or(malformed("too many fields"))?;
            (n, true)
        }
        C::Call(e) => match expr(e)? {
            Expr::Call { args, .. } => (args.len, true),
            Expr::MethodCall { args, .. } => (args.len.checked_add(1).ok_or(malformed("too many method arguments"))?, true),
            Expr::Unary { .. } => (1, true),
            Expr::Binary { .. } | Expr::AssignOp { .. } => (2, true),
            Expr::Missing | Expr::Lit(..) | Expr::Local(..) | Expr::Path(..) | Expr::Paren(..)
            | Expr::Block { .. } | Expr::If { .. } | Expr::Let { .. } | Expr::Match { .. } | Expr::Loop { .. }
            | Expr::Break { .. } | Expr::Continue { .. } | Expr::Return { .. } | Expr::Become { .. }
            | Expr::Field { .. } | Expr::TupleField { .. } | Expr::Assign { .. } | Expr::Ref { .. }
            | Expr::Cast { .. } | Expr::Tuple { .. } | Expr::Array { .. } | Expr::Repeat { .. }
            | Expr::Struct { .. } | Expr::Record { .. } | Expr::Index { .. } | Expr::Closure { .. }
            | Expr::FormatArgs { .. } | Expr::Await(..) | Expr::Do(..) | Expr::Defer(..)
            | Expr::AsyncBlock { .. } | Expr::Underscore | Expr::OffsetOf { .. } | Expr::RawRef { .. }
            | Expr::OutRef { .. } | Expr::ConstBlock { .. } | Expr::Asm { .. } => (0, true),
        },
        // The place is on the stack unless the left side is a register local; the compile of
        // the task decides that, so both are counted from the expression.
        C::Assign(e) | C::AssignOp(e) => {
            let (Expr::Assign { lhs, .. } | Expr::AssignOp { lhs, .. }) = expr(e)? else {
                return Err(malformed("an assignment task"));
            };
            (if lhs_is_local(body, lhs)? { 1 } else { 2 }, true)
        }
    })
}

/// Whether `e`, through parentheses, is a local (a register local's assignment takes no place).
fn lhs_is_local<'a>(body: blaze_typeck::BodyView<'_>, mut e: ExprId) -> R<'a, bool> {
    for _ in 0..body.exprs.len() {
        let expr = body.exprs.get(e.ix()).ok_or(malformed("an assignment target past the body"))?;
        if let Expr::Paren(i) = expr {
            e = *i;
        } else {
            return Ok(matches!(expr, Expr::Local(_)));
        }
    }
    Err(malformed("cyclic parentheses in an assignment target"))
}
