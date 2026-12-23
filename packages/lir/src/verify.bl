//! The verifier: what makes columns a LIR function.
//!
//! [`structure`] checks what every reader relies on to index without going out of bounds:
//! each column's length, each tag, each table row's ranges, each operand's words, each index
//! into a table, and that `extra` holds the operands in instruction order and nothing else.
//! Blocks have leading parameters and one final terminator, the entry has no predecessors,
//! value operands name results and edge arguments match block parameters. A record read
//! from bytes ([`crate::persist::read`]) is checked this far.
//!
//! [`verify`] checks that, then what makes the function mean something: each instruction's
//! flags against its class, its operands' and result's types against [`Op::info`] and the
//! operation's rule, unique predecessors for normal return edges, and every use dominated
//! by its value. The builder runs it in debug builds, and in
//! release builds behind a check mode ([`crate::Builder::finish_checked`]).
//!
//! A coroutine body's `suspend` is, here, a two-way edge like any other: both of its blocks
//! exist, take no parameters and are not landing blocks, and what it returns is the
//! signature's. A value made before a `suspend` may be used after it, since in the body the
//! suspending block dominates what follows. There is no "pass done" flag: the coroutine pass
//! ([`crate::coroutine`]) leaves no `suspend`, enters each resume block from a switch at the
//! head, and so the dominance rule above, unchanged, is what refuses in its output any value
//! that would cross a poll outside the state.

use core::{alloc::Allocator, fmt};

use blaze_own::{Alloc, Erased, cap::Vec};

use crate::{
    GuardedVec, guard_vec,
    cfg::CfgAnalysis,
    flags::{Flags, Ordering},
    func::{
        AsmOperandKind, AsmPieceRec, Block, BlockKind, Conv, Ext, MemAttrsRec, NONE, ParamKind,
        PositionField, RefKind, SCOPE_IN, SigId, SigRec, SlotKind, Value, View,
    },
    op::{
        End, Field, GpuBuiltinKind, GpuDerivKind, Layout, Op, Operands, RayQueryKind, Res, SubgroupKind, TexSampleKind, Values,
        WalkError, Word, gpu_barrier, walk,
    },
    ty::{AddrSpace, Form, Scalar, Ty},
};

mod stream;

pub use stream::StreamVerifier;

/// Where a rule was broken.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum At {
    /// The function as a whole.
    Func,
    /// An instruction, with its operation's name (`?` for a byte that names none).
    Inst { inst: u32, op: &'static str },
    /// A block, in layout order.
    Block(u32),
    /// A row of a table, or an item of a column.
    Row { table: &'static str, row: u32 },
}

/// A rule of LIR a function breaks, and where.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VerifyError {
    pub at: At,
    pub rule: &'static str,
}

impl fmt::Display for VerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.at {
            At::Func => write!(f, "the function: {}", self.rule),
            At::Inst { inst, op } => write!(f, "v{inst} (`{op}`): {}", self.rule),
            At::Block(block) => write!(f, "block{block}: {}", self.rule),
            At::Row { table, row } => write!(f, "row {row} of `{table}`: {}", self.rule),
        }
    }
}

impl core::error::Error for VerifyError {}

type Result<T = ()> = core::result::Result<T, VerifyError>;

fn func(rule: &'static str) -> VerifyError {
    VerifyError { at: At::Func, rule }
}

fn row(table: &'static str, row: usize, rule: &'static str) -> VerifyError {
    VerifyError { at: At::Row { table, row: u32::try_from(row).unwrap_or(NONE) }, rule }
}

pub(super) fn inst(view: &View<'_>, at: usize, rule: &'static str) -> VerifyError {
    let op = view.ops.get(at).and_then(|&it| Op::from_byte(it)).map_or("?", Op::name);
    VerifyError { at: At::Inst { inst: u32::try_from(at).unwrap_or(NONE), op }, rule }
}

fn block(at: usize, rule: &'static str) -> VerifyError {
    VerifyError { at: At::Block(u32::try_from(at).unwrap_or(NONE)), rule }
}

fn walk_rule(error: WalkError<&'static str>) -> &'static str {
    match error {
        WalkError::Short => "operands past the end of `extra`",
        WalkError::NoScrutinee => "cases with no scrutinee before them",
        WalkError::Visit(rule) => rule,
    }
}

/// Whether `first..first + len` lies in a column of `of` items.
fn within(first: u32, len: u32, of: usize) -> bool {
    usize::try_from(u64::from(first) + u64::from(len)).is_ok_and(|end| end <= of)
}

/// Whether a 0-or-1-plus-row field names nothing or a row of a table of `rows`.
fn optional(field: u32, rows: usize) -> bool {
    crate::index(field) <= rows
}

/// THE PROOF THAT A VIEW IS LIR (D163, rule 74): a [`View`] that [`verify`] checked all the
/// way. Its field is private, so the one way to hold a `Verified` is to have verified the view
/// (or to own a [`VerifiedFunc`], whose one constructor verifies): an emitter that takes it
/// (blaze-emit `emit`, `emit_record`, blaze-tier `Tier::emit`) cannot be handed unchecked LIR,
/// and checks nothing again.
///
/// ```compile_fail
/// // Outside this module no proof is made by hand: its field is private.
/// fn forge(view: blaze_lir::View<'_>) -> blaze_lir::Verified<'_> { blaze_lir::Verified { view } }
/// ```
#[derive(Clone, Copy, Debug)]
pub struct Verified<'v> {
    view: View<'v>,
}

impl<'v> Verified<'v> {
    /// The view the proof is of.
    pub fn view(self) -> View<'v> {
        self.view
    }

    /// An owned copy, in `alloc`, carrying the proof: the copy's columns are the proven view's
    /// bytes, so it is the same function and is not checked again.
    pub fn to_verified_in<A: core::alloc::Allocator + Clone>(self, alloc: A) -> VerifiedFunc<A> {
        VerifiedFunc { func: self.view.to_func_in(alloc) }
    }
}

/// An owned function that [`verify`] checked all the way: what a builder hands an emitter
/// (blaze-build `Built::func`), so the proof travels with the function and the emitter takes
/// [`VerifiedFunc::verified`] without checking again (rule 74). Read only: a change to the
/// function needs [`VerifiedFunc::into_func`] and a new [`VerifiedFunc::new`], which verifies
/// again; nothing mutates a verified function in place.
#[derive(Debug)]
pub struct VerifiedFunc<A: core::alloc::Allocator> {
    func: crate::Func<A>,
}

impl<A: core::alloc::Allocator> VerifiedFunc<A> {
    /// `func` verified all the way ([`verify_in`], using `func`'s own allocator), or the rule it
    /// breaks.
    pub fn new(func: crate::Func<A>) -> core::result::Result<VerifiedFunc<A>, VerifyError> {
        verify_in(func.view(), func.allocator())?;
        Ok(VerifiedFunc { func })
    }

    /// The proof, borrowed: what an emitter takes.
    pub fn verified(&self) -> Verified<'_> {
        Verified { view: self.func.view() }
    }

    /// The function's view (verified; [`VerifiedFunc::verified`] when a proof is wanted).
    pub fn view(&self) -> View<'_> {
        self.func.view()
    }

    /// The function, read only.
    pub fn func(&self) -> &crate::Func<A> {
        &self.func
    }

    /// The function, its proof given up: changing it needs a new [`VerifiedFunc::new`].
    pub fn into_func(self) -> crate::Func<A> {
        self.func
    }
}

/// Checks `view` all the way: [`structure`], then what it means, using `alloc` for scratch.
/// The answer is the proof ([`Verified`]) every emitter takes.
pub fn verify_in<A: Allocator>(view: View<'_>, alloc: A) -> core::result::Result<Verified<'_>, VerifyError> {
    structure(view)?;
    semantics(&view, &alloc)?;
    Ok(Verified { view })
}

/// Checks `view` all the way: [`structure`], then what it means. The answer is the proof
/// ([`Verified`]) every emitter takes.
pub fn verify(view: View<'_>) -> core::result::Result<Verified<'_>, VerifyError> {
    verify_in(view, alloc::alloc::Global)
}

/// Checks what every reader of `view` relies on: lengths, tags, ranges and indices.
pub fn structure(view: View<'_>) -> Result {
    let n = view.ops.len();
    if !matches!(view.head.ptr_bits, 32 | 64) {
        return Err(func("a pointer width that is neither 32 nor 64"));
    }
    if view.head.attrs & !crate::func::FnAttrs::ALL != 0 {
        return Err(func("function attributes past the known ones"));
    }
    for (name, len) in [
        ("flags", view.flags.len()),
        ("tys", view.tys.len()),
        ("data", view.data.len()),
        ("attrs", view.attrs.len()),
        ("locs", view.locs.len()),
    ] {
        if len != n {
            return Err(row(name, len, "a per-instruction column of another length than `ops`"));
        }
    }
    if u32::try_from(n).is_err() || u32::try_from(view.extra.len()).is_err() {
        return Err(func("more instructions or operand words than a u32 counts"));
    }
    structure_blocks(&view)?;
    structure_tables(&view)?;
    structure_debug(&view)?;
    // Each instruction: its tag, its type, its operands, its attributes and location.
    let mut next_extra = 0usize;
    for (at, ((((&byte, &raw_ty), &data), &attrs), &loc)) in view.ops.iter()
        .zip(view.tys).zip(view.data).zip(view.attrs).zip(view.locs).enumerate()
    {
        let Some(op) = Op::from_byte(byte) else {
            return Err(inst(&view, at, "a byte that names no operation"));
        };
        let ty = Ty(raw_ty);
        check_ty(&view, ty).map_err(|rule| inst(&view, at, rule))?;
        let info = op.info();
        let mut visit = |word: Word| {
            index(&view, word, n, view.blocks())?;
            if let Word::Value(v) = word {
                if view.ty(Value(v)).is_none() {
                    return Err("a use of an instruction that makes no value");
                }
            }
            Ok(())
        };
        match info.layout {
            Layout::None => {
                if data != 0 {
                    return Err(inst(&view, at, "a `data` word where its operation has no operand"));
                }
            }
            Layout::Data(field) => {
                let word = inline_word(field, data);
                visit(word).map_err(|rule| inst(&view, at, rule))?;
            }
            Layout::Extra(fields) => {
                if crate::index(data) != next_extra {
                    return Err(inst(&view, at, "operands that do not follow the instruction before's in `extra`"));
                }
                let words = view.extra.get(next_extra..).ok_or_else(|| inst(&view, at, "operands past the end of `extra`"))?;
                let taken = walk(words, fields, ty, view.tys, &mut visit).map_err(|error| inst(&view, at, walk_rule(error)))?;
                next_extra = next_extra.checked_add(taken).ok_or_else(|| inst(&view, at, "operand offset overflow"))?;
            }
        }
        if !optional(attrs, view.mem_attrs.len()) {
            return Err(inst(&view, at, "an `attrs` word past `mem_attrs`"));
        }
        if attrs != 0 && matches!(info.attrs, crate::op::AttrUse::None) {
            return Err(inst(&view, at, "memory attributes on an operation that takes none"));
        }
        if !optional(loc, view.spans.len()) {
            return Err(inst(&view, at, "a location past `spans`"));
        }
    }
    if next_extra != view.extra.len() {
        return Err(func("words in `extra` no instruction takes"));
    }
    // Only use infallible opcode and signature accessors after checking tags
    // and table bounds. Readers build the CFG from each block's last op.
    block_shapes(&view)
}

fn inline_word(field: Field, data: u32) -> Word {
    match field {
        Field::Value => Word::Value(data),
        Field::Block => Word::Block(data),
        Field::Imm | Field::Offset | Field::IntCond | Field::FloatCond | Field::Rmw
        | Field::Ref | Field::Sig | Field::Slot | Field::Intrinsic | Field::Asm
        | Field::Target | Field::Values | Field::Blocks | Field::Mask | Field::Const
        | Field::Cases => Word::Of(field, data),
    }
}

/// Whether `ty` is a type of the encoding whose compound row exists.
fn check_ty(view: &View<'_>, ty: Ty) -> core::result::Result<(), &'static str> {
    if !ty.is_valid() {
        return Err("a type of no known encoding");
    }
    match ty.compound_row() {
        Some(row) if crate::index(row) >= view.compounds.len() => Err("a compound type past `compounds`"),
        Some(_) | None => Ok(()),
    }
}

/// Whether one word of an operand names something that exists.
fn index(view: &View<'_>, word: Word, values: usize, blocks: usize) -> core::result::Result<(), &'static str> {
    let ok = match word {
        Word::Value(value) => crate::index(value) < values,
        Word::Block(block) => crate::index(block) < blocks,
        Word::Of(field, word) => match field {
            Field::IntCond => crate::flags::IntCond::from_word(word).is_some(),
            Field::FloatCond => crate::flags::FloatCond::from_word(word).is_some(),
            Field::Rmw => crate::flags::AtomicRmw::from_word(word).is_some(),
            Field::Ref => crate::index(word) < view.refs.len(),
            Field::Sig => crate::index(word) < view.sigs.len(),
            Field::Slot => crate::index(word) < view.slots.len(),
            Field::Intrinsic => crate::index(word) < view.intrinsics.len(),
            Field::Asm => crate::index(word) < view.asms.len(),
            Field::Imm
            | Field::Offset
            | Field::Mask
            | Field::Const
            | Field::Cases
            | Field::Value
            | Field::Block
            | Field::Target
            | Field::Values
            | Field::Blocks => true,
        },
    };
    match ok {
        true => Ok(()),
        false => Err(match word {
            Word::Value(_) => "a value past the last instruction",
            Word::Block(_) => "a block past the last block",
            Word::Of(..) => "an operand that names no row, condition or operation",
        }),
    }
}

fn structure_blocks(view: &View<'_>) -> Result {
    let n = view.ops.len();
    if view.block_starts.len() != view.block_kinds.len() {
        return Err(row("block_kinds", view.block_kinds.len(), "a block column of another length than `block_starts`"));
    }
    if n == 0 || view.block_starts.is_empty() {
        return Err(func("no instructions or no blocks: a function has an entry block"));
    }
    if view.block_starts.first() != Some(&0) {
        return Err(block(0, "an entry block that does not start at the first instruction"));
    }
    let mut previous = None;
    for (b, (&start, &kind)) in view.block_starts.iter().zip(view.block_kinds).enumerate() {
        if crate::index(start) >= n {
            return Err(block(b, "a block that starts past the last instruction"));
        }
        if previous.is_some_and(|prev| start <= prev) {
            return Err(block(b, "a block that does not start after the one before it: blocks are in layout order and none is empty"));
        }
        previous = Some(start);
        if BlockKind::from_byte(kind).is_none() {
            return Err(block(b, "a block kind of no known kind"));
        }
    }
    Ok(())
}

fn column_range<T>(column: &[T], first: u32, len: u32) -> Result<&[T]> {
    column.get(crate::index(first)..).and_then(|tail| tail.get(..crate::index(len)))
        .ok_or_else(|| func("a table range past its column"))
}

fn structure_tables(view: &View<'_>) -> Result {
    let ptr_bytes = view.head.ptr_bits / 8;
    if crate::index(view.head.sig) >= view.sigs.len() {
        return Err(func("its own signature past `sigs`"));
    }
    // Establish disjoint ranges before walking any variable-length row.
    // Otherwise overlapping rows can make us rescan the entire column per row.
    canonical(view)?;
    for (r, rec) in view.compounds.iter().enumerate() {
        if rec.len == 0 {
            return Err(row("compounds", r, "a compound of no members"));
        }
    }
    for (r, &member) in view.compound_tys.iter().enumerate() {
        let ty = Ty(member);
        if !ty.is_valid() || ty.is_none() || matches!(ty.form(), Form::Compound) {
            return Err(row("compound_tys", r, "a member that is not a scalar or vector"));
        }
    }
    for (r, rec) in view.sigs.iter().enumerate() {
        if Conv::from_byte(rec.conv).is_none() || rec.bits & !SigRec::VARIADIC != 0 || rec.pad != [0; 2] {
            return Err(row("sigs", r, "a convention, bit or padding of no known meaning"));
        }
    }
    for (r, rec) in view.sig_params.iter().enumerate() {
        let ty = Ty(rec.ty);
        if check_ty(view, ty).is_err() || ty.is_none() {
            return Err(row("sig_params", r, "a type that is not one"));
        }
        if Ext::from_byte(rec.ext).is_none() || ParamKind::from_byte(rec.kind).is_none() {
            return Err(row("sig_params", r, "an extension or kind of no known meaning"));
        }
        if !optional(rec.facts, view.param_facts.len()) {
            return Err(row("sig_params", r, "facts past `param_facts`"));
        }
    }
    for (r, rec) in view.param_facts.iter().enumerate() {
        if !optional(rec.range, view.ranges.len()) || rec.pad != [0; 6] || rec.align >= 64 {
            return Err(row("param_facts", r, "a range past `ranges`, padding or an alignment of no meaning"));
        }
        if *rec == crate::func::ParamFactsRec::default() {
            return Err(row("param_facts", r, "facts that claim nothing, which are written as none"));
        }
    }
    let mem_bits = MemAttrsRec::NAMED.iter().fold(0, |all, it| all | it.0);
    for (r, rec) in view.mem_attrs.iter().enumerate() {
        if !optional(rec.range, view.ranges.len()) || rec.bits & !mem_bits != 0 {
            return Err(row("mem_attrs", r, "a range past `ranges` or a bit of no meaning"));
        }
        if rec.align >= 64 || rec.src_align >= 64 || rec.pointee_align >= 64 {
            return Err(row("mem_attrs", r, "an alignment past 2^63"));
        }
        if *rec == MemAttrsRec::default() {
            return Err(row("mem_attrs", r, "attributes that claim nothing, which are written as none"));
        }
    }
    for (r, rec) in view.refs.iter().enumerate() {
        match RefKind::from_word(rec.kind) {
            None => return Err(row("refs", r, "a kind of no known meaning")),
            Some(RefKind::Data) if crate::index(rec.place) >= view.datas.len() => {
                return Err(row("refs", r, "data past `datas`"));
            }
            Some(RefKind::Data | RefKind::Func | RefKind::Static | RefKind::Tls | RefKind::Vtable) => {}
        }
    }
    for (r, rec) in view.datas.iter().enumerate() {
        if rec.align >= 32 {
            return Err(row("datas", r, "an alignment past 2^31"));
        }
        let relocs = column_range(view.data_relocs, rec.relocs_first, rec.relocs_len)?;
        for reloc in relocs {
            if crate::index(reloc.target) >= view.refs.len()
                || u64::from(reloc.offset) + u64::from(ptr_bytes) > u64::from(rec.bytes_len)
            {
                return Err(row("datas", r, "an address past its data or naming no reference"));
            }
        }
        let positions = column_range(view.data_positions, rec.positions_first, rec.positions_len)?;
        let mut end = 0u64;
        for position in positions {
            let at = u64::from(position.offset);
            if PositionField::from_word(position.field).is_none() || at + 4 > u64::from(rec.bytes_len) {
                return Err(row("datas", r, "a source position of no known field, or past its data"));
            }
            if at < end {
                return Err(row("datas", r, "source positions not by ascending offset, or overlapping"));
            }
            end = at + 4;
        }
        // Positions are sorted and disjoint. Only the first one ending past
        // the relocation's start can witness an overlap.
        for reloc in relocs {
            let start = u64::from(reloc.offset);
            let i = positions.partition_point(|p| u64::from(p.offset) + 4 <= start);
            if positions.get(i).is_some_and(|p| u64::from(p.offset) < start + u64::from(ptr_bytes)) {
                return Err(row("datas", r, "a source position overlapping an address"));
            }
        }
    }
    for (r, rec) in view.intrinsics.iter().enumerate() {
        if crate::index(rec.sig) >= view.sigs.len() {
            return Err(row("intrinsics", r, "a signature past `sigs`"));
        }
        if core::str::from_utf8(column_range(view.names, rec.name_first, rec.name_len)?).is_err() {
            return Err(row("intrinsics", r, "a name that is not UTF-8"));
        }
    }
    for (r, rec) in view.slots.iter().enumerate() {
        if SlotKind::from_byte(rec.kind).is_none() || rec.pad != [0; 2] || rec.align >= 32 {
            return Err(row("slots", r, "a kind, padding or alignment of no meaning"));
        }
    }
    for (r, rec) in view.asms.iter().enumerate() {
        let options = crate::func::AsmRec::NAMED.iter().fold(0, |all, it| all | it.0);
        if rec.options & !options != 0 {
            return Err(row("asms", r, "an option of no known meaning"));
        }
        // A naked tail jump would leave a compiler-generated frame on the caller's stack.
        if rec.options & crate::func::AsmRec::NAKED != 0 && view.head.attrs & crate::func::FnAttrs::NAKED == 0 {
            return Err(row("asms", r, "a `naked_asm!` block outside a naked function"));
        }
        if core::str::from_utf8(view.asm_str(rec.clobbers_first, rec.clobbers_len)).is_err() {
            return Err(row("asms", r, "clobbers that are not UTF-8"));
        }
        let pieces = column_range(view.asm_pieces, rec.pieces_first, rec.pieces_len)?;
        let mut text_before = false;
        for piece in pieces {
            match piece.kind {
                AsmPieceRec::TEXT => {
                    if core::str::from_utf8(view.asm_str(piece.a, piece.b)).is_err() {
                        return Err(row("asms", r, "template text that is not UTF-8"));
                    }
                    if piece.b == 0 || text_before {
                        return Err(row("asms", r, "an empty text piece or two in a row, which are written as one"));
                    }
                    text_before = true;
                }
                AsmPieceRec::OPERAND => {
                    let modifier = char::from_u32(piece.b).filter(|it| piece.b == 0 || it.is_ascii_alphanumeric());
                    if piece.a >= rec.operands_len || modifier.is_none() {
                        return Err(row("asms", r, "a template operand past its operands or a modifier that is not a letter or digit"));
                    }
                    text_before = false;
                }
                _ => return Err(row("asms", r, "a template piece of no known kind")),
            }
        }
        let operands = column_range(view.asm_operands, rec.operands_first, rec.operands_len)?;
        for operand in operands {
            let Some(kind) = AsmOperandKind::from_byte(operand.kind) else {
                return Err(row("asms", r, "an operand of no known kind"));
            };
            if core::str::from_utf8(view.asm_str(operand.reg_first, operand.reg_len)).is_err()
                || operand.class > 1
                || operand.pad != [0; 2]
            {
                return Err(row("asms", r, "an operand's register that is not UTF-8, or its class or padding of no meaning"));
            }
            if matches!(kind, AsmOperandKind::Sym) && crate::index(operand.aux) >= view.refs.len() {
                return Err(row("asms", r, "a `sym` operand naming no reference"));
            }
        }
    }
    if core::str::from_utf8(view.features).is_err() {
        return Err(func("target features that are not UTF-8"));
    }
    for r in 0..view.sigs.len() {
        let Ok(id) = u32::try_from(r) else {
            return Err(row("sigs", r, "a signature index beyond u32"));
        };
        let sig = view.sig(SigId(id));
        if Conv::from_byte(sig.conv) == Some(Conv::BlazeResult) && !sig.is_blaze_result() {
            return Err(row("sigs", r, "BlazeResult requires plain arguments and an optional GPR followed by i1 carry"));
        }
        let mut sret = false;
        for param in sig.params {
            match ParamKind::from_byte(param.kind) {
                Some(ParamKind::Value) => {}
                Some(ParamKind::Sret | ParamKind::Byval) => {
                    if Ty(param.ty) != Ty::PTR {
                        return Err(row("sigs", r, "a byval or sret parameter that is not a pointer"));
                    }
                    if param.kind == ParamKind::Sret.to_byte() {
                        if sret {
                            return Err(row("sigs", r, "more than one sret parameter"));
                        }
                        sret = true;
                    }
                }
                None => return Err(row("sigs", r, "an unknown parameter kind")),
            }
        }
        if sig.rets.iter().any(|p| p.kind != ParamKind::Value.to_byte()) {
            return Err(row("sigs", r, "a byval or sret in the return list"));
        }
    }
    Ok(())
}

/// Whether the ranges `(first, len)` follow one another from 0 and end at `total`.
fn tiles(ranges: impl Iterator<Item = (u32, u32)>, total: usize) -> bool {
    let mut at = 0u64;
    for (first, len) in ranges {
        if u64::from(first) != at {
            return false;
        }
        at += u64::from(len);
    }
    usize::try_from(at) == Ok(total)
}

/// Each list table's rows lie one after another in their columns, in row order, and fill
/// them: so one function has one encoding, and equal functions are equal bytes.
fn canonical(view: &View<'_>) -> Result {
    let checks: [(&'static str, bool); 8] = [
        ("compounds", tiles(view.compounds.iter().map(|it| (it.first, it.len)), view.compound_tys.len())),
        (
            "sigs",
            tiles(
                view.sigs.iter().map(|it| (it.first, u32::from(it.params) + u32::from(it.rets))),
                view.sig_params.len(),
            ),
        ),
        ("datas", tiles(view.datas.iter().map(|it| (it.bytes_first, it.bytes_len)), view.data_bytes.len())),
        ("datas", tiles(view.datas.iter().map(|it| (it.relocs_first, it.relocs_len)), view.data_relocs.len())),
        ("datas", tiles(view.datas.iter().map(|it| (it.positions_first, it.positions_len)), view.data_positions.len())),
        ("intrinsics", tiles(view.intrinsics.iter().map(|it| (it.name_first, it.name_len)), view.names.len())),
        ("asms", tiles(view.asms.iter().map(|it| (it.pieces_first, it.pieces_len)), view.asm_pieces.len())),
        ("asms", tiles(view.asms.iter().map(|it| (it.operands_first, it.operands_len)), view.asm_operands.len())),
    ];
    if let Some(&(table, _)) = checks.iter().find(|it| !it.1) {
        return Err(row(table, 0, "rows that do not follow one another in their columns, in row order"));
    }
    // Only now are the pieces and operands safe to slice. Each block's text
    // contains its template, its operands' registers and then its clobbers.
    let mut offset = 0u64;
    for rec in view.asms {
        let pieces = column_range(view.asm_pieces, rec.pieces_first, rec.pieces_len)?
            .iter()
            .filter(|it| it.kind == AsmPieceRec::TEXT)
            .map(|it| (it.a, it.b));
        let regs = column_range(view.asm_operands, rec.operands_first, rec.operands_len)?
            .iter()
            .map(|it| (it.reg_first, it.reg_len));
        for (first, len) in pieces.chain(regs).chain(core::iter::once((rec.clobbers_first, rec.clobbers_len))) {
            if offset != u64::from(first) {
                return Err(row("asms", 0, "asm text ranges that do not follow one another in row order"));
            }
            offset += u64::from(len);
        }
    }
    if usize::try_from(offset) != Ok(view.asm_text.len()) {
        return Err(row("asms", 0, "asm text ranges that do not follow one another in row order"));
    }
    Ok(())
}

fn structure_debug(view: &View<'_>) -> Result {
    for (name, column) in [("span_scopes", view.span_scopes), ("span_inlined", view.span_inlined)] {
        if !column.is_empty() && column.len() != view.spans.len() {
            return Err(row(name, column.len(), "a per-span column of another length than `spans`"));
        }
    }
    for (r, &scope) in view.span_scopes.iter().enumerate() {
        if scope.checked_sub(SCOPE_IN).is_some_and(|id| crate::index(id) >= view.scope_parents.len()) {
            return Err(row("span_scopes", r, "a scope past `scope_parents`"));
        }
    }
    for (r, &inlined) in view.span_inlined.iter().enumerate() {
        if inlined != NONE && crate::index(inlined) >= view.inlined.len() {
            return Err(row("span_inlined", r, "an inlined body past `inlined`"));
        }
    }
    for (r, &parent) in view.scope_parents.iter().enumerate() {
        if parent != NONE && crate::index(parent) >= r {
            return Err(row("scope_parents", r, "a parent that does not come before it"));
        }
    }
    for (r, rec) in view.inlined.iter().enumerate() {
        if rec.parent != NONE && crate::index(rec.parent) >= r {
            return Err(row("inlined", r, "a parent that does not come before it"));
        }
    }
    for (r, rec) in view.variables.iter().enumerate() {
        if crate::index(rec.slot) >= view.slots.len()
            || (rec.scope != NONE && crate::index(rec.scope) >= view.scope_parents.len())
            || rec.param > 1
        {
            return Err(row("variables", r, "a slot or scope past its table, or a parameter flag of no meaning"));
        }
    }
    Ok(())
}

/// An edge from a block's terminator.
#[derive(Clone, Copy, Debug)]
struct Edge<'a> {
    to: Block,
    kind: EdgeKind<'a>,
}

#[derive(Clone, Copy, Debug)]
enum EdgeKind<'a> {
    /// A jump, a branch, a switch's case: with arguments.
    Plain(Values<'a>),
    /// An `invoke`'s return or an `asm_br`'s fall-through: the instruction's value is
    /// defined there.
    Normal,
    /// An `invoke`'s unwind edge: the exception is the landing block's parameter.
    Unwind,
    /// An `asm_br`'s label.
    Label,
    /// A `suspend`'s resume or cancel block.
    Suspend,
}

/// Calls `f` with every edge from the terminator `at`.
fn edges<'a>(view: &View<'a>, at: usize, f: impl FnMut(Edge<'a>)) {
    operand_edges(view.op(at), view.operands(at), f);
}

fn operand_edges<'a>(op: Op, mut operands: Operands<'a>, mut f: impl FnMut(Edge<'a>)) {
    if op == Op::Jump {
        let target = operands.target();
        f(Edge { to: target.block, kind: EdgeKind::Plain(target.args) });
    } else if op == Op::Br {
        operands.value();
        for _ in 0..2 {
            let target = operands.target();
            f(Edge { to: target.block, kind: EdgeKind::Plain(target.args) });
        }
    } else if op == Op::Switch {
        let scrutinee = operands.value();
        let default = operands.target();
        f(Edge { to: default.block, kind: EdgeKind::Plain(default.args) });
        for (_, target) in operands.cases(scrutinee) {
            f(Edge { to: target.block, kind: EdgeKind::Plain(target.args) });
        }
    } else if matches!(op, Op::Invoke | Op::InvokeIndirect) {
        operands.word();
        operands.sig();
        f(Edge { to: operands.block(), kind: EdgeKind::Normal });
        f(Edge { to: operands.block(), kind: EdgeKind::Unwind });
    } else if op == Op::AsmBr {
        operands.asm();
        f(Edge { to: operands.block(), kind: EdgeKind::Normal });
        for &label in operands.blocks() {
            f(Edge { to: Block(label), kind: EdgeKind::Label });
        }
    } else if op == Op::Suspend {
        operands.imm();
        f(Edge { to: operands.block(), kind: EdgeKind::Suspend });
        f(Edge { to: operands.block(), kind: EdgeKind::Suspend });
    }
}

/// The value a `switch` scrutinises, when `block`'s ONE incoming edge is that switch's default
/// with no arguments: then every run that reaches `block` has just compared that value with
/// each case and matched none. `None` when any other edge reaches it, or none does. One scan
/// of the terminators (the edges' one reader, [`edges`]); what the emitter asks of an
/// `unreachable` that begins its block, to say where the value it fell through on is held
/// (blaze-emit pass.rs, blaze-code record.rs `Held`).
pub fn sole_switch_default(view: &View<'_>, block: Block) -> Option<Value> {
    if structure(*view).is_err() {
        return None;
    }
    let mut reached = 0u32;
    let mut scrutinee = None;
    let Ok(block_count) = u32::try_from(view.blocks()) else { return None };
    for b in 0..block_count {
        let at = view.terminator(Block(b));
        edges(view, at, |edge| reached = reached.saturating_add(u32::from(edge.to == block)));
        if reached > 1 {
            return None;
        }
        if view.op(at) == Op::Switch {
            let mut operands = view.operands(at);
            let value = operands.value();
            let default = operands.target();
            if default.block == block && default.args.is_empty() {
                scrutinee = Some(value);
            }
        }
    }
    if reached == 1 { scrutinee } else { None }
}

fn block_id(b: usize) -> Result<u32> {
    let Ok(id) = u32::try_from(b) else {
        return Err(block(b, "block index overflow"));
    };
    Ok(id)
}

/// The block of each instruction, by layout.
fn block_of<'a>(view: &View<'_>, scratch: Alloc<'a>) -> Result<GuardedVec<'a, u32>> {
    let mut of = guard_vec(with alloc = scratch { Vec::from_elem(0u32, view.len()) }, scratch);
    for b in 0..view.blocks() {
        let id = block_id(b)?;
        of.get_mut(view.block(Block(id))).ok_or_else(|| block(b, "invalid block range"))?.fill(id);
    }
    Ok(of)
}

fn block_shapes(view: &View<'_>) -> Result {
    let own = view.sig(SigId(view.head.sig));
    // Blocks: parameters at the head, one terminator at the end; landing blocks' one
    // parameter.
    for b in 0..view.blocks() {
        let id = Block(block_id(b)?);
        let range = view.block(id);
        let params = view.params(id);
        let kind = view.block_kind(id);
        for at in range.start..range.end {
            let op = view.op(at);
            if op == Op::Param && at >= params.end {
                return Err(inst(view, at, "a parameter after an instruction of its block"));
            }
            let last = at + 1 == range.end;
            match (op.info().end, last) {
                (End::Yes, false) => return Err(inst(view, at, "a terminator before its block's end")),
                (End::No, true) => return Err(block(b, "a block whose last instruction is not a terminator")),
                (End::Yes, true) | (End::No, false) => {}
            }
        }
        if kind.is_landing() && (params.len() != 1 || view.tys.get(params.start) != Some(&Ty::PTR.0)) {
            return Err(block(b, "a landing block whose parameters are not the one exception pointer"));
        }
        if b == 0 {
            if kind.is_landing() {
                return Err(block(0, "an entry block that is a landing block"));
            }
            let tys = view.tys.get(params).ok_or_else(|| block(b, "invalid parameter range"))?.iter().copied();
            if !tys.eq(own.params.iter().map(|it| it.ty)) {
                return Err(block(0, "entry parameters that are not the signature's"));
            }
        }
    }
    // Edges.
    for b in 0..view.blocks() {
        let at = view.terminator(Block(block_id(b)?));
        let mut bad = None;
        edges(view, at, |edge| {
            if bad.is_some() {
                return;
            }
            if edge.to.0 == 0 {
                bad = Some("an edge to the entry block, which has no predecessors");
                return;
            }
            let kind = view.block_kind(edge.to);
            let params = view.params(edge.to);
            bad = match edge.kind {
                EdgeKind::Plain(args) => {
                    if kind.is_landing() {
                        Some("a jump to a landing block, which only unwind edges reach")
                    } else if args.len() != params.len()
                        || !args.iter().zip(params).all(|(arg, at)| Some(&view.ty(arg).0) == view.tys.get(at))
                    {
                        Some("arguments that are not their block's parameters")
                    } else {
                        None
                    }
                }
                EdgeKind::Normal => (kind.is_landing() || !params.is_empty())
                    .then_some("a return edge to a block with parameters or a landing block"),
                EdgeKind::Unwind => (!kind.is_landing()).then_some("an unwind edge to a block that is not a landing block"),
                EdgeKind::Label => (kind.is_landing() || !params.is_empty())
                    .then_some("a label to a block with parameters or a landing block"),
                EdgeKind::Suspend => (kind.is_landing() || !params.is_empty())
                    .then_some("a suspend whose resume or cancel block has parameters or is a landing block"),
            };
        });
        if let Some(rule) = bad {
            return Err(inst(view, at, rule));
        }
    }
    Ok(())
}

/// Checks what `view`, whose [`structure`] holds, means.
fn semantics<A: Allocator>(view: &View<'_>, alloc: &A) -> Result {
    let own = view.sig(SigId(view.head.sig));
    let cfg = CfgAnalysis::build(view, alloc);
    if !cfg.dom_settled {
        return Err(func("incomplete dominator analysis"));
    }
    let arena = Erased::new(alloc);
    let scratch = arena.handle();
    // A return edge defines a value at its destination. Include parallel edges
    // and unreachable predecessors too, unlike the deduplicated CFG.
    #[derive(Clone, Copy)]
    enum Incoming {
        Empty,
        Ordinary,
        Return,
    }
    let mut incoming = guard_vec(with alloc = scratch { Vec::from_elem(Incoming::Empty, view.blocks()) }, scratch);
    for b in 0..view.blocks() {
        let b_u32 = block_id(b)?;
        let mut bad = None;
        edges(view, view.terminator(Block(b_u32)), |edge| {
            if bad.is_some() {
                return;
            }
            let target = edge.to.index();
            let state = match incoming.get_mut(target) {
                Some(state) => state,
                None => {
                    bad = Some(block(b, "edge past the last block"));
                    return;
                }
            };
            match (*state, matches!(edge.kind, EdgeKind::Normal)) {
                (Incoming::Empty, true) => *state = Incoming::Return,
                (Incoming::Empty | Incoming::Ordinary, false) => *state = Incoming::Ordinary,
                (Incoming::Return, true | false) | (Incoming::Ordinary, true) => {
                    bad = Some(block(target, "a return edge to a block with another predecessor"));
                }
            }
        });
        if let Some(error) = bad {
            return Err(error);
        }
    }
    let of = block_of(view, scratch)?;
    // Instructions.
    for (at, (&raw_ty, &data)) in view.tys.iter().zip(view.data).enumerate() {
        let op = view.op(at);
        let info = op.info();
        let flags = view.flags(at);
        let ty = Ty(raw_ty);
        check_op_result(op, flags, ty).map_err(|rule| inst(view, at, rule))?;
        let operands = view.operands(at);
        types(view, operands, op, flags, ty, &own, alloc).map_err(|rule| inst(view, at, rule))?;
        check_memory(view, operands, op, ty, |value| {
            let i = value.index();
            memory_fact(view.op(i), view.operands(i), view.head.ptr_bits)
        })
        .map_err(|rule| inst(view, at, rule))?;
        // Structure has already checked value references, even unreachable ones.
        let mut visit = |word: Word| {
            if let Word::Value(value) = word {
                if let Some(rule) = dominance(view, &cfg, &of, value, at) {
                    return Err(rule);
                }
            }
            Ok(())
        };
        match info.layout {
            Layout::None => {}
            Layout::Data(field) => {
                if field == Field::Value {
                    visit(Word::Value(data)).map_err(|rule| inst(view, at, rule))?;
                }
            }
            Layout::Extra(fields) => {
                let words = view.extra.get(crate::index(data)..).ok_or_else(|| inst(view, at, "invalid operand offset"))?;
                walk(words, fields, ty, view.tys, &mut visit).map_err(|error| inst(view, at, walk_rule(error)))?;
            }
        }
    }
    let own_conv = Conv::from_byte(own.conv);
    if own_conv.is_some_and(Conv::is_gpu) {
        verify_gpu_function(view, own_conv, &cfg, &of, alloc, false)?;
    } else {
        for at in 0..view.len() {
            if view.op(at) == Op::GpuDiscard {
                return Err(inst(view, at, "`gpu_discard` is only valid in `gpu_fragment` functions"));
            }
        }
    }
    Ok(())
}

const UNIFORM: u8 = 0;
const SUBGROUP: u8 = 1;
const VARYING: u8 = 2;

/// Verifies GPU-specific structural/semantic rules and post-dominator convergence for a
/// `Conv::Gpu*` function (Rule 74: single proof gate inside `verify_in`).
///
/// `skip_convergence_plant` is `false` in production; tests pass `true` only as the
/// `SkipConvergenceCheck` planted-bug control for `blaze-sim` DST oracle verification.
pub(crate) fn verify_gpu_function<A: Allocator>(
    view: &View<'_>,
    own_conv: Option<Conv>,
    cfg: &CfgAnalysis<&A>,
    of: &[u32],
    alloc: &A,
    skip_convergence_plant: bool,
) -> Result {
    if !cfg.dom_settled || of.len() != view.len() {
        return Err(func("incomplete GPU control-flow analysis"));
    }
    let is_fragment = own_conv == Some(Conv::GpuFragment);
    let is_device_helper = own_conv == Some(Conv::GpuDevice);
    let arena = Erased::new(alloc);
    let scratch = arena.handle();
    let mut val_level = guard_vec(with alloc = scratch { Vec::from_elem(UNIFORM, view.len()) }, scratch);
    let mut required = guard_vec(Vec::new(), scratch);
    // Classify stage legality, result uniformity floors and convergence in one exhaustive pass.
    for (at, level) in val_level.iter_mut().enumerate() {
        let op = view.op(at);
        match op {
            Op::Invoke
            | Op::InvokeIndirect
            | Op::Resume
            | Op::TlsAddr
            | Op::FrameAddress
            | Op::ReturnAddress
            | Op::StackPointer
            | Op::DynAlloca
            | Op::StackSave
            | Op::StackRestore
            | Op::Suspend
            | Op::Cancelled => {
                return Err(inst(view, at, "a host-only operation inside a GPU function"));
            }
            Op::GpuDiscard if !is_fragment => {
                return Err(inst(view, at, "`gpu_discard` is only valid in `gpu_fragment` functions"));
            }
            Op::GpuDeriv if !(is_fragment || is_device_helper) => {
                return Err(inst(view, at, "`gpu_deriv` is only valid in `gpu_fragment` or `gpu_device` functions"));
            }
            Op::GpuDiscard => {}
            Op::GpuDeriv => with alloc = scratch { required.push((at, SUBGROUP)) },
            Op::GpuBarrier => {
                let scope = *view.data.get(at).ok_or_else(|| func("missing barrier scope"))?;
                let subgroup = (scope & gpu_barrier::SCOPE_MASK) == gpu_barrier::SCOPE_SUBGROUP;
                with alloc = scratch { required.push((at, if subgroup { SUBGROUP } else { UNIFORM })) };
            }
            Op::TexSample => {
                let mut o = view.operands(at);
                let implicit = TexSampleKind::from_word(o.imm()) == Some(TexSampleKind::Implicit);
                if implicit && !(is_fragment || is_device_helper) {
                    return Err(inst(
                        view,
                        at,
                        "implicit-LOD `tex_sample` is only valid in `gpu_fragment` or `gpu_device` functions",
                    ));
                }
                if implicit {
                    with alloc = scratch { required.push((at, SUBGROUP)) };
                }
            }
            Op::GpuBuiltin => {
                let Some(kind) = GpuBuiltinKind::from_word(view.operands(at).imm()) else {
                    return Err(inst(view, at, "a `gpu_builtin` with an unknown kind"));
                };
                *level = if kind.is_workgroup_uniform() {
                    UNIFORM
                } else if kind.is_subgroup_uniform() {
                    SUBGROUP
                } else {
                    VARYING
                };
            }
            Op::SubgroupOp => {
                with alloc = scratch { required.push((at, SUBGROUP)) };
                let Some(kind) = SubgroupKind::from_word(view.operands(at).imm()) else {
                    return Err(inst(view, at, "a `subgroup_op` with an unknown kind"));
                };
                *level = match kind {
                    SubgroupKind::Elect | SubgroupKind::PrefixAdd => VARYING,
                    SubgroupKind::Ballot
                    | SubgroupKind::ReduceAdd
                    | SubgroupKind::ReduceMin
                    | SubgroupKind::ReduceMax
                    | SubgroupKind::BroadcastFirst => SUBGROUP,
                    SubgroupKind::Shuffle | SubgroupKind::ShuffleXor => UNIFORM,
                };
            }
            Op::Param => {
                // Stage inputs and helper arguments can differ between invocations.
                if of.get(at) == Some(&0) && own_conv != Some(Conv::GpuKernel) {
                    *level = VARYING;
                }
            }
            Op::SlotAddr => {
                let id = view.operands(at).slot();
                let slot = view.slots.get(id.index()).ok_or_else(|| inst(view, at, "unknown slot"))?;
                if SlotKind::from_byte(slot.kind) != Some(SlotKind::WorkgroupShared) {
                    *level = VARYING;
                }
            }
            Op::Call | Op::CallIndirect | Op::TailCall | Op::TailCallIndirect => {
                // GPU_CONVERGENT belongs to the callee, not the caller. Neither a reference
                // nor a signature carries its attributes. Without a verified, freely movable
                // PURE call, assume the helper could contain a workgroup barrier.
                if !view.flags(at).contains(Flags::PURE) {
                    with alloc = scratch { required.push((at, UNIFORM)) };
                }
                if matches!(op, Op::Call | Op::CallIndirect) {
                    *level = VARYING;
                }
            }
            // Uniform operands do not imply uniform observations. Even identical atomic adds
            // to a shared counter can return a different old value in every lane.
            Op::Uninit | Op::Load | Op::MaskedLoad | Op::Gather | Op::Memcmp
            | Op::AtomicLoad | Op::AtomicRmw | Op::Cmpxchg
            | Op::TargetIntrinsic | Op::Asm | Op::AsmBr | Op::RayQuery => *level = VARYING,
            Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst | Op::Null | Op::Add
            | Op::Sub | Op::Mul | Op::Neg | Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem
            | Op::And | Op::Or | Op::Xor | Op::Not | Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl
            | Op::Rotr | Op::Umulhi | Op::Smulhi | Op::UaddSat | Op::SaddSat | Op::UsubSat
            | Op::SsubSat | Op::Umin | Op::Umax | Op::Smin | Op::Smax | Op::UaddOverflow
            | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow | Op::UmulOverflow
            | Op::SmulOverflow | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev
            | Op::Icmp | Op::Fcmp | Op::Select | Op::Zext | Op::Sext | Op::Trunc | Op::Fpext
            | Op::Fptrunc | Op::FptoUi | Op::FptoSi | Op::UitoFp | Op::SitoFp | Op::Bitcast
            | Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::Frem | Op::FminNum | Op::FmaxNum
            | Op::Fminimum | Op::Fmaximum | Op::Fcopysign | Op::Fneg | Op::Fabs | Op::Sqrt
            | Op::Floor | Op::Ceil | Op::Ftrunc | Op::Nearest | Op::Fround | Op::Fma
            | Op::Fmuladd | Op::Freeze | Op::Assume | Op::PtrAdd | Op::PtrAddr | Op::Expose
            | Op::FromExposed | Op::PtrWithAddr | Op::FuncAddr | Op::DataAddr | Op::SlotLive
            | Op::SlotDead | Op::Store | Op::Memcpy | Op::Memmove | Op::Memset | Op::AtomicStore
            | Op::Fence | Op::Splat | Op::Extract | Op::Insert | Op::Shuffle | Op::Swizzle
            | Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor
            | Op::ReduceUmin | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax | Op::ReduceFadd
            | Op::ReduceFmul | Op::ReduceFmin | Op::ReduceFmax | Op::Bitmask | Op::MaskedStore
            | Op::Scatter | Op::Project | Op::Jump | Op::Br | Op::Switch | Op::Return
            | Op::Unreachable | Op::Trap | Op::AddrSpaceCast => {}
        }
    }
    if skip_convergence_plant || required.is_empty() {
        return Ok(());
    }
    let mut blk_level = guard_vec(with alloc = scratch { Vec::from_elem(UNIFORM, view.blocks()) }, scratch);
    verify_gpu_convergence(view, cfg, of, alloc, &mut val_level, &mut blk_level)?;
    for &(at, req) in required.iter() {
        let b = *of.get(at).ok_or_else(|| func("missing instruction block"))?;
        if cfg.is_reachable(b) && *blk_level.get(crate::index(b)).ok_or_else(|| func("missing block level"))? > req {
            return Err(inst(view, at, "a convergent GPU operation inside divergent control flow"));
        }
        if cfg.is_reachable(b) && matches!(view.op(at), Op::CallIndirect | Op::TailCallIndirect) {
            let callee = view.operands(at).value();
            if *val_level.get(callee.index()).ok_or_else(|| func("missing callee level"))? > req {
                return Err(inst(view, at, "a potentially convergent GPU call with a divergent callee"));
            }
        }
    }
    Ok(())
}

/// Next unvisited ancestor on a postdominator path. Path compression lets overlapping
/// dependence regions share work even when their reconvergence points differ.
fn unvisited_postdom(next: &mut [u32], mut b: u32) -> Result<u32> {
    let invalid = || func("invalid postdominator link");
    loop {
        let parent = *next.get(crate::index(b)).ok_or_else(invalid)?;
        if parent == b {
            return Ok(b);
        }
        let grandparent = *next.get(crate::index(parent)).ok_or_else(invalid)?;
        *next.get_mut(crate::index(b)).ok_or_else(invalid)? = grandparent;
        b = grandparent;
    }
}

/// Solve max-only dependencies strongest first. Once reached, a node already has its final
/// level, including in loops. A terminator's level represents divergence on its outgoing
/// edges (an asm_br result is already varying).
fn verify_gpu_convergence<A: Allocator>(
    view: &View<'_>,
    cfg: &CfgAnalysis<&A>,
    of: &[u32],
    alloc: &A,
    val_level: &mut [u8],
    blk_level: &mut [u8],
) -> Result {
    let arena = Erased::new(alloc);
    let scratch = arena.handle();
    let mut first = guard_vec(with alloc = scratch { Vec::from_elem(usize::MAX, view.len()) }, scratch);
    let mut uses = guard_vec(Vec::new(), scratch);
    let mut invalid_link = false;
    let mut link = |def: usize, user: usize| {
        if let Some(head) = first.get_mut(def) {
            with alloc = scratch { uses.push((user, *head)) };
            *head = uses.len() - 1;
        } else {
            invalid_link = true;
        }
    };
    for &b in &cfg.rpo {
        let block = Block(b);
        let term = view.terminator(block);
        for at in view.block(block).start..term {
            // Fixed floors include subgroup reductions/broadcasts: their operands may
            // vary without making the result vary within the subgroup. Shuffles start
            // uniform and inherit their operands' levels.
            let ty = Ty(*view.tys.get(at).ok_or_else(|| func("missing value type"))?);
            if val_level.get(at) == Some(&UNIFORM) && !ty.is_none() {
                view.each_value(at, |def| link(crate::index(def), at));
            }
        }
        if matches!(view.op(term), Op::Br | Op::Switch) {
            link(view.operands(term).value().index(), term);
        }
        // Use actual edges, including parallel edges with different arguments. At a
        // merge the incoming control selects the parameters even if all args are literals.
        edges(view, term, |edge| {
            if let EdgeKind::Plain(args) = edge.kind {
                let start = view.block(edge.to).start;
                for (i, arg) in args.iter().enumerate() {
                    link(arg.index(), start + i);
                    link(term, start + i);
                }
            }
        });
    }

    if invalid_link {
        return Err(func("invalid GPU value dependency"));
    }
    let postdom = CfgAnalysis::build_postdom(view, alloc);
    if !postdom.dom_settled {
        return Err(func("incomplete postdominator analysis"));
    }
    let Ok(exit) = u32::try_from(view.blocks()) else {
        return Err(func("GPU exit block overflow"));
    };
    let mut next = guard_vec(with alloc = scratch { Vec::with_capacity(postdom.blocks) }, scratch);
    for b in 0..postdom.blocks {
        let Ok(id) = u32::try_from(b) else {
            return Err(func("postdominator index overflow"));
        };
        with alloc = scratch { next.push(id) }
    }
    let mut work = guard_vec(Vec::new(), scratch);
    for level in [VARYING, SUBGROUP] {
        for (at, &seed) in val_level.iter().enumerate() {
            if seed == level && cfg.is_reachable(*of.get(at).ok_or_else(|| func("missing instruction block"))?) {
                with alloc = scratch { work.push(at) };
            }
        }
        while let Some(at) = work.pop() {
            let mut edge = *first.get(at).ok_or_else(|| func("missing GPU use list"))?;
            while edge != usize::MAX {
                let &(user, following) = uses.get(edge).ok_or_else(|| func("invalid GPU use link"))?;
                let current = val_level.get_mut(user).ok_or_else(|| func("missing GPU value level"))?;
                if *current < level {
                    *current = level;
                    with alloc = scratch { work.push(user) };
                }
                edge = following;
            }
            let b = *of.get(at).ok_or_else(|| func("missing instruction block"))?;
            if at != view.terminator(Block(b)) {
                continue;
            }
            // Direct control dependence is the path from each successor up to (but
            // excluding) ipdom(b). The worklist propagates transitive dependence via
            // the newly marked blocks' terminators. A jump normally has an empty path.
            // If an arm cannot exit, postdom ignores it: do not assume any reconvergence.
            // Inside an exitless SCC even jumps must forward divergence to their successor.
            let succs = cfg.succs(b);
            let stop = if succs.iter().any(|&s| !postdom.is_reachable(s)) {
                exit
            } else {
                postdom.idom(b)
            };
            for &succ in succs {
                let mut c = unvisited_postdom(&mut next, succ)?;
                // Compression can skip the stop itself. Stop at any ancestor of it.
                while c != exit && !postdom.dominates(c, stop) {
                    *blk_level.get_mut(crate::index(c)).ok_or_else(|| func("missing GPU block level"))? = level;
                    let term = view.terminator(Block(c));
                    let current = val_level.get_mut(term).ok_or_else(|| func("missing GPU value level"))?;
                    if *current < level {
                        *current = level;
                        with alloc = scratch { work.push(term) };
                    }
                    let parent = postdom.idom(c);
                    let link = next.get_mut(crate::index(c)).ok_or_else(|| func("invalid postdominator link"))?;
                    *link = if parent == NONE { exit } else { parent };
                    c = unvisited_postdom(&mut next, c)?;
                }
            }
        }
    }
    Ok(())
}

/// Why the use of `value` at instruction `at` is not dominated by its definition, if it is
/// not.
fn dominance<A: Allocator>(view: &View<'_>, cfg: &CfgAnalysis<A>, of: &[u32], value: u32, at: usize) -> Option<&'static str> {
    let value = crate::index(value);
    let (Some(&use_block), Some(&defining_block)) = (of.get(at), of.get(value)) else {
        return Some("a value outside the block map");
    };
    if !cfg.is_reachable(use_block) {
        return None;
    }
    let defining = view.op(value);
    // An invoke's or asm_br's value is defined at the head of the block it returns to.
    let (def_block, def_at) = if matches!(defining, Op::Invoke | Op::InvokeIndirect | Op::AsmBr) {
        let mut operands = view.operands(value);
        operands.word();
        if defining != Op::AsmBr {
            operands.sig();
        }
        let normal = operands.block();
        (normal.0, view.block(normal).start)
    } else {
        (defining_block, value + 1)
    };
    if !cfg.is_reachable(def_block) {
        return Some("a use of a value of an unreachable block");
    }
    let ok = match def_block == use_block {
        true => def_at <= at,
        false => cfg.dominates(def_block, use_block),
    };
    (!ok).then_some("a use its value does not dominate")
}

fn same_lanes(a: Ty, b: Ty) -> bool {
    a.form() == b.form() && a.lanes() == b.lanes()
}

fn is_int_ty(ty: Ty) -> bool {
    ty.is_int() && !matches!(ty.form(), Form::Compound)
}

fn is_float_ty(ty: Ty) -> bool {
    ty.is_float() && !matches!(ty.form(), Form::Compound)
}

fn check_op_result(op: Op, flags: Flags, ty: Ty) -> core::result::Result<(), &'static str> {
    let info = op.info();
    if let Some(rule) = info.flags.check(flags) {
        return Err(rule);
    }
    match info.result {
        Res::None if !ty.is_none() => Err("a result type on an operation that makes none"),
        Res::Some if ty.is_none() => Err("no result type on an operation that makes one"),
        Res::None | Res::Some | Res::Any => Ok(()),
    }
}

/// The only producer facts needed after checking operand types. A constant
/// used as a dyn_alloca alignment must already have pointer width.
#[derive(Clone, Copy)]
enum MemoryFact {
    InvalidAlignment,
    Slot(crate::func::SlotId),
}

fn memory_fact(op: Op, mut operands: Operands<'_>, bits: u32) -> Option<MemoryFact> {
    if op == Op::SlotAddr {
        return Some(MemoryFact::Slot(operands.slot()));
    }
    let constant = if op == Op::Iconst {
        crate::arith::iconst_value(operands.imm(), bits)
    } else if op == Op::IconstWide {
        crate::arith::wide_value(operands.constant(), bits)
    } else {
        return None;
    };
    (!constant.is_power_of_two()).then_some(MemoryFact::InvalidAlignment)
}

fn check_memory(
    view: &View<'_>,
    mut operands: Operands<'_>,
    op: Op,
    ty: Ty,
    fact: impl Fn(Value) -> Option<MemoryFact>,
) -> core::result::Result<(), &'static str> {
    if op == Op::DynAlloca {
        operands.value();
        if matches!(fact(operands.value()), Some(MemoryFact::InvalidAlignment)) {
            return Err("a constant dyn_alloca alignment that is not a power of two");
        }
    } else if matches!(op, Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg) {
        if op == Op::AtomicRmw {
            operands.rmw();
        }
        let stored = if op == Op::AtomicStore { view.ty(operands.value()) } else { ty };
        if let Some(MemoryFact::Slot(id)) = fact(operands.value()) {
            let slot = view.slots.get(id.index()).ok_or("an atomic access to an unknown slot")?;
            let access = if op == Op::Cmpxchg { view.ty(operands.value()) } else { stored };
            let bytes = crate::arith::ceil_div_u32(access.bits(view.head.ptr_bits), 8);
            // The stream checks the complete slot table only at finish.
            if slot.align >= 32 || bytes > slot.size || (1u32 << slot.align) < bytes {
                return Err("an atomic access wider than its slot or its alignment");
            }
        }
    }
    Ok(())
}

/// Check literal encodings after the operand walk has established their bounds.
/// Wire admission needs the same width and padding rules as the type verifier,
/// but only the latter keeps switch values to check for duplicates.
pub(super) fn check_literal(
    view: &View<'_>,
    mut o: Operands<'_>,
    op: Op,
    ty: Ty,
    mut case: impl FnMut(u128),
) -> core::result::Result<(), &'static str> {
    use crate::{arith::{mask, sext, wide_value}, op::ConstKind};

    let need = |ok: bool, rule: &'static str| if ok { Ok(()) } else { Err(rule) };
    let ptr_bits = view.head.ptr_bits;
    if op == Op::Switch {
        let scrutinee = o.value();
        let s = view.ty(scrutinee);
        need(s.is_scalar() && s.is_int(), "a switch on a value that is not a scalar integer")?;
        o.target();
        let bits = s.bits(ptr_bits);
        for (words, _) in o.cases(scrutinee) {
            // Keep the high padding until it has been validated.
            let value = wide_value(words, 128);
            need(value <= mask(bits), "a case value with bits past its scrutinee's width")?;
            case(value);
        }
        return Ok(());
    }
    match op.constant_kind() {
        ConstKind::Int => {
            need(ty.is_scalar() && ty.is_int(), "an integer constant of a type that is not a scalar integer")?;
            let bits = ty.bits(ptr_bits);
            need(u128::from(o.imm()) <= mask(bits), "a constant with bits past its width")
        }
        ConstKind::WideInt => {
            need(ty == Ty::I64 || ty == Ty::I128, "a wide constant of a type that is not i64 or i128")?;
            let bits = ty.bits(ptr_bits);
            let signed = sext(wide_value(o.constant(), bits), bits);
            need(i32::try_from(signed).is_err(), "a wide constant that fits `iconst`'s word")
        }
        ConstKind::Float => {
            need(ty == Ty::F16 || ty == Ty::F32, "an `fconst` of a type that is not f16 or f32")?;
            need(ty == Ty::F32 || o.imm() <= u32::from(u16::MAX), "an f16 constant with bits past its width")
        }
        ConstKind::WideFloat => need(ty == Ty::F64 || ty == Ty::F128, "an `fconst_wide` of a type that is not f64 or f128"),
        ConstKind::Vector => {
            need(
                matches!(ty.form(), Form::Vector) && (ty.is_int() || ty.is_float()),
                "a vector constant of a type that is not a fixed numeric vector",
            )?;
            let used = ty.bits(ptr_bits) % 32;
            let last = o.constant().last().copied().ok_or("a vector constant without words")?;
            need(used == 0 || last >> used == 0, "a vector constant with bits past its width")
        }
        ConstKind::FuncAddr | ConstKind::DataAddr | ConstKind::TlsAddr => {
            let rec = view.reference(o.reference());
            let kind = RefKind::from_word(rec.kind);
            let ok = if op == Op::FuncAddr {
                kind == Some(RefKind::Func)
            } else if op == Op::DataAddr {
                matches!(kind, Some(RefKind::Static | RefKind::Data | RefKind::Vtable))
            } else {
                kind == Some(RefKind::Tls)
            };
            need(ok && ty == Ty::PTR, "an address of a reference of another kind")
        }
        ConstKind::SlotAddr => {
            let slot = view.slots.get(o.slot().index()).ok_or("an address of an unknown slot")?;
            if SlotKind::from_byte(slot.kind) == Some(SlotKind::WorkgroupShared) {
                need(ty == Ty::ptr_in(AddrSpace::Shared), "a `workgroup_shared` slot address must be `ptr(shared)`")
            } else {
                need(
                    ty == Ty::PTR || ty == Ty::ptr_in(AddrSpace::Local),
                    "a slot address that is not a generic or local pointer",
                )
            }
        }
        ConstKind::Null => need(ty.is_scalar() && ty.is_ptr(), "a null of a type that is not a pointer"),
        ConstKind::Uninit => need(!ty.is_none(), "an `uninit` of no type"),
        ConstKind::None => Ok(()),
    }
}

/// Checks the types of an instruction's operands and result.
fn types<A: Allocator>(
    view: &View<'_>,
    mut o: Operands<'_>,
    op: Op,
    flags: Flags,
    ty: Ty,
    own: &crate::func::Sig<'_>,
    alloc: &A,
) -> core::result::Result<(), &'static str> {
    let t = |v: Value| view.ty(v);
    let need = |ok: bool, rule: &'static str| if ok { Ok(()) } else { Err(rule) };
    let ptr_bits = view.head.ptr_bits;
    let ptr_int = Ty::int(ptr_bits).unwrap_or(Ty::I64);
    match op {
        Op::Param => need(!ty.is_none(), "a parameter of no type"),
        Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst
        | Op::Null | Op::Uninit | Op::FuncAddr | Op::DataAddr | Op::TlsAddr | Op::SlotAddr => {
            check_literal(view, o, op, ty, |_| {})
        }
        Op::Add | Op::Sub | Op::Mul | Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem | Op::And | Op::Or | Op::Xor
        | Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr | Op::Umulhi | Op::Smulhi | Op::UaddSat
        | Op::SaddSat | Op::UsubSat | Op::SsubSat | Op::Umin | Op::Umax | Op::Smin | Op::Smax => {
            let (a, b) = (o.value(), o.value());
            need(is_int_ty(ty) && t(a) == ty && t(b) == ty, "integer operands and a result not all of one integer type")
        }
        Op::Neg | Op::Not | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev => {
            need(is_int_ty(ty) && t(o.value()) == ty, "an integer operand not of its result's type")
        }
        Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow | Op::UmulOverflow
        | Op::SmulOverflow => {
            let (a, b) = (o.value(), o.value());
            let members = view.members(ty);
            need(
                is_int_ty(t(a)) && t(a) == t(b) && members == [t(a).0, t(a).with_elem(Scalar::I1).0],
                "an overflow operation whose result is not {T, i1} of its operands' type",
            )
        }
        Op::Icmp => {
            o.word();
            let (a, b) = (o.value(), o.value());
            need(
                t(a) == t(b) && (is_int_ty(t(a)) || t(a).is_ptr()) && ty == t(a).with_elem(Scalar::I1),
                "a comparison of operands of two types, or not integers or pointers, or not giving i1",
            )
        }
        Op::Fcmp => {
            o.word();
            let (a, b) = (o.value(), o.value());
            need(
                t(a) == t(b) && is_float_ty(t(a)) && ty == t(a).with_elem(Scalar::I1),
                "a float comparison of operands of two types, or not floats, or not giving i1",
            )
        }
        Op::Select => {
            let (c, a, b) = (o.value(), o.value(), o.value());
            need(t(a) == ty && t(b) == ty, "values of a select not of its type")?;
            need(t(c) == Ty::I1 || (ty.is_vector() && t(c) == ty.with_elem(Scalar::I1)), "a select's condition that is not i1 or its lanes' i1")
        }
        Op::Zext | Op::Sext | Op::Trunc => {
            let a = t(o.value());
            let (from, to) = (a.elem().bits(ptr_bits), ty.elem().bits(ptr_bits));
            let widens = if op == Op::Trunc { to < from } else { to > from };
            need(is_int_ty(a) && is_int_ty(ty) && same_lanes(a, ty) && widens, "an integer conversion that does not change its width the way its operation says")
        }
        Op::Fpext | Op::Fptrunc => {
            let a = t(o.value());
            let (from, to) = (a.elem().bits(ptr_bits), ty.elem().bits(ptr_bits));
            let widens = if op == Op::Fptrunc { to < from } else { to > from };
            need(is_float_ty(a) && is_float_ty(ty) && same_lanes(a, ty) && widens, "a float conversion that does not change its width the way its operation says")
        }
        Op::FptoUi | Op::FptoSi => {
            let a = t(o.value());
            need(is_float_ty(a) && is_int_ty(ty) && same_lanes(a, ty), "a float to integer conversion of other types")
        }
        Op::UitoFp | Op::SitoFp => {
            let a = t(o.value());
            need(is_int_ty(a) && is_float_ty(ty) && same_lanes(a, ty), "an integer to float conversion of other types")
        }
        Op::Bitcast => {
            let a = t(o.value());
            need(
                !a.is_ptr() && !ty.is_ptr() && !a.is_handle() && !ty.is_handle()
                    && a.is_valid() && !a.is_none() && a.compound_row().is_none()
                    && ty.compound_row().is_none() && !matches!(a.form(), Form::Scalable)
                    && !matches!(ty.form(), Form::Scalable)
                    && a.bits(ptr_bits) == ty.bits(ptr_bits),
                "a bitcast between types of different widths, or involving a pointer or opaque handle",
            )
        }
        Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::Frem | Op::FminNum | Op::FmaxNum | Op::Fminimum
        | Op::Fmaximum | Op::Fcopysign => {
            let (a, b) = (o.value(), o.value());
            need(is_float_ty(ty) && t(a) == ty && t(b) == ty, "float operands and a result not all of one float type")
        }
        Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil | Op::Ftrunc | Op::Nearest | Op::Fround => {
            need(is_float_ty(ty) && t(o.value()) == ty, "a float operand not of its result's type")
        }
        Op::Fma | Op::Fmuladd => {
            let (a, b, c) = (o.value(), o.value(), o.value());
            need(is_float_ty(ty) && t(a) == ty && t(b) == ty && t(c) == ty, "float operands and a result not all of one float type")
        }
        Op::Freeze => need(t(o.value()) == ty, "a freeze not of its operand's type"),
        Op::Assume => need(t(o.value()) == Ty::I1, "an assume of a value that is not i1"),
        Op::PtrAdd => {
            let (p, off) = (t(o.value()), t(o.value()));
            need(p.is_ptr() && ty == p && is_int_ty(off) && (p.is_scalar() == off.is_scalar()) && same_lanes(p, off), "a ptr_add that is not a pointer plus an integer")
        }
        Op::PtrAddr | Op::Expose => {
            let p = t(o.value());
            need(p.is_ptr() && ty == p.with_elem(ptr_int.elem()), "an address of a value that is not a pointer, or not of the pointer's width")
        }
        Op::FromExposed => {
            let a = t(o.value());
            need(ty.is_ptr() && a == ty.with_elem(ptr_int.elem()), "a pointer from an integer not of the pointer's width")
        }
        Op::PtrWithAddr => {
            let (p, a) = (t(o.value()), t(o.value()));
            need(p.is_scalar() && p.is_ptr() && a == ptr_int && ty == p, "a ptr_with_addr not of a pointer and an address")
        }
        Op::SlotLive | Op::SlotDead => Ok(()),
        Op::Load => {
            let p = t(o.value());
            need(p.is_scalar() && p.is_ptr() && ty.compound_row().is_none(), "a load from a value that is not a pointer, or of a compound")
        }
        Op::Store => {
            let (v, p) = (t(o.value()), t(o.value()));
            need(p.is_scalar() && p.is_ptr() && !v.is_none() && v.compound_row().is_none(), "a store to a value that is not a pointer, or of a compound")
        }
        Op::Memcpy | Op::Memmove => {
            let (d, s, n) = (t(o.value()), t(o.value()), t(o.value()));
            need(d.is_scalar() && d.is_ptr() && s.is_scalar() && s.is_ptr() && n.is_scalar() && n.is_int(), "a copy not of two pointers and an integer length")
        }
        Op::Memset => {
            let (d, byte, n) = (t(o.value()), t(o.value()), t(o.value()));
            need(d.is_scalar() && d.is_ptr() && byte == Ty::I8 && n.is_scalar() && n.is_int(), "a memset not of a pointer, an i8 and an integer length")
        }
        Op::Memcmp => {
            let (a, b, n) = (t(o.value()), t(o.value()), t(o.value()));
            need(a.is_scalar() && a.is_ptr() && b.is_scalar() && b.is_ptr() && n.is_scalar() && n.is_int() && ty == Ty::I32, "a memcmp not of two pointers and a length, giving i32")
        }
        Op::AtomicLoad => {
            let p = t(o.value());
            need(p.is_scalar() && p.is_ptr() && ty.is_scalar() && !ty.is_handle(), "an atomic load not of a scalar from a pointer")?;
            need(!matches!(flags.ordering(), Some(Ordering::Release | Ordering::AcqRel)), "an atomic load that releases")
        }
        Op::AtomicStore => {
            let (v, p) = (t(o.value()), t(o.value()));
            need(p.is_scalar() && p.is_ptr() && v.is_scalar() && !v.is_handle(), "an atomic store not of a scalar to a pointer")?;
            need(!matches!(flags.ordering(), Some(Ordering::Acquire | Ordering::AcqRel)), "an atomic store that acquires")
        }
        Op::AtomicRmw => {
            o.word();
            let (p, v) = (t(o.value()), t(o.value()));
            need(p.is_scalar() && p.is_ptr() && v.is_scalar() && (v.is_int() || v.is_ptr()) && ty == v, "an atomic read-modify-write not of an integer at a pointer")
        }
        Op::Cmpxchg => {
            let (p, e, n) = (t(o.value()), t(o.value()), t(o.value()));
            need(
                p.is_scalar() && p.is_ptr() && e == n && e.is_scalar() && (e.is_int() || e.is_ptr()) && view.members(ty) == [e.0, Ty::I1.0],
                "a cmpxchg not of an integer at a pointer, giving {T, i1}",
            )
        }
        Op::Fence => need(flags.ordering() != Some(Ordering::Relaxed), "a relaxed fence, which orders nothing"),
        Op::Splat => need(ty.is_vector() && t(o.value()) == ty.lane(), "a splat of a value that is not its vector's lane"),
        Op::Extract => {
            let v = t(o.value());
            let lane = o.imm();
            need(v.is_vector() && ty == v.lane() && lane < v.lanes(), "an extract of a lane its vector has not")
        }
        Op::Insert => {
            let (v, x) = (t(o.value()), t(o.value()));
            let lane = o.imm();
            need(v.is_vector() && ty == v && x == v.lane() && lane < v.lanes(), "an insert of a lane its vector has not")
        }
        Op::Shuffle => {
            let (a, b) = (t(o.value()), t(o.value()));
            let mask = o.mask();
            need(
                a == b && matches!(a.form(), Form::Vector) && matches!(ty.form(), Form::Vector) && ty.lane() == a.lane()
                    && mask.len() == crate::index(ty.lanes()) && mask.iter().all(|&it| it < 2 * a.lanes()),
                "a shuffle whose lanes are not its operands' or its result's",
            )
        }
        Op::Swizzle => {
            let (a, b) = (t(o.value()), t(o.value()));
            need(matches!(a.form(), Form::Vector) && is_int_ty(b) && same_lanes(a, b) && ty == a, "a swizzle not of a vector by integer lanes")
        }
        Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmin
        | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax => {
            let v = t(o.value());
            need(v.is_vector() && v.is_int() && ty == v.lane(), "a reduction not of an integer vector to its lane")
        }
        Op::ReduceFadd | Op::ReduceFmul => {
            let (s, v) = (t(o.value()), t(o.value()));
            need(v.is_vector() && v.is_float() && s == v.lane() && ty == s, "a float reduction not of a start and a vector of its type")
        }
        Op::ReduceFmin | Op::ReduceFmax => {
            let v = t(o.value());
            need(v.is_vector() && v.is_float() && ty == v.lane(), "a float reduction not of a float vector to its lane")
        }
        Op::Bitmask => {
            let v = t(o.value());
            need(
                matches!(v.form(), Form::Vector) && v.elem() == Scalar::I1 && ty.is_scalar()
                    && ty.is_int() && ty.bits(ptr_bits) >= v.lanes(),
                "a bitmask not of a fixed i1 vector to an integer wide enough",
            )
        }
        Op::MaskedLoad | Op::Gather => {
            let (p, m, pass) = (t(o.value()), t(o.value()), t(o.value()));
            let addresses = if op == Op::Gather { p.is_ptr() && same_lanes(p, ty) } else { p == Ty::PTR };
            need(ty.is_vector() && addresses && m == ty.with_elem(Scalar::I1) && pass == ty, "a masked load whose address, mask or pass-through is not its vector's")
        }
        Op::MaskedStore | Op::Scatter => {
            let (v, p, m) = (t(o.value()), t(o.value()), t(o.value()));
            let addresses = if op == Op::Scatter { p.is_ptr() && same_lanes(p, v) } else { p == Ty::PTR };
            need(v.is_vector() && addresses && m == v.with_elem(Scalar::I1), "a masked store whose address or mask is not its vector's")
        }
        Op::Call | Op::CallIndirect | Op::Invoke | Op::InvokeIndirect | Op::TailCall | Op::TailCallIndirect => {
            let callee_ok = if matches!(op, Op::Call | Op::Invoke | Op::TailCall) {
                RefKind::from_word(view.reference(o.reference()).kind) == Some(RefKind::Func)
            } else {
                t(o.value()) == Ty::PTR
            };
            need(callee_ok, "a callee that is not a function or a pointer")?;
            let sig = o.sig();
            if matches!(op, Op::Invoke | Op::InvokeIndirect) {
                o.block();
                o.block();
            }
            let args = o.values();
            arguments(view, sig, args)?;
            if matches!(op, Op::TailCall | Op::TailCallIndirect) {
                let callee = view.sig(sig);
                let carry = Conv::BlazeResult.to_byte();
                let lane = |p: &crate::func::ParamRec| (p.ty, p.kind, p.ext);
                need(
                    (callee.conv == carry) == (own.conv == carry)
                        && callee.rets.iter().map(lane).eq(own.rets.iter().map(lane)),
                    "a tail call whose callee returns other than the caller",
                )
            } else {
                need(returns(view, sig, ty), "a call's result that is not its signature's returns")
            }
        }
        Op::TargetIntrinsic => {
            let sig = SigId(view.intrinsics.get(o.intrinsic().index()).ok_or("an unknown intrinsic")?.sig);
            arguments(view, sig, o.values())?;
            need(returns(view, sig, ty), "an intrinsic's result that is not its signature's returns")
        }
        Op::Asm | Op::AsmBr => {
            let asm = o.asm();
            let labels_len = if op == Op::AsmBr {
                o.block();
                o.blocks().len()
            } else {
                0
            };
            let inputs = o.values();
            let operands = view.asm_operands_of(asm);
            need(
                operands.iter().all(|it| {
                    AsmOperandKind::from_byte(it.kind) != Some(AsmOperandKind::Label) || crate::index(it.aux) < labels_len
                }),
                "an asm label operand past its `asm_br` labels",
            )?;
            let kinds = || operands.iter().filter_map(|it| AsmOperandKind::from_byte(it.kind));
            need(inputs.len() == kinds().filter(|it| it.takes()).count(), "inputs that are not its asm block's")?;
            let outputs = kinds().filter(|it| it.gives()).count();
            let ok = match outputs {
                0 => ty.is_none(),
                1 => !ty.is_none() && ty.compound_row().is_none(),
                n => view.members(ty).len() == n,
            };
            need(ok, "outputs that are not its asm block's")
        }
        Op::Project => {
            let v = t(o.value());
            let k = crate::index(o.imm());
            need(view.members(v).get(k) == Some(&ty.0), "a projection of a member its compound has not")
        }
        Op::FrameAddress | Op::ReturnAddress | Op::StackPointer => need(ty == Ty::PTR, "a machine address that is not a pointer"),
        Op::Jump | Op::Unreachable | Op::Trap => Ok(()),
        Op::Br => need(t(o.value()) == Ty::I1, "a branch on a value that is not i1"),
        Op::Switch => {
            let arena = Erased::new(alloc);
            let scratch = arena.handle();
            let mut seen = guard_vec(Vec::new(), scratch);
            check_literal(view, o, op, ty, |value| with alloc = scratch { seen.push(value) })?;
            seen.sort_unstable();
            need(seen.windows(2).all(|it| it.first() != it.last()), "two cases of one value")
        }
        Op::Return => {
            let values = o.values();
            need(
                values.len() == own.rets.len() && values.iter().zip(own.rets).all(|(v, r)| t(v).0 == r.ty),
                "returns that are not its signature's",
            )
        }
        Op::Resume => need(t(o.value()) == Ty::PTR, "a resume of a value that is not the exception pointer"),
        Op::Suspend => {
            o.imm();
            o.block();
            o.block();
            let values = o.values();
            need(
                values.len() == own.rets.len() && values.iter().zip(own.rets).all(|(v, r)| t(v).0 == r.ty),
                "a suspend whose returns are not its signature's",
            )
        }
        Op::Cancelled => Ok(()),
        Op::AddrSpaceCast => {
            let src = t(o.value());
            need(
                src.is_ptr() && ty.is_ptr() && same_lanes(src, ty),
                "an `addrspace_cast` not between pointer types of the same shape",
            )
        }
        Op::GpuBarrier => {
            let imm = o.imm();
            need(
                imm & !gpu_barrier::VALID_MASK == 0 && (imm & gpu_barrier::SCOPE_MASK) <= gpu_barrier::SCOPE_DEVICE,
                "a `gpu_barrier` with unknown scope or memory bits",
            )?;
            need(flags.ordering() != Some(Ordering::Relaxed), "a relaxed `gpu_barrier`, which orders nothing")
        }
        Op::SubgroupOp => {
            let Some(kind) = SubgroupKind::from_word(o.imm()) else {
                return Err("a `subgroup_op` with an unknown kind");
            };
            let vals = o.values();
            match kind {
                SubgroupKind::Elect => need(vals.is_empty() && ty == Ty::I1, "`subgroup_op` elect takes 0 args and gives `i1`"),
                SubgroupKind::Ballot => need(
                    vals.len() == 1 && t(vals.get(0)) == Ty::I1 && (ty == Ty::I32 || ty == Ty::I64 || ty == Ty::vector(Scalar::I32, 4).unwrap_or(Ty::NONE)),
                    "`subgroup_op` ballot takes `(i1)` and gives `i32`, `i64`, or `<4 x i32>`",
                ),
                SubgroupKind::Shuffle | SubgroupKind::ShuffleXor => need(
                    vals.len() == 2 && t(vals.get(0)) == ty && t(vals.get(1)) == Ty::I32 && (is_int_ty(ty) || is_float_ty(ty)),
                    "`subgroup_op` shuffle takes `(T, i32)` and gives `T`",
                ),
                SubgroupKind::ReduceAdd
                | SubgroupKind::ReduceMin
                | SubgroupKind::ReduceMax
                | SubgroupKind::PrefixAdd
                | SubgroupKind::BroadcastFirst => need(
                    vals.len() == 1 && t(vals.get(0)) == ty && (is_int_ty(ty) || is_float_ty(ty)),
                    "`subgroup_op` reduction/broadcast takes `(T)` and gives `T`",
                ),
            }
        }
        Op::GpuBuiltin => {
            let Some(kind) = GpuBuiltinKind::from_word(o.imm()) else {
                return Err("a `gpu_builtin` with an unknown builtin kind");
            };
            let ok = match kind {
                GpuBuiltinKind::GlobalId | GpuBuiltinKind::LocalId | GpuBuiltinKind::WorkgroupId => {
                    ty == Ty::vector(Scalar::I32, 4).unwrap_or(Ty::NONE) || ty == Ty::I32
                }
                GpuBuiltinKind::SubgroupId
                | GpuBuiltinKind::SubgroupLane
                | GpuBuiltinKind::VertexId
                | GpuBuiltinKind::InstanceId => ty == Ty::I32,
                GpuBuiltinKind::FragCoord => ty == Ty::vector(Scalar::F32, 4).unwrap_or(Ty::NONE),
                GpuBuiltinKind::FrontFacing => ty == Ty::I1,
            };
            need(ok, "a `gpu_builtin` whose result type does not match its builtin kind")
        }
        Op::GpuDiscard => Ok(()),
        Op::GpuDeriv => {
            need(GpuDerivKind::from_word(o.imm()).is_some(), "a `gpu_deriv` with an unknown derivative mode")?;
            let v = t(o.value());
            need(is_float_ty(ty) && v == ty, "a `gpu_deriv` operand not of its float result's type")
        }
        Op::TexSample => {
            let Some(kind) = TexSampleKind::from_word(o.imm()) else {
                return Err("a `tex_sample` with an unknown sampling mode");
            };
            let tex = t(o.value());
            let samp = t(o.value());
            let args = o.values();
            need(tex == Ty::TEX2D, "a `tex_sample` whose texture operand is not `tex2d`")?;
            need(samp == Ty::SAMPLER, "a `tex_sample` whose sampler operand is not `sampler`")?;
            need(!args.is_empty(), "a tex2d operation without coordinates")?;
            let coord = t(args.get(0));
            need(coord.form() == Form::Vector && coord.lanes() == 2, "tex2d coordinates must be a fixed pair")?;
            let args_ok = match kind {
                TexSampleKind::Implicit => args.len() == 1 && is_float_ty(coord),
                TexSampleKind::Lod => args.len() == 2 && is_float_ty(coord) && t(args.get(1)) == coord.lane(),
                TexSampleKind::Grad => {
                    args.len() == 3
                        && is_float_ty(coord)
                        && t(args.get(1)) == coord
                        && t(args.get(2)) == coord
                }
                TexSampleKind::Load => {
                    is_int_ty(coord) && (args.len() == 1 || (args.len() == 2 && t(args.get(1)) == coord.lane()))
                }
            };
            need(args_ok, "a `tex_sample` with mismatched coordinate/LOD/gradient operands")?;
            need(is_float_ty(ty) || is_int_ty(ty), "a `tex_sample` result that is not a float or integer scalar/vector")
        }
        Op::RayQuery => {
            let Some(kind) = RayQueryKind::from_word(o.imm()) else {
                return Err("a `ray_query` with an unknown query kind");
            };
            let vals = o.values();
            need(!vals.is_empty() && t(vals.get(0)) == Ty::TLAS, "a `ray_query` whose first operand is not `tlas`")?;
            match kind {
                RayQueryKind::Occluded => need(ty == Ty::I1, "an occluded `ray_query` must return `i1`"),
                RayQueryKind::Trace => need(!ty.is_none(), "a trace `ray_query` must return a value"),
            }
        }
        Op::DynAlloca => {
            let size = t(o.value());
            let align = t(o.value());
            need(ty == Ty::PTR, "a `dyn_alloca` result that is not a pointer")?;
            need(
                size.is_scalar() && size.is_int() && size.bits(ptr_bits) == ptr_bits,
                "a `dyn_alloca` size that is not a pointer-width scalar integer",
            )?;
            need(
                align.is_scalar() && align.is_int() && align.bits(ptr_bits) == ptr_bits,
                "a `dyn_alloca` alignment that is not a pointer-width scalar integer",
            )
        }
        Op::StackSave => need(ty == Ty::PTR, "a `stack_save` result that is not a pointer"),
        Op::StackRestore => need(t(o.value()) == Ty::PTR, "a `stack_restore` operand that is not a pointer"),
    }
}

/// Whether `args` are what `sig` takes: its parameters, and past them for a variadic one.
fn arguments(view: &View<'_>, sig: SigId, args: Values<'_>) -> core::result::Result<(), &'static str> {
    let sig = view.sig(sig);
    let variadic = sig.bits & SigRec::VARIADIC != 0;
    let count_ok = match variadic {
        true => args.len() >= sig.params.len(),
        false => args.len() == sig.params.len(),
    };
    if !count_ok || !args.iter().zip(sig.params).all(|(arg, param)| view.ty(arg).0 == param.ty) {
        return Err("arguments that are not its signature's parameters");
    }
    Ok(())
}

/// Check the result's own validated row, without searching unrelated compounds.
fn returns(view: &View<'_>, sig: SigId, ty: Ty) -> bool {
    match view.sig(sig).rets {
        [] => ty.is_none(),
        [one] => ty.0 == one.ty,
        many => view.members(ty).iter().copied().eq(many.iter().map(|it| it.ty)),
    }
}

#[cfg(test)]
mod tests {
    use super::{
        AddrSpace, AsmOperandKind, At, BlockKind, Conv, Flags, GpuBuiltinKind, Op, Ordering,
        RefKind, Scalar, SubgroupKind, Ty, VerifyError, gpu_barrier, verify_in,
    };
    use crate::tests::{must_err, must_ok, must_some};
    use crate::{
        builder::{AsmOperand, Builder, Full, Param, RegKind, Variadic},
        flags::IntCond,
        func::{CompoundRec, Ext},
    };
    use blaze_own::testing::TestHeap;

    fn begin_void(conv: Conv) -> Builder<TestHeap, Full> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(conv, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        b
    }

    fn rejected_at(b: Builder<TestHeap, Full>, op: Op) -> VerifyError {
        let f = must_ok(b.finish_unverified());
        let err = must_err(verify_in(f.view(), TestHeap));
        assert!(matches!(err.at, At::Inst { op: name, .. } if name == op.name()), "{err}");
        err
    }

    #[test]
    fn blaze_result_requires_carry_and_matching_tail_return_abi() {
        let mut missing = begin_void(Conv::BlazeResult);
        missing.ret(&[]);
        let f = must_ok(missing.finish_unverified());
        assert!(matches!(must_err(verify_in(f.view(), TestHeap)).at, At::Row { table: "sigs", .. }));

        let tag: &[Param] = &[Param::of(Ty::I1)];
        let signed = [Param { ext: Ext::Sext, ..Param::of(Ty::I8) }, Param::of(Ty::I1)];
        let unsigned = [Param { ext: Ext::Zext, ..Param::of(Ty::I8) }, Param::of(Ty::I1)];
        for (caller, callee, from, to) in [
            (Conv::BlazeResult, Conv::C, tag, tag),
            (Conv::C, Conv::BlazeResult, tag, tag),
            (Conv::BlazeResult, Conv::BlazeResult, &signed, &unsigned),
        ] {
            let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
            let own = b.sig(caller, Variadic::No, &[], from);
            let target = b.sig(callee, Variadic::No, &[], to);
            b.set_signature(own);
            let helper = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            b.tail_call(Flags::NONE, helper, target, &[]);
            rejected_at(b, Op::TailCall);
        }
    }

    #[test]
    fn parallel_edges_taint_params_but_reconverge_for_helper_calls() {
        for flags in [Flags::NONE, Flags::PURE] {
            let mut b = begin_void(Conv::GpuKernel);
            let merge = b.create_block(BlockKind::Normal);
            let guarded = b.create_block(BlockKind::Normal);
            let exit = b.create_block(BlockKind::Normal);
            let helper = b.reference(RefKind::Func, 0);
            let sig = b.sig(Conv::GpuDevice, Variadic::No, &[], &[]);
            let lane = b.gpu_builtin(Ty::I32, GpuBuiltinKind::SubgroupLane);
            let zero = b.iconst(Ty::I32, 0);
            let one = b.iconst(Ty::I32, 1);
            let cond = b.icmp(IntCond::Eq, lane, zero);
            b.br(Flags::NONE, cond, (merge, &[one]), (merge, &[zero]));
            b.begin(merge);
            let chosen = b.param(Ty::I32);
            b.call(Flags::NONE, helper, sig, &[]);
            let guard = b.icmp(IntCond::Eq, chosen, one);
            b.br(Flags::NONE, guard, (guarded, &[]), (exit, &[]));
            b.begin(guarded);
            b.call(flags, helper, sig, &[]);
            b.jump((exit, &[]));
            b.begin(exit);
            b.ret(&[]);
            if flags.contains(Flags::PURE) {
                must_ok(b.finish_checked());
            } else {
                rejected_at(b, Op::Call);
            }
        }
    }

    #[test]
    fn exitless_arm_prevents_reconvergence_at_tail_call() {
        let mut b = begin_void(Conv::GpuKernel);
        let spin = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);
        let helper = b.reference(RefKind::Func, 0);
        let sig = b.sig(Conv::GpuDevice, Variadic::No, &[], &[]);
        let cond = b.subgroup_op(Ty::I1, SubgroupKind::Elect, &[]);
        b.br(Flags::NONE, cond, (spin, &[]), (exit, &[]));
        b.begin(spin);
        b.jump((spin, &[]));
        b.begin(exit);
        b.tail_call(Flags::NONE, helper, sig, &[]);
        rejected_at(b, Op::TailCall);
    }

    #[test]
    fn elect_and_prefix_add_diverge_even_with_uniform_inputs() {
        for kind in [SubgroupKind::Elect, SubgroupKind::PrefixAdd] {
            let mut b = begin_void(Conv::GpuKernel);
            let guarded = b.create_block(BlockKind::Normal);
            let exit = b.create_block(BlockKind::Normal);
            let cond = if kind == SubgroupKind::Elect {
                b.subgroup_op(Ty::I1, kind, &[])
            } else {
                let one = b.iconst(Ty::I32, 1);
                let prefix = b.subgroup_op(Ty::I32, kind, &[one]);
                b.icmp(IntCond::Eq, prefix, one)
            };
            b.br(Flags::NONE, cond, (guarded, &[]), (exit, &[]));
            b.begin(guarded);
            b.gpu_barrier(
                Flags::NONE.with_ordering(Ordering::AcqRel),
                gpu_barrier::SCOPE_SUBGROUP | gpu_barrier::MEM_SHARED,
            );
            b.jump((exit, &[]));
            b.begin(exit);
            b.ret(&[]);
            let err = rejected_at(b, Op::GpuBarrier);
            assert_eq!(err.rule, "a convergent GPU operation inside divergent control flow");
        }
    }

    #[test]
    fn missing_return_tuple_cannot_match_last_compound_row() {
        let mut b = begin_void(Conv::C);
        let callee = b.reference(RefKind::Func, 0);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I32), Param::of(Ty::I32)]);
        let call = b.call(Flags::NONE, callee, sig, &[]);
        b.ret(&[]);
        let mut f = must_ok(b.finish_checked());
        // Replace the interned tuple with a full table of unrelated, well-formed rows.
        f.compounds.clear();
        f.compound_tys.clear();
        for first in 0..=32767 {
            f.compounds.push(CompoundRec { first, len: 1 });
            f.compound_tys.push(Ty::I64.0);
        }
        f.tys[call.index()] = must_some(Ty::compound(32767)).0;
        let err = must_err(verify_in(f.view(), TestHeap));
        assert_eq!(err.rule, "a call's result that is not its signature's returns");
    }

    #[test]
    fn shuffle_preserves_pointer_address_space() {
        let mut b = begin_void(Conv::C);
        let ptrs = must_some(Ty::vector(Scalar::Ptr, 4));
        let shared = b.uninit(must_some(ptrs.with_addr_space(AddrSpace::Shared)));
        let global = must_some(ptrs.with_addr_space(AddrSpace::Global));
        b.shuffle(global, shared, shared, &[0, 1, 2, 3]);
        b.ret(&[]);
        rejected_at(b, Op::Shuffle);
    }

    #[test]
    fn bitcast_rejects_opaque_handles_in_both_directions() {
        for (src, dst) in [(Ty::I64, Ty::TEX2D), (Ty::TEX2D, Ty::I64)] {
            let mut b = begin_void(Conv::C);
            let input = b.uninit(src);
            b.convert(Op::Bitcast, Flags::NONE, dst, input);
            b.ret(&[]);
            rejected_at(b, Op::Bitcast);
        }
    }

    #[test]
    fn bitmask_rejects_scalable_vectors() {
        let mut b = begin_void(Conv::C);
        let mask = b.uninit(must_some(Ty::scalable(Scalar::I1, 4)));
        b.convert(Op::Bitmask, Flags::NONE, Ty::I32, mask);
        b.ret(&[]);
        rejected_at(b, Op::Bitmask);
    }

    #[test]
    fn asm_return_edge_cannot_share_its_target_with_a_parallel_label() {
        let mut b = begin_void(Conv::C);
        let target = b.create_block(BlockKind::Normal);
        let label = AsmOperand {
            kind: AsmOperandKind::Label,
            reg: "",
            reg_kind: RegKind::Reg,
            aux: 0,
        };
        let asm = b.asm_block(&[], &[label], 0, "");
        b.asm_br(asm, Ty::NONE, target, &[target], &[]);
        b.begin(target);
        b.ret(&[]);
        let f = must_ok(b.finish_unverified());
        let error = must_err(verify_in(f.view(), TestHeap));
        assert_eq!(error.at, At::Block(target.0));
        assert_eq!(error.rule, "a return edge to a block with another predecessor");
    }

    #[test]
    fn asm_label_must_index_an_asm_br_target() {
        for op in [Op::Asm, Op::AsmBr] {
            let mut b = begin_void(Conv::C);
            let operand = AsmOperand {
                kind: AsmOperandKind::Label,
                reg: "",
                reg_kind: RegKind::Reg,
                aux: if op == Op::AsmBr { 1 } else { 0 },
            };
            let asm = b.asm_block(&[], &[operand], 0, "");
            if op == Op::AsmBr {
                let fallthrough = b.create_block(BlockKind::Normal);
                let label = b.create_block(BlockKind::Normal);
                b.asm_br(asm, Ty::NONE, fallthrough, &[label], &[]);
                b.begin(fallthrough);
                b.ret(&[]);
                b.begin(label);
            } else {
                b.asm(asm, Ty::NONE, &[]);
            }
            b.ret(&[]);
            assert_eq!(rejected_at(b, op).rule, "an asm label operand past its `asm_br` labels");
        }
    }
}
