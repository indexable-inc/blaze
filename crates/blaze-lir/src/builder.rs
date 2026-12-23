//! [`Builder`]: what the MIR lowering calls to make a LIR function, its surface shaped like
//! rustc's `BuilderMethods` (an instruction per call, the ABI decided before).
//!
//! It writes into a [`Sink`]:
//!
//! - [`Full`] makes the function's columns: [`Builder::finish`] gives a [`Func`].
//! - [`RequestsOnly`] makes no instructions, only what the function refers to (functions,
//!   statics and thread-locals by place, its own data by content, target intrinsics by name),
//!   and the type of each value so the lowering can still ask it: the walk that lists an
//!   instance's references before any unit compiles it is the lowering run on this sink, so
//!   no hand-kept mirror of the lowering is needed.
//!
//! # Blocks
//!
//! A block is made ([`Builder::create_block`]) when something first needs to name it, and
//! filled in one stretch: [`Builder::begin`] it, add its parameters, then its instructions,
//! ending with a terminator, before beginning the next. Blocks are laid out in the order they
//! are begun, so values (instruction indices) are numbered in layout order as they are made.
//! The [`Block`]s the builder hands out are in the order they were made; [`Builder::finish`]
//! rewrites every edge to the layout order, the one renumbering, of blocks only. A block made
//! and never begun is dropped if no edge names it, and an error if one does.
//!
//! # Errors
//!
//! A misuse (an instruction with no block begun, a parameter after an instruction, a block
//! begun twice) does not panic: the builder keeps the first error, goes on, and
//! [`Builder::finish`] returns it, naming the operation and block. In debug builds `finish`
//! also runs the verifier.

use alloc::{alloc::Global, vec::Vec};
use core::alloc::Allocator;
use core::hash::BuildHasher;

use blaze_own::{Alloc, Erased, FixedVec, cap};
use blaze_format::SpanRef;
use blaze_hash::{FixedState, Map, MapOpts};

use crate::{
    arith::low_u32,
    flags::{AtomicRmw, Flags, FloatCond, IntCond},
    func::{
        try_column_slice, AsmId, AsmOperandKind, AsmOperandRec, AsmPieceRec, AsmRec, Block, BlockKind, CompoundRec,
        Conv, DataId, DataPositionRec, DataRec, DataRelocRec, Ext, FnAttrs, Func, Head,
        InlinedRec, IntrinsicId, IntrinsicRec, LirTables, LirTablesView, MemAttrsRec, NONE,
        ParamFactsRec, ParamKind, ParamRec, RangeRec, RefId, RefKind, RefRec, SigId, SigRec,
        SlotId, SlotKind, SlotRec, Value, VarRec, View,
    },
    op::{Layout, Op},
    ty::{Form, Scalar, Ty},
    verify::{self, VerifyError},
};

/// Whether a sink makes code or only lists requests.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Makes {
    Code,
    Requests,
}

/// Stateful destination for LIR blocks, stack slots, and instructions emitted by [`Builder`].
///
/// - [`FuncSink<A>`] (behind [`Full`]) materializes the 9 columnar op/block vectors and
///   assembles a full [`Func<A>`] for `MidOpt`/`Opt`/`aegraph`/LTO/`BLZLIR02`.
/// - [`RequestsSink<A>`] (behind [`RequestsOnly`]) drops instructions while keeping value types
///   and metadata tables.
/// - Custom sinks such as `DirectFastIselSink` in `blaze-emit` implement `LirSink` directly to
///   deforest LIR into native machine IR with **zero** LIR op-column allocations.
pub trait LirSink<A: Allocator + Clone> {
    /// Output produced by [`LirSink::finish`].
    type Out;

    /// Declares a new basic block of `kind`, returning its creation-order [`Block`].
    fn create_block(&mut self, kind: BlockKind) -> Block;

    /// Begins emitting instructions into `block`.
    fn begin_block(&mut self, block: Block);

    /// Registers a stack slot, returning its [`SlotId`].
    fn push_slot(&mut self, rec: SlotRec) -> SlotId;

    /// Receives one emitted LIR instruction in layout order.
    ///
    /// - `val` is the instruction's SSA value number (`Value(0)`, `Value(1)`, ...).
    /// - `data` is the inline operand/immediate word for `Layout::Data`, or `0` otherwise.
    /// - `extra` holds operand words for `Layout::Extra` (empty otherwise); block targets are
    ///   creation-order [`Block`] IDs.
    /// - `attrs` is `0` or `1 + row` in `tables.mem_attrs`.
    /// - `loc` is `0` or `1 + row` in `tables.spans`.
    #[expect(clippy::too_many_arguments, reason = "flat LIR op sink callback avoids per-op wrapper allocations")]
    fn push_op(
        &mut self,
        val: Value,
        op: Op,
        flags: Flags,
        ty: Ty,
        data: u32,
        extra: &[u32],
        attrs: u32,
        loc: u32,
    );

    /// Variant of [`LirSink::begin_block`] that also borrows the builder's live metadata tables.
    #[inline]
    fn begin_block_with_tables(&mut self, block: Block, _tables: &LirTablesView<'_>) {
        self.begin_block(block);
    }

    /// Variant of [`LirSink::push_op`] that also receives creation-order block-fixup offsets
    /// within `extra` and borrows the builder's live metadata tables (`sigs`, `slots`, `refs`,
    /// `datas`, `compounds`, ...). Defaults to forwarding to [`LirSink::push_op`].
    #[expect(clippy::too_many_arguments, reason = "flat LIR op sink callback with borrowed metadata tables")]
    #[inline]
    fn push_op_with_tables(
        &mut self,
        val: Value,
        op: Op,
        flags: Flags,
        ty: Ty,
        data: u32,
        extra: &[u32],
        _block_fixups: &[u32],
        attrs: u32,
        loc: u32,
        _tables: &LirTablesView<'_>,
    ) {
        self.push_op(val, op, flags, ty, data, extra, attrs, loc);
    }

    /// Returns the [`Ty`] of a previously emitted [`Value`] (backing [`Builder::ty`]).
    fn value_ty(&self, val: Value) -> Ty;

    /// Returns how many instructions have been emitted so far (the next [`Value`] index).
    fn value_count(&self) -> u32;

    /// Optional read-only [`View`] of emitted op/block columns combined with `tables`.
    /// Implemented by [`FuncSink<A>`]; deforested sinks return `None`.
    #[inline]
    fn view_with<'a>(&'a self, _tables: &'a LirTables<A>) -> Option<View<'a>> {
        None
    }

    /// Allocated LIR instruction/block columns owned by this sink.
    fn allocated_op_block_columns(&self) -> u32 {
        0
    }

    /// Consumes the sink once all blocks have been emitted.
    /// `places[creation_block]` holds the layout-order index of each begun block (or [`NONE`]).
    fn finish(self, tables: LirTables<A>, places: &[u32]) -> Result<Self::Out, BuildError>;
}

/// What a [`Builder`] writes: maps a sink marker ([`Full`], [`RequestsOnly`]) or a stateful
/// [`LirSink<A>`] to the concrete state owned inside [`Builder`].
pub trait Sink<A: Allocator + Clone> {
    /// Whether [`Builder`] enforces full block/terminator structure (`Makes::Code`) or only
    /// gathers reference requests (`Makes::Requests`).
    const MAKES: Makes = Makes::Code;
    type State: LirSink<A>;
}

/// A [`Sink`] whose state can be constructed from an allocator alone ([`Builder::new_in`]).
pub trait DefaultSink<A: Allocator + Clone>: Sink<A> {
    fn new_state(alloc: A) -> Self::State;
}

/// The sink marker that builds the full columnar [`Func<A>`] via [`FuncSink<A>`].
#[derive(Clone, Copy, Debug)]
pub struct Full;

/// The sink marker that builds no instructions, only the function's requests ([`Requests`]) via
/// [`RequestsSink<A>`].
#[derive(Clone, Copy, Debug)]
pub struct RequestsOnly;

/// Both block scratch columns share one owner even when the builder is abandoned
/// before finish. Its allocator moves with the columns, so no handle escapes.
struct BlockScratch<A: Allocator> {
    tags: cap::Vec<u8>,
    indices: cap::Vec<u32>,
    alloc: A,
}

impl<A: Allocator> BlockScratch<A> {
    fn new(alloc: A) -> Self {
        Self { tags: cap::Vec::new(), indices: cap::Vec::new(), alloc }
    }

    fn push_tag(&mut self, tag: u8) {
        let owner = Erased::new(&self.alloc);
        with alloc = owner.handle() { self.tags.push(tag) }
    }

    fn push_index(&mut self, index: u32) {
        let owner = Erased::new(&self.alloc);
        with alloc = owner.handle() { self.indices.push(index) }
    }
}

impl<A: Allocator> Drop for BlockScratch<A> {
    fn drop(&mut self) {
        let owner = Erased::new(&self.alloc);
        with alloc = owner.handle() {
            self.tags.clear_and_free();
            self.indices.clear_and_free();
        }
    }
}

/// Stateful [`LirSink`] storing the 9 instruction/block columns of [`Func<A>`] (used by
/// [`Full`], `MidOpt`/`Opt`/`aegraph`/LTO/`BLZLIR02`).
pub struct FuncSink<A: Allocator = Global> {
    pub ops: Vec<u8, A>,
    pub flags: Vec<u8, A>,
    pub tys: Vec<u16, A>,
    pub data: Vec<u32, A>,
    pub extra: Vec<u32, A>,
    pub attrs: Vec<u32, A>,
    pub locs: Vec<u32, A>,
    pub block_starts: Vec<u32, A>,
    pub block_kinds: Vec<u8, A>,
    /// Creation-order block kinds and offsets of block IDs in `extra` to fix up.
    blocks: BlockScratch<A>,
    next_slot: u32,
    error: Option<BuildError>,
}

impl<A: Allocator + Clone> FuncSink<A> {
    /// Creates an empty [`FuncSink`] backed by `alloc` (zero allocations until ops are pushed).
    pub fn new_in(alloc: A) -> Self {
        Self {
            ops: Vec::new_in(alloc.clone()),
            flags: Vec::new_in(alloc.clone()),
            tys: Vec::new_in(alloc.clone()),
            data: Vec::new_in(alloc.clone()),
            extra: Vec::new_in(alloc.clone()),
            attrs: Vec::new_in(alloc.clone()),
            locs: Vec::new_in(alloc.clone()),
            block_starts: Vec::new_in(alloc.clone()),
            block_kinds: Vec::new_in(alloc.clone()),
            blocks: BlockScratch::new(alloc),
            next_slot: 0,
            error: None,
        }
    }

    /// Number of instruction and block columns with an allocated backing buffer.
    fn allocated_columns(&self) -> u32 {
        [
            self.ops.capacity(), self.flags.capacity(), self.tys.capacity(),
            self.data.capacity(), self.extra.capacity(), self.attrs.capacity(),
            self.locs.capacity(), self.block_starts.capacity(), self.block_kinds.capacity(),
            self.blocks.tags.capacity(), self.blocks.indices.capacity(),
        ].into_iter().map(|capacity| u32::from(capacity != 0)).sum()
    }

    /// Borrows a complete [`View`] combining these op/block columns with `tables`.
    pub fn view_with<'a>(&'a self, tables: &'a LirTables<A>) -> View<'a> {
        tables.view().with_ops(
            &self.ops,
            &self.flags,
            &self.tys,
            &self.data,
            &self.extra,
            &self.attrs,
            &self.locs,
            &self.block_starts,
            &self.block_kinds,
        )
    }
}

impl<A: Allocator + Clone> Sink<A> for FuncSink<A> {
    type State = Self;
}

impl<A: Allocator + Clone> LirSink<A> for FuncSink<A> {
    type Out = Func<A>;

    fn allocated_op_block_columns(&self) -> u32 {
        self.allocated_columns()
    }

    fn create_block(&mut self, kind: BlockKind) -> Block {
        let Some((id, _)) = append_span(&mut self.error, self.blocks.tags.len(), 1, "blocks") else {
            return Block(NONE);
        };
        let block = Block(id);
        self.blocks.push_tag(kind.to_byte());
        block
    }

    fn begin_block(&mut self, block: Block) {
        let Ok(start) = u32::try_from(self.ops.len()) else {
            let _first_error = self.error.get_or_insert(BuildError::Full { table: "instructions" });
            return;
        };
        let Some(&kind) = self.blocks.tags.get(block.index()) else {
            let _first_error = self.error.get_or_insert(BuildError::NoSuchBlock { block });
            return;
        };
        self.block_starts.push(start);
        self.block_kinds.push(kind);
    }

    fn push_slot(&mut self, _rec: SlotRec) -> SlotId {
        let id = SlotId(self.next_slot);
        if let Some(next) = self.next_slot.checked_add(1) {
            self.next_slot = next;
        } else {
            let _first_error = self.error.get_or_insert(BuildError::Full { table: "slots" });
        }
        id
    }

    fn push_op(
        &mut self,
        val: Value,
        op: Op,
        flags: Flags,
        ty: Ty,
        data: u32,
        extra: &[u32],
        attrs: u32,
        loc: u32,
    ) {
        self.push_op_inner(val, op, flags, ty, data, extra, &[], attrs, loc);
    }

    fn push_op_with_tables(
        &mut self,
        val: Value,
        op: Op,
        flags: Flags,
        ty: Ty,
        data: u32,
        extra: &[u32],
        block_fixups: &[u32],
        attrs: u32,
        loc: u32,
        _tables: &LirTablesView<'_>,
    ) {
        self.push_op_inner(val, op, flags, ty, data, extra, block_fixups, attrs, loc);
    }

    fn value_ty(&self, val: Value) -> Ty {
        self.tys.get(val.index()).map_or(Ty::NONE, |&it| Ty(it))
    }

    fn value_count(&self) -> u32 {
        u32::try_from(self.tys.len()).unwrap_or(NONE)
    }

    fn view_with<'a>(&'a self, tables: &'a LirTables<A>) -> Option<View<'a>> {
        Some(FuncSink::view_with(self, tables))
    }

    fn finish(mut self, tables: LirTables<A>, places: &[u32]) -> Result<Func<A>, BuildError> {
        if let Some(error) = self.error {
            return Err(error);
        }
        for &at in self.blocks.indices.iter() {
            let word = self.extra.get_mut(crate::index(at)).ok_or(BuildError::Full { table: "fixups" })?;
            let block = Block(*word);
            let &place = places.get(block.index()).ok_or(BuildError::NoSuchBlock { block })?;
            if place == NONE {
                return Err(BuildError::Unbegun { block });
            }
            *word = place;
        }
        row(self.ops.len(), "instructions")?;
        Ok(Func::from_parts(
            tables,
            self.ops,
            self.flags,
            self.tys,
            self.data,
            self.extra,
            self.attrs,
            self.locs,
            self.block_starts,
            self.block_kinds,
        ))
    }
}

impl<A: Allocator + Clone> FuncSink<A> {
    #[expect(clippy::too_many_arguments, reason = "internal op push helper matching LirSink::push_op_with_tables")]
    fn push_op_inner(
        &mut self,
        _val: Value,
        op: Op,
        flags: Flags,
        ty: Ty,
        data: u32,
        extra: &[u32],
        block_fixups: &[u32],
        attrs: u32,
        loc: u32,
    ) {
        let data_word = match op.info().layout {
            Layout::None => 0,
            Layout::Data(_) => data,
            Layout::Extra(_) => {
                let Some((start, len)) = append_span(&mut self.error, self.extra.len(), extra.len(), "extra") else {
                    return;
                };
                for &rel in block_fixups {
                    if rel >= len {
                        let _first_error = self.error.get_or_insert(BuildError::Operand { op, rule: "a fixup outside extra" });
                        return;
                    }
                    self.blocks.push_index(start + rel);
                }
                self.extra.extend_from_slice(extra);
                start
            }
        };
        self.ops.push(op.to_byte());
        self.flags.push(flags.0);
        self.tys.push(ty.0);
        self.data.push(data_word);
        self.attrs.push(attrs);
        self.locs.push(loc);
    }
}

/// Stateful [`LirSink`] for [`RequestsOnly`]: drops all instructions, recording only value types
/// and metadata tables.
pub struct RequestsSink<A: Allocator = Global> {
    tys: Vec<u16, A>,
    next_block: u32,
    next_slot: u32,
    error: Option<BuildError>,
}

impl<A: Allocator + Clone> RequestsSink<A> {
    pub fn new_in(alloc: A) -> Self {
        Self { tys: Vec::new_in(alloc), next_block: 0, next_slot: 0, error: None }
    }
}

impl<A: Allocator + Clone> Sink<A> for RequestsSink<A> {
    const MAKES: Makes = Makes::Requests;
    type State = Self;
}

impl<A: Allocator + Clone> LirSink<A> for RequestsSink<A> {
    type Out = Requests<A>;

    fn create_block(&mut self, _kind: BlockKind) -> Block {
        let b = Block(self.next_block);
        if let Some(next) = self.next_block.checked_add(1) {
            self.next_block = next;
        } else {
            let _first_error = self.error.get_or_insert(BuildError::Full { table: "blocks" });
        }
        b
    }

    fn begin_block(&mut self, _block: Block) {}

    fn push_slot(&mut self, _rec: SlotRec) -> SlotId {
        let id = SlotId(self.next_slot);
        if let Some(next) = self.next_slot.checked_add(1) {
            self.next_slot = next;
        } else {
            let _first_error = self.error.get_or_insert(BuildError::Full { table: "slots" });
        }
        id
    }

    fn push_op(
        &mut self,
        _val: Value,
        _op: Op,
        _flags: Flags,
        ty: Ty,
        _data: u32,
        _extra: &[u32],
        _attrs: u32,
        _loc: u32,
    ) {
        self.tys.push(ty.0);
    }

    fn value_ty(&self, val: Value) -> Ty {
        self.tys.get(val.index()).map_or(Ty::NONE, |&it| Ty(it))
    }

    fn value_count(&self) -> u32 {
        u32::try_from(self.tys.len()).unwrap_or(NONE)
    }

    fn finish(self, tables: LirTables<A>, _places: &[u32]) -> Result<Requests<A>, BuildError> {
        if let Some(error) = self.error {
            return Err(error);
        }
        row(self.tys.len(), "instructions")?;
        let alloc = tables.allocator().clone();
        Ok(Requests(Func::from_parts(
            tables,
            Vec::new_in(alloc.clone()),
            Vec::new_in(alloc.clone()),
            self.tys,
            Vec::new_in(alloc.clone()),
            Vec::new_in(alloc.clone()),
            Vec::new_in(alloc.clone()),
            Vec::new_in(alloc.clone()),
            Vec::new_in(alloc.clone()),
            Vec::new_in(alloc),
        )))
    }
}

impl<A: Allocator + Clone> Sink<A> for Full {
    const MAKES: Makes = Makes::Code;
    type State = FuncSink<A>;
}

impl<A: Allocator + Clone> DefaultSink<A> for Full {
    fn new_state(alloc: A) -> FuncSink<A> {
        FuncSink::new_in(alloc)
    }
}

impl<A: Allocator + Clone> Sink<A> for RequestsOnly {
    const MAKES: Makes = Makes::Requests;
    type State = RequestsSink<A>;
}

impl<A: Allocator + Clone> DefaultSink<A> for RequestsOnly {
    fn new_state(alloc: A) -> RequestsSink<A> {
        RequestsSink::new_in(alloc)
    }
}

/// What a requests-only build gives: a function with its tables and no instructions. Its
/// `refs`, `datas` and `intrinsics` (with `text` for their names) are the requests, in the
/// order the lowering first made each, which is the order a full build of the same lowering
/// makes them in.
pub struct Requests<A: Allocator>(pub Func<A>);

/// Why a [`Builder`] made no function.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BuildError {
    /// An instruction with no block begun.
    NoBlock { op: Op },
    /// An instruction after its block's terminator.
    AfterEnd { op: Op, block: Block },
    /// A parameter after an instruction of its block.
    LateParam { block: Block },
    /// A block begun, or the function finished, while this one has no terminator.
    Unterminated { block: Block },
    /// A block begun a second time.
    Begun { block: Block },
    /// A block an edge names that was never begun.
    Unbegun { block: Block },
    /// A block that was never made.
    NoSuchBlock { block: Block },
    /// No signature was set ([`Builder::set_signature`]).
    NoSignature,
    /// An operand the builder cannot make the operation of: `rule` says which.
    Operand { op: Op, rule: &'static str },
    /// A table past what its index can name: `table` names it.
    Full { table: &'static str },
    /// Construction failed while growing a particular LIR column or scratch table.
    Allocation { inst: usize, table: &'static str, cause: blaze_own::AllocFailure },
    /// The target's pointers are `ptr_bits` wide and LIR has no integer type of that width
    /// (so `ptr_addr` and `usize` have no type): a target description bug.
    PtrWidth { ptr_bits: u32 },
    /// The function made breaks a rule of the verifier: a lowering bug.
    Verify(VerifyError),
}

impl core::fmt::Display for BuildError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            BuildError::NoBlock { op } => write!(f, "a `{}` made with no block begun", op.name()),
            BuildError::AfterEnd { op, block } => {
                write!(f, "a `{}` made in {block} after its terminator", op.name())
            }
            BuildError::LateParam { block } => {
                write!(f, "a parameter of {block} made after one of its instructions")
            }
            BuildError::Unterminated { block } => write!(f, "{block} has no terminator"),
            BuildError::Begun { block } => write!(f, "{block} begun a second time"),
            BuildError::Unbegun { block } => {
                write!(f, "{block} (in the order blocks were made) is named by an edge and never begun")
            }
            BuildError::NoSuchBlock { block } => write!(f, "{block} was never made"),
            BuildError::NoSignature => f.write_str("a function with no signature set"),
            BuildError::Operand { op, rule } => write!(f, "a `{}` of {rule}", op.name()),
            BuildError::Full { table } => write!(f, "more {table} than LIR can index"),
            BuildError::Allocation { inst, table, cause } => write!(f, "instruction {inst}, {table}: {cause}"),
            BuildError::PtrWidth { ptr_bits } => {
                write!(f, "a target with {ptr_bits}-bit pointers, which no LIR integer type is as wide as")
            }
            BuildError::Verify(error) => write!(f, "the function made is not valid LIR: {error}"),
        }
    }
}

impl core::error::Error for BuildError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        if let Self::Allocation { cause, .. } = self {
            Some(cause)
        } else if let Self::Verify(error) = self {
            Some(error)
        } else {
            None
        }
    }
}

/// Whether a signature is C's `...`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Variadic {
    No,
    Yes,
}

/// A valid range, `start..=end` wrapping as rustc's `WrappingRange`.
pub type Range = (u128, u128);

/// What a parameter or return is told: [`ParamFactsRec`] with its range by value.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Facts {
    pub deref: u64,
    pub size: u32,
    pub range: Option<Range>,
    pub align: u8,
    /// [`ParamFactsRec`]'s bits.
    pub bits: u8,
}

/// A parameter or return of a signature.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Param {
    pub ty: Ty,
    pub ext: Ext,
    pub kind: ParamKind,
    pub facts: Facts,
}

impl Param {
    /// A plain parameter of `ty`, told nothing.
    pub const fn of(ty: Ty) -> Param {
        Param {
            ty,
            ext: Ext::None,
            kind: ParamKind::Value,
            facts: Facts { deref: 0, size: 0, range: None, align: 0, bits: 0 },
        }
    }
}

/// What a memory operation is told: [`MemAttrsRec`] with its range by value. The default
/// claims nothing (alignment 1).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct MemAttrs {
    pub align: u8,
    pub src_align: u8,
    pub pointee_align: u8,
    /// [`MemAttrsRec`]'s bits.
    pub bits: u8,
    pub range: Option<Range>,
}

impl MemAttrs {
    /// An access aligned to `1 << align`, told nothing else.
    pub const fn aligned(align: u8) -> MemAttrs {
        MemAttrs { align, src_align: 0, pointee_align: 0, bits: 0, range: None }
    }
}

/// An address in data.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct DataReloc {
    pub offset: u32,
    pub target: RefId,
    pub addend: i64,
}

/// A source position in data ([`DataPositionRec`]): at byte `offset`, the `field` of byte
/// `site` of item `item`'s text, filled when the program is placed.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct DataPosition {
    pub offset: u32,
    /// The item's key.
    pub item: u128,
    /// The byte offset from the item's first byte.
    pub site: u32,
    pub field: crate::func::PositionField,
}

fn position_rec(it: &DataPosition) -> DataPositionRec {
    DataPositionRec { item: it.item.to_le_bytes(), offset: it.offset, site: it.site, field: it.field.to_word() }
}

/// A piece of an `asm!` template.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AsmPiece<'a> {
    Text(&'a str),
    /// Operand `index` of the block, with its modifier (`{0:e}`).
    Operand { index: u32, modifier: Option<char> },
}

/// Whether an `asm!` operand names a register or a class of them.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum RegKind {
    Reg,
    Class,
}

/// An `asm!` operand.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AsmOperand<'a> {
    pub kind: AsmOperandKind,
    /// The register or class; empty for `sym` and `label`.
    pub reg: &'a str,
    pub reg_kind: RegKind,
    /// A `sym`'s row of `refs`, a `label`'s place among the `asm_br`'s labels, else 0.
    pub aux: u32,
}

/// A block and the arguments its parameters take.
pub type To<'a> = (Block, &'a [Value]);

/// Makes one LIR function into the sink `S`, its metadata tables in `A` (the compile's
/// frame) and its op stream driven directly into `S::State` (zero op-column allocations for
/// deforested sinks such as `DirectFastIselSink`).
pub struct Builder<A: Allocator + Clone, S: Sink<A> = Full> {
    tables: LirTables<A>,
    sink: S::State,
    /// Per creation-order block, whether named by an edge and its layout position (or NONE).
    blocks: BlockScratch<A>,
    /// The block being filled, as made; [`NONE`] for none.
    current: u32,
    /// How many blocks have been begun.
    begun: u32,
    /// Whether the current block has only parameters so far.
    params_open: bool,
    /// Whether the current block has its terminator.
    ended: bool,
    /// The `locs` word of the instructions being made.
    loc: u32,
    signature: Option<SigId>,
    error: Option<BuildError>,
    /// The integer of the pointer's width, decided once in [`Builder::new_in`]. `Ty::NONE` only
    /// when `new_in` recorded [`BuildError::PtrWidth`], so no finished function carries it.
    usize_ty: Ty,
    compound_rows: Map<u64, u32, FixedState, A>,
    sig_rows: Map<u64, u32, FixedState, A>,
    fact_rows: Map<ParamFactsRec, u32, FixedState, A>,
    attr_rows: Map<MemAttrsRec, u32, FixedState, A>,
    range_rows: Map<RangeRec, u32, FixedState, A>,
    ref_rows: Map<RefRec, u32, FixedState, A>,
    data_rows: Map<u64, u32, FixedState, A>,
    intrinsic_rows: Map<u64, u32, FixedState, A>,
    span_rows: Map<SpanRef, u32, FixedState, A>,
    /// The most alignment (log2) a plain access made from now on may claim: `None` until
    /// [`Builder::cap_access_align`] lowers it (a `repr(packed)` aggregate's parts sit below
    /// their own alignment). Atomics are never capped: an atomic access is at its size.
    access_cap: Option<u8>,
}

/// The row of `hash` in a table of `rows` rows: `Ok` with the one `same` holds of, or `Err`
/// with the row a new one takes. A hash shared by two rows finds the second by a scan.
fn intern<A: Allocator + Clone>(
    map: &mut Map<u64, u32, FixedState, A>,
    hash: u64,
    rows: u32,
    same: impl Fn(u32) -> bool,
) -> Result<u32, u32> {
    match map.get(&hash) {
        Some(&row) if same(row) => Ok(row),
        Some(_) => (0..rows).find(|&row| same(row)).ok_or(rows),
        None => {
            let _previous = map.insert(hash, rows);
            Err(rows)
        }
    }
}

fn row(len: usize, table: &'static str) -> Result<u32, BuildError> {
    let Ok(index) = u32::try_from(len) else { return Err(BuildError::Full { table }) };
    Ok(index)
}

/// Validate the encoded span and the next free row before extending a column.
fn append_span(
    error: &mut Option<BuildError>,
    first: usize,
    len: usize,
    table: &'static str,
) -> Option<(u32, u32)> {
    if let (Ok(first), Ok(len)) = (u32::try_from(first), u32::try_from(len)) {
        if first.checked_add(len).is_some() {
            return Some((first, len));
        }
    }
    let _first_error = error.get_or_insert(BuildError::Full { table });
    None
}

/// The `words` little-endian words of `value`.
#[inline]
fn words_of(value: u128, words: u32) -> impl Iterator<Item = u32> {
    (0..words.min(4)).map(move |i| low_u32(value >> (32 * i)))
}

impl<A: Allocator + Clone, S: DefaultSink<A>> Builder<A, S> {
    /// A builder for a function of a target whose pointers are `ptr_bits` wide.
    pub fn new_in(ptr_bits: u32, alloc: A) -> Builder<A, S> {
        let sink = S::new_state(alloc.clone());
        Builder::from_state(ptr_bits, alloc, sink)
    }
}

impl<A: Allocator + Clone, S: Sink<A, State = S>> Builder<A, S> {
    /// A builder backed by an explicit stateful [`LirSink`] (`S` inferred directly from `sink`).
    pub fn with_sink(ptr_bits: u32, alloc: A, sink: S) -> Builder<A, S> {
        Builder::from_state(ptr_bits, alloc, sink)
    }
}

impl<A: Allocator + Clone, S: Sink<A>> Builder<A, S> {
    fn from_state(ptr_bits: u32, alloc: A, sink: S::State) -> Builder<A, S> {
        let head = Head { ptr_bits, sig: 0, attrs: 0 };
        // A pointer width with no integer type is refused here, once: the first error is sticky
        // and `finish` returns it, so the `Ty::NONE` stand-in never reaches a function.
        let (usize_ty, error) = match Ty::int(ptr_bits) {
            Some(ty) => (ty, None),
            None => (Ty::NONE, Some(BuildError::PtrWidth { ptr_bits })),
        };
        Builder {
            tables: LirTables::new_in(head, alloc.clone()),
            sink,
            blocks: BlockScratch::new(alloc.clone()),
            current: NONE,
            begun: 0,
            params_open: false,
            ended: false,
            loc: 0,
            signature: None,
            error,
            usize_ty,
            compound_rows: Map::new(MapOpts { hasher: FixedState, alloc: alloc.clone(), capacity: None }),
            sig_rows: Map::new(MapOpts { hasher: FixedState, alloc: alloc.clone(), capacity: None }),
            fact_rows: Map::new(MapOpts { hasher: FixedState, alloc: alloc.clone(), capacity: None }),
            attr_rows: Map::new(MapOpts { hasher: FixedState, alloc: alloc.clone(), capacity: None }),
            range_rows: Map::new(MapOpts { hasher: FixedState, alloc: alloc.clone(), capacity: None }),
            ref_rows: Map::new(MapOpts { hasher: FixedState, alloc: alloc.clone(), capacity: None }),
            data_rows: Map::new(MapOpts { hasher: FixedState, alloc: alloc.clone(), capacity: None }),
            intrinsic_rows: Map::new(MapOpts { hasher: FixedState, alloc: alloc.clone(), capacity: None }),
            span_rows: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
            access_cap: None,
        }
    }

    /// Borrows the shared metadata tables built so far.
    pub fn tables(&self) -> &LirTables<A> {
        &self.tables
    }

    /// Borrows the underlying stateful sink.
    pub fn sink(&self) -> &S::State {
        &self.sink
    }

    /// Mutably borrows the underlying stateful sink.
    pub fn sink_mut(&mut self) -> &mut S::State {
        &mut self.sink
    }

    /// A borrowed [`View`] of the function as made so far (full op/block columns for
    /// [`FuncSink<A>`]; metadata tables with empty op slices for deforested/requests sinks).
    pub fn func(&self) -> View<'_> {
        self.sink.view_with(&self.tables).unwrap_or_else(|| {
            self.tables.view().with_ops(&[], &[], &[], &[], &[], &[], &[], &[], &[])
        })
    }

    /// From now on every plain load, store, bulk copy, `memcmp` and masked access claims at
    /// most `1 << log2` alignment (the least of every cap asked): the Reference, "Type layout",
    /// `[layout.repr.alignment.packed-fields]`: under `packed` a field is positioned at "the
    /// smaller of the specified alignment and the alignment of the field's type", so an access
    /// through it may claim no more. Lowering a claimed alignment never makes code wrong;
    /// atomics keep theirs.
    pub fn cap_access_align(&mut self, log2: u8) {
        self.access_cap = Some(self.access_cap.map_or(log2, |cap| cap.min(log2)));
    }

    /// `attrs` with its alignments lowered to the access cap, if one was asked.
    fn capped(&self, attrs: MemAttrs) -> MemAttrs {
        match self.access_cap {
            None => attrs,
            Some(cap) => MemAttrs { align: attrs.align.min(cap), src_align: attrs.src_align.min(cap), ..attrs },
        }
    }

    fn fail(&mut self, error: BuildError) {
        if self.error.is_none() {
            self.error = Some(error);
        }
    }

    /// The first error the builder met, if it met one.
    pub fn error(&self) -> Option<&BuildError> {
        self.error.as_ref()
    }

    pub fn ptr_bits(&self) -> u32 {
        self.tables.head.ptr_bits
    }

    /// The integer of the pointer's width: `ptr_addr`'s result.
    pub fn usize_ty(&self) -> Ty {
        self.usize_ty
    }

    /// The type of `value`.
    pub fn ty(&self, value: Value) -> Ty {
        self.sink.value_ty(value)
    }

    /// The members of compound type `ty`.
    pub fn members(&self, ty: Ty) -> &[u16] {
        self.tables.view().members(ty)
    }

    // Tables.

    /// The compound type of `members` (each a scalar or a vector).
    pub fn compound(&mut self, members: &[Ty]) -> Ty {
        let hash = FixedState.hash_one(members);
        let tables = &self.tables;
        // A row whose hash was interned but never pushed (refused as `Full` below) is not `same`.
        let same = |row: u32| {
            let Some(rec) = tables.compounds.get(crate::index(row)) else { return false };
            let Some(have) = try_column_slice(&tables.compound_tys, rec.first, rec.len) else {
                return false;
            };
            have.len() == members.len() && have.iter().zip(members).all(|(&a, b)| a == b.0)
        };
        let Some((rows, _)) = append_span(
            &mut self.error, self.tables.compounds.len(), 1, "compounds",
        ) else {
            return Ty::NONE;
        };
        let (row, new) = match intern(&mut self.compound_rows, hash, rows, same) {
            Ok(row) => (row, false),
            Err(row) => (row, true),
        };
        // One route for a found and a new row: a row past what `Ty` can name is `Full`, and
        // the sticky error makes `finish` fail, so the `Ty::NONE` returned never reaches a function.
        let Some(ty) = Ty::compound(row) else {
            self.fail(BuildError::Full { table: "compound types" });
            return Ty::NONE;
        };
        if new {
            let Some((first, len)) = append_span(
                &mut self.error, self.tables.compound_tys.len(), members.len(), "compound_tys",
            ) else {
                return Ty::NONE;
            };
            self.tables.compound_tys.extend(members.iter().map(|it| it.0));
            self.tables.compounds.push(CompoundRec { first, len });
        }
        ty
    }

    /// The range field (1 + its row) of `range`, 0 for none.
    pub fn range(&mut self, range: Option<Range>) -> u32 {
        let Some((start, end)) = range else { return 0 };
        let rec = RangeRec { start, end };
        if let Some(&row) = self.range_rows.get(&rec) {
            return row + 1;
        }
        let Some((row, _)) = append_span(
            &mut self.error, self.tables.ranges.len(), 1, "ranges",
        ) else {
            return 0;
        };
        self.tables.ranges.push(rec);
        let _previous = self.range_rows.insert(rec, row);
        row + 1
    }

    fn facts(&mut self, facts: Facts) -> u32 {
        let range = self.range(facts.range);
        let rec = ParamFactsRec {
            deref: facts.deref,
            size: facts.size,
            range,
            align: facts.align,
            bits: facts.bits,
            pad: [0; 6],
        };
        if rec == ParamFactsRec::default() {
            return 0;
        }
        if let Some(&row) = self.fact_rows.get(&rec) {
            return row + 1;
        }
        let Some((row, _)) = append_span(
            &mut self.error, self.tables.param_facts.len(), 1, "param_facts",
        ) else {
            return 0;
        };
        self.tables.param_facts.push(rec);
        let _previous = self.fact_rows.insert(rec, row);
        row + 1
    }

    /// The `attrs` word (1 + its row) of `attrs`, 0 for attributes that claim nothing.
    pub fn mem(&mut self, attrs: MemAttrs) -> u32 {
        let range = self.range(attrs.range);
        let rec = MemAttrsRec {
            range,
            align: attrs.align,
            src_align: attrs.src_align,
            pointee_align: attrs.pointee_align,
            bits: attrs.bits,
        };
        if rec == MemAttrsRec::default() {
            return 0;
        }
        if let Some(&row) = self.attr_rows.get(&rec) {
            return row + 1;
        }
        let Some((row, _)) = append_span(
            &mut self.error, self.tables.mem_attrs.len(), 1, "mem_attrs",
        ) else {
            return 0;
        };
        self.tables.mem_attrs.push(rec);
        let _previous = self.attr_rows.insert(rec, row);
        row + 1
    }

    /// A signature, made once however often it is asked for.
    pub fn sig(&mut self, conv: Conv, variadic: Variadic, params: &[Param], rets: &[Param]) -> SigId {
        let bits = match variadic {
            Variadic::No => 0,
            Variadic::Yes => SigRec::VARIADIC,
        };
        let (Ok(n_params), Ok(n_rets)) = (u16::try_from(params.len()), u16::try_from(rets.len()))
        else {
            self.fail(BuildError::Full { table: "parameters of a signature" });
            return SigId(0);
        };
        let owner = Erased::new(self.tables.sig_params.allocator().clone());
        let alloc = owner.handle();
        let mut recs = crate::scratch_vec(usize::from(n_params) + usize::from(n_rets), alloc);
        for param in params.iter().chain(rets) {
            let facts = self.facts(param.facts);
            recs.push(ParamRec { facts, ty: param.ty.0, ext: param.ext.to_byte(), kind: param.kind.to_byte() });
        }
        let hash = FixedState.hash_one((conv.to_byte(), bits, params.len(), rets.len(), recs.as_slice()));
        let tables = &self.tables;
        let same = |row: u32| {
            let Some(have) = tables.sigs.get(crate::index(row)) else { return false };
            let len = u32::from(n_params) + u32::from(n_rets);
            have.conv == conv.to_byte()
                && have.bits == bits
                && have.params == n_params
                && have.rets == n_rets
                && try_column_slice(&tables.sig_params, have.first, len) == Some(recs.as_slice())
        };
        let Some((rows, _)) = append_span(
            &mut self.error, self.tables.sigs.len(), 1, "sigs",
        ) else {
            return SigId(0);
        };
        match intern(&mut self.sig_rows, hash, rows, same) {
            Ok(row) => SigId(row),
            Err(row) => {
                let Some((first, _)) = append_span(
                    &mut self.error, self.tables.sig_params.len(), recs.len(), "sig_params",
                ) else {
                    return SigId(0);
                };
                self.tables.sig_params.extend_from_slice(&recs);
                self.tables.sigs.push(SigRec {
                    first,
                    params: n_params,
                    rets: n_rets,
                    conv: conv.to_byte(),
                    bits,
                    pad: [0; 2],
                });
                SigId(row)
            }
        }
    }

    /// Sets the function's own signature. Its entry block's parameters are its parameters.
    pub fn set_signature(&mut self, sig: SigId) {
        self.signature = Some(sig);
        self.tables.head.sig = sig.0;
    }

    pub fn set_attrs(&mut self, attrs: FnAttrs) {
        self.tables.head.attrs = attrs.0;
    }

    /// Sets the function's target features, LLVM's `"target-features"` (`+avx2,+fma`).
    pub fn set_features(&mut self, features: &str) {
        self.tables.features.clear();
        self.tables.features.extend_from_slice(features.as_bytes());
    }

    /// A function, static or thread-local by its place in the instance's references.
    pub fn reference(&mut self, kind: RefKind, place: u32) -> RefId {
        let rec = RefRec { place, kind: kind.to_word() };
        if let Some(&row) = self.ref_rows.get(&rec) {
            return RefId(row);
        }
        let Some((row, _)) = append_span(
            &mut self.error, self.tables.refs.len(), 1, "refs",
        ) else {
            return RefId(0);
        };
        self.tables.refs.push(rec);
        let _previous = self.ref_rows.insert(rec, row);
        RefId(row)
    }

    /// The function's own data, made once per content, aligned to `1 << align`.
    pub fn data(&mut self, bytes: &[u8], align: u32, relocs: &[DataReloc]) -> RefId {
        self.data_with_positions(bytes, align, relocs, &[])
    }

    /// [`Builder::data`] with source positions in it (`positions` by ascending offset, each a
    /// 4-byte field the verifier checks lies in the bytes and overlaps no address).
    pub fn data_with_positions(
        &mut self,
        bytes: &[u8],
        align: u32,
        relocs: &[DataReloc],
        positions: &[DataPosition],
    ) -> RefId {
        let hash = FixedState.hash_one((bytes, align, relocs, positions));
        let tables = &self.tables;
        let same = |row: u32| {
            let id = DataId(row);
            let view = tables.view();
            let Some(rec) = tables.datas.get(id.index()) else { return false };
            let Some(have_bytes) = view.try_data_bytes_of(id) else { return false };
            let Some(have_relocs) = view.try_data_relocs_of(id) else { return false };
            let Some(have_positions) = view.try_data_positions_of(id) else { return false };
            rec.align == align
                && have_bytes == bytes
                && have_relocs.len() == relocs.len()
                && have_relocs.iter().zip(relocs).all(|(a, b)| {
                    a.offset == b.offset && a.target == b.target.0 && a.addend == b.addend
                })
                && have_positions.len() == positions.len()
                && have_positions.iter().zip(positions).all(|(a, b)| *a == position_rec(b))
        };
        let Some((rows, _)) = append_span(
            &mut self.error, self.tables.datas.len(), 1, "datas",
        ) else {
            return RefId(0);
        };
        let row = match intern(&mut self.data_rows, hash, rows, same) {
            Ok(row) => row,
            Err(row) => {
                let Some((bytes_first, bytes_len)) = append_span(
                    &mut self.error, self.tables.data_bytes.len(), bytes.len(), "data_bytes",
                ) else {
                    return RefId(0);
                };
                self.tables.data_bytes.extend_from_slice(bytes);
                let Some((relocs_first, relocs_len)) = append_span(
                    &mut self.error, self.tables.data_relocs.len(), relocs.len(), "data_relocs",
                ) else {
                    return RefId(0);
                };
                self.tables.data_relocs.extend(relocs.iter().map(|it| DataRelocRec {
                    addend: it.addend,
                    offset: it.offset,
                    target: it.target.0,
                }));
                let Some((positions_first, positions_len)) = append_span(
                    &mut self.error, self.tables.data_positions.len(), positions.len(), "data_positions",
                ) else {
                    return RefId(0);
                };
                self.tables.data_positions.extend(positions.iter().map(position_rec));
                self.tables.datas.push(DataRec {
                    bytes_first,
                    bytes_len,
                    relocs_first,
                    relocs_len,
                    align,
                    positions_first,
                    positions_len,
                });
                row
            }
        };
        self.reference(RefKind::Data, row)
    }

    /// The data row a [`RefKind::Data`] reference names.
    pub fn data_of(&self, reference: RefId) -> Option<DataId> {
        let rec = self.tables.refs.get(reference.index())?;
        (rec.kind == RefKind::Data.to_word()).then_some(DataId(rec.place))
    }

    /// A target intrinsic (`llvm.*`) of signature `sig`, made once per name and signature.
    pub fn intrinsic(&mut self, name: &str, sig: SigId) -> IntrinsicId {
        let hash = FixedState.hash_one((name, sig.0));
        let tables = &self.tables;
        let same = |row: u32| {
            let Some(rec) = tables.intrinsics.get(crate::index(row)) else { return false };
            rec.sig == sig.0 && tables.view().try_intrinsic_name(IntrinsicId(row)) == Some(name.as_bytes())
        };
        let Some((rows, _)) = append_span(
            &mut self.error, self.tables.intrinsics.len(), 1, "intrinsics",
        ) else {
            return IntrinsicId(0);
        };
        match intern(&mut self.intrinsic_rows, hash, rows, same) {
            Ok(row) => IntrinsicId(row),
            Err(row) => {
                let Some((name_first, name_len)) = append_span(
                    &mut self.error, self.tables.names.len(), name.len(), "names",
                ) else {
                    return IntrinsicId(0);
                };
                self.tables.names.extend_from_slice(name.as_bytes());
                self.tables.intrinsics.push(IntrinsicRec {
                    name_first,
                    name_len,
                    sig: sig.0,
                });
                IntrinsicId(row)
            }
        }
    }

    fn push_text(&mut self, text: &str) -> Option<(u32, u32)> {
        let span = append_span(&mut self.error, self.tables.asm_text.len(), text.len(), "asm_text")?;
        self.tables.asm_text.extend_from_slice(text.as_bytes());
        Some(span)
    }

    /// A stack slot of `size` bytes aligned to `1 << align`.
    pub fn slot(&mut self, size: u32, align: u8, kind: SlotKind) -> SlotId {
        let rec = SlotRec { size, align, kind: kind.to_byte(), pad: [0; 2] };
        let Some((row, _)) = append_span(
            &mut self.error, self.tables.slots.len(), 1, "slots",
        ) else {
            return SlotId(0);
        };
        self.tables.slots.push(rec);
        let sink_slot = self.sink.push_slot(rec);
        if sink_slot.0 != row {
            self.fail(BuildError::Verify(VerifyError {
                at: verify::At::Row { table: "slots", row },
                rule: "LirSink::push_slot must assign sequential SlotIds",
            }));
        }
        SlotId(row)
    }

    /// An `asm!` block: its template, its operands, its options (`AsmRec`'s bits) and the
    /// ABIs it clobbers, comma-separated.
    pub fn asm_block(
        &mut self,
        template: &[AsmPiece<'_>],
        operands: &[AsmOperand<'_>],
        options: u32,
        clobbers: &str,
    ) -> AsmId {
        let Some((pieces_first, _)) = append_span(
            &mut self.error, self.tables.asm_pieces.len(), template.len(), "asm_pieces",
        ) else {
            return AsmId(0);
        };
        let mut pieces_len = 0;
        let mut text_before = false;
        for piece in template {
            let rec = match *piece {
                AsmPiece::Text("") => continue,
                AsmPiece::Text(text) => {
                    let Some((first, len)) = self.push_text(text) else { return AsmId(0) };
                    if text_before {
                        let Some(last) = self.tables.asm_pieces.last_mut() else {
                            self.fail(BuildError::Full { table: "asm_pieces" });
                            return AsmId(0);
                        };
                        // Both adjacent pieces lie inside the checked asm_text span.
                        let Some(total) = last.b.checked_add(len) else {
                            self.fail(BuildError::Full { table: "asm_text" });
                            return AsmId(0);
                        };
                        last.b = total;
                        continue;
                    }
                    AsmPieceRec { kind: AsmPieceRec::TEXT, a: first, b: len }
                }
                AsmPiece::Operand { index, modifier } => AsmPieceRec {
                    kind: AsmPieceRec::OPERAND,
                    a: index,
                    b: modifier.map_or(0, u32::from),
                },
            };
            text_before = rec.kind == AsmPieceRec::TEXT;
            self.tables.asm_pieces.push(rec);
            pieces_len += 1;
        }
        let Some((operands_first, operands_len)) = append_span(
            &mut self.error, self.tables.asm_operands.len(), operands.len(), "asm_operands",
        ) else {
            return AsmId(0);
        };
        for operand in operands {
            let Some((reg_first, reg_len)) = self.push_text(operand.reg) else { return AsmId(0) };
            self.tables.asm_operands.push(AsmOperandRec {
                reg_first,
                reg_len,
                aux: operand.aux,
                kind: operand.kind.to_byte(),
                class: match operand.reg_kind {
                    RegKind::Reg => 0,
                    RegKind::Class => 1,
                },
                pad: [0; 2],
            });
        }
        let Some((clobbers_first, clobbers_len)) = self.push_text(clobbers) else { return AsmId(0) };
        let Some((row, _)) = append_span(
            &mut self.error, self.tables.asms.len(), 1, "asms",
        ) else {
            return AsmId(0);
        };
        self.tables.asms.push(AsmRec {
            pieces_first,
            pieces_len,
            operands_first,
            operands_len,
            options,
            clobbers_first,
            clobbers_len,
        });
        AsmId(row)
    }

    /// A named local, for debug info.
    pub fn variable(&mut self, variable: VarRec) {
        self.tables.variables.push(variable);
    }

    /// A scope of the body inside `parent` (a scope made before, [`NONE`] for none).
    pub fn scope(&mut self, parent: u32) -> u32 {
        let Some((row, _)) = append_span(
            &mut self.error, self.tables.scope_parents.len(), 1, "scope_parents",
        ) else {
            return 0;
        };
        self.tables.scope_parents.push(parent);
        row
    }

    /// A body the MIR optimizer inlined, inside `parent` ([`NONE`] for the function's own).
    pub fn inlined(&mut self, parent: u32, call_site: SpanRef) -> u32 {
        let Some((row, _)) = append_span(
            &mut self.error, self.tables.inlined.len(), 1, "inlined",
        ) else {
            return 0;
        };
        self.tables.inlined.push(InlinedRec { parent, call_site });
        row
    }

    /// The location of the instructions made from here: a span, or none.
    pub fn set_loc(&mut self, span: Option<SpanRef>) {
        self.loc = match span {
            None => 0,
            Some(span) => self.span(span) + 1,
        };
    }

    /// [`Builder::set_loc`] of a span in a scope (a `SCOPE_*` word) and an inlined body (a row
    /// of `inlined`, [`NONE`] for the function's own). A function's spans all have a scope
    /// or none do.
    pub fn set_loc_in(&mut self, span: SpanRef, scope: u32, inlined: u32) {
        let new = !self.span_rows.contains_key(&span);
        let row = self.span(span);
        if new {
            self.tables.span_scopes.push(scope);
            self.tables.span_inlined.push(inlined);
        }
        self.loc = row + 1;
    }

    fn span(&mut self, span: SpanRef) -> u32 {
        if let Some(&row) = self.span_rows.get(&span) {
            return row;
        }
        let Some((row, _)) = append_span(
            &mut self.error, self.tables.spans.len(), 1, "spans",
        ) else {
            return 0;
        };
        self.tables.spans.push(span);
        let _previous = self.span_rows.insert(span, row);
        row
    }

    // Blocks.

    /// A block to fill later.
    pub fn create_block(&mut self, kind: BlockKind) -> Block {
        let Some((index, _)) = append_span(&mut self.error, self.blocks.indices.len(), 1, "blocks") else {
            return Block(NONE);
        };
        let block = Block(index);
        self.blocks.push_index(NONE);
        self.blocks.push_tag(0);
        let sink_block = self.sink.create_block(kind);
        if sink_block != block {
            self.fail(BuildError::Verify(VerifyError {
                at: verify::At::Block(block.0),
                rule: "LirSink::create_block must assign sequential Blocks",
            }));
        }
        block
    }

    /// Starts filling `block`: the current block must have its terminator.
    pub fn begin(&mut self, block: Block) {
        if block.index() >= self.blocks.indices.len() {
            return self.fail(BuildError::NoSuchBlock { block });
        }
        if self.current != NONE && !self.ended {
            self.fail(BuildError::Unterminated { block: Block(self.current) });
        }
        let Some(place) = self.blocks.indices.get_mut(block.index()) else {
            return self.fail(BuildError::NoSuchBlock { block });
        };
        if *place != NONE {
            return self.fail(BuildError::Begun { block });
        }
        *place = self.begun;
        self.begun += 1;
        if let Makes::Code = S::MAKES {
            let tables_view = self.tables.view();
            self.sink.begin_block_with_tables(block, &tables_view);
        }
        self.current = block.0;
        self.params_open = true;
        self.ended = false;
    }

    /// The block being filled, as made.
    pub fn current(&self) -> Option<Block> {
        (self.current != NONE).then_some(Block(self.current))
    }

    /// Layout ordinal that the next begun block will receive.
    pub fn next_block_ordinal(&self) -> Block {
        Block(self.begun)
    }

    /// Whether the current block has its terminator.
    pub fn is_ended(&self) -> bool {
        self.ended
    }

    /// A parameter of the current block, before any of its instructions.
    pub fn param(&mut self, ty: Ty) -> Value {
        self.push(Op::Param, Flags::NONE, ty, 0, |_| {})
    }

    fn check_block(&mut self, block: Block) {
        match self.blocks.tags.get_mut(block.index()) {
            Some(named) => *named = 1,
            None => self.fail(BuildError::NoSuchBlock { block }),
        }
    }

    /// Appends an instruction, its operands written by `write` into a stack buffer (zero heap
    /// allocations for <= 32 operand words) and streamed straight into `self.sink`.
    fn push(
        &mut self,
        op: Op,
        flags: Flags,
        ty: Ty,
        attrs: u32,
        write: impl FnOnce(&mut Words<'_>),
    ) -> Value {
        let value = Value(self.sink.value_count());
        if value.0 == NONE {
            self.fail(BuildError::Full { table: "instructions" });
            return value;
        }
        if let Makes::Requests = S::MAKES {
            let tables_view = self.tables.view();
            self.sink.push_op_with_tables(value, op, flags, ty, 0, &[], &[], attrs, self.loc, &tables_view);
            if op.is_terminator() {
                self.ended = true;
            }
            return value;
        }
        if self.current == NONE {
            self.fail(BuildError::NoBlock { op });
        } else if self.ended {
            self.fail(BuildError::AfterEnd { op, block: Block(self.current) });
        }
        if op != Op::Param {
            self.params_open = false;
        } else if !self.params_open {
            self.fail(BuildError::LateParam { block: Block(self.current) });
        }
        let owner = Erased::new(self.tables.allocator());
        let mut words = Words::new_in(owner.handle());
        write(&mut words);
        if let Some(error) = words.error {
            let Words { extra, fixups, .. } = words;
            extra.free();
            fixups.free();
            let _first_error = self.error.get_or_insert(error);
            return value;
        }
        let (data, extra, fixups): (u32, &[u32], &[u32]) = match op.info().layout {
            Layout::None => (0u32, &[], &[]),
            Layout::Data(_) => (words.extra.as_slice().first().copied().unwrap_or(0), &[], &[]),
            Layout::Extra(_) => (0u32, words.extra.as_slice(), words.fixups.as_slice()),
        };
        let tables_view = self.tables.view();
        self.sink.push_op_with_tables(
            value,
            op,
            flags,
            ty,
            data,
            extra,
            fixups,
            attrs,
            self.loc,
            &tables_view,
        );
        if op.is_terminator() {
            self.ended = true;
        }
        value
    }

    fn push_targets(&mut self, targets: &[Block]) {
        for &block in targets {
            self.check_block(block);
        }
    }

    /// The result type of a call of `sig`: none, its one return, or the compound of them.
    pub fn returns(&mut self, sig: SigId) -> Ty {
        let Some(sig) = self.tables.view().try_sig(sig) else { return Ty::NONE };
        match sig.rets {
            [] => Ty::NONE,
            [ret] => Ty(ret.ty),
            rets => {
                let owner = Erased::new(self.tables.allocator().clone());
                let alloc = owner.handle();
                let mut tys = crate::scratch_vec(rets.len(), alloc);
                for ret in rets {
                    tys.push(Ty(ret.ty));
                }
                self.compound(&tys)
            }
        }
    }

    // Values.

    /// An integer constant of scalar type `ty`, truncated to its width: in `data` when it
    /// fits, as [`Op::Iconst`] says, else wide.
    pub fn iconst(&mut self, ty: Ty, value: u128) -> Value {
        if !ty.is_scalar() || !ty.is_int() {
            self.fail(BuildError::Operand { op: Op::Iconst, rule: "a type that is not a scalar integer" });
            return self.push(Op::Iconst, Flags::NONE, ty, 0, |w| w.word(0));
        }
        let bits = ty.bits(self.ptr_bits());
        let value = value & crate::arith::mask(bits);
        if bits <= 32 {
            return self.push(Op::Iconst, Flags::NONE, ty, 0, |w| w.word(low_u32(value)));
        }
        let signed = crate::arith::sext(value, bits);
        match i32::try_from(signed) {
            Ok(small) => self.push(Op::Iconst, Flags::NONE, ty, 0, |w| w.word(u32::from_ne_bytes(small.to_ne_bytes()))),
            Err(_) => self.push(Op::IconstWide, Flags::NONE, ty, 0, |w| {
                words_of(value, ty.const_words()).for_each(|it| w.word(it))
            }),
        }
    }

    /// A float constant of type `ty` of the bits `bits`.
    pub fn fconst(&mut self, ty: Ty, bits: u128) -> Value {
        match ty.elem() {
            Scalar::F16 => self.push(Op::Fconst, Flags::NONE, ty, 0, |w| w.word(low_u32(bits) & 0xffff)),
            Scalar::F32 => self.push(Op::Fconst, Flags::NONE, ty, 0, |w| w.word(low_u32(bits))),
            Scalar::F64 => self.push(Op::FconstWide, Flags::NONE, ty, 0, |w| {
                words_of(bits, 2).for_each(|it| w.word(it))
            }),
            Scalar::F128 => self.push(Op::FconstWide, Flags::NONE, ty, 0, |w| {
                words_of(bits, 4).for_each(|it| w.word(it))
            }),
            Scalar::None
            | Scalar::I1
            | Scalar::I8
            | Scalar::I16
            | Scalar::I32
            | Scalar::I64
            | Scalar::I128
            | Scalar::Ptr
            | Scalar::Tex2d
            | Scalar::Sampler
            | Scalar::Tlas => {
                self.fail(BuildError::Operand { op: Op::Fconst, rule: "a type that is not a float" });
                self.push(Op::Fconst, Flags::NONE, ty, 0, |w| w.word(0))
            }
        }
    }

    /// A fixed vector constant, its bytes as little-endian words (the bits past the vector's
    /// width 0).
    pub fn vconst(&mut self, ty: Ty, words: &[u32]) -> Value {
        if !matches!(ty.form(), Form::Vector) || words.len() != crate::index(ty.const_words()) {
            self.fail(BuildError::Operand { op: Op::Vconst, rule: "words that are not its vector's" });
        }
        self.push(Op::Vconst, Flags::NONE, ty, 0, |w| words.iter().for_each(|&it| w.word(it)))
    }

    pub fn null(&mut self) -> Value {
        self.push(Op::Null, Flags::NONE, Ty::PTR, 0, |_| {})
    }

    pub fn uninit(&mut self, ty: Ty) -> Value {
        self.push(Op::Uninit, Flags::NONE, ty, 0, |_| {})
    }

    /// An operation of two operands whose result is of their type: integer and float
    /// arithmetic, bitwise operations, shifts, `swizzle`.
    pub fn binary(&mut self, op: Op, flags: Flags, a: Value, b: Value) -> Value {
        let ty = self.ty(a);
        self.push(op, flags, ty, 0, |w| {
            w.value(a);
            w.value(b);
        })
    }

    /// An operation of one operand whose result is of its type.
    pub fn unary(&mut self, op: Op, flags: Flags, a: Value) -> Value {
        let ty = self.ty(a);
        self.push(op, flags, ty, 0, |w| w.value(a))
    }

    /// `fma` or `fmuladd`.
    pub fn ternary(&mut self, op: Op, flags: Flags, a: Value, b: Value, c: Value) -> Value {
        let ty = self.ty(a);
        self.push(op, flags, ty, 0, |w| {
            w.value(a);
            w.value(b);
            w.value(c);
        })
    }

    /// An overflow operation (`uadd_overflow` and kin): `{T, i1}` (lane by lane for a vector).
    pub fn overflow(&mut self, op: Op, a: Value, b: Value) -> Value {
        let ty = self.ty(a);
        let ty = self.compound(&[ty, ty.with_elem(Scalar::I1)]);
        self.push(op, Flags::NONE, ty, 0, |w| {
            w.value(a);
            w.value(b);
        })
    }

    pub fn icmp(&mut self, cond: IntCond, a: Value, b: Value) -> Value {
        let ty = self.ty(a).with_elem(Scalar::I1);
        self.push(Op::Icmp, Flags::NONE, ty, 0, |w| {
            w.word(cond.word());
            w.value(a);
            w.value(b);
        })
    }

    pub fn fcmp(&mut self, cond: FloatCond, a: Value, b: Value) -> Value {
        let ty = self.ty(a).with_elem(Scalar::I1);
        self.push(Op::Fcmp, Flags::NONE, ty, 0, |w| {
            w.word(cond.to_word());
            w.value(a);
            w.value(b);
        })
    }

    pub fn select(&mut self, flags: Flags, cond: Value, a: Value, b: Value) -> Value {
        let ty = self.ty(a);
        self.push(Op::Select, flags, ty, 0, |w| {
            w.value(cond);
            w.value(a);
            w.value(b);
        })
    }

    /// A conversion to `ty`: `zext` to `bitcast`, `ptr_addr`, `expose`, `from_exposed`,
    /// `splat`, `bitmask`, and the one-operand reductions.
    pub fn convert(&mut self, op: Op, flags: Flags, ty: Ty, a: Value) -> Value {
        self.push(op, flags, ty, 0, |w| w.value(a))
    }

    /// `assume`: `cond` is true.
    pub fn assume(&mut self, cond: Value) {
        self.push(Op::Assume, Flags::NONE, Ty::NONE, 0, |w| w.value(cond));
    }

    // Pointers.

    pub fn ptr_add(&mut self, flags: Flags, ptr: Value, offset: Value) -> Value {
        let ty = self.ty(ptr);
        self.push(Op::PtrAdd, flags, ty, 0, |w| {
            w.value(ptr);
            w.value(offset);
        })
    }

    pub fn ptr_with_addr(&mut self, ptr: Value, addr: Value) -> Value {
        self.push(Op::PtrWithAddr, Flags::NONE, Ty::PTR, 0, |w| {
            w.value(ptr);
            w.value(addr);
        })
    }

    pub fn func_addr(&mut self, callee: RefId) -> Value {
        self.push(Op::FuncAddr, Flags::NONE, Ty::PTR, 0, |w| w.word(callee.0))
    }

    pub fn data_addr(&mut self, data: RefId) -> Value {
        self.push(Op::DataAddr, Flags::NONE, Ty::PTR, 0, |w| w.word(data.0))
    }

    pub fn tls_addr(&mut self, tls: RefId) -> Value {
        self.push(Op::TlsAddr, Flags::NONE, Ty::PTR, 0, |w| w.word(tls.0))
    }

    pub fn slot_addr(&mut self, slot: SlotId) -> Value {
        self.push(Op::SlotAddr, Flags::NONE, Ty::PTR, 0, |w| w.word(slot.0))
    }

    /// Address of a stack or `workgroup_shared` slot in address space `space`.
    pub fn slot_addr_in(&mut self, slot: SlotId, space: crate::ty::AddrSpace) -> Value {
        self.push(Op::SlotAddr, Flags::NONE, Ty::ptr_in(space), 0, |w| w.word(slot.0))
    }

    pub fn slot_live(&mut self, slot: SlotId) {
        self.push(Op::SlotLive, Flags::NONE, Ty::NONE, 0, |w| w.word(slot.0));
    }

    pub fn slot_dead(&mut self, slot: SlotId) {
        self.push(Op::SlotDead, Flags::NONE, Ty::NONE, 0, |w| w.word(slot.0));
    }

    /// Allocates `size` bytes on the stack aligned to `align` (power of two >= 1), probing every
    /// 4 KiB page. Returns a non-null aligned dangling pointer without moving `SP` when `size == 0`.
    pub fn dyn_alloca(&mut self, size: Value, align: Value) -> Value {
        self.push(Op::DynAlloca, Flags::NONE, Ty::PTR, 0, |w| {
            w.value(size);
            w.value(align);
        })
    }

    /// Captures the current stack pointer (`ptr`) for a matching [`Self::stack_restore`].
    pub fn stack_save(&mut self) -> Value {
        self.push(Op::StackSave, Flags::NONE, Ty::PTR, 0, |_| {})
    }

    /// Restores the stack pointer to a pointer previously returned by [`Self::stack_save`].
    pub fn stack_restore(&mut self, saved: Value) {
        self.push(Op::StackRestore, Flags::NONE, Ty::NONE, 0, |w| w.word(saved.0));
    }

    // Memory.

    pub fn load(&mut self, ty: Ty, flags: Flags, ptr: Value, offset: i32, attrs: MemAttrs) -> Value {
        let attrs = self.capped(attrs);
        let attrs = self.mem(attrs);
        self.push(Op::Load, flags, ty, attrs, |w| {
            w.value(ptr);
            w.word(u32::from_ne_bytes(offset.to_ne_bytes()));
        })
    }

    pub fn store(&mut self, flags: Flags, value: Value, ptr: Value, offset: i32, attrs: MemAttrs) {
        let attrs = self.capped(attrs);
        let attrs = self.mem(attrs);
        self.push(Op::Store, flags, Ty::NONE, attrs, |w| {
            w.value(value);
            w.value(ptr);
            w.word(u32::from_ne_bytes(offset.to_ne_bytes()));
        });
    }

    /// `memcpy`, `memmove` or `memset`.
    pub fn bulk(&mut self, op: Op, flags: Flags, dst: Value, src: Value, len: Value, attrs: MemAttrs) {
        let attrs = self.capped(attrs);
        let attrs = self.mem(attrs);
        self.push(op, flags, Ty::NONE, attrs, |w| {
            w.value(dst);
            w.value(src);
            w.value(len);
        });
    }

    pub fn memcmp(&mut self, a: Value, b: Value, len: Value, attrs: MemAttrs) -> Value {
        let attrs = self.capped(attrs);
        let attrs = self.mem(attrs);
        self.push(Op::Memcmp, Flags::NONE, Ty::I32, attrs, |w| {
            w.value(a);
            w.value(b);
            w.value(len);
        })
    }

    pub fn atomic_load(&mut self, ty: Ty, flags: Flags, ptr: Value, attrs: MemAttrs) -> Value {
        let attrs = self.mem(attrs);
        self.push(Op::AtomicLoad, flags, ty, attrs, |w| w.value(ptr))
    }

    pub fn atomic_store(&mut self, flags: Flags, value: Value, ptr: Value, attrs: MemAttrs) {
        let attrs = self.mem(attrs);
        self.push(Op::AtomicStore, flags, Ty::NONE, attrs, |w| {
            w.value(value);
            w.value(ptr);
        });
    }

    pub fn atomic_rmw(&mut self, rmw: AtomicRmw, flags: Flags, ptr: Value, value: Value, attrs: MemAttrs) -> Value {
        let attrs = self.mem(attrs);
        let ty = self.ty(value);
        self.push(Op::AtomicRmw, flags, ty, attrs, |w| {
            w.word(rmw.to_word());
            w.value(ptr);
            w.value(value);
        })
    }

    pub fn cmpxchg(&mut self, flags: Flags, ptr: Value, expected: Value, new: Value, attrs: MemAttrs) -> Value {
        let attrs = self.mem(attrs);
        let ty = self.ty(expected);
        let ty = self.compound(&[ty, Ty::I1]);
        self.push(Op::Cmpxchg, flags, ty, attrs, |w| {
            w.value(ptr);
            w.value(expected);
            w.value(new);
        })
    }

    pub fn fence(&mut self, flags: Flags) {
        self.push(Op::Fence, flags, Ty::NONE, 0, |_| {});
    }

    // Vectors.

    pub fn extract(&mut self, vector: Value, lane: u32) -> Value {
        let ty = self.ty(vector).lane();
        self.push(Op::Extract, Flags::NONE, ty, 0, |w| {
            w.value(vector);
            w.word(lane);
        })
    }

    pub fn insert(&mut self, vector: Value, value: Value, lane: u32) -> Value {
        let ty = self.ty(vector);
        self.push(Op::Insert, Flags::NONE, ty, 0, |w| {
            w.value(vector);
            w.value(value);
            w.word(lane);
        })
    }

    /// The lanes `mask` names of `a` and `b` concatenated, as a vector of `ty`.
    pub fn shuffle(&mut self, ty: Ty, a: Value, b: Value, mask: &[u32]) -> Value {
        self.push(Op::Shuffle, Flags::NONE, ty, 0, |w| {
            w.value(a);
            w.value(b);
            if !w.count(mask.len()) { return; }
            mask.iter().for_each(|&it| w.word(it));
        })
    }

    /// `reduce_fadd` or `reduce_fmul`: `start`, then the vector's lanes.
    pub fn reduce_ordered(&mut self, op: Op, flags: Flags, start: Value, vector: Value) -> Value {
        let ty = self.ty(start);
        self.push(op, flags, ty, 0, |w| {
            w.value(start);
            w.value(vector);
        })
    }

    /// `masked_load` or `gather` of `ty`: the address(es), the mask and the lanes where it is
    /// false.
    pub fn masked_load(&mut self, op: Op, ty: Ty, ptr: Value, mask: Value, passthru: Value, attrs: MemAttrs) -> Value {
        let attrs = self.capped(attrs);
        let attrs = self.mem(attrs);
        self.push(op, Flags::NONE, ty, attrs, |w| {
            w.value(ptr);
            w.value(mask);
            w.value(passthru);
        })
    }

    /// `masked_store` or `scatter`: the value, the address(es) and the mask.
    pub fn masked_store(&mut self, op: Op, value: Value, ptr: Value, mask: Value, attrs: MemAttrs) {
        let attrs = self.capped(attrs);
        let attrs = self.mem(attrs);
        self.push(op, Flags::NONE, Ty::NONE, attrs, |w| {
            w.value(value);
            w.value(ptr);
            w.value(mask);
        });
    }

    // Calls.

    pub fn call(&mut self, flags: Flags, callee: RefId, sig: SigId, args: &[Value]) -> Value {
        let ty = self.returns(sig);
        self.push(Op::Call, flags, ty, 0, |w| {
            w.word(callee.0);
            w.word(sig.0);
            w.values(args);
        })
    }

    pub fn call_indirect(&mut self, flags: Flags, callee: Value, sig: SigId, args: &[Value]) -> Value {
        let ty = self.returns(sig);
        self.push(Op::CallIndirect, flags, ty, 0, |w| {
            w.value(callee);
            w.word(sig.0);
            w.values(args);
        })
    }

    pub fn target_intrinsic(&mut self, intrinsic: IntrinsicId, args: &[Value]) -> Value {
        let sig = self.tables.intrinsics.get(intrinsic.index()).map_or(SigId(NONE), |it| SigId(it.sig));
        let ty = self.returns(sig);
        self.push(Op::TargetIntrinsic, Flags::NONE, ty, 0, |w| {
            w.word(intrinsic.0);
            w.values(args);
        })
    }

    /// An `asm!` block of outputs `ty` (none, one, or a compound in operand order).
    pub fn asm(&mut self, asm: AsmId, ty: Ty, inputs: &[Value]) -> Value {
        self.push(Op::Asm, Flags::NONE, ty, 0, |w| {
            w.word(asm.0);
            w.values(inputs);
        })
    }

    /// Member `k` of compound value `value`.
    pub fn project(&mut self, value: Value, k: u32) -> Value {
        let ty = self.ty(value);
        let ty = self.members(ty).get(crate::index(k)).map_or(Ty::NONE, |&it| Ty(it));
        self.push(Op::Project, Flags::NONE, ty, 0, |w| {
            w.value(value);
            w.word(k);
        })
    }

    /// `frame_address`, `return_address` or `stack_pointer`.
    pub fn machine(&mut self, op: Op) -> Value {
        self.push(op, Flags::NONE, Ty::PTR, 0, |_| {})
    }

    // Ends of blocks.

    pub fn jump(&mut self, to: To<'_>) {
        self.check_block(to.0);
        self.push(Op::Jump, Flags::NONE, Ty::NONE, 0, |w| w.target(to));
    }

    pub fn br(&mut self, flags: Flags, cond: Value, then: To<'_>, otherwise: To<'_>) {
        self.push_targets(&[then.0, otherwise.0]);
        self.push(Op::Br, flags, Ty::NONE, 0, |w| {
            w.value(cond);
            w.target(then);
            w.target(otherwise);
        });
    }

    /// `switch` on the integer `scrutinee`: each case's value (truncated to its width) and
    /// target, then `default`.
    pub fn switch(&mut self, scrutinee: Value, default: To<'_>, cases: &[(u128, To<'_>)]) {
        self.check_block(default.0);
        for (_, to) in cases {
            self.check_block(to.0);
        }
        let ty = self.ty(scrutinee);
        if !ty.is_scalar() || !ty.is_int() {
            self.fail(BuildError::Operand { op: Op::Switch, rule: "a non-scalar or non-integer scrutinee" });
            return;
        }
        let words = ty.const_words();
        let mask = crate::arith::mask(ty.bits(self.ptr_bits()));
        self.push(Op::Switch, Flags::NONE, Ty::NONE, 0, |w| {
            w.value(scrutinee);
            w.target(default);
            if !w.count(cases.len()) { return; }
            for &(value, to) in cases {
                words_of(value & mask, words).for_each(|it| w.word(it));
                w.target(to);
            }
        });
    }

    pub fn ret(&mut self, values: &[Value]) {
        self.push(Op::Return, Flags::NONE, Ty::NONE, 0, |w| w.values(values));
    }

    pub fn unreachable(&mut self) {
        self.unreachable_inst();
    }

    /// [`Builder::unreachable`], answering the instruction (its index in layout order, as
    /// every instruction's): what a build's trap table counts its `unreachable`s by.
    pub fn unreachable_inst(&mut self) -> Value {
        self.push(Op::Unreachable, Flags::NONE, Ty::NONE, 0, |_| {})
    }

    pub fn trap(&mut self, code: u32) {
        self.push(Op::Trap, Flags::NONE, Ty::NONE, 0, |w| w.word(code));
    }

    pub fn resume(&mut self, exception: Value) {
        self.push(Op::Resume, Flags::NONE, Ty::NONE, 0, |w| w.value(exception));
    }

    /// Suspension point `point` of a coroutine body ([`Op::Suspend`]): this poll returns
    /// `pending` (the function's returns); the next poll goes on at `resume`, and the state's
    /// drop, when the state is dropped parked here, at `cancel`. Neither block takes
    /// parameters.
    pub fn suspend(&mut self, point: u32, resume: Block, cancel: Block, pending: &[Value]) {
        self.push_targets(&[resume, cancel]);
        self.push(Op::Suspend, Flags::NONE, Ty::NONE, 0, |w| {
            w.word(point);
            w.block(resume);
            w.block(cancel);
            w.values(pending);
        });
    }

    /// The end of a cancel path ([`Op::Cancelled`]).
    pub fn cancelled(&mut self) {
        self.push(Op::Cancelled, Flags::NONE, Ty::NONE, 0, |_| {});
    }

    /// Converts pointer `ptr` to address-spaced pointer type `to` ([`Op::AddrSpaceCast`]).
    pub fn addrspace_cast(&mut self, to: Ty, ptr: Value) -> Value {
        self.push(Op::AddrSpaceCast, Flags::NONE, to, 0, |w| w.value(ptr))
    }

    /// GPU execution & memory barrier ([`Op::GpuBarrier`]).
    pub fn gpu_barrier(&mut self, flags: Flags, bits: u32) {
        self.push(Op::GpuBarrier, flags, Ty::NONE, 0, |w| w.word(bits));
    }

    /// GPU subgroup collective operation ([`Op::SubgroupOp`]).
    pub fn subgroup_op(&mut self, ty: Ty, kind: crate::op::SubgroupKind, args: &[Value]) -> Value {
        self.push(Op::SubgroupOp, Flags::NONE, ty, 0, |w| {
            w.word(kind.to_word());
            w.values(args);
        })
    }

    /// Reads GPU stage builtin `kind` ([`Op::GpuBuiltin`]).
    pub fn gpu_builtin(&mut self, ty: Ty, kind: crate::op::GpuBuiltinKind) -> Value {
        self.push(Op::GpuBuiltin, Flags::NONE, ty, 0, |w| w.word(kind.to_word()))
    }

    /// Fragment shader discard terminator ([`Op::GpuDiscard`]).
    pub fn gpu_discard(&mut self) {
        self.push(Op::GpuDiscard, Flags::NONE, Ty::NONE, 0, |_| {});
    }

    /// Fragment quad derivative ([`Op::GpuDeriv`]).
    pub fn gpu_deriv(&mut self, flags: Flags, ty: Ty, kind: crate::op::GpuDerivKind, value: Value) -> Value {
        self.push(Op::GpuDeriv, flags, ty, 0, |w| {
            w.word(kind.to_word());
            w.value(value);
        })
    }

    /// Texture sample or texel load ([`Op::TexSample`]).
    pub fn tex_sample(
        &mut self,
        ty: Ty,
        kind: crate::op::TexSampleKind,
        tex: Value,
        sampler: Value,
        args: &[Value],
    ) -> Value {
        self.push(Op::TexSample, Flags::NONE, ty, 0, |w| {
            w.word(kind.to_word());
            w.value(tex);
            w.value(sampler);
            w.values(args);
        })
    }

    /// Inline hardware ray query ([`Op::RayQuery`]).
    pub fn ray_query(&mut self, ty: Ty, kind: crate::op::RayQueryKind, args: &[Value]) -> Value {
        self.push(Op::RayQuery, Flags::NONE, ty, 0, |w| {
            w.word(kind.to_word());
            w.values(args);
        })
    }

    /// A call that may unwind to `unwind` (a landing block), returning to `normal`, whose
    /// one predecessor it must be. Its value is the call's result, usable from `normal` on.
    pub fn invoke(&mut self, flags: Flags, callee: RefId, sig: SigId, args: &[Value], normal: Block, unwind: Block) -> Value {
        self.push_targets(&[normal, unwind]);
        let ty = self.returns(sig);
        self.push(Op::Invoke, flags, ty, 0, |w| {
            w.word(callee.0);
            w.word(sig.0);
            w.block(normal);
            w.block(unwind);
            w.values(args);
        })
    }

    pub fn invoke_indirect(&mut self, flags: Flags, callee: Value, sig: SigId, args: &[Value], normal: Block, unwind: Block) -> Value {
        self.push_targets(&[normal, unwind]);
        let ty = self.returns(sig);
        self.push(Op::InvokeIndirect, flags, ty, 0, |w| {
            w.value(callee);
            w.word(sig.0);
            w.block(normal);
            w.block(unwind);
            w.values(args);
        })
    }

    pub fn tail_call(&mut self, flags: Flags, callee: RefId, sig: SigId, args: &[Value]) {
        self.push(Op::TailCall, flags, Ty::NONE, 0, |w| {
            w.word(callee.0);
            w.word(sig.0);
            w.values(args);
        });
    }

    pub fn tail_call_indirect(&mut self, flags: Flags, callee: Value, sig: SigId, args: &[Value]) {
        self.push(Op::TailCallIndirect, flags, Ty::NONE, 0, |w| {
            w.value(callee);
            w.word(sig.0);
            w.values(args);
        });
    }

    /// An `asm!` block with labels: falls through to `fallthrough` (whose one predecessor it
    /// must be, its outputs `ty` usable from there on) or jumps to a label.
    pub fn asm_br(&mut self, asm: AsmId, ty: Ty, fallthrough: Block, labels: &[Block], inputs: &[Value]) -> Value {
        self.push_targets(&[fallthrough]);
        self.push_targets(labels);
        self.push(Op::AsmBr, Flags::NONE, ty, 0, |w| {
            w.word(asm.0);
            w.block(fallthrough);
            if !w.count(labels.len()) { return; }
            labels.iter().for_each(|&it| w.block(it));
            w.values(inputs);
        })
    }

    fn check_finish(&mut self) -> Result<(), BuildError> {
        if let Some(error) = self.error.take() {
            return Err(error);
        }
        if self.current != NONE && !self.ended {
            return Err(BuildError::Unterminated { block: Block(self.current) });
        }
        if self.signature.is_none() {
            return Err(BuildError::NoSignature);
        }
        Ok(())
    }
    fn finish_prepare(&mut self) -> Result<(), BuildError> {
        self.check_finish()?;
        if let Makes::Code = S::MAKES {
            if let Some(block) = self.blocks.tags.iter().zip(self.blocks.indices.iter())
                .position(|(&named, &place)| named != 0 && place == NONE)
            {
                return Err(BuildError::Unbegun { block: Block(row(block, "blocks")?) });
            }
        }
        Ok(())
    }

    /// Finishes the builder by finalizing its stateful [`LirSink`].
    pub fn finish_sink(mut self) -> Result<<S::State as LirSink<A>>::Out, BuildError> {
        self.finish_prepare()?;
        self.sink.finish(self.tables, &self.blocks.indices)
    }
}

impl<A: Allocator + Clone> Builder<A, Full> {
    /// A borrowed [`View`] of the function as made so far.
    pub fn view(&self) -> View<'_> {
        self.sink.view_with(&self.tables)
    }

    /// The function: every block an edge names begun, every edge in layout order, checked by
    /// the verifier in debug builds.
    pub fn finish(self) -> Result<Func<A>, BuildError> {
        self.finish_as(Check::Debug)
    }

    /// [`Builder::finish`], verified in every build: the check mode.
    pub fn finish_checked(self) -> Result<Func<A>, BuildError> {
        self.finish_as(Check::Always)
    }

    /// [`Builder::finish`] with its proof (D163): verified once, in every build, and handed out
    /// as a [`crate::VerifiedFunc`] an emitter takes without checking again.
    pub fn finish_verified(self) -> Result<crate::VerifiedFunc<A>, BuildError> {
        let func = self.finish_as(Check::ByProof)?;
        crate::VerifiedFunc::new(func).map_err(BuildError::Verify)
    }

    /// Test-only helper for building intentionally invalid LIR before passing it to a verifier
    /// entry point directly (for example, planted-bug DST controls).
    #[cfg(test)]
    pub(crate) fn finish_unverified(self) -> Result<Func<A>, BuildError> {
        self.finish_as(Check::ByProof)
    }

    fn finish_as(mut self, check: Check) -> Result<Func<A>, BuildError> {
        self.finish_prepare()?;
        let func = self.sink.finish(self.tables, &self.blocks.indices)?;
        let verify_now = match check {
            Check::Always => true,
            Check::Debug => cfg!(debug_assertions),
            // The caller makes the proof (`VerifiedFunc::new`): verified there, once.
            Check::ByProof => false,
        };
        if verify_now {
            verify::verify_in(func.view(), func.allocator()).map_err(BuildError::Verify)?;
        }
        Ok(func)
    }
}

impl<A: Allocator + Clone> Builder<A, RequestsOnly> {
    /// What the function refers to.
    pub fn finish(mut self) -> Result<Requests<A>, BuildError> {
        self.finish_prepare()?;
        self.sink.finish(self.tables, &self.blocks.indices)
    }
}

/// When [`Builder::finish`] runs the verifier.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Check {
    Debug,
    Always,
    /// Not here: [`Builder::finish_verified`] verifies once, making the proof.
    ByProof,
}

const INLINE_EXTRA_CAP: usize = 32;
const INLINE_FIXUP_CAP: usize = 8;

/// Only one representation owns the initialized prefix, even after a spill.
enum WordBuf<'a, const N: usize> {
    Inline(FixedVec<u32, N>),
    Spill(crate::GuardedVec<'a, u32>),
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::size_of::<WordBuf<'static, INLINE_EXTRA_CAP>>() <= 144);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::size_of::<WordBuf<'static, INLINE_FIXUP_CAP>>() <= 48);

impl<'a, const N: usize> WordBuf<'a, N> {
    #[blaze::consumes]
    fn free(self) {
        match self {
            Self::Inline(_) => {}
            Self::Spill(words) => words.free(),
        }
    }

    #[inline]
    fn as_slice(&self) -> &[u32] {
        match self {
            Self::Inline(words) => words.as_slice(),
            Self::Spill(words) => words.as_slice(),
        }
    }

    #[inline]
    fn push(&mut self, word: u32, alloc: Alloc<'a>) {
        match self {
            Self::Inline(words) => {
                if let Err(value) = words.try_push(word) {
                    let mut spill = crate::scratch_vec(N * 2, alloc);
                    spill.extend_from_slice(words.as_slice());
                    spill.push(value);
                    blaze_own::replace_linear(self, Self::Spill(spill)).free();
                }
            }
            Self::Spill(words) => words.push(word),
        }
    }
}

/// Stack-buffered operand staging for one instruction (zero heap allocations for <= 32 operand
/// words and <= 8 block targets; spills to `Vec` only on huge switches/calls).
struct Words<'a> {
    extra: WordBuf<'a, INLINE_EXTRA_CAP>,
    fixups: WordBuf<'a, INLINE_FIXUP_CAP>,
    error: Option<BuildError>,
    alloc: Alloc<'a>,
}

impl<'a> Words<'a> {
    #[inline]
    fn new_in(alloc: Alloc<'a>) -> Self {
        Self {
            extra: WordBuf::Inline(FixedVec::new()),
            fixups: WordBuf::Inline(FixedVec::new()),
            error: None,
            alloc,
        }
    }

    #[inline]
    fn word(&mut self, word: u32) {
        if self.extra.as_slice().len() >= crate::index(u32::MAX) {
            let _first_error = self.error.get_or_insert(BuildError::Full { table: "extra" });
            return;
        }
        self.extra.push(word, self.alloc);
    }

    #[inline]
    fn count(&mut self, count: usize) -> bool {
        match row(count, "operands") {
            Ok(count) => {
                self.word(count);
                true
            }
            Err(error) => {
                let _first_error = self.error.get_or_insert(error);
                false
            }
        }
    }

    #[inline]
    fn value(&mut self, value: Value) {
        self.word(value.0);
    }

    #[inline]
    fn block(&mut self, block: Block) {
        let Ok(pos) = u32::try_from(self.extra.as_slice().len()) else {
            let _first_error = self.error.get_or_insert(BuildError::Full { table: "extra" });
            return;
        };
        self.fixups.push(pos, self.alloc);
        self.word(block.0);
    }

    #[inline]
    fn target(&mut self, (block, args): To<'_>) {
        self.block(block);
        self.values(args);
    }

    #[inline]
    fn values(&mut self, values: &[Value]) {
        if !self.count(values.len()) { return; }
        for &it in values {
            self.word(it.0);
        }
    }
}

#[cfg(test)]
mod ptr_width_tests {
    use super::{BuildError, Builder, Full, Variadic};
    use crate::{
        func::{BlockKind, Conv},
        ty::Ty,
    };

    #[test]
    fn spilling_operands_preserves_block_fixups() {
        let mut words = super::Words::new_in(blaze_own::testing::heap().alloc());
        for value in 0u32..24 {
            words.word(value);
        }
        for target in 24u32..36 {
            words.block(super::Block(target));
        }
        assert!(words.error.is_none());
        assert!(words.extra.as_slice().iter().copied().eq(0u32..36));
        assert!(words.fixups.as_slice().iter().copied().eq(24u32..36));
    }

    /// A pointer width with no LIR integer type is refused by `finish`, naming the width.
    /// Removing the `BuildError::PtrWidth` arm in `Builder::new_in` (the old route typed
    /// `usize` as `Ty::I64`) makes the function finish and the assertion fail.
    #[test]
    fn a_pointer_width_with_no_int_type_is_refused() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(48, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        b.ret(&[]);
        assert_eq!(b.usize_ty(), Ty::NONE);
        assert_eq!(b.finish().map(|_| ()), Err(BuildError::PtrWidth { ptr_bits: 48 }));

        let mut b = Builder::<_, Full>::new_in(64, alloc);
        assert_eq!(b.usize_ty(), Ty::I64);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        b.ret(&[]);
        assert!(b.finish().is_ok());
    }

    #[test]
    fn custom_lir_sink_streams_ops_without_materializing_func_columns() {
        use super::{LirSink, LirTables, Param, Sink};
        use crate::{
            flags::Flags,
            func::{Block, BlockKind, Conv, SlotId, SlotKind, SlotRec, Value},
            op::Op,
            ty::Ty,
        };
        use alloc::vec::Vec;

        struct CountingSink {
            blocks: u32,
            begun: u32,
            slots: u32,
            ops: u32,
            tys: Vec<Ty>,
        }

        impl<A: core::alloc::Allocator + Clone> Sink<A> for CountingSink {
            type State = Self;
        }

        impl<A: core::alloc::Allocator + Clone> LirSink<A> for CountingSink {
            type Out = (u32, u32, u32, u32, usize);

            fn create_block(&mut self, _kind: BlockKind) -> Block {
                let b = Block(self.blocks);
                self.blocks += 1;
                b
            }

            fn begin_block(&mut self, _block: Block) {
                self.begun += 1;
            }

            fn push_slot(&mut self, _rec: SlotRec) -> SlotId {
                let id = SlotId(self.slots);
                self.slots += 1;
                id
            }

            fn push_op(
                &mut self,
                _val: Value,
                _op: Op,
                _flags: Flags,
                ty: Ty,
                _data: u32,
                _extra: &[u32],
                _attrs: u32,
                _loc: u32,
            ) {
                self.ops += 1;
                self.tys.push(ty);
            }

            fn value_ty(&self, val: Value) -> Ty {
                self.tys.get(val.index()).copied().unwrap_or(Ty::NONE)
            }

            fn value_count(&self) -> u32 {
                crate::low32(self.tys.len())
            }

            fn finish(
                self,
                tables: LirTables<A>,
                places: &[u32],
            ) -> Result<Self::Out, BuildError> {
                Ok((self.blocks, self.begun, self.slots, self.ops, tables.slots.len() + places.len()))
            }
        }

        let alloc = blaze_own::testing::heap().alloc();
        let sink = CountingSink { blocks: 0, begun: 0, slots: 0, ops: 0, tys: Vec::new() };
        let mut b = Builder::with_sink(64, alloc, sink);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let _s = b.slot(16, 3, SlotKind::Named);
        let entry = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let one = b.iconst(Ty::I64, 1);
        let sum = b.binary(Op::Add, Flags::NONE, x, one);
        b.jump((exit, &[sum]));
        b.begin(exit);
        let res = b.param(Ty::I64);
        b.ret(&[res]);

        let (blocks, begun, slots, ops, meta_sum) =
            crate::tests::must_ok_msg(b.finish_sink(), "custom sink finish");
        assert_eq!(blocks, 2);
        assert_eq!(begun, 2);
        assert_eq!(slots, 1);
        assert_eq!(ops, 6);
        assert_eq!(meta_sum, 3);
    }
}
