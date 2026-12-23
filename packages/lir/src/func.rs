//! A LIR function as columns: [`Func`] owns them in an allocator (the compile's frame while the
//! builder makes it), [`View`] borrows them, of a `Func` or of a record read in place
//! ([`crate::persist::read`]). Every reader takes a `View`, so a kept LIR is read with no
//! decoding into another structure.
//!
//! `View::lengths` lists the columns in the order used by both persistence formats.
//!
//! The tables' rows are blaze-format records, the same bytes in a `Func`'s `Vec` as in a
//! kept record. An index into a table that may name nothing is 0 for none and 1 + the row
//! otherwise (`attrs`, `locs`, a parameter's facts, a range); one that is a parent or an
//! optional place is [`NONE`] for none.

use core::{fmt, ops::Range};
use alloc::{alloc::Global, vec::Vec};
use core::alloc::Allocator;

use blaze_format::SpanRef;
use blaze_ids::ContentId;

use crate::{
    op::{Op, Operands},
    ty::Ty,
};

/// "None" in a `u32` field that is a place, parent or row when it is not.
pub const NONE: u32 = u32::MAX;

/// A value: the index of the instruction that makes it (a block parameter is an
/// [`Op::Param`] instruction).
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug, Default)]
#[repr(transparent)]
pub struct Value(pub u32);

impl Value {
    pub const fn index(self) -> usize {
        crate::index(self.0)
    }
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "v{}", self.0)
    }
}

/// A block, by its place in layout order.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug, Default)]
#[repr(transparent)]
pub struct Block(pub u32);

impl Block {
    pub const fn index(self) -> usize {
        crate::index(self.0)
    }
}

impl fmt::Display for Block {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "block{}", self.0)
    }
}

/// A row of `refs`: a function, static or thread-local by place, or the function's own data.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug, Default)]
#[repr(transparent)]
pub struct RefId(pub u32);

impl RefId {
    pub const fn index(self) -> usize {
        crate::index(self.0)
    }
}

impl fmt::Display for RefId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ref{}", self.0)
    }
}

/// A row of `sigs`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug, Default)]
#[repr(transparent)]
pub struct SigId(pub u32);

impl SigId {
    pub const fn index(self) -> usize {
        crate::index(self.0)
    }
}

impl fmt::Display for SigId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "s{}", self.0)
    }
}

/// A row of `slots`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug, Default)]
#[repr(transparent)]
pub struct SlotId(pub u32);

impl SlotId {
    pub const fn index(self) -> usize {
        crate::index(self.0)
    }
}

impl fmt::Display for SlotId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ss{}", self.0)
    }
}

/// A row of `intrinsics`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug, Default)]
#[repr(transparent)]
pub struct IntrinsicId(pub u32);

impl IntrinsicId {
    pub const fn index(self) -> usize {
        crate::index(self.0)
    }
}

impl fmt::Display for IntrinsicId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "i{}", self.0)
    }
}

/// A row of `asms`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug, Default)]
#[repr(transparent)]
pub struct AsmId(pub u32);

impl AsmId {
    pub const fn index(self) -> usize {
        crate::index(self.0)
    }
}

impl fmt::Display for AsmId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "a{}", self.0)
    }
}

/// A row of `datas`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug, Default)]
#[repr(transparent)]
pub struct DataId(pub u32);

impl DataId {
    pub const fn index(self) -> usize {
        crate::index(self.0)
    }
}

impl fmt::Display for DataId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "d{}", self.0)
    }
}

/// What a block is for: how a consumer reaches and lays it out.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum BlockKind {
    Normal,
    /// Rarely run (a panic path, `cold_path`): a hint, laid out apart.
    Cold,
    /// An unwind edge's target that runs drops and resumes: its one parameter is the exception.
    Cleanup,
    /// The `try` intrinsic's unwind edge: catches the exception, its one parameter.
    Catch,
    /// `UnwindAction::Terminate`: a cleanup that calls `panic_cannot_unwind`.
    Terminate,
}

impl BlockKind {
    pub const ALL: [BlockKind; 5] = [
        BlockKind::Normal,
        BlockKind::Cold,
        BlockKind::Cleanup,
        BlockKind::Catch,
        BlockKind::Terminate,
    ];

    #[inline]
    pub(crate) const fn to_byte(self) -> u8 {
        match self {
            BlockKind::Normal => 0,
            BlockKind::Cold => 1,
            BlockKind::Cleanup => 2,
            BlockKind::Catch => 3,
            BlockKind::Terminate => 4,
        }
    }

    pub const fn from_byte(byte: u8) -> Option<BlockKind> {
        match byte {
            0 => Some(BlockKind::Normal),
            1 => Some(BlockKind::Cold),
            2 => Some(BlockKind::Cleanup),
            3 => Some(BlockKind::Catch),
            4 => Some(BlockKind::Terminate),
            _ => None,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            BlockKind::Normal => "normal",
            BlockKind::Cold => "cold",
            BlockKind::Cleanup => "cleanup",
            BlockKind::Catch => "catch",
            BlockKind::Terminate => "terminate",
        }
    }

    /// Whether an unwind edge leads here.
    pub const fn is_landing(self) -> bool {
        matches!(self, BlockKind::Cleanup | BlockKind::Catch | BlockKind::Terminate)
    }
}

blaze_format::record! {
    /// What a function is besides its columns.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
    pub struct Head: 1 {
        /// The target's pointer width in bits, 32 or 64: the width of `ptr_addr`'s integer.
        pub ptr_bits: u32,
        /// The function's own signature, a row of `sigs`.
        pub sig: u32,
        /// Its attributes ([`FnAttrs`]).
        pub attrs: u32,
    }
}

/// A function's attributes, as rustc gives LLVM them: `-> !`, nounwind (panic=abort, an
/// `extern "C"` without `-unwind`), `#[cold]`, `#[inline]`'s three forms, `#[optimize]`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
#[repr(transparent)]
pub struct FnAttrs(pub u32);

/// `#[inline]`, as a function attribute: a hint (`inlinehint`), `always`, `never`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum Inline {
    None = 0,
    Hint = 1,
    Always = 2,
    Never = 3,
}

impl FnAttrs {
    pub const NORETURN: u32 = 1 << 0;
    pub const NOUNWIND: u32 = 1 << 1;
    pub const COLD: u32 = 1 << 2;
    /// Bits 3..5: an [`Inline`].
    pub const INLINE_SHIFT: u32 = 3;
    pub const OPT_SIZE: u32 = 1 << 5;
    pub const OPT_NONE: u32 = 1 << 6;
    /// `#[unsafe(naked)]`: no compiler-generated prologue, epilogue, or parameter copies.
    pub const NAKED: u32 = 1 << 7;
    /// GPU function requiring convergent (uniform) control flow at every call site (`gpu_convergent`).
    pub const GPU_CONVERGENT: u32 = 1 << 8;
    /// Verified `#[blaze::pure]` / `pure fn` (`PureProof`, Rule 74): `EffectSet::PURE`, zero
    /// mutable statics, zero capabilities, zero `asm!`, total and referentially transparent.
    pub const PURE: u32 = 1 << 9;
    pub const ALL: u32 = (1 << 10) - 1;

    /// The single-bit attributes, by their text names.
    pub const NAMED: [(u32, &'static str); 8] = [
        (FnAttrs::NORETURN, "noreturn"),
        (FnAttrs::NOUNWIND, "nounwind"),
        (FnAttrs::COLD, "cold"),
        (FnAttrs::OPT_SIZE, "optsize"),
        (FnAttrs::OPT_NONE, "optnone"),
        (FnAttrs::NAKED, "naked"),
        (FnAttrs::GPU_CONVERGENT, "gpu_convergent"),
        (FnAttrs::PURE, "pure"),
    ];

    #[inline]
    pub const fn is_pure(self) -> bool {
        (self.0 & FnAttrs::PURE) != 0
    }

    #[inline]
    pub const fn with_pure(self) -> FnAttrs {
        FnAttrs(self.0 | FnAttrs::PURE)
    }

    pub const fn inline(self) -> Inline {
        match (self.0 >> FnAttrs::INLINE_SHIFT) & 0x3 {
            1 => Inline::Hint,
            2 => Inline::Always,
            3 => Inline::Never,
            _ => Inline::None,
        }
    }

    pub const fn with_inline(self, inline: Inline) -> FnAttrs {
        let bits = u32::from_le_bytes([inline.to_byte(), 0, 0, 0]);
        FnAttrs((self.0 & !(0x3 << FnAttrs::INLINE_SHIFT)) | (bits << FnAttrs::INLINE_SHIFT))
    }
}

impl Inline {
    pub(crate) const fn to_byte(self) -> u8 {
        match self {
            Self::None => 0,
            Self::Hint => 1,
            Self::Always => 2,
            Self::Never => 3,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Inline::None => "",
            Inline::Hint => "inlinehint",
            Inline::Always => "alwaysinline",
            Inline::Never => "noinline",
        }
    }
}

blaze_format::record! {
    /// A compound type's members: `compound_tys[first..first + len]`.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
    pub struct CompoundRec: 1 {
        pub first: u32,
        pub len: u32,
    }
}

/// A calling convention. A Rust-ABI function uses its target's C convention over its lowered
/// signature, so stencil code, LLVM code and C call each other with no adapter.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum Conv {
    /// The target's C convention: System V, Win64, AAPCS64 or Apple's.
    C,
    /// `extern "sysv64"`.
    SysV64,
    /// `extern "win64"`.
    Win64,
    /// `extern "aapcs"`.
    Aapcs,
    /// `extern "rust-cold"`: LLVM's `preserve_mostcc`.
    PreserveMost,
    /// Return an optional integer or pointer in X0/RAX and a final i1 in carry
    /// (clear on Ok, set on Err). A void Ok leaves only the i1. Lower large
    /// errors through an ordinary caller-provided pointer, written only on Err.
    /// Arguments use AAPCS64 or SysV64. See [`Sig::is_blaze_result`].
    BlazeResult = 5,
    /// GPU vertex shader entry point (`gpu_vertex`).
    GpuVertex = 6,
    /// GPU fragment shader entry point (`gpu_fragment`).
    GpuFragment = 7,
    /// GPU compute kernel entry point (`gpu_kernel`).
    GpuKernel = 8,
    /// GPU device helper function (`gpu_device`).
    GpuDevice = 9,
}

impl Conv {
    pub const ALL: [Conv; 10] = [
        Conv::C,
        Conv::SysV64,
        Conv::Win64,
        Conv::Aapcs,
        Conv::PreserveMost,
        Conv::BlazeResult,
        Conv::GpuVertex,
        Conv::GpuFragment,
        Conv::GpuKernel,
        Conv::GpuDevice,
    ];

    #[inline]
    pub(crate) const fn to_byte(self) -> u8 {
        match self {
            Conv::C => 0,
            Conv::SysV64 => 1,
            Conv::Win64 => 2,
            Conv::Aapcs => 3,
            Conv::PreserveMost => 4,
            Conv::BlazeResult => 5,
            Conv::GpuVertex => 6,
            Conv::GpuFragment => 7,
            Conv::GpuKernel => 8,
            Conv::GpuDevice => 9,
        }
    }

    pub const fn from_byte(byte: u8) -> Option<Conv> {
        match byte {
            0 => Some(Conv::C),
            1 => Some(Conv::SysV64),
            2 => Some(Conv::Win64),
            3 => Some(Conv::Aapcs),
            4 => Some(Conv::PreserveMost),
            5 => Some(Conv::BlazeResult),
            6 => Some(Conv::GpuVertex),
            7 => Some(Conv::GpuFragment),
            8 => Some(Conv::GpuKernel),
            9 => Some(Conv::GpuDevice),
            _ => None,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Conv::C => "c",
            Conv::SysV64 => "sysv64",
            Conv::Win64 => "win64",
            Conv::Aapcs => "aapcs",
            Conv::PreserveMost => "preserve_most",
            Conv::BlazeResult => "blaze_result",
            Conv::GpuVertex => "gpu_vertex",
            Conv::GpuFragment => "gpu_fragment",
            Conv::GpuKernel => "gpu_kernel",
            Conv::GpuDevice => "gpu_device",
        }
    }

    pub fn from_name(name: &str) -> Option<Conv> {
        Conv::ALL.into_iter().find(|it| it.name() == name)
    }

    /// Whether this calling convention targets GPU device execution.
    pub const fn is_gpu(self) -> bool {
        matches!(self, Conv::GpuVertex | Conv::GpuFragment | Conv::GpuKernel | Conv::GpuDevice)
    }
}

blaze_format::record! {
    /// A lowered signature: `sig_params[first..first + params]` its parameters, then
    /// `rets` returns after them.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
    pub struct SigRec: 1 {
        pub first: u32,
        pub params: u16,
        pub rets: u16,
        /// A [`Conv`].
        pub conv: u8,
        /// [`SigRec::VARIADIC`].
        pub bits: u8,
        pub pad: [u8; 2],
    }
}

impl SigRec {
    /// C's `...`: the call passes more arguments than the parameters.
    pub const VARIADIC: u8 = 1 << 0;
}

/// How an integer parameter or return is widened to its register.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum Ext {
    None,
    Zext,
    Sext,
}

impl Ext {
    pub const ALL: [Ext; 3] = [Ext::None, Ext::Zext, Ext::Sext];

    #[inline]
    pub(crate) const fn to_byte(self) -> u8 {
        match self {
            Ext::None => 0,
            Ext::Zext => 1,
            Ext::Sext => 2,
        }
    }

    pub const fn from_byte(byte: u8) -> Option<Ext> {
        match byte {
            0 => Some(Ext::None),
            1 => Some(Ext::Zext),
            2 => Some(Ext::Sext),
            _ => None,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Ext::None => "",
            Ext::Zext => "zext",
            Ext::Sext => "sext",
        }
    }
}

/// How a parameter is passed.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum ParamKind {
    /// In its type's registers, or on the stack past them.
    Value,
    /// The pointer to where the return goes (`PassMode::Indirect` for a return): `sret`.
    Sret,
    /// A C aggregate copied onto the stack (`PassMode::OnStack`): `byval(size, align)`.
    Byval,
}

impl ParamKind {
    pub const ALL: [ParamKind; 3] = [ParamKind::Value, ParamKind::Sret, ParamKind::Byval];

    #[inline]
    pub(crate) const fn to_byte(self) -> u8 {
        match self {
            ParamKind::Value => 0,
            ParamKind::Sret => 1,
            ParamKind::Byval => 2,
        }
    }

    pub const fn from_byte(byte: u8) -> Option<ParamKind> {
        match byte {
            0 => Some(ParamKind::Value),
            1 => Some(ParamKind::Sret),
            2 => Some(ParamKind::Byval),
            _ => None,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            ParamKind::Value => "",
            ParamKind::Sret => "sret",
            ParamKind::Byval => "byval",
        }
    }
}

blaze_format::record! {
    /// A parameter or return of a signature.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
    pub struct ParamRec: 1 {
        /// 0, or 1 + its row of `param_facts`.
        pub facts: u32,
        pub ty: u16,
        /// An [`Ext`].
        pub ext: u8,
        /// A [`ParamKind`].
        pub kind: u8,
    }
}

blaze_format::record! {
    /// What rustc tells LLVM of a parameter or return (`arg_attrs_for_rust_scalar`,
    /// `rustc_codegen_llvm::abi`), each a promise.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
    pub struct ParamFactsRec: 1 {
        /// `dereferenceable(n)` (`dereferenceable_or_null(n)` with [`ParamFactsRec::DEREF_OR_NULL`]);
        /// 0 for none.
        pub deref: u64,
        /// The pointee's size of a `byval` or `sret` parameter, 0 for another.
        pub size: u32,
        /// 0, or 1 + a row of `ranges`: the scalar's valid range (`range`).
        pub range: u32,
        /// The log2 of the pointee's alignment (`align`), 0 for none: a `byval`'s stack
        /// alignment, a reference's or an `sret`'s pointee's.
        pub align: u8,
        pub bits: u8,
        pub pad: [u8; 6],
    }
}

impl ParamFactsRec {
    pub const NONNULL: u8 = 1 << 0;
    pub const NOALIAS: u8 = 1 << 1;
    pub const READONLY: u8 = 1 << 2;
    pub const NOUNDEF: u8 = 1 << 3;
    pub const CAPTURES_NONE: u8 = 1 << 4;
    pub const DEREF_OR_NULL: u8 = 1 << 5;
    pub const WRITABLE: u8 = 1 << 6;
    pub const DEAD_ON_UNWIND: u8 = 1 << 7;

    pub const NAMED: [(u8, &'static str); 8] = [
        (ParamFactsRec::NONNULL, "nonnull"),
        (ParamFactsRec::NOALIAS, "noalias"),
        (ParamFactsRec::READONLY, "readonly"),
        (ParamFactsRec::NOUNDEF, "noundef"),
        (ParamFactsRec::CAPTURES_NONE, "captures_none"),
        (ParamFactsRec::DEREF_OR_NULL, "deref_or_null"),
        (ParamFactsRec::WRITABLE, "writable"),
        (ParamFactsRec::DEAD_ON_UNWIND, "dead_on_unwind"),
    ];
}

blaze_format::record! {
    /// What a load, store, atomic or bulk memory operation is told of its memory
    /// (`rustc_codegen_llvm`'s load metadata and access alignment), each a promise: a row of
    /// `mem_attrs`, named by the instruction's `attrs` word. An access with none is of
    /// alignment 1 and claims nothing.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
    pub struct MemAttrsRec: 1 {
        /// 0, or 1 + a row of `ranges`: the loaded scalar's valid range (`!range`).
        pub range: u32,
        /// The log2 of the access's alignment (`align n`); for a `memcpy`/`memmove`, the
        /// destination's.
        pub align: u8,
        /// The log2 of a `memcpy`/`memmove`'s source alignment, 0 for another operation.
        pub src_align: u8,
        /// The log2 of a loaded pointer's pointee alignment (`!align`), 0 for none.
        pub pointee_align: u8,
        pub bits: u8,
    }
}

impl MemAttrsRec {
    /// A loaded pointer is not null (`!nonnull`).
    pub const NONNULL: u8 = 1 << 0;
    /// The loaded bytes are initialized (`!noundef`).
    pub const NOUNDEF: u8 = 1 << 1;
    /// The memory never changes while it is reachable (a vtable slot: `!invariant.load`).
    pub const INVARIANT: u8 = 1 << 2;

    pub const NAMED: [(u8, &'static str); 3] = [
        (MemAttrsRec::NONNULL, "nonnull"),
        (MemAttrsRec::NOUNDEF, "noundef"),
        (MemAttrsRec::INVARIANT, "invariant"),
    ];
}

blaze_format::record! {
    /// A scalar's valid range, as rustc's `WrappingRange`: `start..=end`, wrapping past the
    /// type's maximum when `start > end`, in the type's width.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
    pub struct RangeRec: 1 {
        pub start: u128,
        pub end: u128,
    }
}

/// What a row of `refs` refers to.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum RefKind {
    /// A function, by its place in the instance's references (`Described::refs`).
    Func,
    /// A static, by place.
    Static,
    /// A thread-local, by place.
    Tls,
    /// The function's own data (a constant, a `file!()` text, a panic location): `place` is
    /// its row of `datas`.
    Data,
    /// A vtable (docs/plan/design/codegen.md, "Trait objects"), by place: the builder's
        /// `Built::vtables` names the (concrete type, principal trait) record at each place. Its
    /// address is a relocation, like a static's.
    Vtable,
}

impl RefKind {
    pub(crate) const fn to_word(self) -> u32 {
        match self {
            Self::Func => 0,
            Self::Static => 1,
            Self::Tls => 2,
            Self::Data => 3,
            Self::Vtable => 4,
        }
    }

    pub const ALL: [RefKind; 5] = [RefKind::Func, RefKind::Static, RefKind::Tls, RefKind::Data, RefKind::Vtable];

    pub const fn from_word(word: u32) -> Option<RefKind> {
        match word {
            0 => Some(RefKind::Func),
            1 => Some(RefKind::Static),
            2 => Some(RefKind::Tls),
            3 => Some(RefKind::Data),
            4 => Some(RefKind::Vtable),
            _ => None,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            RefKind::Func => "func",
            RefKind::Static => "static",
            RefKind::Tls => "tls",
            RefKind::Data => "data",
            RefKind::Vtable => "vtable",
        }
    }

    pub fn from_name(name: &str) -> Option<RefKind> {
        RefKind::ALL.into_iter().find(|it| it.name() == name)
    }
}

blaze_format::record! {
    /// Something the function refers to, by place, never by identity: two instances whose
    /// code differs only in what they call are equal LIR.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
    pub struct RefRec: 1 {
        pub place: u32,
        /// A [`RefKind`].
        pub kind: u32,
    }
}

blaze_format::record! {
    /// Data of the function's own, by content: `data_bytes[bytes_first..][..bytes_len]`,
    /// aligned to `1 << align`, with `data_relocs[relocs_first..][..relocs_len]` the addresses
    /// in it and `data_positions[positions_first..][..positions_len]` the source positions.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
    pub struct DataRec: 1 {
        pub bytes_first: u32,
        pub bytes_len: u32,
        pub relocs_first: u32,
        pub relocs_len: u32,
        pub align: u32,
        pub positions_first: u32,
        pub positions_len: u32,
    }
}

/// Which number of a source position a [`DataPositionRec`] fills.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum PositionField {
    /// The line, from 1 (rustc's `Location::line`).
    Line,
    /// The column in chars, from 1 (rustc's `Location::column`).
    Col,
}

impl PositionField {
    pub(crate) const fn to_word(self) -> u32 {
        match self {
            Self::Line => 0,
            Self::Col => 1,
        }
    }

    pub const ALL: [PositionField; 2] = [PositionField::Line, PositionField::Col];

    pub const fn from_word(word: u32) -> Option<PositionField> {
        match word {
            0 => Some(PositionField::Line),
            1 => Some(PositionField::Col),
            _ => None,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            PositionField::Line => "line",
            PositionField::Col => "col",
        }
    }

    pub fn from_name(name: &str) -> Option<PositionField> {
        PositionField::ALL.into_iter().find(|it| it.name() == name)
    }
}

blaze_format::record! {
    /// A source position in data (rule 71: records hold item-relative positions): at byte
    /// `offset`, a little-endian `u32` that placement fills with the line or the column
    /// (`field`, a [`PositionField`]) of byte `site` of item `item`'s text, counted from the
    /// item's first byte. `item` is the item's key, 16 bytes little-endian. The bytes there hold
    /// 0 until placed, so the function's record does not change when the item moves in its
    /// file: only placement, which knows where the item is now, writes the number.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
    pub struct DataPositionRec: 1 {
        pub item: [u8; 16],
        pub offset: u32,
        pub site: u32,
        /// A [`PositionField`].
        pub field: u32,
    }
}

impl DataPositionRec {
    /// The item's key.
    pub fn item_key(&self) -> u128 {
        u128::from_le_bytes(self.item)
    }
}

blaze_format::record! {
    /// An address in data: at byte `offset`, the address of `refs[target]` plus `addend`.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
    pub struct DataRelocRec: 1 {
        pub addend: i64,
        pub offset: u32,
        pub target: u32,
    }
}

blaze_format::record! {
    /// A target intrinsic (`core::arch`'s `link_name = "llvm.*"`): its name in `names` and
    /// its signature, a row of `sigs`.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
    pub struct IntrinsicRec: 1 {
        pub name_first: u32,
        pub name_len: u32,
        pub sig: u32,
    }
}

/// What a stack slot holds.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum SlotKind {
    /// A temporary.
    Temp,
    /// A named local, which debug info tells of.
    Named,
    /// An argument passed on the stack, spilled.
    ArgSpill = 2,
    /// GPU workgroup / threadgroup shared memory slot (`Op::SlotAddr` yields `ptr(shared)`).
    WorkgroupShared = 3,
}

impl SlotKind {
    pub(crate) const fn to_byte(self) -> u8 {
        match self {
            Self::Temp => 0,
            Self::Named => 1,
            Self::ArgSpill => 2,
            Self::WorkgroupShared => 3,
        }
    }

    pub const ALL: [SlotKind; 4] = [
        SlotKind::Temp,
        SlotKind::Named,
        SlotKind::ArgSpill,
        SlotKind::WorkgroupShared,
    ];

    pub const fn from_byte(byte: u8) -> Option<SlotKind> {
        match byte {
            0 => Some(SlotKind::Temp),
            1 => Some(SlotKind::Named),
            2 => Some(SlotKind::ArgSpill),
            3 => Some(SlotKind::WorkgroupShared),
            _ => None,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            SlotKind::Temp => "temp",
            SlotKind::Named => "named",
            SlotKind::ArgSpill => "arg_spill",
            SlotKind::WorkgroupShared => "workgroup_shared",
        }
    }

    pub fn from_name(name: &str) -> Option<SlotKind> {
        SlotKind::ALL.into_iter().find(|it| it.name() == name)
    }
}

blaze_format::record! {
    /// A stack slot: `size` bytes aligned to `1 << align` (any power of two).
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
    pub struct SlotRec: 1 {
        pub size: u32,
        pub align: u8,
        /// A [`SlotKind`].
        pub kind: u8,
        pub pad: [u8; 2],
    }
}

blaze_format::record! {
    /// An `asm!` block: its template's pieces, its operands, its options and the ABIs it
    /// clobbers (`clobber_abi`, comma-separated in `asm_text`).
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
    pub struct AsmRec: 1 {
        pub pieces_first: u32,
        pub pieces_len: u32,
        pub operands_first: u32,
        pub operands_len: u32,
        pub options: u32,
        pub clobbers_first: u32,
        pub clobbers_len: u32,
    }
}

impl AsmRec {
    pub const PURE: u32 = 1 << 0;
    pub const NOMEM: u32 = 1 << 1;
    pub const READONLY: u32 = 1 << 2;
    pub const PRESERVES_FLAGS: u32 = 1 << 3;
    pub const NORETURN: u32 = 1 << 4;
    pub const NOSTACK: u32 = 1 << 5;
    pub const ATT_SYNTAX: u32 = 1 << 6;
    pub const RAW: u32 = 1 << 7;
    pub const MAY_UNWIND: u32 = 1 << 8;
    pub const NAKED: u32 = 1 << 9;

    pub const NAMED: [(u32, &'static str); 10] = [
        (AsmRec::PURE, "pure"),
        (AsmRec::NOMEM, "nomem"),
        (AsmRec::READONLY, "readonly"),
        (AsmRec::PRESERVES_FLAGS, "preserves_flags"),
        (AsmRec::NORETURN, "noreturn"),
        (AsmRec::NOSTACK, "nostack"),
        (AsmRec::ATT_SYNTAX, "att_syntax"),
        (AsmRec::RAW, "raw"),
        (AsmRec::MAY_UNWIND, "may_unwind"),
        (AsmRec::NAKED, "naked"),
    ];
}

blaze_format::record! {
    /// A piece of an `asm!` template: text (`kind` 0, `asm_text[a..][..b]`), or an operand
    /// (`kind` 1, operand `a` of the block, `b` its modifier character or 0).
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
    pub struct AsmPieceRec: 1 {
        pub kind: u32,
        pub a: u32,
        pub b: u32,
    }
}

impl AsmPieceRec {
    pub const TEXT: u32 = 0;
    pub const OPERAND: u32 = 1;
}

/// What an `asm!` operand is.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum AsmOperandKind {
    In,
    Out,
    InOut,
    LateOut,
    InLateOut,
    /// `sym`: `aux` is a row of `refs`.
    Sym,
    /// `label`: `aux` is its place among the `asm_br`'s labels.
    Label,
}

impl AsmOperandKind {
    pub(crate) const fn to_byte(self) -> u8 {
        match self {
            Self::In => 0,
            Self::Out => 1,
            Self::InOut => 2,
            Self::LateOut => 3,
            Self::InLateOut => 4,
            Self::Sym => 5,
            Self::Label => 6,
        }
    }

    pub const ALL: [AsmOperandKind; 7] = [
        AsmOperandKind::In,
        AsmOperandKind::Out,
        AsmOperandKind::InOut,
        AsmOperandKind::LateOut,
        AsmOperandKind::InLateOut,
        AsmOperandKind::Sym,
        AsmOperandKind::Label,
    ];

    pub const fn from_byte(byte: u8) -> Option<AsmOperandKind> {
        match byte {
            0 => Some(AsmOperandKind::In),
            1 => Some(AsmOperandKind::Out),
            2 => Some(AsmOperandKind::InOut),
            3 => Some(AsmOperandKind::LateOut),
            4 => Some(AsmOperandKind::InLateOut),
            5 => Some(AsmOperandKind::Sym),
            6 => Some(AsmOperandKind::Label),
            _ => None,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            AsmOperandKind::In => "in",
            AsmOperandKind::Out => "out",
            AsmOperandKind::InOut => "inout",
            AsmOperandKind::LateOut => "lateout",
            AsmOperandKind::InLateOut => "inlateout",
            AsmOperandKind::Sym => "sym",
            AsmOperandKind::Label => "label",
        }
    }

    pub fn from_name(name: &str) -> Option<AsmOperandKind> {
        AsmOperandKind::ALL.into_iter().find(|it| it.name() == name)
    }

    /// Whether the operand takes a value in: one of the `asm`'s arguments, in operand order.
    pub const fn takes(self) -> bool {
        matches!(self, AsmOperandKind::In | AsmOperandKind::InOut | AsmOperandKind::InLateOut)
    }

    /// Whether the operand gives a value out: a member of the `asm`'s result, in operand
    /// order.
    pub const fn gives(self) -> bool {
        matches!(
            self,
            AsmOperandKind::Out
                | AsmOperandKind::InOut
                | AsmOperandKind::LateOut
                | AsmOperandKind::InLateOut
        )
    }
}

blaze_format::record! {
    /// An `asm!` operand: its register or register class (`asm_text[reg_first..][..reg_len]`, empty
    /// for `sym` and `label`), and `aux` as its kind says.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
    pub struct AsmOperandRec: 1 {
        pub reg_first: u32,
        pub reg_len: u32,
        pub aux: u32,
        /// An [`AsmOperandKind`].
        pub kind: u8,
        /// 0 an explicit register (`"rax"`), 1 a class (`reg`).
        pub class: u8,
        pub pad: [u8; 2],
    }
}

blaze_format::record! {
    /// A named local, for debug info: today's `side::Variable`.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
    pub struct VarRec: 1 {
        /// Its binding, by index in the store of the body it is written in.
        pub binding: u32,
        /// Its slot, a row of `slots`.
        pub slot: u32,
        /// [`NONE`], or how far from the address the slot holds the local is.
        pub pointer: u32,
        /// [`NONE`] (all of the function, as a parameter's), or its row of `scope_parents`.
        pub scope: u32,
        /// 1 for a parameter, 0 otherwise.
        pub param: u32,
        /// Its type by content.
        pub ty: ContentId,
    }
}

blaze_format::record! {
    /// A body the MIR optimizer inlined into the function, inside `parent` (a row of
    /// `inlined`, [`NONE`] for the function's own), called at `call_site`.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    pub struct InlinedRec: 1 {
        pub parent: u32,
        pub call_site: SpanRef,
    }
}

/// A span's scope (`span_scopes`): of the scope of the code before it, of none, or of a row
/// of `scope_parents`.
pub const SCOPE_BEFORE: u32 = 0;
pub const SCOPE_OUTSIDE: u32 = 1;
/// `span_scopes`' word for scope row `n` is `SCOPE_IN + n`.
pub const SCOPE_IN: u32 = 2;

/// A LIR function, its columns in the allocator `A`.
#[derive(Clone, Debug)]
pub struct Func<A: Allocator = Global> {
    pub head: Head,
    /// Per instruction: its [`Op`].
    pub ops: Vec<u8, A>,
    /// Per instruction: its [`crate::Flags`].
    pub flags: Vec<u8, A>,
    /// Per instruction: its result's [`Ty`], [`Ty::NONE`] for none.
    pub tys: Vec<u16, A>,
    /// Per instruction: its one word, as [`Op::info`]'s layout says.
    pub data: Vec<u32, A>,
    /// Operand lists, wide immediates, block targets with their arguments.
    pub extra: Vec<u32, A>,
    /// Per instruction, cold: 0, or 1 + its row of `mem_attrs`.
    pub attrs: Vec<u32, A>,
    /// Per instruction, cold: 0, or 1 + its row of `spans`.
    pub locs: Vec<u32, A>,
    /// Per block, in layout order: its first instruction.
    pub block_starts: Vec<u32, A>,
    /// Per block: its [`BlockKind`].
    pub block_kinds: Vec<u8, A>,
    /// The compound types' members, [`CompoundRec`] rows over `compound_tys`.
    pub compounds: Vec<CompoundRec, A>,
    pub compound_tys: Vec<u16, A>,
    /// Signatures: the function's own and every callee's.
    pub sigs: Vec<SigRec, A>,
    pub sig_params: Vec<ParamRec, A>,
    pub param_facts: Vec<ParamFactsRec, A>,
    /// Memory attributes, named by `attrs`.
    pub mem_attrs: Vec<MemAttrsRec, A>,
    /// Valid ranges, named by memory attributes and parameter facts.
    pub ranges: Vec<RangeRec, A>,
    /// What the function refers to.
    pub refs: Vec<RefRec, A>,
    /// The function's own data.
    pub datas: Vec<DataRec, A>,
    pub data_bytes: Vec<u8, A>,
    pub data_relocs: Vec<DataRelocRec, A>,
    pub data_positions: Vec<DataPositionRec, A>,
    /// Target intrinsics.
    pub intrinsics: Vec<IntrinsicRec, A>,
    /// Stack slots.
    pub slots: Vec<SlotRec, A>,
    /// `asm!` blocks.
    pub asms: Vec<AsmRec, A>,
    pub asm_pieces: Vec<AsmPieceRec, A>,
    pub asm_operands: Vec<AsmOperandRec, A>,
    /// The intrinsics' names, in row order.
    pub names: Vec<u8, A>,
    /// The asm blocks' text (template pieces, registers, clobbers), in row order.
    pub asm_text: Vec<u8, A>,
    /// The span table `locs` names: position-free spans.
    pub spans: Vec<SpanRef, A>,
    /// Empty, or per span its scope (`SCOPE_*`).
    pub span_scopes: Vec<u32, A>,
    /// Empty, or per span the innermost row of `inlined` its code is of, [`NONE`] for
    /// the function's own.
    pub span_inlined: Vec<u32, A>,
    /// Named locals.
    pub variables: Vec<VarRec, A>,
    /// Per scope, the scope it is inside of ([`NONE`] for none), which comes before it.
    pub scope_parents: Vec<u32, A>,
    /// Inlined bodies.
    pub inlined: Vec<InlinedRec, A>,
    /// The function's target features (`#[target_feature]`), as LLVM's
    /// `"target-features"`: `+avx2,+fma`.
    pub features: Vec<u8, A>,
}

/// A LIR function's columns, borrowed: of a [`Func`] ([`Func::view`]) or of a record
/// read in place ([`crate::persist::read`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct View<'a> {
    pub head: Head,
    /// Per instruction: its [`Op`].
    pub ops: &'a [u8],
    /// Per instruction: its [`crate::Flags`].
    pub flags: &'a [u8],
    /// Per instruction: its result's [`Ty`], [`Ty::NONE`] for none.
    pub tys: &'a [u16],
    /// Per instruction: its one word, as [`Op::info`]'s layout says.
    pub data: &'a [u32],
    /// Operand lists, wide immediates, block targets with their arguments.
    pub extra: &'a [u32],
    /// Per instruction, cold: 0, or 1 + its row of `mem_attrs`.
    pub attrs: &'a [u32],
    /// Per instruction, cold: 0, or 1 + its row of `spans`.
    pub locs: &'a [u32],
    /// Per block, in layout order: its first instruction.
    pub block_starts: &'a [u32],
    /// Per block: its [`BlockKind`].
    pub block_kinds: &'a [u8],
    /// The compound types' members, [`CompoundRec`] rows over `compound_tys`.
    pub compounds: &'a [CompoundRec],
    pub compound_tys: &'a [u16],
    /// Signatures: the function's own and every callee's.
    pub sigs: &'a [SigRec],
    pub sig_params: &'a [ParamRec],
    pub param_facts: &'a [ParamFactsRec],
    /// Memory attributes, named by `attrs`.
    pub mem_attrs: &'a [MemAttrsRec],
    /// Valid ranges, named by memory attributes and parameter facts.
    pub ranges: &'a [RangeRec],
    /// What the function refers to.
    pub refs: &'a [RefRec],
    /// The function's own data.
    pub datas: &'a [DataRec],
    pub data_bytes: &'a [u8],
    pub data_relocs: &'a [DataRelocRec],
    pub data_positions: &'a [DataPositionRec],
    /// Target intrinsics.
    pub intrinsics: &'a [IntrinsicRec],
    /// Stack slots.
    pub slots: &'a [SlotRec],
    /// `asm!` blocks.
    pub asms: &'a [AsmRec],
    pub asm_pieces: &'a [AsmPieceRec],
    pub asm_operands: &'a [AsmOperandRec],
    /// The intrinsics' names, in row order.
    pub names: &'a [u8],
    /// The asm blocks' text (template pieces, registers, clobbers), in row order.
    pub asm_text: &'a [u8],
    /// The span table `locs` names: position-free spans.
    pub spans: &'a [SpanRef],
    /// Empty, or per span its scope (`SCOPE_*`).
    pub span_scopes: &'a [u32],
    /// Empty, or per span the innermost row of `inlined` its code is of, [`NONE`] for
    /// the function's own.
    pub span_inlined: &'a [u32],
    /// Named locals.
    pub variables: &'a [VarRec],
    /// Per scope, the scope it is inside of ([`NONE`] for none), which comes before it.
    pub scope_parents: &'a [u32],
    /// Inlined bodies.
    pub inlined: &'a [InlinedRec],
    /// The function's target features (`#[target_feature]`), as LLVM's
    /// `"target-features"`: `+avx2,+fma`.
    pub features: &'a [u8],
}

impl<A: Allocator + Clone> Func<A> {
    /// An empty function in `alloc`.
    pub fn new_in(head: Head, alloc: A) -> Func<A> {
        Func {
            head,
            ops: Vec::new_in(alloc.clone()),
            flags: Vec::new_in(alloc.clone()),
            tys: Vec::new_in(alloc.clone()),
            data: Vec::new_in(alloc.clone()),
            extra: Vec::new_in(alloc.clone()),
            attrs: Vec::new_in(alloc.clone()),
            locs: Vec::new_in(alloc.clone()),
            block_starts: Vec::new_in(alloc.clone()),
            block_kinds: Vec::new_in(alloc.clone()),
            compounds: Vec::new_in(alloc.clone()),
            compound_tys: Vec::new_in(alloc.clone()),
            sigs: Vec::new_in(alloc.clone()),
            sig_params: Vec::new_in(alloc.clone()),
            param_facts: Vec::new_in(alloc.clone()),
            mem_attrs: Vec::new_in(alloc.clone()),
            ranges: Vec::new_in(alloc.clone()),
            refs: Vec::new_in(alloc.clone()),
            datas: Vec::new_in(alloc.clone()),
            data_bytes: Vec::new_in(alloc.clone()),
            data_relocs: Vec::new_in(alloc.clone()),
            data_positions: Vec::new_in(alloc.clone()),
            intrinsics: Vec::new_in(alloc.clone()),
            slots: Vec::new_in(alloc.clone()),
            asms: Vec::new_in(alloc.clone()),
            asm_pieces: Vec::new_in(alloc.clone()),
            asm_operands: Vec::new_in(alloc.clone()),
            names: Vec::new_in(alloc.clone()),
            asm_text: Vec::new_in(alloc.clone()),
            spans: Vec::new_in(alloc.clone()),
            span_scopes: Vec::new_in(alloc.clone()),
            span_inlined: Vec::new_in(alloc.clone()),
            variables: Vec::new_in(alloc.clone()),
            scope_parents: Vec::new_in(alloc.clone()),
            inlined: Vec::new_in(alloc.clone()),
            features: Vec::new_in(alloc.clone()),
        }
    }
}

impl<A: Allocator> Func<A> {
    pub fn view(&self) -> View<'_> {
        View {
            head: self.head,
            ops: &self.ops,
            flags: &self.flags,
            tys: &self.tys,
            data: &self.data,
            extra: &self.extra,
            attrs: &self.attrs,
            locs: &self.locs,
            block_starts: &self.block_starts,
            block_kinds: &self.block_kinds,
            compounds: &self.compounds,
            compound_tys: &self.compound_tys,
            sigs: &self.sigs,
            sig_params: &self.sig_params,
            param_facts: &self.param_facts,
            mem_attrs: &self.mem_attrs,
            ranges: &self.ranges,
            refs: &self.refs,
            datas: &self.datas,
            data_bytes: &self.data_bytes,
            data_relocs: &self.data_relocs,
            data_positions: &self.data_positions,
            intrinsics: &self.intrinsics,
            slots: &self.slots,
            asms: &self.asms,
            asm_pieces: &self.asm_pieces,
            asm_operands: &self.asm_operands,
            names: &self.names,
            asm_text: &self.asm_text,
            spans: &self.spans,
            span_scopes: &self.span_scopes,
            span_inlined: &self.span_inlined,
            variables: &self.variables,
            scope_parents: &self.scope_parents,
            inlined: &self.inlined,
            features: &self.features,
        }
    }

    /// The allocator holding this function's columns.
    pub fn allocator(&self) -> &A {
        self.ops.allocator()
    }
}

impl<'a> View<'a> {
    /// Identity projection so callers holding a `View` (e.g. from `Builder::func()`)
    /// can call `.view()` uniformly with `Func::view()`.
    #[inline]
    pub const fn view(&self) -> View<'a> {
        *self
    }

    /// A copy of the columns in `alloc`.
    pub fn to_func_in<A: Allocator + Clone>(&self, alloc: A) -> Func<A> {
        let mut func = Func::new_in(self.head, alloc);
        func.ops.extend_from_slice(self.ops);
        func.flags.extend_from_slice(self.flags);
        func.tys.extend_from_slice(self.tys);
        func.data.extend_from_slice(self.data);
        func.extra.extend_from_slice(self.extra);
        func.attrs.extend_from_slice(self.attrs);
        func.locs.extend_from_slice(self.locs);
        func.block_starts.extend_from_slice(self.block_starts);
        func.block_kinds.extend_from_slice(self.block_kinds);
        func.compounds.extend_from_slice(self.compounds);
        func.compound_tys.extend_from_slice(self.compound_tys);
        func.sigs.extend_from_slice(self.sigs);
        func.sig_params.extend_from_slice(self.sig_params);
        func.param_facts.extend_from_slice(self.param_facts);
        func.mem_attrs.extend_from_slice(self.mem_attrs);
        func.ranges.extend_from_slice(self.ranges);
        func.refs.extend_from_slice(self.refs);
        func.datas.extend_from_slice(self.datas);
        func.data_bytes.extend_from_slice(self.data_bytes);
        func.data_relocs.extend_from_slice(self.data_relocs);
        func.data_positions.extend_from_slice(self.data_positions);
        func.intrinsics.extend_from_slice(self.intrinsics);
        func.slots.extend_from_slice(self.slots);
        func.asms.extend_from_slice(self.asms);
        func.asm_pieces.extend_from_slice(self.asm_pieces);
        func.asm_operands.extend_from_slice(self.asm_operands);
        func.names.extend_from_slice(self.names);
        func.asm_text.extend_from_slice(self.asm_text);
        func.spans.extend_from_slice(self.spans);
        func.span_scopes.extend_from_slice(self.span_scopes);
        func.span_inlined.extend_from_slice(self.span_inlined);
        func.variables.extend_from_slice(self.variables);
        func.scope_parents.extend_from_slice(self.scope_parents);
        func.inlined.extend_from_slice(self.inlined);
        func.features.extend_from_slice(self.features);
        func
    }

    /// The columns' names and lengths, in record order: what a reader of the record
    /// checks the lengths of, and what a size report prints.
    pub fn lengths(&self) -> [(&'static str, usize); COLUMNS] {
        [
            ("ops", self.ops.len()),
            ("flags", self.flags.len()),
            ("tys", self.tys.len()),
            ("data", self.data.len()),
            ("extra", self.extra.len()),
            ("attrs", self.attrs.len()),
            ("locs", self.locs.len()),
            ("block_starts", self.block_starts.len()),
            ("block_kinds", self.block_kinds.len()),
            ("compounds", self.compounds.len()),
            ("compound_tys", self.compound_tys.len()),
            ("sigs", self.sigs.len()),
            ("sig_params", self.sig_params.len()),
            ("param_facts", self.param_facts.len()),
            ("mem_attrs", self.mem_attrs.len()),
            ("ranges", self.ranges.len()),
            ("refs", self.refs.len()),
            ("datas", self.datas.len()),
            ("data_bytes", self.data_bytes.len()),
            ("data_relocs", self.data_relocs.len()),
            ("data_positions", self.data_positions.len()),
            ("intrinsics", self.intrinsics.len()),
            ("slots", self.slots.len()),
            ("asms", self.asms.len()),
            ("asm_pieces", self.asm_pieces.len()),
            ("asm_operands", self.asm_operands.len()),
            ("names", self.names.len()),
            ("asm_text", self.asm_text.len()),
            ("spans", self.spans.len()),
            ("span_scopes", self.span_scopes.len()),
            ("span_inlined", self.span_inlined.len()),
            ("variables", self.variables.len()),
            ("scope_parents", self.scope_parents.len()),
            ("inlined", self.inlined.len()),
            ("features", self.features.len()),
        ]
    }
}

/// How many columns a function has.
pub const COLUMNS: usize = 35;

/// Shared LIR function metadata tables (signatures, stack slots, references, data,
/// compound types, intrinsics, asm blocks, spans, debug locals), split from the
/// per-instruction/block op columns so stateful [`crate::builder::LirSink`] consumers
/// can lower instructions on the fly with zero op-column allocations.
#[derive(Clone, Debug)]
pub struct LirTables<A: Allocator = Global> {
    pub head: Head,
    /// The compound types' members, [`CompoundRec`] rows over `compound_tys`.
    pub compounds: Vec<CompoundRec, A>,
    pub compound_tys: Vec<u16, A>,
    /// Signatures: the function's own and every callee's.
    pub sigs: Vec<SigRec, A>,
    pub sig_params: Vec<ParamRec, A>,
    pub param_facts: Vec<ParamFactsRec, A>,
    /// Memory attributes, named by `attrs`.
    pub mem_attrs: Vec<MemAttrsRec, A>,
    /// Valid ranges, named by memory attributes and parameter facts.
    pub ranges: Vec<RangeRec, A>,
    /// What the function refers to.
    pub refs: Vec<RefRec, A>,
    /// The function's own data.
    pub datas: Vec<DataRec, A>,
    pub data_bytes: Vec<u8, A>,
    pub data_relocs: Vec<DataRelocRec, A>,
    pub data_positions: Vec<DataPositionRec, A>,
    /// Target intrinsics.
    pub intrinsics: Vec<IntrinsicRec, A>,
    /// Stack slots.
    pub slots: Vec<SlotRec, A>,
    /// `asm!` blocks.
    pub asms: Vec<AsmRec, A>,
    pub asm_pieces: Vec<AsmPieceRec, A>,
    pub asm_operands: Vec<AsmOperandRec, A>,
    /// The intrinsics' names, in row order.
    pub names: Vec<u8, A>,
    /// The asm blocks' text (template pieces, registers, clobbers), in row order.
    pub asm_text: Vec<u8, A>,
    /// The span table `locs` names: position-free spans.
    pub spans: Vec<SpanRef, A>,
    /// Empty, or per span its scope (`SCOPE_*`).
    pub span_scopes: Vec<u32, A>,
    /// Empty, or per span the innermost row of `inlined` its code is of, [`NONE`] for
    /// the function's own.
    pub span_inlined: Vec<u32, A>,
    /// Named locals.
    pub variables: Vec<VarRec, A>,
    /// Per scope, the scope it is inside of ([`NONE`] for none), which comes before it.
    pub scope_parents: Vec<u32, A>,
    /// Inlined bodies.
    pub inlined: Vec<InlinedRec, A>,
    /// The function's target features (`#[target_feature]`), as LLVM's
    /// `"target-features"`: `+avx2,+fma`.
    pub features: Vec<u8, A>,
}

/// Borrowed view of [`LirTables`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LirTablesView<'a> {
    pub head: Head,
    /// The compound types' members, [`CompoundRec`] rows over `compound_tys`.
    pub compounds: &'a [CompoundRec],
    pub compound_tys: &'a [u16],
    /// Signatures: the function's own and every callee's.
    pub sigs: &'a [SigRec],
    pub sig_params: &'a [ParamRec],
    pub param_facts: &'a [ParamFactsRec],
    /// Memory attributes, named by `attrs`.
    pub mem_attrs: &'a [MemAttrsRec],
    /// Valid ranges, named by memory attributes and parameter facts.
    pub ranges: &'a [RangeRec],
    /// What the function refers to.
    pub refs: &'a [RefRec],
    /// The function's own data.
    pub datas: &'a [DataRec],
    pub data_bytes: &'a [u8],
    pub data_relocs: &'a [DataRelocRec],
    pub data_positions: &'a [DataPositionRec],
    /// Target intrinsics.
    pub intrinsics: &'a [IntrinsicRec],
    /// Stack slots.
    pub slots: &'a [SlotRec],
    /// `asm!` blocks.
    pub asms: &'a [AsmRec],
    pub asm_pieces: &'a [AsmPieceRec],
    pub asm_operands: &'a [AsmOperandRec],
    /// The intrinsics' names, in row order.
    pub names: &'a [u8],
    /// The asm blocks' text (template pieces, registers, clobbers), in row order.
    pub asm_text: &'a [u8],
    /// The span table `locs` names: position-free spans.
    pub spans: &'a [SpanRef],
    /// Empty, or per span its scope (`SCOPE_*`).
    pub span_scopes: &'a [u32],
    /// Empty, or per span the innermost row of `inlined` its code is of, [`NONE`] for
    /// the function's own.
    pub span_inlined: &'a [u32],
    /// Named locals.
    pub variables: &'a [VarRec],
    /// Per scope, the scope it is inside of ([`NONE`] for none), which comes before it.
    pub scope_parents: &'a [u32],
    /// Inlined bodies.
    pub inlined: &'a [InlinedRec],
    /// The function's target features (`#[target_feature]`), as LLVM's
    /// `"target-features"`: `+avx2,+fma`.
    pub features: &'a [u8],
}

impl<A: Allocator + Clone> LirTables<A> {
    /// Empty metadata tables in `alloc` (zero allocations until rows are pushed).
    pub fn new_in(head: Head, alloc: A) -> LirTables<A> {
        LirTables {
            head,
            compounds: Vec::new_in(alloc.clone()),
            compound_tys: Vec::new_in(alloc.clone()),
            sigs: Vec::new_in(alloc.clone()),
            sig_params: Vec::new_in(alloc.clone()),
            param_facts: Vec::new_in(alloc.clone()),
            mem_attrs: Vec::new_in(alloc.clone()),
            ranges: Vec::new_in(alloc.clone()),
            refs: Vec::new_in(alloc.clone()),
            datas: Vec::new_in(alloc.clone()),
            data_bytes: Vec::new_in(alloc.clone()),
            data_relocs: Vec::new_in(alloc.clone()),
            data_positions: Vec::new_in(alloc.clone()),
            intrinsics: Vec::new_in(alloc.clone()),
            slots: Vec::new_in(alloc.clone()),
            asms: Vec::new_in(alloc.clone()),
            asm_pieces: Vec::new_in(alloc.clone()),
            asm_operands: Vec::new_in(alloc.clone()),
            names: Vec::new_in(alloc.clone()),
            asm_text: Vec::new_in(alloc.clone()),
            spans: Vec::new_in(alloc.clone()),
            span_scopes: Vec::new_in(alloc.clone()),
            span_inlined: Vec::new_in(alloc.clone()),
            variables: Vec::new_in(alloc.clone()),
            scope_parents: Vec::new_in(alloc.clone()),
            inlined: Vec::new_in(alloc.clone()),
            features: Vec::new_in(alloc.clone()),
        }
    }
}

impl<A: Allocator> LirTables<A> {
    pub fn view(&self) -> LirTablesView<'_> {
        LirTablesView {
            head: self.head,
            compounds: &self.compounds,
            compound_tys: &self.compound_tys,
            sigs: &self.sigs,
            sig_params: &self.sig_params,
            param_facts: &self.param_facts,
            mem_attrs: &self.mem_attrs,
            ranges: &self.ranges,
            refs: &self.refs,
            datas: &self.datas,
            data_bytes: &self.data_bytes,
            data_relocs: &self.data_relocs,
            data_positions: &self.data_positions,
            intrinsics: &self.intrinsics,
            slots: &self.slots,
            asms: &self.asms,
            asm_pieces: &self.asm_pieces,
            asm_operands: &self.asm_operands,
            names: &self.names,
            asm_text: &self.asm_text,
            spans: &self.spans,
            span_scopes: &self.span_scopes,
            span_inlined: &self.span_inlined,
            variables: &self.variables,
            scope_parents: &self.scope_parents,
            inlined: &self.inlined,
            features: &self.features,
        }
    }

    /// The allocator holding these tables.
    pub fn allocator(&self) -> &A {
        self.sigs.allocator()
    }
}

impl<'a> View<'a> {
    /// Borrows the metadata for an instruction sink without copying its tables.
    pub fn tables(&self) -> LirTablesView<'a> {
        LirTablesView {
            head: self.head,
            compounds: self.compounds,
            compound_tys: self.compound_tys,
            sigs: self.sigs,
            sig_params: self.sig_params,
            param_facts: self.param_facts,
            mem_attrs: self.mem_attrs,
            ranges: self.ranges,
            refs: self.refs,
            datas: self.datas,
            data_bytes: self.data_bytes,
            data_relocs: self.data_relocs,
            data_positions: self.data_positions,
            intrinsics: self.intrinsics,
            slots: self.slots,
            asms: self.asms,
            asm_pieces: self.asm_pieces,
            asm_operands: self.asm_operands,
            names: self.names,
            asm_text: self.asm_text,
            spans: self.spans,
            span_scopes: self.span_scopes,
            span_inlined: self.span_inlined,
            variables: self.variables,
            scope_parents: self.scope_parents,
            inlined: self.inlined,
            features: self.features,
        }
    }
}

impl<A: Allocator> Func<A> {
    /// Zero-copy assembly of a full [`Func<A>`] from [`LirTables<A>`] and the 9
    /// per-instruction/block op columns.
    #[expect(clippy::too_many_arguments, reason = "zero-copy assembly of the 9 columnar op vectors with LirTables")]
    pub(crate) fn from_parts(
        tables: LirTables<A>,
        ops: Vec<u8, A>,
        flags: Vec<u8, A>,
        tys: Vec<u16, A>,
        data: Vec<u32, A>,
        extra: Vec<u32, A>,
        attrs: Vec<u32, A>,
        locs: Vec<u32, A>,
        block_starts: Vec<u32, A>,
        block_kinds: Vec<u8, A>,
    ) -> Func<A> {
        Func {
            head: tables.head,
            ops,
            flags,
            tys,
            data,
            extra,
            attrs,
            locs,
            block_starts,
            block_kinds,
            compounds: tables.compounds,
            compound_tys: tables.compound_tys,
            sigs: tables.sigs,
            sig_params: tables.sig_params,
            param_facts: tables.param_facts,
            mem_attrs: tables.mem_attrs,
            ranges: tables.ranges,
            refs: tables.refs,
            datas: tables.datas,
            data_bytes: tables.data_bytes,
            data_relocs: tables.data_relocs,
            data_positions: tables.data_positions,
            intrinsics: tables.intrinsics,
            slots: tables.slots,
            asms: tables.asms,
            asm_pieces: tables.asm_pieces,
            asm_operands: tables.asm_operands,
            names: tables.names,
            asm_text: tables.asm_text,
            spans: tables.spans,
            span_scopes: tables.span_scopes,
            span_inlined: tables.span_inlined,
            variables: tables.variables,
            scope_parents: tables.scope_parents,
            inlined: tables.inlined,
            features: tables.features,
        }
    }
}

impl<'a> LirTablesView<'a> {
    /// Combines borrowed metadata tables with borrowed op/block columns into a [`View`].
    #[expect(clippy::too_many_arguments, reason = "zero-copy view construction from split LirTablesView and op slices")]
    pub fn with_ops(
        self,
        ops: &'a [u8],
        flags: &'a [u8],
        tys: &'a [u16],
        data: &'a [u32],
        extra: &'a [u32],
        attrs: &'a [u32],
        locs: &'a [u32],
        block_starts: &'a [u32],
        block_kinds: &'a [u8],
    ) -> View<'a> {
        View {
            head: self.head,
            ops,
            flags,
            tys,
            data,
            extra,
            attrs,
            locs,
            block_starts,
            block_kinds,
            compounds: self.compounds,
            compound_tys: self.compound_tys,
            sigs: self.sigs,
            sig_params: self.sig_params,
            param_facts: self.param_facts,
            mem_attrs: self.mem_attrs,
            ranges: self.ranges,
            refs: self.refs,
            datas: self.datas,
            data_bytes: self.data_bytes,
            data_relocs: self.data_relocs,
            data_positions: self.data_positions,
            intrinsics: self.intrinsics,
            slots: self.slots,
            asms: self.asms,
            asm_pieces: self.asm_pieces,
            asm_operands: self.asm_operands,
            names: self.names,
            asm_text: self.asm_text,
            spans: self.spans,
            span_scopes: self.span_scopes,
            span_inlined: self.span_inlined,
            variables: self.variables,
            scope_parents: self.scope_parents,
            inlined: self.inlined,
            features: self.features,
        }
    }
}

/// A column span is all or nothing, even if adding its two words would overflow.
pub(crate) fn try_column_slice<T>(column: &[T], first: u32, len: u32) -> Option<&[T]> {
    column.get(crate::index(first)..)?.get(..crate::index(len))
}

impl<'a> LirTablesView<'a> {
    /// Distinguish empty compounds from missing records and truncated spans.
    pub fn try_members(&self, ty: Ty) -> Option<&'a [u16]> {
        let rec = self.compounds.get(crate::index(ty.compound_row()?))?;
        try_column_slice(self.compound_tys, rec.first, rec.len)
    }

    /// The members of compound type `ty`.
    pub fn members(&self, ty: Ty) -> &'a [u16] {
        self.try_members(ty).unwrap_or(&[])
    }

    /// Decode both spans together. A short return list invalidates the signature too.
    pub fn try_sig(&self, sig: SigId) -> Option<Sig<'a>> {
        let rec = self.sigs.get(sig.index())?;
        Conv::from_byte(rec.conv)?;
        if rec.bits & !SigRec::VARIADIC != 0 || rec.pad != [0; 2] {
            return None;
        }
        let tail = self.sig_params.get(crate::index(rec.first)..)?;
        if tail.len() < usize::from(rec.params) {
            return None;
        }
        let (params, rest) = tail.split_at(usize::from(rec.params));
        let rets = rest.get(..usize::from(rec.rets))?;
        Some(Sig { conv: rec.conv, bits: rec.bits, params, rets })
    }

    pub fn sig(&self, sig: SigId) -> Sig<'a> {
        self.try_sig(sig).unwrap_or(Sig { conv: u8::MAX, bits: 0, params: &[], rets: &[] })
    }

    /// The facts of a parameter or return, if it has any.
    pub fn facts(&self, param: &ParamRec) -> Option<&'a ParamFactsRec> {
        self.param_facts.get(crate::index(param.facts.checked_sub(1)?))
    }

    /// Memory attributes for an `attrs` word (0 for none, else 1 + row).
    pub fn mem_attrs(&self, attrs_word: u32) -> Option<&'a MemAttrsRec> {
        attrs_word.checked_sub(1).and_then(|row| self.mem_attrs.get(crate::index(row)))
    }

    /// A range field (0, or 1 + a row).
    pub fn range(&self, field: u32) -> Option<&'a RangeRec> {
        field.checked_sub(1).and_then(|row| self.ranges.get(crate::index(row)))
    }

    pub fn try_reference(&self, id: RefId) -> Option<RefRec> {
        self.refs.get(id.index()).copied()
    }

    pub fn reference(&self, id: RefId) -> RefRec {
        self.try_reference(id).unwrap_or(RefRec { place: NONE, kind: NONE })
    }

    /// The bytes of data row `id`.
    pub fn try_data_bytes_of(&self, id: DataId) -> Option<&'a [u8]> {
        let rec = self.datas.get(id.index())?;
        try_column_slice(self.data_bytes, rec.bytes_first, rec.bytes_len)
    }

    pub fn data_bytes_of(&self, id: DataId) -> &'a [u8] {
        self.try_data_bytes_of(id).unwrap_or(&[])
    }

    /// The addresses in data row `id`.
    pub fn try_data_relocs_of(&self, id: DataId) -> Option<&'a [DataRelocRec]> {
        let rec = self.datas.get(id.index())?;
        try_column_slice(self.data_relocs, rec.relocs_first, rec.relocs_len)
    }

    pub fn data_relocs_of(&self, id: DataId) -> &'a [DataRelocRec] {
        self.try_data_relocs_of(id).unwrap_or(&[])
    }

    /// The source positions in data row `id`, by offset.
    pub fn try_data_positions_of(&self, id: DataId) -> Option<&'a [DataPositionRec]> {
        let rec = self.datas.get(id.index())?;
        try_column_slice(self.data_positions, rec.positions_first, rec.positions_len)
    }

    pub fn data_positions_of(&self, id: DataId) -> &'a [DataPositionRec] {
        self.try_data_positions_of(id).unwrap_or(&[])
    }

    pub fn try_intrinsic_name(&self, id: IntrinsicId) -> Option<&'a [u8]> {
        let rec = self.intrinsics.get(id.index())?;
        try_column_slice(self.names, rec.name_first, rec.name_len)
    }

    pub fn intrinsic_name(&self, id: IntrinsicId) -> &'a [u8] {
        self.try_intrinsic_name(id).unwrap_or(&[])
    }
}

/// The hot bytes per instruction: an op, flags, a type and one word. bottom.md section 13's budget.
const _: () = assert!(size_of::<crate::Op>() == 1);
const _: () = assert!(size_of::<Value>() == 4);
const _: () = assert!(size_of::<Block>() == 4);
const _: () = assert!(size_of::<crate::Op>() + size_of::<crate::Flags>() + size_of::<Ty>() + size_of::<u32>() == 8);
const _: () = assert!(size_of::<SigRec>() == 12);
const _: () = assert!(size_of::<ParamRec>() == 8);
const _: () = assert!(size_of::<MemAttrsRec>() == 8);
const _: () = assert!(size_of::<VarRec>() == 52);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::size_of::<View<'static>>() == 576);

/// A signature, read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Sig<'a> {
    pub conv: u8,
    pub bits: u8,
    pub params: &'a [ParamRec],
    pub rets: &'a [ParamRec],
}

impl<'a> Sig<'a> {
    /// The carry lane has no extension or register slot. Keeping this check
    /// shared prevents a malformed result from silently selecting the C ABI.
    pub fn is_blaze_result(self) -> bool {
        if Conv::from_byte(self.conv) != Some(Conv::BlazeResult) || self.bits != 0 {
            return false;
        }
        let Some((flag, values)) = self.rets.split_last() else { return false };
        Ty(flag.ty) == Ty::I1 && Ext::from_byte(flag.ext) == Some(Ext::None)
            && (values.is_empty() || matches!(values, [ok] if matches!(
                Ty(ok.ty), Ty::I1 | Ty::I8 | Ty::I16 | Ty::I32 | Ty::I64 | Ty::PTR
            )))
            && self.params.iter().chain(self.rets)
                .all(|p| ParamKind::from_byte(p.kind) == Some(ParamKind::Value))
    }

    /// Returns that participate in ordinary ABI placement, excluding carry.
    /// Pass the cached result of [`Self::is_blaze_result`] for this signature
    /// so return placement never walks the parameters again.
    pub fn register_returns(self, carry: bool) -> &'a [ParamRec] {
        match self.rets.split_last() {
            Some((_, values)) if carry => values,
            Some(_) | None => self.rets,
        }
    }
}

impl<'a> View<'a> {
    /// How many instructions (and so value numbers) the function has.
    pub fn len(&self) -> usize {
        self.ops.len()
    }

    pub fn is_empty(&self) -> bool {
        self.ops.is_empty()
    }

    /// Entry parameters can be rebound on each poll when the function suspends.
    pub fn has_suspend(&self) -> bool {
        self.ops.contains(&Op::Suspend.to_byte())
    }

    /// Check the opcode and any comparison or atomic operation tag. Other
    /// operands still require [structural verification](crate::verify::structure).
    pub fn checked_op(&self, inst: usize) -> Option<Op> {
        let op = Op::from_byte(*self.ops.get(inst)?)?;
        // Each of these layouts starts with the tag in extra.
        if matches!(op, Op::Icmp | Op::Fcmp | Op::AtomicRmw) {
            let words = self.extra.get(crate::index(*self.data.get(inst)?)..)?;
            let mut operands = Operands::from_words(words, self.tys, Ty::NONE);
            if op == Op::Icmp {
                operands.try_int_cond()?;
            } else if op == Op::Fcmp {
                operands.try_float_cond()?;
            } else {
                operands.try_rmw()?;
            }
        }
        Some(op)
    }

    /// A verified instruction's operation. Invalid reads project to a trap. Readers
    /// validating raw columns must use [Self::checked_op] to distinguish a real trap.
    pub fn op(&self, inst: usize) -> Op {
        self.checked_op(inst).unwrap_or(Op::Trap)
    }

    pub fn flags(&self, inst: usize) -> crate::Flags {
        crate::Flags(self.flags.get(inst).copied().unwrap_or(0))
    }

    /// The type of `value`, the result of its instruction.
    pub fn ty(&self, value: Value) -> Ty {
        self.tys.get(value.index()).copied().map_or(Ty::NONE, Ty)
    }

    /// Open a cursor after checking the opcode, type and start of the payload.
    /// Use the cursor's checked methods for individual fields.
    pub fn try_operands(&self, inst: usize) -> Option<Operands<'a>> {
        if self.tys.len() != self.len() {
            return None;
        }
        Operands::try_of(*self, inst)
    }

    /// Instruction `inst`'s operands, as its layout says.
    pub fn operands(&self, inst: usize) -> Operands<'a> {
        Operands::try_of(*self, inst).unwrap_or_else(|| Operands::from_words(&[], self.tys, Ty::NONE))
    }

    /// Visit value uses in order. On failure the visitor may have seen a prefix.
    pub fn try_each_value(&self, inst: usize, mut f: impl FnMut(u32)) -> Option<()> {
        use crate::op::{Field, Layout, Word, walk};
        if self.tys.len() != self.len() {
            return None;
        }
        let data = *self.data.get(inst)?;
        let ty = Ty(*self.tys.get(inst)?);
        match self.checked_op(inst)?.info().layout {
            Layout::None => {}
            Layout::Data(field) => {
                if field == Field::Value {
                    self.ops.get(crate::index(data))?;
                    f(data);
                }
            }
            Layout::Extra(fields) => {
                let words = self.extra.get(crate::index(data)..)?;
                let mut visit = |word: Word| -> Result<(), ()> {
                    if let Word::Value(value) = word {
                        if crate::index(value) >= self.len() {
                            return Err(());
                        }
                        f(value);
                    }
                    Ok(())
                };
                if walk(words, fields, ty, self.tys, &mut visit).is_err() {
                    return None;
                }
            }
        }
        Some(())
    }

    /// Calls `f` with each value a verified instruction uses, in operand order.
    pub fn each_value(&self, inst: usize, f: impl FnMut(u32)) {
        let _ = self.try_each_value(inst, f);
    }

    pub fn blocks(&self) -> usize {
        self.block_starts.len()
    }

    /// The instructions of `block`.
    pub fn block(&self, block: Block) -> Range<usize> {
        let Some(&start) = self.block_starts.get(block.index()) else { return 0..0 };
        let start = crate::index(start);
        let end = self.block_starts.get(block.index() + 1).map_or(self.len(), |&it| crate::index(it));
        if start > end || end > self.len() {
            return 0..0;
        }
        start..end
    }

    /// Decode a block kind before structural verification.
    pub fn checked_block_kind(&self, block: Block) -> Option<BlockKind> {
        BlockKind::from_byte(*self.block_kinds.get(block.index())?)
    }

    /// A verified block's kind. Invalid reads project to a terminating unwind edge.
    pub fn block_kind(&self, block: Block) -> BlockKind {
        self.checked_block_kind(block).unwrap_or(BlockKind::Terminate)
    }

    /// The block's parameters: its leading `param` instructions.
    pub fn params(&self, block: Block) -> Range<usize> {
        let range = self.block(block);
        let end = (range.start..range.end)
            .find(|&inst| self.ops.get(inst).copied() != Some(Op::Param.to_byte()))
            .unwrap_or(range.end);
        range.start..end
    }

    /// The block's last instruction, its terminator.
    pub fn terminator(&self, block: Block) -> usize {
        self.block(block).last().unwrap_or(self.len())
    }

    /// The members of compound type `ty`.
    pub fn try_members(&self, ty: Ty) -> Option<&'a [u16]> {
        self.tables().try_members(ty)
    }

    pub fn members(&self, ty: Ty) -> &'a [u16] {
        self.tables().members(ty)
    }

    pub fn try_sig(&self, sig: SigId) -> Option<Sig<'a>> {
        self.tables().try_sig(sig)
    }

    pub fn sig(&self, sig: SigId) -> Sig<'a> {
        self.tables().sig(sig)
    }

    /// The facts of a parameter or return, if it has any.
    pub fn facts(&self, param: &ParamRec) -> Option<&'a ParamFactsRec> {
        self.tables().facts(param)
    }

    /// Instruction `inst`'s memory attributes, if it has any.
    pub fn mem_attrs(&self, inst: usize) -> Option<&'a MemAttrsRec> {
        self.tables().mem_attrs(*self.attrs.get(inst)?)
    }

    /// A range field (0, or 1 + a row).
    pub fn range(&self, field: u32) -> Option<&'a RangeRec> {
        self.tables().range(field)
    }

    /// Instruction `inst`'s source location, if it has one.
    pub fn loc(&self, inst: usize) -> Option<SpanRef> {
        self.spans.get(crate::index(self.locs.get(inst)?.checked_sub(1)?)).copied()
    }

    /// `asm_text[first..first + len]`.
    pub fn try_asm_str(&self, first: u32, len: u32) -> Option<&'a [u8]> {
        try_column_slice(self.asm_text, first, len)
    }

    pub fn asm_str(&self, first: u32, len: u32) -> &'a [u8] {
        self.try_asm_str(first, len).unwrap_or(&[])
    }

    pub fn try_reference(&self, id: RefId) -> Option<RefRec> {
        self.tables().try_reference(id)
    }

    pub fn reference(&self, id: RefId) -> RefRec {
        self.tables().reference(id)
    }

    /// The bytes of data row `id`.
    pub fn try_data_bytes_of(&self, id: DataId) -> Option<&'a [u8]> {
        self.tables().try_data_bytes_of(id)
    }

    pub fn data_bytes_of(&self, id: DataId) -> &'a [u8] {
        self.tables().data_bytes_of(id)
    }

    /// The addresses in data row `id`.
    pub fn try_data_relocs_of(&self, id: DataId) -> Option<&'a [DataRelocRec]> {
        self.tables().try_data_relocs_of(id)
    }

    pub fn data_relocs_of(&self, id: DataId) -> &'a [DataRelocRec] {
        self.tables().data_relocs_of(id)
    }

    /// The source positions in data row `id`, by offset.
    pub fn try_data_positions_of(&self, id: DataId) -> Option<&'a [DataPositionRec]> {
        self.tables().try_data_positions_of(id)
    }

    pub fn data_positions_of(&self, id: DataId) -> &'a [DataPositionRec] {
        self.tables().data_positions_of(id)
    }

    pub fn try_intrinsic_name(&self, id: IntrinsicId) -> Option<&'a [u8]> {
        self.tables().try_intrinsic_name(id)
    }

    pub fn intrinsic_name(&self, id: IntrinsicId) -> &'a [u8] {
        self.tables().intrinsic_name(id)
    }

    pub fn try_asm_pieces_of(&self, id: AsmId) -> Option<&'a [AsmPieceRec]> {
        let rec = self.asms.get(id.index())?;
        try_column_slice(self.asm_pieces, rec.pieces_first, rec.pieces_len)
    }

    pub fn asm_pieces_of(&self, id: AsmId) -> &'a [AsmPieceRec] {
        self.try_asm_pieces_of(id).unwrap_or(&[])
    }

    pub fn try_asm_operands_of(&self, id: AsmId) -> Option<&'a [AsmOperandRec]> {
        let rec = self.asms.get(id.index())?;
        try_column_slice(self.asm_operands, rec.operands_first, rec.operands_len)
    }

    pub fn asm_operands_of(&self, id: AsmId) -> &'a [AsmOperandRec] {
        self.try_asm_operands_of(id).unwrap_or(&[])
    }
}
