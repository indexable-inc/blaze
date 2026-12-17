//! Lower checked Rust AIR to verified, target-layout LIR.
#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_typeck::typed_body::{
    AggregateKind, AirTy, AsmArch, BinOp, Block as AirBlock, BlockKind as AirBlockKind, Callee, CalleeId,
    CastKind, ConstId, ConstKind, Local, LocalKind, Operand, PlaceId, PortableTy, PortableTys, Proj, Range,
    LoweringHints, LoweringView, Span, StmtKind, SuspendKind, UnOp, Unwind, Value, VerifiedLowering,
};
use blaze_format::SpanRef;
use blaze_lir::builder::{FuncSink, LirSink, MemAttrs, Param, Sink, To, Variadic};
use blaze_lir::coroutine::{self, Panics, Region, Shape, SlotName, StateLayout};
use blaze_lir::coroutine_machine::{self, MachineShape};
use blaze_lir::func::{Conv, Ext, FnAttrs, LirTablesView, ParamKind, RefId, RefKind, SigId, SlotId, SlotKind};
use blaze_lir::{
    Block, BlockKind, BuildError, Builder, Flags, FloatCond, IntCond, Op, Ty, Value as Ssa, Verified,
    VerifiedFunc, VerifyError, View,
};
use blaze_own::blaze_int::{Cast, idx};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard};

/// Exact bit placement of a field inside a bit-packed struct (`#[repr(packed)]` / `#[repr(wire)]`
/// with arbitrary bit-width integer fields).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BitFieldLayout {
    /// Bit offset from the start of the enclosing struct (LSB-first).
    pub bit_offset: u32,
    /// Exact logical bit width (`1..=127`).
    pub bit_width: u16,
    /// Whether the field is two's-complement signed (`i<N>`).
    pub signed: bool,
}

/// Exact bytes touched by either a load or a read-modify-write.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct BitWindow {
    first: u64,
    bytes: u64,
    shift: u32,
}

impl BitFieldLayout {
    fn window(self, container_size: u64) -> Option<BitWindow> {
        let first = u64::from(self.bit_offset / 8);
        let shift = self.bit_offset % 8;
        let bits = shift + u32::from(self.bit_width);
        let bytes = u64::from((bits + 7) / 8);
        if self.bit_width == 0 || bits > 128 || first + bytes > container_size {
            return None;
        }
        Some(BitWindow { first, bytes, shift })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FieldLayout {
    /// A sibling field can have a physical offset without a type in this body.
    pub ty: Option<AirTy>,
    /// Byte offset of the field (for a bitfield, `u64::from(bit.bit_offset / 8)`).
    pub offset: u64,
    /// Exact bit placement for bit-packed fields (`None` for ordinary byte-addressed fields).
    pub bit: Option<BitFieldLayout>,
}

/// A projected field and the byte size of its enclosing storage.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FieldAt {
    pub field: FieldLayout,
    pub container_size: u64,
}

impl FieldLayout {
    /// Ordinary byte-addressed field at byte `offset`.
    #[inline]
    pub const fn byte(ty: Option<AirTy>, offset: u64) -> Self {
        Self { ty, offset, bit: None }
    }

    /// Bit-packed field at exact LSB-first `bit_offset` and `bit_width`.
    #[cfg(test)]
    #[inline]
    pub const fn bitfield(ty: Option<AirTy>, bit_offset: u32, bit_width: u16, signed: bool) -> Self {
        Self {
            ty,
            offset: Cast::<u32, u64>::widen(bit_offset / 8),
            bit: Some(BitFieldLayout { bit_offset, bit_width, signed }),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EnumTag<'a> {
    Single { variant: u32, discriminant: u128 },
    Explicit {
        offset: u64,
        ty: Ty,
        signed: bool,
        /// Physical and logical discriminants by variant index.
        values: &'a [u128],
    },
    Niche {
        offset: u64,
        ty: Ty,
        data_variant: u32,
        first_tagged: u32,
        last_tagged: u32,
        /// Physical encodings for the alternatives. The data variant's row is ignored.
        values: &'a [u128],
        /// Rust discriminants, including that of the data variant.
        discriminants: &'a [u128],
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EnumLayout<'a> {
    pub tag: EnumTag<'a>,
    /// Variant field layouts use offsets relative to the complete enum.
    pub variants: &'a [&'a [FieldLayout]],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LayoutKind<'a> {
    Scalar(Ty),
    WidePointer(Ty),
    Unsized { metadata: Ty },
    Aggregate,
    Array { count: u64 },
    Enum(EnumLayout<'a>),
    /// Enum variant fields in a flat caller-owned table.
    FlatEnum { tag: EnumTag<'a>, variants: &'a [core::ops::Range<usize>] },
    /// The entry pointer and captures have independently specified offsets.
    Closure { entry_offset: u64 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TypeLayout<'a> {
    pub size: u64,
    pub align: u64,
    pub stride: u64,
    pub kind: LayoutKind<'a>,
    pub fields: &'a [FieldLayout],
}

impl<'a> TypeLayout<'a> {
    fn enum_tag(self) -> Option<EnumTag<'a>> {
        match self.kind {
            LayoutKind::Enum(layout) => Some(layout.tag),
            LayoutKind::FlatEnum { tag, .. } => Some(tag),
            LayoutKind::Scalar(_)
            | LayoutKind::WidePointer(_)
            | LayoutKind::Unsized { .. }
            | LayoutKind::Aggregate
            | LayoutKind::Array { .. }
            | LayoutKind::Closure { .. } => None,
        }
    }

    fn variant_fields(self, index: u32) -> Option<&'a [FieldLayout]> {
        match self.kind {
            LayoutKind::Enum(layout) => layout.variants.get(idx(index)).copied(),
            LayoutKind::FlatEnum { tag: EnumTag::Single { variant, .. }, .. } => {
                (index == variant).then_some(self.fields)
            }
            LayoutKind::FlatEnum { variants, .. } => self.fields.get(variants.get(idx(index))?.clone()),
            LayoutKind::Scalar(_)
            | LayoutKind::WidePointer(_)
            | LayoutKind::Unsized { .. }
            | LayoutKind::Aggregate
            | LayoutKind::Array { .. }
            | LayoutKind::Closure { .. } => None,
        }
    }
}

/// Standalone canonical tagged-enum Stage B layout for a [`PortableTy::Union`], reusing Stage B's
/// exact [`LayoutKind::FlatEnum`] / [`EnumTag`] path with zero duplicate codegen.
///
/// Direct-tagged canonical layout rules (matching `blaze_ty::union_ty::UnionLayout`; full compiler
/// builds via `blaze-build::body_layout` additionally apply niche & uninhabited optimizations over
/// the exact same [`LayoutKind::FlatEnum`] representation):
/// - `0` members -> ZST (`size = 0, align = 1`, `LayoutKind::Aggregate`)
/// - `1` member -> transparent single-variant (`EnumTag::Single { variant: 0, discriminant: 0 }`)
/// - `2..=256` members -> compact `u8` (`Ty::I8`) tag at offset `0` + max-aligned payload union
/// - `257..=65536` members -> compact `u16` (`Ty::I16`) tag at offset `0` + max-aligned payload union
///
/// Because `(tag_ty, payload_offset, size, align)` depend only on member count and the
/// commutative maximum of member sizes/alignments, `A | B` and `B | A` compute identical
/// physical layouts deterministically.
#[cfg(test)]
pub struct UnionStageBLayout {
    pub size: u64,
    pub align: u64,
    pub tag_ty: Option<Ty>,
    pub payload_offset: u64,
    fields: Vec<FieldLayout>,
    variants: Vec<core::ops::Range<usize>>,
    tags: Vec<u128>,
}

#[cfg(test)]
impl DropWith<Alloc<'_>> for UnionStageBLayout {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.fields.drop_with(alloc);
        self.variants.drop_with(alloc);
        self.tags.drop_with(alloc);
    }
}

#[cfg(test)]
impl UnionStageBLayout {
    /// Computes the canonical tagged-enum Stage B layout for `ty` (must be [`PortableTy::Union`])
    /// given each member's `(size, align)` pair.
    pub fn compute(
        ty: AirTy,
        tys: &PortableTys,
        mut member_layout: impl FnMut(AirTy) -> Result<(u64, u64), StageBError>,
    ) -> Result<Self, StageBError> using alloc: Alloc<'_> {
        let Some(PortableTy::Union(range)) = tys.get(ty) else {
            return Err(StageBError::Layout { ty });
        };
        let Some(members) = tys.view().list(range) else {
            return Err(StageBError::Layout { ty });
        };
        let count = members.len();
        if count > 65_536 {
            return Err(StageBError::Layout { ty });
        }
        let mut fields = LinearGuard::new(Vec::with_capacity(count), |v: Vec<FieldLayout>| v.drop_with(alloc));
        let mut variants = LinearGuard::new(Vec::with_capacity(count), |v: Vec<core::ops::Range<usize>>| v.drop_with(alloc));
        let mut tags = LinearGuard::new(Vec::with_capacity(count), |v: Vec<u128>| v.drop_with(alloc));

        if count == 0 {
            return Ok(Self {
                size: 0,
                align: 1,
                tag_ty: None,
                payload_offset: 0,
                fields: LinearGuard::dismiss(fields),
                variants: LinearGuard::dismiss(variants),
                tags: LinearGuard::dismiss(tags),
            });
        }

        let mut max_payload_size = 0u64;
        let mut max_payload_align = 1u64;
        let mut member_ids = LinearGuard::new(Vec::with_capacity(count), |v: Vec<AirTy>| v.drop_with(alloc));
        for member in members {
            let (m_size, m_align) = member_layout(member)?;
            align_log(m_align, ty)?;
            max_payload_size = max_payload_size.max(m_size);
            max_payload_align = max_payload_align.max(m_align);
            member_ids.push(member);
        }

        if count == 1 {
            let mask = max_payload_align - 1;
            let size = max_payload_size
                .checked_add(mask)
                .ok_or(StageBError::Layout { ty })?
                & !mask;
            fields.push(FieldLayout::byte(Some(member_ids[0]), 0));
            return Ok(Self {
                size,
                align: max_payload_align,
                tag_ty: None,
                payload_offset: 0,
                fields: LinearGuard::dismiss(fields),
                variants: LinearGuard::dismiss(variants),
                tags: LinearGuard::dismiss(tags),
            });
        }

        let (tag_bytes, tag_ty) = if count <= 256 { (1u64, Ty::I8) } else { (2u64, Ty::I16) };
        let align = tag_bytes.max(max_payload_align);
        let payload_offset = if max_payload_size == 0 {
            0
        } else {
            let mask = max_payload_align - 1;
            tag_bytes.checked_add(mask).ok_or(StageBError::Layout { ty })? & !mask
        };
        let raw_size = if max_payload_size == 0 {
            tag_bytes
        } else {
            payload_offset.checked_add(max_payload_size).ok_or(StageBError::Layout { ty })?
        };
        let align_mask = align - 1;
        let size = raw_size.checked_add(align_mask).ok_or(StageBError::Layout { ty })? & !align_mask;

        for (index, &member) in member_ids.iter().enumerate() {
            fields.push(FieldLayout::byte(Some(member), payload_offset));
            variants.push(index..index + 1);
            tags.push(Cast::<usize, u128>::widen(index));
        }
        Ok(Self {
            size,
            align,
            tag_ty: Some(tag_ty),
            payload_offset,
            fields: LinearGuard::dismiss(fields),
            variants: LinearGuard::dismiss(variants),
            tags: LinearGuard::dismiss(tags),
        })
    }

    /// Borrows this union layout as a [`TypeLayout`] wired directly into Stage B's
    /// [`LayoutKind::FlatEnum`] / [`EnumTag`] lowering.
    pub fn as_type_layout(&self) -> TypeLayout<'_> {
        let kind = match self.tag_ty {
            Some(ty) => LayoutKind::FlatEnum {
                tag: EnumTag::Explicit {
                    offset: 0,
                    ty,
                    signed: false,
                    values: self.tags.as_slice(),
                },
                variants: self.variants.as_slice(),
            },
            None if self.fields.len() == 1 => LayoutKind::FlatEnum {
                tag: EnumTag::Single { variant: 0, discriminant: 0 },
                variants: &[],
            },
            None => LayoutKind::Aggregate,
        };
        TypeLayout {
            size: self.size,
            align: self.align,
            stride: self.size,
            kind,
            fields: self.fields.as_slice(),
        }
    }

    /// Computes the canonical Stage B flat-enum layout for a literal singleton union
    /// (`"GET" | "POST"`, `200 | 404`) of `variant_count` zero-sized literal atoms:
    /// - `0..=1` variants -> `size = 0, align = 1, tag_ty = None`
    /// - `2..=256` variants -> exact 1-byte `u8` (`Ty::I8`) tag (`size = 1, align = 1`),
    ///   leaving niche tags `N..=255` so `Option<"GET" | "POST">` stays 1 byte
    /// - `257..=65536` variants -> exact 2-byte `u16` (`Ty::I16`) tag (`size = 2, align = 2`)
    pub fn for_literal_union(ty: AirTy, variant_count: usize) -> Result<Self, StageBError> using alloc: Alloc<'_> {
        if variant_count > 65_536 {
            return Err(StageBError::Layout { ty });
        }
        let fields = LinearGuard::new(Vec::new(), |v: Vec<FieldLayout>| v.drop_with(alloc));
        let mut variants = LinearGuard::new(Vec::with_capacity(variant_count), |v: Vec<core::ops::Range<usize>>| v.drop_with(alloc));
        let mut tags = LinearGuard::new(Vec::with_capacity(variant_count), |v: Vec<u128>| v.drop_with(alloc));

        if variant_count <= 1 {
            return Ok(Self {
                size: 0,
                align: 1,
                tag_ty: None,
                payload_offset: 0,
                fields: LinearGuard::dismiss(fields),
                variants: LinearGuard::dismiss(variants),
                tags: LinearGuard::dismiss(tags),
            });
        }

        let (size, align, tag_ty) = if variant_count <= 256 {
            (1u64, 1u64, Ty::I8)
        } else {
            (2u64, 2u64, Ty::I16)
        };
        for index in 0..variant_count {
            variants.push(0..0);
            let Ok(disc) = u128::try_from(index) else {
                return Err(StageBError::Layout { ty });
            };
            tags.push(disc);
        }
        Ok(Self {
            size,
            align,
            tag_ty: Some(tag_ty),
            payload_offset: 0,
            fields: LinearGuard::dismiss(fields),
            variants: LinearGuard::dismiss(variants),
            tags: LinearGuard::dismiss(tags),
        })
    }

    /// Number of unused niche tag states (`N..=255` for `u8`, `N..=65535` for `u16`) available to
    /// enclosing enums such as `Option<"GET" | "POST">`.
    #[inline]
    pub fn literal_union_niche_count(variant_count: usize) -> u32 {
        if (2..256).contains(&variant_count) {
            u32::try_from(256 - variant_count).unwrap_or(0)
        } else if (257..65_536).contains(&variant_count) {
            u32::try_from(65_536 - variant_count).unwrap_or(0)
        } else {
            0
        }
    }

    /// Exact runtime size in bytes of `Option<LiteralUnion>` for `variant_count` canonical atoms
    /// (`1` byte for `1..=255` variants via guaranteed niche `N..=255`).
    #[inline]
    pub const fn literal_union_option_size(variant_count: usize) -> Option<u64> {
        match variant_count {
            0 => Some(0),
            1..=255 => Some(1),
            256..=65_535 => Some(2),
            65_536 => Some(4),
            65_537.. => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NeedsDrop {
    No,
    Yes,
    DropWithBumpElidable,
    MaybePoly,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VariantDrop {
    pub discriminant: u128,
    pub steps: Range,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DropField {
    pub place: PlaceId,
    pub flagged: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DropStep {
    Field(DropField),
    BoxFree(DropField),
    Untouched { owner: DropField, projection: DropProjection },
    Match { field: DropField, variants: Range },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DropProjection {
    pub variant: Option<u32>,
    pub field: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DropPlan<'a> {
    pub root: Range,
    pub steps: &'a [DropStep],
    pub variants: &'a [VariantDrop],
}

/// Stack flags in move-path preorder and the flags below each AIR place.
/// A flagged place's own flag is first in its range.
#[derive(Clone, Copy, Default)]
pub struct DropFlags<'a> {
    pub places: &'a [PlaceId],
    pub affected: &'a [Range],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DropState<'a> {
    Uninit,
    Init,
    Maybe,
    Partial(DropPlan<'a>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WitnessPlan {
    Shared {
        table_arg: u32,
        /// Byte offset of the method in the VWT. The hidden table argument is retained.
        method_offset: u32,
        conv: Conv,
    },
    Monomorphic {
        reference: u32,
        /// Whether the specialized entry still uses the hidden witness operands.
        pass_witnesses: bool,
        conv: Conv,
    },
    /// An erased entry reads the method through its hidden witness parameter.
    ErasedMethod { method_offset: u32, conv: Conv },
    Dynamic { method_offset: i32, by_value: bool },
    Indirect { conv: Conv },
    Unavailable,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoroutineRegionPlan {
    pub start: u32,
    pub end: u32,
    pub tag_offset: u32,
    pub tag_ty: Ty,
    pub size: u32,
    pub align: u8,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoroutinePlan {
    pub state_param: u32,
    pub prefix_size: u32,
    pub prefix_align: u8,
    pub unresumed: AirBlock,
    /// The one-shot machine ABI, with state/answer/out pointer parameters.
    pub do_machine: Option<DoMachineAbi>,
    /// Scalar encoding of `Poll::Pending` for await bodies.
    pub pending_bits: u128,
    /// Layout expected by the consumer that allocates the coroutine state.
    pub expected_tag: Option<(u32, Ty)>,
    /// Pre-laid state region from `blaze-build::coroutine_state::lay_state` (`split_in`).
    pub region: Option<CoroutineRegionPlan>,
    /// Optional block jumped to when polling an already-completed coroutine (`Returned`).
    pub panic_returned: Option<AirBlock>,
    /// Optional block jumped to when polling a poisoned coroutine (`Panicked`).
    pub panic_panicked: Option<AirBlock>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DoMachineAbi {
    pub grace_max_steps: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DropTarget {
    pub reference: u32,
    pub conv: Conv,
    pub tracks_caller: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BoxDropCall {
    pub offset: u64,
    pub target: DropTarget,
}

#[derive(Clone, Copy)]
struct DropUnwind {
    landing: Option<Block>,
    forward: DropForward,
    clean_remaining: bool,
}

#[derive(Clone, Copy)]
enum DropForward {
    Resume,
    Air(AirBlock),
    Local(Block),
}

pub struct StageBAsm<'a> {
    pub tables: LirTablesView<'a>,
    pub descriptor: u32,
    pub arch: AsmArch,
    pub inputs: &'a [Ssa],
    pub outputs: &'a [Option<Ty>],
    pub statement: u32,
    pub has_next: bool,
    pub unwind: Unwind,
}

#[derive(Clone, Copy)]
pub enum UnsizeMetadata {
    Length(u128),
    Vtable(u32),
    Upcast(Option<i32>),
}

#[derive(Clone, Copy)]
pub struct UnsizeCopy {
    pub source: u64,
    pub dest: u64,
    pub size: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IndirectReceiver {
    pub size: u32,
    pub align: u8,
    pub pointer_offset: u64,
}

pub struct DynamicReceiverPlan<'a> {
    pub wide_pointer_offset: u64,
    pub indirect: Option<IndirectReceiver>,
    /// The non-pointer fields of the box, described in thin-to-wide order.
    pub copies: &'a [UnsizeCopy],
}

pub struct UnsizePlan<'a> {
    pub source_pointer: u64,
    pub dest_pointer: u64,
    pub metadata: UnsizeMetadata,
    pub copies: &'a [UnsizeCopy],
}

#[derive(Clone, Copy)]
pub enum IntrinsicValue {
    None,
    Scalar(Ssa),
    At(Ssa),
}

pub struct StageBIntrinsic<'a> {
    pub callee: CalleeId,
    pub inputs: &'a [(AirTy, IntrinsicValue)],
    pub result: Option<AirTy>,
    pub diverges: bool,
    pub statement: u32,
    pub inherited: Option<Ssa>,
}

impl StageBIntrinsic<'_> {
    /// Catch an unwind from the try callback before it reaches the enclosing AIR body.
    pub fn catch_unwind<A: Allocator + Clone, S: Sink<A>>(
        &self, builder: &mut Builder<A, S>, unwind: bool, result: Ty,
    ) -> Result<IntrinsicResult, StageBError> {
        let error = || StageBError::Unsupported {
            statement: self.statement,
            operation: "catch_unwind requires three thin pointers",
        };
        let [(_, IntrinsicValue::Scalar(try_fn)), (_, IntrinsicValue::Scalar(data)),
            (_, IntrinsicValue::Scalar(catch_fn))] = *self.inputs else {
            return Err(error());
        };
        if [try_fn, data, catch_fn].iter().any(|&value| builder.ty(value) != Ty::PTR) {
            return Err(error());
        }
        let ptr = Param::of(Ty::PTR);
        let try_sig = builder.sig(Conv::C, Variadic::No, &[ptr], &[]);
        if !unwind {
            builder.call_indirect(Flags::NONE, try_fn, try_sig, &[data]);
            return Ok(IntrinsicResult::Value(IntrinsicValue::Scalar(builder.iconst(result, 0))));
        }
        let catch_sig = builder.sig(Conv::C, Variadic::No, &[ptr, ptr], &[]);
        let normal = builder.create_block(BlockKind::Normal);
        let landing = builder.create_block(BlockKind::Catch);
        let join = builder.create_block(BlockKind::Normal);
        builder.invoke_indirect(Flags::NONE, try_fn, try_sig, &[data], normal, landing);
        builder.begin(normal);
        let returned = builder.iconst(result, 0);
        builder.jump((join, &[returned]));
        builder.begin(landing);
        let exception = builder.param(Ty::PTR);
        builder.call_indirect(Flags::NONE, catch_fn, catch_sig, &[data, exception]);
        let caught = builder.iconst(result, 1);
        builder.jump((join, &[caught]));
        builder.begin(join);
        Ok(IntrinsicResult::Value(IntrinsicValue::Scalar(builder.param(result))))
    }
}

pub enum IntrinsicResult {
    Value(IntrinsicValue),
    Pair([(u64, Ssa); 2]),
    Diverges,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallPass {
    Ignore,
    Scalar { ty: Ty, ext: Ext, aggregate: bool },
    Wide(Ty),
    Indirect,
    Memory { size: u32, align: u8 },
    Word(u8),
    Pair { first: Ty, second: Ty, second_offset: u8, last_bytes: Option<u8> },
    Hfa { ty: Ty, count: u8, stride: u8 },
}

impl CallPass {
    fn indirect(self) -> bool {
        matches!(self, Self::Indirect | Self::Memory { .. })
    }

    fn registers(self, result: bool) -> [Param; 4] {
        let none = Param::of(Ty::NONE);
        let ptr = Param::of(Ty::PTR);
        match self {
            Self::Ignore => [none; 4],
            Self::Indirect => [ptr, none, none, none],
            Self::Memory { size, align } => [
                Param {
                    kind: if result { ParamKind::Sret } else { ParamKind::Byval },
                    facts: blaze_lir::builder::Facts { size, align, ..ptr.facts },
                    ..ptr
                },
                none, none, none,
            ],
            Self::Scalar { ty, ext, .. } => [Param { ext, ..Param::of(ty) }, none, none, none],
            Self::Wide(metadata) => [ptr, Param::of(metadata), none, none],
            Self::Word(_) => [Param::of(Ty::I64), none, none, none],
            Self::Pair { first, second, .. } => [Param::of(first), Param::of(second), none, none],
            Self::Hfa { ty, count, .. } => {
                let p = Param::of(ty);
                [p, if count >= 2 { p } else { none },
                    if count >= 3 { p } else { none }, if count >= 4 { p } else { none }]
            }
        }
    }

    // Compact non-empty result registers in ABI order, keeping sret separate.
    fn result_registers(self) -> ([Param; 4], usize, Option<Param>) {
        let mut regs = self.registers(true);
        if self.indirect() {
            return (regs, 0, regs.first().copied());
        }
        let mut len = 0;
        let source = regs;
        for (dst, reg) in regs.iter_mut().zip(source.iter().filter(|reg| !reg.ty.is_none())) {
            *dst = *reg;
            len += 1;
        }
        (regs, len, None)
    }

    fn fields(self, pointer_bytes: u8) -> [(u16, Option<u8>); 4] {
        [0u16, 1, 2, 3].map(|i| match self {
            Self::Wide(_) => (i * u16::from(pointer_bytes), None),
            Self::Word(bytes) => (0, Some(bytes)),
            Self::Pair { second_offset, last_bytes, .. } if i == 1 => (u16::from(second_offset), last_bytes),
            Self::Hfa { stride, .. } => (i * u16::from(stride), None),
            Self::Ignore | Self::Scalar { .. } | Self::Indirect | Self::Memory { .. } | Self::Pair { .. } => (0, None),
        })
    }
}

#[derive(Default)]
struct CAbiRegisters {
    gpr: u8,
    fpr: u8,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CAbiGprAction {
    Direct,
    PadX7ThenSpill,
}

impl CAbiRegisters {
    fn note_hidden_param(&mut self, param: Param) {
        if param.kind != ParamKind::Sret {
            self.note_ptr_param();
        }
    }

    fn note_ptr_param(&mut self) {
        self.gpr = (self.gpr + 1).min(8);
    }

    fn note_scalar(&mut self, ty: Ty) {
        if ty.is_float() {
            self.fpr = (self.fpr + 1).min(8);
        } else if ty == Ty::I128 {
            self.gpr = (self.gpr + 2).min(8);
        } else if !ty.is_none() {
            self.note_ptr_param();
        }
    }

    fn advance_gpr_pair(&mut self) -> CAbiGprAction {
        // Reserve the last register so the flattened pair goes entirely on the stack.
        let pad = self.gpr == 7;
        self.gpr = (self.gpr + 2).min(8);
        if pad { CAbiGprAction::PadX7ThenSpill } else { CAbiGprAction::Direct }
    }

    fn advance(&mut self, pass: CallPass, ptr_bits: u32) -> Result<CAbiGprAction, &'static str> {
        match pass {
            CallPass::Ignore => {}
            CallPass::Indirect | CallPass::Memory { .. } => self.note_ptr_param(),
            CallPass::Word(bytes) => {
                if bytes < 8 && self.gpr >= 8 {
                    return Err("stacked C partial-word aggregate");
                }
                self.note_ptr_param();
            }
            CallPass::Scalar { ty, .. } => self.note_scalar(ty),
            CallPass::Wide(_) => return Ok(self.advance_gpr_pair()),
            CallPass::Pair { first, second, last_bytes, .. } => {
                if !first.is_float() && !second.is_float() {
                    if matches!(last_bytes, Some(bytes) if bytes < 8) && self.gpr >= 7 {
                        return Err("stacked C partial-word aggregate");
                    }
                    return Ok(self.advance_gpr_pair());
                }
                self.note_scalar(first);
                self.note_scalar(second);
            }
            CallPass::Hfa { ty, .. } if self.fpr == 8 && ty.bits(ptr_bits) >= 64 => {}
            CallPass::Hfa { count, .. } if count <= 8 - self.fpr => self.fpr += count,
            CallPass::Hfa { .. } => return Err("C homogeneous float argument crosses the register boundary"),
        }
        Ok(CAbiGprAction::Direct)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CallAbi {
    pub conv: Conv,
    pub c_abi: bool,
    pub variadic: Option<u32>,
    pub nounwind: bool,
}

impl CallAbi {
    pub const fn rust(conv: Conv) -> Self {
        Self { conv, c_abi: false, variadic: None, nounwind: false }
    }

    fn variadic(self) -> Variadic {
        if self.variadic.is_some() { Variadic::Yes } else { Variadic::No }
    }
}

/// Item-relative, target-specific facts supplied by the compiler's caller.
/// Reference numbers are places in the caller's described reference directory.
pub trait StageBLowerCx {
    /// Evaluated bits of a symbolic scalar constant in the current body.
    fn scalar_constant(&mut self, constant: ConstId) -> Result<u128, StageBError> {
        Err(StageBError::MissingScalarConstant { constant })
    }

    /// Address of the evaluated record's root, or of the named static.
    fn constant_address<A: Allocator + Clone, S: Sink<A>>(
        &mut self,
        _builder: &mut Builder<A, S>,
        constant: ConstId,
    ) -> Result<Ssa, StageBError> {
        Err(StageBError::MissingConstantData { constant })
    }

    fn layout_of(&mut self, ty: AirTy, tys: &PortableTys) -> Result<TypeLayout<'_>, StageBError>;

    /// Query one field without requiring a directory of its siblings.
    fn field_at(
        &mut self, ty: AirTy, variant: Option<u32>, index: u32, tys: &PortableTys,
    ) -> Result<Option<FieldAt>, StageBError> {
        let layout = self.layout_of(ty, tys)?;
        let fields = if layout.enum_tag().is_some() {
            let Some(variant) = variant else { return Ok(None) };
            layout.variant_fields(variant).ok_or(StageBError::Layout { ty })?
        } else {
            layout.fields
        };
        Ok(fields.get(idx(index)).copied().map(|field| FieldAt { field, container_size: layout.size }))
    }

    /// Return the sole present variant index when `ty` is a single-variant enum, without
    /// enumerating any fields.
    fn single_enum_variant(&mut self, ty: AirTy, tys: &PortableTys) -> Result<Option<u32>, StageBError> {
        Ok(match self.layout_of(ty, tys)?.enum_tag() {
            Some(EnumTag::Single { variant, .. }) => Some(variant),
            Some(EnumTag::Explicit { .. } | EnumTag::Niche { .. }) | None => None,
        })
    }

    /// Storage representation without the aggregate's field directory.
    fn storage_layout(&mut self, ty: AirTy, tys: &PortableTys) -> Result<TypeLayout<'_>, StageBError> {
        self.layout_of(ty, tys)
    }
    fn box_pointer_offset(&mut self, ty: AirTy) -> Result<u64, StageBError> {
        Err(StageBError::Layout { ty })
    }

    fn dynamic_receiver_plan(&mut self, _ty: AirTy) -> Result<DynamicReceiverPlan<'_>, StageBError> {
        Ok(DynamicReceiverPlan { wide_pointer_offset: 0, indirect: None, copies: &[] })
    }

    fn dyn_tail_offset<A: Allocator + Clone, S: Sink<A>>(
        &mut self, _builder: &mut Builder<A, S>, ty: AirTy, _vtable: Ssa,
    ) -> Result<Ssa, StageBError> {
        Err(StageBError::Layout { ty })
    }
    fn entry_abi(&mut self, conv: Conv) -> Result<CallAbi, StageBError> {
        Ok(CallAbi::rust(conv))
    }

    fn entry_attrs(&self) -> FnAttrs {
        FnAttrs::default()
    }

    /// Optional zero-argument `panic_cannot_unwind` lang item for a non-unwinding ABI boundary.
    fn cannot_unwind_target(&mut self) -> Result<Option<u32>, StageBError> {
        Ok(None)
    }

    fn callee_abi(&mut self, _callee: CalleeId, conv: Conv) -> Result<CallAbi, StageBError> {
        Ok(CallAbi::rust(conv))
    }

    fn call_pass(&mut self, ty: AirTy, tys: &PortableTys, _abi: CallAbi) -> Result<CallPass, StageBError> {
        let layout = self.layout_of(ty, tys)?;
        match layout.kind {
            LayoutKind::Unsized { .. } => Err(StageBError::Layout { ty }),
            LayoutKind::Scalar(_)
            | LayoutKind::WidePointer(_)
            | LayoutKind::Aggregate
            | LayoutKind::Array { .. }
            | LayoutKind::Enum(_)
            | LayoutKind::FlatEnum { .. }
            | LayoutKind::Closure { .. } if layout.size == 0 => Ok(CallPass::Ignore),
            LayoutKind::Scalar(ty) => Ok(CallPass::Scalar { ty, ext: Ext::None, aggregate: false }),
            LayoutKind::WidePointer(metadata) => Ok(CallPass::Wide(metadata)),
            LayoutKind::Aggregate
            | LayoutKind::Array { .. }
            | LayoutKind::Enum(_)
            | LayoutKind::FlatEnum { .. }
            | LayoutKind::Closure { .. } => Err(StageBError::Layout { ty }),
        }
    }
    fn needs_drop(&mut self, ty: AirTy, tys: &PortableTys) -> NeedsDrop;
    fn unsize_plan(&mut self, from: AirTy, to: AirTy) -> Result<UnsizePlan<'_>, StageBError> {
        Err(StageBError::Layout { ty: to })
    }

    fn witness_for(&mut self, callee: CalleeId, tys: &PortableTys) -> WitnessPlan;
    fn coroutine_layout(
        &mut self,
        coro_ty: AirTy,
        tys: &PortableTys,
    ) -> Result<CoroutinePlan, StageBError>;

    /// `(tag_offset, tag_ty)` of a coroutine state type when initializing an
    /// `AggregateKind::Coroutine` value (`UNRESUMED = 0`).
    fn coroutine_tag(
        &mut self,
        _ty: AirTy,
        _tys: &PortableTys,
    ) -> Result<Option<(u32, Ty)>, StageBError> {
        Ok(None)
    }

    /// Pre-laid state offset for AIR `local` when lowering into a `CoroutineRegionPlan`.
    fn coroutine_slot_offset(&mut self, _local: Local) -> Option<u32> {
        None
    }

    /// Pre-laid state offset for a dynamic drop flag on `place` when lowering into a
    /// `CoroutineRegionPlan`.
    fn coroutine_drop_flag_offset(&mut self, _place: PlaceId) -> Option<u32> {
        None
    }

    /// Records the LIR `SlotId` allocated for AIR `local` (used for diagnostics such as
    /// mapping `CoroutineError::UnnamedAcrossSuspend` back to a source expression).
    fn note_local_slot(&mut self, _local: Local, _slot: SlotId) {}

    fn drop_state(&mut self, statement: u32) -> Result<DropState<'_>, StageBError> {
        Err(StageBError::MissingDropState { statement })
    }

    fn drop_flags(&self) -> DropFlags<'_> {
        DropFlags::default()
    }

    fn drop_target(
        &mut self,
        ty: AirTy,
        _context: Option<AirTy>,
        _tys: &PortableTys,
    ) -> Result<DropTarget, StageBError> {
        Err(StageBError::MissingDropTarget { ty })
    }

    fn box_drop_calls(&mut self, ty: AirTy) -> Result<&[BoxDropCall], StageBError> {
        Err(StageBError::MissingDropTarget { ty })
    }

    fn untouched_drop_call(
        &mut self, ty: AirTy, _: DropProjection,
    ) -> Result<Option<BoxDropCall>, StageBError> {
        Err(StageBError::MissingDropTarget { ty })
    }

    fn assert_target(&mut self, statement: u32) -> Result<DropTarget, StageBError> {
        Err(StageBError::Unsupported { statement, operation: "panic target" })
    }

    fn entry_tracks_caller(&self) -> bool {
        false
    }

    fn entry_witnesses(&self) -> u32 {
        0
    }

    fn call_tracks_caller(&mut self, _callee: CalleeId) -> Result<bool, StageBError> {
        Ok(false)
    }

    fn caller_location_at<A: Allocator + Clone, S: Sink<A>>(
        &mut self,
        _builder: &mut Builder<A, S>,
        statement: u32,
    ) -> Result<Ssa, StageBError> {
        Err(StageBError::Unsupported { statement, operation: "caller location" })
    }

    fn reify_function(&mut self, ty: AirTy) -> Result<u32, StageBError> {
        Err(StageBError::Layout { ty })
    }

    fn span_ref(&mut self, _span: Span) -> Option<SpanRef> {
        None
    }

    fn asm_vector_type(&mut self, ty: AirTy) -> Result<Ty, StageBError> {
        Err(StageBError::Layout { ty })
    }

    /// Emit the target's inline assembly and return its result in register-output order.
    fn inline_asm<A: Allocator + Clone, S: Sink<A>>(
        &mut self,
        _builder: &mut Builder<A, S>,
        asm: StageBAsm<'_>,
    ) -> Result<Ssa, StageBError> {
        Err(StageBError::Unsupported { statement: asm.statement, operation: "inline assembly" })
    }

    fn intrinsic<A: Allocator + Clone, S: Sink<A>>(
        &mut self,
        _builder: &mut Builder<A, S>,
        request: StageBIntrinsic<'_>,
    ) -> Result<IntrinsicResult, StageBError> {
        Err(StageBError::Unsupported { statement: request.statement, operation: "intrinsic emission" })
    }

    /// Initialize the entry's trailing VaList, which has no ABI parameter of its own.
    fn va_start<A: Allocator + Clone, S: Sink<A>>(
        &mut self,
        _builder: &mut Builder<A, S>,
        ty: AirTy,
        _dest: Option<Ssa>,
    ) -> Result<Option<Ssa>, StageBError> {
        Err(StageBError::Layout { ty })
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StageBStats {
    #[cfg(test)]
    pub liveness_edges: usize,
    pub elided_bump_drops: u32,
    pub ssa_promoted_locals: u32,
    pub address_taken_locals: u32,
    pub shared_witness_calls: u32,
    pub specialized_calls: u32,
    pub suspends: u32,
    pub verified_func_materializations: u32,
    pub func_sink_op_block_allocs: u32,
}

#[derive(Debug)]
pub enum StageBError {
    MissingScalarConstant { constant: ConstId },
    MissingConstantData { constant: ConstId },
    MissingDropState { statement: u32 },
    MissingDropTarget { ty: AirTy },
    Layout { ty: AirTy },
    Place { place: PlaceId },
    /// Attempted to form a direct byte-aligned reference/address to a bit-packed field.
    UnalignedBitfieldRef { place: PlaceId },
    Unsupported { statement: u32, operation: &'static str },
    Allocation { statement: u32, operation: &'static str, cause: AllocFailure },
    LayoutAllocation { ty: AirTy, cause: AllocFailure },
    InvalidUtf8 { statement: u32, operation: &'static str, cause: core::str::Utf8Error },
    Witness { callee: CalleeId },
    Coroutine(coroutine::CoroutineError),
    Machine(coroutine_machine::MachineError),
    CoroutineLayout,
    Build(BuildError),
    Verify(VerifyError),
}

impl StageBError {
    fn allocation(statement: u32, operation: &'static str) -> impl Fn(AllocFailure) -> Self + Copy {
        move |cause| Self::Allocation { statement, operation, cause }
    }
}

impl core::fmt::Display for StageBError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{self:?}")
    }
}

impl core::error::Error for StageBError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Allocation { cause, .. } | Self::LayoutAllocation { cause, .. } => Some(cause),
            Self::InvalidUtf8 { cause, .. } => Some(cause),
            Self::Coroutine(cause) => Some(cause),
            Self::Machine(cause) => Some(cause),
            Self::Build(cause) => Some(cause),
            Self::Verify(cause) => Some(cause),
            Self::MissingScalarConstant { .. } | Self::MissingConstantData { .. }
            | Self::MissingDropState { .. } | Self::MissingDropTarget { .. }
            | Self::Layout { .. } | Self::Place { .. } | Self::UnalignedBitfieldRef { .. }
            | Self::Unsupported { .. } | Self::Witness { .. } | Self::CoroutineLayout => None,
        }
    }
}

/// A sealed machine-level function and, for a coroutine, its drop glue and state layout.
pub struct VerifiedStageB<A: Allocator> {
    func: VerifiedFunc<A>,
    coroutine: Option<(VerifiedFunc<A>, StateLayout<A>)>,
    stats: StageBStats,
}

impl<A: Allocator> VerifiedStageB<A> {
    pub fn verified(&self) -> Verified<'_> {
        self.func.verified()
    }

    pub fn view(&self) -> View<'_> {
        self.func.view()
    }

    #[cfg(test)]
    pub fn drop_glue(&self) -> Option<Verified<'_>> {
        self.coroutine.as_ref().map(|(glue, _)| glue.verified())
    }

    pub fn state_layout(&self) -> Option<&StateLayout<A>> {
        self.coroutine.as_ref().map(|(_, layout)| layout)
    }

    pub fn stats(&self) -> StageBStats {
        self.stats
    }

    pub fn into_parts(self) -> (VerifiedFunc<A>, Option<(VerifiedFunc<A>, StateLayout<A>)>) {
        // Keep `A` concrete under bootstrap compilers that do not propagate transitive Drop through `VerifiedStageB<A>`.
        let _ = core::any::type_name::<A>();
        (self.func, self.coroutine)
    }
}

#[derive(Clone, Copy, Debug)]
pub struct StageBOpts {
    pub ptr_bits: u32,
    pub conv: Conv,
    pub coroutine_ty: Option<AirTy>,
}

#[derive(Clone, Copy, Default)]
struct LocalState {
    slot: Option<SlotId>,
    value: Option<Ssa>,
    value_gen: u32,
    param: Option<Ssa>,
    ty: Option<Ty>,
    root_place: Option<PlaceId>,
    address_taken: bool,
    align_log: u8,
}

#[derive(Clone, Copy)]
struct BlockLiveness<'a> {
    ssa_locals: &'a [u32],
    live_in: &'a [u64],
    words: usize,
}

impl BlockLiveness<'_> {
    #[inline]
    fn has_params(self) -> bool {
        self.words != 0
    }

    #[inline]
    fn try_for_each_live_in(
        self,
        block: usize,
        mut visit: impl FnMut(usize) -> Result<(), StageBError>,
    ) -> Result<(), StageBError> {
        if self.words == 0 {
            return Ok(());
        }
        let row = block.checked_mul(self.words)
            .and_then(|base| self.live_in.get(base..))
            .and_then(|tail| tail.get(..self.words))
            .ok_or(StageBError::Unsupported { statement: 0, operation: "SSA block" })?;
        for (w_idx, &raw_word) in row.iter().enumerate() {
            let mut word = raw_word;
            while word != 0 {
                let bit = idx(word.trailing_zeros());
                word &= word - 1;
                let ssa_idx = w_idx * 64 + bit;
                let local = self.ssa_locals.get(ssa_idx)
                    .ok_or(StageBError::Unsupported { statement: 0, operation: "SSA local" })?;
                visit(idx(*local))?;
            }
        }
        Ok(())
    }
}

// For liveness a skipped destructor only transfers control. Retaining its
// uses would spill the owner or thread a dead allocator through SSA.
fn executable_stmt(stmt: StmtKind, index: usize, skipped: &[bool]) -> StmtKind {
    if let StmtKind::DropWith { next, .. } = stmt {
        if skipped.get(index) == Some(&true) {
            return StmtKind::Goto(next);
        }
    }
    stmt
}

fn for_each_air_block_succ(
    view: LoweringView<'_>,
    stmts: Range,
    skipped: &[bool],
    visit: impl FnMut(u32, bool),
) {
    if stmts.start >= stmts.end {
        return;
    }
    let index = idx(stmts.end - 1);
    let last = executable_stmt(view.statement_at(index).kind, index, skipped);
    blaze_typeck::typed_body::air_stmt_succs(view.cases, last, visit);
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DropBlock {
    Unreachable,
    Inline,
    Separate,
    Visiting,
    Redirect(usize),
}

// Keep shared cleanup suffixes and coroutine entry points. A normal
// continuation reached only by a skipped drop can use its predecessor's
// SSA values directly, even when AIR block numbers are out of order.
fn blocks_after_elision(
    view: LoweringView<'_>, skipped: &[bool], affected: &[Range], plan: Option<CoroutinePlan>,
) -> Result<Vec<DropBlock>, StageBError> using alloc: Alloc<'_> {
    let allocation = StageBError::allocation(0, "drop cleanup reachability");
    let mut seen = scratch(Vec::try_from_elem(DropBlock::Unreachable, view.blocks.len()).map_err(allocation)?, alloc);
    let mut pending = scratch(Vec::try_with_capacity(view.blocks.len()).map_err(allocation)?, alloc);
    let mut invalid = false;
    let mut visit = |target: u32, fold: bool, pending: &mut Vec<usize>| {
        if let Some(mark) = seen.get_mut(idx(target)) {
            if *mark == DropBlock::Unreachable {
                *mark = if fold && view.blocks.get(idx(target)).map_or(false, |b| b.kind == AirBlockKind::Normal) {
                    DropBlock::Inline
                } else {
                    DropBlock::Separate
                };
                with alloc = alloc { pending.push(idx(target)); }
            } else {
                *mark = DropBlock::Separate;
            }
        } else {
            invalid = true;
        }
    };
    visit(0, false, &mut pending);
    if let Some(plan) = plan {
        for root in [Some(plan.unresumed), plan.panic_returned, plan.panic_panicked].into_iter().flatten() {
            visit(root.0, false, &mut pending);
        }
    }
    while let Some(index) = pending.pop() {
        let block = view.blocks.get(index).ok_or(StageBError::CoroutineLayout)?;
        let fold = block.stmts.end.checked_sub(1).and_then(|last| skipped.get(idx(last))) == Some(&true);
        for_each_air_block_succ(view, block.stmts, skipped, |target, _| visit(target, fold, &mut pending));
    }
    if invalid {
        return Err(StageBError::Unsupported { statement: 0, operation: "drop cleanup successor" });
    }
    // A standalone drop can also lead to a shared join. Redirect incoming
    // edges through chains of such blocks. Their live-ins equal the join's.
    // Reuse the worklist to compress each path once, keeping a real block
    // for an all-drop cycle, landing pad or coroutine dispatch target.
    let error = || StageBError::Unsupported { statement: 0, operation: "drop continuation" };
    for start in 1..seen.len() {
        if seen.get(start) != Some(&DropBlock::Separate) {
            continue;
        }
        let mut current = start;
        let target = loop {
            let mark = seen.get_mut(current).ok_or_else(error)?;
            match *mark {
                DropBlock::Redirect(target) => break target,
                DropBlock::Visiting => break current,
                DropBlock::Unreachable => return Err(error()),
                DropBlock::Separate | DropBlock::Inline => {}
            }
            let block = view.blocks.get(current).ok_or_else(error)?;
            let stmts = block.stmts;
            if current == 0 || block.kind != AirBlockKind::Normal
                || stmts.end.checked_sub(stmts.start) != Some(1)
                || skipped.get(idx(stmts.start)) != Some(&true)
                || plan.map_or(false, |p| {
                    [Some(p.unresumed), p.panic_returned, p.panic_panicked]
                        .into_iter().flatten().any(|root| root.index() == current)
                })
            {
                break current;
            }
            let StmtKind::DropWith { place, next, .. } = view.statement_at(idx(stmts.start)).kind else {
                return Err(error());
            };
            // Redirecting this edge would bypass the flag stores on the drop path.
            if affected.get(place.index()).is_some_and(|range| range.start < range.end) {
                break current;
            }
            *mark = DropBlock::Visiting;
            pending.push(current);
            current = next.index();
        };
        while let Some(index) = pending.pop() {
            *seen.get_mut(index).ok_or_else(error)? = DropBlock::Redirect(target);
        }
        *seen.get_mut(target).ok_or_else(error)? = DropBlock::Separate;
    }
    Ok(LinearGuard::dismiss(seen))
}

/// Backward bitset liveness over SSA-promoted block-param candidates (`O(B * words)` storage,
/// worklist fixpoint). Returns a flat `num_blocks * words` `live_in` bitset.
fn compute_block_liveness(
    view: LoweringView<'_>,
    skipped: &[bool],
    ssa_locals: &[u32],
    return_local: Option<u32>,
    _stats: &mut StageBStats,
) -> Result<Vec<u64>, StageBError> using alloc: Alloc<'_> {
    const NO_SSA: u32 = u32::MAX;
    let num_blocks = view.blocks.len();
    let num_ssa = ssa_locals.len();
    let words = num_ssa / 64 + usize::from(num_ssa % 64 != 0);
    if num_blocks <= 1 || words == 0 {
        return Ok(Vec::new());
    }
    let allocation = StageBError::allocation(0, "SSA liveness allocation");
    let mut local_to_ssa = scratch(Vec::try_from_elem(NO_SSA, view.locals.len()).map_err(allocation)?, alloc);
    for (ssa_idx, &local_idx) in ssa_locals.iter().enumerate() {
        let slot = local_to_ssa.get_mut(idx(local_idx))
            .ok_or(StageBError::Unsupported { statement: 0, operation: "SSA local" })?;
        *slot = u32::try_from(ssa_idx)
            .map_err(|_| StageBError::Unsupported { statement: 0, operation: "SSA index" })?;
    }
    let total_words = num_blocks.checked_mul(words)
        .filter(|&n| n <= (usize::MAX >> 1) / core::mem::size_of::<u64>())
        .ok_or(StageBError::Unsupported { statement: 0, operation: "SSA bitset size" })?;
    let mut use_bits = scratch(Vec::try_from_elem(0u64, total_words).map_err(allocation)?, alloc);
    let mut def_bits = scratch(Vec::try_from_elem(0u64, total_words).map_err(allocation)?, alloc);
    let mut resume_kill = scratch(Vec::try_from_elem(NO_SSA, num_blocks).map_err(allocation)?, alloc);

    #[inline]
    fn bit_word(bits: &mut [u64], base: usize, ssa_idx: u32) -> Result<&mut u64, StageBError> {
        let i = idx(ssa_idx);
        base.checked_add(i >> 6).and_then(|index| bits.get_mut(index))
            .ok_or(StageBError::Unsupported { statement: 0, operation: "SSA bitset word" })
    }

    let row_of = |place: PlaceId| view.places.get(place.index()).ok_or(StageBError::Place { place });
    let ssa_of = |local: Local| local_to_ssa.get(local.index()).copied()
        .ok_or(StageBError::Unsupported { statement: 0, operation: "SSA local" });
    let operands_of = |range: Range| view.operands.get(range.range())
        .ok_or(StageBError::Unsupported { statement: 0, operation: "SSA operands" });
    for (b, block) in view.blocks.iter().copied().enumerate() {
        let base = b * words;
        let kill = resume_kill.get_mut(b)
            .ok_or(StageBError::Unsupported { statement: block.stmts.start, operation: "SSA resume block" })?;
        let mark_use_local = |local: Local, use_bits: &mut [u64]| -> Result<(), StageBError> {
            let ssa = ssa_of(local)?;
            if ssa != NO_SSA {
                *bit_word(use_bits, base, ssa)? |= 1u64 << (ssa & 63);
            }
            Ok(())
        };
        let mark_use_place = |mut place: PlaceId, use_bits: &mut [u64]| -> Result<(), StageBError> {
            for _ in 0..view.places.len() {
                let row = row_of(place)?;
                if let Some(Proj::Index(idx_local)) = row.projection {
                    mark_use_local(idx_local, use_bits)?;
                }
                match row.parent {
                    Some(parent) => place = parent,
                    None => return mark_use_local(row.local, use_bits),
                }
            }
            Err(StageBError::Place { place })
        };
        let mark_dest_write = |dest: PlaceId, use_bits: &mut [u64], def_bits: &mut [u64]| -> Result<(), StageBError> {
            let row = row_of(dest)?;
            if row.parent.is_some() {
                return mark_use_place(dest, use_bits);
            }
            let ssa = ssa_of(row.local)?;
            if ssa != NO_SSA {
                let mask = 1u64 << (ssa & 63);
                *bit_word(use_bits, base, ssa)? &= !mask;
                *bit_word(def_bits, base, ssa)? |= mask;
            }
            Ok(())
        };
        let mark_use_operand = |op: Operand, use_bits: &mut [u64]| match op {
            Operand::Copy(place) | Operand::Move(place) => mark_use_place(place, use_bits),
            Operand::Const(_) => Ok(()),
        };
        let mark_use_callee = |callee: CalleeId, use_bits: &mut [u64]| {
            let row = view.callees.get(callee.index()).copied()
                .ok_or(StageBError::Witness { callee })?;
            match row {
                Callee::FnItem { .. } | Callee::Method { .. } | Callee::Intrinsic { .. } => Ok(()),
                Callee::Value(op) | Callee::WitnessMethod { witness: op, .. } => mark_use_operand(op, use_bits),
            }
        };
        let mark_use_value = |value: Value, use_bits: &mut [u64]| match value {
            Value::Use(op)
            | Value::Unary { operand: op, .. }
            | Value::Cast { operand: op, .. }
            | Value::Repeat { operand: op, .. } => mark_use_operand(op, use_bits),
            Value::Binary { lhs, rhs, .. } | Value::CheckedBinary { lhs, rhs, .. } => {
                mark_use_operand(lhs, use_bits)?;
                mark_use_operand(rhs, use_bits)
            }
            Value::RawAddress { place, .. } | Value::Len(place) | Value::Discriminant(place) => {
                mark_use_place(place, use_bits)
            }
            Value::Aggregate { operands, .. } | Value::FormatArgs { args: operands, .. } => {
                for &op in operands_of(operands)? {
                    mark_use_operand(op, use_bits)?;
                }
                Ok(())
            }
            Value::SizeOf(_) | Value::AlignOf(_) | Value::ThreadLocalAddr(_) | Value::OffsetOf { .. } => Ok(()),
        };

        if idx(block.stmts.end) > view.stmt_len() || block.stmts.start > block.stmts.end {
            return Err(StageBError::Unsupported { statement: block.stmts.start, operation: "SSA statements" });
        }
        for stmt_idx in block.stmts.range().rev() {
            match executable_stmt(view.statement_at(stmt_idx).kind, stmt_idx, skipped) {
                StmtKind::Assign { dest, value } => {
                    mark_dest_write(dest, use_bits.as_mut_slice(), def_bits.as_mut_slice())?;
                    mark_use_value(value, use_bits.as_mut_slice())?;
                }
                StmtKind::BorrowPlace { dest, place, .. }
                | StmtKind::LoadPlace { dest, place }
                | StmtKind::MovePlace { dest, place } => {
                    mark_dest_write(dest, use_bits.as_mut_slice(), def_bits.as_mut_slice())?;
                    mark_use_place(place, use_bits.as_mut_slice())?;
                }
                StmtKind::StorePlace { place, value } => {
                    mark_dest_write(place, use_bits.as_mut_slice(), def_bits.as_mut_slice())?;
                    mark_use_operand(value, use_bits.as_mut_slice())?;
                }
                StmtKind::MakeClosure { dest, callee, captures, .. } => {
                    mark_dest_write(dest, use_bits.as_mut_slice(), def_bits.as_mut_slice())?;
                    mark_use_callee(callee, use_bits.as_mut_slice())?;
                    for &op in operands_of(captures)? {
                        mark_use_operand(op, use_bits.as_mut_slice())?;
                    }
                }
                StmtKind::CallPoly { callee, witness_args, using_args, args, dest, next, unwind } => {
                    if let Some(dest) = dest {
                        if next.is_some() {
                            if matches!(unwind, Unwind::Cleanup(_)) {
                                let row = row_of(dest)?;
                                if row.parent.is_none() {
                                    let ssa = ssa_of(row.local)?;
                                    if ssa != NO_SSA {
                                        *kill = ssa;
                                    }
                                } else {
                                    mark_use_place(dest, use_bits.as_mut_slice())?;
                                }
                            } else {
                                mark_dest_write(dest, use_bits.as_mut_slice(), def_bits.as_mut_slice())?;
                            }
                        } else if row_of(dest)?.parent.is_some() {
                            mark_use_place(dest, use_bits.as_mut_slice())?;
                        }
                    }
                    mark_use_callee(callee, use_bits.as_mut_slice())?;
                    for &op in operands_of(witness_args)? {
                        mark_use_operand(op, use_bits.as_mut_slice())?;
                    }
                    for &op in operands_of(using_args)? {
                        mark_use_operand(op, use_bits.as_mut_slice())?;
                    }
                    for &op in operands_of(args)? {
                        mark_use_operand(op, use_bits.as_mut_slice())?;
                    }
                }
                StmtKind::TailCall { callee, args } => {
                    mark_use_callee(callee, use_bits.as_mut_slice())?;
                    for &op in operands_of(args)? {
                        mark_use_operand(op, use_bits.as_mut_slice())?;
                    }
                }
                StmtKind::Intrinsic { callee, args, dest, next, unwind } => {
                    if let Some(dest) = dest {
                        if next.is_some() {
                            if matches!(unwind, Unwind::Cleanup(_)) {
                                let row = row_of(dest)?;
                                if row.parent.is_none() {
                                    let ssa = ssa_of(row.local)?;
                                    if ssa != NO_SSA {
                                        *kill = ssa;
                                    }
                                } else {
                                    mark_use_place(dest, use_bits.as_mut_slice())?;
                                }
                            } else {
                                mark_dest_write(dest, use_bits.as_mut_slice(), def_bits.as_mut_slice())?;
                            }
                        } else if row_of(dest)?.parent.is_some() {
                            mark_use_place(dest, use_bits.as_mut_slice())?;
                        }
                    }
                    mark_use_callee(callee, use_bits.as_mut_slice())?;
                    for &op in operands_of(args)? {
                        mark_use_operand(op, use_bits.as_mut_slice())?;
                    }
                }
                StmtKind::InlineAsm { operands, outputs, next, unwind, .. } => {
                    if next.is_some() {
                        let outputs = view.asm_outputs.get(outputs.range())
                            .ok_or(StageBError::Unsupported { statement: block.stmts.start, operation: "SSA outputs" })?;
                        for &out in outputs.iter().rev() {
                            if let Some(dest) = out {
                                if matches!(unwind, Unwind::Cleanup(_)) {
                                    if row_of(dest)?.parent.is_some() {
                                        mark_use_place(dest, use_bits.as_mut_slice())?;
                                    }
                                } else {
                                    mark_dest_write(dest, use_bits.as_mut_slice(), def_bits.as_mut_slice())?;
                                }
                            }
                        }
                    }
                    for &op in operands_of(operands)? {
                        mark_use_operand(op, use_bits.as_mut_slice())?;
                    }
                }
                StmtKind::DropPlace { place, .. } => mark_use_place(place, use_bits.as_mut_slice())?,
                StmtKind::DropWith { place, ctx, .. } => {
                    mark_use_place(place, use_bits.as_mut_slice())?;
                    mark_use_local(ctx, use_bits.as_mut_slice())?;
                }
                StmtKind::SetDiscriminant { place, .. } => mark_use_place(place, use_bits.as_mut_slice())?,
                StmtKind::SwitchInt { on, cases, .. } => {
                    if view.cases.get(cases.range()).is_none() {
                        return Err(StageBError::Unsupported { statement: block.stmts.start, operation: "SSA cases" });
                    }
                    mark_use_operand(on, use_bits.as_mut_slice())?;
                }
                StmtKind::Assume(on)
                | StmtKind::RefineCheck { cond: on, .. } => mark_use_operand(on, use_bits.as_mut_slice())?,
                StmtKind::Assert { cond, msg, .. } => {
                    mark_use_operand(cond, use_bits.as_mut_slice())?;
                    for &op in operands_of(msg)? {
                        mark_use_operand(op, use_bits.as_mut_slice())?;
                    }
                }
                StmtKind::Return => {
                    if let Some(ret) = return_local {
                        mark_use_local(Local(ret), use_bits.as_mut_slice())?;
                    }
                }
                StmtKind::Suspend { kind, .. } => match kind {
                    SuspendKind::Await => {}
                    SuspendKind::Do { operand, dest } => {
                        let row = row_of(dest)?;
                        if row.parent.is_none() {
                            let ssa = ssa_of(row.local)?;
                            if ssa != NO_SSA {
                                *kill = ssa;
                            }
                        } else {
                            mark_use_place(dest, use_bits.as_mut_slice())?;
                        }
                        mark_use_operand(operand, use_bits.as_mut_slice())?;
                    }
                },
                StmtKind::Goto(_)
                | StmtKind::StorageLive(_)
                | StmtKind::StorageDead(_)
                | StmtKind::Resume
                | StmtKind::Unreachable
                | StmtKind::Terminate
                | StmtKind::Cancelled
                | StmtKind::Deinit(_)
                | StmtKind::TwoPhaseActivate(_)
                | StmtKind::FakeRead(_)
                | StmtKind::Defer(_)
                | StmtKind::Nop => {}
            }
        }
    }

    let offsets_len = num_blocks.checked_add(1)
        .ok_or(StageBError::Unsupported { statement: 0, operation: "predecessor count" })?;
    let mut pred_offsets = scratch(Vec::try_from_elem(0u32, offsets_len).map_err(allocation)?, alloc);
    // Each offset is a prefix of the edge count. Bound both the u32 prefix
    // sum and the byte size of the eventual predecessor allocation.
    let edge_limit = idx(u32::MAX).min((usize::MAX >> 1) / core::mem::size_of::<(u32, u32)>());
    let mut total_edges = 0usize;
    for block in view.blocks {
        let mut error = None;
        for_each_air_block_succ(view, block.stmts, skipped, |succ, _| {
            let succ = idx(succ);
            if total_edges == edge_limit {
                error = Some("predecessor edge count");
            } else if let Some(count) = succ.checked_add(1).and_then(|i| pred_offsets.get_mut(i)) {
                *count += 1;
                total_edges += 1;
            } else {
                error = Some("SSA successor");
            }
        });
        if let Some(operation) = error {
            return Err(StageBError::Unsupported { statement: 0, operation });
        }
    }
    let mut prefix = 0u32;
    for offset in pred_offsets.iter_mut() {
        prefix += *offset;
        *offset = prefix;
    }
    // A normal return defines its destination. An unwind edge from the same
    // statement carries the old value, so keep the kill on the edge.
    let mut pred_edges = scratch(Vec::try_from_elem((0u32, NO_SSA), total_edges).map_err(allocation)?, alloc);
    let edge_error = || StageBError::Unsupported { statement: 0, operation: "SSA predecessor edge" };
    let starts = pred_offsets.get(..num_blocks).ok_or_else(edge_error)?;
    let mut cursor = scratch(Vec::try_from_slice(starts).map_err(allocation)?, alloc);
    for (b, block) in view.blocks.iter().enumerate() {
        let pred = u32::try_from(b)
            .map_err(|_| StageBError::Unsupported { statement: 0, operation: "predecessor block" })?;
        let kill = *resume_kill.get(b).ok_or_else(edge_error)?;
        let mut error = None;
        for_each_air_block_succ(view, block.stmts, skipped, |succ, is_resume| {
            let Some(pos) = cursor.get_mut(idx(succ)) else {
                error = Some(edge_error());
                return;
            };
            let Some(edge) = pred_edges.get_mut(idx(*pos)) else {
                error = Some(edge_error());
                return;
            };
            *pos += 1;
            *edge = (pred, if is_resume { kill } else { NO_SSA });
        });
        if let Some(error) = error {
            return Err(error);
        }
    }

    // Propagate new bits to predecessors. Pulling all successors each time
    // one changes rescans a wide switch once per arm. Reuse the use sets
    // as pending deltas: a nonzero word has exactly one worklist entry.
    let mut live_in = scratch(Vec::try_from_slice(use_bits.as_slice()).map_err(allocation)?, alloc);
    let mut pending = use_bits;
    let mut worklist = scratch(Vec::try_with_capacity(num_blocks).map_err(allocation)?, alloc);
    for (index, &bits) in pending.iter().enumerate() {
        if bits != 0 {
            worklist.try_push(index).map_err(|refused| allocation(refused.why))?;
        }
    }
    while let Some(index) = worklist.pop() {
        let block = index / words;
        let word = index % words;
        let word_error = || StageBError::Unsupported { statement: 0, operation: "SSA worklist word" };
        let delta = core::mem::take(pending.get_mut(index).ok_or_else(word_error)?);
        let start = idx(*pred_offsets.get(block).ok_or_else(edge_error)?);
        let end = idx(*pred_offsets.get(block + 1).ok_or_else(edge_error)?);
        #[cfg(test)]
        {
            _stats.liveness_edges += end - start;
        }
        for &(pred, kill) in pred_edges.get(start..end).ok_or_else(edge_error)? {
            let dest = idx(pred) * words + word;
            let defined = *def_bits.get(dest).ok_or_else(word_error)?;
            let live = live_in.get_mut(dest).ok_or_else(word_error)?;
            let mut added = delta & !(defined | *live);
            if kill != NO_SSA && (idx(kill) >> 6) == word {
                added &= !(1u64 << (kill & 63));
            }
            if added != 0 {
                *live |= added;
                let queued = pending.get_mut(dest).ok_or_else(word_error)?;
                if *queued == 0 {
                    worklist.try_push(dest).map_err(|refused| allocation(refused.why))?;
                }
                *queued |= added;
            }
        }
    }
    Ok(LinearGuard::dismiss(live_in))
}

#[derive(Clone, Copy)]
struct LocalLayout {
    size: u64,
    align_log: u8,
    ty: Option<Ty>,
}

/// Defer address emission until after ZST and register-local checks, retaining the
/// decoded byte field even when it is the container for a nested bitfield.
enum BytePlace {
    Other(PlaceId),
    Field { id: PlaceId, parent: PlaceId, base_ty: AirTy, offset: u64 },
}

struct PlaceAddress {
    data: Ssa,
    metadata: Option<Ssa>,
}

impl PlaceAddress {
    fn thin(data: Ssa) -> Self {
        Self { data, metadata: None }
    }
}

#[derive(Clone, Copy)]
struct Blocks {
    entry: Block,
    body: Block,
}

fn scratch<'a, T>(
    value: Vec<T>,
    alloc: Alloc<'a>,
) -> LinearGuard<Vec<T>, impl FnOnce(Vec<T>) + 'a> {
    LinearGuard::new(value, move |v| v.drop_with(alloc))
}

#[cfg(test)]
pub(crate) fn lower_stage_a_to_b<'a>(
    body: &blaze_typeck::typed_body::VerifiedAirBody<'_>,
    cx: &mut impl StageBLowerCx,
    opts: StageBOpts,
) -> Result<VerifiedStageB<Alloc<'a>>, StageBError>
using alloc: Alloc<'a> {
    lower_lowering_to_b_with_allocator(body.as_lowering(), LoweringHints::default(), cx, opts, alloc, alloc)
}

/// Materialize verified LIR from borrowed AIR in logical statement order.
pub fn lower_lowering_to_b_with_allocator<A: Allocator + Copy>(
    body: VerifiedLowering<'_>,
    hints: LoweringHints<'_>,
    cx: &mut impl StageBLowerCx,
    opts: StageBOpts,
    output: A,
    scratch_alloc: Alloc<'_>,
) -> Result<VerifiedStageB<A>, StageBError> {
    let mut slot_names = scratch(Vec::new(), scratch_alloc);
    let PreparedStageB { builder, coroutine, mut stats } = with alloc = scratch_alloc {
        emit_stage_a(
            body,
            hints,
            cx,
            opts,
            Builder::with_sink(opts.ptr_bits, output, FuncSink::new_in(output)),
            Some(&mut *slot_names),
        )
    }?;
    let func = finish_verified(builder)?;
    stats.verified_func_materializations += 1;
    if let Some((shape, plan, panics)) = coroutine {
        let (poll, drop, layout) = if let Some(machine) = plan.do_machine {
            let machine = coroutine_machine::split_machine(func.view(), MachineShape {
                state_param: shape.state_param,
                prefix_size: shape.prefix_size,
                prefix_align: shape.prefix_align,
                unresumed: shape.unresumed,
                grace_max_steps: machine.grace_max_steps,
            }, output).map_err(StageBError::Machine)?;
            (machine.step, machine.on_cancel, machine.layout)
        } else if let Some(region) = plan.region {
            let region = Region {
                start: region.start,
                end: region.end,
                tag_offset: region.tag_offset,
                tag_ty: region.tag_ty,
                size: region.size,
                align: region.align,
            };
            let split = coroutine::split_in(
                func.view(),
                shape,
                panics,
                region,
                slot_names.as_slice(),
                output,
            ).map_err(StageBError::Coroutine)?;
            (split.poll, split.drop, split.layout)
        } else {
            let split = coroutine::split_with(func.view(), shape, panics, output)
                .map_err(StageBError::Coroutine)?;
            (split.poll, split.drop, split.layout)
        };
        if let Some((offset, ty)) = plan.expected_tag {
            if layout.tag_offset != offset || layout.tag_ty != ty {
                return Err(StageBError::CoroutineLayout);
            }
        }
        let func = VerifiedFunc::new(poll).map_err(StageBError::Verify)?;
        let glue = VerifiedFunc::new(drop).map_err(StageBError::Verify)?;
        stats.verified_func_materializations += 2;
        seal(&func)?;
        seal(&glue)?;
        Ok(VerifiedStageB { func, coroutine: Some((glue, layout)), stats })
    } else {
        seal(&func)?;
        Ok(VerifiedStageB { func, coroutine: None, stats })
    }
}

struct PreparedStageB<A: Allocator + Clone, S: Sink<A>> {
    builder: Builder<A, S>,
    coroutine: Option<(Shape, CoroutinePlan, Panics)>,
    stats: StageBStats,
}

fn emit_stage_a<A: Allocator + Clone, S: Sink<A>>(
    body: VerifiedLowering<'_>,
    hints: LoweringHints<'_>,
    cx: &mut impl StageBLowerCx,
    opts: StageBOpts,
    builder: Builder<A, S>,
    slot_names: Option<&mut Vec<SlotName>>,
) -> Result<PreparedStageB<A, S>, StageBError>
using alloc: Alloc<'_> {
    body.with_tys(alloc, |tys| emit_lowering(body.view(), tys, hints, cx, opts, builder, slot_names))
}

fn emit_lowering<A: Allocator + Clone, S: Sink<A>>(
    view: LoweringView<'_>,
    tys: &PortableTys,
    hints: LoweringHints<'_>,
    cx: &mut impl StageBLowerCx,
    opts: StageBOpts,
    mut builder: Builder<A, S>,
    mut slot_names: Option<&mut Vec<SlotName>>,
) -> Result<PreparedStageB<A, S>, StageBError>
using alloc: Alloc<'_> {
    if !matches!(opts.ptr_bits, 32 | 64) {
        return Err(StageBError::Unsupported { statement: 0, operation: "pointer width" });
    }
    let mut locals = scratch(
        Vec::try_from_elem(LocalState::default(), view.locals.len())
            .map_err(StageBError::allocation(0, "local state allocation"))?,
        alloc,
    );
    if let Some(roots) = hints.root_places {
        if roots.len() != locals.len() {
            return Err(StageBError::Unsupported { statement: 0, operation: "root place count" });
        }
    } else {
        for (index, place) in view.places.iter().enumerate() {
            if place.parent.is_none() {
                let id = PlaceId(u32::try_from(index)
                    .map_err(|_| StageBError::Unsupported { statement: 0, operation: "place index" })?);
                let state = locals.get_mut(place.local.index()).ok_or(StageBError::Place { place: id })?;
                state.root_place.get_or_insert(id);
            }
        }
    }
    let return_local = view.locals.iter().position(|row| row.kind == LocalKind::Return)
        .map(u32::try_from).transpose()
        .map_err(|_| StageBError::Unsupported { statement: 0, operation: "return local" })?
        .map(Local);
    let mut drop_cleanup = false;
    let mut skipped = scratch(Vec::new(), alloc);
    let mut elided_bump_drops = 0u32;
    for index in 0..view.stmt_len() {
        let row = view.statement_at(index);
        let address = match row.kind {
            StmtKind::BorrowPlace { place, .. } => Some(place),
            StmtKind::Assign { value, .. } => match value {
                Value::RawAddress { place, .. } => Some(place),
                Value::Use(_)
                | Value::Binary { .. }
                | Value::CheckedBinary { .. }
                | Value::Unary { .. }
                | Value::Cast { .. }
                | Value::Aggregate { .. }
                | Value::Repeat { .. }
                | Value::Len(_)
                | Value::Discriminant(_)
                | Value::SizeOf(_)
                | Value::AlignOf(_)
                | Value::ThreadLocalAddr(_)
                | Value::OffsetOf { .. }
                | Value::FormatArgs { .. } => None,
            },
            StmtKind::DropPlace { place, unwind, .. } => {
                drop_cleanup |= matches!(unwind, Unwind::Cleanup(_));
                let row = view.places.get(place.index()).ok_or(StageBError::Place { place })?;
                (cx.needs_drop(row.ty, tys) != NeedsDrop::No).then_some(place)
            }
            StmtKind::DropWith { place, unwind, .. } => {
                let statement = u32::try_from(index).map_err(|_| StageBError::Unsupported {
                    statement: 0, operation: "contextual drop index",
                })?;
                let bump = if let Some(owner) = crate::drop_lower::bump_drop_candidate(row.kind) {
                    let ty = view.places.get(owner.index()).ok_or(StageBError::Place { place: owner })?.ty;
                    crate::drop_lower::elides_bump_drop(row.kind, cx.needs_drop(ty, tys))
                } else {
                    false
                };
                if bump || cx.drop_state(statement)? == DropState::Uninit {
                    if skipped.is_empty() {
                        skipped.try_resize(view.stmt_len(), false)
                            .map_err(StageBError::allocation(statement, "skipped drops"))?;
                    }
                    *skipped.get_mut(index).ok_or(StageBError::MissingDropState { statement })? = true;
                    elided_bump_drops = elided_bump_drops.checked_add(u32::from(bump))
                        .ok_or(StageBError::Unsupported { statement, operation: "elided bump drop count" })?;
                    None
                } else {
                    drop_cleanup |= matches!(unwind, Unwind::Cleanup(_));
                    Some(place)
                }
            }
            StmtKind::Nop
            | StmtKind::TwoPhaseActivate(_)
            | StmtKind::LoadPlace { .. }
            | StmtKind::StorePlace { .. }
            | StmtKind::MovePlace { .. }
            | StmtKind::StorageLive(_)
            | StmtKind::StorageDead(_)
            | StmtKind::CallPoly { .. }
            | StmtKind::MakeClosure { .. }
            | StmtKind::Suspend { .. }
            | StmtKind::SwitchInt { .. }
            | StmtKind::Goto(_)
            | StmtKind::Return
            | StmtKind::Resume
            | StmtKind::Unreachable
            | StmtKind::InlineAsm { .. }
            | StmtKind::Intrinsic { .. }
            | StmtKind::Assert { .. }
            | StmtKind::Assume(_)
            | StmtKind::RefineCheck { .. }
            | StmtKind::SetDiscriminant { .. }
            | StmtKind::Cancelled
            | StmtKind::Terminate
            | StmtKind::FakeRead(_)
            | StmtKind::Deinit(_)
            | StmtKind::Defer(_)
            | StmtKind::TailCall { .. } => None,
        };
        if let Some(mut place) = address {
            let mut remaining = view.places.len();
            loop {
                remaining = remaining.checked_sub(1).ok_or(StageBError::Place { place })?;
                let row = view.places.get(place.index()).ok_or(StageBError::Place { place })?;
                if matches!(row.projection, Some(Proj::Deref | Proj::DerefBox)) {
                    break;
                }
                if let Some(parent) = row.parent {
                    place = parent;
                } else {
                    locals.get_mut(row.local.index()).ok_or(StageBError::Place { place })?.address_taken = true;
                    break;
                }
            }
        }
    }
    let plan = opts.coroutine_ty.map(|ty| cx.coroutine_layout(ty, tys)).transpose()?;
    let (affected, flag_places) = {
        let flags = cx.drop_flags();
        if flags.affected.iter().any(|range| flags.places.get(range.range()).is_none()) {
            return Err(StageBError::Unsupported { statement: 0, operation: "drop flag range" });
        }
        let affected = scratch(
            Vec::try_from_slice(flags.affected)
                .map_err(StageBError::allocation(0, "drop range allocation"))?,
            alloc,
        );
        let places = scratch(
            Vec::try_from_slice(flags.places)
                .map_err(StageBError::allocation(0, "drop place allocation"))?,
            alloc,
        );
        (affected, places)
    };
    let mut drop_slots = scratch(
        Vec::try_with_capacity(flag_places.len())
            .map_err(StageBError::allocation(0, "drop slot allocation"))?,
        alloc,
    );
    let has_region = matches!(plan, Some(plan) if plan.region.is_some());
    for &place in flag_places.iter() {
        let row = view.places.get(place.index()).ok_or(StageBError::Place { place })?;
        let local = view.locals.get(row.local.index()).ok_or(StageBError::Place { place })?;
        let initialized = matches!(local.kind, LocalKind::Param(_));
        let slot = builder.slot(1, 0, SlotKind::Temp);
        if let Some(names) = slot_names.as_deref_mut().filter(|_| has_region) {
            if let Some(offset) = cx.coroutine_drop_flag_offset(place) {
                names.push(SlotName { slot, offset });
            }
        }
        drop_slots.push((slot, initialized));
    }
    let placement = scratch(if skipped.is_empty() {
        Vec::new()
    } else {
        blocks_after_elision(view, &skipped, &affected, plan)?
    }, alloc);
    let mut has_landing = skipped.is_empty() && (drop_cleanup || hints.has_landing == Some(true));
    let mut blocks = scratch(
        Vec::try_with_capacity(view.blocks.len())
            .map_err(StageBError::allocation(0, "block allocation"))?,
        alloc,
    );
    for (index, block) in view.blocks.iter().enumerate() {
        if placement.get(index).map_or(false, |p| *p != DropBlock::Separate) {
            blocks.push(None);
            continue;
        }
        let kind = match block.kind {
            AirBlockKind::Normal => BlockKind::Normal,
            AirBlockKind::Cleanup => BlockKind::Cleanup,
            AirBlockKind::Catch => BlockKind::Catch,
            AirBlockKind::Terminate => BlockKind::Terminate,
        };
        let entry = builder.create_block(kind);
        let body = if kind.is_landing() { builder.create_block(BlockKind::Normal) } else { entry };
        has_landing |= kind.is_landing();
        blocks.push(Some(Blocks { entry, body }));
    }
    let mut call_params = scratch(Vec::new(), alloc);
    let mut call_args = scratch(Vec::new(), alloc);
    let mut edge_args = scratch(Vec::new(), alloc);
    let mut case_ranges = scratch(Vec::new(), alloc);
    let mut intrinsic_inputs = scratch(Vec::new(), alloc);
    let mut asm_outputs = scratch(Vec::new(), alloc);
    let mut saved_flags = scratch(Vec::new(), alloc);
    let mut stmt_temps = scratch(Vec::new(), alloc);
    let mut lower = Lower {
        view,
        tys,
        cx,
        builder,
        current_gen: 1,
        root_places: hints.root_places,
        locals: locals.as_mut_slice(),
        blocks: blocks.as_slice(),
        placement: placement.as_slice(),
        skipped: skipped.as_slice(),
        drop_slots: drop_slots.as_slice(),
        drop_affected: affected.as_slice(),
        stats: StageBStats { elided_bump_drops, ..StageBStats::default() },
        opts,
        plan,
        return_local,
        exception: None,
        return_address: None,
        caller_location: None,
        terminate: None,
        unresumed_lir: None,
        panic_returned_lir: None,
        panic_panicked_lir: None,
        slot_names,
        call_params: &mut *call_params,
        call_args: &mut *call_args,
        edge_args: &mut *edge_args,
        case_ranges: &mut *case_ranges,
        intrinsic_inputs: &mut *intrinsic_inputs,
        asm_outputs: &mut *asm_outputs,
        saved_flags: &mut *saved_flags,
        stmt_temps: &mut *stmt_temps,
        scratch_alloc: alloc,
        statement: 0,
        address_depth: 0,
    };
    lower.emit(has_landing)?;
    let mut stats = lower.stats;
    stats.func_sink_op_block_allocs = lower.builder.sink().allocated_op_block_columns();
    let coroutine_shape = match plan {
        Some(plan) => Some((
            Shape {
                state_param: plan.state_param,
                prefix_size: plan.prefix_size,
                prefix_align: plan.prefix_align,
                unresumed: lower.unresumed_lir.ok_or(StageBError::CoroutineLayout)?,
            },
            plan,
            Panics {
                returned: lower.panic_returned_lir,
                panicked: lower.panic_panicked_lir,
            },
        )),
        None => None,
    };
    Ok(PreparedStageB { builder: lower.builder, coroutine: coroutine_shape, stats })
}

fn finish_verified<A: Allocator + Clone>(
    builder: Builder<A, FuncSink<A>>,
) -> Result<VerifiedFunc<A>, StageBError> {
    let func = builder.finish_sink().map_err(StageBError::Build)?;
    VerifiedFunc::new(func).map_err(|error| StageBError::Build(BuildError::Verify(error)))
}

/// Drive a sink from borrowed AIR without materializing a columnar LIR function.
pub fn lower_lowering_to_sink_in<'a, O, S: LirSink<Alloc<'a>, Out = O> + Sink<Alloc<'a>, State = S>>(
    body: VerifiedLowering<'_>,
    hints: LoweringHints<'_>,
    cx: &mut impl StageBLowerCx,
    opts: StageBOpts,
    sink: S,
    alloc: Alloc<'a>,
) -> Result<(O, StageBStats), StageBError> {
    let view = body.view();
    if opts.coroutine_ty.is_some() || hints.has_suspend.unwrap_or_else(|| {
        (0..view.stmt_len()).any(|index| matches!(
            view.statement_at(index).kind, StmtKind::Suspend { .. } | StmtKind::Cancelled
        ))
    }) {
        return Err(StageBError::CoroutineLayout);
    }
    let PreparedStageB { builder, stats, .. } = with alloc = alloc {
        emit_stage_a(body, hints, cx, opts, Builder::with_sink(opts.ptr_bits, alloc, sink), None)
    }?;
    Ok((builder.finish_sink().map_err(StageBError::Build)?, stats))
}

/// Lower a .do body for a caller that supplies the machine splitter's state budget.
pub fn lower_do_machine_to_lir_with_allocator<A: Allocator + Copy>(
    body: VerifiedLowering<'_>,
    hints: LoweringHints<'_>,
    cx: &mut impl StageBLowerCx,
    opts: StageBOpts,
    output: A,
    scratch: Alloc<'_>,
) -> Result<(VerifiedFunc<A>, MachineShape), StageBError> {
    with alloc = scratch {
        let PreparedStageB { builder, coroutine, .. } = emit_stage_a(
            body,
            hints,
            cx,
            opts,
            Builder::with_sink(opts.ptr_bits, output, FuncSink::new_in(output)),
            None,
        )?;
        let func = finish_verified(builder)?;
        let (shape, plan, _) = coroutine.ok_or(StageBError::CoroutineLayout)?;
        let machine = plan.do_machine.ok_or(StageBError::CoroutineLayout)?;
        Ok((func, MachineShape {
            state_param: shape.state_param,
            prefix_size: shape.prefix_size,
            prefix_align: shape.prefix_align,
            unresumed: shape.unresumed,
            grace_max_steps: machine.grace_max_steps,
        }))
    }
}

fn seal(func: &VerifiedFunc<impl Allocator>) -> Result<(), StageBError> {
    // AIR uses 0x80 for source operations. LIR is a separate opcode space:
    // only its pre-split coroutine operations need an additional stage check.
    if let Some(statement) = func.view().ops.iter().position(|&op| {
        matches!(Op::from_byte(op), Some(Op::Suspend | Op::Cancelled))
    }) {
        return Err(StageBError::Unsupported {
            statement: u32::try_from(statement)
                .map_err(|_| StageBError::Unsupported { statement: 0, operation: "LIR statement index" })?,
            operation: "unsplit coroutine",
        });
    }
    Ok(())
}

fn normalize_const_bits(bits: u128, storage_bits: u32, signed: bool, width: u8) -> u128 {
    let w = u32::from(width);
    if w == 0 || w >= storage_bits || w >= 128 {
        return bits;
    }
    if signed {
        let shift = 128 - w;
        let signed_bits = i128::from_le_bytes((bits << shift).to_le_bytes());
        let sext = u128::from_le_bytes((signed_bits >> shift).to_le_bytes());
        if storage_bits >= 128 {
            sext
        } else {
            sext & ((1u128 << storage_bits) - 1)
        }
    } else {
        bits & ((1u128 << w) - 1)
    }
}

struct Lower<'a, 'b, 's, A: Allocator + Clone, C, S: Sink<A>> {
    view: LoweringView<'b>,
    tys: &'b PortableTys,
    cx: &'a mut C,
    builder: Builder<A, S>,
    locals: &'a mut [LocalState],
    current_gen: u32,
    root_places: Option<&'a [Option<PlaceId>]>,
    blocks: &'a [Option<Blocks>],
    placement: &'a [DropBlock],
    skipped: &'a [bool],
    drop_slots: &'a [(SlotId, bool)],
    drop_affected: &'a [Range],
    stats: StageBStats,
    opts: StageBOpts,
    plan: Option<CoroutinePlan>,
    return_local: Option<Local>,
    exception: Option<SlotId>,
    return_address: Option<Ssa>,
    caller_location: Option<Ssa>,
    terminate: Option<Block>,
    unresumed_lir: Option<Block>,
    panic_returned_lir: Option<Block>,
    panic_panicked_lir: Option<Block>,
    slot_names: Option<&'a mut Vec<SlotName>>,
    call_params: &'a mut Vec<Param>,
    call_args: &'a mut Vec<Ssa>,
    edge_args: &'a mut Vec<Ssa>,
    case_ranges: &'a mut Vec<(u128, Block, core::ops::Range<usize>)>,
    intrinsic_inputs: &'a mut Vec<(AirTy, IntrinsicValue)>,
    asm_outputs: &'a mut Vec<Option<Ty>>,
    saved_flags: &'a mut Vec<Ssa>,
    stmt_temps: &'a mut Vec<SlotId>,
    scratch_alloc: Alloc<'s>,
    address_depth: usize,
    statement: u32,
}

fn align_log(align: u64, ty: AirTy) -> Result<u8, StageBError> {
    if !align.is_power_of_two() {
        return Err(StageBError::Layout { ty });
    }
    u8::try_from(align.trailing_zeros()).map_err(|_| StageBError::Layout { ty })
}

const ZST: Ssa = Ssa(u32::MAX);
const DO_STATUS_ASK: u128 = 0;
const DO_STATUS_DONE: u128 = 1;

impl<'b, A: Allocator + Clone, C: StageBLowerCx, S: Sink<A>> Lower<'_, 'b, '_, A, C, S> {
    // Block-local definitions expire together. Coroutine parameters remain
    // available on every poll until shadowed by a definition in this block.
    fn local_value(&self, index: usize) -> Option<Ssa> {
        let state = self.locals.get(index)?;
        if state.value_gen == self.current_gen {
            state.value
        } else if self.plan.is_some() {
            state.param
        } else {
            None
        }
    }

    fn unsupported(&self, operation: &'static str) -> StageBError {
        StageBError::Unsupported { statement: self.statement, operation }
    }

    fn place(&self, place: PlaceId) -> Result<blaze_typeck::typed_body::Place, StageBError> {
        self.view.places.get(place.index()).copied().ok_or(StageBError::Place { place })
    }

    fn temp_slot(&mut self, size: u32, align: u8) -> SlotId {
        let slot = self.builder.slot(size, align, SlotKind::Temp);
        if self.plan.is_some() {
            self.builder.slot_live(slot);
            with alloc = self.scratch_alloc {
                self.stmt_temps.push(slot);
            }
        }
        slot
    }

    fn end_stmt_temps(&mut self) {
        if self.stmt_temps.is_empty() {
            return;
        }
        for &slot in self.stmt_temps.iter() {
            self.builder.slot_dead(slot);
        }
        self.stmt_temps.clear();
    }

    fn block(&self, block: AirBlock) -> Result<Blocks, StageBError> {
        if block.0 == 0 {
            return Err(self.unsupported("branch to function entry"));
        }
        let mut index = block.index();
        if let Some(DropBlock::Redirect(target)) = self.placement.get(index) {
            index = *target;
        }
        self.blocks.get(index).copied().flatten().ok_or_else(|| self.unsupported("block target"))
    }

    fn local_layout(&mut self, ty: AirTy) -> Result<LocalLayout, StageBError> {
        let layout = self.cx.storage_layout(ty, self.tys)?;
        let align_log = align_log(layout.align, ty)?;
        let lir = match layout.kind {
            LayoutKind::Scalar(scalar) => Some(scalar),
            LayoutKind::Unsized { .. } => return Err(StageBError::Layout { ty }),
            LayoutKind::WidePointer(_)
            | LayoutKind::Aggregate
            | LayoutKind::Array { .. }
            | LayoutKind::Enum(_)
            | LayoutKind::FlatEnum { .. }
            | LayoutKind::Closure { .. } if layout.size == 0 => Some(Ty::NONE),
            LayoutKind::WidePointer(_)
            | LayoutKind::Aggregate
            | LayoutKind::Array { .. }
            | LayoutKind::Enum(_)
            | LayoutKind::FlatEnum { .. }
            | LayoutKind::Closure { .. } => None,
        };
        Ok(LocalLayout { size: layout.size, align_log, ty: lir })
    }

    fn emit(&mut self, throw_storage: bool) -> Result<(), StageBError> using alloc: Alloc<'_> {
        let abi = self.cx.entry_abi(self.opts.conv)?;
        let mut attrs = self.cx.entry_attrs();
        if abi.nounwind {
            attrs.0 |= FnAttrs::NOUNWIND;
        }
        let naked = attrs.0 & FnAttrs::NAKED != 0;
        // Both local statistics count disjoint subsets of this table.
        if u32::try_from(self.view.locals.len()).is_err() {
            return Err(self.unsupported("local count"));
        }
        let param_locals = self.view.locals.iter()
            .filter(|row| matches!(row.kind, LocalKind::Param(_)))
            .count();
        let param_capacity = param_locals.checked_mul(4).and_then(|n| n.checked_add(2))
            .ok_or_else(|| self.unsupported("entry parameter count"))?;
        let mut params = scratch(Vec::try_with_capacity(param_capacity)
            .map_err(StageBError::allocation(self.statement, "entry parameter allocation"))?, alloc);
        let mut arguments = scratch(Vec::try_with_capacity(param_locals)
            .map_err(StageBError::allocation(self.statement, "entry argument allocation"))?, alloc);
        let mut ssa_candidates = scratch(Vec::try_with_capacity(self.view.locals.len())
            .map_err(StageBError::allocation(self.statement, "SSA candidate allocation"))?, alloc);
        let mut registers = CAbiRegisters::default();
        let mut va_list = None;
        let tracks_caller = self.cx.entry_tracks_caller();
        let do_machine = self.plan.map_or(false, |plan| plan.do_machine.is_some());
        let return_pass = if do_machine {
            CallPass::Ignore
        } else if let Some(ret_local) = self.return_local {
            let local = self.view.locals.get(ret_local.index()).ok_or_else(|| self.unsupported("return local"))?;
            self.cx.call_pass(local.ty, self.tys, abi)?
        } else {
            CallPass::Ignore
        };
        let (mut result_regs, mut result_count, hidden) = return_pass.result_registers();
        if let Some(param) = hidden {
            if abi.c_abi {
                registers.note_hidden_param(param);
            }
            params.push(param);
        }
        if throw_storage {
            let size = self.opts.ptr_bits / 8;
            let align = u8::try_from(size.trailing_zeros())
                .map_err(|_| self.unsupported("exception slot alignment"))?;
            self.exception = Some(self.builder.slot(size, align, SlotKind::Temp));
        }
        // Backward `live_in` bitset liveness emits only O(sum |live_in(b)|) block parameters
        // instead of O(B * L). Keep an explicit cap so pathological CFGs where >65,536
        // `(block, local)` pairs are simultaneously live still route through O(B + L) stack slots.
        const MAX_BLOCK_PARAM_MATRIX: u32 = 65_536;
        const MAX_LIVENESS_WORDS: usize = 262_144;
        for (index, local) in self.view.locals.iter().copied().enumerate() {
            let local_index = u32::try_from(index).map_err(|_| self.unsupported("local index"))?;
            let layout = self.local_layout(local.ty)?;
            let pass = match local.kind {
                LocalKind::Param(ordinal) if abi.variadic != Some(ordinal) =>
                    Some(self.cx.call_pass(local.ty, self.tys, abi)?),
                LocalKind::Param(_)
                | LocalKind::Return
                | LocalKind::Var(_)
                | LocalKind::Temp(_)
                | LocalKind::DropFlag(_) => None,
            };
            let state = self.locals.get_mut(index).ok_or(StageBError::Unsupported {
                statement: self.statement, operation: "entry local",
            })?;
            state.ty = layout.ty;
            state.align_log = layout.align_log;
            // Landing blocks accept only the exception pointer. Future poll
            // boundaries leave live locals to the coroutine slot splitter.
            // Entry pointer parameters of a coroutine (`result`, `state`, `cx`)
            // are supplied fresh on every poll and must never be spilled to stack slots.
            let coro_param = self.plan.is_some() && matches!(local.kind, LocalKind::Param(0..=2));
            if coro_param && state.address_taken {
                return Err(StageBError::CoroutineLayout);
            }
            // The caller already owns and passes a private by-value copy under the Rust ABI.
            let incoming_copy = !abi.c_abi && pass == Some(CallPass::Indirect)
                && layout.ty.is_none() && self.plan.is_none() && !throw_storage;
            if !naked && !incoming_copy && !(self.plan.is_some() && layout.size == 0) && (state.address_taken || layout.ty.is_none()
                || ((throw_storage || (self.plan.is_some() && !do_machine)) && layout.size != 0 && !coro_param)
            ) {
                let size = u32::try_from(layout.size).map_err(|_| StageBError::Layout { ty: local.ty })?;
                let kind = if matches!(local.kind, LocalKind::Var(_)) { SlotKind::Named } else { SlotKind::Temp };
                let slot = self.builder.slot(size.max(1), layout.align_log, kind);
                state.slot = Some(slot);
                let local_id = Local(local_index);
                self.cx.note_local_slot(local_id, slot);
                let has_region = self.plan.map_or(false, |plan| plan.region.is_some());
                if let Some(names) = self.slot_names.as_deref_mut().filter(|_| has_region) {
                    if let Some(offset) = self.cx.coroutine_slot_offset(local_id) {
                        names.push(SlotName { slot, offset });
                    }
                }
                self.stats.address_taken_locals += u32::from(state.address_taken);
            } else if !naked && layout.ty.map_or(false, |ty| !ty.is_none()) {
                let is_coro_param = self.plan.is_some()
                    && matches!(local.kind, LocalKind::Param(_))
                    && pass.map_or(false, |p| p != CallPass::Ignore);
                if is_coro_param {
                    self.stats.ssa_promoted_locals += 1;
                } else {
                    let size = u32::try_from(layout.size).map_err(|_| StageBError::Layout { ty: local.ty })?;
                    let kind = if matches!(local.kind, LocalKind::Var(_)) { SlotKind::Named } else { SlotKind::Temp };
                    ssa_candidates.push((local_index, size, layout.align_log, kind));
                }
            }
            if let LocalKind::Param(ordinal) = local.kind {
                let id = Local(local_index);
                let Some(pass) = pass else {
                    if abi.variadic != Some(ordinal) {
                        return Err(self.unsupported("missing parameter ABI"));
                    }
                    va_list = Some((id, local.ty));
                    continue;
                };
                if pass == CallPass::Ignore {
                    continue;
                }
                let pad_gpr = if abi.c_abi {
                    match registers.advance(pass, self.opts.ptr_bits).map_err(|msg| self.unsupported(msg))? {
                        CAbiGprAction::Direct => false,
                        CAbiGprAction::PadX7ThenSpill => true,
                    }
                } else {
                    false
                };
                if pad_gpr {
                    params.push(Param::of(Ty::I64));
                }
                for param in pass.registers(false).into_iter().filter(|param| !param.ty.is_none()) {
                    params.push(param);
                }
                arguments.push((id, pass, pad_gpr));
            }
        }
        let num_blocks = self.view.blocks.len();
        let candidate_count = u32::try_from(ssa_candidates.len()).map_err(|_| self.unsupported("SSA local count"))?;
        let liveness_return_local = if do_machine {
            Some(0u32)
        } else {
            self.return_local.map(|local| local.0)
        };
        let (ssa_locals, live_in_storage, liveness_words) = if ssa_candidates.is_empty() {
            (Vec::new(), Vec::new(), 0)
        } else {
            let candidate_words = ssa_candidates.len() / 64 + usize::from(ssa_candidates.len() % 64 != 0);
            let spill_before_liveness = self.plan.is_none()
                && num_blocks > 1
                && num_blocks.saturating_mul(candidate_words) > MAX_LIVENESS_WORDS;
            let spill_candidates = |lower: &mut Self| -> Result<(), StageBError> {
                for &(index, size, align_log, kind) in ssa_candidates.iter() {
                    let state = lower.locals.get_mut(Local(index).index()).ok_or(StageBError::Unsupported {
                        statement: lower.statement, operation: "SSA spill local",
                    })?;
                    state.slot = Some(lower.builder.slot(size.max(1), align_log, kind));
                }
                Ok(())
            };
            if spill_before_liveness {
                spill_candidates(self)?;
                (Vec::new(), Vec::new(), 0)
            } else if num_blocks <= 1 {
                self.stats.ssa_promoted_locals += candidate_count;
                (Vec::new(), Vec::new(), 0)
            } else {
                let mut ssa_locals = scratch(Vec::try_with_capacity(ssa_candidates.len())
                    .map_err(StageBError::allocation(self.statement, "SSA local allocation"))?, alloc);
                for &(index, _, _, _) in ssa_candidates.iter() {
                    ssa_locals.push(index);
                }
                let computed = scratch(
                    compute_block_liveness(self.view, self.skipped, ssa_locals.as_slice(), liveness_return_local, &mut self.stats)?,
                    alloc,
                );
                // The entry block receives the function arguments, not live-in parameters.
                let total_params = computed.iter().skip(candidate_words).fold(0u32, |sum, word| {
                    sum.saturating_add(word.count_ones())
                });
                if self.plan.is_none() && total_params > MAX_BLOCK_PARAM_MATRIX {
                    spill_candidates(self)?;
                    (Vec::new(), Vec::new(), 0)
                } else {
                    self.stats.ssa_promoted_locals += candidate_count;
                    (LinearGuard::dismiss(ssa_locals), LinearGuard::dismiss(computed), candidate_words)
                }
            }
        };
        let ssa_locals = scratch(ssa_locals, alloc);
        let live_in_storage = scratch(live_in_storage, alloc);
        let liveness = BlockLiveness {
            ssa_locals: ssa_locals.as_slice(),
            live_in: live_in_storage.as_slice(),
            words: liveness_words,
        };
        if abi.variadic.is_some() && va_list.is_none() {
            return Err(self.unsupported("a variadic entry without a VaList local"));
        }
        if do_machine {
            if self.plan.map_or(true, |plan| plan.state_param != 0)
                || params.len() != 3 || params.iter().any(|param| param.ty != Ty::PTR)
            {
                return Err(StageBError::CoroutineLayout);
            }
            result_regs.get_mut(..2).ok_or(StageBError::CoroutineLayout)?.fill(Param::of(Ty::I64));
            result_count = 2;
        }
        let returns = result_regs.get(..result_count).ok_or_else(|| self.unsupported("return register count"))?;
        let caller_location_at = if tracks_caller {
            let witnesses = usize::try_from(self.cx.entry_witnesses())
                .map_err(|_| self.unsupported("entry witness count"))?;
            let param = params.len().checked_sub(witnesses)
                .ok_or_else(|| self.unsupported("tracked entry witness parameters"))?;
            let argument = arguments.len().checked_sub(witnesses)
                .ok_or_else(|| self.unsupported("tracked entry witness arguments"))?;
            params.insert_shift(param, Param::of(Ty::PTR));
            Some(argument)
        } else {
            None
        };
        let sig = self.builder.sig(abi.conv, abi.variadic(), &params, returns);
        self.builder.set_signature(sig);
        self.builder.set_attrs(attrs);
        for (i, row) in self.view.blocks.iter().copied().enumerate() {
            let Some(block) = *self.blocks.get(i).ok_or_else(|| self.unsupported("entry block"))? else {
                // A skipped drop removed this block or inlined it into its predecessor.
                continue;
            };
            if let Some(plan) = self.plan {
                let id = u32::try_from(i).map_err(|_| StageBError::CoroutineLayout)?;
                let is_unresumed = plan.unresumed.0 == id;
                let is_returned = plan.panic_returned.map_or(false, |b| b.0 == id);
                let is_panicked = plan.panic_panicked.map_or(false, |b| b.0 == id);
                if (is_unresumed || is_returned || is_panicked) && block.entry != block.body {
                    return Err(StageBError::CoroutineLayout);
                }
                if is_unresumed {
                    self.unresumed_lir = Some(self.builder.next_block_ordinal());
                }
                if is_returned {
                    self.panic_returned_lir = Some(self.builder.next_block_ordinal());
                }
                if is_panicked {
                    self.panic_panicked_lir = Some(self.builder.next_block_ordinal());
                }
            }
            self.builder.begin(block.entry);
            if block.entry != block.body {
                let exception = self.builder.param(Ty::PTR);
                let slot = self.exception.ok_or_else(|| self.unsupported("missing exception slot"))?;
                let addr = self.builder.slot_addr(slot);
                self.store_mem(exception, addr, 0);
                self.builder.jump((block.body, &[]));
                self.builder.begin(block.body);
            }
            if i == 0 && naked {
                // The signature describes the incoming registers. The assembly owns them.
                for param in params.iter() {
                    self.builder.param(param.ty);
                }
            } else if i == 0 {
                if return_pass.indirect() {
                    self.return_address = Some(self.builder.param(Ty::PTR));
                }
                // Emit all block parameters before any instructions in the entry.
                let mut received = scratch(Vec::try_with_capacity(arguments.len())
                    .map_err(StageBError::allocation(self.statement, "entry register allocation"))?, alloc);
                for (index, &(_, pass, pad_gpr)) in arguments.iter().enumerate() {
                    if caller_location_at == Some(index) {
                        self.caller_location = Some(self.builder.param(Ty::PTR));
                    }
                    if pad_gpr {
                        let _ = self.builder.param(Ty::I64);
                    }
                    let words = pass.registers(false).map(|param| {
                        if param.ty.is_none() { ZST } else { self.builder.param(param.ty) }
                    });
                    received.push(words);
                }
                if caller_location_at == Some(arguments.len()) {
                    self.caller_location = Some(self.builder.param(Ty::PTR));
                }
                for &(slot, initialized) in self.drop_slots {
                    self.store_drop_flag(slot, initialized);
                }
                for (&(local, pass, _), &words) in arguments.iter().zip(received.iter()) {
                    let state = self.locals.get_mut(local.index()).ok_or(StageBError::Unsupported {
                        statement: self.statement, operation: "entry argument local",
                    })?;
                    let [first, ..] = words;
                    state.param = Some(first);
                    if pass == CallPass::Indirect && state.slot.is_none() && state.ty.is_none()
                    {
                        continue;
                    }
                    let place = self.root(local)?;
                    self.write_passed(place, pass, words)?;
                }
                if let Some((local, ty)) = va_list {
                    let place = self.root(local)?;
                    let dest = if self.local_layout(ty)?.ty.is_none() { Some(self.address(place)?) } else { None };
                    if let Some(value) = self.cx.va_start(&mut self.builder, ty, dest)? {
                        self.write(place, value)?;
                    }
                }
                for state in self.locals.iter_mut() {
                    if let Some(ty) = state.ty {
                        if !ty.is_none() && state.slot.is_none() && state.value.is_none() {
                            state.value = Some(self.builder.uninit(ty));
                            state.value_gen = self.current_gen;
                        }
                    }
                }
            } else {
                self.current_gen = self.current_gen.wrapping_add(1);
                if self.current_gen == 0 {
                    for state in self.locals.iter_mut() {
                        state.value_gen = 0;
                    }
                    self.current_gen = 1;
                }
                if liveness.has_params() {
                    liveness.try_for_each_live_in(i, |local_idx| {
                        let state = self.locals.get_mut(local_idx).ok_or(StageBError::Unsupported {
                            statement: self.statement, operation: "live-in local",
                        })?;
                        if let Some(ty) = state.ty {
                            state.value = Some(self.builder.param(ty));
                            state.value_gen = self.current_gen;
                        }
                        Ok(())
                    })?;
                }
            }
            let end = usize::try_from(row.stmts.end)
                .map_err(|_| self.unsupported("block statement range"))?;
            if row.stmts.start > row.stmts.end || end > self.view.stmt_len() {
                return Err(self.unsupported("block statement range"));
            }
            let mut statements = row.stmts.start..row.stmts.end;
            while let Some(index) = statements.next() {
                self.statement = index;
                let index = usize::try_from(index).map_err(|_| self.unsupported("statement index"))?;
                let mut row = *self.view.statement_at(index);
                self.builder.set_loc(self.cx.span_ref(row.span));
                if self.skipped.get(index) == Some(&true) {
                    if let StmtKind::DropWith { place, next, .. } = row.kind {
                        // Even when the destructor is free, the owner is consumed.
                        self.set_drop_flags(place, false)?;
                        if self.placement.get(next.index()) == Some(&DropBlock::Inline) {
                            // Reachable successors without a block have exactly this
                            // incoming edge. No entry or cycle can be inlined twice.
                            let target = self.view.blocks.get(next.index())
                                .ok_or_else(|| self.unsupported("drop continuation"))?;
                            statements = target.stmts.start..target.stmts.end;
                            continue;
                        }
                    }
                }
                row.kind = executable_stmt(row.kind, index, self.skipped);
                let constructor = match row.kind {
                    StmtKind::Assign { value: Value::Aggregate { kind: AggregateKind::Adt(variant), ty, .. }, .. } => {
                        Some((ty, variant))
                    }
                    StmtKind::SetDiscriminant { place, variant } => {
                        Some((self.place(place)?.ty, variant))
                    }
                    StmtKind::Assign { .. }
                    | StmtKind::Nop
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
                    | StmtKind::SwitchInt { .. }
                    | StmtKind::Goto(_)
                    | StmtKind::Return
                    | StmtKind::Resume
                    | StmtKind::Unreachable
                    | StmtKind::InlineAsm { .. }
                    | StmtKind::Intrinsic { .. }
                    | StmtKind::Assert { .. }
                    | StmtKind::Assume(_)
                    | StmtKind::RefineCheck { .. }
                    | StmtKind::Cancelled
                    | StmtKind::Terminate
                    | StmtKind::FakeRead(_)
                    | StmtKind::Deinit(_)
                    | StmtKind::Defer(_)
                    | StmtKind::TailCall { .. } => None,
                };
                if let Some((ty, variant)) = constructor {
                    if self.cx.single_enum_variant(ty, self.tys)?.map_or(false, |present| present != variant) {
                        // Specialization removed a variant with an uninhabited payload.
                        self.builder.unreachable();
                        break;
                    }
                }
                if self.reads_absent_single_variant(row.kind)? {
                    self.builder.unreachable();
                    break;
                }
                self.emit_statement(row.kind, returns, return_pass, liveness)?;
            }
        }
        if let Some(block) = self.terminate {
            self.builder.begin(block);
            self.builder.param(Ty::PTR);
            if abi.nounwind && let Some(target) = self.cx.cannot_unwind_target()? {
                let callee = self.builder.reference(RefKind::Func, target);
                self.call_args.clear();
                self.call_target(Target::Direct(callee), Conv::C, None);
                self.builder.unreachable();
            } else {
                self.builder.trap(0xfe12);
            }
        }
        Ok(())
    }

    fn place_uses_absent_single_variant(&mut self, mut id: PlaceId) -> Result<bool, StageBError> {
        for _ in 0..self.view.places.len() {
            let row = self.place(id)?;
            let Some(parent) = row.parent else {
                return Ok(false);
            };
            if let Some(Proj::Downcast(variant)) = row.projection {
                let base_ty = self.place(parent)?.ty;
                if self.cx.single_enum_variant(base_ty, self.tys)?.map_or(false, |present| present != variant) {
                    return Ok(true);
                }
            }
            id = parent;
        }
        Err(StageBError::Place { place: id })
    }

    fn operand_uses_absent_single_variant(&mut self, op: Operand) -> Result<bool, StageBError> {
        match op {
            Operand::Copy(place) | Operand::Move(place) => self.place_uses_absent_single_variant(place),
            Operand::Const(_) => Ok(false),
        }
    }

    fn reads_absent_single_variant(&mut self, kind: StmtKind) -> Result<bool, StageBError> {
        match kind {
            StmtKind::Assign { value: Value::Use(op), .. } => {
                self.operand_uses_absent_single_variant(op)
            }
            StmtKind::Assign { value: Value::Aggregate { operands, .. }, .. } => {
                for &operand in self.operand_range(operands)? {
                    if self.operand_uses_absent_single_variant(operand)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            // A by-reference match (e.g. Result::as_ref) can borrow a field of an
            // arm eliminated by monomorphization. That field has no address.
            StmtKind::LoadPlace { place, .. }
            | StmtKind::MovePlace { place, .. }
            | StmtKind::BorrowPlace { place, .. }
            | StmtKind::Assign { value: Value::RawAddress { place, .. }, .. } => {
                self.place_uses_absent_single_variant(place)
            }
            StmtKind::Assign { .. }
            | StmtKind::Nop
            | StmtKind::TwoPhaseActivate(_)
            | StmtKind::StorePlace { .. }
            | StmtKind::DropPlace { .. }
            | StmtKind::DropWith { .. }
            | StmtKind::StorageLive(_)
            | StmtKind::StorageDead(_)
            | StmtKind::CallPoly { .. }
            | StmtKind::MakeClosure { .. }
            | StmtKind::Suspend { .. }
            | StmtKind::SwitchInt { .. }
            | StmtKind::Goto(_)
            | StmtKind::Return
            | StmtKind::Resume
            | StmtKind::Unreachable
            | StmtKind::InlineAsm { .. }
            | StmtKind::Intrinsic { .. }
            | StmtKind::Assert { .. }
            | StmtKind::Assume(_)
            | StmtKind::RefineCheck { .. }
            | StmtKind::SetDiscriminant { .. }
            | StmtKind::Cancelled
            | StmtKind::Terminate
            | StmtKind::FakeRead(_)
            | StmtKind::Deinit(_)
            | StmtKind::Defer(_)
            | StmtKind::TailCall { .. } => Ok(false),
        }
    }

    fn slot_address(&mut self, local: Local) -> Option<Ssa> {
        let state = self.locals.get(local.index())?;
        match state.slot {
            Some(slot) => Some(self.builder.slot_addr(slot)),
            None if state.ty.is_none() => state.param,
            None if state.ty == Some(Ty::NONE) && self.plan.is_some() => {
                // Reuse the alignment validated when assigning storage to this local.
                let addr = self.builder.iconst(self.builder.usize_ty(), 1u128 << state.align_log);
                Some(self.builder.convert(Op::FromExposed, Flags::NONE, Ty::PTR, addr))
            }
            None => None,
        }
    }

    fn add_offset(&mut self, address: Ssa, offset: u64) -> Ssa {
        if offset == 0 {
            return address;
        }
        let offset = self.builder.iconst(self.builder.usize_ty(), u128::from(offset));
        self.builder.ptr_add(Flags::NONE, address, offset)
    }

    // AIR booleans are i1 in SSA and occupy a whole byte in memory.
    fn load_mem(&mut self, ty: Ty, address: Ssa, offset: i32) -> Ssa {
        let memory_ty = if ty == Ty::I1 { Ty::I8 } else { ty };
        let value = self.builder.load(memory_ty, Flags::NONE, address, offset, MemAttrs::default());
        if ty == Ty::I1 {
            self.builder.convert(Op::Trunc, Flags::NONE, Ty::I1, value)
        } else {
            value
        }
    }

    fn store_mem(&mut self, value: Ssa, address: Ssa, offset: i32) {
        let value = if self.builder.ty(value) == Ty::I1 {
            self.builder.convert(Op::Zext, Flags::NONE, Ty::I8, value)
        } else {
            value
        };
        self.builder.store(Flags::NONE, value, address, offset, MemAttrs::default());
    }

    // Stage B accepts only 32- and 64-bit targets.
    fn pointer_bytes(&self) -> u8 {
        if self.opts.ptr_bits == 64 { 8 } else { 4 }
    }

    fn read_wide(&mut self, address: Ssa, metadata: Ty) -> [Ssa; 2] {
        let data = self.load_mem(Ty::PTR, address, 0);
        let offset = i32::from(self.pointer_bytes());
        let meta = self.load_mem(metadata, address, offset);
        [data, meta]
    }

    fn write_wide(&mut self, address: Ssa, [data, metadata]: [Ssa; 2]) {
        self.store_mem(data, address, 0);
        let offset = i32::from(self.pointer_bytes());
        self.store_mem(metadata, address, offset);
    }

    fn abi_resize(&mut self, value: Ssa, to: Ty, ext: Ext) -> Ssa {
        let from = self.builder.ty(value);
        if from == to {
            return value;
        }
        let op = if from.bits(self.opts.ptr_bits) > to.bits(self.opts.ptr_bits) {
            Op::Trunc
        } else if ext == Ext::Sext {
            Op::Sext
        } else {
            Op::Zext
        };
        self.builder.convert(op, Flags::NONE, to, value)
    }

    fn word_chunks(bytes: u8) -> impl Iterator<Item = (u8, Ty)> {
        let mut offset = 0;
        core::iter::from_fn(move || {
            if offset >= bytes {
                return None;
            }
            let (ty, size) = match bytes - offset {
                8 => (Ty::I64, 8),
                4..=7 => (Ty::I32, 4),
                2..=3 => (Ty::I16, 2),
                0..=1 | 9..=u8::MAX => (Ty::I8, 1),
            };
            let start = offset;
            offset += size;
            Some((start, ty))
        })
    }

    fn read_passed(&mut self, value: Ssa, pass: CallPass) -> Result<[Ssa; 4], StageBError> {
        if pass.indirect() {
            return Ok([value, ZST, ZST, ZST]);
        }
        if let CallPass::Scalar { ty, ext, aggregate: false } = pass {
            return Ok([self.abi_resize(value, ty, ext), ZST, ZST, ZST]);
        }
        let fields = pass.fields(self.pointer_bytes());
        let registers = pass.registers(false);
        let mut out = [ZST; 4];
        for ((slot, register), (offset, bytes)) in out.iter_mut().zip(registers).zip(fields) {
            let ty = register.ty;
            *slot = if ty.is_none() {
                ZST
            } else if let Some(bytes) = bytes {
                let mut word = None;
                for (start, chunk) in Self::word_chunks(bytes) {
                    let part = self.load_mem(chunk, value, i32::from(offset) + i32::from(start));
                    let part = self.abi_resize(part, Ty::I64, Ext::Zext);
                    word = Some(match word {
                        None => part,
                        Some(previous) => {
                            let bits = self.builder.iconst(Ty::I64, u128::from(start) * 8);
                            let part = self.builder.binary(Op::Shl, Flags::NONE, part, bits);
                            self.builder.binary(Op::Or, Flags::NONE, previous, part)
                        }
                    });
                }
                word.ok_or_else(|| self.unsupported("zero-byte ABI word"))?
            } else {
                self.load_mem(ty, value, i32::from(offset))
            };
        }
        Ok(out)
    }

    fn write_passed(
        &mut self, place: PlaceId, pass: CallPass, values: [Ssa; 4],
    ) -> Result<(), StageBError> {
        if pass == CallPass::Ignore {
            return Ok(());
        }
        let [first, ..] = values;
        if pass.indirect() {
            return self.write(place, first);
        }
        if let CallPass::Scalar { ext, aggregate: false, .. } = pass {
            let ty = self.place(place)?.ty;
            let ty = self.local_layout(ty)?.ty.ok_or(StageBError::Place { place })?;
            let value = self.abi_resize(first, ty, ext);
            return self.write(place, value);
        }
        let address = self.address(place)?;
        for ((offset, bytes), value) in pass.fields(self.pointer_bytes()).into_iter().zip(values) {
            if value == ZST {
                break;
            }
            if let Some(bytes) = bytes {
                for (start, chunk) in Self::word_chunks(bytes) {
                    let part = if start == 0 {
                        value
                    } else {
                        let bits = self.builder.iconst(Ty::I64, u128::from(start) * 8);
                        self.builder.binary(Op::Lshr, Flags::NONE, value, bits)
                    };
                    let part = self.abi_resize(part, chunk, Ext::None);
                    self.store_mem(part, address, i32::from(offset) + i32::from(start));
                }
            } else {
                self.store_mem(value, address, i32::from(offset));
            }
        }
        Ok(())
    }

    fn wide_address(&mut self, words: [Ssa; 2]) -> Ssa {
        let word_bytes = self.pointer_bytes();
        let slot = self.temp_slot(2 * u32::from(word_bytes), if word_bytes == 8 { 3 } else { 2 });
        let address = self.builder.slot_addr(slot);
        self.write_wide(address, words);
        address
    }

    fn copy_aggregate(&mut self, dest: Ssa, source: Ssa, size: u64) {
        let size = self.builder.iconst(self.builder.usize_ty(), u128::from(size));
        self.builder.bulk(Op::Memmove, Flags::NONE, dest, source, size, MemAttrs::default());
    }

    fn root(&self, local: Local) -> Result<PlaceId, StageBError> {
        if let Some(roots) = self.root_places {
            let place = roots.get(local.index()).copied().flatten()
                .ok_or_else(|| self.unsupported("local root place"))?;
            if !self.view.places.get(place.index()).map_or(false, |row| row.parent.is_none() && row.local == local) {
                return Err(StageBError::Place { place });
            }
            return Ok(place);
        }
        self.locals.get(local.index())
            .and_then(|state| state.root_place)
            .ok_or_else(|| self.unsupported("local root place"))
    }

    fn slice_words(&mut self, place: PlaceId) -> Result<[Ssa; 2], StageBError> {
        let address = self.place_address(place)?;
        let metadata = address.metadata.filter(|&value| self.builder.ty(value) == self.builder.usize_ty())
            .ok_or(StageBError::Place { place })?;
        Ok([address.data, metadata])
    }

    fn array_shape(&mut self, ty: AirTy) -> Result<Option<(AirTy, u64)>, StageBError> {
        let shape = self.tys.get(ty);
        if let Some(PortableTy::Array(elem, count)) = shape {
            return Ok(Some((elem, count)));
        }
        let Some(PortableTy::ArrayGeneric(elem, _)) = shape else {
            return Ok(None);
        };
        let LayoutKind::Array { count } = self.cx.storage_layout(ty, self.tys)?.kind else {
            return Err(StageBError::Layout { ty });
        };
        Ok(Some((elem, count)))
    }

    fn projection_offset(&self, place: PlaceId, stride: u64, index: u64) -> Result<u64, StageBError> {
        stride.checked_mul(index)
            .filter(|&offset| self.opts.ptr_bits == 64 || u32::try_from(offset).is_ok())
            .ok_or(StageBError::Place { place })
    }

    fn indexed_address(&mut self, data: Ssa, index: Ssa, stride: u64) -> Ssa {
        let scale = self.builder.iconst(self.builder.usize_ty(), u128::from(stride));
        let offset = self.builder.binary(Op::Mul, Flags::NONE, index, scale);
        self.builder.ptr_add(Flags::NONE, data, offset)
    }

    fn from_end(&mut self, len: Ssa, offset: u32) -> Ssa {
        let offset = self.builder.iconst(self.builder.usize_ty(), u128::from(offset));
        self.builder.binary(Op::Sub, Flags::NONE, len, offset)
    }

    fn address(&mut self, id: PlaceId) -> Result<Ssa, StageBError> {
        Ok(self.place_address(id)?.data)
    }

    fn reference_value(&mut self, place: PlaceId) -> Result<Ssa, StageBError> {
        let (base, bit) = self.bitfield_of(place)?;
        if bit.is_some() {
            return Err(StageBError::UnalignedBitfieldRef { place });
        }
        let PlaceAddress { data, metadata } = self.byte_place_address(base)?;
        Ok(match metadata {
            Some(metadata) => self.wide_address([data, metadata]),
            None => data,
        })
    }

    fn field_projection(
        &mut self, id: PlaceId, parent: PlaceId, index: u32,
    ) -> Result<(AirTy, FieldAt), StageBError> {
        let parent_row = self.place(parent)?;
        let (base_ty, variant) = match parent_row.projection {
            Some(Proj::Downcast(variant)) => {
                let base = parent_row.parent.ok_or(StageBError::Place { place: id })?;
                (self.place(base)?.ty, Some(variant))
            }
            None
            | Some(
                Proj::Field(_)
                | Proj::Fields(_)
                | Proj::Deref
                | Proj::DerefBox
                | Proj::Index(_)
                | Proj::ConstIndex { .. }
                | Proj::Subslice { .. },
            ) => (parent_row.ty, None),
        };
        let ty = self.place(id)?.ty;
        let at = self.cx.field_at(base_ty, variant, index, self.tys)?
            .filter(|at| at.field.ty == Some(ty))
            .ok_or(StageBError::Place { place: id })?;
        Ok((base_ty, at))
    }

    /// Resolve a read or write to byte storage and an optional bit span within it.
    fn bitfield_of(&mut self, mut id: PlaceId) -> Result<(BytePlace, Option<(BitFieldLayout, u64)>), StageBError> {
        let mut span: Option<(BitFieldLayout, u64)> = None;
        let mut child_end = 0;
        for _ in 0..self.view.places.len() {
            let place = self.place(id)?;
            let (Some(parent), Some(Proj::Field(index))) = (place.parent, place.projection) else {
                return Ok((BytePlace::Other(id), span));
            };
            let (base_ty, at) = self.field_projection(id, parent, index)?;
            let Some(bf) = at.field.bit else {
                return Ok((BytePlace::Field { id, parent, base_ty, offset: at.field.offset }, span));
            };
            // Validate the whole immediate child, even when the requested leaf is narrower.
            if child_end > u64::from(bf.bit_width) {
                return Err(StageBError::Place { place: id });
            }
            child_end = u64::from(bf.bit_offset) + u64::from(bf.bit_width);
            let field = match span {
                None => bf,
                Some((leaf, _)) => {
                    let bit_offset = bf.bit_offset.checked_add(leaf.bit_offset)
                        .ok_or(StageBError::Place { place: id })?;
                    BitFieldLayout { bit_offset, ..leaf }
                }
            };
            span = Some((field, at.container_size));
            id = parent;
        }
        Err(StageBError::Place { place: id })
    }

    fn byte_place_address(&mut self, base: BytePlace) -> Result<PlaceAddress, StageBError> {
        match base {
            BytePlace::Other(id) => self.place_address(id),
            BytePlace::Field { id, parent, base_ty, offset } => {
                self.field_place_address(id, parent, base_ty, offset)
            }
        }
    }

    fn byte_address(&mut self, base: BytePlace) -> Result<Ssa, StageBError> {
        Ok(self.byte_place_address(base)?.data)
    }

    fn work_int_ty(&self, span_bits: u32) -> Result<Ty, StageBError> {
        Ok(match span_bits {
            1..=8 => Ty::I8,
            9..=16 => Ty::I16,
            17..=32 => Ty::I32,
            33..=64 => Ty::I64,
            65..=128 => Ty::I128,
            0 | 129..=u32::MAX => return Err(self.unsupported("bitfield spanning more than 128 bits")),
        })
    }

    fn convert_int_width(&mut self, value: Ssa, to: Ty) -> Ssa {
        let from = self.builder.ty(value);
        if from == to {
            return value;
        }
        let from_bits = if from == Ty::I1 { 1 } else { from.bits(self.opts.ptr_bits) };
        let to_bits = if to == Ty::I1 { 1 } else { to.bits(self.opts.ptr_bits) };
        if to_bits < from_bits {
            self.builder.convert(Op::Trunc, Flags::NONE, to, value)
        } else {
            self.builder.convert(Op::Zext, Flags::NONE, to, value)
        }
    }

    fn load_bit_window(
        &mut self,
        base_addr: Ssa,
        window: BitWindow,
        work_ty: Ty,
    ) -> Ssa {
        let BitWindow { first: first_byte, bytes: span_bytes, .. } = window;
        let work_bytes = u64::from(work_ty.bits(self.opts.ptr_bits) / 8);
        if work_bytes == span_bytes {
            let addr = self.add_offset(base_addr, first_byte);
            return self.load_mem(work_ty, addr, 0);
        }
        let mut acc = self.builder.iconst(work_ty, 0);
        for k in 0..span_bytes {
            let addr = self.add_offset(base_addr, first_byte + k);
            let byte = self.load_mem(Ty::I8, addr, 0);
            let widened = self.convert_int_width(byte, work_ty);
            let shifted = if k == 0 {
                widened
            } else {
                let shift = self.builder.iconst(work_ty, u128::from(k * 8));
                self.builder.binary(Op::Shl, Flags::NONE, widened, shift)
            };
            acc = self.builder.binary(Op::Or, Flags::NONE, acc, shifted);
        }
        acc
    }

    fn store_bit_window(
        &mut self,
        base_addr: Ssa,
        window: BitWindow,
        work_ty: Ty,
        value: Ssa,
    ) {
        let BitWindow { first: first_byte, bytes: span_bytes, .. } = window;
        let work_bytes = u64::from(work_ty.bits(self.opts.ptr_bits) / 8);
        if work_bytes == span_bytes {
            let addr = self.add_offset(base_addr, first_byte);
            self.store_mem(value, addr, 0);
            return;
        }
        for k in 0..span_bytes {
            let shifted = if k == 0 {
                value
            } else {
                let shift = self.builder.iconst(work_ty, u128::from(k * 8));
                self.builder.binary(Op::Lshr, Flags::NONE, value, shift)
            };
            let byte = self.convert_int_width(shifted, Ty::I8);
            let addr = self.add_offset(base_addr, first_byte + k);
            self.store_mem(byte, addr, 0);
        }
    }

    fn read_bitfield(
        &mut self,
        base_addr: Ssa,
        container_size: u64,
        bf: BitFieldLayout,
        dst_ty: Ty,
    ) -> Result<Ssa, StageBError> {
        let window = bf.window(container_size).ok_or_else(|| self.unsupported("invalid bitfield window"))?;
        let local_bit = window.shift;
        let work_ty = self.work_int_ty(local_bit + u32::from(bf.bit_width))?;
        let raw = self.load_bit_window(base_addr, window, work_ty);
        let shifted = if local_bit == 0 {
            raw
        } else {
            let shift = self.builder.iconst(work_ty, u128::from(local_bit));
            self.builder.binary(Op::Lshr, Flags::NONE, raw, shift)
        };
        if dst_ty == Ty::I1 {
            return Ok(self.builder.convert(Op::Trunc, Flags::NONE, Ty::I1, shifted));
        }
        let narrowed = self.convert_int_width(shifted, dst_ty);
        let width = u8::try_from(bf.bit_width).map_err(|_| self.unsupported("bitfield width"))?;
        Ok(self.normalize_bit_int(narrowed, bf.signed, width))
    }

    fn write_bitfield(
        &mut self,
        base_addr: Ssa,
        container_size: u64,
        bf: BitFieldLayout,
        value: Ssa,
    ) -> Result<(), StageBError> {
        let window = bf.window(container_size).ok_or_else(|| self.unsupported("invalid bitfield window"))?;
        let local_bit = window.shift;
        let work_ty = self.work_int_ty(local_bit + u32::from(bf.bit_width))?;
        let work_bits = work_ty.bits(self.opts.ptr_bits);
        let raw = self.load_bit_window(base_addr, window, work_ty);
        let field_mask = if bf.bit_width >= 128 { u128::MAX } else { (1u128 << bf.bit_width) - 1 };
        let val_w = self.convert_int_width(value, work_ty);
        let mask_c = self.builder.iconst(work_ty, field_mask);
        let masked = self.builder.binary(Op::And, Flags::NONE, val_w, mask_c);
        let positioned = if local_bit == 0 {
            masked
        } else {
            let shift = self.builder.iconst(work_ty, u128::from(local_bit));
            self.builder.binary(Op::Shl, Flags::NONE, masked, shift)
        };
        let work_mask = if work_bits >= 128 { u128::MAX } else { (1u128 << work_bits) - 1 };
        let clear_bits = (!(field_mask << local_bit)) & work_mask;
        let clear_c = self.builder.iconst(work_ty, clear_bits);
        let cleared = self.builder.binary(Op::And, Flags::NONE, raw, clear_c);
        let updated = self.builder.binary(Op::Or, Flags::NONE, cleared, positioned);
        self.store_bit_window(base_addr, window, work_ty, updated);
        Ok(())
    }

    fn field_place_address(
        &mut self, id: PlaceId, parent: PlaceId, base_ty: AirTy, offset: u64,
    ) -> Result<PlaceAddress, StageBError> {
        let place = self.place(id)?;
        let base = self.place_address(parent)?;
        let metadata = match self.cx.storage_layout(place.ty, self.tys)?.kind {
            LayoutKind::Unsized { .. } => Some(base.metadata.ok_or(StageBError::Place { place: id })?),
            LayoutKind::Scalar(_)
            | LayoutKind::WidePointer(_)
            | LayoutKind::Aggregate
            | LayoutKind::Array { .. }
            | LayoutKind::Enum(_)
            | LayoutKind::FlatEnum { .. }
            | LayoutKind::Closure { .. } => None,
        };
        let data = if let Some(vtable) = metadata.filter(|&value| offset != 0 && self.builder.ty(value).is_ptr()) {
            let offset = self.cx.dyn_tail_offset(&mut self.builder, base_ty, vtable)?;
            self.builder.ptr_add(Flags::NONE, base.data, offset)
        } else {
            self.add_offset(base.data, offset)
        };
        Ok(PlaceAddress { data, metadata })
    }

    fn place_address(&mut self, id: PlaceId) -> Result<PlaceAddress, StageBError> {
        // An acyclic parent chain visits at most one row per place, including the root.
        if self.address_depth >= self.view.places.len() {
            return Err(StageBError::Place { place: id });
        }
        self.address_depth += 1;
        let result = self.project_address(id);
        self.address_depth -= 1;
        result
    }

    fn project_address(&mut self, id: PlaceId) -> Result<PlaceAddress, StageBError> {
        let place = self.place(id)?;
        let Some(parent) = place.parent else {
            return self.slot_address(place.local).map(PlaceAddress::thin).ok_or(StageBError::Place { place: id });
        };
        let parent_ty = self.place(parent)?.ty;
        let projection = place.projection.ok_or(StageBError::Place { place: id })?;
        match projection {
            Proj::Deref | Proj::DerefBox => {
                let pointer = self.read(parent)?;
                if pointer == ZST || !self.builder.ty(pointer).is_ptr() {
                    return Err(StageBError::Place { place: id });
                }
                if projection == Proj::DerefBox {
                    let metadata = match self.cx.storage_layout(place.ty, self.tys)?.kind {
                        LayoutKind::Unsized { metadata } => Some(metadata),
                        LayoutKind::Scalar(_)
                        | LayoutKind::WidePointer(_)
                        | LayoutKind::Aggregate
                        | LayoutKind::Array { .. }
                        | LayoutKind::Enum(_)
                        | LayoutKind::FlatEnum { .. }
                        | LayoutKind::Closure { .. } => None,
                    };
                    let offset = self.cx.box_pointer_offset(parent_ty)?;
                    let address = self.add_offset(pointer, offset);
                    return Ok(self.load_pointer(address, metadata));
                }
                Ok(match self.cx.storage_layout(parent_ty, self.tys)?.kind {
                    LayoutKind::WidePointer(metadata) => self.load_pointer(pointer, Some(metadata)),
                    LayoutKind::Scalar(Ty::PTR) => PlaceAddress::thin(pointer),
                    LayoutKind::Scalar(_)
                    | LayoutKind::Unsized { .. }
                    | LayoutKind::Aggregate
                    | LayoutKind::Array { .. }
                    | LayoutKind::Enum(_)
                    | LayoutKind::FlatEnum { .. }
                    | LayoutKind::Closure { .. } => return Err(StageBError::Place { place: id }),
                })
            }
            Proj::Downcast(_) => self.place_address(parent),
            Proj::Field(index) => {
                let (base_ty, at) = self.field_projection(id, parent, index)?;
                if at.field.bit.is_some() {
                    return Err(StageBError::UnalignedBitfieldRef { place: id });
                }
                self.field_place_address(id, parent, base_ty, at.field.offset)
            }
            Proj::Index(local) => {
                let base = self.address(parent)?;
                let index = self.read(self.root(local)?)?;
                let stride = self.cx.storage_layout(place.ty, self.tys)?.stride;
                Ok(PlaceAddress::thin(self.indexed_address(base, index, stride)))
            }
            Proj::ConstIndex { offset, min_length, from_end } => {
                let stride = self.cx.storage_layout(place.ty, self.tys)?.stride;
                match self.array_shape(parent_ty)? {
                    Some((elem, len)) => {
                        if elem != place.ty || len < u64::from(min_length) {
                            return Err(StageBError::Place { place: id });
                        }
                        let index = if from_end {
                            len.checked_sub(u64::from(offset)).ok_or(StageBError::Place { place: id })?
                        } else {
                            u64::from(offset)
                        };
                        if index >= len {
                            return Err(StageBError::Place { place: id });
                        }
                        let offset = self.projection_offset(id, stride, index)?;
                        let base = self.address(parent)?;
                        Ok(PlaceAddress::thin(self.add_offset(base, offset)))
                    }
                    None if matches!(self.tys.get(parent_ty), Some(PortableTy::Slice(_) | PortableTy::Str)) => {
                        let [data, len] = self.slice_words(parent)?;
                        if from_end {
                            let index = self.from_end(len, offset);
                            Ok(PlaceAddress::thin(self.indexed_address(data, index, stride)))
                        } else {
                            let offset = self.projection_offset(id, stride, u64::from(offset))?;
                            Ok(PlaceAddress::thin(self.add_offset(data, offset)))
                        }
                    }
                    None => Err(StageBError::Place { place: id }),
                }
            }
            Proj::Subslice { from, to, from_end } => {
                let word_ty = self.builder.usize_ty();
                match self.array_shape(parent_ty)? {
                    Some((elem, len)) => {
                        let end = if from_end { len.checked_sub(u64::from(to)) } else { Some(u64::from(to)) };
                        let count = end.filter(|end| *end <= len).and_then(|end| end.checked_sub(u64::from(from)))
                            .ok_or(StageBError::Place { place: id })?;
                        if self.array_shape(place.ty)? != Some((elem, count)) {
                            return Err(StageBError::Place { place: id });
                        }
                        let stride = self.cx.storage_layout(elem, self.tys)?.stride;
                        let offset = self.projection_offset(id, stride, u64::from(from))?;
                        let base = self.address(parent)?;
                        Ok(PlaceAddress::thin(self.add_offset(base, offset)))
                    }
                    None => {
                        let Some(slice @ (PortableTy::Slice(_) | PortableTy::Str)) = self.tys.get(parent_ty) else {
                            return Err(StageBError::Place { place: id });
                        };
                        if self.tys.get(place.ty) != Some(slice) {
                            return Err(StageBError::Place { place: id });
                        }
                        let stride = self.cx.storage_layout(parent_ty, self.tys)?.stride;
                        let offset = self.projection_offset(id, stride, u64::from(from))?;
                        let [data, len] = self.slice_words(parent)?;
                        let data = self.add_offset(data, offset);
                        let len = if from_end {
                            let fixed = from.checked_add(to).ok_or(StageBError::Place { place: id })?;
                            self.from_end(len, fixed)
                        } else {
                            let count = to.checked_sub(from).ok_or(StageBError::Place { place: id })?;
                            self.builder.iconst(word_ty, u128::from(count))
                        };
                        Ok(PlaceAddress { data, metadata: Some(len) })
                    }
                }
            }
            Proj::Fields(_) => Err(self.unsupported("multi-field projection")),
        }
    }

    fn load_pointer(&mut self, address: Ssa, metadata: Option<Ty>) -> PlaceAddress {
        match metadata {
            Some(metadata) => {
                let [data, metadata] = self.read_wide(address, metadata);
                PlaceAddress { data, metadata: Some(metadata) }
            }
            None => PlaceAddress::thin(self.load_mem(Ty::PTR, address, 0)),
        }
    }

    fn read(&mut self, place: PlaceId) -> Result<Ssa, StageBError> {
        let row = self.place(place)?;
        let layout = self.local_layout(row.ty)?;
        let (base, bit) = self.bitfield_of(place)?;
        if let Some((bf, container_size)) = bit {
            let dst_ty = match layout.ty {
                Some(Ty::NONE) => return Ok(ZST),
                Some(ty) => ty,
                None => return Err(StageBError::Place { place }),
            };
            let base_addr = self.byte_address(base)?;
            return self.read_bitfield(base_addr, container_size, bf, dst_ty);
        }
        match layout.ty {
            Some(Ty::NONE) => Ok(ZST),
            Some(ty) => {
                let state = self.locals.get(row.local.index()).ok_or(StageBError::Place { place })?;
                if row.parent.is_none() && state.slot.is_none() {
                    return self.local_value(row.local.index()).ok_or(StageBError::Place { place });
                }
                let addr = self.byte_address(base)?;
                Ok(self.load_mem(ty, addr, 0))
            }
            None => self.byte_address(base),
        }
    }

    fn write(&mut self, place: PlaceId, value: Ssa) -> Result<(), StageBError> {
        let row = self.place(place)?;
        let layout = self.local_layout(row.ty)?;
        if layout.ty == Some(Ty::NONE) {
            return Ok(());
        }
        if value == ZST || layout.ty.map_or(false, |ty| self.builder.ty(value) != ty) {
            return Err(StageBError::Place { place });
        }
        let (base, bit) = self.bitfield_of(place)?;
        if let Some((bf, container_size)) = bit {
            let base_addr = self.byte_address(base)?;
            return self.write_bitfield(base_addr, container_size, bf, value);
        }
        let state = self.locals.get_mut(row.local.index()).ok_or(StageBError::Place { place })?;
        if row.parent.is_none() && state.slot.is_none() && layout.ty.is_some() {
            state.value = Some(value);
            state.value_gen = self.current_gen;
            return Ok(());
        }
        let addr = self.byte_address(base)?;
        if layout.ty.is_some() {
            self.store_mem(value, addr, 0);
        } else {
            self.copy_aggregate(addr, value, layout.size);
        }
        Ok(())
    }

    fn operand(&mut self, operand: Operand) -> Result<Ssa, StageBError> {
        match operand {
            Operand::Copy(place) => self.read(place),
            Operand::Move(place) => {
                let value = self.read(place)?;
                self.set_drop_flags(place, false)?;
                Ok(value)
            }
            Operand::Const(id) => {
                let row = self.view.consts.get(id.index()).copied()
                    .ok_or_else(|| self.unsupported("constant index"))?;
                match row.kind {
                    ConstKind::Scalar { bits } => self.constant(row.ty, bits),
                    ConstKind::FnItem { .. } if self.local_layout(row.ty)?.size == 0 => Ok(ZST),
                    ConstKind::Item { .. } | ConstKind::Anon(_) => self.symbolic_constant(id, row.ty),
                    ConstKind::Promoted(_) => {
                        self.cx.constant_address(&mut self.builder, id)
                    }
                    ConstKind::StaticAddr(_) => {
                        let addr = self.cx.constant_address(&mut self.builder, id)?;
                        let layout = self.local_layout(row.ty)?;
                        let ptr_bytes = u64::from(self.opts.ptr_bits / 8);
                        match layout.ty {
                            Some(Ty::PTR) => Ok(addr),
                            Some(ty)
                                if !ty.is_float()
                                    && !ty.is_vector()
                                    && ty.bits(self.opts.ptr_bits) == self.opts.ptr_bits =>
                            {
                                Ok(self.builder.convert(Op::Expose, Flags::NONE, ty, addr))
                            }
                            None if layout.size == ptr_bytes => {
                                let size = u32::try_from(layout.size)
                                    .map_err(|_| StageBError::Layout { ty: row.ty })?;
                                let slot = self.temp_slot(size, layout.align_log);
                                let temp = self.builder.slot_addr(slot);
                                self.store_mem(addr, temp, 0);
                                Ok(temp)
                            }
                            Some(_) | None => Err(StageBError::Layout { ty: row.ty }),
                        }
                    }
                    ConstKind::Bytes(bytes) | ConstKind::CStr(bytes) => {
                        let data = self.view.data.get(bytes.range())
                            .ok_or_else(|| self.unsupported("constant byte range"))?;
                        let kind = self.cx.storage_layout(row.ty, self.tys)?.kind;
                        let length = match kind {
                            LayoutKind::Scalar(Ty::PTR) => None,
                            LayoutKind::WidePointer(metadata) if metadata == self.builder.usize_ty() => {
                                Some(self.builder.iconst(metadata, Cast::<usize, u128>::widen(data.len())))
                            }
                            LayoutKind::Scalar(_)
                            | LayoutKind::WidePointer(_)
                            | LayoutKind::Unsized { .. }
                            | LayoutKind::Aggregate
                            | LayoutKind::Array { .. }
                            | LayoutKind::Enum(_)
                            | LayoutKind::FlatEnum { .. }
                            | LayoutKind::Closure { .. } => {
                                return Err(self.unsupported("byte constant without pointer layout"));
                            }
                        };
                        let reference = self.builder.data(data, 0, &[]);
                        let pointer = self.builder.data_addr(reference);
                        Ok(match length {
                            Some(length) => self.wide_address([pointer, length]),
                            None => pointer,
                        })
                    }
                    ConstKind::FnItem { .. } => Err(self.unsupported("function item with nonzero size")),
                    ConstKind::Param(_) => Err(self.unsupported("ungrounded constant parameter")),
                }
            }
        }
    }

    fn symbolic_constant(&mut self, id: ConstId, ty: AirTy) -> Result<Ssa, StageBError> {
        let layout = self.local_layout(ty)?;
        match layout.ty {
            Some(Ty::NONE) => {
                // Check that an evaluated record exists even for a zero-sized item.
                self.cx.scalar_constant(id)?;
                Ok(ZST)
            }
            Some(ty_lir) if !ty_lir.is_ptr() => {
                let bits = self.cx.scalar_constant(id)?;
                self.constant(ty, bits)
            }
            Some(ty_lir) => {
                let address = self.cx.constant_address(&mut self.builder, id)?;
                Ok(self.load_mem(ty_lir, address, 0))
            }
            None => {
                // An indirect by-value call may mutate or drop its argument in place.
                let size = u32::try_from(layout.size).map_err(|_| StageBError::Layout { ty })?;
                let source = self.cx.constant_address(&mut self.builder, id)?;
                let slot = self.temp_slot(size, layout.align_log);
                let dest = self.builder.slot_addr(slot);
                self.copy_aggregate(dest, source, layout.size);
                Ok(dest)
            }
        }
    }

    fn store_drop_flag(&mut self, slot: SlotId, initialized: bool) {
        let value = self.builder.iconst(Ty::I8, u128::from(initialized));
        self.store_drop_flag_value(slot, value);
    }

    fn store_drop_flag_value(&mut self, slot: SlotId, value: Ssa) {
        let addr = self.builder.slot_addr(slot);
        self.store_mem(value, addr, 0);
    }

    fn load_drop_flag(&mut self, slot: SlotId) -> Ssa {
        let addr = self.builder.slot_addr(slot);
        self.load_mem(Ty::I8, addr, 0)
    }

    fn set_drop_flags(&mut self, place: PlaceId, initialized: bool) -> Result<(), StageBError> {
        if let Some(range) = self.drop_affected.get(place.index()) {
            let slots = self.drop_slots.get(range.range())
                .ok_or_else(|| self.unsupported("drop flag range"))?;
            for &(slot, _) in slots {
                self.store_drop_flag(slot, initialized);
            }
        }
        Ok(())
    }

    fn constant(&mut self, ty: AirTy, bits: u128) -> Result<Ssa, StageBError> {
        match self.local_layout(ty)?.ty {
            Some(Ty::NONE) => Ok(ZST),
            Some(lir_ty) if lir_ty.is_int() => {
                let bits = match self.bit_int_spec(ty) {
                    Some((signed, width)) => {
                        normalize_const_bits(bits, lir_ty.bits(self.opts.ptr_bits), signed, width)
                    }
                    None => bits,
                };
                Ok(self.builder.iconst(lir_ty, bits))
            }
            Some(lir_ty) if lir_ty.is_float() => Ok(self.builder.fconst(lir_ty, bits)),
            Some(lir_ty) if lir_ty.is_ptr() && bits == 0 => Ok(self.builder.null()),
            Some(_) | None => Err(StageBError::Layout { ty }),
        }
    }

    fn append_edge_args(
        &mut self,
        target: AirBlock,
        liveness: BlockLiveness<'_>,
    ) -> Result<(), StageBError> using alloc: Alloc<'_> {
        if !liveness.has_params() {
            return Ok(());
        }
        liveness.try_for_each_live_in(target.index(), |local_idx| {
            let value = self.local_value(local_idx)
                .ok_or_else(|| self.unsupported("missing live-in SSA local value"))?;
            self.edge_args.push(value);
            Ok(())
        })
    }

    fn jump(&mut self, target: AirBlock, liveness: BlockLiveness<'_>) -> Result<(), StageBError> using alloc: Alloc<'_> {
        let body = self.block(target)?.body;
        self.edge_args.clear();
        self.append_edge_args(target, liveness)?;
        self.end_stmt_temps();
        self.builder.jump((body, self.edge_args.as_slice()));
        Ok(())
    }

    fn machine_pointer(&self, ordinal: u32) -> Result<Ssa, StageBError> {
        let index = self.view.locals.iter().position(|row| row.kind == LocalKind::Param(ordinal));
        index.and_then(|index| self.locals.get(index)?.param).ok_or(StageBError::CoroutineLayout)
    }

    fn write_machine_out(&mut self, value: Ssa, ty: AirTy) -> Result<(), StageBError> {
        let out = self.machine_pointer(2)?;
        self.write_field(out, FieldLayout::byte(Some(ty), 0), value)
    }

    fn unwind_block(&mut self, unwind: Unwind) -> Result<Option<Block>, StageBError> {
        match unwind {
            Unwind::Cleanup(block) => Ok(Some(self.block(block)?.entry)),
            Unwind::Continue | Unwind::Unreachable => Ok(None),
            Unwind::Terminate => {
                if let Some(block) = self.terminate {
                    return Ok(Some(block));
                }
                let block = self.builder.create_block(BlockKind::Terminate);
                self.terminate = Some(block);
                Ok(Some(block))
            }
        }
    }

    fn bit_int_spec(&self, mut ty: AirTy) -> Option<(bool, u8)> {
        while let Some(PortableTy::Pattern { base, .. }) = self.tys.get(ty) {
            ty = base;
        }
        let Some(PortableTy::BitInt { signed, bits }) = self.tys.get(ty) else {
            return None;
        };
        Some((signed, bits))
    }

    fn normalize_bit_int(&mut self, value: Ssa, signed: bool, bits: u8) -> Ssa {
        let ty = self.builder.ty(value);
        let storage_bits = ty.bits(self.opts.ptr_bits);
        let width = u32::from(bits);
        if !ty.is_int() || width == 0 || width >= storage_bits {
            return value;
        }
        if signed {
            let shift = self.builder.iconst(ty, u128::from(storage_bits - width));
            let hi = self.builder.binary(Op::Shl, Flags::NONE, value, shift);
            self.builder.binary(Op::Ashr, Flags::NONE, hi, shift)
        } else {
            let mask = (1u128 << width) - 1;
            let mask_val = self.builder.iconst(ty, mask);
            self.builder.binary(Op::And, Flags::NONE, value, mask_val)
        }
    }

    fn signed(&self, mut ty: AirTy) -> bool {
        while let Some(PortableTy::Pattern { base, .. }) = self.tys.get(ty) {
            ty = base;
        }
        matches!(self.tys.get(ty), Some(
            PortableTy::I8 | PortableTy::I16 | PortableTy::I32
            | PortableTy::I64 | PortableTy::I128 | PortableTy::Isize
            | PortableTy::BitInt { signed: true, .. }
        ))
    }

    fn binary(&mut self, op: BinOp, lhs: Operand, rhs: Operand) -> Result<Ssa, StageBError> {
        let operand_ty = self.operand_ty(lhs)?;
        let signed = self.signed(operand_ty);
        let lhs = self.operand(lhs)?;
        let rhs = self.operand(rhs)?;
        if lhs == ZST || rhs == ZST {
            return Err(self.unsupported("zero-sized binary operand"));
        }
        let ty = self.builder.ty(lhs);
        let pointer_kind = if ty.is_ptr() {
            Some(self.cx.storage_layout(operand_ty, self.tys)?.kind)
        } else {
            None
        };
        if let Some(LayoutKind::WidePointer(metadata)) = pointer_kind {
            let [lhs_data, lhs_meta] = self.read_wide(lhs, metadata);
            let [rhs_data, rhs_meta] = self.read_wide(rhs, metadata);
            let (data_cond, meta_cond, combine) = match op {
                BinOp::Eq => (IntCond::Eq, IntCond::Eq, Op::And),
                BinOp::Ne => (IntCond::Ne, IntCond::Ne, Op::Or),
                BinOp::Lt => (IntCond::Ult, IntCond::Ult, Op::Or),
                BinOp::Le => (IntCond::Ult, IntCond::Ule, Op::Or),
                BinOp::Gt => (IntCond::Ugt, IntCond::Ugt, Op::Or),
                BinOp::Ge => (IntCond::Ugt, IntCond::Uge, Op::Or),
                BinOp::Add
                | BinOp::Sub
                | BinOp::Mul
                | BinOp::Div
                | BinOp::Rem
                | BinOp::BitXor
                | BinOp::BitAnd
                | BinOp::BitOr
                | BinOp::Shl
                | BinOp::Shr
                | BinOp::Cmp
                | BinOp::Offset => return Err(self.unsupported("wide-pointer binary operation")),
            };
            let data_cmp = self.builder.icmp(data_cond, lhs_data, rhs_data);
            let meta_cmp = self.builder.icmp(meta_cond, lhs_meta, rhs_meta);
            let meta_cmp = if matches!(data_cond, IntCond::Ult | IntCond::Ugt) {
                let data_eq = self.builder.icmp(IntCond::Eq, lhs_data, rhs_data);
                self.builder.binary(Op::And, Flags::NONE, data_eq, meta_cmp)
            } else {
                meta_cmp
            };
            return Ok(self.builder.binary(combine, Flags::NONE, data_cmp, meta_cmp));
        }
        if ty.is_float() {
            let op = match op {
                BinOp::Eq => return Ok(self.builder.fcmp(FloatCond::Oeq, lhs, rhs)),
                BinOp::Ne => return Ok(self.builder.fcmp(FloatCond::Une, lhs, rhs)),
                BinOp::Lt => return Ok(self.builder.fcmp(FloatCond::Olt, lhs, rhs)),
                BinOp::Le => return Ok(self.builder.fcmp(FloatCond::Ole, lhs, rhs)),
                BinOp::Gt => return Ok(self.builder.fcmp(FloatCond::Ogt, lhs, rhs)),
                BinOp::Ge => return Ok(self.builder.fcmp(FloatCond::Oge, lhs, rhs)),
                BinOp::Add => Op::Fadd, BinOp::Sub => Op::Fsub, BinOp::Mul => Op::Fmul,
                BinOp::Div => Op::Fdiv, BinOp::Rem => Op::Frem,
                BinOp::BitXor
                | BinOp::BitAnd
                | BinOp::BitOr
                | BinOp::Shl
                | BinOp::Shr
                | BinOp::Cmp
                | BinOp::Offset => return Err(self.unsupported("floating binary operation")),
            };
            return Ok(self.builder.binary(op, Flags::NONE, lhs, rhs));
        }
        let cond = match op {
            BinOp::Eq => Some(IntCond::Eq),
            BinOp::Ne => Some(IntCond::Ne),
            BinOp::Lt => Some(if signed { IntCond::Slt } else { IntCond::Ult }),
            BinOp::Le => Some(if signed { IntCond::Sle } else { IntCond::Ule }),
            BinOp::Gt => Some(if signed { IntCond::Sgt } else { IntCond::Ugt }),
            BinOp::Ge => Some(if signed { IntCond::Sge } else { IntCond::Uge }),
            BinOp::Add
            | BinOp::Sub
            | BinOp::Mul
            | BinOp::Div
            | BinOp::Rem
            | BinOp::BitXor
            | BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::Shl
            | BinOp::Shr
            | BinOp::Cmp
            | BinOp::Offset => None,
        };
        if let Some(cond) = cond {
            return Ok(self.builder.icmp(cond, lhs, rhs));
        }
        let lir_op = match op {
            BinOp::Add => Op::Add, BinOp::Sub => Op::Sub, BinOp::Mul => Op::Mul,
            BinOp::Div => if signed { Op::Sdiv } else { Op::Udiv },
            BinOp::Rem => if signed { Op::Srem } else { Op::Urem },
            BinOp::BitXor => Op::Xor, BinOp::BitAnd => Op::And, BinOp::BitOr => Op::Or,
            BinOp::Shl => Op::Shl,
            BinOp::Shr => if signed { Op::Ashr } else { Op::Lshr },
            BinOp::Eq
            | BinOp::Ne
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
            | BinOp::Cmp
            | BinOp::Offset => return Err(self.unsupported("binary operation")),
        };
        let res = self.builder.binary(lir_op, Flags::NONE, lhs, rhs);
        if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Shl | BinOp::Div | BinOp::Rem) {
            if let Some((bi_signed, bits)) = self.bit_int_spec(operand_ty) {
                return Ok(self.normalize_bit_int(res, bi_signed, bits));
            }
        }
        Ok(res)
    }

    fn checked_binary(
        &mut self, dest: PlaceId, op: BinOp, lhs: Operand, rhs: Operand,
    ) -> Result<(), StageBError> {
        let lhs_ty = self.operand_ty(lhs)?;
        let signed = self.signed(lhs_ty);
        let op = match (op, signed) {
            (BinOp::Add, false) => Op::UaddOverflow,
            (BinOp::Add, true) => Op::SaddOverflow,
            (BinOp::Sub, false) => Op::UsubOverflow,
            (BinOp::Sub, true) => Op::SsubOverflow,
            (BinOp::Mul, false) => Op::UmulOverflow,
            (BinOp::Mul, true) => Op::SmulOverflow,
            (
                BinOp::Div
                | BinOp::Rem
                | BinOp::BitXor
                | BinOp::BitAnd
                | BinOp::BitOr
                | BinOp::Shl
                | BinOp::Shr
                | BinOp::Eq
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Ne
                | BinOp::Ge
                | BinOp::Gt
                | BinOp::Cmp
                | BinOp::Offset,
                _,
            ) => return Err(self.unsupported("checked binary operation")),
        };
        let lhs = self.operand(lhs)?;
        let rhs = self.operand(rhs)?;
        if lhs == ZST || rhs == ZST || !self.builder.ty(lhs).is_int() {
            return Err(self.unsupported("checked binary operands"));
        }
        let ty = self.place(dest)?.ty;
        let layout = self.cx.layout_of(ty, self.tys)?;
        let &[result, overflow] = layout.fields else {
            return Err(StageBError::Layout { ty });
        };
        let pair = self.builder.overflow(op, lhs, rhs);
        let mut value = self.builder.project(pair, 0);
        let mut flag = self.builder.project(pair, 1);
        if let Some((bi_signed, bits)) = self.bit_int_spec(lhs_ty) {
            let norm = self.normalize_bit_int(value, bi_signed, bits);
            let narrowed_ovf = self.builder.icmp(IntCond::Ne, value, norm);
            flag = self.builder.binary(Op::Or, Flags::NONE, flag, narrowed_ovf);
            value = norm;
        }
        let address = self.address(dest)?;
        self.write_field(address, result, value)?;
        self.write_field(address, overflow, flag)
    }

    fn write_field(&mut self, address: Ssa, field: FieldLayout, value: Ssa) -> Result<(), StageBError> {
        let ty = field.ty.ok_or_else(|| self.unsupported("field type outside the AIR body"))?;
        let layout = self.local_layout(ty)?;
        if layout.size == 0 {
            return Ok(());
        }
        let addr = self.add_offset(address, field.offset);
        match layout.ty {
            Some(ty) if value != ZST && self.builder.ty(value) == ty => {
                self.store_mem(value, addr, 0);
            }
            None if value != ZST && self.builder.ty(value).is_ptr() => {
                let size = self.builder.iconst(self.builder.usize_ty(), u128::from(layout.size));
                self.builder.bulk(Op::Memmove, Flags::NONE, addr, value, size, MemAttrs::default());
            }
            Some(_) | None => return Err(StageBError::Layout { ty }),
        }
        Ok(())
    }

    fn tag_bits(&mut self, ty: Ty, bits: u128) -> Result<Ssa, StageBError> {
        if ty.is_int() {
            Ok(self.builder.iconst(ty, bits))
        } else if ty.is_ptr() {
            if bits == 0 {
                return Ok(self.builder.null());
            }
            let address = self.builder.iconst(self.builder.usize_ty(), bits);
            Ok(self.builder.convert(Op::FromExposed, Flags::NONE, ty, address))
        } else {
            Err(self.unsupported("enum tag representation"))
        }
    }

    fn operand_ty(&self, operand: Operand) -> Result<AirTy, StageBError> {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => Ok(self.place(place)?.ty),
            Operand::Const(id) => self.view.consts.get(id.index()).map(|row| row.ty)
                .ok_or_else(|| self.unsupported("constant index")),
        }
    }

    fn local_ty(&self, local: Local) -> Result<AirTy, StageBError> {
        self.view.locals.get(local.index()).map(|row| row.ty)
            .ok_or_else(|| self.unsupported("local index"))
    }

    fn operand_range(&self, range: Range) -> Result<&'b [Operand], StageBError> {
        self.view.operands.get(range.range()).ok_or_else(|| self.unsupported("operand range"))
    }

    fn set_tag(&mut self, place: PlaceId, variant: u32) -> Result<(), StageBError> {
        let air_ty = self.place(place)?.ty;
        let layout = self.cx.layout_of(air_ty, self.tys)?;
        let tag = layout.enum_tag().ok_or(StageBError::Layout { ty: air_ty })?;
        let (offset, ty, values) = match tag {
            EnumTag::Single { variant: present, .. } => {
                return if variant == present { Ok(()) } else { Err(StageBError::Layout { ty: air_ty }) };
            }
            EnumTag::Explicit { offset, ty, values, .. } => (offset, ty, values),
            EnumTag::Niche { data_variant, .. } if data_variant == variant => return Ok(()),
            EnumTag::Niche { offset, ty, values, first_tagged, last_tagged, .. }
                if (first_tagged..=last_tagged).contains(&variant) => (offset, ty, values),
            EnumTag::Niche { .. } => return Err(StageBError::Layout { ty: air_ty }),
        };
        let bits = *values.get(idx(variant)).ok_or(StageBError::Layout { ty: air_ty })?;
        let addr = self.address(place)?;
        let addr = self.add_offset(addr, offset);
        let value = self.tag_bits(ty, bits)?;
        self.store_mem(value, addr, 0);
        Ok(())
    }

    fn discriminant(&mut self, place: PlaceId, result: Ty) -> Result<Ssa, StageBError> using alloc: Alloc<'_> {
        let air_ty = self.place(place)?.ty;
        let layout = self.cx.layout_of(air_ty, self.tys)?;
        let tag = layout.enum_tag().ok_or(StageBError::Layout { ty: air_ty })?;
        let (offset, tag_ty, signed, table) = match tag {
            EnumTag::Single { discriminant, .. } => return self.tag_bits(result, discriminant),
            EnumTag::Explicit { offset, ty, signed, .. } => (offset, ty, signed, None),
            EnumTag::Niche { offset, ty, data_variant, first_tagged, last_tagged, values, discriminants } => {
                if values.len() != discriminants.len() || first_tagged > last_tagged {
                    return Err(StageBError::Layout { ty: air_ty });
                }
                let default = *discriminants.get(idx(data_variant)).ok_or(StageBError::Layout { ty: air_ty })?;
                let tagged = idx(first_tagged)..=idx(last_tagged);
                let physical = values.get(tagged.clone()).ok_or(StageBError::Layout { ty: air_ty })?;
                let logical = discriminants.get(tagged).ok_or(StageBError::Layout { ty: air_ty })?;
                let mut comparisons = scratch(Vec::try_with_capacity(physical.len())
                    .map_err(StageBError::allocation(self.statement, "niche comparison allocation"))?, alloc);
                for (index, (&bits, &value)) in (first_tagged..=last_tagged).zip(physical.iter().zip(logical)) {
                    if index != data_variant {
                        comparisons.push((bits, value));
                    }
                }
                (offset, ty, false, Some((default, comparisons)))
            }
        };
        let addr = self.address(place)?;
        let addr = self.add_offset(addr, offset);
        let bits = self.load_mem(tag_ty, addr, 0);
        if let Some((default, table)) = table {
            let mut value = self.tag_bits(result, default)?;
            for &(physical, logical) in table.iter() {
                let pattern = self.tag_bits(tag_ty, physical)?;
                let equal = self.builder.icmp(IntCond::Eq, bits, pattern);
                let logical = self.tag_bits(result, logical)?;
                value = self.builder.select(Flags::NONE, equal, logical, value);
            }
            return Ok(value);
        }
        if tag_ty == result {
            return Ok(bits);
        }
        if !tag_ty.is_int() || !result.is_int() {
            return Err(StageBError::Layout { ty: air_ty });
        }
        let op = if tag_ty.bits(self.opts.ptr_bits) < result.bits(self.opts.ptr_bits) {
            if signed { Op::Sext } else { Op::Zext }
        } else {
            Op::Trunc
        };
        Ok(self.builder.convert(op, Flags::NONE, result, bits))
    }

    fn aggregate(
        &mut self, dest: PlaceId, kind: AggregateKind, ty: AirTy, operands: Range,
    ) -> Result<(), StageBError> using alloc: Alloc<'_> {
        let layout = self.cx.layout_of(ty, self.tys)?;
        let size = layout.size;
        if size == 0 {
            return Ok(());
        }
        let variant = match kind {
            AggregateKind::Adt(variant) if layout.enum_tag().is_some() => Some((
                variant,
                layout.variant_fields(variant).ok_or(StageBError::Layout { ty })?,
            )),
            AggregateKind::Adt(_)
            | AggregateKind::Tuple
            | AggregateKind::Array
            | AggregateKind::Closure
            | AggregateKind::Coroutine => None,
        };
        let variant_index = variant.map(|(variant, _)| variant);
        let fields = scratch(Vec::from_slice(variant.map_or(layout.fields, |(_, fields)| fields)), alloc);
        let operands = self.operand_range(operands)?;
        if fields.len() != operands.len() {
            return Err(StageBError::Layout { ty });
        }
        let mut values = scratch(Vec::try_with_capacity(operands.len())
            .map_err(StageBError::allocation(self.statement, "aggregate operand allocation"))?, alloc);
        for &operand in operands {
            values.push(self.capture_value(operand)?);
        }
        let addr = self.address(dest)?;
        if fields.iter().any(|f| f.bit.is_some()) {
            let zero = self.builder.iconst(Ty::I8, 0);
            let bytes = self.builder.iconst(self.builder.usize_ty(), u128::from(size));
            self.builder.bulk(Op::Memset, Flags::NONE, addr, zero, bytes, MemAttrs::default());
        }
        for (&field, &value) in fields.iter().zip(values.iter()) {
            if let Some(bf) = field.bit {
                self.write_bitfield(addr, size, bf, value)?;
            } else {
                self.write_field(addr, field, value)?;
            }
        }
        if let Some(variant) = variant_index {
            self.set_tag(dest, variant)?;
        } else if kind == AggregateKind::Coroutine {
            let (tag_offset, tag_ty) = self
                .cx
                .coroutine_tag(ty, self.tys)?
                .ok_or(StageBError::CoroutineLayout)?;
            let unresumed = self.builder.iconst(tag_ty, u128::from(coroutine::UNRESUMED));
            let offset = i32::try_from(tag_offset).map_err(|_| StageBError::Layout { ty })?;
            self.builder.store(Flags::NONE, unresumed, addr, offset, MemAttrs::aligned(0));
        }
        Ok(())
    }

    fn capture_value(&mut self, operand: Operand) -> Result<Ssa, StageBError> {
        let ty = self.operand_ty(operand)?;
        let value = self.operand(operand)?;
        let layout = self.local_layout(ty)?;
        if layout.ty.is_some() {
            return Ok(value);
        }
        // An aggregate operand is represented by its address. Snapshot it
        // before any destination field is written so overlapping operands
        // (for example swapping tuple fields) retain assignment semantics.
        let size = u32::try_from(layout.size).map_err(|_| StageBError::Layout { ty })?;
        let slot = self.temp_slot(size, layout.align_log);
        let address = self.builder.slot_addr(slot);
        let len = self.builder.iconst(self.builder.usize_ty(), u128::from(size));
        self.builder.bulk(Op::Memcpy, Flags::NONE, address, value, len, MemAttrs::default());
        Ok(address)
    }

    fn unsize(&mut self, operand: Operand, dest: PlaceId) -> Result<(), StageBError> using alloc: Alloc<'_> {
        let from = self.operand_ty(operand)?;
        let to = self.place(dest)?.ty;
        if from == to {
            let value = self.operand(operand)?;
            return self.write(dest, value);
        }
        let scalar = self.local_layout(from)?.ty;
        let source = self.capture_value(operand)?;
        let target = self.address(dest)?;
        let plan = self.cx.unsize_plan(from, to)?;
        let source_pointer = plan.source_pointer;
        let dest_pointer = plan.dest_pointer;
        let metadata = plan.metadata;
        let copies = scratch(Vec::from_slice(plan.copies), alloc);
        let source_ptr = if let Some(Ty::PTR) = scalar {
            source
        } else {
            self.add_offset(source, source_pointer)
        };
        let (data, old_metadata) = if matches!(metadata, UnsizeMetadata::Upcast(_)) {
            let [data, old] = self.read_wide(source_ptr, Ty::PTR);
            (data, Some(old))
        } else if scalar == Some(Ty::PTR) {
            (source_ptr, None)
        } else {
            let data = self.load_mem(Ty::PTR, source_ptr, 0);
            (data, None)
        };
        let metadata = match metadata {
            UnsizeMetadata::Length(length) => self.builder.iconst(self.builder.usize_ty(), length),
            UnsizeMetadata::Vtable(place) => {
                let reference = self.builder.reference(RefKind::Vtable, place);
                self.builder.data_addr(reference)
            }
            UnsizeMetadata::Upcast(offset) => {
                let table = old_metadata.ok_or_else(|| self.unsupported("missing source vtable for upcast"))?;
                match offset {
                    Some(offset) => self.load_mem(Ty::PTR, table, offset),
                    None => table,
                }
            }
        };
        for copy in copies.iter() {
            let source = self.add_offset(source, copy.source);
            let target = self.add_offset(target, copy.dest);
            self.copy_aggregate(target, source, copy.size);
        }
        let target = self.add_offset(target, dest_pointer);
        self.write_wide(target, [data, metadata]);
        Ok(())
    }

    fn repeat_byte(&self, operand: Operand, elem: LocalLayout) -> Result<Option<u8>, StageBError> {
        let Operand::Const(id) = operand else { return Ok(None) };
        let row = self.view.consts.get(id.index()).ok_or_else(|| self.unsupported("constant index"))?;
        let ConstKind::Scalar { bits } = row.kind else { return Ok(None) };
        let Some(ty) = elem.ty else { return Ok(None) };
        if !ty.is_scalar() || ty.is_ptr() && bits != 0
            || Some(u64::from(ty.bits(self.opts.ptr_bits))) != elem.size.checked_mul(8)
        {
            return Ok(None);
        }
        // The fill byte must match the scalar store, including iN's sign bits.
        let bits = match self.bit_int_spec(row.ty) {
            Some((signed, width)) => normalize_const_bits(bits, ty.bits(self.opts.ptr_bits), signed, width),
            None => bits,
        };
        let bytes = bits.to_le_bytes();
        let len = usize::try_from(elem.size).map_err(|_| StageBError::Layout { ty: row.ty })?;
        let Some((&first, rest)) = bytes.get(..len).and_then(|slice| slice.split_first()) else {
            return Ok(None);
        };
        Ok(rest.iter().all(|&byte| byte == first).then_some(first))
    }

    fn repeat(&mut self, dest: PlaceId, operand: Operand, count: ConstId) -> Result<(), StageBError> {
        let ty = self.place(dest)?.ty;
        let layout = self.local_layout(ty)?;
        let (elem, array_count) = self.array_shape(ty)?.ok_or(StageBError::Layout { ty })?;
        let elem_layout = self.local_layout(elem)?;
        let count = match self.view.consts.get(count.index())
            .ok_or(StageBError::MissingScalarConstant { constant: count })?.kind {
            ConstKind::Scalar { bits } => u64::try_from(bits).map_err(|_| StageBError::Layout { ty })?,
            ConstKind::Param(index) => {
                // A specialized array may no longer carry the parameter's identity.
                // When both are still symbolic, the layout must resolve this parameter.
                if let Some(PortableTy::ArrayGeneric(_, length)) = self.tys.get(ty) {
                    if let Some(PortableTy::ConstParam(expected)) = self.tys.get(length) {
                        if expected != index {
                            return Err(StageBError::Layout { ty });
                        }
                    }
                }
                array_count
            }
            ConstKind::Bytes(_)
            | ConstKind::Item { .. }
            | ConstKind::Promoted(_)
            | ConstKind::FnItem { .. }
            | ConstKind::StaticAddr(_)
            | ConstKind::Anon(_)
            | ConstKind::CStr(_) => return Err(self.unsupported("repeat length without a constant value")),
        };
        if count != array_count || elem_layout.size.checked_mul(count) != Some(layout.size) {
            return Err(StageBError::Layout { ty });
        }
        // A zero count leaves the evaluated operand available for AIR's drop.
        if count == 0 {
            return Ok(());
        }
        if elem_layout.size == 0 {
            self.operand(operand)?;
            return Ok(());
        }
        let dest = self.address(dest)?;
        if let Some(byte) = self.repeat_byte(operand, elem_layout)? {
            let fill = self.builder.iconst(Ty::I8, u128::from(byte));
            let bytes = self.builder.iconst(self.builder.usize_ty(), u128::from(layout.size));
            self.builder.bulk(Op::Memset, Flags::NONE, dest, fill, bytes, MemAttrs::default());
            return Ok(());
        }

        // Snapshot an address-represented element once, before writing any overlapping destination.
        let value = self.capture_value(operand)?;
        let field = FieldLayout::byte(Some(elem), 0);
        if count <= 16 && elem_layout.ty.is_some() {
            for index in 0..count {
                self.write_field(dest, FieldLayout::byte(field.ty, index * elem_layout.size), value)?;
            }
            return Ok(());
        }

        let header = self.builder.create_block(BlockKind::Normal);
        let body = self.builder.create_block(BlockKind::Normal);
        let exit = self.builder.create_block(BlockKind::Normal);
        let word = self.builder.usize_ty();
        let zero = self.builder.iconst(word, 0);
        let limit = self.builder.iconst(word, u128::from(count));
        self.builder.jump((header, &[zero]));
        self.builder.begin(header);
        let index = self.builder.param(word);
        let more = self.builder.icmp(IntCond::Ult, index, limit);
        self.builder.br(Flags::NONE, more, (body, &[]), (exit, &[]));
        self.builder.begin(body);
        let address = self.indexed_address(dest, index, elem_layout.size);
        self.write_field(address, field, value)?;
        let one = self.builder.iconst(word, 1);
        let next = self.builder.binary(Op::Add, Flags::NONE, index, one);
        self.builder.jump((header, &[next]));
        self.builder.begin(exit);
        Ok(())
    }

    fn assign(&mut self, dest: PlaceId, value: Value) -> Result<(), StageBError> using alloc: Alloc<'_> {
        let ty = self.place(dest)?.ty;
        let value = match value {
            Value::Use(operand) => self.operand(operand)?,
            Value::RawAddress { place, .. } => self.reference_value(place)?,
            Value::Binary { op, lhs, rhs } => self.binary(op, lhs, rhs)?,
            Value::CheckedBinary { op, lhs, rhs } => return self.checked_binary(dest, op, lhs, rhs),
            Value::Repeat { operand, count } => return self.repeat(dest, operand, count),
            Value::ThreadLocalAddr(id) => self.cx.constant_address(&mut self.builder, id)?,
            Value::Unary { op: UnOp::PtrMetadata, operand } => {
                let source_ty = self.operand_ty(operand)?;
                let metadata = match self.cx.storage_layout(source_ty, self.tys)?.kind {
                    LayoutKind::WidePointer(metadata) => metadata,
                    LayoutKind::Scalar(Ty::PTR) => {
                        self.operand(operand)?;
                        return self.write(dest, ZST);
                    }
                    LayoutKind::Scalar(_)
                    | LayoutKind::Unsized { .. }
                    | LayoutKind::Aggregate
                    | LayoutKind::Array { .. }
                    | LayoutKind::Enum(_)
                    | LayoutKind::FlatEnum { .. }
                    | LayoutKind::Closure { .. } => {
                        return Err(self.unsupported("pointer metadata on a value without pointer layout"));
                    }
                };
                let pointer = self.operand(operand)?;
                let offset = i32::try_from(self.opts.ptr_bits / 8).map_err(|_| StageBError::Layout { ty })?;
                let value = self.load_mem(metadata, pointer, offset);
                let layout = self.local_layout(ty)?;
                if layout.ty.is_none() {
                    if layout.size != u64::from(self.opts.ptr_bits / 8) {
                        return Err(StageBError::Layout { ty });
                    }
                    let address = self.address(dest)?;
                    self.store_mem(value, address, 0);
                    return Ok(());
                }
                value
            }
            Value::Unary { op, operand } => {
                let operand_ty = self.operand_ty(operand)?;
                let value = self.operand(operand)?;
                if value == ZST {
                    return Err(self.unsupported("zero-sized unary operand"));
                }
                let lir_op = match op {
                    UnOp::Not => Op::Not,
                    UnOp::Neg if self.builder.ty(value).is_float() => Op::Fneg,
                    UnOp::Neg => Op::Neg,
                    UnOp::PtrMetadata => return Err(self.unsupported("pointer metadata as a scalar unary operation")),
                };
                let res = self.builder.unary(lir_op, Flags::NONE, value);
                match self.bit_int_spec(operand_ty) {
                    Some((signed, bits)) if matches!(op, UnOp::Neg) || (matches!(op, UnOp::Not) && !signed) => {
                        self.normalize_bit_int(res, signed, bits)
                    }
                    Some(_) | None => res,
                }
            }
            Value::Cast { kind: CastKind::ReifyFnPointer | CastKind::ClosureFnPointer, operand, .. } => {
                let ty = self.operand_ty(operand)?;
                self.operand(operand)?;
                let place = self.cx.reify_function(ty)?;
                let reference = self.builder.reference(RefKind::Func, place);
                self.builder.func_addr(reference)
            }
            Value::Cast { kind: CastKind::Unsize, operand, .. } => {
                return self.unsize(operand, dest);
            }
            Value::Cast { kind: CastKind::PtrToPtr | CastKind::MutToConstPointer | CastKind::ArrayToPointer, operand, ty } => {
                let source_ty = self.operand_ty(operand)?;
                let source = match self.cx.storage_layout(source_ty, self.tys)?.kind {
                    LayoutKind::Scalar(Ty::PTR) => None,
                    LayoutKind::WidePointer(metadata) => Some(metadata),
                    LayoutKind::Scalar(_)
                    | LayoutKind::Unsized { .. }
                    | LayoutKind::Aggregate
                    | LayoutKind::Array { .. }
                    | LayoutKind::Enum(_)
                    | LayoutKind::FlatEnum { .. }
                    | LayoutKind::Closure { .. } => {
                        return Err(self.unsupported("pointer cast without source pointer layout"));
                    }
                };
                let target = match self.cx.storage_layout(ty, self.tys)?.kind {
                    LayoutKind::Scalar(Ty::PTR) => None,
                    LayoutKind::WidePointer(metadata) => Some(metadata),
                    LayoutKind::Scalar(_)
                    | LayoutKind::Unsized { .. }
                    | LayoutKind::Aggregate
                    | LayoutKind::Array { .. }
                    | LayoutKind::Enum(_)
                    | LayoutKind::FlatEnum { .. }
                    | LayoutKind::Closure { .. } => {
                        return Err(self.unsupported("pointer cast without target pointer layout"));
                    }
                };
                let value = self.operand(operand)?;
                match (source, target) {
                    (None, None) => value,
                    (Some(a), Some(b)) if a == b => value,
                    (Some(_), None) => self.load_mem(Ty::PTR, value, 0),
                    (None, Some(_)) | (Some(_), Some(_)) => {
                        return Err(self.unsupported("pointer cast changing metadata representation"));
                    }
                }
            }
            Value::Cast { kind, operand, ty } => {
                let from_air = self.operand_ty(operand)?;
                let operand = self.operand(operand)?;
                if operand == ZST {
                    return Err(self.unsupported("zero-sized cast"));
                }
                let from = self.builder.ty(operand);
                let to = self.local_layout(ty)?.ty.ok_or(StageBError::Layout { ty })?;
                let op = match kind {
                    CastKind::IntToInt => {
                        let converted = if from == to {
                            operand
                        } else if from.bits(self.opts.ptr_bits) > to.bits(self.opts.ptr_bits) {
                            self.builder.convert(Op::Trunc, Flags::NONE, to, operand)
                        } else if self.signed(from_air) {
                            self.builder.convert(Op::Sext, Flags::NONE, to, operand)
                        } else {
                            self.builder.convert(Op::Zext, Flags::NONE, to, operand)
                        };
                        let normalized = match self.bit_int_spec(ty) {
                            Some((dst_signed, dst_bits)) => {
                                self.normalize_bit_int(converted, dst_signed, dst_bits)
                            }
                            None => converted,
                        };
                        return self.write(dest, normalized);
                    }
                    CastKind::IntToFloat if self.signed(from_air) => Op::SitoFp,
                    CastKind::IntToFloat => Op::UitoFp,
                    CastKind::FloatToInt if self.signed(ty) => Op::FptoSi,
                    CastKind::FloatToInt => Op::FptoUi,
                    CastKind::FloatToFloat if from == to => return self.write(dest, operand),
                    CastKind::FloatToFloat if from.bits(self.opts.ptr_bits) > to.bits(self.opts.ptr_bits) => Op::Fptrunc,
                    CastKind::FloatToFloat => Op::Fpext,
                    CastKind::ExposeAddr => Op::Expose,
                    CastKind::FromExposedAddr => Op::FromExposed,
                    CastKind::Transmute if from == to => return self.write(dest, operand),
                    CastKind::Transmute => Op::Bitcast,
                    CastKind::FnPtrToPtr | CastKind::UnsafeFnPointer if from == to => {
                        return self.write(dest, operand);
                    }
                    CastKind::FnPtrToPtr
                    | CastKind::UnsafeFnPointer
                    | CastKind::PtrToPtr
                    | CastKind::Unsize
                    | CastKind::ReifyFnPointer
                    | CastKind::ClosureFnPointer
                    | CastKind::MutToConstPointer
                    | CastKind::ArrayToPointer => return Err(self.unsupported("unsupported cast ABI")),
                };
                let mut converted = self.builder.convert(op, Flags::NONE, to, operand);
                if kind == CastKind::FloatToInt {
                    if let Some((signed, bits)) = self.bit_int_spec(ty) {
                        // FptoSi/FptoUi saturate at the storage width. Narrower
                        // integers also need a clamp to their logical range.
                        let storage = to.bits(self.opts.ptr_bits);
                        if bits != 0 && u32::from(bits) < storage {
                            let bound = 1u128 << (bits - u8::from(signed));
                            if signed {
                                let min = self.builder.iconst(to, normalize_const_bits(bound, storage, true, bits));
                                let below = self.builder.icmp(IntCond::Slt, converted, min);
                                converted = self.builder.select(Flags::NONE, below, min, converted);
                            }
                            let max = self.builder.iconst(to, bound - 1);
                            let cond = if signed { IntCond::Sgt } else { IntCond::Ugt };
                            let above = self.builder.icmp(cond, converted, max);
                            converted = self.builder.select(Flags::NONE, above, max, converted);
                        }
                    }
                }
                converted
            }
            Value::Aggregate { kind, ty, operands } => return self.aggregate(dest, kind, ty, operands),
            Value::Discriminant(place) => {
                let result = self.local_layout(ty)?.ty.ok_or(StageBError::Layout { ty })?;
                self.discriminant(place, result)?
            }
            Value::Len(place) => {
                let source = self.place(place)?.ty;
                match self.array_shape(source)? {
                    Some((_, count)) => self.constant(ty, u128::from(count))?,
                    None if matches!(self.tys.get(source), Some(PortableTy::Slice(_) | PortableTy::Str)) => {
                        let [_, length] = self.slice_words(place)?;
                        length
                    }
                    None => return Err(self.unsupported("length of a non-array or slice place")),
                }
            }
            Value::SizeOf(of) => {
                let size = self.local_layout(of)?.size;
                self.constant(ty, u128::from(size))?
            }
            Value::AlignOf(of) => {
                let align_log = self.local_layout(of)?.align_log;
                let align = 1u128.checked_shl(u32::from(align_log)).ok_or(StageBError::Layout { ty: of })?;
                self.constant(ty, align)?
            }
            Value::OffsetOf { .. } => return Err(self.unsupported("unresolved offset_of field path")),
            Value::FormatArgs { .. } => return Err(self.unsupported("unresolved format argument template")),
        };
        self.write(dest, value)
    }

    fn make_closure(
        &mut self, dest: PlaceId, callee: CalleeId, captures: Range,
    ) -> Result<(), StageBError> using alloc: Alloc<'_> {
        let ty = self.place(dest)?.ty;
        let layout = self.cx.layout_of(ty, self.tys)?;
        let LayoutKind::Closure { entry_offset } = layout.kind else {
            return Err(StageBError::Layout { ty });
        };
        let fields = scratch(Vec::from_slice(layout.fields), alloc);
        let captures = self.operand_range(captures)?;
        if captures.len() != fields.len() {
            return Err(StageBError::Layout { ty });
        }
        let WitnessPlan::Monomorphic { reference, .. } = self.cx.witness_for(callee, self.tys) else {
            return Err(StageBError::Witness { callee });
        };
        let mut values = scratch(Vec::try_with_capacity(captures.len())
            .map_err(StageBError::allocation(self.statement, "closure capture allocation"))?, alloc);
        for &operand in captures {
            values.push(self.capture_value(operand)?);
        }
        let reference = self.builder.reference(RefKind::Func, reference);
        let entry = self.builder.func_addr(reference);
        let addr = self.address(dest)?;
        let entry_addr = self.add_offset(addr, entry_offset);
        self.store_mem(entry, entry_addr, 0);
        for (&field, &value) in fields.iter().zip(values.iter()) {
            self.write_field(addr, field, value)?;
        }
        Ok(())
    }

    fn call_target(&mut self, target: Target, conv: Conv, unwind: Option<Block>) using alloc: Alloc<'_> {
        self.call_params.clear();
        for &value in self.call_args.iter() {
            self.call_params.push(Param::of(self.builder.ty(value)));
        }
        let sig = self.builder.sig(conv, Variadic::No, self.call_params.as_slice(), &[]);
        self.call_with_sig(target, sig, unwind);
    }

    fn call_with_sig(&mut self, target: Target, sig: SigId, unwind: Option<Block>) -> Ssa {
        let args = self.call_args.as_slice();
        if let Some(unwind) = unwind {
            let next = self.builder.create_block(BlockKind::Normal);
            let value = match target {
                Target::Direct(callee) => self.builder.invoke(Flags::NONE, callee, sig, args, next, unwind),
                Target::Indirect(callee) => self.builder.invoke_indirect(Flags::NONE, callee, sig, args, next, unwind),
            };
            self.builder.begin(next);
            value
        } else {
            match target {
                Target::Direct(callee) => self.builder.call(Flags::NONE, callee, sig, args),
                Target::Indirect(callee) => self.builder.call_indirect(Flags::NONE, callee, sig, args),
            }
        }
    }

    fn intrinsic(
        &mut self, callee: CalleeId, witness_args: Range, using_args: Range, args: Range,
        dest: Option<PlaceId>, next: Option<AirBlock>, liveness: BlockLiveness<'_>,
    ) -> Result<(), StageBError> using alloc: Alloc<'_> {
        let witnesses = self.operand_range(witness_args)?;
        let using = self.operand_range(using_args)?;
        let regular = self.operand_range(args)?;
        let total_inputs = witnesses.len().checked_add(using.len())
            .and_then(|len| len.checked_add(regular.len()))
            .ok_or_else(|| self.unsupported("intrinsic input count"))?;
        self.intrinsic_inputs.clear();
        self.intrinsic_inputs.reserve(total_inputs);
        for &arg in witnesses.iter().chain(using).chain(regular) {
            let ty = self.operand_ty(arg)?;
            let kind = self.local_layout(ty)?.ty;
            let value = self.operand(arg)?;
            let value = match kind {
                Some(Ty::NONE) => IntrinsicValue::None,
                Some(_) => IntrinsicValue::Scalar(value),
                None => IntrinsicValue::At(value),
            };
            self.intrinsic_inputs.push((ty, value));
        }
        let result = dest.map(|place| self.place(place).map(|row| row.ty)).transpose()?;
        let out = self.cx.intrinsic(&mut self.builder, StageBIntrinsic {
            callee,
            inputs: self.intrinsic_inputs.as_slice(),
            result,
            diverges: next.is_none(),
            statement: self.statement,
            inherited: self.caller_location,
        })?;
        if matches!(out, IntrinsicResult::Diverges) {
            return Ok(());
        }
        if let Some((dest, ty)) = dest.zip(result) {
            let layout = self.local_layout(ty)?;
            if layout.ty != Some(Ty::NONE) {
                match out {
                    IntrinsicResult::Value(IntrinsicValue::None) => {
                        return Err(self.unsupported("intrinsic result without a value"));
                    }
                    IntrinsicResult::Value(IntrinsicValue::At(addr)) => {
                        let value = match layout.ty {
                            Some(ty) => self.load_mem(ty, addr, 0),
                            None => addr,
                        };
                        self.write(dest, value)?;
                    }
                    IntrinsicResult::Value(IntrinsicValue::Scalar(mut value)) => match layout.ty {
                        Some(ty) => {
                            if ty == Ty::I1 && self.builder.ty(value) == Ty::I8 {
                                value = self.builder.convert(Op::Trunc, Flags::NONE, ty, value);
                            }
                            self.write(dest, value)?;
                        }
                        None => {
                            let addr = self.address(dest)?;
                            self.store_mem(value, addr, 0);
                        }
                    },
                    IntrinsicResult::Pair(fields) => {
                        let addr = self.address(dest)?;
                        for (offset, value) in fields {
                            let at = self.add_offset(addr, offset);
                            self.store_mem(value, at, 0);
                        }
                    }
                    IntrinsicResult::Diverges => return Ok(()),
                }
            }
            if next.is_some() {
                self.set_drop_flags(dest, true)?;
            }
        }
        if let Some(next) = next {
            self.jump(next, liveness)?;
        } else {
            self.end_stmt_temps();
            self.builder.unreachable();
        }
        Ok(())
    }

    fn dynamic_receiver(
        &mut self, receiver: Operand, method_offset: i32, by_value: bool,
    ) -> Result<(Ssa, Ssa), StageBError> using alloc: Alloc<'_> {
        let [argument, table] = if by_value {
            let Operand::Move(place) = receiver else {
                return Err(self.unsupported("a by-value trait receiver outside an owned place"));
            };
            let address = self.place_address(place)?;
            self.set_drop_flags(place, false)?;
            [address.data, address.metadata.ok_or_else(|| self.unsupported("a trait receiver without vtable metadata"))?]
        } else {
            let ty = self.operand_ty(receiver)?;
            let value = self.operand(receiver)?;
            let size = self.local_layout(ty)?.size;
            if value == ZST || !self.builder.ty(value).is_ptr() {
                return Err(self.unsupported("a trait receiver with a non-pointer ABI"));
            }
            let plan = self.cx.dynamic_receiver_plan(ty)?;
            let word = self.opts.ptr_bits / 8;
            let offset = i32::try_from(plan.wide_pointer_offset).map_err(|_| StageBError::Layout { ty })?;
            let end = plan.wide_pointer_offset.checked_add(u64::from(word) * 2).ok_or(StageBError::Layout { ty })?;
            if end > size {
                return Err(StageBError::Layout { ty });
            }
            let word = i32::try_from(word).map_err(|_| StageBError::Layout { ty })?;
            let meta_offset = offset.checked_add(word).ok_or(StageBError::Layout { ty })?;
            let indirect = match plan.indirect {
                Some(layout) => {
                    let copies = scratch(Vec::from_slice(plan.copies), alloc);
                    let pointer_end = layout.pointer_offset.checked_add(u64::from(self.opts.ptr_bits / 8))
                        .ok_or(StageBError::Layout { ty })?;
                    if pointer_end > u64::from(layout.size) {
                        return Err(StageBError::Layout { ty });
                    }
                    let slot = self.temp_slot(layout.size, layout.align);
                    let address = self.builder.slot_addr(slot);
                    let offset = i32::try_from(layout.pointer_offset).map_err(|_| StageBError::Layout { ty })?;
                    for copy in copies.iter() {
                        if copy.dest.checked_add(copy.size).map_or(true, |end| end > size)
                            || copy.source.checked_add(copy.size).map_or(true, |end| end > u64::from(layout.size))
                        {
                            return Err(StageBError::Layout { ty });
                        }
                        let source = self.builder.iconst(self.builder.usize_ty(), u128::from(copy.dest));
                        let source = self.builder.ptr_add(Flags::NONE, value, source);
                        let dest = self.builder.iconst(self.builder.usize_ty(), u128::from(copy.source));
                        let dest = self.builder.ptr_add(Flags::NONE, address, dest);
                        let bytes = self.builder.iconst(self.builder.usize_ty(), u128::from(copy.size));
                        self.builder.bulk(Op::Memmove, Flags::NONE, dest, source, bytes, MemAttrs::default());
                    }
                    Some((address, offset))
                }
                None => None,
            };
            let data = self.load_mem(Ty::PTR, value, offset);
            let table = self.load_mem(Ty::PTR, value, meta_offset);
            let argument = match indirect {
                Some((address, offset)) => {
                    self.store_mem(data, address, offset);
                    address
                }
                None => data,
            };
            [argument, table]
        };
        let method = self.load_mem(Ty::PTR, table, method_offset);
        Ok((method, argument))
    }

    fn call_poly(
        &mut self, callee: CalleeId, witness_args: Range, using_args: Range, args: Range,
        dest: Option<PlaceId>, next: Option<AirBlock>, unwind: Unwind, tail: Option<CallPass>,
        liveness: BlockLiveness<'_>,
    ) -> Result<(), StageBError> using alloc: Alloc<'_> {
        let row = self.view.callees.get(callee.index()).ok_or(StageBError::Witness { callee })?;
        if matches!(row, Callee::Intrinsic { .. }) {
            if tail.is_some() {
                return Err(self.unsupported("tail call to an intrinsic"));
            }
            return self.intrinsic(callee, witness_args, using_args, args, dest, next, liveness);
        }
        let plan = self.cx.witness_for(callee, self.tys);
        let witnesses = self.operand_range(witness_args)?;
        let regular = self.operand_range(args)?;
        let using = self.operand_range(using_args)?;
        let mut dynamic_receiver = None;
        let (target, conv, pass_witnesses) = match plan {
            WitnessPlan::Monomorphic { reference, pass_witnesses, conv } => {
                self.stats.specialized_calls = self.stats.specialized_calls.checked_add(1)
                    .ok_or_else(|| self.unsupported("specialized call count"))?;
                (Target::Direct(self.builder.reference(RefKind::Func, reference)), conv, pass_witnesses)
            }
            WitnessPlan::Shared { table_arg, method_offset, conv } => {
                let table_arg = witnesses.get(idx(table_arg)).copied()
                    .ok_or(StageBError::Witness { callee })?;
                let table = self.operand(table_arg)?;
                if table == ZST || !self.builder.ty(table).is_ptr() {
                    return Err(StageBError::Witness { callee });
                }
                let address = self.add_offset(table, u64::from(method_offset));
                let method = self.load_mem(Ty::PTR, address, 0);
                self.stats.shared_witness_calls = self.stats.shared_witness_calls.checked_add(1)
                    .ok_or_else(|| self.unsupported("shared witness call count"))?;
                (Target::Indirect(method), conv, true)
            }
            WitnessPlan::Indirect { conv } => {
                let Callee::Value(value) = *row else {
                    return Err(StageBError::Witness { callee });
                };
                let value = self.operand(value)?;
                if value == ZST || !self.builder.ty(value).is_ptr() {
                    return Err(StageBError::Witness { callee });
                }
                (Target::Indirect(value), conv, false)
            }
            WitnessPlan::ErasedMethod { method_offset, conv } => {
                let Callee::WitnessMethod { witness, .. } = *row else {
                    return Err(StageBError::Witness { callee });
                };
                let table = self.operand(witness)?;
                if table == ZST || !self.builder.ty(table).is_ptr() {
                    return Err(StageBError::Witness { callee });
                }
                let address = self.add_offset(table, u64::from(method_offset));
                let method = self.load_mem(Ty::PTR, address, 0);
                self.stats.shared_witness_calls = self.stats.shared_witness_calls.checked_add(1)
                    .ok_or_else(|| self.unsupported("shared witness call count"))?;
                (Target::Indirect(method), conv, false)
            }
            WitnessPlan::Dynamic { method_offset, by_value } => {
                if tail.is_some() && by_value {
                    return Err(self.unsupported("by-value dynamic tail-call receiver"));
                }
                let receiver = *regular.first().ok_or(StageBError::Witness { callee })?;
                let (method, data) = self.dynamic_receiver(receiver, method_offset, by_value)?;
                dynamic_receiver = Some(data);
                (Target::Indirect(method), Conv::C, false)
            }
            WitnessPlan::Unavailable => return Err(StageBError::Witness { callee }),
        };
        let abi = self.cx.callee_abi(callee, conv)?;
        if tail.is_some() && abi.variadic.is_some() {
            return Err(self.unsupported("variadic tail call"));
        }
        let fixed = abi.variadic.map_or(regular.len(), idx);
        let tracked = self.cx.call_tracks_caller(callee)?;
        if fixed > regular.len()
            || abi.variadic.is_some() && (!abi.nounwind || !using.is_empty() || tracked || pass_witnesses)
        {
            return Err(self.unsupported("variadic call signature"));
        }
        self.call_params.clear();
        self.call_args.clear();
        let mut registers = CAbiRegisters::default();
        let ty = if tail.is_some() {
            self.return_local.map(|local| self.local_ty(local)).transpose()?
        } else {
            dest.map(|place| self.place(place).map(|row| row.ty)).transpose()?
        };
        let pass = match ty {
            Some(ty) => self.cx.call_pass(ty, self.tys, abi)?,
            None => CallPass::Ignore,
        };
        if tail.map_or(false, |caller_pass| caller_pass != pass) {
            return Err(self.unsupported("tail-call result ABI mismatch"));
        }
        let (result_regs, result_count, hidden) = pass.result_registers();
        let returns = result_regs.get(..result_count).ok_or_else(|| self.unsupported("result register count"))?;
        let mut indirect = None;
        if let Some(param) = hidden {
            if abi.c_abi {
                registers.note_hidden_param(param);
            }
            let address = if tail.is_some() {
                self.return_address.ok_or_else(|| self.unsupported("missing result pointer"))?
            } else {
                let ty = ty.ok_or_else(|| self.unsupported("missing indirect result type"))?;
                let layout = self.local_layout(ty)?;
                let size = u32::try_from(layout.size).map_err(|_| StageBError::Layout { ty })?;
                let slot = self.temp_slot(size, layout.align_log);
                let address = self.builder.slot_addr(slot);
                indirect = Some(address);
                address
            };
            self.call_params.push(param);
            self.call_args.push(address);
        }
        for (index, &arg) in regular.iter().chain(using.iter()).enumerate() {
            if index == 0 {
                if let Some(data) = dynamic_receiver {
                    if abi.c_abi {
                        registers.note_ptr_param();
                    }
                    self.call_params.push(Param::of(Ty::PTR));
                    self.call_args.push(data);
                    continue;
                }
            }
            if index >= fixed && abi.variadic.is_some() {
                let value = self.operand(arg)?;
                if value == ZST || !matches!(self.builder.ty(value), Ty::PTR | Ty::I32 | Ty::I64 | Ty::F64)
                    || self.local_layout(self.operand_ty(arg)?)?.ty.is_none()
                {
                    return Err(self.unsupported("C variadic argument without default promotion"));
                }
                self.call_args.push(value);
                continue;
            }
            let ty = self.operand_ty(arg)?;
            let pass = self.cx.call_pass(ty, self.tys, abi)?;
            if tail.is_some() && pass.indirect() {
                return Err(self.unsupported("indirect tail-call argument requires caller storage"));
            }
            if pass == CallPass::Ignore {
                if let Operand::Move(place) = arg {
                    self.set_drop_flags(place, false)?;
                }
                continue;
            }
            if abi.c_abi {
                match registers.advance(pass, self.opts.ptr_bits).map_err(|msg| self.unsupported(msg))? {
                    CAbiGprAction::Direct => {}
                    CAbiGprAction::PadX7ThenSpill => {
                        self.call_params.push(Param::of(Ty::I64));
                        self.call_args.push(self.builder.iconst(Ty::I64, 0));
                    }
                }
            }
            let value = if pass.indirect() { self.capture_value(arg)? } else { self.operand(arg)? };
            self.call_params.extend_from_iter(pass.registers(false).into_iter().filter(|param| !param.ty.is_none()));
            let words = self.read_passed(value, pass)?;
            self.call_args.extend_from_iter(words.into_iter().filter(|&value| value != ZST));
        }
        if tracked {
            if dynamic_receiver.is_some() {
                return Err(self.unsupported("tracked dynamic method"));
            }
            let location = self.caller_location_argument()?;
            self.call_params.push(Param::of(Ty::PTR));
            self.call_args.push(location);
        }
        if pass_witnesses {
            for &arg in witnesses {
                let value = self.operand(arg)?;
                if value == ZST || !self.builder.ty(value).is_ptr() {
                    return Err(StageBError::Witness { callee });
                }
                self.call_params.push(Param::of(Ty::PTR));
                self.call_args.push(value);
            }
        } else {
            for &arg in witnesses {
                if let Operand::Move(place) = arg {
                    self.set_drop_flags(place, false)?;
                }
            }
        }
        let unwind = if tail.is_some() || abi.nounwind { None } else { self.unwind_block(unwind)? };
        let sig = self.builder.sig(abi.conv, abi.variadic(), self.call_params.as_slice(), returns);
        if tail.is_some() {
            self.stmt_temps.clear();
            match target {
                Target::Direct(callee) => self.builder.tail_call(Flags::NONE, callee, sig, self.call_args.as_slice()),
                Target::Indirect(callee) => self.builder.tail_call_indirect(Flags::NONE, callee, sig, self.call_args.as_slice()),
            }
            return Ok(());
        }
        let value = self.call_with_sig(target, sig, unwind);
        if let Some(dest) = dest {
            let mut values = [ZST; 4];
            for (i, slot) in (0u32..).zip(values.iter_mut()) {
                *slot = if i == 0 && returns.is_empty() {
                    indirect.unwrap_or(ZST)
                } else if idx(i) >= returns.len() {
                    ZST
                } else if returns.len() == 1 {
                    value
                } else {
                    // The array has exactly four ABI registers.
                    self.builder.project(value, i)
                };
            }
            self.write_passed(dest, pass, values)?;
            if next.is_some() {
                self.set_drop_flags(dest, true)?;
            }
        }
        if let Some(next) = next {
            self.jump(next, liveness)?;
        } else {
            self.end_stmt_temps();
            self.builder.unreachable();
        }
        Ok(())
    }

    fn drop_step(
        &mut self, step: DropStep, plan: DropPlan<'_>, context: Option<Local>, unwind: DropUnwind,
        active: &mut [bool],
    ) -> Result<(), StageBError> using alloc: Alloc<'_> {
        let field = match step {
            DropStep::Field(field) | DropStep::BoxFree(field) | DropStep::Match { field, .. } => field,
            DropStep::Untouched { owner, .. } => owner,
        };
        let place = field.place;
        let ty = self.place(place)?.ty;
        let untouched = if let DropStep::Untouched { projection, .. } = step {
            let Some(call) = self.cx.untouched_drop_call(ty, projection)? else { return Ok(()) };
            Some(call)
        } else {
            None
        };
        let join = if field.flagged {
            let range = self.drop_affected.get(place.index())
                .filter(|range| range.start < range.end)
                .ok_or_else(|| self.unsupported("missing runtime drop flag"))?;
            let slot = self.drop_slots.get(idx(range.start))
                .ok_or_else(|| self.unsupported("drop flag index"))?.0;
            let condition = self.load_drop_flag(slot);
            let drop = self.builder.create_block(BlockKind::Normal);
            let join = self.builder.create_block(BlockKind::Normal);
            self.builder.switch(condition, (drop, &[]), &[(0, (join, &[]))]);
            self.builder.begin(drop);
            Some(join)
        } else {
            None
        };
        match step {
            DropStep::Field(_) => {
                self.set_drop_flags(place, false)?;
                self.drop_one(place, context, unwind.landing)?;
            }
            DropStep::BoxFree(_) => {
                self.set_drop_flags(place, false)?;
                let base = self.address(place)?;
                let calls = scratch(Vec::from_slice(self.cx.box_drop_calls(ty)?), alloc);
                self.drop_chain(&calls, unwind, |this, call, unwind| {
                    this.drop_at_offset(base, call, unwind.landing)
                })?;
            }
            DropStep::Untouched { .. } => {
                let base = self.address(place)?;
                let call = untouched.ok_or_else(|| self.unsupported("missing untouched field drop call"))?;
                self.drop_at_offset(base, call, unwind.landing)?;
            }
            DropStep::Match { variants, .. } => {
                let tag = self.discriminant(place, Ty::I128)?;
                let indices = variants.range();
                let variants = plan.variants.get(indices.clone())
                    .ok_or_else(|| self.unsupported("drop variant range"))?;
                let after = self.builder.create_block(BlockKind::Normal);
                let mut cases: LinearGuard<Vec<(u128, To<'_>)>, _> = scratch(
                    Vec::try_with_capacity(variants.len())
                        .map_err(StageBError::allocation(self.statement, "drop case allocation"))?,
                    alloc,
                );
                for variant in variants {
                    cases.push((variant.discriminant, (self.builder.create_block(BlockKind::Normal), &[])));
                }
                self.builder.switch(tag, (after, &[]), &cases);
                // Each descent uses a distinct variant on this path. Sibling
                // arms and cleanup suffixes may reuse the same subplan.
                for (index, (&(_, (block, _)), variant)) in indices.zip(cases.iter().zip(variants)) {
                    let flag = active.get_mut(index).ok_or_else(|| self.unsupported("drop variant index"))?;
                    if *flag {
                        return Err(self.unsupported("cyclic drop plan"));
                    }
                    self.builder.begin(block);
                    *flag = true;
                    let result = self.drop_steps(plan, variant.steps, context, unwind, active);
                    *active.get_mut(index).ok_or_else(|| self.unsupported("drop variant index"))? = false;
                    result?;
                    self.builder.jump((after, &[]));
                }
                self.builder.begin(after);
                self.set_drop_flags(place, false)?;
            }
        }
        if let Some(join) = join {
            self.builder.jump((join, &[]));
            self.builder.begin(join);
        }
        Ok(())
    }

    fn drop_at_offset(
        &mut self, base: Ssa, call: BoxDropCall, unwind: Option<Block>,
    ) -> Result<(), StageBError> using alloc: Alloc<'_> {
        let data = self.add_offset(base, call.offset);
        let reference = self.builder.reference(RefKind::Func, call.target.reference);
        self.call_args.clear();
        self.call_args.push(data);
        if call.target.tracks_caller {
            let location = self.caller_location_argument()?;
            self.call_args.push(location);
        }
        self.call_target(Target::Direct(reference), call.target.conv, unwind);
        Ok(())
    }

    fn drop_one(
        &mut self, place: PlaceId, context: Option<Local>, unwind: Option<Block>,
    ) -> Result<(), StageBError> using alloc: Alloc<'_> {
        let ty = self.place(place)?.ty;
        if context.is_none() && self.cx.needs_drop(ty, self.tys) == NeedsDrop::No {
            return Ok(());
        }
        let context_ty = context.map(|local| self.local_ty(local)).transpose()?;
        let target = self.cx.drop_target(ty, context_ty, self.tys)?;
        let reference = self.builder.reference(RefKind::Func, target.reference);
        self.call_args.clear();
        self.call_params.clear();
        if let Some(context) = context {
            let context = self.root(context)?;
            let abi = CallAbi::rust(target.conv);
            for place in [place, context] {
                let ty = self.place(place)?.ty;
                let pass = self.cx.call_pass(ty, self.tys, abi)?;
                if pass != CallPass::Ignore {
                    let value = self.read(place)?;
                    let words = self.read_passed(value, pass)?;
                    self.call_args.extend_from_iter(words.into_iter().filter(|&value| value != ZST));
                    self.call_params.extend_from_iter(pass.registers(false).into_iter().filter(|param| !param.ty.is_none()));
                }
            }
        } else {
            let PlaceAddress { data, metadata } = self.place_address(place)?;
            for value in [Some(data), metadata].into_iter().flatten() {
                self.call_args.push(value);
                self.call_params.push(Param::of(self.builder.ty(value)));
            }
        }
        if target.tracks_caller {
            let location = self.caller_location_argument()?;
            self.call_args.push(location);
            self.call_params.push(Param::of(Ty::PTR));
        }
        let sig = self.builder.sig(target.conv, Variadic::No, self.call_params.as_slice(), &[]);
        self.call_with_sig(Target::Direct(reference), sig, unwind);
        Ok(())
    }

    fn drop_steps(
        &mut self, plan: DropPlan<'_>, range: Range, context: Option<Local>, unwind: DropUnwind,
        active: &mut [bool],
    ) -> Result<(), StageBError> using alloc: Alloc<'_> {
        let steps = plan.steps.get(range.range()).ok_or_else(|| self.unsupported("drop step range"))?;
        self.drop_chain(steps, unwind, |this, step, handler| {
            this.drop_step(step, plan, context, handler, active)
        })
    }

    fn drop_chain<T: Copy>(
        &mut self, steps: &[T], unwind: DropUnwind,
        mut emit: impl FnMut(&mut Self, T, DropUnwind) -> Result<(), StageBError>,
    ) -> Result<(), StageBError> using alloc: Alloc<'_> {
        // A panic after one of several field drops must still drop the
        // remaining fields. Shared suffixes keep each field's cleanup code
        // present once regardless of how many preceding drops can panic.
        if steps.len() < 2 || !unwind.clean_remaining {
            for &step in steps {
                emit(self, step, unwind)?;
            }
            return Ok(());
        }
        let mut suffix = scratch(Vec::try_with_capacity(steps.len() - 1)
            .map_err(StageBError::allocation(self.statement, "drop suffix allocation"))?, alloc);
        for _ in 1..steps.len() {
            suffix.push((
                self.builder.create_block(BlockKind::Cleanup),
                self.builder.create_block(BlockKind::Normal),
            ));
        }
        for (i, &step) in steps.iter().enumerate() {
            let handler = suffix.get(i).map_or(unwind, |&(landing, body)| DropUnwind {
                landing: Some(landing), forward: DropForward::Local(body), clean_remaining: true,
            });
            emit(self, step, handler)?;
        }
        let continue_ = self.builder.create_block(BlockKind::Normal);
        self.builder.jump((continue_, &[]));
        let double_panic = DropUnwind {
            landing: self.unwind_block(Unwind::Terminate)?,
            forward: DropForward::Resume,
            clean_remaining: false,
        };
        for (i, (&(landing, body), &step)) in suffix.iter().zip(steps.iter().skip(1)).enumerate() {
            self.builder.begin(landing);
            let raised = self.builder.param(Ty::PTR);
            self.builder.jump((body, &[raised]));
            self.builder.begin(body);
            let raised = self.builder.param(Ty::PTR);
            emit(self, step, double_panic)?;
            if let Some(&(_, next)) = suffix.get(i + 1) {
                self.builder.jump((next, &[raised]));
            } else {
                match unwind.forward {
                    DropForward::Local(next) => self.builder.jump((next, &[raised])),
                    DropForward::Air(target) => {
                        let slot = self.exception.ok_or_else(|| self.unsupported("partial drop unwind storage"))?;
                        let addr = self.builder.slot_addr(slot);
                        self.store_mem(raised, addr, 0);
                        self.builder.jump((self.block(target)?.body, &[]));
                    }
                    DropForward::Resume => self.builder.resume(raised),
                }
            }
        }
        self.builder.begin(continue_);
        Ok(())
    }

    fn resume_exception(&mut self) -> Result<(), StageBError> {
        let slot = self.exception.ok_or_else(|| self.unsupported("resume without a landing"))?;
        let addr = self.builder.slot_addr(slot);
        let exception = self.load_mem(Ty::PTR, addr, 0);
        self.builder.resume(exception);
        Ok(())
    }

    fn drop_place(
        &mut self, place: PlaceId, context: Option<Local>,
        next: AirBlock, unwind: Unwind, liveness: BlockLiveness<'_>,
    ) -> Result<(), StageBError> using alloc: Alloc<'_> {
        let ty = self.place(place)?.ty;
        if context.is_none() && self.cx.needs_drop(ty, self.tys) == NeedsDrop::No {
            self.set_drop_flags(place, false)?;
            return self.jump(next, liveness);
        }
        let handler = DropUnwind {
            landing: self.unwind_block(unwind)?,
            forward: match unwind {
                Unwind::Cleanup(target) => DropForward::Air(target),
                Unwind::Continue | Unwind::Unreachable | Unwind::Terminate => DropForward::Resume,
            },
            clean_remaining: !matches!(unwind, Unwind::Unreachable | Unwind::Terminate),
        };
        match self.cx.drop_state(self.statement)? {
            DropState::Uninit => {
                self.set_drop_flags(place, false)?;
                return self.jump(next, liveness);
            }
            state @ (DropState::Init | DropState::Maybe) => {
                let field = DropField { place, flagged: state == DropState::Maybe };
                let plan = DropPlan { root: Range::EMPTY, steps: &[], variants: &[] };
                self.drop_step(DropStep::Field(field), plan, context, handler, &mut [])?;
            }
            DropState::Partial(plan) => {
                let root = plan.root;
                let steps = scratch(Vec::from_slice(plan.steps), alloc);
                let variants = scratch(Vec::from_slice(plan.variants), alloc);
                let mut active = scratch(Vec::from_elem(false, variants.len()), alloc);
                let plan = DropPlan { root, steps: &steps, variants: &variants };
                self.drop_steps(plan, root, context, handler, active.as_mut_slice())?;
            }
        }
        self.jump(next, liveness)
    }

    fn caller_location_argument(&mut self) -> Result<Ssa, StageBError> {
        match self.caller_location {
            Some(location) => Ok(location),
            None => self.cx.caller_location_at(&mut self.builder, self.statement),
        }
    }

    fn assertion(
        &mut self, cond: Operand, expected: bool, args: Range, next: AirBlock, unwind: Unwind,
        liveness: BlockLiveness<'_>,
    ) -> Result<(), StageBError> using alloc: Alloc<'_> {
        let condition = self.operand(cond)?;
        let next_body = self.block(next)?.body;
        let fail = self.builder.create_block(BlockKind::Cold);
        self.edge_args.clear();
        self.append_edge_args(next, liveness)?;
        self.end_stmt_temps();
        let passed = (next_body, self.edge_args.as_slice());
        let failed: To<'_> = (fail, &[]);
        let (yes, no) = if expected { (passed, failed) } else { (failed, passed) };
        self.builder.br(Flags::NONE, condition, yes, no);
        self.builder.begin(fail);
        let msg_operands = self.operand_range(args)?;
        self.call_args.clear();
        for &operand in msg_operands {
            let value = self.operand(operand)?;
            if value != ZST { self.call_args.push(value); }
        }
        let target = self.cx.assert_target(self.statement)?;
        if target.tracks_caller {
            let location = self.caller_location_argument()?;
            self.call_args.push(location);
        }
        let reference = self.builder.reference(RefKind::Func, target.reference);
        let unwind = self.unwind_block(unwind)?;
        self.call_target(Target::Direct(reference), target.conv, unwind);
        self.end_stmt_temps();
        self.builder.unreachable();
        Ok(())
    }

    fn asm_register_type(&mut self, ty: AirTy) -> Result<Ty, StageBError> {
        match self.local_layout(ty)?.ty {
            Some(Ty::NONE) => Err(self.unsupported("zero-sized inline assembly register value")),
            Some(ty) => Ok(ty),
            None => self.cx.asm_vector_type(ty),
        }
    }

    fn inline_asm(
        &mut self, asm: u32, arch: AsmArch, operands: Range, outputs: Range,
        next: Option<AirBlock>, unwind: Unwind, liveness: BlockLiveness<'_>,
    ) -> Result<(), StageBError> using alloc: Alloc<'_> {
        let arguments = self.operand_range(operands)?;
        self.call_args.clear();
        for &arg in arguments {
            let ty = self.asm_register_type(self.operand_ty(arg)?)?;
            let value = self.operand(arg)?;
            let value = if ty.is_vector() {
                self.load_mem(ty, value, 0)
            } else { value };
            self.call_args.push(value);
        }
        let destinations = self.view.asm_outputs.get(outputs.range())
            .ok_or_else(|| self.unsupported("assembly output range"))?;
        self.asm_outputs.clear();
        for &dest in destinations {
            let output = dest.map(|place| {
                self.asm_register_type(self.place(place)?.ty)
            }).transpose()?;
            self.asm_outputs.push(output);
        }
        let result = self.cx.inline_asm(&mut self.builder, StageBAsm {
            tables: self.view.lir,
            descriptor: asm,
            arch,
            inputs: self.call_args.as_slice(),
            outputs: self.asm_outputs.as_slice(),
            statement: self.statement,
            has_next: next.is_some(),
            unwind,
        })?;
        if let Some(next) = next {
            for (index, &dest) in destinations.iter().enumerate() {
                let ty = *self.asm_outputs.get(index).ok_or_else(|| self.unsupported("assembly output index"))?;
                if let Some((dest, ty)) = dest.zip(ty) {
                    let value = if destinations.len() == 1 { result }
                        else {
                            let index = u32::try_from(index).map_err(|_| self.unsupported("assembly output count"))?;
                            self.builder.project(result, index)
                        };
                    if ty.is_vector() {
                        let address = self.address(dest)?;
                        self.store_mem(value, address, 0);
                    } else {
                        self.write(dest, value)?;
                    }
                    self.set_drop_flags(dest, true)?;
                }
            }
            self.jump(next, liveness)?;
        } else {
            self.end_stmt_temps();
            self.builder.unreachable();
        }
        Ok(())
    }

    fn restore_drop_flags(&mut self) -> Result<(), StageBError> {
        for (index, &(slot, _)) in self.drop_slots.iter().enumerate() {
            let value = *self.saved_flags.get(index).ok_or(StageBError::CoroutineLayout)?;
            self.store_drop_flag_value(slot, value);
        }
        Ok(())
    }

    fn emit_statement(
        &mut self, stmt: StmtKind, returns: &[Param], return_pass: CallPass, liveness: BlockLiveness<'_>,
    ) -> Result<(), StageBError> using alloc: Alloc<'_> {
        match stmt {
            StmtKind::Assign { dest, value } => {
                self.assign(dest, value)?;
                self.set_drop_flags(dest, true)?;
                self.end_stmt_temps();
            }
            StmtKind::BorrowPlace { dest, place, .. } => {
                let addr = self.reference_value(place)?;
                self.write(dest, addr)?;
                self.set_drop_flags(dest, true)?;
                self.end_stmt_temps();
            }
            StmtKind::LoadPlace { dest, place } | StmtKind::MovePlace { dest, place } => {
                let value = self.read(place)?;
                if matches!(stmt, StmtKind::MovePlace { .. }) {
                    self.set_drop_flags(place, false)?;
                }
                self.write(dest, value)?;
                self.set_drop_flags(dest, true)?;
                self.end_stmt_temps();
            }
            StmtKind::StorePlace { place, value } => {
                let value = self.operand(value)?;
                self.write(place, value)?;
                self.set_drop_flags(place, true)?;
                self.end_stmt_temps();
            }
            StmtKind::StorageLive(local) => {
                if !self.drop_slots.is_empty() {
                    self.set_drop_flags(self.root(local)?, false)?;
                }
                if let Some(slot) = self.locals.get(local.index()).ok_or_else(|| self.unsupported("storage local"))?.slot {
                    self.builder.slot_live(slot);
                }
            }
            StmtKind::StorageDead(local) => {
                if !self.drop_slots.is_empty() {
                    self.set_drop_flags(self.root(local)?, false)?;
                }
                if let Some(slot) = self.locals.get(local.index()).ok_or_else(|| self.unsupported("storage local"))?.slot {
                    self.builder.slot_dead(slot);
                }
            }
            StmtKind::DropPlace { place, next, unwind } => {
                self.drop_place(place, None, next, unwind, liveness)?;
            }
            StmtKind::DropWith { place, ctx, next, unwind, .. } => {
                self.drop_place(place, Some(ctx), next, unwind, liveness)?;
            }
            StmtKind::CallPoly { callee, witness_args, using_args, args, dest, next, unwind } => {
                self.call_poly(callee, witness_args, using_args, args, dest, next, unwind, None, liveness)?;
            }
            StmtKind::TailCall { callee, args } => {
                if self.plan.is_some() {
                    return Err(StageBError::CoroutineLayout);
                }
                self.call_poly(
                    callee, Range::EMPTY, Range::EMPTY, args, None, None, Unwind::Continue, Some(return_pass), liveness,
                )?;
            }
            StmtKind::Intrinsic { callee, args, dest, next, .. } => {
                self.intrinsic(callee, Range::EMPTY, Range::EMPTY, args, dest, next, liveness)?;
            }
            StmtKind::MakeClosure { dest, callee, captures, .. } => {
                self.make_closure(dest, callee, captures)?;
                self.set_drop_flags(dest, true)?;
                self.end_stmt_temps();
            }
            StmtKind::InlineAsm { asm, arch, operands, outputs, next, unwind } => {
                self.inline_asm(asm, arch, operands, outputs, next, unwind, liveness)?;
            }
            StmtKind::SetDiscriminant { place, variant } => self.set_tag(place, variant)?,
            StmtKind::Goto(target) => self.jump(target, liveness)?,
            StmtKind::SwitchInt { on, cases, otherwise } => {
                let on = self.operand(on)?;
                let otherwise_body = self.block(otherwise)?.body;
                let cases_slice = self.view.cases.get(cases.range())
                    .ok_or_else(|| self.unsupported("switch case range"))?;
                self.edge_args.clear();
                self.case_ranges.clear();
                self.case_ranges.try_reserve(cases_slice.len())
                    .map_err(StageBError::allocation(self.statement, "switch case range allocation"))?;
                self.append_edge_args(otherwise, liveness)?;
                let default_end = self.edge_args.len();
                for case in cases_slice {
                    let body = self.block(case.target)?.body;
                    let start = self.edge_args.len();
                    self.append_edge_args(case.target, liveness)?;
                    self.case_ranges.push((case.value, body, start..self.edge_args.len()));
                }
                self.end_stmt_temps();
                // To borrows the completed pool only for this switch. Keep the
                // common case inline, without retaining references across clears.
                let pool = self.edge_args.as_slice();
                let mut inline: [(u128, To<'_>); 8] = [(0, (otherwise_body, &[])); 8];
                let mut large: LinearGuard<Vec<(u128, To<'_>)>, _> = scratch(Vec::new(), alloc);
                let choices: &[(u128, To<'_>)] = if let Some(slots) = inline.get_mut(..cases_slice.len()) {
                    for (slot, (value, body, range)) in slots.iter_mut().zip(self.case_ranges.iter()) {
                        let args = pool.get(range.clone()).ok_or_else(|| self.unsupported("switch edge range"))?;
                        *slot = (*value, (*body, args));
                    }
                    slots
                } else {
                    large.try_reserve(cases_slice.len())
                        .map_err(StageBError::allocation(self.statement, "switch target allocation"))?;
                    for (value, body, range) in self.case_ranges.iter() {
                        let args = pool.get(range.clone()).ok_or_else(|| self.unsupported("switch edge range"))?;
                        large.push((*value, (*body, args)));
                    }
                    large.as_slice()
                };
                let default = pool.get(..default_end).ok_or_else(|| self.unsupported("switch default range"))?;
                self.builder.switch(on, (otherwise_body, default), choices);
            }
            StmtKind::Return => {
                if self.plan.map_or(false, |plan| plan.do_machine.is_some()) {
                    let ret = self.root(Local(0))?;
                    let value = self.read(ret)?;
                    self.write_machine_out(value, self.place(ret)?.ty)?;
                    let status = self.builder.iconst(Ty::I64, DO_STATUS_DONE);
                    let point = self.builder.iconst(Ty::I64, 0);
                    self.end_stmt_temps();
                    self.builder.ret(&[status, point]);
                } else if return_pass == CallPass::Ignore {
                    self.end_stmt_temps();
                    self.builder.ret(&[]);
                } else {
                    let ret_local = self.return_local
                        .ok_or_else(|| self.unsupported("missing return local"))?;
                    let place = self.root(ret_local)?;
                    let result = self.read(place)?;
                    if return_pass.indirect() {
                        let address = self.return_address.ok_or_else(|| self.unsupported("missing result pointer"))?;
                        let size = self.local_layout(self.place(place)?.ty)?.size;
                        self.copy_aggregate(address, result, size);
                        self.end_stmt_temps();
                        self.builder.ret(&[]);
                    } else {
                        let values = self.read_passed(result, return_pass)?;
                        self.end_stmt_temps();
                        let values = values.get(..returns.len()).ok_or_else(|| self.unsupported("return register count"))?;
                        self.builder.ret(values);
                    }
                }
            }
            StmtKind::Assert { cond, expected, msg, next, unwind, .. } => {
                self.assertion(cond, expected, msg, next, unwind, liveness)?;
            }
            StmtKind::RefineCheck { cond, next, unwind } => {
                self.assertion(cond, true, Range { start: 0, end: 0 }, next, unwind, liveness)?;
            }
            StmtKind::Assume(operand) => {
                let value = self.operand(operand)?;
                self.builder.assume(value);
                self.end_stmt_temps();
            }
            StmtKind::Suspend { kind, resume, drop, .. } => {
                let plan = self.plan.ok_or(StageBError::CoroutineLayout)?;
                let point = self.stats.suspends;
                self.stats.suspends = point.checked_add(1).ok_or(StageBError::CoroutineLayout)?;
                let mut pending = [ZST; 2];
                match kind {
                    SuspendKind::Await if plan.do_machine.is_none() => {
                        if let Some(param) = returns.first() {
                            pending = [self.tag_bits(param.ty, plan.pending_bits)?, ZST];
                        }
                    }
                    SuspendKind::Do { operand, dest } if plan.do_machine.is_some() => {
                        let value = self.operand(operand)?;
                        self.write_machine_out(value, self.operand_ty(operand)?)?;
                        pending = [
                            self.builder.iconst(Ty::I64, DO_STATUS_ASK),
                            self.builder.iconst(Ty::I64, u128::from(point)),
                        ];
                        // LIR suspend edges are parameterless. Their single
                        // predecessor still supplies every live SSA definition.
                        // A normal jump from each bridge supplies the AIR
                        // target's block parameters after reading the answer.
                        let resume_bridge = self.builder.create_block(BlockKind::Normal);
                        let drop_bridge = self.builder.create_block(BlockKind::Normal);
                        // The machine state can carry the flag bytes as SSA values.
                        // End their stack slots before suspension to keep the state relocatable.
                        self.saved_flags.clear();
                        self.saved_flags.reserve(self.drop_slots.len());
                        for &(slot, _) in self.drop_slots {
                            let value = self.load_drop_flag(slot);
                            self.saved_flags.push(value);
                            self.builder.slot_dead(slot);
                        }
                        self.end_stmt_temps();
                        self.builder.suspend(point, resume_bridge, drop_bridge, &pending);
                        self.builder.begin(drop_bridge);
                        self.restore_drop_flags()?;
                        self.jump(drop, liveness)?;
                        self.builder.begin(resume_bridge);
                        self.restore_drop_flags()?;
                        let address = self.machine_pointer(1)?;
                        let ty = self.place(dest)?.ty;
                        let answer = match self.local_layout(ty)?.ty {
                            Some(Ty::NONE) => ZST,
                            Some(ty) => self.load_mem(ty, address, 0),
                            None => address,
                        };
                        self.write(dest, answer)?;
                        self.set_drop_flags(dest, true)?;
                        return self.jump(resume, liveness);
                    }
                    SuspendKind::Await | SuspendKind::Do { .. } => return Err(StageBError::CoroutineLayout),
                }
                self.end_stmt_temps();
                let pending = pending.get(..returns.len()).ok_or(StageBError::CoroutineLayout)?;
                self.builder.suspend(point, self.block(resume)?.body, self.block(drop)?.body, pending);
            }
            StmtKind::Cancelled => {
                if self.plan.is_none() { return Err(StageBError::CoroutineLayout); }
                self.end_stmt_temps();
                self.builder.cancelled();
            }
            StmtKind::Resume => {
                self.end_stmt_temps();
                self.resume_exception()?;
            }
            StmtKind::Unreachable => {
                self.end_stmt_temps();
                self.builder.unreachable();
            }
            StmtKind::Terminate => {
                self.end_stmt_temps();
                self.builder.trap(0xfe12);
            }
            StmtKind::Deinit(place) => self.set_drop_flags(place, false)?,
            StmtKind::TwoPhaseActivate(_) | StmtKind::FakeRead(_) | StmtKind::Nop => {}
            StmtKind::Defer(_) => return Err(self.unsupported("defer must be expanded before stage B")),
        }
        Ok(())
    }
}

enum Target {
    Direct(RefId),
    Indirect(Ssa),
}

#[cfg(test)]
mod tests {
    use super::*;
    use blaze_typeck::typed_body::{AirBodyBuilder, BlockDecl, ClosureKind, ConstDecl, ConstId, ItemId, LocalDecl, Place, RefEntry, Statement};
    use blaze_lir::body::{Bodies, BodyId, Datum, DatumId, DatumReloc, Target as BodyTarget};
    use blaze_lir::eval::{Outcome, Val, run_calls_in, run_in};
    use blaze_sim::{Broken, Config, Planted, Tape, controls, plants};

    fn fixture_index(index: usize) -> u32 {
        match u32::try_from(index) {
            Ok(value) => value,
            Err(err) => panic!("fixture index fits in u32: {err:?}"),
        }
    }

    #[derive(Debug)]
    enum DropOracle {
        Order,
        Partial,
        Context,
        Bump,
        Exit,
    }

    impl core::fmt::Display for DropOracle {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            write!(f, "{self:?}")
        }
    }

    plants! {
        enum DropPlant breaks DropOracle {
            None,
            Reverse => DropOracle::Order,
            SkipField => DropOracle::Partial,
            SkipContext => DropOracle::Context,
            ElideDroppable => DropOracle::Bump,
        }
    }

    struct DropFacts {
        flags: DropFlags<'static>,
        fields: [FieldLayout; 4],
        live: [DropStep; 4],
        live_len: usize,
        drop_row: u32,
        heap_row: u32,
        skip_context: bool,
        layout_override: Option<(AirTy, NeedsDrop)>,
    }

    impl StageBLowerCx for DropFacts {
        fn drop_flags(&self) -> DropFlags<'_> {
            self.flags
        }

        fn layout_of(&mut self, ty: AirTy, _: &PortableTys) -> Result<TypeLayout<'_>, StageBError> {
            let (size, align, kind, fields) = match ty.0 {
                0 => (0, 1, LayoutKind::Scalar(Ty::NONE), &[][..]),
                1 | 6 => (1, 1, LayoutKind::Scalar(Ty::I8), &[][..]),
                2 | 7 => (2, 2, LayoutKind::Scalar(Ty::I16), &[][..]),
                3 => (4, 4, LayoutKind::Scalar(Ty::I32), &[][..]),
                4 => (8, 8, LayoutKind::Scalar(Ty::I64), &[][..]),
                5 => (16, 8, LayoutKind::Aggregate, &self.fields[..]),
                8.. => return Err(StageBError::Layout { ty }),
            };
            Ok(TypeLayout { size, align, stride: size, kind, fields })
        }

        fn needs_drop(&mut self, ty: AirTy, _: &PortableTys) -> NeedsDrop {
            if let Some((owner, layout)) = self.layout_override {
                if ty == owner {
                    return layout;
                }
            }
            if matches!(ty.0, 0 | 6) { NeedsDrop::No }
            else { NeedsDrop::Yes }
        }

        fn witness_for(&mut self, _: CalleeId, _: &PortableTys) -> WitnessPlan {
            WitnessPlan::Unavailable
        }

        fn coroutine_layout(&mut self, _: AirTy, _: &PortableTys) -> Result<CoroutinePlan, StageBError> {
            Err(StageBError::CoroutineLayout)
        }

        fn drop_target(&mut self, ty: AirTy, context: Option<AirTy>, _: &PortableTys)
            -> Result<DropTarget, StageBError> {
            Ok(DropTarget { reference: ty.0 + if context.is_some() { 100 } else { 0 }, conv: Conv::C, tracks_caller: false })
        }

        fn drop_state(&mut self, statement: u32) -> Result<DropState<'_>, StageBError> {
            Ok(if statement == self.drop_row {
                DropState::Partial(DropPlan {
                    root: Range { start: 0, end: fixture_index(self.live_len) },
                    steps: &self.live[..self.live_len],
                    variants: &[],
                })
            } else if !self.flags.places.is_empty() {
                DropState::Maybe
            } else if statement == self.heap_row && self.skip_context {
                DropState::Uninit
            } else {
                DropState::Init
            })
        }
    }

    fn add_local(builder: &mut AirBodyBuilder, ty: AirTy, kind: LocalKind) -> PlaceId
    using alloc: Alloc<'_> {
        let local = Local(fixture_index(builder.locals.len()));
        builder.locals.push(LocalDecl {
            ty, kind, mutable: true, drop_context: None, region_alloc: false,
        });
        let place = PlaceId(fixture_index(builder.places.len()));
        builder.places.push(Place { local, parent: None, projection: None, ty });
        place
    }

    fn add_statement(builder: &mut AirBodyBuilder, kind: StmtKind) using alloc: Alloc<'_> {
        builder.statements.push(Statement { kind, span: Span::default() });
    }

    fn end_block(builder: &mut AirBodyBuilder, start: u32) using alloc: Alloc<'_> {
        builder.blocks.push(BlockDecl {
            stmts: Range { start, end: fixture_index(builder.statements.len()) },
            kind: AirBlockKind::Normal,
        });
    }

    fn trace_drops(
        view: View<'_>, raise: Option<u32>, events: &mut [u32; 8],
    ) -> Result<(usize, bool), Broken<DropOracle>> {
        let mut block = Block(0);
        let mut len = 0;
        // Walk normal and exceptional successors in the actual sealed LIR.
        for _ in 0..64 {
            for inst in view.block(block) {
                let mut operands = view.operands(inst);
                let op = view.op(inst);
                if matches!(op, Op::Call | Op::Invoke) {
                    let reference = view.refs[idx(operands.reference().0)].place;
                    if len == events.len() {
                        return Err(Broken::Oracle(DropOracle::Exit));
                    }
                    events[len] = reference;
                    len += 1;
                    if op == Op::Invoke {
                        operands.sig();
                        let normal = operands.block();
                        let unwind = operands.block();
                        block = if raise == Some(reference) { unwind } else { normal };
                    }
                } else if op == Op::Jump {
                    block = operands.target().block;
                } else if matches!(op, Op::Return | Op::Resume) {
                    return Ok((len, op == Op::Resume));
                }
            }
        }
        Err(Broken::Oracle(DropOracle::Exit))
    }

    fn drop_case(tape: &Tape, plant: impl Planted<DropPlant>) -> Result<(), Broken<DropOracle>> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut tys = PortableTys::new();
            let unit = tys.push(PortableTy::Unit);
            let field_tys = [
                tys.push(PortableTy::I8),
                tys.push(PortableTy::I16),
                tys.push(PortableTy::I32),
                tys.push(PortableTy::I64),
            ];
            let tuple = tys.push_list(&field_tys);
            let aggregate_ty = tys.push(PortableTy::Tuple(tuple));
            let trivial = tys.push(PortableTy::U8);
            let nontrivial = tys.push(PortableTy::U16);
            let mut body = AirBodyBuilder::new(tys);
            add_local(&mut body, unit, LocalKind::Return);
            let contextual = add_local(&mut body, trivial, LocalKind::Param(0));
            let heap = add_local(&mut body, trivial, LocalKind::Param(1));
            let bump_droppable = add_local(&mut body, nontrivial, LocalKind::Param(2));
            let context = Local(1);
            let aggregate = add_local(&mut body, aggregate_ty, LocalKind::Var(0));
            let mut live = [DropStep::Field(DropField { place: PlaceId(0), flagged: false }); 4];
            let include_third = tape.coin("third field initialized");
            let raise = if tape.coin("unwind from first drop") && !plant.has(DropPlant::SkipContext)
                && !plant.has(DropPlant::ElideDroppable)
            {
                Some(if include_third { 3 } else { 2 })
            } else {
                None
            };
            let mut live_len = 0;
            for (index, ty) in field_tys.into_iter().enumerate() {
                let place = PlaceId(fixture_index(body.places.len()));
                body.places.push(Place {
                    local: Local(4), parent: Some(aggregate), projection: Some(Proj::Field(fixture_index(index))), ty,
                });
                if index < 2 || (index == 2 && include_third) {
                    live[live_len] = DropStep::Field(DropField { place, flagged: false });
                    live_len += 1;
                    let value = ConstId(fixture_index(body.consts.len()));
                    body.consts.push(ConstDecl { ty, kind: ConstKind::Scalar { bits: Cast::<usize, u128>::widen(index) + 1 } });
                    add_statement(&mut body, StmtKind::Assign { dest: place, value: Value::Use(Operand::Const(value)) });
                }
            }
            let drop_row = fixture_index(body.statements.len());
            add_statement(&mut body, StmtKind::DropPlace {
                place: aggregate, next: AirBlock(1),
                unwind: if raise.is_some() { Unwind::Continue } else { Unwind::Unreachable },
            });
            end_block(&mut body, 0);
            for (i, (place, bump, needs_drop)) in [
                (contextual, true, false), (heap, false, false),
                (bump_droppable, true, !plant.has(DropPlant::ElideDroppable)),
            ].into_iter().enumerate() {
                let start = fixture_index(body.statements.len());
                add_statement(&mut body, StmtKind::DropWith {
                    place, ctx: context, is_bump_alloc: bump, needs_drop,
                    next: AirBlock(fixture_index(i) + 2), unwind: Unwind::Unreachable,
                });
                end_block(&mut body, start);
            }
            let start = fixture_index(body.statements.len());
            add_statement(&mut body, StmtKind::Return);
            end_block(&mut body, start);
            let body = LinearGuard::new(body.finish(), |body| body.drop_with(alloc));
            let Ok(checked) = body.verify() else { panic!("invalid fixture AIR") };
            let mut facts = DropFacts {
                flags: DropFlags::default(),
                fields: core::array::from_fn(|i| FieldLayout::byte(Some(field_tys[i]), [0, 2, 4, 8][i])),
                live, live_len, drop_row, heap_row: drop_row + 2,
                skip_context: plant.has(DropPlant::SkipContext),
                layout_override: plant.has(DropPlant::ElideDroppable).then_some((nontrivial, NeedsDrop::No)),
            };
            if !plant.has(DropPlant::Reverse) {
                facts.live[..live_len].reverse();
            }
            if plant.has(DropPlant::SkipField) {
                facts.live_len -= 1;
            }
            let result = match lower_stage_a_to_b(
                &checked, &mut facts, StageBOpts { ptr_bits: 64, conv: Conv::C, coroutine_ty: None },
            ) {
                Ok(result) => result,
                Err(err) => panic!("Stage B lowering failed: {err:?}"),
            };
            let mut events = [0; 8];
            let (count, unwound) = trace_drops(result.view(), raise, &mut events)?;
            let n = events[..count].iter().take_while(|&&ref_id| ref_id < 100).count();
            let fail = |violation| Err(Broken::Oracle(violation));
            if n != live_len { return fail(DropOracle::Partial); }
            let expected = if include_third { & [3, 2, 1][..] } else { & [2, 1][..] };
            if &events[..n] != expected { return fail(DropOracle::Order); }
            if unwound != raise.is_some() { return fail(DropOracle::Exit); }
            if result.stats().elided_bump_drops != 1 { return fail(DropOracle::Bump); }
            if !unwound {
                if events.get(n) != Some(&106) { return fail(DropOracle::Context); }
                if &events[n + 1..count] != [107] { return fail(DropOracle::Bump); }
            }
            Ok(())
        }
    }

    #[test]
    fn partial_drop_order_and_contextual_elision_dst() {
        controls(Config::cases(64), |tape, plant: DropPlant| drop_case(tape, plant));
    }

    #[test]
    fn only_proven_or_consumed_drops_emit_no_instructions_even_with_cleanup() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            for (bump, layout, consumed, elided, shared) in [
                (true, NeedsDrop::No, false, true, false),
                (true, NeedsDrop::No, false, true, true),
                (true, NeedsDrop::DropWithBumpElidable, false, true, false),
                (true, NeedsDrop::Yes, false, false, false),
                (true, NeedsDrop::MaybePoly, false, false, false),
                (false, NeedsDrop::No, false, false, false),
                (false, NeedsDrop::Yes, true, false, false),
            ] {
                let mut tys = PortableTys::new();
                let unit = tys.push(PortableTy::Unit);
                let scalar = tys.push(PortableTy::I8);
                let mut body = AirBodyBuilder::new(tys);
                add_local(&mut body, unit, LocalKind::Return);
                let value = add_local(&mut body, scalar, LocalKind::Param(0));
                add_local(&mut body, scalar, LocalKind::Param(1));
                let start = u32::from(shared);
                if shared {
                    body.cases.push(blaze_typeck::typed_body::SwitchCase { value: 1, target: AirBlock(1) });
                    add_statement(&mut body, StmtKind::SwitchInt {
                        on: Operand::Copy(value), cases: Range { start: 0, end: 1 }, otherwise: AirBlock(2),
                    });
                    end_block(&mut body, 0);
                }
                add_statement(&mut body, StmtKind::DropWith {
                    place: value, ctx: Local(2), is_bump_alloc: bump, needs_drop: false,
                    next: AirBlock(start + 1), unwind: Unwind::Cleanup(AirBlock(start + 2)),
                });
                end_block(&mut body, start);
                add_statement(&mut body, StmtKind::Return);
                end_block(&mut body, start + 1);
                add_statement(&mut body, StmtKind::Resume);
                body.blocks.push(BlockDecl {
                    stmts: Range { start: start + 2, end: start + 3 }, kind: AirBlockKind::Cleanup,
                });
                let body = LinearGuard::new(body.finish(), |body| body.drop_with(alloc));
                let Ok(checked) = body.verify() else { panic!("invalid contextual drop fixture") };
                let mut facts = DropFacts {
                    flags: DropFlags::default(),
                    fields: [FieldLayout::byte(Some(scalar), 0); 4],
                    live: [DropStep::Field(DropField { place: value, flagged: false }); 4],
                    live_len: 0, drop_row: u32::MAX, heap_row: start,
                    skip_context: consumed, layout_override: Some((scalar, layout)),
                };
                let lowered = match lower_stage_a_to_b(
                    &checked, &mut facts, StageBOpts { ptr_bits: 64, conv: Conv::C, coroutine_ty: None },
                ) {
                    Ok(lir) => lir,
                    Err(error) => panic!("contextual drop lowering failed: {error:?}"),
                };
                assert_eq!(lowered.stats().elided_bump_drops, u32::from(elided));
                let view = lowered.view();
                if elided || consumed {
                    assert!(view.slots.is_empty());
                    assert!(view.refs.is_empty());
                    assert_eq!(view.blocks(), 1 + usize::from(shared));
                    assert_eq!(view.block(Block(0)).len(), view.params(Block(0)).len() + 1);
                    assert_eq!(view.op(view.terminator(Block(start))), Op::Return);
                    if shared {
                        assert_eq!(view.op(view.terminator(Block(0))), Op::Switch);
                    }
                } else {
                    assert_eq!(view.refs.len(), 1);
                    assert_eq!(view.op(view.terminator(Block(0))), Op::Invoke);
                }
                if elided {
                    // A shared join also has a path that must retain its initialized flag.
                    assert_eq!(value, PlaceId(1));
                    facts.flags = DropFlags {
                        places: &[PlaceId(1)],
                        affected: &[Range { start: 0, end: 0 }, Range { start: 0, end: 1 }],
                    };
                    let Ok(flagged) = lower_stage_a_to_b(
                        &checked, &mut facts, StageBOpts { ptr_bits: 64, conv: Conv::C, coroutine_ty: None },
                    ) else { panic!("flagged contextual drop lowering failed") };
                    let view = flagged.view();
                    assert!(view.refs.is_empty());
                    assert_eq!(view.blocks(), if shared { 3 } else { 1 });
                    let mut stores = view.block(Block(start)).filter(|&i| view.op(i) == Op::Store);
                    if !shared {
                        assert!(stores.next().is_some()); // Parameter initialization.
                    }
                    let Some(clear) = stores.next() else { panic!("missing drop flag clear") };
                    let zero = view.operands(clear).value().index();
                    assert_eq!(view.op(zero), Op::Iconst);
                    assert_eq!(view.operands(zero).imm(), 0);
                    assert_eq!(stores.next(), None);
                }
            }
        }
    }

    #[derive(Debug)]
    enum DispatchOracle {
        Niche,
        Witness,
        Closure,
        Coroutine,
    }

    impl core::fmt::Display for DispatchOracle {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            write!(f, "{self:?}")
        }
    }

    plants! {
        enum DispatchPlant breaks DispatchOracle {
            None,
            BadDiscriminant => DispatchOracle::Niche,
            WrongVwtOffset => DispatchOracle::Witness,
            SwappedCaptures => DispatchOracle::Closure,
            MissingSuspend => DispatchOracle::Coroutine,
        }
    }

    struct DispatchFacts<'a> {
        enum_: Option<EnumLayout<'a>>,
        niche: bool,
        witness: WitnessPlan,
        captures: &'a [FieldLayout],
        coroutine: Option<CoroutinePlan>,
    }

    impl StageBLowerCx for DispatchFacts<'_> {
        fn layout_of(&mut self, ty: AirTy, tys: &PortableTys) -> Result<TypeLayout<'_>, StageBError> {
            let kind = tys.get(ty).ok_or(StageBError::Layout { ty })?;
            if matches!(kind, PortableTy::Slice(_)) {
                return Ok(TypeLayout { size: 0, align: 1, stride: 1, kind: LayoutKind::Unsized { metadata: Ty::I64 }, fields: &[] });
            }
            let (size, align, kind, fields) = if kind == PortableTy::Bool {
                (1, 1, LayoutKind::Scalar(Ty::I1), &[][..])
            } else if kind == PortableTy::U8 {
                (1, 1, LayoutKind::Scalar(Ty::I8), &[][..])
            } else if kind == PortableTy::I32 {
                (4, 4, LayoutKind::Scalar(Ty::I32), &[][..])
            } else if kind == PortableTy::Usize {
                (8, 8, LayoutKind::Scalar(Ty::I64), &[][..])
            } else if let PortableTy::SharedRef(pointee) = kind {
                match tys.get(pointee) {
                    Some(PortableTy::Slice(_)) => (16, 8, LayoutKind::WidePointer(Ty::I64), &[][..]),
                    Some(_) => (8, 8, LayoutKind::Scalar(Ty::PTR), &[][..]),
                    None => return Err(StageBError::Layout { ty }),
                }
            } else if matches!(kind, PortableTy::RawConst(_)) {
                (8, 8, LayoutKind::Scalar(Ty::PTR), &[][..])
            } else if matches!(kind, PortableTy::Closure { .. }) {
                (16, 8, LayoutKind::Closure { entry_offset: 0 }, self.captures)
            } else if matches!(kind, PortableTy::Adt { .. }) {
                (
                    if self.niche { 1 } else { 2 }, 1,
                    LayoutKind::Enum(self.enum_.ok_or(StageBError::Layout { ty })?),
                    &[][..],
                )
            } else {
                return Err(StageBError::Layout { ty });
            };
            Ok(TypeLayout { size, align, stride: size, kind, fields })
        }

        fn needs_drop(&mut self, _: AirTy, _: &PortableTys) -> NeedsDrop {
            NeedsDrop::No
        }

        fn witness_for(&mut self, _: CalleeId, _: &PortableTys) -> WitnessPlan {
            self.witness
        }

        fn coroutine_layout(&mut self, _: AirTy, _: &PortableTys) -> Result<CoroutinePlan, StageBError> {
            self.coroutine.ok_or(StageBError::CoroutineLayout)
        }
    }

    const EMPTY: Range = Range { start: 0, end: 0 };
    const OPTS: StageBOpts = StageBOpts { ptr_bits: 64, conv: Conv::C, coroutine_ty: None };

    #[test]
    fn taking_the_address_of_an_absent_variant_field_is_unreachable() {
        check_absent_variant_address(false);
        check_absent_variant_address(true);
    }

    fn check_absent_variant_address(raw: bool) {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            // The Some(ref x) arm of Option<Never>::as_ref after only None survived.
            let mut types = PortableTys::new();
            let never = types.push(PortableTy::Never);
            let option = types.push(PortableTy::Adt { item: ItemId(0), args: EMPTY });
            let input = types.push(PortableTy::SharedRef(option));
            let output = types.push(if raw { PortableTy::RawConst(never) } else { PortableTy::SharedRef(never) });
            let mut body = AirBodyBuilder::new(types);
            body.refs.push(RefEntry {
                key: [0; 4], name_start: 0, name_end: 0, arity: 0, kind: 0, flags: 0,
            });
            let dest = add_local(&mut body, output, LocalKind::Return);
            let source = add_local(&mut body, input, LocalKind::Param(0));
            body.places.extend_from_slice(&[
                Place { local: Local(1), parent: Some(source), projection: Some(Proj::Deref), ty: option },
                Place { local: Local(1), parent: Some(PlaceId(2)), projection: Some(Proj::Downcast(1)), ty: option },
                Place { local: Local(1), parent: Some(PlaceId(3)), projection: Some(Proj::Field(0)), ty: never },
            ]);
            let place = PlaceId(4);
            if raw {
                let value = Value::RawAddress { place, mutable: false };
                add_statement(&mut body, StmtKind::Assign { dest, value });
            } else {
                let kind = blaze_typeck::typed_body::BorrowKind::Shared;
                body.origins = 1;
                body.loans.push(blaze_typeck::typed_body::LoanDecl { place, kind, origin: 0, statement: 0 });
                add_statement(&mut body, StmtKind::BorrowPlace { dest, place, kind, loan: 0 });
            }
            add_statement(&mut body, StmtKind::Return);
            end_block(&mut body, 0);
            let body = LinearGuard::new(body.finish(), |body| body.drop_with(alloc));
            let tag = EnumTag::Single { variant: 0, discriminant: 0 };
            let mut facts = DispatchFacts {
                enum_: Some(EnumLayout { tag, variants: &[&[]] }), niche: false,
                witness: WitnessPlan::Unavailable, captures: &[], coroutine: None,
            };
            let lowered = lower_stage_a_to_b(&body.verify().unwrap(), &mut facts, OPTS).unwrap();
            let view = lowered.view();
            assert!((0..view.ops.len()).any(|i| view.op(i) == Op::Unreachable));
        }
    }

    #[test]
    fn wide_pointer_comparisons_use_data_and_metadata() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            for op in [BinOp::Eq, BinOp::Ne, BinOp::Lt, BinOp::Le, BinOp::Gt, BinOp::Ge] {
                let mut types = PortableTys::new();
                let boolean = types.push(PortableTy::Bool);
                let byte = types.push(PortableTy::U8);
                let slice = types.push(PortableTy::Slice(byte));
                let wide = types.push(PortableTy::SharedRef(slice));
                let mut body = AirBodyBuilder::new(types);
                let dest = add_local(&mut body, boolean, LocalKind::Return);
                let lhs = add_local(&mut body, wide, LocalKind::Param(0));
                let rhs = add_local(&mut body, wide, LocalKind::Param(1));
                add_statement(&mut body, StmtKind::Assign {
                    dest, value: Value::Binary { op, lhs: Operand::Copy(lhs), rhs: Operand::Copy(rhs) },
                });
                add_statement(&mut body, StmtKind::Return);
                end_block(&mut body, 0);
                let body = LinearGuard::new(body.finish(), |body| body.drop_with(alloc));
                let mut facts = DispatchFacts {
                    enum_: None, niche: false, witness: WitnessPlan::Unavailable, captures: &[], coroutine: None,
                };
                let Ok(checked) = body.verify() else { panic!("invalid fixture AIR") };
                let lowered = match lower_stage_a_to_b(&checked, &mut facts, OPTS) {
                    Ok(lowered) => lowered,
                    Err(err) => panic!("Stage B lowering failed: {err:?}"),
                };
                let ptr = |data: u64| Val::Ptr { slot: Val::NO_SLOT, offset: i128::from(data) };
                for (lhs, rhs) in [
                    ((1, 3), (1, 3)),
                    ((1, 3), (1, u64::MAX)),
                    ((1, u64::MAX), (1, 3)),
                    ((1, 3), (u64::MAX, 2)),
                    ((u64::MAX, 2), (1, 3)),
                ] {
                    let expected = match op {
                        BinOp::Eq => lhs == rhs,
                        BinOp::Ne => lhs != rhs,
                        BinOp::Lt => lhs < rhs,
                        BinOp::Le => lhs <= rhs,
                        BinOp::Gt => lhs > rhs,
                        BinOp::Ge => lhs >= rhs,
                        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem
                        | BinOp::BitXor | BinOp::BitAnd | BinOp::BitOr | BinOp::Shl | BinOp::Shr
                        | BinOp::Cmp | BinOp::Offset => unreachable!(),
                    };
                    let args = [ptr(lhs.0), Val::Int(u128::from(lhs.1)), ptr(rhs.0), Val::Int(u128::from(rhs.1))];
                    let result = match run_in(lowered.view(), &args, 256, alloc) {
                        Ok(value) => value,
                        Err(err) => panic!("LIR evaluation failed: {err:?}"),
                    };
                    assert!(matches!(result, Outcome::Returned(values)
                        if values.as_slice() == [Val::Int(u128::from(expected))]));
                }
            }
        }
    }

    #[test]
    fn c_abi_counts_hidden_pointers_and_tracks_float_registers_separately() {
        use CAbiGprAction::{Direct, PadX7ThenSpill};

        let wide = CallPass::Wide(Ty::I64);
        let sret = CallPass::Memory { size: 24, align: 3 };
        for (result, action) in [(sret, Direct), (CallPass::Indirect, PadX7ThenSpill)] {
            let mut regs = CAbiRegisters::default();
            let Some(hidden) = result.result_registers().2 else { panic!("missing hidden result parameter") };
            regs.note_hidden_param(hidden);
            for _ in 0..6 {
                assert_eq!(regs.advance(CallPass::Word(8), 64), Ok(Direct));
            }
            assert_eq!(regs.advance(wide, 64), Ok(action));
            assert_eq!(regs.advance(wide, 64), Ok(Direct));
        }

        let mut regs = CAbiRegisters::default();
        let mixed = CallPass::Pair { first: Ty::F64, second: Ty::I64, second_offset: 8, last_bytes: None };
        for _ in 0..7 {
            assert_eq!(regs.advance(mixed, 64), Ok(Direct));
        }
        let hfa = CallPass::Hfa { ty: Ty::F64, count: 2, stride: 8 };
        assert!(regs.advance(hfa, 64).is_err());
        assert_eq!(regs.advance(wide, 64), Ok(PadX7ThenSpill));
        let float = CallPass::Scalar { ty: Ty::F64, ext: Ext::None, aggregate: false };
        assert_eq!(regs.advance(float, 64), Ok(Direct));
        assert_eq!(regs.advance(hfa, 64), Ok(Direct));

        // Partial second-word C aggregates (`9..=15` bytes, e.g. 3x `u32`) fit in registers
        // up through `ngrn == 6`, and refuse explicit stack spill rather than silently
        // misplacing packed trailing stack arguments on Apple ARM64.
        let partial = CallPass::Pair { first: Ty::I64, second: Ty::I64, second_offset: 8, last_bytes: Some(4) };
        let full = CallPass::Pair { first: Ty::I64, second: Ty::I64, second_offset: 8, last_bytes: Some(8) };
        let mut regs = CAbiRegisters::default();
        for _ in 0..3 {
            assert_eq!(regs.advance(partial, 64), Ok(Direct));
        }
        assert_eq!(regs.advance(CallPass::Word(8), 64), Ok(Direct));
        assert_eq!(regs.advance(partial, 64), Err("stacked C partial-word aggregate"));
        assert_eq!(regs.advance(full, 64), Ok(PadX7ThenSpill));
        assert_eq!(regs.advance(partial, 64), Err("stacked C partial-word aggregate"));
        assert_eq!(regs.advance(CallPass::Word(4), 64), Err("stacked C partial-word aggregate"));
        assert_eq!(regs.advance(full, 64), Ok(Direct));
    }

    #[test]
    fn pair_at_x7_pads_only_the_c_abi_and_keeps_both_words_on_stack() {
        struct PairFacts {
            c_abi: bool,
            fields: [FieldLayout; 2],
        }

        impl StageBLowerCx for PairFacts {
            fn entry_abi(&mut self, conv: Conv) -> Result<CallAbi, StageBError> {
                Ok(CallAbi { c_abi: self.c_abi, ..CallAbi::rust(conv) })
            }

            fn callee_abi(&mut self, _: CalleeId, conv: Conv) -> Result<CallAbi, StageBError> {
                self.entry_abi(conv)
            }

            fn layout_of(&mut self, ty: AirTy, tys: &PortableTys) -> Result<TypeLayout<'_>, StageBError> {
                if tys.get(ty) == Some(PortableTy::U64) {
                    Ok(TypeLayout { size: 8, align: 8, stride: 8, kind: LayoutKind::Scalar(Ty::I64), fields: &[] })
                } else if matches!(tys.get(ty), Some(PortableTy::Adt { .. })) {
                    // #[repr(C)] struct Pair { a: u64, b: u64 }
                    Ok(TypeLayout { size: 16, align: 8, stride: 16, kind: LayoutKind::Aggregate, fields: &self.fields })
                } else {
                    Err(StageBError::Layout { ty })
                }
            }

            fn call_pass(&mut self, ty: AirTy, tys: &PortableTys, _: CallAbi) -> Result<CallPass, StageBError> {
                if tys.get(ty) == Some(PortableTy::U64) {
                    Ok(CallPass::Scalar { ty: Ty::I64, ext: Ext::None, aggregate: false })
                } else if matches!(tys.get(ty), Some(PortableTy::Adt { .. })) {
                    Ok(CallPass::Pair { first: Ty::I64, second: Ty::I64, second_offset: 8, last_bytes: Some(8) })
                } else {
                    Err(StageBError::Layout { ty })
                }
            }

            fn needs_drop(&mut self, _: AirTy, _: &PortableTys) -> NeedsDrop {
                NeedsDrop::No
            }

            fn witness_for(&mut self, _: CalleeId, _: &PortableTys) -> WitnessPlan {
                WitnessPlan::Monomorphic { reference: 0, pass_witnesses: false, conv: Conv::C }
            }

            fn coroutine_layout(&mut self, _: AirTy, _: &PortableTys) -> Result<CoroutinePlan, StageBError> {
                Err(StageBError::CoroutineLayout)
            }
        }

        struct Probe<'a>(View<'a>);

        impl Bodies for Probe<'_> {
            fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
                (from == WRAPPER && reference.0 == 0).then_some((DISPATCH, self.0))
            }
        }

        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            // Feed nonzero values even into unused x7. Each field gets a distinct increment
            // so a reversed pair on entry and a reversed pair at the call cannot cancel out.
            let input: [Val; 12] = core::array::from_fn(|i| Val::Int(Cast::<usize, u128>::widen(i) + 1));
            let cases: [(bool, u32, u32, &[u128]); 5] = [
                (true, 7, 1, &[1, 2, 3, 4, 5, 6, 7, 0, 109, 210, 11]),
                (true, 6, 1, &[1, 2, 3, 4, 5, 6, 107, 208, 9]),
                (true, 8, 1, &[1, 2, 3, 4, 5, 6, 7, 8, 109, 210, 11]),
                (true, 7, 2, &[1, 2, 3, 4, 5, 6, 7, 0, 109, 210, 311, 412]),
                (false, 7, 1, &[1, 2, 3, 4, 5, 6, 7, 108, 209, 10]),
            ];
            for (c_abi, prefix, pairs, expected) in cases {
                let mut types = PortableTys::new();
                let word = types.push(PortableTy::U64);
                let pair = types.push(PortableTy::Adt { item: ItemId(0), args: EMPTY });
                let mut body = AirBodyBuilder::new(types);
                for kind in [blaze_typeck::typed_body::ref_kind::ADT, blaze_typeck::typed_body::ref_kind::FN] {
                    body.refs.push(RefEntry {
                        key: [u32::from(kind), 0, 0, 0], name_start: 0, name_end: 0, arity: 0, kind, flags: 0,
                    });
                }
                body.callees.push(Callee::FnItem { item: ItemId(1), args: EMPTY });
                let ret = add_local(&mut body, word, LocalKind::Return);
                let count = prefix + pairs + u32::from(pairs == 1);
                for i in 0..count {
                    let ty = if (prefix..prefix + pairs).contains(&i) { pair } else { word };
                    let place = add_local(&mut body, ty, LocalKind::Param(i));
                    body.operands.push(Operand::Copy(place));
                    if ty == pair {
                        for field in 0..2 {
                            let dest = PlaceId(fixture_index(body.places.len()));
                            body.places.push(Place {
                                local: Local(i + 1), parent: Some(place), projection: Some(Proj::Field(field)), ty: word,
                            });
                            let index = (i - prefix) * 2 + field;
                            let bits = u128::from(index + 1) * 100;
                            body.consts.push(ConstDecl { ty: word, kind: ConstKind::Scalar { bits } });
                            add_statement(&mut body, StmtKind::Assign {
                                dest, value: Value::Binary {
                                    op: BinOp::Add, lhs: Operand::Copy(dest), rhs: Operand::Const(ConstId(index)),
                                },
                            });
                        }
                    }
                }
                add_statement(&mut body, StmtKind::CallPoly {
                    callee: CalleeId(0), witness_args: EMPTY, using_args: EMPTY, args: Range { start: 0, end: count },
                    dest: Some(ret), next: Some(AirBlock(1)), unwind: Unwind::Unreachable,
                });
                end_block(&mut body, 0);
                let next = fixture_index(body.statements.len());
                add_statement(&mut body, StmtKind::Return);
                end_block(&mut body, next);
                let body = LinearGuard::new(body.finish(), |body| body.drop_with(alloc));
                let mut facts = PairFacts {
                    c_abi, fields: [FieldLayout::byte(Some(word), 0), FieldLayout::byte(Some(word), 8)],
                };
                let Ok(checked) = body.verify() else { panic!("invalid fixture AIR") };
                let lowered = match lower_stage_a_to_b(&checked, &mut facts, OPTS) {
                    Ok(lowered) => lowered,
                    Err(err) => panic!("Stage B lowering failed: {err:?}"),
                };
                let view = lowered.view();
                assert_eq!(view.params(Block(0)).len(), expected.len());
                // An independently built callee returns one physical argument at a time.
                let params = [Param::of(Ty::I64); 12];
                for (slot, &want) in expected.iter().enumerate() {
                    let mut b: Builder<Alloc<'_>> = Builder::new_in(64, alloc);
                    let sig = b.sig(Conv::C, Variadic::No, &params[..expected.len()], &params[..1]);
                    b.set_signature(sig);
                    let entry = b.create_block(BlockKind::Normal);
                    b.begin(entry);
                    let mut selected = None;
                    for i in 0..expected.len() {
                        let param = b.param(Ty::I64);
                        if i == slot { selected = Some(param); }
                    }
                    let Some(selected) = selected else { panic!("missing probe parameter {slot}") };
                    b.ret(&[selected]);
                    let probe = match b.finish_verified() {
                        Ok(value) => value,
                        Err(err) => panic!("invalid fixture LIR: {err:?}"),
                    };
                    let out = match run_calls_in(view, WRAPPER, &input[..expected.len()], 512, &Probe(probe.view()), alloc) {
                        Ok(value) => value,
                        Err(err) => panic!("LIR evaluation failed: {err:?}"),
                    };
                    let Outcome::Returned(values) = out else { panic!("probe did not return") };
                    assert_eq!(values.as_slice(), &[Val::Int(want)], "C={c_abi} prefix={prefix} pairs={pairs} slot={slot}");
                }
            }
        }
    }

    #[test]
    fn tail_call_lowers_to_direct_or_indirect_terminator() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            for indirect in [false, true] {
                let mut types = PortableTys::new();
                let int = types.push(PortableTy::I32);
                let ptr = types.push(PortableTy::RawConst(int));
                let mut body = AirBodyBuilder::new(types);
                add_local(&mut body, int, LocalKind::Return);
                let arg = add_local(&mut body, int, LocalKind::Param(0));
                let (callee, witness, expected) = if indirect {
                    let pointer = add_local(&mut body, ptr, LocalKind::Param(1));
                    (Callee::Value(Operand::Copy(pointer)), WitnessPlan::Indirect { conv: Conv::C }, Op::TailCallIndirect)
                } else {
                    body.refs.push(RefEntry {
                        key: [0; 4], name_start: 0, name_end: 0, arity: 0, kind: 0, flags: 0,
                    });
                    (
                        Callee::FnItem { item: ItemId(0), args: EMPTY },
                        WitnessPlan::Monomorphic { reference: 0, pass_witnesses: false, conv: Conv::C },
                        Op::TailCall,
                    )
                };
                body.callees.push(callee);
                body.operands.push(Operand::Copy(arg));
                add_statement(&mut body, StmtKind::TailCall { callee: CalleeId(0), args: Range { start: 0, end: 1 } });
                end_block(&mut body, 0);
                let body = LinearGuard::new(body.finish(), |body| body.drop_with(alloc));
                let mut facts = DispatchFacts { enum_: None, niche: false, witness, captures: &[], coroutine: None };
                let Ok(checked) = body.verify() else { panic!("invalid fixture AIR") };
                let lowered = match lower_stage_a_to_b(&checked, &mut facts, OPTS) {
                    Ok(lowered) => lowered,
                    Err(err) => panic!("Stage B lowering failed: {err:?}"),
                };
                let view = lowered.view();
                let inst = view.ops.len() - 1;
                assert_eq!(view.op(inst), expected);
                let mut operands = view.operands(inst);
                if indirect {
                    assert_eq!(view.ty(operands.value()), Ty::PTR);
                } else {
                    operands.reference();
                }
                let sig = view.sig(operands.sig());
                assert_eq!(Ty(sig.rets[0].ty), Ty::I32);
                let args = operands.values();
                assert_eq!(args.len(), 1);
                assert_eq!(view.ty(args.get(0)), Ty::I32);
            }
        }
    }

    #[test]
    fn address_taken_bool_uses_byte_memory_operations() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut types = PortableTys::new();
            let boolean = types.push(PortableTy::Bool);
            let raw = types.push(PortableTy::RawConst(boolean));
            let mut body = AirBodyBuilder::new(types);
            let result = add_local(&mut body, boolean, LocalKind::Return);
            let parameter = add_local(&mut body, boolean, LocalKind::Param(0));
            let address = add_local(&mut body, raw, LocalKind::Var(0));
            add_statement(&mut body, StmtKind::Assign {
                dest: address, value: Value::RawAddress { place: parameter, mutable: false },
            });
            add_statement(&mut body, StmtKind::Assign {
                dest: result, value: Value::Use(Operand::Copy(parameter)),
            });
            add_statement(&mut body, StmtKind::Return);
            end_block(&mut body, 0);
            let body = LinearGuard::new(body.finish(), |body| body.drop_with(alloc));
            let mut facts = DispatchFacts {
                enum_: None, niche: false, witness: WitnessPlan::Unavailable, captures: &[], coroutine: None,
            };
            let Ok(checked) = body.verify() else { panic!("invalid fixture AIR") };
            let lowered = match lower_stage_a_to_b(&checked, &mut facts, OPTS) {
                Ok(lowered) => lowered,
                Err(err) => panic!("Stage B lowering failed: {err:?}"),
            };
            let view = lowered.view();
            let mut loaded = false;
            let mut stored = false;
            for inst in 0..view.ops.len() {
                let op = view.op(inst);
                if op == Op::Load {
                    assert_eq!(view.ty(Ssa(fixture_index(inst))), Ty::I8);
                    loaded = true;
                } else if op == Op::Store {
                    assert_eq!(view.ty(view.operands(inst).value()), Ty::I8);
                    stored = true;
                }
            }
            assert!(loaded && stored);
            for bits in [0, 1] {
                let output = match run_in(view, &[Val::Int(bits)], 256, alloc) {
                    Ok(value) => value,
                    Err(err) => panic!("LIR evaluation failed: {err:?}"),
                };
                assert!(matches!(output, Outcome::Returned(values)
                    if values.as_slice() == [Val::Int(bits)]));
            }
        }
    }

    #[test]
    fn reborrow_subslice_preserves_data_and_adjusted_length() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut types = PortableTys::new();
            let byte = types.push(PortableTy::U8);
            let word = types.push(PortableTy::Usize);
            let slice = types.push(PortableTy::Slice(byte));
            let reference = types.push(PortableTy::SharedRef(slice));
            let mut body = AirBodyBuilder::new(types);
            let result = add_local(&mut body, word, LocalKind::Return);
            let source = add_local(&mut body, reference, LocalKind::Var(0));
            let borrowed = add_local(&mut body, reference, LocalKind::Var(1));
            let length = add_local(&mut body, word, LocalKind::Var(2));
            let byte_value = add_local(&mut body, word, LocalKind::Var(3));
            let whole = PlaceId(5);
            let middle = PlaceId(6);
            let reborrowed = PlaceId(7);
            let last = PlaceId(8);
            body.places.extend_from_slice(&[
                Place { local: Local(1), parent: Some(source), projection: Some(Proj::Deref), ty: slice },
                Place { local: Local(1), parent: Some(whole), projection: Some(Proj::Subslice { from: 1, to: 1, from_end: true }), ty: slice },
                Place { local: Local(2), parent: Some(borrowed), projection: Some(Proj::Deref), ty: slice },
                Place { local: Local(2), parent: Some(reborrowed), projection: Some(Proj::ConstIndex { offset: 1, min_length: 1, from_end: true }), ty: byte },
            ]);
            body.data.extend_from_slice(b"abyz");
            body.consts.push(ConstDecl { ty: reference, kind: ConstKind::Bytes(Range { start: 0, end: 4 }) });
            add_statement(&mut body, StmtKind::Assign { dest: source, value: Value::Use(Operand::Const(ConstId(0))) });
            let kind = blaze_typeck::typed_body::BorrowKind::Shared;
            body.origins = 1;
            body.loans.push(blaze_typeck::typed_body::LoanDecl { place: middle, kind, origin: 0, statement: 1 });
            add_statement(&mut body, StmtKind::BorrowPlace { dest: borrowed, place: middle, kind, loan: 0 });
            add_statement(&mut body, StmtKind::Assign { dest: length, value: Value::Len(reborrowed) });
            add_statement(&mut body, StmtKind::Assign {
                dest: result, value: Value::Unary { op: UnOp::PtrMetadata, operand: Operand::Copy(borrowed) },
            });
            add_statement(&mut body, StmtKind::Assign {
                dest: byte_value, value: Value::Cast { kind: CastKind::IntToInt, operand: Operand::Copy(last), ty: word },
            });
            for rhs in [length, byte_value] {
                add_statement(&mut body, StmtKind::Assign {
                    dest: result, value: Value::Binary { op: BinOp::Add, lhs: Operand::Copy(result), rhs: Operand::Copy(rhs) },
                });
            }
            add_statement(&mut body, StmtKind::Return);
            end_block(&mut body, 0);
            let body = LinearGuard::new(body.finish(), |body| body.drop_with(alloc));
            let mut facts = DispatchFacts {
                enum_: None, niche: false, witness: WitnessPlan::Unavailable, captures: &[], coroutine: None,
            };
            let Ok(checked) = body.verify() else { panic!("invalid fixture AIR") };
            let lowered = match lower_stage_a_to_b(&checked, &mut facts, OPTS) {
                Ok(lowered) => lowered,
                Err(err) => panic!("Stage B lowering failed: {err:?}"),
            };
            let output = match run_in(lowered.view(), &[], 256, alloc) {
                Ok(value) => value,
                Err(err) => panic!("LIR evaluation failed: {err:?}"),
            };
            assert!(matches!(output, Outcome::Returned(values)
                if values.as_slice() == [Val::Int(u128::from(b'y') + 4)]));
        }
    }

    fn niche_case(tape: &Tape, plant: impl Planted<DispatchPlant>) -> Result<(), Broken<DispatchOracle>> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let Ok(variant) = u32::try_from(tape.below(3, "constructed variant")) else { panic!("bounded choice") };
            let payload = tape.range(2..256, "niche-valid payload");
            let mut types = PortableTys::new();
            let byte = types.push(PortableTy::U8);
            let enum_ty = types.push(PortableTy::Adt { item: ItemId(0), args: EMPTY });
            let mut body = AirBodyBuilder::new(types);
            body.refs.push(RefEntry {
                key: [0; 4], name_start: 0, name_end: 0, arity: 0, kind: 0, flags: 0,
            });
            let result = add_local(&mut body, byte, LocalKind::Return);
            let place = add_local(&mut body, enum_ty, LocalKind::Var(0));
            let mut operands = EMPTY;
            if variant == 1 {
                body.consts.push(ConstDecl { ty: byte, kind: ConstKind::Scalar { bits: u128::from(payload) } });
                body.operands.push(Operand::Const(ConstId(0)));
                operands.end = 1;
            }
            add_statement(&mut body, StmtKind::Assign {
                dest: place,
                value: Value::Aggregate { kind: AggregateKind::Adt(variant), ty: enum_ty, operands },
            });
            add_statement(&mut body, StmtKind::Assign { dest: result, value: Value::Discriminant(place) });
            add_statement(&mut body, StmtKind::Return);
            end_block(&mut body, 0);
            let body = LinearGuard::new(body.finish(), |body| body.drop_with(alloc));
            let Ok(checked) = body.verify() else { panic!("invalid fixture AIR") };
            let field = [FieldLayout::byte(Some(byte), 0)];
            let variants = [&[][..], &field[..], &[][..]];
            let discriminants = [3, 7, 9];
            let niche_disc = if plant.has(DispatchPlant::BadDiscriminant) { [4, 8, 10] } else { discriminants };
            let tags = [
                EnumTag::Explicit { offset: 1, ty: Ty::I8, signed: false, values: &discriminants },
                EnumTag::Niche {
                    offset: 0, ty: Ty::I8, data_variant: 1, first_tagged: 0, last_tagged: 2,
                    values: &[0, 0, 1], discriminants: &niche_disc,
                },
            ];
            for (i, tag) in tags.into_iter().enumerate() {
                let mut facts = DispatchFacts {
                    enum_: Some(EnumLayout { tag, variants: &variants }),
                    niche: i == 1,
                    witness: WitnessPlan::Unavailable,
                    captures: &[],
                    coroutine: None,
                };
                let lowered = match lower_stage_a_to_b(&checked, &mut facts, OPTS) {
                    Ok(lowered) => lowered,
                    Err(err) => panic!("Stage B lowering failed: {err:?}"),
                };
                let view = lowered.view();
                let stores = view.ops.iter().filter(|&&op| op == Op::Store.to_byte()).count();
                let wanted_stores = if i == 0 && variant == 1 { 2 } else { 1 };
                let output = match run_in(view, &[], 256, alloc) {
                    Ok(value) => value,
                    Err(err) => panic!("LIR evaluation failed: {err:?}"),
                };
                if stores != wanted_stores || !matches!(output, Outcome::Returned(values)
                    if values.as_slice() == [Val::Int(discriminants[idx(variant)])])
                {
                    return Err(Broken::Oracle(DispatchOracle::Niche));
                }
            }
            Ok(())
        }
    }

    #[test]
    fn enum_witness_closure_and_coroutine_dst() {
        controls(Config::cases(64), |tape, plant: DispatchPlant| {
            niche_case(tape, plant)?;
            witness_case(tape, plant)?;
            closure_case(tape, plant)?;
            coroutine_case(tape, plant)
        });
    }

    const WRAPPER: BodyId = BodyId([1; 32]);
    const DISPATCH: BodyId = BodyId([2; 32]);
    const GOOD: BodyId = BodyId([3; 32]);
    const WRONG: BodyId = BodyId([4; 32]);
    const VWT: DatumId = DatumId([5; 32]);

    struct WitnessProgram<'a> {
        dispatch: View<'a>,
        good: View<'a>,
        wrong: View<'a>,
        relocs: [DatumReloc; 2],
    }

    impl Bodies for WitnessProgram<'_> {
        fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
            if from == WRAPPER && reference.0 == 1 {
                Some((DISPATCH, self.dispatch))
            } else if from == DISPATCH && reference.0 == 0 {
                Some((GOOD, self.good))
            } else {
                None
            }
        }

        fn target(&self, from: BodyId, reference: RefId) -> Option<BodyTarget> {
            if from == WRAPPER && reference.0 == 0 {
                Some(BodyTarget::Datum(VWT))
            } else if from == DISPATCH && reference.0 == 0 {
                Some(BodyTarget::Func(GOOD))
            } else {
                None
            }
        }

        fn datum(&self, id: DatumId) -> Option<Datum<'_>> {
            (id == VWT).then_some(Datum { bytes: &[0; 48], align: 3, relocs: &self.relocs, writable: false })
        }

        fn body(&self, id: BodyId) -> Option<View<'_>> {
            if id == GOOD {
                Some(self.good)
            } else if id == WRONG {
                Some(self.wrong)
            } else {
                None
            }
        }
    }

    fn witness_case(tape: &Tape, plant: impl Planted<DispatchPlant>) -> Result<(), Broken<DispatchOracle>> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let value = tape.below(1024, "witness result");
            let Ok(method) = u32::try_from(tape.below(2, "witness method slot")) else { panic!("bounded choice") };
            let slot = 32 + 8 * method;
            let other = 72 - slot;
            let mut types = PortableTys::new();
            let byte = types.push(PortableTy::U8);
            let table = types.push(PortableTy::RawConst(byte));
            let int = types.push(PortableTy::I32);
            let mut body = AirBodyBuilder::new(types);
            body.flags = blaze_typeck::typed_body::record_flags::HAS_WITNESSES;
            let ret = add_local(&mut body, int, LocalKind::Return);
            let table = add_local(&mut body, table, LocalKind::Param(0));
            let witness = Operand::Copy(table);
            body.operands.push(witness);
            body.callees.push(Callee::WitnessMethod { witness, method: 0 });
            add_statement(&mut body, StmtKind::CallPoly {
                callee: CalleeId(0), witness_args: Range { start: 0, end: 1 }, using_args: EMPTY, args: EMPTY,
                dest: Some(ret), next: Some(AirBlock(1)), unwind: Unwind::Unreachable,
            });
            end_block(&mut body, 0);
            add_statement(&mut body, StmtKind::Return);
            end_block(&mut body, 1);
            let body = LinearGuard::new(body.finish(), |body| body.drop_with(alloc));
            let Ok(body) = body.verify() else { panic!("invalid fixture AIR") };
            let returns = [Param::of(Ty::I32)];
            let parameters = [Param::of(Ty::PTR)];
            let make_method = |value| {
                let mut b: Builder<Alloc<'_>> = Builder::new_in(64, alloc);
                let sig = b.sig(Conv::C, Variadic::No, &parameters, &returns);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                b.param(Ty::PTR);
                let value = b.iconst(Ty::I32, u128::from(value));
                b.ret(&[value]);
                match b.finish_verified() {
                    Ok(value) => value,
                    Err(err) => panic!("invalid method LIR: {err:?}"),
                }
            };
            let good = make_method(value);
            let wrong = make_method(value + 1);
            let mut wrapper: Builder<Alloc<'_>> = Builder::new_in(64, alloc);
            let own_sig = wrapper.sig(Conv::C, Variadic::No, &[], &returns);
            wrapper.set_signature(own_sig);
            let dispatch_sig = wrapper.sig(Conv::C, Variadic::No, &parameters, &returns);
            let entry = wrapper.create_block(BlockKind::Normal);
            wrapper.begin(entry);
            let table_ref = wrapper.reference(RefKind::Vtable, 0);
            let table = wrapper.data_addr(table_ref);
            let dispatch_ref = wrapper.reference(RefKind::Func, 0);
            let reply = wrapper.call(Flags::NONE, dispatch_ref, dispatch_sig, &[table]);
            wrapper.ret(&[reply]);
            let wrapper = match wrapper.finish_verified() {
                Ok(value) => value,
                Err(err) => panic!("invalid fixture LIR: {err:?}"),
            };
            let plans = [
                WitnessPlan::Shared {
                    table_arg: 0, method_offset: if plant.has(DispatchPlant::WrongVwtOffset) { other } else { slot },
                    conv: Conv::C,
                },
                WitnessPlan::Monomorphic { reference: 0, pass_witnesses: true, conv: Conv::C },
            ];
            for (i, witness) in plans.into_iter().enumerate() {
                let mut facts = DispatchFacts { enum_: None, niche: false, witness, captures: &[], coroutine: None };
                let lowered = match lower_stage_a_to_b(&body, &mut facts, OPTS) {
                    Ok(lowered) => lowered,
                    Err(err) => panic!("Stage B lowering failed: {err:?}"),
                };
                let stats = lowered.stats();
                assert_eq!(stats.shared_witness_calls, u32::from(i == 0));
                assert_eq!(stats.specialized_calls, u32::from(i == 1));
                let (low, high) = if slot < other { (GOOD, WRONG) } else { (WRONG, GOOD) };
                let program = WitnessProgram {
                    dispatch: lowered.view(), good: good.view(), wrong: wrong.view(),
                    relocs: [
                        DatumReloc { offset: 32, target: BodyTarget::Func(low), addend: 0 },
                        DatumReloc { offset: 40, target: BodyTarget::Func(high), addend: 0 },
                    ],
                };
                let output = match run_calls_in(wrapper.view(), WRAPPER, &[], 256, &program, alloc) {
                    Ok(value) => value,
                    Err(err) => panic!("LIR evaluation failed: {err:?}"),
                };
                if !matches!(output, Outcome::Returned(values) if values.as_slice() == [Val::Int(u128::from(value))]) {
                    return Err(Broken::Oracle(DispatchOracle::Witness));
                }
            }
            Ok(())
        }
    }

    fn closure_case(tape: &Tape, plant: impl Planted<DispatchPlant>) -> Result<(), Broken<DispatchOracle>> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let Ok(index) = usize::try_from(tape.below(3, "closure kind")) else { panic!("bounded choice") };
            let kind = [ClosureKind::Fn, ClosureKind::FnMut, ClosureKind::FnOnce][index];
            let lhs = tape.range(16..256, "first capture");
            let rhs = tape.below(16, "second capture");
            let mut types = PortableTys::new();
            let int = types.push(PortableTy::I32);
            let closure_ty = types.push(PortableTy::Closure { item: ItemId(0), ordinal: 0, args: EMPTY });
            let mut body = AirBodyBuilder::new(types);
            body.refs.push(RefEntry {
                key: [0; 4], name_start: 0, name_end: 0, arity: 0, kind: 0, flags: 0,
            });
            let ret = add_local(&mut body, int, LocalKind::Return);
            let first = add_local(&mut body, int, LocalKind::Param(0));
            let second = add_local(&mut body, int, LocalKind::Param(1));
            let env = add_local(&mut body, closure_ty, LocalKind::Var(0));
            for index in 0..2 {
                body.places.push(Place {
                    local: Local(3), parent: Some(env), projection: Some(Proj::Field(index)), ty: int,
                });
            }
            body.operands.extend_from_slice(&[Operand::Copy(first), Operand::Copy(second)]);
            if plant.has(DispatchPlant::SwappedCaptures) {
                body.operands.swap(0, 1);
            }
            body.callees.push(Callee::FnItem { item: ItemId(0), args: EMPTY });
            add_statement(&mut body, StmtKind::MakeClosure {
                dest: env, callee: CalleeId(0), captures: Range { start: 0, end: 2 }, kind,
            });
            add_statement(&mut body, StmtKind::Goto(AirBlock(1)));
            end_block(&mut body, 0);
            add_statement(&mut body, StmtKind::Assign {
                dest: ret, value: Value::Binary {
                    op: BinOp::Sub, lhs: Operand::Copy(PlaceId(4)), rhs: Operand::Copy(PlaceId(5)),
                },
            });
            add_statement(&mut body, StmtKind::Return);
            end_block(&mut body, 2);
            let body = LinearGuard::new(body.finish(), |body| body.drop_with(alloc));
            let Ok(body) = body.verify() else { panic!("invalid fixture AIR") };
            let captures = [FieldLayout::byte(Some(int), 8), FieldLayout::byte(Some(int), 12)];
            let mut facts = DispatchFacts {
                enum_: None, niche: false, captures: &captures, coroutine: None,
                witness: WitnessPlan::Monomorphic { reference: 0, pass_witnesses: false, conv: Conv::C },
            };
            let lowered = match lower_stage_a_to_b(&body, &mut facts, OPTS) {
                Ok(lowered) => lowered,
                Err(err) => panic!("Stage B lowering failed: {err:?}"),
            };
            let view = lowered.view();
            assert_eq!(view.slots.len(), 1);
            assert_eq!(lowered.stats().ssa_promoted_locals, 3);
            let program = WitnessProgram {
                dispatch: view, good: view, wrong: view,
                relocs: [
                    DatumReloc { offset: 32, target: BodyTarget::Func(GOOD), addend: 0 },
                    DatumReloc { offset: 40, target: BodyTarget::Func(WRONG), addend: 0 },
                ],
            };
            let args = [Val::Int(u128::from(lhs)), Val::Int(u128::from(rhs))];
            let output = match run_calls_in(view, DISPATCH, &args, 256, &program, alloc) {
                Ok(value) => value,
                Err(err) => panic!("LIR evaluation failed: {err:?}"),
            };
            if !matches!(output, Outcome::Returned(values) if values.as_slice() == [Val::Int(u128::from(lhs - rhs))]) {
                return Err(Broken::Oracle(DispatchOracle::Closure));
            }
            Ok(())
        }
    }

    fn coroutine_case(tape: &Tape, plant: impl Planted<DispatchPlant>) -> Result<(), Broken<DispatchOracle>> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut types = PortableTys::new();
            let int = types.push(PortableTy::I32);
            let ptr = types.push(PortableTy::RawConst(int));
            let mut body = AirBodyBuilder::new(types);
            let ret = add_local(&mut body, int, LocalKind::Return);
            add_local(&mut body, ptr, LocalKind::Param(0));
            let kept = add_local(&mut body, int, LocalKind::Var(0));
            body.consts.push(ConstDecl {
                ty: int,
                kind: ConstKind::Scalar { bits: u128::from(tape.below(1024, "spilled local")) },
            });
            let use_kept = Value::Use(Operand::Copy(kept));
            add_statement(&mut body, StmtKind::Assign { dest: kept, value: Value::Use(Operand::Const(ConstId(0))) });
            add_statement(&mut body, StmtKind::Suspend { kind: SuspendKind::Await, resume: AirBlock(1), drop: AirBlock(3) });
            end_block(&mut body, 0);
            add_statement(&mut body, if plant.has(DispatchPlant::MissingSuspend) {
                StmtKind::Goto(AirBlock(2))
            } else {
                StmtKind::Suspend { kind: SuspendKind::Await, resume: AirBlock(2), drop: AirBlock(3) }
            });
            end_block(&mut body, 2);
            add_statement(&mut body, StmtKind::Assign { dest: ret, value: use_kept });
            add_statement(&mut body, StmtKind::Return);
            end_block(&mut body, 3);
            add_statement(&mut body, StmtKind::Cancelled);
            end_block(&mut body, 5);
            add_statement(&mut body, StmtKind::Cancelled);
            end_block(&mut body, 6);
            let body = LinearGuard::new(body.finish(), |body| body.drop_with(alloc));
            let Ok(body) = body.verify() else { panic!("invalid fixture AIR") };
            let mut facts = DispatchFacts {
                enum_: None, niche: false, captures: &[], witness: WitnessPlan::Unavailable,
                coroutine: Some(CoroutinePlan {
                    state_param: 0, prefix_size: 0, prefix_align: 0, unresumed: AirBlock(4),
                    do_machine: None, pending_bits: 0, expected_tag: None,
                    region: None, panic_returned: None, panic_panicked: None,
                }),
            };
            let lowered = match lower_stage_a_to_b(&body, &mut facts, StageBOpts { coroutine_ty: Some(ptr), ..OPTS }) {
                Ok(lowered) => lowered,
                Err(err) => panic!("Stage B lowering failed: {err:?}"),
            };
            let Some(layout) = lowered.state_layout() else { panic!("missing coroutine state layout") };
            let Some(glue) = lowered.drop_glue() else { panic!("missing coroutine drop glue") };
            let drop = glue.view();
            if layout.points != 2 || !layout.fields.iter().any(|field| matches!(field.what, coroutine::Saved::Slot(_)))
                || !drop.ops.contains(&Op::Switch.to_byte())
            {
                return Err(Broken::Oracle(DispatchOracle::Coroutine));
            }
            Ok(())
        }
    }

    #[test]
    fn wide_struct_queries_each_field_once_per_read_or_write() {
        const N: u32 = 64;
        const SIZE: u64 = 4 * Cast::<u32, u64>::widen(N);

        struct WideFacts {
            wide: AirTy,
            word: AirTy,
            layout_of_calls: u32,
            field_at_calls: u32,
        }

        impl StageBLowerCx for WideFacts {
            fn layout_of(&mut self, ty: AirTy, _: &PortableTys) -> Result<TypeLayout<'_>, StageBError> {
                self.layout_of_calls += 1;
                Err(StageBError::Layout { ty })
            }

            fn storage_layout(&mut self, ty: AirTy, _: &PortableTys) -> Result<TypeLayout<'_>, StageBError> {
                let (size, kind) = if ty == self.wide {
                    (SIZE, LayoutKind::Aggregate)
                } else if ty == self.word {
                    (4, LayoutKind::Scalar(Ty::I32))
                } else {
                    return Err(StageBError::Layout { ty });
                };
                Ok(TypeLayout { size, align: 4, stride: size, kind, fields: &[] })
            }

            fn field_at(
                &mut self, ty: AirTy, variant: Option<u32>, index: u32, _: &PortableTys,
            ) -> Result<Option<FieldAt>, StageBError> {
                self.field_at_calls += 1;
                assert_eq!(ty, self.wide);
                assert_eq!(variant, None);
                Ok((index < N).then_some(FieldAt {
                    field: FieldLayout::byte(Some(self.word), 4 * u64::from(index)),
                    container_size: SIZE,
                }))
            }

            fn call_pass(&mut self, ty: AirTy, _: &PortableTys, _: CallAbi) -> Result<CallPass, StageBError> {
                assert_eq!(ty, self.word);
                Ok(CallPass::Scalar { ty: Ty::I32, ext: Ext::None, aggregate: false })
            }

            fn needs_drop(&mut self, _: AirTy, _: &PortableTys) -> NeedsDrop {
                NeedsDrop::No
            }

            fn witness_for(&mut self, _: CalleeId, _: &PortableTys) -> WitnessPlan {
                WitnessPlan::Unavailable
            }

            fn coroutine_layout(&mut self, _: AirTy, _: &PortableTys) -> Result<CoroutinePlan, StageBError> {
                Err(StageBError::CoroutineLayout)
            }
        }

        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut types = PortableTys::new();
            let word = types.push(PortableTy::U32);
            let wide = types.push(PortableTy::Adt { item: ItemId(0), args: EMPTY });
            let mut body = AirBodyBuilder::new(types);
            body.refs.push(RefEntry {
                key: [1, 0, 0, 0], name_start: 0, name_end: 0, arity: 0,
                kind: blaze_typeck::typed_body::ref_kind::ADT, flags: 0,
            });
            let sum = add_local(&mut body, word, LocalKind::Return);
            let record = add_local(&mut body, wide, LocalKind::Var(0));
            let first = fixture_index(body.places.len());
            for index in 0..N {
                body.places.push(Place {
                    local: Local(1), parent: Some(record), projection: Some(Proj::Field(index)), ty: word,
                });
                body.consts.push(ConstDecl { ty: word, kind: ConstKind::Scalar { bits: u128::from(index + 1) } });
                add_statement(&mut body, StmtKind::Assign {
                    dest: PlaceId(first + index), value: Value::Use(Operand::Const(ConstId(index))),
                });
            }
            // Finish every store before loading, so aliasing offsets would corrupt the sum.
            add_statement(&mut body, StmtKind::Assign {
                dest: sum, value: Value::Use(Operand::Copy(PlaceId(first))),
            });
            for index in 1..N {
                add_statement(&mut body, StmtKind::Assign {
                    dest: sum,
                    value: Value::Binary {
                        op: BinOp::Add, lhs: Operand::Copy(sum), rhs: Operand::Copy(PlaceId(first + index)),
                    },
                });
            }
            add_statement(&mut body, StmtKind::Return);
            end_block(&mut body, 0);
            let body = LinearGuard::new(body.finish(), |body| body.drop_with(alloc));
            let mut facts = WideFacts { wide, word, layout_of_calls: 0, field_at_calls: 0 };
            let Ok(checked) = body.verify() else { panic!("invalid fixture AIR") };
            let lowered = match lower_stage_a_to_b(&checked, &mut facts, OPTS) {
                Ok(lowered) => lowered,
                Err(err) => panic!("Stage B lowering failed: {err:?}"),
            };
            assert_eq!(facts.layout_of_calls, 0);
            assert_eq!(facts.field_at_calls, 2 * N);
            let expected = u128::from(N * (N + 1) / 2);
            let output = match run_in(lowered.view(), &[], 4096, alloc) {
                Ok(value) => value,
                Err(err) => panic!("LIR evaluation failed: {err:?}"),
            };
            assert!(matches!(output, Outcome::Returned(values)
                if values.as_slice() == [Val::Int(expected)]));
        }
    }

    struct BitfieldFacts<'a> {
        header_fields: &'a [FieldLayout],
        pair_fields: &'a [FieldLayout],
    }

    impl StageBLowerCx for BitfieldFacts<'_> {
        fn layout_of(&mut self, ty: AirTy, tys: &PortableTys) -> Result<TypeLayout<'_>, StageBError> {
            let kind = tys.get(ty).ok_or(StageBError::Layout { ty })?;
            let (size, align, kind, fields) = if kind == PortableTy::Unit {
                (0, 1, LayoutKind::Scalar(Ty::NONE), &[][..])
            } else if kind == PortableTy::Bool {
                (1, 1, LayoutKind::Scalar(Ty::I1), &[][..])
            } else if matches!(kind, PortableTy::U8 | PortableTy::I8) {
                (1, 1, LayoutKind::Scalar(Ty::I8), &[][..])
            } else if matches!(kind, PortableTy::U16 | PortableTy::I16) {
                (2, 2, LayoutKind::Scalar(Ty::I16), &[][..])
            } else if matches!(kind, PortableTy::U32 | PortableTy::I32) {
                (4, 4, LayoutKind::Scalar(Ty::I32), &[][..])
            } else if kind == PortableTy::F32 {
                (4, 4, LayoutKind::Scalar(Ty::F32), &[][..])
            } else if matches!(kind, PortableTy::U64 | PortableTy::I64) {
                (8, 8, LayoutKind::Scalar(Ty::I64), &[][..])
            } else if let PortableTy::BitInt { bits, .. } = kind {
                match bits {
                    1..=8 => (1, 1, LayoutKind::Scalar(Ty::I8), &[][..]),
                    9..=16 => (2, 2, LayoutKind::Scalar(Ty::I16), &[][..]),
                    17..=32 => (4, 4, LayoutKind::Scalar(Ty::I32), &[][..]),
                    33..=64 => (8, 8, LayoutKind::Scalar(Ty::I64), &[][..]),
                    0 | 65.. => (16, 16, LayoutKind::Scalar(Ty::I128), &[][..]),
                }
            } else if matches!(kind, PortableTy::RawConst(_) | PortableTy::RawMut(_) | PortableTy::SharedRef(_) | PortableTy::MutRef(_)) {
                (8, 8, LayoutKind::Scalar(Ty::PTR), &[][..])
            } else if matches!(kind, PortableTy::Adt { .. }) {
                (2, 1, LayoutKind::Aggregate, self.header_fields)
            } else if matches!(kind, PortableTy::Tuple(_)) {
                (2, 1, LayoutKind::Aggregate, self.pair_fields)
            } else {
                return Err(StageBError::Layout { ty });
            };
            Ok(TypeLayout { size, align, stride: size, kind, fields })
        }

        fn needs_drop(&mut self, _: AirTy, _: &PortableTys) -> NeedsDrop {
            NeedsDrop::No
        }

        fn witness_for(&mut self, _: CalleeId, _: &PortableTys) -> WitnessPlan {
            WitnessPlan::Unavailable
        }

        fn coroutine_layout(&mut self, _: AirTy, _: &PortableTys) -> Result<CoroutinePlan, StageBError> {
            Err(StageBError::CoroutineLayout)
        }
    }

    #[test]
    fn bitfield_windows_cover_only_the_required_bytes() {
        let field = BitFieldLayout { bit_offset: 15, bit_width: 10, signed: false };
        let exact = BitWindow { first: 1, bytes: 3, shift: 7 };
        assert_eq!(field.window(4), Some(exact));
        assert_eq!(field.window(5), Some(exact));
        assert_eq!(field.window(3), None);
        assert_eq!(BitFieldLayout { bit_width: 0, ..field }.window(4), None);
        assert_eq!(BitFieldLayout { bit_width: 122, ..field }.window(18), None);
        assert_eq!(BitFieldLayout { bit_offset: u32::MAX, ..field }.window(4), None);
    }

    #[test]
    fn bit_packed_header_roundtrip_via_interp() {
        use blaze_lir::interp::{EvalMem, EvalOutcome, NoCallees, eval};

        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut types = PortableTys::new();
            let u4 = types.push(PortableTy::BitInt { signed: false, bits: 4 });
            let u6 = types.push(PortableTy::BitInt { signed: false, bits: 6 });
            let u2 = types.push(PortableTy::BitInt { signed: false, bits: 2 });
            let u32_ty = types.push(PortableTy::U32);
            let header_ty = types.push(PortableTy::Adt { item: ItemId(0), args: EMPTY });
            let mut body = AirBodyBuilder::new(types);
            body.refs.push(RefEntry {
                key: [1, 0, 0, 0],
                name_start: 0,
                name_end: 0,
                arity: 0,
                kind: blaze_typeck::typed_body::ref_kind::ADT,
                flags: 0,
            });

            // fn test() -> u32:
            //   let mut h = Header { version: 4u4, ihl: 5u4, dscp: 46u6, ecn: 1u2 };
            //   h.ecn = 3u2;
            //   ((h.version as u32) << 12) | ((h.ihl as u32) << 8) | ((h.dscp as u32) << 2) | (h.ecn as u32)
            let ret = add_local(&mut body, u32_ty, LocalKind::Return);
            let h = add_local(&mut body, header_ty, LocalKind::Var(0));
            let v_u32 = add_local(&mut body, u32_ty, LocalKind::Temp(0));
            let i_u32 = add_local(&mut body, u32_ty, LocalKind::Temp(1));
            let d_u32 = add_local(&mut body, u32_ty, LocalKind::Temp(2));
            let e_u32 = add_local(&mut body, u32_ty, LocalKind::Temp(3));
            let acc1 = add_local(&mut body, u32_ty, LocalKind::Temp(4));
            let acc2 = add_local(&mut body, u32_ty, LocalKind::Temp(5));
            let acc3 = add_local(&mut body, u32_ty, LocalKind::Temp(6));

            let p_version = PlaceId(fixture_index(body.places.len()));
            body.places.push(Place { local: Local(1), parent: Some(h), projection: Some(Proj::Field(0)), ty: u4 });
            let p_ihl = PlaceId(fixture_index(body.places.len()));
            body.places.push(Place { local: Local(1), parent: Some(h), projection: Some(Proj::Field(1)), ty: u4 });
            let p_dscp = PlaceId(fixture_index(body.places.len()));
            body.places.push(Place { local: Local(1), parent: Some(h), projection: Some(Proj::Field(2)), ty: u6 });
            let p_ecn = PlaceId(fixture_index(body.places.len()));
            body.places.push(Place { local: Local(1), parent: Some(h), projection: Some(Proj::Field(3)), ty: u2 });

            // Constants: 4u4, 5u4, 46u6, 1u2, 3u2, 12u32, 8u32, 2u32
            body.consts.extend_from_slice(&[
                ConstDecl { ty: u4, kind: ConstKind::Scalar { bits: 4 } },
                ConstDecl { ty: u4, kind: ConstKind::Scalar { bits: 5 } },
                ConstDecl { ty: u6, kind: ConstKind::Scalar { bits: 46 } },
                ConstDecl { ty: u2, kind: ConstKind::Scalar { bits: 1 } },
                ConstDecl { ty: u2, kind: ConstKind::Scalar { bits: 3 } },
                ConstDecl { ty: u32_ty, kind: ConstKind::Scalar { bits: 12 } },
                ConstDecl { ty: u32_ty, kind: ConstKind::Scalar { bits: 8 } },
                ConstDecl { ty: u32_ty, kind: ConstKind::Scalar { bits: 2 } },
            ]);
            let start = fixture_index(body.operands.len());
            let agg_ops = Range { start, end: start + 4 };
            body.operands.extend_from_slice(&[
                Operand::Const(ConstId(0)),
                Operand::Const(ConstId(1)),
                Operand::Const(ConstId(2)),
                Operand::Const(ConstId(3)),
            ]);
            add_statement(&mut body, StmtKind::Assign {
                dest: h,
                value: Value::Aggregate { kind: AggregateKind::Adt(0), ty: header_ty, operands: agg_ops },
            });
            // Mutate h.ecn = 3u2 (must leave version=4, ihl=5, dscp=46 untouched!).
            add_statement(&mut body, StmtKind::Assign {
                dest: p_ecn,
                value: Value::Use(Operand::Const(ConstId(4))),
            });
            add_statement(&mut body, StmtKind::Assign {
                dest: v_u32,
                value: Value::Cast { kind: CastKind::IntToInt, operand: Operand::Copy(p_version), ty: u32_ty },
            });
            add_statement(&mut body, StmtKind::Assign {
                dest: i_u32,
                value: Value::Cast { kind: CastKind::IntToInt, operand: Operand::Copy(p_ihl), ty: u32_ty },
            });
            add_statement(&mut body, StmtKind::Assign {
                dest: d_u32,
                value: Value::Cast { kind: CastKind::IntToInt, operand: Operand::Copy(p_dscp), ty: u32_ty },
            });
            add_statement(&mut body, StmtKind::Assign {
                dest: e_u32,
                value: Value::Cast { kind: CastKind::IntToInt, operand: Operand::Copy(p_ecn), ty: u32_ty },
            });
            add_statement(&mut body, StmtKind::Assign {
                dest: v_u32,
                value: Value::Binary { op: BinOp::Shl, lhs: Operand::Copy(v_u32), rhs: Operand::Const(ConstId(5)) },
            });
            add_statement(&mut body, StmtKind::Assign {
                dest: i_u32,
                value: Value::Binary { op: BinOp::Shl, lhs: Operand::Copy(i_u32), rhs: Operand::Const(ConstId(6)) },
            });
            add_statement(&mut body, StmtKind::Assign {
                dest: d_u32,
                value: Value::Binary { op: BinOp::Shl, lhs: Operand::Copy(d_u32), rhs: Operand::Const(ConstId(7)) },
            });
            add_statement(&mut body, StmtKind::Assign {
                dest: acc1,
                value: Value::Binary { op: BinOp::BitOr, lhs: Operand::Copy(v_u32), rhs: Operand::Copy(i_u32) },
            });
            add_statement(&mut body, StmtKind::Assign {
                dest: acc2,
                value: Value::Binary { op: BinOp::BitOr, lhs: Operand::Copy(acc1), rhs: Operand::Copy(d_u32) },
            });
            add_statement(&mut body, StmtKind::Assign {
                dest: acc3,
                value: Value::Binary { op: BinOp::BitOr, lhs: Operand::Copy(acc2), rhs: Operand::Copy(e_u32) },
            });
            add_statement(&mut body, StmtKind::Assign { dest: ret, value: Value::Use(Operand::Copy(acc3)) });
            add_statement(&mut body, StmtKind::Return);
            end_block(&mut body, 0);

            let body = LinearGuard::new(body.finish(), |body| body.drop_with(alloc));
            let Ok(checked) = body.verify() else { panic!("invalid fixture AIR") };
            let header_fields = [
                FieldLayout::bitfield(Some(u4), 0, 4, false),
                FieldLayout::bitfield(Some(u4), 4, 4, false),
                FieldLayout::bitfield(Some(u6), 8, 6, false),
                FieldLayout::bitfield(Some(u2), 14, 2, false),
            ];
            let mut facts = BitfieldFacts { header_fields: &header_fields, pair_fields: &[] };
            let lowered = match lower_stage_a_to_b(&checked, &mut facts, OPTS) {
                Ok(lowered) => lowered,
                Err(err) => panic!("Stage B lowering failed: {err:?}"),
            };
            let mut mem = LinearGuard::new(EvalMem::new(), |m| m.drop_with(alloc));
            let report = eval(lowered.view(), &[], &mut mem, &NoCallees, alloc);
            let expected = (4u128 << 12) | (5u128 << 8) | (46u128 << 2) | 3u128;
            assert!(
                matches!(report.outcome, EvalOutcome::Returned([val, _], 1) if val == expected),
                "unexpected Header round-trip outcome: {:?}",
                report.outcome
            );
        }
    }

    #[test]
    fn float_cast_saturates_to_the_logical_bit_width() {
        use blaze_lir::interp::{EvalMem, EvalOutcome, NoCallees, SimVal, eval};

        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            for signed in [false, true] {
                let mut types = PortableTys::new();
                let float = types.push(PortableTy::F32);
                let narrow = types.push(PortableTy::BitInt { signed, bits: 5 });
                let mut body = AirBodyBuilder::new(types);
                let ret = add_local(&mut body, narrow, LocalKind::Return);
                let param = add_local(&mut body, float, LocalKind::Param(0));
                add_statement(&mut body, StmtKind::Assign {
                    dest: ret,
                    value: Value::Cast { kind: CastKind::FloatToInt, operand: Operand::Copy(param), ty: narrow },
                });
                add_statement(&mut body, StmtKind::Return);
                end_block(&mut body, 0);
                let body = LinearGuard::new(body.finish(), |body| body.drop_with(alloc));
                let Ok(checked) = body.verify() else { panic!("invalid fixture AIR") };
                let mut facts = BitfieldFacts { header_fields: &[], pair_fields: &[] };
                let lowered = match lower_stage_a_to_b(&checked, &mut facts, OPTS) {
                    Ok(lowered) => lowered,
                    Err(err) => panic!("Stage B lowering failed: {err:?}"),
                };
                for (input, i5, u5) in [(-17.0f32, 0xf0u128, 0u128), (10.75, 10, 10), (32.0, 15, 31)] {
                    let mut mem = LinearGuard::new(EvalMem::new(), |m| m.drop_with(alloc));
                    let args = [SimVal::Scalar(u128::from(input.to_bits()))];
                    let report = eval(lowered.view(), &args, &mut mem, &NoCallees, alloc);
                    let expected = if signed { i5 } else { u5 };
                    assert!(matches!(report.outcome, EvalOutcome::Returned([val, _], 1) if val & 0xff == expected));
                }
            }
        }
    }

    #[test]
    fn signed_i5_sign_extend_and_unsigned_u5_zero_extend_via_interp() {
        use blaze_lir::interp::{EvalMem, EvalOutcome, NoCallees, SimVal, eval};

        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            // Part A: fn widen_i5(x: u32) -> i32 { ((x as i5) + 1i5) as i32 }
            // Tests narrowing to i5, signed i5 wrap (15 + 1 == -16), and exact sign-extension to i32.
            let mut types = PortableTys::new();
            let u32_ty = types.push(PortableTy::U32);
            let i32_ty = types.push(PortableTy::I32);
            let i5_ty = types.push(PortableTy::BitInt { signed: true, bits: 5 });
            let mut body = AirBodyBuilder::new(types);
            let ret = add_local(&mut body, i32_ty, LocalKind::Return);
            let param = add_local(&mut body, u32_ty, LocalKind::Param(0));
            let narrow = add_local(&mut body, i5_ty, LocalKind::Temp(0));
            let sum = add_local(&mut body, i5_ty, LocalKind::Temp(1));
            body.consts.push(ConstDecl { ty: i5_ty, kind: ConstKind::Scalar { bits: 1 } });
            add_statement(&mut body, StmtKind::Assign {
                dest: narrow,
                value: Value::Cast { kind: CastKind::IntToInt, operand: Operand::Copy(param), ty: i5_ty },
            });
            add_statement(&mut body, StmtKind::Assign {
                dest: sum,
                value: Value::Binary { op: BinOp::Add, lhs: Operand::Copy(narrow), rhs: Operand::Const(ConstId(0)) },
            });
            add_statement(&mut body, StmtKind::Assign {
                dest: ret,
                value: Value::Cast { kind: CastKind::IntToInt, operand: Operand::Copy(sum), ty: i32_ty },
            });
            add_statement(&mut body, StmtKind::Return);
            end_block(&mut body, 0);

            let body = LinearGuard::new(body.finish(), |body| body.drop_with(alloc));
            let Ok(checked) = body.verify() else { panic!("invalid fixture AIR") };
            let mut facts = BitfieldFacts { header_fields: &[], pair_fields: &[] };
            let lowered = match lower_stage_a_to_b(&checked, &mut facts, OPTS) {
                Ok(lowered) => lowered,
                Err(err) => panic!("Stage B lowering failed: {err:?}"),
            };
            for (input, expected_i32) in [(0u32, 1i32), (14, 15), (15, -16), (16, -15), (31, 0)] {
                let mut mem = LinearGuard::new(EvalMem::new(), |m| m.drop_with(alloc));
                let report = eval(lowered.view(), &[SimVal::Scalar(u128::from(input))], &mut mem, &NoCallees, alloc);
                let expected_bits = u128::from(u32::from_ne_bytes(expected_i32.to_ne_bytes()));
                assert!(
                    matches!(report.outcome, EvalOutcome::Returned([val, _], 1) if (val & 0xFFFF_FFFF) == expected_bits),
                    "i5 input={input}: expected {expected_i32} ({expected_bits:#x}), got {:?}",
                    report.outcome
                );
            }

            // Part B: fn widen_u5(x: u32) -> u32 { ((x as u5) + 1u5) as u32 }
            // Tests unsigned u5 zero-extension and modulo-32 wrapping (31 + 1 == 0).
            let mut types = PortableTys::new();
            let u32_ty = types.push(PortableTy::U32);
            let u5_ty = types.push(PortableTy::BitInt { signed: false, bits: 5 });
            let mut body = AirBodyBuilder::new(types);
            let ret = add_local(&mut body, u32_ty, LocalKind::Return);
            let param = add_local(&mut body, u32_ty, LocalKind::Param(0));
            let narrow = add_local(&mut body, u5_ty, LocalKind::Temp(0));
            let sum = add_local(&mut body, u5_ty, LocalKind::Temp(1));
            body.consts.push(ConstDecl { ty: u5_ty, kind: ConstKind::Scalar { bits: 1 } });
            add_statement(&mut body, StmtKind::Assign {
                dest: narrow,
                value: Value::Cast { kind: CastKind::IntToInt, operand: Operand::Copy(param), ty: u5_ty },
            });
            add_statement(&mut body, StmtKind::Assign {
                dest: sum,
                value: Value::Binary { op: BinOp::Add, lhs: Operand::Copy(narrow), rhs: Operand::Const(ConstId(0)) },
            });
            add_statement(&mut body, StmtKind::Assign {
                dest: ret,
                value: Value::Cast { kind: CastKind::IntToInt, operand: Operand::Copy(sum), ty: u32_ty },
            });
            add_statement(&mut body, StmtKind::Return);
            end_block(&mut body, 0);

            let body = LinearGuard::new(body.finish(), |body| body.drop_with(alloc));
            let Ok(checked) = body.verify() else { panic!("invalid fixture AIR") };
            let lowered = match lower_stage_a_to_b(&checked, &mut facts, OPTS) {
                Ok(lowered) => lowered,
                Err(err) => panic!("Stage B lowering failed: {err:?}"),
            };
            for (input, expected_u32) in [(0u32, 1u32), (30, 31), (31, 0), (0xFF, 0)] {
                let mut mem = LinearGuard::new(EvalMem::new(), |m| m.drop_with(alloc));
                let report = eval(lowered.view(), &[SimVal::Scalar(u128::from(input))], &mut mem, &NoCallees, alloc);
                assert!(
                    matches!(report.outcome, EvalOutcome::Returned([val, _], 1) if val == u128::from(expected_u32)),
                    "u5 input={input}: expected {expected_u32}, got {:?}",
                    report.outcome
                );
            }
        }
    }

    #[test]
    fn unaligned_bitfield_ref_is_refused_in_stage_b() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut types = PortableTys::new();
            let u4 = types.push(PortableTy::BitInt { signed: false, bits: 4 });
            let u6 = types.push(PortableTy::BitInt { signed: false, bits: 6 });
            let u2 = types.push(PortableTy::BitInt { signed: false, bits: 2 });
            let ptr_u6 = types.push(PortableTy::RawConst(u6));
            let header_ty = types.push(PortableTy::Adt { item: ItemId(0), args: EMPTY });
            let mut body = AirBodyBuilder::new(types);
            body.refs.push(RefEntry {
                key: [2, 0, 0, 0],
                name_start: 0,
                name_end: 0,
                arity: 0,
                kind: blaze_typeck::typed_body::ref_kind::ADT,
                flags: 0,
            });
            let ret = add_local(&mut body, ptr_u6, LocalKind::Return);
            let h = add_local(&mut body, header_ty, LocalKind::Var(0));
            let p_dscp = PlaceId(fixture_index(body.places.len()));
            body.places.push(Place { local: Local(1), parent: Some(h), projection: Some(Proj::Field(2)), ty: u6 });
            add_statement(&mut body, StmtKind::Assign {
                dest: ret,
                value: Value::RawAddress { place: p_dscp, mutable: false },
            });
            add_statement(&mut body, StmtKind::Return);
            end_block(&mut body, 0);

            let body = LinearGuard::new(body.finish(), |body| body.drop_with(alloc));
            let Ok(checked) = body.verify() else { panic!("invalid fixture AIR") };
            let header_fields = [
                FieldLayout::bitfield(Some(u4), 0, 4, false),
                FieldLayout::bitfield(Some(u4), 4, 4, false),
                FieldLayout::bitfield(Some(u6), 8, 6, false),
                FieldLayout::bitfield(Some(u2), 14, 2, false),
            ];
            let mut facts = BitfieldFacts { header_fields: &header_fields, pair_fields: &[] };
            let Err(err) = lower_stage_a_to_b(&checked, &mut facts, OPTS) else {
                panic!("taking &h.dscp must fail in Stage B lowering");
            };
            assert!(
                matches!(err, StageBError::UnalignedBitfieldRef { place } if place == p_dscp),
                "expected UnalignedBitfieldRef({p_dscp:?}), got {err:?}"
            );
        }
    }

    #[test]
    fn portable_ty_union_canonical_layout_is_order_independent_and_lowers_via_flat_enum() {
        use blaze_lir::interp::{EvalMem, EvalOutcome, NoCallees, eval};

        struct UnionFacts<'a> {
            union_ab: (AirTy, &'a UnionStageBLayout),
            union_ba: (AirTy, &'a UnionStageBLayout),
        }

        impl StageBLowerCx for UnionFacts<'_> {
            fn layout_of(&mut self, ty: AirTy, tys: &PortableTys) -> Result<TypeLayout<'_>, StageBError> {
                if ty == self.union_ab.0 {
                    return Ok(self.union_ab.1.as_type_layout());
                }
                if ty == self.union_ba.0 {
                    return Ok(self.union_ba.1.as_type_layout());
                }
                let kind = tys.get(ty).ok_or(StageBError::Layout { ty })?;
                let (size, align, kind) = if kind == PortableTy::Unit {
                    (0, 1, LayoutKind::Scalar(Ty::NONE))
                } else if kind == PortableTy::Bool {
                    (1, 1, LayoutKind::Scalar(Ty::I1))
                } else if kind == PortableTy::U8 {
                    (1, 1, LayoutKind::Scalar(Ty::I8))
                } else if kind == PortableTy::U32 {
                    (4, 4, LayoutKind::Scalar(Ty::I32))
                } else if matches!(kind, PortableTy::U64 | PortableTy::Usize) {
                    (8, 8, LayoutKind::Scalar(Ty::I64))
                } else {
                    return Err(StageBError::Layout { ty });
                };
                Ok(TypeLayout { size, align, stride: size, kind, fields: &[] })
            }

            fn call_pass(&mut self, ty: AirTy, tys: &PortableTys, _: CallAbi) -> Result<CallPass, StageBError> {
                let kind = tys.get(ty).ok_or(StageBError::Layout { ty })?;
                if kind == PortableTy::Unit {
                    Ok(CallPass::Ignore)
                } else if kind == PortableTy::U8 {
                    Ok(CallPass::Scalar { ty: Ty::I8, ext: Ext::Zext, aggregate: false })
                } else if kind == PortableTy::U32 {
                    Ok(CallPass::Scalar { ty: Ty::I32, ext: Ext::Zext, aggregate: false })
                } else if matches!(kind, PortableTy::U64 | PortableTy::Usize) {
                    Ok(CallPass::Scalar { ty: Ty::I64, ext: Ext::None, aggregate: false })
                } else if matches!(kind, PortableTy::Union(_)) {
                    Ok(CallPass::Indirect)
                } else {
                    Err(StageBError::Layout { ty })
                }
            }

            fn needs_drop(&mut self, _: AirTy, _: &PortableTys) -> NeedsDrop {
                NeedsDrop::No
            }

            fn witness_for(&mut self, _: CalleeId, _: &PortableTys) -> WitnessPlan {
                WitnessPlan::Unavailable
            }

            fn coroutine_layout(&mut self, _: AirTy, _: &PortableTys) -> Result<CoroutinePlan, StageBError> {
                Err(StageBError::CoroutineLayout)
            }
        }

        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut types = PortableTys::new();
            let u8_ty = types.push(PortableTy::U8);
            let u64_ty = types.push(PortableTy::U64);
            let ab_list = types.push_list(&[u64_ty, u8_ty]);
            let ba_list = types.push_list(&[u8_ty, u64_ty]);
            let u_ab = types.push(PortableTy::Union(ab_list));
            let u_ba = types.push(PortableTy::Union(ba_list));

            let size_align_of = |member: AirTy| -> Result<(u64, u64), StageBError> {
                let kind = types.get(member);
                if kind == Some(PortableTy::U8) {
                    Ok((1, 1))
                } else if kind == Some(PortableTy::U64) {
                    Ok((8, 8))
                } else {
                    Err(StageBError::Layout { ty: member })
                }
            };
            let lay_ab = LinearGuard::new(
                match UnionStageBLayout::compute(u_ab, &types, size_align_of) {
                    Ok(layout) => layout,
                    Err(err) => panic!("union layout failed: {err:?}"),
                },
                |l| l.drop_with(alloc),
            );
            let lay_ba = LinearGuard::new(
                match UnionStageBLayout::compute(u_ba, &types, size_align_of) {
                    Ok(layout) => layout,
                    Err(err) => panic!("union layout failed: {err:?}"),
                },
                |l| l.drop_with(alloc),
            );

            // Deterministic order-independent canonical layout: `u64 | u8` == `u8 | u64`.
            assert_eq!(lay_ab.size, 16);
            assert_eq!(lay_ab.align, 8);
            assert_eq!(lay_ab.tag_ty, Some(Ty::I8));
            assert_eq!(lay_ab.payload_offset, 8);
            assert_eq!(lay_ba.size, lay_ab.size);
            assert_eq!(lay_ba.align, lay_ab.align);
            assert_eq!(lay_ba.tag_ty, lay_ab.tag_ty);
            assert_eq!(lay_ba.payload_offset, lay_ab.payload_offset);

            // 257-member union upgrades compact discriminant tag from `u8` (`Ty::I8`) to `u16` (`Ty::I16`).
            let mut wide_members = LinearGuard::new(Vec::with_capacity(257), |v: Vec<AirTy>| v.drop_with(alloc));
            for _ in 0..257 {
                wide_members.push(u8_ty);
            }
            let wide_list = types.push_list(wide_members.as_slice());
            let u_wide = types.push(PortableTy::Union(wide_list));
            let lay_wide = LinearGuard::new(
                match UnionStageBLayout::compute(u_wide, &types, |m| {
                    Ok(if m == u8_ty { (1, 1) } else { (8, 8) })
                }) {
                    Ok(layout) => layout,
                    Err(err) => panic!("union layout failed: {err:?}"),
                },
                |l| l.drop_with(alloc),
            );
            assert_eq!(lay_wide.tag_ty, Some(Ty::I16));
            assert_eq!(lay_wide.align, 2);
            assert_eq!(lay_wide.payload_offset, 2);
            assert_eq!(lay_wide.size, 4);

            // Build a Stage A AIR body constructing `u_ab` variant 1 (`u8 = 0x5A`), reading its
            // discriminant and downcast payload, and returning `(tag << 8) | payload`.
            let mut body = AirBodyBuilder::new(types);
            let ret = add_local(&mut body, u64_ty, LocalKind::Return);
            let slot = add_local(&mut body, u_ab, LocalKind::Var(0));
            let tag_local = add_local(&mut body, u64_ty, LocalKind::Temp(0));
            let pay_u64 = add_local(&mut body, u64_ty, LocalKind::Temp(1));
            let shifted = add_local(&mut body, u64_ty, LocalKind::Temp(2));

            let down = PlaceId(fixture_index(body.places.len()));
            body.places.push(Place {
                local: Local(1),
                parent: Some(slot),
                projection: Some(Proj::Downcast(1)),
                ty: u_ab,
            });
            let pay_field = PlaceId(fixture_index(body.places.len()));
            body.places.push(Place {
                local: Local(1),
                parent: Some(down),
                projection: Some(Proj::Field(0)),
                ty: u8_ty,
            });

            body.consts.extend_from_slice(&[
                ConstDecl { ty: u8_ty, kind: ConstKind::Scalar { bits: 0x5A } },
                ConstDecl { ty: u64_ty, kind: ConstKind::Scalar { bits: 8 } },
            ]);
            let start = fixture_index(body.operands.len());
            let ops = Range { start, end: start + 1 };
            body.operands.push(Operand::Const(ConstId(0)));
            add_statement(&mut body, StmtKind::Assign {
                dest: slot,
                value: Value::Aggregate { kind: AggregateKind::Adt(1), ty: u_ab, operands: ops },
            });
            add_statement(&mut body, StmtKind::Assign {
                dest: tag_local,
                value: Value::Discriminant(slot),
            });
            add_statement(&mut body, StmtKind::Assign {
                dest: shifted,
                value: Value::Binary {
                    op: BinOp::Shl,
                    lhs: Operand::Copy(tag_local),
                    rhs: Operand::Const(ConstId(1)),
                },
            });
            add_statement(&mut body, StmtKind::Assign {
                dest: pay_u64,
                value: Value::Cast { kind: CastKind::IntToInt, operand: Operand::Copy(pay_field), ty: u64_ty },
            });
            add_statement(&mut body, StmtKind::Assign {
                dest: ret,
                value: Value::Binary {
                    op: BinOp::BitOr,
                    lhs: Operand::Copy(shifted),
                    rhs: Operand::Copy(pay_u64),
                },
            });
            add_statement(&mut body, StmtKind::Return);
            end_block(&mut body, 0);

            let body = LinearGuard::new(body.finish(), |b| b.drop_with(alloc));
            let Ok(checked) = body.verify() else { panic!("invalid fixture AIR") };
            let mut facts = UnionFacts { union_ab: (u_ab, &lay_ab), union_ba: (u_ba, &lay_ba) };
            let lowered = match lower_stage_a_to_b(&checked, &mut facts, OPTS) {
                Ok(lowered) => lowered,
                Err(err) => panic!("Stage B lowering failed: {err:?}"),
            };
            let mut mem = LinearGuard::new(EvalMem::new(), |m| m.drop_with(alloc));
            let report = eval(lowered.view(), &[], &mut mem, &NoCallees, alloc);
            assert!(
                matches!(report.outcome, EvalOutcome::Returned([val, _], 1) if val == 0x015A),
                "expected tag=1, payload=0x5A (0x015A), got {:?}",
                report.outcome
            );
        }
    }

    #[test]
    fn literal_union_stage_b_layout_is_one_byte_with_niche() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            // `"GET" | "POST" | "DELETE"` -> exact 1-byte `u8` tag + 253 niche states -> `Option` is 1 byte.
            let methods = LinearGuard::new(
                match UnionStageBLayout::for_literal_union(AirTy(0), 3) {
                    Ok(layout) => layout,
                    Err(err) => panic!("union layout failed: {err:?}"),
                },
                |l| l.drop_with(alloc),
            );
            assert_eq!(methods.size, 1);
            assert_eq!(methods.align, 1);
            assert_eq!(methods.tag_ty, Some(Ty::I8));
            assert_eq!(methods.payload_offset, 0);
            assert_eq!(UnionStageBLayout::literal_union_niche_count(3), 253);
            assert_eq!(UnionStageBLayout::literal_union_option_size(3), Some(1));
            assert_eq!(UnionStageBLayout::literal_union_option_size(255), Some(1));
            assert_eq!(UnionStageBLayout::literal_union_option_size(256), Some(2));

            // 257-variant literal union upgrades cleanly to 2-byte `u16` tag with `Option` still 2 bytes.
            let wide = LinearGuard::new(
                match UnionStageBLayout::for_literal_union(AirTy(1), 257) {
                    Ok(layout) => layout,
                    Err(err) => panic!("union layout failed: {err:?}"),
                },
                |l| l.drop_with(alloc),
            );
            assert_eq!(wide.size, 2);
            assert_eq!(wide.align, 2);
            assert_eq!(wide.tag_ty, Some(Ty::I16));
            assert_eq!(UnionStageBLayout::literal_union_niche_count(257), 65_279);
            assert_eq!(UnionStageBLayout::literal_union_option_size(257), Some(2));
        }
    }

    struct StaticAddrFacts;

    impl StageBLowerCx for StaticAddrFacts {
        fn layout_of(&mut self, ty: AirTy, tys: &PortableTys) -> Result<TypeLayout<'_>, StageBError> {
            let kind = tys.get(ty).ok_or(StageBError::Layout { ty })?;
            let (size, align, kind) = if kind == PortableTy::U8 {
                (1, 1, LayoutKind::Scalar(Ty::I8))
            } else if kind == PortableTy::Usize {
                (8, 8, LayoutKind::Scalar(Ty::I64))
            } else if matches!(kind, PortableTy::RawConst(_)) {
                (8, 8, LayoutKind::Scalar(Ty::PTR))
            } else if matches!(kind, PortableTy::Adt { .. }) {
                (8, 8, LayoutKind::Aggregate)
            } else {
                return Err(StageBError::Layout { ty });
            };
            Ok(TypeLayout { size, align, stride: size, kind, fields: &[] })
        }

        fn needs_drop(&mut self, _: AirTy, _: &PortableTys) -> NeedsDrop {
            NeedsDrop::No
        }

        fn call_pass(&mut self, ty: AirTy, tys: &PortableTys, _: CallAbi) -> Result<CallPass, StageBError> {
            let kind = tys.get(ty).ok_or(StageBError::Layout { ty })?;
            if matches!(kind, PortableTy::Adt { .. } | PortableTy::Usize) {
                Ok(CallPass::Scalar { ty: Ty::I64, ext: Ext::None, aggregate: kind != PortableTy::Usize })
            } else if matches!(kind, PortableTy::RawConst(_)) {
                Ok(CallPass::Scalar { ty: Ty::PTR, ext: Ext::None, aggregate: false })
            } else {
                Err(StageBError::Layout { ty })
            }
        }

        fn witness_for(&mut self, _: CalleeId, _: &PortableTys) -> WitnessPlan {
            WitnessPlan::Unavailable
        }

        fn constant_address<A: Allocator + Clone, S: Sink<A>>(
            &mut self,
            builder: &mut Builder<A, S>,
            _: ConstId,
        ) -> Result<Ssa, StageBError> {
            let reference = builder.reference(RefKind::Static, 0);
            Ok(builder.data_addr(reference))
        }
    }

    #[test]
    fn static_addr_aggregate_enum_stores_address_without_deref() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            // 1. Pointer-sized aggregate/niche-enum `ConstKind::StaticAddr` (the exact layout of
            //    `Option<unsafe extern "C" fn(...)>` for `#[linkage = "extern_weak"]` statics):
            //    MUST store `data_addr` into a temp slot rather than copying bytes FROM `data_addr`.
            let mut types = PortableTys::new();
            let opt_fn = types.push(PortableTy::Adt { item: ItemId(0), args: EMPTY });
            let mut body = AirBodyBuilder::new(types);
            body.refs.push(blaze_typeck::typed_body::RefEntry::new(
                blaze_ids::Fingerprint(1),
                EMPTY,
                0,
                blaze_typeck::typed_body::ref_kind::STATIC,
                0,
            ));
            let ret = add_local(&mut body, opt_fn, LocalKind::Return);
            body.consts.push(ConstDecl { ty: opt_fn, kind: ConstKind::StaticAddr(ItemId(0)) });
            add_statement(&mut body, StmtKind::Assign {
                dest: ret,
                value: Value::Use(Operand::Const(ConstId(0))),
            });
            add_statement(&mut body, StmtKind::Return);
            end_block(&mut body, 0);
            let body = LinearGuard::new(body.finish(), |body| body.drop_with(alloc));
            let Ok(checked) = body.verify() else { panic!("invalid fixture AIR") };
            let lowered = match lower_stage_a_to_b(&checked, &mut StaticAddrFacts, OPTS) {
                Ok(lowered) => lowered,
                Err(err) => panic!("Stage B lowering failed: {err:?}"),
            };
            let text = blaze_lir::print(lowered.view());
            let Some(addr_val) = text
                .lines()
                .find_map(|line| {
                    line.contains("data_addr")
                        .then(|| line.trim().split_whitespace().next())
                        .flatten()
                })
            else {
                panic!("expected data_addr in LIR");
            };
            let reads_sym_bytes = text.lines().any(|line| {
                (line.contains("load") || line.contains("memcpy") || line.contains("memmove"))
                    && line.contains(addr_val)
            });
            assert!(
                !reads_sym_bytes,
                "ConstKind::StaticAddr for pointer-sized enum/aggregate must store `{addr_val}` into a slot, never read bytes from `[{addr_val}]`:\n{text}"
            );
            assert!(
                text.lines().any(|line| line.contains("store") && line.contains(addr_val)),
                "expected store of `{addr_val}` into temp slot:\n{text}"
            );

            // 2. Pointer-typed `ConstKind::StaticAddr` (`*const u8`): returns `data_addr` directly.
            let mut types = PortableTys::new();
            let byte = types.push(PortableTy::U8);
            let ptr_ty = types.push(PortableTy::RawConst(byte));
            let mut body = AirBodyBuilder::new(types);
            body.refs.push(blaze_typeck::typed_body::RefEntry::new(
                blaze_ids::Fingerprint(2),
                EMPTY,
                0,
                blaze_typeck::typed_body::ref_kind::STATIC,
                0,
            ));
            let ret = add_local(&mut body, ptr_ty, LocalKind::Return);
            body.consts.push(ConstDecl { ty: ptr_ty, kind: ConstKind::StaticAddr(ItemId(0)) });
            add_statement(&mut body, StmtKind::Assign {
                dest: ret,
                value: Value::Use(Operand::Const(ConstId(0))),
            });
            add_statement(&mut body, StmtKind::Return);
            end_block(&mut body, 0);
            let body = LinearGuard::new(body.finish(), |body| body.drop_with(alloc));
            let Ok(checked) = body.verify() else { panic!("invalid fixture AIR") };
            let lowered = match lower_stage_a_to_b(&checked, &mut StaticAddrFacts, OPTS) {
                Ok(lowered) => lowered,
                Err(err) => panic!("Stage B lowering failed: {err:?}"),
            };
            let text = blaze_lir::print(lowered.view());
            assert!(text.contains("data_addr"), "expected data_addr:\n{text}");
            assert!(!text.contains("load"), "pointer StaticAddr must not dereference:\n{text}");

            // 3. Pointer-width integer `ConstKind::StaticAddr` (`usize`): converts via `ptrtoint`.
            let mut types = PortableTys::new();
            let usize_ty = types.push(PortableTy::Usize);
            let mut body = AirBodyBuilder::new(types);
            body.refs.push(blaze_typeck::typed_body::RefEntry::new(
                blaze_ids::Fingerprint(3),
                EMPTY,
                0,
                blaze_typeck::typed_body::ref_kind::STATIC,
                0,
            ));
            let ret = add_local(&mut body, usize_ty, LocalKind::Return);
            body.consts.push(ConstDecl { ty: usize_ty, kind: ConstKind::StaticAddr(ItemId(0)) });
            add_statement(&mut body, StmtKind::Assign {
                dest: ret,
                value: Value::Use(Operand::Const(ConstId(0))),
            });
            add_statement(&mut body, StmtKind::Return);
            end_block(&mut body, 0);
            let body = LinearGuard::new(body.finish(), |body| body.drop_with(alloc));
            let Ok(checked) = body.verify() else { panic!("invalid fixture AIR") };
            let lowered = match lower_stage_a_to_b(&checked, &mut StaticAddrFacts, OPTS) {
                Ok(lowered) => lowered,
                Err(err) => panic!("Stage B lowering failed: {err:?}"),
            };
            let text = blaze_lir::print(lowered.view());
            assert!(text.contains("data_addr"), "expected data_addr:\n{text}");
            assert!(text.contains("expose"), "expected expose for usize StaticAddr:\n{text}");
        }
    }

    #[test]
    fn decode_stage_b_liveness_work() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut types = PortableTys::new();
            let int = types.push(PortableTy::I32);
            let mut body = AirBodyBuilder::new(types);
            let ret = add_local(&mut body, int, LocalKind::Return);
            let input = add_local(&mut body, int, LocalKind::Param(0));
            let temp = add_local(&mut body, int, LocalKind::Temp(0));
            body.consts.push(ConstDecl { ty: int, kind: ConstKind::Scalar { bits: 1 } });
            let one = Operand::Const(ConstId(0));

            // Put dispatch last. The return keeps input live through every fallthrough
            // arm. Rescanning dispatch whenever one arm changes takes quadratic work.
            const EXIT: u32 = 148;
            add_statement(&mut body, StmtKind::Goto(AirBlock(EXIT + 1)));
            end_block(&mut body, 0);
            for arm in 1..EXIT {
                body.cases.push(blaze_typeck::typed_body::SwitchCase {
                    value: u128::from(arm), target: AirBlock(arm),
                });
                let start = fixture_index(body.statements.len());
                add_statement(&mut body, StmtKind::Assign { dest: temp, value: Value::Use(one) });
                for rhs in [one, one, one, Operand::Copy(temp)] {
                    add_statement(&mut body, StmtKind::Assign {
                        dest: temp,
                        value: Value::Binary { op: BinOp::Add, lhs: Operand::Copy(temp), rhs },
                    });
                }
                add_statement(&mut body, StmtKind::Goto(AirBlock(arm + 1)));
                end_block(&mut body, start);
            }
            let exit = fixture_index(body.statements.len());
            add_statement(&mut body, StmtKind::Assign { dest: ret, value: Value::Use(Operand::Copy(input)) });
            add_statement(&mut body, StmtKind::Return);
            end_block(&mut body, exit);
            let dispatch = fixture_index(body.statements.len());
            add_statement(&mut body, StmtKind::SwitchInt {
                on: Operand::Copy(input),
                cases: Range { start: 0, end: EXIT - 1 },
                otherwise: AirBlock(EXIT),
            });
            end_block(&mut body, dispatch);

            let body = LinearGuard::new(body.finish(), |b| b.drop_with(alloc));
            let Ok(checked) = body.verify() else { panic!("invalid fixture AIR") };
            let mut facts = DispatchFacts {
                enum_: None, niche: false, witness: WitnessPlan::Unavailable, captures: &[], coroutine: None,
            };
            let lowered = match lower_stage_a_to_b(&checked, &mut facts, OPTS) {
                Ok(lowered) => lowered,
                Err(err) => panic!("Stage B lowering failed: {err:?}"),
            };
            let view = lowered.view();
            assert_eq!(view.blocks(), 150);
            assert!((1..view.blocks()).all(|i| view.params(Block(fixture_index(i))).len() == 1));
            // One live word, 296 CFG edges. Allow two visits per edge.
            // The old successor rescan visited 22,052 edges. Counting work
            // excludes first-call JIT compilation and host scheduling noise.
            let edges = lowered.stats().liveness_edges;
            assert!((1..=4 * idx(EXIT)).contains(&edges), "{edges} liveness edge visits");
        }
    }

    #[test]
    fn backward_liveness_omits_dead_locals_from_non_entry_block_params() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut types = PortableTys::new();
            let int = types.push(PortableTy::I32);
            let boolean = types.push(PortableTy::Bool);
            let mut body = AirBodyBuilder::new(types);
            let ret = add_local(&mut body, int, LocalKind::Return);
            let input = add_local(&mut body, int, LocalKind::Param(0));
            let mut dead = [PlaceId(0); 8];
            for (i, slot) in dead.iter_mut().enumerate() {
                *slot = add_local(&mut body, int, LocalKind::Temp(fixture_index(i)));
            }
            let acc = add_local(&mut body, int, LocalKind::Var(0));
            let counter = add_local(&mut body, int, LocalKind::Var(1));
            let cond = add_local(&mut body, boolean, LocalKind::Temp(8));

            body.consts.extend_from_slice(&[
                ConstDecl { ty: int, kind: ConstKind::Scalar { bits: 0 } },
                ConstDecl { ty: int, kind: ConstKind::Scalar { bits: 1 } },
                ConstDecl { ty: int, kind: ConstKind::Scalar { bits: 7 } },
            ]);
            body.cases.push(blaze_typeck::typed_body::SwitchCase { value: 1, target: AirBlock(2) });

            // Block 0 (entry): initialize 8 entry-only temps + loop state, jump to header.
            for place in dead {
                add_statement(&mut body, StmtKind::Assign {
                    dest: place,
                    value: Value::Use(Operand::Const(ConstId(2))),
                });
            }
            add_statement(&mut body, StmtKind::Assign {
                dest: acc,
                value: Value::Use(Operand::Const(ConstId(0))),
            });
            add_statement(&mut body, StmtKind::Assign {
                dest: counter,
                value: Value::Use(Operand::Copy(input)),
            });
            add_statement(&mut body, StmtKind::Goto(AirBlock(1)));
            end_block(&mut body, 0);

            // Block 1 (header): live_in = {acc, counter} (2 params; cond is local, dead* & input & ret are dead).
            let b1_start = fixture_index(body.statements.len());
            add_statement(&mut body, StmtKind::Assign {
                dest: cond,
                value: Value::Binary {
                    op: BinOp::Gt,
                    lhs: Operand::Copy(counter),
                    rhs: Operand::Const(ConstId(0)),
                },
            });
            add_statement(&mut body, StmtKind::SwitchInt {
                on: Operand::Copy(cond),
                cases: Range { start: 0, end: 1 },
                otherwise: AirBlock(3),
            });
            end_block(&mut body, b1_start);

            // Block 2 (body): live_in = {acc, counter} (2 params).
            let b2_start = fixture_index(body.statements.len());
            add_statement(&mut body, StmtKind::Assign {
                dest: acc,
                value: Value::Binary {
                    op: BinOp::Add,
                    lhs: Operand::Copy(acc),
                    rhs: Operand::Copy(counter),
                },
            });
            add_statement(&mut body, StmtKind::Assign {
                dest: counter,
                value: Value::Binary {
                    op: BinOp::Sub,
                    lhs: Operand::Copy(counter),
                    rhs: Operand::Const(ConstId(1)),
                },
            });
            add_statement(&mut body, StmtKind::Goto(AirBlock(1)));
            end_block(&mut body, b2_start);

            // Block 3 (exit): live_in = {acc} (1 param; heterogeneous vs Block 2 in SwitchInt!).
            let b3_start = fixture_index(body.statements.len());
            add_statement(&mut body, StmtKind::Assign {
                dest: ret,
                value: Value::Use(Operand::Copy(acc)),
            });
            add_statement(&mut body, StmtKind::Return);
            end_block(&mut body, b3_start);

            let body = LinearGuard::new(body.finish(), |b| b.drop_with(alloc));
            let Ok(checked) = body.verify() else { panic!("invalid fixture AIR") };
            let mut facts = DispatchFacts {
                enum_: None, niche: false, witness: WitnessPlan::Unavailable, captures: &[], coroutine: None,
            };
            let lowered = match lower_stage_a_to_b(&checked, &mut facts, OPTS) {
                Ok(lowered) => lowered,
                Err(err) => panic!("Stage B lowering failed: {err:?}"),
            };
            let view = lowered.view();
            let ssa_locals = idx(lowered.stats().ssa_promoted_locals);
            assert_eq!(ssa_locals, 13);
            assert_eq!(view.blocks(), 4);
            let non_entry_params: usize = (1..view.blocks())
                .map(|b| view.params(Block(fixture_index(b))).len())
                .sum();
            assert_eq!(view.params(Block(1)).len(), 2);
            assert_eq!(view.params(Block(2)).len(), 2);
            assert_eq!(view.params(Block(3)).len(), 1);
            assert_eq!(non_entry_params, 5);
            assert!(non_entry_params < (view.blocks() - 1) * ssa_locals);

            // Reorder the entire loop, including each terminator. Compare every
            // LIR column, including switch edges with different live-in sets.
            let mut direct = checked.as_lowering().view();
            let mut physical = scratch(Vec::with_capacity(direct.stmt_len()), alloc);
            let mut order = scratch(Vec::with_capacity(direct.stmt_len()), alloc);
            for i in (0..direct.stmt_len()).rev() {
                physical.push(*direct.statement_at(i));
                order.push(fixture_index(i));
            }
            let mut roots = scratch(Vec::with_capacity(direct.locals.len()), alloc);
            for i in 0..direct.locals.len() {
                roots.push(Some(PlaceId(fixture_index(i))));
            }
            direct.statements = physical.as_slice();
            direct.stmt_order = Some(order.as_slice());
            let hints = LoweringHints {
                has_landing: Some(false),
                root_places: Some(roots.as_slice()),
                ..LoweringHints::default()
            };
            let Ok(verified) = blaze_typeck::typed_body::verify_lowering(direct) else {
                panic!("invalid reordered AIR");
            };
            let reordered = match lower_lowering_to_b_with_allocator(
                verified, hints, &mut facts, OPTS, alloc, alloc,
            ) {
                Ok(result) => result,
                Err(err) => panic!("reordered lowering failed: {err:?}"),
            };
            assert_eq!(reordered.view(), view);

            for (n, expected) in [(0u32, 0u128), (1, 1), (5, 15), (10, 55)] {
                let result = match run_in(view, &[Val::Int(u128::from(n))], 1024, alloc) {
                    Ok(value) => value,
                    Err(err) => panic!("LIR evaluation failed: {err:?}"),
                };
                assert!(matches!(result, Outcome::Returned(values)
                    if values.as_slice() == [Val::Int(expected)]));
            }
        }
    }

    #[test]
    fn backward_liveness_preserves_deref_and_index_uses_on_non_root_writes() {
        struct ArrayPtrFacts;
        impl StageBLowerCx for ArrayPtrFacts {
            fn layout_of(&mut self, ty: AirTy, tys: &PortableTys) -> Result<TypeLayout<'_>, StageBError> {
                let kind = tys.get(ty).ok_or(StageBError::Layout { ty })?;
                let (size, align, stride, kind) = if kind == PortableTy::I32 {
                    (4, 4, 4, LayoutKind::Scalar(Ty::I32))
                } else if kind == PortableTy::Usize {
                    (8, 8, 8, LayoutKind::Scalar(Ty::I64))
                } else if matches!(kind, PortableTy::RawMut(_)) {
                    (8, 8, 8, LayoutKind::Scalar(Ty::PTR))
                } else if let PortableTy::Array(_, count) = kind {
                    (count * 4, 4, 4, LayoutKind::Array { count })
                } else {
                    return Err(StageBError::Layout { ty });
                };
                Ok(TypeLayout { size, align, stride, kind, fields: &[] })
            }

            fn needs_drop(&mut self, _: AirTy, _: &PortableTys) -> NeedsDrop {
                NeedsDrop::No
            }

            fn witness_for(&mut self, _: CalleeId, _: &PortableTys) -> WitnessPlan {
                WitnessPlan::Unavailable
            }

            fn coroutine_layout(&mut self, _: AirTy, _: &PortableTys) -> Result<CoroutinePlan, StageBError> {
                Err(StageBError::CoroutineLayout)
            }
        }

        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut types = PortableTys::new();
            let int = types.push(PortableTy::I32);
            let word = types.push(PortableTy::Usize);
            let arr_ty = types.push(PortableTy::Array(int, 4));
            let ptr_ty = types.push(PortableTy::RawMut(int));

            let mut body = AirBodyBuilder::new(types);
            let ret = add_local(&mut body, int, LocalKind::Return);
            let _idx = add_local(&mut body, word, LocalKind::Param(0));
            let val = add_local(&mut body, int, LocalKind::Param(1));
            let arr = add_local(&mut body, arr_ty, LocalKind::Var(0));
            let ptr = add_local(&mut body, ptr_ty, LocalKind::Var(1));
            let unused_a = add_local(&mut body, int, LocalKind::Temp(0));
            let unused_b = add_local(&mut body, int, LocalKind::Temp(1));
            let unused_c = add_local(&mut body, int, LocalKind::Temp(2));

            let p_elem_0 = PlaceId(fixture_index(body.places.len()));
            body.places.push(Place {
                local: Local(3),
                parent: Some(arr),
                projection: Some(Proj::ConstIndex { offset: 0, min_length: 4, from_end: false }),
                ty: int,
            });
            let p_elem_idx = PlaceId(fixture_index(body.places.len()));
            body.places.push(Place {
                local: Local(3),
                parent: Some(arr),
                projection: Some(Proj::Index(Local(1))),
                ty: int,
            });
            let p_deref_ptr = PlaceId(fixture_index(body.places.len()));
            body.places.push(Place {
                local: Local(4),
                parent: Some(ptr),
                projection: Some(Proj::Deref),
                ty: int,
            });

            body.consts.extend_from_slice(&[
                ConstDecl { ty: int, kind: ConstKind::Scalar { bits: 0 } },
                ConstDecl { ty: word, kind: ConstKind::Scalar { bits: 4 } },
                ConstDecl { ty: int, kind: ConstKind::Scalar { bits: 100 } },
                ConstDecl { ty: int, kind: ConstKind::Scalar { bits: 11 } },
            ]);

            // Block 0: initialize array, take raw ptr to arr[0], assign dead temps, jump to Block 1.
            add_statement(&mut body, StmtKind::Assign {
                dest: arr,
                value: Value::Repeat { operand: Operand::Const(ConstId(0)), count: ConstId(1) },
            });
            add_statement(&mut body, StmtKind::Assign {
                dest: ptr,
                value: Value::RawAddress { place: p_elem_0, mutable: true },
            });
            for dead in [unused_a, unused_b, unused_c] {
                add_statement(&mut body, StmtKind::Assign {
                    dest: dead,
                    value: Value::Use(Operand::Const(ConstId(3))),
                });
            }
            add_statement(&mut body, StmtKind::Goto(AirBlock(1)));
            end_block(&mut body, 0);

            // Block 1: non-root writes `*ptr = 100` and `arr[idx] = val` MUST keep ptr, idx, val live-in.
            let b1_start = fixture_index(body.statements.len());
            add_statement(&mut body, StmtKind::Assign {
                dest: p_deref_ptr,
                value: Value::Use(Operand::Const(ConstId(2))),
            });
            add_statement(&mut body, StmtKind::Assign {
                dest: p_elem_idx,
                value: Value::Use(Operand::Copy(val)),
            });
            add_statement(&mut body, StmtKind::Goto(AirBlock(2)));
            end_block(&mut body, b1_start);

            // Block 2: reads `*ptr + arr[idx]` -> live_in = {idx, ptr} (val and dead* omitted).
            let b2_start = fixture_index(body.statements.len());
            add_statement(&mut body, StmtKind::Assign {
                dest: ret,
                value: Value::Binary {
                    op: BinOp::Add,
                    lhs: Operand::Copy(p_deref_ptr),
                    rhs: Operand::Copy(p_elem_idx),
                },
            });
            add_statement(&mut body, StmtKind::Return);
            end_block(&mut body, b2_start);

            let body = LinearGuard::new(body.finish(), |b| b.drop_with(alloc));
            let Ok(checked) = body.verify() else { panic!("invalid fixture AIR") };
            let mut facts = ArrayPtrFacts;
            let lowered = match lower_stage_a_to_b(&checked, &mut facts, OPTS) {
                Ok(lowered) => lowered,
                Err(err) => panic!("Stage B lowering failed: {err:?}"),
            };
            let view = lowered.view();
            assert_eq!(lowered.stats().ssa_promoted_locals, 7);
            assert_eq!(view.params(Block(1)).len(), 3);
            assert_eq!(view.params(Block(2)).len(), 2);
            let non_entry_params = view.params(Block(1)).len() + view.params(Block(2)).len();
            assert!(non_entry_params < (view.blocks() - 1) * idx(lowered.stats().ssa_promoted_locals));

            // idx = 2 -> arr[0] = 100, arr[2] = 42 -> 142
            let r1 = match run_in(view, &[Val::Int(2), Val::Int(42)], 256, alloc) {
                Ok(value) => value,
                Err(err) => panic!("LIR evaluation failed: {err:?}"),
            };
            assert!(matches!(r1, Outcome::Returned(values) if values.as_slice() == [Val::Int(142)]));
            // idx = 0 -> arr[0] overwritten by 42 -> 42 + 42 = 84
            let r2 = match run_in(view, &[Val::Int(0), Val::Int(42)], 256, alloc) {
                Ok(value) => value,
                Err(err) => panic!("LIR evaluation failed: {err:?}"),
            };
            assert!(matches!(r2, Outcome::Returned(values) if values.as_slice() == [Val::Int(84)]));
        }
    }

    #[test]
    fn compute_block_liveness_keeps_call_dest_live_on_unwind_edge() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut types = PortableTys::new();
            let int = types.push(PortableTy::I32);
            let mut body = AirBodyBuilder::new(types);
            body.refs.push(RefEntry {
                key: [0; 4], name_start: 0, name_end: 0, arity: 0, kind: 0, flags: 0,
            });
            let ret = add_local(&mut body, int, LocalKind::Return);
            let x = add_local(&mut body, int, LocalKind::Var(0));
            body.consts.push(ConstDecl { ty: int, kind: ConstKind::Scalar { bits: 7 } });
            body.callees.push(Callee::FnItem { item: ItemId(0), args: EMPTY });

            // Block 0: initialize `x = 7`, jump to Block 1.
            add_statement(&mut body, StmtKind::Assign {
                dest: x,
                value: Value::Use(Operand::Const(ConstId(0))),
            });
            add_statement(&mut body, StmtKind::Goto(AirBlock(1)));
            end_block(&mut body, 0);

            // Block 1: `x = call()` with normal return to Block 2 and `Unwind::Cleanup` to Block 3.
            let b1_start = fixture_index(body.statements.len());
            add_statement(&mut body, StmtKind::CallPoly {
                callee: CalleeId(0),
                witness_args: EMPTY,
                using_args: EMPTY,
                args: EMPTY,
                dest: Some(x),
                next: Some(AirBlock(2)),
                unwind: Unwind::Cleanup(AirBlock(3)),
            });
            end_block(&mut body, b1_start);

            // Block 2 (normal return): returns newly written `x`.
            let b2_start = fixture_index(body.statements.len());
            add_statement(&mut body, StmtKind::Assign {
                dest: ret,
                value: Value::Use(Operand::Copy(x)),
            });
            add_statement(&mut body, StmtKind::Return);
            end_block(&mut body, b2_start);

            // Block 3 (unwind cleanup): reads previous `x` (call never wrote `dest` on unwind!).
            let b3_start = fixture_index(body.statements.len());
            add_statement(&mut body, StmtKind::Assign {
                dest: ret,
                value: Value::Use(Operand::Copy(x)),
            });
            add_statement(&mut body, StmtKind::Resume);
            body.blocks.push(BlockDecl {
                stmts: Range { start: b3_start, end: fixture_index(body.statements.len()) },
                kind: AirBlockKind::Cleanup,
            });

            let body = LinearGuard::new(body.finish(), |b| b.drop_with(alloc));
            let Ok(checked) = body.verify() else { panic!("invalid fixture AIR") };
            let ssa_locals = [1u32]; // local 1 == `x`
            let live_in = match compute_block_liveness(
                checked.as_lowering().view(), &[], &ssa_locals, Some(0), &mut StageBStats::default(),
            ) {
                Ok(bits) => scratch(bits, alloc),
                Err(err) => panic!("liveness analysis failed: {err:?}"),
            };
            // `x` (bit 0) MUST remain live-in to Block 1 because Block 3 reads the pre-call `x`.
            assert_eq!(live_in[1] & 1, 1, "unwinding CallPoly must not kill dest along Unwind::Cleanup edge");
            assert_eq!(live_in[2] & 1, 1);
            assert_eq!(live_in[3] & 1, 1);
        }
    }
}
