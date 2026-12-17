//! The layout questions the evaluator asks (consteval.md, "Layout"), answered by the one home
//! of layout, blaze-build's (`blaze_build::layout`, the build-support lane's), so compile time
//! and run time lay a value out the same way. [`Layout`] is the seam the machine reads through:
//! blaze-build's [`Layouts`] implements it here, including the prefixes of dynamic tails.
//!
//! One [`Layouts`] lives as long as its unit and target, beside the ground table its ids are
//! of: the driver passes the same pair to every evaluation of the unit. An enum's explicit
//! discriminants are values the layout reads from their records (`LayoutFacts::discriminant`);
//! while one is not made, blaze-build's layout refuses with `Missing` and caches nothing, and
//! the evaluation returns it as a need ([`Stop::Need`]): nothing here checks it again.

use core::alloc::Allocator;

pub use blaze_build::layout::{IntRepr, LayoutCx, LayoutFacts, Layouts, Missing, ReprAttrs, ValidRange};
use blaze_own::{Alloc, DropWith, blaze_int::Cast, cap::Vec};
pub use blaze_ty::{PtrBytes, TargetLayout};
use blaze_typeck::{Adt, IntTy, ItemKey, List, PNode, PTy, PortableTys, UintTy};

use crate::arith::integer_overflow;
use crate::error::Refusal;
use crate::machine::type_list;

/// How a variant's tag is written: `value` in `size` bytes at `offset`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TagWrite {
    pub offset: u64,
    pub size: u64,
    pub value: u128,
}

/// Why a layout question has no answer yet or ever.
#[derive(Debug)]
pub enum Stop {
    /// The type has no layout: refused by name.
    Refused(Refusal<'static>),
    /// The value of this item (an explicit discriminant) is read and its record is not made.
    Need(ItemKey),
}

impl From<Refusal<'static>> for Stop {
    fn from(r: Refusal<'static>) -> Stop {
        Stop::Refused(r)
    }
}

/// The layout of ground types, as the machine asks it.
pub trait Layout {
    /// Target pointer width in bytes (`4` for 32-bit targets like `wasm32-wasip1`, `8` for 64-bit targets).
    fn ptr_bytes(&self) -> u64 {
        8
    }
    /// Unsupported provider widths have no target layout.
    fn target_layout(&self) -> Option<TargetLayout> {
        PtrBytes::from_u64(self.ptr_bytes()).map(TargetLayout::new)
    }
    /// Size and alignment (log 2) of a sized ground type.
    fn size_align(&mut self, ty: PTy, cx: &mut LayoutCx<'_, '_>) -> Result<(u64, u8), Stop>;
    /// Full extent including any prefix and trailing padding. None means overflow.
    fn slice_size(&mut self, ty: PTy, len: u64, cx: &mut LayoutCx<'_, '_>) -> Result<Option<u64>, Stop>;
    /// Full extent of a trait object or struct ending in one, given its concrete layout.
    fn dyn_size(&mut self, ty: PTy, concrete: (u64, u8), cx: &mut LayoutCx<'_, '_>) -> Result<Option<u64>, Stop>;
    /// Static alignment requirement of a dereferenced place, including DST prefixes.
    fn place_align(&mut self, ty: PTy, cx: &mut LayoutCx<'_, '_>) -> Result<u8, Stop> {
        Ok(self.size_align(ty, cx)?.1)
    }
    /// The offset of field `field` (declaration order) of variant `variant` (0 for a struct,
    /// a union or a tuple).
    fn field_offset(&mut self, ty: PTy, variant: u32, field: u32, cx: &mut LayoutCx<'_, '_>) -> Result<u64, Stop>;
    /// How variant `variant` of enum `ty` is marked; `None`: nothing to write.
    fn tag_write(&mut self, ty: PTy, variant: u32, cx: &mut LayoutCx<'_, '_>) -> Result<Option<TagWrite>, Stop>;
    /// Where `ty`'s tag is read and how it decodes ([`Tag`]).
    fn tag(&mut self, ty: PTy, cx: &mut LayoutCx<'_, '_>) -> Result<Tag, Stop>;
    /// Whether `ty` is not `Freeze`: an `UnsafeCell` held by value somewhere in it
    /// (blaze-build's `Layouts::interior_mut`).
    fn interior_mut(&mut self, ty: PTy, cx: &mut LayoutCx<'_, '_>) -> Result<bool, Stop>;
    /// Whether `ty` passes a validity assertion (`assert_inhabited`, `assert_zero_valid`,
    /// `assert_mem_uninitialized_valid`), answered by blaze-build's exact check.
    fn permits(&mut self, check: blaze_build::intrinsics::validity::Check, ty: PTy, cx: &mut LayoutCx<'_, '_>) -> Result<bool, Stop>;
}

fn stop(e: &blaze_build::layout::LayoutError) -> Stop {
    use blaze_build::layout::Refusal as L;
    Stop::Refused(match e.why {
        L::Missing(m) => return Stop::Need(m.item),
        L::Unsupported(what) => Refusal::Unsupported { what },
        L::Malformed(what) => Refusal::Malformed { what },
        L::Recursive => Refusal::Malformed { what: "a type that holds itself by value" },
        L::TooLarge => Refusal::Unsupported { what: "a type larger than `isize::MAX` bytes" },
        // The evaluator's refusals name no layout bound of their own; the text names this one
        // (blaze-build layout.rs `MOST_UNSIZE_TAILS`, 16).
        L::UnsizeTailsPast { .. } => Refusal::Unsupported {
            what: "a struct whose last field nests more than 16 structs by their last fields (blaze-build layout's bound on unsizing tails)",
        },
        L::NoAdt(item) => Refusal::Missing { what: "ADT definition", item },
        L::NoClosure { owner, .. } => Refusal::Missing { what: "closure facts", item: owner },
        L::NoCoroutine { owner, .. } => Refusal::Missing { what: "coroutine facts", item: owner },
        L::Ground(ref error) => ground_refusal(error, None, Refusal::Unsupported { what: "a field type with no ground form" }),
        L::FieldGround { adt, field, name, ref error } => {
            ground_refusal(error, Some((adt, field, name)), NO_ROW)
        }
        L::NoSize(item) => Refusal::NoSize { item },
    })
}

const NO_ROW: Refusal<'static> = Refusal::Malformed { what: "a layout row its type does not have" };

// Layouts detects repeated ground types. A recursive definition can also
// instantiate a fresh type on each descent, e.g. A<T> containing A<(T,)>.
// Only nominal, closure and coroutine expansion can introduce fresh parts.
// Bound those queries per walk, as in blaze-build's interior_mut walk.
struct BoundedFacts<'a> {
    inner: &'a dyn LayoutFacts,
    remaining: core::cell::Cell<Option<u64>>,
}

impl BoundedFacts<'_> {
    fn expand(&self) -> Option<()> {
        let next = self.remaining.get()?.checked_sub(1);
        self.remaining.set(next);
        next.map(|_| ())
    }
}

impl LayoutFacts for BoundedFacts<'_> {
    fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
        self.expand()?;
        self.inner.adt(key)
    }

    fn closure(&self, owner: ItemKey, ordinal: u32) -> Option<blaze_build::layout::ClosureFacts<'_>> {
        self.expand()?;
        self.inner.closure(owner, ordinal)
    }

    fn coroutine(&self, owner: ItemKey, ordinal: u32) -> Option<blaze_build::CoroutineFacts<'_>> {
        self.expand()?;
        self.inner.coroutine(owner, ordinal)
    }

    fn repr(&self, key: ItemKey) -> Result<ReprAttrs, Missing> {
        self.inner.repr(key)
    }

    fn discriminant(&self, key: ItemKey, variant: u32) -> Result<Option<i128>, Missing> {
        self.inner.discriminant(key, variant)
    }

    fn discriminant_for_target(&self, key: ItemKey, variant: u32, ptr_bytes: u64) -> Result<Option<i128>, Missing> {
        self.inner.discriminant_for_target(key, variant, ptr_bytes)
    }

    fn valid_range(&self, key: ItemKey) -> Result<ValidRange, Missing> {
        self.inner.valid_range(key)
    }

    fn normalize(&self, trait_: ItemKey, name: blaze_typeck::Name, args: &[PTy], ground: &mut PortableTys<'_>) -> Result<blaze_build::NormStep, blaze_build::BuildError> {
        self.inner.normalize(trait_, name, args, ground)
    }

    fn opaque_hidden(&self, opaque: ItemKey, args: &[PTy], ground: &mut PortableTys<'_>) -> Result<PTy, blaze_build::BuildError> {
        self.inner.opaque_hidden(opaque, args, ground)
    }

    fn coroutine_state(&self, owner: ItemKey, ordinal: u32, args: &[PTy], ground: blaze_typeck::PTys<'_>) -> Result<Option<blaze_build::StateShape>, Missing> {
        self.inner.coroutine_state(owner, ordinal, args, ground)
    }

    fn coroutine_niche(&self, owner: ItemKey, ordinal: u32, args: &[PTy], ground: blaze_typeck::PTys<'_>) -> Result<Option<blaze_build::StateNiche>, Missing> {
        self.inner.coroutine_niche(owner, ordinal, args, ground)
    }
}

fn bounded_layout<'t, T>(
    cx: &mut LayoutCx<'_, 't>,
    walk: impl FnOnce(&mut LayoutCx<'_, 't>) -> Result<T, blaze_build::layout::LayoutError>,
) -> Result<T, Stop> {
    const LIMIT: u64 = 1 << 16;
    let facts = BoundedFacts { inner: cx.facts, remaining: core::cell::Cell::new(Some(LIMIT)) };
    let result = walk(&mut LayoutCx { ground: &mut *cx.ground, facts: &facts, scratch: cx.scratch });
    if facts.remaining.get().is_none() {
        return Err(Refusal::StepLimit { limit: LIMIT }.into());
    }
    result.map_err(|e| stop(&e))
}

/// Check the static prefix on every layout read. blaze-build bounds sizes at
/// 64 bits, but CTFE also targets wasm32. Return target isize::MAX for DSTs.
fn target_layout<A: Allocator + Clone>(
    layouts: &mut Layouts<A>,
    ty: PTy,
    cx: &mut LayoutCx<'_, '_>,
) -> Result<(blaze_build::layout::LayoutId, u64), Stop> {
    let max = match layouts.ptr_bytes() {
        4 => u64::from(u32::MAX >> 1),
        8 => blaze_build::layout::MAX_SIZE,
        _ => return Err(Refusal::Malformed { what: "an unsupported target pointer width" }.into()),
    };
    let id = bounded_layout(cx, |cx| layouts.of(ty, cx))?;
    let l = layouts.get(id);
    if l.size > max || u32::from(l.align) >= max.count_ones() {
        return Err(Refusal::Unsupported { what: "a size or alignment larger than target `isize::MAX`" }.into());
    }
    // The byte extent cannot constrain the count of zero-sized elements.
    if matches!(l.fields, blaze_build::layout::Fields::Array { count, .. } if count > max * 2 + 1) {
        return Err(Refusal::Malformed { what: "an array length larger than target `usize::MAX`" }.into());
    }
    Ok((id, max))
}

impl<A: Allocator + Clone> Layout for Layouts<A> {
    fn ptr_bytes(&self) -> u64 {
        u64::from(Layouts::ptr_bytes(self))
    }

    fn size_align(&mut self, ty: PTy, cx: &mut LayoutCx<'_, '_>) -> Result<(u64, u8), Stop> {
        let (id, _) = target_layout(self, ty, cx)?;
        let l = self.get(id);
        if l.tail != blaze_build::layout::Tail::Sized {
            return Err(Stop::Refused(Refusal::Unsupported { what: "a value of an unsized type" }));
        }
        Ok((l.size, l.align))
    }

    fn slice_size(&mut self, ty: PTy, len: u64, cx: &mut LayoutCx<'_, '_>) -> Result<Option<u64>, Stop> {
        let (id, max) = target_layout(self, ty, cx)?;
        if !matches!(self.get(id).tail, blaze_build::layout::Tail::Slice { .. }) {
            return Err(Refusal::Malformed { what: "length metadata without a slice or str tail" }.into());
        }
        // A ZST may have more than isize::MAX elements, but metadata must fit usize.
        if len > max * 2 + 1 {
            return Ok(None);
        }
        Ok(self.size_of_val(id, len).filter(|&size| size <= max))
    }

    fn dyn_size(&mut self, ty: PTy, concrete: (u64, u8), cx: &mut LayoutCx<'_, '_>) -> Result<Option<u64>, Stop> {
        let (id, max) = target_layout(self, ty, cx)?;
        let chain = self.dyn_chain(id).ok_or(Refusal::Malformed { what: "vtable metadata without a dyn tail" })?;
        // Evaluate blaze-build's dyn_tail::size_and_align from the innermost tail out.
        let round = |n: u64, align: u8| {
            let mask = 1u64.checked_shl(u32::from(align))? - 1;
            Some(n.checked_add(mask)? & !mask)
        };
        let extent = chain.levels().iter().rev().try_fold(concrete, |(size, align), level| {
            let end = round(level.tail_at, align)?.checked_add(size)?;
            let align = align.max(level.align);
            Some((round(end, align)?, align))
        });
        Ok(extent.filter(|&(size, align)| size <= max && u32::from(align) < max.count_ones()).map(|(size, _)| size))
    }

    fn place_align(&mut self, ty: PTy, cx: &mut LayoutCx<'_, '_>) -> Result<u8, Stop> {
        let (id, _) = target_layout(self, ty, cx)?;
        Ok(self.get(id).align)
    }

    fn field_offset(&mut self, ty: PTy, variant: u32, field: u32, cx: &mut LayoutCx<'_, '_>) -> Result<u64, Stop> {
        let (id, _) = target_layout(self, ty, cx)?;
        let row = match self.get(id).variants {
            blaze_build::layout::Variants::Multiple { .. } => self.variant(id, variant).ok_or(NO_ROW)?,
            blaze_build::layout::Variants::Single { index } if index == variant => id,
            // An absent enum variant (blaze-build layout.rs `enum_`): uninhabited and every
            // field is a 1-ZST (size 0, align 1), so every valid field sits at offset 0.
            blaze_build::layout::Variants::Single { .. } => return Ok(0),
        };
        Ok(Layouts::field_offset(self, row, field).ok_or(NO_ROW)?)
    }

    fn tag_write(&mut self, ty: PTy, variant: u32, cx: &mut LayoutCx<'_, '_>) -> Result<Option<TagWrite>, Stop> {
        let (id, _) = target_layout(self, ty, cx)?;
        if self.is_tbi_ptr_variant(id, variant) {
            // Writing the top byte of a pointer would erase its relocation.
            return Err(Refusal::Unsupported { what: "constructing a packed tagged-pointer enum payload in const evaluation" }.into());
        }
        let Some(w) = Layouts::tag_write(self, id, variant) else { return Ok(None) };
        let size = w.scalar.prim.size_for(Layouts::ptr_bytes(self)).ok_or(NO_ROW)?;
        if w.value > blaze_build::layout::mask(u32::try_from(size * 8).map_err(integer_overflow(NO_ROW))?) {
            return Err(Refusal::Unsupported { what: "an enum tag outside its target word" }.into());
        }
        Ok(Some(TagWrite { offset: w.offset, size, value: w.value }))
    }

    fn interior_mut(&mut self, ty: PTy, cx: &mut LayoutCx<'_, '_>) -> Result<bool, Stop> {
        Layouts::interior_mut(self, ty, cx).map_err(|e| stop(&e))
    }

    fn permits(&mut self, check: blaze_build::intrinsics::validity::Check, ty: PTy, cx: &mut LayoutCx<'_, '_>) -> Result<bool, Stop> {
        // The validity walk uses blaze-build's 64-bit size bound, even on wasm32.
        target_layout(self, ty, cx)?;
        bounded_layout(cx, |cx| blaze_build::intrinsics::validity::permits(check, ty, self, cx))
    }

    fn tag(&mut self, ty: PTy, cx: &mut LayoutCx<'_, '_>) -> Result<Tag, Stop> {
        use blaze_build::layout::{TagEncoding, Variants};
        let (id, _) = target_layout(self, ty, cx)?;
        Ok(match self.get(id).variants {
            Variants::Single { index } => Tag { at: None, decode: Decode::Single(index) },
            Variants::Multiple { tag, tag_offset, encoding, count, .. } => {
                let size = tag.prim.size_for(Layouts::ptr_bytes(self)).ok_or(NO_ROW)?;
                let mask = blaze_build::layout::mask(u32::try_from(size * 8).map_err(integer_overflow(NO_ROW))?);
                let decode = match encoding {
                    TagEncoding::Direct => Decode::Direct { mask },
                    TagEncoding::Niche { untagged, first, last, start } => {
                        // The reserved interval may cross zero in the target word.
                        // Its starting value and every relative index must fit.
                        let span = last.checked_sub(first).ok_or(NO_ROW)?;
                        if start > mask || u128::from(span) > mask {
                            return Err(Refusal::Unsupported { what: "an enum niche outside its target word" }.into());
                        }
                        Decode::Niche { untagged, first, span, start, mask }
                    }
                    TagEncoding::TbiTopByte => Decode::TbiTopByte { count },
                };
                Tag { at: Some((tag_offset, size)), decode }
            }
        })
    }
}

/// Where a type's tag is and how its bits name a variant, read from the layout once: a run
/// decodes with no layout lookup. The code compiler joins it with the enum's checked
/// discriminants into its proof, `code::EnumFacts`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tag {
    /// Offset and size; `None`: one variant, nothing to read.
    pub at: Option<(u64, u64)>,
    decode: Decode,
}

impl Tag {
    pub(crate) fn scans_discriminants(&self) -> bool {
        matches!(self.decode, Decode::Direct { .. })
    }

    /// The variant whose tag reads `bits` (blaze-build's `Layouts::variant_of_tag`); a direct
    /// tag is matched against `discrs`, the enum's discriminants by variant.
    pub fn variant(&self, bits: u128, discrs: &[i128]) -> Result<u32, Refusal<'static>> {
        match self.decode {
            Decode::Single(v) => Ok(v),
            Decode::Direct { mask } => {
                // Interpret the signed discriminant's two's-complement bits at the tag width.
                let v = discrs.iter().position(|&d| u128::from_ne_bytes(d.to_ne_bytes()) & mask == bits & mask).ok_or(Refusal::InvalidTag { bits })?;
                u32::try_from(v).map_err(integer_overflow(NO_ROW))
            }
            Decode::Niche { untagged, first, span, start, mask } => {
                let rel = bits.wrapping_sub(start) & mask;
                if rel > u128::from(span) {
                    return Ok(untagged);
                }
                // The checked span is last - first, so first + rel fits u32.
                Ok(first + u32::try_from(rel).map_err(integer_overflow(NO_ROW))?)
            }
            Decode::TbiTopByte { count } => {
                let word = u64::try_from(bits).map_err(integer_overflow(Refusal::InvalidTag { bits }))?;
                let v = u32::try_from(word >> blaze_build::layout::TBI_TAG_SHIFT).map_err(integer_overflow(NO_ROW))?;
                (v < count).then_some(v).ok_or(Refusal::InvalidTag { bits })
            }
        }
    }

    /// Whether the variant tag is packed into the top byte of a 64-bit pointer word.
    pub fn is_tbi(&self) -> bool {
        matches!(self.decode, Decode::TbiTopByte { .. })
    }

    /// The variant when the tag slot holds a non-null pointer with provenance (only a single
    /// variant or a null-pointer niche `start == 0 && span == 0` is certain without knowing
    /// the address).
    pub fn ptr_variant(&self) -> Option<u32> {
        match self.decode {
            Decode::Single(v) => Some(v),
            Decode::Niche { untagged, span: 0, start: 0, .. } => Some(untagged),
            Decode::Niche { .. } | Decode::Direct { .. } | Decode::TbiTopByte { .. } => None,
        }
    }
}

/// How a tag's bits name a variant (blaze-build's `TagEncoding`, its mask resolved).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Decode {
    /// No tag: always this variant.
    Single(u32),
    /// The tag is the discriminant at the tag's width.
    Direct { mask: u128 },
    /// Variants `first..=first + span` other than `untagged` are `start + (v - first)`; any other
    /// value is `untagged`.
    Niche { untagged: u32, first: u32, span: u32, start: u128, mask: u128 },
    /// The top byte encodes the variant index independently of the payload address.
    TbiTopByte { count: u32 },
}

/// Integer storage size in bytes, including target-sized integers.
pub const fn int_size_for_layout(n: PNode, layout: TargetLayout) -> Option<u64> {
    int_size(n, layout.ptr_bytes.bytes_u64())
}

/// The size in bytes of an integer type (`isize`/`usize`: `ptr_bytes`).
pub(crate) const fn int_size(n: PNode, ptr_bytes: u64) -> Option<u64> {
    Some(match n {
        PNode::Int(IntTy::I8) | PNode::Uint(UintTy::U8) | PNode::Bool => 1,
        PNode::Int(IntTy::I16) | PNode::Uint(UintTy::U16) => 2,
        PNode::Int(IntTy::I32) | PNode::Uint(UintTy::U32) | PNode::Char => 4,
        PNode::Int(IntTy::I64) | PNode::Uint(UintTy::U64) => 8,
        PNode::Int(IntTy::Isize) | PNode::Uint(UintTy::Usize) => ptr_bytes,
        PNode::Int(IntTy::I128) | PNode::Uint(UintTy::U128) => 16,
        PNode::Int(IntTy::Bits(w)) | PNode::Uint(UintTy::Bits(w)) if w.get() > 128 => return None,
        PNode::Int(IntTy::Bits(w)) => Cast::<u8, u64>::widen(IntTy::Bits(w).storage_bytes(64)),
        PNode::Uint(UintTy::Bits(w)) => Cast::<u8, u64>::widen(UintTy::Bits(w).storage_bytes(64)),
        PNode::Float(_) | PNode::Str | PNode::Never | PNode::Tuple(_) | PNode::Record(..)
        | PNode::Union(_) | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Array(..)
        | PNode::Slice(_) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..)
        | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(_)
        | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
        | PNode::ConstValue { .. } | PNode::ConstParam(_) | PNode::Dynamic(_) | PNode::ExTrait(..)
        | PNode::ExProj { .. } | PNode::ExAuto(_) | PNode::Foreign(_) => return None,
    })
}

/// Match blaze-build's MAX_TAIL_DEPTH for struct, tuple and record tails.
const TAIL_DEPTH: usize = 1024;

/// Whether a pointer to `pointee` is wide (pointer and metadata: slice length or vtable): a
/// slice, `str`, trait object (`dyn Trait`), or a struct, tuple or record ending in one.
/// Foreign tails are thin. A safe borrow still needs a layout, so an unknown
/// foreign extent is refused by the layout provider instead of assuming zero.
pub fn is_unsized<W: LayoutFacts>(world: &W, g: &mut PortableTys<'_>, pointee: PTy, scratch: Alloc<'_>) -> Result<bool, Refusal<'static>> {
    Ok(wide_tail(world, g, pointee, scratch)?.is_some())
}

/// Keep pointer width and the type that interprets metadata in agreement.
pub(crate) fn wide_tail<W: LayoutFacts>(world: &W, g: &mut PortableTys<'_>, pointee: PTy, scratch: Alloc<'_>) -> Result<Option<PTy>, Refusal<'static>> {
    let mut t = pointee;
    for _ in 0..TAIL_DEPTH {
        match g.view().get(t).copied().ok_or_else(bad)? {
            PNode::Slice(_) | PNode::Str | PNode::Dynamic(_) => return Ok(Some(t)),
            PNode::Tuple(l) | PNode::Record(_, l) => {
                let Some(&last) = type_list(g.view(), l).ok_or_else(bad)?.last() else { return Ok(None) };
                t = last;
            }
            PNode::Adt(key, args) => {
                let Some(adt) = world.adt(key) else { return Err(Refusal::Missing { what: "ADT definition", item: key }) };
                if adt.kind != blaze_typeck::AdtKind::Struct {
                    return Ok(None);
                }
                let Some(v) = adt.variants.first() else { return Ok(None) };
                if v.fields.len == 0 {
                    return Ok(None);
                }
                let last = v.fields.start.checked_add(v.fields.len - 1).ok_or(NO_ROW)?;
                t = field_ty(key, &adt, last, args, g, scratch, world)?;
            }
            PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)
            | PNode::Never | PNode::Union(..) | PNode::Ref(..) | PNode::OutRef(..) | PNode::Ptr(..)
            | PNode::Array(..) | PNode::Pat(..) | PNode::FnDef(..) | PNode::FnPtr(..)
            | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..)
            | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
            | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::ExTrait(..)
            | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => return Ok(None),
        }
    }
    Err(Refusal::Unsupported { what: "a type tail nested past the evaluator's depth bound" })
}

fn bad() -> Refusal<'static> {
    Refusal::Malformed { what: "a type past the ground table" }
}

/// Extract retryable owner and projection facts from build errors. BuildError's
/// CoroutineRecipe variant depends on a feature of blaze-build, so query only
/// the stable facts used by CTFE, independent of workspace feature unification.
pub(crate) fn ground_refusal(
    error: &blaze_build::BuildError,
    field_site: Option<(ItemKey, u32, blaze_typeck::Name)>,
    otherwise: Refusal<'static>,
) -> Refusal<'static> {
    use blaze_build::BuildError;
    if let BuildError::OpaqueOwnerUnchecked { owner, .. } = *error {
        return Refusal::Missing { what: "opaque defining body", item: owner };
    }
    if let BuildError::ClosureOwnerUnchecked { owner, .. } = *error {
        return Refusal::Missing { what: "closure facts", item: owner };
    }
    if let BuildError::CoroutineOwnerUnchecked { owner, .. } = *error {
        return Refusal::Missing { what: "coroutine facts", item: owner };
    }
    let projection = if let BuildError::Projection { trait_, name } = *error {
        Some((trait_, name))
    } else {
        None
    };
    if let Some((adt, field, name)) = field_site {
        Refusal::FieldGround { adt, field, name, projection }
    } else if let Some((trait_, name)) = projection {
        Refusal::Projection { trait_, name }
    } else {
        otherwise
    }
}

/// The ground type of field `field` (its row in `adt.fields`) of ADT `key` (`adt`) at `args`;
/// a type with no ground form is refused naming the field ([`Refusal::FieldGround`]).
pub(crate) fn field_ty(key: ItemKey, adt: &Adt<'_>, field: u32, args: List, ground: &mut PortableTys<'_>, scratch: Alloc<'_>, facts: &dyn LayoutFacts) -> Result<PTy, Refusal<'static>> {
    let f = adt.fields.get(crate::host_index(field)).ok_or(Refusal::Malformed { what: "a field past its ADT" })?;
    // Grounding can move the type table that owns the argument list.
    let source = type_list(ground.view(), args).ok_or_else(bad)?;
    let args = with alloc = scratch { Vec::try_from_slice(source) }
        .map_err(crate::machine::scratch_failure)?;
    let result = blaze_build::ground(adt.types, f.ty, args.as_slice(), ground, scratch, facts);
    args.drop_with(scratch);
    result.map_err(|e| ground_refusal(&e, Some((key, field, f.name)), NO_ROW))
}

#[cfg(test)]
mod field_ground_tests;

#[cfg(test)]
#[test]
fn integer_storage_rejects_widths_above_128_bits() {
    let w = core::num::NonZeroU8::MAX;
    let target = TargetLayout::new(PtrBytes::B8);
    assert_eq!(int_size_for_layout(PNode::Int(IntTy::Bits(w)), target), None);
    assert_eq!(int_size_for_layout(PNode::Uint(UintTy::Bits(w)), target), None);
}

#[cfg(test)]
#[test]
fn target_width_agrees_across_layout_memory_predicates_and_records() -> Result<(), Refusal<'static>> {
    use blaze_build::{InstanceKey, layout::LayoutArch};
    use blaze_ids::ContentId;
    use crate::RecordKey;
    use crate::const_requires::RequiresPredicate;
    use crate::mem::{Memory, Origin, Pointer, Scalar};

    let alloc = blaze_own::testing::heap().alloc();
    let key = InstanceKey(ContentId([9; 32]));
    let wide = TargetLayout::new(PtrBytes::B8);
    assert_eq!(Layouts::with_ptr_bytes_in(0, alloc).target_layout(), None);
    let invalid = RequiresPredicate { item: ItemKey(0), alloc, ptr_bytes: 0, arch: LayoutArch::Other };
    assert_eq!(invalid.target_layout(), None);
    assert_eq!(Memory::new_in(8, alloc).target_layout(), wide);
    assert_eq!(RecordKey::of(key), RecordKey::for_target_layout(key, wide));
    for (width, bytes, wrong_size) in [(PtrBytes::B4, 4, 8), (PtrBytes::B8, 8, 4)] {
        let target = TargetLayout::new(width);
        let layouts = Layouts::with_ptr_bytes_in(bytes, alloc);
        assert_eq!(layouts.target_layout(), Some(target));
        let rule = RequiresPredicate { item: ItemKey(0), alloc, ptr_bytes: 0, arch: LayoutArch::Other }
            .with_target_layout(target);
        assert_eq!(rule.target_layout(), Some(target));
        assert_eq!(rule.ptr_bytes, bytes);
        assert_eq!(rule.arch, LayoutArch::Other);

        let size = u64::from(bytes);
        assert_eq!(int_size_for_layout(PNode::Int(IntTy::Isize), target), Some(size));
        assert_eq!(int_size_for_layout(PNode::Uint(UintTy::Usize), target), Some(size));
        assert_eq!(int_size_for_layout(PNode::Uint(UintTy::U64), target), Some(8));
        assert_eq!(int_size_for_layout(PNode::Str, target), None);
        assert_eq!(RecordKey::for_target_layout(key, target), RecordKey::for_ptr_bytes(key, size));

        let mut mem = Memory::new_for_layout_in(8, target, alloc);
        assert_eq!(mem.target_layout(), target);
        let ptr = Pointer { alloc: mem.allocate(8, 3, true, Origin::Local)?, offset: 0 };
        let value = Scalar::Ptr(ptr.at(7));
        mem.write(ptr, size, value)?;
        assert_eq!(mem.read(ptr, size), Ok(value));
        assert_eq!(mem.write(ptr, wrong_size, value), Err(Refusal::PointerAsInt));
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn niche_interval_wraps_at_the_target_word() {
    let mask = u128::from(u32::MAX);
    let tag = Tag {
        at: Some((0, 4)),
        decode: Decode::Niche { untagged: 0, first: 1, span: 1, start: mask, mask },
    };
    assert_eq!(tag.variant(mask, &[]), Ok(1));
    assert_eq!(tag.variant(0, &[]), Ok(2));
    assert_eq!(tag.variant(1, &[]), Ok(0));
    assert_eq!(tag.ptr_variant(), None);
}

#[cfg(test)]
#[test]
fn null_niche_uses_one_target_word() -> Result<(), alloc::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    let mut world = crate::fixture::World::new();
    let key = world.enum_("Option", None, &[("None", &[], None), ("Some", &["&u8"], None)]);
    world.assert_build();
    let mut ground = PortableTys::new_in(alloc);
    let type_error = |e: blaze_typeck::CheckError| alloc::format!("{e:?}");
    let ty = ground.intern(PNode::Adt(key, List::EMPTY)).map_err(type_error)?;
    let mut cx = LayoutCx { ground: &mut ground, facts: &world, scratch: alloc };
    for (bytes, high_word_variant) in [(4, 0), (8, 1)] {
        let mut layouts = Layouts::with_ptr_bytes_in(bytes, alloc);
        let size = u64::from(bytes);
        let tag = Layout::tag(&mut layouts, ty, &mut cx).map_err(|e| alloc::format!("{e:?}"))?;
        assert_eq!(tag.at, Some((0, size)));
        assert_eq!(tag.ptr_variant(), Some(1));
        assert_eq!(tag.variant(0, &[]), Ok(0));
        assert_eq!(tag.variant(1u128 << 32, &[]), Ok(high_word_variant));
        let write = Layout::tag_write(&mut layouts, ty, 0, &mut cx).map_err(|e| alloc::format!("{e:?}"))?;
        assert_eq!(write, Some(TagWrite { offset: 0, size, value: 0 }));
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn wasm32_validity_and_slice_metadata_respect_target_bounds() -> Result<(), alloc::string::String> {
    use blaze_build::intrinsics::validity::Check;
    let alloc = blaze_own::testing::heap().alloc();
    let world = crate::fixture::World::new();
    let mut layouts = Layouts::with_ptr_bytes_in(4, alloc);
    let mut ground = PortableTys::new_in(alloc);
    let type_error = |e: blaze_typeck::CheckError| alloc::format!("{e:?}");
    let byte = ground.intern(PNode::Uint(UintTy::U8)).map_err(type_error)?;
    let huge = ground.array_n(byte, 1u64 << 31).map_err(type_error)?;
    let unit = ground.intern_list(&[]).map_err(type_error)?;
    let unit = ground.intern(PNode::Tuple(unit)).map_err(type_error)?;
    let max_array = ground.array_n(unit, u64::from(u32::MAX)).map_err(type_error)?;
    let invalid_array = ground.array_n(unit, 1u64 << 32).map_err(type_error)?;
    let slice = ground.intern(PNode::Slice(unit)).map_err(type_error)?;
    let mut cx = LayoutCx { ground: &mut ground, facts: &world, scratch: alloc };
    assert!(matches!(layouts.permits(Check::Inhabited, huge, &mut cx), Err(Stop::Refused(Refusal::Unsupported { .. }))));
    assert_eq!(layouts.size_align(max_array, &mut cx).map_err(|e| alloc::format!("{e:?}"))?, (0, 0));
    assert!(matches!(layouts.size_align(invalid_array, &mut cx), Err(Stop::Refused(Refusal::Malformed { .. }))));
    assert_eq!(layouts.slice_size(slice, u64::from(u32::MAX), &mut cx).map_err(|e| alloc::format!("{e:?}"))?, Some(0));
    assert_eq!(layouts.slice_size(slice, 1u64 << 32, &mut cx).map_err(|e| alloc::format!("{e:?}"))?, None);
    Ok(())
}
