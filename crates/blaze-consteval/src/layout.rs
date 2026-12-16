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
use blaze_own::{Alloc, Vec};
use blaze_typeck::{Adt, IntTy, ItemKey, List, PNode, PTy, PortableTys, UintTy};

use crate::error::Refusal;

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
        L::Ground(ref error) => match *error {
            blaze_build::BuildError::OpaqueOwnerUnchecked { owner, .. } => Refusal::Missing { what: "opaque defining body", item: owner },
            blaze_build::BuildError::ClosureOwnerUnchecked { owner, .. } => Refusal::Missing { what: "closure facts", item: owner },
            blaze_build::BuildError::CoroutineOwnerUnchecked { owner, .. } => Refusal::Missing { what: "coroutine facts", item: owner },
            _ => match projection_of(error) {
                Some((trait_, name)) => Refusal::Projection { trait_, name },
                None => Refusal::Unsupported { what: "a field type with no ground form" },
            },
        },
        L::FieldGround { adt, field, name, ref error } => match *error {
            blaze_build::BuildError::OpaqueOwnerUnchecked { owner, .. } => Refusal::Missing { what: "opaque defining body", item: owner },
            blaze_build::BuildError::ClosureOwnerUnchecked { owner, .. } => Refusal::Missing { what: "closure facts", item: owner },
            blaze_build::BuildError::CoroutineOwnerUnchecked { owner, .. } => Refusal::Missing { what: "coroutine facts", item: owner },
            _ => Refusal::FieldGround { adt, field, name, projection: projection_of(error) },
        },
        L::NoSize(item) => Refusal::NoSize { item },
    })
}

const NO_ROW: Refusal<'static> = Refusal::Malformed { what: "a layout row its type does not have" };

impl<A: Allocator + Clone> Layout for Layouts<A> {
    fn ptr_bytes(&self) -> u64 {
        u64::from(Layouts::ptr_bytes(self))
    }

    fn size_align(&mut self, ty: PTy, cx: &mut LayoutCx<'_, '_>) -> Result<(u64, u8), Stop> {
        let id = self.of(ty, cx).map_err(|e| stop(&e))?;
        let l = self.get(id);
        if l.tail != blaze_build::layout::Tail::Sized {
            return Err(Stop::Refused(Refusal::Unsupported { what: "a value of an unsized type" }));
        }
        Ok((l.size, l.align))
    }

    fn slice_size(&mut self, ty: PTy, len: u64, cx: &mut LayoutCx<'_, '_>) -> Result<Option<u64>, Stop> {
        let id = self.of(ty, cx).map_err(|e| stop(&e))?;
        if !matches!(self.get(id).tail, blaze_build::layout::Tail::Slice { .. }) {
            return Err(Refusal::Malformed { what: "length metadata without a slice or str tail" }.into());
        }
        Ok(self.size_of_val(id, len))
    }

    fn dyn_size(&mut self, ty: PTy, concrete: (u64, u8), cx: &mut LayoutCx<'_, '_>) -> Result<Option<u64>, Stop> {
        let id = self.of(ty, cx).map_err(|e| stop(&e))?;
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
        Ok(extent.map(|(size, _)| size).filter(|&size| size <= blaze_build::layout::MAX_SIZE))
    }

    fn place_align(&mut self, ty: PTy, cx: &mut LayoutCx<'_, '_>) -> Result<u8, Stop> {
        let id = self.of(ty, cx).map_err(|e| stop(&e))?;
        Ok(self.get(id).align)
    }

    fn field_offset(&mut self, ty: PTy, variant: u32, field: u32, cx: &mut LayoutCx<'_, '_>) -> Result<u64, Stop> {
        let id = self.of(ty, cx).map_err(|e| stop(&e))?;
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
        let id = self.of(ty, cx).map_err(|e| stop(&e))?;
        if self.is_tbi_ptr_variant(id, variant) {
            // Writing the top byte of a pointer would erase its relocation.
            return Err(Refusal::Unsupported { what: "constructing a packed tagged-pointer enum payload in const evaluation" }.into());
        }
        Ok(Layouts::tag_write(self, id, variant).map(|w| TagWrite { offset: w.offset, size: w.scalar.prim.size(), value: w.value }))
    }

    fn interior_mut(&mut self, ty: PTy, cx: &mut LayoutCx<'_, '_>) -> Result<bool, Stop> {
        Layouts::interior_mut(self, ty, cx).map_err(|e| stop(&e))
    }

    fn permits(&mut self, check: blaze_build::intrinsics::validity::Check, ty: PTy, cx: &mut LayoutCx<'_, '_>) -> Result<bool, Stop> {
        blaze_build::intrinsics::validity::permits(check, ty, self, cx).map_err(|e| stop(&e))
    }

    fn tag(&mut self, ty: PTy, cx: &mut LayoutCx<'_, '_>) -> Result<Tag, Stop> {
        use blaze_build::layout::{TagEncoding, Variants};
        let id = self.of(ty, cx).map_err(|e| stop(&e))?;
        Ok(match self.get(id).variants {
            Variants::Single { index } => Tag { at: None, decode: Decode::Single(index) },
            Variants::Multiple { tag, tag_offset, encoding, count, .. } => {
                let mask = blaze_build::layout::mask(tag.prim.bits());
                let decode = match encoding {
                    TagEncoding::Direct => Decode::Direct { mask },
                    TagEncoding::Niche { untagged, first, last, start } => Decode::Niche { untagged, first, last, start, mask },
                    TagEncoding::TbiTopByte => Decode::TbiTopByte { count },
                };
                Tag { at: Some((tag_offset, tag.prim.size())), decode }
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
                discrs.iter().position(|&d| (d as u128) & mask == bits & mask).map(|v| v as u32).ok_or(Refusal::InvalidTag { bits })
            }
            Decode::Niche { untagged, first, last, start, mask } => {
                let rel = bits.wrapping_sub(start) & mask;
                Ok(if rel <= u128::from(last - first) { first + rel as u32 } else { untagged })
            }
            Decode::TbiTopByte { count } => {
                let v = ((bits as u64) >> blaze_build::layout::TBI_TAG_SHIFT) as u32;
                (v < count).then_some(v).ok_or(Refusal::InvalidTag { bits })
            }
        }
    }

    /// Whether the variant tag is packed into the top byte of a 64-bit pointer word.
    pub fn is_tbi(&self) -> bool {
        matches!(self.decode, Decode::TbiTopByte { .. })
    }

    /// The variant when the tag slot holds a non-null pointer with provenance (only a single
    /// variant or a null-pointer niche `start == 0 && first == last` is certain without knowing
    /// the address).
    pub fn ptr_variant(&self) -> Option<u32> {
        match self.decode {
            Decode::Single(v) => Some(v),
            Decode::Niche { untagged, first, last, start: 0, .. } if first == last => Some(untagged),
            _ => None,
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
    /// Variants `first..=last` other than `untagged` are `start + (v - first)`; any other
    /// value is `untagged`.
    Niche { untagged: u32, first: u32, last: u32, start: u128, mask: u128 },
    /// The top byte encodes the variant index independently of the payload address.
    TbiTopByte { count: u32 },
}

/// The size in bytes of an integer type (`isize`/`usize`: `ptr_bytes`).
pub(crate) fn int_size(n: PNode, ptr_bytes: u64) -> Option<u64> {
    Some(match n {
        PNode::Int(IntTy::I8) | PNode::Uint(UintTy::U8) | PNode::Bool => 1,
        PNode::Int(IntTy::I16) | PNode::Uint(UintTy::U16) => 2,
        PNode::Int(IntTy::I32) | PNode::Uint(UintTy::U32) | PNode::Char => 4,
        PNode::Int(IntTy::I64) | PNode::Uint(UintTy::U64) => 8,
        PNode::Int(IntTy::Isize) | PNode::Uint(UintTy::Usize) => ptr_bytes,
        PNode::Int(IntTy::I128) | PNode::Uint(UintTy::U128) => 16,
        PNode::Int(IntTy::Bits(w)) => u64::from(IntTy::Bits(w).storage_bytes(64)),
        PNode::Uint(UintTy::Bits(w)) => u64::from(UintTy::Bits(w).storage_bytes(64)),
        _ => return None,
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
        match g.view().node(t).map_err(|_| bad())? {
            PNode::Slice(_) | PNode::Str | PNode::Dynamic(_) => return Ok(Some(t)),
            PNode::Tuple(l) | PNode::Record(_, l) => {
                let view = g.view();
                let Some(&last) = view.list(l).map_err(|_| bad())?.last() else { return Ok(None) };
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
                t = field_ty(key, &adt, v.fields.start + v.fields.len - 1, args, g, scratch, world)?;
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

/// The `(trait, associated type)` of a grounding refusal that is a projection no impl
/// answered; `None` for any other.
fn projection_of(error: &blaze_build::BuildError) -> Option<(ItemKey, blaze_typeck::Name)> {
    match *error {
        blaze_build::BuildError::Projection { trait_, name } => Some((trait_, name)),
        _ => None,
    }
}

/// The ground type of field `field` (its row in `adt.fields`) of ADT `key` (`adt`) at `args`;
/// a type with no ground form is refused naming the field ([`Refusal::FieldGround`]).
pub(crate) fn field_ty(key: ItemKey, adt: &Adt<'_>, field: u32, args: List, ground: &mut PortableTys<'_>, scratch: Alloc<'_>, facts: &dyn LayoutFacts) -> Result<PTy, Refusal<'static>> {
    let f = adt.fields.get(field as usize).ok_or(Refusal::Malformed { what: "a field past its ADT" })?;
    let mut a: Vec<PTy, Alloc<'_>> = Vec::new_in(scratch);
    a.extend_from_slice(ground.view().list(args).map_err(|_| bad())?);
    blaze_build::ground(adt.types, f.ty, &a, ground, scratch, facts).map_err(|e| match e {
        blaze_build::BuildError::OpaqueOwnerUnchecked { owner, .. } => Refusal::Missing { what: "opaque defining body", item: owner },
        blaze_build::BuildError::ClosureOwnerUnchecked { owner, .. } => Refusal::Missing { what: "closure facts", item: owner },
        blaze_build::BuildError::CoroutineOwnerUnchecked { owner, .. } => Refusal::Missing { what: "coroutine facts", item: owner },
        _ => Refusal::FieldGround { adt: key, field, name: f.name, projection: projection_of(&e) },
    })
}

#[cfg(test)]
mod field_ground_tests;
