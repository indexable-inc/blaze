//! Session-local shape interning. The caller supplies *all* arguments in declaration
//! order and a proof about the body, independently of layout. Hashes only select
//! buckets. Neither a layout digest nor a matching signature proves body equality.
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::alloc::Allocator;
use core::hash::{Hash, Hasher};

use blaze_own::{Erased, cap::Vec};
use crate::guarded::scratch;
use blaze_typeck::{ItemKey, StableHasher};

use crate::compiled_world::{TableView, WorldFnId};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TargetAbi {
    AppleArm64,
    Aapcs64,
    SysV64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Metadata {
    Thin,
    /// Code pointers cannot supply the top-byte tags available on some data pointers.
    Function,
    Length,
    Vtable,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Scalar {
    Bool,
    Char,
    Integer { bytes: u8, signed: bool },
    Float(u8),
    Vector(u8),
    Pointer { nonnull: bool },
}

impl Scalar {
    fn bytes(self) -> Option<u64> {
        match self {
            Self::Bool => Some(1),
            Self::Char => Some(4),
            Self::Integer { bytes: n @ (1 | 2 | 4 | 8 | 16), .. }
            | Self::Float(n @ (2 | 4 | 8 | 16))
            | Self::Vector(n @ (8 | 16)) => Some(u64::from(n)),
            Self::Pointer { .. } => Some(8),
            Self::Integer { .. } | Self::Float(..) | Self::Vector(..) => None,
        }
    }
}

/// Flattened, disjoint leaves in physical order. Retain source field numbers
/// as well, since repr(Rust) can permute fields with identical machine types.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Field {
    pub index: u32,
    pub offset: u64,
    pub scalar: Scalar,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Niche {
    pub offset: u64,
    /// First encoded scalar value, wrapping at the field width.
    pub start: u128,
    pub first_variant: u32,
    pub last_variant: u32,
    pub untagged_variant: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Eightbyte {
    Empty,
    Integer,
    Sse,
    SseUp,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Passing {
    Ignore,
    Scalar(Scalar),
    Homogeneous { member: Scalar, count: u8 },
    Words(u8),
    Eightbytes([Eightbyte; 2]),
    Indirect,
    Memory,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AbiClass<'a> {
    Zst { align: u64 },
    Scalar(Scalar),
    /// Raw pointers allow null. References, NonNull, Box and function pointers
    /// require non-null data. Owning pointers also need an independent drop proof.
    Pointer { nonnull: bool, metadata: Metadata },
    Aggregate { size: u64, align: u64, fields: &'a [Field], niche: Option<Niche> },
}

// Bootstrap projects an individual argument through this public name.
pub use AbiClass as Layout;

/// Exact Rust calling convention for a sized value. Equality alone says
/// nothing about field accesses, enum encodings, drop glue or body identity.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct VerifiedAbiProjection {
    target: TargetAbi,
    abi: RustAbi,
}

// The legacy ground classifier has no target argument. Share the verification
// there without inventing a target or exposing a target-independent key.
#[derive(Clone, Copy, PartialEq, Eq)]
struct RustAbi {
    pass: crate::abi::Pass,
    size: u64,
    align: u64,
    tail: crate::layout::Tail,
    uninhabited: bool,
    niche: Option<crate::layout::Niche>,
    niche_scalar: bool,
    variants: crate::layout::Variants,
    scalar: Option<crate::layout::Scalar>,
    pair: Option<(crate::layout::Scalar, crate::layout::Scalar)>,
    class: Option<AbiClass<'static>>,
    metadata: Option<Metadata>,
}

/// Equality of these proofs authorizes reuse only for the masked observation
/// in the proof. It cannot authorize replacing a call signature.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct NarrowZeroExtProof {
    observed_bits: u128,
    normalized: VerifiedAbiProjection,
}

impl VerifiedAbiProjection {
    pub fn of<A: Allocator + Copy>(
        target: TargetAbi,
        id: crate::layout::LayoutId,
        layouts: &crate::layout::Layouts<A>,
        ground: blaze_typeck::PTys<'_>,
    ) -> Result<Option<Self>, crate::BuildError> {
        let layout = layouts.try_get(id).ok_or(crate::BuildError::Malformed {
            what: "ABI projection layout ID past the layout table",
        })?;
        use crate::layout::LayoutArch;
        let (arch, ptr_bytes) = match target {
            TargetAbi::AppleArm64 | TargetAbi::Aapcs64 => (LayoutArch::Aarch64, 8),
            TargetAbi::SysV64 => (LayoutArch::X86_64, 8),
        };
        if layouts.arch() != arch || layouts.ptr_bytes() != ptr_bytes {
            return Ok(None);
        }
        let base = ground.get(layout.call_ty).copied().ok_or(crate::BuildError::Malformed {
            what: "ABI projection call type past the ground table",
        })?;
        if !layouts.matches_call_type(layout, base) {
            return Err(crate::BuildError::Malformed { what: "ABI projection call type disagrees with layout" });
        }
        Ok(Self::verify(layout, ground, base)?.map(|abi| Self { target, abi }))
    }

    // Only compare rows within this table. The target tag never escapes
    // this comparison. A generic table cannot establish a target ABI.
    fn local<A: Allocator + Copy>(
        id: crate::layout::LayoutId,
        layouts: &crate::layout::Layouts<A>,
        ground: blaze_typeck::PTys<'_>,
    ) -> Result<Option<Self>, crate::BuildError> {
        use crate::layout::LayoutArch;
        let target = match layouts.arch() {
            LayoutArch::Aarch64 => TargetAbi::Aapcs64,
            LayoutArch::X86_64 => TargetAbi::SysV64,
            LayoutArch::Other => return Ok(None),
        };
        Self::of(target, id, layouts, ground)
    }

    fn verify(
        layout: &crate::layout::Layout,
        ground: blaze_typeck::PTys<'_>,
        base: blaze_typeck::PNode,
    ) -> Result<Option<RustAbi>, crate::BuildError> {
        use crate::abi::Pass;
        use crate::layout::{LayoutError, Prim, Tail, Variants};
        let invalid = || crate::BuildError::Malformed { what: "invalid layout in ABI projection" };
        let align = 1u64.checked_shl(u32::from(layout.align)).ok_or_else(invalid)?;
        if layout.tail != Tail::Sized {
            return Ok(None);
        }
        if layout.size % align != 0 {
            return Err(invalid());
        }
        if let Some(niche) = layout.niche {
            let width = niche.scalar.prim.size();
            if !matches!(width, 1 | 2 | 4 | 8 | 16)
                || niche.offset.checked_add(width).ok_or_else(invalid)? > layout.size
                || niche.available(crate::layout::DEFAULT_PTR_BYTES) == 0
            {
                return Err(invalid());
            }
        }
        let pass = layout.rust_pass(ground)
            .map_err(|why| crate::shims::layout_error(LayoutError { ty: layout.ty, why }))?;
        // The arena offset is not encoding identity. A transparent wrapper
        // inheriting a niche scalar lacks the inner tag map, so decline it.
        let variants = match layout.variants {
            Variants::Single { .. } if layout.niche_scalar => return Ok(None),
            Variants::Single { index } => Variants::Single { index },
            Variants::Multiple { tag, tag_offset, encoding, count, .. } =>
                Variants::Multiple { tag, tag_offset, encoding, count, first: 0 },
        };
        let (class, metadata) = match pass {
            Pass::Ignore => (Some(AbiClass::Zst { align }), None),
            Pass::Ref => (None, None),
            Pass::Scalar { ty, .. } => {
                let scalar = layout.scalar.ok_or_else(invalid)?;
                if scalar.prim.size() != layout.size || !matches!(layout.size, 1 | 2 | 4 | 8 | 16)
                    || (scalar.prim == Prim::Ptr && ty != blaze_lir::Ty::PTR)
                {
                    return Ok(None);
                }
                // Only single-field niche payloads inherit a call type. Ground
                // IDs are table-local, so read provenance from the row itself.
                let metadata = if scalar.prim != Prim::Ptr {
                    None
                } else if layout.niche_scalar && layout.call_ty == layout.ty {
                    return Ok(None);
                } else if layout.fn_ptr {
                    Some(Metadata::Function)
                } else {
                    Some(Metadata::Thin)
                };
                (AbiClass::scalar_class(scalar, metadata, base), metadata)
            }
            Pass::Wide { .. } => {
                let (data, meta) = layout.pair.ok_or_else(invalid)?;
                if layout.size != 16 || data.prim != Prim::Ptr || align != 8
                    || meta.valid != crate::layout::WrappingRange::full(64)
                {
                    return Ok(None);
                }
                let metadata = match meta.prim {
                    Prim::Ptr => Metadata::Vtable,
                    Prim::Int { bytes: 8, signed: false } => Metadata::Length,
                    Prim::Int { .. } | Prim::F16 | Prim::F32 | Prim::F64 | Prim::F128 => return Ok(None),
                };
                (AbiClass::scalar_class(data, Some(metadata), base), Some(metadata))
            }
            Pass::Memory { .. } | Pass::Words { .. } | Pass::Hfa { .. } => return Ok(None),
        };
        Ok(Some(RustAbi {
            pass, size: layout.size, align, tail: layout.tail, uninhabited: layout.uninhabited,
            niche: layout.niche, niche_scalar: layout.niche_scalar, variants,
            scalar: layout.scalar, pair: layout.pair, class, metadata,
        }))
    }

    pub fn target(&self) -> TargetAbi { self.target }
    pub fn pass(&self) -> crate::abi::Pass { self.abi.pass }
    pub fn class(&self) -> Option<AbiClass<'static>> { self.abi.class }
    pub fn metadata(&self) -> Option<Metadata> { self.abi.metadata }
    pub fn size(&self) -> u64 { self.abi.size }
    pub fn align(&self) -> u64 { self.abi.align }
    pub fn tail(&self) -> crate::layout::Tail { self.abi.tail }
    pub fn uninhabited(&self) -> bool { self.abi.uninhabited }
    pub fn niche(&self) -> Option<crate::layout::Niche> { self.abi.niche }
    pub fn niche_scalar(&self) -> bool { self.abi.niche_scalar }

    /// None and Zext agree precisely on the low bits of an unsigned narrow
    /// register. Bind both the observation and the source ABI to the proof.
    pub fn narrow_zero_ext(&self, observed_bits: u128) -> Option<NarrowZeroExtProof> {
        use crate::abi::Pass;
        use blaze_lir::{Ty, func::Ext};
        let Pass::Scalar { ty, ext: Ext::None | Ext::Zext, agg: false } = self.pass() else {
            return None;
        };
        if !matches!(ty, Ty::I8 | Ty::I16) || self.niche_scalar() || self.uninhabited()
            || !matches!(self.class(), Some(AbiClass::Scalar(Scalar::Integer { signed: false, .. })))
            || observed_bits > crate::layout::mask(self.abi.scalar?.prim.bits())
        {
            return None;
        }
        let mut normalized = *self;
        normalized.abi.pass = Pass::Scalar { ty, ext: Ext::Zext, agg: false };
        Some(NarrowZeroExtProof { observed_bits, normalized })
    }
}

impl AbiClass<'_> {
    /// Keep the aggregate constructor (hence its repr and field declarations)
    /// intact. Only replace direct data-pointer arguments. A projection can
    /// change a field even if size and alignment are unchanged, so compare
    /// every instantiated field as well as the actual target layout.
    pub fn aggregate_representative<A: Allocator + Copy>(
        ty: blaze_typeck::PTy,
        layouts: &mut crate::layout::Layouts<A>,
        cx: &mut crate::layout::LayoutCx<'_, '_>,
    ) -> Result<Option<blaze_typeck::PTy>, crate::BuildError> {
        use blaze_typeck::{List, PNode};
        let node = cx.ground.view().node(ty).map_err(crate::BuildError::Erasure)?;
        let (PNode::Adt(_, args) | PNode::Tuple(args)) = node else { return Ok(None) };
        if args.len == 0 || args.len > 64 || layouts.ptr_bytes() != 8 {
            return Ok(None);
        }
        if let Some(rep) = pointer_wrapper(ty, layouts, cx)? {
            return Ok(Some(rep));
        }
        if let PNode::Adt(owner, _) = node {
            // Do not instantiate a projected field at a synthetic argument.
            // Its trait bounds may hold only for the original substitution.
            let adt = cx.facts.adt(owner).ok_or(crate::BuildError::NoAdt { adt: owner })?;
            if adt.fields.len() > 64 {
                return Ok(None);
            }
            for field in adt.fields {
                let field = adt.types.node(field.ty).map_err(crate::BuildError::Erasure)?;
                if !matches!(field, PNode::Param(_) | PNode::Bool | PNode::Char
                    | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_))
                {
                    let (PNode::Ptr(_, inner) | PNode::Ref(_, inner)) = field else { return Ok(None) };
                    if !matches!(adt.types.node(inner).map_err(crate::BuildError::Erasure)?, PNode::Param(_)) {
                        return Ok(None);
                    }
                }
            }
        }
        let alloc = layouts.alloc();
        let erased = Erased::new(alloc);
        let mut parts = with alloc = erased.handle() {
            scratch(Vec::from_slice(cx.ground.view().list(args).map_err(crate::BuildError::Erasure)?), erased.handle())
        };
        let mut pointers = 0;
        for part in parts.iter_mut() {
            let arg = cx.ground.view().node(*part).map_err(crate::BuildError::Erasure)?;
            if let Some(wrapper) = pointer_wrapper(*part, layouts, cx)? {
                *part = wrapper;
                pointers += 1;
                continue;
            }
            let (PNode::Ptr(m, inner) | PNode::Ref(m, inner)) = arg else { continue };
            if !erasable_pointee(cx.ground.view().node(inner).map_err(crate::BuildError::Erasure)?) {
                continue;
            }
            let id = layouts.of(*part, cx).map_err(crate::shims::layout_error)?;
            if !matches!(Self::local_class(id, layouts, cx.ground.view())?,
                Some(Self::Pointer { metadata: Metadata::Thin, .. }))
            {
                return Ok(None);
            }
            let unit = cx.ground.intern(PNode::Tuple(List::EMPTY)).map_err(crate::BuildError::Erasure)?;
            let erased = if matches!(arg, PNode::Ptr(..)) { PNode::Ptr(m, unit) } else { PNode::Ref(m, unit) };
            *part = cx.ground.intern(erased).map_err(crate::BuildError::Erasure)?;
            pointers += 1;
        }
        if pointers == 0 {
            return Ok(None);
        }
        let list = cx.ground.intern_list(&parts).map_err(crate::BuildError::Erasure)?;
        let normalized = if let PNode::Adt(owner, _) = node {
            PNode::Adt(owner, list)
        } else {
            PNode::Tuple(list)
        };
        let rep = cx.ground.intern(normalized).map_err(crate::BuildError::Erasure)?;
        let a = layouts.of(ty, cx).map_err(crate::shims::layout_error)?;
        let b = layouts.of(rep, cx).map_err(crate::shims::layout_error)?;
        let project = |id| VerifiedAbiProjection::local(id, layouts, cx.ground.view());
        let (Some(left), Some(right)) = (project(a)?, project(b)?) else { return Ok(None) };
        if left != right || !same_layout(layouts, a, b) {
            return Ok(None);
        }
        let mut left = scratch(Vec::new(), erased.handle());
        let mut right = scratch(Vec::new(), erased.handle());
        with alloc = erased.handle() {
            layouts.field_types(ty, cx, &mut left).map_err(crate::shims::layout_error)?;
            layouts.field_types(rep, cx, &mut right).map_err(crate::shims::layout_error)?;
        }
        if left.len() != right.len() || left.len() > 64 {
            return Ok(None);
        }
        for (&x, &y) in left.iter().zip(right.iter()) {
            if x == y {
                continue;
            }
            let types = cx.ground.view();
            let first = types.node(x).map_err(crate::BuildError::Erasure)?;
            let second = types.node(y).map_err(crate::BuildError::Erasure)?;
            if matches!((first, second), (PNode::Adt(k, _), PNode::Adt(l, _)) if k == l)
                && same_pointer_wrapper(x, y, layouts, cx)?
            {
                continue;
            }
            if !matches!((first, second),
                (PNode::Ptr(m, _), PNode::Ptr(n, _)) | (PNode::Ref(m, _), PNode::Ref(n, _)) if m == n)
            {
                return Ok(None);
            }
            let x = layouts.of(x, cx).map_err(crate::shims::layout_error)?;
            let y = layouts.of(y, cx).map_err(crate::shims::layout_error)?;
            if !same_layout(layouts, x, y) {
                return Ok(None);
            }
        }
        Ok(Some(rep))
    }

    /// Project a *ground*, native 64-bit Rust argument. In particular, a
    /// pointer-sized struct does not necessarily use a pointer register.
    /// Only inherit a transparent wrapper's shape if rust_pass agrees. This
    /// projects the argument itself. Prove any enclosing ADT layout separately,
    /// including top-byte eligibility and discriminant encoding.
    pub fn from_ground(
        layout: &crate::layout::Layout,
        ground: blaze_typeck::PTys<'_>,
    ) -> Option<Self> {
        // This public compatibility signature can only decline malformed
        // input. All table-backed consumers propagate the original error.
        let Ok(base) = ground.node(layout.call_ty) else { return None };
        let Ok(Some(abi)) = VerifiedAbiProjection::verify(layout, ground, base) else { return None };
        Self::ground_class(abi)
    }

    fn ground_class(abi: RustAbi) -> Option<Self> {
        if abi.uninhabited || abi.niche_scalar
            || !matches!(abi.variants, crate::layout::Variants::Single { .. })
        {
            return None;
        }
        if abi.scalar.is_some() && abi.size != abi.align {
            return None;
        }
        abi.class
    }

    fn local_class<A: Allocator + Copy>(
        id: crate::layout::LayoutId,
        layouts: &crate::layout::Layouts<A>,
        ground: blaze_typeck::PTys<'_>,
    ) -> Result<Option<Self>, crate::BuildError> {
        Ok(VerifiedAbiProjection::local(id, layouts, ground)?.and_then(|p| Self::ground_class(p.abi)))
    }

    fn scalar_class(
        scalar: crate::layout::Scalar,
        metadata: Option<Metadata>,
        base: blaze_typeck::PNode,
    ) -> Option<Self> {
        use crate::layout::{Prim, WrappingRange};
        let bytes = scalar.prim.size();
        let full = WrappingRange::full(scalar.prim.bits());
        if scalar.prim == Prim::Ptr {
            if scalar.valid.end != full.end || scalar.valid.start > 1 {
                return None;
            }
            return Some(Self::Pointer { nonnull: scalar.valid.start == 1, metadata: metadata? });
        }
        if matches!(base, blaze_typeck::PNode::Bool) {
            return (scalar.valid == WrappingRange { start: 0, end: 1 }).then_some(Self::Scalar(Scalar::Bool));
        }
        if matches!(base, blaze_typeck::PNode::Char) {
            return (scalar.valid == WrappingRange { start: 0, end: 0x10ffff }).then_some(Self::Scalar(Scalar::Char));
        }
        if scalar.valid != full {
            return None;
        }
        match scalar.prim {
            Prim::Int { bytes, signed } => Some(Self::Scalar(Scalar::Integer { bytes, signed })),
            Prim::F16 | Prim::F32 | Prim::F64 | Prim::F128 => Some(Self::Scalar(Scalar::Float(u8::try_from(bytes).ok()?))),
            Prim::Ptr => None,
        }
    }

    /// Native register classes for fully described, non-overlapping layouts.
    /// Unsupported representations (including unions) must stay nominal.
    pub fn passing(self, target: TargetAbi) -> Option<Passing> {
        use Eightbyte::{Empty, Integer, Sse, SseUp};
        let (size, align, fields, niche) = match self {
            Self::Zst { align } => return align.is_power_of_two().then_some(Passing::Ignore),
            Self::Scalar(s) => {
                s.bytes()?;
                return Some(Passing::Scalar(s));
            }
            Self::Pointer { nonnull: false, metadata: Metadata::Function } => return None,
            Self::Pointer { nonnull, metadata: Metadata::Thin | Metadata::Function } => {
                return Some(Passing::Scalar(Scalar::Pointer { nonnull }));
            }
            Self::Pointer { metadata: Metadata::Length | Metadata::Vtable, .. } => {
                return Some(match target {
                    TargetAbi::SysV64 => Passing::Eightbytes([Integer, Integer]),
                    TargetAbi::AppleArm64 | TargetAbi::Aapcs64 => Passing::Words(2),
                });
            }
            Self::Aggregate { size, align, fields, niche } => (size, align, fields, niche),
        };
        if !align.is_power_of_two() || size == 0 || size % align != 0 || fields.len() > 64 {
            return None;
        }
        let member = fields.first()?.scalar;
        let mut homogeneous = fields.len() <= 4 && align >= member.bytes()?
            && matches!(member, Scalar::Float(_) | Scalar::Vector(_));
        let mut slots = [Empty; 2];
        let mut memory = size > 16;
        let mut end = 0;
        let mut valid_niche = niche.is_none();
        for field in fields {
            let bytes = field.scalar.bytes()?;
            if field.offset < end {
                return None;
            }
            homogeneous &= field.scalar == member && field.offset == end;
            end = field.offset.checked_add(bytes)?;
            if end > size {
                return None;
            }
            if let Some(n) = niche.filter(|n| n.offset == field.offset) {
                let mask = crate::layout::mask(u32::try_from(bytes.checked_mul(8)?).ok()?);
                let span = n.last_variant.checked_sub(n.first_variant)?;
                valid_niche = !matches!(field.scalar, Scalar::Vector(_))
                    && n.start <= mask && u128::from(span) < mask
                    && !(n.first_variant..=n.last_variant).contains(&n.untagged_variant);
            }
            memory |= field.offset % bytes != 0;
            if !memory {
                let first = usize::try_from(field.offset / 8).ok()?;
                let last = usize::try_from(end.checked_sub(1)? / 8).ok()?;
                for (i, slot) in slots.get_mut(first..=last)?.iter_mut().enumerate() {
                    match field.scalar {
                        Scalar::Bool | Scalar::Char | Scalar::Pointer { .. } | Scalar::Integer { .. } => *slot = Integer,
                        Scalar::Float(_) | Scalar::Vector(_) => {
                            if *slot != Integer {
                                *slot = if i == 0 { Sse } else { SseUp };
                            }
                        }
                    }
                }
            }
        }
        if !valid_niche {
            return None;
        }
        Some(match target {
            TargetAbi::SysV64 => if memory { Passing::Memory } else { Passing::Eightbytes(slots) },
            TargetAbi::AppleArm64 | TargetAbi::Aapcs64 => {
                if homogeneous && end == size {
                    Passing::Homogeneous { member, count: u8::try_from(fields.len()).ok()? }
                } else if size > 16 {
                    Passing::Indirect
                } else {
                    Passing::Words(u8::try_from(size / 8 + u64::from(size % 8 != 0)).ok()?)
                }
            }
        })
    }
}

/// Erase only leaves. A compound pointee can hide const arguments,
/// unresolved projections, function signatures or a second pointer kind.
/// The caller must separately establish thin metadata from the target layout.
pub fn erasable_pointee(node: blaze_typeck::PNode) -> bool {
    use blaze_typeck::PNode;
    matches!(node, PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_))
        || matches!(node, PNode::Adt(_, args) | PNode::Tuple(args) if args.len == 0)
}

/// Preserve the wrapper itself. Substituting a bare reference can change
/// the enclosing enum's representation or a function's pointer attributes.
fn pointer_wrapper<A: Allocator + Copy>(
    ty: blaze_typeck::PTy, layouts: &mut crate::layout::Layouts<A>,
    cx: &mut crate::layout::LayoutCx<'_, '_>,
) -> Result<Option<blaze_typeck::PTy>, crate::BuildError> {
    use blaze_typeck::{List, PNode};
    let PNode::Adt(owner, args) = cx.ground.view().node(ty).map_err(crate::BuildError::Erasure)? else { return Ok(None) };
    let &[param] = cx.ground.view().list(args).map_err(crate::BuildError::Erasure)? else { return Ok(None) };
    if !erasable_pointee(cx.ground.view().node(param).map_err(crate::BuildError::Erasure)?) {
        return Ok(None);
    }
    let adt = cx.facts.adt(owner).ok_or(crate::BuildError::NoAdt { adt: owner })?;
    let [field] = adt.fields else { return Ok(None) };
    let mut field = adt.types.node(field.ty).map_err(crate::BuildError::Erasure)?;
    // Core spells NonNull's field as a nonzero address pattern over *const T.
    if let PNode::Pat(base, bounds) = field {
        let &[lo, hi] = adt.types.list(bounds).map_err(crate::BuildError::Erasure)? else { return Ok(None) };
        for (bound, expected) in [(lo, 1), (hi, u128::from(u64::MAX))] {
            let PNode::ConstValue { ty, bits } = adt.types.node(bound).map_err(crate::BuildError::Erasure)? else {
                return Ok(None);
            };
            if bits != expected || !matches!(adt.types.node(ty).map_err(crate::BuildError::Erasure)?, PNode::Uint(blaze_typeck::UintTy::Usize)) {
                return Ok(None);
            }
        }
        field = adt.types.node(base).map_err(crate::BuildError::Erasure)?;
    }
    let (PNode::Ptr(_, inner) | PNode::Ref(_, inner)) = field else { return Ok(None) };
    if !matches!(adt.types.node(inner).map_err(crate::BuildError::Erasure)?, PNode::Param(0)) {
        return Ok(None);
    }
    let id = layouts.of(ty, cx).map_err(crate::shims::layout_error)?;
    if !matches!(AbiClass::local_class(id, layouts, cx.ground.view())?,
        Some(AbiClass::Pointer { nonnull: true, metadata: Metadata::Thin }))
    {
        return Ok(None);
    }
    let unit = cx.ground.intern(PNode::Tuple(List::EMPTY)).map_err(crate::BuildError::Erasure)?;
    let erased = cx.ground.intern_list(&[unit]).map_err(crate::BuildError::Erasure)?;
    let wrapper = cx.ground.intern(PNode::Adt(owner, erased)).map_err(crate::BuildError::Erasure)?;
    Ok(same_pointer_wrapper(ty, wrapper, layouts, cx)?.then_some(wrapper))
}

/// Accept a transparent non-null wrapper only when its single field
/// remains a data pointer with the identical valid range.
fn same_pointer_wrapper<A: Allocator + Copy>(
    x: blaze_typeck::PTy, y: blaze_typeck::PTy,
    layouts: &mut crate::layout::Layouts<A>, cx: &mut crate::layout::LayoutCx<'_, '_>,
) -> Result<bool, crate::BuildError> {
    let erased = Erased::new(layouts.alloc());
    let mut fields = scratch(Vec::new(), erased.handle());
    let mut rows = [crate::layout::LayoutId(0); 2];
    for (slot, ty) in rows.iter_mut().zip([x, y]) {
        let id = layouts.of(ty, cx).map_err(crate::shims::layout_error)?;
        let class = AbiClass::local_class(id, layouts, cx.ground.view())?;
        if !matches!(class, Some(AbiClass::Pointer { nonnull: true, metadata: Metadata::Thin })) {
            return Ok(false);
        }
        *slot = id;
        let before = fields.len();
        with alloc = erased.handle() {
            layouts.field_types(ty, cx, &mut fields).map_err(crate::shims::layout_error)?;
        }
        if fields.len() != before + 1 {
            return Ok(false);
        }
    }
    let [a, b] = rows;
    let &[left, right] = fields.as_slice() else { return Ok(false) };
    let l = layouts.of(left, cx).map_err(crate::shims::layout_error)?;
    let r = layouts.of(right, cx).map_err(crate::shims::layout_error)?;
    let types = cx.ground.view();
    let left = AbiClass::local_class(l, layouts, types)?;
    let right = AbiClass::local_class(r, layouts, types)?;
    Ok(same_layout(layouts, a, b) && same_layout(layouts, l, r)
        && matches!(left, Some(AbiClass::Pointer { metadata: Metadata::Thin, .. }))
        && left == right)
}

/// Physical row equality independent of offsets into the layout arena.
/// Compare enum variants individually, including direct discriminants and
/// which variant owns the payload pointer in a top-byte encoding.
fn same_layout<A: Allocator + Copy>(
    layouts: &crate::layout::Layouts<A>,
    a: crate::layout::LayoutId,
    b: crate::layout::LayoutId,
) -> bool {
    use crate::layout::{Fields, Tail, Variants};
    let row = |a, b| {
        let x = layouts.get(a);
        let y = layouts.get(b);
        if x.size != y.size || x.align != y.align || x.tail != Tail::Sized || y.tail != Tail::Sized
            || x.uninhabited != y.uninhabited || x.scalar != y.scalar || x.pair != y.pair
            || x.niche != y.niche || x.niche_scalar != y.niche_scalar
        {
            return false;
        }
        if let (Fields::Struct { len, .. }, Fields::Struct { len: other, .. }) = (x.fields, y.fields) {
            return len == other && len <= 64 && (0..len).all(|i| {
                layouts.field_offset(a, i).map_or(false, |offset| Some(offset) == layouts.field_offset(b, i))
                    && layouts.field_bit_layout(a, i) == layouts.field_bit_layout(b, i)
            });
        }
        x.fields == Fields::Primitive && y.fields == Fields::Primitive
    };
    if !row(a, b) {
        return false;
    }
    let x = layouts.get(a).variants;
    let y = layouts.get(b).variants;
    if let (Variants::Multiple { tag, tag_offset, encoding, count, .. },
        Variants::Multiple { tag: t, tag_offset: off, encoding: enc, count: n, .. }) = (x, y)
    {
        return tag == t && tag_offset == off && encoding == enc && count == n && n <= 64
            && (0..n).all(|v| {
                let Some(left) = layouts.variant(a, v) else { return false };
                let Some(right) = layouts.variant(b, v) else { return false };
                layouts.discriminant(a, v) == layouts.discriminant(b, v)
                    && layouts.is_tbi_ptr_variant(a, v) == layouts.is_tbi_ptr_variant(b, v)
                    && row(left, right)
            });
    }
    if let (Variants::Single { index }, Variants::Single { index: other }) = (x, y) {
        return index == other && layouts.discriminant(a, index) == layouts.discriminant(b, other);
    }
    false
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    UnresolvedDispatch,
    TypeId,
    TypeName,
    TrackCaller,
    Intrinsic,
    AddressTaken,
    ExternallyVisible,
    UnknownLayout,
    UnknownBody,
}

/// Complete ordered identities, including substitutions, for every semantic
/// dependency. A missing answer is a refusal, never an empty list.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Dependencies<'a> {
    pub calls: &'a [crate::InstanceKey],
    pub drops: &'a [crate::InstanceKey],
    pub vtables: &'a [crate::vtable::VtableKey],
    pub constants: &'a [u128],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct QuotientKey<'a> {
    target: TargetAbi,
    arguments: ShapeArguments<'a>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum ShapeArguments<'a> {
    Projected(ItemKey, &'a [AbiClass<'a>], Dependencies<'a>),
    // The list is interned in the maker's one ground table. Never persist
    // it. Stable cross-worker lookup uses the structural forest digest.
    Ground(ItemKey, blaze_typeck::List, blaze_ids::ContentId),
    // Session-local probe only. Constructed exclusively by push_lowered,
    // which always checks the entire verified body and resolved bindings.
    Lowered(u64),
}

impl QuotientKey<'static> {
    /// The checked usage analysis must prove that lowering the representative
    /// preserves every operation. Equal ground lists then instantiate the same
    /// signature, nested ADTs, resolved calls and drop glue in this world.
    pub fn ground(
        owner: ItemKey, target: TargetAbi, representative: blaze_typeck::List,
        forest: blaze_ids::ContentId,
    ) -> Result<Self, Refusal> {
        if representative.len == 0 || representative.len > 64 {
            return Err(Refusal::UnknownLayout);
        }
        Ok(Self { target, arguments: ShapeArguments::Ground(owner, representative, forest) })
    }
}

impl<'a> QuotientKey<'a> {
    /// Passing class is a pure function of the retained layout and target.
    /// Use only for layout-only operations. Dereference, arithmetic, observation
    /// of pointee properties and unresolved effects require a nominal entry.
    pub fn new(
        owner: ItemKey,
        target: TargetAbi,
        args: &'a [Layout<'a>],
        proof: Result<Dependencies<'a>, Refusal>,
    ) -> Result<Self, Refusal> {
        let dependencies = proof?;
        if dependencies.calls.len() > 256 || dependencies.drops.len() > 256
            || dependencies.vtables.len() > 256 || dependencies.constants.len() > 64
        {
            return Err(Refusal::UnknownBody);
        }
        // A machine code pointer alone omits its signature. Only the ground
        // form can carry the full function type and calling convention.
        if args.len() > 64 || args.iter().any(|arg| arg.passing(target).is_none()
            || matches!(arg, Layout::Pointer { metadata: Metadata::Function, .. })) {
            return Err(Refusal::UnknownLayout);
        }
        Ok(Self { target, arguments: ShapeArguments::Projected(owner, args, dependencies) })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CanonicalShapeId(pub usize);

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Stats {
    pub nominal_instances: u64,
    pub canonical_shapes: u64,
    /// Explicit dispatch, TypeId and type_name refusals only. An opaque
    /// source body supplies no evidence for attributing a specific reason.
    pub skipped_for_trait_or_typeid: u64,
    pub address_taken: u64,
    pub externally_visible: u64,
    pub ineligible: u64,
}

impl Stats {
    pub fn quotient_hits(&self) -> u64 {
        self.nominal_instances - self.canonical_shapes
    }

    pub fn quotient_misses(&self) -> u64 {
        self.canonical_shapes - self.ineligible
    }

    pub fn quotient_ineligible(&self) -> u64 {
        self.ineligible
    }

    /// Fraction of bodies saved, zero for an empty session.
    pub fn dedup_ratio(&self) -> f64 {
        fn count(n: u64) -> f64 {
            // Both halves are exact, so only the sum rounds.
            let [a, b, c, d, e, f, g, h] = n.to_le_bytes();
            f64::from(u32::from_le_bytes([e, f, g, h])) * 4_294_967_296.0
                + f64::from(u32::from_le_bytes([a, b, c, d]))
        }
        count(self.quotient_hits()) / count(self.nominal_instances.max(1))
    }
}

struct BucketHash(StableHasher);

impl Hasher for BucketHash {
    fn write(&mut self, bytes: &[u8]) {
        self.0 = self.0.bytes(bytes);
    }

    fn finish(&self) -> u64 {
        self.0.finish()
    }
}

struct Entry<'a> {
    key: QuotientKey<'a>,
    representative: CanonicalShapeId,
    hash: usize,
    next: usize,
}

/// Dense nominal IDs are assigned in input order, exactly once per instance.
/// Representatives are always earlier rows or the row itself, never chains.
/// Only eligible rows occupy the index. Its capacity follows eligible shapes.
pub struct ShapeDeduper<'a, A: Allocator> {
    alloc: Erased<A>,
    aliases: Vec<CanonicalShapeId>,
    keys: Vec<Entry<'a>>,
    slots: Vec<usize>,
    stats: Stats,
}

impl<A: Allocator> Drop for ShapeDeduper<'_, A> {
    fn drop(&mut self) {
        with alloc = self.alloc.handle() {
            self.aliases.clear_and_free();
            self.keys.clear_and_free();
            self.slots.clear_and_free();
        }
    }
}

impl<'a, A: Allocator + Copy> ShapeDeduper<'a, A> {
    pub fn new_in(alloc: A) -> Self {
        Self {
            alloc: Erased::new(alloc),
            aliases: Vec::new(),
            keys: Vec::new(),
            slots: Vec::new(),
            stats: Stats::default(),
        }
    }

    pub fn stats(&self) -> Stats {
        self.stats
    }

    pub fn representative(&self, nominal: usize) -> Option<CanonicalShapeId> {
        self.aliases.get(nominal).copied()
    }

    pub fn push(&mut self, decision: Result<QuotientKey<'a>, Refusal>) -> CanonicalShapeId {
        self.push_checked(decision, |_| true)
    }

    /// Private, nonescaping definitions after lowering. The caller excludes
    /// external side tables (foreign symbols, statics, vtables, TLS and trap
    /// sources), so a function place indexes the local AIR edges directly.
    /// Unlike pre-lowering substitution, no source template is needed.
    pub fn push_lowered<'v>(
        &mut self,
        target: TargetAbi,
        body: blaze_lir::Verified<'v>,
        deps: TableView<'v, WorldFnId>,
        representative: impl FnOnce(usize) -> Option<(blaze_lir::Verified<'v>, TableView<'v, WorldFnId>)>,
    ) -> CanonicalShapeId {
        use blaze_lir::Op;
        use blaze_lir::func::{FnAttrs, RefKind};

        let view = body.view();
        if view.head.attrs & FnAttrs::NAKED != 0
            || !view.datas.is_empty() || !view.data_bytes.is_empty()
            || !view.data_relocs.is_empty() || !view.data_positions.is_empty()
            || !view.asms.is_empty() || !view.asm_operands.is_empty() || !view.intrinsics.is_empty()
            || view.refs.iter().any(|r| RefKind::from_word(r.kind) != Some(RefKind::Func) || r.place >= deps.len())
            || (0..view.len()).any(|at| matches!(view.op(at),
                Op::Trap | Op::Unreachable | Op::Resume | Op::Invoke | Op::InvokeIndirect
                | Op::FrameAddress | Op::ReturnAddress | Op::StackPointer))
        {
            return self.push(Err(Refusal::UnknownBody));
        }

        // Cheap discriminators only. View equality below includes every
        // column, even future ones, including ABI facts and instruction flags.
        let mut h = BucketHash(StableHasher::new("blaze.lowered-shape.v1"));
        view.head.hash(&mut h);
        view.sigs.hash(&mut h);
        view.sig_params.hash(&mut h);
        view.slots.hash(&mut h);
        h.write(view.ops);
        view.tys.hash(&mut h);
        view.data.hash(&mut h);
        view.extra.hash(&mut h);
        h.write(deps.as_bytes());
        let key = QuotientKey { target, arguments: ShapeArguments::Lowered(h.finish()) };
        self.push_checked(Ok(key), |first| {
            representative(first).map_or(false, |(other, bindings)| {
                bindings.as_bytes() == deps.as_bytes() && other.view() == view
            })
        })
    }

    /// A late verifier may veto a candidate (e.g. different lowering facts).
    /// A vetoed row stays nominal and cannot become a new alias target.
    pub fn push_checked(
        &mut self,
        decision: Result<QuotientKey<'a>, Refusal>,
        verify: impl FnOnce(usize) -> bool,
    ) -> CanonicalShapeId {
        let nominal = CanonicalShapeId(self.aliases.len());
        let mut id = nominal;
        match decision {
            Err(reason) => {
                self.stats.ineligible += 1;
                match reason {
                    Refusal::UnresolvedDispatch | Refusal::TypeId | Refusal::TypeName => {
                        self.stats.skipped_for_trait_or_typeid += 1;
                    }
                    Refusal::AddressTaken => self.stats.address_taken += 1,
                    Refusal::ExternallyVisible => self.stats.externally_visible += 1,
                    Refusal::UnknownLayout | Refusal::UnknownBody | Refusal::TrackCaller
                    | Refusal::Intrinsic => {}
                }
            }
            Ok(key) => {
                if let Some(candidate) = self.intern(key, nominal, verify) {
                    id = candidate;
                } else {
                    self.stats.ineligible += 1;
                }
            }
        }
        self.stats.nominal_instances += 1;
        self.stats.canonical_shapes += u64::from(id == nominal);
        with alloc = self.alloc.handle() {
            self.aliases.push(id);
        }
        id
    }

    fn intern(
        &mut self,
        key: QuotientKey<'a>,
        nominal: CanonicalShapeId,
        verify: impl FnOnce(usize) -> bool,
    ) -> Option<CanonicalShapeId> {
        if self.keys.len() >= self.slots.len() / 2 {
            let len = self.slots.len().checked_mul(2)?.max(16);
            self.slots.clear();
            with alloc = self.alloc.handle() {
                self.slots.resize(len, 0);
            }
            for (index, entry) in self.keys.iter_mut().enumerate() {
                let head = self.slots.get_mut(entry.hash & (len - 1))?;
                entry.next = *head;
                *head = index + 1;
            }
        }
        let mut state = BucketHash(StableHasher::new("blaze.shape-mono.v1"));
        key.hash(&mut state);
        let hash = usize::try_from(state.finish() & u64::try_from(usize::MAX).ok()?).ok()?;
        let slot = hash & (self.slots.len() - 1);
        let head = self.slots.get_mut(slot)?;
        let mut row = *head;
        // Doubling only splits buckets. Bound every chain even for
        // adversarial inputs, leaving overflow instances nominal.
        for _ in 0..32 {
            if row == 0 {
                with alloc = self.alloc.handle() {
                    self.keys.push(Entry { key, representative: nominal, hash, next: *head });
                }
                *head = self.keys.len();
                return Some(nominal);
            }
            let entry = self.keys.get(row - 1)?;
            if entry.hash == hash && entry.key == key {
                return verify(entry.representative.0).then_some(entry.representative);
            }
            row = entry.next;
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::{
        AbiClass, CanonicalShapeId, Dependencies, Eightbyte, Field, ItemKey, Layout, Metadata,
        Niche, Passing, QuotientKey, Refusal, Scalar, ShapeDeduper, TargetAbi, VerifiedAbiProjection,
        WorldFnId,
    };
    use crate::layout::tests::{F, G, World, lay};
    use crate::layout::{LayoutArch, LayoutCx, Layouts, ReprAttrs};
    use blaze_own::HeapArena;
    use blaze_typeck::{Mutbl, PNode, UintTy};

    const PURE: Dependencies<'static> = Dependencies {
        calls: &[], drops: &[], vtables: &[], constants: &[],
    };
    const ARM: TargetAbi = TargetAbi::Aapcs64;
    const X86: TargetAbi = TargetAbi::SysV64;

    #[track_caller]
    fn require_ok<T, E: core::fmt::Debug>(result: Result<T, E>) -> T {
        match result {
            Ok(value) => value,
            Err(err) => panic!("unexpected error: {err:?}"),
        }
    }

    #[track_caller]
    fn require_some<T>(value: Option<T>) -> T {
        let Some(value) = value else { panic!("expected Some") };
        value
    }

    #[test]
    fn ignored_arguments_keep_inhabitance_and_indirect_arguments_keep_alignment() {
        use crate::abi::Pass;
        let arena = HeapArena::new();
        let mut layouts = Layouts::with_target_in(8, LayoutArch::Aarch64, arena.alloc());
        let mut g = G::new();
        let unit = g.n(PNode::Tuple(blaze_typeck::List::EMPTY));
        let never = g.n(PNode::Never);
        let byte = g.n(PNode::Uint(UintTy::U8));
        let word = g.n(PNode::Uint(UintTy::U32));
        let bytes = g.array(byte, 4);
        let words = g.array(word, 1);
        let [zst, empty, a, b] = [unit, never, bytes, words].map(|ty| {
            let id = require_ok(lay(&World::default(), &mut g, &mut layouts, ty));
            require_some(require_ok(VerifiedAbiProjection::of(ARM, id, &layouts, g.t.view())))
        });
        assert_eq!(zst.pass(), Pass::Ignore);
        assert_eq!(empty.pass(), Pass::Ignore);
        assert!(empty.uninhabited());
        assert!(zst != empty);
        assert_eq!(a.pass(), Pass::Ref);
        assert_eq!(b.pass(), Pass::Ref);
        assert_eq!(a.size(), b.size());
        assert_ne!(a.align(), b.align());
        assert!(a != b);
    }

    #[test]
    fn narrow_extension_proof_covers_only_the_observed_low_bits() {
        use crate::abi::Pass;
        use blaze_lir::{Ty, func::Ext};
        let arena = HeapArena::new();
        let mut layouts = Layouts::with_target_in(8, LayoutArch::Aarch64, arena.alloc());
        let mut x86 = Layouts::with_target_in(8, LayoutArch::X86_64, arena.alloc());
        let mut g = G::new();
        for (uint, ty, mask) in [(UintTy::U8, Ty::I8, 255), (UintTy::U16, Ty::I16, 65535)] {
            let arg = g.n(PNode::Uint(uint));
            let id = require_ok(lay(&World::default(), &mut g, &mut layouts, arg));
            let x86_id = require_ok(lay(&World::default(), &mut g, &mut x86, arg));
            let sysv = require_some(require_ok(VerifiedAbiProjection::of(X86, x86_id, &x86, g.t.view())));
            let project = |target| require_some(require_ok(VerifiedAbiProjection::of(target, id, &layouts, g.t.view())));
            let zero = project(ARM);
            assert!(zero == project(ARM));
            assert!(zero != sysv);
            assert!(zero != project(TargetAbi::AppleArm64));
            assert_eq!(zero.pass(), Pass::Scalar { ty, ext: Ext::Zext, agg: false });
            // Rust currently always extends narrow integers. Isolate the
            // extension bit so signedness cannot make this test pass by itself.
            let with_ext = |ext| {
                let mut other = zero;
                other.abi.pass = Pass::Scalar { ty, ext, agg: false };
                other
            };
            let none = with_ext(Ext::None);
            let sign = with_ext(Ext::Sext);
            assert!(none != zero);
            assert!(sign != zero);
            assert!(sign != none);
            let proof = require_some(zero.narrow_zero_ext(mask));
            assert!(Some(proof) == none.narrow_zero_ext(mask));
            assert!(Some(proof) != none.narrow_zero_ext(mask - 1));
            assert!(Some(proof) != sysv.narrow_zero_ext(mask));
            assert!(none.narrow_zero_ext(mask + 1).is_none());
            assert!(sign.narrow_zero_ext(mask).is_none());
        }
    }

    #[test]
    fn projection_keeps_pointer_metadata_and_niche_scalar_state() {
        let arena = HeapArena::new();
        let mut layouts = Layouts::with_target_in(8, LayoutArch::Aarch64, arena.alloc());
        let mut world = World::default();
        let option = world.option();
        let mut g = G::new();
        let byte = g.n(PNode::Uint(UintTy::U8));
        let thin = g.r(byte);
        let sig = require_ok(g.t.intern_list(&[byte]));
        let code = g.n(PNode::FnPtr(sig, blaze_typeck::FnPtrHeader::RUST));
        let slice = g.n(PNode::Slice(byte));
        let principal = g.n(PNode::ExTrait(ItemKey(0x77), blaze_typeck::List::EMPTY));
        let predicates = require_ok(g.t.intern_list(&[principal]));
        let object = g.n(PNode::Dynamic(predicates));
        let pointers = [thin, code, g.r(slice), g.r(object)];
        let [data, function, length, vtable] = pointers.map(|ty| {
            let id = require_ok(lay(&world, &mut g, &mut layouts, ty));
            require_some(require_ok(VerifiedAbiProjection::of(ARM, id, &layouts, g.t.view())))
        });
        assert_eq!(data.metadata(), Some(Metadata::Thin));
        assert_eq!(function.metadata(), Some(Metadata::Function));
        assert_eq!(length.metadata(), Some(Metadata::Length));
        assert_eq!(vtable.metadata(), Some(Metadata::Vtable));
        assert_eq!(data.pass(), function.pass());
        assert_eq!(data.niche(), function.niche());
        assert!(data.niche().is_some());
        assert!(data != function);
        assert!(length != vtable);
        let opt = g.adt(option, &[thin]);
        let id = require_ok(lay(&world, &mut g, &mut layouts, opt));
        let row = layouts.get(id);
        let nullable = require_some(require_ok(VerifiedAbiProjection::of(ARM, id, &layouts, g.t.view())));
        assert!(nullable.niche_scalar());
        assert_eq!(nullable.niche(), row.niche);
        assert_eq!(AbiClass::from_ground(row, g.t.view()), None);
        let raw = g.n(PNode::Ptr(Mutbl::Not, byte));
        let raw_id = require_ok(lay(&world, &mut g, &mut layouts, raw));
        let pointer = require_some(require_ok(VerifiedAbiProjection::of(ARM, raw_id, &layouts, g.t.view())));
        assert!(!pointer.niche_scalar());
        assert!(pointer != nullable);
        let id = require_ok(lay(&world, &mut g, &mut layouts, slice));
        assert!(require_ok(VerifiedAbiProjection::of(ARM, id, &layouts, g.t.view())).is_none());
    }

    #[test]
    fn foreign_ground_cannot_reclassify_code_pointers() {
        let arena = HeapArena::new();
        let mut layouts = Layouts::with_target_in(8, LayoutArch::Aarch64, arena.alloc());
        let mut world = World::default();
        let wrapper = world.strukt(1, &[F::P(0)], ReprAttrs { transparent: true, ..ReprAttrs::RUST });
        let option = world.option();
        let mut g = G::new();
        let byte = g.n(PNode::Uint(UintTy::U8));
        let sig = require_ok(g.t.intern_list(&[byte]));
        let code = g.n(PNode::FnPtr(sig, blaze_typeck::FnPtrHeader::RUST));
        let mut foreign = G::new();
        let other = foreign.n(PNode::Uint(UintTy::U8));
        assert_eq!(code, foreign.r(other));
        let wrapped = g.adt(wrapper, &[code]);
        let nullable = g.adt(option, &[wrapped]);
        for ty in [code, wrapped, nullable] {
            let id = require_ok(lay(&world, &mut g, &mut layouts, ty));
            let abi = require_some(require_ok(VerifiedAbiProjection::of(ARM, id, &layouts, g.t.view())));
            assert_eq!(abi.metadata(), Some(Metadata::Function));
            assert!(matches!(
                VerifiedAbiProjection::of(ARM, id, &layouts, foreign.t.view()),
                Err(crate::BuildError::Malformed { .. })
            ));
        }
    }

    #[test]
    fn projection_rejects_foreign_scalar_categories_at_the_same_index() {
        use blaze_typeck::{FloatTy, FnPtrHeader, IntTy};
        let arena = HeapArena::new();
        let mut template = G::new();
        let unit = template.tuple(&[]);
        let sig = require_ok(template.t.intern_list(&[unit]));
        let nodes = [
            PNode::Bool, PNode::Uint(UintTy::U8), PNode::Char, PNode::Uint(UintTy::U32),
            PNode::Int(IntTy::I64), PNode::Uint(UintTy::U64), PNode::Float(FloatTy::F64),
            PNode::Float(FloatTy::F32), PNode::Ptr(Mutbl::Not, unit), PNode::FnPtr(sig, FnPtrHeader::RUST),
            PNode::Uint(require_some(UintTy::bits(65))), PNode::Uint(require_some(UintTy::bits(66))),
        ];
        let ground = |node| {
            let mut g = G::new();
            assert_eq!(g.tuple(&[]), unit);
            assert_eq!(require_ok(g.t.intern_list(&[unit])), sig);
            let ty = g.n(node);
            (g, ty)
        };
        for node in nodes {
            let (mut g, ty) = ground(node);
            let mut layouts = Layouts::with_target_in(8, LayoutArch::Aarch64, arena.alloc());
            let id = require_ok(lay(&World::default(), &mut g, &mut layouts, ty));
            assert!(require_ok(VerifiedAbiProjection::of(ARM, id, &layouts, g.t.view())).is_some());
            for other in nodes {
                if other != node {
                    let (foreign, alias) = ground(other);
                    assert_eq!(alias, ty);
                    assert!(matches!(
                        VerifiedAbiProjection::of(ARM, id, &layouts, foreign.t.view()),
                        Err(crate::BuildError::Malformed { .. })
                    ), "{node:?} vs {other:?}");
                }
            }
        }
    }

    #[test]
    fn projection_requires_a_canonical_row_and_matching_target() {
        let arena = HeapArena::new();
        let mut g = G::new();
        let byte = g.n(PNode::Uint(UintTy::U8));
        for (width, arch) in [
            (4, LayoutArch::Aarch64), (8, LayoutArch::Aarch64),
            (4, LayoutArch::X86_64), (8, LayoutArch::X86_64), (8, LayoutArch::Other),
        ] {
            let mut layouts = Layouts::with_target_in(width, arch, arena.alloc());
            let id = require_ok(lay(&World::default(), &mut g, &mut layouts, byte));
            for (target, required) in [
                (ARM, LayoutArch::Aarch64), (TargetAbi::AppleArm64, LayoutArch::Aarch64),
                (X86, LayoutArch::X86_64),
            ] {
                let projected = require_ok(VerifiedAbiProjection::of(target, id, &layouts, g.t.view()));
                assert_eq!(projected.is_some(), width == 8 && arch == required);
            }
            assert!(matches!(
                VerifiedAbiProjection::of(ARM, crate::layout::LayoutId(u32::MAX), &layouts, g.t.view()),
                Err(crate::BuildError::Malformed { .. })
            ));
            if width == 8 && arch == LayoutArch::Aarch64 {
                let empty = G::new();
                assert!(matches!(
                    VerifiedAbiProjection::of(ARM, id, &layouts, empty.t.view()),
                    Err(crate::BuildError::Malformed { .. })
                ));
            }
        }
    }

    #[test]
    fn niche_projection_keeps_payload_position_and_requires_pointer_provenance() {
        use blaze_typeck::AdtKind;
        let arena = HeapArena::new();
        let mut layouts = Layouts::with_target_in(8, LayoutArch::Aarch64, arena.alloc());
        let mut world = World::default();
        let option = world.option();
        let reversed = world.def(AdtKind::Enum, 1, &[&[F::P(0)], &[]], ReprAttrs::RUST);
        let multi = world.def(AdtKind::Enum, 2, &[&[], &[F::P(0), F::P(1)]], ReprAttrs::RUST);
        let mut g = G::new();
        let unit = g.n(PNode::Tuple(blaze_typeck::List::EMPTY));
        let sig = require_ok(g.t.intern_list(&[unit]));
        let code = g.n(PNode::FnPtr(sig, blaze_typeck::FnPtrHeader::RUST));
        let [a, b] = [option, reversed].map(|key| {
            let ty = g.adt(key, &[code]);
            let id = require_ok(lay(&world, &mut g, &mut layouts, ty));
            require_some(require_ok(VerifiedAbiProjection::of(ARM, id, &layouts, g.t.view())))
        });
        assert_eq!(a.metadata(), Some(Metadata::Function));
        assert_eq!(a.metadata(), b.metadata());
        assert!(a != b);
        let ty = g.adt(multi, &[unit, code]);
        let id = require_ok(lay(&world, &mut g, &mut layouts, ty));
        assert!(layouts.get(id).niche_scalar);
        assert!(require_ok(VerifiedAbiProjection::of(ARM, id, &layouts, g.t.view())).is_none());
    }

    // Use actual ground argument layouts. The observer receives T, the
    // generic argument of Vec<T> or Option<T>, not the outer ADT.
    fn pointer(pointee: UintTy, reference: bool, wide: bool) -> Layout<'static> {
        let arena = HeapArena::new();
        let mut ground = G::new();
        let mut ty = ground.n(PNode::Uint(pointee));
        if wide {
            ty = ground.n(PNode::Slice(ty));
        }
        let arg = ground.n(if reference {
            PNode::Ref(Mutbl::Not, ty)
        } else {
            PNode::Ptr(Mutbl::Not, ty)
        });
        let mut layouts = Layouts::new_in(arena.alloc());
        let id = require_ok(lay(&World::default(), &mut ground, &mut layouts, arg));
        require_some(Layout::from_ground(layouts.get(id), ground.t.view()))
    }

    #[test]
    fn nonnull_wrappers_and_function_pointers_preserve_niches() {
        let arena = HeapArena::new();
        let mut layouts = Layouts::new_in(arena.alloc());
        let mut world = World::default();
        let repr = ReprAttrs { transparent: true, ..ReprAttrs::RUST };
        let wrapper = world.strukt(1, &[F::P(0)], repr);
        let boxed = world.strukt(1, &[F::AdtP(wrapper, 0)], repr);
        let option = world.option();
        let mut g = G::new();
        let byte = g.n(PNode::Uint(UintTy::U8));
        let raw = g.n(PNode::Ptr(Mutbl::Not, byte));
        // Core's NonNull uses a pointer pattern with a nonzero address.
        let start = g.n(PNode::ConstValue { ty: raw, bits: 1 });
        let end = g.n(PNode::ConstValue { ty: raw, bits: u128::from(u64::MAX) });
        let bounds = require_ok(g.t.intern_list(&[start, end]));
        let valid = g.n(PNode::Pat(raw, bounds));
        let sig = require_ok(g.t.intern_list(&[byte]));
        let code = g.n(PNode::FnPtr(sig, blaze_typeck::FnPtrHeader::RUST));
        let reference = g.r(byte);
        let nn = g.adt(wrapper, &[valid]);
        let bx = g.adt(boxed, &[valid]);
        for ty in [raw, reference, nn, bx, code] {
            let id = require_ok(lay(&world, &mut g, &mut layouts, ty));
            let shape = require_some(Layout::from_ground(layouts.get(id), g.t.view()));
            let metadata = if ty == code { Metadata::Function } else { Metadata::Thin };
            assert_eq!(shape, Layout::Pointer { nonnull: ty != raw, metadata });
            let opt = g.adt(option, &[ty]);
            let opt_id = require_ok(lay(&world, &mut g, &mut layouts, opt));
            assert_eq!(layouts.get(opt_id).size, if ty == raw { 16 } else { 8 });
            assert_eq!(Layout::from_ground(layouts.get(opt_id), g.t.view()), None);
            let wrapped = g.adt(wrapper, &[opt]);
            let wrapped_id = require_ok(lay(&world, &mut g, &mut layouts, wrapped));
            assert_eq!(Layout::from_ground(layouts.get(wrapped_id), g.t.view()), None);
        }
    }

    #[test]
    fn vec_raw_pointer_len_and_option_reference_is_some() {
        let arena = HeapArena::new();
        let a = [pointer(UintTy::U8, false, false)];
        let b = [pointer(UintTy::U64, false, false)];
        let ra = [pointer(UintTy::U8, true, false)];
        let rb = [pointer(UintTy::U64, true, false)];
        let mut table = ShapeDeduper::new_in(arena.alloc());
        let len = ItemKey(1);
        let is_some = ItemKey(2);
        let first = table.push(QuotientKey::new(len, ARM, &a, Ok(PURE)));
        assert_eq!(first, table.push(QuotientKey::new(len, ARM, &b, Ok(PURE))));
        assert_eq!(table.stats().canonical_shapes, 1);
        let some = table.push(QuotientKey::new(is_some, ARM, &ra, Ok(PURE)));
        assert_eq!(some, table.push(QuotientKey::new(is_some, ARM, &rb, Ok(PURE))));
        assert_ne!(some, table.push(QuotientKey::new(is_some, ARM, &a, Ok(PURE))));
        assert_eq!(table.representative(3), Some(some));
        assert_eq!(table.stats().nominal_instances, 5);
        assert_eq!(table.stats().canonical_shapes, 3);
        assert_eq!(table.stats().dedup_ratio(), 0.4);
        let wide = pointer(UintTy::U8, true, true);
        assert_eq!(wide, pointer(UintTy::U64, true, true));
        assert_ne!(wide, ra[0]);
        assert_ne!(wide, Layout::Pointer { nonnull: true, metadata: Metadata::Vtable });
    }

    #[test]
    fn aggregate_keys_keep_the_constructor_and_erase_only_pointer_payloads() {
        use crate::layout::{LayoutFacts, Missing, ValidRange};
        use blaze_typeck::AdtKind;
        struct WithNonNull(World, ItemKey, G, [blaze_typeck::Field; 1]);
        impl LayoutFacts for WithNonNull {
            fn adt(&self, key: ItemKey) -> Option<blaze_typeck::Adt<'_>> {
                let mut adt = self.0.adt(key)?;
                if key == self.1 {
                    adt.types = self.2.t.view();
                    adt.fields = &self.3;
                }
                Some(adt)
            }
            fn repr(&self, key: ItemKey) -> Result<ReprAttrs, Missing> {
                self.0.repr(key)
            }
            fn discriminant(&self, key: ItemKey, v: u32) -> Result<Option<i128>, Missing> {
                self.0.discriminant(key, v)
            }
            fn valid_range(&self, key: ItemKey) -> Result<ValidRange, Missing> {
                self.0.valid_range(key)
            }
        }
        let arena = HeapArena::new();
        let alloc = arena.alloc();
        let mut world = World::default();
        let vec = world.strukt(1, &[F::RawP(0), F::Leaf(PNode::Uint(UintTy::Usize))], ReprAttrs::RUST);
        let option = world.option();
        let result = world.def(AdtKind::Enum, 2, &[&[F::P(0)], &[F::P(1)]], ReprAttrs::RUST);
        let nn = world.strukt(1, &[F::RawP(0)], ReprAttrs { transparent: true, ..ReprAttrs::RUST });
        let mut def = G::new();
        let param = def.n(PNode::Param(0));
        let raw = def.n(PNode::Ptr(Mutbl::Not, param));
        let word = def.n(PNode::Uint(UintTy::Usize));
        let ty = require_ok(def.t.pattern(raw, word, 64, &[(1, u128::from(u64::MAX))]));
        let world = WithNonNull(world, nn, def, [blaze_typeck::Field { name: blaze_typeck::Name(0), ty }]);
        let mut g = G::new();
        let error = g.n(PNode::Uint(UintTy::U32));
        let pairs = [UintTy::U8, UintTy::U64].map(|width| {
            let elem = g.n(PNode::Uint(width));
            let raw = g.n(PNode::Ptr(Mutbl::Not, elem));
            let reference = g.r(elem);
            let nonnull = g.adt(nn, &[elem]);
            [g.adt(vec, &[reference]), g.adt(option, &[raw]), g.adt(result, &[nonnull, error])]
        });
        for arch in [LayoutArch::Aarch64, LayoutArch::X86_64] {
            let mut layouts = Layouts::with_target_in(8, arch, alloc);
            let mut cx = LayoutCx { ground: &mut g.t, facts: &world, scratch: alloc };
            let mut table = ShapeDeduper::new_in(alloc);
            let target = if arch == LayoutArch::Aarch64 { ARM } else { X86 };
            for row in pairs {
                for (i, ty) in row.into_iter().enumerate() {
                    let rep = require_some(require_ok(AbiClass::aggregate_representative(ty, &mut layouts, &mut cx)));
                    let args = require_ok(cx.ground.intern_list(&[rep]));
                    let id = require_ok(crate::instance_key(blaze_ids::ContentId([0; 32]), args, cx.ground.view(), alloc));
                    assert_eq!(table.push(QuotientKey::ground(ItemKey(8), target, args, id.0)), CanonicalShapeId(i));
                }
            }
            let stats = table.stats();
            assert_eq!((stats.quotient_hits(), stats.quotient_misses(), stats.quotient_ineligible()), (3, 3, 0));
        }
    }

    #[test]
    fn pointer_projection_keeps_nested_constants_and_wide_metadata_nominal() {
        let arena = HeapArena::new();
        let mut layouts = Layouts::with_target_in(8, LayoutArch::Aarch64, arena.alloc());
        let mut world = World::default();
        let option = world.option();
        let mut g = G::new();
        let byte = g.n(PNode::Uint(UintTy::U8));
        let slice = g.n(PNode::Slice(byte));
        let a = g.array(byte, 4);
        let b = g.array(byte, 8);
        for inner in [a, b, slice] {
            let ptr = g.n(PNode::Ptr(Mutbl::Not, inner));
            let ty = g.adt(option, &[ptr]);
            let mut cx = LayoutCx { ground: &mut g.t, facts: &world, scratch: arena.alloc() };
            assert_eq!(require_ok(AbiClass::aggregate_representative(ty, &mut layouts, &mut cx)), None);
        }
    }

    #[test]
    fn rust_return_pass_and_scalar_categories_are_not_size_classes() {
        use crate::abi::Pass;
        use blaze_typeck::IntTy;
        let arena = HeapArena::new();
        let mut layouts = Layouts::new_in(arena.alloc());
        let mut world = World::default();
        let plain = world.strukt(1, &[F::P(0)], ReprAttrs::RUST);
        let transparent = world.strukt(1, &[F::P(0)], ReprAttrs { transparent: true, ..ReprAttrs::RUST });
        let mut g = G::new();
        let u = g.n(PNode::Uint(UintTy::U32));
        let ptr = g.n(PNode::Ptr(Mutbl::Not, u));
        let [a, b] = [plain, transparent].map(|k| {
            let ty = g.adt(k, &[ptr]);
            require_ok(lay(&world, &mut g, &mut layouts, ty))
        });
        assert_eq!(layouts.get(a).size, layouts.get(b).size);
        assert_eq!(require_ok(layouts.get(a).rust_pass(g.t.view())), Pass::Ref);
        assert!(matches!(layouts.get(b).rust_pass(g.t.view()), Ok(Pass::Scalar { .. })));
        let args = [
            PNode::Bool, PNode::Char, PNode::Uint(UintTy::U8), PNode::Uint(UintTy::U32),
            PNode::Int(IntTy::I32), PNode::Int(IntTy::I64), PNode::Float(blaze_typeck::FloatTy::F64),
        ].map(|node| {
            let ty = g.n(node);
            let id = require_ok(lay(&world, &mut g, &mut layouts, ty));
            [require_some(AbiClass::from_ground(layouts.get(id), g.t.view()))]
        });
        let mut table = ShapeDeduper::new_in(arena.alloc());
        for arg in &args {
            table.push(QuotientKey::new(ItemKey(1), ARM, arg, Ok(PURE)));
        }
        assert_eq!(table.stats().quotient_misses(), 7);
        assert_ne!(AbiClass::Zst { align: 4 }, AbiClass::Zst { align: 8 });
    }

    #[test]
    fn concrete_calls_drop_glue_and_const_values_partition_the_table() {
        let arena = HeapArena::new();
        let a = [crate::InstanceKey(blaze_ids::ContentId([1; 32]))];
        let b = [crate::InstanceKey(blaze_ids::ContentId([2; 32]))];
        let va = [crate::vtable::VtableKey(a[0].0)];
        let vb = [crate::vtable::VtableKey(b[0].0)];
        let args = [pointer(UintTy::U8, true, false)];
        let zero = [0];
        let high = [1u128 << 100];
        let dependencies = [
            Dependencies { calls: &a, ..PURE },
            Dependencies { calls: &b, ..PURE },
            Dependencies { drops: &a, ..PURE },
            Dependencies { drops: &b, ..PURE },
            Dependencies { vtables: &va, ..PURE },
            Dependencies { vtables: &vb, ..PURE },
            Dependencies { constants: &zero, ..PURE },
            Dependencies { constants: &high, ..PURE },
        ];
        let mut table = ShapeDeduper::new_in(arena.alloc());
        for deps in dependencies {
            table.push(QuotientKey::new(ItemKey(1), ARM, &args, Ok(deps)));
        }
        assert_eq!(table.stats().canonical_shapes, 8);
    }

    #[test]
    fn type_id_type_name_unresolved_and_address_taken_are_nominal() {
        let arena = HeapArena::new();
        let mut table = ShapeDeduper::new_in(arena.alloc());
        assert_eq!(table.stats().dedup_ratio(), 0.0);
        for reason in [
            Refusal::TypeId, Refusal::TypeName, Refusal::UnresolvedDispatch,
            Refusal::AddressTaken, Refusal::TrackCaller, Refusal::Intrinsic,
            Refusal::UnknownBody, Refusal::UnknownLayout,
        ] {
            let key = QuotientKey::new(ItemKey(7), ARM, &[], Err(reason));
            let first = table.push(key);
            assert_ne!(first, table.push(key));
        }
        let stats = table.stats();
        assert_eq!(stats.canonical_shapes, 16);
        assert_eq!(stats.ineligible, 16);
        assert_eq!(stats.address_taken, 2);
        assert_eq!(stats.skipped_for_trait_or_typeid, 6);
    }

    fn array<'a>(fields: &'a [Field], size: u64, align: u64) -> Layout<'a> {
        Layout::Aggregate { fields, size, align, niche: None }
    }

    #[test]
    fn native_register_classes_preserve_field_abi() {
        use Eightbyte::{Integer, Sse};
        let float = Scalar::Float(4);
        let uint = Scalar::Integer { bytes: 4, signed: false };
        let fields = |scalar| [0u32, 1, 2, 3].map(|index| Field {
            index, offset: u64::from(index) * 4, scalar,
        });
        let floats = fields(float);
        let ints = fields(uint);
        let f = [array(&floats, 16, 4)];
        let i = [array(&ints, 16, 4)];
        assert_eq!(f[0].passing(ARM), Some(Passing::Homogeneous { member: float, count: 4 }));
        assert_eq!(i[0].passing(ARM), Some(Passing::Words(2)));
        assert_eq!(array(&floats, 16, 1).passing(ARM), Some(Passing::Words(2)));
        assert_eq!(f[0].passing(X86), Some(Passing::Eightbytes([Sse, Sse])));
        assert_eq!(i[0].passing(X86), Some(Passing::Eightbytes([Integer, Integer])));
        for abi in [ARM, X86] {
            assert_ne!(require_ok(QuotientKey::new(ItemKey(2), abi, &f, Ok(PURE))),
                require_ok(QuotientKey::new(ItemKey(2), abi, &i, Ok(PURE))));
        }
        let vectors = [0u32, 1].map(|index| Field {
            index, offset: u64::from(index) * 16, scalar: Scalar::Vector(16),
        });
        let hva = array(&vectors, 32, 16);
        assert_eq!(hva.passing(ARM), Some(Passing::Homogeneous { member: Scalar::Vector(16), count: 2 }));
        assert_eq!(hva.passing(X86), Some(Passing::Memory));
        assert_eq!(array(&ints, 24, 8).passing(ARM), Some(Passing::Indirect));
        assert_eq!(array(&ints, 8, 4).passing(ARM), None);
    }

    #[test]
    fn homogeneous_limit_and_sysv_slot_merging() {
        use Eightbyte::{Integer, Sse, SseUp};
        let doubles = [0u32, 1, 2, 3, 4].map(|index| Field {
            index, offset: u64::from(index) * 8, scalar: Scalar::Float(8),
        });
        for abi in [ARM, TargetAbi::AppleArm64] {
            assert_eq!(array(&doubles[..4], 32, 8).passing(abi),
                Some(Passing::Homogeneous { member: Scalar::Float(8), count: 4 }));
            assert_eq!(array(&doubles, 40, 8).passing(abi), Some(Passing::Indirect));
        }
        let vector = [Field { index: 0, offset: 0, scalar: Scalar::Vector(16) }];
        assert_eq!(array(&vector, 16, 16).passing(X86), Some(Passing::Eightbytes([Sse, SseUp])));
        let mixed = [
            Field { index: 0, offset: 0, scalar: Scalar::Float(4) },
            Field { index: 1, offset: 4, scalar: Scalar::Integer { bytes: 4, signed: true } },
            Field { index: 2, offset: 8, scalar: Scalar::Float(8) },
        ];
        assert_eq!(array(&mixed, 16, 8).passing(X86), Some(Passing::Eightbytes([Integer, Sse])));
        let packed = [mixed[0], Field { offset: 4, ..mixed[2] }];
        assert_eq!(array(&packed, 12, 1).passing(X86), Some(Passing::Memory));
        assert_eq!(array(&mixed, 16, 8).passing(ARM), Some(Passing::Words(2)));
        assert_eq!(Layout::Zst { align: 3 }.passing(ARM), None);
        assert_eq!(Layout::Scalar(Scalar::Float(3)).passing(X86), None);
    }

    #[test]
    fn width_extension_alignment_and_target_are_part_of_identity() {
        let arena = HeapArena::new();
        let args = [
            [Layout::Scalar(Scalar::Integer { bytes: 4, signed: false })],
            [Layout::Scalar(Scalar::Integer { bytes: 8, signed: false })],
            [Layout::Scalar(Scalar::Integer { bytes: 4, signed: true })],
            [Layout::Scalar(Scalar::Float(4))],
            [Layout::Zst { align: 1 }],
            [Layout::Zst { align: 8 }],
        ];
        let mut table = ShapeDeduper::new_in(arena.alloc());
        for arg in &args {
            for abi in [ARM, X86, TargetAbi::AppleArm64] {
                table.push(QuotientKey::new(ItemKey(9), abi, arg, Ok(PURE)));
            }
        }
        assert_eq!(table.stats().canonical_shapes, 18);
        for (i, arg) in args.iter().enumerate() {
            let id = table.push(QuotientKey::new(ItemKey(9), ARM, arg, Ok(PURE)));
            assert_eq!(id, CanonicalShapeId(i * 3));
        }
    }

    #[test]
    fn niche_encoding_and_field_order_survive_erasure() {
        let scalar = Scalar::Integer { bytes: 4, signed: false };
        let fields = [
            Field { index: 0, offset: 0, scalar },
            Field { index: 1, offset: 4, scalar },
        ];
        let swapped = [Field { index: 1, ..fields[0] }, Field { index: 0, ..fields[1] }];
        let niche = Niche {
            offset: 0, start: 0, first_variant: 0, last_variant: 0, untagged_variant: 1,
        };
        let args = [
            [Layout::Aggregate { size: 8, align: 4, fields: &fields, niche: Some(niche) }],
            [Layout::Aggregate { size: 8, align: 4, fields: &fields,
                niche: Some(Niche { offset: 4, ..niche }) }],
            [Layout::Aggregate { size: 8, align: 4, fields: &fields,
                niche: Some(Niche { start: 1, ..niche }) }],
            [array(&fields, 8, 4)],
            [array(&swapped, 8, 4)],
        ];
        let arena = HeapArena::new();
        let mut table = ShapeDeduper::new_in(arena.alloc());
        for arg in &args {
            table.push(QuotientKey::new(ItemKey(4), ARM, arg, Ok(PURE)));
        }
        assert_eq!(table.stats().canonical_shapes, 5);
        assert_eq!(table.stats().ineligible, 0);
        let malformed = Layout::Aggregate { size: 8, align: 4, fields: &fields,
            niche: Some(Niche { offset: 2, ..niche }) };
        assert_eq!(malformed.passing(ARM), None);
    }

    #[test]
    fn lowered_shapes_require_exact_verified_lir_and_resolved_callees() {
        use crate::compiled_world::{AirRow, CheckedBodyRow, CompiledWorldBuilder, OutlineRow};
        use blaze_lir::builder::{Param, Variadic};
        use blaze_lir::func::{Conv, RefKind};
        use blaze_lir::{BlockKind, Builder, Flags, Full, Ty};
        let arena = HeapArena::new();
        let alloc = arena.alloc();
        let mut builder = Builder::<_, Full>::new_in(64, alloc);
        let params = [Param::of(Ty::PTR)];
        let sig = builder.sig(Conv::C, Variadic::No, &params, &params);
        builder.set_signature(sig);
        let entry = builder.create_block(BlockKind::Normal);
        builder.begin(entry);
        let x = builder.param(Ty::PTR);
        let target = builder.reference(RefKind::Func, 0);
        let result = builder.call(Flags::NONE, target, sig, &[x]);
        builder.ret(&[result]);
        let f = require_ok(builder.finish_verified());
        let mut table = ShapeDeduper::new_in(alloc);
        let mut world = CompiledWorldBuilder::new_in(alloc);
        require_ok(world.push_outline(OutlineRow { item_key: 1, parent_item: u32::MAX, ..OutlineRow::default() }));
        for id in 0..2 {
            require_ok(world.push_checked_body(CheckedBodyRow::default(), &[], &[], &[], &[], &[]));
            require_ok(world.push_air(AirRow { fn_id: id, ..AirRow::default() }, &[], &[WorldFnId(id)]));
        }
        let view = require_ok(world.view());
        let deps = require_some(view.fn_emit_view(WorldFnId(0))).air_deps;
        let different = require_some(view.fn_emit_view(WorldFnId(1))).air_deps;
        let original = |_| Some((f.verified(), deps));
        let first = table.push_lowered(ARM, f.verified(), deps, original);
        assert_eq!(first, table.push_lowered(ARM, f.verified(), deps, original));
        assert_ne!(first, table.push_lowered(ARM, f.verified(), different, original));
        let mut other_abi = f.view().to_func_in(alloc);
        other_abi.sigs[0].conv = require_some((0..=u8::MAX).find(|&tag| Conv::from_byte(tag) == Some(Conv::PreserveMost)));
        let other_abi = require_ok(blaze_lir::VerifiedFunc::new(other_abi));
        assert_ne!(first, table.push_lowered(ARM, other_abi.verified(), deps, original));
        let mut changed = f.view().to_func_in(alloc);
        // Deliberate bucket collision: features are outside the probe hash.
        changed.features.extend_from_slice(b"+neon");
        let changed = require_ok(blaze_lir::VerifiedFunc::new(changed));
        assert_ne!(first, table.push_lowered(ARM, changed.verified(), deps, original));
        assert_eq!(table.stats().canonical_shapes, 4);
        assert_eq!(table.stats().ineligible, 1);
    }
}
