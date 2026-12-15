//! Session-local shape interning. The caller supplies *all* arguments in declaration
//! order and a proof about the body, independently of layout. Hashes only select
//! buckets. Neither a layout digest nor a matching signature proves body equality.
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::alloc::Allocator;
use core::hash::{Hash, Hasher};

use blaze_own::Vec;
use blaze_typeck::{ItemKey, StableHasher};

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
    Integer { bytes: u8, signed: bool },
    Float(u8),
    Vector(u8),
    Pointer { nonnull: bool },
}

impl Scalar {
    fn bytes(self) -> Option<u64> {
        match self {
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
pub enum Layout<'a> {
    Zst { align: u64 },
    Scalar(Scalar),
    /// Raw pointers allow null. References, NonNull, Box and function pointers
    /// require non-null data. Owning pointers also need an independent drop proof.
    Pointer { nonnull: bool, metadata: Metadata },
    Aggregate { size: u64, align: u64, fields: &'a [Field], niche: Option<Niche> },
}

impl Layout<'_> {
    /// Project a *ground*, native 64-bit Rust argument. In particular, a
    /// pointer-sized struct does not necessarily use a pointer register.
    /// Only inherit a transparent wrapper's shape if rust_pass agrees. This
    /// projects the argument itself. Prove any enclosing ADT layout separately,
    /// including top-byte eligibility and discriminant encoding.
    pub fn from_ground(
        layout: &crate::layout::Layout,
        ground: blaze_typeck::PTys<'_>,
    ) -> Option<Self> {
        use crate::abi::Pass;
        use crate::layout::{Prim, Variants, WrappingRange};
        if layout.uninhabited || layout.niche_scalar
            || !matches!(layout.variants, Variants::Single { .. })
        {
            return None;
        }
        let pass = layout.rust_pass(ground).ok()?;
        if pass == Pass::Ignore {
            return Some(Self::Zst { align: layout.align_bytes() });
        }
        let (scalar, metadata) = match pass {
            Pass::Scalar { ty, .. } => {
                let scalar = layout.scalar?;
                let bytes = scalar.prim.size();
                if layout.size != bytes || layout.align_bytes() != bytes {
                    return None;
                }
                if scalar.prim == Prim::Ptr && ty != blaze_lir::Ty::PTR {
                    return None;
                }
                let metadata = if matches!(ground.node(layout.call_ty).ok()?, blaze_typeck::PNode::FnPtr(..)) {
                    Metadata::Function
                } else {
                    Metadata::Thin
                };
                (scalar, metadata)
            }
            Pass::Wide { .. } => {
                let (data, meta) = layout.pair?;
                if layout.size != 16 || data.prim != Prim::Ptr || layout.align_bytes() != 8
                    || meta.valid != WrappingRange::full(64)
                {
                    return None;
                }
                let metadata = if meta.prim == Prim::Ptr {
                    Metadata::Vtable
                } else if meta.prim == (Prim::Int { bytes: 8, signed: false }) {
                    Metadata::Length
                } else {
                    return None;
                };
                (data, metadata)
            }
            Pass::Ignore | Pass::Ref | Pass::Memory { .. } | Pass::Words { .. }
            | Pass::Hfa { .. } => return None,
        };
        let bytes = scalar.prim.size();
        let full = WrappingRange::full((bytes * 8) as u32);
        if scalar.prim == Prim::Ptr {
            if scalar.valid.end != full.end || scalar.valid.start > 1 {
                return None;
            }
            return Some(Self::Pointer { nonnull: scalar.valid.start == 1, metadata });
        }
        if scalar.valid != full {
            return None;
        }
        match scalar.prim {
            Prim::Int { bytes, signed } => Some(Self::Scalar(Scalar::Integer { bytes, signed })),
            Prim::F16 | Prim::F32 | Prim::F64 | Prim::F128 => Some(Self::Scalar(Scalar::Float(bytes as u8))),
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
            if let Some(n) = niche && n.offset == field.offset {
                let mask = crate::layout::mask((bytes * 8) as u32);
                let span = n.last_variant.checked_sub(n.first_variant)?;
                valid_niche = !matches!(field.scalar, Scalar::Vector(_))
                    && n.start <= mask && u128::from(span) < mask
                    && !(n.first_variant..=n.last_variant).contains(&n.untagged_variant);
            }
            memory |= field.offset % bytes != 0;
            if !memory {
                let first = (field.offset / 8) as usize;
                let last = ((end - 1) / 8) as usize;
                for (i, slot) in slots[first..=last].iter_mut().enumerate() {
                    match field.scalar {
                        Scalar::Pointer { .. } | Scalar::Integer { .. } => *slot = Integer,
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
                    Passing::Homogeneous { member, count: fields.len() as u8 }
                } else if size > 16 {
                    Passing::Indirect
                } else {
                    Passing::Words(size.div_ceil(8) as u8)
                }
            }
        })
    }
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
pub struct AbiShapeKey<'a> {
    owner: ItemKey,
    target: TargetAbi,
    args: &'a [Layout<'a>],
    dependencies: Dependencies<'a>,
}

impl<'a> AbiShapeKey<'a> {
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
        if args.len() > 64 || args.iter().any(|arg| arg.passing(target).is_none()) {
            return Err(Refusal::UnknownLayout);
        }
        Ok(Self { owner, target, args, dependencies })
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
    /// Fraction of bodies saved, zero for an empty session.
    pub fn dedup_ratio(&self) -> f64 {
        (self.nominal_instances - self.canonical_shapes) as f64 / self.nominal_instances.max(1) as f64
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
    key: AbiShapeKey<'a>,
    representative: CanonicalShapeId,
    hash: usize,
    next: usize,
}

/// Dense nominal IDs are assigned in input order, exactly once per instance.
/// Representatives are always earlier rows or the row itself, never chains.
/// Only eligible rows occupy the index. Its capacity follows eligible shapes.
pub struct ShapeDeduper<'a, A: Allocator> {
    aliases: Vec<CanonicalShapeId, A>,
    keys: Vec<Entry<'a>, A>,
    slots: Vec<usize, A>,
    stats: Stats,
}

impl<'a, A: Allocator + Copy> ShapeDeduper<'a, A> {
    pub fn new_in(alloc: A) -> Self {
        Self {
            aliases: Vec::new_in(alloc),
            keys: Vec::new_in(alloc),
            slots: Vec::new_in(alloc),
            stats: Stats::default(),
        }
    }

    pub fn stats(&self) -> Stats {
        self.stats
    }

    pub fn representative(&self, nominal: usize) -> Option<CanonicalShapeId> {
        self.aliases.get(nominal).copied()
    }

    pub fn dedup_ratio(&self) -> f64 {
        self.stats.dedup_ratio()
    }

    pub fn push(&mut self, decision: Result<AbiShapeKey<'a>, Refusal>) -> CanonicalShapeId {
        self.push_checked(decision, |_| true)
    }

    /// A late verifier may veto a candidate (e.g. different lowering facts).
    /// A vetoed row stays nominal and cannot become a new alias target.
    pub fn push_checked(
        &mut self,
        decision: Result<AbiShapeKey<'a>, Refusal>,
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
                if self.keys.len() * 2 >= self.slots.len() {
                    let len = (self.slots.len() * 2).max(16);
                    self.slots.clear();
                    self.slots.resize(len, 0);
                    for (index, entry) in self.keys.iter_mut().enumerate() {
                        let slot = entry.hash & (len - 1);
                        entry.next = self.slots[slot];
                        self.slots[slot] = index + 1;
                    }
                }
                let mut state = BucketHash(StableHasher::new("blaze.shape-mono.v1"));
                key.hash(&mut state);
                let hash = state.finish() as usize;
                let slot = hash & (self.slots.len() - 1);
                let mut row = self.slots[slot];
                let mut probes = 0;
                while row != 0 {
                    let entry = &self.keys[row - 1];
                    if entry.hash == hash && entry.key == key {
                        break;
                    }
                    probes += 1;
                    row = entry.next;
                }
                // Doubling only splits buckets. Bound every chain even for
                // adversarial inputs, leaving overflow instances nominal.
                if row != 0 {
                    let candidate = self.keys[row - 1].representative;
                    if verify(candidate.0) {
                        id = candidate;
                    } else {
                        self.stats.ineligible += 1;
                    }
                } else if probes < 32 {
                    self.keys.push(Entry { key, representative: nominal, hash, next: self.slots[slot] });
                    self.slots[slot] = self.keys.len();
                } else {
                    self.stats.ineligible += 1;
                }
            }
        }
        self.stats.nominal_instances += 1;
        self.stats.canonical_shapes += u64::from(id == nominal);
        self.aliases.push(id);
        id
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::layout::tests::{F, G, World, lay};
    use crate::layout::{Layouts, ReprAttrs};
    use blaze_own::HeapArena;
    use blaze_typeck::{Mutbl, PNode, UintTy};

    const PURE: Dependencies<'static> = Dependencies {
        calls: &[], drops: &[], vtables: &[], constants: &[],
    };
    const ARM: TargetAbi = TargetAbi::Aapcs64;
    const X86: TargetAbi = TargetAbi::SysV64;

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
        let id = lay(&World::default(), &mut ground, &mut layouts, arg).unwrap();
        Layout::from_ground(layouts.get(id), ground.t.view()).unwrap()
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
        let bounds = g.t.intern_list(&[start, end]).unwrap();
        let valid = g.n(PNode::Pat(raw, bounds));
        let sig = g.t.intern_list(&[byte]).unwrap();
        let code = g.n(PNode::FnPtr(sig, blaze_typeck::FnPtrHeader::RUST));
        let reference = g.r(byte);
        let nn = g.adt(wrapper, &[valid]);
        let bx = g.adt(boxed, &[valid]);
        for ty in [raw, reference, nn, bx, code] {
            let id = lay(&world, &mut g, &mut layouts, ty).unwrap();
            let shape = Layout::from_ground(layouts.get(id), g.t.view()).unwrap();
            let metadata = if ty == code { Metadata::Function } else { Metadata::Thin };
            assert_eq!(shape, Layout::Pointer { nonnull: ty != raw, metadata });
            let opt = g.adt(option, &[ty]);
            let opt_id = lay(&world, &mut g, &mut layouts, opt).unwrap();
            assert_eq!(layouts.get(opt_id).size, if ty == raw { 16 } else { 8 });
            assert_eq!(Layout::from_ground(layouts.get(opt_id), g.t.view()), None);
            let wrapped = g.adt(wrapper, &[opt]);
            let wrapped_id = lay(&world, &mut g, &mut layouts, wrapped).unwrap();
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
        let first = table.push(AbiShapeKey::new(len, ARM, &a, Ok(PURE)));
        assert_eq!(first, table.push(AbiShapeKey::new(len, ARM, &b, Ok(PURE))));
        assert_eq!(table.stats().canonical_shapes, 1);
        let some = table.push(AbiShapeKey::new(is_some, ARM, &ra, Ok(PURE)));
        assert_eq!(some, table.push(AbiShapeKey::new(is_some, ARM, &rb, Ok(PURE))));
        assert_ne!(some, table.push(AbiShapeKey::new(is_some, ARM, &a, Ok(PURE))));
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
    fn concrete_calls_drop_glue_and_const_values_partition_the_table() {
        let arena = HeapArena::new();
        let a = [crate::InstanceKey(blaze_ids::ContentId([1; 32]))];
        let b = [crate::InstanceKey(blaze_ids::ContentId([2; 32]))];
        let va = [crate::vtable::VtableKey(a[0].0)];
        let vb = [crate::vtable::VtableKey(b[0].0)];
        let args = [pointer(UintTy::U8, true, false)];
        let mut table = ShapeDeduper::new_in(arena.alloc());
        for deps in [
            Dependencies { calls: &a, ..PURE },
            Dependencies { calls: &b, ..PURE },
            Dependencies { drops: &a, ..PURE },
            Dependencies { drops: &b, ..PURE },
            Dependencies { vtables: &va, ..PURE },
            Dependencies { vtables: &vb, ..PURE },
            Dependencies { constants: &[0], ..PURE },
            Dependencies { constants: &[1 << 100], ..PURE },
        ] {
            table.push(AbiShapeKey::new(ItemKey(1), ARM, &args, Ok(deps)));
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
            let key = AbiShapeKey::new(ItemKey(7), ARM, &[], Err(reason));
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
            assert_ne!(AbiShapeKey::new(ItemKey(2), abi, &f, Ok(PURE)).unwrap(),
                AbiShapeKey::new(ItemKey(2), abi, &i, Ok(PURE)).unwrap());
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
                table.push(AbiShapeKey::new(ItemKey(9), abi, arg, Ok(PURE)));
            }
        }
        assert_eq!(table.stats().canonical_shapes, 18);
        for (i, arg) in args.iter().enumerate() {
            let id = table.push(AbiShapeKey::new(ItemKey(9), ARM, arg, Ok(PURE)));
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
            table.push(AbiShapeKey::new(ItemKey(4), ARM, arg, Ok(PURE)));
        }
        assert_eq!(table.stats().canonical_shapes, 5);
        assert_eq!(table.stats().ineligible, 0);
        let malformed = Layout::Aggregate { size: 8, align: 4, fields: &fields,
            niche: Some(Niche { offset: 2, ..niche }) };
        assert_eq!(malformed.passing(ARM), None);
    }

    #[test]
    fn whole_body_outline_requires_source_and_exact_verified_lir() {
        use blaze_lir::builder::{Param, Variadic};
        use blaze_lir::func::Conv;
        use blaze_lir::{BlockKind, Builder, Full, Ty};
        let arena = HeapArena::new();
        let alloc = arena.alloc();
        let mut builder = Builder::<_, Full>::new_in(64, alloc);
        let params = [Param::of(Ty::PTR)];
        let sig = builder.sig(Conv::C, Variadic::No, &params, &params);
        builder.set_signature(sig);
        let entry = builder.create_block(BlockKind::Normal);
        builder.begin(entry);
        let x = builder.param(Ty::PTR);
        builder.ret(&[x]);
        let f = builder.finish_verified().unwrap();
        let mut table = ShapeDeduper::new_in(alloc);
        let decl = || Ok((ItemKey(5), false));
        let original = |_| Some(f.verified());
        let first = table.push_pointer_outline(ARM, f.verified(), decl, original);
        assert_eq!(first, table.push_pointer_outline(ARM, f.verified(), decl, original));
        assert_ne!(first, table.push_pointer_outline(ARM, f.verified(),
            || Err(Refusal::UnknownBody), original));
        let mut changed = f.view().to_func_in(alloc);
        changed.head.attrs |= blaze_lir::func::FnAttrs::COLD;
        let changed = blaze_lir::VerifiedFunc::new(changed).unwrap();
        assert_ne!(first, table.push_pointer_outline(ARM, changed.verified(), decl, |_| Some(f.verified())));
        assert_eq!(table.stats().canonical_shapes, 3);
    }
}
