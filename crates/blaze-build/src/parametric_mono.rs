//! Cross-crate sharing within one compilation world. Supply the checked head and
//! every type argument in head order. Non-type substitutions and code revisions
//! must already be fixed by the enclosing instance cache. Nominal hashes must
//! identify types uniquely in that world (resolve collisions before lookup).
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use blaze_ids::{ContentId, Hasher};
use blaze_typeck::ItemKey;
pub use blaze_typeck::parametric::ParametricBitMask as ParametricHeadFlags;
pub use crate::shape_mono::{AbiClass, Metadata, Scalar, TargetAbi};

/// The instantiated destructor's code identity, including its substitutions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DropGlueId {
    None,
    Glue(ContentId),
}

/// A ground argument. Alignment is in bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AbiLayoutDesc<'a> {
    pub size: u64,
    pub align: u64,
    pub abi_class: AbiClass<'a>,
    pub drop_glue_id: DropGlueId,
    pub nominal_type_hash: u64,
}

impl AbiLayoutDesc<'static> {
    /// Use the same target layout projection as session-local shape interning.
    pub fn from_ground(
        layout: &crate::layout::Layout,
        ground: blaze_typeck::PTys<'_>,
        drop_glue_id: DropGlueId,
        nominal_type_hash: u64,
    ) -> Option<Self> {
        Some(Self {
            size: layout.size,
            align: layout.align_bytes(),
            abi_class: AbiClass::from_ground(layout, ground)?,
            drop_glue_id,
            nominal_type_hash,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CollapseRefusalReason {
    NotParametricInHead { param_index: usize },
    ParamCountMismatch,
    LayoutSizeMismatch { param_index: usize },
    LayoutAlignMismatch { param_index: usize },
    AbiClassMismatch { param_index: usize },
    DropGlueMismatch { param_index: usize },
    CalleeMismatch,
    TargetMismatch,
    UnsupportedLayout { param_index: usize },
}

#[must_use]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CollapseDecision<'a> {
    Collapsed(CrossCrateQuotientKey<'a>),
    Refused(CollapseRefusalReason),
}

/// A head read once for any number of instantiations.
#[must_use]
#[derive(Clone, Copy, Debug)]
pub struct HeadParametricOracle {
    callee: ItemKey,
    target: TargetAbi,
    arity: usize,
    flags: ParametricHeadFlags,
}

/// Borrow the original rows to avoid allocating a second argument list.
/// Equality compares the projected components even on a digest collision.
#[must_use]
#[derive(Clone, Copy, Debug)]
pub struct CrossCrateQuotientKey<'a> {
    digest: ContentId,
    head: HeadParametricOracle,
    args: &'a [AbiLayoutDesc<'a>],
}

impl CrossCrateQuotientKey<'_> {
    pub fn digest(&self) -> ContentId {
        self.digest
    }
}

impl core::hash::Hash for CrossCrateQuotientKey<'_> {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        state.write(&self.digest.0);
    }
}

impl PartialEq for CrossCrateQuotientKey<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.digest == other.digest && self.head.compare(self.args, other.head, other.args).is_ok()
    }
}

impl Eq for CrossCrateQuotientKey<'_> {}

impl HeadParametricOracle {
    /// Use the declaration's type arity, independent of the supplied substitution.
    pub fn new(callee: ItemKey, target: TargetAbi, arity: usize, flags: ParametricHeadFlags) -> Self {
        Self { callee, target, arity, flags }
    }

    /// Compare before hashing so a refusal needs no digest and success needs only one.
    #[must_use = "only a collapsed key permits sharing"]
    pub fn can_collapse_from_heads<'a>(
        self,
        left: &'a [AbiLayoutDesc<'a>],
        other: Self,
        right: &[AbiLayoutDesc<'_>],
    ) -> CollapseDecision<'a> {
        match self.compare(left, other, right).and_then(|()| self.key(left)) {
            Ok(key) => CollapseDecision::Collapsed(key),
            Err(reason) => CollapseDecision::Refused(reason),
        }
    }

    fn compare(
        self,
        left: &[AbiLayoutDesc<'_>],
        other: Self,
        right: &[AbiLayoutDesc<'_>],
    ) -> Result<(), CollapseRefusalReason> {
        use CollapseRefusalReason::{
            AbiClassMismatch, CalleeMismatch, DropGlueMismatch, LayoutAlignMismatch,
            LayoutSizeMismatch, NotParametricInHead, ParamCountMismatch, TargetMismatch,
        };
        if self.callee != other.callee {
            return Err(CalleeMismatch);
        }
        if self.target != other.target {
            return Err(TargetMismatch);
        }
        if left.len() != self.arity || right.len() != other.arity || self.arity != other.arity {
            return Err(ParamCountMismatch);
        }
        for (param_index, (a, b)) in left.iter().zip(right).enumerate() {
            let erased = self.flags.is_parametric(param_index);
            if erased != other.flags.is_parametric(param_index)
                || (!erased && a.nominal_type_hash != b.nominal_type_hash)
            {
                return Err(NotParametricInHead { param_index });
            }
            if a.size != b.size {
                return Err(LayoutSizeMismatch { param_index });
            }
            if a.align != b.align {
                return Err(LayoutAlignMismatch { param_index });
            }
            if a.abi_class != b.abi_class {
                return Err(AbiClassMismatch { param_index });
            }
            if a.drop_glue_id != b.drop_glue_id {
                return Err(DropGlueMismatch { param_index });
            }
        }
        Ok(())
    }

    /// Domain-separated BLAKE3 over fixed-width little-endian components.
    pub fn key<'a>(
        self, args: &'a [AbiLayoutDesc<'a>],
    ) -> Result<CrossCrateQuotientKey<'a>, CollapseRefusalReason> {
        if args.len() != self.arity {
            return Err(CollapseRefusalReason::ParamCountMismatch);
        }
        let mut h = Hasher::new("blaze-build parametric quotient 1");
        h.update(&self.callee.0.to_le_bytes());
        h.update(&[match self.target {
            TargetAbi::AppleArm64 => 0,
            TargetAbi::Aapcs64 => 1,
            TargetAbi::SysV64 => 2,
            TargetAbi::WindowsArm64 => 3,
        }]);
        let count = u64::try_from(args.len()).map_err(|_| CollapseRefusalReason::ParamCountMismatch)?;
        h.update(&count.to_le_bytes());
        for (param_index, arg) in args.iter().enumerate() {
            // Function pointer metadata omits the full calling signature.
            if !arg.align.is_power_of_two() || arg.size % arg.align != 0
                || arg.abi_class.passing(self.target).is_none()
                || matches!(arg.abi_class, AbiClass::Pointer { metadata: Metadata::Function, .. })
            {
                return Err(CollapseRefusalReason::UnsupportedLayout { param_index });
            }
            h.update(&arg.size.to_le_bytes()).update(&arg.align.to_le_bytes());
            write_class(&mut h, arg.abi_class)
                .ok_or(CollapseRefusalReason::UnsupportedLayout { param_index })?;
            match arg.drop_glue_id {
                DropGlueId::None => h.update(&[0]),
                DropGlueId::Glue(id) => h.update(&[1]).id(&id),
            };
            if self.flags.is_parametric(param_index) {
                h.update(&[0]);
            } else {
                h.update(&[1]).update(&arg.nominal_type_hash.to_le_bytes());
            }
        }
        Ok(CrossCrateQuotientKey { digest: h.finish(), head: self, args })
    }
}

// Explicit discriminants keep the format independent of Rust's derived Hash.
fn write_scalar(h: &mut Hasher, scalar: Scalar) {
    match scalar {
        Scalar::Bool => h.update(&[0]),
        Scalar::Char => h.update(&[1]),
        Scalar::Integer { bytes, signed } => h.update(&[2, bytes, u8::from(signed)]),
        Scalar::Float(bytes) => h.update(&[3, bytes]),
        Scalar::Vector(bytes) => h.update(&[4, bytes]),
        Scalar::Pointer { nonnull } => h.update(&[5, u8::from(nonnull)]),
    };
}

fn write_class(h: &mut Hasher, class: AbiClass<'_>) -> Option<()> {
    match class {
        AbiClass::Zst { align } => {
            h.update(&[0]).update(&align.to_le_bytes());
        }
        AbiClass::Scalar(scalar) => {
            h.update(&[1]);
            write_scalar(h, scalar);
        }
        AbiClass::Pointer { nonnull, metadata } => {
            let tag = match metadata {
                Metadata::Thin => 0,
                Metadata::Function => 1,
                Metadata::Length => 2,
                Metadata::Vtable => 3,
            };
            h.update(&[2, u8::from(nonnull), tag]);
        }
        AbiClass::Aggregate { size, align, fields, niche } => {
            h.update(&[3]).update(&size.to_le_bytes()).update(&align.to_le_bytes());
            h.update(&u64::try_from(fields.len()).ok()?.to_le_bytes());
            for field in fields {
                h.update(&field.index.to_le_bytes()).update(&field.offset.to_le_bytes());
                write_scalar(h, field.scalar);
            }
            if let Some(n) = niche {
                h.update(&[1]).update(&n.offset.to_le_bytes()).update(&n.start.to_le_bytes());
                h.update(&n.first_variant.to_le_bytes()).update(&n.last_variant.to_le_bytes());
                h.update(&n.untagged_variant.to_le_bytes());
            } else {
                h.update(&[0]);
            }
        }
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::{
        AbiClass, AbiLayoutDesc, CollapseDecision, CollapseRefusalReason, ContentId, DropGlueId,
        HeadParametricOracle, ItemKey, Metadata, ParametricHeadFlags, Scalar, TargetAbi,
    };
    use CollapseDecision::{Collapsed, Refused};
    use CollapseRefusalReason::{
        AbiClassMismatch, CalleeMismatch, DropGlueMismatch, LayoutAlignMismatch,
        LayoutSizeMismatch, NotParametricInHead, ParamCountMismatch, TargetMismatch, UnsupportedLayout,
    };

    fn oracle(arity: usize, mask: u64) -> HeadParametricOracle {
        HeadParametricOracle::new(ItemKey(42), TargetAbi::AppleArm64, arity, ParametricHeadFlags::from_raw(mask))
    }

    fn ptr(nominal_type_hash: u64) -> AbiLayoutDesc<'static> {
        AbiLayoutDesc {
            size: 8,
            align: 8,
            abi_class: AbiClass::Pointer { nonnull: false, metadata: Metadata::Thin },
            drop_glue_id: DropGlueId::None,
            nominal_type_hash,
        }
    }

    #[test]
    fn swap_slice_erases_pointer_identity_only_with_a_proof() {
        use blaze_typeck::parametric::{
            LayoutIntrinsicKind, NominalOptOutMask, ParametricBodyEvidence, ParametricBodyUse,
            ParametricDecl, ParametricIntrinsic, check_parametric_body,
        };
        let decl = ParametricDecl {
            arity: 1,
            required: ParametricHeadFlags::all_for_arity(1),
            nominal: NominalOptOutMask::default(),
        };
        let uses = [ParametricBodyUse::Intrinsic {
            intrinsic: ParametricIntrinsic::Layout(LayoutIntrinsicKind::SizeOf),
            params: &[0],
            span: blaze_typeck::Range { start: 0, end: 8 },
        }];
        let proof = match check_parametric_body(decl, ParametricBodyEvidence::Complete(&uses)) {
            Ok(proof) => proof,
            Err(err) => panic!("parametric proof failed: {err:?}"),
        };
        let a = [ptr(0)];
        let b = [ptr(u64::MAX)];
        let swap = HeadParametricOracle::new(ItemKey(42), TargetAbi::AppleArm64, decl.arity, proof.parametric);
        let nominal = oracle(1, 0);
        let Ok(swap_b) = swap.key(&b) else { panic!("missing swap key for b") };
        let Ok(swap_a) = swap.key(&a) else { panic!("missing swap key for a") };
        let Ok(nominal_a) = nominal.key(&a) else { panic!("missing nominal key for a") };
        let Ok(nominal_b) = nominal.key(&b) else { panic!("missing nominal key for b") };
        let pair = [a[0], a[0]];
        let Ok(pair_key) = oracle(2, 3).key(&pair) else { panic!("missing pair key") };
        assert_eq!(swap.can_collapse_from_heads(&a, swap, &b), Collapsed(swap_b));
        assert_ne!(swap_a.digest(), nominal_a.digest());
        assert_ne!(swap_a.digest(), pair_key.digest());
        assert_ne!(nominal_a.digest(), nominal_b.digest());
        assert_eq!(swap.can_collapse_from_heads(&a, nominal, &b), Refused(NotParametricInHead { param_index: 0 }));
        assert_eq!(swap.can_collapse_from_heads(&a, swap, &[]), Refused(ParamCountMismatch));
        let other = HeadParametricOracle { callee: ItemKey(43), ..swap };
        assert_eq!(swap.can_collapse_from_heads(&a, other, &b), Refused(CalleeMismatch));
        let sysv = HeadParametricOracle { target: TargetAbi::SysV64, ..swap };
        assert_eq!(swap.can_collapse_from_heads(&a, sysv, &b), Refused(TargetMismatch));
        let windows = HeadParametricOracle { target: TargetAbi::WindowsArm64, ..swap };
        for target in [TargetAbi::AppleArm64, TargetAbi::Aapcs64, TargetAbi::SysV64] {
            let other = HeadParametricOracle { target, ..swap };
            assert_ne!(windows.key(&a).unwrap().digest(), other.key(&a).unwrap().digest());
            assert_eq!(windows.can_collapse_from_heads(&a, other, &b), Refused(TargetMismatch));
        }
    }

    #[test]
    fn layout_and_drop_are_independent_observations() -> Result<(), CollapseRefusalReason> {
        let head = oracle(1, 1);
        let int = AbiLayoutDesc {
            abi_class: AbiClass::Scalar(Scalar::Integer { bytes: 8, signed: true }),
            ..ptr(1)
        };
        let glue = |byte| DropGlueId::Glue(ContentId([byte; 32]));
        let drop_a = AbiLayoutDesc { drop_glue_id: glue(0), ..int };
        let drop_b = AbiLayoutDesc { drop_glue_id: glue(1), ..int };
        for (a, b, reason) in [
            (int, AbiLayoutDesc { size: 16, ..int }, LayoutSizeMismatch { param_index: 0 }),
            (int, AbiLayoutDesc { align: 4, ..int }, LayoutAlignMismatch { param_index: 0 }),
            (int, AbiLayoutDesc { abi_class: AbiClass::Scalar(Scalar::Float(8)), ..int },
                AbiClassMismatch { param_index: 0 }),
            (int, ptr(2), AbiClassMismatch { param_index: 0 }),
            (int, drop_a, DropGlueMismatch { param_index: 0 }),
            (drop_a, drop_b, DropGlueMismatch { param_index: 0 }),
        ] {
            assert_eq!(head.can_collapse_from_heads(&[a], head, &[b]), Refused(reason));
            assert_ne!(head.key(&[a])?.digest(), head.key(&[b])?.digest());
        }
        Ok(())
    }

    #[test]
    fn map_retains_key_identity_even_when_value_is_erased() -> Result<(), CollapseRefusalReason> {
        let map = oracle(2, 0b10);
        assert_eq!(map.key(&[ptr(1)]), Err(ParamCountMismatch));
        assert_eq!(map.can_collapse_from_heads(&[ptr(1)], map, &[ptr(1)]), Refused(ParamCountMismatch));
        let left = [ptr(1), ptr(2)];
        let right = [ptr(1), ptr(3)];
        assert_eq!(map.key(&left), map.key(&right));
        assert_eq!(map.can_collapse_from_heads(&left, map, &right), Collapsed(map.key(&right)?));
        let different = [ptr(4), ptr(3)];
        assert_eq!(map.can_collapse_from_heads(&left, map, &different),
            Refused(NotParametricInHead { param_index: 0 }));
        // Even a deliberately forged digest collision cannot authorize sharing.
        let mut forged = map.key(&different)?;
        let original = map.key(&left)?;
        forged.digest = original.digest;
        assert_ne!(original, forged);
        Ok(())
    }

    #[test]
    fn no_shift_wraparound_after_parameter_63() -> Result<(), CollapseRefusalReason> {
        let head = oracle(65, u64::MAX);
        let left = [ptr(0); 65];
        let mut right = left;
        right[63] = ptr(1);
        assert_eq!(head.key(&left), head.key(&right));
        right[64] = ptr(2);
        assert_eq!(head.can_collapse_from_heads(&left, head, &right),
            Refused(NotParametricInHead { param_index: 64 }));
        assert_ne!(head.key(&left)?.digest(), head.key(&right)?.digest());
        Ok(())
    }

    #[test]
    fn aggregate_fields_affect_the_key_and_unsupported_layouts_fail_closed() -> Result<(), CollapseRefusalReason> {
        use crate::shape_mono::Field;
        let head = oracle(1, 1);
        let fields = [Field { index: 0, offset: 0, scalar: Scalar::Float(8) }];
        let other = [Field { index: 1, ..fields[0] }];
        let mut arg = ptr(1);
        arg.abi_class = AbiClass::Aggregate { size: 8, align: 8, fields: &fields, niche: None };
        let mut changed = arg;
        changed.abi_class = AbiClass::Aggregate { size: 8, align: 8, fields: &other, niche: None };
        assert_ne!(head.key(&[arg])?.digest(), head.key(&[changed])?.digest());
        arg.align = 0;
        assert_eq!(head.can_collapse_from_heads(&[arg], head, &[arg]),
            Refused(UnsupportedLayout { param_index: 0 }));
        Ok(())
    }
}
