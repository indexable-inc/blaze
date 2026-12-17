//! Keep `RawEnumLayout` in a separate module so the Stage-0 compiler can skip Blaze's
//! `using alloc: Alloc<'_>` syntax.

#![blaze::sans_io]

use blaze_ids::Hasher;
use blaze_own::cap::{String as CapString, Vec as CapVec};
use blaze_own::{Alloc, Arena, Bump, DropWith, TextHead};

use super::{
    HotReloadRefused, MAX_LAYOUT_VARIANTS, ReflectedFieldInfo, TYPE_LAYOUT_DOMAIN, TypeLayoutId,
    usize_to_u64, validate_layout_fields,
};

/// Input descriptor for one variant passed to [`RawEnumLayout::try_new`]. Zero stored allocator.
#[derive(Clone, Copy)]
pub struct RawVariantSpec<'a> {
    pub name: &'a str,
    pub discriminant: i64,
    pub payload_offset: usize,
    pub fields: &'a [ReflectedFieldInfo],
}

/// One variant descriptor inside a [`RawEnumLayout`]. Zero stored allocator bytes:
/// `name_start..name_end` indexes into `RawEnumLayout::variant_names` and
/// `fields_start..fields_end` indexes into `RawEnumLayout::variant_fields`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct RawVariantLayout {
    pub name_start: usize,
    pub name_end: usize,
    pub discriminant: i64,
    pub payload_offset: usize,
    pub fields_start: usize,
    pub fields_end: usize,
}

/// Verified in-memory layout descriptor of an enum used in hot-reloaded state.
/// Zero stored allocator bytes: allocated via `using alloc: Alloc<'_>` and torn down via
/// [`RawEnumLayout::free`], [`RawEnumLayout::drop_in_bump`], or [`DropWith`].
#[blaze::linear]
pub struct RawEnumLayout {
    pub name: CapString,
    pub size: usize,
    pub align: usize,
    pub discriminant_offset: usize,
    pub discriminant_size: usize,
    pub variants: CapVec<RawVariantLayout>,
    variant_names: CapString,
    variant_fields: CapVec<ReflectedFieldInfo>,
    pub layout_id: TypeLayoutId,
}

impl RawEnumLayout {
    /// Validate and construct a [`RawEnumLayout`] with a deterministic [`TypeLayoutId`] using
    /// `using alloc: Alloc<'_>`.
    pub fn try_new(
        name: &str,
        size: usize,
        align: usize,
        discriminant_offset: usize,
        discriminant_size: usize,
        specs: &[RawVariantSpec<'_>],
    ) -> Result<Self, HotReloadRefused> using alloc: Alloc<'_> {
        if !align.is_power_of_two() {
            return Err(HotReloadRefused::AlignmentUnsupported {
                type_name: TextHead::of(name),
                align,
            });
        }
        if specs.len() > MAX_LAYOUT_VARIANTS {
            return Err(HotReloadRefused::bound_exceeded("enum variants", MAX_LAYOUT_VARIANTS));
        }
        // A zero-width tag is implicit only for a single variant with tag zero.
        let (min_tag, max_signed, max_unsigned) = match discriminant_size {
            0 if specs.len() == 1 => (0, 0, 0),
            1 => (i64::from(i8::MIN), i64::from(i8::MAX), i64::from(u8::MAX)),
            2 => (i64::from(i16::MIN), i64::from(i16::MAX), i64::from(u16::MAX)),
            4 => (i64::from(i32::MIN), i64::from(i32::MAX), i64::from(u32::MAX)),
            8 | 16 => (i64::MIN, i64::MAX, i64::MAX),
            _ => return Err(crate::StateError::invalid_phase("invalid raw enum tag width").into()),
        };
        let Some(first) = specs.first() else {
            return Err(crate::StateError::invalid_phase("raw enum has no variants").into());
        };
        let Some(disc_end) = discriminant_offset.checked_add(discriminant_size) else {
            return Err(HotReloadRefused::LayoutSizeOverflow {
                type_name: TextHead::of(name),
            });
        };
        if disc_end > size {
            return Err(HotReloadRefused::FieldOutOfBounds {
                type_name: TextHead::of(name),
                field_name: TextHead::of("<discriminant>"),
                end: disc_end,
                struct_size: size,
            });
        }
        // A tag that loses high bits can select the wrong payload on reload. Negative tags
        // require a signed representation for every variant of this enum.
        let max_tag = if specs.iter().any(|v| v.discriminant < 0) {
            max_signed
        } else {
            max_unsigned
        };
        // Sort scratch references, retaining declaration order in the hash.
        let mut scratch = [first; MAX_LAYOUT_VARIANTS];
        let order = scratch.get_mut(..specs.len()).ok_or_else(|| {
            HotReloadRefused::bound_exceeded("enum variants", MAX_LAYOUT_VARIANTS)
        })?;
        for (slot, spec) in order.iter_mut().zip(specs) {
            *slot = spec;
        }
        order.sort_unstable_by_key(|v| v.name);
        for (left, right) in order.iter().zip(order.iter().skip(1)) {
            let variant = left.name;
            if variant == right.name {
                return Err(HotReloadRefused::DuplicateFieldName {
                    type_name: TextHead::of(name),
                    field_name: TextHead::of(variant),
                });
            }
        }
        order.sort_unstable_by_key(|v| v.discriminant);
        for (left, right) in order.iter().zip(order.iter().skip(1)) {
            if left.discriminant == right.discriminant {
                return Err(crate::StateError::invalid_phase("duplicate raw enum tag").into());
            }
        }
        for v in specs {
            if !(min_tag..=max_tag).contains(&v.discriminant) {
                return Err(crate::StateError::invalid_phase("invalid raw enum tag value").into());
            }
            if v.payload_offset > size {
                return Err(HotReloadRefused::FieldOutOfBounds {
                    type_name: TextHead::of(name),
                    field_name: TextHead::of(v.name),
                    end: v.payload_offset,
                    struct_size: size,
                });
            }
            validate_layout_fields(v.name, size, align, v.fields, |f| {
                (f.name, f.offset, f.size, f.align)
            })?;
            for field in v.fields {
                // Reflected offsets are absolute. Validation above proved the sum fits.
                if field.size > 0 && discriminant_size > 0 && field.offset < disc_end
                    && discriminant_offset < field.offset + field.size
                {
                    return Err(HotReloadRefused::OverlappingFields {
                        type_name: TextHead::of(v.name),
                        field_a: TextHead::of("<discriminant>"),
                        field_b: TextHead::of(field.name),
                    });
                }
            }
        }
        let mut h = Hasher::new(TYPE_LAYOUT_DOMAIN);
        h.part(b"raw_enum")
            .part(name.as_bytes())
            .part(&usize_to_u64(size).to_le_bytes())
            .part(&usize_to_u64(align).to_le_bytes())
            .part(&usize_to_u64(discriminant_offset).to_le_bytes())
            .part(&usize_to_u64(discriminant_size).to_le_bytes());

        let mut own_name = CapString::new();
        let mut variants = CapVec::new();
        let mut variant_names = CapString::new();
        let mut variant_fields = CapVec::new();

        let build_res = Self::populate(
            name,
            specs,
            &mut h,
            &mut own_name,
            &mut variants,
            &mut variant_names,
            &mut variant_fields,
        );
        if let Err(err) = build_res {
            own_name.free();
            variants.free();
            variant_names.free();
            variant_fields.free();
            return Err(err);
        }

        let layout_id = TypeLayoutId::from_content_id(h.finish());
        Ok(Self {
            name: own_name,
            size,
            align,
            discriminant_offset,
            discriminant_size,
            variants,
            variant_names,
            variant_fields,
            layout_id,
        })
    }

    fn populate(
        name: &str,
        specs: &[RawVariantSpec<'_>],
        h: &mut Hasher,
        own_name: &mut CapString,
        variants: &mut CapVec<RawVariantLayout>,
        variant_names: &mut CapString,
        variant_fields: &mut CapVec<ReflectedFieldInfo>,
    ) -> Result<(), HotReloadRefused> using alloc: Alloc<'_> {
        own_name.try_push_str(name)?;
        variants.try_reserve(specs.len())?;
        for v in specs {
            h.part(b"variant")
                .part(v.name.as_bytes())
                .part(&v.discriminant.to_le_bytes())
                .part(&usize_to_u64(v.payload_offset).to_le_bytes());
            let name_start = variant_names.len();
            variant_names.try_push_str(v.name)?;
            let name_end = variant_names.len();
            let fields_start = variant_fields.len();
            for f in v.fields {
                h.part(b"field")
                    .part(f.name.as_bytes())
                    .part(&f.type_id.0.to_le_bytes())
                    .part(&usize_to_u64(f.offset).to_le_bytes())
                    .part(&usize_to_u64(f.size).to_le_bytes())
                    .part(&usize_to_u64(f.align).to_le_bytes())
                    .part(&f.flags.bits().to_le_bytes());
                variant_fields.try_push(*f).map_err(|r| HotReloadRefused::Alloc(r.why))?;
            }
            let fields_end = variant_fields.len();
            variants
                .try_push(RawVariantLayout {
                    name_start,
                    name_end,
                    discriminant: v.discriminant,
                    payload_offset: v.payload_offset,
                    fields_start,
                    fields_end,
                })
                .map_err(|r| HotReloadRefused::Alloc(r.why))?;
        }
        Ok(())
    }

    /// Borrow the name of `variant`.
    #[inline]
    pub fn variant_name(&self, variant: &RawVariantLayout) -> Result<&str, HotReloadRefused> {
        self.variant_names.as_str().get(variant.name_start..variant.name_end)
            .ok_or_else(|| HotReloadRefused::bound_exceeded("invalid variant name range", self.variant_names.len()))
    }

    /// Borrow the payload fields of `variant`.
    #[inline]
    pub fn variant_fields(&self, variant: &RawVariantLayout) -> Result<&[ReflectedFieldInfo], HotReloadRefused> {
        self.variant_fields.as_slice().get(variant.fields_start..variant.fields_end)
            .ok_or_else(|| HotReloadRefused::bound_exceeded("invalid variant fields range", self.variant_fields.len()))
    }

    /// Free all backing buffers via the active `using alloc: Alloc<'_>` capability.
    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        let Self { name, variants, variant_names, variant_fields, .. } = self;
        name.free();
        variants.free();
        variant_names.free();
        variant_fields.free();
    }

    /// Consume without deallocating (for O(1) bulk-reclaimed bump arenas).
    #[inline]
    #[blaze::consumes]
    pub fn drop_in_bump(self) {
        let Self { name, variants, variant_names, variant_fields, .. } = self;
        name.drop_in_bump();
        variants.drop_in_bump();
        variant_names.drop_in_bump();
        variant_fields.drop_in_bump();
    }
}

impl<'a> DropWith<Alloc<'a>> for RawEnumLayout {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Alloc<'a>) {
        let Self { name, variants, variant_names, variant_fields, .. } = self;
        name.drop_with(cx);
        variants.drop_with(cx);
        variant_names.drop_with(cx);
        variant_fields.drop_with(cx);
    }
}

impl<'a> DropWith<Bump<'a>> for RawEnumLayout {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Bump<'a>) {
        let Self { name, variants, variant_names, variant_fields, .. } = self;
        name.drop_with(cx);
        variants.drop_with(cx);
        variant_names.drop_with(cx);
        variant_fields.drop_with(cx);
    }
}

impl<'a> DropWith<Arena<'a>> for RawEnumLayout {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: Arena<'a>) {
        let Self { name, variants, variant_names, variant_fields, .. } = self;
        name.drop_with(cx);
        variants.drop_with(cx);
        variant_names.drop_with(cx);
        variant_fields.drop_with(cx);
    }
}
