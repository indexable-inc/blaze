//! Comptime structural type resolution (`type UserPatch = Partial(User);`, blanket trait
//! associated types `impl<T: Reflect> HasPartial for T { type Patch = Partial(T); }`) and
//! `comptime for f in T::FIELDS { ... }` impl-block expansion (`blaze-typeck::rules::comptime_types`).
//!
//! Strictly gated on Blaze editions / [`Extensions`]: plain Rust crates (`edition = "2015"`..`"2024"`,
//! [`Extensions::NONE`]) never trigger comptime structural type synthesis or `comptime for`
//! expansion.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, zero stored allocators
//! (`CapVec` + `using alloc: Alloc<'_>` + `DropWith<Alloc<'_>>`).

#![blaze::sans_io]

use core::fmt;

use blaze_comptime::{
    AssocItemTemplate, ComptimeType, ComptimeTypeArena, ExpandedAssocList, ImplForError,
    StructRepr, SynthesizedStructKey, TypeKey, TypeSynthesisError, expand_impl_for_into,
    recompute_expansion_digest, synthesize_diff, synthesize_mapped_fields, synthesize_partial,
    synthesize_soa_columns,
};
use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, DropWith, LinearGuard, TextHead};
use blaze_zir::{
    ItemIdx, ZirSlab, ZirView, expand_impl_for_to_slab, extract_comptime_for_blocks,
    extract_comptime_for_template_items, extract_comptime_type_alias, extract_explicit_impl_items,
    extract_impl_receiver_name, synthesize_struct_slab,
};
use edition::{Edition as SyntaxEdition, Extensions};

use crate::ids::{ItemKey, Name};

/// Returns `true` iff comptime structural types and `comptime for` in `impl` blocks are enabled
/// for this crate's [`Extensions`]. Plain Rust (`Extensions::NONE`) is always `false`.
#[inline]
pub const fn comptime_types_enabled(ext: Extensions) -> bool {
    !ext.is_none()
}

/// Strategy backing a registered `comptime fn(T: Type) -> Type` struct constructor.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ComptimeStructTransform {
    /// Built-in `Partial(T)`: wraps every field of `T` in `Option<F>`.
    Partial,
    /// Built-in `Diff(T)`: wraps every field of `T` in `Option<F>` under `Diff`'s key.
    Diff,
    /// Built-in `SoaColumns(T)`: wraps every field of `T` in `Vec<F>`.
    SoaColumns,
    /// User-defined `comptime fn` applying generic wrapper `Wrap<f.ty>` with explicit [`StructRepr`].
    WrapGeneric {
        fn_key: TypeKey,
        repr: StructRepr,
        ctor_key: TypeKey,
        ctor_name: TextHead<64>,
    },
}

/// One registered `comptime fn(T: Type) -> Type` entry in [`ComptimeTypeResolver`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RegisteredComptimeFn {
    pub name: TextHead<64>,
    pub transform: ComptimeStructTransform,
}

/// Blanket trait associated type `impl<T: Reflect> Trait for T { type Assoc = Fn(T); }`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BlanketAssocType {
    pub trait_key: ItemKey,
    pub assoc_name: Name,
    pub fn_name: TextHead<64>,
    pub requires_reflect: bool,
}

/// Typed diagnostic emitted when resolving a comptime structural type or `comptime for` block fails.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ComptimeTypeError {
    /// Feature requires a Blaze edition (`blaze-2026.11` / `blaze-2027`) or Blaze extensions.
    RequiresBlazeEdition,
    /// Item is not a comptime structural type alias (`type Alias = ComptimeFn(Arg);`).
    NotAComptimeTypeAlias { item: ItemIdx },
    /// Referenced `comptime fn` is not registered.
    UnknownComptimeFn { name: TextHead<64> },
    /// Blanket associated type `(trait_key, assoc_name)` is not registered.
    UnknownBlanketAssocType { trait_key: ItemKey, assoc_name: Name },
    /// Target type does not implement `Reflect` (no reflected `T::FIELDS` metadata).
    TargetNotReflectable { target_name: TextHead<64> },
    /// `comptime for` iterable expression did not name `<Target>::FIELDS`.
    UnsupportedIterable { iter_text: TextHead<64> },
    /// `impl` block contained no `comptime for` block.
    NoComptimeForBlock { impl_item: ItemIdx },
    /// Underlying structural type synthesis failure (duplicate field, bad ident, cycle, ...).
    Synthesis(TypeSynthesisError),
    /// Underlying `comptime for` expansion failure (bad ident, method collision, ...).
    ImplFor(ImplForError),
    /// Direct ZIR slab registration failed.
    ZirRegistrationFailed,
    /// Explicit allocator refused growth.
    AllocFailed,
}

impl From<TypeSynthesisError> for ComptimeTypeError {
    #[inline]
    fn from(err: TypeSynthesisError) -> Self {
        Self::Synthesis(err)
    }
}

impl From<ImplForError> for ComptimeTypeError {
    #[inline]
    fn from(err: ImplForError) -> Self {
        Self::ImplFor(err)
    }
}

impl fmt::Display for ComptimeTypeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::RequiresBlazeEdition => f.write_str(
                "comptime structural types and `comptime for` in `impl` blocks require a Blaze edition",
            ),
            Self::NotAComptimeTypeAlias { item } => {
                write!(f, "ZIR item {} is not a comptime structural type alias", item.0)
            }
            Self::UnknownComptimeFn { name } => {
                write!(f, "unknown comptime type constructor `{}`", name.kept())
            }
            Self::UnknownBlanketAssocType { trait_key, assoc_name } => write!(
                f,
                "no blanket comptime associated type registered for trait {:?}, assoc {:?}",
                trait_key, assoc_name
            ),
            Self::TargetNotReflectable { target_name } => write!(
                f,
                "type `{}` does not satisfy `Reflect` (no reflected `::FIELDS` metadata)",
                target_name.kept()
            ),
            Self::UnsupportedIterable { iter_text } => write!(
                f,
                "`comptime for` iterable `{}` must be `<Type>::FIELDS`",
                iter_text.kept()
            ),
            Self::NoComptimeForBlock { impl_item } => {
                write!(f, "impl item {} contains no `comptime for` block", impl_item.0)
            }
            Self::Synthesis(err) => write!(f, "{err}"),
            Self::ImplFor(err) => write!(f, "{err}"),
            Self::ZirRegistrationFailed => {
                f.write_str("failed to register comptime-synthesized item directly into ZIR")
            }
            Self::AllocFailed => {
                f.write_str("allocator refused growth during comptime type resolution")
            }
        }
    }
}

/// Result of resolving a comptime structural type alias or blanket trait associated type directly
/// into a first-class [`ZirSlab`] and deterministic [`ItemKey`].
pub struct ResolvedComptimeStruct {
    /// Deterministic `blaze-typeck` [`ItemKey`] derived from [`SynthesizedStructKey`].
    pub item_key: ItemKey,
    /// Deterministic content-addressed [`SynthesizedStructKey`].
    pub struct_key: SynthesizedStructKey,
    /// Interned comptime type handle inside [`ComptimeTypeResolver::arena`].
    pub ty: ComptimeType,
    /// Number of synthesized struct fields.
    pub field_count: usize,
    /// `true` iff this evaluation hit the content-addressed cache in [`ComptimeTypeArena`].
    pub cache_hit: bool,
    /// Validated first-class [`ZirSlab`] holding the synthesized `ItemKind::Struct` and fields.
    pub slab: ZirSlab,
}

impl fmt::Debug for ResolvedComptimeStruct {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ResolvedComptimeStruct")
            .field("item_key", &self.item_key)
            .field("struct_key", &self.struct_key)
            .field("ty", &self.ty)
            .field("field_count", &self.field_count)
            .field("cache_hit", &self.cache_hit)
            .finish()
    }
}

impl DropWith<Alloc<'_>> for ResolvedComptimeStruct {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.slab.drop_with(alloc);
    }
}

/// Result of expanding all `comptime for f in T::FIELDS { ... }` blocks inside an `impl` directly
/// into a validated [`ZirSlab`].
pub struct ResolvedImplFor {
    pub impl_item: ItemIdx,
    pub expanded_count: usize,
    pub digest: [u8; 32],
    pub slab: ZirSlab,
}

impl fmt::Debug for ResolvedImplFor {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ResolvedImplFor")
            .field("impl_item", &self.impl_item)
            .field("expanded_count", &self.expanded_count)
            .field("digest_prefix", &&self.digest[..4])
            .finish()
    }
}

impl DropWith<Alloc<'_>> for ResolvedImplFor {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.slab.drop_with(alloc);
    }
}

/// Type-checker resolver bridging [`ComptimeTypeArena`], registered `comptime fn(T: Type) -> Type`
/// transforms, blanket `impl<T: Reflect> Trait for T { type Assoc = Fn(T); }` templates, and
/// direct [`ZirSlab`] registration.
pub struct ComptimeTypeResolver {
    pub arena: ComptimeTypeArena,
    fns: CapVec<RegisteredComptimeFn>,
    blanket_assocs: CapVec<BlanketAssocType>,
}

impl ComptimeTypeResolver {
    /// Creates an empty resolver with built-in `Partial`, `Diff`, and `SoaColumns` constructors
    /// pre-registered.
    pub fn with_builtins() -> Result<Self, ComptimeTypeError> using alloc: Alloc<'_> {
        let mut resolver = LinearGuard::new(
            Self {
                arena: ComptimeTypeArena::new(),
                fns: CapVec::new(),
                blanket_assocs: CapVec::new(),
            },
            move |r: Self| r.drop_with(alloc),
        );
        resolver.register_fn("Partial", ComptimeStructTransform::Partial)?;
        resolver.register_fn("Diff", ComptimeStructTransform::Diff)?;
        resolver.register_fn("SoaColumns", ComptimeStructTransform::SoaColumns)?;
        Ok(LinearGuard::dismiss(resolver))
    }

    /// Registers a `comptime fn(T: Type) -> Type` constructor by name.
    pub fn register_fn(
        &mut self,
        name: &str,
        transform: ComptimeStructTransform,
    ) -> Result<(), ComptimeTypeError> using alloc: Alloc<'_> {
        self.fns
            .try_push(RegisteredComptimeFn { name: TextHead::of(name), transform })
            .map_err(|_| ComptimeTypeError::AllocFailed)
    }

    /// Registers a blanket trait associated type (`impl<T: Reflect> Trait for T { type Assoc = Fn(T); }`).
    pub fn register_blanket_assoc_type(
        &mut self,
        trait_key: ItemKey,
        assoc_name: Name,
        fn_name: &str,
        requires_reflect: bool,
    ) -> Result<(), ComptimeTypeError> using alloc: Alloc<'_> {
        self.blanket_assocs
            .try_push(BlanketAssocType {
                trait_key,
                assoc_name,
                fn_name: TextHead::of(fn_name),
                requires_reflect,
            })
            .map_err(|_| ComptimeTypeError::AllocFailed)
    }

    /// Evaluates `comptime_fn_name(target_struct_name)` and registers the synthesized struct
    /// directly into a validated first-class [`ZirSlab`].
    pub fn eval_struct_call(
        &mut self,
        alias_name: &str,
        fn_name: &str,
        target_name: &str,
        edition: SyntaxEdition,
        extensions: Extensions,
    ) -> Result<ResolvedComptimeStruct, ComptimeTypeError> using alloc: Alloc<'_> {
        if !comptime_types_enabled(extensions) {
            return Err(ComptimeTypeError::RequiresBlazeEdition);
        }
        // Only match exact registered path OR canonical `blaze::comptime::*` / `bstd::reflect::*`
        // (never allow an arbitrary unrelated module `bogus::Partial` to hijack built-ins).
        let canonical_builtin = fn_name
            .strip_prefix("blaze::comptime::")
            .or_else(|| fn_name.strip_prefix("bstd::reflect::"));
        let transform = self
            .fns
            .as_slice()
            .iter()
            .find(|f| {
                f.name.kept() == fn_name
                    || canonical_builtin.is_some_and(|short| f.name.kept() == short)
            })
            .map(|f| f.transform)
            .ok_or_else(|| ComptimeTypeError::UnknownComptimeFn {
                name: TextHead::of(fn_name),
            })?;

        let target_ty = self
            .arena
            .source_struct_by_name(target_name)
            .map(|entry| entry.ty)
            .ok_or_else(|| ComptimeTypeError::TargetNotReflectable {
                target_name: TextHead::of(target_name),
            })?;

        let hits_before = self.arena.cache_hits();
        let synth_ty = match transform {
            ComptimeStructTransform::Partial => synthesize_partial(&mut self.arena, target_ty)?,
            ComptimeStructTransform::Diff => synthesize_diff(&mut self.arena, target_ty)?,
            ComptimeStructTransform::SoaColumns => {
                synthesize_soa_columns(&mut self.arena, target_ty)?
            }
            ComptimeStructTransform::WrapGeneric { fn_key, repr, ctor_key, ctor_name } => {
                synthesize_mapped_fields(&mut self.arena, fn_key, target_ty, repr, |a, fty, al| {
                    with alloc = al { a.generic_app(ctor_key, ctor_name.kept(), &[fty]) }
                })?
            }
        };
        let cache_hit = self.arena.cache_hits() > hits_before;

        let entry = *self
            .arena
            .get_synthesized_by_ty(synth_ty)
            .ok_or(ComptimeTypeError::ZirRegistrationFailed)?;
        let field_count = entry.fields_len as usize;
        let slab = synthesize_struct_slab(alias_name, &entry, &self.arena, edition, extensions)
            .map_err(|_| ComptimeTypeError::ZirRegistrationFailed)?;

        Ok(ResolvedComptimeStruct {
            item_key: ItemKey(entry.key.type_id_u128()),
            struct_key: entry.key,
            ty: synth_ty,
            field_count,
            cache_hit,
            slab,
        })
    }

    /// Resolves a concrete `type UserPatch = Partial(User);` alias directly from a lowered
    /// [`ZirView`], synthesizing its struct definition straight into a [`ZirSlab`].
    pub fn resolve_type_alias(
        &mut self,
        view: ZirView<'_>,
        alias_item: ItemIdx,
    ) -> Result<ResolvedComptimeStruct, ComptimeTypeError> using alloc: Alloc<'_> {
        if !comptime_types_enabled(view.extensions) {
            return Err(ComptimeTypeError::RequiresBlazeEdition);
        }
        let call = extract_comptime_type_alias(view, alias_item)
            .ok_or(ComptimeTypeError::NotAComptimeTypeAlias { item: alias_item })?;
        self.eval_struct_call(
            call.alias_name,
            call.fn_name,
            call.arg_text,
            view.edition,
            view.extensions,
        )
    }

    /// Instantiates a blanket trait associated type (`impl<T: Reflect> HasPartial for T { type
    /// Patch = Partial(T); }`) at a concrete reflected type `target_name`.
    pub fn resolve_blanket_assoc_type(
        &mut self,
        trait_key: ItemKey,
        assoc_name: Name,
        alias_name: &str,
        target_name: &str,
        edition: SyntaxEdition,
        extensions: Extensions,
    ) -> Result<ResolvedComptimeStruct, ComptimeTypeError> using alloc: Alloc<'_> {
        if !comptime_types_enabled(extensions) {
            return Err(ComptimeTypeError::RequiresBlazeEdition);
        }
        let blanket = self
            .blanket_assocs
            .as_slice()
            .iter()
            .copied()
            .find(|b| b.trait_key == trait_key && b.assoc_name == assoc_name)
            .ok_or(ComptimeTypeError::UnknownBlanketAssocType { trait_key, assoc_name })?;

        if blanket.requires_reflect && self.arena.source_struct_by_name(target_name).is_none() {
            return Err(ComptimeTypeError::TargetNotReflectable {
                target_name: TextHead::of(target_name),
            });
        }

        self.eval_struct_call(
            alias_name,
            blanket.fn_name.kept(),
            target_name,
            edition,
            extensions,
        )
    }

    /// Expands ALL `comptime for f in <Target>::FIELDS { ... }` blocks inside `impl_item` of
    /// `view` directly into a validated first-class [`ZirSlab`], checking every interpolated
    /// identifier and rejecting collisions within loops, across loops, and against explicit items.
    pub fn resolve_impl_for_block(
        &self,
        view: ZirView<'_>,
        impl_item: ItemIdx,
    ) -> Result<ResolvedImplFor, ComptimeTypeError> using alloc: Alloc<'_> {
        if !comptime_types_enabled(view.extensions) {
            return Err(ComptimeTypeError::RequiresBlazeEdition);
        }
        let blocks = LinearGuard::new(
            extract_comptime_for_blocks(view, impl_item),
            move |v| with alloc = alloc { v.free() },
        );
        if blocks.as_slice().is_empty() {
            return Err(ComptimeTypeError::NoComptimeForBlock { impl_item });
        }

        let explicit_items = LinearGuard::new(
            extract_explicit_impl_items(view, impl_item, blocks.as_slice()),
            move |v| with alloc = alloc { v.free() },
        );

        let mut expanded = LinearGuard::new(
            ExpandedAssocList::new(),
            move |list: ExpandedAssocList| list.drop_with(alloc),
        );

        let mut fallback_target = "";
        for &block in blocks.as_slice() {
            let target_name = block
                .iter_target
                .strip_suffix("::FIELDS")
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .ok_or_else(|| ComptimeTypeError::UnsupportedIterable {
                    iter_text: TextHead::of(block.iter_target),
                })?;
            if fallback_target.is_empty() {
                fallback_target = target_name;
            }

            let target_ty = self
                .arena
                .source_struct_by_name(target_name)
                .map(|entry| entry.ty)
                .ok_or_else(|| ComptimeTypeError::TargetNotReflectable {
                    target_name: TextHead::of(target_name),
                })?;

            let tmpl_items = LinearGuard::new(
                extract_comptime_for_template_items(view, block),
                move |v| with alloc = alloc { v.free() },
            );

            let mut templates = LinearGuard::new(
                CapVec::<AssocItemTemplate<'_>>::new(),
                move |v: CapVec<AssocItemTemplate<'_>>| with alloc = alloc { v.free() },
            );
            for item in tmpl_items.as_slice() {
                templates
                    .try_push(AssocItemTemplate {
                        kind: item.kind,
                        vis: item.vis,
                        name_template: item.name_template,
                        body_snippet: item.body_snippet,
                    })
                    .map_err(|_| ComptimeTypeError::AllocFailed)?;
            }

            expand_impl_for_into(
                &self.arena,
                target_ty,
                block.loop_var,
                templates.as_slice(),
                explicit_items.as_slice(),
                &mut expanded,
            )?;
        }

        recompute_expansion_digest(&mut expanded);
        let expanded_count = expanded.len();
        let digest = expanded.digest();
        let impl_receiver = extract_impl_receiver_name(view, impl_item).unwrap_or(fallback_target);
        let slab = expand_impl_for_to_slab(impl_receiver, &expanded, view.edition, view.extensions)
            .map_err(|_| ComptimeTypeError::ZirRegistrationFailed)?;

        Ok(ResolvedImplFor { impl_item, expanded_count, digest, slab })
    }
}

impl DropWith<Alloc<'_>> for ComptimeTypeResolver {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.arena.drop_with(alloc);
        self.fns.drop_with(alloc);
        self.blanket_assocs.drop_with(alloc);
    }
}

#[cfg(test)]
mod tests {
    use blaze_comptime::{FieldDesc, IdentError, ImplForError, PrimType, StructRepr, TypeExprKind};
    use blaze_zir::{ItemKind, lower_file};
    use edition::{BlazeEdition, Edition};

    use super::*;

    fn test_alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    #[test]
    fn end_to_end_partial_blanket_assoc_soa_and_impl_for_expansion() {
        let alloc = test_alloc();
        let ext = BlazeEdition::Blaze2026_11.default_extensions();
        let src = br#"
            type UserPatch = Partial(User);
            type ParticleCols = SoaColumns(Particle);
            impl<T: Reflect> HasPartial for T {
                type Patch = Partial(T);
            }
            impl User {
                pub fn count(&self) -> usize { 2 }
                comptime for f in User::FIELDS {
                    pub fn {f.name}(&self) -> &f.ty { &self.[f] }
                    pub fn set_{f.name}(&mut self, val: f.ty) { self.[f] = val; }
                }
            }
        "#;

        with alloc = alloc {
            let file = lower_file(src, Edition::Edition2024, ext).expect("lower Blaze file");
            let view = file.view();

            let mut resolver = ComptimeTypeResolver::with_builtins().unwrap();
            let u64_ty = resolver.arena.prim(PrimType::U64).unwrap();
            let f32_ty = resolver.arena.prim(PrimType::F32).unwrap();
            let bool_ty = resolver.arena.prim(PrimType::Bool).unwrap();

            resolver
                .arena
                .register_source_struct(
                    "User",
                    TypeKey::of_named("app::User"),
                    StructRepr::Rust,
                    &[
                        FieldDesc::pub_field("id", u64_ty),
                        FieldDesc::pub_field("active", bool_ty),
                    ],
                )
                .unwrap();
            resolver
                .arena
                .register_source_struct(
                    "Particle",
                    TypeKey::of_named("sim::Particle"),
                    StructRepr::C,
                    &[
                        FieldDesc::pub_field("x", f32_ty),
                        FieldDesc::pub_field("y", f32_ty),
                    ],
                )
                .unwrap();

            // 1. Concrete `type UserPatch = Partial(User);`
            let patch = resolver.resolve_type_alias(view, ItemIdx(0)).expect("UserPatch");
            assert!(!patch.cache_hit);
            assert_eq!(patch.field_count, 2);
            assert_eq!(patch.slab.file.item_name_text(0), "UserPatch");
            assert_eq!(patch.slab.file.item_name_text(1), "id");
            assert_eq!(patch.slab.file.item_name_text(2), "active");
            let synth_entry = resolver.arena.get_synthesized(patch.struct_key).unwrap();
            let synth_fields = resolver.arena.synthesized_fields(synth_entry);
            assert_eq!(resolver.arena.kind_of(synth_fields[0].ty), Some(TypeExprKind::OptionOf(u64_ty)));
            assert_eq!(resolver.arena.kind_of(synth_fields[1].ty), Some(TypeExprKind::OptionOf(bool_ty)));

            // 2. Blanket trait associated type `impl<T: Reflect> HasPartial for T { type Patch = Partial(T); }`
            let has_partial = ItemKey(0x1111_2222_3333_4444);
            let patch_name = Name::of("Patch");
            resolver
                .register_blanket_assoc_type(has_partial, patch_name, "Partial", true)
                .unwrap();
            let blanket_patch = resolver
                .resolve_blanket_assoc_type(
                    has_partial,
                    patch_name,
                    "UserHasPartialPatch",
                    "User",
                    Edition::Edition2024,
                    ext,
                )
                .expect("blanket <User as HasPartial>::Patch");
            // Exact same deterministic SynthesizedStructKey & ItemKey -> cache hit!
            assert!(blanket_patch.cache_hit);
            assert_eq!(blanket_patch.struct_key, patch.struct_key);
            assert_eq!(blanket_patch.item_key, patch.item_key);
            assert_eq!(resolver.arena.cache_hits(), 1);

            // Non-Reflect target refused cleanly.
            let non_reflect = resolver.resolve_blanket_assoc_type(
                has_partial,
                patch_name,
                "OpaquePatch",
                "Opaque",
                Edition::Edition2024,
                ext,
            );
            assert!(matches!(non_reflect, Err(ComptimeTypeError::TargetNotReflectable { .. })));

            // 3. `type ParticleCols = SoaColumns(Particle);`
            let cols = resolver.resolve_type_alias(view, ItemIdx(1)).expect("ParticleCols");
            assert_eq!(cols.field_count, 2);
            assert_eq!(cols.slab.file.item_name_text(0), "ParticleCols");
            let cols_entry = resolver.arena.get_synthesized(cols.struct_key).unwrap();
            let cols_fields = resolver.arena.synthesized_fields(cols_entry);
            assert_eq!(resolver.arena.kind_of(cols_fields[0].ty), Some(TypeExprKind::VecOf(f32_ty)));
            assert_eq!(resolver.arena.kind_of(cols_fields[1].ty), Some(TypeExprKind::VecOf(f32_ty)));

            // 4. `comptime for f in User::FIELDS { ... }` expands directly into validated ZirSlab!
            let impl_idx = (0..view.item_kind.len())
                .rev()
                .find(|&i| view.item_kind[i] == ItemKind::Impl as u8)
                .expect("impl User");
            let expanded = resolver
                .resolve_impl_for_block(view, ItemIdx(impl_idx as u32))
                .expect("expand impl User");
            assert_eq!(expanded.expanded_count, 4);
            expanded.slab.view().validate().expect("valid expanded ZIR");
            assert_eq!(expanded.slab.file.item_name_text(1), "id");
            assert_eq!(expanded.slab.file.item_name_text(2), "set_id");
            assert_eq!(expanded.slab.file.item_name_text(3), "active");
            assert_eq!(expanded.slab.file.item_name_text(4), "set_active");

            // 5. Unrelated qualified path `bogus::Partial(User)` is refused (never hijacks built-in).
            let bogus_err = resolver.eval_struct_call(
                "Bogus",
                "bogus::Partial",
                "User",
                Edition::Edition2024,
                ext,
            );
            assert!(matches!(bogus_err, Err(ComptimeTypeError::UnknownComptimeFn { .. })));

            // 6. Plain Rust `edition = "2024"` (`Extensions::NONE`) is strictly rejected/unaffected.
            let plain_file =
                lower_file(b"type Plain = Fn(u32);", Edition::Edition2024, Extensions::NONE)
                    .expect("plain Rust");
            let plain_err = resolver.resolve_type_alias(plain_file.view(), ItemIdx(0));
            assert!(matches!(plain_err, Err(ComptimeTypeError::RequiresBlazeEdition)));

            plain_file.drop_with(alloc);
            expanded.drop_with(alloc);
            cols.drop_with(alloc);
            blanket_patch.drop_with(alloc);
            patch.drop_with(alloc);
            resolver.drop_with(alloc);
            file.drop_with(alloc);
        }
    }

    #[test]
    fn impl_for_expands_multiple_loops_preserves_receiver_and_catches_cross_loop_collisions() {
        let alloc = test_alloc();
        let ext = BlazeEdition::Blaze2026_11.default_extensions();

        // Two non-colliding `comptime for` loops inside `impl Wrapper` iterating `User::FIELDS`.
        let src_multi = br#"
            impl Wrapper {
                comptime for f in User::FIELDS {
                    pub fn {f.name}(&self) -> &f.ty { &self.inner.[f] }
                }
                comptime for f in User::FIELDS {
                    pub fn set_{f.name}(&mut self, v: f.ty) { self.inner.[f] = v; }
                }
            }
        "#;

        // Cross-loop collision: second loop emits `{f.name}` again.
        let src_cross_col = br#"
            impl Wrapper {
                comptime for f in User::FIELDS {
                    pub fn {f.name}(&self) -> &f.ty { &self.inner.[f] }
                }
                comptime for f in User::FIELDS {
                    pub fn {f.name}(&self) -> &f.ty { &self.inner.[f] }
                }
            }
        "#;

        with alloc = alloc {
            let mut resolver = ComptimeTypeResolver::with_builtins().unwrap();
            let u64_ty = resolver.arena.prim(PrimType::U64).unwrap();
            resolver
                .arena
                .register_source_struct(
                    "User",
                    TypeKey::of_named("app::User"),
                    StructRepr::Rust,
                    &[FieldDesc::pub_field("id", u64_ty)],
                )
                .unwrap();

            let f_multi = lower_file(src_multi, Edition::Edition2024, ext).expect("lower multi");
            let res = resolver.resolve_impl_for_block(f_multi.view(), ItemIdx(0)).unwrap();
            assert_eq!(res.expanded_count, 2);
            assert_eq!(res.slab.file.item_name_text(0), "Wrapper");
            assert_eq!(res.slab.file.item_name_text(1), "id");
            assert_eq!(res.slab.file.item_name_text(2), "set_id");

            let f_col =
                lower_file(src_cross_col, Edition::Edition2024, ext).expect("lower cross col");
            let err = resolver.resolve_impl_for_block(f_col.view(), ItemIdx(0)).unwrap_err();
            assert!(matches!(
                err,
                ComptimeTypeError::ImplFor(ImplForError::CollidingMethodName {
                    method_name,
                    first_field,
                    second_field,
                }) if method_name.kept() == "id"
                    && first_field.kept() == "id"
                    && second_field.kept() == "id"
            ));

            f_col.drop_with(alloc);
            res.drop_with(alloc);
            f_multi.drop_with(alloc);
            resolver.drop_with(alloc);
        }
    }

    #[test]
    fn impl_for_rejects_colliding_and_invalid_method_names_end_to_end() {
        let alloc = test_alloc();
        let ext = BlazeEdition::Blaze2026_11.default_extensions();

        // Collision with an explicit method `id` on `impl User`.
        let src_collision = br#"
            impl User {
                pub fn id(&self) -> u64 { 0 }
                comptime for f in User::FIELDS {
                    pub fn {f.name}(&self) -> &f.ty { &self.[f] }
                }
            }
        "#;

        // Invalid generated method name starting with digit (`{f.index}_get`).
        let src_invalid = br#"
            impl User {
                comptime for f in User::FIELDS {
                    pub fn {f.index}_get(&self) -> &f.ty { &self.[f] }
                }
            }
        "#;

        with alloc = alloc {
            let mut resolver = ComptimeTypeResolver::with_builtins().unwrap();
            let u64_ty = resolver.arena.prim(PrimType::U64).unwrap();
            resolver
                .arena
                .register_source_struct(
                    "User",
                    TypeKey::of_named("app::User"),
                    StructRepr::Rust,
                    &[FieldDesc::pub_field("id", u64_ty)],
                )
                .unwrap();

            let file_col = lower_file(src_collision, Edition::Edition2024, ext).expect("lower col");
            let err_col = resolver.resolve_impl_for_block(file_col.view(), ItemIdx(0));
            assert!(matches!(
                err_col,
                Err(ComptimeTypeError::ImplFor(ImplForError::CollidingExistingMethod {
                    method_name,
                    field_name,
                })) if method_name.kept() == "id" && field_name.kept() == "id"
            ));

            let file_bad = lower_file(src_invalid, Edition::Edition2024, ext).expect("lower bad");
            let err_bad = resolver.resolve_impl_for_block(file_bad.view(), ItemIdx(0));
            assert!(matches!(
                err_bad,
                Err(ComptimeTypeError::ImplFor(ImplForError::InvalidGeneratedIdent {
                    reason: IdentError::InvalidStart { ch: '0' },
                    ..
                }))
            ));

            file_col.drop_with(alloc);
            file_bad.drop_with(alloc);
            resolver.drop_with(alloc);
        }
    }
}
