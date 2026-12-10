//! Full Stage-1 offline front-end world bridging `blaze-scope::resolve::Names` -> `blaze-zir` ->
//! `blaze-typeck` (`blaze-solve`) -> `blaze-consteval` -> `blaze-build`.
//!
//! Wires complete trait definitions, trait impl buckets (`blaze-impls`), inherent impl buckets,
//! generic bounds & associated-type normalization, compile-time constant evaluation
//! (`blaze-consteval`), effect/purity marks (`blaze-effects`), closures, opaque types, `Drop`
//! glue, constructor shims, static initializers, and monomorphization reachability directly in
//! memory with zero CAS store, zero network, zero JIT, and zero forbidden heavy crates.

use blaze_build::data::DataRead;
use blaze_build::intrinsics::Which as BuiltinIntrinsic;
use blaze_build::layout::{
    ClosureFacts as BuildClosureFacts, LayoutFacts, Layouts, Missing as LayoutMissing, NormStep,
    ReprAttrs, ValidRange,
};
use blaze_build::vtable::{VtableKey, VtableRef};
use blaze_build::{
    Abi as BuildAbi, Adts, BuildError, Built, FnSigMeta, FnTrait, Instance, InstanceKey,
    Intrinsic as BuildIntrinsic, OverflowChecks, Panic as BuildPanic, StaticItem, Subst, UbChecks,
    build, build_builtin_clone, build_closure, build_ctor_fn, build_drop_glue, build_fn_shim,
    closure_of, instance_key,
};
use blaze_code::record::{Space, Symbol, Target};
use blaze_consteval::{
    Answer, Codes, ConstWorld, DataTarget, FnKind, Limits, Need, NeedKind, RecordKey, Settle,
    Typed, eval_discriminant, value_of,
};
use blaze_export::DataWord;
use blaze_hash::{FixedState, Map, MapOpts};
use blaze_id::ItemKey as ScopeItemKey;
use blaze_lir::func::FnAttrs;
use blaze_own::{AString, AVec, Alloc};
use blaze_scope::names::Written;
use blaze_scope::resolve::Names;
use blaze_scope::units::UnitCrates;
use blaze_surface::{DefKind, ItemDetail, Namespace, PathKind};
use blaze_typeck::dyn_compat::{MemberFacts, MemberShape};
use blaze_typeck::zir::{PathNs, Refused, TypeckBody, Types, no_const_arg, to_typeck};
use blaze_typeck::{
    Adt, AdtKind, AliasDef, ArgsAfterSelf, AssocGenerics, AssocItem, AssocKind, AssocParent,
    AssocTyDef, BodyView, ClosureFacts, ConstHolds, ConstParams, CtorKind, Def, ExprId, Fetch,
    Field, FnPtrHeader, FnSig, Hidden, ImplHeader, ImplPolarity, InferCtx, ItemKey, LangItem,
    List, Missing, Mutbl, Name, Needs, Outcome, PClause, PNode, PTy, PTys, PatId, PathAnswer,
    PathIdx, PathMiss, PathRes, PortableTys, Predicates, Question, ResolveError, ScopeId, Seal,
    Shape, TraitDef, TypeAttrs, UsingParam, Variant, World, adt_drop_impl, check, holds,
    normalize_projection, resolve_instance,
};
use blaze_zir::body::form::{
    self, Field as ZirField, GenericParam, NameIdx, TypeId, Variant as ZirVariant,
};
use blaze_zir::body::machine::sig;
use blaze_zir::body::view::head;
use blaze_zir::body::{
    Cfg, CfgAnswer, ValueName, ValueNames, ZirBodyView, lower_anon_const, lower_body,
    lower_signature,
};

use crate::buckets::{ImplBuckets, LoweredImplHeader, LoweredTraitDef, shape_of_pty};
use crate::consteval::{
    CheckedBodyEntry, ConstStore, MAX_CONST_DEPTH, MAX_CONST_STEPS,
};
use crate::error::{BootstrapError, fmt_msg};
use crate::lower::{
    CORE_LANG_PATHS, IndexedItem, LowerContext, ParamScope, anon_const_key, code_id_of,
    collect_generic_params, lang_item_attr_name, lang_item_from_attr_name, lower_const_expr_arg,
    lower_fn_params, lower_generic_defaults, lower_predicates, lower_supertraits, lower_type_ref,
    parse_adt_attrs, parse_float_bits, parse_fn_abi, parse_fn_meta, parse_int_literal, parse_prim,
    parse_trait_flags, path_kind_of, resolve_trait_path_key, strip_plain_string_quotes, to_tc_key,
    trait_fn_member_facts,
};

/// Upper bound on reachable function instances compiled in a single Stage-1 bootstrap run.
const MAX_REACHABLE_INSTANCES: usize = 1 << 18;

/// Upper bound on demand-driven `Outcome::Need` settle rounds when checking a single body.
const MAX_CHECK_ROUNDS: usize = 16;

/// Entry form of the target binary crate's `main` function.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EntryKind {
    RustMain,
    CMain,
}

/// One compiled, verified LIR function instance ready for native emission and linking.
pub struct CompiledFn<'a> {
    pub symbol: Symbol,
    pub key: InstanceKey,
    pub item: ItemKey,
    pub display_name: AString<'a>,
    pub export_c_name: Option<AString<'a>>,
    pub built: Built<Alloc<'a>>,
}

/// One evaluated static datum ready for `blaze-export` data section emission.
pub struct CompiledStatic<'a> {
    pub item: ItemKey,
    pub symbol: Symbol,
    pub bytes: AVec<'a, u8>,
    pub align: u32,
    pub mutable: bool,
    pub words: AVec<'a, DataWord>,
}

/// Complete compiled program produced by the offline Stage-1 front end.
pub struct CompiledProgram<'a> {
    pub entry_symbol: Symbol,
    pub entry_kind: EntryKind,
    pub functions: AVec<'a, CompiledFn<'a>>,
    pub statics: AVec<'a, CompiledStatic<'a>>,
    /// Maps each foreign `extern "C"` declaration item to its C symbol name.
    pub extern_c_fns: Map<ItemKey, AString<'a>, FixedState, Alloc<'a>>,
    /// Maps every compiled (or trait-resolved) `InstanceKey` to its canonical `Symbol`.
    pub instance_symbols: Map<InstanceKey, Symbol, FixedState, Alloc<'a>>,
    /// Maps every referenced `static` item to its canonical `Symbol`.
    pub static_symbols: Map<ItemKey, Symbol, FixedState, Alloc<'a>>,
    pub ground_tys: PortableTys<'a>,
}

struct LoweredFnSig<'a> {
    parent_count: u32,
    own_count: u32,
    declared_count: u32,
    self_param: bool,
    header: FnPtrHeader,
    inputs: AVec<'a, PTy>,
    output: PTy,
    using_params: AVec<'a, UsingParam>,
    explicit_empty_using: bool,
    has_body: bool,
    is_const: bool,
    is_intrinsic: bool,
    is_nounwind: bool,
    is_track_caller: bool,
    no_mangle: bool,
    export_name: Option<AString<'a>>,
    fn_attrs: FnAttrs,
}

struct LoweredAdt<'a> {
    kind: AdtKind,
    generics: u32,
    variants: AVec<'a, Variant>,
    fields: AVec<'a, Field>,
    repr: ReprAttrs,
    valid_range: ValidRange,
}

struct LoweredTypeAlias<'a> {
    generics: u32,
    defaults: AVec<'a, Option<PTy>>,
    ty: PTy,
}

/// Offline `Cfg` adapter backed directly by a crate's resolved `cfg` atoms from `UnitCrates`.
struct CrateCfg<'c> {
    atoms: &'c [(&'c str, Option<&'c str>)],
}

impl Cfg for CrateCfg<'_> {
    fn atom(&mut self, name: &str, value: Option<&str>) -> CfgAnswer {
        if self.atoms.iter().any(|&(k, v)| k == name && v == value) {
            CfgAnswer::Yes
        } else {
            CfgAnswer::No
        }
    }
}

/// Offline `ValueNames` adapter querying `blaze_scope::resolve::Names::path` in the item's module.
struct ModuleValues<'w, 'n> {
    names: &'n Names<'n>,
    module: ScopeItemKey,
    items: &'w Map<ItemKey, IndexedItem<'n>, FixedState, Alloc<'n>>,
    variants: &'w Map<ItemKey, (ItemKey, u32, CtorKind), FixedState, Alloc<'n>>,
    ctors: &'w Map<ItemKey, CtorKind, FixedState, Alloc<'n>>,
}

impl ValueNames for ModuleValues<'_, '_> {
    fn value_name(&mut self, name: &str) -> ValueName {
        let alloc = self.names.alloc();
        let written = Written { kind: PathKind::Plain, segments: &[name] };
        let Ok(resolved) = self.names.path(self.module, Namespace::Values, written, alloc) else {
            return ValueName::Nothing;
        };
        if resolved.consumed != 1 {
            return ValueName::Nothing;
        }
        let tc_key = to_tc_key(resolved.def.key);
        if let Some(&(_, _, kind)) = self.variants.get(&tc_key) {
            return match kind {
                CtorKind::Unit => ValueName::UnitVariant,
                CtorKind::Tuple => ValueName::TupleCtor,
                CtorKind::Braces => ValueName::Nothing,
            };
        }
        if let Some(&kind) = self.ctors.get(&tc_key) {
            return match kind {
                CtorKind::Unit => ValueName::UnitStruct,
                CtorKind::Tuple => ValueName::TupleCtor,
                CtorKind::Braces => ValueName::Nothing,
            };
        }
        let Some(info) = self.items.get(&tc_key) else {
            return ValueName::Nothing;
        };
        match info.detail {
            ItemDetail::Const { .. } => ValueName::Const,
            ItemDetail::Static { .. } => ValueName::Static,
            ItemDetail::Struct => ValueName::UnitStruct,
            ItemDetail::Variant { .. } => ValueName::UnitVariant,
            ItemDetail::Fn { .. }
            | ItemDetail::Enum
            | ItemDetail::Union
            | ItemDetail::Trait
            | ItemDetail::TraitAlias
            | ItemDetail::Impl
            | ItemDetail::TypeAlias
            | ItemDetail::Mod { .. }
            | ItemDetail::Use { .. }
            | ItemDetail::ExternCrate { .. }
            | ItemDetail::ExternBlock { .. }
            | ItemDetail::MacroRules { .. }
            | ItemDetail::MacroDef
            | ItemDetail::MacroCall { .. }
            | ItemDetail::Field { .. }
            | ItemDetail::Error
            | ItemDetail::Unhandled { .. } => ValueName::Nothing,
        }
    }
}

/// Complete offline Stage-1 front-end world over resolved `Names`, lowered item heads, trait &
/// inherent impl buckets, cached checked bodies, and evaluated constants.
struct BootstrapWorld<'n> {
    names: &'n Names<'n>,
    crates: &'n UnitCrates<'n>,
    alloc: Alloc<'n>,
    items: Map<ItemKey, IndexedItem<'n>, FixedState, Alloc<'n>>,
    fn_sigs: Map<ItemKey, LoweredFnSig<'n>, FixedState, Alloc<'n>>,
    adts: Map<ItemKey, LoweredAdt<'n>, FixedState, Alloc<'n>>,
    type_aliases: Map<ItemKey, LoweredTypeAlias<'n>, FixedState, Alloc<'n>>,
    predicates: Map<ItemKey, AVec<'n, PClause>, FixedState, Alloc<'n>>,
    const_params: Map<ItemKey, AVec<'n, (u32, PTy)>, FixedState, Alloc<'n>>,
    item_attrs: Map<ItemKey, TypeAttrs, FixedState, Alloc<'n>>,
    variant_parents: Map<ItemKey, (ItemKey, u32, CtorKind), FixedState, Alloc<'n>>,
    struct_ctors: Map<ItemKey, CtorKind, FixedState, Alloc<'n>>,
    /// Maps constructor fn key (tuple struct or tuple enum variant) -> `(adt_key, variant_idx)`.
    ctor_fns: Map<ItemKey, (ItemKey, u32), FixedState, Alloc<'n>>,
    statics: Map<ItemKey, StaticItem, FixedState, Alloc<'n>>,
    buckets: ImplBuckets<'n>,
    langs_by_name: Map<Name, ItemKey, FixedState, Alloc<'n>>,
    core_lang_items: Map<LangItem, ItemKey, FixedState, Alloc<'n>>,
    lang_of_item: Map<ItemKey, LangItem, FixedState, Alloc<'n>>,
    tys: PortableTys<'n>,
    checked_bodies: Map<ItemKey, CheckedBodyEntry<'n>, FixedState, Alloc<'n>>,
    /// Active bodies currently inside `ensure_body_checked` (cycle guard against consteval
    /// re-entrancy).
    active_checking: Map<ItemKey, (), FixedState, Alloc<'n>>,
    /// Maps opaque type key -> `(defining_owner_body_key, hidden_pty_in_owner_checked_types)`.
    opaque_hidden: Map<ItemKey, (ItemKey, PTy), FixedState, Alloc<'n>>,
    const_store: ConstStore<'n>,
    /// Anonymous const sources `(krate, module, whole_item_text, const_range)` for explicit enum
    /// discriminants and `where const` conditions.
    anon_consts: Map<ItemKey, (usize, ScopeItemKey, &'n str, blaze_surface::Range), FixedState, Alloc<'n>>,
    /// Cached generic parameter names per item for `resolve_path` (`Def::TyParam`).
    item_param_names: Map<ItemKey, AVec<'n, (Name, u32, bool)>, FixedState, Alloc<'n>>,
    /// Cached `Self` type per impl/trait container for `resolve_path` (`Def::SelfTy`).
    container_self_ty: Map<ItemKey, PTy, FixedState, Alloc<'n>>,
    empty_clauses: AVec<'n, PClause>,
    empty_const_params: AVec<'n, (u32, PTy)>,
    /// Active body context during `blaze_typeck::check`.
    active_owner: Option<ItemKey>,
    active_module: Option<ScopeItemKey>,
    active_names: Map<Name, AString<'n>, FixedState, Alloc<'n>>,
    active_path_kinds: Map<PathIdx, PathKind, FixedState, Alloc<'n>>,
    active_path_ns: Map<PathIdx, PathNs, FixedState, Alloc<'n>>,
    active_traits: AVec<'n, ItemKey>,
}

/// Read-only lowering context borrowing every index of `BootstrapWorld` EXCEPT `tys`, so head
/// lowering mutates `&mut self.tys` directly in O(1) without forking the type table.
struct HeadLowerCtx<'w, 'n> {
    names: &'n Names<'n>,
    items: &'w Map<ItemKey, IndexedItem<'n>, FixedState, Alloc<'n>>,
    langs_by_name: &'w Map<Name, ItemKey, FixedState, Alloc<'n>>,
    core_lang_items: &'w Map<LangItem, ItemKey, FixedState, Alloc<'n>>,
    buckets: &'w ImplBuckets<'n>,
    type_aliases: &'w Map<ItemKey, LoweredTypeAlias<'n>, FixedState, Alloc<'n>>,
    const_store: &'w ConstStore<'n>,
}

impl<'n> LowerContext<'n> for HeadLowerCtx<'_, 'n> {
    fn names(&self) -> &'n Names<'n> {
        self.names
    }

    fn items(&self) -> &Map<ItemKey, IndexedItem<'n>, FixedState, Alloc<'n>> {
        self.items
    }

    fn lang_item(&self, item: LangItem) -> Option<ItemKey> {
        if let Some((trait_lang, assoc_name)) = item.assoc_type() {
            let trait_key = self.lang_item(trait_lang)?;
            if let Some(assoc) = self.buckets.assoc_items.get(&(trait_key, Name::of(assoc_name))) {
                return Some(assoc.item);
            }
        }
        if let Some(&k) = self.core_lang_items.get(&item) {
            return Some(k);
        }
        let name = lang_item_attr_name(item)?;
        self.langs_by_name.get(&Name::of(name)).copied()
    }

    fn eval_const_u64(&self, item: ItemKey) -> Option<u64> {
        self.const_store.scalar_u64.get(&item).copied()
    }

    fn type_alias_body(&self, item: ItemKey) -> Option<(u32, PTy, Option<PTys<'_>>)> {
        let a = self.type_aliases.get(&item)?;
        Some((a.generics, a.ty, None))
    }

    fn trait_is_auto(&self, trait_: ItemKey) -> bool {
        self.buckets.trait_is_auto(trait_)
    }
}

impl<'n> LowerContext<'n> for BootstrapWorld<'n> {
    fn names(&self) -> &'n Names<'n> {
        self.names
    }

    fn items(&self) -> &Map<ItemKey, IndexedItem<'n>, FixedState, Alloc<'n>> {
        &self.items
    }

    fn lang_item(&self, item: LangItem) -> Option<ItemKey> {
        self.lang_item_raw(item)
    }

    fn eval_const_u64(&self, item: ItemKey) -> Option<u64> {
        self.const_store.scalar_u64.get(&item).copied()
    }

    fn type_alias_body(&self, item: ItemKey) -> Option<(u32, PTy, Option<PTys<'_>>)> {
        let a = self.type_aliases.get(&item)?;
        Some((a.generics, a.ty, Some(self.tys.view())))
    }

    fn trait_is_auto(&self, trait_: ItemKey) -> bool {
        self.buckets.trait_is_auto(trait_)
    }
}

impl<'n> BootstrapWorld<'n> {
    fn build(
        names: &'n Names<'n>,
        crates: &'n UnitCrates<'n>,
        alloc: Alloc<'n>,
    ) -> Result<Self, BootstrapError<'n>> {
        let mut items = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(4096) });
        let mut langs_by_name = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(128) });
        let mut core_lang_items = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(32) });
        let mut lang_of_item = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(128) });
        let mut variant_parents = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(1024) });
        let mut struct_ctors = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(512) });

        // Pass 1: Index all items, lang items, impls, trait/impl members, enum variants, and ctors
        // across BOTH toolchain crates (`core`/`alloc`) and workspace crates.
        for (k, c) in names.crates().iter().enumerate() {
            if c.name == "core" {
                let core_root = names.root(k);
                for &(lang_item, segs) in CORE_LANG_PATHS {
                    let written = Written { kind: PathKind::Plain, segments: segs };
                    if let Ok(resolved) = names.path(core_root, Namespace::Types, written, alloc) {
                        let tc_key = to_tc_key(resolved.def.key);
                        core_lang_items.insert(lang_item, tc_key);
                        lang_of_item.insert(tc_key, lang_item);
                    }
                }
            }
            for lang in c.tables.langs.iter() {
                let tc_key = to_tc_key(lang.key);
                langs_by_name.insert(Name::of(lang.name), tc_key);
                if let Some(li) = lang_item_from_attr_name(lang.name) {
                    lang_of_item.insert(tc_key, li);
                }
            }

            for (scope_key, module, place) in names.items(k) {
                let Some(it) = names.item_text(scope_key) else {
                    continue;
                };
                let Some((_, outline)) = names.outline_at(k, place.at) else {
                    continue;
                };
                let Some(detail) = outline
                    .file_items()
                    .and_then(|fi| fi.item(place.item))
                    .map(|entry| entry.item.detail)
                else {
                    continue;
                };
                let tc_key = to_tc_key(scope_key);
                items.insert(
                    tc_key,
                    IndexedItem {
                        scope_key,
                        krate: k,
                        module,
                        detail,
                        name: it.name,
                        text: it.text,
                        container: None,
                    },
                );
            }

            for imp in c.tables.impls.iter() {
                let tc_key = to_tc_key(imp.key);
                if items.get(&tc_key).is_none() {
                    let text = names
                        .item_text(imp.key)
                        .map_or(imp.header, |it| it.text);
                    items.insert(
                        tc_key,
                        IndexedItem {
                            scope_key: imp.key,
                            krate: k,
                            module: imp.module,
                            detail: ItemDetail::Impl,
                            name: None,
                            text,
                            container: None,
                        },
                    );
                }
            }

            for (&owner_scope_key, member_list) in c.tables.members.iter() {
                let owner_tc = to_tc_key(owner_scope_key);
                let owner_mod = items
                    .get(&owner_tc)
                    .map_or(names.root(k), |o| o.module);
                for member in member_list.iter() {
                    let m_tc = to_tc_key(member.key);
                    items.insert(
                        m_tc,
                        IndexedItem {
                            scope_key: member.key,
                            krate: k,
                            module: owner_mod,
                            detail: member.detail,
                            name: member.name,
                            text: member.text,
                            container: Some(owner_tc),
                        },
                    );
                }
            }

            for (&enum_scope_key, vs) in c.tables.enums.iter() {
                let enum_tc = to_tc_key(enum_scope_key);
                for (vi, v) in vs.iter().enumerate() {
                    let kind = if v.record { CtorKind::Braces } else { CtorKind::Unit };
                    variant_parents.insert(
                        to_tc_key(v.key),
                        (enum_tc, u32::try_from(vi).unwrap_or(u32::MAX), kind),
                    );
                }
            }

            for &ctor_scope_key in c.tables.ctors.keys() {
                struct_ctors.insert(to_tc_key(ctor_scope_key), CtorKind::Unit);
            }
        }

        let mut world = Self {
            names,
            crates,
            alloc,
            items,
            fn_sigs: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(2048) }),
            adts: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(1024) }),
            type_aliases: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(512) }),
            predicates: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(2048) }),
            const_params: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(1024) }),
            item_attrs: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(2048) }),
            variant_parents,
            struct_ctors,
            ctor_fns: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(512) }),
            statics: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(128) }),
            buckets: ImplBuckets::new_in(alloc),
            langs_by_name,
            core_lang_items,
            lang_of_item,
            tys: PortableTys::new_in(alloc),
            checked_bodies: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(512) }),
            active_checking: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(32) }),
            opaque_hidden: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(128) }),
            const_store: ConstStore::new_in(alloc),
            anon_consts: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(256) }),
            item_param_names: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(2048) }),
            container_self_ty: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(1024) }),
            empty_clauses: AVec::new_in(alloc),
            empty_const_params: AVec::new_in(alloc),
            active_owner: None,
            active_module: None,
            active_names: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(256) }),
            active_path_kinds: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(128) }),
            active_path_ns: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(128) }),
            active_traits: AVec::new_in(alloc),
        };

        // Partition top-level item keys deterministically by kind so every pass runs in
        // topological dependency order:
        //   Pass 2: Traits (+ trait members)
        //   Pass 3: Type aliases
        //   Pass 4: ADTs (structs, enums, unions) + tuple constructors
        //   Pass 5: Impls (+ impl members) + finalize impl buckets
        //   Pass 6: Top-level fns, statics, consts
        let mut trait_keys = AVec::new_in(alloc);
        let mut alias_keys = AVec::new_in(alloc);
        let mut adt_keys = AVec::new_in(alloc);
        let mut impl_keys = AVec::new_in(alloc);
        let mut fn_keys = AVec::new_in(alloc);
        let mut static_keys = AVec::new_in(alloc);
        let mut const_keys = AVec::new_in(alloc);

        for (&tc_key, info) in world.items.iter() {
            if info.container.is_some() {
                continue;
            }
            match info.detail {
                ItemDetail::Trait => trait_keys.push(tc_key),
                ItemDetail::TypeAlias => alias_keys.push(tc_key),
                ItemDetail::Struct | ItemDetail::Enum | ItemDetail::Union => adt_keys.push(tc_key),
                ItemDetail::Impl => impl_keys.push(tc_key),
                ItemDetail::Fn { .. } => fn_keys.push(tc_key),
                ItemDetail::Static { .. } => static_keys.push(tc_key),
                ItemDetail::Const { .. } => const_keys.push(tc_key),
                ItemDetail::TraitAlias
                | ItemDetail::Mod { .. }
                | ItemDetail::Use { .. }
                | ItemDetail::ExternCrate { .. }
                | ItemDetail::ExternBlock { .. }
                | ItemDetail::MacroRules { .. }
                | ItemDetail::MacroDef
                | ItemDetail::MacroCall { .. }
                | ItemDetail::Variant { .. }
                | ItemDetail::Field { .. }
                | ItemDetail::Error
                | ItemDetail::Unhandled { .. } => {}
            }
        }

        trait_keys.sort_unstable();
        alias_keys.sort_unstable();
        adt_keys.sort_unstable();
        impl_keys.sort_unstable();
        fn_keys.sort_unstable();
        static_keys.sort_unstable();
        const_keys.sort_unstable();

        // Pass 2: Traits and their associated items.
        for &tc_key in trait_keys.iter() {
            let info = world.items[&tc_key];
            world.lower_trait_head(tc_key, info)?;
        }

        // Pass 3: Type aliases.
        for &tc_key in alias_keys.iter() {
            let info = world.items[&tc_key];
            world.lower_type_alias_head(tc_key, info)?;
        }

        // Pass 4: ADTs (structs, enums, unions).
        for &tc_key in adt_keys.iter() {
            let info = world.items[&tc_key];
            world.lower_adt_head(tc_key, info)?;
        }

        // Pass 5: Trait and inherent impls + their associated types, fns, and consts.
        for &tc_key in impl_keys.iter() {
            let info = world.items[&tc_key];
            world.lower_impl_head(tc_key, info)?;
        }
        world.buckets.finalize();

        // Pass 6: Top-level functions, statics, and constants.
        for &tc_key in fn_keys.iter() {
            let info = world.items[&tc_key];
            let mut scope = ParamScope::empty(alloc);
            world.lower_fn_head(tc_key, info, &mut scope, &[])?;
        }
        for &tc_key in static_keys.iter() {
            let info = world.items[&tc_key];
            world.lower_static_head(tc_key, info);
        }
        for &tc_key in const_keys.iter() {
            let info = world.items[&tc_key];
            let mut scope = ParamScope::empty(alloc);
            world.lower_const_head(tc_key, info, &mut scope, &[]);
        }

        Ok(world)
    }

    fn lang_item_raw(&self, item: LangItem) -> Option<ItemKey> {
        if let Some((trait_lang, assoc_name)) = item.assoc_type() {
            let trait_key = self.lang_item_raw(trait_lang)?;
            if let Some(assoc) = self.buckets.assoc_items.get(&(trait_key, Name::of(assoc_name))) {
                return Some(assoc.item);
            }
        }
        if let Some(&k) = self.core_lang_items.get(&item) {
            return Some(k);
        }
        let name = lang_item_attr_name(item)?;
        self.langs_by_name.get(&Name::of(name)).copied()
    }

    fn fn_trait_method_raw(&self, which: FnTrait) -> Option<ItemKey> {
        let (lang, name) = match which {
            FnTrait::Fn => (LangItem::Fn, "call"),
            FnTrait::FnMut => (LangItem::FnMut, "call_mut"),
            FnTrait::FnOnce => (LangItem::FnOnce, "call_once"),
        };
        let tr = self.lang_item_raw(lang)?;
        self.buckets.assoc_items.get(&(tr, Name::of(name))).map(|a| a.item)
    }

    fn deref_fn_raw(&self, mutbl: Mutbl) -> Option<ItemKey> {
        let (lang, name) = match mutbl {
            Mutbl::Not => (LangItem::Deref, "deref"),
            Mutbl::Mut => (LangItem::DerefMut, "deref_mut"),
        };
        let tr = self.lang_item_raw(lang)?;
        self.buckets.assoc_items.get(&(tr, Name::of(name))).map(|a| a.item)
    }

    fn index_fn_raw(&self, mutbl: Mutbl) -> Option<ItemKey> {
        let (lang, name) = match mutbl {
            Mutbl::Not => (LangItem::Index, "index"),
            Mutbl::Mut => (LangItem::IndexMut, "index_mut"),
        };
        let tr = self.lang_item_raw(lang)?;
        self.buckets.assoc_items.get(&(tr, Name::of(name))).map(|a| a.item)
    }

    fn record_param_names(&mut self, item: ItemKey, scope: &ParamScope<'n>) {
        if scope.entries.is_empty() {
            return;
        }
        let mut names = AVec::with_capacity_in(scope.entries.len(), self.alloc);
        for e in scope.entries.iter() {
            names.push((e.name, e.index, e.is_const));
        }
        self.item_param_names.insert(item, names);
    }

    fn lower_trait_head(
        &mut self,
        tc_key: ItemKey,
        info: IndexedItem<'n>,
    ) -> Result<(), BootstrapError<'n>> {
        let mut cfg = CrateCfg { atoms: &self.crates.crates[info.krate].cfg };
        let edition = self.names.edition(info.krate);
        let Ok(zir) = lower_signature(info.text, edition, &mut cfg, self.alloc) else {
            return Ok(());
        };
        let view = zir.view();
        if view.cfg_out() {
            return Ok(());
        }

        let flags_bits = view.head[head::FLAGS];
        let trait_flags = parse_trait_flags(&view, flags_bits);
        let lang = self.lang_of_item.get(&tc_key).copied();

        let mut scope = ParamScope::empty(self.alloc);
        let self_ty = scope.push_trait_self(tc_key, &mut self.tys).map_err(|e| {
            BootstrapError::Front(fmt_msg(format_args!("trait Self: {e:?}"), self.alloc))
        })?;
        let (defaults, supertraits, preds) = {
            let ctx = HeadLowerCtx {
                names: self.names,
                items: &self.items,
                langs_by_name: &self.langs_by_name,
                core_lang_items: &self.core_lang_items,
                buckets: &self.buckets,
                type_aliases: &self.type_aliases,
                const_store: &self.const_store,
            };
            collect_generic_params(&view, info.module, &ctx, &mut scope, &mut self.tys, self.alloc).ok();
            let defaults =
                lower_generic_defaults(&view, info.module, &ctx, &mut scope, &mut self.tys, self.alloc)
                    .unwrap_or_else(|_| AVec::new_in(self.alloc));

            let mut supertraits = AVec::new_in(self.alloc);
            lower_supertraits(
                &view,
                self_ty,
                info.module,
                &ctx,
                &mut scope,
                &mut self.tys,
                &mut supertraits,
                self.alloc,
            )
            .ok();

            let mut preds = AVec::new_in(self.alloc);
            preds.extend_from_slice(&supertraits);
            lower_predicates(
                &view,
                tc_key,
                info.module,
                &ctx,
                &mut scope,
                &mut self.tys,
                &mut preds,
                self.alloc,
            )
            .ok();
            (defaults, supertraits, preds)
        };

        let generics = scope.total_count();
        self.container_self_ty.insert(tc_key, self_ty);
        self.record_param_names(tc_key, &scope);

        // Lower trait's associated types, methods, and associated constants.
        let mut assoc_types = AVec::new_in(self.alloc);
        let mut member_facts = AVec::new_in(self.alloc);

        let member_keys = self.collect_member_keys(info.krate, info.scope_key);
        let sized_trait = self.lang_item_raw(LangItem::Sized);

        for &m_tc in member_keys.iter() {
            let Some(&m_info) = self.items.get(&m_tc) else {
                continue;
            };
            let m_name = Name::of(m_info.name.unwrap_or(""));
            match m_info.detail {
                ItemDetail::TypeAlias => {
                    let mut m_cfg = CrateCfg { atoms: &self.crates.crates[m_info.krate].cfg };
                    let mut own_gat_params = 0u32;
                    let mut has_any_generics = false;
                    let mut default_ty = None;
                    if let Ok(m_zir) =
                        lower_signature(m_info.text, edition, &mut m_cfg, self.alloc)
                    {
                        let m_view = m_zir.view();
                        if !m_view.cfg_out() {
                            if let Ok(grows) = m_view.rows(m_view.list(head::GENERICS)) {
                                has_any_generics = !grows.is_empty();
                                for &gn in grows {
                                    if matches!(
                                        GenericParam::decode(gn),
                                        Ok(GenericParam::Type { .. } | GenericParam::Const { .. })
                                    ) {
                                        own_gat_params = own_gat_params.saturating_add(1);
                                    }
                                }
                            }
                            if let Some(tid) = m_view.head_opt(head::TY) {
                                let mut m_scope = ParamScope::child_of(&scope, self.alloc);
                                let ctx = HeadLowerCtx {
                                    names: self.names,
                                    items: &self.items,
                                    langs_by_name: &self.langs_by_name,
                                    core_lang_items: &self.core_lang_items,
                                    buckets: &self.buckets,
                                    type_aliases: &self.type_aliases,
                                    const_store: &self.const_store,
                                };
                                collect_generic_params(
                                    &m_view,
                                    m_info.module,
                                    &ctx,
                                    &mut m_scope,
                                    &mut self.tys,
                                    self.alloc,
                                )
                                .ok();
                                if let Ok(dt) = lower_type_ref(
                                    &m_view,
                                    TypeId(tid),
                                    m_info.module,
                                    &ctx,
                                    &mut m_scope,
                                    None,
                                    &mut self.tys,
                                    self.alloc,
                                ) {
                                    default_ty = Some(dt);
                                }
                            }
                        }
                    }
                    assoc_types.push(AssocTyDef { name: m_name, item: m_tc, default: default_ty });
                    member_facts.push(MemberFacts {
                        name: m_name,
                        shape: MemberShape::Type { generic: has_any_generics },
                    });
                    self.buckets.insert_assoc(tc_key, m_tc, m_name, AssocKind::Type, None);
                    self.buckets.insert_assoc_generics(
                        tc_key,
                        m_name,
                        AssocGenerics { parent: generics, own: own_gat_params },
                    );
                }
                ItemDetail::Fn { .. } => {
                    let mut m_scope = ParamScope::child_of(&scope, self.alloc);
                    if let Ok(Some((self_param, receiver, own_non_lt, m_flags))) =
                        self.lower_fn_head(m_tc, m_info, &mut m_scope, &preds)
                    {
                        self.buckets.insert_assoc(
                            tc_key,
                            m_tc,
                            m_name,
                            AssocKind::Fn { self_param },
                            None,
                        );
                        let m_clauses = self
                            .predicates
                            .get(&m_tc)
                            .map_or(self.empty_clauses.as_slice(), AVec::as_slice);
                        member_facts.push(trait_fn_member_facts(
                            m_name,
                            receiver,
                            own_non_lt,
                            m_flags,
                            m_clauses,
                            sized_trait,
                            self.tys.view(),
                        ));
                    }
                }
                ItemDetail::Const { .. } => {
                    let mut m_scope = ParamScope::child_of(&scope, self.alloc);
                    self.lower_const_head(m_tc, m_info, &mut m_scope, &preds);
                    self.buckets.insert_assoc(tc_key, m_tc, m_name, AssocKind::Const, None);
                    member_facts.push(MemberFacts { name: m_name, shape: MemberShape::Const });
                }
                _ => {}
            }
        }

        let mut const_params = AVec::with_capacity_in(scope.const_params.len(), self.alloc);
        const_params.extend_from_slice(&scope.const_params);
        let mut stored_preds = AVec::with_capacity_in(preds.len(), self.alloc);
        stored_preds.extend_from_slice(&preds);
        let mut stored_cp = AVec::with_capacity_in(const_params.len(), self.alloc);
        stored_cp.extend_from_slice(&const_params);

        self.predicates.insert(tc_key, stored_preds);
        self.const_params.insert(tc_key, stored_cp);
        self.buckets.insert_trait(
            tc_key,
            info.scope_key,
            LoweredTraitDef {
                generics,
                flags: trait_flags,
                lang,
                supertraits,
                assoc_types,
                members: member_facts,
                defaults,
                predicates: preds,
                const_params,
            },
        );
        Ok(())
    }

    fn lower_type_alias_head(
        &mut self,
        tc_key: ItemKey,
        info: IndexedItem<'n>,
    ) -> Result<(), BootstrapError<'n>> {
        let mut cfg = CrateCfg { atoms: &self.crates.crates[info.krate].cfg };
        let edition = self.names.edition(info.krate);
        let Ok(zir) = lower_signature(info.text, edition, &mut cfg, self.alloc) else {
            return Ok(());
        };
        let view = zir.view();
        if view.cfg_out() {
            return Ok(());
        }
        let Some(tid) = view.head_opt(head::TY) else {
            return Ok(());
        };
        let mut scope = ParamScope::empty(self.alloc);
        let (defaults, ty) = {
            let ctx = HeadLowerCtx {
                names: self.names,
                items: &self.items,
                langs_by_name: &self.langs_by_name,
                core_lang_items: &self.core_lang_items,
                buckets: &self.buckets,
                type_aliases: &self.type_aliases,
                const_store: &self.const_store,
            };
            collect_generic_params(&view, info.module, &ctx, &mut scope, &mut self.tys, self.alloc).ok();
            let defaults =
                lower_generic_defaults(&view, info.module, &ctx, &mut scope, &mut self.tys, self.alloc)
                    .unwrap_or_else(|_| AVec::new_in(self.alloc));
            let Ok(ty) = lower_type_ref(
                &view,
                TypeId(tid),
                info.module,
                &ctx,
                &mut scope,
                None,
                &mut self.tys,
                self.alloc,
            ) else {
                return Ok(());
            };
            (defaults, ty)
        };
        self.type_aliases.insert(
            tc_key,
            LoweredTypeAlias { generics: scope.total_count(), defaults, ty },
        );
        Ok(())
    }

    fn lower_adt_head(
        &mut self,
        tc_key: ItemKey,
        info: IndexedItem<'n>,
    ) -> Result<(), BootstrapError<'n>> {
        let mut cfg = CrateCfg { atoms: &self.crates.crates[info.krate].cfg };
        let edition = self.names.edition(info.krate);
        let Ok(zir) = lower_signature(info.text, edition, &mut cfg, self.alloc) else {
            return Ok(());
        };
        let view = zir.view();
        if view.cfg_out() {
            return Ok(());
        }
        let kind = match info.detail {
            ItemDetail::Struct => AdtKind::Struct,
            ItemDetail::Enum => AdtKind::Enum,
            ItemDetail::Union => AdtKind::Union,
            _ => return Ok(()),
        };

        let mut scope = ParamScope::empty(self.alloc);
        let mut preds = AVec::new_in(self.alloc);
        let (repr, valid_range, attrs) = parse_adt_attrs(&view, kind == AdtKind::Enum);
        let mut variants = AVec::new_in(self.alloc);
        let mut fields = AVec::new_in(self.alloc);
        let mut ctor_records: AVec<'n, (ItemKey, u32, u32, u32)> = AVec::new_in(self.alloc);

        {
            let ctx = HeadLowerCtx {
                names: self.names,
                items: &self.items,
                langs_by_name: &self.langs_by_name,
                core_lang_items: &self.core_lang_items,
                buckets: &self.buckets,
                type_aliases: &self.type_aliases,
                const_store: &self.const_store,
            };
            collect_generic_params(&view, info.module, &ctx, &mut scope, &mut self.tys, self.alloc).ok();
            lower_predicates(&view, tc_key, info.module, &ctx, &mut scope, &mut self.tys, &mut preds, self.alloc).ok();
        }
        let generics = scope.total_count();

        let field_rows = view.rows(view.list(head::FIELDS)).unwrap_or(&[]);
        match kind {
            AdtKind::Struct | AdtKind::Union => {
                let start = u32::try_from(fields.len()).unwrap_or(u32::MAX);
                for (fi, &node) in field_rows.iter().enumerate() {
                    let Ok(f) = ZirField::decode(node) else {
                        continue;
                    };
                    let field_name = match f.name {
                        Some(idx) => Name::of(view.name_text(idx).unwrap_or("")),
                        None => Name::of_index(u32::try_from(fi).unwrap_or(u32::MAX)),
                    };
                    let field_ty = {
                        let ctx = HeadLowerCtx {
                            names: self.names,
                            items: &self.items,
                            langs_by_name: &self.langs_by_name,
                            core_lang_items: &self.core_lang_items,
                            buckets: &self.buckets,
                            type_aliases: &self.type_aliases,
                            const_store: &self.const_store,
                        };
                        lower_type_ref(
                            &view,
                            f.ty,
                            info.module,
                            &ctx,
                            &mut scope,
                            None,
                            &mut self.tys,
                            self.alloc,
                        )
                        .unwrap_or_else(|_| self.tys.intern(PNode::Error).unwrap_or(PTy(0)))
                    };
                    fields.push(Field { name: field_name, ty: field_ty });
                }
                let len = u32::try_from(fields.len()).unwrap_or(u32::MAX) - start;
                let ctor = match view.head[head::SHAPE] {
                    1 => CtorKind::Tuple,
                    2 => CtorKind::Unit,
                    _ => CtorKind::Braces,
                };
                if ctor != CtorKind::Braces {
                    self.struct_ctors.insert(tc_key, ctor);
                }
                if ctor == CtorKind::Tuple {
                    ctor_records.push((tc_key, 0, start, len));
                }
                variants.push(Variant {
                    key: tc_key,
                    name: Name::of(info.name.unwrap_or("")),
                    ctor,
                    fields: List { start, len },
                });
            }
            AdtKind::Enum => {
                let scope_variants = self.names.variants(info.scope_key);
                for (vi, &node) in field_rows.iter().enumerate() {
                    let Ok(var) = ZirVariant::decode(node) else {
                        continue;
                    };
                    let vname = view.name_text(var.name).unwrap_or("");
                    let start = u32::try_from(fields.len()).unwrap_or(u32::MAX);
                    if let Ok(vfields) = view.rows(var.fields) {
                        for (fi, &fnode) in vfields.iter().enumerate() {
                            let Ok(f) = ZirField::decode(fnode) else {
                                continue;
                            };
                            let fname = match f.name {
                                Some(idx) => Name::of(view.name_text(idx).unwrap_or("")),
                                None => Name::of_index(u32::try_from(fi).unwrap_or(u32::MAX)),
                            };
                            let fty = {
                                let ctx = HeadLowerCtx {
                                    names: self.names,
                                    items: &self.items,
                                    langs_by_name: &self.langs_by_name,
                                    core_lang_items: &self.core_lang_items,
                                    buckets: &self.buckets,
                                    type_aliases: &self.type_aliases,
                                    const_store: &self.const_store,
                                };
                                lower_type_ref(
                                    &view,
                                    f.ty,
                                    info.module,
                                    &ctx,
                                    &mut scope,
                                    None,
                                    &mut self.tys,
                                    self.alloc,
                                )
                                .unwrap_or_else(|_| self.tys.intern(PNode::Error).unwrap_or(PTy(0)))
                            };
                            fields.push(Field { name: fname, ty: fty });
                        }
                    }
                    let len = u32::try_from(fields.len()).unwrap_or(u32::MAX) - start;
                    let ctor = match var.shape {
                        form::Shape::Record => CtorKind::Braces,
                        form::Shape::Tuple => CtorKind::Tuple,
                        form::Shape::Unit => CtorKind::Unit,
                    };
                    let vi_u32 = u32::try_from(vi).unwrap_or(u32::MAX);
                    let vkey = scope_variants
                        .and_then(|sv| sv.iter().find(|v| v.name == vname).or_else(|| sv.get(vi)))
                        .map_or_else(|| anon_const_key(tc_key, 2, vi_u32), |v| to_tc_key(v.key));
                    self.variant_parents.insert(vkey, (tc_key, vi_u32, ctor));
                    if ctor == CtorKind::Tuple {
                        ctor_records.push((vkey, vi_u32, start, len));
                    }
                    // Register explicit discriminant anonymous constant (`Variant = expr`).
                    if let Some(cid) = var.discriminant
                        && let Ok(br) = view.const_range(cid)
                        && let Some(raw_range) = view.item_relative(br)
                    {
                        let discr_key = anon_const_key(tc_key, 3, vi_u32);
                        self.const_store.explicit_discr_items.insert((tc_key, vi_u32), discr_key);
                        self.anon_consts.insert(
                            discr_key,
                            (info.krate, info.module, info.text, raw_range),
                        );
                        if let Ok(dtext) = view.text_at(br) {
                            let trimmed = dtext.trim();
                            let neg = trimmed.starts_with('-');
                            let mag = trimmed.trim_start_matches('-').trim();
                            if let Some(val) = parse_int_literal(mag)
                                && let Ok(signed) = i128::try_from(val)
                            {
                                let dval = if neg { -signed } else { signed };
                                self.const_store.discriminants.insert((tc_key, vi_u32), dval);
                            }
                        }
                    }
                    variants.push(Variant {
                        key: vkey,
                        name: Name::of(vname),
                        ctor,
                        fields: List { start, len },
                    });
                }
            }
        }

        // Synthesize constructor `FnSig`s for tuple structs and tuple enum variants.
        let mut param_tys = AVec::with_capacity_in(generics as usize, self.alloc);
        for i in 0..generics {
            let is_const = scope.entries.iter().any(|e| e.index == i && e.is_const);
            let n = if is_const { PNode::ConstParam(i) } else { PNode::Param(i) };
            if let Ok(pt) = self.tys.intern(n) {
                param_tys.push(pt);
            }
        }
        let adt_args = self.tys.intern_list(&param_tys).unwrap_or(List::EMPTY);
        let adt_out = self.tys.intern(PNode::Adt(tc_key, adt_args)).unwrap_or(PTy(0));

        for &(ckey, vidx, fstart, flen) in ctor_records.iter() {
            let mut c_inputs = AVec::with_capacity_in(flen as usize, self.alloc);
            let lo = fstart as usize;
            let hi = (fstart + flen) as usize;
            if let Some(slice) = fields.get(lo..hi) {
                for f in slice {
                    c_inputs.push(f.ty);
                }
            }
            self.ctor_fns.insert(ckey, (tc_key, vidx));
            self.fn_sigs.insert(
                ckey,
                LoweredFnSig {
                    parent_count: 0,
                    own_count: generics,
                    declared_count: generics,
                    self_param: false,
                    header: FnPtrHeader {
                        abi: blaze_typeck::Abi::Rust,
                        safety: blaze_typeck::Safety::Safe,
                        c_variadic: false,
                    },
                    inputs: c_inputs,
                    output: adt_out,
                    using_params: AVec::new_in(self.alloc),
                    explicit_empty_using: false,
                    has_body: false,
                    is_const: true,
                    is_intrinsic: false,
                    is_nounwind: true,
                    is_track_caller: false,
                    no_mangle: false,
                    export_name: None,
                    fn_attrs: FnAttrs::default(),
                },
            );
            let mut cpreds = AVec::with_capacity_in(preds.len(), self.alloc);
            cpreds.extend_from_slice(&preds);
            self.predicates.insert(ckey, cpreds);
            let mut ccp = AVec::with_capacity_in(scope.const_params.len(), self.alloc);
            ccp.extend_from_slice(&scope.const_params);
            self.const_params.insert(ckey, ccp);
        }

        self.predicates.insert(tc_key, preds);
        self.const_params.insert(tc_key, scope.const_params);
        self.item_attrs.insert(tc_key, attrs);
        self.adts.insert(
            tc_key,
            LoweredAdt { kind, generics, variants, fields, repr, valid_range },
        );
        Ok(())
    }

    fn lower_impl_head(
        &mut self,
        tc_key: ItemKey,
        info: IndexedItem<'n>,
    ) -> Result<(), BootstrapError<'n>> {
        let mut cfg = CrateCfg { atoms: &self.crates.crates[info.krate].cfg };
        let edition = self.names.edition(info.krate);
        let Ok(zir) = lower_signature(info.text, edition, &mut cfg, self.alloc) else {
            return Ok(());
        };
        let view = zir.view();
        if view.cfg_out() {
            return Ok(());
        }
        let Some(self_tid) = view.head_opt(head::SELF_TY) else {
            return Ok(());
        };

        let flags_bits = view.head[head::FLAGS];
        let mut polarity = if (flags_bits & sig::NEGATIVE) != 0 {
            ImplPolarity::Negative
        } else {
            ImplPolarity::Positive
        };
        if let Ok(attr_rows) = view.rows(view.list(head::ATTRS)) {
            for &anode in attr_rows {
                if let Ok(attr) = view.attr(anode)
                    && let Ok(path) = view.text_at(attr.path)
                    && path == "rustc_reservation_impl"
                {
                    polarity = ImplPolarity::Reservation;
                }
            }
        }

        let mut scope = ParamScope::empty(self.alloc);
        let (self_ty, self_shape, trait_key, trait_args, preds) = {
            let ctx = HeadLowerCtx {
                names: self.names,
                items: &self.items,
                langs_by_name: &self.langs_by_name,
                core_lang_items: &self.core_lang_items,
                buckets: &self.buckets,
                type_aliases: &self.type_aliases,
                const_store: &self.const_store,
            };
            collect_generic_params(&view, info.module, &ctx, &mut scope, &mut self.tys, self.alloc).ok();

            let Ok(self_ty) = lower_type_ref(
                &view,
                TypeId(self_tid),
                info.module,
                &ctx,
                &mut scope,
                None,
                &mut self.tys,
                self.alloc,
            ) else {
                return Ok(());
            };
            scope.self_ty = Some(self_ty);
            let self_shape = shape_of_pty(self.tys.view(), self_ty);

            let mut trait_key = None;
            let mut trait_args = ArgsAfterSelf::NONE;
            if let Some(tr_tid) = view.head_opt(head::TRAIT) {
                let Ok(form::TypeRef::Path(tr_pid)) = view.ty(TypeId(tr_tid)) else {
                    return Ok(());
                };
                let Some((tr, tr_seg)) =
                    resolve_trait_path_key(&view, tr_pid, info.module, &ctx, self.alloc)
                else {
                    // Never downgrade an unresolved explicit trait impl into an inherent impl.
                    return Ok(());
                };
                trait_key = Some(tr);
                let mut full_args = AVec::new_in(self.alloc);
                full_args.push(self_ty);
                crate::lower::collect_positional_generic_args(
                    &view,
                    tr_seg,
                    info.module,
                    &ctx,
                    &mut scope,
                    &mut self.tys,
                    &mut full_args,
                    self.alloc,
                )
                .ok();
                // Fill omitted trailing trait arguments from the trait's declared defaults
                // (e.g. `impl Add for T` fills `Rhs = Self`).
                if let Some(tr_def) = ctx.buckets.traits.get(&tr) {
                    let expected = tr_def.generics as usize;
                    while full_args.len() < expected {
                        let def_idx = full_args.len().saturating_sub(1);
                        let Some(Some(def_ty)) = tr_def.defaults.get(def_idx).copied() else {
                            break;
                        };
                        match self.tys.subst(def_ty, &full_args) {
                            Ok(filled) => full_args.push(filled),
                            Err(_) => break,
                        }
                    }
                }
                if let Ok(with_self) = self.tys.intern_list(&full_args)
                    && let Ok(split) = ArgsAfterSelf::split(self.tys.view(), with_self, self_ty)
                {
                    trait_args = split;
                }
            }

            let mut preds = AVec::new_in(self.alloc);
            lower_predicates(
                &view,
                tc_key,
                info.module,
                &ctx,
                &mut scope,
                &mut self.tys,
                &mut preds,
                self.alloc,
            )
            .ok();
            (self_ty, self_shape, trait_key, trait_args, preds)
        };

        let generics = scope.total_count();
        self.container_self_ty.insert(tc_key, self_ty);
        self.record_param_names(tc_key, &scope);

        let inherent_shape = if trait_key.is_none() { Some(self_shape) } else { None };
        let mut assoc_types = AVec::new_in(self.alloc);
        let member_keys = self.collect_member_keys(info.krate, info.scope_key);

        for &m_tc in member_keys.iter() {
            let Some(&m_info) = self.items.get(&m_tc) else {
                continue;
            };
            let m_name = Name::of(m_info.name.unwrap_or(""));
            match m_info.detail {
                ItemDetail::TypeAlias => {
                    let mut m_cfg = CrateCfg { atoms: &self.crates.crates[m_info.krate].cfg };
                    if let Ok(m_zir) = lower_signature(m_info.text, edition, &mut m_cfg, self.alloc) {
                        let m_view = m_zir.view();
                        if !m_view.cfg_out()
                            && let Some(rhs_tid) = m_view.head_opt(head::TY)
                        {
                            let mut m_scope = ParamScope::child_of(&scope, self.alloc);
                            let ctx = HeadLowerCtx {
                                names: self.names,
                                items: &self.items,
                                langs_by_name: &self.langs_by_name,
                                core_lang_items: &self.core_lang_items,
                                buckets: &self.buckets,
                                type_aliases: &self.type_aliases,
                                const_store: &self.const_store,
                            };
                            collect_generic_params(
                                &m_view,
                                m_info.module,
                                &ctx,
                                &mut m_scope,
                                &mut self.tys,
                                self.alloc,
                            )
                            .ok();
                            if let Ok(rhs_ty) = lower_type_ref(
                                &m_view,
                                TypeId(rhs_tid),
                                m_info.module,
                                &ctx,
                                &mut m_scope,
                                None,
                                &mut self.tys,
                                self.alloc,
                            ) {
                                assoc_types.push((m_name, rhs_ty));
                            }
                        }
                    }
                    self.buckets.insert_assoc(
                        tc_key,
                        m_tc,
                        m_name,
                        AssocKind::Type,
                        inherent_shape,
                    );
                }
                ItemDetail::Fn { .. } => {
                    let mut m_scope = ParamScope::child_of(&scope, self.alloc);
                    if let Ok(Some((self_param, _, _, _))) =
                        self.lower_fn_head(m_tc, m_info, &mut m_scope, &preds)
                    {
                        self.buckets.insert_assoc(
                            tc_key,
                            m_tc,
                            m_name,
                            AssocKind::Fn { self_param },
                            inherent_shape,
                        );
                    }
                }
                ItemDetail::Const { .. } => {
                    let mut m_scope = ParamScope::child_of(&scope, self.alloc);
                    self.lower_const_head(m_tc, m_info, &mut m_scope, &preds);
                    self.buckets.insert_assoc(
                        tc_key,
                        m_tc,
                        m_name,
                        AssocKind::Const,
                        inherent_shape,
                    );
                }
                _ => {}
            }
        }

        let mut stored_preds = AVec::with_capacity_in(preds.len(), self.alloc);
        stored_preds.extend_from_slice(&preds);
        let mut stored_cp = AVec::with_capacity_in(scope.const_params.len(), self.alloc);
        stored_cp.extend_from_slice(&scope.const_params);
        let mut header_cp = AVec::with_capacity_in(scope.const_params.len(), self.alloc);
        header_cp.extend_from_slice(&scope.const_params);

        self.predicates.insert(tc_key, stored_preds);
        self.const_params.insert(tc_key, stored_cp);
        self.buckets.insert_impl(
            tc_key,
            LoweredImplHeader {
                generics,
                self_ty,
                self_shape,
                trait_: trait_key,
                trait_args,
                assoc_types,
                polarity,
                predicates: preds,
                const_params: header_cp,
            },
        );
        Ok(())
    }

    fn lower_fn_head(
        &mut self,
        tc_key: ItemKey,
        info: IndexedItem<'n>,
        scope: &mut ParamScope<'n>,
        parent_preds: &[PClause],
    ) -> Result<Option<(bool, blaze_typeck::dyn_compat::Receiver, u32, u32)>, BootstrapError<'n>> {
        let mut cfg = CrateCfg { atoms: &self.crates.crates[info.krate].cfg };
        let edition = self.names.edition(info.krate);
        let Ok(zir) = lower_signature(info.text, edition, &mut cfg, self.alloc) else {
            return Ok(None);
        };
        let view = zir.view();
        if view.cfg_out() {
            return Ok(None);
        }
        let flags = view.head[head::FLAGS];
        let has_body = (flags & sig::HAS_BODY) != 0;
        let safety = if (flags & sig::UNSAFE) != 0 {
            blaze_typeck::Safety::Unsafe
        } else {
            blaze_typeck::Safety::Safe
        };
        let c_variadic = (flags & sig::VARIADIC) != 0;
        let explicit_empty_using = (flags & sig::EXPLICIT_EMPTY_USING) != 0;
        let abi = parse_fn_abi(&view, flags);
        let meta = parse_fn_meta(&view, flags, self.alloc);

        let mut preds = AVec::with_capacity_in(parent_preds.len(), self.alloc);
        preds.extend_from_slice(parent_preds);

        let (declared_own, inputs, using_params, self_param, receiver, output) = {
            let ctx = HeadLowerCtx {
                names: self.names,
                items: &self.items,
                langs_by_name: &self.langs_by_name,
                core_lang_items: &self.core_lang_items,
                buckets: &self.buckets,
                type_aliases: &self.type_aliases,
                const_store: &self.const_store,
            };
            collect_generic_params(&view, info.module, &ctx, scope, &mut self.tys, self.alloc).ok();
            let declared_own = scope.declared_count;

            let (inputs, using_params, self_param, receiver) = lower_fn_params(
                &view,
                info.module,
                &ctx,
                scope,
                &mut preds,
                &mut self.tys,
                self.alloc,
            )
            .map_err(|err| {
                BootstrapError::Front(fmt_msg(
                    format_args!("fn param lowering error: {err:?}"),
                    self.alloc,
                ))
            })?;

            let output = match view.head_opt(head::TY) {
                Some(tid) => lower_type_ref(
                    &view,
                    TypeId(tid),
                    info.module,
                    &ctx,
                    scope,
                    None,
                    &mut self.tys,
                    self.alloc,
                )
                .unwrap_or_else(|_| self.tys.intern(PNode::Error).unwrap_or(PTy(0))),
                None => {
                    let unit_list = self.tys.intern_list(&[]).unwrap_or(List::EMPTY);
                    self.tys.intern(PNode::Tuple(unit_list)).unwrap_or(PTy(0))
                }
            };

            lower_predicates(
                &view,
                tc_key,
                info.module,
                &ctx,
                scope,
                &mut self.tys,
                &mut preds,
                self.alloc,
            )
            .ok();
            (declared_own, inputs, using_params, self_param, receiver, output)
        };

        let parent_count = scope.parent_count;
        let own_count = scope.own_count;
        let declared_count = scope.declared_count;

        let mut cp = AVec::with_capacity_in(scope.const_params.len(), self.alloc);
        cp.extend_from_slice(&scope.const_params);

        self.record_param_names(tc_key, scope);
        self.predicates.insert(tc_key, preds);
        self.const_params.insert(tc_key, cp);
        self.item_attrs.insert(tc_key, meta.type_attrs);
        self.fn_sigs.insert(
            tc_key,
            LoweredFnSig {
                parent_count,
                own_count,
                declared_count,
                self_param,
                header: FnPtrHeader { abi, safety, c_variadic },
                inputs,
                output,
                using_params,
                explicit_empty_using,
                has_body,
                is_const: meta.is_const,
                is_intrinsic: meta.is_intrinsic,
                is_nounwind: meta.is_nounwind,
                is_track_caller: meta.is_track_caller,
                no_mangle: meta.no_mangle,
                export_name: meta.export_name,
                fn_attrs: meta.fn_attrs,
            },
        );
        Ok(Some((self_param, receiver, declared_own, flags)))
    }

    fn lower_const_head(
        &mut self,
        tc_key: ItemKey,
        info: IndexedItem<'n>,
        scope: &mut ParamScope<'n>,
        parent_preds: &[PClause],
    ) {
        let mut cfg = CrateCfg { atoms: &self.crates.crates[info.krate].cfg };
        let edition = self.names.edition(info.krate);
        let Ok(zir) = lower_signature(info.text, edition, &mut cfg, self.alloc) else {
            return;
        };
        let view = zir.view();
        if view.cfg_out() {
            return;
        }
        let mut preds = AVec::with_capacity_in(parent_preds.len(), self.alloc);
        preds.extend_from_slice(parent_preds);
        let value_ty = {
            let ctx = HeadLowerCtx {
                names: self.names,
                items: &self.items,
                langs_by_name: &self.langs_by_name,
                core_lang_items: &self.core_lang_items,
                buckets: &self.buckets,
                type_aliases: &self.type_aliases,
                const_store: &self.const_store,
            };
            collect_generic_params(&view, info.module, &ctx, scope, &mut self.tys, self.alloc).ok();
            let vty = match view.head_opt(head::TY) {
                Some(tid) => lower_type_ref(
                    &view,
                    TypeId(tid),
                    info.module,
                    &ctx,
                    scope,
                    None,
                    &mut self.tys,
                    self.alloc,
                )
                .unwrap_or_else(|_| self.tys.intern(PNode::Error).unwrap_or(PTy(0))),
                None => self.tys.intern(PNode::Error).unwrap_or(PTy(0)),
            };
            lower_predicates(&view, tc_key, info.module, &ctx, scope, &mut self.tys, &mut preds, self.alloc).ok();
            vty
        };
        let mut cp = AVec::with_capacity_in(scope.const_params.len(), self.alloc);
        cp.extend_from_slice(&scope.const_params);
        let mut attrs = TypeAttrs::default();
        attrs.0 |= TypeAttrs::CONST_BODY;
        let has_body = (view.head[head::FLAGS] & sig::HAS_BODY) != 0;
        self.record_param_names(tc_key, scope);
        self.predicates.insert(tc_key, preds);
        self.const_params.insert(tc_key, cp);
        self.item_attrs.insert(tc_key, attrs);
        self.fn_sigs.insert(
            tc_key,
            LoweredFnSig {
                parent_count: scope.parent_count,
                own_count: scope.own_count,
                declared_count: scope.declared_count,
                self_param: false,
                header: FnPtrHeader {
                    abi: blaze_typeck::Abi::Rust,
                    safety: blaze_typeck::Safety::Safe,
                    c_variadic: false,
                },
                inputs: AVec::new_in(self.alloc),
                output: value_ty,
                using_params: AVec::new_in(self.alloc),
                explicit_empty_using: false,
                has_body,
                is_const: true,
                is_intrinsic: false,
                is_nounwind: false,
                is_track_caller: false,
                no_mangle: false,
                export_name: None,
                fn_attrs: FnAttrs::default(),
            },
        );
    }

    fn lower_static_head(&mut self, tc_key: ItemKey, info: IndexedItem<'n>) {
        let mut cfg = CrateCfg { atoms: &self.crates.crates[info.krate].cfg };
        let edition = self.names.edition(info.krate);
        let Ok(zir) = lower_signature(info.text, edition, &mut cfg, self.alloc) else {
            return;
        };
        let view = zir.view();
        if view.cfg_out() {
            return;
        }
        let flags = view.head[head::FLAGS];
        let mutable = (flags & sig::MUT) != 0;
        let has_body = (flags & sig::HAS_BODY) != 0;
        let mut thread_local = false;
        let mut extern_weak = false;
        if let Ok(rows) = view.rows(view.list(head::ATTRS)) {
            for &node in rows {
                if let Ok(attr) = view.attr(node)
                    && let Ok(path) = view.text_at(attr.path)
                {
                    if path == "thread_local" {
                        thread_local = true;
                    } else if path == "linkage"
                        && let Ok(args) = view.text_at(attr.args)
                        && args.contains("extern_weak")
                    {
                        extern_weak = true;
                    }
                }
            }
        }
        let value_ty = {
            let mut scope = ParamScope::empty(self.alloc);
            let ctx = HeadLowerCtx {
                names: self.names,
                items: &self.items,
                langs_by_name: &self.langs_by_name,
                core_lang_items: &self.core_lang_items,
                buckets: &self.buckets,
                type_aliases: &self.type_aliases,
                const_store: &self.const_store,
            };
            match view.head_opt(head::TY) {
                Some(tid) => lower_type_ref(
                    &view,
                    TypeId(tid),
                    info.module,
                    &ctx,
                    &mut scope,
                    None,
                    &mut self.tys,
                    self.alloc,
                )
                .unwrap_or_else(|_| self.tys.intern(PNode::Error).unwrap_or(PTy(0))),
                None => self.tys.intern(PNode::Error).unwrap_or(PTy(0)),
            }
        };
        let mut attrs = TypeAttrs::default();
        attrs.0 |= TypeAttrs::CONST_BODY;
        self.item_attrs.insert(tc_key, attrs);
        self.statics.insert(tc_key, StaticItem { thread_local, mutable, extern_weak });
        self.fn_sigs.insert(
            tc_key,
            LoweredFnSig {
                parent_count: 0,
                own_count: 0,
                declared_count: 0,
                self_param: false,
                header: FnPtrHeader {
                    abi: blaze_typeck::Abi::Rust,
                    safety: blaze_typeck::Safety::Safe,
                    c_variadic: false,
                },
                inputs: AVec::new_in(self.alloc),
                output: value_ty,
                using_params: AVec::new_in(self.alloc),
                explicit_empty_using: false,
                has_body,
                is_const: true,
                is_intrinsic: false,
                is_nounwind: false,
                is_track_caller: false,
                no_mangle: false,
                export_name: None,
                fn_attrs: FnAttrs::default(),
            },
        );
    }

    fn collect_member_keys(&self, krate: usize, owner_scope_key: ScopeItemKey) -> AVec<'n, ItemKey> {
        let mut out = AVec::new_in(self.alloc);
        if let Some(members) = self.names.krate(krate).tables.members.get(&owner_scope_key) {
            for m in members.iter() {
                out.push(to_tc_key(m.key));
            }
        }
        out
    }

    fn fn_sig_view(&self, item: ItemKey) -> Option<FnSig<'_>> {
        let s = self.fn_sigs.get(&item)?;
        Some(FnSig {
            parent_count: s.parent_count,
            own_count: s.own_count,
            declared_count: s.declared_count,
            self_param: s.self_param,
            header: s.header,
            c_variadic: s.header.c_variadic,
            legacy_const_generics: &[],
            using_params: s.using_params.as_slice(),
            explicit_empty_using: s.explicit_empty_using,
            return_region: None,
            return_regions: &[],
            param_regions: &[],
            param_views: &[],
            inputs: s.inputs.as_slice(),
            output: s.output,
            types: self.tys.view(),
        })
    }

    fn adt_view(&self, item: ItemKey) -> Option<Adt<'_>> {
        let a = self.adts.get(&item)?;
        Some(Adt {
            kind: a.kind,
            generics: a.generics,
            variants: a.variants.as_slice(),
            fields: a.fields.as_slice(),
            types: self.tys.view(),
        })
    }

    /// Locates the root `main` function item in `bin_krate`.
    fn find_main(&self, bin_krate: usize) -> Result<(ItemKey, EntryKind), BootstrapError<'n>> {
        let root_mod = self.names.root(bin_krate);
        let written = Written { kind: PathKind::Plain, segments: &["main"] };
        let resolved = self
            .names
            .path(root_mod, Namespace::Values, written, self.alloc)
            .map_err(|err| {
                BootstrapError::Front(fmt_msg(
                    format_args!(
                        "binary crate `{}` has no `main` function in its root module: {err:?}",
                        self.names.krate(bin_krate).name
                    ),
                    self.alloc,
                ))
            })?;
        let main_key = to_tc_key(resolved.def.key);
        let sig = self.fn_sigs.get(&main_key).ok_or_else(|| {
            BootstrapError::Front(fmt_msg(
                format_args!(
                    "resolved `main` in `{}` is not a lowered function item",
                    self.names.krate(bin_krate).name
                ),
                self.alloc,
            ))
        })?;
        let entry_kind = match sig.header.abi {
            blaze_typeck::Abi::C
            | blaze_typeck::Abi::CUnwind
            | blaze_typeck::Abi::System
            | blaze_typeck::Abi::SystemUnwind => EntryKind::CMain,
            _ => EntryKind::RustMain,
        };
        Ok((main_key, entry_kind))
    }

    fn set_active_body(
        &mut self,
        owner: ItemKey,
        module: ScopeItemKey,
        view: &ZirBodyView<'_>,
        body: &TypeckBody<'_>,
    ) {
        self.active_owner = Some(owner);
        self.active_module = Some(module);
        self.active_names.clear();
        for i in 0..view.names.len() {
            let idx = NameIdx(u32::try_from(i).unwrap_or(u32::MAX));
            if let (Ok(raw), Ok(text)) = (view.name(idx), view.name_text(idx)) {
                self.active_names.insert(Name(raw), AString::from_str_in(text, self.alloc));
            }
        }
        self.active_path_kinds.clear();
        for i in 0..view.paths.len() {
            let pid = PathIdx(u32::try_from(i).unwrap_or(u32::MAX));
            if let Ok(pr) = view.path(pid) {
                let kind = path_kind_of(view, pr);
                self.active_path_kinds.insert(pid, kind);
            }
        }
        self.active_path_ns.clear();
        for (i, &ns) in body.path_ns.iter().enumerate() {
            self.active_path_ns.insert(PathIdx(u32::try_from(i).unwrap_or(u32::MAX)), ns);
        }
        self.active_traits.clear();
        if let Ok(in_scope) = self.names.traits_in_scope(module, self.alloc) {
            for &k in in_scope.iter() {
                self.active_traits.push(to_tc_key(k));
            }
        }
        self.active_traits.sort_unstable();
        self.active_traits.dedup();
    }

    fn build_param_scope_for(&self, item: ItemKey) -> ParamScope<'n> {
        let mut scope = ParamScope::empty(self.alloc);
        if let Some(params) = self.item_param_names.get(&item) {
            for &(name, index, is_const) in params.iter() {
                scope.entries.push(crate::lower::ParamEntry {
                    name,
                    index,
                    is_const,
                    const_ty: None,
                });
            }
        }
        if let Some(sig) = self.fn_sigs.get(&item) {
            scope.parent_count = sig.parent_count;
            scope.own_count = sig.own_count;
            scope.declared_count = sig.declared_count;
        }
        if let Some(info) = self.items.get(&item)
            && let Some(container) = info.container
        {
            scope.self_ty = self.container_self_ty.get(&container).copied();
            if self.buckets.traits.get(&container).is_some() {
                scope.self_trait = Some(container);
            }
        }
        scope
    }

    /// Lazily lowers and type-checks `item` once, caching its `CheckedBodyEntry`, closure facts,
    /// and opaque hidden types. Resolves demand-driven `Outcome::Need` (constants, closures,
    /// opaques) via a bounded settle loop.
    fn ensure_body_checked(
        &mut self,
        item: ItemKey,
        ground: &mut PortableTys<'n>,
        layouts: &mut Layouts<Alloc<'n>>,
        codes: &mut Codes<Alloc<'n>>,
    ) -> Result<(), BootstrapError<'n>> {
        if self.checked_bodies.get(&item).is_some() {
            return Ok(());
        }
        if self.active_checking.get(&item).is_some() {
            return Err(BootstrapError::Front(fmt_msg(
                format_args!("cyclic body check / consteval dependency on item {:032x}", item.0),
                self.alloc,
            )));
        }
        self.active_checking.insert(item, ());
        let res = self.ensure_body_checked_inner(item, ground, layouts, codes);
        self.active_checking.remove(&item);
        res
    }

    fn ensure_body_checked_inner(
        &mut self,
        item: ItemKey,
        ground: &mut PortableTys<'n>,
        layouts: &mut Layouts<Alloc<'n>>,
        codes: &mut Codes<Alloc<'n>>,
    ) -> Result<(), BootstrapError<'n>> {

        let (krate, module, text, anon_range, display_name) =
            if let Some(&(krate, module, text, range)) = self.anon_consts.get(&item) {
                (krate, module, text, Some(range), "<anon_const>")
            } else if let Some(&info) = self.items.get(&item) {
                (info.krate, info.module, info.text, None, info.name.unwrap_or("<anon>"))
            } else {
                return Err(BootstrapError::Front(fmt_msg(
                    format_args!("cannot check unknown item {:032x}", item.0),
                    self.alloc,
                )));
            };

        let mut cfg = CrateCfg { atoms: &self.crates.crates[krate].cfg };
        let mut values = ModuleValues {
            names: self.names,
            module,
            items: &self.items,
            variants: &self.variant_parents,
            ctors: &self.struct_ctors,
        };
        let edition = self.names.edition(krate);

        let zir_body = match anon_range {
            Some(range) => lower_anon_const(text, range, edition, &mut cfg, &mut values, self.alloc)
                .map_err(|need| {
                    BootstrapError::Front(fmt_msg(
                        format_args!(
                            "anon const lowering of `{display_name}` stopped on {} unknown atom(s)",
                            need.atoms.len()
                        ),
                        self.alloc,
                    ))
                })?,
            None => lower_body(text, edition, &mut cfg, &mut values, self.alloc).map_err(|need| {
                BootstrapError::Front(fmt_msg(
                    format_args!(
                        "body lowering of `{display_name}` stopped on {} unknown cfg/name atom(s)",
                        need.atoms.len()
                    ),
                    self.alloc,
                ))
            })?,
        };

        let mut body_tys = PortableTys::new_in(self.alloc);
        let mut param_scope = self.build_param_scope_for(item);
        let tc_body = {
            let zir_view = zir_body.view();
            let mut adapter = BodyTypesAdapter {
                module,
                ctx: self,
                scope: &mut param_scope,
                alloc: self.alloc,
            };
            to_typeck(&zir_view, item, &mut body_tys, &mut adapter, self.alloc).map_err(|why| {
                BootstrapError::Front(fmt_msg(
                    format_args!("ZIR -> typeck conversion failed for `{display_name}`: {why:?}"),
                    self.alloc,
                ))
            })?
        };

        let mut hints = Needs::new_in(self.alloc);
        let checked = 'settle: {
            for _round in 0..MAX_CHECK_ROUNDS {
                {
                    let zir_view = zir_body.view();
                    self.set_active_body(item, module, &zir_view, &tc_body);
                }
                let body_view: BodyView<'_> = tc_body.view(body_tys.view());
                let mut infer = InferCtx::analysis_in(self.alloc);
                match check(&body_view, self, &mut infer, &hints, self.alloc).map_err(|err| {
                    BootstrapError::Typeck(fmt_msg(
                        format_args!("typeck error in `{display_name}`: {err:?}"),
                        self.alloc,
                    ))
                })? {
                    Outcome::Done(c) => break 'settle c,
                    Outcome::Need(needs) => {
                        let mut progressed = false;
                        for &q in needs.missing.iter() {
                            match q {
                                Question::Const(c) => {
                                    if self
                                        .eval_const_settled(c, List::EMPTY, ground, layouts, codes)
                                        .is_ok()
                                    {
                                        progressed = true;
                                    }
                                }
                                Question::Closure(owner, _) if owner != item => {
                                    if self
                                        .ensure_body_checked(owner, ground, layouts, codes)
                                        .is_ok()
                                    {
                                        progressed = true;
                                    }
                                }
                                Question::Opaque(op) => {
                                    if let Some(&(owner, _)) = self.opaque_hidden.get(&op)
                                        && owner != item
                                        && self
                                            .ensure_body_checked(owner, ground, layouts, codes)
                                            .is_ok()
                                    {
                                        progressed = true;
                                    }
                                }
                                _ => {}
                            }
                        }
                        if !progressed {
                            return Err(BootstrapError::Typeck(fmt_msg(
                                format_args!(
                                    "typeck of `{display_name}` stopped on {} missing world fact(s) (first: {:?})",
                                    needs.missing.len(),
                                    needs.first
                                ),
                                self.alloc,
                            )));
                        }
                        hints = needs;
                    }
                }
            }
            return Err(BootstrapError::Typeck(fmt_msg(
                format_args!("typeck of `{display_name}` did not settle within {MAX_CHECK_ROUNDS} rounds"),
                self.alloc,
            )));
        };

        if !checked.diags.is_empty() {
            return Err(BootstrapError::Typeck(fmt_msg(
                format_args!(
                    "typeck reported {} diagnostic(s) in `{display_name}`",
                    checked.diags.len()
                ),
                self.alloc,
            )));
        }

        // Register any opaque hidden types defined by this body.
        for &(op_key, hidden_ty) in checked.hidden.iter() {
            self.opaque_hidden.insert(op_key, (item, hidden_ty));
        }

        let generics = self
            .fn_sigs
            .get(&item)
            .map_or(0, |s| s.parent_count.saturating_add(s.own_count));
        let entry = CheckedBodyEntry::new(
            text,
            zir_body,
            body_tys,
            tc_body,
            checked,
            generics,
            self.alloc,
        );
        self.checked_bodies.insert(item, entry);
        Ok(())
    }

    /// Evaluates constant/static `(item, args)` via `blaze-consteval`'s iterative `Settle` loop.
    fn eval_const_settled(
        &mut self,
        item: ItemKey,
        args: List,
        ground: &mut PortableTys<'n>,
        layouts: &mut Layouts<Alloc<'n>>,
        codes: &mut Codes<Alloc<'n>>,
    ) -> Result<RecordKey, BootstrapError<'n>> {
        let root_key = ConstStore::key_of(item, args, ground, self.alloc).ok_or_else(|| {
            BootstrapError::Front(fmt_msg(
                format_args!("failed to compute const record key for {:032x}", item.0),
                self.alloc,
            ))
        })?;
        if self.const_store.records.get(&root_key).is_some() {
            return Ok(root_key);
        }

        let mut settle = Settle::new(
            Need { kind: NeedKind::Value, item, args },
            MAX_CONST_DEPTH,
            self.alloc,
        );

        for _step in 0..MAX_CONST_STEPS {
            let Some(need) = settle.next() else {
                return Ok(root_key);
            };
            match need.kind {
                NeedKind::Body => {
                    self.ensure_body_checked(need.item, ground, layouts, codes)?;
                    settle.done();
                }
                NeedKind::Value => {
                    if let Some(k) = ConstStore::key_of(need.item, need.args, ground, self.alloc)
                        && self.const_store.records.get(&k).is_some()
                    {
                        settle.done();
                        continue;
                    }
                    let outcome = {
                        let cw = BootstrapConstWorld { world: self, alloc: self.alloc };
                        value_of(
                            &cw,
                            layouts,
                            codes,
                            need.item,
                            need.args,
                            ground,
                            Limits::DEFAULT,
                            self.alloc,
                        )
                    };
                    match outcome {
                        Ok(Answer::Done(rec)) => {
                            self.const_store
                                .insert_record(need.item, need.args.len == 0, rec);
                            settle.done();
                        }
                        Ok(Answer::Need(sub)) => {
                            settle.need(sub).map_err(|err| {
                                BootstrapError::Front(fmt_msg(
                                    format_args!("consteval cycle/depth error: {err:?}"),
                                    self.alloc,
                                ))
                            })?;
                        }
                        Err(err) => {
                            return Err(BootstrapError::Front(fmt_msg(
                                format_args!("consteval failed for {:032x}: {err:?}", need.item.0),
                                self.alloc,
                            )));
                        }
                    }
                }
            }
        }

        Err(BootstrapError::Front(fmt_msg(
            format_args!("consteval exceeded {MAX_CONST_STEPS} settle steps for {:032x}", item.0),
            self.alloc,
        )))
    }

    /// Evaluates an enum variant's explicit discriminant via `blaze-consteval::eval_discriminant`.
    fn eval_enum_discriminant(
        &mut self,
        adt: ItemKey,
        variant: u32,
        ground: &mut PortableTys<'n>,
        layouts: &mut Layouts<Alloc<'n>>,
        codes: &mut Codes<Alloc<'n>>,
    ) -> Result<i128, BootstrapError<'n>> {
        if let Some(&val) = self.const_store.discriminants.get(&(adt, variant)) {
            return Ok(val);
        }
        for _ in 0..MAX_CHECK_ROUNDS {
            let answer = {
                let cw = BootstrapConstWorld { world: self, alloc: self.alloc };
                eval_discriminant(&cw, adt, variant, self.alloc)
            };
            match answer {
                Ok(Answer::Done(val)) => {
                    self.const_store.discriminants.insert((adt, variant), val);
                    return Ok(val);
                }
                Ok(Answer::Need(need)) => match need.kind {
                    NeedKind::Body => {
                        self.ensure_body_checked(need.item, ground, layouts, codes)?;
                    }
                    NeedKind::Value => {
                        self.eval_const_settled(need.item, need.args, ground, layouts, codes)?;
                    }
                },
                Err(err) => {
                    return Err(BootstrapError::Front(fmt_msg(
                        format_args!("enum discriminant eval failed: {err:?}"),
                        self.alloc,
                    )));
                }
            }
        }
        Err(BootstrapError::Front(fmt_msg(
            format_args!("enum discriminant eval did not settle for {:032x}#{variant}", adt.0),
            self.alloc,
        )))
    }
}

impl World for BootstrapWorld<'_> {
    fn fn_sig(&self, _seal: Seal, item: ItemKey) -> Fetch<Option<FnSig<'_>>> {
        Ok(self.fn_sig_view(item))
    }

    fn predicates(&self, _seal: Seal, item: ItemKey) -> Fetch<Predicates<'_>> {
        let clauses = self
            .predicates
            .get(&item)
            .map_or(self.empty_clauses.as_slice(), AVec::as_slice);
        Ok(Predicates { clauses, types: self.tys.view(), regions: None })
    }

    fn adt(&self, _seal: Seal, item: ItemKey) -> Fetch<Option<Adt<'_>>> {
        Ok(self.adt_view(item))
    }

    fn impls_of(&self, _seal: Seal, trait_: ItemKey, shape: Shape) -> Fetch<&[ItemKey]> {
        Ok(self.buckets.impls_of(trait_, shape))
    }

    fn impl_header(&self, _seal: Seal, item: ItemKey) -> Fetch<Option<ImplHeader<'_>>> {
        Ok(self.buckets.impl_header(item, self.tys.view()))
    }

    fn inherent(&self, _seal: Seal, shape: Shape, name: Name) -> Fetch<&[AssocItem]> {
        Ok(self.buckets.inherent(shape, name))
    }

    fn assoc_item(&self, _seal: Seal, container: ItemKey, name: Name) -> Fetch<Option<AssocItem>> {
        Ok(self.buckets.assoc_items.get(&(container, name)).copied())
    }

    fn traits_in_scope(&self, _seal: Seal, _scope: ScopeId) -> Fetch<&[ItemKey]> {
        Ok(self.active_traits.as_slice())
    }

    fn resolve_path(
        &self,
        _seal: Seal,
        _scope: ScopeId,
        path: PathIdx,
        segments: &[Name],
    ) -> Fetch<PathAnswer> {
        let Some(module) = self.active_module else {
            return Ok(Err(PathMiss::Whole));
        };
        let mut seg_strs = AVec::with_capacity_in(segments.len(), self.alloc);
        for &seg in segments {
            let Some(text) = self.active_names.get(&seg) else {
                return Ok(Err(PathMiss::Whole));
            };
            seg_strs.push(text.as_str());
        }
        if seg_strs.is_empty() {
            return Ok(Err(PathMiss::Whole));
        }

        // Handle leading `Self` inside an impl or trait method.
        if seg_strs[0] == "Self"
            && let Some(owner) = self.active_owner
            && let Some(info) = self.items.get(&owner)
            && let Some(container) = info.container
        {
            if let Some(&self_ty) = self.container_self_ty.get(&container)
                && let Ok(PNode::Adt(adt_key, _)) = self.tys.view().node(self_ty)
            {
                return Ok(Ok(PathRes { def: Def::Adt(adt_key), consumed: 1 }));
            }
            return Ok(Ok(PathRes { def: Def::SelfTy, consumed: 1 }));
        }

        let kind = self
            .active_path_kinds
            .get(&path)
            .copied()
            .unwrap_or(PathKind::Plain);

        // Plain path starting with a lexical generic parameter (`T`, `T::Assoc`, `N`) or
        // primitive type (`u32`, `u32::MAX`, `str::len`).
        if kind == PathKind::Plain {
            if let Some(owner) = self.active_owner
                && let Some(params) = self.item_param_names.get(&owner)
                && let Some(&(_, idx, _)) = params.iter().rev().find(|&&(n, _, _)| n == segments[0])
            {
                return Ok(Ok(PathRes { def: Def::TyParam(idx), consumed: 1 }));
            }
            if let Some(prim) = parse_prim(seg_strs[0]) {
                return Ok(Ok(PathRes { def: Def::Prim(prim), consumed: 1 }));
            }
        }
        let ns = match self.active_path_ns.get(&path).copied() {
            Some(PathNs::Type) => Namespace::Types,
            Some(PathNs::Value) | None => Namespace::Values,
        };
        let written = Written { kind, segments: &seg_strs };
        let resolved = match self.names.path(module, ns, written, self.alloc) {
            Ok(r) => r,
            Err(_) => {
                // Retry in the opposite namespace (e.g. `Struct::assoc` in value position).
                let alt_ns = match ns {
                    Namespace::Values => Namespace::Types,
                    Namespace::Types => Namespace::Values,
                    Namespace::Macros => Namespace::Types,
                };
                match self.names.path(module, alt_ns, written, self.alloc) {
                    Ok(r) => r,
                    Err(_) => return Ok(Err(PathMiss::Whole)),
                }
            }
        };

        let tc_key = to_tc_key(resolved.def.key);
        let consumed = u32::try_from(resolved.consumed).unwrap_or(u32::MAX);

        if let Some(&(adt, variant, ctor_kind)) = self.variant_parents.get(&tc_key) {
            return Ok(Ok(PathRes { def: Def::Ctor { adt, variant, kind: ctor_kind }, consumed }));
        }
        if ns == Namespace::Values
            && let Some(&ctor_kind) = self.struct_ctors.get(&tc_key)
        {
            return Ok(Ok(PathRes {
                def: Def::Ctor { adt: tc_key, variant: 0, kind: ctor_kind },
                consumed,
            }));
        }

        let def = match self.items.get(&tc_key).map(|info| info.detail) {
            Some(ItemDetail::Fn { .. }) => Def::Fn(tc_key),
            Some(ItemDetail::Const { .. }) => Def::Const(tc_key),
            Some(ItemDetail::Static { .. }) => {
                let mutbl = if self.statics.get(&tc_key).is_some_and(|s| s.mutable) {
                    Mutbl::Mut
                } else {
                    Mutbl::Not
                };
                Def::Static(tc_key, mutbl)
            }
            Some(ItemDetail::Struct | ItemDetail::Enum | ItemDetail::Union) => Def::Adt(tc_key),
            Some(ItemDetail::Trait) => Def::Trait(tc_key),
            Some(ItemDetail::TypeAlias) => Def::Alias(tc_key),
            _ => match resolved.def.kind {
                DefKind::Enum => Def::Adt(tc_key),
                DefKind::Trait => Def::Trait(tc_key),
                DefKind::Module | DefKind::Macro(_) | DefKind::Other => {
                    return Ok(Err(PathMiss::Whole));
                }
            },
        };
        Ok(Ok(PathRes { def, consumed }))
    }

    fn lang_item(&self, _seal: Seal, item: LangItem) -> Fetch<Option<ItemKey>> {
        Ok(self.lang_item_raw(item))
    }

    fn lang_path(&self, _seal: Seal, item: LangItem) -> Fetch<Option<Def>> {
        let Some(key) = self.lang_item_raw(item) else {
            return Ok(None);
        };
        if let Some(&(adt, variant, kind)) = self.variant_parents.get(&key) {
            return Ok(Some(Def::Ctor { adt, variant, kind }));
        }
        match self.items.get(&key).map(|i| i.detail) {
            Some(ItemDetail::Fn { .. }) => Ok(Some(Def::Fn(key))),
            Some(ItemDetail::Struct | ItemDetail::Enum | ItemDetail::Union) => {
                Ok(Some(Def::Adt(key)))
            }
            Some(ItemDetail::Trait) => Ok(Some(Def::Trait(key))),
            _ => Ok(None),
        }
    }

    fn const_value(&self, _seal: Seal, item: ItemKey) -> Fetch<Option<u64>> {
        if let Some(&val) = self.const_store.scalar_u64.get(&item) {
            return Ok(Some(val));
        }
        if self.items.get(&item).is_some_and(|i| matches!(i.detail, ItemDetail::Const { .. }))
            || self.anon_consts.get(&item).is_some()
        {
            return Err(Missing);
        }
        Ok(None)
    }

    fn opaque_hidden(&self, _seal: Seal, item: ItemKey) -> Fetch<Option<Hidden<'_>>> {
        let Some(&(owner, ty)) = self.opaque_hidden.get(&item) else {
            return Ok(None);
        };
        let Some(entry) = self.checked_bodies.get(&owner) else {
            return Err(Missing);
        };
        Ok(Some(Hidden { ty, types: entry.checked.types.view() }))
    }

    fn closure(&self, _seal: Seal, owner: ItemKey, ordinal: u32) -> Fetch<Option<ClosureFacts<'_>>> {
        let Some(entry) = self.checked_bodies.get(&owner) else {
            return Err(Missing);
        };
        let row = ordinal as usize;
        if row >= entry.checked.closures.len() {
            return Ok(None);
        }
        let kind = entry.checked.closures.column::<1>()[row];
        let sig = entry.checked.closures.column::<2>()[row];
        Ok(Some(ClosureFacts { kind, sig, types: entry.checked.types.view() }))
    }

    fn closure_with_captures(
        &self,
        _seal: Seal,
        owner: ItemKey,
        ordinal: u32,
    ) -> Fetch<Option<(ClosureFacts<'_>, Option<PTy>)>> {
        let Some(entry) = self.checked_bodies.get(&owner) else {
            return Err(Missing);
        };
        let row = ordinal as usize;
        if row >= entry.checked.closures.len() {
            return Ok(None);
        }
        let kind = entry.checked.closures.column::<1>()[row];
        let sig = entry.checked.closures.column::<2>()[row];
        let upvar = entry.checked.closures.column::<3>()[row];
        Ok(Some((
            ClosureFacts { kind, sig, types: entry.checked.types.view() },
            upvar,
        )))
    }

    fn attrs(&self, _seal: Seal, item: ItemKey) -> Fetch<TypeAttrs> {
        Ok(self.item_attrs.get(&item).copied().unwrap_or_default())
    }

    fn trait_def(&self, _seal: Seal, trait_: ItemKey) -> Fetch<Option<TraitDef<'_>>> {
        Ok(self.buckets.trait_def(trait_, self.tys.view()))
    }

    fn assoc_parent(&self, _seal: Seal, item: ItemKey) -> Fetch<Option<AssocParent>> {
        Ok(self.buckets.assoc_parents.get(&item).copied())
    }

    fn assoc_generics(
        &self,
        _seal: Seal,
        trait_: ItemKey,
        name: Name,
    ) -> Fetch<Option<AssocGenerics>> {
        Ok(self.buckets.assoc_generics.get(&(trait_, name)).copied())
    }

    fn type_alias(&self, _seal: Seal, item: ItemKey) -> Fetch<Option<AliasDef<'_>>> {
        let Some(a) = self.type_aliases.get(&item) else {
            return Ok(None);
        };
        Ok(Some(AliasDef {
            generics: a.generics,
            defaults: a.defaults.as_slice(),
            ty: a.ty,
            types: self.tys.view(),
        }))
    }

    fn const_holds(
        &self,
        _seal: Seal,
        cond: ItemKey,
        args: &[PTy],
        types: PTys<'_>,
    ) -> Fetch<ConstHolds> {
        let mut scratch = PortableTys::new_in(self.alloc);
        let mut copied = AVec::with_capacity_in(args.len(), self.alloc);
        for &arg in args {
            let Ok(c) = scratch.copy_from(types, arg, None) else {
                return Ok(ConstHolds::Error);
            };
            copied.push(c);
        }
        let Ok(list) = scratch.intern_list(&copied) else {
            return Ok(ConstHolds::Error);
        };
        let Some(key) = ConstStore::key_of(cond, list, &scratch, self.alloc) else {
            return Ok(ConstHolds::Error);
        };
        match self.const_store.const_bools.get(&key) {
            Some(&true) => Ok(ConstHolds::True),
            Some(&false) => Ok(ConstHolds::False),
            None => Err(Missing),
        }
    }

    fn const_params(&self, _seal: Seal, item: ItemKey) -> Fetch<ConstParams<'_>> {
        let params = self
            .const_params
            .get(&item)
            .map_or(self.empty_const_params.as_slice(), AVec::as_slice);
        Ok(ConstParams { params, types: self.tys.view() })
    }
}

/// Written-type adapter for `blaze_typeck::zir::to_typeck` over `LowerContext` + `ParamScope`.
struct BodyTypesAdapter<'w, 's, 'n> {
    module: ScopeItemKey,
    ctx: &'w BootstrapWorld<'n>,
    scope: &'s mut ParamScope<'n>,
    alloc: Alloc<'n>,
}

impl Types for BodyTypesAdapter<'_, '_, '_> {
    fn ty(&mut self, view: &ZirBodyView<'_>, t: TypeId, tys: &mut PortableTys<'_>) -> Result<PTy, Refused> {
        lower_type_ref(view, t, self.module, self.ctx, self.scope, None, tys, self.alloc)
    }

    fn repeat_len(&mut self, view: &ZirBodyView<'_>, len: ExprId) -> Result<u64, Refused> {
        let range = view.expr_range(len)?;
        let text = view.text_at(range)?.trim();
        if let Some(v) = parse_int_literal(text).and_then(|v| u64::try_from(v).ok()) {
            return Ok(v);
        }
        let written = Written { kind: PathKind::Plain, segments: &[text] };
        if let Ok(resolved) = self.ctx.names.path(self.module, Namespace::Values, written, self.alloc) {
            let key = to_tc_key(resolved.def.key);
            if let Some(v) = self.ctx.eval_const_u64(key) {
                return Ok(v);
            }
        }
        Err(Refused::Form {
            what: "non-literal array repeat length",
            range: view.item_relative(range).unwrap_or_default(),
        })
    }

    fn const_arg(
        &mut self,
        view: &ZirBodyView<'_>,
        c: form::ConstIdx,
        tys: &mut PortableTys<'_>,
    ) -> Result<PTy, Refused> {
        let lowered = lower_const_expr_arg(view, c, self.module, self.ctx, self.scope, tys, self.alloc)?;
        if matches!(tys.view().node(lowered), Ok(PNode::Error)) {
            return Err(no_const_arg(view, c));
        }
        Ok(lowered)
    }
}

/// Shared `LayoutFacts` implementation over `BootstrapWorld` (used by both `ConstWorld` and `Adts`).
struct WorldLayoutFacts<'w, 'n> {
    world: &'w BootstrapWorld<'n>,
    alloc: Alloc<'n>,
}

impl LayoutFacts for WorldLayoutFacts<'_, '_> {
    fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
        self.world.adt_view(key)
    }

    fn repr(&self, key: ItemKey) -> Result<ReprAttrs, LayoutMissing> {
        self.world
            .adts
            .get(&key)
            .map(|a| a.repr)
            .ok_or(LayoutMissing { item: key })
    }

    fn discriminant(&self, key: ItemKey, variant: u32) -> Result<Option<i128>, LayoutMissing> {
        if let Some(&val) = self.world.const_store.discriminants.get(&(key, variant)) {
            return Ok(Some(val));
        }
        if self.world.const_store.explicit_discr_items.get(&(key, variant)).is_some() {
            return Err(LayoutMissing { item: key });
        }
        Ok(None)
    }

    fn valid_range(&self, key: ItemKey) -> Result<ValidRange, LayoutMissing> {
        self.world
            .adts
            .get(&key)
            .map(|a| a.valid_range)
            .ok_or(LayoutMissing { item: key })
    }

    fn normalize(
        &self,
        trait_: ItemKey,
        name: Name,
        args: &[PTy],
        ground: &mut PortableTys<'_>,
    ) -> Result<NormStep, BuildError> {
        match normalize_projection(self.world, trait_, name, args, ground, self.alloc) {
            Ok(Some(ty)) => Ok(NormStep::Reduced(ty)),
            Ok(None) | Err(_) => Err(BuildError::Projection { trait_, name }),
        }
    }

    fn closure(&self, owner: ItemKey, ordinal: u32) -> Option<BuildClosureFacts<'_>> {
        self.world
            .checked_bodies
            .get(&owner)
            .and_then(|entry| entry.build_closure_facts(ordinal))
    }
}

/// Offline `blaze-consteval::ConstWorld` adapter over `BootstrapWorld`.
struct BootstrapConstWorld<'w, 'n> {
    world: &'w BootstrapWorld<'n>,
    alloc: Alloc<'n>,
}

impl LayoutFacts for BootstrapConstWorld<'_, '_> {
    fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
        self.world.adt_view(key)
    }

    fn repr(&self, key: ItemKey) -> Result<ReprAttrs, LayoutMissing> {
        self.world
            .adts
            .get(&key)
            .map(|a| a.repr)
            .ok_or(LayoutMissing { item: key })
    }

    fn discriminant(&self, key: ItemKey, variant: u32) -> Result<Option<i128>, LayoutMissing> {
        if let Some(&val) = self.world.const_store.discriminants.get(&(key, variant)) {
            return Ok(Some(val));
        }
        if self.world.const_store.explicit_discr_items.get(&(key, variant)).is_some() {
            return Err(LayoutMissing { item: key });
        }
        Ok(None)
    }

    fn valid_range(&self, key: ItemKey) -> Result<ValidRange, LayoutMissing> {
        self.world
            .adts
            .get(&key)
            .map(|a| a.valid_range)
            .ok_or(LayoutMissing { item: key })
    }

    fn normalize(
        &self,
        trait_: ItemKey,
        name: Name,
        args: &[PTy],
        ground: &mut PortableTys<'_>,
    ) -> Result<NormStep, BuildError> {
        match normalize_projection(self.world, trait_, name, args, ground, self.alloc) {
            Ok(Some(ty)) => Ok(NormStep::Reduced(ty)),
            Ok(None) | Err(_) => Err(BuildError::Projection { trait_, name }),
        }
    }

    fn closure(&self, owner: ItemKey, ordinal: u32) -> Option<BuildClosureFacts<'_>> {
        self.world
            .checked_bodies
            .get(&owner)
            .and_then(|entry| entry.build_closure_facts(ordinal))
    }
}

impl ConstWorld for BootstrapConstWorld<'_, '_> {
    fn body(&self, item: ItemKey) -> Fetch<Option<Typed<'_>>> {
        let Some(entry) = self.world.checked_bodies.get(&item) else {
            return Err(Missing);
        };
        Ok(Some(Typed::new(
            entry.body_view(),
            &entry.checked,
            entry.text,
            entry.lits.lend(),
            entry.hash,
        )))
    }

    fn fn_kind(&self, item: ItemKey) -> FnKind {
        if let Some(&(adt, variant)) = self.world.ctor_fns.get(&item) {
            return FnKind::Ctor { adt, variant };
        }
        if let Some(sig) = self.world.fn_sigs.get(&item) {
            if sig.is_intrinsic {
                if let Some(name) = self.world.items.get(&item).and_then(|i| i.name) {
                    return match BuiltinIntrinsic::named(name) {
                        Ok(which) => FnKind::Intrinsic(which),
                        Err(_) => FnKind::UnknownIntrinsic,
                    };
                }
                return FnKind::UnknownIntrinsic;
            }
            if let Some(info) = self.world.items.get(&item)
                && matches!(
                    info.name,
                    Some("panic" | "panic_str" | "panic_display" | "panic_fmt")
                )
            {
                return FnKind::Panic;
            }
            if sig.is_const {
                return FnKind::Const;
            }
            return FnKind::NotConst;
        }
        FnKind::NotConst
    }

    fn resolve(
        &self,
        item: ItemKey,
        args: List,
        ground: &mut PortableTys<'_>,
        scratch: Alloc<'_>,
    ) -> Option<(ItemKey, List)> {
        if let Some(parent) = self.world.buckets.assoc_parents.get(&item)
            && self.world.buckets.traits.get(&parent.container).is_some()
        {
            return match resolve_instance(self.world, item, args, ground, scratch) {
                Ok(resolved) => Some((resolved.item, resolved.args)),
                Err(_) => None,
            };
        }
        Some((item, args))
    }

    fn code_id(&self, item: ItemKey) -> blaze_ids::ContentId {
        code_id_of(item)
    }

    fn is_static(&self, item: ItemKey) -> bool {
        self.world.statics.get(&item).is_some()
    }

    fn record(&self, key: RecordKey) -> Fetch<&blaze_consteval::ConstRecord<Alloc<'_>>> {
        self.world.const_store.records.get(&key).ok_or(Missing)
    }

    fn explicit_discriminant(&self, adt: ItemKey, variant: u32) -> Option<ItemKey> {
        self.world.const_store.explicit_discr_items.get(&(adt, variant)).copied()
    }

    fn drop_impl(
        &self,
        ty: PTy,
        ground: &mut PortableTys<'_>,
    ) -> Option<Result<Option<ItemKey>, BuildError>> {
        Some(resolve_drop_impl(self.world, ty, ground, self.alloc))
    }

    fn implements_trait(
        &self,
        concrete: PTy,
        trait_: ItemKey,
        args: List,
        ground: &mut PortableTys<'_>,
    ) -> Option<Result<bool, BuildError>> {
        let mut all = AVec::new_in(self.alloc);
        all.push(concrete);
        if let Ok(rest) = ground.view().list(args) {
            all.extend_from_slice(rest);
        }
        match holds(self.world, trait_, &all, ground, self.alloc) {
            Ok(b) => Some(Ok(b)),
            Err(_) => Some(Ok(false)),
        }
    }

    fn manually_drop(&self) -> Option<Option<ItemKey>> {
        Some(self.world.lang_item_raw(LangItem::ManuallyDrop))
    }

    fn fn_trait_method(&self, which: FnTrait) -> blaze_consteval::FnTraitMethod {
        match self.world.fn_trait_method_raw(which) {
            Some(k) => blaze_consteval::FnTraitMethod::Found(k),
            None => blaze_consteval::FnTraitMethod::Absent,
        }
    }

    fn deref_method(&self, mutbl: Mutbl) -> blaze_consteval::FnTraitMethod {
        match self.world.deref_fn_raw(mutbl) {
            Some(k) => blaze_consteval::FnTraitMethod::Found(k),
            None => blaze_consteval::FnTraitMethod::Absent,
        }
    }
}

fn resolve_drop_impl(
    world: &BootstrapWorld<'_>,
    ty: PTy,
    ground: &PortableTys<'_>,
    alloc: Alloc<'_>,
) -> Result<Option<ItemKey>, BuildError> {
    let Ok(PNode::Adt(adt_key, _)) = ground.view().node(ty) else {
        return Ok(None);
    };
    let Some(drop_trait) = world.lang_item_raw(LangItem::Drop) else {
        return Ok(None);
    };
    match adt_drop_impl(world, drop_trait, adt_key, alloc) {
        Ok(Some(_impl_key)) => Ok(world
            .buckets
            .assoc_items
            .get(&(drop_trait, Name::of("drop")))
            .map(|a| a.item)),
        Ok(None) => Ok(None),
        Err(ResolveError::Overlap { .. }) => Err(BuildError::Malformed {
            what: "overlapping Drop impls for ADT",
        }),
        Err(_) => Ok(None),
    }
}

/// `LayoutFacts` + `Adts` adapter for `blaze_build::build` / `build_closure` / shims.
struct BodyBuildAdts<'w, 'n, 'b, 'z> {
    world: &'w BootstrapWorld<'n>,
    facts: WorldLayoutFacts<'w, 'n>,
    owner: ItemKey,
    zir: Option<&'b ZirBodyView<'z>>,
    /// Pre-evaluated generic const records keyed by `(const_item, ground_args_slice)`.
    pre_eval_consts: &'w Map<(ItemKey, AVec<'n, PTy>), RecordKey, FixedState, Alloc<'n>>,
    alloc: Alloc<'n>,
}

impl Adts for BodyBuildAdts<'_, '_, '_, '_> {
    fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
        self.world.adt_view(key)
    }

    fn int_lit(&self, owner: ItemKey, expr: ExprId) -> Option<u128> {
        let zir = self.zir.filter(|_| owner == self.owner)?;
        let range = zir.expr_range(expr).ok()?;
        let text = zir.text_at(range).ok()?;
        parse_int_literal(text)
    }

    fn int_pat(&self, owner: ItemKey, pat: PatId) -> Option<u128> {
        let zir = self.zir.filter(|_| owner == self.owner)?;
        let range = zir.pat_range(pat).ok()?;
        let text = zir.text_at(range).ok()?;
        parse_int_literal(text.trim_start_matches('-'))
    }

    fn float_lit(&self, owner: ItemKey, expr: ExprId) -> Option<u128> {
        let zir = self.zir.filter(|_| owner == self.owner)?;
        let range = zir.expr_range(expr).ok()?;
        let text = zir.text_at(range).ok()?;
        parse_float_bits(text)
    }

    fn str_lit(&self, owner: ItemKey, expr: ExprId) -> Option<&str> {
        let zir = self.zir.filter(|_| owner == self.owner)?;
        let range = zir.expr_range(expr).ok()?;
        let raw = zir.text_at(range).ok()?;
        strip_plain_string_quotes(raw)
    }

    fn byte_str(&self, owner: ItemKey, expr: ExprId) -> Option<&[u8]> {
        let zir = self.zir.filter(|_| owner == self.owner)?;
        let range = zir.expr_range(expr).ok()?;
        let raw = zir.text_at(range).ok()?;
        let stripped = raw.strip_prefix('b').or_else(|| raw.strip_prefix('c')).unwrap_or(raw);
        strip_plain_string_quotes(stripped).map(str::as_bytes)
    }

    fn lang_fn(&self, name: &str) -> Option<ItemKey> {
        self.world.langs_by_name.get(&Name::of(name)).copied()
    }

    fn lang_adt(&self, item: LangItem) -> Option<ItemKey> {
        self.world.lang_item_raw(item)
    }

    fn fn_trait_method(&self, which: FnTrait) -> Option<ItemKey> {
        self.world.fn_trait_method_raw(which)
    }

    fn deref_fn(&self, mutbl: Mutbl) -> Option<ItemKey> {
        self.world.deref_fn_raw(mutbl)
    }

    fn index_fn(&self, mutbl: Mutbl) -> Option<ItemKey> {
        self.world.index_fn_raw(mutbl)
    }

    fn panic(&self) -> BuildPanic {
        BuildPanic::Abort
    }

    fn overflow_checks(&self) -> OverflowChecks {
        OverflowChecks::On
    }

    fn ub_checks(&self) -> UbChecks {
        UbChecks::Off
    }

    fn fn_attrs(&self, owner: ItemKey) -> FnAttrs {
        self.world
            .fn_sigs
            .get(&owner)
            .map_or_else(FnAttrs::default, |s| s.fn_attrs)
    }

    fn abi(&self, item: ItemKey) -> Option<BuildAbi> {
        self.world
            .fn_sigs
            .get(&item)
            .and_then(|s| BuildAbi::from_typeck(s.header.abi))
            .map(|(abi, _)| abi)
    }

    fn fn_sig_meta(&self, item: ItemKey) -> FnSigMeta<'_> {
        let Some(sig) = self.world.fn_sigs.get(&item) else {
            return FnSigMeta::default();
        };
        FnSigMeta {
            c_variadic: sig
                .header
                .c_variadic
                .then_some(u32::try_from(sig.inputs.len()).unwrap_or(u32::MAX)),
            legacy_const_generics: &[],
        }
    }

    fn nounwind(&self, item: ItemKey) -> Option<bool> {
        let sig = self.world.fn_sigs.get(&item)?;
        if sig.is_nounwind {
            return Some(true);
        }
        BuildAbi::from_typeck(sig.header.abi).map(|(_, nounwind)| nounwind)
    }

    fn intrinsic(&self, item: ItemKey) -> Option<BuildIntrinsic> {
        let sig = self.world.fn_sigs.get(&item)?;
        if !sig.is_intrinsic {
            return None;
        }
        let name = self.world.items.get(&item)?.name?;
        BuiltinIntrinsic::named(name).ok().map(BuildIntrinsic::Table)
    }

    fn static_item(&self, item: ItemKey) -> Option<StaticItem> {
        self.world.statics.get(&item).copied()
    }

    fn const_record(&self, item: ItemKey, args: &[PTy]) -> Option<&dyn DataRead> {
        if args.is_empty() {
            let ikey = instance_key(code_id_of(item), List::EMPTY, PTys::EMPTY, self.alloc).ok()?;
            let rkey = RecordKey::of(ikey);
            return self
                .world
                .const_store
                .records
                .get(&rkey)
                .map(|r| &r.data as &dyn DataRead);
        }
        let mut key_vec = AVec::with_capacity_in(args.len(), self.alloc);
        key_vec.extend_from_slice(args);
        let rkey = self.pre_eval_consts.get(&(item, key_vec))?;
        self.world
            .const_store
            .records
            .get(rkey)
            .map(|r| &r.data as &dyn DataRead)
    }

    fn const_fn_instance(
        &self,
        key: InstanceKey,
        ground: &mut PortableTys<'_>,
    ) -> Option<Instance> {
        let inst = self.world.const_store.fn_instances.get(&key).copied()?;
        ground.view().list(inst.args).ok()?;
        Some(inst)
    }

    fn const_vtable_ref(
        &self,
        key: VtableKey,
        _ground: &mut PortableTys<'_>,
    ) -> Option<VtableRef> {
        self.world.const_store.vtable_refs.get(&key).copied()
    }

    fn drop_impl(
        &self,
        ty: PTy,
        ground: &mut PortableTys<'_>,
    ) -> Result<Option<ItemKey>, BuildError> {
        resolve_drop_impl(self.world, ty, ground, self.alloc)
    }

    fn track_caller(
        &self,
        instance: Instance,
        _ground: &mut PortableTys<'_>,
    ) -> Result<Option<bool>, BuildError> {
        Ok(self.world.fn_sigs.get(&instance.item).map(|s| s.is_track_caller))
    }

    fn facts(&self) -> &dyn LayoutFacts {
        &self.facts
    }
}

/// Pre-evaluates all constants referenced by `owner`'s checked body at ground `inst_args` so
/// `Adts::const_record` can answer without borrowing `ground_tys` during `blaze_build::build`.
fn pre_evaluate_body_consts<'n>(
    world: &mut BootstrapWorld<'n>,
    owner: ItemKey,
    inst_args: &[PTy],
    ground: &mut PortableTys<'n>,
    layouts: &mut Layouts<Alloc<'n>>,
    codes: &mut Codes<Alloc<'n>>,
    pre_eval: &mut Map<(ItemKey, AVec<'n, PTy>), RecordKey, FixedState, Alloc<'n>>,
    alloc: Alloc<'n>,
) -> Result<(), BootstrapError<'n>> {
    // Collect `(const_item, raw_const_args_list)` from `checked.expr_defs` + `checked.const_args`.
    let mut todo: AVec<'n, (ItemKey, AVec<'n, PTy>)> = AVec::new_in(alloc);
    if let Some(entry) = world.checked_bodies.get(&owner) {
        let expr_ids = entry.checked.expr_defs.column::<0>();
        let defs = entry.checked.expr_defs.column::<1>();
        let checked_tys = entry.checked.types.view();
        for (i, &def) in defs.iter().enumerate() {
            let Def::Const(c_item) = def else {
                continue;
            };
            let eid = expr_ids[i];
            let mut grounded_args = AVec::new_in(alloc);
            if let Some(raw_list) = entry.checked.const_args_of(eid)
                && let Ok(raw_slice) = checked_tys.list(raw_list)
            {
                for &p in raw_slice {
                    if let Ok(g) = ground.copy_from(checked_tys, p, Some(inst_args)) {
                        grounded_args.push(g);
                    }
                }
            }
            todo.push((c_item, grounded_args));
        }
    }

    for (c_item, g_args) in todo {
        let args_list = ground.intern_list(&g_args).unwrap_or(List::EMPTY);
        // Resolve trait associated consts to their concrete impl const before evaluating.
        let (target_item, target_args) =
            if let Some(parent) = world.buckets.assoc_parents.get(&c_item)
                && world.buckets.traits.get(&parent.container).is_some()
            {
                match resolve_instance(world, c_item, args_list, ground, alloc) {
                    Ok(r) => (r.item, r.args),
                    Err(_) => (c_item, args_list),
                }
            } else {
                (c_item, args_list)
            };
        if let Ok(rkey) = world.eval_const_settled(target_item, target_args, ground, layouts, codes) {
            if !g_args.is_empty() {
                pre_eval.insert((c_item, g_args), rkey);
            }
        }
    }
    Ok(())
}

/// Checks if `item` is one of `Fn::call`, `FnMut::call_mut`, or `FnOnce::call_once`.
fn fn_trait_of_item(world: &BootstrapWorld<'_>, item: ItemKey) -> Option<FnTrait> {
    if world.fn_trait_method_raw(FnTrait::Fn) == Some(item) {
        Some(FnTrait::Fn)
    } else if world.fn_trait_method_raw(FnTrait::FnMut) == Some(item) {
        Some(FnTrait::FnMut)
    } else if world.fn_trait_method_raw(FnTrait::FnOnce) == Some(item) {
        Some(FnTrait::FnOnce)
    } else {
        None
    }
}

/// Compiles every function instance and static reachable from `bin_krate`'s `main` through
/// ZIR -> typeck (`blaze-solve`) -> consteval (`blaze-consteval`) -> AIR -> verified LIR
/// (`blaze-build`).
pub fn compile_reachable<'a>(
    names: &'a Names<'a>,
    crates: &'a UnitCrates<'a>,
    bin_krate: usize,
    alloc: Alloc<'a>,
) -> Result<CompiledProgram<'a>, BootstrapError<'a>> {
    let mut world = BootstrapWorld::build(names, crates, alloc)?;
    let (main_item, entry_kind) = world.find_main(bin_krate)?;

    let mut ground_tys = PortableTys::new_in(alloc);
    let mut layouts = Layouts::new_in(alloc);
    let mut codes = Codes::new_in(alloc);

    // Pre-evaluate any explicit enum discriminants that were not simple integer literals.
    let mut pending_discrs = AVec::new_in(alloc);
    for &(adt, vi) in world.const_store.explicit_discr_items.keys() {
        if world.const_store.discriminants.get(&(adt, vi)).is_none() {
            pending_discrs.push((adt, vi));
        }
    }
    for (adt, vi) in pending_discrs {
        world
            .eval_enum_discriminant(adt, vi, &mut ground_tys, &mut layouts, &mut codes)
            .ok();
    }

    let empty_args = ground_tys.intern_list(&[]).map_err(|e| {
        BootstrapError::Build(fmt_msg(format_args!("intern empty args: {e:?}"), alloc))
    })?;
    let entry_instance = Instance { item: main_item, args: empty_args };
    let entry_key = instance_key(code_id_of(main_item), empty_args, ground_tys.view(), alloc)
        .map_err(|e| BootstrapError::Build(fmt_msg(format_args!("entry key: {e:?}"), alloc)))?;
    let entry_symbol = Symbol(entry_key.0.0);

    let mut queue = AVec::new_in(alloc);
    let mut seen = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(512) });
    let mut functions = AVec::new_in(alloc);
    let mut extern_c_fns = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(64) });
    let mut instance_symbols = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(512) });
    let mut static_symbols = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(128) });
    let mut referenced_statics = AVec::new_in(alloc);
    let mut seen_statics = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(128) });

    let drop_in_place_fn = world.langs_by_name.get(&Name::of("drop_in_place")).copied();
    let clone_fn = world
        .lang_item_raw(LangItem::Clone)
        .and_then(|tr| world.buckets.assoc_items.get(&(tr, Name::of("clone"))).map(|a| a.item));

    seen.insert(entry_key, ());
    instance_symbols.insert(entry_key, entry_symbol);
    queue.push((entry_key, entry_instance));

    let mut cursor = 0usize;
    while cursor < queue.len() {
        if cursor >= MAX_REACHABLE_INSTANCES {
            return Err(BootstrapError::Build(fmt_msg(
                format_args!("reachable instance count exceeded bound {MAX_REACHABLE_INSTANCES}"),
                alloc,
            )));
        }
        let (inst_key, instance) = queue[cursor];
        cursor += 1;

        let mut args_buf = AVec::new_in(alloc);
        if let Ok(slice) = ground_tys.view().list(instance.args) {
            args_buf.extend_from_slice(slice);
        }

        // 1. Special case: `core::ptr::drop_in_place::<T>` -> synthetic drop glue.
        if drop_in_place_fn == Some(instance.item) {
            world.ensure_body_checked(instance.item, &mut ground_tys, &mut layouts, &mut codes)?;
            let pre_eval = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(4) });
            let built = {
                let entry = &world.checked_bodies[&instance.item];
                let bv = entry.body_view();
                let sig_view = world.fn_sig_view(instance.item).ok_or_else(|| {
                    BootstrapError::Front(fmt_msg(
                        format_args!("missing fn signature for drop_in_place"),
                        alloc,
                    ))
                })?;
                let mut subst = Subst { args: &args_buf, ground: &mut ground_tys, scratch: alloc };
                let adts = BodyBuildAdts {
                    world: &world,
                    facts: WorldLayoutFacts { world: &world, alloc },
                    owner: instance.item,
                    zir: None,
                    pre_eval_consts: &pre_eval,
                    alloc,
                };
                build_drop_glue(&bv, &entry.checked, &sig_view, &mut subst, &adts, alloc).map_err(
                    |err| {
                        BootstrapError::Build(fmt_msg(
                            format_args!("drop_in_place build failed: {err:?}"),
                            alloc,
                        ))
                    },
                )?
            };
            enqueue_refs(
                &world,
                &built,
                &mut ground_tys,
                &mut seen,
                &mut instance_symbols,
                &mut queue,
                &mut seen_statics,
                &mut static_symbols,
                &mut referenced_statics,
                alloc,
            )?;
            let sym = *instance_symbols.get(&inst_key).unwrap_or(&Symbol(inst_key.0.0));
            functions.push(CompiledFn {
                symbol: sym,
                key: inst_key,
                item: instance.item,
                display_name: AString::from_str_in("core::ptr::drop_in_place", alloc),
                export_c_name: None,
                built,
            });
            continue;
        }

        // 2. Special case: `Fn::call` / `FnMut::call_mut` / `FnOnce::call_once` on closures,
        //    fn items, or fn pointers.
        if let Some(which) = fn_trait_of_item(&world, instance.item)
            && args_buf.len() >= 2
        {
            let callee_ty = args_buf[0];
            let tuple_ty = args_buf[1];
            let pre_eval = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(4) });
            if let Some(cl) = closure_of(ground_tys.view(), callee_ty) {
                world.ensure_body_checked(cl.owner, &mut ground_tys, &mut layouts, &mut codes)?;
                let mut owner_args = AVec::new_in(alloc);
                if let Ok(slice) = ground_tys.view().list(cl.owner_args) {
                    owner_args.extend_from_slice(slice);
                }
                let built = {
                    let entry = &world.checked_bodies[&cl.owner];
                    let bv = entry.body_view();
                    let zir_view = entry.zir.view();
                    let sig_view = world.fn_sig_view(cl.owner).ok_or_else(|| {
                        BootstrapError::Front(fmt_msg(
                            format_args!("missing closure owner signature {:032x}", cl.owner.0),
                            alloc,
                        ))
                    })?;
                    let mut subst =
                        Subst { args: &owner_args, ground: &mut ground_tys, scratch: alloc };
                    let adts = BodyBuildAdts {
                        world: &world,
                        facts: WorldLayoutFacts { world: &world, alloc },
                        owner: cl.owner,
                        zir: Some(&zir_view),
                        pre_eval_consts: &pre_eval,
                        alloc,
                    };
                    build_closure(
                        &bv,
                        &entry.checked,
                        cl.ordinal,
                        which,
                        &sig_view,
                        &mut subst,
                        &adts,
                        alloc,
                    )
                    .map_err(|err| {
                        BootstrapError::Build(fmt_msg(
                            format_args!("closure build failed: {err:?}"),
                            alloc,
                        ))
                    })?
                };
                enqueue_refs(
                    &world,
                    &built,
                    &mut ground_tys,
                    &mut seen,
                    &mut instance_symbols,
                    &mut queue,
                    &mut seen_statics,
                    &mut static_symbols,
                    &mut referenced_statics,
                    alloc,
                )?;
                let sym = *instance_symbols.get(&inst_key).unwrap_or(&Symbol(inst_key.0.0));
                functions.push(CompiledFn {
                    symbol: sym,
                    key: inst_key,
                    item: instance.item,
                    display_name: fmt_msg(format_args!("closure#{}", cl.ordinal), alloc),
                    export_c_name: None,
                    built,
                });
                continue;
            }
            if matches!(
                ground_tys.view().node(callee_ty),
                Ok(PNode::FnDef(_, _) | PNode::FnPtr(_, _))
            ) {
                let (fn_sig_opt, fn_args) = match ground_tys.view().node(callee_ty) {
                    Ok(PNode::FnDef(fn_item, fn_arg_list)) => {
                        let mut fa = AVec::new_in(alloc);
                        if let Ok(s) = ground_tys.view().list(fn_arg_list) {
                            fa.extend_from_slice(s);
                        }
                        (Some(fn_item), fa)
                    }
                    _ => (None, AVec::new_in(alloc)),
                };
                let built = {
                    let sig_view = fn_sig_opt.and_then(|k| world.fn_sig_view(k));
                    let mut subst =
                        Subst { args: &fn_args, ground: &mut ground_tys, scratch: alloc };
                    let adts = BodyBuildAdts {
                        world: &world,
                        facts: WorldLayoutFacts { world: &world, alloc },
                        owner: instance.item,
                        zir: None,
                        pre_eval_consts: &pre_eval,
                        alloc,
                    };
                    build_fn_shim(
                        callee_ty,
                        tuple_ty,
                        which,
                        sig_view.as_ref(),
                        &mut subst,
                        &adts,
                        alloc,
                    )
                    .map_err(|err| {
                        BootstrapError::Build(fmt_msg(
                            format_args!("fn shim build failed: {err:?}"),
                            alloc,
                        ))
                    })?
                };
                enqueue_refs(
                    &world,
                    &built,
                    &mut ground_tys,
                    &mut seen,
                    &mut instance_symbols,
                    &mut queue,
                    &mut seen_statics,
                    &mut static_symbols,
                    &mut referenced_statics,
                    alloc,
                )?;
                let sym = *instance_symbols.get(&inst_key).unwrap_or(&Symbol(inst_key.0.0));
                functions.push(CompiledFn {
                    symbol: sym,
                    key: inst_key,
                    item: instance.item,
                    display_name: AString::from_str_in("fn_shim", alloc),
                    export_c_name: None,
                    built,
                });
                continue;
            }
        }

        // 3. Special case: tuple struct or tuple enum variant constructor function.
        if let Some(&(_adt_key, variant_idx)) = world.ctor_fns.get(&instance.item) {
            let pre_eval = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(4) });
            let built = {
                let sig_view = world.fn_sig_view(instance.item).ok_or_else(|| {
                    BootstrapError::Front(fmt_msg(
                        format_args!("missing ctor fn signature {:032x}", instance.item.0),
                        alloc,
                    ))
                })?;
                let mut subst = Subst { args: &args_buf, ground: &mut ground_tys, scratch: alloc };
                let adts = BodyBuildAdts {
                    world: &world,
                    facts: WorldLayoutFacts { world: &world, alloc },
                    owner: instance.item,
                    zir: None,
                    pre_eval_consts: &pre_eval,
                    alloc,
                };
                build_ctor_fn(instance.item, variant_idx, &sig_view, &mut subst, &adts, alloc)
                    .map_err(|err| {
                        BootstrapError::Build(fmt_msg(
                            format_args!("ctor fn build failed: {err:?}"),
                            alloc,
                        ))
                    })?
            };
            let sym = *instance_symbols.get(&inst_key).unwrap_or(&Symbol(inst_key.0.0));
            functions.push(CompiledFn {
                symbol: sym,
                key: inst_key,
                item: instance.item,
                display_name: fmt_msg(format_args!("ctor#{variant_idx}"), alloc),
                export_c_name: None,
                built,
            });
            continue;
        }

        // 4. Special case: builtin `Clone::clone` for tuples / closures / fn items / fn pointers.
        if clone_fn == Some(instance.item)
            && args_buf.len() == 1
            && matches!(
                ground_tys.view().node(args_buf[0]),
                Ok(PNode::Tuple(_) | PNode::Closure { .. } | PNode::FnDef(_, _) | PNode::FnPtr(_, _))
            )
        {
            let is_copy = world
                .lang_item_raw(LangItem::Copy)
                .and_then(|copy_tr| holds(&world, copy_tr, &args_buf, &mut ground_tys, alloc).ok())
                .unwrap_or(false);
            let pre_eval = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(4) });
            let built = {
                let mut subst = Subst { args: &args_buf, ground: &mut ground_tys, scratch: alloc };
                let adts = BodyBuildAdts {
                    world: &world,
                    facts: WorldLayoutFacts { world: &world, alloc },
                    owner: instance.item,
                    zir: None,
                    pre_eval_consts: &pre_eval,
                    alloc,
                };
                build_builtin_clone(instance.item, is_copy, &mut subst, &adts, alloc).map_err(
                    |err| {
                        BootstrapError::Build(fmt_msg(
                            format_args!("builtin Clone::clone build failed: {err:?}"),
                            alloc,
                        ))
                    },
                )?
            };
            enqueue_refs(
                &world,
                &built,
                &mut ground_tys,
                &mut seen,
                &mut instance_symbols,
                &mut queue,
                &mut seen_statics,
                &mut static_symbols,
                &mut referenced_statics,
                alloc,
            )?;
            let sym = *instance_symbols.get(&inst_key).unwrap_or(&Symbol(inst_key.0.0));
            functions.push(CompiledFn {
                symbol: sym,
                key: inst_key,
                item: instance.item,
                display_name: AString::from_str_in("core::clone::Clone::clone", alloc),
                export_c_name: None,
                built,
            });
            continue;
        }

        // 5. Ordinary / inherent / trait-impl / default-trait function instance.
        let Some(&info) = world.items.get(&instance.item) else {
            return Err(BootstrapError::Front(fmt_msg(
                format_args!(
                    "reachable callee item {:032x} not found in indexed items",
                    instance.item.0
                ),
                alloc,
            )));
        };
        let Some(fn_sig_owned) = world.fn_sigs.get(&instance.item) else {
            return Err(BootstrapError::Front(fmt_msg(
                format_args!(
                    "reachable callee `{}` has no lowered function signature",
                    info.name.unwrap_or("<anon>")
                ),
                alloc,
            )));
        };

        let fn_name = info.name.unwrap_or("<anon>");
        // Foreign `extern "C"` declaration with no Rust body: bind as an external C symbol.
        if !fn_sig_owned.has_body {
            let c_name = match &fn_sig_owned.export_name {
                Some(explicit) => AString::from_str_in(explicit.as_str(), alloc),
                None => AString::from_str_in(info.name.unwrap_or(""), alloc),
            };
            extern_c_fns.insert(instance.item, c_name);
            continue;
        }
        let export_c_name = match &fn_sig_owned.export_name {
            Some(explicit) => Some(AString::from_str_in(explicit.as_str(), alloc)),
            None if fn_sig_owned.no_mangle => Some(AString::from_str_in(fn_name, alloc)),
            None => None,
        };

        // Check body once (cached across all monomorphizations of this generic function).
        world.ensure_body_checked(instance.item, &mut ground_tys, &mut layouts, &mut codes)?;

        // Pre-evaluate every constant referenced by this body at `args_buf`.
        let mut pre_eval = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(16) });
        pre_evaluate_body_consts(
            &mut world,
            instance.item,
            &args_buf,
            &mut ground_tys,
            &mut layouts,
            &mut codes,
            &mut pre_eval,
            alloc,
        )?;

        let built = {
            let entry = &world.checked_bodies[&instance.item];
            let bv = entry.body_view();
            let zir_view = entry.zir.view();
            let sig_view = world.fn_sig_view(instance.item).ok_or_else(|| {
                BootstrapError::Front(fmt_msg(
                    format_args!("missing fn signature for `{fn_name}`"),
                    alloc,
                ))
            })?;
            let mut subst = Subst { args: &args_buf, ground: &mut ground_tys, scratch: alloc };
            let adts = BodyBuildAdts {
                world: &world,
                facts: WorldLayoutFacts { world: &world, alloc },
                owner: instance.item,
                zir: Some(&zir_view),
                pre_eval_consts: &pre_eval,
                alloc,
            };
            build(&bv, &entry.checked, &sig_view, &mut subst, &adts, alloc).map_err(|err| {
                BootstrapError::Build(fmt_msg(
                    format_args!("AIR/LIR build failed for `{fn_name}`: {err:?}"),
                    alloc,
                ))
            })?
        };

        enqueue_refs(
            &world,
            &built,
            &mut ground_tys,
            &mut seen,
            &mut instance_symbols,
            &mut queue,
            &mut seen_statics,
            &mut static_symbols,
            &mut referenced_statics,
            alloc,
        )?;

        let krate_name = names.krate(info.krate).name;
        let display_name = fmt_msg(format_args!("{krate_name}::{fn_name}"), alloc);
        let symbol = *instance_symbols.get(&inst_key).unwrap_or(&Symbol(inst_key.0.0));

        functions.push(CompiledFn {
            symbol,
            key: inst_key,
            item: instance.item,
            display_name,
            export_c_name,
            built,
        });
    }

    // Evaluate all referenced `static` items via `blaze-consteval` for data-section emission,
    // emitting every sub-allocation (`Local(n > 0)`) as its own `Space::Static` datum so pointers
    // inside `&str` / `&[T]` statics resolve to their real backing bytes.
    let mut statics = AVec::with_capacity_in(referenced_statics.len(), alloc);
    for &st_item in referenced_statics.iter() {
        let rkey = world.eval_const_settled(
            st_item,
            List::EMPTY,
            &mut ground_tys,
            &mut layouts,
            &mut codes,
        )?;
        let Some(rec) = world.const_store.records.get(&rkey) else {
            return Err(BootstrapError::Front(fmt_msg(
                format_args!("missing evaluated record for static {:032x}", st_item.0),
                alloc,
            )));
        };
        let root_symbol = *static_symbols
            .get(&st_item)
            .unwrap_or(&Symbol(code_id_of(st_item).0));
        let mut sub_symbols = AVec::with_capacity_in(rec.data.allocs.len(), alloc);
        for alloc_idx in 0..rec.data.allocs.len() {
            if alloc_idx == 0 {
                sub_symbols.push(root_symbol);
            } else {
                let sub_key = anon_const_key(
                    st_item,
                    4,
                    u32::try_from(alloc_idx).unwrap_or(u32::MAX),
                );
                sub_symbols.push(Symbol(code_id_of(sub_key).0));
            }
        }
        for (alloc_idx, data_alloc) in rec.data.allocs.iter().enumerate() {
            let mut bytes = AVec::with_capacity_in(data_alloc.bytes.len(), alloc);
            bytes.extend_from_slice(data_alloc.bytes.as_slice());
            let align = 1u32.checked_shl(u32::from(data_alloc.align)).unwrap_or(8);
            let mutable = (alloc_idx == 0
                && world.statics.get(&st_item).is_some_and(|s| s.mutable))
                || data_alloc.mutable;
            let mut words = AVec::with_capacity_in(data_alloc.relocs.len(), alloc);
            for reloc in data_alloc.relocs.iter() {
                let addend = bytes
                    .get(reloc.offset as usize..reloc.offset as usize + 8)
                    .and_then(|s| <[u8; 8]>::try_from(s).ok())
                    .map_or(0i64, i64::from_le_bytes);
                let target = match reloc.target {
                    DataTarget::Local(idx) if idx as usize == alloc_idx => None,
                    DataTarget::Local(idx) => sub_symbols
                        .get(idx as usize)
                        .copied()
                        .map(|symbol| Target { space: Space::Static, symbol }),
                    DataTarget::Static(skey) => {
                        let sym = static_symbols
                            .get(&skey)
                            .copied()
                            .unwrap_or_else(|| Symbol(code_id_of(skey).0));
                        Some(Target { space: Space::Static, symbol: sym })
                    }
                    DataTarget::Fn(fkey) => {
                        let sym = instance_symbols
                            .get(&fkey)
                            .copied()
                            .unwrap_or(Symbol(fkey.0.0));
                        Some(Target { space: Space::Func, symbol: sym })
                    }
                    DataTarget::Vtable(_) => None,
                };
                words.push(DataWord { at: reloc.offset, target, addend });
            }
            statics.push(CompiledStatic {
                item: st_item,
                symbol: sub_symbols[alloc_idx],
                bytes,
                align,
                mutable,
                words,
            });
        }
    }

    Ok(CompiledProgram {
        entry_symbol,
        entry_kind,
        functions,
        statics,
        extern_c_fns,
        instance_symbols,
        static_symbols,
        ground_tys,
    })
}

/// Resolves trait method calls through `blaze_typeck::resolve_instance`, records canonical
/// symbol mappings for both raw and resolved keys, and enqueues newly discovered callee instances
/// and static items.
fn enqueue_refs<'a>(
    world: &BootstrapWorld<'a>,
    built: &Built<Alloc<'a>>,
    ground_tys: &mut PortableTys<'a>,
    seen: &mut Map<InstanceKey, (), FixedState, Alloc<'a>>,
    instance_symbols: &mut Map<InstanceKey, Symbol, FixedState, Alloc<'a>>,
    queue: &mut AVec<'a, (InstanceKey, Instance)>,
    seen_statics: &mut Map<ItemKey, (), FixedState, Alloc<'a>>,
    static_symbols: &mut Map<ItemKey, Symbol, FixedState, Alloc<'a>>,
    referenced_statics: &mut AVec<'a, ItemKey>,
    alloc: Alloc<'a>,
) -> Result<(), BootstrapError<'a>> {
    for &callee in built.refs.iter() {
        let raw_key = instance_key(code_id_of(callee.item), callee.args, ground_tys.view(), alloc)
            .map_err(|err| {
                BootstrapError::Build(fmt_msg(
                    format_args!("callee instance key failed: {err:?}"),
                    alloc,
                ))
            })?;

        // Resolve trait methods to their concrete impl method (or default trait method).
        // Only bypass trait selection for `Fn*` calls whose `Self` is a compiler-builtin
        // closure, fn item, or fn pointer (manual `impl FnOnce for T` resolves normally).
        let is_trait_method = world
            .buckets
            .assoc_parents
            .get(&callee.item)
            .is_some_and(|p| world.buckets.traits.get(&p.container).is_some());
        let is_builtin_fn_trait_call = fn_trait_of_item(world, callee.item).is_some()
            && ground_tys
                .view()
                .list(callee.args)
                .ok()
                .and_then(|s| s.first().copied())
                .is_some_and(|self_ty| {
                    closure_of(ground_tys.view(), self_ty).is_some()
                        || matches!(
                            ground_tys.view().node(self_ty),
                            Ok(PNode::FnDef(_, _) | PNode::FnPtr(_, _))
                        )
                });

        let resolved_inst = if is_trait_method && !is_builtin_fn_trait_call {
            match resolve_instance(world, callee.item, callee.args, ground_tys, alloc) {
                Ok(r) => Instance { item: r.item, args: r.args },
                Err(ResolveError::NoImpl { .. }) => callee,
                Err(err) => {
                    return Err(BootstrapError::Build(fmt_msg(
                        format_args!("trait method monomorphization failed: {err}"),
                        alloc,
                    )));
                }
            }
        } else {
            callee
        };

        let resolved_key = instance_key(
            code_id_of(resolved_inst.item),
            resolved_inst.args,
            ground_tys.view(),
            alloc,
        )
        .map_err(|err| {
            BootstrapError::Build(fmt_msg(
                format_args!("resolved callee instance key failed: {err:?}"),
                alloc,
            ))
        })?;
        let sym = *instance_symbols
            .get(&resolved_key)
            .unwrap_or(&Symbol(resolved_key.0.0));
        instance_symbols.insert(raw_key, sym);
        instance_symbols.insert(resolved_key, sym);

        if seen.get(&resolved_key).is_none() {
            seen.insert(resolved_key, ());
            queue.push((resolved_key, resolved_inst));
        }
    }

    for &st_item in built.statics.iter() {
        if seen_statics.get(&st_item).is_none() {
            seen_statics.insert(st_item, ());
            let sym = Symbol(code_id_of(st_item).0);
            static_symbols.insert(st_item, sym);
            referenced_statics.push(st_item);
        }
    }

    Ok(())
}
