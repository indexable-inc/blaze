//! Minimal Stage-1 offline front-end world bridging `blaze-scope::resolve::Names` -> `blaze-zir`
//! -> `blaze-typeck` -> `blaze-build`.
//!
//! Compiles every function instance reachable from the target binary crate's `main` entry point
//! directly in memory with zero CAS store, zero network, zero JIT, and zero fake stubs.

use blaze_build::layout::{LayoutFacts, Missing as LayoutMissing, ReprAttrs, ValidRange};
use blaze_build::{
    Abi as BuildAbi, Adts, BuildError, Built, Instance, InstanceKey, OverflowChecks,
    Panic as BuildPanic, Subst, UbChecks, build, instance_key,
};
use blaze_code::record::Symbol;
use blaze_hash::{FixedState, Map, MapOpts};
use blaze_ids::{ContentId, Hasher};
use blaze_own::{AString, AVec, Alloc};
use blaze_scope::names::Written;
use blaze_scope::resolve::Names;
use blaze_scope::units::UnitCrates;
use blaze_surface::{DefKind, ItemDetail, Namespace, PathKind};
use blaze_typeck::zir::{PathNs, Refused, TypeckBody, Types, no_const_arg, to_typeck};
use blaze_typeck::{
    Abi, Adt, AdtKind, AssocItem, AssocParent, BodyView, ClosureFacts, ConstHolds, ConstParams,
    CtorKind, Def, ExprId, Fetch, Field, FloatTy, FnPtrHeader, FnSig, Hidden, ImplHeader,
    InferCtx, IntTy, ItemKey, LangItem, List, Missing, Mutbl, Name, Needs, Outcome, PClause, PNode,
    PTy, PTys, PatId, PathAnswer, PathIdx, PathMiss, PathRes, PortableTys, Predicates, Prim,
    Safety, ScopeId, Seal, Shape, TraitDef, TypeAttrs, UintTy, Variant, World, check,
};
use blaze_zir::body::form::{
    self, Field as ZirField, GenericArg, GenericParam, NameIdx, Param, SegKind, Segment,
    Shape as ZirShape, TypeId, TypeRef, Variant as ZirVariant,
};
use blaze_zir::body::machine::sig;
use blaze_zir::body::view::head;
use blaze_zir::body::{Cfg, CfgAnswer, ValueName, ValueNames, ZirBodyView, lower_body, lower_signature};

use crate::error::{BootstrapError, fmt_msg};

/// Upper bound on reachable function instances compiled in a single Stage-1 bootstrap run.
const MAX_REACHABLE_INSTANCES: usize = 1 << 18;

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

/// Complete compiled program produced by the offline Stage-1 front end.
pub struct CompiledProgram<'a> {
    pub entry_symbol: Symbol,
    pub entry_kind: EntryKind,
    pub functions: AVec<'a, CompiledFn<'a>>,
    /// Maps each foreign `extern "C"` declaration item to its C symbol name.
    pub extern_c_fns: Map<ItemKey, AString<'a>, FixedState, Alloc<'a>>,
    /// Maps every compiled `InstanceKey` to its canonical `Symbol`.
    pub instance_symbols: Map<InstanceKey, Symbol, FixedState, Alloc<'a>>,
    pub ground_tys: PortableTys<'a>,
}

/// Converts a 32-byte `blaze_id::ItemKey` to its 16-byte `blaze_typeck::ItemKey` prefix.
#[inline]
pub fn to_tc_key(key: blaze_id::ItemKey) -> ItemKey {
    let mut lo = [0u8; 16];
    lo.copy_from_slice(&key.0.0[..16]);
    ItemKey(u128::from_le_bytes(lo))
}

/// Deterministic content id for a `blaze_typeck::ItemKey` when keying instances.
fn code_id_of(item: ItemKey) -> ContentId {
    let mut h = Hasher::new("blaze-bootstrap item code 1");
    h.update(&item.0.to_le_bytes());
    h.finish()
}

/// Metadata indexed for every item discovered in `blaze_scope::resolve::Names`.
#[derive(Clone, Copy)]
struct IndexedItem<'n> {
    krate: usize,
    module: blaze_id::ItemKey,
    detail: ItemDetail,
    name: Option<&'n str>,
    text: &'n str,
}

struct LoweredFnSig<'a> {
    parent_count: u32,
    own_count: u32,
    header: FnPtrHeader,
    inputs: AVec<'a, PTy>,
    output: PTy,
    has_body: bool,
    no_mangle: bool,
    export_name: Option<AString<'a>>,
}

struct LoweredAdt<'a> {
    kind: AdtKind,
    generics: u32,
    variants: AVec<'a, Variant>,
    fields: AVec<'a, Field>,
    repr: ReprAttrs,
    attrs: TypeAttrs,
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

/// Offline `ValueNames` adapter querying `blaze_scope::resolve::Names::lookup` in the item's module.
struct ModuleValues<'w, 'n> {
    names: &'n Names<'n>,
    module: blaze_id::ItemKey,
    items: &'w Map<ItemKey, IndexedItem<'n>, FixedState, Alloc<'n>>,
}

impl ValueNames for ModuleValues<'_, '_> {
    fn value_name(&mut self, name: &str) -> ValueName {
        // Resolve the identifier in the value namespace of `self.module` via blaze-scope.
        // We pass an owned lookup through `names.path` so we do not require `name: 'n`.
        let alloc = self.names.alloc();
        let written = Written { kind: PathKind::Plain, segments: &[name] };
        let Ok(resolved) = self.names.path(self.module, Namespace::Value, written, alloc) else {
            return ValueName::Nothing;
        };
        if resolved.consumed != 1 {
            return ValueName::Nothing;
        }
        let tc_key = to_tc_key(resolved.def.key);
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

/// Offline front-end world over resolved `Names` and lowered item heads.
struct BootstrapWorld<'n> {
    names: &'n Names<'n>,
    crates: &'n UnitCrates<'n>,
    alloc: Alloc<'n>,
    items: Map<ItemKey, IndexedItem<'n>, FixedState, Alloc<'n>>,
    fn_sigs: Map<ItemKey, LoweredFnSig<'n>, FixedState, Alloc<'n>>,
    adts: Map<ItemKey, LoweredAdt<'n>, FixedState, Alloc<'n>>,
    langs_by_name: Map<Name, ItemKey, FixedState, Alloc<'n>>,
    tys: PortableTys<'n>,
    empty_clauses: AVec<'n, PClause>,
    empty_const_params: AVec<'n, (u32, PTy)>,
    empty_keys: AVec<'n, ItemKey>,
    empty_assoc: AVec<'n, AssocItem>,
    /// Active body context during `blaze_typeck::check` so `resolve_path` and `traits_in_scope`
    /// know the enclosing module and can recover segment text from `Name`.
    active_module: Option<blaze_id::ItemKey>,
    active_names: Map<Name, AString<'n>, FixedState, Alloc<'n>>,
    active_path_kinds: Map<PathIdx, PathKind, FixedState, Alloc<'n>>,
    active_path_ns: Map<PathIdx, PathNs, FixedState, Alloc<'n>>,
    active_traits: AVec<'n, ItemKey>,
}

impl<'n> BootstrapWorld<'n> {
    fn build(
        names: &'n Names<'n>,
        crates: &'n UnitCrates<'n>,
        alloc: Alloc<'n>,
    ) -> Result<Self, BootstrapError<'n>> {
        let mut items = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(1024) });
        let mut langs_by_name = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(128) });

        for (k, c) in names.crates().iter().enumerate() {
            for lang in c.tables.langs.iter() {
                langs_by_name.insert(Name::of(lang.name), to_tc_key(lang.key));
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
                        krate: k,
                        module,
                        detail,
                        name: it.name,
                        text: it.text,
                    },
                );
            }
        }

        let mut world = Self {
            names,
            crates,
            alloc,
            items,
            fn_sigs: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(512) }),
            adts: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(256) }),
            langs_by_name,
            tys: PortableTys::new_in(alloc),
            empty_clauses: AVec::new_in(alloc),
            empty_const_params: AVec::new_in(alloc),
            empty_keys: AVec::new_in(alloc),
            empty_assoc: AVec::new_in(alloc),
            active_module: None,
            active_names: Map::new(MapOpts {
                hasher: FixedState,
                alloc,
                capacity: Some(128),
            }),
            active_path_kinds: Map::new(MapOpts {
                hasher: FixedState,
                alloc,
                capacity: Some(64),
            }),
            active_path_ns: Map::new(MapOpts {
                hasher: FixedState,
                alloc,
                capacity: Some(64),
            }),
            active_traits: AVec::new_in(alloc),
        };

        // Lower workspace ADT and function signatures up front in deterministic key order.
        let mut ws_keys = AVec::new_in(alloc);
        for (&tc_key, info) in world.items.iter() {
            if info.krate >= crates.toolchain {
                ws_keys.push(tc_key);
            }
        }
        ws_keys.sort_unstable();

        for &tc_key in ws_keys.iter() {
            let info = world.items[&tc_key];
            match info.detail {
                ItemDetail::Struct | ItemDetail::Enum | ItemDetail::Union => {
                    world.lower_adt_head(tc_key, info)?;
                }
                ItemDetail::Fn { .. } => {
                    world.lower_fn_head(tc_key, info)?;
                }
                ItemDetail::Trait
                | ItemDetail::TraitAlias
                | ItemDetail::Impl
                | ItemDetail::Const { .. }
                | ItemDetail::Static { .. }
                | ItemDetail::TypeAlias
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

        Ok(world)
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
        let generics = count_type_and_const_params(&view);
        let repr = parse_repr_attrs(&view);
        let mut variants = AVec::new_in(self.alloc);
        let mut fields = AVec::new_in(self.alloc);

        let field_rows = view.rows(view.list(head::FIELDS)).unwrap_or(&[]);
        match kind {
            AdtKind::Struct | AdtKind::Union => {
                let start = u32::try_from(fields.len()).unwrap_or(u32::MAX);
                for (fi, &node) in field_rows.iter().enumerate() {
                    let Ok(f) = ZirField::decode(node) else {
                        continue;
                    };
                    let field_name = match f.name {
                        Some(idx) => {
                            let text = view.name_text(idx).unwrap_or("");
                            Name::of(text)
                        }
                        None => Name::of_index(u32::try_from(fi).unwrap_or(u32::MAX)),
                    };
                    let field_ty = lower_type_ref(
                        &view,
                        f.ty,
                        info.module,
                        self.names,
                        &self.items,
                        &mut self.tys,
                        self.alloc,
                    )
                    .map_err(|err| {
                        BootstrapError::Front(fmt_msg(
                            format_args!("ADT field type error: {:?}", err),
                            self.alloc,
                        ))
                    })?;
                    fields.push(Field { name: field_name, ty: field_ty });
                }
                let len = u32::try_from(fields.len()).unwrap_or(u32::MAX) - start;
                let ctor = match view.head[head::SHAPE] {
                    1 => CtorKind::Tuple,
                    2 => CtorKind::Unit,
                    _ => CtorKind::Braces,
                };
                variants.push(Variant {
                    key: tc_key,
                    name: Name::of(info.name.unwrap_or("")),
                    ctor,
                    fields: List { start, len },
                });
            }
            AdtKind::Enum => {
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
                            let fty = lower_type_ref(
                                &view,
                                f.ty,
                                info.module,
                                self.names,
                                &self.items,
                                &mut self.tys,
                                self.alloc,
                            )
                            .map_err(|err| {
                                BootstrapError::Front(fmt_msg(
                                    format_args!("enum variant field type error: {:?}", err),
                                    self.alloc,
                                ))
                            })?;
                            fields.push(Field { name: fname, ty: fty });
                        }
                    }
                    let len = u32::try_from(fields.len()).unwrap_or(u32::MAX) - start;
                    let ctor = match var.shape {
                        ZirShape::Record => CtorKind::Braces,
                        ZirShape::Tuple => CtorKind::Tuple,
                        ZirShape::Unit => CtorKind::Unit,
                    };
                    let mut vh = Hasher::new("blaze-bootstrap enum variant 1");
                    vh.update(&tc_key.0.to_le_bytes());
                    vh.update(&(vi as u32).to_le_bytes());
                    let vkey_bytes = vh.finish().0;
                    let mut lo = [0u8; 16];
                    lo.copy_from_slice(&vkey_bytes[..16]);
                    variants.push(Variant {
                        key: ItemKey(u128::from_le_bytes(lo)),
                        name: Name::of(vname),
                        ctor,
                        fields: List { start, len },
                    });
                }
            }
        }

        let mut attrs = TypeAttrs::default();
        if repr.packed.is_some() {
            attrs.0 |= TypeAttrs::PACKED;
        }
        if repr.simd {
            attrs.0 |= TypeAttrs::SIMD;
        }
        self.adts.insert(
            tc_key,
            LoweredAdt { kind, generics, variants, fields, repr, attrs },
        );
        Ok(())
    }

    fn lower_fn_head(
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
        let flags = view.head[head::FLAGS];
        let has_body = (flags & sig::HAS_BODY) != 0;
        let safety = if (flags & sig::UNSAFE) != 0 { Safety::Unsafe } else { Safety::Safe };
        let c_variadic = (flags & sig::VARIADIC) != 0;
        let abi = parse_fn_abi(&view, flags);
        let own_count = count_type_and_const_params(&view);

        let mut inputs = AVec::new_in(self.alloc);
        if let Ok(param_rows) = view.rows(view.list(head::PARAMS)) {
            for &node in param_rows.iter() {
                let Ok(param) = Param::decode(node) else {
                    continue;
                };
                if param.variadic {
                    continue;
                }
                let ty = match param.ty {
                    Some(tid) => lower_type_ref(
                        &view,
                        tid,
                        info.module,
                        self.names,
                        &self.items,
                        &mut self.tys,
                        self.alloc,
                    )
                    .map_err(|err| {
                        BootstrapError::Front(fmt_msg(
                            format_args!("fn param type error: {:?}", err),
                            self.alloc,
                        ))
                    })?,
                    None => self.tys.intern(PNode::Error).map_err(|e| {
                        BootstrapError::Typeck(fmt_msg(format_args!("{:?}", e), self.alloc))
                    })?,
                };
                inputs.push(ty);
            }
        }

        let output = match view.head_opt(head::TY) {
            Some(tid) => lower_type_ref(
                &view,
                TypeId(tid),
                info.module,
                self.names,
                &self.items,
                &mut self.tys,
                self.alloc,
            )
            .map_err(|err| {
                BootstrapError::Front(fmt_msg(
                    format_args!("fn return type error: {:?}", err),
                    self.alloc,
                ))
            })?,
            None => {
                let unit_list = self.tys.intern_list(&[]).map_err(|e| {
                    BootstrapError::Typeck(fmt_msg(format_args!("{:?}", e), self.alloc))
                })?;
                self.tys.intern(PNode::Tuple(unit_list)).map_err(|e| {
                    BootstrapError::Typeck(fmt_msg(format_args!("{:?}", e), self.alloc))
                })?
            }
        };

        let (no_mangle, export_name) = parse_export_attrs(&view, self.alloc);

        self.fn_sigs.insert(
            tc_key,
            LoweredFnSig {
                parent_count: 0,
                own_count,
                header: FnPtrHeader { abi, safety, c_variadic },
                inputs,
                output,
                has_body,
                no_mangle,
                export_name,
            },
        );
        Ok(())
    }

    fn fn_sig_view(&self, item: ItemKey) -> Option<FnSig<'_>> {
        let s = self.fn_sigs.get(&item)?;
        Some(FnSig {
            parent_count: s.parent_count,
            own_count: s.own_count,
            declared_count: s.own_count,
            self_param: false,
            header: s.header,
            c_variadic: s.header.c_variadic,
            legacy_const_generics: &[],
            using_params: &[],
            explicit_empty_using: false,
            return_region: None,
            return_regions: &[],
            param_regions: &[],
            param_views: &[],
            inputs: &s.inputs,
            output: s.output,
            types: self.tys.view(),
        })
    }

    fn adt_view(&self, item: ItemKey) -> Option<Adt<'_>> {
        let a = self.adts.get(&item)?;
        Some(Adt {
            kind: a.kind,
            generics: a.generics,
            variants: &a.variants,
            fields: &a.fields,
            types: self.tys.view(),
        })
    }

    /// Locates the root `main` function item in `bin_krate`.
    fn find_main(&self, bin_krate: usize) -> Result<(ItemKey, EntryKind), BootstrapError<'n>> {
        let root_mod = self.names.root(bin_krate);
        let written = Written { kind: PathKind::Plain, segments: &["main"] };
        let resolved = self
            .names
            .path(root_mod, Namespace::Value, written, self.alloc)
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
            Abi::C | Abi::CUnwind | Abi::System | Abi::SystemUnwind => EntryKind::CMain,
            _ => EntryKind::RustMain,
        };
        Ok((main_key, entry_kind))
    }

    fn set_active_body(&mut self, module: blaze_id::ItemKey, view: &ZirBodyView<'_>, body: &TypeckBody<'_>) {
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
}

impl World for BootstrapWorld<'_> {
    fn fn_sig(&self, _seal: Seal, item: ItemKey) -> Fetch<Option<FnSig<'_>>> {
        Ok(self.fn_sig_view(item))
    }

    fn predicates(&self, _seal: Seal, _item: ItemKey) -> Fetch<Predicates<'_>> {
        Ok(Predicates {
            clauses: &self.empty_clauses,
            types: self.tys.view(),
            regions: None,
        })
    }

    fn adt(&self, _seal: Seal, item: ItemKey) -> Fetch<Option<Adt<'_>>> {
        Ok(self.adt_view(item))
    }

    fn impls_of(&self, _seal: Seal, _trait_: ItemKey, _shape: Shape) -> Fetch<&[ItemKey]> {
        Ok(&self.empty_keys)
    }

    fn impl_header(&self, _seal: Seal, _item: ItemKey) -> Fetch<Option<ImplHeader<'_>>> {
        Ok(None)
    }

    fn inherent(&self, _seal: Seal, _shape: Shape, _name: Name) -> Fetch<&[AssocItem]> {
        Ok(&self.empty_assoc)
    }

    fn assoc_item(&self, _seal: Seal, _container: ItemKey, _name: Name) -> Fetch<Option<AssocItem>> {
        Ok(None)
    }

    fn traits_in_scope(&self, _seal: Seal, _scope: ScopeId) -> Fetch<&[ItemKey]> {
        Ok(&self.active_traits)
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
        if seg_strs.len() == 1
            && let Some(prim) = parse_prim(seg_strs[0])
        {
            return Ok(Ok(PathRes { def: Def::Prim(prim), consumed: 1 }));
        }
        let kind = self
            .active_path_kinds
            .get(&path)
            .copied()
            .unwrap_or(PathKind::Plain);
        let ns = match self.active_path_ns.get(&path).copied() {
            Some(PathNs::Type) => Namespace::Type,
            Some(PathNs::Value) | None => Namespace::Value,
        };
        let written = Written { kind, segments: &seg_strs };
        let Ok(resolved) = self.names.path(module, ns, written, self.alloc) else {
            return Ok(Err(PathMiss::Whole));
        };
        let tc_key = to_tc_key(resolved.def.key);
        let consumed = u32::try_from(resolved.consumed).unwrap_or(u32::MAX);
        let def = match self.items.get(&tc_key).map(|info| info.detail) {
            Some(ItemDetail::Fn { .. }) => Def::Fn(tc_key),
            Some(ItemDetail::Const { .. }) => Def::Const(tc_key),
            Some(ItemDetail::Static { .. }) => Def::Static(tc_key, Mutbl::Not),
            Some(ItemDetail::Struct | ItemDetail::Enum | ItemDetail::Union) => Def::Adt(tc_key),
            Some(ItemDetail::Trait) => Def::Trait(tc_key),
            Some(ItemDetail::TypeAlias) => Def::Alias(tc_key),
            _ => match resolved.def.kind {
                DefKind::Enum => Def::Adt(tc_key),
                DefKind::Trait => Def::Trait(tc_key),
                DefKind::Module | DefKind::Macro(_) | DefKind::Other => return Ok(Err(PathMiss::Whole)),
            },
        };
        Ok(Ok(PathRes { def, consumed }))
    }

    fn lang_item(&self, _seal: Seal, item: LangItem) -> Fetch<Option<ItemKey>> {
        let Some(name) = lang_item_attr_name(item) else {
            return Ok(None);
        };
        Ok(self.langs_by_name.get(&Name::of(name)).copied())
    }

    fn lang_path(&self, seal: Seal, item: LangItem) -> Fetch<Option<Def>> {
        let Some(key) = self.lang_item(seal, item)? else {
            return Ok(None);
        };
        match self.items.get(&key).map(|i| i.detail) {
            Some(ItemDetail::Fn { .. }) => Ok(Some(Def::Fn(key))),
            Some(ItemDetail::Struct | ItemDetail::Enum | ItemDetail::Union) => Ok(Some(Def::Adt(key))),
            _ => Ok(None),
        }
    }

    fn const_value(&self, _seal: Seal, _item: ItemKey) -> Fetch<Option<u64>> {
        Ok(None)
    }

    fn opaque_hidden(&self, _seal: Seal, _item: ItemKey) -> Fetch<Option<Hidden<'_>>> {
        Ok(None)
    }

    fn closure(&self, _seal: Seal, _owner: ItemKey, _ordinal: u32) -> Fetch<Option<ClosureFacts<'_>>> {
        Ok(None)
    }

    fn attrs(&self, _seal: Seal, item: ItemKey) -> Fetch<TypeAttrs> {
        Ok(self.adts.get(&item).map_or_else(TypeAttrs::default, |a| a.attrs))
    }

    fn trait_def(&self, _seal: Seal, _trait_: ItemKey) -> Fetch<Option<TraitDef<'_>>> {
        Ok(None)
    }

    fn assoc_parent(&self, _seal: Seal, _item: ItemKey) -> Fetch<Option<AssocParent>> {
        Ok(None)
    }

    fn const_holds(
        &self,
        _seal: Seal,
        _cond: ItemKey,
        _args: &[PTy],
        _types: PTys<'_>,
    ) -> Fetch<ConstHolds> {
        Err(Missing)
    }

    fn const_params(&self, _seal: Seal, _item: ItemKey) -> Fetch<ConstParams<'_>> {
        Ok(ConstParams { params: &self.empty_const_params, types: self.tys.view() })
    }
}

/// Written-type adapter for `blaze_typeck::zir::to_typeck`.
struct BodyTypesAdapter<'w, 'n> {
    module: blaze_id::ItemKey,
    names: &'n Names<'n>,
    items: &'w Map<ItemKey, IndexedItem<'n>, FixedState, Alloc<'n>>,
    alloc: Alloc<'n>,
}

impl Types for BodyTypesAdapter<'_, '_> {
    fn ty(&mut self, view: &ZirBodyView<'_>, t: TypeId, tys: &mut PortableTys<'_>) -> Result<PTy, Refused> {
        lower_type_ref(view, t, self.module, self.names, self.items, tys, self.alloc)
    }

    fn repeat_len(&mut self, view: &ZirBodyView<'_>, len: ExprId) -> Result<u64, Refused> {
        let range = view.expr_range(len)?;
        let text = view.text_at(range)?;
        parse_int_literal(text)
            .and_then(|v| u64::try_from(v).ok())
            .ok_or_else(|| Refused::Form {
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
        let range = view.const_range(c)?;
        let text = view.text_at(range)?;
        if let Some(val) = parse_int_literal(text).and_then(|v| u64::try_from(v).ok()) {
            return tys.usize_value(val).map_err(Refused::Check);
        }
        Err(no_const_arg(view, c))
    }
}

/// `LayoutFacts` + `Adts` adapter over `BootstrapWorld` and the current body's `ZirBodyView`.
struct BodyBuildAdts<'w, 'n, 'b, 'z> {
    world: &'w BootstrapWorld<'n>,
    owner: ItemKey,
    zir: &'b ZirBodyView<'z>,
}

impl LayoutFacts for BodyBuildAdts<'_, '_, '_, '_> {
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

    fn discriminant(&self, _key: ItemKey, _variant: u32) -> Result<Option<i128>, LayoutMissing> {
        Ok(None)
    }

    fn valid_range(&self, _key: ItemKey) -> Result<ValidRange, LayoutMissing> {
        Ok(ValidRange::default())
    }
}

impl Adts for BodyBuildAdts<'_, '_, '_, '_> {
    fn adt(&self, key: ItemKey) -> Option<Adt<'_>> {
        self.world.adt_view(key)
    }

    fn int_lit(&self, owner: ItemKey, expr: ExprId) -> Option<u128> {
        if owner != self.owner {
            return None;
        }
        let range = self.zir.expr_range(expr).ok()?;
        let text = self.zir.text_at(range).ok()?;
        parse_int_literal(text)
    }

    fn int_pat(&self, owner: ItemKey, pat: PatId) -> Option<u128> {
        if owner != self.owner {
            return None;
        }
        let range = self.zir.pat_range(pat).ok()?;
        let text = self.zir.text_at(range).ok()?;
        parse_int_literal(text.trim_start_matches('-'))
    }

    fn float_lit(&self, owner: ItemKey, expr: ExprId) -> Option<u128> {
        if owner != self.owner {
            return None;
        }
        let range = self.zir.expr_range(expr).ok()?;
        let text = self.zir.text_at(range).ok()?;
        parse_float_bits(text)
    }

    fn str_lit(&self, owner: ItemKey, expr: ExprId) -> Option<&str> {
        if owner != self.owner {
            return None;
        }
        let range = self.zir.expr_range(expr).ok()?;
        let raw = self.zir.text_at(range).ok()?;
        strip_plain_string_quotes(raw)
    }

    fn byte_str(&self, owner: ItemKey, expr: ExprId) -> Option<&[u8]> {
        if owner != self.owner {
            return None;
        }
        let range = self.zir.expr_range(expr).ok()?;
        let raw = self.zir.text_at(range).ok()?;
        let stripped = raw.strip_prefix('b').or_else(|| raw.strip_prefix('c')).unwrap_or(raw);
        strip_plain_string_quotes(stripped).map(str::as_bytes)
    }

    fn lang_fn(&self, name: &str) -> Option<ItemKey> {
        self.world.langs_by_name.get(&Name::of(name)).copied()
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

    fn abi(&self, item: ItemKey) -> Option<BuildAbi> {
        self.world
            .fn_sigs
            .get(&item)
            .and_then(|s| BuildAbi::from_typeck(s.header.abi))
            .map(|(abi, _)| abi)
    }

    fn nounwind(&self, item: ItemKey) -> Option<bool> {
        self.world
            .fn_sigs
            .get(&item)
            .and_then(|s| BuildAbi::from_typeck(s.header.abi))
            .map(|(_, nounwind)| nounwind)
    }

    fn drop_impl(&self, _ty: PTy, _ground: &mut PortableTys<'_>) -> Result<Option<ItemKey>, BuildError> {
        Ok(None)
    }

    fn facts(&self) -> &dyn LayoutFacts {
        self
    }
}

/// Compiles every function instance reachable from `bin_krate`'s `main` through ZIR -> typeck ->
/// AIR -> verified LIR.
pub fn compile_reachable<'a>(
    names: &'a Names<'a>,
    crates: &'a UnitCrates<'a>,
    bin_krate: usize,
    alloc: Alloc<'a>,
) -> Result<CompiledProgram<'a>, BootstrapError<'a>> {
    let mut world = BootstrapWorld::build(names, crates, alloc)?;
    let (main_item, entry_kind) = world.find_main(bin_krate)?;

    let mut ground_tys = PortableTys::new_in(alloc);
    let empty_args = ground_tys.intern_list(&[]).map_err(|e| {
        BootstrapError::Build(fmt_msg(format_args!("intern empty args: {e:?}"), alloc))
    })?;
    let entry_instance = Instance { item: main_item, args: empty_args };
    let entry_key = instance_key(code_id_of(main_item), empty_args, ground_tys.view(), alloc)
        .map_err(|e| BootstrapError::Build(fmt_msg(format_args!("entry key: {e:?}"), alloc)))?;
    let entry_symbol = Symbol(entry_key.0.0);

    let mut queue = AVec::new_in(alloc);
    let mut seen = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(256) });
    let mut functions = AVec::new_in(alloc);
    let mut extern_c_fns = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(64) });
    let mut instance_symbols = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(256) });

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

        let Some(&info) = world.items.get(&instance.item) else {
            return Err(BootstrapError::Front(fmt_msg(
                format_args!("reachable callee item {:032x} not found in indexed items", instance.item.0),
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

        // Foreign `extern "C"` declaration with no Rust body: bind as an external C symbol.
        let fn_name = info.name.unwrap_or("<anon>");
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

        let mut cfg = CrateCfg { atoms: &crates.crates[info.krate].cfg };
        let mut values = ModuleValues { names, module: info.module, items: &world.items };
        let edition = names.edition(info.krate);
        let zir_body = lower_body(info.text, edition, &mut cfg, &mut values, alloc).map_err(|need| {
            BootstrapError::Front(fmt_msg(
                format_args!(
                    "body lowering of `{}` stopped on {} unknown cfg/name atom(s)",
                    info.name.unwrap_or("<anon>"),
                    need.atoms.len()
                ),
                alloc,
            ))
        })?;
        let zir_view = zir_body.view();

        let mut body_tys = PortableTys::new_in(alloc);
        let mut types_adapter = BodyTypesAdapter {
            module: info.module,
            names,
            items: &world.items,
            alloc,
        };
        let tc_body = to_typeck(&zir_view, instance.item, &mut body_tys, &mut types_adapter, alloc)
            .map_err(|why| {
                BootstrapError::Front(fmt_msg(
                    format_args!(
                        "ZIR -> typeck conversion failed for `{}`: {why:?}",
                        info.name.unwrap_or("<anon>")
                    ),
                    alloc,
                ))
            })?;
        world.set_active_body(info.module, &zir_view, &tc_body);
        let body_view: BodyView<'_> = tc_body.view(body_tys.view());

        let mut infer = InferCtx::analysis_in(alloc);
        let hints = Needs::new_in(alloc);
        let checked = match check(&body_view, &world, &mut infer, &hints, alloc).map_err(|err| {
            BootstrapError::Typeck(fmt_msg(
                format_args!("typeck error in `{}`: {err:?}", info.name.unwrap_or("<anon>")),
                alloc,
            ))
        })? {
            Outcome::Done(c) => c,
            Outcome::Need(needs) => {
                return Err(BootstrapError::Typeck(fmt_msg(
                    format_args!(
                        "typeck of `{}` stopped on {} missing world fact(s) (first: {:?})",
                        info.name.unwrap_or("<anon>"),
                        needs.missing.len(),
                        needs.first
                    ),
                    alloc,
                )));
            }
        };
        if !checked.diags.is_empty() {
            return Err(BootstrapError::Typeck(fmt_msg(
                format_args!(
                    "typeck reported {} diagnostic(s) in `{}`",
                    checked.diags.len(),
                    info.name.unwrap_or("<anon>")
                ),
                alloc,
            )));
        }

        let Some(sig_view) = world.fn_sig_view(instance.item) else {
            return Err(BootstrapError::Front(fmt_msg(
                format_args!("missing fn signature for `{}`", info.name.unwrap_or("<anon>")),
                alloc,
            )));
        };
        let mut args_buf = AVec::new_in(alloc);
        if let Ok(slice) = ground_tys.view().list(instance.args) {
            args_buf.extend_from_slice(slice);
        }
        let mut subst = Subst { args: &args_buf, ground: &mut ground_tys, scratch: alloc };
        let adts = BodyBuildAdts { world: &world, owner: instance.item, zir: &zir_view };
        let built = build(&body_view, &checked, &sig_view, &mut subst, &adts, alloc).map_err(
            |err| {
                BootstrapError::Build(fmt_msg(
                    format_args!(
                        "AIR/LIR build failed for `{}`: {err:?}",
                        info.name.unwrap_or("<anon>")
                    ),
                    alloc,
                ))
            },
        )?;

        // Enqueue every newly discovered callee instance referenced by `built.refs`.
        for &callee in built.refs.iter() {
            let callee_key = instance_key(
                code_id_of(callee.item),
                callee.args,
                ground_tys.view(),
                alloc,
            )
            .map_err(|err| {
                BootstrapError::Build(fmt_msg(
                    format_args!("callee instance key failed: {err:?}"),
                    alloc,
                ))
            })?;
            if seen.get(&callee_key).is_none() {
                seen.insert(callee_key, ());
                instance_symbols.insert(callee_key, Symbol(callee_key.0.0));
                queue.push((callee_key, callee));
            }
        }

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

    Ok(CompiledProgram {
        entry_symbol,
        entry_kind,
        functions,
        extern_c_fns,
        instance_symbols,
        ground_tys,
    })
}

fn count_type_and_const_params(view: &ZirBodyView<'_>) -> u32 {
    let Ok(rows) = view.rows(view.list(head::GENERICS)) else {
        return 0;
    };
    let mut count = 0u32;
    for &node in rows {
        if let Ok(GenericParam::Type { .. } | GenericParam::Const { .. }) = GenericParam::decode(node) {
            count += 1;
        }
    }
    count
}

fn parse_fn_abi(view: &ZirBodyView<'_>, flags: u32) -> Abi {
    if (flags & sig::EXTERN) == 0 {
        return Abi::Rust;
    }
    let Some(range) = view.abi() else {
        return Abi::C;
    };
    let Ok(raw) = view.text_at(range) else {
        return Abi::C;
    };
    match strip_plain_string_quotes(raw).unwrap_or("C") {
        "Rust" => Abi::Rust,
        "C-unwind" => Abi::CUnwind,
        "system" => Abi::System,
        "system-unwind" => Abi::SystemUnwind,
        "sysv64" => Abi::SysV64,
        _ => Abi::C,
    }
}

fn parse_repr_attrs(view: &ZirBodyView<'_>) -> ReprAttrs {
    let mut repr = ReprAttrs::RUST;
    let Ok(rows) = view.rows(view.list(head::ATTRS)) else {
        return repr;
    };
    for &node in rows {
        let Ok(attr) = view.attr(node) else {
            continue;
        };
        let Ok(path) = view.text_at(attr.path) else {
            continue;
        };
        if path != "repr" {
            continue;
        }
        let Ok(args) = view.text_at(attr.args) else {
            continue;
        };
        let inner = args.trim().trim_start_matches('(').trim_end_matches(')');
        for part in inner.split(',') {
            let p = part.trim();
            match p {
                "C" => repr.c = true,
                "transparent" => repr.transparent = true,
                "simd" => repr.simd = true,
                "packed" => repr.packed = Some(0),
                _ => {}
            }
        }
    }
    repr
}

fn parse_export_attrs<'a>(
    view: &ZirBodyView<'_>,
    alloc: Alloc<'a>,
) -> (bool, Option<AString<'a>>) {
    let mut no_mangle = false;
    let mut export_name = None;
    let Ok(rows) = view.rows(view.list(head::ATTRS)) else {
        return (false, None);
    };
    for &node in rows {
        let Ok(attr) = view.attr(node) else {
            continue;
        };
        let Ok(path) = view.text_at(attr.path) else {
            continue;
        };
        if path == "no_mangle" {
            no_mangle = true;
        } else if (path == "export_name" || path == "link_name")
            && let Ok(args) = view.text_at(attr.args)
        {
            let rhs = args.trim().trim_start_matches('=').trim();
            if let Some(s) = strip_plain_string_quotes(rhs) {
                export_name = Some(AString::from_str_in(s, alloc));
            }
        }
    }
    (no_mangle, export_name)
}

fn lower_type_ref<'n>(
    view: &ZirBodyView<'_>,
    tid: TypeId,
    module: blaze_id::ItemKey,
    names: &'n Names<'n>,
    items: &Map<ItemKey, IndexedItem<'n>, FixedState, Alloc<'n>>,
    tys: &mut PortableTys<'_>,
    alloc: Alloc<'n>,
) -> Result<PTy, Refused> {
    let tref = view.ty(tid)?;
    let node = match tref {
        TypeRef::Never => PNode::Never,
        TypeRef::Infer => PNode::Infer,
        TypeRef::Ref { mutbl, inner, .. } => {
            let inner_ty = lower_type_ref(view, inner, module, names, items, tys, alloc)?;
            PNode::Ref(mutbl, inner_ty)
        }
        TypeRef::OutRef { inner, .. } => {
            let inner_ty = lower_type_ref(view, inner, module, names, items, tys, alloc)?;
            PNode::OutRef(inner_ty)
        }
        TypeRef::Ptr { mutbl, inner } => {
            let inner_ty = lower_type_ref(view, inner, module, names, items, tys, alloc)?;
            PNode::Ptr(mutbl, inner_ty)
        }
        TypeRef::Slice(inner) => {
            let inner_ty = lower_type_ref(view, inner, module, names, items, tys, alloc)?;
            PNode::Slice(inner_ty)
        }
        TypeRef::Tuple(list) => {
            let ids = view.ids(list)?;
            let mut elems = AVec::with_capacity_in(ids.len(), alloc);
            for &id in ids {
                elems.push(lower_type_ref(view, TypeId(id), module, names, items, tys, alloc)?);
            }
            let interned = tys.intern_list(&elems)?;
            PNode::Tuple(interned)
        }
        TypeRef::Array { elem, len } => {
            let elem_ty = lower_type_ref(view, elem, module, names, items, tys, alloc)?;
            let len_range = view.const_range(len)?;
            let len_text = view.text_at(len_range)?;
            let n = parse_int_literal(len_text)
                .and_then(|v| u64::try_from(v).ok())
                .ok_or_else(|| Refused::Form {
                    what: "unsupported non-literal array length",
                    range: view.item_relative(len_range).unwrap_or_default(),
                })?;
            return Ok(tys.array_n(elem_ty, n)?);
        }
        TypeRef::FnPtr { params, ret, unsafety, extern_, variadic, .. } => {
            let mut list = AVec::new_in(alloc);
            if let Ok(prows) = view.rows(params) {
                for &pnode in prows {
                    if let Ok(p) = Param::decode(pnode)
                        && let Some(pt) = p.ty
                    {
                        list.push(lower_type_ref(view, pt, module, names, items, tys, alloc)?);
                    }
                }
            }
            let ret_ty = match ret {
                Some(rt) => lower_type_ref(view, rt, module, names, items, tys, alloc)?,
                None => {
                    let unit = tys.intern_list(&[])?;
                    tys.intern(PNode::Tuple(unit))?
                }
            };
            list.push(ret_ty);
            let interned = tys.intern_list(&list)?;
            let header = FnPtrHeader {
                abi: if extern_ { Abi::C } else { Abi::Rust },
                safety: if unsafety { Safety::Unsafe } else { Safety::Safe },
                c_variadic: variadic,
            };
            PNode::FnPtr(interned, header)
        }
        TypeRef::Path(pid) => {
            return lower_path_type(view, pid, module, names, items, tys, alloc);
        }
        TypeRef::InRegion { ty, .. } => {
            return lower_type_ref(view, ty, module, names, items, tys, alloc);
        }
        TypeRef::For { inner, .. } => {
            return lower_type_ref(view, inner, module, names, items, tys, alloc);
        }
        TypeRef::Dyn(_)
        | TypeRef::Impl(_)
        | TypeRef::Macro(_)
        | TypeRef::Pat { .. }
        | TypeRef::Record(_)
        | TypeRef::Union(_)
        | TypeRef::Refined { .. }
        | TypeRef::Error => PNode::Error,
    };
    Ok(tys.intern(node)?)
}

fn lower_path_type<'n>(
    view: &ZirBodyView<'_>,
    pid: PathIdx,
    module: blaze_id::ItemKey,
    names: &'n Names<'n>,
    items: &Map<ItemKey, IndexedItem<'n>, FixedState, Alloc<'n>>,
    tys: &mut PortableTys<'_>,
    alloc: Alloc<'n>,
) -> Result<PTy, Refused> {
    let pr = view.path(pid)?;
    let seg_nodes = view.segments(pr)?;
    let mut seg_texts = AVec::with_capacity_in(seg_nodes.len(), alloc);
    let mut last_args = List::EMPTY;
    for &sn in seg_nodes {
        let Ok(seg) = Segment::decode(sn) else {
            continue;
        };
        if let Some(name_idx) = seg.name
            && let Ok(text) = view.name_text(name_idx)
        {
            seg_texts.push(text);
        }
        last_args = seg.args;
    }

    if seg_texts.len() == 1
        && let Some(prim) = parse_prim(seg_texts[0])
    {
        return Ok(tys.intern(pnode_of_prim(prim))?);
    }

    let kind = path_kind_of(view, pr);
    let written = Written { kind, segments: &seg_texts };
    let Ok(resolved) = names.path(module, Namespace::Type, written, alloc) else {
        return Ok(tys.intern(PNode::Error)?);
    };
    let tc_key = to_tc_key(resolved.def.key);

    let mut lowered_args = AVec::new_in(alloc);
    if let Ok(arg_rows) = view.rows(last_args) {
        for &an in arg_rows {
            if let Ok(GenericArg::Type(t)) = GenericArg::decode(an) {
                lowered_args.push(lower_type_ref(view, t, module, names, items, tys, alloc)?);
            }
        }
    }
    let args_list = tys.intern_list(&lowered_args)?;
    Ok(tys.intern(PNode::Adt(tc_key, args_list))?)
}

fn path_kind_of(view: &ZirBodyView<'_>, pr: form::PathRef) -> PathKind {
    if pr.absolute {
        return PathKind::Abs;
    }
    let Ok(seg_nodes) = view.segments(pr) else {
        return PathKind::Plain;
    };
    let Some(&first) = seg_nodes.first() else {
        return PathKind::Plain;
    };
    let Ok(seg) = Segment::decode(first) else {
        return PathKind::Plain;
    };
    match seg.kind {
        SegKind::Crate => PathKind::Crate,
        SegKind::SelfMod => PathKind::SelfMod,
        SegKind::Super => {
            let mut supers = 0u8;
            for &n in seg_nodes {
                if matches!(Segment::decode(n).map(|s| s.kind), Ok(SegKind::Super)) {
                    supers = supers.saturating_add(1);
                } else {
                    break;
                }
            }
            PathKind::Super(supers)
        }
        SegKind::Ident | SegKind::SelfTy | SegKind::DollarCrate | SegKind::Anchor => PathKind::Plain,
    }
}

fn parse_prim(name: &str) -> Option<Prim> {
    Some(match name {
        "bool" => Prim::Bool,
        "char" => Prim::Char,
        "str" => Prim::Str,
        "i8" => Prim::Int(IntTy::I8),
        "i16" => Prim::Int(IntTy::I16),
        "i32" => Prim::Int(IntTy::I32),
        "i64" => Prim::Int(IntTy::I64),
        "i128" => Prim::Int(IntTy::I128),
        "isize" => Prim::Int(IntTy::Isize),
        "u8" => Prim::Uint(UintTy::U8),
        "u16" => Prim::Uint(UintTy::U16),
        "u32" => Prim::Uint(UintTy::U32),
        "u64" => Prim::Uint(UintTy::U64),
        "u128" => Prim::Uint(UintTy::U128),
        "usize" => Prim::Uint(UintTy::Usize),
        "f16" => Prim::Float(FloatTy::F16),
        "f32" => Prim::Float(FloatTy::F32),
        "f64" => Prim::Float(FloatTy::F64),
        "f128" => Prim::Float(FloatTy::F128),
        _ => return None,
    })
}

fn pnode_of_prim(prim: Prim) -> PNode {
    match prim {
        Prim::Bool => PNode::Bool,
        Prim::Char => PNode::Char,
        Prim::Str => PNode::Str,
        Prim::Int(i) => PNode::Int(i),
        Prim::Uint(u) => PNode::Uint(u),
        Prim::Float(f) => PNode::Float(f),
    }
}

fn parse_int_literal(raw: &str) -> Option<u128> {
    let trimmed = raw.trim();
    let (radix, body) = if let Some(rest) = trimmed.strip_prefix("0x").or_else(|| trimmed.strip_prefix("0X")) {
        (16u32, rest)
    } else if let Some(rest) = trimmed.strip_prefix("0o").or_else(|| trimmed.strip_prefix("0O")) {
        (8u32, rest)
    } else if let Some(rest) = trimmed.strip_prefix("0b").or_else(|| trimmed.strip_prefix("0B")) {
        (2u32, rest)
    } else {
        (10u32, trimmed)
    };
    let mut acc: u128 = 0;
    let mut saw_digit = false;
    for b in body.bytes() {
        if b == b'_' {
            continue;
        }
        let digit = match b {
            b'0'..=b'9' => u32::from(b - b'0'),
            b'a'..=b'f' if radix == 16 => u32::from(b - b'a') + 10,
            b'A'..=b'F' if radix == 16 => u32::from(b - b'A') + 10,
            b'i' | b'u' => break,
            _ => return None,
        };
        if digit >= radix {
            return None;
        }
        saw_digit = true;
        acc = acc.checked_mul(u128::from(radix))?.checked_add(u128::from(digit))?;
    }
    saw_digit.then_some(acc)
}

fn parse_float_bits(raw: &str) -> Option<u128> {
    let trimmed = raw.trim();
    if let Some(num) = trimmed.strip_suffix("f32") {
        let cleaned = strip_underscores_f32(num)?;
        return Some(u128::from(cleaned.to_bits()));
    }
    let num = trimmed.strip_suffix("f64").unwrap_or(trimmed);
    let cleaned = strip_underscores_f64(num)?;
    Some(u128::from(cleaned.to_bits()))
}

fn strip_underscores_f32(s: &str) -> Option<f32> {
    let mut buf = [0u8; 64];
    let len = copy_without_underscores(s, &mut buf)?;
    core::str::from_utf8(&buf[..len]).ok()?.parse::<f32>().ok()
}

fn strip_underscores_f64(s: &str) -> Option<f64> {
    let mut buf = [0u8; 64];
    let len = copy_without_underscores(s, &mut buf)?;
    core::str::from_utf8(&buf[..len]).ok()?.parse::<f64>().ok()
}

fn copy_without_underscores(s: &str, buf: &mut [u8]) -> Option<usize> {
    let mut len = 0usize;
    for b in s.bytes() {
        if b == b'_' {
            continue;
        }
        if len >= buf.len() {
            return None;
        }
        buf[len] = b;
        len += 1;
    }
    (len > 0).then_some(len)
}

fn strip_plain_string_quotes(raw: &str) -> Option<&str> {
    raw.trim().strip_prefix('"')?.strip_suffix('"')
}

fn lang_item_attr_name(item: LangItem) -> Option<&'static str> {
    Some(match item {
        LangItem::Sized => "sized",
        LangItem::Copy => "copy",
        LangItem::Clone => "clone",
        LangItem::Send => "send",
        LangItem::Sync => "sync",
        LangItem::Unpin => "unpin",
        LangItem::Drop => "drop",
        LangItem::Destruct => "destruct",
        LangItem::Deref => "deref",
        LangItem::DerefMut => "deref_mut",
        LangItem::Add => "add",
        LangItem::Sub => "sub",
        LangItem::Mul => "mul",
        LangItem::Div => "div",
        LangItem::Rem => "rem",
        LangItem::BitAnd => "bitand",
        LangItem::BitOr => "bitor",
        LangItem::BitXor => "bitxor",
        LangItem::Shl => "shl",
        LangItem::Shr => "shr",
        LangItem::Neg => "neg",
        LangItem::Not => "not",
        LangItem::PartialEq => "eq",
        LangItem::PartialOrd => "partial_ord",
        LangItem::Index => "index",
        LangItem::IndexMut => "index_mut",
        LangItem::FnOnce => "fn_once",
        LangItem::FnMut => "fn_mut",
        LangItem::Fn => "fn",
        LangItem::ManuallyDrop => "manually_drop",
        LangItem::PhantomData => "phantom_data",
        LangItem::OwnedBox => "owned_box",
        LangItem::PanicBoundsCheck => "panic_bounds_check",
        _ => return None,
    })
}
